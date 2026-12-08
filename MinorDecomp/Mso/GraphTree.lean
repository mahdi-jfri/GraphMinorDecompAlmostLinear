module

public import MinorDecomp.Mso.Formula
public import MinorDecomp.Mso.TreeAutomata
import MinorDecomp.Wram.FastArithHook

/-!
# Translating MSO₂ on graphs into Tree MSO on binary tree encodings

This file defines the finite tree alphabet for encoding a labelled graph with a width-`k` tree
decomposition as a binary labelled tree, and translates every MSO₂ formula (`Formula`) into an
equivalent Tree MSO formula (`TreeFormula`).

## Tree alphabet

For width bound `k`, vertex label count `lv`, and edge label count `le`, the alphabet
`Fin (treeAlphabetSize k lv le)` partitions into four disjoint ranges:

1. **Bag codes** (`0 .. 3^(k+1) - 1`): `codeBag s` packs `s : Fin (k + 1) → Fin 3` in base 3,
   where `0` = color absent, `1` = color inherited from parent bag, `2` = color born at this bag.
2. **Glue code** (`3^(k+1)`): `codeGlue`, used for internal nodes of a bag's binary children comb.
3. **Vertex codes** (`3^(k+1) + 1 .. + (k+1)*lv - 1`): `codeVert c lbl` for a vertex of global
   color `c : Fin (k + 1)` and vertex label `lbl : Fin lv`.
4. **Edge codes** (remaining `(k+1)^2 * le` codes): `codeEdge c₁ c₂ lbl` for an edge copy with
   endpoint colors `c₁, c₂ : Fin (k + 1)` and edge label `lbl : Fin le`.

## Main results

* `ValidTreeEncoding L lv le k`: abstract interface for any binary tree encoding of `L` whose
  `.vert` and `.edge` positions biject with vertices and edge numbers of `L`, and whose tree
  incidence relation `TreeInc` agrees with incidence in `L.graph`.
* `translateFormula` and `translateQuery`: computable translation from `Formula` to `TreeFormula`.
* `translateQuery_sat_iff`: for any `E : ValidTreeEncoding L lv le k`, a query `φ` has a
  satisfying assignment on `L` iff `translateQuery k φ` is satisfied on `E.tree`, with explicit
  bidirectional assignment encoding/decoding (`encodeAssign` / `decodeAssign`).
* `queryDTA`: the deterministic bottom-up tree automaton `(translateQuery k φ).toDTA`, with
  explicit computable state count `queryNumStates`.
-/

@[expose] public section

namespace MinorDecomp.Mso

/-! ## Ternary packing and tree alphabet -/

/-- Pack a ternary vector `Fin n → Fin 3` into a natural number `< 3 ^ n`. -/
def packTernary : {n : ℕ} → (Fin n → Fin 3) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f 0).1 + 3 * packTernary (fun i => f i.succ)

theorem packTernary_lt : {n : ℕ} → (f : Fin n → Fin 3) → packTernary f < 3 ^ n
  | 0, _ => by simp [packTernary]
  | n + 1, f => by
    have ih := packTernary_lt (fun i : Fin n => f i.succ)
    have h0 := (f 0).2
    simp only [packTernary, Nat.pow_succ]
    omega

/-- Extract trit `c` of natural number `x` in base 3. -/
def getTrit (x c : ℕ) : ℕ := (x / 3 ^ c) % 3

theorem getTrit_packTernary : {n : ℕ} → (f : Fin n → Fin 3) → (c : Fin n) →
    getTrit (packTernary f) c.1 = (f c).1
  | 0, _, c => Fin.elim0 c
  | n + 1, f, c => by
    refine Fin.cases ?_ ?_ c
    · simp only [Fin.val_zero, getTrit, pow_zero, Nat.div_one, packTernary]
      have h0 := (f 0).2
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · intro i
      simp only [Fin.val_succ, getTrit, packTernary, Nat.pow_succ, Nat.mul_comm (3 ^ i.1) 3]
      rw [← Nat.div_div_eq_div_mul]
      have hdiv : ((f 0).1 + 3 * packTernary (fun j : Fin n => f j.succ)) / 3 =
          packTernary (fun j : Fin n => f j.succ) := by
        have h0 := (f 0).2
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt h0, Nat.zero_add]
      rw [hdiv]
      exact getTrit_packTernary (fun j : Fin n => f j.succ) i

/-- Size of the tree alphabet for width bound `k`, `lv` vertex labels, and `le` edge labels. -/
def treeAlphabetSize (k lv le : ℕ) : ℕ :=
  3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le

/-- Encode a bag state `Fin (k + 1) → Fin 3` in the tree alphabet. -/
def codeBag {k lv le : ℕ} (s : Fin (k + 1) → Fin 3) : Fin (treeAlphabetSize k lv le) :=
  ⟨packTernary s, by have := packTernary_lt s; unfold treeAlphabetSize; omega⟩

/-- The unique glue-node label in the tree alphabet. -/
def codeGlue (k lv le : ℕ) : Fin (treeAlphabetSize k lv le) :=
  ⟨3 ^ (k + 1), by unfold treeAlphabetSize; omega⟩

/-- Encode a vertex of color `c : Fin (k + 1)` and label `lbl : Fin lv`. -/
def codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl : Fin lv) : Fin (treeAlphabetSize k lv le) :=
  ⟨3 ^ (k + 1) + 1 + c.1 * lv + lbl.1, by
    have h1 : c.1 * lv + lbl.1 < (k + 1) * lv := by
      have hlt : c.1 * lv + lbl.1 < (c.1 + 1) * lv := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left lbl.2 _
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right lv c.2)
    unfold treeAlphabetSize; omega⟩

/-- Encode an edge copy with endpoint colors `c₁, c₂ : Fin (k + 1)` and label `lbl : Fin le`. -/
def codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl : Fin le) : Fin (treeAlphabetSize k lv le) :=
  ⟨3 ^ (k + 1) + 1 + (k + 1) * lv + (c₁.1 * (k + 1) + c₂.1) * le + lbl.1, by
    have hpair : c₁.1 * (k + 1) + c₂.1 < (k + 1) * (k + 1) := by
      have hlt : c₁.1 * (k + 1) + c₂.1 < (c₁.1 + 1) * (k + 1) := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left c₂.2 _
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right (k + 1) c₁.2)
    have h2 : (c₁.1 * (k + 1) + c₂.1) * le + lbl.1 < (k + 1) * (k + 1) * le := by
      have hlt : (c₁.1 * (k + 1) + c₂.1) * le + lbl.1 < (c₁.1 * (k + 1) + c₂.1 + 1) * le := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left lbl.2 _
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right le hpair)
    unfold treeAlphabetSize; omega⟩

/-! ### Decidable label-class predicates -/

/-- Whether a tree label is a bag code. -/
def isBagCode (k lv le : ℕ) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  decide (a.1 < 3 ^ (k + 1))

/-- Whether a tree label is a bag code in which color `c` is inherited (`state = 1`). -/
def isBagInheritedCode (k lv le : ℕ) (c : Fin (k + 1)) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  decide (a.1 < 3 ^ (k + 1) ∧ getTrit a.1 c.1 = 1)

/-- Whether a tree label is the glue code. -/
def isGlueCode (k lv le : ℕ) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  decide (a.1 = 3 ^ (k + 1))

/-- Whether a tree label is a vertex code. -/
def isVertCode (k lv le : ℕ) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  decide (3 ^ (k + 1) + 1 ≤ a.1 ∧ a.1 < 3 ^ (k + 1) + 1 + (k + 1) * lv)

/-- Whether a tree label is an edge code. -/
def isEdgeCode (k lv le : ℕ) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  decide (3 ^ (k + 1) + 1 + (k + 1) * lv ≤ a.1)

/-- Whether a tree label is an attachment (vertex or edge) code. -/
def isAttachCode (k lv le : ℕ) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  isVertCode k lv le a || isEdgeCode k lv le a

/-- Whether a tree label is a vertex code with color `c`. -/
def isVertWithColor (k lv le : ℕ) (c : Fin (k + 1)) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  decide (3 ^ (k + 1) + 1 + c.1 * lv ≤ a.1 ∧ a.1 < 3 ^ (k + 1) + 1 + (c.1 + 1) * lv)

/-- Whether a tree label is a vertex code with vertex label `lbl`. -/
def isVertWithLab (k lv le : ℕ) (lbl : Fin lv) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  isVertCode k lv le a && decide ((a.1 - (3 ^ (k + 1) + 1)) % lv = lbl.1)

/-- Whether a tree label is an edge code with endpoint color `c` (either endpoint). -/
def isEdgeWithColor (k lv le : ℕ) (c : Fin (k + 1)) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  isEdgeCode k lv le a &&
    (let off := (a.1 - (3 ^ (k + 1) + 1 + (k + 1) * lv)) / le
     decide (off / (k + 1) = c.1 ∨ off % (k + 1) = c.1))

/-- Whether a tree label is an edge code with edge label `lbl`. -/
def isEdgeWithLab (k lv le : ℕ) (lbl : Fin le) (a : Fin (treeAlphabetSize k lv le)) : Bool :=
  isEdgeCode k lv le a &&
    decide ((a.1 - (3 ^ (k + 1) + 1 + (k + 1) * lv)) % le = lbl.1)

/-! ### Characterization lemmas for label predicates -/

@[simp] theorem isBagCode_codeBag {k lv le : ℕ} (s : Fin (k + 1) → Fin 3) :
    isBagCode k lv le (codeBag s) = true := by
  simp [isBagCode, codeBag, packTernary_lt]

@[simp] theorem isBagInheritedCode_codeBag {k lv le : ℕ} (c : Fin (k + 1))
    (s : Fin (k + 1) → Fin 3) :
    isBagInheritedCode k lv le c (codeBag s) = true ↔ (s c).1 = 1 := by
  simp [isBagInheritedCode, codeBag, packTernary_lt, getTrit_packTernary]

@[simp] theorem isGlueCode_codeGlue (k lv le : ℕ) :
    isGlueCode k lv le (codeGlue k lv le) = true := by
  simp [isGlueCode, codeGlue]

@[simp] theorem isVertCode_codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl : Fin lv) :
    isVertCode k lv le (codeVert c lbl) = true := by
  refine decide_eq_true ?_
  dsimp only [codeVert]
  have h1 : c.1 * lv + lbl.1 < (k + 1) * lv := by
    have hlt : c.1 * lv + lbl.1 < (c.1 + 1) * lv := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left lbl.2 _
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right lv c.2)
  omega

@[simp] theorem isEdgeCode_codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl : Fin le) :
    isEdgeCode k lv le (codeEdge c₁ c₂ lbl) = true :=
  decide_eq_true (by dsimp only [codeEdge]; omega)

@[simp] theorem isVertCode_codeBag {k lv le : ℕ} (s : Fin (k + 1) → Fin 3) :
    isVertCode k lv le (codeBag s) = false :=
  decide_eq_false (by have := packTernary_lt s; dsimp only [codeBag]; omega)

@[simp] theorem isVertCode_codeGlue (k lv le : ℕ) :
    isVertCode k lv le (codeGlue k lv le) = false :=
  decide_eq_false (by dsimp only [codeGlue]; omega)

@[simp] theorem isVertCode_codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl : Fin le) :
    isVertCode k lv le (codeEdge c₁ c₂ lbl) = false :=
  decide_eq_false (by dsimp only [codeEdge]; omega)

@[simp] theorem isEdgeCode_codeBag {k lv le : ℕ} (s : Fin (k + 1) → Fin 3) :
    isEdgeCode k lv le (codeBag s) = false :=
  decide_eq_false (by have := packTernary_lt s; dsimp only [codeBag]; omega)

@[simp] theorem isEdgeCode_codeGlue (k lv le : ℕ) :
    isEdgeCode k lv le (codeGlue k lv le) = false :=
  decide_eq_false (by dsimp only [codeGlue]; omega)

@[simp] theorem isEdgeCode_codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl : Fin lv) :
    isEdgeCode k lv le (codeVert c lbl) = false := by
  refine decide_eq_false ?_
  dsimp only [codeVert]
  have h1 : c.1 * lv + lbl.1 < (k + 1) * lv := by
    have hlt : c.1 * lv + lbl.1 < (c.1 + 1) * lv := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left lbl.2 _
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right lv c.2)
  omega

@[simp] theorem isVertWithColor_codeVert {k lv le : ℕ} (c c' : Fin (k + 1)) (lbl : Fin lv) :
    isVertWithColor k lv le c (codeVert c' lbl) = true ↔ c' = c := by
  unfold isVertWithColor
  rw [decide_eq_true_eq]
  dsimp only [codeVert]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : c.1 * lv ≤ c'.1 * lv + lbl.1 := by omega
    have h2' : c'.1 * lv + lbl.1 < (c.1 + 1) * lv := by omega
    have hle : c.1 ≤ c'.1 := by
      by_contra hlt
      have : (c'.1 + 1) * lv ≤ c.1 * lv := Nat.mul_le_mul_right lv (by omega)
      rw [Nat.succ_mul] at this
      have := lbl.2; omega
    have hge : c'.1 ≤ c.1 := by
      by_contra hlt
      have : (c.1 + 1) * lv ≤ c'.1 * lv := Nat.mul_le_mul_right lv (by omega)
      omega
    exact Fin.ext (by omega)
  · rintro rfl
    rw [Nat.succ_mul]
    have := lbl.2; omega

@[simp] theorem isVertWithLab_codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl lbl' : Fin lv) :
    isVertWithLab k lv le lbl (codeVert c lbl') = true ↔ lbl' = lbl := by
  unfold isVertWithLab
  rw [isVertCode_codeVert, Bool.true_and, decide_eq_true_eq]
  dsimp only [codeVert]
  have hsub : 3 ^ (k + 1) + 1 + c.1 * lv + lbl'.1 - (3 ^ (k + 1) + 1) = c.1 * lv + lbl'.1 := by omega
  rw [hsub, Nat.mul_comm c.1 lv, Nat.mul_add_mod, Nat.mod_eq_of_lt lbl'.2]
  exact Fin.ext_iff.symm

@[simp] theorem isEdgeWithColor_codeEdge {k lv le : ℕ} (c c₁ c₂ : Fin (k + 1)) (lbl : Fin le) :
    isEdgeWithColor k lv le c (codeEdge c₁ c₂ lbl) = true ↔ c₁ = c ∨ c₂ = c := by
  unfold isEdgeWithColor
  rw [isEdgeCode_codeEdge, Bool.true_and, decide_eq_true_eq]
  dsimp only [codeEdge]
  have hsub : 3 ^ (k + 1) + 1 + (k + 1) * lv + (c₁.1 * (k + 1) + c₂.1) * le + lbl.1 -
      (3 ^ (k + 1) + 1 + (k + 1) * lv) = (c₁.1 * (k + 1) + c₂.1) * le + lbl.1 := by omega
  rw [hsub, Nat.mul_comm _ le, Nat.mul_add_div lbl.pos, Nat.div_eq_of_lt lbl.2, Nat.add_zero]
  have hdiv : (c₁.1 * (k + 1) + c₂.1) / (k + 1) = c₁.1 := by
    rw [Nat.mul_comm c₁.1 (k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt c₂.2, Nat.add_zero]
  have hmod : (c₁.1 * (k + 1) + c₂.1) % (k + 1) = c₂.1 := by
    rw [Nat.mul_comm c₁.1 (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.2]
  rw [hdiv, hmod]
  simp [Fin.ext_iff]

@[simp] theorem isEdgeWithLab_codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl lbl' : Fin le) :
    isEdgeWithLab k lv le lbl (codeEdge c₁ c₂ lbl') = true ↔ lbl' = lbl := by
  unfold isEdgeWithLab
  rw [isEdgeCode_codeEdge, Bool.true_and, decide_eq_true_eq]
  dsimp only [codeEdge]
  have hsub : 3 ^ (k + 1) + 1 + (k + 1) * lv + (c₁.1 * (k + 1) + c₂.1) * le + lbl'.1 -
      (3 ^ (k + 1) + 1 + (k + 1) * lv) = (c₁.1 * (k + 1) + c₂.1) * le + lbl'.1 := by omega
  rw [hsub, Nat.mul_comm _ le, Nat.mul_add_mod, Nat.mod_eq_of_lt lbl'.2]
  exact Fin.ext_iff.symm

@[simp] theorem isBagCode_codeGlue (k lv le : ℕ) :
    isBagCode k lv le (codeGlue k lv le) = false := by
  simp [isBagCode, codeGlue]

@[simp] theorem isBagCode_codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl : Fin lv) :
    isBagCode k lv le (codeVert c lbl) = false := by
  exact decide_eq_false (by dsimp [codeVert]; omega)

@[simp] theorem isBagCode_codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl : Fin le) :
    isBagCode k lv le (codeEdge c₁ c₂ lbl) = false := by
  exact decide_eq_false (by dsimp [codeEdge]; omega)

@[simp] theorem isGlueCode_codeBag {k lv le : ℕ} (s : Fin (k + 1) → Fin 3) :
    isGlueCode k lv le (codeBag s) = false := by
  exact decide_eq_false (by have := packTernary_lt s; dsimp [codeBag]; omega)

@[simp] theorem isGlueCode_codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl : Fin lv) :
    isGlueCode k lv le (codeVert c lbl) = false := by
  exact decide_eq_false (by dsimp [codeVert]; omega)

@[simp] theorem isGlueCode_codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl : Fin le) :
    isGlueCode k lv le (codeEdge c₁ c₂ lbl) = false := by
  exact decide_eq_false (by dsimp [codeEdge]; omega)

@[simp] theorem isAttachCode_codeVert {k lv le : ℕ} (c : Fin (k + 1)) (lbl : Fin lv) :
    isAttachCode k lv le (codeVert c lbl) = true := by
  simp [isAttachCode]

@[simp] theorem isAttachCode_codeEdge {k lv le : ℕ} (c₁ c₂ : Fin (k + 1)) (lbl : Fin le) :
    isAttachCode k lv le (codeEdge c₁ c₂ lbl) = true := by
  simp [isAttachCode]

/-! ## Tree incidence relations and their Tree MSO formulas -/

/-- Convenience helper: node `p` of `t` satisfies label predicate `P`. -/
def HasLabelPred {σ : ℕ} (t : BTree (Fin σ)) (P : Fin σ → Bool) (p : Pos) : Prop :=
  ∃ a, t.labelAt? p = some a ∧ P a = true

/-- Attachment ownership relation in a binary tree encoding: `ph` is a `.bag` node, `pz` is an
attachment node (`.vert` or `.edge`), and `pz` is reachable from `ph ++ [false]` by left-child
steps through attachment nodes. -/
def ownerBagRel {k lv le : ℕ} (t : BTree (Fin (treeAlphabetSize k lv le))) (ph pz : Pos) : Prop :=
  HasLabelPred t (isBagCode k lv le) ph ∧
  HasLabelPred t (isAttachCode k lv le) pz ∧
  t.ValidPos (ph ++ [false]) ∧
  ∀ S : Pos → Bool,
    S (ph ++ [false]) = true →
    (∀ a, t.ValidPos a → t.ValidPos (a ++ [false]) → S a = true →
      HasLabelPred t (isAttachCode k lv le) a → S (a ++ [false]) = true) →
    S pz = true

/-- Bag-alive relation for color `c`: `ph₁` is a `.bag` node, `ph₂` is a `.bag` node with color `c`
inherited (`state = 1`), and `ph₂` is reachable from `ph₁ ++ [true]` by stepping through `.glue`
nodes (left or right) and `.bag` nodes with color `c` inherited (right only). -/
def bagAliveRel {k lv le : ℕ} (t : BTree (Fin (treeAlphabetSize k lv le)))
    (c : Fin (k + 1)) (ph₁ ph₂ : Pos) : Prop :=
  HasLabelPred t (isBagCode k lv le) ph₁ ∧
  HasLabelPred t (isBagInheritedCode k lv le c) ph₂ ∧
  t.ValidPos (ph₁ ++ [true]) ∧
  ∀ S : Pos → Bool,
    S (ph₁ ++ [true]) = true →
    (∀ a b, t.ValidPos a → t.ValidPos b → S a = true →
      ((HasLabelPred t (isGlueCode k lv le) a ∧ (b = a ++ [false] ∨ b = a ++ [true])) ∨
       (HasLabelPred t (isBagInheritedCode k lv le c) a ∧ b = a ++ [true])) →
      S b = true) →
    S ph₂ = true

/-- Tree incidence relation between a `.vert` position `px` and an `.edge` position `py`: they
share a color `c : Fin (k + 1)` and `py`'s owner bag equals or stays alive for `c` below `px`'s
owner bag. -/
def TreeInc {k lv le : ℕ} (t : BTree (Fin (treeAlphabetSize k lv le))) (px py : Pos) : Prop :=
  ∃ c : Fin (k + 1),
    HasLabelPred t (isVertWithColor k lv le c) px ∧
    HasLabelPred t (isEdgeWithColor k lv le c) py ∧
    ∃ ph₁ ph₂, t.ValidPos ph₁ ∧ t.ValidPos ph₂ ∧
      ownerBagRel t ph₁ px ∧ ownerBagRel t ph₂ py ∧
      (ph₁ = ph₂ ∨ bagAliveRel t c ph₁ ph₂)

/-! ### Tree MSO formulas for `ownerBagRel`, `bagAliveRel`, and `TreeInc` -/

/-- Helper: singleton predicate `{p}` as `Pos → Bool`. -/
def singletonPred (p : Pos) : Pos → Bool := fun q => decide (q = p)

/-- Predicate stating that `V X` represents the singleton `{p}` on valid positions of `t`. -/
def IsSingletonAt {σ : ℕ} (t : BTree (Fin σ)) (S : Pos → Bool) (p : Pos) : Prop :=
  t.ValidPos p ∧ ∀ q, t.ValidPos q → (S q = true ↔ q = p)

theorem isSingletonAt_singletonPred {σ : ℕ} {t : BTree (Fin σ)} {p : Pos} (hp : t.ValidPos p) :
    IsSingletonAt t (singletonPred p) p :=
  ⟨hp, fun q _ => by simp [singletonPred]⟩

theorem sat_sub_of_isSingletonAt {σ n : ℕ} {t : BTree (Fin σ)} {V : Fin n → Pos → Bool}
    {X Y : Fin n} {p : Pos} (hX : IsSingletonAt t (V X) p) :
    (TreeFormula.sub X Y).Sat t V ↔ V Y p = true := by
  simp only [TreeFormula.Sat]
  constructor
  · intro h; exact h p hX.1 ((hX.2 p hX.1).mpr rfl)
  · intro hy q hq hxq; rw [(hX.2 q hq).mp hxq]; exact hy

theorem sat_labPred_of_isSingletonAt {σ n : ℕ} {t : BTree (Fin σ)} {V : Fin n → Pos → Bool}
    {P : Fin σ → Bool} {X : Fin n} {p : Pos} (hX : IsSingletonAt t (V X) p) :
    (TreeFormula.labPred P X).Sat t V ↔ HasLabelPred t P p := by
  simp only [TreeFormula.Sat, HasLabelPred]
  constructor
  · intro h; exact h p hX.1 ((hX.2 p hX.1).mpr rfl)
  · intro hp q hq hxq; rw [(hX.2 q hq).mp hxq]; exact hp

/-- Tree MSO formula expressing `ownerBagRel t ph pz` when `h` is `{ph}` and `z` is `{pz}`. -/
def ownerBagF (k lv le : ℕ) {n : ℕ} (h z : Fin n) : TreeFormula (treeAlphabetSize k lv le) n :=
  .and (.labPred (isBagCode k lv le) h)
    (.and (.labPred (isAttachCode k lv le) z)
      (.ex (.and (.leftChild h.succ 0)
        (TreeFormula.all
          (TreeFormula.imp (.sub 1 0)
            (TreeFormula.imp
              (TreeFormula.all (TreeFormula.all
                (TreeFormula.imp
                  (.and (.sub 1 2) (.and (.labPred (isAttachCode k lv le) 1) (.leftChild 1 0)))
                  (.sub 0 2))))
              (.sub z.succ.succ 0)))))))

theorem sat_ownerBagF {k lv le n : ℕ} {t : BTree (Fin (treeAlphabetSize k lv le))}
    {V : Fin n → Pos → Bool} {h z : Fin n} {ph pz : Pos}
    (hh : IsSingletonAt t (V h) ph) (hz : IsSingletonAt t (V z) pz) :
    (ownerBagF k lv le h z).Sat t V ↔ ownerBagRel t ph pz := by
  unfold ownerBagF ownerBagRel
  change (TreeFormula.labPred (isBagCode k lv le) h).Sat t V ∧
    (TreeFormula.labPred (isAttachCode k lv le) z).Sat t V ∧ _ ↔ _
  rw [sat_labPred_of_isSingletonAt hh, sat_labPred_of_isSingletonAt hz]
  simp only [TreeFormula.Sat, TreeFormula.sat_all, TreeFormula.sat_imp, Fin.cons_zero,
    Fin.cons_succ]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨U, ⟨p, hp, hpf, hph, hU⟩, hall⟩
    have hpeq : p = ph := (hh.2 p hp).mp ((hph p hp).mpr rfl)
    subst hpeq
    refine ⟨hpf, fun S hSf hcl => ?_⟩
    have hS := hall S
    have hsub1 : ∀ q, t.ValidPos q → U q = true → S q = true := by
      intro q hq hUq; rw [(hU q hq).mp hUq]; exact hSf
    have hstep : ∀ A B : Pos → Bool,
        (∀ q, t.ValidPos q → A q = true → S q = true) ∧
        (∀ q, t.ValidPos q → A q = true → HasLabelPred t (isAttachCode k lv le) q) ∧
        (∃ a, t.ValidPos a ∧ t.ValidPos (a ++ [false]) ∧
          (∀ q, t.ValidPos q → (A q = true ↔ q = a)) ∧
          (∀ q, t.ValidPos q → (B q = true ↔ q = a ++ [false]))) →
        ∀ q, t.ValidPos q → B q = true → S q = true := by
      rintro A B ⟨hAS, hAA, a, ha, haf, hA, hB⟩ q hq hBq
      rw [(hB q hq).mp hBq]
      exact hcl a ha haf (hAS a ha ((hA a ha).mpr rfl)) (hAA a ha ((hA a ha).mpr rfl))
    have hzS := hS hsub1 hstep pz hz.1 ((hz.2 pz hz.1).mpr rfl)
    exact hzS
  · rintro ⟨hpf, hall⟩
    refine ⟨singletonPred (ph ++ [false]),
      ⟨ph, hh.1, hpf, hh.2, (isSingletonAt_singletonPred hpf).2⟩, fun S hsub1 hcl => ?_⟩
    have hSf : S (ph ++ [false]) = true := hsub1 (ph ++ [false]) hpf (by simp [singletonPred])
    have hcl' : ∀ a, t.ValidPos a → t.ValidPos (a ++ [false]) → S a = true →
        HasLabelPred t (isAttachCode k lv le) a → S (a ++ [false]) = true := by
      intro a ha haf hSa hAa
      have hAB := hcl (singletonPred a) (singletonPred (a ++ [false]))
      have h1 : ∀ q, t.ValidPos q → singletonPred a q = true → S q = true := by
        intro q _ hq; simp only [singletonPred, decide_eq_true_eq] at hq; exact hq ▸ hSa
      have h2 : ∀ q, t.ValidPos q → singletonPred a q = true →
          ∃ x, t.labelAt? q = some x ∧ isAttachCode k lv le x = true := by
        intro q _ hq; simp only [singletonPred, decide_eq_true_eq] at hq; exact hq ▸ hAa
      have h3 : ∃ p, t.ValidPos p ∧ t.ValidPos (p ++ [false]) ∧
          (∀ q, t.ValidPos q → (singletonPred a q = true ↔ q = p)) ∧
          (∀ q, t.ValidPos q → (singletonPred (a ++ [false]) q = true ↔ q = p ++ [false])) :=
        ⟨a, ha, haf, (isSingletonAt_singletonPred ha).2, (isSingletonAt_singletonPred haf).2⟩
      exact hAB ⟨h1, h2, h3⟩ (a ++ [false]) haf (by simp [singletonPred])
    have hSz := hall S hSf hcl'
    intro q hq hzq
    rw [(hz.2 q hq).mp hzq]
    exact hSz

/-- Tree MSO formula expressing `bagAliveRel t c ph₁ ph₂` when `h₁` is `{ph₁}` and `h₂` is `{ph₂}`. -/
def bagAliveF (k lv le : ℕ) (c : Fin (k + 1)) {n : ℕ} (h₁ h₂ : Fin n) :
    TreeFormula (treeAlphabetSize k lv le) n :=
  .and (.labPred (isBagCode k lv le) h₁)
    (.and (.labPred (isBagInheritedCode k lv le c) h₂)
      (.ex (.and (.rightChild h₁.succ 0)
        (TreeFormula.all
          (TreeFormula.imp (.sub 1 0)
            (TreeFormula.imp
              (TreeFormula.all (TreeFormula.all
                (TreeFormula.imp
                  (.and (.sub 1 2)
                    (TreeFormula.or
                      (.and (.labPred (isGlueCode k lv le) 1)
                        (TreeFormula.or (.leftChild 1 0) (.rightChild 1 0)))
                      (.and (.labPred (isBagInheritedCode k lv le c) 1)
                        (.rightChild 1 0))))
                  (.sub 0 2))))
              (.sub h₂.succ.succ 0)))))))

theorem sat_bagAliveF {k lv le n : ℕ} {t : BTree (Fin (treeAlphabetSize k lv le))}
    {V : Fin n → Pos → Bool} {c : Fin (k + 1)} {h₁ h₂ : Fin n} {ph₁ ph₂ : Pos}
    (hh₁ : IsSingletonAt t (V h₁) ph₁) (hh₂ : IsSingletonAt t (V h₂) ph₂) :
    (bagAliveF k lv le c h₁ h₂).Sat t V ↔ bagAliveRel t c ph₁ ph₂ := by
  unfold bagAliveF bagAliveRel
  change (TreeFormula.labPred (isBagCode k lv le) h₁).Sat t V ∧
    (TreeFormula.labPred (isBagInheritedCode k lv le c) h₂).Sat t V ∧ _ ↔ _
  rw [sat_labPred_of_isSingletonAt hh₁, sat_labPred_of_isSingletonAt hh₂]
  simp only [TreeFormula.Sat, TreeFormula.sat_all, TreeFormula.sat_imp, TreeFormula.sat_or,
    Fin.cons_zero, Fin.cons_succ]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨R, ⟨p, hp, hpt, hph, hR⟩, hall⟩
    have hpeq : p = ph₁ := (hh₁.2 p hp).mp ((hph p hp).mpr rfl)
    subst hpeq
    refine ⟨hpt, fun S hSt hcl => ?_⟩
    have hS := hall S
    have hsub1 : ∀ q, t.ValidPos q → R q = true → S q = true := by
      intro q hq hRq; rw [(hR q hq).mp hRq]; exact hSt
    have hstep : ∀ A B : Pos → Bool,
        (∀ q, t.ValidPos q → A q = true → S q = true) ∧
        (((∀ q, t.ValidPos q → A q = true → HasLabelPred t (isGlueCode k lv le) q) ∧
          ((∃ a, t.ValidPos a ∧ t.ValidPos (a ++ [false]) ∧
            (∀ q, t.ValidPos q → (A q = true ↔ q = a)) ∧
            (∀ q, t.ValidPos q → (B q = true ↔ q = a ++ [false]))) ∨
           (∃ a, t.ValidPos a ∧ t.ValidPos (a ++ [true]) ∧
            (∀ q, t.ValidPos q → (A q = true ↔ q = a)) ∧
            (∀ q, t.ValidPos q → (B q = true ↔ q = a ++ [true]))))) ∨
         ((∀ q, t.ValidPos q → A q = true → HasLabelPred t (isBagInheritedCode k lv le c) q) ∧
          (∃ a, t.ValidPos a ∧ t.ValidPos (a ++ [true]) ∧
            (∀ q, t.ValidPos q → (A q = true ↔ q = a)) ∧
            (∀ q, t.ValidPos q → (B q = true ↔ q = a ++ [true]))))) →
        ∀ q, t.ValidPos q → B q = true → S q = true := by
      rintro A B ⟨hAS, ⟨hAG, ⟨a, ha, haf, hA, hB⟩ | ⟨a, ha, hat, hA, hB⟩⟩ |
        ⟨hAB, a, ha, hat, hA, hB⟩⟩ q hq hBq
      · rw [(hB q hq).mp hBq]
        exact hcl a (a ++ [false]) ha haf (hAS a ha ((hA a ha).mpr rfl))
          (Or.inl ⟨hAG a ha ((hA a ha).mpr rfl), Or.inl rfl⟩)
      · rw [(hB q hq).mp hBq]
        exact hcl a (a ++ [true]) ha hat (hAS a ha ((hA a ha).mpr rfl))
          (Or.inl ⟨hAG a ha ((hA a ha).mpr rfl), Or.inr rfl⟩)
      · rw [(hB q hq).mp hBq]
        exact hcl a (a ++ [true]) ha hat (hAS a ha ((hA a ha).mpr rfl))
          (Or.inr ⟨hAB a ha ((hA a ha).mpr rfl), rfl⟩)
    exact hS hsub1 hstep ph₂ hh₂.1 ((hh₂.2 ph₂ hh₂.1).mpr rfl)
  · rintro ⟨hpt, hall⟩
    refine ⟨singletonPred (ph₁ ++ [true]),
      ⟨ph₁, hh₁.1, hpt, hh₁.2, (isSingletonAt_singletonPred hpt).2⟩, fun S hsub1 hcl => ?_⟩
    have hSt : S (ph₁ ++ [true]) = true := hsub1 (ph₁ ++ [true]) hpt (by simp [singletonPred])
    have hcl' : ∀ a b, t.ValidPos a → t.ValidPos b → S a = true →
        ((HasLabelPred t (isGlueCode k lv le) a ∧ (b = a ++ [false] ∨ b = a ++ [true])) ∨
         (HasLabelPred t (isBagInheritedCode k lv le c) a ∧ b = a ++ [true])) →
        S b = true := by
      intro a b ha hb hSa hstep
      have hAB := hcl (singletonPred a) (singletonPred b)
      have h1 : ∀ q, t.ValidPos q → singletonPred a q = true → S q = true := by
        intro q _ hq; simp only [singletonPred, decide_eq_true_eq] at hq; exact hq ▸ hSa
      rcases hstep with ⟨hG, rfl | rfl⟩ | ⟨hB, rfl⟩
      · refine hAB ⟨h1, Or.inl ⟨fun q _ hq => ?_, Or.inl ⟨a, ha, hb,
          (isSingletonAt_singletonPred ha).2, (isSingletonAt_singletonPred hb).2⟩⟩⟩
          (a ++ [false]) hb (by simp [singletonPred])
        have hqa : q = a := by simpa [singletonPred] using hq
        exact hqa ▸ hG
      · refine hAB ⟨h1, Or.inl ⟨fun q _ hq => ?_, Or.inr ⟨a, ha, hb,
          (isSingletonAt_singletonPred ha).2, (isSingletonAt_singletonPred hb).2⟩⟩⟩
          (a ++ [true]) hb (by simp [singletonPred])
        have hqa : q = a := by simpa [singletonPred] using hq
        exact hqa ▸ hG
      · refine hAB ⟨h1, Or.inr ⟨fun q _ hq => ?_, a, ha, hb,
          (isSingletonAt_singletonPred ha).2, (isSingletonAt_singletonPred hb).2⟩⟩
          (a ++ [true]) hb (by simp [singletonPred])
        have hqa : q = a := by simpa [singletonPred] using hq
        exact hqa ▸ hB
    have hS2 := hall S hSt hcl'
    intro q hq hq2
    rw [(hh₂.2 q hq).mp hq2]
    exact hS2

/-- Tree MSO formula expressing `TreeInc t px py` when `x` is `{px}` and `y` is `{py}`. -/
def incF (k lv le : ℕ) {n : ℕ} (x y : Fin n) : TreeFormula (treeAlphabetSize k lv le) n :=
  TreeFormula.bigOr ((List.finRange (k + 1)).map fun c =>
    .and (.labPred (isVertWithColor k lv le c) x)
      (.and (.labPred (isEdgeWithColor k lv le c) y)
        (.ex (.and (.isSingleton 0)
          (.ex (.and (.isSingleton 0)
            (.and (ownerBagF k lv le 1 x.succ.succ)
              (.and (ownerBagF k lv le 0 y.succ.succ)
                (TreeFormula.or (.sub 1 0) (bagAliveF k lv le c 1 0))))))))))

theorem sat_incF {k lv le n : ℕ} {t : BTree (Fin (treeAlphabetSize k lv le))}
    {V : Fin n → Pos → Bool} {x y : Fin n} {px py : Pos}
    (hx : IsSingletonAt t (V x) px) (hy : IsSingletonAt t (V y) py) :
    (incF k lv le x y).Sat t V ↔ TreeInc t px py := by
  unfold incF TreeInc
  simp only [TreeFormula.sat_bigOr, List.mem_map, List.mem_finRange, true_and,
    exists_exists_eq_and]
  refine exists_congr fun c => ?_
  change (TreeFormula.labPred (isVertWithColor k lv le c) x).Sat t V ∧
    (TreeFormula.labPred (isEdgeWithColor k lv le c) y).Sat t V ∧ _ ↔ _
  rw [sat_labPred_of_isSingletonAt hx, sat_labPred_of_isSingletonAt hy]
  simp only [TreeFormula.Sat, Fin.cons_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨H₁, ⟨ph₁, hph₁, hH₁⟩, H₂, ⟨ph₂, hph₂, hH₂⟩, hob1, hob2, hor⟩
    let W' : Fin (n + 2) → Pos → Bool := Fin.cons H₂ (Fin.cons H₁ V)
    have hh1 : IsSingletonAt t (W' 1) ph₁ := ⟨hph₁, hH₁⟩
    have hh2 : IsSingletonAt t (W' 0) ph₂ := ⟨hph₂, hH₂⟩
    have hx' : IsSingletonAt t (W' x.succ.succ) px := hx
    have hy' : IsSingletonAt t (W' y.succ.succ) py := hy
    change (ownerBagF k lv le 1 x.succ.succ).Sat t W' at hob1
    change (ownerBagF k lv le 0 y.succ.succ).Sat t W' at hob2
    change (TreeFormula.or (.sub 1 0) (bagAliveF k lv le c 1 0)).Sat t W' at hor
    rw [sat_ownerBagF hh1 hx'] at hob1
    rw [sat_ownerBagF hh2 hy'] at hob2
    rw [TreeFormula.sat_or, sat_sub_of_isSingletonAt hh1, sat_bagAliveF hh1 hh2] at hor
    refine ⟨ph₁, ph₂, hph₁, hph₂, hob1, hob2, ?_⟩
    rcases hor with heq | halive
    · exact Or.inl ((hH₂ ph₁ hph₁).mp heq)
    · exact Or.inr halive
  · rintro ⟨ph₁, ph₂, hph₁, hph₂, hob1, hob2, hrel⟩
    let W' : Fin (n + 2) → Pos → Bool :=
      Fin.cons (singletonPred ph₂) (Fin.cons (singletonPred ph₁) V)
    have hh1 : IsSingletonAt t (W' 1) ph₁ := isSingletonAt_singletonPred hph₁
    have hh2 : IsSingletonAt t (W' 0) ph₂ := isSingletonAt_singletonPred hph₂
    have hx' : IsSingletonAt t (W' x.succ.succ) px := hx
    have hy' : IsSingletonAt t (W' y.succ.succ) py := hy
    refine ⟨singletonPred ph₁, ⟨ph₁, hph₁, (isSingletonAt_singletonPred hph₁).2⟩,
      singletonPred ph₂, ⟨ph₂, hph₂, (isSingletonAt_singletonPred hph₂).2⟩, ?_, ?_, ?_⟩
    · exact (sat_ownerBagF hh1 hx').mpr hob1
    · exact (sat_ownerBagF hh2 hy').mpr hob2
    · change (TreeFormula.or (.sub 1 0) (bagAliveF k lv le c 1 0)).Sat t W'
      rw [TreeFormula.sat_or, sat_sub_of_isSingletonAt hh1, sat_bagAliveF hh1 hh2]
      rcases hrel with rfl | halive
      · exact Or.inl (by simp [W', singletonPred])
      · exact Or.inr halive

/-! ## Abstract interface for valid tree encodings of a labelled graph -/

/-- A binary tree encoding of a valid `(lv, le)`-labelled graph `L` with width parameter `k`:
vertices `Fin L.graph.n` biject with `.vert` nodes, edge numbers `Fin L.graph.m` biject with
`.edge` nodes, labels match, and graph incidence agrees with `TreeInc`. -/
structure ValidTreeEncoding (L : LabelledGraph) (lv le k : ℕ) where
  /-- The labelled binary tree. -/
  tree : BTree (Fin (treeAlphabetSize k lv le))
  /-- Position of each vertex of `L.graph`. -/
  vertPos : Fin L.graph.n → Pos
  /-- Position of each edge number of `L.graph`. -/
  edgePos : Fin L.graph.m → Pos
  /-- Distinct vertices occupy distinct tree positions. -/
  vertPos_inj : Function.Injective vertPos
  /-- Distinct edge numbers occupy distinct tree positions. -/
  edgePos_inj : Function.Injective edgePos
  /-- Each vertex position carries a `.vert` label with the vertex's label in `L`. -/
  vert_label : ∀ v : Fin L.graph.n,
    ∃ (c : Fin (k + 1)) (hv : v.1 < L.vLabel.length) (hl : L.vLabel[v.1]'hv < lv),
      tree.labelAt? (vertPos v) = some (codeVert c ⟨L.vLabel[v.1]'hv, hl⟩)
  /-- Every `.vert` node of `tree` is `vertPos v` for some vertex `v`. -/
  vert_surj : ∀ p a, tree.labelAt? p = some a → isVertCode k lv le a = true →
    ∃ v : Fin L.graph.n, vertPos v = p
  /-- Each edge position carries an `.edge` label with the edge's label in `L`. -/
  edge_label : ∀ e : Fin L.graph.m,
    ∃ (c₁ c₂ : Fin (k + 1)) (he : e.1 < L.eLabel.length) (hl : L.eLabel[e.1]'he < le),
      tree.labelAt? (edgePos e) = some (codeEdge c₁ c₂ ⟨L.eLabel[e.1]'he, hl⟩)
  /-- Every `.edge` node of `tree` is `edgePos e` for some edge `e`. -/
  edge_surj : ∀ p a, tree.labelAt? p = some a → isEdgeCode k lv le a = true →
    ∃ e : Fin L.graph.m, edgePos e = p
  /-- Graph incidence agrees with `TreeInc` on the tree. -/
  inc_iff : ∀ (v : Fin L.graph.n) (e : Fin L.graph.m),
    ((L.graph.edge e).1 = v.1 ∨ (L.graph.edge e).2 = v.1) ↔
      TreeInc tree (vertPos v) (edgePos e)

namespace ValidTreeEncoding

variable {L : LabelledGraph} {lv le k : ℕ} (E : ValidTreeEncoding L lv le k)

theorem validPos_vertPos (v : Fin L.graph.n) : E.tree.ValidPos (E.vertPos v) := by
  obtain ⟨c, hv, hl, hlab⟩ := E.vert_label v
  exact BTree.validPos_of_labelAt?_eq_some hlab

theorem validPos_edgePos (e : Fin L.graph.m) : E.tree.ValidPos (E.edgePos e) := by
  obtain ⟨c₁, c₂, he, hl, hlab⟩ := E.edge_label e
  exact BTree.validPos_of_labelAt?_eq_some hlab

theorem hasVertLab_iff (v : Fin L.graph.n) (lbl : Fin lv) :
    HasLabelPred E.tree (isVertWithLab k lv le lbl) (E.vertPos v) ↔
      ∃ h : v.1 < L.vLabel.length, L.vLabel[v.1]'h = lbl.1 := by
  obtain ⟨c, hv, hl, hlab⟩ := E.vert_label v
  simp only [HasLabelPred, hlab, Option.some.injEq, exists_eq_left', isVertWithLab_codeVert]
  constructor
  · intro heq; exact ⟨hv, congrArg Fin.val heq⟩
  · rintro ⟨_, heq⟩; exact Fin.ext heq

theorem hasEdgeLab_iff (e : Fin L.graph.m) (lbl : Fin le) :
    HasLabelPred E.tree (isEdgeWithLab k lv le lbl) (E.edgePos e) ↔
      ∃ h : e.1 < L.eLabel.length, L.eLabel[e.1]'h = lbl.1 := by
  obtain ⟨c₁, c₂, he, hl, hlab⟩ := E.edge_label e
  simp only [HasLabelPred, hlab, Option.some.injEq, exists_eq_left', isEdgeWithLab_codeEdge]
  constructor
  · intro heq; exact ⟨he, congrArg Fin.val heq⟩
  · rintro ⟨_, heq⟩; exact Fin.ext heq

/-- Encode a vertex set `S : Finset ℕ` as a position predicate on `E.tree`. -/
def encodeVSet (S : Finset ℕ) : Pos → Bool :=
  fun p => anyFin fun v : Fin L.graph.n => decide (E.vertPos v = p ∧ v.1 ∈ S)

/-- Encode an edge set `S : Finset ℕ` as a position predicate on `E.tree`. -/
def encodeESet (S : Finset ℕ) : Pos → Bool :=
  fun p => anyFin fun e : Fin L.graph.m => decide (E.edgePos e = p ∧ e.1 ∈ S)

theorem encodeVSet_eq_true (S : Finset ℕ) (p : Pos) :
    E.encodeVSet S p = true ↔ ∃ v : Fin L.graph.n, E.vertPos v = p ∧ v.1 ∈ S := by
  simp [encodeVSet, anyFin_eq_true]

theorem encodeESet_eq_true (S : Finset ℕ) (p : Pos) :
    E.encodeESet S p = true ↔ ∃ e : Fin L.graph.m, E.edgePos e = p ∧ e.1 ∈ S := by
  simp [encodeESet, anyFin_eq_true]

/-- Decode a position predicate on `E.tree` into a vertex set `⊆ Finset.range L.graph.n`. -/
def decodeVSet (P : Pos → Bool) : Finset ℕ :=
  (Finset.univ.filter fun v : Fin L.graph.n => P (E.vertPos v) = true).image Fin.val

/-- Decode a position predicate on `E.tree` into an edge set `⊆ Finset.range L.graph.m`. -/
def decodeESet (P : Pos → Bool) : Finset ℕ :=
  (Finset.univ.filter fun e : Fin L.graph.m => P (E.edgePos e) = true).image Fin.val

theorem decodeVSet_subset (P : Pos → Bool) : E.decodeVSet P ⊆ Finset.range L.graph.n := by
  intro x hx
  simp only [decodeVSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨v, _, rfl⟩ := hx
  exact Finset.mem_range.mpr v.2

theorem decodeESet_subset (P : Pos → Bool) : E.decodeESet P ⊆ Finset.range L.graph.m := by
  intro x hx
  simp only [decodeESet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨e, _, rfl⟩ := hx
  exact Finset.mem_range.mpr e.2

theorem mem_decodeVSet_iff (P : Pos → Bool) (v : Fin L.graph.n) :
    v.1 ∈ E.decodeVSet P ↔ P (E.vertPos v) = true := by
  simp only [decodeVSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu, heq⟩ => Fin.ext heq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩

theorem mem_decodeESet_iff (P : Pos → Bool) (e : Fin L.graph.m) :
    e.1 ∈ E.decodeESet P ↔ P (E.edgePos e) = true := by
  simp only [decodeESet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, hu, heq⟩ => Fin.ext heq ▸ hu, fun he => ⟨e, he, rfl⟩⟩

/-- Encode an `Assignment nV nE` as a Tree MSO variable assignment `Fin (nV + nE) → Pos → Bool`. -/
def encodeAssign {nV nE : ℕ} (A : Assignment nV nE) : Fin (nV + nE) → Pos → Bool :=
  fun i =>
    if h : i.1 < nV then E.encodeVSet (A.vSets ⟨i.1, h⟩)
    else E.encodeESet (A.eSets ⟨i.1 - nV, by omega⟩)

/-- Decode a Tree MSO variable assignment `Fin (nV + nE) → Pos → Bool` into an `Assignment nV nE`. -/
def decodeAssign {nV nE : ℕ} (W : Fin (nV + nE) → Pos → Bool) : Assignment nV nE where
  vSets i := E.decodeVSet (W ⟨i.1, by omega⟩)
  eSets j := E.decodeESet (W ⟨nV + j.1, by omega⟩)

theorem decodeAssign_valid {nV nE : ℕ} (W : Fin (nV + nE) → Pos → Bool) :
    (E.decodeAssign W).Valid L.graph :=
  ⟨fun _ => E.decodeVSet_subset _, fun _ => E.decodeESet_subset _⟩

end ValidTreeEncoding

/-! ## Translating MSO₂ formulas to Tree MSO -/

/-- Variable index map from the four MSO₂ variable sorts into a single `TreeFormula` context of
size `m`. -/
structure VarMap (nv ne nV nE m : ℕ) where
  v : Fin nv → Fin m
  e : Fin ne → Fin m
  V : Fin nV → Fin m
  E : Fin nE → Fin m

namespace VarMap

/-- Initial map for a query formula (`nv = 0`, `ne = 0`) into `nV + nE` tree set variables. -/
def init (nV nE : ℕ) : VarMap 0 0 nV nE (nV + nE) where
  v := Fin.elim0
  e := Fin.elim0
  V i := ⟨i.1, by omega⟩
  E j := ⟨nV + j.1, by omega⟩

/-- Extend by pushing a new vertex variable at index `0`. -/
def pushV {nv ne nV nE m : ℕ} (μ : VarMap nv ne nV nE m) : VarMap (nv + 1) ne nV nE (m + 1) where
  v := Fin.cons 0 (Fin.succ ∘ μ.v)
  e := Fin.succ ∘ μ.e
  V := Fin.succ ∘ μ.V
  E := Fin.succ ∘ μ.E

/-- Extend by pushing a new edge variable at index `0`. -/
def pushE {nv ne nV nE m : ℕ} (μ : VarMap nv ne nV nE m) : VarMap nv (ne + 1) nV nE (m + 1) where
  v := Fin.succ ∘ μ.v
  e := Fin.cons 0 (Fin.succ ∘ μ.e)
  V := Fin.succ ∘ μ.V
  E := Fin.succ ∘ μ.E

/-- Extend by pushing a new vertex-set variable at index `0`. -/
def pushVS {nv ne nV nE m : ℕ} (μ : VarMap nv ne nV nE m) : VarMap nv ne (nV + 1) nE (m + 1) where
  v := Fin.succ ∘ μ.v
  e := Fin.succ ∘ μ.e
  V := Fin.cons 0 (Fin.succ ∘ μ.V)
  E := Fin.succ ∘ μ.E

/-- Extend by pushing a new edge-set variable at index `0`. -/
def pushES {nv ne nV nE m : ℕ} (μ : VarMap nv ne nV nE m) : VarMap nv ne nV (nE + 1) (m + 1) where
  v := Fin.succ ∘ μ.v
  e := Fin.succ ∘ μ.e
  V := Fin.succ ∘ μ.V
  E := Fin.cons 0 (Fin.succ ∘ μ.E)

end VarMap

/-- Translate an MSO₂ formula `φ` into a `TreeFormula` over `Fin (treeAlphabetSize k lv le)`. -/
def translateFormula {lv le : ℕ} (k : ℕ) :
    {nv ne nV nE m : ℕ} → VarMap nv ne nV nE m → Formula lv le nv ne nV nE →
      TreeFormula (treeAlphabetSize k lv le) m
  | _, _, _, _, _, μ, .vEq x y => .sub (μ.v x) (μ.v y)
  | _, _, _, _, _, μ, .eEq e₁ e₂ => .sub (μ.e e₁) (μ.e e₂)
  | _, _, _, _, _, μ, .inc x e => incF k lv le (μ.v x) (μ.e e)
  | _, _, _, _, _, μ, .vLab c x => .labPred (isVertWithLab k lv le c) (μ.v x)
  | _, _, _, _, _, μ, .eLab c e => .labPred (isEdgeWithLab k lv le c) (μ.e e)
  | _, _, _, _, _, μ, .vMem x X => .sub (μ.v x) (μ.V X)
  | _, _, _, _, _, μ, .eMem e Y => .sub (μ.e e) (μ.E Y)
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, _, μ, .neg φ => .neg (translateFormula k μ φ)
  | _, _, _, _, _, μ, .and φ ψ => .and (translateFormula k μ φ) (translateFormula k μ ψ)
  | _, _, _, _, _, μ, .exV φ =>
      .ex (.and (.isSingleton 0)
        (.and (.labPred (isVertCode k lv le) 0) (translateFormula k μ.pushV φ)))
  | _, _, _, _, _, μ, .exE φ =>
      .ex (.and (.isSingleton 0)
        (.and (.labPred (isEdgeCode k lv le) 0) (translateFormula k μ.pushE φ)))
  | _, _, _, _, _, μ, .exVS φ =>
      .ex (.and (.labPred (isVertCode k lv le) 0) (translateFormula k μ.pushVS φ))
  | _, _, _, _, _, μ, .exES φ =>
      .ex (.and (.labPred (isEdgeCode k lv le) 0) (translateFormula k μ.pushES φ))

/-- Translate a query formula `φ : Formula lv le 0 0 nV nE` into a `TreeFormula` with `nV + nE`
free set variables, constraining the first `nV` to `.vert` nodes and the last `nE` to `.edge`
nodes. -/
def translateQuery {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    TreeFormula (treeAlphabetSize k lv le) (nV + nE) :=
  .and
    (TreeFormula.bigAnd ((List.finRange nV).map fun i =>
      .labPred (isVertCode k lv le) ⟨i.1, by omega⟩))
    (.and
      (TreeFormula.bigAnd ((List.finRange nE).map fun j =>
        .labPred (isEdgeCode k lv le) ⟨nV + j.1, by omega⟩))
      (translateFormula k (VarMap.init nV nE) φ))

/-- Deterministic bottom-up tree automaton compiled from an MSO₂ query `φ` and width bound `k`. -/
def queryDTA {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    DTA (Fin (treeAlphabetSize k lv le) × (Fin (nV + nE) → Bool)) :=
  (translateQuery k φ).toDTA

/-- Explicit computable state count of `queryDTA k φ`. -/
def queryNumStates {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : ℕ :=
  (translateQuery k φ).stateCount

theorem queryDTA_numStates {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    (queryDTA k φ).numStates = queryNumStates k φ :=
  TreeFormula.toDTA_numStates (translateQuery k φ)

/-! ## Correspondence proof for `translateFormula` and `translateQuery` -/

/-- Compatibility between an MSO₂ environment `ρ` on `L.graph` and a Tree MSO assignment `W` on
`E.tree` through `μ`. -/
structure EnvCompat {L : LabelledGraph} {lv le k nv ne nV nE m : ℕ}
    (E : ValidTreeEncoding L lv le k) (ρ : Env nv ne nV nE)
    (μ : VarMap nv ne nV nE m) (W : Fin m → Pos → Bool) : Prop where
  valid : ρ.Valid L.graph
  v_compat : ∀ x : Fin nv, IsSingletonAt E.tree (W (μ.v x)) (E.vertPos ⟨ρ.v x, valid.1 x⟩)
  e_compat : ∀ j : Fin ne, IsSingletonAt E.tree (W (μ.e j)) (E.edgePos ⟨ρ.e j, valid.2.1 j⟩)
  V_only : ∀ X : Fin nV, ∀ p, E.tree.ValidPos p → W (μ.V X) p = true →
    HasLabelPred E.tree (isVertCode k lv le) p
  V_mem : ∀ X : Fin nV, ∀ u : Fin L.graph.n, W (μ.V X) (E.vertPos u) = true ↔ u.1 ∈ ρ.V X
  E_only : ∀ Y : Fin nE, ∀ p, E.tree.ValidPos p → W (μ.E Y) p = true →
    HasLabelPred E.tree (isEdgeCode k lv le) p
  E_mem : ∀ Y : Fin nE, ∀ j : Fin L.graph.m, W (μ.E Y) (E.edgePos j) = true ↔ j.1 ∈ ρ.E Y

theorem EnvCompat.pushV {L : LabelledGraph} {lv le k nv ne nV nE m : ℕ}
    {E : ValidTreeEncoding L lv le k} {ρ : Env nv ne nV nE} {μ : VarMap nv ne nV nE m}
    {W : Fin m → Pos → Bool} (hc : EnvCompat E ρ μ W) {u : Fin L.graph.n}
    {S : Pos → Bool} (hS : IsSingletonAt E.tree S (E.vertPos u)) :
    EnvCompat E (ρ.consV u.1) μ.pushV (Fin.cons S W) where
  valid := hc.valid.consV u.2
  v_compat := Fin.cases hS hc.v_compat
  e_compat := hc.e_compat
  V_only := hc.V_only
  V_mem := hc.V_mem
  E_only := hc.E_only
  E_mem := hc.E_mem

theorem EnvCompat.pushE {L : LabelledGraph} {lv le k nv ne nV nE m : ℕ}
    {E : ValidTreeEncoding L lv le k} {ρ : Env nv ne nV nE} {μ : VarMap nv ne nV nE m}
    {W : Fin m → Pos → Bool} (hc : EnvCompat E ρ μ W) {j : Fin L.graph.m}
    {S : Pos → Bool} (hS : IsSingletonAt E.tree S (E.edgePos j)) :
    EnvCompat E (ρ.consE j.1) μ.pushE (Fin.cons S W) where
  valid := hc.valid.consE j.2
  v_compat := hc.v_compat
  e_compat := Fin.cases hS hc.e_compat
  V_only := hc.V_only
  V_mem := hc.V_mem
  E_only := hc.E_only
  E_mem := hc.E_mem

theorem EnvCompat.pushVS {L : LabelledGraph} {lv le k nv ne nV nE m : ℕ}
    {E : ValidTreeEncoding L lv le k} {ρ : Env nv ne nV nE} {μ : VarMap nv ne nV nE m}
    {W : Fin m → Pos → Bool} (hc : EnvCompat E ρ μ W) {A : Finset ℕ}
    (hA : A ⊆ Finset.range L.graph.n) {S : Pos → Bool}
    (hSonly : ∀ p, E.tree.ValidPos p → S p = true → HasLabelPred E.tree (isVertCode k lv le) p)
    (hSmem : ∀ u : Fin L.graph.n, S (E.vertPos u) = true ↔ u.1 ∈ A) :
    EnvCompat E (ρ.consVS A) μ.pushVS (Fin.cons S W) where
  valid := hc.valid.consVS hA
  v_compat := hc.v_compat
  e_compat := hc.e_compat
  V_only := Fin.cases hSonly hc.V_only
  V_mem := Fin.cases hSmem hc.V_mem
  E_only := hc.E_only
  E_mem := hc.E_mem

theorem EnvCompat.pushES {L : LabelledGraph} {lv le k nv ne nV nE m : ℕ}
    {E : ValidTreeEncoding L lv le k} {ρ : Env nv ne nV nE} {μ : VarMap nv ne nV nE m}
    {W : Fin m → Pos → Bool} (hc : EnvCompat E ρ μ W) {A : Finset ℕ}
    (hA : A ⊆ Finset.range L.graph.m) {S : Pos → Bool}
    (hSonly : ∀ p, E.tree.ValidPos p → S p = true → HasLabelPred E.tree (isEdgeCode k lv le) p)
    (hSmem : ∀ j : Fin L.graph.m, S (E.edgePos j) = true ↔ j.1 ∈ A) :
    EnvCompat E (ρ.consES A) μ.pushES (Fin.cons S W) where
  valid := hc.valid.consES hA
  v_compat := hc.v_compat
  e_compat := hc.e_compat
  V_only := hc.V_only
  V_mem := hc.V_mem
  E_only := Fin.cases hSonly hc.E_only
  E_mem := Fin.cases hSmem hc.E_mem

/-- Main structural correspondence: `translateFormula` preserves satisfaction under any compatible
environments `ρ` and `W`. -/
theorem translateFormula_sat_iff {L : LabelledGraph} {lv le k nv ne nV nE m : ℕ}
    (E : ValidTreeEncoding L lv le k) (φ : Formula lv le nv ne nV nE)
    (ρ : Env nv ne nV nE) (μ : VarMap nv ne nV nE m) (W : Fin m → Pos → Bool)
    (hc : EnvCompat E ρ μ W) :
    (translateFormula k μ φ).Sat E.tree W ↔ φ.Sat L ρ := by
  induction φ generalizing m with
  | vEq x y =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_sub_of_isSingletonAt (hc.v_compat x)]
    rw [(hc.v_compat y).2 _ (E.validPos_vertPos _)]
    constructor
    · intro heq; exact congrArg Fin.val (E.vertPos_inj heq)
    · intro heq; exact congrArg E.vertPos (Fin.ext heq)
  | eEq e₁ e₂ =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_sub_of_isSingletonAt (hc.e_compat e₁)]
    rw [(hc.e_compat e₂).2 _ (E.validPos_edgePos _)]
    constructor
    · intro heq; exact congrArg Fin.val (E.edgePos_inj heq)
    · intro heq; exact congrArg E.edgePos (Fin.ext heq)
  | inc x e =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_incF (hc.v_compat x) (hc.e_compat e), ← E.inc_iff]
    exact ⟨fun h => ⟨hc.valid.2.1 e, h⟩, fun ⟨_, h⟩ => h⟩
  | vLab c x =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_labPred_of_isSingletonAt (hc.v_compat x), E.hasVertLab_iff]
  | eLab c e =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_labPred_of_isSingletonAt (hc.e_compat e), E.hasEdgeLab_iff]
  | vMem x X =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_sub_of_isSingletonAt (hc.v_compat x), hc.V_mem X]
  | eMem e Y =>
    simp only [translateFormula, Formula.Sat]
    rw [sat_sub_of_isSingletonAt (hc.e_compat e), hc.E_mem Y]
  | bot => simp [translateFormula, TreeFormula.Sat, Formula.Sat]
  | neg φ ih => simp [translateFormula, TreeFormula.Sat, Formula.Sat, ih ρ μ W hc]
  | and φ ψ ihφ ihψ =>
    simp [translateFormula, TreeFormula.Sat, Formula.Sat, ihφ ρ μ W hc, ihψ ρ μ W hc]
  | exV φ ih =>
    simp only [translateFormula, TreeFormula.Sat, Formula.Sat]
    constructor
    · rintro ⟨S, ⟨p, hp, hS⟩, hlab, hsat⟩
      obtain ⟨a, ha, hva⟩ := hlab p hp ((hS p hp).mpr rfl)
      obtain ⟨u, rfl⟩ := E.vert_surj p a ha hva
      exact ⟨u.1, u.2, (ih (ρ.consV u.1) μ.pushV (Fin.cons S W) (hc.pushV ⟨hp, hS⟩)).mp hsat⟩
    · rintro ⟨u, hu, hsat⟩
      have hsing := isSingletonAt_singletonPred (E.validPos_vertPos ⟨u, hu⟩)
      refine ⟨singletonPred (E.vertPos ⟨u, hu⟩), ⟨E.vertPos ⟨u, hu⟩, hsing.1, hsing.2⟩, ?_, ?_⟩
      · intro p hp hSp
        have hpeq : p = E.vertPos ⟨u, hu⟩ := (hsing.2 p hp).mp hSp
        subst hpeq
        obtain ⟨c, hv, hl, hlab⟩ := E.vert_label ⟨u, hu⟩
        exact ⟨codeVert c ⟨L.vLabel[u]'hv, hl⟩, hlab, isVertCode_codeVert c _⟩
      · exact (ih (ρ.consV u) μ.pushV _ (hc.pushV hsing)).mpr hsat
  | exE φ ih =>
    simp only [translateFormula, TreeFormula.Sat, Formula.Sat]
    constructor
    · rintro ⟨S, ⟨p, hp, hS⟩, hlab, hsat⟩
      obtain ⟨a, ha, hea⟩ := hlab p hp ((hS p hp).mpr rfl)
      obtain ⟨e, rfl⟩ := E.edge_surj p a ha hea
      exact ⟨e.1, e.2, (ih (ρ.consE e.1) μ.pushE (Fin.cons S W) (hc.pushE ⟨hp, hS⟩)).mp hsat⟩
    · rintro ⟨e, he, hsat⟩
      have hsing := isSingletonAt_singletonPred (E.validPos_edgePos ⟨e, he⟩)
      refine ⟨singletonPred (E.edgePos ⟨e, he⟩), ⟨E.edgePos ⟨e, he⟩, hsing.1, hsing.2⟩, ?_, ?_⟩
      · intro p hp hSp
        have hpeq : p = E.edgePos ⟨e, he⟩ := (hsing.2 p hp).mp hSp
        subst hpeq
        obtain ⟨c₁, c₂, he', hl, hlab⟩ := E.edge_label ⟨e, he⟩
        exact ⟨codeEdge c₁ c₂ ⟨L.eLabel[e]'he', hl⟩, hlab, isEdgeCode_codeEdge c₁ c₂ _⟩
      · exact (ih (ρ.consE e) μ.pushE _ (hc.pushE hsing)).mpr hsat
  | exVS φ ih =>
    simp only [translateFormula, TreeFormula.Sat, Formula.Sat]
    constructor
    · rintro ⟨S, hlab, hsat⟩
      refine ⟨E.decodeVSet S, E.decodeVSet_subset S, ?_⟩
      exact (ih _ μ.pushVS _ (hc.pushVS (E.decodeVSet_subset S) hlab
        (fun u => (E.mem_decodeVSet_iff S u).symm))).mp hsat
    · rintro ⟨A, hA, hsat⟩
      have honly : ∀ p, E.tree.ValidPos p → E.encodeVSet A p = true →
          HasLabelPred E.tree (isVertCode k lv le) p := by
        intro p _ hp
        obtain ⟨u, rfl, _⟩ := (E.encodeVSet_eq_true A p).mp hp
        obtain ⟨c, hv, hl, hlab⟩ := E.vert_label u
        exact ⟨codeVert c ⟨L.vLabel[u.1]'hv, hl⟩, hlab, isVertCode_codeVert c _⟩
      have hmem : ∀ u : Fin L.graph.n, E.encodeVSet A (E.vertPos u) = true ↔ u.1 ∈ A := by
        intro u
        rw [E.encodeVSet_eq_true]
        exact ⟨fun ⟨v, heq, hv⟩ => (congrArg Fin.val (E.vertPos_inj heq)) ▸ hv,
          fun hu => ⟨u, rfl, hu⟩⟩
      exact ⟨E.encodeVSet A, honly, (ih _ μ.pushVS _ (hc.pushVS hA honly hmem)).mpr hsat⟩
  | exES φ ih =>
    simp only [translateFormula, TreeFormula.Sat, Formula.Sat]
    constructor
    · rintro ⟨S, hlab, hsat⟩
      refine ⟨E.decodeESet S, E.decodeESet_subset S, ?_⟩
      exact (ih _ μ.pushES _ (hc.pushES (E.decodeESet_subset S) hlab
        (fun j => (E.mem_decodeESet_iff S j).symm))).mp hsat
    · rintro ⟨A, hA, hsat⟩
      have honly : ∀ p, E.tree.ValidPos p → E.encodeESet A p = true →
          HasLabelPred E.tree (isEdgeCode k lv le) p := by
        intro p _ hp
        obtain ⟨j, rfl, _⟩ := (E.encodeESet_eq_true A p).mp hp
        obtain ⟨c₁, c₂, he, hl, hlab⟩ := E.edge_label j
        exact ⟨codeEdge c₁ c₂ ⟨L.eLabel[j.1]'he, hl⟩, hlab, isEdgeCode_codeEdge c₁ c₂ _⟩
      have hmem : ∀ j : Fin L.graph.m, E.encodeESet A (E.edgePos j) = true ↔ j.1 ∈ A := by
        intro j
        rw [E.encodeESet_eq_true]
        exact ⟨fun ⟨e, heq, he⟩ => (congrArg Fin.val (E.edgePos_inj heq)) ▸ he,
          fun hj => ⟨j, rfl, hj⟩⟩
      exact ⟨E.encodeESet A, honly, (ih _ μ.pushES _ (hc.pushES hA honly hmem)).mpr hsat⟩

/-- Forward direction for queries: a satisfying assignment `A` on `L` encodes to a satisfying
assignment of `translateQuery k φ` on `E.tree`. -/
theorem translateQuery_sat_of_satisfies {L : LabelledGraph} {lv le k nV nE : ℕ}
    (E : ValidTreeEncoding L lv le k) {φ : Formula lv le 0 0 nV nE} {A : Assignment nV nE}
    (hA : φ.Satisfies L A) :
    (translateQuery k φ).Sat E.tree (E.encodeAssign A) := by
  have hVonly : ∀ i : Fin nV, ∀ p, E.tree.ValidPos p →
      E.encodeAssign A ⟨i.1, by omega⟩ p = true → HasLabelPred E.tree (isVertCode k lv le) p := by
    intro i p _ hp
    simp only [ValidTreeEncoding.encodeAssign, i.2, ↓reduceDIte, E.encodeVSet_eq_true] at hp
    obtain ⟨u, rfl, _⟩ := hp
    obtain ⟨c, hv, hl, hlab⟩ := E.vert_label u
    exact ⟨codeVert c ⟨L.vLabel[u.1]'hv, hl⟩, hlab, isVertCode_codeVert c _⟩
  have hEonly : ∀ j : Fin nE, ∀ p, E.tree.ValidPos p →
      E.encodeAssign A ⟨nV + j.1, by omega⟩ p = true → HasLabelPred E.tree (isEdgeCode k lv le) p := by
    intro j p _ hp
    simp only [ValidTreeEncoding.encodeAssign, show ¬ nV + j.1 < nV by omega, ↓reduceDIte,
      E.encodeESet_eq_true] at hp
    obtain ⟨e, rfl, _⟩ := hp
    obtain ⟨c₁, c₂, he, hl, hlab⟩ := E.edge_label e
    exact ⟨codeEdge c₁ c₂ ⟨L.eLabel[e.1]'he, hl⟩, hlab, isEdgeCode_codeEdge c₁ c₂ _⟩
  have hcompat : EnvCompat E A.toEnv (VarMap.init nV nE) (E.encodeAssign A) := by
    refine ⟨hA.1.toEnv, fun x => Fin.elim0 x, fun j => Fin.elim0 j, hVonly, ?_, hEonly, ?_⟩
    · intro i u
      simp only [VarMap.init, ValidTreeEncoding.encodeAssign, i.2, ↓reduceDIte,
        E.encodeVSet_eq_true, Assignment.toEnv]
      exact ⟨fun ⟨v, heq, hv⟩ => (congrArg Fin.val (E.vertPos_inj heq)) ▸ hv,
        fun hu => ⟨u, rfl, hu⟩⟩
    · intro j e
      simp only [VarMap.init, ValidTreeEncoding.encodeAssign, show ¬ nV + j.1 < nV by omega,
        ↓reduceDIte, E.encodeESet_eq_true, Assignment.toEnv, Nat.add_sub_cancel_left]
      exact ⟨fun ⟨e', heq, he'⟩ => (congrArg Fin.val (E.edgePos_inj heq)) ▸ he',
        fun he => ⟨e, rfl, he⟩⟩
  unfold translateQuery
  simp only [TreeFormula.Sat, TreeFormula.sat_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨hVonly, hEonly, (translateFormula_sat_iff E φ A.toEnv (VarMap.init nV nE) _ hcompat).mpr hA.2⟩

/-- Backward direction for queries: any satisfying assignment `W` of `translateQuery k φ` on
`E.tree` decodes to a valid satisfying assignment `E.decodeAssign W` of `φ` on `L`. -/
theorem satisfies_decodeAssign_of_translateQuery {L : LabelledGraph} {lv le k nV nE : ℕ}
    (E : ValidTreeEncoding L lv le k) {φ : Formula lv le 0 0 nV nE}
    {W : Fin (nV + nE) → Pos → Bool} (hW : (translateQuery k φ).Sat E.tree W) :
    φ.Satisfies L (E.decodeAssign W) := by
  unfold translateQuery at hW
  simp only [TreeFormula.Sat, TreeFormula.sat_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff] at hW
  obtain ⟨hVonly, hEonly, hsat⟩ := hW
  have hval := E.decodeAssign_valid W
  have hcompat : EnvCompat E (E.decodeAssign W).toEnv (VarMap.init nV nE) W := by
    refine ⟨hval.toEnv, fun x => Fin.elim0 x, fun j => Fin.elim0 j, hVonly, ?_, hEonly, ?_⟩
    · intro i u; exact (E.mem_decodeVSet_iff _ u).symm
    · intro j e; exact (E.mem_decodeESet_iff _ e).symm
  exact ⟨hval, (translateFormula_sat_iff E φ _ (VarMap.init nV nE) W hcompat).mp hsat⟩

/-- Full satisfiability equivalence between MSO₂ on `L` and the compiled DTA `queryDTA k φ` on
`E.tree`. -/
theorem queryDTA_exists_iff {L : LabelledGraph} {lv le k nV nE : ℕ}
    (E : ValidTreeEncoding L lv le k) (φ : Formula lv le 0 0 nV nE) :
    (∃ W : Fin (nV + nE) → Pos → Bool, (queryDTA k φ).accepts (E.tree.tag W) = true) ↔
      ∃ A : Assignment nV nE, φ.Satisfies L A := by
  constructor
  · rintro ⟨W, hacc⟩
    have hsat := (TreeFormula.toDTA_accepts_iff (translateQuery k φ) E.tree W).mp hacc
    exact ⟨E.decodeAssign W, satisfies_decodeAssign_of_translateQuery E hsat⟩
  · rintro ⟨A, hA⟩
    refine ⟨E.encodeAssign A, ?_⟩
    exact (TreeFormula.toDTA_accepts_iff (translateQuery k φ) E.tree _).mpr
      (translateQuery_sat_of_satisfies E hA)

end MinorDecomp.Mso
