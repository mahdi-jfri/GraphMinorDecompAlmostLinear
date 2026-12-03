module

public import MinorDecomp.Dyn.WramTFCompile

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Verified Bytecode Emitters for Tree-MSO Graph Macros

Defines the `TaggedTF` constructors matching `ownerBagF`, `bagAliveF`, `incF`, and `.col c x`
(`GraphTree.lean` and `WitnessAutomaton.lean`), proves exact `toTreeFormula`
and `Valid` correspondence, and verifies the deterministic Word-RAM bytecode emitters:
* `emit1`, `emit2`, `emit3`, `emit4` (push 1..4 words to a flat bytecode buffer in `O(1)`);
* `emitOwnerBag` (`O(1)`): emits `(tfOwnerBag h z).encode`;
* `emitBagAlive` (`O(1)`): emits `(tfBagAlive c h₁ h₂).encode`;
* `emitInc` (`O(ℓ + 1)`): emits `(tfInc ℓ x y).encode`;
* `emitCol` (`O(2^numColors + 1)`): emits `(tfCol numColors c x).encode`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Pure `TaggedTF` Macros and Exact `GraphTree` Correspondence -/

section TaggedTFMacros

namespace TaggedTF

def top {n : ℕ} : TaggedTF n := .neg .bot
def or {n : ℕ} (φ ψ : TaggedTF n) : TaggedTF n := .neg (.and (.neg φ) (.neg ψ))
def imp {n : ℕ} (φ ψ : TaggedTF n) : TaggedTF n := or (.neg φ) ψ
def all {n : ℕ} (φ : TaggedTF (n + 1)) : TaggedTF n := .neg (.ex (.neg φ))

def bigOr {n : ℕ} : List (TaggedTF n) → TaggedTF n
  | [] => .bot
  | φ :: fs => or φ (bigOr fs)

/-- `TaggedTF` version of `ownerBagF ℓ lv 1 h z` (`GraphTree.lean`). -/
def ownerBag {n : ℕ} (h z : Fin n) : TaggedTF n :=
  .and (.labPred 0 0 h)
    (.and (.labPred 8 0 z)
      (.ex (.and (.leftChild h.succ 0)
        (all
          (imp (.sub 1 0)
            (imp
              (all (all
                (imp
                  (.and (.sub 1 2) (.and (.labPred 8 0 1) (.leftChild 1 0)))
                  (.sub 0 2))))
              (.sub z.succ.succ 0)))))))

/-- `TaggedTF` version of `bagAliveF ℓ lv 1 c h₁ h₂` (`GraphTree.lean`). -/
def bagAlive {n : ℕ} (c : ℕ) (h₁ h₂ : Fin n) : TaggedTF n :=
  .and (.labPred 0 0 h₁)
    (.and (.labPred 1 (3 ^ c) h₂)
      (.ex (.and (.rightChild h₁.succ 0)
        (all
          (imp (.sub 1 0)
            (imp
              (all (all
                (imp
                  (.and (.sub 1 2)
                    (or
                      (.and (.labPred 2 0 1) (or (.leftChild 1 0) (.rightChild 1 0)))
                      (.and (.labPred 1 (3 ^ c) 1) (.rightChild 1 0))))
                  (.sub 0 2))))
              (.sub h₂.succ.succ 0)))))))

/-- Single colour-`c` disjunct of `incF` (`GraphTree.lean`). -/
def incBranch {n : ℕ} (c : ℕ) (x y : Fin n) : TaggedTF n :=
  .and (.labPred 5 c x)
    (.and (.labPred 7 c y)
      (.ex (.and (.isSingleton 0)
        (.ex (.and (.isSingleton 0)
          (.and (ownerBag 1 x.succ.succ)
            (.and (ownerBag 0 y.succ.succ)
              (or (.sub 1 0) (bagAlive c 1 0)))))))))

/-- `TaggedTF` version of `incF ℓ lv 1 x y` (`GraphTree.lean`). -/
def inc (ℓ : ℕ) {n : ℕ} (x y : Fin n) : TaggedTF n :=
  bigOr ((List.finRange (ℓ + 1)).map fun c => incBranch c.1 x y)

/-- `TaggedTF` version of `translateFormula ℓ μ (.col c x)` (`WitnessAutomaton.lean`). -/
def col (numColors : ℕ) (c : Fin numColors) {n : ℕ} (x : Fin n) : TaggedTF n :=
  bigOr ((List.finRange (2 ^ numColors)).filterMap fun lbl =>
    if lbl.1.testBit c.1 then some (.labPred 6 lbl.1 x) else none)

lemma toTreeFormula_top (ℓ lv n : ℕ) : (top (n := n)).toTreeFormula ℓ lv = TreeFormula.top := rfl
lemma toTreeFormula_or (ℓ lv : ℕ) {n : ℕ} (φ ψ : TaggedTF n) :
    (or φ ψ).toTreeFormula ℓ lv = TreeFormula.or (φ.toTreeFormula ℓ lv) (ψ.toTreeFormula ℓ lv) := rfl
lemma toTreeFormula_imp (ℓ lv : ℕ) {n : ℕ} (φ ψ : TaggedTF n) :
    (imp φ ψ).toTreeFormula ℓ lv = TreeFormula.imp (φ.toTreeFormula ℓ lv) (ψ.toTreeFormula ℓ lv) := rfl
lemma toTreeFormula_all (ℓ lv : ℕ) {n : ℕ} (φ : TaggedTF (n + 1)) :
    (all φ).toTreeFormula ℓ lv = TreeFormula.all (φ.toTreeFormula ℓ lv) := rfl

lemma toTreeFormula_bigOr (ℓ lv : ℕ) {n : ℕ} (fs : List (TaggedTF n)) :
    (bigOr fs).toTreeFormula ℓ lv = TreeFormula.bigOr (fs.map fun f => f.toTreeFormula ℓ lv) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [bigOr, TreeFormula.bigOr, toTreeFormula_or, ih]

lemma toTreeFormula_ownerBag (ℓ lv : ℕ) {n : ℕ} (h z : Fin n) :
    (ownerBag h z).toTreeFormula ℓ lv = ownerBagF ℓ lv 1 h z := by
  simp only [ownerBag, ownerBagF, toTreeFormula, toTreeFormula_all, toTreeFormula_imp,
    predOfTag_eq_isBagCode, predOfTag_eq_isAttachCode]

lemma toTreeFormula_bagAlive (ℓ lv : ℕ) (c : Fin (ℓ + 1)) {n : ℕ} (h₁ h₂ : Fin n) :
    (bagAlive c.1 h₁ h₂).toTreeFormula ℓ lv = bagAliveF ℓ lv 1 c h₁ h₂ := by
  simp only [bagAlive, bagAliveF, toTreeFormula, toTreeFormula_all, toTreeFormula_imp, toTreeFormula_or,
    predOfTag_eq_isBagCode, predOfTag_eq_isBagInheritedCode, predOfTag_eq_isGlueCode]

lemma toTreeFormula_inc (ℓ lv : ℕ) {n : ℕ} (x y : Fin n) :
    (inc ℓ x y).toTreeFormula ℓ lv = incF ℓ lv 1 x y := by
  simp only [inc, incF, toTreeFormula_bigOr, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, incBranch, toTreeFormula, toTreeFormula_or,
    predOfTag_eq_isVertWithColor, predOfTag_eq_isEdgeWithColor,
    toTreeFormula_ownerBag, toTreeFormula_bagAlive]

lemma valid_or {ℓ lv n : ℕ} {φ ψ : TaggedTF n} (h1 : φ.Valid ℓ lv) (h2 : ψ.Valid ℓ lv) :
    (or φ ψ).Valid ℓ lv := ⟨h1, h2⟩

lemma valid_bigOr {ℓ lv n : ℕ} (hlv : 0 < lv) {fs : List (TaggedTF n)}
    (hfs : ∀ f ∈ fs, f.Valid ℓ lv) : (bigOr fs).Valid ℓ lv := by
  induction fs with
  | nil => exact hlv
  | cons f fs ih =>
    exact valid_or (hfs f List.mem_cons_self) (ih fun g hg => hfs g (List.mem_cons_of_mem _ hg))

lemma valid_ownerBag {ℓ lv n : ℕ} (hlv : 0 < lv) (h z : Fin n) : (ownerBag h z).Valid ℓ lv := by
  simp [ownerBag, all, imp, or, Valid, hlv]

lemma valid_bagAlive {ℓ lv n : ℕ} (hlv : 0 < lv) (c : ℕ) (h₁ h₂ : Fin n) :
    (bagAlive c h₁ h₂).Valid ℓ lv := by
  have h3pos : 0 < 3 ^ c := Nat.pow_pos (by decide : 0 < 3)
  simp [bagAlive, all, imp, or, Valid, hlv, h3pos]

lemma valid_inc {ℓ lv n : ℕ} (hlv : 0 < lv) (x y : Fin n) : (inc ℓ x y).Valid ℓ lv := by
  apply valid_bigOr hlv
  intro f hf
  rcases List.mem_map.mp hf with ⟨c, _, rfl⟩
  have hc : c.1 ≤ ℓ := Nat.lt_succ_iff.mp c.2
  exact ⟨⟨hlv, by wr_omega, fun _ => hc⟩, ⟨hlv, by wr_omega, by wr_omega⟩, hlv, hlv,
    valid_ownerBag hlv _ _, valid_ownerBag hlv _ _, hlv, valid_bagAlive hlv c.1 _ _⟩

lemma valid_col {ℓ numColors n : ℕ} (c : Fin numColors) (x : Fin n) :
    (col numColors c x).Valid ℓ (2 ^ numColors) := by
  have hlv : 0 < 2 ^ numColors := Nat.two_pow_pos numColors
  apply valid_bigOr hlv
  intro f hf
  rcases List.mem_filterMap.mp hf with ⟨lbl, _, hopt⟩
  split_ifs at hopt
  cases hopt; exact ⟨hlv, by wr_omega, by wr_omega⟩

lemma encode_or {n : ℕ} (φ ψ : TaggedTF n) :
    (or φ ψ).encode = [6, 7, 6] ++ φ.encode ++ [6] ++ ψ.encode := by
  simp [or, encode]

lemma encode_imp {n : ℕ} (φ ψ : TaggedTF n) :
    (imp φ ψ).encode = [6, 7, 6, 6] ++ φ.encode ++ [6] ++ ψ.encode := by
  simp [imp, or, encode]

lemma encode_all {n : ℕ} (φ : TaggedTF (n + 1)) :
    (all φ).encode = [6, 8, 6] ++ φ.encode := by
  simp [all, encode]

/-- Exact fixed 57-word bytecode of `ownerBag h z`. -/
lemma encode_ownerBag {n : ℕ} (h z : Fin n) :
    (ownerBag h z).encode =
      [7, 2, 0, 0, h.1, 7, 2, 8, 0, z.1, 8, 7, 4, h.1 + 1, 0,
       6, 8, 6, 6, 7, 6, 6, 1, 1, 0, 6, 6, 7, 6, 6,
       6, 8, 6, 6, 8, 6, 6, 7, 6, 6,
       7, 1, 1, 2, 7, 2, 8, 0, 1, 4, 1, 0,
       6, 1, 0, 2, 6, 1, z.1 + 2, 0] := by
  simp [ownerBag, encode_all, encode_imp, encode]

/-- Exact fixed 81-word bytecode of `bagAlive c h₁ h₂`. -/
lemma encode_bagAlive {n : ℕ} (c : ℕ) (h₁ h₂ : Fin n) :
    (bagAlive c h₁ h₂).encode =
      [7, 2, 0, 0, h₁.1, 7, 2, 1, 3 ^ c, h₂.1, 8, 7, 5, h₁.1 + 1, 0,
       6, 8, 6, 6, 7, 6, 6, 1, 1, 0, 6, 6, 7, 6, 6,
       6, 8, 6, 6, 8, 6, 6, 7, 6, 6,
       7, 1, 1, 2, 6, 7, 6,
       7, 2, 2, 0, 1, 6, 7, 6, 4, 1, 0, 6, 5, 1, 0,
       6, 7, 2, 1, 3 ^ c, 1, 5, 1, 0,
       6, 1, 0, 2, 6, 1, h₂.1 + 2, 0] := by
  simp [bagAlive, encode_all, encode_imp, encode_or, encode]

end TaggedTF

end TaggedTFMacros

/-! ## Section 2: Constant-Time Buffer Push Helpers (`emit1`..`emit4`) -/

section WramEmitHelpers

lemma block_split_add (p a b : ℕ) :
    Assn.block p (a + b) = Assn.block p a * Assn.block (p + a) b :=
  Assn.block_add p a b

private lemma block_one_pts (p : ℕ) : Assn.block p 1 = ⨆ v : ℕ, (p ↦ v) := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · match l, hl with
      | [v], _ =>
        simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul, Assn.list_cons,
          Assn.list_nil, mul_one]
        exact le_iSup (fun v' => (p ↦ v')) v
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

private lemma block_two_pts (p : ℕ) :
    Assn.block p 2 = ⨆ a : ℕ, ⨆ b : ℕ, (p ↦ a) * ((p + 1) ↦ b) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Assn.block_add, block_one_pts, block_one_pts]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  exact iSup_comm

private lemma block_three_pts (p : ℕ) :
    Assn.block p 3 = ⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, (p ↦ a) * ((p + 1) ↦ b) * ((p + 2) ↦ c) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Assn.block_add, block_two_pts, block_one_pts]
  simp only [Assn.iSup_mul, Assn.mul_iSup]
  rw [iSup_comm]; apply iSup_congr; intro a; exact iSup_comm

/-- Push 1 word `a` at `pBuf + pre.length`. -/
wram_def emit1 (pBuf, pos, a) {
  mem[pBuf + pos] := a
  return pos + 1
}

def emit1Spec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (pre, a, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a] ∧ pBuf + pre.length + 1 + r + 16 < 2 ^ ws ∧ a < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (1 + r)
  post := fun (pre, a, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a] ∧ pos1 = pre.length + 1⌝ *
      Assn.list pBuf (pre ++ [a]) * Assn.block (pBuf + (pre ++ [a]).length) r

theorem emit1_meets {ws : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some emit1) :
    Meets ws prog f ((emit1Spec ws).withCost fun _ _ => 25) := by
  sep_enter ⟨pre, a, r⟩ with hws ha
  sep_apply (block_split_add (pBuf + pre.length) 1 r)
  sep_apply (block_one_pts (pBuf + pre.length))
  sep_words
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- mem[pBuf + pos] := a
  sep_apply (show Assn.list pBuf pre * ((pBuf + pre.length) ↦ a) = Assn.list pBuf (pre ++ [a]) by
    rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
  sep_apply (show Assn.block (pBuf + pre.length + 1) r = Assn.block (pBuf + (pre ++ [a]).length) r by
    simp [Nat.add_assoc])
  sep_step -- return pos + 1

/-- Push 2 words `[a, b]` at `pBuf + pre.length`. -/
wram_def emit2 (pBuf, pos, a, b) {
  mem[pBuf + pos] := a
  mem[pBuf + pos + 1] := b
  return pos + 2
}

def emit2Spec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, a, b, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a, b] ∧ pBuf + pre.length + 2 + r + 16 < 2 ^ ws ∧
        a < 2 ^ ws ∧ b < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (2 + r)
  post := fun (pre, a, b, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a, b] ∧ pos1 = pre.length + 2⌝ *
      Assn.list pBuf (pre ++ [a, b]) * Assn.block (pBuf + (pre ++ [a, b]).length) r

theorem emit2_meets {ws : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some emit2) :
    Meets ws prog f ((emit2Spec ws).withCost fun _ _ => 35) := by
  sep_enter ⟨pre, a, b, r⟩ with hws ha hb
  sep_apply (block_split_add (pBuf + pre.length) 2 r)
  sep_apply (block_two_pts (pBuf + pre.length))
  sep_words
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  sep_step -- a
  sep_step -- b
  sep_apply (show Assn.list pBuf pre * ((pBuf + pre.length) ↦ a) * ((pBuf + pre.length + 1) ↦ b) =
      Assn.list pBuf (pre ++ [a, b]) by
    rw [Assn.list_append, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc])
  sep_apply (show Assn.block (pBuf + pre.length + 2) r = Assn.block (pBuf + (pre ++ [a, b]).length) r by
    simp [Nat.add_assoc])
  sep_step -- return pos + 2

/-- Push 3 words `[a, b, c]` at `pBuf + pre.length`. -/
wram_def emit3 (pBuf, pos, a, b, c) {
  mem[pBuf + pos] := a
  mem[pBuf + pos + 1] := b
  mem[pBuf + pos + 2] := c
  return pos + 3
}

def emit3Spec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, a, b, c, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a, b, c] ∧ pBuf + pre.length + 3 + r + 16 < 2 ^ ws ∧
        a < 2 ^ ws ∧ b < 2 ^ ws ∧ c < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (3 + r)
  post := fun (pre, a, b, c, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a, b, c] ∧ pos1 = pre.length + 3⌝ *
      Assn.list pBuf (pre ++ [a, b, c]) * Assn.block (pBuf + (pre ++ [a, b, c]).length) r

theorem emit3_meets {ws : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some emit3) :
    Meets ws prog f ((emit3Spec ws).withCost fun _ _ => 45) := by
  sep_enter ⟨pre, a, b, c, r⟩ with hws ha hb hc
  sep_apply (block_split_add (pBuf + pre.length) 3 r)
  sep_apply (block_three_pts (pBuf + pre.length))
  sep_words
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  sep_step -- a
  sep_step -- b
  sep_step -- c
  sep_apply (show Assn.list pBuf pre *
      ((pBuf + pre.length) ↦ a) * ((pBuf + pre.length + 1) ↦ b) * ((pBuf + pre.length + 2) ↦ c) =
      Assn.list pBuf (pre ++ [a, b, c]) by
    rw [Assn.list_append, Assn.list_cons, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one]
    simp only [Nat.add_assoc]; ac_rfl)
  sep_apply (show Assn.block (pBuf + pre.length + 3) r = Assn.block (pBuf + (pre ++ [a, b, c]).length) r by
    simp [Nat.add_assoc])
  sep_step -- return pos + 3

/-- Push 4 words `[a, b, c, d]` at `pBuf + pre.length`. -/
wram_def emit4 (pBuf, pos, a, b, c, d) {
  mem[pBuf + pos] := a
  mem[pBuf + pos + 1] := b
  mem[pBuf + pos + 2] := c
  mem[pBuf + pos + 3] := d
  return pos + 4
}

def emit4Spec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, a, b, c, d, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a, b, c, d] ∧ pBuf + pre.length + 4 + r + 16 < 2 ^ ws ∧
        a < 2 ^ ws ∧ b < 2 ^ ws ∧ c < 2 ^ ws ∧ d < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (4 + r)
  post := fun (pre, a, b, c, d, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, a, b, c, d] ∧ pos1 = pre.length + 4⌝ *
      Assn.list pBuf (pre ++ [a, b, c, d]) * Assn.block (pBuf + (pre ++ [a, b, c, d]).length) r

theorem emit4_meets {ws : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some emit4) :
    Meets ws prog f ((emit4Spec ws).withCost fun _ _ => 55) := by
  sep_enter ⟨pre, a, b, c, d, r⟩ with hws ha hb hc hd
  sep_apply (block_split_add (pBuf + pre.length) 4 r)
  sep_apply (block_four_pts (pBuf + pre.length))
  sep_words
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  have h4 : 4 < 2 ^ ws := by wr_omega
  sep_step -- a
  sep_step -- b
  sep_step -- c
  sep_step -- d
  sep_apply (show Assn.list pBuf pre *
      ((pBuf + pre.length) ↦ a) * ((pBuf + pre.length + 1) ↦ b) *
      ((pBuf + pre.length + 2) ↦ c) * ((pBuf + pre.length + 3) ↦ d) =
      Assn.list pBuf (pre ++ [a, b, c, d]) by
    rw [Assn.list_append, list_four_eq]; ac_rfl)
  sep_apply (show Assn.block (pBuf + pre.length + 4) r =
      Assn.block (pBuf + (pre ++ [a, b, c, d]).length) r by
    simp [Nat.add_assoc])
  sep_step -- return pos + 4

end WramEmitHelpers

/-! ## Section 3: Verified Emitters for `ownerBag`, `bagAlive`, `inc`, and `col` -/

section WramMacroEmitters

def obEncA (h z : ℕ) : List ℕ :=
  [7, 2, 0, 0, h, 7, 2, 8, 0, z, 8, 7, 4, h + 1, 0, 6, 8, 6, 6, 7,
   6, 6, 1, 1, 0, 6, 6, 7, 6, 6, 6, 8]

def obEncB (z : ℕ) : List ℕ :=
  [6, 6, 8, 6, 6, 7, 6, 6, 7, 1, 1, 2, 7, 2, 8, 0, 1, 4, 1, 0,
   6, 1, 0, 2, 6, 1, z + 2, 0]

private lemma encode_ownerBag_eq_AB {n : ℕ} (h z : Fin n) :
    (TaggedTF.ownerBag h z).encode = obEncA h.1 z.1 ++ obEncB z.1 := by
  rw [TaggedTF.encode_ownerBag]; rfl

wram_def emitOwnerBagA (e4 : ℕ) (pBuf, pos, h, z) {
  pos := e4(pBuf, pos, 7, 2, 0, 0)
  pos := e4(pBuf, pos, h, 7, 2, 8)
  pos := e4(pBuf, pos, 0, z, 8, 7)
  pos := e4(pBuf, pos, 4, h + 1, 0, 6)
  pos := e4(pBuf, pos, 8, 6, 6, 7)
  pos := e4(pBuf, pos, 6, 6, 1, 1)
  pos := e4(pBuf, pos, 0, 6, 6, 7)
  pos := e4(pBuf, pos, 6, 6, 6, 8)
  return pos
}

wram_def emitOwnerBagB (e4 : ℕ) (pBuf, pos, z) {
  pos := e4(pBuf, pos, 6, 6, 8, 6)
  pos := e4(pBuf, pos, 6, 7, 6, 6)
  pos := e4(pBuf, pos, 7, 1, 1, 2)
  pos := e4(pBuf, pos, 7, 2, 8, 0)
  pos := e4(pBuf, pos, 1, 4, 1, 0)
  pos := e4(pBuf, pos, 6, 1, 0, 2)
  pos := e4(pBuf, pos, 6, 1, z + 2, 0)
  return pos
}

/-- Emits the exact 60-word bytecode of `TaggedTF.ownerBag h z`. -/
wram_def emitOwnerBag (obA obB : ℕ) (pBuf, pos, h, z) {
  pos := obA(pBuf, pos, h, z)
  pos := obB(pBuf, pos, z)
  return pos
}

def emitOwnerBagASpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, h, z, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, h, z] ∧
        pBuf + pre.length + 32 + r + 24 < 2 ^ ws ∧ h + 4 < 2 ^ ws ∧ z + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (32 + r)
  post := fun (pre, h, z, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, h, z] ∧ pos1 = pre.length + 32⌝ *
      Assn.list pBuf (pre ++ obEncA h z) * Assn.block (pBuf + (pre ++ obEncA h z).length) r

def emitOwnerBagBSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (pre, z, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, z] ∧ pBuf + pre.length + 28 + r + 24 < 2 ^ ws ∧ z + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (28 + r)
  post := fun (pre, z, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, z] ∧ pos1 = pre.length + 28⌝ *
      Assn.list pBuf (pre ++ obEncB z) * Assn.block (pBuf + (pre ++ obEncB z).length) r

def emitOwnerBagSpec (ws : ℕ) : Spec (Σ n : ℕ, List ℕ × Fin n × Fin n × ℕ) where
  pre := fun ⟨_, pre, h, z, r⟩ args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, h.1, z.1] ∧
        pBuf + pre.length + (TaggedTF.ownerBag h z).encode.length + r + 32 < 2 ^ ws ∧
        h.1 + 4 < 2 ^ ws ∧ z.1 + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) ((TaggedTF.ownerBag h z).encode.length + r)
  post := fun ⟨_, pre, h, z, r⟩ args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, h.1, z.1] ∧
        pos1 = pre.length + (TaggedTF.ownerBag h z).encode.length⌝ *
      Assn.list pBuf (pre ++ (TaggedTF.ownerBag h z).encode) *
      Assn.block (pBuf + (pre ++ (TaggedTF.ownerBag h z).encode).length) r

theorem emitOwnerBagA_meets {ws : ℕ} {prog : Program} {f e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitOwnerBagA e4))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitOwnerBagASpec ws).withCost fun _ _ => 550) := by
  sep_enter ⟨pre, h, z, r⟩ with hws hh hz
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have htk : ∀ k ≤ 32, (pre ++ (obEncA h z).take k).length = pre.length + k := by
    intro k hk; simp [obEncA, hk]
  have step4 : ∀ (k k2 a b c d : ℕ),
      (obEncA h z).take k ++ [a, b, c, d] = (obEncA h z).take k2 →
      ∀ (rem1 rem2 : ℕ), rem1 = 4 + rem2 →
        Assn.list pBuf ((pre ++ (obEncA h z).take k) ++ [a, b, c, d]) *
          Assn.block (pBuf + ((pre ++ (obEncA h z).take k) ++ [a, b, c, d]).length) rem1 =
        Assn.list pBuf (pre ++ (obEncA h z).take k2) *
          Assn.block (pBuf + (pre ++ (obEncA h z).take k2).length) (4 + rem2) := by
    intro k k2 a b c d heq rem1 rem2 hrem; rw [List.append_assoc, heq, hrem]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ (obEncA h z).take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (32 + r) =
      Assn.block (pBuf + (pre ++ (obEncA h z).take 0).length) (4 + (28 + r)) by simp; congr 1; wr_omega)
  have _ := htk 0 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 0, 7, 2, 0, 0, 28 + r)
  sep_apply (step4 0 4 7 2 0 0 rfl (28 + r) (24 + r) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 4, h, 7, 2, 8, 24 + r)
  sep_apply (step4 4 8 h 7 2 8 rfl (24 + r) (20 + r) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 8, 0, z, 8, 7, 20 + r)
  sep_apply (step4 8 12 0 z 8 7 rfl (20 + r) (16 + r) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 12, 4, h + 1, 0, 6, 16 + r)
  sep_apply (step4 12 16 4 (h + 1) 0 6 rfl (16 + r) (12 + r) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 16, 8, 6, 6, 7, 12 + r)
  sep_apply (step4 16 20 8 6 6 7 rfl (12 + r) (8 + r) (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 20, 6, 6, 1, 1, 8 + r)
  sep_apply (step4 20 24 6 6 1 1 rfl (8 + r) (4 + r) (by wr_omega))
  have _ := htk 24 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 24, 0, 6, 6, 7, 4 + r)
  sep_apply (step4 24 28 0 6 6 7 rfl (4 + r) r (by wr_omega))
  have _ := htk 28 (by wr_omega); sep_step from (pre ++ (obEncA h z).take 28, 6, 6, 6, 8, r)
  have hend : (pre ++ (obEncA h z).take 28) ++ [6, 6, 6, 8] = pre ++ obEncA h z := by
    rw [List.append_assoc]; rfl
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

theorem emitOwnerBagB_meets {ws : ℕ} {prog : Program} {f e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitOwnerBagB e4))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitOwnerBagBSpec ws).withCost fun _ _ => 500) := by
  sep_enter ⟨pre, z, r⟩ with hws hz
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have htk : ∀ k ≤ 28, (pre ++ (obEncB z).take k).length = pre.length + k := by
    intro k hk; simp [obEncB, hk]
  have step4 : ∀ (k k2 a b c d : ℕ),
      (obEncB z).take k ++ [a, b, c, d] = (obEncB z).take k2 →
      ∀ (rem1 rem2 : ℕ), rem1 = 4 + rem2 →
        Assn.list pBuf ((pre ++ (obEncB z).take k) ++ [a, b, c, d]) *
          Assn.block (pBuf + ((pre ++ (obEncB z).take k) ++ [a, b, c, d]).length) rem1 =
        Assn.list pBuf (pre ++ (obEncB z).take k2) *
          Assn.block (pBuf + (pre ++ (obEncB z).take k2).length) (4 + rem2) := by
    intro k k2 a b c d heq rem1 rem2 hrem; rw [List.append_assoc, heq, hrem]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ (obEncB z).take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (28 + r) =
      Assn.block (pBuf + (pre ++ (obEncB z).take 0).length) (4 + (24 + r)) by simp; congr 1; wr_omega)
  have _ := htk 0 (by wr_omega); sep_step from (pre ++ (obEncB z).take 0, 6, 6, 8, 6, 24 + r)
  sep_apply (step4 0 4 6 6 8 6 rfl (24 + r) (20 + r) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (pre ++ (obEncB z).take 4, 6, 7, 6, 6, 20 + r)
  sep_apply (step4 4 8 6 7 6 6 rfl (20 + r) (16 + r) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (pre ++ (obEncB z).take 8, 7, 1, 1, 2, 16 + r)
  sep_apply (step4 8 12 7 1 1 2 rfl (16 + r) (12 + r) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (pre ++ (obEncB z).take 12, 7, 2, 8, 0, 12 + r)
  sep_apply (step4 12 16 7 2 8 0 rfl (12 + r) (8 + r) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (pre ++ (obEncB z).take 16, 1, 4, 1, 0, 8 + r)
  sep_apply (step4 16 20 1 4 1 0 rfl (8 + r) (4 + r) (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (pre ++ (obEncB z).take 20, 6, 1, 0, 2, 4 + r)
  sep_apply (step4 20 24 6 1 0 2 rfl (4 + r) r (by wr_omega))
  have _ := htk 24 (by wr_omega); sep_step from (pre ++ (obEncB z).take 24, 6, 1, z + 2, 0, r)
  have hend : (pre ++ (obEncB z).take 24) ++ [6, 1, z + 2, 0] = pre ++ obEncB z := by
    rw [List.append_assoc]; rfl
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

theorem emitOwnerBag_meets {ws : ℕ} {prog : Program} {f obA obB : ℕ}
    (hp_proc : prog.procs[f]? = some (emitOwnerBag obA obB))
    (hA : Meets ws prog obA ((emitOwnerBagASpec ws).withCost fun _ _ => 550))
    (hB : Meets ws prog obB ((emitOwnerBagBSpec ws).withCost fun _ _ => 500)) :
    Meets ws prog f ((emitOwnerBagSpec ws).withCost fun _ _ => 1100) := by
  sep_enter ⟨n, pre, h, z, r⟩ with hws hh hz
  sep_words
  have hlen60 : (TaggedTF.ownerBag h z).encode.length = 60 := by
    rw [encode_ownerBag_eq_AB]; rfl
  have hlenA : (pre ++ obEncA h.1 z.1).length = pre.length + 32 := by simp [obEncA]
  sep_apply (show Assn.block (pBuf + pre.length) ((TaggedTF.ownerBag h z).encode.length + r) =
      Assn.block (pBuf + pre.length) (32 + (28 + r)) by rw [hlen60]; congr 1; wr_omega)
  sep_step from (pre, h.1, z.1, 28 + r)
  sep_step from (pre ++ obEncA h.1 z.1, z.1, r)
  have hcat : (pre ++ obEncA h.1 z.1) ++ obEncB z.1 = pre ++ (TaggedTF.ownerBag h z).encode := by
    rw [encode_ownerBag_eq_AB, List.append_assoc]
  sep_apply (congrArg (Assn.list pBuf) hcat)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hcat)
  sep_step

def baEncA (pow3c h₁ h₂ : ℕ) : List ℕ :=
  [7, 2, 0, 0, h₁, 7, 2, 1, pow3c, h₂, 8, 7, 5, h₁ + 1, 0, 6,
   8, 6, 6, 7, 6, 6, 1, 1, 0, 6, 6, 7]

def baEncB : List ℕ :=
  [6, 6, 6, 8, 6, 6, 8, 6, 6, 7, 6, 6, 7, 1, 1, 2, 6, 7, 6, 7,
   2, 2, 0, 1, 6, 7, 6, 4]

def baEncC (pow3c h₂ : ℕ) : List ℕ :=
  [1, 0, 6, 5, 1, 0, 6, 7, 2, 1, pow3c, 1, 5, 1, 0, 6, 1, 0, 2, 6, 1, h₂ + 2, 0]

private lemma encode_bagAlive_eq_ABC {n : ℕ} (c : ℕ) (h₁ h₂ : Fin n) :
    (TaggedTF.bagAlive c h₁ h₂).encode = baEncA (3 ^ c) h₁.1 h₂.1 ++ baEncB ++ baEncC (3 ^ c) h₂.1 := by
  rw [TaggedTF.encode_bagAlive]; rfl

wram_def emitBagAliveA (e4 : ℕ) (pBuf, pos, pow3c, h1, h2) {
  pos := e4(pBuf, pos, 7, 2, 0, 0)
  pos := e4(pBuf, pos, h1, 7, 2, 1)
  pos := e4(pBuf, pos, pow3c, h2, 8, 7)
  pos := e4(pBuf, pos, 5, h1 + 1, 0, 6)
  pos := e4(pBuf, pos, 8, 6, 6, 7)
  pos := e4(pBuf, pos, 6, 6, 1, 1)
  pos := e4(pBuf, pos, 0, 6, 6, 7)
  return pos
}

wram_def emitBagAliveB (e4 : ℕ) (pBuf, pos) {
  pos := e4(pBuf, pos, 6, 6, 6, 8)
  pos := e4(pBuf, pos, 6, 6, 8, 6)
  pos := e4(pBuf, pos, 6, 7, 6, 6)
  pos := e4(pBuf, pos, 7, 1, 1, 2)
  pos := e4(pBuf, pos, 6, 7, 6, 7)
  pos := e4(pBuf, pos, 2, 2, 0, 1)
  pos := e4(pBuf, pos, 6, 7, 6, 4)
  return pos
}

wram_def emitBagAliveC (e3 e4 : ℕ) (pBuf, pos, pow3c, h2) {
  pos := e4(pBuf, pos, 1, 0, 6, 5)
  pos := e4(pBuf, pos, 1, 0, 6, 7)
  pos := e4(pBuf, pos, 2, 1, pow3c, 1)
  pos := e4(pBuf, pos, 5, 1, 0, 6)
  pos := e4(pBuf, pos, 1, 0, 2, 6)
  pos := e3(pBuf, pos, 1, h2 + 2, 0)
  return pos
}

/-- Emits the exact 79-word bytecode of `TaggedTF.bagAlive c h₁ h₂` (given `pow3c = 3^c`). -/
wram_def emitBagAlive (baA baB baC : ℕ) (pBuf, pos, pow3c, h1, h2) {
  pos := baA(pBuf, pos, pow3c, h1, h2)
  pos := baB(pBuf, pos)
  pos := baC(pBuf, pos, pow3c, h2)
  return pos
}

def emitBagAliveASpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, pow3c, h₁, h₂, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, pow3c, h₁, h₂] ∧
        pBuf + pre.length + 28 + r + 24 < 2 ^ ws ∧ pow3c < 2 ^ ws ∧
        h₁ + 4 < 2 ^ ws ∧ h₂ + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (28 + r)
  post := fun (pre, pow3c, h₁, h₂, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, pow3c, h₁, h₂] ∧ pos1 = pre.length + 28⌝ *
      Assn.list pBuf (pre ++ baEncA pow3c h₁ h₂) *
      Assn.block (pBuf + (pre ++ baEncA pow3c h₁ h₂).length) r

def emitBagAliveBSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (pre, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length] ∧ pBuf + pre.length + 28 + r + 24 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (28 + r)
  post := fun (pre, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length] ∧ pos1 = pre.length + 28⌝ *
      Assn.list pBuf (pre ++ baEncB) * Assn.block (pBuf + (pre ++ baEncB).length) r

def emitBagAliveCSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, pow3c, h₂, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, pow3c, h₂] ∧
        pBuf + pre.length + 23 + r + 24 < 2 ^ ws ∧ pow3c < 2 ^ ws ∧ h₂ + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (23 + r)
  post := fun (pre, pow3c, h₂, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, pow3c, h₂] ∧ pos1 = pre.length + 23⌝ *
      Assn.list pBuf (pre ++ baEncC pow3c h₂) *
      Assn.block (pBuf + (pre ++ baEncC pow3c h₂).length) r

def emitBagAliveSpec (ws : ℕ) : Spec (Σ n : ℕ, List ℕ × ℕ × Fin n × Fin n × ℕ) where
  pre := fun ⟨_, pre, c, h₁, h₂, r⟩ args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, 3 ^ c, h₁.1, h₂.1] ∧
        pBuf + pre.length + (TaggedTF.bagAlive c h₁ h₂).encode.length + r + 32 < 2 ^ ws ∧
        3 ^ c < 2 ^ ws ∧ h₁.1 + 4 < 2 ^ ws ∧ h₂.1 + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) ((TaggedTF.bagAlive c h₁ h₂).encode.length + r)
  post := fun ⟨_, pre, c, h₁, h₂, r⟩ args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, 3 ^ c, h₁.1, h₂.1] ∧
        pos1 = pre.length + (TaggedTF.bagAlive c h₁ h₂).encode.length⌝ *
      Assn.list pBuf (pre ++ (TaggedTF.bagAlive c h₁ h₂).encode) *
      Assn.block (pBuf + (pre ++ (TaggedTF.bagAlive c h₁ h₂).encode).length) r

theorem emitBagAliveA_meets {ws : ℕ} {prog : Program} {f e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitBagAliveA e4))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitBagAliveASpec ws).withCost fun _ _ => 450) := by
  sep_enter ⟨pre, pow3c, h₁, h₂, r⟩ with hws h3c hh1 hh2
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have htk : ∀ k ≤ 28, (pre ++ (baEncA pow3c h₁ h₂).take k).length = pre.length + k := by
    intro k hk; simp [baEncA, hk]
  have step4 : ∀ (k k2 a b c d : ℕ),
      (baEncA pow3c h₁ h₂).take k ++ [a, b, c, d] = (baEncA pow3c h₁ h₂).take k2 →
      ∀ (rem1 rem2 : ℕ), rem1 = 4 + rem2 →
        Assn.list pBuf ((pre ++ (baEncA pow3c h₁ h₂).take k) ++ [a, b, c, d]) *
          Assn.block (pBuf + ((pre ++ (baEncA pow3c h₁ h₂).take k) ++ [a, b, c, d]).length) rem1 =
        Assn.list pBuf (pre ++ (baEncA pow3c h₁ h₂).take k2) *
          Assn.block (pBuf + (pre ++ (baEncA pow3c h₁ h₂).take k2).length) (4 + rem2) := by
    intro k k2 a b c d heq rem1 rem2 hrem; rw [List.append_assoc, heq, hrem]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ (baEncA pow3c h₁ h₂).take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (28 + r) =
      Assn.block (pBuf + (pre ++ (baEncA pow3c h₁ h₂).take 0).length) (4 + (24 + r)) by simp; congr 1; wr_omega)
  have _ := htk 0 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 0, 7, 2, 0, 0, 24 + r)
  sep_apply (step4 0 4 7 2 0 0 rfl (24 + r) (20 + r) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 4, h₁, 7, 2, 1, 20 + r)
  sep_apply (step4 4 8 h₁ 7 2 1 rfl (20 + r) (16 + r) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 8, pow3c, h₂, 8, 7, 16 + r)
  sep_apply (step4 8 12 pow3c h₂ 8 7 rfl (16 + r) (12 + r) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 12, 5, h₁ + 1, 0, 6, 12 + r)
  sep_apply (step4 12 16 5 (h₁ + 1) 0 6 rfl (12 + r) (8 + r) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 16, 8, 6, 6, 7, 8 + r)
  sep_apply (step4 16 20 8 6 6 7 rfl (8 + r) (4 + r) (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 20, 6, 6, 1, 1, 4 + r)
  sep_apply (step4 20 24 6 6 1 1 rfl (4 + r) r (by wr_omega))
  have _ := htk 24 (by wr_omega); sep_step from (pre ++ (baEncA pow3c h₁ h₂).take 24, 0, 6, 6, 7, r)
  have hend : (pre ++ (baEncA pow3c h₁ h₂).take 24) ++ [0, 6, 6, 7] = pre ++ baEncA pow3c h₁ h₂ := by
    rw [List.append_assoc]; rfl
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

theorem emitBagAliveB_meets {ws : ℕ} {prog : Program} {f e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitBagAliveB e4))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitBagAliveBSpec ws).withCost fun _ _ => 450) := by
  sep_enter ⟨pre, r⟩ with hws
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have htk : ∀ k ≤ 28, (pre ++ baEncB.take k).length = pre.length + k := by
    intro k hk; simp [baEncB, hk]
  have step4 : ∀ (k k2 a b c d : ℕ),
      baEncB.take k ++ [a, b, c, d] = baEncB.take k2 →
      ∀ (rem1 rem2 : ℕ), rem1 = 4 + rem2 →
        Assn.list pBuf ((pre ++ baEncB.take k) ++ [a, b, c, d]) *
          Assn.block (pBuf + ((pre ++ baEncB.take k) ++ [a, b, c, d]).length) rem1 =
        Assn.list pBuf (pre ++ baEncB.take k2) *
          Assn.block (pBuf + (pre ++ baEncB.take k2).length) (4 + rem2) := by
    intro k k2 a b c d heq rem1 rem2 hrem; rw [List.append_assoc, heq, hrem]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ baEncB.take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (28 + r) =
      Assn.block (pBuf + (pre ++ baEncB.take 0).length) (4 + (24 + r)) by simp; congr 1; wr_omega)
  have _ := htk 0 (by wr_omega); sep_step from (pre ++ baEncB.take 0, 6, 6, 6, 8, 24 + r)
  sep_apply (step4 0 4 6 6 6 8 rfl (24 + r) (20 + r) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (pre ++ baEncB.take 4, 6, 6, 8, 6, 20 + r)
  sep_apply (step4 4 8 6 6 8 6 rfl (20 + r) (16 + r) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (pre ++ baEncB.take 8, 6, 7, 6, 6, 16 + r)
  sep_apply (step4 8 12 6 7 6 6 rfl (16 + r) (12 + r) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (pre ++ baEncB.take 12, 7, 1, 1, 2, 12 + r)
  sep_apply (step4 12 16 7 1 1 2 rfl (12 + r) (8 + r) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (pre ++ baEncB.take 16, 6, 7, 6, 7, 8 + r)
  sep_apply (step4 16 20 6 7 6 7 rfl (8 + r) (4 + r) (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (pre ++ baEncB.take 20, 2, 2, 0, 1, 4 + r)
  sep_apply (step4 20 24 2 2 0 1 rfl (4 + r) r (by wr_omega))
  have _ := htk 24 (by wr_omega); sep_step from (pre ++ baEncB.take 24, 6, 7, 6, 4, r)
  have hend : (pre ++ baEncB.take 24) ++ [6, 7, 6, 4] = pre ++ baEncB := by
    rw [List.append_assoc]; rfl
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

theorem emitBagAliveC_meets {ws : ℕ} {prog : Program} {f e3 e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitBagAliveC e3 e4))
    (he3 : Meets ws prog e3 ((emit3Spec ws).withCost fun _ _ => 45))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitBagAliveCSpec ws).withCost fun _ _ => 450) := by
  sep_enter ⟨pre, pow3c, h₂, r⟩ with hws h3c hh2
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have htk : ∀ k ≤ 23, (pre ++ (baEncC pow3c h₂).take k).length = pre.length + k := by
    intro k hk; simp [baEncC, hk]
  have stepL : ∀ (k k2 : ℕ) (chunk : List ℕ),
      (baEncC pow3c h₂).take k ++ chunk = (baEncC pow3c h₂).take k2 →
      ∀ (rem1 nxt rem2 : ℕ), rem1 = nxt + rem2 →
        Assn.list pBuf ((pre ++ (baEncC pow3c h₂).take k) ++ chunk) *
          Assn.block (pBuf + ((pre ++ (baEncC pow3c h₂).take k) ++ chunk).length) rem1 =
        Assn.list pBuf (pre ++ (baEncC pow3c h₂).take k2) *
          Assn.block (pBuf + (pre ++ (baEncC pow3c h₂).take k2).length) (nxt + rem2) := by
    intro k k2 chunk heq rem1 nxt rem2 hrem; rw [List.append_assoc, heq, hrem]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ (baEncC pow3c h₂).take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (23 + r) =
      Assn.block (pBuf + (pre ++ (baEncC pow3c h₂).take 0).length) (4 + (19 + r)) by simp; congr 1; wr_omega)
  have _ := htk 0 (by wr_omega); sep_step from (pre ++ (baEncC pow3c h₂).take 0, 1, 0, 6, 5, 19 + r)
  sep_apply (stepL 0 4 [1, 0, 6, 5] rfl (19 + r) 4 (15 + r) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (pre ++ (baEncC pow3c h₂).take 4, 1, 0, 6, 7, 15 + r)
  sep_apply (stepL 4 8 [1, 0, 6, 7] rfl (15 + r) 4 (11 + r) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (pre ++ (baEncC pow3c h₂).take 8, 2, 1, pow3c, 1, 11 + r)
  sep_apply (stepL 8 12 [2, 1, pow3c, 1] rfl (11 + r) 4 (7 + r) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (pre ++ (baEncC pow3c h₂).take 12, 5, 1, 0, 6, 7 + r)
  sep_apply (stepL 12 16 [5, 1, 0, 6] rfl (7 + r) 4 (3 + r) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (pre ++ (baEncC pow3c h₂).take 16, 1, 0, 2, 6, 3 + r)
  sep_apply (stepL 16 20 [1, 0, 2, 6] rfl (3 + r) 3 r (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (pre ++ (baEncC pow3c h₂).take 20, 1, h₂ + 2, 0, r)
  have hend : (pre ++ (baEncC pow3c h₂).take 20) ++ [1, h₂ + 2, 0] = pre ++ baEncC pow3c h₂ := by
    rw [List.append_assoc]; rfl
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

theorem emitBagAlive_meets {ws : ℕ} {prog : Program} {f baA baB baC : ℕ}
    (hp_proc : prog.procs[f]? = some (emitBagAlive baA baB baC))
    (hA : Meets ws prog baA ((emitBagAliveASpec ws).withCost fun _ _ => 450))
    (hB : Meets ws prog baB ((emitBagAliveBSpec ws).withCost fun _ _ => 450))
    (hC : Meets ws prog baC ((emitBagAliveCSpec ws).withCost fun _ _ => 450)) :
    Meets ws prog f ((emitBagAliveSpec ws).withCost fun _ _ => 1450) := by
  sep_enter ⟨n, pre, c, h₁, h₂, r⟩ with hws h3c hh1 hh2
  sep_words
  have hlen79 : (TaggedTF.bagAlive c h₁ h₂).encode.length = 79 := by
    rw [encode_bagAlive_eq_ABC]; rfl
  have hlenA : (pre ++ baEncA (3 ^ c) h₁.1 h₂.1).length = pre.length + 28 := by simp [baEncA]
  have hlenAB : (pre ++ baEncA (3 ^ c) h₁.1 h₂.1 ++ baEncB).length = pre.length + 56 := by
    simp [baEncA, baEncB]
  sep_apply (show Assn.block (pBuf + pre.length) ((TaggedTF.bagAlive c h₁ h₂).encode.length + r) =
      Assn.block (pBuf + pre.length) (28 + (51 + r)) by rw [hlen79]; congr 1; wr_omega)
  sep_step from (pre, 3 ^ c, h₁.1, h₂.1, 51 + r)
  sep_apply (show Assn.block (pBuf + (pre ++ baEncA (3 ^ c) h₁.1 h₂.1).length) (51 + r) =
      Assn.block (pBuf + (pre ++ baEncA (3 ^ c) h₁.1 h₂.1).length) (28 + (23 + r)) by congr 1; wr_omega)
  sep_step from (pre ++ baEncA (3 ^ c) h₁.1 h₂.1, 23 + r)
  sep_step from (pre ++ baEncA (3 ^ c) h₁.1 h₂.1 ++ baEncB, 3 ^ c, h₂.1, r)
  have hcat : ((pre ++ baEncA (3 ^ c) h₁.1 h₂.1) ++ baEncB) ++ baEncC (3 ^ c) h₂.1 =
      pre ++ (TaggedTF.bagAlive c h₁ h₂).encode := by
    rw [encode_bagAlive_eq_ABC]; simp [List.append_assoc]
  sep_apply (congrArg (Assn.list pBuf) hcat)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hcat)
  sep_step

/-- Helper lemma: `bigOr (xs.map f).encode` equals the flat concatenation of `[6, 7, 6] ++ (f a).encode ++ [6]`
followed by `[0]`. -/
lemma encode_bigOr {n : ℕ} (fs : List (TaggedTF n)) :
    (TaggedTF.bigOr fs).encode = (fs.flatMap fun f => [6, 7, 6] ++ f.encode ++ [6]) ++ [0] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [TaggedTF.bigOr, TaggedTF.encode_or, List.flatMap_cons, ih, List.append_assoc]

/-- Prefix of the first `k` colour disjuncts of `inc`. -/
def incPrefix {n : ℕ} (x y : Fin n) (k : ℕ) : List ℕ :=
  ((List.range k).flatMap fun c => [6, 7, 6] ++ (TaggedTF.incBranch c x y).encode ++ [6])

lemma incPrefix_succ {n : ℕ} (x y : Fin n) (k : ℕ) :
    incPrefix x y (k + 1) =
      incPrefix x y k ++ [6, 7, 6] ++ (TaggedTF.incBranch k x y).encode ++ [6] := by
  simp [incPrefix, List.range_succ, List.flatMap_append, List.append_assoc]

lemma incBranch_encode_split {n : ℕ} (c : ℕ) (x y : Fin n) :
    [6, 7, 6] ++ (TaggedTF.incBranch c x y).encode ++ [6] =
      [6, 7, 6, 7] ++ [2, 5, c, x.1] ++ [7, 2, 7, c] ++ [y.1, 8, 7, 3] ++ [0, 8, 7, 3] ++ [0, 7] ++
      (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7] ++
      (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode ++ [6, 7, 6, 1] ++ [1, 0, 6] ++
      (TaggedTF.bagAlive (n := n + 2) c 1 0).encode ++ [6] := by
  simp [TaggedTF.incBranch, TaggedTF.encode_or, TaggedTF.encode, List.append_assoc]

lemma incBranch_full_length {n : ℕ} (c : ℕ) (x y : Fin n) :
    ([6, 7, 6] ++ (TaggedTF.incBranch c x y).encode ++ [6]).length = 230 := by
  rw [incBranch_encode_split, TaggedTF.encode_ownerBag, TaggedTF.encode_ownerBag, TaggedTF.encode_bagAlive]
  simp only [List.length_append, List.length_cons, List.length_nil]

lemma incPrefix_length {n : ℕ} (x y : Fin n) (k : ℕ) : (incPrefix x y k).length = 230 * k := by
  induction k with
  | zero => simp [incPrefix]
  | succ k ih =>
    rw [incPrefix_succ]
    have h1 := incBranch_full_length k x y
    simp only [List.length_append] at h1 ⊢
    wr_omega

lemma encode_inc_eq_incPrefix {n : ℕ} (ℓ : ℕ) (x y : Fin n) :
    (TaggedTF.inc ℓ x y).encode = incPrefix x y (ℓ + 1) ++ [0] := by
  unfold TaggedTF.inc incPrefix
  rw [encode_bigOr, List.flatMap_map]
  congr 1
  have hr : (List.finRange (ℓ + 1)).map Fin.val = List.range (ℓ + 1) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [← hr, List.flatMap_map]

def incHdrEnc (c x y : ℕ) : List ℕ :=
  [6, 7, 6, 7, 2, 5, c, x, 7, 2, 7, c, y, 8, 7, 3, 0, 8, 7, 3, 0, 7]

wram_def emitIncHdr (e2 e4 : ℕ) (pBuf, pos, c, x, y) {
  pos := e4(pBuf, pos, 6, 7, 6, 7)
  pos := e4(pBuf, pos, 2, 5, c, x)
  pos := e4(pBuf, pos, 7, 2, 7, c)
  pos := e4(pBuf, pos, y, 8, 7, 3)
  pos := e4(pBuf, pos, 0, 8, 7, 3)
  pos := e2(pBuf, pos, 0, 7)
  return pos
}

def emitIncHdrSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pre, c, x, y, r) args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, c, x, y] ∧
        pBuf + pre.length + 22 + r + 24 < 2 ^ ws ∧ c < 2 ^ ws ∧ x < 2 ^ ws ∧ y < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (22 + r)
  post := fun (pre, c, x, y, r) args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, c, x, y] ∧ pos1 = pre.length + 22⌝ *
      Assn.list pBuf (pre ++ incHdrEnc c x y) *
      Assn.block (pBuf + (pre ++ incHdrEnc c x y).length) r

theorem emitIncHdr_meets {ws : ℕ} {prog : Program} {f e2 e4 : ℕ}
    (hp_proc : prog.procs[f]? = some (emitIncHdr e2 e4))
    (he2 : Meets ws prog e2 ((emit2Spec ws).withCost fun _ _ => 35))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55)) :
    Meets ws prog f ((emitIncHdrSpec ws).withCost fun _ _ => 400) := by
  sep_enter ⟨pre, c, x, y, r⟩ with hws hc hx hy
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have htk : ∀ k ≤ 22, (pre ++ (incHdrEnc c x y).take k).length = pre.length + k := by
    intro k hk; simp [incHdrEnc, hk]
  have stepL : ∀ (k k2 : ℕ) (chunk : List ℕ),
      (incHdrEnc c x y).take k ++ chunk = (incHdrEnc c x y).take k2 →
      ∀ (rem1 nxt rem2 : ℕ), rem1 = nxt + rem2 →
        Assn.list pBuf ((pre ++ (incHdrEnc c x y).take k) ++ chunk) *
          Assn.block (pBuf + ((pre ++ (incHdrEnc c x y).take k) ++ chunk).length) rem1 =
        Assn.list pBuf (pre ++ (incHdrEnc c x y).take k2) *
          Assn.block (pBuf + (pre ++ (incHdrEnc c x y).take k2).length) (nxt + rem2) := by
    intro k k2 chunk heq rem1 nxt rem2 hrem; rw [List.append_assoc, heq, hrem]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ (incHdrEnc c x y).take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (22 + r) =
      Assn.block (pBuf + (pre ++ (incHdrEnc c x y).take 0).length) (4 + (18 + r)) by simp; congr 1; wr_omega)
  have _ := htk 0 (by wr_omega); sep_step from (pre ++ (incHdrEnc c x y).take 0, 6, 7, 6, 7, 18 + r)
  sep_apply (stepL 0 4 [6, 7, 6, 7] rfl (18 + r) 4 (14 + r) (by wr_omega))
  have _ := htk 4 (by wr_omega); sep_step from (pre ++ (incHdrEnc c x y).take 4, 2, 5, c, x, 14 + r)
  sep_apply (stepL 4 8 [2, 5, c, x] rfl (14 + r) 4 (10 + r) (by wr_omega))
  have _ := htk 8 (by wr_omega); sep_step from (pre ++ (incHdrEnc c x y).take 8, 7, 2, 7, c, 10 + r)
  sep_apply (stepL 8 12 [7, 2, 7, c] rfl (10 + r) 4 (6 + r) (by wr_omega))
  have _ := htk 12 (by wr_omega); sep_step from (pre ++ (incHdrEnc c x y).take 12, y, 8, 7, 3, 6 + r)
  sep_apply (stepL 12 16 [y, 8, 7, 3] rfl (6 + r) 4 (2 + r) (by wr_omega))
  have _ := htk 16 (by wr_omega); sep_step from (pre ++ (incHdrEnc c x y).take 16, 0, 8, 7, 3, 2 + r)
  sep_apply (stepL 16 20 [0, 8, 7, 3] rfl (2 + r) 2 r (by wr_omega))
  have _ := htk 20 (by wr_omega); sep_step from (pre ++ (incHdrEnc c x y).take 20, 0, 7, r)
  have hend : (pre ++ (incHdrEnc c x y).take 20) ++ [0, 7] = pre ++ incHdrEnc c x y := by
    rw [List.append_assoc]; rfl
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

wram_def emitIncBranch (incHdr e1 e3 e4 obP baP : ℕ) (pBuf, pos, c, pow3c, x, y) {
  pos := incHdr(pBuf, pos, c, x, y)
  pos := obP(pBuf, pos, 1, x + 2)
  pos := e1(pBuf, pos, 7)
  pos := obP(pBuf, pos, 0, y + 2)
  pos := e4(pBuf, pos, 6, 7, 6, 1)
  pos := e3(pBuf, pos, 1, 0, 6)
  pos := baP(pBuf, pos, pow3c, 1, 0)
  pos := e1(pBuf, pos, 6)
  return pos
}

def emitIncBranchSpec (ws : ℕ) : Spec (Σ n : ℕ, List ℕ × ℕ × Fin n × Fin n × ℕ) where
  pre := fun ⟨_, pre, c, x, y, r⟩ args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, c, 3 ^ c, x.1, y.1] ∧
        pBuf + pre.length + 230 + r + 32 < 2 ^ ws ∧
        c < 2 ^ ws ∧ 3 ^ c < 2 ^ ws ∧ x.1 + 8 < 2 ^ ws ∧ y.1 + 8 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) (230 + r)
  post := fun ⟨_, pre, c, x, y, r⟩ args pos1 =>
    ⨆ pBuf : ℕ,
      let br := ([6, 7, 6] : List ℕ) ++ (TaggedTF.incBranch c x y).encode ++ [6]
      ⌜args = [pBuf, pre.length, c, 3 ^ c, x.1, y.1] ∧ pos1 = pre.length + 230⌝ *
      Assn.list pBuf (pre ++ br) * Assn.block (pBuf + (pre ++ br).length) r

set_option maxHeartbeats 600000 in
theorem emitIncBranch_meets {ws : ℕ} {prog : Program} {f incHdr e1 e3 e4 obP baP : ℕ}
    (hp_proc : prog.procs[f]? = some (emitIncBranch incHdr e1 e3 e4 obP baP))
    (hhdr : Meets ws prog incHdr ((emitIncHdrSpec ws).withCost fun _ _ => 400))
    (he1 : Meets ws prog e1 ((emit1Spec ws).withCost fun _ _ => 25))
    (he3 : Meets ws prog e3 ((emit3Spec ws).withCost fun _ _ => 45))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55))
    (hob : Meets ws prog obP ((emitOwnerBagSpec ws).withCost fun _ _ => 1100))
    (hba : Meets ws prog baP ((emitBagAliveSpec ws).withCost fun _ _ => 1450)) :
    Meets ws prog f ((emitIncBranchSpec ws).withCost fun _ _ => 4300) := by
  sep_enter ⟨n, pre, c, x, y, r⟩ with hws hc h3c hx hy
  sep_words
  have h16 : 16 < 2 ^ ws := by wr_omega
  have hob_len : (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode.length = 60 := by
    rw [TaggedTF.encode_ownerBag]; rfl
  have hob2_len : (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode.length = 60 := by
    rw [TaggedTF.encode_ownerBag]; rfl
  have hba_len : (TaggedTF.bagAlive (n := n + 2) c 1 0).encode.length = 79 := by
    rw [TaggedTF.encode_bagAlive]; rfl
  have hx2_ws : (x.succ.succ : ℕ) + 4 < 2 ^ ws := by simp only [Fin.val_succ]; wr_omega
  have hy2_ws : (y.succ.succ : ℕ) + 4 < 2 ^ ws := by simp only [Fin.val_succ]; wr_omega
  have hf1_ws : ((1 : Fin (n + 2)) : ℕ) + 4 < 2 ^ ws := by simp; wr_omega
  have hf0_ws : ((0 : Fin (n + 2)) : ℕ) + 4 < 2 ^ ws := by simp; wr_omega
  let br : List ℕ := ([6, 7, 6] : List ℕ) ++ (TaggedTF.incBranch c x y).encode ++ [6]
  have hbr_eq : br =
      incHdrEnc c x.1 y.1 ++
      (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7] ++
      (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode ++ [6, 7, 6, 1] ++ [1, 0, 6] ++
      (TaggedTF.bagAlive (n := n + 2) c 1 0).encode ++ [6] := by
    have h := incBranch_encode_split c x y
    simp only [br, incHdrEnc, List.cons_append, List.nil_append, List.append_assoc] at h ⊢
    exact h
  have hbr_len : br.length = 230 := incBranch_full_length c x y
  have hbt : ∀ t ≤ 230, (pre ++ br.take t).length = pre.length + t := by
    intro t ht; simp [hbr_len, ht]
  have stepI : ∀ (t t2 : ℕ) (chunk : List ℕ),
      br.take t ++ chunk = br.take t2 →
      ∀ (rem1 nxt rem2 : ℕ), rem1 = nxt + rem2 →
        Assn.list pBuf ((pre ++ br.take t) ++ chunk) *
          Assn.block (pBuf + ((pre ++ br.take t) ++ chunk).length) rem1 =
        Assn.list pBuf (pre ++ br.take t2) *
          Assn.block (pBuf + (pre ++ br.take t2).length) (nxt + rem2) := by
    intro t t2 chunk heq rem1 nxt rem2 hrem; rw [List.append_assoc, heq, hrem]
  have hcat : ∀ (A B C : List ℕ) (t t2 : ℕ),
      br = A ++ B ++ C → A.length = t → t + B.length = t2 → br.take t ++ B = br.take t2 := by
    intro A B C t t2 hA hAl ht2
    rw [hA, List.append_assoc, List.take_left' hAl, ← List.append_assoc, List.take_left' (by simp [hAl, ht2])]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ br.take 0) by simp)
  sep_apply (show Assn.block (pBuf + pre.length) (230 + r) =
      Assn.block (pBuf + (pre ++ br.take 0).length) (22 + (208 + r)) by simp; congr 1; wr_omega)
  have _ := hbt 0 (by wr_omega)
  sep_step from (pre ++ br.take 0, c, x.1, y.1, 208 + r)
  sep_apply (stepI 0 22 (incHdrEnc c x.1 y.1)
    (hcat [] (incHdrEnc c x.1 y.1) _ 0 22 (by rw [hbr_eq]; simp [List.append_assoc]; rfl) rfl rfl)
    (208 + r) (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode.length (148 + r) (by rw [hob_len]; wr_omega))
  have _ := hbt 22 (by wr_omega)
  sep_step from ⟨n + 2, pre ++ br.take 22, (1 : Fin (n + 2)), x.succ.succ, 148 + r⟩
  sep_apply (stepI 22 82 (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode
    (hcat (incHdrEnc c x.1 y.1) _ _ 22 82 (by rw [hbr_eq]; simp [List.append_assoc]; rfl) rfl (by rw [hob_len]))
    (148 + r) 1 (147 + r) (by wr_omega))
  have _ := hbt 82 (by wr_omega)
  sep_step from (pre ++ br.take 82, 7, 147 + r)
  sep_apply (stepI 82 83 [7]
    (hcat (incHdrEnc c x.1 y.1 ++ (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode) [7] _ 82 83
      (by rw [hbr_eq]; simp [List.append_assoc]; rfl) (by simp [incHdrEnc, hob_len]) rfl)
    (147 + r) (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode.length (87 + r) (by rw [hob2_len]; wr_omega))
  have _ := hbt 83 (by wr_omega)
  sep_step from ⟨n + 2, pre ++ br.take 83, (0 : Fin (n + 2)), y.succ.succ, 87 + r⟩
  sep_apply (stepI 83 143 (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode
    (hcat (incHdrEnc c x.1 y.1 ++ (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7]) _ _ 83 143
      (by rw [hbr_eq]; simp [List.append_assoc]; rfl) (by simp [incHdrEnc, hob_len]) (by rw [hob2_len]))
    (87 + r) 4 (83 + r) (by wr_omega))
  have _ := hbt 143 (by wr_omega)
  sep_step from (pre ++ br.take 143, 6, 7, 6, 1, 83 + r)
  sep_apply (stepI 143 147 [6, 7, 6, 1]
    (hcat (incHdrEnc c x.1 y.1 ++ (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7] ++
      (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode) [6, 7, 6, 1] _ 143 147
      (by rw [hbr_eq]; simp [List.append_assoc]; rfl) (by simp [incHdrEnc, hob_len, hob2_len]) rfl)
    (83 + r) 3 (80 + r) (by wr_omega))
  have _ := hbt 147 (by wr_omega)
  sep_step from (pre ++ br.take 147, 1, 0, 6, 80 + r)
  sep_apply (stepI 147 150 [1, 0, 6]
    (hcat (incHdrEnc c x.1 y.1 ++ (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7] ++
      (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode ++ [6, 7, 6, 1]) [1, 0, 6] _ 147 150
      (by rw [hbr_eq]; simp [List.append_assoc]; rfl) (by simp [incHdrEnc, hob_len, hob2_len]) rfl)
    (80 + r) (TaggedTF.bagAlive (n := n + 2) c 1 0).encode.length (1 + r) (by rw [hba_len]; wr_omega))
  have _ := hbt 150 (by wr_omega)
  sep_step from ⟨n + 2, pre ++ br.take 150, c, (1 : Fin (n + 2)), (0 : Fin (n + 2)), 1 + r⟩
  sep_apply (stepI 150 229 (TaggedTF.bagAlive (n := n + 2) c 1 0).encode
    (hcat (incHdrEnc c x.1 y.1 ++ (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7] ++
      (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode ++ [6, 7, 6, 1, 1, 0, 6]) _ _ 150 229
      (by rw [hbr_eq]; simp [List.append_assoc]; rfl) (by simp [incHdrEnc, hob_len, hob2_len]) (by rw [hba_len]))
    (1 + r) 1 r (by wr_omega))
  have _ := hbt 229 (by wr_omega)
  sep_step from (pre ++ br.take 229, 6, r)
  have hend : (pre ++ br.take 229) ++ [6] = pre ++ br := by
    have h230 := hcat (incHdrEnc c x.1 y.1 ++ (TaggedTF.ownerBag (n := n + 2) 1 x.succ.succ).encode ++ [7] ++
      (TaggedTF.ownerBag (n := n + 2) 0 y.succ.succ).encode ++ [6, 7, 6, 1, 1, 0, 6] ++
      (TaggedTF.bagAlive (n := n + 2) c 1 0).encode) [6] [] 229 230
      (by rw [hbr_eq]; simp [List.append_assoc]) (by simp [incHdrEnc, hob_len, hob2_len, hba_len]) rfl
    rw [List.append_assoc, h230, List.take_of_length_le (by wr_omega)]
  sep_apply (congrArg (Assn.list pBuf) hend)
  sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) r) hend)
  sep_step

/-- Emits `(TaggedTF.inc ℓ x y).encode` by looping `c = 0 .. B - 1` (`B = ℓ + 1`),
maintaining `pow3c = 3 ^ c`. -/
wram_def emitInc (e1 incBr : ℕ) (pBuf, pos, B, x, y) {
  c := 0
  pow3c := 1
  while c < B {
    pos := incBr(pBuf, pos, c, pow3c, x, y)
    pow3c := pow3c * 3
    c := c + 1
  }
  pos := e1(pBuf, pos, 0)
  return pos
}

def emitIncSpec (ws : ℕ) : Spec (Σ n : ℕ, List ℕ × ℕ × Fin n × Fin n × ℕ) where
  pre := fun ⟨_, pre, ℓ, x, y, r⟩ args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, ℓ + 1, x.1, y.1] ∧
        pBuf + pre.length + (TaggedTF.inc ℓ x y).encode.length + r + 3 ^ (ℓ + 1) + 64 < 2 ^ ws ∧
        x.1 + 8 < 2 ^ ws ∧ y.1 + 8 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) ((TaggedTF.inc ℓ x y).encode.length + r)
  post := fun ⟨_, pre, ℓ, x, y, r⟩ args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, ℓ + 1, x.1, y.1] ∧
        pos1 = pre.length + (TaggedTF.inc ℓ x y).encode.length⌝ *
      Assn.list pBuf (pre ++ (TaggedTF.inc ℓ x y).encode) *
      Assn.block (pBuf + (pre ++ (TaggedTF.inc ℓ x y).encode).length) r

theorem emitInc_meets {ws : ℕ} {prog : Program} {f e1 incBr : ℕ}
    (hp_proc : prog.procs[f]? = some (emitInc e1 incBr))
    (he1 : Meets ws prog e1 ((emit1Spec ws).withCost fun _ _ => 25))
    (hbr : Meets ws prog incBr ((emitIncBranchSpec ws).withCost fun _ _ => 4300)) :
    Meets ws prog f ((emitIncSpec ws).withCost fun ⟨_, _, ℓ, _, _, _⟩ _ => 4400 * (ℓ + 1) + 120) := by
  sep_enter ⟨n, pre, ℓ, x, y, r⟩ with hws hx hy
  rw [encode_inc_eq_incPrefix] at hws ⊢
  sep_words
  have hlen_tot : (incPrefix x y (ℓ + 1) ++ [0]).length = 230 * (ℓ + 1) + 1 := by
    simp [incPrefix_length]
  have h64 : 64 < 2 ^ ws := by wr_omega
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h3 : 3 < 2 ^ ws := by wr_omega
  sep_step -- c := 0
  sep_step -- pow3c := 1
  have h0_pre : pre = pre ++ incPrefix x y 0 := by simp [incPrefix]
  have h0_pre_len : pre.length = (pre ++ incPrefix x y 0).length := congrArg List.length h0_pre
  have h0_len : (incPrefix x y (ℓ + 1) ++ ([0] : List ℕ)).length + r = 230 * (ℓ + 1 - 0) + 1 + r := by
    rw [hlen_tot]; wr_omega
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ incPrefix x y 0) by rw [← h0_pre])
  sep_apply (show Assn.block (pBuf + pre.length) ((incPrefix x y (ℓ + 1) ++ ([0] : List ℕ)).length + r) =
      Assn.block (pBuf + (pre ++ incPrefix x y 0).length) (230 * (ℓ + 1 - 0) + 1 + r) by
    rw [← h0_pre, h0_len])
  sep_while (fun k : ℕ =>
    let cur := pre ++ incPrefix x y k
    (⟨[pBuf, cur.length, ℓ + 1, x.1, y.1, k, 3 ^ k],
      k ≤ ℓ + 1,
      4400 * (ℓ + 1 - k) + 80,
      [Assn.list pBuf cur,
       Assn.block (pBuf + cur.length) (230 * (ℓ + 1 - k) + 1 + r)]⟩ : SInv))
    (fun k => ℓ + 1 - k)
    from 0 with k
  · dsimp only at hinv hcond ⊢
    wr_set cur := pre ++ incPrefix x y k
    have hclen : cur.length = pre.length + 230 * k := by simp [cur, incPrefix_length]
    have h3k_le : 3 ^ (k + 1) ≤ 3 ^ (ℓ + 1) := Nat.pow_le_pow_right (by wr_omega) hcond
    have h3k_lt : 3 ^ k < 3 ^ (k + 1) := Nat.pow_lt_pow_right (by wr_omega) (Nat.lt_succ_self k)
    let rTail := 230 * (ℓ + 1 - (k + 1)) + 1 + r
    sep_apply (show Assn.block (pBuf + cur.length) (230 * (ℓ + 1 - k) + 1 + r) =
        Assn.block (pBuf + cur.length) (230 + rTail) by
      simp only [rTail]; congr 1; wr_omega)
    sep_step from ⟨n, cur, k, x, y, rTail⟩
    have hmul3_ws : 3 ^ k * 3 < 2 ^ ws := by rw [← Nat.pow_succ]; wr_omega
    sep_step -- pow3c := pow3c * 3
    have hpow_nxt : 3 ^ k * 3 = 3 ^ (k + 1) := (Nat.pow_succ 3 k).symm
    have hcur_nxt : cur ++ (([6, 7, 6] : List ℕ) ++ (TaggedTF.incBranch k x y).encode ++ [6]) =
        pre ++ incPrefix x y (k + 1) := by
      rw [incPrefix_succ]; simp only [cur, List.append_assoc]
    sep_apply (congrArg (Assn.list pBuf) hcur_nxt)
    sep_apply (congrArg (fun l => Assn.block (pBuf + l.length) rTail) hcur_nxt)
    have hpos_nxt : pos = (pre ++ incPrefix x y (k + 1)).length := by
      rw [hpos, hclen]; simp [incPrefix_length]; wr_omega
    sep_step -- c := c + 1
  · have hk_eq : k = ℓ + 1 := by wr_omega
    subst hk_eq
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    have hlen_end : (pre ++ incPrefix x y (ℓ + 1)).length = pre.length + 230 * (ℓ + 1) := by
      simp [incPrefix_length]
    have hws_end : pBuf + (pre ++ incPrefix x y (ℓ + 1)).length + 1 + r + 16 < 2 ^ ws := by
      rw [hlen_end]; rw [hlen_tot] at hws; have : 0 ≤ 3 ^ (ℓ + 1) := Nat.zero_le _; wr_linarith
    sep_step from (pre ++ incPrefix x y (ℓ + 1), 0, r)
    have hinc_eq : incPrefix x y (ℓ + 1) ++ ([0] : List ℕ) = (TaggedTF.inc ℓ x y).encode :=
      (encode_inc_eq_incPrefix ℓ x y).symm
    sep_apply (show Assn.list pBuf (pre ++ incPrefix x y (ℓ + 1) ++ ([0] : List ℕ)) =
        Assn.list pBuf (pre ++ (TaggedTF.inc ℓ x y).encode) by
      rw [List.append_assoc, hinc_eq])
    sep_apply (show Assn.block (pBuf + (pre ++ incPrefix x y (ℓ + 1) ++ ([0] : List ℕ)).length) r =
        Assn.block (pBuf + (pre ++ (TaggedTF.inc ℓ x y).encode).length) r by
      rw [List.append_assoc, hinc_eq])
    have hpos_eq : (pre ++ incPrefix x y (ℓ + 1)).length + 1 =
        pre.length + (TaggedTF.inc ℓ x y).encode.length := by
      rw [← hinc_eq]; simp; wr_omega
    sep_step -- return pos

/-- Prefix of the first `k` colour-mask labels for `TaggedTF.col`. -/
def colPrefix {n : ℕ} (c : ℕ) (x : Fin n) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun lbl =>
    if lbl.testBit c then [6, 7, 6, 2, 6, lbl, x.1, 6] else []

lemma colPrefix_succ {n : ℕ} (c : ℕ) (x : Fin n) (k : ℕ) :
    colPrefix c x (k + 1) =
      colPrefix c x k ++ (if k.testBit c then [6, 7, 6, 2, 6, k, x.1, 6] else []) := by
  simp [colPrefix, List.range_succ, List.flatMap_append]

lemma colPrefix_length_le {n : ℕ} (c : ℕ) (x : Fin n) (k : ℕ) :
    (colPrefix c x k).length ≤ 8 * k := by
  induction k with
  | zero => simp [colPrefix]
  | succ k ih =>
    rw [colPrefix_succ, List.length_append]
    split_ifs <;> simp <;> wr_omega

lemma encode_col_eq_colPrefix {numColors n : ℕ} (c : Fin numColors) (x : Fin n) :
    (TaggedTF.col numColors c x).encode = colPrefix c.1 x (2 ^ numColors) ++ [0] := by
  unfold TaggedTF.col colPrefix
  rw [encode_bigOr]
  congr 1
  have hr : (List.finRange (2 ^ numColors)).map Fin.val = List.range (2 ^ numColors) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  rw [← hr, List.flatMap_map]
  have hgen : ∀ (ls : List (Fin (2 ^ numColors))),
      (ls.filterMap fun lbl => if lbl.1.testBit c.1 then some (TaggedTF.labPred 6 lbl.1 x) else none).flatMap
        (fun f => [6, 7, 6] ++ f.encode ++ [6]) =
      ls.flatMap fun lbl => if lbl.1.testBit c.1 then [6, 7, 6, 2, 6, lbl.1, x.1, 6] else [] := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      split_ifs
      · rw [List.flatMap_cons, ih]; rfl
      · exact ih
  exact hgen (List.finRange (2 ^ numColors))

/-- Emits `(TaggedTF.col numColors c x).encode` in `O(2^numColors + 1)` time. -/
wram_def emitCol (e1 e4 powP : ℕ) (pBuf, pos, pow2C, c, x) {
  pow2c := powP(2, c)
  lbl := 0
  while lbl < pow2C {
    bit := (lbl / pow2c) % 2
    if bit == 1 {
      pos := e4(pBuf, pos, 6, 7, 6, 2)
      pos := e4(pBuf, pos, 6, lbl, x, 6)
    }
    lbl := lbl + 1
  }
  pos := e1(pBuf, pos, 0)
  return pos
}

def emitColSpec (ws : ℕ) : Spec (Σ numColors n : ℕ, List ℕ × Fin numColors × Fin n × ℕ) where
  pre := fun ⟨numColors, _, pre, c, x, r⟩ args =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, 2 ^ numColors, c.1, x.1] ∧
        pBuf + pre.length + (TaggedTF.col numColors c x).encode.length + r + 2 ^ numColors + numColors + 64 < 2 ^ ws ∧
        x.1 + 4 < 2 ^ ws⌝ *
      Assn.list pBuf pre * Assn.block (pBuf + pre.length) ((TaggedTF.col numColors c x).encode.length + r)
  post := fun ⟨numColors, _, pre, c, x, r⟩ args pos1 =>
    ⨆ pBuf : ℕ,
      ⌜args = [pBuf, pre.length, 2 ^ numColors, c.1, x.1] ∧
        pos1 = pre.length + (TaggedTF.col numColors c x).encode.length⌝ *
      Assn.list pBuf (pre ++ (TaggedTF.col numColors c x).encode) *
      Assn.block (pBuf + (pre ++ (TaggedTF.col numColors c x).encode).length) r

private lemma testBit_eq_div_mod_local (k i : ℕ) : k.testBit i = decide ((k / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have : (k / 2 ^ i) % 2 = 0 ∨ (k / 2 ^ i) % 2 = 1 := by wr_omega
  rcases this with h | h <;> simp [h]

set_option maxHeartbeats 800000 in
theorem emitCol_meets {ws : ℕ} {prog : Program} {f e1 e4 powP : ℕ}
    (hp_proc : prog.procs[f]? = some (emitCol e1 e4 powP))
    (he1 : Meets ws prog e1 ((emit1Spec ws).withCost fun _ _ => 25))
    (he4 : Meets ws prog e4 ((emit4Spec ws).withCost fun _ _ => 55))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, exp) _ => 40 * exp + 30)) :
    Meets ws prog f ((emitColSpec ws).withCost fun ⟨numColors, _, _, _, _, _⟩ _ =>
      40 * numColors + 200 * 2 ^ numColors + 150) := by
  sep_enter ⟨numColors, n, pre, c, x, r⟩ with hws hx
  rw [encode_col_eq_colPrefix] at hws ⊢
  sep_words
  wr_set P := 2 ^ numColors
  wr_set tot := (colPrefix c.1 x P).length
  have h64 : 64 < 2 ^ ws := Nat.lt_of_le_of_lt (Nat.le_add_left 64 _) hws
  have h1 : 1 < 2 ^ ws := by wr_omega
  have h2 : 2 < 2 ^ ws := by wr_omega
  have hc_lt : c.1 < numColors := c.2
  have h2c_le : 2 ^ c.1 ≤ P := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2c_pos : 0 < 2 ^ c.1 := Nat.two_pow_pos c.1
  have htot_mono : ∀ k ≤ P, (colPrefix c.1 x k).length ≤ tot := fun k hk => by
    have hsplit : colPrefix c.1 x P = colPrefix c.1 x k ++
        ((List.range (P - k)).map (· + k)).flatMap fun lbl =>
          if lbl.testBit c.1 then [6, 7, 6, 2, 6, lbl, x.1, 6] else [] := by
      unfold colPrefix
      conv_lhs => rw [show P = k + (P - k) by wr_omega]
      rw [List.range_add, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro a _
      simp [Nat.add_comm]
    dsimp only [tot]; rw [hsplit, List.length_append]; wr_omega
  sep_step from (2, c.1)
  sep_step -- lbl := 0
  have h0_pre : pre = pre ++ colPrefix c.1 x 0 := by simp [colPrefix]
  have h0_pre_len : pre.length = (pre ++ colPrefix c.1 x 0).length := congrArg List.length h0_pre
  have h0_len : (colPrefix c.1 x P ++ ([0] : List ℕ)).length + r = tot - (colPrefix c.1 x 0).length + 1 + r := by
    simp [tot, colPrefix]
  sep_apply (show Assn.list pBuf pre = Assn.list pBuf (pre ++ colPrefix c.1 x 0) by rw [← h0_pre])
  sep_apply (show Assn.block (pBuf + pre.length) ((colPrefix c.1 x P ++ ([0] : List ℕ)).length + r) =
      Assn.block (pBuf + (pre ++ colPrefix c.1 x 0).length) (tot - (colPrefix c.1 x 0).length + 1 + r) by
    rw [← h0_pre, h0_len])
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    let cur := pre ++ colPrefix c.1 x k
    (⟨[pBuf, cur.length, P, c.1, x.1, 2 ^ c.1, k, st.2],
      k ≤ P,
      200 * (P - k) + 60,
      [Assn.list pBuf cur,
       Assn.block (pBuf + cur.length) (tot - (colPrefix c.1 x k).length + 1 + r)]⟩ : SInv))
    (fun st => P - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    wr_set cur := pre ++ colPrefix c.1 x k
    have hdiv_lt : k / 2 ^ c.1 ≤ k := Nat.div_le_self k _
    have hmod_lt : (k / 2 ^ c.1) % 2 < 2 := Nat.mod_lt _ (by wr_omega)
    have hcur_len : cur.length = pre.length + (colPrefix c.1 x k).length := by simp [cur]
    have hnext_le : (colPrefix c.1 x (k + 1)).length ≤ tot := htot_mono (k + 1) hcond
    sep_step -- bit := (lbl / pow2c) % 2
    sep_step -- if bit == 1
    · have hbit : k.testBit c.1 = true := by
        rw [testBit_eq_div_mod_local]; exact decide_eq_true (by wr_omega)
      have hsucc : colPrefix c.1 x (k + 1) = colPrefix c.1 x k ++ [6, 7, 6, 2, 6, k, x.1, 6] := by
        rw [colPrefix_succ]; simp [hbit]
      have hlen8 : (colPrefix c.1 x (k + 1)).length = (colPrefix c.1 x k).length + 8 := by
        rw [hsucc]; simp
      sep_step -- seq_assoc
      sep_step from (cur, 6, 7, 6, 2, 4 + (tot - (colPrefix c.1 x (k + 1)).length + 1 + r))
      sep_step from (_, 6, k, x.1, 6, tot - (colPrefix c.1 x (k + 1)).length + 1 + r)
      have hcur_nxt : ((cur ++ ([6, 7, 6, 2] : List ℕ)) ++ ([6, k, x.1, 6] : List ℕ)) =
          pre ++ colPrefix c.1 x (k + 1) := by
        rw [hsucc]; simp [cur, List.append_assoc]
      sep_apply (show Assn.list pBuf ((cur ++ ([6, 7, 6, 2] : List ℕ)) ++ ([6, k, x.1, 6] : List ℕ)) =
          Assn.list pBuf (pre ++ colPrefix c.1 x (k + 1)) by rw [hcur_nxt])
      sep_apply (show Assn.block (pBuf + ((cur ++ ([6, 7, 6, 2] : List ℕ)) ++ ([6, k, x.1, 6] : List ℕ)).length)
            (tot - (colPrefix c.1 x (k + 1)).length + 1 + r) =
          Assn.block (pBuf + (pre ++ colPrefix c.1 x (k + 1)).length)
            (tot - (colPrefix c.1 x (k + 1)).length + 1 + r) by rw [hcur_nxt])
      sep_step -- lbl := lbl + 1
    · have hbit : k.testBit c.1 = false := by
        rw [testBit_eq_div_mod_local]; exact decide_eq_false (by wr_omega)
      have hsucc : colPrefix c.1 x (k + 1) = colPrefix c.1 x k := by
        rw [colPrefix_succ]; simp [hbit]
      have hlen_nxt : cur.length = (pre ++ colPrefix c.1 x (k + 1)).length := by rw [hsucc]
      sep_step -- skip
      sep_apply (show Assn.list pBuf cur = Assn.list pBuf (pre ++ colPrefix c.1 x (k + 1)) by
        rw [hsucc])
      sep_apply (show Assn.block (pBuf + cur.length) (tot - (colPrefix c.1 x k).length + 1 + r) =
          Assn.block (pBuf + (pre ++ colPrefix c.1 x (k + 1)).length)
            (tot - (colPrefix c.1 x (k + 1)).length + 1 + r) by rw [hsucc])
      sep_step -- lbl := lbl + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = P := by wr_omega
    subst hk_eq
    have hsub0 : tot - (colPrefix c.1 x P).length + 1 + r = 1 + r := by dsimp only [tot]; wr_omega
    sep_apply (show Assn.block (pBuf + (pre ++ colPrefix c.1 x P).length)
          (tot - (colPrefix c.1 x P).length + 1 + r) =
        Assn.block (pBuf + (pre ++ colPrefix c.1 x P).length) (1 + r) by rw [hsub0])
    sep_step from (pre ++ colPrefix c.1 x P, 0, r)
    have hcol_eq : colPrefix c.1 x P ++ ([0] : List ℕ) = (TaggedTF.col numColors c x).encode :=
      (encode_col_eq_colPrefix c x).symm
    sep_apply (show Assn.list pBuf (pre ++ colPrefix c.1 x P ++ ([0] : List ℕ)) =
        Assn.list pBuf (pre ++ (TaggedTF.col numColors c x).encode) by
      rw [List.append_assoc, hcol_eq])
    sep_apply (show Assn.block (pBuf + (pre ++ colPrefix c.1 x P ++ ([0] : List ℕ)).length) r =
        Assn.block (pBuf + (pre ++ (TaggedTF.col numColors c x).encode).length) r by
      rw [List.append_assoc, hcol_eq])
    have hpos_eq : (pre ++ colPrefix c.1 x P).length + 1 =
        pre.length + (TaggedTF.col numColors c x).encode.length := by
      rw [← hcol_eq]; simp; wr_omega
    sep_step -- return pos

end WramMacroEmitters

end MinorDecomp.Dyn
