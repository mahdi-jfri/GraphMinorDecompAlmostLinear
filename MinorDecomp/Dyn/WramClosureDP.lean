module

public import MinorDecomp.Dyn.ClosureQuery
public import MinorDecomp.Dyn.WramBKEval
public import MinorDecomp.Dyn.WramClosureTorso
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Word-RAM `zetaDP` Table Operations (`[Dyn2023, Lemma 4.23, Step 1]`)

This file implements and verifies the flat-array DP table operations for Step 1 of **Lemma 4.23**
(`lem:closure-maintenance`, `[Dyn2023, App. A.3]`, `ClosureQuery.lean`), linking directly with
`bkTransMod` (`WramBKEval.lean`) and `clAutMod` (`WramClosureAut.lean`):

* **Flat DP table encoding & representation (`ZetaTableRep`):**
  - `ZetaEntry tw W := ℕ × ℕ × Finset (Sym2 ℕ) × BKState tw W` (`(s, d, W_edges, q)`).
  - `zetaEntryWords tw W ell := 3 + (ell + 1) * (ell + 1) + bkStateWords tw W`.
  - `encodeZetaEntry`, `encodeZetaTable`, `ZetaTableRep`, `zetaInsertModel`.
  - `zetaInsertModel_spec`: proves online lexicographic-min deduplication preserves `ZetaTableRep`
    and computes exact point-wise minimum with `dpVal s d`.
  - `zetaFindRoot_iff`: proves scanning the root table for `q.tree.size = 0` (i.e. `emptyBKState`)
    decides `zetaDP ... root (emptyBKState ...) ∅ = ⊤` vs `dpVal s d`!
* **Two digits for the depth sum.** The depth sum `d` of an entry can be quadratic in the number
  of vertices, so an entry keeps it as two digits `d / L` and `d % L` of a base `L` that the
  caller picks linear in `n`. Every stored word then stays linear in `n`.
  - `zetaDigits_lt_iff`: the lexicographic order of two digits `(dHi, dLo)` with `dLo < L` is the
    order of `dHi * L + dLo`. So comparing `(s, d / L, d % L)` lexicographically is comparing
    `(s, d)` (`zetaDigitLexLtBool_div_mod`), and the minimum that the table keeps is unchanged.
  - `zetaDigits_eq_iff` and `zetaDigits_add`: equality and the sum, digit by digit.
* **Verified deterministic Word-RAM procedures (`zetaDPMod`):**
  - `zetaLexLt`: decides `(s₁, dHi₁, dLo₁) <_lex (s₂, dHi₂, dLo₂)` in `O(1)`.
  - `zetaInsert`: online deduplicating min-insert using `sliceEqual` (`WramBK`) and `bkCharIso`
    (`WramBKChecks`), running in `O(len * (bkCharIsoCost tw W + (ell+1)²) + zetaEntryWords)`.
  - `zetaFindRoot`: locates the root answer `(emptyBKState, ∅)` in `O(len + 1)`.
  - `zetaDPMod`, `zetaDPMod_noRand`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Flat `zetaDP` Encoding, Models, and Correctness -/

section ZetaDPMath

/-- One reachable DP entry `(s, d, W_edges, q)` of `zetaDP` at a node with adhesion `adh`. -/
abbrev ZetaEntry (tw W : ℕ) := ℕ × ℕ × Finset (Sym2 ℕ) × BKState tw W

/-- Number of words occupied by one flat `zetaDP` entry:
`[s, dHi, dLo, W_mat((ell + 1)^2), q_bk(bkStateWords tw W)]`. -/
def zetaEntryWords (tw W ell : ℕ) : ℕ :=
  3 + (ell + 1) * (ell + 1) + bkStateWords tw W

/-- Upper bound on the number of pairwise non-equivalent `(W, q)` entries in a `zetaDP` table. -/
def zetaMaxEntries (tw W ell : ℕ) : ℕ :=
  2 ^ ((ell + 1) * (ell + 1)) * bkMaxStates tw W

/-- Scratch words needed by `zetaInsert` (`bkCharIso` workspace). -/
def zetaInsScrWords (tw W : ℕ) : ℕ :=
  3 * bkMaxNodes W + 2 * (2 * tw + 3) + (2 * tw + 3) * (2 * tw + 3)

/-- Encode one `ZetaEntry tw W` into `zetaEntryWords tw W ell` words. The depth sum `d` is kept as
its two digits `d / L` and `d % L` in base `L`. -/
noncomputable def encodeZetaEntry (L tw W ell : ℕ) (adh : Finset ℕ) (e : ZetaEntry tw W) :
    List ℕ :=
  [e.1, e.2.1 / L, e.2.1 % L] ++ encodeClAdj (ell + 1) ⟨adh, e.2.2.1⟩ ++
    encodeBKState tw W e.2.2.2

/-- Encode a list of `ZetaEntry tw W` entries contiguously. -/
noncomputable def encodeZetaTable (L tw W ell : ℕ) (adh : Finset ℕ) (es : List (ZetaEntry tw W)) :
    List ℕ :=
  es.flatMap (encodeZetaEntry L tw W ell adh)

lemma encodeZetaEntry_length {L tw W ell : ℕ} {adh : Finset ℕ} {e : ZetaEntry tw W} :
    (encodeZetaEntry L tw W ell adh e).length = zetaEntryWords tw W ell := by
  unfold encodeZetaEntry zetaEntryWords
  rw [List.length_append, List.length_append, encodeClAdj_length, encodeBKState_length]
  simp

lemma encodeZetaTable_length {L tw W ell : ℕ} {adh : Finset ℕ} {es : List (ZetaEntry tw W)} :
    (encodeZetaTable L tw W ell adh es).length = es.length * zetaEntryWords tw W ell := by
  induction es with
  | nil => simp [encodeZetaTable]
  | cons a t ih =>
    simp only [encodeZetaTable, List.flatMap_cons, List.length_append, encodeZetaEntry_length]
    change zetaEntryWords tw W ell + (encodeZetaTable L tw W ell adh t).length = _
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Split `Assn.list p (encodeZetaEntry L tw W ell adh e)` into `[s, dHi, dLo]`, `W_mat`, and
`q_bk`. -/
lemma assn_encodeZetaEntry_split {L tw W ell : ℕ} {adh : Finset ℕ} {e : ZetaEntry tw W} (p : ℕ) :
    Assn.list p (encodeZetaEntry L tw W ell adh e) =
      Assn.list p [e.1, e.2.1 / L, e.2.1 % L] *
      Assn.list (p + 3) (encodeClAdj (ell + 1) ⟨adh, e.2.2.1⟩) *
      Assn.list (p + 3 + (ell + 1) * (ell + 1)) (encodeBKState tw W e.2.2.2) := by
  unfold encodeZetaEntry
  rw [Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, encodeClAdj_length]
  have h1 : p + (1 + 1 + 1) = p + 3 := by wr_omega
  have h2 : p + (1 + 1 + 1 + (ell + 1) * (ell + 1)) = p + 3 + (ell + 1) * (ell + 1) := by wr_omega
  rw [h1, h2]

/-- Split `Assn.list p (encodeZetaTable ... es)` around entry `i < es.length`. -/
lemma assn_encodeZetaTable_split_at {L tw W ell : ℕ} {adh : Finset ℕ}
    {es : List (ZetaEntry tw W)} (p : ℕ) {i : ℕ} (hi : i < es.length) :
    let Z := zetaEntryWords tw W ell
    Assn.list p (encodeZetaTable L tw W ell adh es) =
      Assn.list p (encodeZetaTable L tw W ell adh (es.take i)) *
      Assn.list (p + i * Z) (encodeZetaEntry L tw W ell adh (es[i]'hi)) *
      Assn.list (p + (i + 1) * Z) (encodeZetaTable L tw W ell adh (es.drop (i + 1))) := by
  intro Z
  have hes : es = es.take i ++ [es[i]'hi] ++ es.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hes]
  simp only [encodeZetaTable, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Assn.list_append, Assn.list_append]
  have hlen1 : ((es.take i).flatMap (encodeZetaEntry L tw W ell adh)).length = i * Z := by
    change (encodeZetaTable L tw W ell adh (es.take i)).length = i * Z
    rw [encodeZetaTable_length, List.length_take, Nat.min_eq_left (le_of_lt hi)]
  have hlen2 : (encodeZetaEntry L tw W ell adh (es[i]'hi)).length = Z := encodeZetaEntry_length
  rw [List.length_append, hlen1, hlen2]
  have hadd : i * Z + Z = (i + 1) * Z := by ring
  rw [hadd]

/-! ### Two digits for the depth sum -/

/-- **The two-digit order is the order of the number.** For digits `dLo₁, dLo₂ < L`, the pair
`(dHi₁, dLo₁)` is lexicographically below `(dHi₂, dLo₂)` exactly when `dHi₁ * L + dLo₁` is below
`dHi₂ * L + dLo₂`. -/
lemma zetaDigits_lt_iff {L dHi₁ dLo₁ dHi₂ dLo₂ : ℕ} (h₁ : dLo₁ < L) (h₂ : dLo₂ < L) :
    (dHi₁ < dHi₂ ∨ dHi₁ = dHi₂ ∧ dLo₁ < dLo₂) ↔ dHi₁ * L + dLo₁ < dHi₂ * L + dLo₂ := by
  constructor
  · rintro (hlt | ⟨rfl, hlt⟩)
    · -- `dHi₁ * L + dLo₁ < (dHi₁ + 1) * L ≤ dHi₂ * L ≤ dHi₂ * L + dLo₂`.
      have : (dHi₁ + 1) * L ≤ dHi₂ * L := Nat.mul_le_mul_right L hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      wr_omega
    · wr_omega
  · intro hlt
    rcases Nat.lt_trichotomy dHi₁ dHi₂ with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by subst h; wr_omega⟩
    · -- `dHi₂ < dHi₁` would put `dHi₂ * L + dLo₂` below `dHi₁ * L + dLo₁`.
      have : (dHi₂ + 1) * L ≤ dHi₁ * L := Nat.mul_le_mul_right L h
      rw [Nat.add_mul, Nat.one_mul] at this
      wr_omega

/-- The digits `d / L` and `d % L` compare as `d` does. For `L = 0` the digits are `0` and `d`. For
`0 < L` this is `zetaDigits_lt_iff`, since `d = d / L * L + d % L` with `d % L < L`. -/
lemma zetaDigits_div_mod_lt_iff (L d₁ d₂ : ℕ) :
    (d₁ / L < d₂ / L ∨ d₁ / L = d₂ / L ∧ d₁ % L < d₂ % L) ↔ d₁ < d₂ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have h := zetaDigits_lt_iff (dHi₁ := d₁ / L) (dHi₂ := d₂ / L)
      (Nat.mod_lt d₁ hL) (Nat.mod_lt d₂ hL)
    rwa [Nat.div_add_mod', Nat.div_add_mod'] at h

/-- Two numbers are equal exactly when their digits `d / L` and `d % L` are. -/
lemma zetaDigits_eq_iff (L d₁ d₂ : ℕ) : (d₁ / L = d₂ / L ∧ d₁ % L = d₂ % L) ↔ d₁ = d₂ := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← Nat.div_add_mod' d₁ L, ← Nat.div_add_mod' d₂ L, h1, h2]
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The digits of a sum: add the low digits, and carry their quotient by `L` to the high digit. -/
lemma zetaDigits_add (L d₁ d₂ : ℕ) :
    (d₁ + d₂) / L = d₁ / L + d₂ / L + (d₁ % L + d₂ % L) / L ∧
      (d₁ + d₂) % L = (d₁ % L + d₂ % L) % L := by
  refine ⟨?_, Nat.add_mod d₁ d₂ L⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · -- `d₁ + d₂ = (d₁ % L + d₂ % L) + L * (d₁ / L + d₂ / L)`.
    have hsum : d₁ + d₂ = (d₁ % L + d₂ % L) + L * (d₁ / L + d₂ / L) := by
      have e1 := Nat.mod_add_div d₁ L
      have e2 := Nat.mod_add_div d₂ L
      rw [Nat.mul_add]
      wr_omega
    rw [hsum, Nat.add_mul_div_left _ _ hL]
    wr_omega

/-- Two `ZetaEntry`s refer to the same `(W, q)` key iff their boundary edge sets agree and their
BK states are characteristic-isomorphic. -/
def ZetaKeyEq {tw W : ℕ} (e₁ e₂ : ZetaEntry tw W) : Prop :=
  e₁.2.2.1 = e₂.2.2.1 ∧ BKCharIso e₁.2.2.2 e₂.2.2.2

/-- Lexicographic strict comparison on `(s, d)`. -/
def zetaLexLtBool (s₁ d₁ s₂ d₂ : ℕ) : Bool :=
  decide (s₁ < s₂ ∨ (s₁ = s₂ ∧ d₁ < d₂))

lemma zetaLexLtBool_iff (s₁ d₁ s₂ d₂ : ℕ) :
    zetaLexLtBool s₁ d₁ s₂ d₂ = true ↔ dpVal s₁ d₁ < dpVal s₂ d₂ := by
  unfold zetaLexLtBool dpVal
  rw [decide_eq_true_eq]
  change (s₁ < s₂ ∨ s₁ = s₂ ∧ d₁ < d₂) ↔
    ((toLex (s₁, d₁) : ℕ ×ₗ ℕ) : WithTop (ℕ ×ₗ ℕ)) < ((toLex (s₂, d₂) : ℕ ×ₗ ℕ) : WithTop (ℕ ×ₗ ℕ))
  rw [WithTop.coe_lt_coe, Prod.Lex.lt_iff]
  simp

/-- Lexicographic strict comparison on `(s, dHi, dLo)`. -/
def zetaDigitLexLtBool (s₁ dHi₁ dLo₁ s₂ dHi₂ dLo₂ : ℕ) : Bool :=
  decide (s₁ < s₂ ∨ s₁ = s₂ ∧ (dHi₁ < dHi₂ ∨ dHi₁ = dHi₂ ∧ dLo₁ < dLo₂))

/-- Comparing `(s, d / L, d % L)` is comparing `(s, d)` (`zetaDigits_div_mod_lt_iff`). -/
lemma zetaDigitLexLtBool_div_mod (L s₁ d₁ s₂ d₂ : ℕ) :
    zetaDigitLexLtBool s₁ (d₁ / L) (d₁ % L) s₂ (d₂ / L) (d₂ % L) = zetaLexLtBool s₁ d₁ s₂ d₂ := by
  unfold zetaDigitLexLtBool zetaLexLtBool
  simp only [zetaDigits_div_mod_lt_iff]

/-- Update one existing entry `e` with candidate `cand` if keys match and `cand <_lex e`. -/
noncomputable def zetaUpdateOne {tw W : ℕ} (cand e : ZetaEntry tw W) : ZetaEntry tw W :=
  if ZetaKeyEq e cand then
    if zetaLexLtBool cand.1 cand.2.1 e.1 e.2.1 then (cand.1, cand.2.1, e.2.2.1, e.2.2.2) else e
  else e

/-- Prefix update used as the loop invariant for `zetaInsert`. -/
noncomputable def zetaUpdatePrefix {tw W : ℕ} (es : List (ZetaEntry tw W)) (cand : ZetaEntry tw W) (i : ℕ) :
    List (ZetaEntry tw W) :=
  (es.take i).map (zetaUpdateOne cand) ++ es.drop i

/-- Pure online min-insert model matching `zetaInsert`. -/
noncomputable def zetaInsertModel {tw W : ℕ} (es : List (ZetaEntry tw W)) (cand : ZetaEntry tw W) :
    List (ZetaEntry tw W) :=
  if ∃ e ∈ es, ZetaKeyEq e cand then
    es.map (zetaUpdateOne cand)
  else
    es ++ [cand]

lemma zetaUpdateOne_key {tw W : ℕ} (cand e : ZetaEntry tw W) :
    (zetaUpdateOne cand e).2.2 = e.2.2 := by
  unfold zetaUpdateOne; split_ifs <;> rfl

lemma zetaUpdatePrefix_length {tw W : ℕ} (es : List (ZetaEntry tw W)) (cand : ZetaEntry tw W) (i : ℕ) :
    (zetaUpdatePrefix es cand i).length = es.length := by
  unfold zetaUpdatePrefix
  rw [List.length_append, List.length_map, List.length_take, List.length_drop]
  wr_omega

lemma zetaUpdatePrefix_getElem_ge {tw W : ℕ} {es : List (ZetaEntry tw W)} {cand : ZetaEntry tw W}
    {i j : ℕ} (hij : i ≤ j) (hj : j < es.length) :
    (zetaUpdatePrefix es cand i)[j]'(by rw [zetaUpdatePrefix_length]; exact hj) = es[j]'hj := by
  have ht : ((es.take i).map (zetaUpdateOne cand)).length = i := by
    rw [List.length_map, List.length_take]; wr_omega
  have hge : ((es.take i).map (zetaUpdateOne cand)).length ≤ j := by wr_omega
  have hlen : j < ((es.take i).map (zetaUpdateOne cand) ++ es.drop i).length := by
    rw [List.length_append, ht, List.length_drop]; wr_omega
  change ((es.take i).map (zetaUpdateOne cand) ++ es.drop i)[j]'hlen = es[j]'hj
  rw [List.getElem_append_right hge]
  have hmin : min i es.length = i := Nat.min_eq_left (by wr_omega)
  simp [List.getElem_drop, hmin, Nat.add_sub_of_le hij]

lemma zetaUpdatePrefix_step {tw W : ℕ} {es : List (ZetaEntry tw W)} {cand : ZetaEntry tw W}
    {i : ℕ} (hi : i < es.length) :
    (zetaUpdatePrefix es cand i).take i ++ [zetaUpdateOne cand (es[i]'hi)] ++
      (zetaUpdatePrefix es cand i).drop (i + 1) = zetaUpdatePrefix es cand (i + 1) := by
  unfold zetaUpdatePrefix
  have ht : ((es.take i).map (zetaUpdateOne cand)).length = i := by
    rw [List.length_map, List.length_take]; wr_omega
  have htake : ((es.take i).map (zetaUpdateOne cand) ++ es.drop i).take i =
      (es.take i).map (zetaUpdateOne cand) := by
    rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  have hdrop : ((es.take i).map (zetaUpdateOne cand) ++ es.drop i).drop (i + 1) =
      es.drop (i + 1) := by
    rw [List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append, ht, List.drop_drop]
    have : i + (i + 1 - i) = i + 1 := by wr_omega
    rw [this]
  rw [htake, hdrop, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_singleton, List.append_assoc]

lemma zetaUpdatePrefix_all_of_not_exists {tw W : ℕ} {es : List (ZetaEntry tw W)} {cand : ZetaEntry tw W}
    (hno : ¬ ∃ e ∈ es, ZetaKeyEq e cand) :
    zetaUpdatePrefix es cand es.length = es := by
  unfold zetaUpdatePrefix
  rw [List.take_of_length_le le_rfl, List.drop_of_length_le le_rfl, List.append_nil]
  conv_rhs => rw [← List.map_id es]
  refine List.map_congr_left fun e he => ?_
  have hne : ¬ ZetaKeyEq e cand := fun h => hno ⟨e, he, h⟩
  simp [zetaUpdateOne, hne]

/-- Representation invariant for a `zetaDP` table `es` relative to a mathematical table
`zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal` (invariant under `BKCharIso`). -/
def ZetaTableRep (tw W : ℕ) (adh : Finset ℕ) (es : List (ZetaEntry tw W))
    (zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal) : Prop :=
  es.Pairwise (fun a b => ¬ ZetaKeyEq a b) ∧
  (∀ e ∈ es, e.2.2.1 ⊆ pairFinset adh ∧ zetaFn e.2.2.2 e.2.2.1 = dpVal e.1 e.2.1) ∧
  (∀ q W_e s d, zetaFn q W_e = dpVal s d →
    ∃ e ∈ es, e.2.2.1 = W_e ∧ BKCharIso e.2.2.2 q ∧ e.1 = s ∧ e.2.1 = d)

/-- Pointwise min update of `zetaFn` by one candidate `cand`. -/
noncomputable def zetaFnUpdate {tw W : ℕ} (zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal)
    (cand : ZetaEntry tw W) : BKState tw W → Finset (Sym2 ℕ) → DPVal :=
  fun q W_e =>
    if W_e = cand.2.2.1 ∧ BKCharIso q cand.2.2.2 then
      min (zetaFn q W_e) (dpVal cand.1 cand.2.1)
    else zetaFn q W_e

lemma zetaInsertModel_spec {tw W : ℕ} {adh : Finset ℕ} {es : List (ZetaEntry tw W)}
    {zetaFn : BKState tw W → Finset (Sym2 ℕ) → DPVal} {cand : ZetaEntry tw W}
    (hiso_inv : ∀ q₁ q₂ W_e, BKCharIso q₁ q₂ → zetaFn q₁ W_e = zetaFn q₂ W_e)
    (hrep : ZetaTableRep tw W adh es zetaFn)
    (hcandW : cand.2.2.1 ⊆ pairFinset adh) :
    ZetaTableRep tw W adh (zetaInsertModel es cand) (zetaFnUpdate zetaFn cand) := by
  rcases hrep with ⟨hpw, hsound, hcomp⟩
  have hdp_inj : ∀ s₁ d₁ s₂ d₂, dpVal s₁ d₁ = dpVal s₂ d₂ → s₁ = s₂ ∧ d₁ = d₂ := by
    intro s₁ d₁ s₂ d₂ h
    unfold dpVal at h
    have h1 : toLex (s₁, d₁) = toLex (s₂, d₂) := Option.some.inj h
    have h2 : (s₁, d₁) = (s₂, d₂) := by simpa using h1
    exact Prod.mk.inj h2
  by_cases hhit : ∃ e ∈ es, ZetaKeyEq e cand
  · simp only [zetaInsertModel, hhit, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hpw.imp fun {a b} hne heq => hne (by
        rcases heq with ⟨hW, hQ⟩
        have ha := zetaUpdateOne_key cand a
        have hb := zetaUpdateOne_key cand b
        exact ⟨(congrArg Prod.fst ha).symm.trans (hW.trans (congrArg Prod.fst hb)),
          (congrArg Prod.snd ha) ▸ (congrArg Prod.snd hb) ▸ hQ⟩)
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      obtain ⟨heW, heVal⟩ := hsound e he
      dsimp only [zetaUpdateOne, zetaFnUpdate]
      by_cases hk : ZetaKeyEq e cand
      · by_cases hlt : zetaLexLtBool cand.1 cand.2.1 e.1 e.2.1 = true
        · have hcond : e.2.2.1 = cand.2.2.1 ∧ BKCharIso e.2.2.2 cand.2.2.2 := hk
          have hupd : (if ZetaKeyEq e cand then
              if zetaLexLtBool cand.1 cand.2.1 e.1 e.2.1 = true then (cand.1, cand.2.1, e.2.2.1, e.2.2.2) else e
              else e) = (cand.1, cand.2.1, e.2.2.1, e.2.2.2) := by simp [hk, hlt]
          rw [hupd]
          refine ⟨heW, ?_⟩
          split_ifs with hc
          · rw [heVal]; exact min_eq_right (le_of_lt ((zetaLexLtBool_iff _ _ _ _).mp hlt))
          · exact absurd hcond hc
        · have hcond : e.2.2.1 = cand.2.2.1 ∧ BKCharIso e.2.2.2 cand.2.2.2 := hk
          have hupd : (if ZetaKeyEq e cand then
              if zetaLexLtBool cand.1 cand.2.1 e.1 e.2.1 = true then (cand.1, cand.2.1, e.2.2.1, e.2.2.2) else e
              else e) = e := by simp [hk, hlt]
          rw [hupd]
          refine ⟨heW, ?_⟩
          split_ifs
          · rw [heVal]
            have hge : dpVal e.1 e.2.1 ≤ dpVal cand.1 cand.2.1 :=
              le_of_not_gt fun h => hlt ((zetaLexLtBool_iff _ _ _ _).mpr h)
            exact min_eq_left hge
      · have hupd : (if ZetaKeyEq e cand then
            if zetaLexLtBool cand.1 cand.2.1 e.1 e.2.1 = true then (cand.1, cand.2.1, e.2.2.1, e.2.2.2) else e
            else e) = e := by simp [hk]
        rw [hupd]
        refine ⟨heW, ?_⟩
        split_ifs with hc
        · exact absurd hc hk
        · exact heVal
    · intro q W_e s d hval
      dsimp only [zetaFnUpdate] at hval
      by_cases hk : W_e = cand.2.2.1 ∧ BKCharIso q cand.2.2.2
      · split_ifs at hval
        obtain ⟨e, he, hek⟩ := hhit
        obtain ⟨_, heVal⟩ := hsound e he
        have hzq : zetaFn q W_e = dpVal e.1 e.2.1 := by
          rw [hk.1, ← hek.1, ← heVal]
          exact hiso_inv q e.2.2.2 e.2.2.1 (bkCharIso_trans hk.2 (bkCharIso_symm hek.2))
        rw [hzq] at hval
        refine ⟨zetaUpdateOne cand e, List.mem_map_of_mem he, ?_⟩
        dsimp only [zetaUpdateOne]
        by_cases hlt : zetaLexLtBool cand.1 cand.2.1 e.1 e.2.1 = true
        · simp only [hek, hlt, ↓reduceIte]
          have hmin : min (dpVal e.1 e.2.1) (dpVal cand.1 cand.2.1) = dpVal cand.1 cand.2.1 :=
            min_eq_right (le_of_lt ((zetaLexLtBool_iff _ _ _ _).mp hlt))
          rw [hmin] at hval
          obtain ⟨h1, h2⟩ := hdp_inj _ _ _ _ hval
          exact ⟨hek.1.trans hk.1.symm, bkCharIso_trans hek.2 (bkCharIso_symm hk.2), h1, h2⟩
        · simp only [hek, hlt, ↓reduceIte]
          have hmin : min (dpVal e.1 e.2.1) (dpVal cand.1 cand.2.1) = dpVal e.1 e.2.1 :=
            min_eq_left (le_of_not_gt fun h => hlt ((zetaLexLtBool_iff _ _ _ _).mpr h))
          rw [hmin] at hval
          obtain ⟨h1, h2⟩ := hdp_inj _ _ _ _ hval
          exact ⟨hek.1.trans hk.1.symm, bkCharIso_trans hek.2 (bkCharIso_symm hk.2), h1, h2⟩
      · split_ifs at hval
        obtain ⟨e, he, heW, heQ, hs, hd⟩ := hcomp q W_e s d hval
        have hnek : ¬ ZetaKeyEq e cand := fun h =>
          hk ⟨heW.symm.trans h.1, bkCharIso_trans (bkCharIso_symm heQ) h.2⟩
        refine ⟨zetaUpdateOne cand e, List.mem_map_of_mem he, ?_⟩
        simp [zetaUpdateOne, hnek, heW, heQ, hs, hd]
  · simp only [zetaInsertModel, hhit, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact fun h => hhit ⟨a, ha, h⟩⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨heW, heVal⟩ := hsound e he
        have hnek : ¬ (e.2.2.1 = cand.2.2.1 ∧ BKCharIso e.2.2.2 cand.2.2.2) :=
          fun h => hhit ⟨e, he, h⟩
        exact ⟨heW, by simp [zetaFnUpdate, hnek, heVal]⟩
      · rw [List.mem_singleton.mp he]
        refine ⟨hcandW, ?_⟩
        dsimp only [zetaFnUpdate]
        have hself : cand.2.2.1 = cand.2.2.1 ∧ BKCharIso cand.2.2.2 cand.2.2.2 := ⟨rfl, bkCharIso_refl _⟩
        split_ifs
        have htop : zetaFn cand.2.2.2 cand.2.2.1 = ⊤ := by
          cases hz : zetaFn cand.2.2.2 cand.2.2.1 with
          | none => rfl
          | some p =>
            obtain ⟨e, he, heW, heQ, _, _⟩ := hcomp cand.2.2.2 cand.2.2.1 (ofLex p).1 (ofLex p).2 (by simpa [dpVal] using hz)
            exact absurd ⟨e, he, heW, heQ⟩ hhit
        rw [htop, min_top_left]
    · intro q W_e s d hval
      dsimp only [zetaFnUpdate] at hval
      by_cases hk : W_e = cand.2.2.1 ∧ BKCharIso q cand.2.2.2
      · split_ifs at hval
        have htop : zetaFn q W_e = ⊤ := by
          cases hz : zetaFn q W_e with
          | none => rfl
          | some p =>
            obtain ⟨e, he, heW, heQ, _, _⟩ := hcomp q W_e (ofLex p).1 (ofLex p).2 (by simpa [dpVal] using hz)
            exact absurd ⟨e, he, heW.trans hk.1, bkCharIso_trans heQ hk.2⟩ hhit
        rw [htop, min_top_left] at hval
        obtain ⟨h1, h2⟩ := hdp_inj _ _ _ _ hval
        exact ⟨cand, List.mem_append_right _ (List.mem_singleton_self _),
          hk.1.symm, bkCharIso_symm hk.2, h1, h2⟩
      · split_ifs at hval
        obtain ⟨e, he, heW, heQ, hs, hd⟩ := hcomp q W_e s d hval
        exact ⟨e, List.mem_append_left _ he, heW, heQ, hs, hd⟩

/-- Exact equality of encoded `W` matrices when `W₁, W₂ ⊆ pairFinset adh` (`adh.card ≤ ell + 1`). -/
lemma encodeClAdj_eq_iff_of_subset_pairFinset {ell : ℕ} {adh : Finset ℕ}
    (hcard : adh.card ≤ ell + 1) {W₁ W₂ : Finset (Sym2 ℕ)}
    (hW₁ : W₁ ⊆ pairFinset adh) (hW₂ : W₂ ⊆ pairFinset adh) :
    encodeClAdj (ell + 1) ⟨adh, W₁⟩ = encodeClAdj (ell + 1) ⟨adh, W₂⟩ ↔ W₁ = W₂ := by
  constructor
  · intro heq
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hp : s(u, v) ∈ pairFinset adh
      · obtain ⟨hne, hu, hv⟩ := mem_pairFinset_iff.mp hp
        wr_set vs := adh.sort (· ≤ ·)
        have hu_vs : u ∈ vs := (Finset.mem_sort _).mpr hu
        have hv_vs : v ∈ vs := (Finset.mem_sort _).mpr hv
        wr_set i := vs.idxOf u
        wr_set j := vs.idxOf v
        have hi_lt : i < vs.length := List.idxOf_lt_length_iff.mpr hu_vs
        have hj_lt : j < vs.length := List.idxOf_lt_length_iff.mpr hv_vs
        have hvs_len : vs.length = adh.card := Finset.length_sort _
        have hi_B : i < ell + 1 := by wr_omega
        have hj_B : j < ell + 1 := by wr_omega
        have h1 := encodeClAdj_getD (M := ell + 1) (H := ⟨adh, W₁⟩) hi_B hj_B
        have h2 := encodeClAdj_getD (M := ell + 1) (H := ⟨adh, W₂⟩) hi_B hj_B
        have hget : (encodeClAdj (ell + 1) ⟨adh, W₁⟩).getD (i * (ell + 1) + j) 0 =
            (encodeClAdj (ell + 1) ⟨adh, W₂⟩).getD (i * (ell + 1) + j) 0 := by
          simp [heq]
        rw [h1, h2] at hget
        have hvi : (adh.sort (· ≤ ·))[i]? = some u := by
          rw [List.getElem?_eq_getElem hi_lt, List.getElem_idxOf hi_lt]
        have hvj : (adh.sort (· ≤ ·))[j]? = some v := by
          rw [List.getElem?_eq_getElem hj_lt, List.getElem_idxOf hj_lt]
        rw [hvi, hvj] at hget
        have hiff : (⟨adh, W₁⟩ : FinGraph).toSimpleGraph.Adj u v ↔
            (⟨adh, W₂⟩ : FinGraph).toSimpleGraph.Adj u v := by
          by_cases a1 : (⟨adh, W₁⟩ : FinGraph).toSimpleGraph.Adj u v <;>
          by_cases a2 : (⟨adh, W₂⟩ : FinGraph).toSimpleGraph.Adj u v
          · exact iff_of_true a1 a2
          · simp [a1, a2] at hget
          · simp [a1, a2] at hget
          · exact iff_of_false a1 a2
        simpa [FinGraph.toSimpleGraph, hne, hu, hv] using hiff
      · constructor
        · intro h; exact absurd (hW₁ h) hp
        · intro h; exact absurd (hW₂ h) hp
  · rintro rfl; rfl

/-- At the root (`adh = ∅`), `emptyBKState tw W` is the unique BK state with `0` nodes, so
`encodeBKState tw W q` has leading word `0` iff `BKCharIso q (emptyBKState tw W)`! -/
lemma bkState_zero_nodes_iff_iso_empty {tw W : ℕ} (q : BKState tw W) :
    (encodeBKState tw W q).getD 0 0 = 0 ↔ BKCharIso q (emptyBKState tw W) := by
  have h0 : (encodeBKState tw W q).getD 0 0 = q.1.1 := encodeBKState_getD_zero tw W q
  rw [h0]
  constructor
  · intro hsz
    refine ⟨⟨fun i => Fin.elim0 (hsz ▸ i), fun i => Fin.elim0 i, fun i => Fin.elim0 (hsz ▸ i),
        fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 (hsz ▸ i), fun i => Fin.elim0 (hsz ▸ i), fun i => Fin.elim0 (hsz ▸ i)⟩
  · rintro ⟨e, _, _, _⟩
    have hcard := Fintype.card_congr e
    simp [emptyBKState] at hcard
    exact hcard

end ZetaDPMath

/-! ## Section 2: Verified Deterministic Word-RAM Procedures (`zetaDPMod`) -/

section ZetaDPProcs

/-- Decides `(s1, h1, l1) <_lex (s2, h2, l2)` in `O(1)`. -/
wram_def zetaLexLt (s1, h1, l1, s2, h2, l2) {
  if s1 < s2 {
    return 1
  }
  if s1 == s2 {
    if h1 < h2 {
      return 1
    }
    if h1 == h2 {
      if l1 < l2 {
        return 1
      }
    }
  }
  return 0
}

def zetaLexLtSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (s1, h1, l1, s2, h2, l2) args =>
    ⌜args = [s1, h1, l1, s2, h2, l2] ∧ 1 < 2 ^ ws⌝
  post := fun (s1, h1, l1, s2, h2, l2) args res =>
    ⌜args = [s1, h1, l1, s2, h2, l2] ∧
      res = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 then 1 else 0⌝

theorem zetaLexLt_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some zetaLexLt) :
    Meets ws prog f ((zetaLexLtSpec ws).withCost fun _ _ => 40) := by
  sep_enter ⟨s1, h1, l1, s2, h2, l2⟩ with hw
  sep_step -- if s1 < s2
  · have ht : zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true := by
      simp [zetaDigitLexLtBool, hcond]
    have hr : (1 : ℕ) = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true then 1 else 0 := by
      simp [ht]
    sep_step -- return 1
  · sep_step -- skip
    sep_step -- if s1 == s2
    · sep_step -- seq_assoc
      sep_step -- if h1 < h2
      · have ht : zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true := by
          simp [zetaDigitLexLtBool, hcond_1, hcond_2]
        have hr : (1 : ℕ) = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true then 1 else 0 := by
          simp [ht]
        sep_step -- return 1
      · sep_step -- skip
        sep_step -- if h1 == h2
        · sep_step -- if l1 < l2
          · have ht : zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true := by
              simp [zetaDigitLexLtBool, hcond_1, hcond_3, hcond_4]
            have hr : (1 : ℕ) = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true then 1 else 0 := by
              simp [ht]
            sep_step -- return 1
          · have hf : zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = false := by
              simp [zetaDigitLexLtBool, hcond, hcond_2, hcond_4]
            have hr : (0 : ℕ) = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true then 1 else 0 := by
              simp [hf]
            sep_step -- skip
            sep_step -- return 0
        · have hf : zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = false := by
            simp [zetaDigitLexLtBool, hcond, hcond_2, hcond_3]
          have hr : (0 : ℕ) = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true then 1 else 0 := by
            simp [hf]
          sep_step -- skip
          sep_step -- return 0
    · have hf : zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = false := by
        simp [zetaDigitLexLtBool, hcond, hcond_1]
      have hr : (0 : ℕ) = if zetaDigitLexLtBool s1 h1 l1 s2 h2 l2 = true then 1 else 0 := by
        simp [hf]
      sep_step -- skip
      sep_step -- return 0

/-- Scans the root `zetaDP` table `pTab[0..len*Z)` for the entry with `m = 0` nodes
(`emptyBKState`), returning its index `i < len`, or `len` if no such entry exists (`O(len + 1)`). -/
wram_def zetaFindRoot (pTab, len, Z, qOff) {
  i := 0
  while i < len {
    m := mem[pTab + i * Z + qOff]
    if m == 0 {
      return i
    }
    i := i + 1
  }
  return len
}

def zetaFindRootSpec (ws : ℕ) : Spec (Σ tw W : ℕ, ℕ × ℕ × Finset ℕ × List (ZetaEntry tw W)) where
  pre := fun ⟨tw, W, ell, L, adh, es⟩ args =>
    ⨆ (pTab : ℕ),
      let Z := zetaEntryWords tw W ell
      let qOff := 3 + (ell + 1) * (ell + 1)
      ⌜args = [pTab, es.length, Z, qOff] ∧
        es.length * Z + Z + 32 < 2 ^ ws⌝ *
      Assn.list pTab (encodeZetaTable L tw W ell adh es)
  post := fun ⟨tw, W, ell, L, adh, es⟩ args idx =>
    ⨆ (pTab : ℕ),
      let Z := zetaEntryWords tw W ell
      let qOff := 3 + (ell + 1) * (ell + 1)
      ⌜args = [pTab, es.length, Z, qOff] ∧
        idx ≤ es.length ∧
        (∀ j (hj : j < es.length), j < idx → ¬ BKCharIso (es[j]'hj).2.2.2 (emptyBKState tw W)) ∧
        (∀ hlt : idx < es.length, BKCharIso (es[idx]'hlt).2.2.2 (emptyBKState tw W))⌝ *
      Assn.list pTab (encodeZetaTable L tw W ell adh es)

private irreducible_def ZetaFindRootInv {tw W : ℕ} (es : List (ZetaEntry tw W)) (i : ℕ) : Prop :=
  i ≤ es.length ∧ ∀ j (hj : j < es.length), j < i → ¬ BKCharIso (es[j]'hj).2.2.2 (emptyBKState tw W)

theorem zetaFindRoot_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some zetaFindRoot) :
    Meets ws prog f
        ((zetaFindRootSpec ws).withCost fun ⟨_, _, _, _, _, es⟩ _ => 50 * es.length + 30) := by
  sep_enter ⟨tw, W, ell, L, adh, es⟩ with hws
  sep_words
  wr_set Z := zetaEntryWords tw W ell
  wr_set qOff := 3 + (ell + 1) * (ell + 1)
  have hZ_pos : 0 < Z := by dsimp only [Z, zetaEntryWords]; wr_omega
  have htab_len : (encodeZetaTable L tw W ell adh es).length = es.length * Z :=
      encodeZetaTable_length
  have hpTab_end : 0 < es.length → pTab + es.length * Z ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [htab_len]; exact Nat.mul_pos hpos hZ_pos)); wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pTab, es.length, Z, qOff, st.1, st.2],
      ZetaFindRootInv es st.1,
      50 * (es.length - st.1) + 12,
      [Assn.list pTab (encodeZetaTable L tw W ell adh es)]⟩ : SInv))
    (fun st => es.length - st.1)
    from (0, 0)
    with ⟨i, m0⟩
  · rw [ZetaFindRootInv_def] at hinv
    rcases hinv with ⟨hi_le, hprev⟩
    have hi_lt : i < es.length := by wr_omega
    have hiZ_lt : i * Z < es.length * Z := Nat.mul_lt_mul_of_pos_right hi_lt hZ_pos
    have hiZ_ws : i * Z < 2 ^ ws := by wr_omega
    have hpe_end : pTab + i * Z + Z ≤ 2 ^ ws := by
      have h1 := hpTab_end (by wr_omega)
      have h2 : (i + 1) * Z ≤ es.length * Z := Nat.mul_le_mul_right Z (by wr_omega)
      have h3 : i * Z + Z = (i + 1) * Z := by ring
      wr_omega
    have hpe_ws : pTab + i * Z < 2 ^ ws := by wr_omega
    have hq_ws : pTab + i * Z + qOff < 2 ^ ws := by
      have : qOff < Z := by dsimp only [qOff, Z, zetaEntryWords, bkStateWords]; wr_omega
      wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by
      have : i + 1 ≤ es.length := by wr_omega
      have : es.length ≤ es.length * Z := Nat.le_mul_of_pos_right _ hZ_pos; wr_omega
    sep_apply (assn_encodeZetaTable_split_at pTab hi_lt)
    sep_apply (assn_encodeZetaEntry_split (pTab + i * Z))
    have hbk_pos : 0 < (encodeBKState tw W (es[i]'hi_lt).2.2.2).length := by
      rw [encodeBKState_length]; unfold bkStateWords; wr_omega
    have hbk0 : (encodeBKState tw W (es[i]'hi_lt).2.2.2)[0]'hbk_pos =
        (encodeBKState tw W (es[i]'hi_lt).2.2.2).getD 0 0 := by simp [List.getD, hbk_pos]
    sep_step -- m := mem[pTab + i * Z + qOff]
    sep_apply (assn_encodeZetaEntry_split (pTab + i * Z)).symm
    sep_apply (assn_encodeZetaTable_split_at pTab hi_lt).symm
    sep_step -- if m == 0
    · have hiso : BKCharIso (es[i]'hi_lt).2.2.2 (emptyBKState tw W) :=
        (bkState_zero_nodes_iff_iso_empty _).mp (by rw [← hbk0, ← hm]; exact hcond_1)
      sep_step -- return i
    · have hnot : ¬ BKCharIso (es[i]'hi_lt).2.2.2 (emptyBKState tw W) := fun h =>
        hcond_1 (by rw [hm, hbk0]; exact (bkState_zero_nodes_iff_iso_empty _).mpr h)
      sep_step -- skip
      have hinv' : ZetaFindRootInv es (i + 1) := by
        rw [ZetaFindRootInv_def]
        refine ⟨by wr_omega, fun j hj hji => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hji) with hlt | rfl
        · exact hprev j hj hlt
        · exact hnot
      sep_step -- i := i + 1
  · rw [ZetaFindRootInv_def] at hinv
    rcases hinv with ⟨hi_le, hprev⟩
    have hi_eq : i = es.length := by wr_omega
    subst hi_eq
    sep_step -- return len

/-- Zero-loop helper checking whether entry at `pe` matches `(pCandW, pCandQ)` and updating
`(s, dHi, dLo)` in place if the candidate is lexicographically smaller. Returns `1` on key match,
`0` otherwise (`O(T_seq + T_iso + T_lex + 1)`). -/
wram_def zetaCheckOne (sliceEqP isoP lexLtP : ℕ)
    (pe, pCandW, pCandQ, cs, ch, cl, BB, qOff, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp) {
  eqW := sliceEqP(pe + 3, 0, pCandW, 0, BB)
  if eqW == 1 {
    eqQ := isoP(pe + qOff, pCandQ, tw, W, pperm, pbounds, pseen, pseq1, pseq2, pdp)
    if eqQ == 1 {
      es := mem[pe]
      eh := mem[pe + 1]
      el := mem[pe + 2]
      lt := lexLtP(cs, ch, cl, es, eh, el)
      if lt == 1 {
        mem[pe] := cs
        mem[pe + 1] := ch
        mem[pe + 2] := cl
        return 1
      } else {
        return 1
      }
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- Online deduplicating min-insert of candidate entry `pCand` into `pTab[0..len*Z)`, returning the
new length (`len` or `len + 1`). Uses `zetaCheckOne` and `copy`. -/
wram_def zetaInsert (checkP copyP : ℕ)
    (pTab, len, pCand, tw, W, ell, pScr) {
  B := ell + 1
  BB := B * B
  qOff := 3 + BB
  M := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  stride := W + 2 * tw + 6
  stW := 1 + M * stride
  Z := qOff + stW
  t3 := 2 * tw + 3
  pperm := pScr
  pbounds := pperm + M
  pseen := pbounds + M
  pseq1 := pseen + M
  pseq2 := pseq1 + t3
  pdp := pseq2 + t3
  cs := mem[pCand]
  ch := mem[pCand + 1]
  cl := mem[pCand + 2]
  pCandW := pCand + 3
  pCandQ := pCand + qOff
  found := 0
  i := 0
  while i < len {
    pe := pTab + i * Z
    hit := checkP(pe, pCandW, pCandQ, cs, ch, cl, BB, qOff, tw, W, pperm, pbounds, pseen, pseq1,
      pseq2, pdp)
    if hit == 1 {
      found := 1
    }
    i := i + 1
  }
  if found == 0 {
    dst := pTab + len * Z
    _r := copyP(pCand, dst, Z)
    return len + 1
  }
  return len
}

/-- Input bundle for `zetaCheckOneSpec`. -/
structure ZetaCheckOneIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  adh : Finset ℕ
  ei : ZetaEntry tw W
  cand : ZetaEntry tw W
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

/-- Specification for `zetaCheckOne`. -/
noncomputable def zetaCheckOneSpec (ws : ℕ) : Spec ZetaCheckOneIn where
  pre := fun d args =>
    ⨆ (pe : ℕ) (pCandW : ℕ) (pCandQ : ℕ)
      (pperm : ℕ) (pbounds : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      let B := d.ell + 1
      let BB := B * B
      let M := bkMaxNodes d.W
      let t3 := 2 * d.tw + 3
      ⌜args = [pe, pCandW, pCandQ, d.cand.1, d.cand.2.1 / d.L, d.cand.2.1 % d.L, BB, 3 + BB,
          d.tw, d.W, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
        d.adh.card ≤ B ∧
        d.ei.2.2.1 ⊆ pairFinset d.adh ∧
        d.cand.2.2.1 ⊆ pairFinset d.adh ∧
        zetaEntryWords d.tw d.W d.ell + t3 * t3 + 64 < 2 ^ ws⌝ *
      Assn.list pe (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.ei) *
      Assn.list pCandW (encodeClAdj B ⟨d.adh, d.cand.2.2.1⟩) *
      Assn.list pCandQ (encodeBKState d.tw d.W d.cand.2.2.2) *
      Assn.block pperm M * Assn.block pbounds M * Assn.block pseen M *
      Assn.block pseq1 t3 * Assn.block pseq2 t3 * Assn.block pdp (t3 * t3)
  post := fun d args hit =>
    ⨆ (pe : ℕ) (pCandW : ℕ) (pCandQ : ℕ)
      (pperm : ℕ) (pbounds : ℕ) (pseen : ℕ) (pseq1 : ℕ) (pseq2 : ℕ) (pdp : ℕ),
      let B := d.ell + 1
      let BB := B * B
      let M := bkMaxNodes d.W
      let t3 := 2 * d.tw + 3
      ⌜args = [pe, pCandW, pCandQ, d.cand.1, d.cand.2.1 / d.L, d.cand.2.1 % d.L, BB, 3 + BB,
          d.tw, d.W, pperm, pbounds, pseen, pseq1, pseq2, pdp] ∧
        hit = if ZetaKeyEq d.ei d.cand then 1 else 0⌝ *
      Assn.list pe (encodeZetaEntry d.L d.tw d.W d.ell d.adh (zetaUpdateOne d.cand d.ei)) *
      Assn.list pCandW (encodeClAdj B ⟨d.adh, d.cand.2.2.1⟩) *
      Assn.list pCandQ (encodeBKState d.tw d.W d.cand.2.2.2) *
      Assn.block pperm M * Assn.block pbounds M * Assn.block pseen M *
      Assn.block pseq1 t3 * Assn.block pseq2 t3 * Assn.block pdp (t3 * t3)

theorem zetaCheckOne_meets {ws : ℕ} {prog : Program} {f sliceEqP isoP lexLtP : ℕ}
    {Tseq : ℕ → ℕ} {Tiso : ℕ → ℕ → ℕ} {Tlex : ℕ}
    (hp : prog.procs[f]? = some (zetaCheckOne sliceEqP isoP lexLtP))
    (hseq : Meets ws prog sliceEqP ((sliceEqualSpec ws).withCost fun x _ => Tseq x.2.2.2.2))
    (hiso : Meets ws prog isoP ((bkCharModeSpec ws 0).withCost fun (_, _, tw, W) _ => Tiso tw W))
    (hlex : Meets ws prog lexLtP ((zetaLexLtSpec ws).withCost fun _ _ => Tlex)) :
    Meets ws prog f ((zetaCheckOneSpec ws).withCost fun d _ =>
      Tseq ((d.ell + 1) * (d.ell + 1)) + Tiso d.tw d.W + Tlex + 80) := by
  sep_enter d with hadh heiW hCandW hws
  sep_words
  wr_set B := d.ell + 1
  wr_set BB := B * B
  wr_set qOff := 3 + BB
  wr_set M := bkMaxNodes d.W
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set t3 := 2 * d.tw + 3
  have hZ_def : Z = qOff + bkStateWords d.tw d.W := by dsimp only [Z, qOff, BB, B, zetaEntryWords]
  have hst_pos : 1 ≤ bkStateWords d.tw d.W := by unfold bkStateWords; wr_omega
  have hZ_pos : 0 < Z := by wr_omega
  have hpe_end : pe + Z ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.ei).length = Z := encodeZetaEntry_length
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen]; exact hZ_pos)); rwa [hlen] at this
  have hpe1_ws : pe + 1 < 2 ^ ws := by wr_omega
  have hpe2_ws : pe + 2 < 2 ^ ws := by dsimp only [qOff] at hZ_def; wr_omega
  have hpe3_ws : pe + 3 < 2 ^ ws := by dsimp only [qOff] at hZ_def; wr_omega
  have hpeq_ws : pe + qOff < 2 ^ ws := by wr_omega
  have hpeq_assoc : pe + 3 + B * B = pe + qOff := by dsimp only [qOff, BB]; wr_omega
  have hws_iso : bkStateWords d.tw d.W + (2 * d.tw + 3) * (2 * d.tw + 3) + 16 < 2 ^ ws := by
    dsimp only [Z, zetaEntryWords, t3] at hws; wr_omega
  sep_apply (assn_encodeZetaEntry_split pe)
  sep_apply (show Assn.list (pe + 3 + B * B) (encodeBKState d.tw d.W d.ei.2.2.2) =
    Assn.list (pe + qOff) (encodeBKState d.tw d.W d.ei.2.2.2) from by rw [hpeq_assoc])
  have hW1_len : (encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩).length = BB := encodeClAdj_length B _
  have hW2_len : (encodeClAdj B ⟨d.adh, d.cand.2.2.1⟩).length = BB := encodeClAdj_length B _
  sep_step from (encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩, 0, encodeClAdj B ⟨d.adh, d.cand.2.2.1⟩, 0, BB)
  have hslice_iff : ((encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩).drop 0).take BB =
      ((encodeClAdj B ⟨d.adh, d.cand.2.2.1⟩).drop 0).take BB ↔ d.ei.2.2.1 = d.cand.2.2.1 := by
    rw [List.drop_zero, List.drop_zero, List.take_of_length_le (le_of_eq hW1_len),
      List.take_of_length_le (le_of_eq hW2_len)]
    exact encodeClAdj_eq_iff_of_subset_pairFinset hadh heiW hCandW
  sep_step -- if eqW == 1
  · have hWeq : d.ei.2.2.1 = d.cand.2.2.1 :=
      hslice_iff.mp (by rw [heqW] at hcond; simpa using hcond)
    wr_set m1 := (encodeBKState d.tw d.W d.ei.2.2.2).getD 0 0
    have hm1_eq : m1 = d.ei.2.2.2.1.1 := encodeBKState_getD_zero d.tw d.W d.ei.2.2.2
    have hm1_le : m1 ≤ M := by rw [hm1_eq]; exact Nat.lt_succ_iff.mp d.ei.2.2.2.1.2
    have hm2_le : (encodeBKState d.tw d.W d.cand.2.2.2).getD 0 0 ≤ M := by
      rw [encodeBKState_getD_zero]; exact Nat.lt_succ_iff.mp d.cand.2.2.2.1.2
    have hlen_q1 : (encodeBKState d.tw d.W d.ei.2.2.2).length = bkStateWords d.tw d.W :=
      encodeBKState_length d.tw d.W d.ei.2.2.2
    have hlen_q2 : (encodeBKState d.tw d.W d.cand.2.2.2).length = bkStateWords d.tw d.W :=
      encodeBKState_length d.tw d.W d.cand.2.2.2
    have hseq1_le : ∀ k < m1, (encodeBKState d.tw d.W d.ei.2.2.2).getD (1 + k * bkNodeWords d.tw d.W + d.W + 2) 0 ≤ 2 * d.tw + 3 :=
      fun k hk => encodeBKState_seqLen_le d.tw d.W d.ei.2.2.2 (hm1_eq ▸ hk)
    have hseq2_le : ∀ k < (encodeBKState d.tw d.W d.cand.2.2.2).getD 0 0,
        (encodeBKState d.tw d.W d.cand.2.2.2).getD (1 + k * bkNodeWords d.tw d.W + d.W + 2) 0 ≤ 2 * d.tw + 3 :=
      fun k hk => encodeBKState_seqLen_le d.tw d.W d.cand.2.2.2 (encodeBKState_getD_zero d.tw d.W d.cand.2.2.2 ▸ hk)
    have hsplit_m : ∀ p : ℕ, Assn.block p M = Assn.block p m1 * Assn.block (p + m1) (M - m1) := fun p => by
      rw [← Assn.block_add, Nat.add_sub_of_le hm1_le]
    sep_apply (hsplit_m pperm)
    sep_apply (hsplit_m pbounds)
    sep_apply (hsplit_m pseen)
    sep_step from (encodeBKState d.tw d.W d.ei.2.2.2, encodeBKState d.tw d.W d.cand.2.2.2, d.tw, d.W)
    sep_apply (hsplit_m pperm).symm
    sep_apply (hsplit_m pbounds).symm
    sep_apply (hsplit_m pseen).symm
    sep_step -- if eqQ == 1
    · have hQeq : BKCharIso d.ei.2.2.2 d.cand.2.2.2 := by
        rw [heqQ] at hcond_1
        exact (bufCharRel_encodeBKState_iso_iff d.ei.2.2.2 d.cand.2.2.2).mp (by simpa using hcond_1)
      have hkey : ZetaKeyEq d.ei d.cand := ⟨hWeq, hQeq⟩
      sep_step -- es := mem[pe]
      sep_step -- eh := mem[pe + 1]
      sep_step -- el := mem[pe + 2]
      sep_step from (d.cand.1, d.cand.2.1 / d.L, d.cand.2.1 % d.L, d.ei.1, d.ei.2.1 / d.L,
        d.ei.2.1 % d.L)
      have hlex_eq := zetaDigitLexLtBool_div_mod d.L d.cand.1 d.cand.2.1 d.ei.1 d.ei.2.1
      sep_step -- if lt == 1
      · have hlt_true : zetaLexLtBool d.cand.1 d.cand.2.1 d.ei.1 d.ei.2.1 = true := by
          rw [hlt, hlex_eq] at hcond_2; simpa using hcond_2
        sep_step -- mem[pe] := cs
        sep_step -- mem[pe + 1] := ch
        sep_step -- mem[pe + 2] := cl
        have hupd_eq : (d.cand.1, d.cand.2.1, d.ei.2.2.1, d.ei.2.2.2) = zetaUpdateOne d.cand d.ei := by
          simp [zetaUpdateOne, hkey, hlt_true]
        sep_apply (show Assn.list pe [d.cand.1, d.cand.2.1 / d.L, d.cand.2.1 % d.L] *
            Assn.list (pe + 3) (encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩) *
            Assn.list (pe + qOff) (encodeBKState d.tw d.W d.ei.2.2.2) =
          Assn.list pe
              (encodeZetaEntry d.L d.tw d.W d.ell d.adh (zetaUpdateOne d.cand d.ei)) from by
          rw [← hpeq_assoc, ← hupd_eq]
          exact (assn_encodeZetaEntry_split (e := (d.cand.1, d.cand.2.1, d.ei.2.2.1, d.ei.2.2.2)) pe).symm)
        have hhit_eq : 1 = if ZetaKeyEq d.ei d.cand then 1 else 0 := by simp [hkey]
        sep_step -- return 1
      · have hlt_false : zetaLexLtBool d.cand.1 d.cand.2.1 d.ei.1 d.ei.2.1 = false := by
          rw [hlt, hlex_eq] at hcond_2
          cases h : zetaLexLtBool d.cand.1 d.cand.2.1 d.ei.1 d.ei.2.1
          · rfl
          · simp [h] at hcond_2
        have hupd_eq : d.ei = zetaUpdateOne d.cand d.ei := by simp [zetaUpdateOne, hkey, hlt_false]
        sep_apply (show Assn.list pe [d.ei.1, d.ei.2.1 / d.L, d.ei.2.1 % d.L] *
            Assn.list (pe + 3) (encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩) *
            Assn.list (pe + qOff) (encodeBKState d.tw d.W d.ei.2.2.2) =
          Assn.list pe
              (encodeZetaEntry d.L d.tw d.W d.ell d.adh (zetaUpdateOne d.cand d.ei)) from by
          rw [← hpeq_assoc, ← hupd_eq]; exact (assn_encodeZetaEntry_split pe).symm)
        have hhit_eq : 1 = if ZetaKeyEq d.ei d.cand then 1 else 0 := by simp [hkey]
        sep_step -- return 1
    · have hQne : ¬ BKCharIso d.ei.2.2.2 d.cand.2.2.2 := fun h => by
        rw [heqQ] at hcond_1
        have hb := (bufCharRel_encodeBKState_iso_iff d.ei.2.2.2 d.cand.2.2.2).mpr h
        simp [hb] at hcond_1
      have hkey_ne : ¬ ZetaKeyEq d.ei d.cand := fun h => hQne h.2
      have hupd_eq : d.ei = zetaUpdateOne d.cand d.ei := by simp [zetaUpdateOne, hkey_ne]
      sep_apply (show Assn.list pe [d.ei.1, d.ei.2.1 / d.L, d.ei.2.1 % d.L] *
          Assn.list (pe + 3) (encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩) *
          Assn.list (pe + qOff) (encodeBKState d.tw d.W d.ei.2.2.2) =
        Assn.list pe (encodeZetaEntry d.L d.tw d.W d.ell d.adh (zetaUpdateOne d.cand d.ei)) from by
        rw [← hpeq_assoc, ← hupd_eq]; exact (assn_encodeZetaEntry_split pe).symm)
      have hhit_eq : 0 = if ZetaKeyEq d.ei d.cand then 1 else 0 := by simp [hkey_ne]
      sep_step -- return 0
  · have hWne : d.ei.2.2.1 ≠ d.cand.2.2.1 := fun h => by
      rw [heqW] at hcond
      have hs := hslice_iff.mpr h
      rw [List.drop_zero, List.drop_zero] at hs
      exact absurd hs (by simpa using hcond)
    have hkey_ne : ¬ ZetaKeyEq d.ei d.cand := fun h => hWne h.1
    have hupd_eq : d.ei = zetaUpdateOne d.cand d.ei := by simp [zetaUpdateOne, hkey_ne]
    sep_apply (show Assn.list pe [d.ei.1, d.ei.2.1 / d.L, d.ei.2.1 % d.L] *
        Assn.list (pe + 3) (encodeClAdj B ⟨d.adh, d.ei.2.2.1⟩) *
        Assn.list (pe + qOff) (encodeBKState d.tw d.W d.ei.2.2.2) =
      Assn.list pe (encodeZetaEntry d.L d.tw d.W d.ell d.adh (zetaUpdateOne d.cand d.ei)) from by
      rw [← hpeq_assoc, ← hupd_eq]; exact (assn_encodeZetaEntry_split pe).symm)
    have hhit_eq : 0 = if ZetaKeyEq d.ei d.cand then 1 else 0 := by simp [hkey_ne]
    sep_step -- return 0

/-- Input bundle for `zetaInsertSpec`. -/
structure ZetaInsertIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  adh : Finset ℕ
  es : List (ZetaEntry tw W)
  cand : ZetaEntry tw W
  cap : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

/-- Cost function for `bkCharIso` at `(tw, W)` (upper bound over all `m ≤ bkMaxNodes W`). -/
def zetaIsoCost (tw W : ℕ) : ℕ :=
  let M := bkMaxNodes W
  M ^ M * (M * (W + (tw + 1) * (tw + 1) + 1) + 1) + M + 1

private lemma block_split_zetaScr (pScr tw W : ℕ) :
    let M := bkMaxNodes W
    let t3 := 2 * tw + 3
    Assn.block pScr (zetaInsScrWords tw W) =
      Assn.block pScr M *
      Assn.block (pScr + M) M *
      Assn.block (pScr + M + M) M *
      Assn.block (pScr + M + M + M) t3 *
      Assn.block (pScr + M + M + M + t3) t3 *
      Assn.block (pScr + M + M + M + t3 + t3) (t3 * t3) := by
  intro M t3
  have htot : zetaInsScrWords tw W = M + M + M + t3 + t3 + t3 * t3 := by
    unfold zetaInsScrWords; dsimp only [M, t3]; ring
  rw [htot, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  have ha1 : pScr + (M + M) = pScr + M + M := by wr_omega
  have ha2 : pScr + (M + M + M) = pScr + M + M + M := by wr_omega
  have ha3 : pScr + (M + M + M + t3) = pScr + M + M + M + t3 := by wr_omega
  have ha4 : pScr + (M + M + M + t3 + t3) = pScr + M + M + M + t3 + t3 := by wr_omega
  rw [ha1, ha2, ha3, ha4]

private lemma block_pop_one_zeta {p len cap Z : ℕ} (hlt : len < cap) :
    Assn.block (p + len * Z) ((cap - len) * Z) =
      Assn.block (p + len * Z) Z *
      Assn.block (p + (len + 1) * Z) ((cap - (len + 1)) * Z) := by
  have h1 : (cap - len) * Z = Z + (cap - (len + 1)) * Z := by
    have : cap - len = 1 + (cap - (len + 1)) := by wr_omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have h2 : p + len * Z + Z = p + (len + 1) * Z := by
    rw [Nat.add_assoc, show len * Z + Z = (len + 1) * Z by ring]
  rw [h1, Assn.block_add, h2]

private lemma assn_encodeZetaTable_append_one {L tw W ell : ℕ} {adh : Finset ℕ}
    {es : List (ZetaEntry tw W)} {cand : ZetaEntry tw W} (p : ℕ) :
    Assn.list p (encodeZetaTable L tw W ell adh es) *
      Assn.list (p + es.length * zetaEntryWords tw W ell) (encodeZetaEntry L tw W ell adh cand) =
    Assn.list p (encodeZetaTable L tw W ell adh (es ++ [cand])) := by
  simp only [encodeZetaTable, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Assn.list_append]
  have hlen : (es.flatMap (encodeZetaEntry L tw W ell adh)).length =
      es.length * zetaEntryWords tw W ell :=
    encodeZetaTable_length
  rw [hlen]

/-- Specification for `zetaInsert`: deduplicating min-insert into a flat `zetaDP` table. -/
noncomputable def zetaInsertSpec (ws : ℕ) : Spec ZetaInsertIn where
  pre := fun d args =>
    ⨆ (pTab : ℕ) (pCand : ℕ) (pScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      ⌜args = [pTab, d.es.length, pCand, d.tw, d.W, d.ell, pScr] ∧
        d.adh.card ≤ d.ell + 1 ∧
        (∀ e ∈ d.es, e.2.2.1 ⊆ pairFinset d.adh) ∧
        d.cand.2.2.1 ⊆ pairFinset d.adh ∧
        d.es.length ≤ d.cap ∧
        (zetaInsertModel d.es d.cand).length ≤ d.cap ∧
        d.cap * Z + Z + zetaInsScrWords d.tw d.W + 64 < 2 ^ ws⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh d.es) *
      Assn.block (pTab + d.es.length * Z) ((d.cap - d.es.length) * Z) *
      Assn.list pCand (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.cand) *
      Assn.block pScr (zetaInsScrWords d.tw d.W)
  post := fun d args newLen =>
    ⨆ (pTab : ℕ) (pCand : ℕ) (pScr : ℕ),
      let Z := zetaEntryWords d.tw d.W d.ell
      let es' := zetaInsertModel d.es d.cand
      ⌜args = [pTab, d.es.length, pCand, d.tw, d.W, d.ell, pScr] ∧
        newLen = es'.length⌝ *
      Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh es') *
      Assn.block (pTab + es'.length * Z) ((d.cap - es'.length) * Z) *
      Assn.list pCand (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.cand) *
      Assn.block pScr (zetaInsScrWords d.tw d.W)

private irreducible_def ZetaInsertInv (d : ZetaInsertIn) (i found : ℕ) : Prop :=
  i ≤ d.es.length ∧
  found = if ∃ e ∈ d.es.take i, ZetaKeyEq e d.cand then 1 else 0

set_option maxHeartbeats 1200000 in
theorem zetaInsert_meets {ws : ℕ} {prog : Program} {f checkP copyP : ℕ}
    {Tchk : ZetaCheckOneIn → ℕ} {Tcopy : ℕ → ℕ}
    (hp : prog.procs[f]? = some (zetaInsert checkP copyP))
    (hchk : Meets ws prog checkP ((zetaCheckOneSpec ws).withCost fun d _ => Tchk d))
    (hchk_le : ∀ d : ZetaCheckOneIn, Tchk d ≤ Tchk ⟨d.tw, d.W, d.ell, d.adh, d.cand, d.cand, d.L⟩)
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length)) :
    Meets ws prog f ((zetaInsertSpec ws).withCost fun d _ =>
      d.es.length * (Tchk ⟨d.tw, d.W, d.ell, d.adh, d.cand, d.cand, d.L⟩ + 50) +
      Tcopy (zetaEntryWords d.tw d.W d.ell) + 220) := by
  sep_enter d with hadh hEsW hCandW hlen_cap hins_cap hws
  sep_apply (show Assn.block (pTab + d.es.length * zetaEntryWords d.tw d.W d.ell)
      ((d.cap - d.es.length) * zetaEntryWords d.tw d.W d.ell) =
    ⨆ initRem : List ℕ, ⌜initRem.length = (d.cap - d.es.length) * zetaEntryWords d.tw d.W d.ell⌝ *
      Assn.list (pTab + d.es.length * zetaEntryWords d.tw d.W d.ell) initRem from rfl)
  sep_apply (show Assn.block pScr (zetaInsScrWords d.tw d.W) =
    ⨆ initScr : List ℕ, ⌜initScr.length = zetaInsScrWords d.tw d.W⌝ * Assn.list pScr initScr from rfl)
  sep_words
  wr_set B := d.ell + 1
  wr_set BB := B * B
  wr_set qOff := 3 + BB
  wr_set M := bkMaxNodes d.W
  wr_set stride := bkNodeWords d.tw d.W
  wr_set stW := bkStateWords d.tw d.W
  wr_set Z := zetaEntryWords d.tw d.W d.ell
  wr_set t3 := 2 * d.tw + 3
  have hM_def : M = 2 * (d.W + 1) * (d.W + 1) + 7 * (d.W + 1) := by dsimp only [M, bkMaxNodes]; ring
  have hstr_def : stride = d.W + 2 * d.tw + 6 := rfl
  have hstW_def : stW = 1 + M * stride := rfl
  have hZ_def : Z = qOff + stW := by dsimp only [Z, qOff, stW, BB, B, zetaEntryWords, bkStateWords]
  have hZ_pos : 0 < Z := by dsimp only [Z, zetaEntryWords, bkStateWords]; wr_omega
  have hM_pos : 0 < M := by rw [hM_def]; wr_omega
  have hscr_pos : 0 < zetaInsScrWords d.tw d.W := by unfold zetaInsScrWords; dsimp only [M] at hM_pos; wr_omega
  have htab_len : (encodeZetaTable d.L d.tw d.W d.ell d.adh d.es).length = d.es.length * Z :=
      encodeZetaTable_length
  have hcand_len : (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.cand).length = Z :=
      encodeZetaEntry_length
  have hinitRem_len : initRem.length = (d.cap - d.es.length) * Z := by assumption
  have hinitScr_len : initScr.length = zetaInsScrWords d.tw d.W := by assumption
  have hpTab_end : 0 < d.cap → pTab + d.cap * Z ≤ 2 ^ ws := fun hcap_pos => by
    by_cases he0 : d.es.length = 0
    · have hne : initRem ≠ [] := List.ne_nil_of_length_pos (by rw [hinitRem_len, he0, Nat.sub_zero]; exact Nat.mul_pos hcap_pos hZ_pos)
      have := hwords_2 hne; rw [hinitRem_len, he0, Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at this; exact this
    · by_cases hrem : d.cap - d.es.length = 0
      · have hne : encodeZetaTable d.L d.tw d.W d.ell d.adh d.es ≠ [] :=
          List.ne_nil_of_length_pos (by rw [htab_len]; exact Nat.mul_pos (by wr_omega) hZ_pos)
        have := hwords hne; rw [htab_len] at this
        have hcap_eq : d.cap = d.es.length := by wr_omega
        rwa [hcap_eq]
      · have hne : initRem ≠ [] := List.ne_nil_of_length_pos (by rw [hinitRem_len]; exact Nat.mul_pos (by wr_omega) hZ_pos)
        have := hwords_2 hne; rw [hinitRem_len] at this
        have hsum : d.es.length * Z + (d.cap - d.es.length) * Z = d.cap * Z := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hlen_cap]
        wr_omega
  have hpCand_end : pCand + Z ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hcand_len]; exact hZ_pos)); rwa [hcand_len] at this
  have hpScr_end : pScr + zetaInsScrWords d.tw d.W ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hinitScr_len]; exact hscr_pos)); rwa [hinitScr_len] at this
  sep_apply (Assn.list_le_block (a := pTab + d.es.length * Z) hinitRem_len)
  sep_apply (Assn.list_le_block (a := pScr) hinitScr_len)
  have hpCandQ_assoc : pCand + 3 + B * B = pCand + qOff := by dsimp only [qOff, BB]; wr_omega
  sep_apply (assn_encodeZetaEntry_split pCand)
  sep_apply (show Assn.list (pCand + 3 + B * B) (encodeBKState d.tw d.W d.cand.2.2.2) =
    Assn.list (pCand + qOff) (encodeBKState d.tw d.W d.cand.2.2.2) from by rw [hpCandQ_assoc])
  sep_apply (block_split_zetaScr pScr d.tw d.W)
  have hscr_eq : zetaInsScrWords d.tw d.W = 3 * M + 2 * t3 + t3 * t3 := rfl
  have hM_lt_Z : M < Z := by
    have h1 : 1 ≤ stride := by rw [hstr_def]; wr_omega
    have h2 : M ≤ M * stride := Nat.le_mul_of_pos_right M h1
    wr_omega
  have hBB_lt_Z : BB < Z := by dsimp only [Z, zetaEntryWords, BB, B, bkStateWords]; wr_omega
  have hB_le_BB : B ≤ BB := by
    have hBp : 1 ≤ B := by dsimp only [B]; wr_omega
    exact Nat.le_mul_of_pos_right B hBp
  have hW1_sq : (d.W + 1) * (d.W + 1) < M := by rw [hM_def]; wr_nlinarith
  have hW1_le : d.W + 1 ≤ (d.W + 1) * (d.W + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h2tw_le : 2 * d.tw ≤ t3 := by dsimp only [t3]; wr_omega
  have ht3_le : t3 ≤ t3 * t3 := Nat.le_mul_of_pos_right _ (by dsimp only [t3]; wr_omega)
  have hMstr_lt_Z : M * stride < Z := by wr_omega
  have h2W1_le : 2 * (d.W + 1) < M := by rw [hM_def]; wr_nlinarith
  have h2W1sq_le : 2 * (d.W + 1) * (d.W + 1) < M := by rw [hM_def]; wr_nlinarith
  have h7W1_le : 7 * (d.W + 1) < M := by rw [hM_def]; wr_nlinarith
  have hstr_lt_Z : stride < Z := by
    have : stride ≤ M * stride := Nat.le_mul_of_pos_left _ hM_pos; wr_omega
  have hws_chk : Z + t3 * t3 + 64 < 2 ^ ws := by wr_omega
  have hBB_ws' : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by change BB < 2 ^ ws; wr_omega
  have hqOff_ws' : 3 + (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by change qOff < 2 ^ ws; wr_omega
  have hZ_ws' : 3 + (d.ell + 1) * (d.ell + 1) + stW < 2 ^ ws := by change qOff + stW < 2 ^ ws; wr_omega
  sep_step -- B := ell + 1
  try subst B_1
  sep_step -- BB := B * B
  try subst BB_1
  sep_step -- qOff := 3 + BB
  try subst qOff_1
  sep_step -- M := ...
  have hM1_eq : M_1 = M := by rw [hM_1, hM_def]
  subst hM1_eq
  sep_step -- stride := ...
  have hstr1_eq : stride_1 = stride := by rw [hstride_1, hstr_def]
  subst hstr1_eq
  sep_step -- stW := ...
  have hstW1_eq : stW_1 = stW := by rw [hstW_1, hstW_def]
  subst hstW1_eq
  sep_step -- Z := qOff + stW
  have hZ1_eq : Z_1 = Z := by rw [hZ_1, hZ_def]
  subst hZ1_eq
  sep_step -- t3 := 2 * tw + 3
  have ht31_eq : t3_1 = t3 := by rw [ht3_1]
  subst ht31_eq
  sep_step -- pperm := pScr
  sep_step -- pbounds := pperm + M
  sep_step -- pseen := pbounds + M
  try subst pseen
  sep_step -- pseq1 := pseen + M
  try subst pseq1
  sep_step -- pseq2 := pseq1 + t3
  try subst pseq2
  sep_step -- pdp := pseq2 + t3
  try subst pdp
  sep_step -- cs := mem[pCand]
  try subst cs
  sep_step -- ch := mem[pCand + 1]
  try subst ch
  sep_step -- cl := mem[pCand + 2]
  try subst cl
  sep_step -- pCandW := pCand + 3
  sep_step -- pCandQ := pCand + qOff
  try subst pCandQ
  sep_step -- found := 0
  sep_step -- i := 0
  wr_set chkMax := Tchk ⟨d.tw, d.W, d.ell, d.adh, d.cand, d.cand, d.L⟩
  generalize hsc_def : chkMax + 50 = stepC
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[pTab, d.es.length, pCand, d.tw, d.W, d.ell, pScr,
        B, BB, qOff, M, stride, stW, Z, t3,
        pScr, pScr + M, pScr + M + M, pScr + M + M + M,
        pScr + M + M + M + t3, pScr + M + M + M + t3 + t3,
        d.cand.1, d.cand.2.1 / d.L, d.cand.2.1 % d.L, pCand + 3, pCand + qOff,
        st.2.1, st.1, st.2.2.1, st.2.2.2, 0, 0],
      ZetaInsertInv d st.1 st.2.1,
      (d.es.length - st.1) * stepC + Tcopy Z + 65,
      [Assn.list pTab
          (encodeZetaTable d.L d.tw d.W d.ell d.adh (zetaUpdatePrefix d.es d.cand st.1)),
       Assn.block (pTab + d.es.length * Z) ((d.cap - d.es.length) * Z),
       Assn.list pCand [d.cand.1, d.cand.2.1 / d.L, d.cand.2.1 % d.L],
       Assn.list (pCand + 3) (encodeClAdj B ⟨d.adh, d.cand.2.2.1⟩),
       Assn.list (pCand + qOff) (encodeBKState d.tw d.W d.cand.2.2.2),
       Assn.block pScr M,
       Assn.block (pScr + M) M,
       Assn.block (pScr + M + M) M,
       Assn.block (pScr + M + M + M) t3,
       Assn.block (pScr + M + M + M + t3) t3,
       Assn.block (pScr + M + M + M + t3 + t3) (t3 * t3)]⟩ : SInv))
    (fun st => d.es.length - st.1)
    from (0, 0, 0, 0)
    with ⟨i, found, pe0, hit0⟩
  · -- Loop body: `i < d.es.length`
    rw [ZetaInsertInv_def] at hinv
    rcases hinv with ⟨hi_le, hfound⟩
    have hi_lt : i < d.es.length := by wr_omega
    have hcap_pos : 0 < d.cap := by wr_omega
    have hiZ_lt : (i + 1) * Z ≤ d.cap * Z := Nat.mul_le_mul_right Z (by wr_omega)
    have hiZ_add : i * Z + Z = (i + 1) * Z := by ring
    have hpTab_e : pTab + d.cap * Z ≤ 2 ^ ws := hpTab_end hcap_pos
    have hpe_ws : pTab + i * Z < 2 ^ ws := by wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by
      have : i + 1 ≤ d.cap := by wr_omega
      have : d.cap ≤ d.cap * Z := Nat.le_mul_of_pos_right _ hZ_pos; wr_omega
    wr_set cur := zetaUpdatePrefix d.es d.cand i with hcur_def
    have hcur_len : cur.length = d.es.length := zetaUpdatePrefix_length d.es d.cand i
    have hcur_i : cur[i]'(by wr_omega) = d.es[i]'hi_lt := zetaUpdatePrefix_getElem_ge le_rfl hi_lt
    wr_set ei := d.es[i]'hi_lt with hei_def
    have heiW : ei.2.2.1 ⊆ pairFinset d.adh := hEsW ei (List.getElem_mem hi_lt)
    have hcur_split :=
        assn_encodeZetaTable_split_at (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.adh)
      (es := cur) pTab (by wr_omega : i < cur.length)
    rw [hcur_i] at hcur_split
    sep_step -- pe := pTab + i * Z
    try subst pe
    sep_apply hcur_split
    have hchk_bd : (Tchk ⟨d.tw, d.W, d.ell, d.adh, ei, d.cand, d.L⟩ : ℤ) ≤ chkMax :=
      Nat.cast_le.mpr (hchk_le ⟨d.tw, d.W, d.ell, d.adh, ei, d.cand, d.L⟩)
    sep_step from (ZetaCheckOneIn.mk d.tw d.W d.ell d.adh ei d.cand d.L)
    have hrepack :
        Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh (cur.take i)) *
        Assn.list (pTab + i * Z)
            (encodeZetaEntry d.L d.tw d.W d.ell d.adh (zetaUpdateOne d.cand ei)) *
        Assn.list (pTab + (i + 1) * Z)
            (encodeZetaTable d.L d.tw d.W d.ell d.adh (cur.drop (i + 1))) =
        Assn.list pTab
            (encodeZetaTable d.L d.tw d.W d.ell d.adh (zetaUpdatePrefix d.es d.cand (i + 1))) := by
      have hstep := zetaUpdatePrefix_step (es := d.es) (cand := d.cand) hi_lt
      rw [← hcur_def] at hstep
      rw [← hstep]
      simp only [encodeZetaTable, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [Assn.list_append, Assn.list_append]
      have hl1 : ((cur.take i).flatMap
          (encodeZetaEntry d.L d.tw d.W d.ell d.adh)).length = i * Z := by
        change (encodeZetaTable d.L d.tw d.W d.ell d.adh (cur.take i)).length = i * Z
        rw [encodeZetaTable_length, List.length_take, hcur_len, Nat.min_eq_left (le_of_lt hi_lt)]
      have hl2 : (encodeZetaEntry d.L d.tw d.W d.ell d.adh
          (zetaUpdateOne d.cand (d.es[i]'hi_lt))).length = Z :=
        encodeZetaEntry_length
      rw [List.length_append, hl1, hl2, hiZ_add]
    sep_apply hrepack
    have htake_succ : (∃ e ∈ d.es.take (i + 1), ZetaKeyEq e d.cand) ↔
        (∃ e ∈ d.es.take i, ZetaKeyEq e d.cand) ∨ ZetaKeyEq ei d.cand := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
      constructor
      · rintro ⟨e, he, hkey⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact Or.inl ⟨e, h1, hkey⟩
        · rw [List.mem_singleton.mp h2] at hkey; exact Or.inr hkey
      · rintro (⟨e, he, hkey⟩ | hkey)
        · exact ⟨e, List.mem_append_left _ he, hkey⟩
        · exact ⟨ei, List.mem_append_right _ (List.mem_singleton.mpr rfl), hkey⟩
    sep_step -- if hit == 1
    · have hkey : ZetaKeyEq ei d.cand := by
        rw [hhit] at hcond_1; by_contra hne; simp [hne] at hcond_1
      sep_step -- found := 1
      have hinv' : ZetaInsertInv d (i + 1) 1 := by
        rw [ZetaInsertInv_def]
        refine ⟨by wr_omega, ?_⟩
        have hex : ∃ e ∈ d.es.take (i + 1), ZetaKeyEq e d.cand := htake_succ.mpr (Or.inr hkey)
        simp [hex]
      sep_step -- i := i + 1
    · have hkey_ne : ¬ ZetaKeyEq ei d.cand := fun h => by
        rw [hhit] at hcond_1; simp [h] at hcond_1
      sep_step -- skip
      have hinv' : ZetaInsertInv d (i + 1) found := by
        rw [ZetaInsertInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [hfound]
        have hiff : (∃ e ∈ d.es.take (i + 1), ZetaKeyEq e d.cand) ↔ (∃ e ∈ d.es.take i, ZetaKeyEq e d.cand) := by
          rw [htake_succ]; simp [hkey_ne]
        simp [hiff]
      sep_step -- i := i + 1
  · -- After loop: `i = d.es.length`
    rw [ZetaInsertInv_def] at hinv
    rcases hinv with ⟨hi_le, hfound⟩
    have hi_eq : i = d.es.length := by wr_omega
    subst hi_eq
    rw [List.take_of_length_le le_rfl] at hfound
    sep_apply (show Assn.list (pCand + qOff) (encodeBKState d.tw d.W d.cand.2.2.2) =
      Assn.list (pCand + 3 + B * B)
          (encodeBKState d.tw d.W d.cand.2.2.2) from by rw [hpCandQ_assoc])
    sep_apply (assn_encodeZetaEntry_split pCand).symm
    sep_apply (block_split_zetaScr pScr d.tw d.W).symm
    sep_step -- if found == 0
    · -- Miss: append `cand` via `copyP`
      have hmiss : ¬ ∃ e ∈ d.es, ZetaKeyEq e d.cand := by
        intro hex; simp [hex] at hfound; wr_omega
      have hmod_eq : zetaInsertModel d.es d.cand = d.es ++ [d.cand] := by
        simp [zetaInsertModel, hmiss]
      have hpref_eq : zetaUpdatePrefix d.es d.cand d.es.length = d.es :=
        zetaUpdatePrefix_all_of_not_exists hmiss
      have hlen_lt_cap : d.es.length < d.cap := by
        rw [hmod_eq, List.length_append, List.length_singleton] at hins_cap; wr_omega
      have hlen1_ws : d.es.length + 1 < 2 ^ ws := by
        have : d.cap ≤ d.cap * Z := Nat.le_mul_of_pos_right _ hZ_pos; wr_omega
      have hdst_ws : pTab + d.es.length * Z < 2 ^ ws := by
        have hp := hpTab_end (by wr_omega)
        have h1 : (d.es.length + 1) * Z ≤ d.cap * Z := Nat.mul_le_mul_right Z (by wr_omega)
        have h2 : d.es.length * Z + Z = (d.es.length + 1) * Z := by ring
        wr_omega
      sep_apply (show Assn.list pTab
          (encodeZetaTable d.L d.tw d.W d.ell d.adh (zetaUpdatePrefix d.es d.cand d.es.length)) =
        Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh d.es) from by rw [hpref_eq])
      sep_apply (block_pop_one_zeta hlen_lt_cap)
      sep_apply (show Assn.block (pTab + d.es.length * Z) Z =
        ⨆ dstOld : List ℕ, ⌜dstOld.length = Z⌝ * Assn.list (pTab + d.es.length * Z) dstOld from rfl)
      sep_step -- seq_assoc
      sep_step -- dst := pTab + len * Z
      try subst dst
      sep_step -- seq_assoc
      have hTcopy_eq : Tcopy (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.cand).length = Tcopy Z :=
        congrArg Tcopy hcand_len
      sep_step from (encodeZetaEntry d.L d.tw d.W d.ell d.adh d.cand, dstOld)
      sep_apply (assn_encodeZetaTable_append_one pTab)
      sep_apply (show Assn.list pTab (encodeZetaTable d.L d.tw d.W d.ell d.adh (d.es ++ [d.cand])) =
        Assn.list pTab
            (encodeZetaTable d.L d.tw d.W d.ell d.adh (zetaInsertModel d.es d.cand))
                from by rw [hmod_eq])
      sep_apply (show Assn.block (pTab + (d.es.length + 1) * Z) ((d.cap - (d.es.length + 1)) * Z) =
        Assn.block (pTab + (zetaInsertModel d.es d.cand).length * Z)
          ((d.cap - (zetaInsertModel d.es d.cand).length) * Z) from by rw [hmod_eq]; simp)
      sep_step -- return len + 1
    · -- Hit: already updated in place!
      have hhit : ∃ e ∈ d.es, ZetaKeyEq e d.cand := by
        by_contra hno; simp [hno] at hfound; exact hcond_1 hfound
      have hmod_eq : zetaInsertModel d.es d.cand = d.es.map (zetaUpdateOne d.cand) := by
        simp [zetaInsertModel, hhit]
      have hpref_eq : zetaUpdatePrefix d.es d.cand d.es.length = zetaInsertModel d.es d.cand := by
        rw [hmod_eq]; simp [zetaUpdatePrefix]
      have hlen_eq : (zetaInsertModel d.es d.cand).length = d.es.length := by
        rw [hmod_eq, List.length_map]
      sep_step -- skip
      sep_apply (show Assn.list pTab
          (encodeZetaTable d.L d.tw d.W d.ell d.adh (zetaUpdatePrefix d.es d.cand d.es.length)) =
        Assn.list pTab
            (encodeZetaTable d.L d.tw d.W d.ell d.adh (zetaInsertModel d.es d.cand))
                from by rw [hpref_eq])
      sep_apply (show Assn.block (pTab + d.es.length * Z) ((d.cap - d.es.length) * Z) =
        Assn.block (pTab + (zetaInsertModel d.es d.cand).length * Z)
          ((d.cap - (zetaInsertModel d.es d.cand).length) * Z) from by rw [hlen_eq])
      sep_step -- return len

/-- Composed deterministic `zetaDP` module (`zetaDPMod_noRand`). -/
def zetaDPMod : Module String :=
  ⟨[
    ("zetaLexLt", fun _ => zetaLexLt),
    ("zetaFindRoot", fun _ => zetaFindRoot),
    ("zetaCheckOne", fun i => zetaCheckOne (i "sliceEqual") (i "bkCharIso") (i "zetaLexLt")),
    ("zetaInsert", fun i => zetaInsert (i "zetaCheckOne") (i "copy"))
  ]⟩

theorem zetaDPMod_noRand : zetaDPMod.NoRand := by
  wram_no_rand

end ZetaDPProcs

end MinorDecomp.Dyn
