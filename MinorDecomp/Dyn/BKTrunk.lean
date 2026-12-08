module

public import MinorDecomp.Dyn.Automata
public import MinorDecomp.Dyn.TypicalSeq
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Bodlaender–Kloks trunk characteristics (`[BK96, §§3, 5]`, `[Dyn2023, Lemma A.3]`)

This file builds the finite, computable state space `BKState w W` and the generic α-compressed
Steiner trunk engine underlying the Bodlaender–Kloks treewidth automaton (`[BK96]`,
*J. Algorithms* 21(2), 1996, Sections 3 & 5; `[Dyn2023, Appendix A.2, Lemma A.3]`):

* `BKState w W`: computable finite state space (`Fintype`, `DecidableEq`) of α-compressed rooted
  Steiner trunks on at most `bkMaxNodes W = 2 (W + 1)² + 7 (W + 1)` nodes, where each node carries
  a boundary subset `α : Finset (Fin (W + 1))` and a typical sequence in `allTypicalSeqs (w + 1)`.
* `bkState_card_le`: explicit computable upper bound on `Fintype.card (BKState w W)` derived from
  `allTypicalSeqs_card_bound` (`[BK96, Lemma 3.5]`).
* `encodeBnd` / `decodeBnd`: canonical bijection between subsets of a boundary `X` (`|X| ≤ W + 1`)
  and `Finset (Fin (W + 1))` via `X.sort (· ≤ ·)`.
* `LabeledTrunkData.compress`: generic Steiner-trunk extraction and maximal constant-α segment
  contraction on any finite `RootedTree U`, with the universal cardinality bound
  `segHeads_card_le : Heads.card ≤ 2 * X.card ^ 2 + 7 * X.card ≤ bkMaxNodes W`.
* `extractChar` and `projectChar`: characteristic extraction from any width-`≤ w` rooted TD and
  multi-vertex forget (`addCost = true`) / delete (`addCost = false`) projection on `BKState w W`.
* `BKCharLe` (`≼`), `BKJoin` (`bkJoin_symm`), and `projectChar_extractChar_iso` (projection
  commutation for both forget and delete).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Helper lemmas on `List` / `ExtLe` / `typicalSeq` for `[BK96, §5]` -/

section ExtLeHelpers

lemma isExtension_map (f : ℕ → ℕ) {s t : List ℕ} (h : IsExtension s t) :
    IsExtension (s.map f) (t.map f) := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih =>
    simpa [List.map_append, List.map_replicate] using IsExtension.cons hk ih

lemma extLe_map_add {a b : List ℕ} (k : ℕ) (h : ExtLe a b) :
    ExtLe (a.map (· + k)) (b.map (· + k)) := by
  obtain ⟨a', b', ha, hb, hlen, hle⟩ := h
  refine ⟨a'.map (· + k), b'.map (· + k), isExtension_map _ ha, isExtension_map _ hb,
    by simp [hlen], fun i hi => ?_⟩
  simp only [List.getElem_map]
  have hi' : i < a'.length := by simpa using hi
  have := hle i hi'
  omega

lemma extLe_flatMap {α : Type*} {f g : α → List ℕ} (l : List α)
    (h : ∀ x ∈ l, ExtLe (f x) (g x)) :
    ExtLe (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact extLe_refl []
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact extLe_append (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma typicalSeq_eq_of_extLe_both {a b : List ℕ} (h1 : ExtLe a b) (h2 : ExtLe b a) :
    typicalSeq a = typicalSeq b :=
  extLe_antisymm_of_isTypical (typicalSeq_spec a).2.1 (typicalSeq_spec b).2.1
    ((extLe_iff_typicalSeq a b).mp h1) ((extLe_iff_typicalSeq b a).mp h2)

lemma typicalSeq_ne_nil_of_ne_nil {a : List ℕ} (ha : a ≠ []) : typicalSeq a ≠ [] := by
  intro h0
  have h1 := (typicalReduces_extLe_both (typicalSeq_spec a).1).1
  rw [h0] at h1
  obtain ⟨a', b', ha', hb', hlen, _⟩ := h1
  have hb0 : b' = [] := isExtension_nil_left hb'
  have ha0 : a' = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hb0]; rfl)
  exact ha (isExtension_nil_right (ha0 ▸ ha'))

lemma typicalSeq_mem_allTypicalSeqs {a : List ℕ} {k : ℕ} (hne : a ≠ [])
    (hk : ∀ x ∈ a, x ≤ k) : typicalSeq a ∈ allTypicalSeqs k := by
  have hspec := typicalSeq_spec a
  exact mem_allTypicalSeqs_of_isTypical (typicalSeq_ne_nil_of_ne_nil hne) hspec.2.1
    (fun x hx => hk x (hspec.2.2.1 x hx))

lemma isSeqSum_comm {s t c : List ℕ} (h : IsSeqSum s t c) : IsSeqSum t s c := by
  obtain ⟨a, b, ha, hb, hlen, rfl⟩ := h
  refine ⟨b, a, hb, ha, hlen.symm, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_zipWith]
  omega

lemma typicalSums_comm (s t : List ℕ) (bound : ℕ) :
    typicalSums s t bound = typicalSums t s bound := by
  ext u
  simp only [mem_typicalSums_iff]
  constructor <;> (rintro ⟨c, hsum, hbd, rfl⟩; exact ⟨c, isSeqSum_comm hsum, hbd, rfl⟩)

lemma extLe_const_zero {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) (hz : ∀ x ∈ a, x = 0) :
    ExtLe a b := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hb
  have ha_rep : x :: xs = List.replicate (x :: xs).length 0 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_replicate]
    exact hz _ (List.getElem_mem hi)
  let n := max (x :: xs).length (y :: ys).length
  have ha_ext : IsExtension (x :: xs) (List.replicate n 0) := by
    rw [ha_rep]
    have hge : (x :: xs).length ≤ n := le_max_left _ _
    have haux : ∀ L k : ℕ, 1 ≤ L → L ≤ k → IsExtension (List.replicate L 0) (List.replicate k 0) := by
      intro L
      induction L with
      | zero => intro _ h1 _; omega
      | succ L' ihL =>
        intro k _ hLk
        cases L' with
        | zero => exact isExtension_singleton (by omega)
        | succ L'' =>
          rw [List.replicate_succ]
          have hsplit : List.replicate k 0 = List.replicate 1 0 ++ List.replicate (k - 1) 0 := by
            rw [← List.replicate_add]; congr 1; omega
          rw [hsplit]
          exact IsExtension.cons (by omega) (ihL (k - 1) (by omega) (by omega))
    exact haux _ _ (by simp) hge
  have hb_ext : IsExtension (y :: ys) (List.replicate (n - ys.length) y ++ ys) :=
    IsExtension.cons (by simp [n]) (isExtension_refl ys)
  refine ⟨List.replicate n 0, List.replicate (n - ys.length) y ++ ys, ha_ext, hb_ext,
    by simp [n]; omega, fun i hi => ?_⟩
  simp only [List.getElem_replicate]
  exact Nat.zero_le _

lemma extLe_flatMap_split {α : Type*} {f : α → List ℕ} {a : List ℕ} {l : List α}
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ [])
    (h : ExtLe a (l.flatMap f)) :
    ∃ (parts : ∀ i : Fin l.length, List ℕ),
      (∀ i, parts i ≠ []) ∧
      IsExtension a ((List.finRange l.length).flatMap parts) ∧
      (∀ i, ExtLe (parts i) (f l[i.1])) := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      have hne_a : a ≠ [] := by
        intro ha0; subst ha0
        obtain ⟨a', b', ha', hb', hlen, _⟩ := h
        have ha'0 : a' = [] := isExtension_nil_left ha'
        have hb'0 : b' = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, ha'0]; rfl)
        exact hf x List.mem_cons_self (isExtension_nil_right (hb'0 ▸ hb'))
      refine ⟨fun _ => a, fun _ => hne_a, ?_, fun i => ?_⟩
      · simp [List.finRange_succ]; exact isExtension_refl a
      · have hi0 : i.1 = 0 := by have := i.2; simp only [List.length_cons, List.length_nil] at this; omega
        simpa [hi0] using h
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      have hne_fx : f x ≠ [] := hf x List.mem_cons_self
      obtain ⟨a₁, a₂, hext_a, hle₁, hle₂⟩ := extLe_append_split h
      have hne_a₁ : a₁ ≠ [] := by
        intro h0; subst h0
        obtain ⟨u, v, hu, hv, hlen, _⟩ := hle₁
        have hu0 : u = [] := isExtension_nil_left hu
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hu0]; rfl)
        exact hne_fx (isExtension_nil_right (hv0 ▸ hv))
      obtain ⟨parts', hne', hext', hle'⟩ := ih (List.cons_ne_nil y ys)
        (fun z hz => hf z (List.mem_cons_of_mem _ hz)) hle₂
      let parts : Fin (x :: y :: ys).length → List ℕ := fun i =>
        Fin.cases a₁ parts' i
      refine ⟨parts, fun i => Fin.cases hne_a₁ hne' i, ?_, fun i => Fin.cases hle₁ hle' i⟩
      have hfm : (List.finRange (x :: y :: ys).length).flatMap parts =
          a₁ ++ (List.finRange (y :: ys).length).flatMap parts' := by
        simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        rfl
      rw [hfm]
      exact isExtension_trans hext_a (isExtension_append (isExtension_refl a₁) hext')

end ExtLeHelpers

/-! ## Computable Bodlaender–Kloks state space `BKState w W` (`[BK96, §§3, 5]`) -/

section BKStateDef

/-- Upper bound on the number of nodes in an α-compressed Steiner trunk for boundary size
`≤ W + 1`: `2 (W + 1)² + 7 (W + 1)`. -/
def bkMaxNodes (W : ℕ) : ℕ :=
  2 * (W + 1) ^ 2 + 7 * (W + 1)

/-- The finite computable type of typical sequences over `{0, …, w + 1}` (`[BK96, §3]`). -/
abbrev BKTypicalSeq (w : ℕ) : Type :=
  { s : List ℕ // s ∈ allTypicalSeqs (w + 1) }

/-- Raw α-compressed trunk on `Fin m`: parent pointers, encoded boundary subsets `α`, and
typical sequences `seq`. -/
structure BKRawTrunk (w W : ℕ) (m : ℕ) where
  parent : Fin m → Option (Fin m)
  alpha : Fin m → Finset (Fin (W + 1))
  seq : Fin m → BKTypicalSeq w
  deriving DecidableEq

/-- Explicit equivalence from `BKRawTrunk w W m` to a finite product type, giving a computable
`Fintype` instance and an exact cardinality formula. -/
def bkRawTrunkEquiv (w W m : ℕ) :
    BKRawTrunk w W m ≃
      (Fin m → Option (Fin m)) × (Fin m → Finset (Fin (W + 1))) × (Fin m → BKTypicalSeq w) where
  toFun t := (t.parent, t.alpha, t.seq)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (w W m : ℕ) : Fintype (BKRawTrunk w W m) :=
  Fintype.ofEquiv _ (bkRawTrunkEquiv w W m).symm

/-- **Computable finite state space `BKState w W`** (`[BK96, §5]`, `[Dyn2023, Lemma A.3]`):
number of trunk nodes `m ≤ bkMaxNodes W` together with a `BKRawTrunk w W m`. -/
abbrev BKState (w W : ℕ) : Type :=
  Σ m : Fin (bkMaxNodes W + 1), BKRawTrunk w W m.1

/-- Canonical empty state (`m = 0`), representing an empty boundary `X = ∅`. -/
def emptyBKState (w W : ℕ) : BKState w W :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩⟩

/-- **Explicit computable cardinality bound on `BKState w W`** (`[BK96, Lemma 3.5 & §5]`):
`Fintype.card (BKState w W) ≤ (M + 1) * ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ M`
where `M = bkMaxNodes W = 2 (W + 1)² + 7 (W + 1)`. -/
theorem bkState_card_le (w W : ℕ) :
    let M := bkMaxNodes W
    Fintype.card (BKState w W) ≤
      (M + 1) * ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ M := by
  intro M
  have htyp_le : Fintype.card (BKTypicalSeq w) ≤ 2 ^ (2 * w + 4) := by
    have hb := allTypicalSeqs_card_bound (w + 1)
    have hcard : Fintype.card (BKTypicalSeq w) = (allTypicalSeqs (w + 1)).card :=
      Fintype.card_coe (allTypicalSeqs (w + 1))
    have hpow : 2 ^ (2 * w + 4) = 4 * 2 ^ (2 * (w + 1)) := by
      have : 2 * w + 4 = 2 * (w + 1) + 2 := by omega
      rw [this, pow_add]
      have : 2 ^ 2 = 4 := rfl
      rw [this, Nat.mul_comm]
    omega
  have hraw : ∀ m : Fin (M + 1),
      Fintype.card (BKRawTrunk w W m.1) ≤ ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ M := by
    intro m
    have heq := Fintype.card_congr (bkRawTrunkEquiv w W m.1)
    rw [heq]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Fintype.card_finset]
    have h1 : (m.1 + 1) ^ m.1 ≤ (M + 1) ^ m.1 := Nat.pow_le_pow_left (by omega) _
    have h2 : (Fintype.card (BKTypicalSeq w)) ^ m.1 ≤ (2 ^ (2 * w + 4)) ^ m.1 :=
      Nat.pow_le_pow_left htyp_le _
    have hpos : 1 ≤ (M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4) := by
      have hp1 : 1 ≤ 2 ^ (W + 1) := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ (2 * w + 4) := Nat.one_le_two_pow
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos M) hp1) hp2
    calc
      (m.1 + 1) ^ m.1 * ((2 ^ (W + 1)) ^ m.1 * (Fintype.card (BKTypicalSeq w)) ^ m.1)
          ≤ (M + 1) ^ m.1 * ((2 ^ (W + 1)) ^ m.1 * (2 ^ (2 * w + 4)) ^ m.1) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ m.1 := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]
      _ ≤ ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ M :=
        Nat.pow_le_pow_right hpos (by omega)
  rw [Fintype.card_sigma]
  calc
    ∑ m : Fin (M + 1), Fintype.card (BKRawTrunk w W m.1)
        ≤ ∑ _m : Fin (M + 1), ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ M :=
      Finset.sum_le_sum fun m _ => hraw m
    _ = (M + 1) * ((M + 1) * 2 ^ (W + 1) * 2 ^ (2 * w + 4)) ^ M := by
      simp [Finset.sum_const, smul_eq_mul]

/-- A raw parent map on `Fin m` (`m > 0`) forms a rooted tree rooted at `⟨0, hm⟩`. -/
def IsRootedParent {m : ℕ} (hm : 0 < m) (par : Fin m → Option (Fin m)) : Prop :=
  par ⟨0, hm⟩ = none ∧ ∀ i : Fin m, ∃ k, (parentStep par)^[k] (some i) = some ⟨0, hm⟩

/-- Build a `RootedTree (Fin m)` from a valid `IsRootedParent`. -/
def rootedTreeOfParent {m : ℕ} (hm : 0 < m) (par : Fin m → Option (Fin m))
    (hpar : IsRootedParent hm par) : RootedTree (Fin m) where
  root := ⟨0, hm⟩
  parent := par
  parent_root := hpar.1
  reaches_root := hpar.2

/-- Validity of a `BKState w W` for a boundary of cardinality `b` (`b ≤ W + 1`):
rooted tree structure, width bound `|α i| + c ≤ w + 1`, and for each boundary index `k < b`,
a unique top node and ancestor-path convexity (i.e., `{i | k ∈ α i}` is a nonempty connected
subtree). -/
def BKState.IsValid {w W : ℕ} (q : BKState w W) (b : ℕ) : Prop :=
  ∃ hb_le : b ≤ W + 1,
  if hb : b = 0 then
    q.1.1 = 0
  else
    ∃ hm : 0 < q.1.1, ∃ hpar : IsRootedParent hm q.2.parent,
      (∀ i : Fin q.1.1,
        (∀ x ∈ q.2.alpha i, x.1 < b) ∧
        (q.2.seq i).1 ≠ [] ∧
        (∀ c ∈ (q.2.seq i).1, (q.2.alpha i).card + c ≤ w + 1)) ∧
      (∀ k : Fin b,
        ∃ t : Fin q.1.1, ⟨k.1, by omega⟩ ∈ q.2.alpha t ∧
          ∀ u : Fin q.1.1, ⟨k.1, by omega⟩ ∈ q.2.alpha u →
            (rootedTreeOfParent hm q.2.parent hpar).Ancestor t u) ∧
      (∀ k : Fin b, ∀ a c d : Fin q.1.1,
        (rootedTreeOfParent hm q.2.parent hpar).Ancestor a c →
        (rootedTreeOfParent hm q.2.parent hpar).Ancestor c d →
        ⟨k.1, by omega⟩ ∈ q.2.alpha a → ⟨k.1, by omega⟩ ∈ q.2.alpha d →
        ⟨k.1, by omega⟩ ∈ q.2.alpha c)

lemma emptyBKState_isValid (w W : ℕ) : (emptyBKState w W).IsValid 0 :=
  ⟨Nat.zero_le _, by simp [emptyBKState]⟩

end BKStateDef

/-! ## Canonical boundary encoding/decoding (`X ⊆ ℕ`, `|X| ≤ W + 1`) -/

section BoundaryEncoding

/-- Decode an encoded boundary subset `S : Finset (Fin (W + 1))` back into a subset of `X`
via the canonical sorted list `X.sort (· ≤ ·)`. -/
def decodeBnd {W : ℕ} (X : Finset ℕ) (S : Finset (Fin (W + 1))) : Finset ℕ :=
  S.biUnion fun i =>
    if h : i.1 < (X.sort (· ≤ ·)).length then {(X.sort (· ≤ ·))[i.1]'h} else ∅

/-- Encode a subset `A ⊆ X` into `Finset (Fin (W + 1))` via `X.sort (· ≤ ·)`. -/
def encodeBnd {W : ℕ} (X A : Finset ℕ) : Finset (Fin (W + 1)) :=
  Finset.univ.filter fun i : Fin (W + 1) =>
    ∃ h : i.1 < (X.sort (· ≤ ·)).length, (X.sort (· ≤ ·))[i.1]'h ∈ A

lemma decodeBnd_subset {W : ℕ} (X : Finset ℕ) (S : Finset (Fin (W + 1))) :
    decodeBnd X S ⊆ X := by
  intro v hv
  simp only [decodeBnd, Finset.mem_biUnion] at hv
  rcases hv with ⟨i, _, hmem⟩
  split_ifs at hmem with h
  · rw [Finset.mem_singleton] at hmem
    subst hmem
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h)
  · cases hmem

lemma mem_decodeBnd_iff {W : ℕ} {X : Finset ℕ} {S : Finset (Fin (W + 1))} {v : ℕ} :
    v ∈ decodeBnd X S ↔
      ∃ i ∈ S, ∃ h : i.1 < (X.sort (· ≤ ·)).length, (X.sort (· ≤ ·))[i.1]'h = v := by
  simp only [decodeBnd, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hmem⟩
    split_ifs at hmem with h
    · exact ⟨i, hi, h, (Finset.mem_singleton.mp hmem).symm⟩
    · cases hmem
  · rintro ⟨i, hi, h, rfl⟩
    exact ⟨i, hi, by simp only [h, ↓reduceDIte, Finset.mem_singleton]⟩

lemma mem_encodeBnd_iff {W : ℕ} {X A : Finset ℕ} {i : Fin (W + 1)} :
    i ∈ encodeBnd X A ↔ ∃ h : i.1 < (X.sort (· ≤ ·)).length, (X.sort (· ≤ ·))[i.1]'h ∈ A := by
  simp [encodeBnd]

lemma encodeBnd_lt_card {W : ℕ} {X A : Finset ℕ} {i : Fin (W + 1)}
    (hi : i ∈ encodeBnd X A) : i.1 < X.card := by
  obtain ⟨h, _⟩ := mem_encodeBnd_iff.mp hi
  rwa [Finset.length_sort] at h

lemma decodeBnd_encodeBnd {W : ℕ} {X A : Finset ℕ} (hX : X.card ≤ W + 1) (hA : A ⊆ X) :
    decodeBnd (W := W) X (encodeBnd X A) = A := by
  ext v
  rw [mem_decodeBnd_iff]
  constructor
  · rintro ⟨i, hi, h, rfl⟩
    obtain ⟨_, hv⟩ := mem_encodeBnd_iff.mp hi
    exact hv
  · intro hv
    have hv_sort : v ∈ X.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (hA hv)
    have hidx_lt : (X.sort (· ≤ ·)).idxOf v < (X.sort (· ≤ ·)).length :=
      List.idxOf_lt_length_iff.mpr hv_sort
    have hidx_W : (X.sort (· ≤ ·)).idxOf v < W + 1 := by
      rw [Finset.length_sort] at hidx_lt; omega
    let i : Fin (W + 1) := ⟨(X.sort (· ≤ ·)).idxOf v, hidx_W⟩
    have hget : (X.sort (· ≤ ·))[i.1]'hidx_lt = v := List.getElem_idxOf hidx_lt
    exact ⟨i, mem_encodeBnd_iff.mpr ⟨hidx_lt, hget ▸ hv⟩, hidx_lt, hget⟩

lemma card_decodeBnd {W : ℕ} {X : Finset ℕ} {S : Finset (Fin (W + 1))}
    (hS : ∀ i ∈ S, i.1 < X.card) :
    (decodeBnd X S).card = S.card := by
  have hnodup := X.sort_nodup (· ≤ ·)
  have hlen : (X.sort (· ≤ ·)).length = X.card := Finset.length_sort _
  have himg : decodeBnd X S = S.attach.image fun i =>
      (X.sort (· ≤ ·))[i.1.1]'(by rw [hlen]; exact hS i.1 i.2) := by
    ext v
    rw [mem_decodeBnd_iff, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hlt, rfl⟩
      exact ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    · rintro ⟨⟨i, hi⟩, _, rfl⟩
      exact ⟨i, hi, by rw [hlen]; exact hS i hi, rfl⟩
  rw [himg, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    exact Subtype.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))

lemma card_encodeBnd {W : ℕ} {X A : Finset ℕ} (hX : X.card ≤ W + 1) (hA : A ⊆ X) :
    (encodeBnd (W := W) X A).card = A.card := by
  have h := card_decodeBnd (X := X) (S := encodeBnd (W := W) X A) (fun _ hi => encodeBnd_lt_card hi)
  rw [decodeBnd_encodeBnd hX hA] at h
  exact h.symm

end BoundaryEncoding

/-! ## Generic LCA of a nonempty Finset and α-compressed Steiner trunk (`[BK96, §5]`) -/

section GenericCompression

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Lowest common ancestor of a nonempty list of nodes in `T`. -/
noncomputable def lcaList (T : RootedTree U) : (l : List U) → l ≠ [] → U
  | [], h => absurd rfl h
  | [x], _ => x
  | x :: y :: rest, _ => T.lca x (lcaList T (y :: rest) (List.cons_ne_nil y rest))

lemma lcaList_ancestor (T : RootedTree U) (l : List U) (hl : l ≠ []) :
    ∀ s ∈ l, T.Ancestor (lcaList T l hl) s := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro s hs
      simp only [List.mem_singleton] at hs
      exact hs ▸ T.ancestor_refl x
    | cons y rest =>
      intro s hs
      simp only [lcaList]
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact T.lca_ancestor_left _ _
      · exact T.ancestor_trans (T.lca_ancestor_right _ _) (ih (List.cons_ne_nil y rest) s hs')

lemma ancestor_lcaList_iff (T : RootedTree U) (l : List U) (hl : l ≠ []) (a : U) :
    T.Ancestor a (lcaList T l hl) ↔ ∀ s ∈ l, T.Ancestor a s := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => simp [lcaList]
    | cons y rest =>
      simp only [lcaList, T.ancestor_lca_iff, ih (List.cons_ne_nil y rest), List.mem_cons,
        forall_eq_or_imp]

/-- Lowest common ancestor of a nonempty `Finset U` in `T`. -/
noncomputable def lcaFinset (T : RootedTree U) (S : Finset U) (hS : S.Nonempty) : U :=
  lcaList T S.toList (by intro h; exact hS.ne_empty (Finset.toList_eq_nil.mp h))

lemma lcaFinset_ancestor (T : RootedTree U) {S : Finset U} (hS : S.Nonempty) :
    ∀ s ∈ S, T.Ancestor (lcaFinset T S hS) s := fun s hs =>
  lcaList_ancestor T S.toList _ s (Finset.mem_toList.mpr hs)

lemma ancestor_lcaFinset_iff (T : RootedTree U) {S : Finset U} (hS : S.Nonempty) (a : U) :
    T.Ancestor a (lcaFinset T S hS) ↔ ∀ s ∈ S, T.Ancestor a s := by
  rw [lcaFinset, ancestor_lcaList_iff]
  simp only [Finset.mem_toList]

omit [DecidableEq U] in
lemma depth_lt_card (T : RootedTree U) (u : U) : T.depth u < Fintype.card U := by
  classical
  suffices h : ∀ d : ℕ, ∀ v : U, T.depth v = d →
      d + 1 ≤ (Finset.univ.filter fun w : U => T.depth w ≤ d).card by
    have h1 := h (T.depth u) u rfl
    have h2 : (Finset.univ.filter fun w : U => T.depth w ≤ T.depth u).card ≤ Fintype.card U :=
      Finset.card_le_univ _
    omega
  intro d
  induction d with
  | zero =>
    intro v hv
    have : v ∈ Finset.univ.filter fun w : U => T.depth w ≤ 0 := by simp [hv]
    exact Finset.card_pos.mpr ⟨v, this⟩
  | succ d ih =>
    intro v hv
    cases hp : T.parent v with
    | none =>
      rw [T.parent_eq_none_iff.mp hp, T.depth_root] at hv; omega
    | some p =>
      have hdp := T.depth_eq_succ_of_parent hp
      have h1 := ih p (by omega)
      have hv_not : v ∉ Finset.univ.filter fun w : U => T.depth w ≤ d := by simp [hv]
      have hsub : insert v (Finset.univ.filter fun w : U => T.depth w ≤ d) ⊆
          Finset.univ.filter fun w : U => T.depth w ≤ d + 1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with rfl | hw' <;> omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not] at hcard
      omega

/-- Input data for generic Steiner-trunk extraction and maximal constant-α segment contraction
on any finite `RootedTree U`. -/
structure LabeledTrunkData (U : Type*) [Fintype U] [DecidableEq U] where
  T : RootedTree U
  X : Finset ℕ
  hX_ne : X.Nonempty
  α : U → Finset ℕ
  hα_sub : ∀ u, α u ⊆ X
  hα_top : ∀ v ∈ X, ∃ t : U, v ∈ α t ∧ ∀ u, v ∈ α u → T.Ancestor t u
  hα_conv : ∀ v ∈ X, ∀ a b c : U, T.Ancestor a b → T.Ancestor b c → v ∈ α a → v ∈ α c → v ∈ α b

namespace LabeledTrunkData

variable (L : LabeledTrunkData U)

/-- Unique shallowest node containing `v ∈ L.X`. -/
noncomputable def topOf (v : ℕ) (hv : v ∈ L.X) : U :=
  Classical.choose (L.hα_top v hv)

lemma topOf_mem (v : ℕ) (hv : v ∈ L.X) : v ∈ L.α (L.topOf v hv) :=
  (Classical.choose_spec (L.hα_top v hv)).1

lemma topOf_ancestor (v : ℕ) (hv : v ∈ L.X) {u : U} (hu : v ∈ L.α u) :
    L.T.Ancestor (L.topOf v hv) u :=
  (Classical.choose_spec (L.hα_top v hv)).2 u hu

lemma topOf_eq_of_spec {v : ℕ} {hv : v ∈ L.X} {t : U}
    (ht : v ∈ L.α t) (hanc : ∀ u, v ∈ L.α u → L.T.Ancestor t u) :
    L.topOf v hv = t :=
  L.T.ancestor_antisymm (L.topOf_ancestor v hv ht) (hanc _ (L.topOf_mem v hv))

/-- Terminal set `S₀ = { topOf v | v ∈ X }`. -/
noncomputable def termSet : Finset U :=
  L.X.attach.image fun v => L.topOf v.1 v.2

lemma mem_termSet_iff {u : U} :
    u ∈ L.termSet ↔ ∃ v, ∃ hv : v ∈ L.X, L.topOf v hv = u := by
  simp [termSet]

lemma termSet_nonempty : L.termSet.Nonempty := by
  obtain ⟨v, hv⟩ := L.hX_ne
  exact ⟨L.topOf v hv, L.mem_termSet_iff.mpr ⟨v, hv, rfl⟩⟩

lemma termSet_card_le : L.termSet.card ≤ L.X.card :=
  le_trans Finset.card_image_le (by simp)

/-- Root of the Steiner trunk: `r_K = lca(S₀)`. -/
noncomputable def trunkRoot : U :=
  lcaFinset L.T L.termSet L.termSet_nonempty

lemma trunkRoot_ancestor_term {s : U} (hs : s ∈ L.termSet) :
    L.T.Ancestor L.trunkRoot s :=
  lcaFinset_ancestor L.T L.termSet_nonempty s hs

lemma ancestor_trunkRoot_iff (a : U) :
    L.T.Ancestor a L.trunkRoot ↔ ∀ s ∈ L.termSet, L.T.Ancestor a s :=
  ancestor_lcaFinset_iff L.T L.termSet_nonempty a

/-- Steiner trunk `K`: nodes between `trunkRoot` and `termSet`. -/
noncomputable def trunkNodes : Finset U := by
  classical
  exact Finset.univ.filter fun u =>
    L.T.Ancestor L.trunkRoot u ∧ ∃ s ∈ L.termSet, L.T.Ancestor u s

lemma mem_trunkNodes_iff {u : U} :
    u ∈ L.trunkNodes ↔ L.T.Ancestor L.trunkRoot u ∧ ∃ s ∈ L.termSet, L.T.Ancestor u s := by
  simp [trunkNodes]

lemma trunkRoot_mem_trunkNodes : L.trunkRoot ∈ L.trunkNodes := by
  obtain ⟨s, hs⟩ := L.termSet_nonempty
  exact L.mem_trunkNodes_iff.mpr ⟨L.T.ancestor_refl _, s, hs, L.trunkRoot_ancestor_term hs⟩

lemma termSet_subset_trunkNodes : L.termSet ⊆ L.trunkNodes := fun s hs =>
  L.mem_trunkNodes_iff.mpr ⟨L.trunkRoot_ancestor_term hs, s, hs, L.T.ancestor_refl s⟩

lemma parent_mem_trunkNodes {u p : U} (hu : u ∈ L.trunkNodes) (hne : u ≠ L.trunkRoot)
    (hp : L.T.parent u = some p) : p ∈ L.trunkNodes := by
  obtain ⟨hru, s, hs, hus⟩ := L.mem_trunkNodes_iff.mp hu
  exact L.mem_trunkNodes_iff.mpr
    ⟨L.T.ancestor_parent_of_ne hru (Ne.symm hne) hp,
     s, hs, L.T.ancestor_trans (L.T.ancestor_of_parent hp) hus⟩

lemma parent_ne_none_of_mem_trunkNodes {u : U} (hu : u ∈ L.trunkNodes) (hne : u ≠ L.trunkRoot) :
    L.T.parent u ≠ none := by
  intro hp
  have hr := L.T.parent_eq_none_iff.mp hp
  have hru := (L.mem_trunkNodes_iff.mp hu).1
  exact hne (L.T.ancestor_antisymm (hr ▸ L.T.root_ancestor _) hru)

/-- Children of `u` inside `K`. -/
noncomputable def trunkChildren (u : U) : Finset U :=
  L.T.children u ∩ L.trunkNodes

lemma mem_trunkChildren_iff {u c : U} :
    c ∈ L.trunkChildren u ↔ L.T.parent c = some u ∧ c ∈ L.trunkNodes := by
  simp [trunkChildren, RootedTree.mem_children_iff]

lemma exists_child_ancestor_of_strict_ancestor {u w : U} (hu : u ∈ L.trunkNodes)
    (hw : w ∈ L.trunkNodes) (huw : L.T.Ancestor u w) (hne : u ≠ w) :
    ∃ c ∈ L.trunkChildren u, L.T.Ancestor c w := by
  suffices h : ∀ d : ℕ, ∀ x : U, L.T.depth x - L.T.depth u = d →
      L.T.Ancestor u x → x ≠ u → x ∈ L.trunkNodes →
      ∃ c ∈ L.trunkChildren u, L.T.Ancestor c x from
    h (L.T.depth w - L.T.depth u) w rfl huw (Ne.symm hne) hw
  intro d
  induction d with
  | zero =>
    intro x hd hux hne' _
    have hle := L.T.depth_le_of_ancestor hux
    exact absurd (L.T.eq_of_ancestor_of_depth_eq hux (by omega)).symm hne'
  | succ d ih =>
    intro x hd hux hne' hxK
    cases hp : L.T.parent x with
    | none =>
      have hxr := L.T.parent_eq_none_iff.mp hp
      have hle := L.T.depth_le_of_ancestor hux
      have hd0 : L.T.depth x = 0 := hxr ▸ L.T.depth_root
      omega
    | some p =>
      by_cases hpu : p = u
      · exact ⟨x, L.mem_trunkChildren_iff.mpr ⟨hpu ▸ hp, hxK⟩, L.T.ancestor_refl x⟩
      · have hup := L.T.ancestor_parent_of_ne hux (Ne.symm hne') hp
        have hle := L.T.depth_le_of_ancestor hup
        have hdp := L.T.depth_eq_succ_of_parent hp
        have hpK : p ∈ L.trunkNodes := by
          obtain ⟨hru, _⟩ := L.mem_trunkNodes_iff.mp hu
          obtain ⟨_, s', hs', hxs'⟩ := L.mem_trunkNodes_iff.mp hxK
          exact L.mem_trunkNodes_iff.mpr
            ⟨L.T.ancestor_trans hru hup, s', hs', L.T.ancestor_trans (L.T.ancestor_of_parent hp) hxs'⟩
        obtain ⟨c, hc, hcp⟩ := ih p (by omega) hup hpu hpK
        exact ⟨c, hc, L.T.ancestor_trans hcp (L.T.ancestor_of_parent hp)⟩

lemma mem_termSet_of_trunkChildren_empty {u : U} (hu : u ∈ L.trunkNodes)
    (hleaf : L.trunkChildren u = ∅) : u ∈ L.termSet := by
  obtain ⟨_, s, hs, hus⟩ := L.mem_trunkNodes_iff.mp hu
  by_cases heq : u = s
  · exact heq ▸ hs
  · exfalso
    obtain ⟨c, hc, _⟩ := L.exists_child_ancestor_of_strict_ancestor hu
      (L.termSet_subset_trunkNodes hs) hus heq
    rw [hleaf] at hc
    exact Finset.notMem_empty c hc

/-- `trunkRoot` is either in `termSet` or has at least 2 children in `K`. -/
lemma trunkRoot_term_or_branch :
    L.trunkRoot ∈ L.termSet ∨ 2 ≤ (L.trunkChildren L.trunkRoot).card := by
  by_cases hterm : L.trunkRoot ∈ L.termSet
  · exact Or.inl hterm
  · right
    obtain ⟨s₁, hs₁⟩ := L.termSet_nonempty
    have hne₁ : L.trunkRoot ≠ s₁ := fun h => hterm (h ▸ hs₁)
    obtain ⟨c₁, hc₁, _⟩ := L.exists_child_ancestor_of_strict_ancestor
      L.trunkRoot_mem_trunkNodes (L.termSet_subset_trunkNodes hs₁)
      (L.trunkRoot_ancestor_term hs₁) hne₁
    -- If every `s ∈ termSet` lay under `c₁`, then `c₁` would be an ancestor of `trunkRoot`!
    have hex₂ : ∃ s₂ ∈ L.termSet, ¬ L.T.Ancestor c₁ s₂ := by
      by_contra hall
      push_neg at hall
      have hanc : L.T.Ancestor c₁ L.trunkRoot := (L.ancestor_trunkRoot_iff c₁).mpr hall
      have hpar := (L.mem_trunkChildren_iff.mp hc₁).1
      have hd1 := L.T.depth_le_of_ancestor hanc
      have hd2 := L.T.depth_eq_succ_of_parent hpar
      omega
    obtain ⟨s₂, hs₂, hnot₁⟩ := hex₂
    have hne₂ : L.trunkRoot ≠ s₂ := fun h => hterm (h ▸ hs₂)
    obtain ⟨c₂, hc₂, hc₂s₂⟩ := L.exists_child_ancestor_of_strict_ancestor
      L.trunkRoot_mem_trunkNodes (L.termSet_subset_trunkNodes hs₂)
      (L.trunkRoot_ancestor_term hs₂) hne₂
    have hne_c : c₁ ≠ c₂ := fun h => hnot₁ (h ▸ hc₂s₂)
    have hsub : ({c₁, c₂} : Finset U) ⊆ L.trunkChildren L.trunkRoot := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne_c] at hcard
    exact hcard

/-- Every non-terminal node `u` of `K` satisfies `α(u) ⊆ α(parent u)`. -/
lemma alpha_subset_parent_of_not_term {u p : U} (hnot : u ∉ L.termSet)
    (hp : L.T.parent u = some p) : L.α u ⊆ L.α p := by
  intro v hv
  have hvX : v ∈ L.X := L.hα_sub u hv
  have htop_anc : L.T.Ancestor (L.topOf v hvX) u := L.topOf_ancestor v hvX hv
  have htop_ne : L.topOf v hvX ≠ u := fun h => hnot (L.mem_termSet_iff.mpr ⟨v, hvX, h⟩)
  have htop_anc_p : L.T.Ancestor (L.topOf v hvX) p := L.T.ancestor_parent_of_ne htop_anc htop_ne hp
  exact L.hα_conv v hvX (L.topOf v hvX) p u htop_anc_p (L.T.ancestor_of_parent hp)
    (L.topOf_mem v hvX) hv

/-- Critical nodes of `K`: `trunkRoot`, terminals `S₀`, and branching nodes (`deg_K ≥ 2`). -/
noncomputable def critNodes : Finset U := by
  classical
  exact L.trunkNodes.filter fun u => u ∈ L.termSet ∨ 2 ≤ (L.trunkChildren u).card

lemma trunkRoot_mem_critNodes : L.trunkRoot ∈ L.critNodes :=
  Finset.mem_filter.mpr ⟨L.trunkRoot_mem_trunkNodes, L.trunkRoot_term_or_branch⟩

lemma termSet_subset_critNodes : L.termSet ⊆ L.critNodes := fun s hs =>
  Finset.mem_filter.mpr ⟨L.termSet_subset_trunkNodes hs, Or.inl hs⟩

/-- Sum of `trunkChildren` cardinalities over `K` equals `|K| - 1` (tree edge count). -/
lemma sum_trunkChildren_card :
    ∑ u ∈ L.trunkNodes, (L.trunkChildren u).card = L.trunkNodes.card - 1 := by
  have hdisj : (L.trunkNodes : Set U).PairwiseDisjoint L.trunkChildren := by
    intro a _ b _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hca hcb
    have h1 := (L.mem_trunkChildren_iff.mp hca).1
    have h2 := (L.mem_trunkChildren_iff.mp hcb).1
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hbiU : L.trunkNodes.biUnion L.trunkChildren = L.trunkNodes.erase L.trunkRoot := by
    ext w
    simp only [Finset.mem_biUnion, L.mem_trunkChildren_iff, Finset.mem_erase]
    constructor
    · rintro ⟨p, _, hpw, hwK⟩
      refine ⟨?_, hwK⟩
      intro hr
      subst hr
      have hanc : L.T.Ancestor L.trunkRoot p := (L.mem_trunkNodes_iff.mp (by assumption)).1
      have hd1 := L.T.depth_le_of_ancestor hanc
      have hd2 := L.T.depth_eq_succ_of_parent hpw
      omega
    · rintro ⟨hne, hwK⟩
      cases hp : L.T.parent w with
      | none => exact absurd hp (L.parent_ne_none_of_mem_trunkNodes hwK hne)
      | some p => exact ⟨p, L.parent_mem_trunkNodes hwK hne hp, rfl, hwK⟩
  rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_erase_of_mem L.trunkRoot_mem_trunkNodes]

/-- Branching nodes in `K` number strictly fewer than `|termSet|`, so `|critNodes| ≤ 2 * |X|`. -/
lemma critNodes_card_le :
    L.critNodes.card ≤ 2 * L.X.card ∧
    ∑ u ∈ L.critNodes, (L.trunkChildren u).card ≤ 3 * L.X.card := by
  let Lf := L.trunkNodes.filter fun u => (L.trunkChildren u).card = 0
  let Deg1 := L.trunkNodes.filter fun u => (L.trunkChildren u).card = 1
  let Br := L.trunkNodes.filter fun u => 2 ≤ (L.trunkChildren u).card
  have hLf_sub : Lf ⊆ L.termSet := fun u hu =>
    L.mem_termSet_of_trunkChildren_empty (Finset.mem_filter.mp hu).1
      (Finset.card_eq_zero.mp (Finset.mem_filter.mp hu).2)
  have hLf_card : Lf.card ≤ L.X.card := le_trans (Finset.card_le_card hLf_sub) L.termSet_card_le
  have hpart : L.trunkNodes = Lf ∪ Deg1 ∪ Br := by
    ext u
    simp only [Lf, Deg1, Br, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      let hc := (L.trunkChildren u).card
      by_cases h0 : hc = 0
      · exact Or.inl (Or.inl ⟨hu, h0⟩)
      · by_cases h1 : hc = 1
        · exact Or.inl (Or.inr ⟨hu, h1⟩)
        · exact Or.inr ⟨hu, by omega⟩
    · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  have hd_LD : Disjoint Lf Deg1 := Finset.disjoint_left.mpr fun u h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_LB : Disjoint Lf Br := Finset.disjoint_left.mpr fun u h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_DB : Disjoint Deg1 Br := Finset.disjoint_left.mpr fun u h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard_K : L.trunkNodes.card = Lf.card + Deg1.card + Br.card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_LB, hd_DB⟩),
      Finset.card_union_of_disjoint hd_LD]
  have hsum_split : ∑ u ∈ L.trunkNodes, (L.trunkChildren u).card =
      Deg1.card + ∑ u ∈ Br, (L.trunkChildren u).card := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_LB, hd_DB⟩),
      Finset.sum_union hd_LD]
    have h0 : ∑ u ∈ Lf, (L.trunkChildren u).card = 0 :=
      Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp hu).2
    have h1 : ∑ u ∈ Deg1, (L.trunkChildren u).card = Deg1.card := by
      have := Finset.sum_congr rfl fun u (hu : u ∈ Deg1) => (Finset.mem_filter.mp hu).2
      simpa [Finset.sum_const, smul_eq_mul] using this
    rw [h0, zero_add, h1]
  have hBr_sum_ge : 2 * Br.card ≤ ∑ u ∈ Br, (L.trunkChildren u).card := by
    have h := Finset.sum_le_sum (s := Br) (f := fun _ => 2)
      (g := fun u => (L.trunkChildren u).card) (fun u hu => (Finset.mem_filter.mp hu).2)
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h
  have htot := L.sum_trunkChildren_card
  have hBr_card : Br.card ≤ Lf.card := by omega
  have hBr_sum_le : ∑ u ∈ Br, (L.trunkChildren u).card ≤ Br.card + Lf.card := by omega
  have hcrit_sub : L.critNodes ⊆ L.termSet ∪ Br := by
    intro u hu
    obtain ⟨huK, h | h⟩ := Finset.mem_filter.mp hu
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huK, h⟩)
  have hcrit_card : L.critNodes.card ≤ 2 * L.X.card := by
    have h1 := Finset.card_le_card hcrit_sub
    have h2 := Finset.card_union_le L.termSet Br
    have h3 := L.termSet_card_le
    omega
  refine ⟨hcrit_card, ?_⟩
  -- Split `critNodes` into `Br` (sum `≤ Br.card + Lf.card ≤ 2 * |X|`) and `critNodes \ Br` (each has `deg ≤ 1`, count `≤ |termSet| ≤ |X|`)!
  have hBr_sub_crit : Br ⊆ L.critNodes := fun u hu =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, Or.inr (Finset.mem_filter.mp hu).2⟩
  have hsum_crit : ∑ u ∈ L.critNodes, (L.trunkChildren u).card =
      ∑ u ∈ Br, (L.trunkChildren u).card + ∑ u ∈ L.critNodes \ Br, (L.trunkChildren u).card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBr_sub_crit]
  have hrest_sub : L.critNodes \ Br ⊆ L.termSet := fun u hu => by
    obtain ⟨huc, hnotB⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨huK, ht | hb⟩ := Finset.mem_filter.mp huc
    · exact ht
    · exact absurd (Finset.mem_filter.mpr ⟨huK, hb⟩) hnotB
  have hrest_le : ∑ u ∈ L.critNodes \ Br, (L.trunkChildren u).card ≤ (L.critNodes \ Br).card := by
    have h := Finset.sum_le_sum (s := L.critNodes \ Br) (f := fun u => (L.trunkChildren u).card)
      (g := fun _ => 1) fun u hu => by
        obtain ⟨huc, hnotB⟩ := Finset.mem_sdiff.mp hu
        have huK := (Finset.mem_filter.mp huc).1
        by_contra hgt
        exact hnotB (Finset.mem_filter.mpr ⟨huK, by omega⟩)
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hrest_card : (L.critNodes \ Br).card ≤ L.X.card :=
    le_trans (Finset.card_le_card hrest_sub) L.termSet_card_le
  omega

/-- Segment-head predicate (`[BK96, §5]`): every critical node is a singleton segment, and every
α-change starts a new segment. -/
def IsSegHead (u : U) : Prop :=
  u ∈ L.trunkNodes ∧
    (u ∈ L.critNodes ∨
     (∃ p, L.T.parent u = some p ∧ p ∈ L.critNodes) ∨
     (∃ p, L.T.parent u = some p ∧ L.α p ≠ L.α u))

/-- Finite set of segment heads of `K`. -/
noncomputable def segHeads : Finset U := by
  classical
  exact L.trunkNodes.filter L.IsSegHead

lemma mem_segHeads_iff {u : U} : u ∈ L.segHeads ↔ L.IsSegHead u := by
  simp [segHeads, IsSegHead]

lemma trunkRoot_mem_segHeads : L.trunkRoot ∈ L.segHeads :=
  L.mem_segHeads_iff.mpr ⟨L.trunkRoot_mem_trunkNodes, Or.inl L.trunkRoot_mem_critNodes⟩

lemma critNodes_subset_segHeads : L.critNodes ⊆ L.segHeads := fun u hu =>
  L.mem_segHeads_iff.mpr ⟨(Finset.mem_filter.mp hu).1, Or.inl hu⟩

/-- Any non-critical node `u ∈ K` has a unique child in `K`. -/
lemma trunkChildren_card_eq_one_of_not_crit {u : U} (hu : u ∈ L.trunkNodes)
    (hnot : u ∉ L.critNodes) : (L.trunkChildren u).card = 1 := by
  have hne0 : (L.trunkChildren u).card ≠ 0 := by
    intro h0
    have hterm := L.mem_termSet_of_trunkChildren_empty hu (Finset.card_eq_zero.mp h0)
    exact hnot (L.termSet_subset_critNodes hterm)
  have hlt2 : ¬ 2 ≤ (L.trunkChildren u).card := fun h2 =>
    hnot (Finset.mem_filter.mpr ⟨hu, Or.inr h2⟩)
  omega

/-- Unique child of a non-critical node `u ∈ K`. -/
noncomputable def uniqueChild (u : U) (hu : u ∈ L.trunkNodes) (hnot : u ∉ L.critNodes) : U :=
  Classical.choose (Finset.card_eq_one.mp (L.trunkChildren_card_eq_one_of_not_crit hu hnot))

lemma uniqueChild_spec {u : U} (hu : u ∈ L.trunkNodes) (hnot : u ∉ L.critNodes) :
    L.trunkChildren u = {L.uniqueChild u hu hnot} :=
  Classical.choose_spec (Finset.card_eq_one.mp (L.trunkChildren_card_eq_one_of_not_crit hu hnot))

/-- Walk down from any `u ∈ K` along unique children until hitting a critical node (`nextCritDown`). -/
noncomputable def nextCritAux : ℕ → U → U
  | 0, u => u
  | fuel + 1, u =>
    if hu : u ∈ L.trunkNodes then
      if hnot : u ∉ L.critNodes then
        nextCritAux fuel (L.uniqueChild u hu hnot)
      else u
    else u

lemma nextCritAux_spec (fuel : ℕ) :
    ∀ u ∈ L.trunkNodes, Fintype.card U - L.T.depth u ≤ fuel →
      let c := L.nextCritAux fuel u
      c ∈ L.critNodes ∧ L.T.Ancestor u c ∧
      (∀ w, L.T.Ancestor u w → L.T.Ancestor w c → w ≠ c → w ∉ L.critNodes) ∧
      (∀ w, L.T.Ancestor u w → L.T.Ancestor w c → w ≠ c → L.α w ⊆ L.α u) := by
  induction fuel with
  | zero =>
    intro u _ hbd
    have hlt := depth_lt_card L.T u
    omega
  | succ fuel ih =>
    intro u hu hbd
    simp only [nextCritAux, hu, ↓reduceDIte]
    by_cases hnot : u ∉ L.critNodes
    · simp only [hnot, ↓reduceDIte]
      let ch := L.uniqueChild u hu hnot
      have hch_eq : L.trunkChildren u = {ch} := L.uniqueChild_spec hu hnot
      have hch_mem : ch ∈ L.trunkChildren u := by rw [hch_eq]; simp
      have ⟨hpar_ch, hchK⟩ := L.mem_trunkChildren_iff.mp hch_mem
      have hd_ch : L.T.depth ch = L.T.depth u + 1 := L.T.depth_eq_succ_of_parent hpar_ch
      have hlt_u := depth_lt_card L.T u
      obtain ⟨hc_crit, hch_anc_c, hno_crit, hα_sub⟩ := ih ch hchK (by omega)
      refine ⟨hc_crit, L.T.ancestor_trans (L.T.ancestor_of_parent hpar_ch) hch_anc_c, ?_, ?_⟩
      · intro w huw hwc hne
        by_cases hwu : w = u
        · exact hwu ▸ hnot
        · have hwK : w ∈ L.trunkNodes := by
            obtain ⟨hru, _⟩ := L.mem_trunkNodes_iff.mp hu
            obtain ⟨_, s, hs, hcs⟩ := L.mem_trunkNodes_iff.mp (Finset.mem_filter.mp hc_crit).1
            exact L.mem_trunkNodes_iff.mpr
              ⟨L.T.ancestor_trans hru huw, s, hs, L.T.ancestor_trans hwc hcs⟩
          obtain ⟨c', hc', hc'w⟩ := L.exists_child_ancestor_of_strict_ancestor hu hwK huw (Ne.symm hwu)
          rw [hch_eq, Finset.mem_singleton] at hc'
          subst hc'
          exact hno_crit w hc'w hwc hne
      · intro w huw hwc hne
        by_cases hwu : w = u
        · rw [hwu]
        · have hwK : w ∈ L.trunkNodes := by
            obtain ⟨hru, _⟩ := L.mem_trunkNodes_iff.mp hu
            obtain ⟨_, s, hs, hcs⟩ := L.mem_trunkNodes_iff.mp (Finset.mem_filter.mp hc_crit).1
            exact L.mem_trunkNodes_iff.mpr
              ⟨L.T.ancestor_trans hru huw, s, hs, L.T.ancestor_trans hwc hcs⟩
          obtain ⟨c', hc', hc'w⟩ := L.exists_child_ancestor_of_strict_ancestor hu hwK huw (Ne.symm hwu)
          rw [hch_eq, Finset.mem_singleton] at hc'
          subst hc'
          have hwc' : L.T.Ancestor w (L.nextCritAux fuel ch) := by simpa [ch] using hwc
          have hne' : w ≠ L.nextCritAux fuel ch := by simpa [ch] using hne
          have hch_ne_c : ch ≠ L.nextCritAux fuel ch := fun heq =>
            hne' (L.T.ancestor_antisymm hwc' (by rw [← heq]; exact hc'w))
          have hch_not_crit : ch ∉ L.critNodes :=
            hno_crit ch (L.T.ancestor_refl ch) hch_anc_c hch_ne_c
          have hch_not_term : ch ∉ L.termSet := fun ht =>
            hch_not_crit (L.termSet_subset_critNodes ht)
          exact Finset.Subset.trans (hα_sub w hc'w hwc hne)
            (L.alpha_subset_parent_of_not_term hch_not_term hpar_ch)
    · simp only [hnot, ↓reduceDIte]
      have hcrit : u ∈ L.critNodes := Classical.not_not.mp hnot
      refine ⟨hcrit, L.T.ancestor_refl u, fun w huw hwu hne =>
        absurd (L.T.ancestor_antisymm hwu huw) hne,
        fun w huw hwu hne => absurd (L.T.ancestor_antisymm hwu huw) hne⟩

/-- **Universal segment-head cardinality bound (`[BK96, §5]`):**
`segHeads.card ≤ 2 * |X|² + 7 * |X|`. -/
theorem segHeads_card_le : L.segHeads.card ≤ 2 * L.X.card ^ 2 + 7 * L.X.card := by
  let H1 := L.critNodes
  let H2 := L.critNodes.biUnion L.trunkChildren
  let H3 := L.segHeads.filter fun h =>
    h ∉ L.critNodes ∧ ∀ p, L.T.parent h = some p → p ∉ L.critNodes
  have hsub : L.segHeads ⊆ H1 ∪ H2 ∪ H3 := by
    intro h hh
    obtain ⟨hhK, hc | ⟨p, hp, hpc⟩ | ⟨p, hp, hne⟩⟩ := L.mem_segHeads_iff.mp hh
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hpc, L.mem_trunkChildren_iff.mpr ⟨hp, hhK⟩⟩))
    · by_cases hhc : h ∈ L.critNodes
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hhc)
      · by_cases hpc : p ∈ L.critNodes
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, hpc, L.mem_trunkChildren_iff.mpr ⟨hp, hhK⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, hhc, fun p' hp' => by
            have := Option.some.inj (hp.symm.trans hp'); exact this ▸ hpc⟩)
  have ⟨hH1, hH2_sum⟩ := L.critNodes_card_le
  have hH2 : H2.card ≤ 3 * L.X.card := le_trans Finset.card_biUnion_le hH2_sum
  -- Map `H3` injectively into `critNodes × Fin (X.card + 1)` via `h ↦ (nextCritAux |U| h, (α h).card)`!
  let f : U → U × ℕ := fun h => (L.nextCritAux (Fintype.card U) h, (L.α h).card)
  have hf_img : H3.image f ⊆ L.critNodes ×ˢ Finset.range (L.X.card + 1) := by
    intro q hq
    obtain ⟨h, hh3, rfl⟩ := Finset.mem_image.mp hq
    have hh_head := (Finset.mem_filter.mp hh3).1
    have hhK := (L.mem_segHeads_iff.mp hh_head).1
    have hsp := L.nextCritAux_spec (Fintype.card U) h hhK (by omega)
    refine Finset.mem_product.mpr ⟨hsp.1, Finset.mem_range.mpr ?_⟩
    have := Finset.card_le_card (L.hα_sub h)
    change (L.α h).card < L.X.card + 1
    omega
  have hf_inj : Set.InjOn f (H3 : Set U) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have ⟨hh₁_head, hh₁_nc, hh₁_pnc⟩ := Finset.mem_filter.mp hh₁
    have ⟨hh₂_head, hh₂_nc, hh₂_pnc⟩ := Finset.mem_filter.mp hh₂
    have hh₁K := (L.mem_segHeads_iff.mp hh₁_head).1
    have hh₂K := (L.mem_segHeads_iff.mp hh₂_head).1
    have hsp₁ := L.nextCritAux_spec (Fintype.card U) h₁ hh₁K (by omega)
    have hsp₂ := L.nextCritAux_spec (Fintype.card U) h₂ hh₂K (by omega)
    have hc_eq : L.nextCritAux (Fintype.card U) h₁ = L.nextCritAux (Fintype.card U) h₂ :=
      congrArg Prod.fst heq
    have hcard_eq : (L.α h₁).card = (L.α h₂).card := congrArg Prod.snd heq
    have hlt_of_strict : ∀ a b : U, a ∈ H3 → b ∈ H3 →
        L.nextCritAux (Fintype.card U) a = L.nextCritAux (Fintype.card U) b →
        L.T.Ancestor a b → a ≠ b → (L.α b).card < (L.α a).card := by
      intro a b ha hb hceq hab hne
      have ⟨ha_head, ha_nc, _⟩ := Finset.mem_filter.mp ha
      have ⟨hb_head, hb_nc, hb_pnc⟩ := Finset.mem_filter.mp hb
      have haK := (L.mem_segHeads_iff.mp ha_head).1
      have hbK := (L.mem_segHeads_iff.mp hb_head).1
      have hspa := L.nextCritAux_spec (Fintype.card U) a haK (by omega)
      have hspb := L.nextCritAux_spec (Fintype.card U) b hbK (by omega)
      have hb_ne_r : b ≠ L.trunkRoot := fun hr => hb_nc (hr ▸ L.trunkRoot_mem_critNodes)
      cases hpb : L.T.parent b with
      | none => exact absurd hpb (L.parent_ne_none_of_mem_trunkNodes hbK hb_ne_r)
      | some pb =>
        have ha_pb : L.T.Ancestor a pb := L.T.ancestor_parent_of_ne hab hne hpb
        have hpb_c : L.T.Ancestor pb (L.nextCritAux (Fintype.card U) a) :=
          L.T.ancestor_trans (L.T.ancestor_of_parent hpb) (hceq ▸ hspb.2.1)
        have hpb_ne_c : pb ≠ L.nextCritAux (Fintype.card U) a := fun h =>
          hb_pnc pb hpb (h ▸ hspa.1)
        have hα_pb_a : L.α pb ⊆ L.α a := hspa.2.2.2 pb ha_pb hpb_c hpb_ne_c
        have hb_not_term : b ∉ L.termSet := fun ht => hb_nc (L.termSet_subset_critNodes ht)
        have hα_b_pb : L.α b ⊆ L.α pb := L.alpha_subset_parent_of_not_term hb_not_term hpb
        have hα_ne : L.α pb ≠ L.α b := by
          obtain ⟨_, hbc | ⟨p', hp', hp'c⟩ | ⟨p', hp', hne'⟩⟩ := L.mem_segHeads_iff.mp hb_head
          · exact absurd hbc hb_nc
          · exact absurd hp'c (hb_pnc p' hp')
          · rw [Option.some.inj (hpb.symm.trans hp')]; exact hne'
        have hss : L.α b ⊂ L.α pb := Finset.ssubset_iff_subset_ne.mpr ⟨hα_b_pb, hα_ne.symm⟩
        exact lt_of_lt_of_le (Finset.card_lt_card hss) (Finset.card_le_card hα_pb_a)
    by_contra hne
    rcases L.T.ancestor_total hsp₁.2.1 (hc_eq ▸ hsp₂.2.1) with h12 | h21
    · have := hlt_of_strict h₁ h₂ hh₁ hh₂ hc_eq h12 hne; omega
    · have := hlt_of_strict h₂ h₁ hh₂ hh₁ hc_eq.symm h21 (Ne.symm hne); omega
  have hH3 : H3.card ≤ 2 * L.X.card * (L.X.card + 1) := by
    calc
      H3.card = (H3.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (L.critNodes ×ˢ Finset.range (L.X.card + 1)).card := Finset.card_le_card hf_img
      _ = L.critNodes.card * (L.X.card + 1) := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (2 * L.X.card) * (L.X.card + 1) := Nat.mul_le_mul_right _ hH1
  have hH1' : H1.card ≤ 2 * L.X.card := hH1
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (H1 ∪ H2) H3
  have h3 := Finset.card_union_le H1 H2
  have hmul : 2 * L.X.card * (L.X.card + 1) = 2 * L.X.card ^ 2 + 2 * L.X.card := by
    rw [sq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Nearest segment-head ancestor of `u ∈ K` (climbing `parent`). -/
noncomputable def segHeadAux : ℕ → U → U
  | 0, u => u
  | fuel + 1, u =>
    letI := Classical.propDecidable (L.IsSegHead u)
    if L.IsSegHead u then u
    else
      match L.T.parent u with
      | none => u
      | some p => segHeadAux fuel p

noncomputable def segHead (u : U) : U :=
  L.segHeadAux (L.T.depth u + 1) u

lemma segHeadAux_spec (fuel : ℕ) :
    ∀ u ∈ L.trunkNodes, L.T.depth u < fuel →
      let h := L.segHeadAux fuel u
      h ∈ L.segHeads ∧ L.T.Ancestor h u ∧ L.α u = L.α h ∧
      (∀ w, L.T.Ancestor h w → L.T.Ancestor w u → w ≠ h → ¬ L.IsSegHead w) := by
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro u hu hd
    dsimp only [segHeadAux]
    by_cases hh : L.IsSegHead u
    · rw [if_pos hh]
      exact ⟨L.mem_segHeads_iff.mpr hh, L.T.ancestor_refl u, rfl,
        fun w h1 h2 hne => absurd (L.T.ancestor_antisymm h1 h2).symm hne⟩
    · rw [if_neg hh]
      have hne_r : u ≠ L.trunkRoot := fun hr => hh (L.mem_segHeads_iff.mp (hr ▸ L.trunkRoot_mem_segHeads))
      cases hp : L.T.parent u with
      | none => exact absurd hp (L.parent_ne_none_of_mem_trunkNodes hu hne_r)
      | some p =>
        have hpK : p ∈ L.trunkNodes := L.parent_mem_trunkNodes hu hne_r hp
        have hdp : L.T.depth u = L.T.depth p + 1 := L.T.depth_eq_succ_of_parent hp
        obtain ⟨hh_mem, hh_p, hα_p, hno⟩ := ih p hpK (by omega)
        have hα_up : L.α p = L.α u := by
          by_contra hne_α
          exact hh ⟨hu, Or.inr (Or.inr ⟨p, hp, hne_α⟩)⟩
        refine ⟨hh_mem, L.T.ancestor_trans hh_p (L.T.ancestor_of_parent hp), hα_up.symm.trans hα_p, ?_⟩
        intro w hhw hwu hne
        by_cases hwu_eq : w = u
        · exact hwu_eq ▸ hh
        · exact hno w hhw (L.T.ancestor_parent_of_ne hwu hwu_eq hp) hne

lemma segHead_spec {u : U} (hu : u ∈ L.trunkNodes) :
    L.segHead u ∈ L.segHeads ∧ L.T.Ancestor (L.segHead u) u ∧ L.α u = L.α (L.segHead u) ∧
    (∀ w, L.T.Ancestor (L.segHead u) w → L.T.Ancestor w u → w ≠ L.segHead u → ¬ L.IsSegHead w) :=
  L.segHeadAux_spec (L.T.depth u + 1) u hu (Nat.lt_succ_self _)

lemma segHead_of_isSegHead {h : U} (hh : L.IsSegHead h) : L.segHead h = h := by
  simp [segHead, segHeadAux, hh]

lemma segHead_eq_of_not_isSegHead {u p : U} (hu : u ∈ L.trunkNodes)
    (hnot : ¬ L.IsSegHead u) (hp : L.T.parent u = some p) :
    L.segHead u = L.segHead p := by
  have hne_r : u ≠ L.trunkRoot := fun hr => hnot (L.mem_segHeads_iff.mp (hr ▸ L.trunkRoot_mem_segHeads))
  have hpK := L.parent_mem_trunkNodes hu hne_r hp
  have hsp1 := L.segHead_spec hu
  have hsp2 := L.segHead_spec hpK
  have hanc1 : L.T.Ancestor (L.segHead u) p :=
    L.T.ancestor_parent_of_ne hsp1.2.1 (fun h => hnot (h ▸ L.mem_segHeads_iff.mp hsp1.1)) hp
  rcases L.T.ancestor_total hanc1 hsp2.2.1 with h12 | h21
  · by_contra hne
    exact hsp1.2.2.2 (L.segHead p) h12 (L.T.ancestor_trans hsp2.2.1 (L.T.ancestor_of_parent hp))
      (Ne.symm hne) (L.mem_segHeads_iff.mp hsp2.1)
  · by_contra hne
    exact hsp2.2.2.2 (L.segHead u) h21 hanc1 hne (L.mem_segHeads_iff.mp hsp1.1)

/-- The unique maximal downward vertical path in `K` starting at `h` whose non-head nodes are
not in `segHeads`. -/
noncomputable def segPathAux : ℕ → U → List U
  | 0, u => [u]
  | fuel + 1, u =>
    letI : DecidablePred (fun c => ¬ L.IsSegHead c) := Classical.decPred _
    let chs := (L.trunkChildren u).filter fun c => ¬ L.IsSegHead c
    if h1 : chs.Nonempty then
      u :: segPathAux fuel h1.choose
    else [u]

noncomputable def segPath (h : U) : List U :=
  L.segPathAux (Fintype.card U) h

/-- Every node `u ∈ K` has at most one non-segHead child in `K`. -/
lemma nonSegHead_children_subsingleton (u : U) :
    ∀ c₁ c₂, c₁ ∈ L.trunkChildren u → ¬ L.IsSegHead c₁ →
      c₂ ∈ L.trunkChildren u → ¬ L.IsSegHead c₂ → c₁ = c₂ := by
  intro c₁ c₂ hc1 hnot1 hc2 _
  have ⟨hp1, _⟩ := L.mem_trunkChildren_iff.mp hc1
  have hu_not_crit : u ∉ L.critNodes := fun huc =>
    hnot1 ⟨(L.mem_trunkChildren_iff.mp hc1).2, Or.inr (Or.inl ⟨u, hp1, huc⟩)⟩
  have huK : u ∈ L.trunkNodes := by
    by_contra hnotK
    have hc1_ne_r : c₁ ≠ L.trunkRoot := fun hr => hnot1 (L.mem_segHeads_iff.mp (hr ▸ L.trunkRoot_mem_segHeads))
    exact hnotK (L.parent_mem_trunkNodes (L.mem_trunkChildren_iff.mp hc1).2 hc1_ne_r hp1)
  have hcard1 := L.trunkChildren_card_eq_one_of_not_crit huK hu_not_crit
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
  rw [hc, Finset.mem_singleton] at hc1 hc2
  exact hc1.trans hc2.symm

lemma segPathAux_spec (fuel : ℕ) :
    ∀ u ∈ L.trunkNodes, Fintype.card U - L.T.depth u ≤ fuel →
      ∃ hne : L.segPathAux fuel u ≠ [],
        (L.segPathAux fuel u).head hne = u ∧
        (∀ j (hj : j + 1 < (L.segPathAux fuel u).length),
          L.T.parent ((L.segPathAux fuel u)[j + 1]'hj) = some ((L.segPathAux fuel u)[j]'(by omega))) ∧
        (∀ w ∈ L.segPathAux fuel u, w ∈ L.trunkNodes ∧ L.segHead w = L.segHead u ∧ L.α w = L.α u) ∧
        (∀ w ∈ L.trunkNodes, L.T.Ancestor u w → L.segHead w = L.segHead u → w ∈ L.segPathAux fuel u) ∧
        (∀ c ∈ L.trunkChildren ((L.segPathAux fuel u).getLast hne), L.IsSegHead c) := by
  induction fuel with
  | zero =>
    intro u _ hbd
    have hlt := depth_lt_card L.T u
    omega
  | succ f ih =>
    intro u hu hbd
    letI : DecidablePred (fun c => ¬ L.IsSegHead c) := Classical.decPred _
    dsimp only [segPathAux]
    split_ifs with h1
    · let c := h1.choose
      have hc_mem := h1.choose_spec
      rw [Finset.mem_filter] at hc_mem
      obtain ⟨hc_ch, hc_not⟩ := hc_mem
      obtain ⟨hpar_c, hcK⟩ := L.mem_trunkChildren_iff.mp hc_ch
      have hdc : L.T.depth c = L.T.depth u + 1 := L.T.depth_eq_succ_of_parent hpar_c
      have hlt_u := depth_lt_card L.T u
      obtain ⟨hne_c, hhead_c, hpath_c, hmem_c, hcov_c, hlast_c⟩ := ih c hcK (by omega)
      have hsh_c : L.segHead c = L.segHead u := L.segHead_eq_of_not_isSegHead hcK hc_not hpar_c
      have hα_c : L.α c = L.α u := by
        rw [(L.segHead_spec hcK).2.2.1, hsh_c, ← (L.segHead_spec hu).2.2.1]
      refine ⟨List.cons_ne_nil u _, rfl, ?_, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have h0 : (L.segPathAux f c)[0]'(List.length_pos_of_ne_nil hne_c) = c := by
            rw [← List.head_eq_getElem_zero]; exact hhead_c
          rw [h0]; exact hpar_c
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact hpath_c j' (by simp at hj; omega)
      · intro w hw
        rcases List.mem_cons.mp hw with hwu | hw'
        · rw [hwu]; exact ⟨hu, rfl, rfl⟩
        · obtain ⟨h1', h2', h3'⟩ := hmem_c w hw'
          exact ⟨h1', h2'.trans hsh_c, h3'.trans hα_c⟩
      · intro w hwK huw hsh_w
        by_cases hwu : w = u
        · rw [hwu]; exact List.mem_cons_self
        · right
          obtain ⟨c', hc', hc'w⟩ := L.exists_child_ancestor_of_strict_ancestor hu hwK huw (Ne.symm hwu)
          have hc'_not : ¬ L.IsSegHead c' := by
            intro hsh'
            have hanc1 := (L.segHead_spec hu).2.1
            have hanc2 : L.T.Ancestor (L.segHead w) c' := by
              rw [hsh_w]; exact L.T.ancestor_trans hanc1 (L.T.ancestor_of_parent (L.mem_trunkChildren_iff.mp hc').1)
            have hc'_ne : c' ≠ L.segHead w := by
              intro heq
              have hd1 := L.T.depth_le_of_ancestor (hsh_w ▸ hanc1)
              have hd2 := L.T.depth_eq_succ_of_parent (L.mem_trunkChildren_iff.mp hc').1
              rw [heq] at hd2
              omega
            exact (L.segHead_spec hwK).2.2.2 c' hanc2 hc'w hc'_ne hsh'
          have hc'_eq : c' = c :=
            L.nonSegHead_children_subsingleton u c' c hc' hc'_not hc_ch hc_not
          subst hc'_eq
          exact hcov_c w hwK hc'w (hsh_w.trans hsh_c.symm)
      · intro d hd
        have hgl : (u :: L.segPathAux f c).getLast (List.cons_ne_nil u _) =
            (L.segPathAux f c).getLast hne_c := List.getLast_cons hne_c
        rw [hgl] at hd
        exact hlast_c d hd
    · refine ⟨List.cons_ne_nil u [], rfl, fun j hj => by simp at hj, ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_singleton] at hw
        rw [hw]
        exact ⟨hu, rfl, rfl⟩
      · intro w hwK huw hsh_w
        simp only [List.mem_singleton]
        by_contra hne
        obtain ⟨c', hc', hc'w⟩ := L.exists_child_ancestor_of_strict_ancestor hu hwK huw (Ne.symm hne)
        have hc'_not : ¬ L.IsSegHead c' := by
          intro hsh'
          have hanc1 := (L.segHead_spec hu).2.1
          have hanc2 : L.T.Ancestor (L.segHead w) c' := by
            rw [hsh_w]; exact L.T.ancestor_trans hanc1 (L.T.ancestor_of_parent (L.mem_trunkChildren_iff.mp hc').1)
          have hc'_ne : c' ≠ L.segHead w := by
            intro heq
            have hd1 := L.T.depth_le_of_ancestor (hsh_w ▸ hanc1)
            have hd2 := L.T.depth_eq_succ_of_parent (L.mem_trunkChildren_iff.mp hc').1
            rw [heq] at hd2
            omega
          exact (L.segHead_spec hwK).2.2.2 c' hanc2 hc'w hc'_ne hsh'
        exact h1 ⟨c', by rw [Finset.mem_filter]; exact ⟨hc', hc'_not⟩⟩
      · intro c hc
        by_contra hnot
        exact h1 ⟨c, by rw [Finset.mem_filter]; exact ⟨hc, hnot⟩⟩

lemma segPath_ne_nil {h : U} (hh : h ∈ L.segHeads) : L.segPath h ≠ [] :=
  (L.segPathAux_spec (Fintype.card U) h (L.mem_segHeads_iff.mp hh).1 (by omega)).choose

lemma segPath_head {h : U} (hh : h ∈ L.segHeads) :
    (L.segPath h).head (L.segPath_ne_nil hh) = h :=
  (L.segPathAux_spec (Fintype.card U) h (L.mem_segHeads_iff.mp hh).1 (by omega)).choose_spec.1

lemma segPath_parent {h : U} (hh : h ∈ L.segHeads) {j : ℕ} (hj : j + 1 < (L.segPath h).length) :
    L.T.parent ((L.segPath h)[j + 1]'hj) = some ((L.segPath h)[j]'(by omega)) :=
  (L.segPathAux_spec (Fintype.card U) h (L.mem_segHeads_iff.mp hh).1 (by omega)).choose_spec.2.1 j hj

lemma segPath_mem_spec {h : U} (hh : h ∈ L.segHeads) {w : U} (hw : w ∈ L.segPath h) :
    w ∈ L.trunkNodes ∧ L.segHead w = h ∧ L.α w = L.α h := by
  have h1 := (L.segPathAux_spec (Fintype.card U) h (L.mem_segHeads_iff.mp hh).1 (by omega)).choose_spec.2.2.1 w hw
  rw [L.segHead_of_isSegHead (L.mem_segHeads_iff.mp hh)] at h1
  exact h1

lemma mem_segPath_segHead {w : U} (hw : w ∈ L.trunkNodes) :
    w ∈ L.segPath (L.segHead w) := by
  have hsp := L.segHead_spec hw
  have hh := hsp.1
  have h1 := (L.segPathAux_spec (Fintype.card U) (L.segHead w) (L.mem_segHeads_iff.mp hh).1 (by omega)).choose_spec.2.2.2.1
    w hw hsp.2.1 (by rw [L.segHead_of_isSegHead (L.mem_segHeads_iff.mp hh)])
  exact h1

lemma segPath_getLast_children_isSegHead {h : U} (hh : h ∈ L.segHeads) :
    ∀ c ∈ L.trunkChildren ((L.segPath h).getLast (L.segPath_ne_nil hh)), L.IsSegHead c :=
  (L.segPathAux_spec (Fintype.card U) h (L.mem_segHeads_iff.mp hh).1 (by omega)).choose_spec.2.2.2.2

lemma segPath_disjoint {h₁ h₂ : U} (hh₁ : h₁ ∈ L.segHeads) (hh₂ : h₂ ∈ L.segHeads)
    (hne : h₁ ≠ h₂) {w : U} (hw₁ : w ∈ L.segPath h₁) : w ∉ L.segPath h₂ := by
  intro hw₂
  have e1 := (L.segPath_mem_spec hh₁ hw₁).2.1
  have e2 := (L.segPath_mem_spec hh₂ hw₂).2.1
  exact hne (e1.symm.trans e2)

lemma segPath_nodup {h : U} (hh : h ∈ L.segHeads) : (L.segPath h).Nodup := by
  have hdepth_inc : ∀ i j : ℕ, (hi : i < (L.segPath h).length) → (hj : j < (L.segPath h).length) →
      i < j → L.T.depth ((L.segPath h)[i]'hi) < L.T.depth ((L.segPath h)[j]'hj) := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j' ih =>
      have hp := L.segPath_parent hh hj
      have hdp := L.T.depth_eq_succ_of_parent hp
      by_cases heq : i = j'
      · subst heq; omega
      · have := ih (by omega) (by omega); omega
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hdepth_inc i j hi hj hlt; rw [heq] at this; omega
  · have := hdepth_inc j i hj hi hgt; rw [heq] at this; omega

/-- For every non-root segment head `h ∈ segHeads` with `parent h = some p`, `p` is the LAST
element of `segPath (segHead p)`! -/
lemma parent_eq_segPath_getLast {h p : U} (hh : h ∈ L.segHeads) (hne : h ≠ L.trunkRoot)
    (hp : L.T.parent h = some p) :
    p = (L.segPath (L.segHead p)).getLast (L.segPath_ne_nil (L.segHead_spec (L.parent_mem_trunkNodes
      (L.mem_segHeads_iff.mp hh).1 hne hp)).1) := by
  have hpK := L.parent_mem_trunkNodes (L.mem_segHeads_iff.mp hh).1 hne hp
  have hsp_p := L.segHead_spec hpK
  set h' := L.segHead p
  have hh' : h' ∈ L.segHeads := hsp_p.1
  have hp_in : p ∈ L.segPath h' := L.mem_segPath_segHead hpK
  -- Express `p = (segPath h')[idx]`; if `idx + 1 < length`, then the next node `c` has `parent c = some p`
  -- AND `¬ IsSegHead c`, so `p ∉ critNodes` (`degK p = 1`), hence `c = h`, contradicting `IsSegHead h`!
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp_in
  have hlast_idx : idx + 1 = (L.segPath h').length := by
    by_contra hne_len
    have hlt : idx + 1 < (L.segPath h').length := by omega
    let c := (L.segPath h')[idx + 1]'hlt
    have hpc : L.T.parent c = some p := by
      rw [← hget]; exact L.segPath_parent hh' hlt
    have hc_spec := L.segPath_mem_spec hh' (List.getElem_mem hlt)
    have hc_ne_h' : c ≠ h' := by
      intro heq
      have hd1 := L.T.depth_le_of_ancestor hsp_p.2.1
      have hd2 := L.T.depth_eq_succ_of_parent hpc
      rw [heq] at hd2
      omega
    have hc_not_head : ¬ L.IsSegHead c :=
      (L.segHead_spec hc_spec.1).2.2.2 c (hc_spec.2.1.symm ▸ L.T.ancestor_trans hsp_p.2.1 (L.T.ancestor_of_parent hpc))
        (L.T.ancestor_refl c) (hc_spec.2.1.symm ▸ hc_ne_h')
    have hp_not_crit : p ∉ L.critNodes := fun hpc' =>
      hc_not_head ⟨hc_spec.1, Or.inr (Or.inl ⟨p, hpc, hpc'⟩)⟩
    have hdeg1 := L.trunkChildren_card_eq_one_of_not_crit hpK hp_not_crit
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hdeg1
    have hc_eq : c = u₀ := by
      have : c ∈ L.trunkChildren p := L.mem_trunkChildren_iff.mpr ⟨hpc, hc_spec.1⟩
      rw [hu₀, Finset.mem_singleton] at this; exact this
    have hh_eq : h = u₀ := by
      have : h ∈ L.trunkChildren p := L.mem_trunkChildren_iff.mpr ⟨hp, (L.mem_segHeads_iff.mp hh).1⟩
      rw [hu₀, Finset.mem_singleton] at this; exact this
    exact hc_not_head ((hc_eq.trans hh_eq.symm) ▸ L.mem_segHeads_iff.mp hh)
  rw [List.getLast_eq_getElem]
  conv_lhs => rw [← hget]
  congr 1
  change idx + 1 = (L.segPath (L.segHead p)).length at hlast_idx
  omega

/-- Parent of a segment head `h ∈ segHeads`: `none` for `trunkRoot`, `some (segHead p)` otherwise. -/
noncomputable def headParent (h : {u : U // u ∈ L.segHeads}) : Option {u : U // u ∈ L.segHeads} :=
  if hne : h.1 = L.trunkRoot then none
  else
    let hsome : (L.T.parent h.1).isSome :=
      Option.isSome_iff_ne_none.mpr (L.parent_ne_none_of_mem_trunkNodes (L.mem_segHeads_iff.mp h.2).1 hne)
    let p := (L.T.parent h.1).get hsome
    have hp : L.T.parent h.1 = some p := (Option.some_get hsome).symm
    some ⟨L.segHead p, (L.segHead_spec (L.parent_mem_trunkNodes (L.mem_segHeads_iff.mp h.2).1 hne hp)).1⟩

lemma headParent_root : L.headParent ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ = none := by
  simp [headParent]

lemma headParent_eq_some {h : {u : U // u ∈ L.segHeads}} (hne : h.1 ≠ L.trunkRoot)
    {p : U} (hp : L.T.parent h.1 = some p) :
    L.headParent h = some ⟨L.segHead p,
      (L.segHead_spec (L.parent_mem_trunkNodes (L.mem_segHeads_iff.mp h.2).1 hne hp)).1⟩ := by
  unfold headParent
  simp only [hne, ↓reduceDIte, Option.some.injEq]
  apply Subtype.ext
  dsimp only
  exact congrArg L.segHead (by simp [hp])

lemma headParent_depth_lt {h p' : {u : U // u ∈ L.segHeads}} (hp' : L.headParent h = some p') :
    L.T.depth p'.1 < L.T.depth h.1 := by
  by_cases hr : h.1 = L.trunkRoot
  · have : h = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := Subtype.ext hr
    rw [this, L.headParent_root] at hp'; cases hp'
  · cases hp : L.T.parent h.1 with
    | none => exact absurd hp (L.parent_ne_none_of_mem_trunkNodes (L.mem_segHeads_iff.mp h.2).1 hr)
    | some p =>
      rw [L.headParent_eq_some hr hp] at hp'
      have heq := Option.some.inj hp'
      have hpK := L.parent_mem_trunkNodes (L.mem_segHeads_iff.mp h.2).1 hr hp
      have hanc := (L.segHead_spec hpK).2.1
      have hd1 := L.T.depth_le_of_ancestor hanc
      have hd2 := L.T.depth_eq_succ_of_parent hp
      have hval : p'.1 = L.segHead p := (congrArg Subtype.val heq).symm
      rw [hval]; omega

/-- Canonical numbering of `segHeads` onto `Fin L.segHeads.card` sending `trunkRoot` to `⟨0, _⟩`. -/
noncomputable def headEquiv : {u : U // u ∈ L.segHeads} ≃ Fin L.segHeads.card := by
  classical
  have hpos : 0 < L.segHeads.card := Finset.card_pos.mpr ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩
  let e0 : {u : U // u ∈ L.segHeads} ≃ Fin L.segHeads.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  exact e0.trans (Equiv.swap (e0 ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩) ⟨0, hpos⟩)

lemma headEquiv_root :
    L.headEquiv ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ =
      ⟨0, Finset.card_pos.mpr ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩⟩ := by
  simp [headEquiv]

/-- **Generic compression `L.compress`** (`[BK96, §5]`): compresses `L` together with cost lists
`cost : U → List ℕ` into a valid `BKState w W`. -/
noncomputable def compress {w W : ℕ} (hX_le : L.X.card ≤ W + 1)
    (cost : U → List ℕ) (hcost_ne : ∀ u ∈ L.trunkNodes, cost u ≠ [])
    (hcost_bd : ∀ u ∈ L.trunkNodes, ∀ c ∈ cost u, (L.α u).card + c ≤ w + 1) :
    BKState w W :=
  let m := L.segHeads.card
  have hm_le : m ≤ bkMaxNodes W := by
    have h1 := L.segHeads_card_le
    unfold bkMaxNodes
    have hsq : L.X.card ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left hX_le 2
    omega
  let par : Fin m → Option (Fin m) := fun i =>
    (L.headParent (L.headEquiv.symm i)).map L.headEquiv
  let alph : Fin m → Finset (Fin (W + 1)) := fun i =>
    encodeBnd L.X (L.α (L.headEquiv.symm i).1)
  let sq : Fin m → BKTypicalSeq w := fun i =>
    let h := L.headEquiv.symm i
    let raw := (L.segPath h.1).flatMap cost
    have hne_raw : raw ≠ [] := by
      have hne_P := L.segPath_ne_nil h.2
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_P
      simp only [raw, hx, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hc0
      exact absurd hc0 (hcost_ne x (L.segPath_mem_spec h.2 (by rw [hx]; exact List.mem_cons_self)).1)
    have hbd_raw : ∀ c ∈ raw, c ≤ w + 1 := by
      intro c hc
      obtain ⟨u, huP, hcu⟩ := List.mem_flatMap.mp hc
      have huK := (L.segPath_mem_spec h.2 huP).1
      have := hcost_bd u huK c hcu
      omega
    ⟨typicalSeq raw, typicalSeq_mem_allTypicalSeqs hne_raw hbd_raw⟩
  ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ⟨par, alph, sq⟩⟩

lemma compress_parent_isRooted {w W : ℕ} (hX_le : L.X.card ≤ W + 1)
    (cost : U → List ℕ) (hcost_ne : ∀ u ∈ L.trunkNodes, cost u ≠ [])
    (hcost_bd : ∀ u ∈ L.trunkNodes, ∀ c ∈ cost u, (L.α u).card + c ≤ w + 1) :
    let q := L.compress hX_le cost hcost_ne hcost_bd
    ∃ hm : 0 < q.1.1, IsRootedParent hm q.2.parent := by
  have hm : 0 < L.segHeads.card := Finset.card_pos.mpr ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩
  refine ⟨hm, ?_, ?_⟩
  · -- `parent 0 = none`
    have hsym0 : L.headEquiv.symm ⟨0, hm⟩ = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := by
      rw [Equiv.symm_apply_eq]; exact L.headEquiv_root.symm
    simp [compress, hsym0, headParent]
  · -- Every `i` reaches `0` by strong induction on `L.T.depth (L.headEquiv.symm i).1`!
    intro i
    suffices h : ∀ d : ℕ, ∀ j : Fin L.segHeads.card, L.T.depth (L.headEquiv.symm j).1 ≤ d →
        ∃ k, (parentStep (L.compress hX_le cost hcost_ne hcost_bd).2.parent)^[k] (some j) =
          some ⟨0, hm⟩ from h _ i le_rfl
    intro d
    induction d with
    | zero =>
      intro j hd
      have hj_r : (L.headEquiv.symm j).1 = L.trunkRoot := by
        have hanc := (L.mem_trunkNodes_iff.mp (L.mem_segHeads_iff.mp (L.headEquiv.symm j).2).1).1
        have hle := L.T.depth_le_of_ancestor hanc
        exact (L.T.eq_of_ancestor_of_depth_eq hanc (by omega)).symm
      have hj0 : j = ⟨0, hm⟩ := by
        have : L.headEquiv.symm j = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := Subtype.ext hj_r
        have := congrArg L.headEquiv this
        simpa [L.headEquiv_root] using this
      exact ⟨0, congrArg some hj0⟩
    | succ d ih =>
      intro j hd
      by_cases hj_r : (L.headEquiv.symm j).1 = L.trunkRoot
      · have hj0 : j = ⟨0, hm⟩ := by
          have : L.headEquiv.symm j = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := Subtype.ext hj_r
          have := congrArg L.headEquiv this
          simpa [L.headEquiv_root] using this
        exact ⟨0, congrArg some hj0⟩
      · cases hp : L.headParent (L.headEquiv.symm j) with
        | none =>
          exfalso
          cases hpT : L.T.parent (L.headEquiv.symm j).1 with
          | none =>
            exact L.parent_ne_none_of_mem_trunkNodes
              (L.mem_segHeads_iff.mp (L.headEquiv.symm j).2).1 hj_r hpT
          | some p => rw [L.headParent_eq_some hj_r hpT] at hp; cases hp
        | some p' =>
          have hlt := L.headParent_depth_lt hp
          obtain ⟨k, hk⟩ := ih (L.headEquiv p') (by simp; omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          change (parentStep (L.compress hX_le cost hcost_ne hcost_bd).2.parent)^[k]
            ((L.headParent (L.headEquiv.symm j)).map L.headEquiv) = some ⟨0, hm⟩
          rw [hp]
          exact hk

lemma compress_ancestor_iff {w W : ℕ} (hX_le : L.X.card ≤ W + 1)
    (cost : U → List ℕ) (hcost_ne : ∀ u ∈ L.trunkNodes, cost u ≠ [])
    (hcost_bd : ∀ u ∈ L.trunkNodes, ∀ c ∈ cost u, (L.α u).card + c ≤ w + 1)
    {hm : 0 < (L.compress hX_le cost hcost_ne hcost_bd).1.1}
    {hpar : IsRootedParent hm (L.compress hX_le cost hcost_ne hcost_bd).2.parent}
    (i j : Fin (L.compress hX_le cost hcost_ne hcost_bd).1.1) :
    (rootedTreeOfParent hm (L.compress hX_le cost hcost_ne hcost_bd).2.parent hpar).Ancestor i j ↔
      L.T.Ancestor (L.headEquiv.symm i).1 (L.headEquiv.symm j).1 := by
  let Tq := rootedTreeOfParent hm (L.compress hX_le cost hcost_ne hcost_bd).2.parent hpar
  constructor
  · intro ⟨k, hk⟩
    induction k generalizing j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk
      subst hk; exact L.T.ancestor_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change (parentStep Tq.parent)^[k] (Tq.parent j) = some i at hk
      cases hp : Tq.parent j with
      | none =>
        rw [hp] at hk
        have hnone : ∀ n, (parentStep Tq.parent)^[n] none = none := by
          intro n; induction n with | zero => rfl | succ n ihn => simp [Function.iterate_succ_apply, parentStep, ihn]
        rw [hnone] at hk; cases hk
      | some pj =>
        rw [hp] at hk
        have hanc_ipj := ih pj hk
        -- `Tq.parent j = some pj` means `L.headParent (headEquiv.symm j) = some (headEquiv.symm pj)`!
        have hp' : L.headParent (L.headEquiv.symm j) = some (L.headEquiv.symm pj) := by
          have h1 : (L.headParent (L.headEquiv.symm j)).map L.headEquiv = some pj := hp
          cases h2 : L.headParent (L.headEquiv.symm j) with
          | none => simp [h2] at h1
          | some x =>
            simp only [h2, Option.map_some] at h1
            congr 1
            have h1' : L.headEquiv x = pj := Option.some.inj h1
            rw [← h1', Equiv.symm_apply_apply]
        have hanc_pjj : L.T.Ancestor (L.headEquiv.symm pj).1 (L.headEquiv.symm j).1 := by
          by_cases hr : (L.headEquiv.symm j).1 = L.trunkRoot
          · have : L.headEquiv.symm j = ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ := Subtype.ext hr
            rw [this, L.headParent_root] at hp'; cases hp'
          · cases hpT : L.T.parent (L.headEquiv.symm j).1 with
            | none => exact absurd hpT (L.parent_ne_none_of_mem_trunkNodes (L.mem_segHeads_iff.mp (L.headEquiv.symm j).2).1 hr)
            | some p =>
              rw [L.headParent_eq_some hr hpT] at hp'
              have heq := Option.some.inj hp'
              have hval : (L.headEquiv.symm pj).1 = L.segHead p := (congrArg Subtype.val heq).symm
              rw [hval]
              exact L.T.ancestor_trans (L.segHead_spec (L.parent_mem_trunkNodes
                (L.mem_segHeads_iff.mp (L.headEquiv.symm j).2).1 hr hpT)).2.1 (L.T.ancestor_of_parent hpT)
        exact L.T.ancestor_trans hanc_ipj hanc_pjj
  · intro hanc
    -- Strong induction on `L.T.depth (headEquiv.symm j).1 - L.T.depth (headEquiv.symm i).1`!
    suffices h : ∀ d : ℕ, ∀ j' : Fin L.segHeads.card,
        L.T.depth (L.headEquiv.symm j').1 - L.T.depth (L.headEquiv.symm i).1 ≤ d →
        L.T.Ancestor (L.headEquiv.symm i).1 (L.headEquiv.symm j').1 → Tq.Ancestor i j' from
      h _ j le_rfl hanc
    intro d
    induction d with
    | zero =>
      intro j' hd hij
      have hle := L.T.depth_le_of_ancestor hij
      have heq_val := L.T.eq_of_ancestor_of_depth_eq hij (by omega)
      have heq : i = j' := L.headEquiv.symm.injective (Subtype.ext heq_val)
      subst heq; exact Tq.ancestor_refl i
    | succ d ih =>
      intro j' hd hij
      by_cases heq : i = j'
      · subst heq; exact Tq.ancestor_refl i
      · have hne_val : (L.headEquiv.symm i).1 ≠ (L.headEquiv.symm j').1 :=
          fun h => heq (L.headEquiv.symm.injective (Subtype.ext h))
        have hj'_ne_r : (L.headEquiv.symm j').1 ≠ L.trunkRoot := by
          intro hr
          have hri := (L.mem_trunkNodes_iff.mp (L.mem_segHeads_iff.mp (L.headEquiv.symm i).2).1).1
          exact hne_val (L.T.ancestor_antisymm hij (hr ▸ hri))
        cases hpT : L.T.parent (L.headEquiv.symm j').1 with
        | none =>
          exact absurd hpT (L.parent_ne_none_of_mem_trunkNodes
            (L.mem_segHeads_iff.mp (L.headEquiv.symm j').2).1 hj'_ne_r)
        | some p =>
          have hpK := L.parent_mem_trunkNodes
            (L.mem_segHeads_iff.mp (L.headEquiv.symm j').2).1 hj'_ne_r hpT
          have hi_p : L.T.Ancestor (L.headEquiv.symm i).1 p :=
            L.T.ancestor_parent_of_ne hij hne_val hpT
          have hsp_p := L.segHead_spec hpK
          have hi_shp : L.T.Ancestor (L.headEquiv.symm i).1 (L.segHead p) := by
            rcases L.T.ancestor_total hi_p hsp_p.2.1 with h1 | h2
            · exact h1
            · by_cases heq' : (L.headEquiv.symm i).1 = L.segHead p
              · rw [heq']; exact L.T.ancestor_refl _
              · exact absurd (L.mem_segHeads_iff.mp (L.headEquiv.symm i).2)
                  (hsp_p.2.2.2 _ h2 hi_p heq')
          let pj : Fin L.segHeads.card := L.headEquiv ⟨L.segHead p, hsp_p.1⟩
          have hpj_par : Tq.parent j' = some pj := by
            change (L.headParent (L.headEquiv.symm j')).map L.headEquiv = some pj
            rw [L.headParent_eq_some hj'_ne_r hpT]; rfl
          have hlt := L.headParent_depth_lt (L.headParent_eq_some hj'_ne_r hpT)
          have hlt_pj : L.T.depth (L.headEquiv.symm pj).1 < L.T.depth (L.headEquiv.symm j').1 := by
            simpa [pj] using hlt
          have hle_i := L.T.depth_le_of_ancestor hi_shp
          have hanc_ipj : Tq.Ancestor i pj := ih pj (by omega) (by simpa [pj] using hi_shp)
          exact Tq.ancestor_trans hanc_ipj (Tq.ancestor_of_parent hpj_par)

/-- `L.compress` is always a valid `BKState w W` for `L.X.card`. -/
theorem compress_isValid {w W : ℕ} (hX_le : L.X.card ≤ W + 1)
    (cost : U → List ℕ) (hcost_ne : ∀ u ∈ L.trunkNodes, cost u ≠ [])
    (hcost_bd : ∀ u ∈ L.trunkNodes, ∀ c ∈ cost u, (L.α u).card + c ≤ w + 1) :
    (L.compress hX_le cost hcost_ne hcost_bd).IsValid L.X.card := by
  have hne0 : L.X.card ≠ 0 := Finset.card_ne_zero.mpr L.hX_ne
  refine ⟨hX_le, ?_⟩
  simp only [hne0, ↓reduceDIte]
  obtain ⟨hm, hpar⟩ := L.compress_parent_isRooted hX_le cost hcost_ne hcost_bd
  refine ⟨hm, hpar, ?_, ?_, ?_⟩
  · intro i
    have hmem_head := (L.headEquiv.symm i).2
    have hcard_α : (encodeBnd (W := W) L.X (L.α (L.headEquiv.symm i).1)).card =
        (L.α (L.headEquiv.symm i).1).card :=
      card_encodeBnd hX_le (L.hα_sub _)
    refine ⟨fun x hx => encodeBnd_lt_card hx, ?_, ?_⟩
    · apply typicalSeq_ne_nil_of_ne_nil
      have hne_P := L.segPath_ne_nil hmem_head
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_P
      simp only [hx, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hc0
      exact absurd hc0 (hcost_ne x (L.segPath_mem_spec hmem_head (by rw [hx]; exact List.mem_cons_self)).1)
    · intro c hc
      have hc_raw := (typicalSeq_spec _).2.2.1 c hc
      obtain ⟨u, huP, hcu⟩ := List.mem_flatMap.mp hc_raw
      have ⟨huK, _, hα_eq⟩ := L.segPath_mem_spec hmem_head huP
      have hbd := hcost_bd u huK c hcu
      change (encodeBnd (W := W) L.X (L.α (L.headEquiv.symm i).1)).card + c ≤ w + 1
      rw [hcard_α, ← hα_eq]
      exact hbd
  · intro k
    have hk_lt : k.1 < (L.X.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact k.2
    let v := (L.X.sort (· ≤ ·))[k.1]'hk_lt
    have hvX : v ∈ L.X := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_lt)
    let tU := L.topOf v hvX
    have ht_head : tU ∈ L.segHeads :=
      L.critNodes_subset_segHeads (L.termSet_subset_critNodes (L.mem_termSet_iff.mpr ⟨v, hvX, rfl⟩))
    let t := L.headEquiv ⟨tU, ht_head⟩
    refine ⟨t, ?_, ?_⟩
    · change (⟨k.1, by omega⟩ : Fin (W + 1)) ∈ encodeBnd L.X (L.α (L.headEquiv.symm t).1)
      rw [mem_encodeBnd_iff]
      refine ⟨hk_lt, ?_⟩
      simpa [t] using L.topOf_mem v hvX
    · intro u hu
      refine (L.compress_ancestor_iff hX_le cost hcost_ne hcost_bd (hm := hm) (hpar := hpar) t u).mpr ?_
      change (⟨k.1, by omega⟩ : Fin (W + 1)) ∈ encodeBnd L.X (L.α (L.headEquiv.symm u).1) at hu
      obtain ⟨_, hv_in⟩ := mem_encodeBnd_iff.mp hu
      simpa [t] using L.topOf_ancestor v hvX hv_in
  · intro k a c d hac hcd ha hd
    have hac' := (L.compress_ancestor_iff hX_le cost hcost_ne hcost_bd (hm := hm) (hpar := hpar) a c).mp hac
    have hcd' := (L.compress_ancestor_iff hX_le cost hcost_ne hcost_bd (hm := hm) (hpar := hpar) c d).mp hcd
    change (⟨k.1, by omega⟩ : Fin (W + 1)) ∈ encodeBnd L.X (L.α (L.headEquiv.symm a).1) at ha
    change (⟨k.1, by omega⟩ : Fin (W + 1)) ∈ encodeBnd L.X (L.α (L.headEquiv.symm d).1) at hd
    obtain ⟨hk_lt, hva⟩ := mem_encodeBnd_iff.mp ha
    obtain ⟨_, hvd⟩ := mem_encodeBnd_iff.mp hd
    change (⟨k.1, by omega⟩ : Fin (W + 1)) ∈ encodeBnd L.X (L.α (L.headEquiv.symm c).1)
    rw [mem_encodeBnd_iff]
    exact ⟨hk_lt, L.hα_conv _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_lt))
      _ _ _ hac' hcd' hva hvd⟩

end LabeledTrunkData

end GenericCompression

/-! ## `extractChar`, `projectChar`, `BKCharLe`, `BKJoin`, and Projection Commutation -/

section BKOperations

/-- Build `LabeledTrunkData` from a valid rooted TD `D` and a nonempty boundary `X ⊆ VG`. -/
noncomputable def tdTrunkData {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (D : RootedTD U) (hD : D.IsRootedTD G VG)
    (X : Finset ℕ) (hX_sub : X ⊆ VG) (hX_ne : X.Nonempty) : LabeledTrunkData U where
  T := D.tree
  X := X
  hX_ne := hX_ne
  α u := D.bag u ∩ X
  hα_sub _ := Finset.inter_subset_right
  hα_top v hv :=
    ⟨D.topNode hD (hX_sub hv),
     Finset.mem_inter.mpr ⟨D.topNode_mem_bag hD (hX_sub hv), hv⟩,
     fun _ hu => D.topNode_ancestor_of_mem_bag hD (hX_sub hv) (Finset.mem_inter.mp hu).1⟩
  hα_conv v hv a b c hab hbc ha hc :=
    Finset.mem_inter.mpr
      ⟨D.mem_bag_of_ancestor_of_mem_bag hD (hX_sub hv)
        (D.tree.ancestor_trans (D.topNode_ancestor_of_mem_bag hD (hX_sub hv) (Finset.mem_inter.mp ha).1) hab)
        hbc (Finset.mem_inter.mp hc).1,
       hv⟩

/-- **Characteristic extraction `extractChar`** (`[BK96, §5]`): extracts the `BKState w W` of a
width-`≤ w` rooted TD `D` with respect to boundary `X ⊆ VG` (`|X| ≤ W + 1`). -/
noncomputable def extractChar (w W : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (D : RootedTD U) (hD : D.IsRootedTD G VG)
    (hw : D.WidthAtMost w) (X : Finset ℕ) (hX_sub : X ⊆ VG) (hX_le : X.card ≤ W + 1) :
    BKState w W :=
  if hne : X.Nonempty then
    (tdTrunkData D hD X hX_sub hne).compress hX_le
      (fun u => [(D.bag u \ X).card])
      (fun _ _ => List.cons_ne_nil _ _)
      (fun u _ c hc => by
        simp only [List.mem_singleton] at hc
        subst hc
        have hpart : (D.bag u ∩ X).card + (D.bag u \ X).card = (D.bag u).card :=
          Finset.card_inter_add_card_sdiff (D.bag u) X
        have hwu := hw u
        change (D.bag u ∩ X).card + (D.bag u \ X).card ≤ w + 1
        omega)
  else
    emptyBKState w W

lemma extractChar_isValid (w W : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (D : RootedTD U) (hD : D.IsRootedTD G VG)
    (hw : D.WidthAtMost w) (X : Finset ℕ) (hX_sub : X ⊆ VG) (hX_le : X.card ≤ W + 1) :
    (extractChar w W D hD hw X hX_sub hX_le).IsValid X.card := by
  unfold extractChar
  split_ifs with hne
  · exact (tdTrunkData D hD X hX_sub hne).compress_isValid hX_le _ _ _
  · have h0 : X.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [h0]
    exact emptyBKState_isValid w W

/-- Build `LabeledTrunkData` from a valid `BKState w W` on `B` restricted to a nonempty subset
`X' ⊆ B`. -/
noncomputable def stateTrunkData {w W : ℕ} (q : BKState w W) {B X' : Finset ℕ}
    (hX'_sub : X' ⊆ B) (hX'_ne : X'.Nonempty) (hq : q.IsValid B.card) :
    LabeledTrunkData (Fin q.1.1) := by
  have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hX'_ne.mono hX'_sub)
  have hq2 := hq.2
  simp only [hB_ne, ↓reduceDIte] at hq2
  let hm : 0 < q.1.1 := hq2.choose
  let hpar : IsRootedParent hm q.2.parent := hq2.choose_spec.choose
  let hspec := hq2.choose_spec.choose_spec
  let Tq := rootedTreeOfParent hm q.2.parent hpar
  refine {
    T := Tq
    X := X'
    hX_ne := hX'_ne
    α := fun i => decodeBnd B (q.2.alpha i) ∩ X'
    hα_sub := fun _ => Finset.inter_subset_right
    hα_top := fun v hv => ?_
    hα_conv := fun v hv a b c hab hbc ha hc => ?_ }
  · have hvB : v ∈ B := hX'_sub hv
    have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvB
    let idx := (B.sort (· ≤ ·)).idxOf v
    have hidx_lt : idx < B.card := by
      rw [← Finset.length_sort (r := (· ≤ ·)) (s := B)]
      exact List.idxOf_lt_length_iff.mpr hv_sort
    have hidx_len : idx < (B.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
    have hget : (B.sort (· ≤ ·))[idx]'hidx_len = v := List.getElem_idxOf hidx_len
    obtain ⟨t, ht_mem, ht_anc⟩ := hspec.2.1 ⟨idx, hidx_lt⟩
    refine ⟨t, Finset.mem_inter.mpr ⟨mem_decodeBnd_iff.mpr ⟨⟨idx, by have := hq.1; omega⟩, ht_mem, hidx_len, hget⟩, hv⟩, ?_⟩
    intro u hu
    obtain ⟨j, hj_mem, hj_len, hj_get⟩ := mem_decodeBnd_iff.mp (Finset.mem_inter.mp hu).1
    have hj_eq : j = ⟨idx, by have := hq.1; omega⟩ :=
      Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp (hj_get.trans hget.symm))
    have hmem_k : (⟨idx, by have := hq.1; omega⟩ : Fin (W + 1)) ∈ q.2.alpha u := hj_eq ▸ hj_mem
    exact ht_anc u hmem_k
  · have hvB : v ∈ B := hX'_sub hv
    have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvB
    let idx := (B.sort (· ≤ ·)).idxOf v
    have hidx_lt : idx < B.card := by
      rw [← Finset.length_sort (r := (· ≤ ·)) (s := B)]
      exact List.idxOf_lt_length_iff.mpr hv_sort
    have hidx_len : idx < (B.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
    have hget : (B.sort (· ≤ ·))[idx]'hidx_len = v := List.getElem_idxOf hidx_len
    have ha_k : (⟨idx, by have := hq.1; omega⟩ : Fin (W + 1)) ∈ q.2.alpha a := by
      obtain ⟨j, hj_mem, hj_len, hj_get⟩ := mem_decodeBnd_iff.mp (Finset.mem_inter.mp ha).1
      have hj_eq : j = ⟨idx, by have := hq.1; omega⟩ :=
        Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp (hj_get.trans hget.symm))
      exact hj_eq ▸ hj_mem
    have hc_k : (⟨idx, by have := hq.1; omega⟩ : Fin (W + 1)) ∈ q.2.alpha c := by
      obtain ⟨j, hj_mem, hj_len, hj_get⟩ := mem_decodeBnd_iff.mp (Finset.mem_inter.mp hc).1
      have hj_eq : j = ⟨idx, by have := hq.1; omega⟩ :=
        Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp (hj_get.trans hget.symm))
      exact hj_eq ▸ hj_mem
    have hb_k := hspec.2.2 ⟨idx, hidx_lt⟩ a b c hab hbc ha_k hc_k
    exact Finset.mem_inter.mpr ⟨mem_decodeBnd_iff.mpr ⟨⟨idx, by have := hq.1; omega⟩, hb_k, hidx_len, hget⟩, hv⟩

/-- **Unified Forget (`addCost = true`) / Delete (`addCost = false`) projection `projectChar`**
(`[BK96, §5]`): projects a valid `BKState w W` on boundary `B` onto any subset `X' ⊆ B`. -/
noncomputable def projectChar (w W : ℕ) (addCost : Bool) (q : BKState w W)
    (B X' : Finset ℕ) (hX'_sub : X' ⊆ B) (hq : q.IsValid B.card) : BKState w W :=
  if hne : X'.Nonempty then
    have hX'_le : X'.card ≤ W + 1 := le_trans (Finset.card_le_card hX'_sub) hq.1
    have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
    have hq_node : ∀ i : Fin q.1.1,
        (∀ x ∈ q.2.alpha i, x.1 < B.card) ∧
        (q.2.seq i).1 ≠ [] ∧
        (∀ c ∈ (q.2.seq i).1, (q.2.alpha i).card + c ≤ w + 1) := by
      have hq2 := hq.2
      simp only [hB_ne, ↓reduceDIte] at hq2
      exact hq2.choose_spec.choose_spec.1
    let delta : Fin q.1.1 → ℕ := fun i =>
      if addCost then (decodeBnd B (q.2.alpha i) \ X').card else 0
    (stateTrunkData q hX'_sub hne hq).compress hX'_le
      (fun i => (q.2.seq i).1.map (· + delta i))
      (fun i _ h => (hq_node i).2.1 (List.map_eq_nil_iff.mp h))
      (fun i _ c hc => by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hbd := (hq_node i).2.2 c₀ hc₀
        have hcard_dec : (decodeBnd B (q.2.alpha i)).card = (q.2.alpha i).card :=
          card_decodeBnd (hq_node i).1
        have hsplit := Finset.card_inter_add_card_sdiff (decodeBnd B (q.2.alpha i)) X'
        change (decodeBnd B (q.2.alpha i) ∩ X').card + (c₀ + delta i) ≤ w + 1
        cases addCost <;> simp only [delta, Bool.false_eq_true, ↓reduceIte] <;> omega)
  else
    emptyBKState w W

lemma projectChar_isValid (w W : ℕ) (addCost : Bool) (q : BKState w W)
    (B X' : Finset ℕ) (hX'_sub : X' ⊆ B) (hq : q.IsValid B.card) :
    (projectChar w W addCost q B X' hX'_sub hq).IsValid X'.card := by
  by_cases hne : X'.Nonempty
  · simp only [projectChar, hne, ↓reduceDIte]
    exact (stateTrunkData q hX'_sub hne hq).compress_isValid _ _ _ _
  · simp only [projectChar, hne, ↓reduceDIte]
    have h0 : X'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [h0]
    exact emptyBKState_isValid w W

/-- **Characteristic dominance `BKCharLe` (`q₁ ≼ q₂`)** (`[BK96, §5]`): trunk isomorphism
preserving `parent` and `alpha` with `ExtLe` domination on every typical sequence. -/
def BKCharLe {w W : ℕ} (q₁ q₂ : BKState w W) : Prop :=
  ∃ e : Fin q₁.1.1 ≃ Fin q₂.1.1,
    (∀ i, q₂.2.parent (e i) = (q₁.2.parent i).map e) ∧
    (∀ i, q₂.2.alpha (e i) = q₁.2.alpha i) ∧
    (∀ i, ExtLe (q₁.2.seq i).1 (q₂.2.seq (e i)).1)

lemma bkCharLe_refl {w W : ℕ} (q : BKState w W) : BKCharLe q q :=
  ⟨Equiv.refl _, fun _ => by simp, fun _ => rfl, fun _ => extLe_refl _⟩

lemma bkCharLe_trans {w W : ℕ} {q₁ q₂ q₃ : BKState w W}
    (h12 : BKCharLe q₁ q₂) (h23 : BKCharLe q₂ q₃) : BKCharLe q₁ q₃ := by
  obtain ⟨e1, hp1, ha1, hs1⟩ := h12
  obtain ⟨e2, hp2, ha2, hs2⟩ := h23
  refine ⟨e1.trans e2, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change q₃.2.parent (e2 (e1 i)) = (q₁.2.parent i).map (e2 ∘ e1)
    rw [hp2, hp1, Option.map_map]
  · change q₃.2.alpha (e2 (e1 i)) = q₁.2.alpha i
    rw [ha2, ha1]
  · exact extLe_trans (hs1 i) (hs2 (e1 i))

/-- **Typical-sum join relation `BKJoin`** (`[BK96, §5]`): `q` is obtained by joining `q₁` and `q₂`
on identical trunk/α-structure (up to trunk isomorphism) with `q.seq i ∈ typicalSums` at every node. -/
def BKJoin (w W : ℕ) (q₁ q₂ q : BKState w W) : Prop :=
  ∃ (e₁ : Fin q₁.1.1 ≃ Fin q.1.1) (e₂ : Fin q₂.1.1 ≃ Fin q.1.1),
    (∀ i, q.2.parent (e₁ i) = (q₁.2.parent i).map e₁) ∧
    (∀ i, q.2.alpha (e₁ i) = q₁.2.alpha i) ∧
    (∀ i, q.2.parent (e₂ i) = (q₂.2.parent i).map e₂) ∧
    (∀ i, q.2.alpha (e₂ i) = q₂.2.alpha i) ∧
    (∀ i : Fin q.1.1,
      (q.2.seq i).1 ∈ typicalSums (q₁.2.seq (e₁.symm i)).1 (q₂.2.seq (e₂.symm i)).1
        (w + 1 - (q.2.alpha i).card))

lemma bkJoin_symm {w W : ℕ} {q₁ q₂ q : BKState w W} (h : BKJoin w W q₁ q₂ q) :
    BKJoin w W q₂ q₁ q := by
  obtain ⟨e₁, e₂, hp1, ha1, hp2, ha2, hsum⟩ := h
  refine ⟨e₂, e₁, hp2, ha2, hp1, ha1, fun i => ?_⟩
  rw [typicalSums_comm]
  exact hsum i

/-! ### Projection Commutation (`projectChar_extractChar_iso`) -/

section ProjectionCommutation

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Helper 0: if `h ∈ L.critNodes`, then `L.segPath h = [h]` (every critical node is a singleton
segment). -/
lemma LabeledTrunkData.segPath_eq_singleton_of_crit (L : LabeledTrunkData U)
    {h : U} (hh : h ∈ L.critNodes) :
    L.segPath h = [h] := by
  have hh_head : h ∈ L.segHeads := L.critNodes_subset_segHeads hh
  have hne := L.segPath_ne_nil hh_head
  cases hp : L.segPath h with
  | nil => exact absurd hp hne
  | cons a rest =>
    have ha : a = h := by
      have := L.segPath_head hh_head; simp [hp] at this; exact this
    rw [ha] at hp
    cases rest with
    | nil => rw [ha]
    | cons c cs =>
      exfalso
      have h1 : 1 < (L.segPath h).length := by rw [hp]; simp
      have hpar := L.segPath_parent hh_head h1
      simp only [hp, List.getElem_cons_succ, List.getElem_cons_zero] at hpar
      have hc_spec := L.segPath_mem_spec hh_head (by rw [hp]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hc_head : L.IsSegHead c := ⟨hc_spec.1, Or.inr (Or.inl ⟨h, hpar, hh⟩)⟩
      have hc_eq : c = h := (L.segHead_of_isSegHead hc_head).symm.trans hc_spec.2.1
      have hd := L.T.depth_eq_succ_of_parent hpar
      rw [hc_eq] at hd; omega

/-- Helper 0b: two `Pairwise (T.depth a < T.depth b)` lists with identical membership are equal. -/
private lemma list_eq_of_pairwise_depth_lt (T : RootedTree U) :
    ∀ l₁ l₂ : List U,
      l₁.Pairwise (fun a b => T.depth a < T.depth b) →
      l₂.Pairwise (fun a b => T.depth a < T.depth b) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hiff
    cases l₂ with
    | nil => rfl
    | cons y _ => exact absurd ((hiff y).mpr List.mem_cons_self) List.not_mem_nil
  | cons a as ih =>
    intro l₂ hp1 hp2 hiff
    cases l₂ with
    | nil => exact absurd ((hiff a).mp List.mem_cons_self) List.not_mem_nil
    | cons b bs =>
      have ⟨ha_lt, has⟩ := List.pairwise_cons.mp hp1
      have ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hp2
      have hab : a = b := by
        by_contra hne
        have ha_bs : a ∈ bs := by
          rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with rfl | h
          · exact absurd rfl hne
          · exact h
        have hb_as : b ∈ as := by
          rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | h
          · exact absurd rfl hne
          · exact h
        have := ha_lt b hb_as
        have := hb_lt a ha_bs
        omega
      subst hab
      congr 1
      apply ih bs has hbs
      intro x
      have ha_not_as : a ∉ as := fun h => lt_irrefl _ (ha_lt a h)
      have ha_not_bs : a ∉ bs := fun h => lt_irrefl _ (hb_lt a h)
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with rfl | hx'
        · exact absurd hx ha_not_as
        · exact hx'
      · intro hx
        rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hx'
        · exact absurd hx ha_not_bs
        · exact hx'

/-- Helper 0c: `L.segPath h` is strictly increasing in `L.T.depth`. -/
lemma LabeledTrunkData.segPath_pairwise_depth_lt (L : LabeledTrunkData U)
    {h : U} (hh : h ∈ L.segHeads) :
    (L.segPath h).Pairwise (fun a b => L.T.depth a < L.T.depth b) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b' ih =>
    have hp := L.segPath_parent hh hb
    have hd := L.T.depth_eq_succ_of_parent hp
    by_cases hEq : a = b'
    · subst hEq; omega
    · have := ih (by omega) (by omega); omega

/-- Clean context for comparing a sub-boundary trunk `LX` (on `X' ⊆ B`) with the compressed trunk
`Lq` built over `LB.segHeads`, when BOTH `LB` and `LX` live on the SAME `RootedTree U`. -/
structure SubTrunkCtx (U : Type*) [Fintype U] [DecidableEq U] where
  LB : LabeledTrunkData U
  LX : LabeledTrunkData U
  hT : LX.T = LB.T
  hX_sub : LX.X ⊆ LB.X
  hα_inter : ∀ u, LX.α u = LB.α u ∩ LX.X
  Lq : LabeledTrunkData (Fin LB.segHeads.card)
  hLq_X : Lq.X = LX.X
  hLq_par : ∀ i, Lq.T.parent i = (LB.headParent (LB.headEquiv.symm i)).map LB.headEquiv
  hLq_anc : ∀ i j, Lq.T.Ancestor i j ↔ LB.T.Ancestor (LB.headEquiv.symm i).1 (LB.headEquiv.symm j).1
  hLq_α : ∀ i, Lq.α i = LX.α (LB.headEquiv.symm i).1

namespace SubTrunkCtx

variable (C : SubTrunkCtx U)
include C

private lemma topOf_eq_LB (v : ℕ) (hv : v ∈ C.LX.X) :
    C.LX.topOf v hv = C.LB.topOf v (C.hX_sub hv) := by
  apply C.LX.topOf_eq_of_spec
  · rw [C.hα_inter]
    exact Finset.mem_inter.mpr ⟨C.LB.topOf_mem v (C.hX_sub hv), hv⟩
  · intro u hu
    rw [C.hT]
    rw [C.hα_inter] at hu
    exact C.LB.topOf_ancestor v (C.hX_sub hv) (Finset.mem_inter.mp hu).1

private lemma termSet_sub_LB : C.LX.termSet ⊆ C.LB.termSet := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := C.LX.mem_termSet_iff.mp hu
  rw [C.topOf_eq_LB v hv]
  exact C.LB.mem_termSet_iff.mpr ⟨v, C.hX_sub hv, rfl⟩

private lemma trunkNodes_sub_LB : C.LX.trunkNodes ⊆ C.LB.trunkNodes := by
  intro u hu
  obtain ⟨hru, s, hs, hus⟩ := C.LX.mem_trunkNodes_iff.mp hu
  have hanc_r : C.LB.T.Ancestor C.LB.trunkRoot C.LX.trunkRoot := by
    rw [← C.hT, C.LX.ancestor_trunkRoot_iff]
    intro s' hs'
    rw [C.hT]
    exact C.LB.trunkRoot_ancestor_term (C.termSet_sub_LB hs')
  exact C.LB.mem_trunkNodes_iff.mpr
    ⟨C.LB.T.ancestor_trans hanc_r (C.hT ▸ hru), s, C.termSet_sub_LB hs, C.hT ▸ hus⟩

private lemma trunkChildren_sub_LB (u : U) : C.LX.trunkChildren u ⊆ C.LB.trunkChildren u := fun c hc => by
  obtain ⟨hp, hcK⟩ := C.LX.mem_trunkChildren_iff.mp hc
  exact C.LB.mem_trunkChildren_iff.mpr ⟨C.hT ▸ hp, C.trunkNodes_sub_LB hcK⟩

private lemma critNodes_sub_LB : C.LX.critNodes ⊆ C.LB.critNodes := by
  intro u hu
  obtain ⟨huK, ht | hbr⟩ := Finset.mem_filter.mp hu
  · exact C.LB.termSet_subset_critNodes (C.termSet_sub_LB ht)
  · exact Finset.mem_filter.mpr ⟨C.trunkNodes_sub_LB huK, Or.inr (le_trans hbr (Finset.card_le_card (C.trunkChildren_sub_LB u)))⟩

private lemma segHeads_sub_LB : C.LX.segHeads ⊆ C.LB.segHeads := by
  intro u hu
  obtain ⟨huK, hc | ⟨p, hp, hpc⟩ | ⟨p, hp, hne⟩⟩ := C.LX.mem_segHeads_iff.mp hu
  · exact C.LB.critNodes_subset_segHeads (C.critNodes_sub_LB hc)
  · exact C.LB.mem_segHeads_iff.mpr ⟨C.trunkNodes_sub_LB huK, Or.inr (Or.inl ⟨p, C.hT ▸ hp, C.critNodes_sub_LB hpc⟩)⟩
  · have hneB : C.LB.α p ≠ C.LB.α u := fun heq => hne (by rw [C.hα_inter, C.hα_inter, heq])
    exact C.LB.mem_segHeads_iff.mpr ⟨C.trunkNodes_sub_LB huK, Or.inr (Or.inr ⟨p, C.hT ▸ hp, hneB⟩)⟩

private lemma topOf_Lq_eq (v : ℕ) (hv : v ∈ C.Lq.X) :
    (C.LB.headEquiv.symm (C.Lq.topOf v hv)).1 = C.LX.topOf v (C.hLq_X ▸ hv) := by
  have hvX : v ∈ C.LX.X := C.hLq_X ▸ hv
  have hmem : C.LX.topOf v hvX ∈ C.LB.segHeads :=
    C.LB.critNodes_subset_segHeads (C.LB.termSet_subset_critNodes (C.termSet_sub_LB (C.LX.mem_termSet_iff.mpr ⟨v, hvX, rfl⟩)))
  let i0 := C.LB.headEquiv ⟨C.LX.topOf v hvX, hmem⟩
  have htop : C.Lq.topOf v hv = i0 := by
    apply C.Lq.topOf_eq_of_spec
    · rw [C.hLq_α]; simpa [i0] using C.LX.topOf_mem v hvX
    · intro u hu
      rw [C.hLq_anc, ← C.hT]
      simpa [i0] using C.LX.topOf_ancestor v hvX (C.hLq_α u ▸ hu)
  rw [htop]; simp [i0]

private lemma trunkRoot_Lq_eq : (C.LB.headEquiv.symm C.Lq.trunkRoot).1 = C.LX.trunkRoot := by
  have hr_mem : C.LX.trunkRoot ∈ C.LB.segHeads := C.segHeads_sub_LB C.LX.trunkRoot_mem_segHeads
  have h1 : C.LB.T.Ancestor (C.LB.headEquiv.symm C.Lq.trunkRoot).1 C.LX.trunkRoot := by
    rw [← C.hT, C.LX.ancestor_trunkRoot_iff]
    intro s hs
    obtain ⟨v, hv, rfl⟩ := C.LX.mem_termSet_iff.mp hs
    have hvq : v ∈ C.Lq.X := C.hLq_X.symm ▸ hv
    rw [← C.topOf_Lq_eq v hvq, C.hT, ← C.hLq_anc]
    exact C.Lq.trunkRoot_ancestor_term (C.Lq.mem_termSet_iff.mpr ⟨v, hvq, rfl⟩)
  have h2 : C.Lq.T.Ancestor (C.LB.headEquiv ⟨C.LX.trunkRoot, hr_mem⟩) C.Lq.trunkRoot := by
    rw [C.Lq.ancestor_trunkRoot_iff]
    intro s hs
    obtain ⟨v, hv, rfl⟩ := C.Lq.mem_termSet_iff.mp hs
    rw [C.hLq_anc, C.topOf_Lq_eq v hv, ← C.hT]
    simpa using C.LX.trunkRoot_ancestor_term (C.LX.mem_termSet_iff.mpr ⟨v, C.hLq_X ▸ hv, rfl⟩)
  rw [C.hLq_anc] at h2
  simp only [Equiv.symm_apply_apply] at h2
  exact C.LB.T.ancestor_antisymm h1 h2

private lemma trunkNodes_Lq_iff (i : Fin C.LB.segHeads.card) :
    i ∈ C.Lq.trunkNodes ↔ (C.LB.headEquiv.symm i).1 ∈ C.LX.trunkNodes := by
  rw [C.Lq.mem_trunkNodes_iff, C.LX.mem_trunkNodes_iff]
  constructor
  · rintro ⟨hri, s, hs, his⟩
    obtain ⟨v, hv, rfl⟩ := C.Lq.mem_termSet_iff.mp hs
    rw [C.hLq_anc, C.trunkRoot_Lq_eq] at hri
    rw [C.hLq_anc, C.topOf_Lq_eq v hv] at his
    exact ⟨C.hT.symm ▸ hri, C.LX.topOf v (C.hLq_X ▸ hv),
      C.LX.mem_termSet_iff.mpr ⟨v, C.hLq_X ▸ hv, rfl⟩, C.hT.symm ▸ his⟩
  · rintro ⟨hri, s, hs, his⟩
    obtain ⟨v, hv, rfl⟩ := C.LX.mem_termSet_iff.mp hs
    have hvq : v ∈ C.Lq.X := C.hLq_X.symm ▸ hv
    refine ⟨(C.hLq_anc _ _).mpr (C.trunkRoot_Lq_eq.symm ▸ (C.hT ▸ hri)),
      C.Lq.topOf v hvq, C.Lq.mem_termSet_iff.mpr ⟨v, hvq, rfl⟩,
      (C.hLq_anc _ _).mpr ((C.topOf_Lq_eq v hvq).symm ▸ (C.hT ▸ his))⟩

private lemma segPath_all_in_LX {h : {u : U // u ∈ C.LB.segHeads}} (hhX : h.1 ∈ C.LX.trunkNodes) :
    ∀ w ∈ C.LB.segPath h.1, w ∈ C.LX.trunkNodes := by
  intro w hwP
  by_cases hcr : h.1 ∈ C.LB.critNodes
  · rw [C.LB.segPath_eq_singleton_of_crit hcr, List.mem_singleton] at hwP
    exact hwP ▸ hhX
  · obtain ⟨hrh, s, hs, hhs⟩ := C.LX.mem_trunkNodes_iff.mp hhX
    have hw_spec := C.LB.segPath_mem_spec h.2 hwP
    have hhw : C.LB.T.Ancestor h.1 w := hw_spec.2.1 ▸ (C.LB.segHead_spec hw_spec.1).2.1
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hwP
    have hall : ∀ k (hk : k < (C.LB.segPath h.1).length), C.LB.T.Ancestor ((C.LB.segPath h.1)[k]'hk) s := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (C.LB.segPath h.1)[0]'hk = h.1 := by rw [← List.head_eq_getElem_zero]; exact C.LB.segPath_head h.2
        rw [h0]; exact C.hT ▸ hhs
      | succ k' ih =>
        intro hk
        have hk' : k' < (C.LB.segPath h.1).length := by omega
        have hanc_k' := ih hk'
        set uk := (C.LB.segPath h.1)[k']'hk'
        set uk1 := (C.LB.segPath h.1)[k' + 1]'hk
        have hpar : C.LB.T.parent uk1 = some uk := C.LB.segPath_parent h.2 hk
        have huk_spec := C.LB.segPath_mem_spec h.2 (List.getElem_mem hk')
        have huk1_spec := C.LB.segPath_mem_spec h.2 (List.getElem_mem hk)
        have huk1_not_head : ¬ C.LB.IsSegHead uk1 := by
          intro hsh
          have heq := (C.LB.segHead_of_isSegHead hsh).symm.trans huk1_spec.2.1
          have hd1 : C.LB.T.depth h.1 ≤ C.LB.T.depth uk :=
            C.LB.T.depth_le_of_ancestor (huk_spec.2.1 ▸ (C.LB.segHead_spec huk_spec.1).2.1)
          have hd2 := C.LB.T.depth_eq_succ_of_parent hpar
          rw [heq] at hd2; omega
        have huk_not_crit : uk ∉ C.LB.critNodes := fun huc =>
          huk1_not_head ⟨huk1_spec.1, Or.inr (Or.inl ⟨uk, hpar, huc⟩)⟩
        have hs_in_LB : s ∈ C.LB.trunkNodes := C.trunkNodes_sub_LB (C.LX.termSet_subset_trunkNodes hs)
        have huk_ne_s : uk ≠ s := fun heq =>
          huk_not_crit (heq ▸ C.LB.termSet_subset_critNodes (C.termSet_sub_LB hs))
        obtain ⟨c, hc, hcs⟩ := C.LB.exists_child_ancestor_of_strict_ancestor huk_spec.1 hs_in_LB hanc_k' huk_ne_s
        have hdeg1 := C.LB.trunkChildren_card_eq_one_of_not_crit huk_spec.1 huk_not_crit
        obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hdeg1
        have hc_eq : c = u₀ := by rw [hu₀, Finset.mem_singleton] at hc; exact hc
        have huk1_eq : uk1 = u₀ := by
          have : uk1 ∈ C.LB.trunkChildren uk := C.LB.mem_trunkChildren_iff.mpr ⟨hpar, huk1_spec.1⟩
          rw [hu₀, Finset.mem_singleton] at this; exact this
        rw [huk1_eq, ← hc_eq]; exact hcs
    have hws : C.LB.T.Ancestor w s := hget ▸ hall idx hidx
    exact C.LX.mem_trunkNodes_iff.mpr ⟨C.LX.T.ancestor_trans hrh (C.hT.symm ▸ hhw), s, hs, C.hT.symm ▸ hws⟩

private lemma parent_Lq_iff {j i : Fin C.LB.segHeads.card} :
    C.Lq.T.parent j = some i ↔
      C.LB.T.parent (C.LB.headEquiv.symm j).1 =
        some ((C.LB.segPath (C.LB.headEquiv.symm i).1).getLast (C.LB.segPath_ne_nil (C.LB.headEquiv.symm i).2)) := by
  set hj := C.LB.headEquiv.symm j
  set hi := C.LB.headEquiv.symm i
  set bot := (C.LB.segPath hi.1).getLast (C.LB.segPath_ne_nil hi.2)
  have hbot_spec := C.LB.segPath_mem_spec hi.2 (List.getLast_mem (C.LB.segPath_ne_nil hi.2))
  constructor
  · intro hpar
    rw [C.hLq_par] at hpar
    have hj_ne_r : hj.1 ≠ C.LB.trunkRoot := by
      intro hr
      have : hj = ⟨C.LB.trunkRoot, C.LB.trunkRoot_mem_segHeads⟩ := Subtype.ext hr
      change (C.LB.headParent hj).map C.LB.headEquiv = some i at hpar
      rw [this, C.LB.headParent_root] at hpar; cases hpar
    cases hp : C.LB.T.parent hj.1 with
    | none => exact absurd hp (C.LB.parent_ne_none_of_mem_trunkNodes (C.LB.mem_segHeads_iff.mp hj.2).1 hj_ne_r)
    | some p =>
      rw [C.LB.headParent_eq_some hj_ne_r hp] at hpar
      simp only [Option.map_some, Option.some.injEq] at hpar
      have hsh : C.LB.segHead p = hi.1 := by
        have := congrArg (fun z => (C.LB.headEquiv.symm z).1) hpar
        simpa [hi] using this
      have hlast := C.LB.parent_eq_segPath_getLast hj.2 hj_ne_r hp
      congr 1
      calc p = (C.LB.segPath (C.LB.segHead p)).getLast _ := hlast
        _ = bot := by simp [bot, hsh]
  · intro hp
    have hj_ne_r : hj.1 ≠ C.LB.trunkRoot := by
      intro hr
      have hanc := (C.LB.mem_trunkNodes_iff.mp hbot_spec.1).1
      have hd1 : C.LB.T.depth C.LB.trunkRoot ≤ C.LB.T.depth bot := C.LB.T.depth_le_of_ancestor hanc
      have hd2 : C.LB.T.depth hj.1 = C.LB.T.depth bot + 1 := C.LB.T.depth_eq_succ_of_parent hp
      rw [hr] at hd2; omega
    rw [C.hLq_par, C.LB.headParent_eq_some hj_ne_r hp, Option.map_some]
    congr 1
    have : (⟨C.LB.segHead bot, (C.LB.segHead_spec hbot_spec.1).1⟩ : {u : U // u ∈ C.LB.segHeads}) = hi :=
      Subtype.ext hbot_spec.2.1
    rw [this]; exact C.LB.headEquiv.apply_symm_apply i

private lemma trunkChildren_card_Lq (i : Fin C.LB.segHeads.card) :
    (C.Lq.trunkChildren i).card =
      (C.LX.trunkChildren ((C.LB.segPath (C.LB.headEquiv.symm i).1).getLast
        (C.LB.segPath_ne_nil (C.LB.headEquiv.symm i).2))).card := by
  let hi := C.LB.headEquiv.symm i
  let bot := (C.LB.segPath hi.1).getLast (C.LB.segPath_ne_nil hi.2)
  have himg : (C.Lq.trunkChildren i).image (fun j => (C.LB.headEquiv.symm j).1) = C.LX.trunkChildren bot := by
    ext c
    simp only [Finset.mem_image, C.Lq.mem_trunkChildren_iff, C.LX.mem_trunkChildren_iff,
      C.parent_Lq_iff, C.trunkNodes_Lq_iff]
    constructor
    · rintro ⟨j, ⟨hp, hjK⟩, rfl⟩
      exact ⟨C.hT.symm ▸ hp, hjK⟩
    · rintro ⟨hp, hcK⟩
      have hc_head : c ∈ C.LB.segHeads :=
        C.LB.mem_segHeads_iff.mpr (C.LB.segPath_getLast_children_isSegHead hi.2 c
          (C.LB.mem_trunkChildren_iff.mpr ⟨C.hT ▸ hp, C.trunkNodes_sub_LB hcK⟩))
      let j := C.LB.headEquiv ⟨c, hc_head⟩
      exact ⟨j, ⟨by simpa [j] using (C.hT ▸ hp), by simpa [j] using hcK⟩, by simp [j]⟩
  rw [← himg, Finset.card_image_of_injective]
  intro a b hab
  exact C.LB.headEquiv.symm.injective (Subtype.ext hab)

private lemma critNodes_Lq_iff (i : Fin C.LB.segHeads.card) :
    i ∈ C.Lq.critNodes ↔ (C.LB.headEquiv.symm i).1 ∈ C.LX.critNodes := by
  simp only [LabeledTrunkData.critNodes, Finset.mem_filter, C.trunkNodes_Lq_iff]
  set hi := C.LB.headEquiv.symm i
  set bot := (C.LB.segPath hi.1).getLast (C.LB.segPath_ne_nil hi.2)
  constructor
  · rintro ⟨hiX, ht | hbr⟩
    · refine ⟨hiX, Or.inl ?_⟩
      obtain ⟨v, hv, rfl⟩ := C.Lq.mem_termSet_iff.mp ht
      rw [C.topOf_Lq_eq v hv]; exact C.LX.mem_termSet_iff.mpr ⟨v, C.hLq_X ▸ hv, rfl⟩
    · refine ⟨hiX, Or.inr ?_⟩
      rw [C.trunkChildren_card_Lq] at hbr
      have hbot_crB : bot ∈ C.LB.critNodes :=
        Finset.mem_filter.mpr ⟨(C.LB.segPath_mem_spec hi.2 (List.getLast_mem _)).1,
          Or.inr (le_trans hbr (Finset.card_le_card (C.trunkChildren_sub_LB bot)))⟩
      have hbot_eq : bot = hi.1 :=
        (C.LB.segHead_of_isSegHead (C.LB.mem_segHeads_iff.mp (C.LB.critNodes_subset_segHeads hbot_crB))).symm.trans
          (C.LB.segPath_mem_spec hi.2 (List.getLast_mem _)).2.1
      change 2 ≤ (C.LX.trunkChildren bot).card at hbr
      rwa [hbot_eq] at hbr
  · rintro ⟨hiX, ht | hbr⟩
    · refine ⟨hiX, Or.inl ?_⟩
      obtain ⟨v, hv, heq⟩ := C.LX.mem_termSet_iff.mp ht
      have hvq : v ∈ C.Lq.X := C.hLq_X.symm ▸ hv
      have hi_eq : i = C.Lq.topOf v hvq := C.LB.headEquiv.symm.injective (Subtype.ext (heq.symm.trans (C.topOf_Lq_eq v hvq).symm))
      rw [hi_eq]; exact C.Lq.mem_termSet_iff.mpr ⟨v, hvq, rfl⟩
    · refine ⟨hiX, Or.inr ?_⟩
      have hcrB : hi.1 ∈ C.LB.critNodes :=
        Finset.mem_filter.mpr ⟨C.trunkNodes_sub_LB hiX, Or.inr (le_trans hbr (Finset.card_le_card (C.trunkChildren_sub_LB hi.1)))⟩
      have hbot_eq : bot = hi.1 := by
        simp [bot, C.LB.segPath_eq_singleton_of_crit hcrB]
      rw [C.trunkChildren_card_Lq]
      change 2 ≤ (C.LX.trunkChildren bot).card
      rw [hbot_eq]
      exact hbr

private lemma segHeads_Lq_iff (i : Fin C.LB.segHeads.card) :
    i ∈ C.Lq.segHeads ↔ (C.LB.headEquiv.symm i).1 ∈ C.LX.segHeads := by
  rw [C.Lq.mem_segHeads_iff, C.LX.mem_segHeads_iff]
  simp only [LabeledTrunkData.IsSegHead, C.trunkNodes_Lq_iff, C.critNodes_Lq_iff]
  set hi := C.LB.headEquiv.symm i
  constructor
  · rintro ⟨hiX, hcr | ⟨p, hp, hpc⟩ | ⟨p, hp, hne⟩⟩
    · exact ⟨hiX, Or.inl hcr⟩
    · have hp_crB : (C.LB.headEquiv.symm p).1 ∈ C.LB.critNodes := C.critNodes_sub_LB hpc
      have hpD := C.parent_Lq_iff.mp hp
      simp only [C.LB.segPath_eq_singleton_of_crit hp_crB, List.getLast_singleton] at hpD
      exact ⟨hiX, Or.inr (Or.inl ⟨(C.LB.headEquiv.symm p).1, C.hT.symm ▸ hpD, hpc⟩)⟩
    · have hpD := C.parent_Lq_iff.mp hp
      let botp := (C.LB.segPath (C.LB.headEquiv.symm p).1).getLast (C.LB.segPath_ne_nil (C.LB.headEquiv.symm p).2)
      have hα_bot : C.LX.α botp = C.LX.α (C.LB.headEquiv.symm p).1 := by
        rw [C.hα_inter, C.hα_inter, (C.LB.segPath_mem_spec (C.LB.headEquiv.symm p).2 (List.getLast_mem _)).2.2]
      exact ⟨hiX, Or.inr (Or.inr ⟨botp, C.hT.symm ▸ hpD, by rw [hα_bot, ← C.hLq_α p, ← C.hLq_α i]; exact hne⟩)⟩
  · rintro ⟨hiX, hcr | ⟨pu, hpD, hpc⟩ | ⟨pu, hpD, hne⟩⟩
    · exact ⟨hiX, Or.inl hcr⟩
    · have hpu_crB : pu ∈ C.LB.critNodes := C.critNodes_sub_LB hpc
      have hpu_headB : pu ∈ C.LB.segHeads := C.LB.critNodes_subset_segHeads hpu_crB
      let p := C.LB.headEquiv ⟨pu, hpu_headB⟩
      have hp_val : (C.LB.headEquiv.symm p).1 = pu := by simp [p]
      have hpq : C.Lq.T.parent i = some p := C.parent_Lq_iff.mpr (by
        have hsing : C.LB.segPath (C.LB.headEquiv.symm p).1 = [pu] := by
          rw [hp_val]; exact C.LB.segPath_eq_singleton_of_crit hpu_crB
        simp only [hsing, List.getLast_singleton]
        exact C.hT ▸ hpD)
      exact ⟨hiX, Or.inr (Or.inl ⟨p, hpq, hp_val.symm ▸ hpc⟩)⟩
    · by_cases hi_rX : hi.1 = C.LX.trunkRoot
      · exact ⟨hiX, Or.inl (hi_rX.symm ▸ C.LX.trunkRoot_mem_critNodes)⟩
      · have hpuKB : pu ∈ C.LB.trunkNodes := C.trunkNodes_sub_LB (C.LX.parent_mem_trunkNodes hiX hi_rX hpD)
        have hsp := C.LB.segHead_spec hpuKB
        let p := C.LB.headEquiv ⟨C.LB.segHead pu, hsp.1⟩
        have hi_ne_rB : hi.1 ≠ C.LB.trunkRoot := by
          intro hr
          have hd1 := C.LB.T.depth_le_of_ancestor (C.LB.mem_trunkNodes_iff.mp hpuKB).1
          have hd2 := C.LB.T.depth_eq_succ_of_parent (C.hT ▸ hpD)
          rw [hr] at hd2; omega
        have hpu_last := C.LB.parent_eq_segPath_getLast hi.2 hi_ne_rB (C.hT ▸ hpD)
        have hpq : C.Lq.T.parent i = some p := C.parent_Lq_iff.mpr (by
          simp only [p, Equiv.symm_apply_apply]
          rw [← hpu_last]; exact C.hT ▸ hpD)
        have hα_pu : C.LX.α pu = C.LX.α (C.LB.headEquiv.symm p).1 := by
          rw [C.hα_inter, C.hα_inter]; simpa [p] using congrArg (· ∩ C.LX.X) hsp.2.2.1
        exact ⟨hiX, Or.inr (Or.inr ⟨p, hpq, by rw [C.hLq_α p, C.hLq_α i, ← hα_pu]; exact hne⟩)⟩

/-- Bijection between `Lq.segHeads` and `LX.segHeads`. -/
private noncomputable def eHeads :
    {i : Fin C.LB.segHeads.card // i ∈ C.Lq.segHeads} ≃ {u : U // u ∈ C.LX.segHeads} where
  toFun i := ⟨(C.LB.headEquiv.symm i.1).1, (C.segHeads_Lq_iff i.1).mp i.2⟩
  invFun u := ⟨C.LB.headEquiv ⟨u.1, C.segHeads_sub_LB u.2⟩,
    (C.segHeads_Lq_iff _).mpr (by simpa using u.2)⟩
  left_inv i := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

/-- Helper 2a: `segHead` in `Lq` agrees with `segHead` in `LX` on segment endpoints. -/
private lemma segHead_Lq_eq_LX {pq : Fin C.LB.segHeads.card} {pu : U}
    (hpqK : pq ∈ C.Lq.trunkNodes) (hpuK : pu ∈ C.LX.trunkNodes)
    (hp_bot : pu = (C.LB.segPath (C.LB.headEquiv.symm pq).1).getLast (C.LB.segPath_ne_nil (C.LB.headEquiv.symm pq).2)) :
    (C.LB.headEquiv.symm (C.Lq.segHead pq)).1 = C.LX.segHead pu := by
  have hsp_pq := C.Lq.segHead_spec hpqK
  have hsp_pu := C.LX.segHead_spec hpuK
  have hpu_shB : C.LB.segHead pu = (C.LB.headEquiv.symm pq).1 :=
    hp_bot ▸ (C.LB.segPath_mem_spec (C.LB.headEquiv.symm pq).2 (List.getLast_mem _)).2.1
  have hanc_sh_pu : C.LB.T.Ancestor (C.LB.headEquiv.symm (C.Lq.segHead pq)).1 pu :=
    C.LB.T.ancestor_trans ((C.hLq_anc _ _).mp hsp_pq.2.1)
      (hpu_shB ▸ (C.LB.segHead_spec (C.trunkNodes_sub_LB hpuK)).2.1)
  have hpu_anc_LB : C.LB.T.Ancestor (C.LX.segHead pu) pu := C.hT ▸ hsp_pu.2.1
  rcases C.LB.T.ancestor_total hpu_anc_LB hanc_sh_pu with h1 | h2
  · by_contra hne
    exact hsp_pu.2.2.2 _ (C.hT.symm ▸ h1) (C.hT.symm ▸ hanc_sh_pu) hne
      (C.LX.mem_segHeads_iff.mp ((C.segHeads_Lq_iff _).mp hsp_pq.1))
  · by_contra hne
    let sq := C.LB.headEquiv ⟨C.LX.segHead pu, C.segHeads_sub_LB hsp_pu.1⟩
    have hsq_val : (C.LB.headEquiv.symm sq).1 = C.LX.segHead pu := by simp [sq]
    have hsq_head : sq ∈ C.Lq.segHeads := (C.segHeads_Lq_iff sq).mpr (hsq_val.symm ▸ hsp_pu.1)
    have hanc1 : C.Lq.T.Ancestor (C.Lq.segHead pq) sq := (C.hLq_anc _ _).mpr (hsq_val.symm ▸ h2)
    have hanc2 : C.Lq.T.Ancestor sq pq := by
      rw [C.hLq_anc, hsq_val]
      have hshB_anc : C.LB.T.Ancestor (C.LB.headEquiv.symm pq).1 pu :=
        hpu_shB ▸ (C.LB.segHead_spec (C.trunkNodes_sub_LB hpuK)).2.1
      rcases C.LB.T.ancestor_total hpu_anc_LB hshB_anc with ha | hb
      · exact ha
      · by_cases heq' : C.LX.segHead pu = (C.LB.headEquiv.symm pq).1
        · rw [heq']; exact C.LB.T.ancestor_refl _
        · exact absurd (C.LB.mem_segHeads_iff.mp (C.segHeads_sub_LB hsp_pu.1))
            ((C.LB.segHead_spec (C.trunkNodes_sub_LB hpuK)).2.2.2 _ (hpu_shB.symm ▸ hb)
              hpu_anc_LB (hpu_shB.symm ▸ heq'))
    have hne_q : sq ≠ C.Lq.segHead pq := fun h => hne (by
      have := congrArg (fun z => (C.LB.headEquiv.symm z).1) h
      exact this.symm.trans hsq_val)
    exact hsp_pq.2.2.2 sq hanc1 hanc2 hne_q (C.Lq.mem_segHeads_iff.mp hsq_head)

private lemma eHeads_val (hi : {i : Fin C.LB.segHeads.card // i ∈ C.Lq.segHeads}) :
    (C.eHeads hi).1 = (C.LB.headEquiv.symm hi.1).1 := by
  unfold eHeads
  rw [Equiv.coe_fn_mk]

/-- Helper 2: `eHeads` preserves `headParent`! -/
private lemma headParent_eHeads (hi : {i : Fin C.LB.segHeads.card // i ∈ C.Lq.segHeads}) :
    C.LX.headParent (C.eHeads hi) = (C.Lq.headParent hi).map C.eHeads := by
  by_cases hr : hi.1 = C.Lq.trunkRoot
  · have h1 : hi = ⟨C.Lq.trunkRoot, C.Lq.trunkRoot_mem_segHeads⟩ := Subtype.ext hr
    have h2 : C.eHeads hi = ⟨C.LX.trunkRoot, C.LX.trunkRoot_mem_segHeads⟩ :=
      Subtype.ext (by rw [C.eHeads_val, hr, C.trunkRoot_Lq_eq])
    rw [h2, h1, C.Lq.headParent_root, C.LX.headParent_root, Option.map_none]
  · have hr' : (C.eHeads hi).1 ≠ C.LX.trunkRoot := fun h =>
      hr (C.LB.headEquiv.symm.injective (Subtype.ext ((C.eHeads_val hi).symm.trans h |>.trans C.trunkRoot_Lq_eq.symm)))
    cases hpq : C.Lq.T.parent hi.1 with
    | none => exact absurd hpq (C.Lq.parent_ne_none_of_mem_trunkNodes (C.Lq.mem_segHeads_iff.mp hi.2).1 hr)
    | some pq =>
      cases hpu : C.LX.T.parent (C.eHeads hi).1 with
      | none => exact absurd hpu (C.LX.parent_ne_none_of_mem_trunkNodes (C.LX.mem_segHeads_iff.mp (C.eHeads hi).2).1 hr')
      | some pu =>
        have hpqK := C.Lq.parent_mem_trunkNodes (C.Lq.mem_segHeads_iff.mp hi.2).1 hr hpq
        have hpuK := C.LX.parent_mem_trunkNodes (C.LX.mem_segHeads_iff.mp (C.eHeads hi).2).1 hr' hpu
        have hp_bot : pu = (C.LB.segPath (C.LB.headEquiv.symm pq).1).getLast (C.LB.segPath_ne_nil (C.LB.headEquiv.symm pq).2) :=
          Option.some.inj ((C.hT ▸ hpu).symm.trans (by rw [C.eHeads_val]; exact C.parent_Lq_iff.mp hpq))
        have hsh_eq := C.segHead_Lq_eq_LX hpqK hpuK hp_bot
        rw [C.LX.headParent_eq_some hr' hpu, C.Lq.headParent_eq_some hr hpq, Option.map_some]
        refine congrArg some (Subtype.ext ?_)
        exact ((C.eHeads_val _).trans hsh_eq).symm

/-- Helper 3: every segment of `LX` is the exact `flatMap` of the corresponding `LB`-segments
along `Lq.segPath`! -/
private lemma segPath_flatMap_eq (hi : {i : Fin C.LB.segHeads.card // i ∈ C.Lq.segHeads}) :
    C.LX.segPath (C.eHeads hi).1 =
      (C.Lq.segPath hi.1).flatMap (fun j => C.LB.segPath (C.LB.headEquiv.symm j).1) := by
  let hu := C.eHeads hi
  have hhu_val : hu.1 = (C.LB.headEquiv.symm hi.1).1 := C.eHeads_val hi
  apply list_eq_of_pairwise_depth_lt C.LB.T
  · have h := C.LX.segPath_pairwise_depth_lt hu.2
    rwa [C.hT] at h
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => C.LB.segPath_pairwise_depth_lt (C.LB.headEquiv.symm j).2, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro k₁ k₂ h1 h2 hlt a ha b hb
    have hnext : k₁ + 1 < (C.Lq.segPath hi.1).length := by omega
    set j₁ := (C.Lq.segPath hi.1)[k₁]'h1
    set j_next := (C.Lq.segPath hi.1)[k₁ + 1]'hnext
    set j₂ := (C.Lq.segPath hi.1)[k₂]'h2
    have hp_bot := C.parent_Lq_iff.mp (C.Lq.segPath_parent hi.2 hnext)
    have hanc_n2 : C.LB.T.Ancestor (C.LB.headEquiv.symm j_next).1 (C.LB.headEquiv.symm j₂).1 := by
      rw [← C.hLq_anc]
      have hstep : ∀ m₁ m₂ (hm₁ : m₁ < (C.Lq.segPath hi.1).length) (hm₂ : m₂ < (C.Lq.segPath hi.1).length),
          m₁ ≤ m₂ → C.Lq.T.Ancestor ((C.Lq.segPath hi.1)[m₁]'hm₁) ((C.Lq.segPath hi.1)[m₂]'hm₂) := by
        intro m₁ m₂ hm₁ hm₂ hmle
        induction m₂ with
        | zero =>
          have h0 : m₁ = 0 := by omega
          subst h0; exact C.Lq.T.ancestor_refl _
        | succ m₂' ihm =>
          by_cases hEq : m₁ = m₂' + 1
          · subst hEq; exact C.Lq.T.ancestor_refl _
          · exact C.Lq.T.ancestor_trans (ihm (by omega) (by omega))
              (C.Lq.T.ancestor_of_parent (C.Lq.segPath_parent hi.2 hm₂))
      exact hstep (k₁ + 1) k₂ hnext h2 (by omega)
    have ha_le : C.LB.T.depth a ≤
        C.LB.T.depth ((C.LB.segPath (C.LB.headEquiv.symm j₁).1).getLast (C.LB.segPath_ne_nil (C.LB.headEquiv.symm j₁).2)) := by
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
      rw [List.getLast_eq_getElem]
      have hp_inc := C.LB.segPath_pairwise_depth_lt (C.LB.headEquiv.symm j₁).2
      have hlen_pos : 0 < (C.LB.segPath (C.LB.headEquiv.symm j₁).1).length := by omega
      by_cases hEq : ia = (C.LB.segPath (C.LB.headEquiv.symm j₁).1).length - 1
      · subst hEq; exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hp_inc) ia _ hia _ (by omega))
    have hbot_lt : C.LB.T.depth (C.LB.headEquiv.symm j_next).1 =
        C.LB.T.depth ((C.LB.segPath (C.LB.headEquiv.symm j₁).1).getLast (C.LB.segPath_ne_nil (C.LB.headEquiv.symm j₁).2)) + 1 :=
      C.LB.T.depth_eq_succ_of_parent hp_bot
    have hn_le := C.LB.T.depth_le_of_ancestor hanc_n2
    have hb_ge : C.LB.T.depth (C.LB.headEquiv.symm j₂).1 ≤ C.LB.T.depth b :=
      C.LB.T.depth_le_of_ancestor
        ((C.LB.segPath_mem_spec (C.LB.headEquiv.symm j₂).2 hb).2.1 ▸
          (C.LB.segHead_spec (C.LB.segPath_mem_spec (C.LB.headEquiv.symm j₂).2 hb).1).2.1)
    omega
  · intro w
    rw [List.mem_flatMap]
    constructor
    · intro hw
      have hw_spec := C.LX.segPath_mem_spec hu.2 hw
      have hwKB := C.trunkNodes_sub_LB hw_spec.1
      have hshB := C.LB.segHead_spec hwKB
      let j := C.LB.headEquiv ⟨C.LB.segHead w, hshB.1⟩
      have hhu_anc_w : C.LB.T.Ancestor hu.1 w := C.hT ▸ (hw_spec.2.1 ▸ (C.LX.segHead_spec hw_spec.1).2.1)
      have hhu_anc_j : C.LB.T.Ancestor hu.1 (C.LB.segHead w) := by
        rcases C.LB.T.ancestor_total hhu_anc_w hshB.2.1 with h1 | h2
        · exact h1
        · by_cases heq' : hu.1 = C.LB.segHead w
          · rw [heq']; exact C.LB.T.ancestor_refl _
          · exact absurd (C.LB.mem_segHeads_iff.mp (C.segHeads_sub_LB hu.2))
              (hshB.2.2.2 hu.1 h2 hhu_anc_w heq')
      have hjX : (C.LB.headEquiv.symm j).1 ∈ C.LX.trunkNodes := by
        simp only [j, Equiv.symm_apply_apply]
        obtain ⟨_, s, hs, hws⟩ := C.LX.mem_trunkNodes_iff.mp hw_spec.1
        exact C.LX.mem_trunkNodes_iff.mpr
          ⟨C.LX.T.ancestor_trans (C.LX.mem_trunkNodes_iff.mp (C.LX.mem_segHeads_iff.mp hu.2).1).1 (C.hT.symm ▸ hhu_anc_j),
           s, hs, C.LX.T.ancestor_trans (C.hT.symm ▸ hshB.2.1) hws⟩
      have hjK : j ∈ C.Lq.trunkNodes := (C.trunkNodes_Lq_iff j).mpr hjX
      have hsh_j : C.Lq.segHead j = hi.1 := by
        have hsp_j := C.Lq.segHead_spec hjK
        have hhi_anc_j : C.Lq.T.Ancestor hi.1 j := (C.hLq_anc _ _).mpr (by
          rw [← hhu_val]; simp only [j, Equiv.symm_apply_apply]; exact hhu_anc_j)
        rcases C.Lq.T.ancestor_total hsp_j.2.1 hhi_anc_j with h1 | h2
        · by_contra hne
          exact hsp_j.2.2.2 hi.1 h1 hhi_anc_j (Ne.symm hne) (C.Lq.mem_segHeads_iff.mp hi.2)
        · by_contra hne
          have hanc_sh_w : C.LX.T.Ancestor (C.LB.headEquiv.symm (C.Lq.segHead j)).1 w :=
            C.hT.symm ▸ C.LB.T.ancestor_trans ((C.hLq_anc _ _).mp hsp_j.2.1) (by simpa [j] using hshB.2.1)
          have hanc_hu_sh : C.LX.T.Ancestor hu.1 (C.LB.headEquiv.symm (C.Lq.segHead j)).1 := by
            rw [hhu_val]; exact C.hT.symm ▸ ((C.hLq_anc _ _).mp h2)
          have hne_u : (C.LB.headEquiv.symm (C.Lq.segHead j)).1 ≠ hu.1 := fun heq =>
            hne (C.LB.headEquiv.symm.injective (Subtype.ext (heq.trans hhu_val)))
          exact (C.LX.segHead_spec hw_spec.1).2.2.2 _ (hw_spec.2.1 ▸ hanc_hu_sh) hanc_sh_w
            (hw_spec.2.1 ▸ hne_u) (C.LX.mem_segHeads_iff.mp ((C.segHeads_Lq_iff _).mp hsp_j.1))
      exact ⟨j, hsh_j ▸ C.Lq.mem_segPath_segHead hjK, by simpa [j] using C.LB.mem_segPath_segHead hwKB⟩
    · rintro ⟨j, hjP, hwP⟩
      have hj_spec := C.Lq.segPath_mem_spec hi.2 hjP
      have hjX := (C.trunkNodes_Lq_iff j).mp hj_spec.1
      have hwX := C.segPath_all_in_LX hjX w hwP
      have hw_spec := C.LB.segPath_mem_spec (C.LB.headEquiv.symm j).2 hwP
      have hanc_hi_j : C.LB.T.Ancestor hu.1 (C.LB.headEquiv.symm j).1 := by
        rw [hhu_val]; exact (C.hLq_anc _ _).mp (hj_spec.2.1 ▸ (C.Lq.segHead_spec hj_spec.1).2.1)
      have hanc_j_w : C.LB.T.Ancestor (C.LB.headEquiv.symm j).1 w :=
        hw_spec.2.1 ▸ (C.LB.segHead_spec hw_spec.1).2.1
      have hanc_hu_w : C.LX.T.Ancestor hu.1 w := C.hT.symm ▸ C.LB.T.ancestor_trans hanc_hi_j hanc_j_w
      have hsh_w : C.LX.segHead w = hu.1 := by
        have hsp_w := C.LX.segHead_spec hwX
        rcases C.LX.T.ancestor_total hsp_w.2.1 hanc_hu_w with h1 | h2
        · by_contra hne
          exact hsp_w.2.2.2 hu.1 h1 hanc_hu_w (Ne.symm hne) (C.LX.mem_segHeads_iff.mp hu.2)
        · by_contra hne
          let s := C.LB.headEquiv ⟨C.LX.segHead w, C.segHeads_sub_LB hsp_w.1⟩
          have hs_val : (C.LB.headEquiv.symm s).1 = C.LX.segHead w := by simp [s]
          have hs_head : s ∈ C.Lq.segHeads := (C.segHeads_Lq_iff s).mpr (hs_val.symm ▸ hsp_w.1)
          have hanc1 : C.Lq.T.Ancestor hi.1 s := (C.hLq_anc _ _).mpr (by
            rw [← hhu_val, hs_val]; exact C.hT ▸ h2)
          have hanc2 : C.Lq.T.Ancestor s j := by
            rw [C.hLq_anc, hs_val]
            rcases C.LB.T.ancestor_total (C.hT ▸ hsp_w.2.1) hanc_j_w with ha | hb
            · exact ha
            · by_cases heq' : C.LX.segHead w = (C.LB.headEquiv.symm j).1
              · rw [heq']; exact C.LB.T.ancestor_refl _
              · exact absurd (C.LB.mem_segHeads_iff.mp (C.segHeads_sub_LB hsp_w.1))
                  ((C.LB.segHead_spec hw_spec.1).2.2.2 _ (hw_spec.2.1.symm ▸ hb) (C.hT ▸ hsp_w.2.1)
                    (hw_spec.2.1.symm ▸ heq'))
          have hne_s : s ≠ hi.1 := fun h => hne (by
            have := congrArg (fun z => (C.LB.headEquiv.symm z).1) h
            exact (hs_val.symm.trans this).trans hhu_val.symm)
          exact (C.Lq.segHead_spec hj_spec.1).2.2.2 s (hj_spec.2.1 ▸ hanc1) hanc2 (hj_spec.2.1 ▸ hne_s)
            (C.Lq.mem_segHeads_iff.mp hs_head)
      exact hsh_w ▸ C.LX.mem_segPath_segHead hwX

end SubTrunkCtx

/-- Abstract isomorphism helper for two `LabeledTrunkData.compress` outputs: keeping `L₁, L₂`
abstract prevents the kernel from unfolding `tdTrunkData`/`stateTrunkData`. -/
private lemma bkCharLe_both_of_compress_iso {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁]
    [Fintype U₂] [DecidableEq U₂] {w W : ℕ}
    (L₁ : LabeledTrunkData U₁) (L₂ : LabeledTrunkData U₂)
    (h1 : L₁.X.card ≤ W + 1) (h2 : L₂.X.card ≤ W + 1)
    (c₁ : U₁ → List ℕ) (hc₁_ne : ∀ u ∈ L₁.trunkNodes, c₁ u ≠ [])
    (hc₁_bd : ∀ u ∈ L₁.trunkNodes, ∀ x ∈ c₁ u, (L₁.α u).card + x ≤ w + 1)
    (c₂ : U₂ → List ℕ) (hc₂_ne : ∀ u ∈ L₂.trunkNodes, c₂ u ≠ [])
    (hc₂_bd : ∀ u ∈ L₂.trunkNodes, ∀ x ∈ c₂ u, (L₂.α u).card + x ≤ w + 1)
    (e : Fin L₁.segHeads.card ≃ Fin L₂.segHeads.card)
    (hpar : ∀ i : Fin L₁.segHeads.card,
      (L₂.headParent (L₂.headEquiv.symm (e i))).map L₂.headEquiv =
        ((L₁.headParent (L₁.headEquiv.symm i)).map L₁.headEquiv).map e)
    (hα : ∀ i : Fin L₁.segHeads.card,
      encodeBnd (W := W) L₂.X (L₂.α (L₂.headEquiv.symm (e i)).1) =
        encodeBnd (W := W) L₁.X (L₁.α (L₁.headEquiv.symm i).1))
    (hseq : ∀ i : Fin L₁.segHeads.card,
      typicalSeq ((L₂.segPath (L₂.headEquiv.symm (e i)).1).flatMap c₂) =
        typicalSeq ((L₁.segPath (L₁.headEquiv.symm i).1).flatMap c₁)) :
    BKCharLe (L₁.compress h1 c₁ hc₁_ne hc₁_bd) (L₂.compress h2 c₂ hc₂_ne hc₂_bd) ∧
      BKCharLe (L₂.compress h2 c₂ hc₂_ne hc₂_bd) (L₁.compress h1 c₁ hc₁_ne hc₁_bd) := by
  dsimp only [LabeledTrunkData.compress, BKCharLe]
  refine ⟨⟨e, hpar, hα, fun i => by rw [hseq i]; exact extLe_refl _⟩,
    ⟨e.symm, fun i => ?_, fun i => ?_, fun i => ?_⟩⟩
  · have h := hpar (e.symm i)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    cases (L₁.headParent (L₁.headEquiv.symm (e.symm i))).map L₁.headEquiv with
    | none => rfl
    | some x => simp
  · have h := hα (e.symm i)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  · have h := hseq (e.symm i)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    exact extLe_refl _

/-- **Projection Commutation Theorem** (`[BK96, §5]`):
Given a rooted TD `D` of `(G, VG)` of width `≤ w`, boundary `B ⊆ VG` (`|B| ≤ W + 1`), a subset
`X' ⊆ B`, and a second TD `D'` on the SAME tree `D.tree` with bags `D'.bag u` such that:
- `D'.bag u ∩ X' = D.bag u ∩ X'`, and
- `(D'.bag u \ X').card = (D.bag u \ B).card + (if addCost then ((D.bag u ∩ B) \ X').card else 0)`
for every `u`,
then `projectChar w W addCost (extractChar D B) B X'` and `extractChar D' X'` dominate each other
in BOTH directions under `BKCharLe` (trunk-isomorphic with identical typical sequences). -/
theorem projectChar_extractChar_iso (w W : ℕ) (addCost : Bool)
    {G G' : SimpleGraph ℕ} {VG VG' : Finset ℕ}
    (D : RootedTD U) (hD : D.IsRootedTD G VG) (hw : D.WidthAtMost w)
    (D' : RootedTD U) (hD' : D'.IsRootedTD G' VG') (hw' : D'.WidthAtMost w)
    (htree : D'.tree = D.tree)
    {B X' : Finset ℕ} (hB_sub : B ⊆ VG) (hB_le : B.card ≤ W + 1)
    (hX'_sub : X' ⊆ B) (hX'_sub' : X' ⊆ VG')
    (hbag_inter : ∀ u, D'.bag u ∩ X' = D.bag u ∩ X')
    (hbag_cost : ∀ u, (D'.bag u \ X').card =
      (D.bag u \ B).card + if addCost then ((D.bag u ∩ B) \ X').card else 0) :
    let qB := extractChar w W D hD hw B hB_sub hB_le
    let qProj := projectChar w W addCost qB B X' hX'_sub (extractChar_isValid w W D hD hw B hB_sub hB_le)
    let qX' := extractChar w W D' hD' hw' X' hX'_sub' (le_trans (Finset.card_le_card hX'_sub) hB_le)
    BKCharLe qProj qX' ∧ BKCharLe qX' qProj := by
  intro qB qProj qX'
  by_cases hX'_ne : X'.Nonempty
  · have hB_ne : B.Nonempty := hX'_ne.mono hX'_sub
    have hX'_le : X'.card ≤ W + 1 := le_trans (Finset.card_le_card hX'_sub) hB_le
    let LB := tdTrunkData D hD B hB_sub hB_ne
    let LX := tdTrunkData D' hD' X' hX'_sub' hX'_ne
    have hcost_B : ∀ u ∈ LB.trunkNodes, ∀ c ∈ [(D.bag u \ B).card], (LB.α u).card + c ≤ w + 1 := by
      intro u _ c hc; simp only [List.mem_singleton] at hc; subst hc
      have := Finset.card_inter_add_card_sdiff (D.bag u) B; have := hw u
      change (D.bag u ∩ B).card + (D.bag u \ B).card ≤ w + 1; omega
    have hcost_X : ∀ u ∈ LX.trunkNodes, ∀ c ∈ [(D'.bag u \ X').card], (LX.α u).card + c ≤ w + 1 := by
      intro u _ c hc; simp only [List.mem_singleton] at hc; subst hc
      have := Finset.card_inter_add_card_sdiff (D'.bag u) X'; have := hw' u
      change (D'.bag u ∩ X').card + (D'.bag u \ X').card ≤ w + 1; omega
    let qB_c := LB.compress hB_le (fun u => [(D.bag u \ B).card]) (fun _ _ => List.cons_ne_nil _ _) hcost_B
    have hqB_eq : qB = qB_c := by simp [qB, extractChar, hB_ne, LB, qB_c]
    let qX'_c := LX.compress hX'_le (fun u => [(D'.bag u \ X').card]) (fun _ _ => List.cons_ne_nil _ _) hcost_X
    have hqX'_eq : qX' = qX'_c := by simp [qX', extractChar, hX'_ne, LX, qX'_c]
    have hqB_c_val : qB_c.IsValid B.card := LB.compress_isValid hB_le _ _ hcost_B
    let Lq := stateTrunkData qB_c hX'_sub hX'_ne hqB_c_val
    have hB_ne_card : B.card ≠ 0 := Finset.card_ne_zero.mpr hB_ne
    have hq2 := hqB_c_val.2
    simp only [hB_ne_card, ↓reduceDIte] at hq2
    let C : SubTrunkCtx U := {
      LB := LB
      LX := LX
      hT := htree
      hX_sub := hX'_sub
      hα_inter := fun u => by
        change D'.bag u ∩ X' = (D.bag u ∩ B) ∩ X'
        rw [hbag_inter, Finset.inter_assoc, Finset.inter_eq_right.mpr hX'_sub]
      Lq := Lq
      hLq_X := rfl
      hLq_par := fun _ => rfl
      hLq_anc := fun i j =>
        LB.compress_ancestor_iff hB_le _ _ hcost_B (hm := hq2.choose) (hpar := hq2.choose_spec.choose) i j
      hLq_α := fun i => by
        change decodeBnd B (encodeBnd B (D.bag (LB.headEquiv.symm i).1 ∩ B)) ∩ X' =
          D'.bag (LB.headEquiv.symm i).1 ∩ X'
        rw [decodeBnd_encodeBnd hB_le Finset.inter_subset_right, hbag_inter,
          Finset.inter_assoc, Finset.inter_eq_right.mpr hX'_sub] }
    let qProj_c := projectChar w W addCost qB_c B X' hX'_sub hqB_c_val
    have hqProj_eq : qProj = qProj_c := by
      have hfun : ∀ (q₁ q₂ : BKState w W) (he : q₁ = q₂) (h1 : q₁.IsValid B.card) (h2 : q₂.IsValid B.card),
          projectChar w W addCost q₁ B X' hX'_sub h1 = projectChar w W addCost q₂ B X' hX'_sub h2 := by
        rintro q₁ _ rfl _ _; rfl
      exact hfun qB qB_c hqB_eq _ hqB_c_val
    have hX'_le_q : Lq.X.card ≤ W + 1 := hX'_le
    let cProj : Fin LB.segHeads.card → List ℕ :=
      fun i => (qB_c.2.seq i).1.map (· + if addCost then (decodeBnd B (qB_c.2.alpha i) \ X').card else 0)
    have hqProj_c_def : ∃ hc_ne hc_bd, qProj_c = Lq.compress hX'_le_q cProj hc_ne hc_bd := by
      refine ⟨?_, ?_, ?_⟩
      · intro i _ h
        exact (hq2.choose_spec.choose_spec.1 i).2.1 (List.map_eq_nil_iff.mp h)
      · intro i _ c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have hbd := (hq2.choose_spec.choose_spec.1 i).2.2 c₀ hc₀
        have hcard_dec := card_decodeBnd (X := B) (hq2.choose_spec.choose_spec.1 i).1
        have hsplit := Finset.card_inter_add_card_sdiff (decodeBnd B (qB_c.2.alpha i)) X'
        change (decodeBnd B (qB_c.2.alpha i) ∩ X').card +
          (c₀ + if addCost then (decodeBnd B (qB_c.2.alpha i) \ X').card else 0) ≤ w + 1
        cases addCost <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · unfold qProj_c projectChar
        simp only [hX'_ne, ↓reduceDIte]
        rfl
    obtain ⟨hc_ne, hc_bd, hqProj_c_eq⟩ := hqProj_c_def
    rw [hqProj_eq, hqProj_c_eq, hqX'_eq]
    let e : Fin Lq.segHeads.card ≃ Fin LX.segHeads.card :=
      Lq.headEquiv.symm.trans (C.eHeads.trans LX.headEquiv)
    have he_inv : ∀ i : Fin Lq.segHeads.card, LX.headEquiv.symm (e i) = C.eHeads (Lq.headEquiv.symm i) := fun i => by
      change LX.headEquiv.symm (LX.headEquiv (C.eHeads (Lq.headEquiv.symm i))) = _
      exact LX.headEquiv.symm_apply_apply _
    have hfm_assoc : ∀ (l : List (Fin qB_c.1.1)) (f : Fin qB_c.1.1 → List U) (g : U → List ℕ),
        (l.flatMap f).flatMap g = l.flatMap (fun j => (f j).flatMap g) := by
      intro l f g
      induction l with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    refine bkCharLe_both_of_compress_iso Lq LX hX'_le_q hX'_le cProj hc_ne hc_bd
      (fun u => [(D'.bag u \ X').card]) (fun _ _ => List.cons_ne_nil _ _) hcost_X e ?_ ?_ ?_
    · intro i
      rw [he_inv i]
      have hhp : LX.headParent (C.eHeads (Lq.headEquiv.symm i)) =
          (Lq.headParent (Lq.headEquiv.symm i)).map C.eHeads := C.headParent_eHeads _
      rw [hhp]
      cases Lq.headParent (Lq.headEquiv.symm i) with
      | none => rfl
      | some x =>
        dsimp only [Option.map]
        congr 1
        change LX.headEquiv (C.eHeads x) = LX.headEquiv (C.eHeads (Lq.headEquiv.symm (Lq.headEquiv x)))
        rw [Lq.headEquiv.symm_apply_apply]
    · intro i
      have h1 : (LX.headEquiv.symm (e i)).1 = (LB.headEquiv.symm (Lq.headEquiv.symm i).1).1 := by
        rw [he_inv i]
        exact C.eHeads_val (Lq.headEquiv.symm i)
      have h2 : Lq.α (Lq.headEquiv.symm i).1 = LX.α (LB.headEquiv.symm (Lq.headEquiv.symm i).1).1 :=
        C.hLq_α _
      change encodeBnd X' (LX.α (LX.headEquiv.symm (e i)).1) = encodeBnd X' (Lq.α (Lq.headEquiv.symm i).1)
      rw [h1, h2]
    · intro i
      let hi := Lq.headEquiv.symm i
      have hflat : LX.segPath (LX.headEquiv.symm (e i)).1 =
          (Lq.segPath hi.1).flatMap (fun j : Fin qB_c.1.1 => LB.segPath (LB.headEquiv.symm j).1) := by
        rw [he_inv i]; exact C.segPath_flatMap_eq hi
      rw [hflat, hfm_assoc]
      have hstep : ∀ j,
          let d := if addCost then (decodeBnd B (qB_c.2.alpha j) \ X').card else 0
          (LB.segPath (LB.headEquiv.symm j).1).flatMap (fun u => [(D'.bag u \ X').card]) =
            ((LB.segPath (LB.headEquiv.symm j).1).flatMap (fun u => [(D.bag u \ B).card])).map (· + d) := by
        intro j d
        have hdec : decodeBnd B (qB_c.2.alpha j) = D.bag (LB.headEquiv.symm j).1 ∩ B :=
          decodeBnd_encodeBnd hB_le Finset.inter_subset_right
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro u hu
        have hα_u := (LB.segPath_mem_spec (LB.headEquiv.symm j).2 hu).2.2
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rw [hbag_cost u, show (D.bag u ∩ B) = LB.α u from rfl, hα_u]
        simp [d, hdec, LB, tdTrunkData]
      apply typicalSeq_eq_of_extLe_both
      · apply extLe_flatMap; intro j _
        rw [hstep j]
        exact extLe_map_add _ (typicalReduces_extLe_both (typicalSeq_spec _).1).1
      · apply extLe_flatMap; intro j _
        rw [hstep j]
        exact extLe_map_add _ (typicalReduces_extLe_both (typicalSeq_spec _).1).2
  · have h1 : qProj = emptyBKState w W := by simp [qProj, projectChar, hX'_ne]
    have h2 : qX' = emptyBKState w W := by simp [qX', extractChar, hX'_ne]
    rw [h1, h2]
    exact ⟨bkCharLe_refl _, bkCharLe_refl _⟩

end ProjectionCommutation

end BKOperations

end MinorDecomp.Dyn
