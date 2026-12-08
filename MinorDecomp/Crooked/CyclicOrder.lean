module

public import MinorDecomp.Statement.Society
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Cyclic orders, cyclic sublists, segments and crossings

This file develops the cyclic-order lemmas needed for the crooked-bijection characterization
(`MinorDecomp/Crooked/Bijection.lean`) and Lemma 11.5 (`MinorDecomp/Crooked/Crop.lean`), working
directly with `CyclicBetween`, `ConsecutiveIn` and `IsSegment` from
`MinorDecomp/Statement/Society.lean`.

Main notions:
* `CyclicSublist xs Ω`: the list `xs` appears in cyclic order inside `Ω`, i.e., `xs` is a sublist
  of some cyclic rotation `Ω.rotate r`.
* `Crosses Ω x₁ y₁ x₂ y₂`: the two pairs `(x₁, y₁)` and `(x₂, y₂)` alternate in the cyclic order
  of `Ω`.

Main results:
* `CyclicBetween` is preserved by strictly monotone maps, cyclic shifts modulo `n`, and reversed by
  reflection `i ↦ n - 1 - i`.
* `CyclicSublist` preserves `CyclicBetween`, `ConsecutiveIn` and `Crosses`, and converts between
  consecutive ordered boundaries (`CyclicSublist (as ++ bs) Ω`) and disjoint segments
  (`IsSegment Ω A`, `IsSegment Ω B`).
-/

namespace MinorDecomp

/-! ## Arithmetic helpers -/

private theorem mod_add_sub_of_le {n a i : ℕ} (ha : a < n) (hia : i ≤ a) :
    (a + n - i) % n = a - i := by
  have h1 : a + n - i = (a - i) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_sub_of_lt {n a i : ℕ} (hi : i < n) (hai : a < i) :
    (a + n - i) % n = a + n - i :=
  Nat.mod_eq_of_lt (by omega)

private theorem add_mod_cancel {n x d : ℕ} (hn : 0 < n) :
    (x + d + (n - d % n)) % n = x % n := by
  have hdm : d % n < n := Nat.mod_lt d hn
  have hdiv : n * (d / n) + d % n = d := Nat.div_add_mod d n
  have h1 : x + d + (n - d % n) = x + (d / n + 1) * n := by
    have : (d / n + 1) * n = n * (d / n) + n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  rw [h1, Nat.add_mul_mod_self_right]

/-! ## Arithmetic properties of `CyclicBetween` -/

section CyclicBetween

/-- For `i, j, k < n` with `i ≠ j`, `CyclicBetween i j k` says that the cyclic distance from `i` to
`k` is strictly between `0` and the cyclic distance from `i` to `j`. -/
public theorem cyclicBetween_iff_mod {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) :
    CyclicBetween i j k ↔ 0 < (k + n - i) % n ∧ (k + n - i) % n < (j + n - i) % n := by
  unfold CyclicBetween
  split_ifs with h
  · rw [mod_add_sub_of_le hj (le_of_lt h)]
    by_cases hki : i ≤ k
    · rw [mod_add_sub_of_le hk hki]; omega
    · rw [mod_add_sub_of_lt hi (by omega)]; omega
  · rw [mod_add_sub_of_lt (a := j) hi (by omega)]
    by_cases hki : i ≤ k
    · rw [mod_add_sub_of_le (a := k) hk hki]; omega
    · rw [mod_add_sub_of_lt (a := k) hi (by omega)]; omega

public theorem cyclicBetween_irrefl_left {i j : ℕ} : ¬ CyclicBetween i j i := by
  unfold CyclicBetween
  split_ifs <;> omega

public theorem cyclicBetween_irrefl_right {i j : ℕ} : ¬ CyclicBetween i j j := by
  unfold CyclicBetween
  split_ifs <;> omega

public theorem cyclicBetween_self_iff {i k : ℕ} : CyclicBetween i i k ↔ k ≠ i := by
  unfold CyclicBetween
  simp only [lt_self_iff_false, ↓reduceIte]
  omega

/-- For distinct `i, j, k`, `k` lies strictly between `i` and `j` iff it does not lie strictly
between `j` and `i`. -/
public theorem cyclicBetween_not_symm {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    CyclicBetween i j k ↔ ¬ CyclicBetween j i k := by
  unfold CyclicBetween
  split_ifs <;> omega

/-- Strictly monotone maps on `{0, …, m - 1}` preserve `CyclicBetween`. -/
public theorem cyclicBetween_strictMonoOn {m : ℕ} {f : ℕ → ℕ}
    (hf : ∀ a b, a < m → b < m → a < b → f a < f b)
    {i j k : ℕ} (hi : i < m) (hj : j < m) (hk : k < m) :
    CyclicBetween (f i) (f j) (f k) ↔ CyclicBetween i j k := by
  have hlt : ∀ a b, a < m → b < m → (f a < f b ↔ a < b) := by
    intro a b ha hb
    constructor
    · intro hab
      rcases lt_trichotomy a b with h | rfl | h
      · exact h
      · exact (lt_irrefl _ hab).elim
      · exact (lt_asymm hab (hf b a hb ha h)).elim
    · exact hf a b ha hb
  unfold CyclicBetween
  by_cases h : i < j
  · have h' : f i < f j := (hlt i j hi hj).mpr h
    simp only [h, h', ↓reduceIte, hlt i k hi hk, hlt k j hk hj]
  · have h' : ¬ f i < f j := fun hfij => h ((hlt i j hi hj).mp hfij)
    simp only [h, h', ↓reduceIte, hlt i k hi hk, hlt k j hk hj]

/-- Cyclic shifts modulo `n` preserve `CyclicBetween` on `{0, …, n - 1}`. -/
public theorem cyclicBetween_add_mod {n i j k d : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    CyclicBetween ((i + d) % n) ((j + d) % n) ((k + d) % n) ↔ CyclicBetween i j k := by
  have hn : 0 < n := by omega
  have hinj : ∀ a b, a < n → b < n → (a + d) % n = (b + d) % n → a = b := by
    intro a b ha hb heq
    have h2 : (a + d + (n - d % n)) % n = (b + d + (n - d % n)) % n := by
      rw [Nat.add_mod, heq, ← Nat.add_mod]
    rw [add_mod_cancel hn, add_mod_cancel hn, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    exact h2
  by_cases hij : i = j
  · subst hij
    rw [cyclicBetween_self_iff, cyclicBetween_self_iff]
    exact ⟨fun h heq => h (congrArg (fun t => (t + d) % n) heq),
      fun h heq => h (hinj k i hk hi heq)⟩
  · have hi' : (i + d) % n < n := Nat.mod_lt _ hn
    have hj' : (j + d) % n < n := Nat.mod_lt _ hn
    have hk' : (k + d) % n < n := Nat.mod_lt _ hn
    have hij' : (i + d) % n ≠ (j + d) % n := fun heq => hij (hinj i j hi hj heq)
    rw [cyclicBetween_iff_mod hi' hj' hk' hij', cyclicBetween_iff_mod hi hj hk hij]
    have hmod : ∀ a, a < n → ((a + d) % n + n - (i + d) % n) % n = (a + n - i) % n := by
      intro a ha
      have ha' : (a + d) % n < n := Nat.mod_lt _ hn
      have hsub : ((a + d) % n + n - (i + d) % n) + (i + d) % n = (a + d) % n + n := by omega
      have h1 : (((a + d) % n + n - (i + d) % n) + (i + d)) % n = (a + d) % n := by
        calc (((a + d) % n + n - (i + d) % n) + (i + d)) % n
            = (((a + d) % n + n - (i + d) % n) + (i + d) % n) % n := by
                rw [Nat.add_mod_mod]
          _ = ((a + d) % n + n) % n := by rw [hsub]
          _ = (a + d) % n := by rw [Nat.add_mod_right, Nat.mod_mod]
      have h2 : ((a + n - i) + (i + d)) % n = (a + d) % n := by
        have : (a + n - i) + (i + d) = (a + d) + n := by omega
        rw [this, Nat.add_mod_right]
      have h3 : (((a + d) % n + n - (i + d) % n) + (i + d) + (n - (i + d) % n)) % n =
          ((a + n - i) + (i + d) + (n - (i + d) % n)) % n := by
        rw [Nat.add_mod, h1, ← h2, ← Nat.add_mod]
      rw [add_mod_cancel hn, add_mod_cancel hn] at h3
      exact h3
    rw [hmod k hk, hmod j hj]

/-- Reflection `i ↦ n - 1 - i` reverses the direction of `CyclicBetween`. -/
public theorem cyclicBetween_rev {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) :
    CyclicBetween (n - 1 - i) (n - 1 - j) (n - 1 - k) ↔ CyclicBetween j i k := by
  have _ := hij
  unfold CyclicBetween
  split_ifs <;> omega

end CyclicBetween

/-! ## Reversing `Ω` preserves `ConsecutiveIn` and `IsSegment` -/

section Reverse

private theorem idxOf_reverse {Ω : List ℕ} (hΩ : Ω.Nodup) {x : ℕ} (hx : x ∈ Ω) :
    Ω.reverse.idxOf x = Ω.length - 1 - Ω.idxOf x := by
  have hi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
  have hrev : Ω.reverse.Nodup := List.nodup_reverse.mpr hΩ
  have hidx : Ω.length - 1 - Ω.idxOf x < Ω.reverse.length := by
    rw [List.length_reverse]; omega
  have hget : Ω.reverse[Ω.length - 1 - Ω.idxOf x]'hidx = x := by
    rw [List.getElem_reverse]
    have hsub : Ω.length - 1 - (Ω.length - 1 - Ω.idxOf x) = Ω.idxOf x := by omega
    simp only [hsub, List.getElem_idxOf]
  have h := List.Nodup.idxOf_getElem hrev (Ω.length - 1 - Ω.idxOf x) hidx
  rwa [hget] at h

public theorem consecutiveIn_reverse_iff {Ω ends : List ℕ} (hΩ : Ω.Nodup)
    (hends : ∀ z ∈ ends, z ∈ Ω) {x y : ℕ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    ConsecutiveIn Ω.reverse ends x y ↔ ConsecutiveIn Ω ends x y := by
  have hxi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
  have hyi : Ω.idxOf y < Ω.length := List.idxOf_lt_length_iff.mpr hy
  have hne : Ω.idxOf x ≠ Ω.idxOf y := by
    intro h
    have := List.getElem_idxOf hxi
    have := List.getElem_idxOf hyi
    simp_all
  unfold ConsecutiveIn
  rw [idxOf_reverse hΩ hx, idxOf_reverse hΩ hy]
  have h1 : (∀ z ∈ ends, ¬ CyclicBetween (Ω.length - 1 - Ω.idxOf x)
      (Ω.length - 1 - Ω.idxOf y) (Ω.reverse.idxOf z)) ↔
      (∀ z ∈ ends, ¬ CyclicBetween (Ω.idxOf y) (Ω.idxOf x) (Ω.idxOf z)) := by
    constructor <;> intro h z hz
    · have hzΩ := hends z hz
      have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
      have := h z hz
      rwa [idxOf_reverse hΩ hzΩ, cyclicBetween_rev hxi hyi hzi hne] at this
    · have hzΩ := hends z hz
      have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
      rw [idxOf_reverse hΩ hzΩ, cyclicBetween_rev hxi hyi hzi hne]
      exact h z hz
  have h2 : (∀ z ∈ ends, ¬ CyclicBetween (Ω.length - 1 - Ω.idxOf y)
      (Ω.length - 1 - Ω.idxOf x) (Ω.reverse.idxOf z)) ↔
      (∀ z ∈ ends, ¬ CyclicBetween (Ω.idxOf x) (Ω.idxOf y) (Ω.idxOf z)) := by
    constructor <;> intro h z hz
    · have hzΩ := hends z hz
      have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
      have := h z hz
      rwa [idxOf_reverse hΩ hzΩ, cyclicBetween_rev hyi hxi hzi hne.symm] at this
    · have hzΩ := hends z hz
      have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
      rw [idxOf_reverse hΩ hzΩ, cyclicBetween_rev hyi hxi hzi hne.symm]
      exact h z hz
  rw [h1, h2, or_comm]

public theorem isSegment_reverse_iff {Ω : List ℕ} {A : Set ℕ} :
    IsSegment Ω.reverse A ↔ IsSegment Ω A := by
  suffices h : ∀ (L : List ℕ), IsSegment L A → IsSegment L.reverse A by
    exact ⟨fun h1 => by simpa using h Ω.reverse h1, h Ω⟩
  intro L ⟨i, len, hlen, hA⟩
  rcases Nat.eq_zero_or_pos len with rfl | hlenpos
  · refine ⟨0, 0, Nat.zero_le _, ?_⟩
    rw [hA]; ext v; simp
  · have hLpos : 0 < L.length := by omega
    let s := (L.length - 1 - (i + len - 1) % L.length) % L.length
    have hsum_aux : ∀ a b : ℕ, a + b = len - 1 →
        (s + a) % L.length = L.length - 1 - (i + b) % L.length := by
      intro a b hab
      have ha : (i + len - 1) % L.length < L.length := Nat.mod_lt _ hLpos
      have hstep : (L.length - 1 - (i + len - 1) % L.length + a + (i + b)) % L.length =
          L.length - 1 := by
        have h1 : (i + len - 1) % L.length + (L.length - 1 - (i + len - 1) % L.length) =
            L.length - 1 := by omega
        have h2 : a + (i + b) = i + len - 1 := by omega
        have h3 : (L.length - 1 - (i + len - 1) % L.length + a + (i + b)) % L.length =
            ((L.length - 1 - (i + len - 1) % L.length) + (i + len - 1) % L.length) % L.length := by
          rw [Nat.add_assoc, h2, Nat.add_mod_mod]
        rw [h3, Nat.add_comm, h1, Nat.mod_eq_of_lt (by omega)]
      have hlhs : ((s + a) % L.length + (i + b) % L.length) % L.length = L.length - 1 := by
        calc ((s + a) % L.length + (i + b) % L.length) % L.length
            = (s + a + (i + b)) % L.length := by
                rw [Nat.mod_add_mod, Nat.add_mod_mod]
          _ = (L.length - 1 - (i + len - 1) % L.length + a + (i + b)) % L.length := by
                simp only [s]
                rw [Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc]
          _ = L.length - 1 := hstep
      have hlt1 : (s + a) % L.length < L.length := Nat.mod_lt _ hLpos
      have hlt2 : (i + b) % L.length < L.length := Nat.mod_lt _ hLpos
      by_cases hsumlt : (s + a) % L.length + (i + b) % L.length < L.length
      · rw [Nat.mod_eq_of_lt hsumlt] at hlhs; omega
      · have hsub : ((s + a) % L.length + (i + b) % L.length) % L.length =
            (s + a) % L.length + (i + b) % L.length - L.length := by
          have hsplit : (s + a) % L.length + (i + b) % L.length =
              ((s + a) % L.length + (i + b) % L.length - L.length) + L.length := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hlhs; omega
    refine ⟨s, len, by simpa using hlen, ?_⟩
    rw [hA]
    ext v
    simp only [Set.mem_ofPred_eq, List.length_reverse]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨len - 1 - j, by omega, ?_⟩
      have hidx1 : (i + j) % L.length < L.length := Nat.mod_lt _ hLpos
      have hidx2 : (s + (len - 1 - j)) % L.length < L.reverse.length := by
        rw [List.length_reverse]; exact Nat.mod_lt _ hLpos
      rw [List.getD_eq_getElem _ _ hidx1, List.getD_eq_getElem _ _ hidx2, List.getElem_reverse]
      congr 1
      rw [hsum_aux (len - 1 - j) j (by omega)]
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨len - 1 - j, by omega, ?_⟩
      have hidx1 : (i + (len - 1 - j)) % L.length < L.length := Nat.mod_lt _ hLpos
      have hidx2 : (s + j) % L.length < L.reverse.length := by
        rw [List.length_reverse]; exact Nat.mod_lt _ hLpos
      rw [List.getD_eq_getElem _ _ hidx1, List.getD_eq_getElem _ _ hidx2, List.getElem_reverse]
      congr 1
      rw [hsum_aux j (len - 1 - j) (by omega)]
      omega

end Reverse

/-! ## Cyclic sublists -/

/-- `xs` appears in cyclic order inside `Ω`: `xs` is a sublist of some cyclic rotation of `Ω`. -/
@[expose] public def CyclicSublist (xs Ω : List ℕ) : Prop :=
  ∃ r, xs.Sublist (Ω.rotate r)

namespace CyclicSublist

public theorem of_sublist {xs Ω : List ℕ} (h : xs.Sublist Ω) : CyclicSublist xs Ω :=
  ⟨0, by simpa using h⟩

public theorem nodup {xs Ω : List ℕ} (h : CyclicSublist xs Ω) (hΩ : Ω.Nodup) : xs.Nodup := by
  rcases h with ⟨r, hr⟩
  exact hr.nodup (List.nodup_rotate.mpr hΩ)

public theorem subset {xs Ω : List ℕ} (h : CyclicSublist xs Ω) : ∀ x ∈ xs, x ∈ Ω := by
  rcases h with ⟨r, hr⟩
  intro x hx
  exact List.mem_rotate.mp (hr.subset hx)

/-- Splitting a list according to an appended sublist `(as ++ bs).Sublist l`. -/
private theorem append_sublist_split {as bs l : List ℕ} (h : (as ++ bs).Sublist l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ as.Sublist l₁ ∧ bs.Sublist l₂ := by
  induction as generalizing l with
  | nil => exact ⟨[], l, rfl, List.Sublist.slnil, h⟩
  | cons a as ih =>
    have hmem : a ∈ l := h.subset (by simp)
    clear hmem
    induction l with
    | nil => cases h
    | cons x xs ihl =>
      cases h with
      | cons _ h' =>
        rcases ihl h' with ⟨l₁, l₂, rfl, h1, h2⟩
        exact ⟨x :: l₁, l₂, rfl, List.Sublist.cons x h1, h2⟩
      | cons_cons _ h' =>
        rcases ih h' with ⟨l₁, l₂, rfl, h1, h2⟩
        exact ⟨a :: l₁, l₂, rfl, List.Sublist.cons_cons a h1, h2⟩

/-- Rotating a list preserves `CyclicSublist`. -/
public theorem rotate {xs Ω : List ℕ} (h : CyclicSublist xs Ω) (k : ℕ) :
    CyclicSublist (xs.rotate k) Ω := by
  rcases h with ⟨r, hr⟩
  rw [List.rotate_eq_drop_append_take_mod]
  set m := k % xs.length
  have hxs : xs.take m ++ xs.drop m = xs := List.take_append_drop m xs
  rw [← hxs] at hr
  rcases append_sublist_split hr with ⟨l₁, l₂, hsplit, h₁, h₂⟩
  refine ⟨r + l₁.length, ?_⟩
  rw [← List.rotate_rotate]
  have hrot2 : (Ω.rotate r).rotate l₁.length = l₂ ++ l₁ := by
    rw [hsplit]
    have hlen : l₁.length ≤ (l₁ ++ l₂).length := by simp
    rw [List.rotate_eq_drop_append_take hlen]
    simp
  rw [hrot2]
  exact h₂.append h₁

/-- `CyclicSublist` is preserved under rotating the ambient list `Ω`. -/
public theorem of_rotate {xs Ω : List ℕ} {r : ℕ} (h : CyclicSublist xs (Ω.rotate r)) :
    CyclicSublist xs Ω := by
  rcases h with ⟨r', hr'⟩
  exact ⟨r + r', by rwa [← List.rotate_rotate]⟩

public theorem to_rotate {xs Ω : List ℕ} (h : CyclicSublist xs Ω) (r : ℕ) :
    CyclicSublist xs (Ω.rotate r) := by
  rcases h with ⟨r', hr'⟩
  rcases Nat.eq_zero_or_pos Ω.length with h0 | hpos
  · have hΩ : Ω = [] := List.eq_nil_of_length_eq_zero h0
    subst hΩ
    exact ⟨0, by simpa using hr'⟩
  · refine ⟨(Ω.length - r % Ω.length) + r', ?_⟩
    rw [List.rotate_rotate]
    have hmod : (r + ((Ω.length - r % Ω.length) + r')) % Ω.length = r' % Ω.length := by
      have hdiv := Nat.div_add_mod r Ω.length
      have hrm : r % Ω.length < Ω.length := Nat.mod_lt r hpos
      have : r + ((Ω.length - r % Ω.length) + r') = r' + (r / Ω.length + 1) * Ω.length := by
        have hmul : (r / Ω.length + 1) * Ω.length = Ω.length * (r / Ω.length) + Ω.length := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [this, Nat.add_mul_mod_self_right]
    rw [List.rotate_eq_drop_append_take_mod, hmod, ← List.rotate_eq_drop_append_take_mod]
    exact hr'

/-- A sublist of a `CyclicSublist` is a `CyclicSublist`. -/
public theorem of_sublist_left {ys xs Ω : List ℕ} (hsub : ys.Sublist xs) (h : CyclicSublist xs Ω) :
    CyclicSublist ys Ω := by
  rcases h with ⟨r, hr⟩
  exact ⟨r, hsub.trans hr⟩

/-- `CyclicSublist` is transitive. -/
public theorem trans {zs xs Ω : List ℕ} (h1 : CyclicSublist zs xs) (h2 : CyclicSublist xs Ω) :
    CyclicSublist zs Ω := by
  rcases h1 with ⟨r, hr⟩
  exact (h2.rotate r).of_sublist_left hr

/-- Reversing both lists preserves `CyclicSublist`. -/
public theorem reverse {xs Ω : List ℕ} (h : CyclicSublist xs Ω) :
    CyclicSublist xs.reverse Ω.reverse := by
  rcases h with ⟨r, hr⟩
  rcases Nat.eq_zero_or_pos Ω.length with h0 | hpos
  · have hΩ : Ω = [] := List.eq_nil_of_length_eq_zero h0
    subst hΩ
    have hxs : xs = [] := List.eq_nil_of_sublist_nil (by simpa using hr)
    subst hxs
    exact ⟨0, by simp⟩
  · have hsub : xs.reverse.Sublist (Ω.rotate r).reverse := List.reverse_sublist.mpr hr
    have hk : r % Ω.length ≤ Ω.length := le_of_lt (Nat.mod_lt r hpos)
    have hrev : (Ω.rotate r).reverse = Ω.reverse.rotate (Ω.length - r % Ω.length) := by
      rw [List.rotate_eq_drop_append_take_mod, List.reverse_append,
        List.reverse_take, List.reverse_drop,
        List.rotate_eq_drop_append_take (by simp)]
    exact ⟨Ω.length - r % Ω.length, hrev ▸ hsub⟩

/-- A `Sublist` of a `Nodup` list preserves index order. -/
public theorem sublist_idxOf_strictMono {xs ys : List ℕ} (hsub : xs.Sublist ys) (hys : ys.Nodup) :
    ∀ (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length), a < b →
      ys.idxOf (xs[a]'ha) < ys.idxOf (xs[b]'hb) := by
  induction hsub with
  | slnil => intro a _ ha; simp at ha
  | cons z hsub' ih =>
    have ⟨hz, hys'⟩ := List.nodup_cons.mp hys
    intro a b ha hb hab
    have hmem_a : _ ∈ _ := hsub'.subset (List.getElem_mem ha)
    have hmem_b : _ ∈ _ := hsub'.subset (List.getElem_mem hb)
    have hne_a : z ≠ _ := fun h => hz (h ▸ hmem_a)
    have hne_b : z ≠ _ := fun h => hz (h ▸ hmem_b)
    rw [List.idxOf_cons_ne _ hne_a, List.idxOf_cons_ne _ hne_b]
    exact Nat.succ_lt_succ (ih hys' a b ha hb hab)
  | cons_cons z hsub' ih =>
    have ⟨hz, hys'⟩ := List.nodup_cons.mp hys
    intro a b ha hb hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero, List.idxOf_cons_self, List.getElem_cons_succ]
        have hmem_b : _ ∈ _ := hsub'.subset (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
        have hne_b : z ≠ _ := fun h => hz (h ▸ hmem_b)
        rw [List.idxOf_cons_ne _ hne_b]
        exact Nat.zero_lt_succ _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        have hmem_a : _ ∈ _ := hsub'.subset (List.getElem_mem (Nat.lt_of_succ_lt_succ ha))
        have hmem_b : _ ∈ _ := hsub'.subset (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
        have hne_a : z ≠ _ := fun h => hz (h ▸ hmem_a)
        have hne_b : z ≠ _ := fun h => hz (h ▸ hmem_b)
        rw [List.idxOf_cons_ne _ hne_a, List.idxOf_cons_ne _ hne_b]
        exact Nat.succ_lt_succ (ih hys' a' b' (Nat.lt_of_succ_lt_succ ha)
          (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hab))

public theorem idxOf_rotate {Ω : List ℕ} (hΩ : Ω.Nodup) (r : ℕ) {x : ℕ} (hx : x ∈ Ω) :
    (Ω.rotate r).idxOf x = (Ω.idxOf x + (Ω.length - r % Ω.length)) % Ω.length := by
  have hpos : 0 < Ω.length := List.length_pos_of_mem hx
  have hxi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
  have hrot_nodup : (Ω.rotate r).Nodup := List.nodup_rotate.mpr hΩ
  set d := Ω.length - r % Ω.length
  set idx := (Ω.idxOf x + d) % Ω.length
  have hidx : idx < (Ω.rotate r).length := by
    rw [List.length_rotate]; exact Nat.mod_lt _ hpos
  have hget : (Ω.rotate r)[idx]'hidx = x := by
    rw [List.getElem_rotate]
    have hcalc : (idx + r) % Ω.length = Ω.idxOf x := by
      have h1 : (idx + r) % Ω.length = (Ω.idxOf x + r + d) % Ω.length := by
        simp only [idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1, add_mod_cancel hpos, Nat.mod_eq_of_lt hxi]
    simp only [hcalc, List.getElem_idxOf]
  have h := List.Nodup.idxOf_getElem hrot_nodup idx hidx
  rwa [hget] at h

/-- A `CyclicSublist` preserves `CyclicBetween` on its elements. -/
public theorem cyclicBetween_iff {xs Ω : List ℕ} (hΩ : Ω.Nodup) (h : CyclicSublist xs Ω)
    {x y z : ℕ} (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs) :
    CyclicBetween (xs.idxOf x) (xs.idxOf y) (xs.idxOf z) ↔
      CyclicBetween (Ω.idxOf x) (Ω.idxOf y) (Ω.idxOf z) := by
  rcases h with ⟨r, hr⟩
  have hrot_nodup : (Ω.rotate r).Nodup := List.nodup_rotate.mpr hΩ
  have hmono := sublist_idxOf_strictMono hr hrot_nodup
  have hxi : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr hx
  have hyi : xs.idxOf y < xs.length := List.idxOf_lt_length_iff.mpr hy
  have hzi : xs.idxOf z < xs.length := List.idxOf_lt_length_iff.mpr hz
  have hstep1 : CyclicBetween ((Ω.rotate r).idxOf x) ((Ω.rotate r).idxOf y)
      ((Ω.rotate r).idxOf z) ↔ CyclicBetween (xs.idxOf x) (xs.idxOf y) (xs.idxOf z) := by
    have := cyclicBetween_strictMonoOn
      (f := fun a => (Ω.rotate r).idxOf (xs.getD a 0))
      (fun a b ha hb hab => by
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
        exact hmono a b ha hb hab)
      hxi hyi hzi
    simpa only [List.getD_eq_getElem _ _ hxi, List.getD_eq_getElem _ _ hyi,
      List.getD_eq_getElem _ _ hzi, List.getElem_idxOf] using this
  have hxΩ : x ∈ Ω := List.mem_rotate.mp (hr.subset hx)
  have hyΩ : y ∈ Ω := List.mem_rotate.mp (hr.subset hy)
  have hzΩ : z ∈ Ω := List.mem_rotate.mp (hr.subset hz)
  have hstep2 : CyclicBetween ((Ω.rotate r).idxOf x) ((Ω.rotate r).idxOf y)
      ((Ω.rotate r).idxOf z) ↔ CyclicBetween (Ω.idxOf x) (Ω.idxOf y) (Ω.idxOf z) := by
    rw [idxOf_rotate hΩ r hxΩ, idxOf_rotate hΩ r hyΩ, idxOf_rotate hΩ r hzΩ]
    exact cyclicBetween_add_mod (List.idxOf_lt_length_iff.mpr hxΩ)
      (List.idxOf_lt_length_iff.mpr hyΩ) (List.idxOf_lt_length_iff.mpr hzΩ)
  exact hstep1.symm.trans hstep2

/-- `ConsecutiveIn` transfers between `Ω` and any `CyclicSublist xs` having the same elements as
`ends`. -/
public theorem consecutiveIn_iff {xs Ω ends : List ℕ} (hΩ : Ω.Nodup) (h : CyclicSublist xs Ω)
    (heq : ∀ z, z ∈ ends ↔ z ∈ xs) {x y : ℕ} (hx : x ∈ xs) (hy : y ∈ xs) :
    ConsecutiveIn Ω ends x y ↔ ConsecutiveIn xs xs x y := by
  unfold ConsecutiveIn
  constructor
  · rintro (h1 | h2)
    · left; intro z hz
      rw [h.cyclicBetween_iff hΩ hx hy hz]
      exact h1 z ((heq z).mpr hz)
    · right; intro z hz
      rw [h.cyclicBetween_iff hΩ hy hx hz]
      exact h2 z ((heq z).mpr hz)
  · rintro (h1 | h2)
    · left; intro z hz
      have hzx := (heq z).mp hz
      rw [← h.cyclicBetween_iff hΩ hx hy hzx]
      exact h1 z hzx
    · right; intro z hz
      have hzx := (heq z).mp hz
      rw [← h.cyclicBetween_iff hΩ hy hx hzx]
      exact h2 z hzx

end CyclicSublist

/-- In a `Nodup` list `xs`, two distinct elements `x, y` are consecutive among all elements of `xs`
iff their indices are cyclically adjacent modulo `xs.length`. -/
public theorem consecutiveIn_self_iff {xs : List ℕ} (hxs : xs.Nodup)
    {x y : ℕ} (hx : x ∈ xs) (hy : y ∈ xs) (hxy : x ≠ y) :
    ConsecutiveIn xs xs x y ↔
      (xs.idxOf x + 1) % xs.length = xs.idxOf y ∨ (xs.idxOf y + 1) % xs.length = xs.idxOf x := by
  set n := xs.length
  have hxi : xs.idxOf x < n := List.idxOf_lt_length_iff.mpr hx
  have hyi : xs.idxOf y < n := List.idxOf_lt_length_iff.mpr hy
  have hne : xs.idxOf x ≠ xs.idxOf y := by
    intro h
    have h1 := List.getElem_idxOf hxi
    have h2 := List.getElem_idxOf hyi
    simp_all
  have hn : 0 < n := by omega
  have hdir : ∀ a b : ℕ, a ∈ xs → b ∈ xs → xs.idxOf a ≠ xs.idxOf b →
      ((∀ z ∈ xs, ¬ CyclicBetween (xs.idxOf a) (xs.idxOf b) (xs.idxOf z)) ↔
        (xs.idxOf a + 1) % n = xs.idxOf b) := by
    intro a b ha hb hab
    have hai : xs.idxOf a < n := List.idxOf_lt_length_iff.mpr ha
    have hbi : xs.idxOf b < n := List.idxOf_lt_length_iff.mpr hb
    have hstep_succ : ((xs.idxOf a + 1) % n + n - xs.idxOf a) % n = 1 % n := by
      by_cases hlt : xs.idxOf a + 1 < n
      · rw [Nat.mod_eq_of_lt hlt, mod_add_sub_of_le hlt (by omega)]
        have : xs.idxOf a + 1 - xs.idxOf a = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hxa : xs.idxOf a + 1 = n := by omega
        rw [hxa, Nat.mod_self, mod_add_sub_of_lt hai (by omega)]
        have : 0 + n - xs.idxOf a = 1 := by omega
        rw [this]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    constructor
    · intro hno
      by_contra hnot
      set k := (xs.idxOf a + 1) % n
      have hk : k < n := Nat.mod_lt _ hn
      have hmem : xs[k]'hk ∈ xs := List.getElem_mem hk
      have hidx : xs.idxOf (xs[k]'hk) = k := List.Nodup.idxOf_getElem hxs k hk
      apply hno (xs[k]'hk) hmem
      rw [hidx, cyclicBetween_iff_mod hai hbi hk hab]
      have h2 : 1 < (xs.idxOf b + n - xs.idxOf a) % n := by
        by_cases hlt : xs.idxOf a < xs.idxOf b
        · rw [mod_add_sub_of_le hbi (le_of_lt hlt)]
          by_contra hle
          have heq : xs.idxOf a + 1 = xs.idxOf b := by omega
          exact hnot (by simp only [k]; rw [heq, Nat.mod_eq_of_lt hbi])
        · rw [mod_add_sub_of_lt hai (by omega)]
          by_contra hle
          have hxa : xs.idxOf a + 1 = n := by omega
          have hxb : xs.idxOf b = 0 := by omega
          exact hnot (by simp only [k]; rw [hxa, Nat.mod_self, hxb])
      have hn2 : 1 < n := by omega
      rw [hstep_succ, Nat.mod_eq_of_lt hn2]
      exact ⟨by omega, h2⟩
    · intro hadj z hz
      have hzi : xs.idxOf z < n := List.idxOf_lt_length_iff.mpr hz
      rw [cyclicBetween_iff_mod hai hbi hzi hab, ← hadj, hstep_succ]
      have : 1 % n ≤ 1 := Nat.mod_le 1 n
      omega
  unfold ConsecutiveIn
  rw [hdir x y hx hy hne, hdir y x hy hx hne.symm]

/-! ## Segments and consecutive boundaries -/

/-- Every element of a segment of `Ω` belongs to `Ω`. -/
public theorem IsSegment.mem_sites {Ω : List ℕ} {A : Set ℕ} (hA : IsSegment Ω A)
    {v : ℕ} (hv : v ∈ A) : v ∈ Ω := by
  rcases hA with ⟨i, len, hlen, rfl⟩
  rcases hv with ⟨j, hj, rfl⟩
  have hpos : 0 < Ω.length := by omega
  have hlt : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

/-- The empty set is a segment of any `Ω`. -/
public theorem isSegment_empty (Ω : List ℕ) : IsSegment Ω ∅ :=
  ⟨0, 0, Nat.zero_le _, by ext v; simp⟩

/-- A contiguous slice of a rotation `Ω.rotate r` is a segment of `Ω`. -/
public theorem isSegment_slice_rotate {Ω : List ℕ} (r start len : ℕ)
    (hlen : len ≤ Ω.length) :
    IsSegment Ω {v | ∃ j < len, (Ω.rotate r).getD ((start + j) % Ω.length) 0 = v} := by
  refine ⟨r + start, len, hlen, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos Ω.length with h0 | hpos
  · have : len = 0 := by omega
    subst this; simp
  · constructor <;> rintro ⟨j, hj, rfl⟩ <;> refine ⟨j, hj, ?_⟩
    · have h1 : (start + j) % Ω.length < (Ω.rotate r).length := by
        rw [List.length_rotate]; exact Nat.mod_lt _ hpos
      have h2 : (r + start + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_rotate]
      congr 1
      rw [Nat.mod_add_mod]
      congr 1; omega
    · have h1 : (start + j) % Ω.length < (Ω.rotate r).length := by
        rw [List.length_rotate]; exact Nat.mod_lt _ hpos
      have h2 : (r + start + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_rotate]
      congr 1
      rw [Nat.mod_add_mod]
      congr 1; omega

/-- Two consecutive boundaries appearing as a `CyclicSublist (as ++ bs) Ω` lie in two disjoint
segments of `Ω`. -/
public theorem CyclicSublist.exists_disjoint_segments {as bs Ω : List ℕ}
    (hΩ : Ω.Nodup) (h : CyclicSublist (as ++ bs) Ω) :
    ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
      (∀ v ∈ as, v ∈ A) ∧ (∀ v ∈ bs, v ∈ B) := by
  rcases h with ⟨r, hr⟩
  rcases append_sublist_split hr with ⟨l₁, l₂, hsplit, h₁, h₂⟩
  have hrot_nodup : (Ω.rotate r).Nodup := List.nodup_rotate.mpr hΩ
  have hlen_eq : l₁.length + l₂.length = Ω.length := by
    have := congrArg List.length hsplit
    rw [List.length_rotate, List.length_append] at this
    exact this.symm
  let A : Set ℕ := {v | ∃ j < l₁.length, (Ω.rotate r).getD ((0 + j) % Ω.length) 0 = v}
  let B : Set ℕ := {v | ∃ j < l₂.length, (Ω.rotate r).getD ((l₁.length + j) % Ω.length) 0 = v}
  refine ⟨A, B, isSegment_slice_rotate r 0 l₁.length (by omega),
    isSegment_slice_rotate r l₁.length l₂.length (by omega), ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro v ⟨⟨j₁, hj₁, hv₁⟩, ⟨j₂, hj₂, hv₂⟩⟩
    have hpos : 0 < Ω.length := by omega
    have hlt1 : (0 + j₁) % Ω.length < (Ω.rotate r).length := by
      rw [List.length_rotate]; exact Nat.mod_lt _ hpos
    have hlt2 : (l₁.length + j₂) % Ω.length < (Ω.rotate r).length := by
      rw [List.length_rotate]; exact Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ hlt1] at hv₁
    rw [List.getD_eq_getElem _ _ hlt2] at hv₂
    have heq := (List.Nodup.getElem_inj_iff hrot_nodup).mp (hv₁.trans hv₂.symm)
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    omega
  · intro v hv
    have hv1 : v ∈ l₁ := h₁.subset hv
    rcases List.mem_iff_getElem.mp hv1 with ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hpos : 0 < Ω.length := by omega
    have hlt : (0 + j) % Ω.length < (Ω.rotate r).length := by
      rw [List.length_rotate]; exact Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (show j < Ω.length by omega)]
    have hget : (Ω.rotate r)[j]'(by rw [List.length_rotate]; omega) = l₁[j]'hj := by
      simp [hsplit, List.getElem_append_left hj]
    exact hget
  · intro v hv
    have hv2 : v ∈ l₂ := h₂.subset hv
    rcases List.mem_iff_getElem.mp hv2 with ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hpos : 0 < Ω.length := by omega
    have hlt : (l₁.length + j) % Ω.length < (Ω.rotate r).length := by
      rw [List.length_rotate]; exact Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [Nat.mod_eq_of_lt (show l₁.length + j < Ω.length by omega)]
    have hget : (Ω.rotate r)[l₁.length + j]'(by rw [List.length_rotate]; omega) = l₂[j]'hj := by
      simp [hsplit, List.getElem_append_right (Nat.le_add_right _ _)]
    exact hget

/-- Conversely, given two disjoint segments `A` and `B` of `Ω` (`Ω.Nodup`), filtering `Ω` (after
an appropriate rotation) onto `A ∩ S` and `B ∩ S` yields two consecutive boundaries `as ++ bs` as a
`CyclicSublist` of `Ω`. -/
public theorem exists_cyclicSublist_of_disjoint_segments {Ω : List ℕ} (hΩ : Ω.Nodup)
    {A B : Set ℕ} (hA : IsSegment Ω A) (hB : IsSegment Ω B) (hdisj : Disjoint A B)
    (S : Finset ℕ) (hS : ∀ v ∈ S, v ∈ A ∨ v ∈ B) :
    ∃ as bs : List ℕ, CyclicSublist (as ++ bs) Ω ∧
      (∀ v, v ∈ as ↔ v ∈ S ∧ v ∈ A) ∧ (∀ v, v ∈ bs ↔ v ∈ S ∧ v ∈ B) := by
  rcases hA with ⟨iA, lenA, hlenA, rfl⟩
  rcases hB with ⟨iB, lenB, hlenB, rfl⟩
  classical
  let Ω' := Ω.rotate iA
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω iA
  let l₁ := Ω'.take lenA
  let l₂ := Ω'.drop lenA
  have hsplit : Ω' = l₁ ++ l₂ := (List.take_append_drop lenA Ω').symm
  have hmemA : ∀ v, v ∈ l₁ ↔ v ∈ {v | ∃ j < lenA, Ω.getD ((iA + j) % Ω.length) 0 = v} := by
    intro v
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      have hl₁_len : l₁.length = lenA := by
        simp only [l₁, List.length_take, hlenΩ']; omega
      have hjA : j < lenA := hl₁_len ▸ hj
      have hpos : 0 < Ω.length := by omega
      refine ⟨j, hjA, ?_⟩
      have hlt : (iA + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [l₁, Ω', List.getElem_take, List.getElem_rotate]
      congr 1; rw [Nat.add_comm]
    · rintro ⟨j, hj, rfl⟩
      have hpos : 0 < Ω.length := by omega
      have hlt : (iA + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      have hjl₁ : j < l₁.length := by simp only [l₁, List.length_take, hlenΩ']; omega
      rw [List.getD_eq_getElem _ _ hlt]
      have hget : l₁[j]'hjl₁ = Ω[(iA + j) % Ω.length]'hlt := by
        simp only [l₁, Ω', List.getElem_take, List.getElem_rotate]
        congr 1; rw [Nat.add_comm]
      rw [← hget]
      exact List.getElem_mem hjl₁
  let as := l₁.filter fun v => decide (v ∈ S)
  let bs := l₂.filter fun v => decide (v ∈ S)
  have hsub : (as ++ bs).Sublist Ω' := by
    rw [hsplit]
    exact List.filter_sublist.append List.filter_sublist
  refine ⟨as, bs, ⟨iA, hsub⟩, ?_, ?_⟩
  · intro v
    simp only [as, List.mem_filter, decide_eq_true_eq, hmemA, and_comm]
  · intro v
    simp only [bs, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hvl₂, hvS⟩
      refine ⟨hvS, ?_⟩
      have hvnotA : v ∉ {v | ∃ j < lenA, Ω.getD ((iA + j) % Ω.length) 0 = v} := by
        rw [← hmemA]
        intro hvl₁
        have hnd : (l₁ ++ l₂).Nodup := hsplit ▸ hΩ'
        exact (List.nodup_append.mp hnd).2.2 v hvl₁ v hvl₂ rfl
      rcases hS v hvS with h | h
      · exact (hvnotA h).elim
      · exact h
    · rintro ⟨hvS, hvB⟩
      refine ⟨?_, hvS⟩
      have hvΩ : v ∈ Ω := by
        rcases hvB with ⟨j, hj, rfl⟩
        have hpos : 0 < Ω.length := by omega
        have hlt : (iB + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      have hvΩ' : v ∈ l₁ ++ l₂ := hsplit ▸ List.mem_rotate.mpr hvΩ
      rcases List.mem_append.mp hvΩ' with hvl₁ | hvl₂
      · exfalso
        exact Set.disjoint_left.mp hdisj ((hmemA v).mp hvl₁) hvB
      · exact hvl₂

/-! ## Crossing pairs on a cyclic order -/

/-- Two pairs `(x₁, y₁)` and `(x₂, y₂)` cross in the cyclic order `Ω`: their ends strictly
alternate around `Ω`. -/
@[expose] public def Crosses (Ω : List ℕ) (x₁ y₁ x₂ y₂ : ℕ) : Prop :=
  (CyclicBetween (Ω.idxOf x₁) (Ω.idxOf y₁) (Ω.idxOf x₂) ∧
    CyclicBetween (Ω.idxOf y₁) (Ω.idxOf x₁) (Ω.idxOf y₂)) ∨
  (CyclicBetween (Ω.idxOf x₁) (Ω.idxOf y₁) (Ω.idxOf y₂) ∧
    CyclicBetween (Ω.idxOf y₁) (Ω.idxOf x₁) (Ω.idxOf x₂))

namespace Crosses

public theorem symm_left {Ω : List ℕ} {x₁ y₁ x₂ y₂ : ℕ} (h : Crosses Ω x₁ y₁ x₂ y₂) :
    Crosses Ω y₁ x₁ x₂ y₂ := by
  unfold Crosses at h ⊢
  tauto

public theorem symm_right {Ω : List ℕ} {x₁ y₁ x₂ y₂ : ℕ} (h : Crosses Ω x₁ y₁ x₂ y₂) :
    Crosses Ω x₁ y₁ y₂ x₂ := by
  unfold Crosses at h ⊢
  tauto

public theorem reverse_iff {Ω : List ℕ} (hΩ : Ω.Nodup) {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ ∈ Ω) (hy₁ : y₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hy₂ : y₂ ∈ Ω) (hne : x₁ ≠ y₁) :
    Crosses Ω.reverse x₁ y₁ x₂ y₂ ↔ Crosses Ω x₁ y₁ x₂ y₂ := by
  have h1 : Ω.idxOf x₁ < Ω.length := List.idxOf_lt_length_iff.mpr hx₁
  have h2 : Ω.idxOf y₁ < Ω.length := List.idxOf_lt_length_iff.mpr hy₁
  have h3 : Ω.idxOf x₂ < Ω.length := List.idxOf_lt_length_iff.mpr hx₂
  have h4 : Ω.idxOf y₂ < Ω.length := List.idxOf_lt_length_iff.mpr hy₂
  have hne' : Ω.idxOf x₁ ≠ Ω.idxOf y₁ := by
    intro heq
    have := List.getElem_idxOf h1
    have := List.getElem_idxOf h2
    simp_all
  unfold Crosses
  rw [idxOf_reverse hΩ hx₁, idxOf_reverse hΩ hy₁, idxOf_reverse hΩ hx₂, idxOf_reverse hΩ hy₂,
    cyclicBetween_rev h1 h2 h3 hne', cyclicBetween_rev h2 h1 h4 hne'.symm,
    cyclicBetween_rev h1 h2 h4 hne', cyclicBetween_rev h2 h1 h3 hne'.symm]
  tauto

public theorem cyclicSublist_iff {xs Ω : List ℕ} (hΩ : Ω.Nodup) (h : CyclicSublist xs Ω)
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : x₁ ∈ xs) (hy₁ : y₁ ∈ xs) (hx₂ : x₂ ∈ xs) (hy₂ : y₂ ∈ xs) :
    Crosses xs x₁ y₁ x₂ y₂ ↔ Crosses Ω x₁ y₁ x₂ y₂ := by
  unfold Crosses
  rw [h.cyclicBetween_iff hΩ hx₁ hy₁ hx₂, h.cyclicBetween_iff hΩ hy₁ hx₁ hy₂,
    h.cyclicBetween_iff hΩ hx₁ hy₁ hy₂, h.cyclicBetween_iff hΩ hy₁ hx₁ hx₂]

/-- On two consecutive ordered boundaries `a_0, …, a_{u-1}, b_0, …, b_{u-1}`, two paths `a_i b_j`
and `a_{i'} b_{j'}` (with `i ≠ i'` and `j ≠ j'`) cross iff their boundary indices are in the same
order.
-/
public theorem two_banks_iff {u : ℕ} {Ω : List ℕ} (hΩ : Ω.Nodup)
    (a b : Fin u → ℕ) (hord : CyclicSublist (List.ofFn a ++ List.ofFn b) Ω)
    {i i' j j' : Fin u} (hi : i ≠ i') (hj : j ≠ j') :
    Crosses Ω (a i) (b j) (a i') (b j') ↔ (i < i' ∧ j < j') ∨ (i' < i ∧ j' < j) := by
  set xs := List.ofFn a ++ List.ofFn b
  have hxs : xs.Nodup := hord.nodup hΩ
  have hmem_a : ∀ k : Fin u, a k ∈ xs := fun k =>
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hmem_b : ∀ k : Fin u, b k ∈ xs := fun k =>
    List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  rw [← Crosses.cyclicSublist_iff hΩ hord (hmem_a i) (hmem_b j) (hmem_a i') (hmem_b j')]
  have hidx_a : ∀ k : Fin u, xs.idxOf (a k) = k.1 := by
    intro k
    have hlt : k.1 < xs.length := by simp [xs]; omega
    have hget : xs[k.1]'hlt = a k := by
      simp [xs, List.getElem_append_left (show k.1 < (List.ofFn a).length by simp)]
    rw [← hget, List.Nodup.idxOf_getElem hxs k.1 hlt]
  have hidx_b : ∀ k : Fin u, xs.idxOf (b k) = u + k.1 := by
    intro k
    have hlt : u + k.1 < xs.length := by simp [xs]
    have hget : xs[u + k.1]'hlt = b k := by
      simp [xs, List.getElem_append_right (show (List.ofFn a).length ≤ u + k.1 by simp)]
    rw [← hget, List.Nodup.idxOf_getElem hxs (u + k.1) hlt]
  unfold Crosses CyclicBetween
  rw [hidx_a i, hidx_a i', hidx_b j, hidx_b j']
  have hi_lt : i.1 < u := i.2
  have hi'_lt : i'.1 < u := i'.2
  have hj_lt : j.1 < u := j.2
  have hj'_lt : j'.1 < u := j'.2
  have hlt1 : i.1 < u + j.1 := by omega
  have hlt2 : ¬ (u + j.1 < i.1) := by omega
  simp only [hlt1, hlt2, ↓reduceIte, Fin.lt_def]
  have hi_ne : i.1 ≠ i'.1 := Fin.val_ne_of_ne hi
  have hj_ne : j.1 ≠ j'.1 := Fin.val_ne_of_ne hj
  omega

end Crosses

end MinorDecomp
