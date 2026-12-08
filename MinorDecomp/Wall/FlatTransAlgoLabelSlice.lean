module

public import WordRAM.Std.Array
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Assigning a column label to a path or cycle slice

The inner columns in GSW Lemma 7.1 consist of a transaction-path
slice and two assigned arcs of the outer cycle. This procedure writes the
column's label at their vertex numbers. The value and slice bounds are
arguments, so the same procedure handles all columns and all parameters.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Assign the supplied label to the first `k` vertices of a slice. -/
def flatLabelSlicePrefix (vertices initial : List ℕ) (lo label : ℕ) : ℕ → List ℕ
  | 0 => initial
  | k + 1 => (flatLabelSlicePrefix vertices initial lo label k).set
      (vertices.getD (lo + k) 0) label

/-- Assigning slice labels preserves the vertex-array length. -/
theorem flatLabelSlicePrefix_length (vertices initial : List ℕ) (lo label k : ℕ) :
    (flatLabelSlicePrefix vertices initial lo label k).length = initial.length := by
  induction k with
  | zero => rfl
  | succ k ih => exact (List.length_set ..).trans ih

/-- Label every vertex of a supplied list slice. -/
wram_def flatLabelSlice (src, lo, len, dst, label) {
  v := 0
  for k in 0 .. len {
    v := mem[src + lo + k]
    mem[dst + v] := label
  }
  return 0
}

/-- The exact label-array update of one column slice. -/
def flatLabelSliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (vertices, initial, lo, len, label) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, lo, len, dst, label] ∧ lo + len ≤ vertices.length ∧
      (∀ t < len, vertices.getD (lo + t) 0 < initial.length) ∧
      src + vertices.length < 2 ^ w ∧ dst + initial.length < 2 ^ w ∧
      1 < 2 ^ w ∧ label < 2 ^ w⌝ * Assn.list src vertices * Assn.list dst initial
  post := fun (vertices, initial, lo, len, label) args ret => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, lo, len, dst, label] ∧ ret = 0⌝ *
      Assn.list src vertices * Assn.list dst (flatLabelSlicePrefix vertices initial lo label len)

/-- Labeling a slice takes at most `50 * len + 30` steps. -/
theorem flatLabelSlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatLabelSlice) :
    Meets w p f ((flatLabelSliceSpec w).withCost fun x _ => 50 * x.2.2.2.1 + 30) := by
  sep_enter ⟨vertices, initial, lo, len, label⟩ with hle hbound hsrc hdst hw hlabel
  sep_run
  sep_for (fun k v_t =>
    ⟨[src, lo, len, dst, label, v_t, k], k ≤ len, 35 * (len - k) + 10,
      [Assn.list src vertices, Assn.list dst (flatLabelSlicePrefix vertices initial lo label k)]⟩) with v_t
  · have hlen := flatLabelSlicePrefix_length vertices initial lo label k
    have hvlt := hbound k hhi
    have hidx : lo + k < vertices.length := by wr_omega
    have hget := (List.getD_eq_getElem vertices 0 hidx).symm
    sep_step
    rw [hget] at hv
    subst hv
    sep_step
  · sep_run

/-- Slice labeling has no random instruction. -/
theorem flatLabelSlice_noRand : flatLabelSlice.NoRand := by
  decide

/-- A slice write changes exactly the vertices occurring in that slice.
Repeated occurrences have the same label. -/
theorem flatLabelSlicePrefix_getD (vertices initial : List ℕ) (lo label k x : ℕ)
    (hx : x < initial.length) :
    (flatLabelSlicePrefix vertices initial lo label k).getD x 0 =
      if ∃ t < k, vertices.getD (lo + t) 0 = x then label else initial.getD x 0 := by
  induction k with
  | zero => simp only [flatLabelSlicePrefix, Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]
  | succ k ih =>
    rw [flatLabelSlicePrefix]
    by_cases heq : vertices.getD (lo + k) 0 = x
    · rw [heq, List.getD_eq_getElem _ _ (by
        rw [List.length_set, flatLabelSlicePrefix_length]
        exact hx), List.getElem_set_self]
      exact (ite_eq_left ⟨k, Nat.lt_succ_self k, heq⟩).symm
    · have hset :
          ((flatLabelSlicePrefix vertices initial lo label k).set
            (vertices.getD (lo + k) 0) label).getD x 0 =
          (flatLabelSlicePrefix vertices initial lo label k).getD x 0 := by
        have hlen := flatLabelSlicePrefix_length vertices initial lo label k
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hx),
          List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]
      rw [hset, ih]
      have hex : (∃ t < k + 1, vertices.getD (lo + t) 0 = x) ↔
          ∃ t < k, vertices.getD (lo + t) 0 = x := by
        constructor
        · rintro ⟨t, ht, htx⟩
          have hne : t ≠ k := fun h => heq (h ▸ htx)
          exact ⟨t, by wr_omega, htx⟩
        · rintro ⟨t, ht, htx⟩
          exact ⟨t, by wr_omega, htx⟩
      simp only [hex]

end

end MinorDecomp.Wall
