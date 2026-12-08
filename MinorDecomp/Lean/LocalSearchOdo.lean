module

public import MinorDecomp.Lean.LocalSearchSplitMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stepping to the next 3-way split (for Korhonen, Lemma 7.1)

The loop of Lemma 7.1 (`lem:algffwlpre`) visits every digit list
`D ∈ {0, 1, 2}^β`, one per split of `bd(A)`. It counts in base 3 with the lowest digit first:
`lsOdoNext` turns the leading digits `2` into `0` and adds one to the first other digit. Then the
value `Nat.ofDigits 3 D` goes up by one. When all digits are `2`, the list was the last one and
`lsOdoNext` returns `0`. Counting digit by digit keeps every word below `3`, so no word has to hold
`3^β`. The cost is `O(β + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Step the digits at `digP[0..beta)` to the next list in base 3. Returns `1`, or `0` when all
digits were `2`. -/
wram_def lsOdoNext (digP, beta) {
  j := 0
  r := 0
  while j < beta {
    d := mem[digP + j]
    if d == 2 {
      mem[digP + j] := 0
      j := j + 1
    } else {
      mem[digP + j] := d + 1
      r := 1
      j := beta
    }
  }
  return r
}

def lsOdoNextSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun D args => ⨆ (digP : ℕ),
    ⌜args = [digP, D.length] ∧ (∀ x ∈ D, x < 3) ∧ D.length + 1 < 2 ^ w⌝ * Assn.list digP D
  post := fun D args r => ⨆ (digP : ℕ) (D' : List ℕ),
    ⌜args = [digP, D.length] ∧ D'.length = D.length ∧ (∀ x ∈ D', x < 3) ∧
      ((r = 1 ∧ Nat.ofDigits 3 D' = Nat.ofDigits 3 D + 1) ∨
        (r = 0 ∧ D = List.replicate D.length 2))⌝ * Assn.list digP D'

/-- The state of `lsOdoNext` after looking at the first `j` digits. -/
def LsOdoInv (D : List ℕ) (j r : ℕ) (arr : List ℕ) : Prop :=
  (r = 0 ∧ j ≤ D.length ∧ arr = List.replicate j 0 ++ D.drop j ∧
      D.take j = List.replicate j 2) ∨
    (r = 1 ∧ j = D.length ∧ arr.length = D.length ∧ (∀ x ∈ arr, x < 3) ∧
      Nat.ofDigits 3 arr = Nat.ofDigits 3 D + 1)

lemma lsOdo_getElem {D : List ℕ} {j : ℕ} (hj : j < D.length) :
    (List.replicate j 0 ++ D.drop j)[j]'(by simp; wr_omega) = D[j] := by
  rw [List.getElem_append_right (by simp)]
  simp

lemma lsOdo_set {D : List ℕ} {j : ℕ} (hj : j < D.length) (x : ℕ) :
    (List.replicate j 0 ++ D.drop j).set j x = List.replicate j 0 ++ x :: D.drop (j + 1) := by
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_replicate, Nat.sub_self]
  rw [List.drop_eq_getElem_cons hj]
  rfl

theorem lsOdoNext_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lsOdoNext) :
    Meets w p f ((lsOdoNextSpec w).withCost fun D _ => 30 * D.length + 25) := by
  sep_enter D with hD3 hw
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × List ℕ × ℕ) =>
    (⟨[digP, D.length, q.1, q.2.1, q.2.2.2], LsOdoInv D q.1 q.2.1 q.2.2.1,
      30 * (D.length - q.1) + 10, [Assn.list digP q.2.2.1]⟩ : SInv))
    (fun q => D.length - q.1)
    from (0, 0, D, 0)
    with ⟨j, r, arr, d⟩
  · rcases hinv with ⟨hr, hjle, harr, htake⟩ | ⟨_, hj, _⟩
    · subst hr harr
      have hlen : (List.replicate j 0 ++ D.drop j).length = D.length := by simp; wr_omega
      have hget := lsOdo_getElem hcond
      have hDj : D[j] < 3 := hD3 _ (List.getElem_mem hcond)
      sep_step
      rw [hget] at *
      subst_vars
      sep_step
      · have h2 : D[j] = 2 := by assumption
        sep_step; sep_step
        rw [lsOdo_set hcond]
        refine Or.inl ⟨rfl, by wr_omega, by simp [List.replicate_succ'], ?_⟩
        rw [List.take_add_one, htake, List.getElem?_eq_getElem hcond, h2]
        simp [List.replicate_succ']
      · have h2 : D[j] ≠ 2 := by assumption
        sep_step; sep_step; sep_step
        rw [lsOdo_set hcond]
        refine Or.inr ⟨rfl, rfl, by simp; wr_omega, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx
          rcases hx with ⟨_, rfl⟩ | rfl | hx
          · wr_omega
          · wr_omega
          · exact hD3 x (List.mem_of_mem_drop hx)
        · rw [lsOdo_succ]
          congr 1
          conv_rhs => rw [← List.take_append_drop j D, List.drop_eq_getElem_cons hcond, htake]
    · wr_omega
  · rcases hinv with ⟨hr, hjle, harr, htake⟩ | ⟨hr, hj, hlen, h3, hval⟩
    · subst hr harr
      have hj : j = D.length := by wr_omega
      subst hj
      have hD2 : D = List.replicate D.length 2 := by rw [← htake, List.take_length]
      sep_run
      all_goals first
        | exact Or.inr ⟨rfl, hD2⟩
        | simp
    · subst hr
      sep_run

end MinorDecomp
