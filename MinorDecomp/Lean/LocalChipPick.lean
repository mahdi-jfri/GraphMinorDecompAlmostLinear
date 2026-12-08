module

public import MinorDecomp.Lean.LocalChipRecMath
import MinorDecomp.Wram.FastArithHook

/-!
# The choice of the branching vertex (for Korhonen's Lemma 7.3)

After the call of the recursion of Lemma 7.3 on `I` and `X` has computed the list `bd` of
`bd(I)`, it stops when `|X| > kB`, and otherwise looks for `v ∈ bd(I) \ X`. When there is none,
`bd(I) ⊆ X`, and the call writes the record of `I` when also `X ⊆ bd(I)`. The program `lcPick` does
this on the lists alone. It returns `0` when the call is done and `2 + i` when `v` is at place `i`
of `bd`. It takes `O(|bd(I)| (kB + 1) + |I|)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

lemma getD_mem_take {l : List ℕ} {n j : ℕ} (hj : j < n) (hn : n ≤ l.length) :
    l.getD j 0 ∈ l.take n := by
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.mem_iff_getElem.mpr ⟨j, by simp; wr_omega, by rw [List.getElem_take]⟩

private lemma toFinset_take_subset {l m : List ℕ} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ j < n, l.getD j 0 ∈ m) : (l.take n).toFinset ⊆ m.toFinset := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  have hj' : j < n := by simp at hj; wr_omega
  have := h j hj'
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
  rw [List.getElem_take]
  exact List.mem_toFinset.mpr this

/-- The ways `lcPick` ends. -/
@[expose] def LcPickOut (bdl : List ℕ) (nb : ℕ) (X I W orest : List ℕ) (kB c : ℕ) (out' : List ℕ)
    (pos' : ℕ) : Prop :=
  (c = 0 ∧ kB < X.length ∧ out' = W ++ orest ∧ pos' = W.length) ∨
  (c = 0 ∧ X.length ≤ kB ∧ (bdl.take nb).toFinset ⊆ X.toFinset ∧
    X.toFinset ⊆ (bdl.take nb).toFinset ∧
    out' = W ++ lcEnc [I] ++ orest.drop (lcEnc [I]).length ∧
    pos' = W.length + (lcEnc [I]).length) ∨
  (c = 0 ∧ X.length ≤ kB ∧ (bdl.take nb).toFinset ⊆ X.toFinset ∧
    ¬ X.toFinset ⊆ (bdl.take nb).toFinset ∧ out' = W ++ orest ∧ pos' = W.length) ∨
  (2 ≤ c ∧ X.length ≤ kB ∧ c - 2 < nb ∧ bdl.getD (c - 2) 0 ∈ bdl.take nb ∧
    bdl.getD (c - 2) 0 ∉ X ∧ out' = W ++ orest ∧ pos' = W.length)

wram_def lcPick (findP emitP : ℕ) (bdP, nb, xP, xLen, iP, iLen, outP, posP, kB) {
  if kB < xLen { return 0 }
  i := findP(bdP, nb, xP, xLen)
  if i == nb {
    j := findP(xP, xLen, bdP, nb)
    if j == xLen { x := emitP(iP, iLen, outP, posP) }
    return 0
  }
  return i + 2
}

/-- `lcPick` decides how the call on `I` and `X` goes on, given the first `nb` entries of `bdl`
as the list of `bd(I)`. -/
@[expose] def lcPickSpec (w : ℕ) :
    Spec (List ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (bdl, nb, X, xrest, I, irest, W, orest, kB) args =>
    ⨆ (bdP : ℕ) (xP : ℕ) (iP : ℕ) (outP : ℕ) (posP : ℕ),
    ⌜args = [bdP, nb, xP, X.length, iP, I.length, outP, posP, kB] ∧ nb ≤ bdl.length ∧
      I.length + 1 ≤ orest.length ∧ W.length + I.length + 2 < 2 ^ w ∧ nb + 2 < 2 ^ w⌝ *
    Assn.list bdP bdl * Assn.list xP (X ++ xrest) * Assn.list iP (I ++ irest) *
    Assn.list outP (W ++ orest) * (posP ↦ W.length)
  post := fun (bdl, nb, X, xrest, I, irest, W, orest, kB) args c =>
    ⨆ (bdP : ℕ) (xP : ℕ) (iP : ℕ) (outP : ℕ) (posP : ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [bdP, nb, xP, X.length, iP, I.length, outP, posP, kB] ∧
      LcPickOut bdl nb X I W orest kB c out' pos'⌝ *
    Assn.list bdP bdl * Assn.list xP (X ++ xrest) * Assn.list iP (I ++ irest) *
    Assn.list outP out' * (posP ↦ pos')

/-- The cost of `lcPick`. -/
@[expose] def lcPickCost (nb kB iLen : ℕ) : ℕ :=
  nb * (30 * kB + 80) + kB * (30 * nb + 80) + 25 * iLen + 120

theorem lcPick_meets {w : ℕ} {p : Program} {f findP emitP : ℕ}
    (hp : p.procs[f]? = some (lcPick findP emitP))
    (hfind : Meets w p findP ((lcFindNotInSpec w).withCost fun x _ =>
      x.2.1 * (30 * x.2.2.2 + 80) + 20))
    (hemit : Meets w p emitP ((lcEmitSpec w).withCost fun x _ => 25 * x.2.1 + 30)) :
    Meets w p f ((lcPickSpec w).withCost fun x _ =>
      lcPickCost x.2.1 x.2.2.2.2.2.2.2.2 x.2.2.2.2.1.length) := by
  sep_enter ⟨bdl, nb, X, xrest, I, irest, W, orest, kB⟩ with hnb hor hw hwnb
  have htX : (X ++ xrest).take X.length = X := List.take_left' rfl
  have htI : (I ++ irest).take I.length = I := List.take_left' rfl
  sep_step
  · sep_run
    unfold lcPickCost; wr_omega
  · have hXk : X.length ≤ kB := by wr_omega
    have hc1 : nb * (30 * X.length + 80) ≤ nb * (30 * kB + 80) := Nat.mul_le_mul_left _ (by wr_omega)
    have hc2 : X.length * (30 * nb + 80) ≤ kB * (30 * nb + 80) := Nat.mul_le_mul_right _ hXk
    sep_step
    sep_step from (bdl, nb, X ++ xrest, X.length)
    have h1 : ∀ j < i, bdl.getD j 0 ∈ X := by rwa [← htX]
    have h2 : i < nb → bdl.getD i 0 ∉ X := by rwa [← htX]
    sep_step
    · have hbX : (bdl.take nb).toFinset ⊆ X.toFinset :=
        toFinset_take_subset hnb fun j hj => h1 j (by wr_omega)
      sep_step
      sep_step from (X ++ xrest, X.length, bdl, nb)
      have hj1 : ∀ j' < j, (X ++ xrest).getD j' 0 ∈ bdl.take nb := by assumption
      have hj2 : j < X.length → (X ++ xrest).getD j 0 ∉ bdl.take nb := by assumption
      have hgX : ∀ j' < X.length, (X ++ xrest).getD j' 0 = X.getD j' 0 := fun j' hj' => by
        rw [List.getD_append _ _ _ _ hj']
      sep_step
      sep_step
      · have hXb : X.toFinset ⊆ (bdl.take nb).toFinset := by
          have := toFinset_take_subset (l := X) (m := bdl.take nb) le_rfl fun j' hj' => by
            rw [← hgX j' hj']; exact hj1 j' (by wr_omega)
          rwa [List.take_length] at this
        sep_step from (I ++ irest, I.length, W, orest)
        sep_run
        · unfold lcPickCost; wr_omega
        · refine Or.inr (Or.inl ⟨rfl, hXk, hbX, hXb, ?_, ?_⟩) <;> rw [lcEnc_single]
          · rw [htI]; simp
          · simp; wr_omega
      · sep_step
        have hnot : ¬ X.toFinset ⊆ (bdl.take nb).toFinset := by
          intro hs
          have hj' : j < X.length := by wr_omega
          apply hj2 hj'
          rw [hgX j hj', List.getD_eq_getElem _ _ hj']
          exact List.mem_toFinset.mp (hs (List.mem_toFinset.mpr (List.getElem_mem hj')))
        sep_run
        unfold lcPickCost; wr_omega
    · have hi : i < nb := by wr_omega
      sep_run
      · unfold lcPickCost; wr_omega
      · refine Or.inr (Or.inr (Or.inr ⟨by wr_omega, hXk, by wr_omega, ?_, ?_, rfl, rfl⟩)) <;>
          rw [Nat.add_sub_cancel]
        · exact getD_mem_take hi hnb
        · exact h2 hi

end MinorDecomp
