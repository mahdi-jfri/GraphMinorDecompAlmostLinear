module

public import MinorDecomp.Lean.LocalChipMath
import WordRAM.Std.ListFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Two list programs for Korhonen's Lemma 7.3

* `lcFindNotIn` returns the first place `i < n` such that `as[i]` is not among the first `m`
  entries of `bs`, or `n` if there is none. It takes `O(n (m + 1))` steps. The recursion of
  Lemma 7.3 uses it to choose `v ∈ bd(I) \ X` and to test `X ⊆ bd(I)`, where both sets have at
  most `s + k` elements.
* `lcEmit` writes the record `[|I|, I]` of an output set at the end of the output buffer, in
  `O(|I| + 1)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def lcFindNotIn (aP, n, bP, m) {
  for i in 0 .. n {
    x := mem[aP + i]
    c := 0
    for j in 0 .. m {
      if mem[bP + j] == x { c := 1 }
    }
    if c == 0 { return i }
  }
  return n
}

/-- `lcFindNotIn` returns the first place `i < n` with `as[i]` not among the first `m` entries
of `bs`, or `n`. -/
@[expose] def lcFindNotInSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (as, n, bs, m) args => ⨆ (aP : ℕ) (bP : ℕ),
    ⌜args = [aP, n, bP, m] ∧ n ≤ as.length ∧ m ≤ bs.length ∧ 1 < 2 ^ w⌝ *
    Assn.list aP as * Assn.list bP bs
  post := fun (as, n, bs, m) args v => ⨆ (aP : ℕ) (bP : ℕ),
    ⌜args = [aP, n, bP, m] ∧ v ≤ n ∧ (∀ j < v, as.getD j 0 ∈ bs.take m) ∧
      (v < n → as.getD v 0 ∉ bs.take m)⌝ *
    Assn.list aP as * Assn.list bP bs

private lemma lcIte_take_succ {bs : List ℕ} {j : ℕ} (hj : j < bs.length) (x : ℕ) :
    (if x ∈ bs.take (j + 1) then 1 else 0) =
      if bs[j] = x then 1 else (if x ∈ bs.take j then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton]
  by_cases h : bs[j] = x
  · simp [h]
  · have h' : x ≠ bs[j] := Ne.symm h
    simp [h, h']

theorem lcFindNotIn_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcFindNotIn) :
    Meets w p f ((lcFindNotInSpec w).withCost fun x _ => x.2.1 * (30 * x.2.2.2 + 80) + 20) := by
  sep_enter ⟨as, n, bs, m⟩ with hn hm hw
  sep_for (fun i (t : ℕ × ℕ × ℕ) => ⟨[aP, n, bP, m, i, t.1, t.2.1, t.2.2],
      i ≤ n ∧ ∀ j < i, as.getD j 0 ∈ bs.take m,
      (n - i) * (30 * m + 70) + 10, [Assn.list aP as, Assn.list bP bs]⟩) with ⟨x0, c0, j0⟩
  · have hg : as[i] = as.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    obtain ⟨x, hxdef⟩ : ∃ x, x = as.getD i 0 := ⟨_, rfl⟩
    sep_step
    rw [hg, ← hxdef]
    sep_step
    sep_for (fun j => ⟨[aP, n, bP, m, i, x, if x ∈ bs.take j then 1 else 0, j],
        j ≤ m, (m - j) * 20 + 30 + (n - (i + 1)) * (30 * m + 70),
        [Assn.list aP as, Assn.list bP bs]⟩)
    · have hite := lcIte_take_succ (bs := bs) (j := j) (by wr_omega) x
      sep_step
      · sep_run
        rw [hite, ite_eq_left hcond]
      · sep_step
        rw [hite, ite_eq_right hcond]
    · sep_step
      · have hnot : x ∉ bs.take m := by
          intro h; rw [ite_eq_left h] at hcond; exact absurd hcond (by decide)
        sep_run
        · -- remaining loop credits are non-negative
          have : (0 : ℤ) ≤ ((n : ℤ) - ((i : ℤ) + 1)) * (30 * (m : ℤ) + 70) :=
            mul_nonneg (by wr_omega) (by wr_omega)
          wr_omega
        · exact fun _ => hxdef ▸ hnot
      · sep_step
        have hin : x ∈ bs.take m := by
          by_contra h; rw [ite_eq_right h] at hcond; exact hcond rfl
        intro j hj
        rcases Nat.lt_or_ge j i with hlt | hge
        · exact hinv_1 j hlt
        · rw [show j = i by wr_omega, ← hxdef]; exact hin
  · sep_run

/-- The list after writing `P` from place `o` on, into `Y`, up to place `o + i`. -/
lemma lcEmit_step {P Y : List ℕ} {i : ℕ} (hi : i < P.length) (hy : P.length ≤ Y.length) :
    (P.take i ++ Y.drop i).set i (P.getD i 0) = P.take (i + 1) ++ Y.drop (i + 1) :=
  set_take_append_drop hi hy (List.getD_eq_getElem _ _ hi).symm

wram_def lcEmit (iP, iLen, outP, posP) {
  o := mem[posP]
  mem[outP + o] := iLen
  for i in 0 .. iLen {
    mem[outP + o + 1 + i] := mem[iP + i]
  }
  mem[posP] := o + iLen + 1
  return 0
}

/-- `lcEmit` writes the record `iLen :: I.take iLen` after the words `W` of the output buffer and
moves the position on. -/
@[expose] def lcEmitSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (I, iLen, W, rest) args => ⨆ (iP : ℕ) (outP : ℕ) (posP : ℕ),
    ⌜args = [iP, iLen, outP, posP] ∧ iLen ≤ I.length ∧ iLen + 1 ≤ rest.length ∧
      W.length + iLen + 2 < 2 ^ w⌝ *
    Assn.list iP I * Assn.list outP (W ++ rest) * (posP ↦ W.length)
  post := fun (I, iLen, W, rest) args v => ⨆ (iP : ℕ) (outP : ℕ) (posP : ℕ),
    ⌜args = [iP, iLen, outP, posP] ∧ v = 0⌝ *
    Assn.list iP I * Assn.list outP (W ++ (iLen :: I.take iLen) ++ rest.drop (iLen + 1)) *
    (posP ↦ W.length + iLen + 1)

theorem lcEmit_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcEmit) :
    Meets w p f ((lcEmitSpec w).withCost fun x _ => 25 * x.2.1 + 30) := by
  sep_enter ⟨I, iLen, W, rest⟩ with hI hr hw
  wr_set P := W ++ (iLen :: I.take iLen) with hP
  wr_set Y := W ++ rest with hY
  have hPl : P.length = W.length + 1 + iLen := by
    simp only [hP, List.length_append, List.length_cons, List.length_take]; wr_omega
  have hPY : P.length ≤ Y.length := by simp only [hY, List.length_append]; wr_omega
  have hP0 : P.getD W.length 0 = iLen := by
    rw [hP, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have hPi : ∀ i < iLen, P.getD (W.length + 1 + i) 0 = I.getD i 0 := by
    intro i hi
    rw [hP, List.getD_append_right _ _ _ _ (by wr_omega), show W.length + 1 + i - W.length = i + 1
      by wr_omega, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take]
  have hY0 : Y = P.take W.length ++ Y.drop W.length := by
    rw [hP, hY, List.take_left' rfl, List.drop_left' rfl]
  have h0 : (P.take W.length ++ Y.drop W.length).set W.length iLen =
      P.take (W.length + 1) ++ Y.drop (W.length + 1) := by
    rw [← lcEmit_step (by wr_omega) hPY, hP0]
  sep_step
  rw [hY0]
  sep_step
  rw [h0]
  sep_for fun i => ⟨[iP, iLen, outP, posP, W.length, i],
      i ≤ iLen, 12 * (iLen - i) + 10,
      [Assn.list iP I, Assn.list outP (P.take (W.length + 1 + i) ++ Y.drop (W.length + 1 + i)),
        posP ↦ W.length]⟩
  · have hg : I[i] = I.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step
    rw [hg, show W.length + i + 1 = W.length + 1 + i by wr_omega]
    have h1 := lcEmit_step (i := W.length + 1 + i) (by wr_omega) hPY
    rw [hPi i hhi, show W.length + 1 + i + 1 = W.length + 1 + (i + 1) by wr_omega] at h1
    rw [h1]
  · have hend : P.take (W.length + 1 + iLen) ++ Y.drop (W.length + 1 + iLen) =
        W ++ (iLen :: I.take iLen) ++ rest.drop (iLen + 1) := by
      have hYd : Y.drop (W.length + 1 + iLen) = rest.drop (iLen + 1) := by
        rw [show W.length + 1 + iLen = W.length + (iLen + 1) by wr_omega, ← List.drop_drop, hY,
          List.drop_left' rfl]
      rw [hYd, ← hPl, List.take_length, hP]
    sep_run

end MinorDecomp
