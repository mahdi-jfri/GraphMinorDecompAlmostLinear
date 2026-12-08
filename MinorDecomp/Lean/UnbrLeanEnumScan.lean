module

public import MinorDecomp.Lean.UnbrLeanEnumTest
import MinorDecomp.Wram.FastArithHook

/-!
# The search for a forced vertex (for Korhonen, Lemma 15.17)

At a call `(D', R')` of the recursion of Lemma 15.17 (`lem:compwelstrucleanwit`), the proof first
asks whether some `u ∈ D' \ R'` has a neighbour `w ∈ L \ D'`, where `L` is the set of vertices of
degree `< s`. If so it branches on `w` (the branching of the first type), and else it outputs
`(D', R')` and branches on the vertices of `N(D') ∩ L` (the second type). The programs of this file
make this search.

* `wsFindU` looks for a neighbour `w ∉ D'` of degree `< s` of one vertex `u`, and returns
  `w + 1`, or `0` if there is none.
* `wsScan` does this for each vertex of `D' \ R'`.

`wsScan` takes `O(s²)` steps when `|D'| < s` and the vertices of `D'` have degree `< s`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- For `R ⊆ D`, the state of a vertex is `0` exactly when it is not in `D`. -/
lemma wsSt_eq_zero_iff {D R : Finset ℕ} (hRD : R ⊆ D) {v : ℕ} :
    (if v ∈ R then 2 else if v ∈ D then 1 else 0) = 0 ↔ v ∉ D := by
  split_ifs with h1 h2
  · simp only [false_iff, not_not]; exact hRD h1
  · simp only [false_iff, not_not]; exact h2
  · simp only [true_iff]; exact h2

/-- Return `w + 1` for the first neighbour `w` of `u` of state `0` and degree `< s`, or `0` if
there is none. -/
wram_def wsFindU (o, nb, s, st, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    if mem[st + mem[nb + j]] == 0 {
      if mem[o + mem[nb + j] + 1] - mem[o + mem[nb + j]] < s {
        return mem[nb + j] + 1
      }
    }
  }
  return 0
}

/-- `wsFindU` finds a neighbour of `u` outside `D` of degree `< s`, if there is one. -/
def wsFindUSpec : Spec (ℕ × (ℕ → List ℕ) × ℕ × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (n, N, s, D, R, u) args => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ),
    ⌜args = [o, nb, s, st, u] ∧ u < n ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧ R ⊆ D⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n D R)
  post := fun (n, N, s, D, R, u) args r => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ),
    ⌜args = [o, nb, s, st, u] ∧
      (r = 0 → ∀ y ∈ N u, y ∉ D → s ≤ (N y).length) ∧
      (r ≠ 0 → r - 1 ∈ N u ∧ r - 1 ∉ D ∧ (N (r - 1)).length < s)⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n D R)

theorem wsFindU_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wsFindU) :
    Meets w p f (wsFindUSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.2).length + 30) := by
  sep_enter ⟨n, N, s, D, R, u⟩ with hu hNn hRD
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[u]'(by wr_omega) = start N u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[u + 1]'(by wr_omega) = start N u + (N u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have h0 : ∀ y ∈ (N u).take (start N u - start N u), y ∉ D → s ≤ (N y).length := by simp
  sep_for fun j => ⟨[o, nb, s, st, u, start N u, start N u + (N u).length, j],
    start N u ≤ j ∧ ∀ y ∈ (N u).take (j - start N u), y ∉ D → s ≤ (N y).length,
    35 * (start N u + (N u).length - j) + 3,
    [Assn.list o (offsets n N), Assn.list nb (targets n N), Assn.list st (wsSt n D R)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N u + r := ⟨j - start N u, by wr_omega⟩
    have hr : r < (N u).length := by wr_omega
    rw [Nat.add_sub_cancel_left] at hinv_1
    rw [show start N u + r + 1 - start N u = r + 1 by wr_omega]
    have hlt := length_targets n N
    have hsu := start_succ N u
    have hsn := start_mono N (show u + 1 ≤ n by wr_omega)
    have hTg : (targets n N)[start N u + r]'(by wr_omega) = (N u)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr, List.getD_eq_getElem _ _ hr]
    have hy : (N u)[r] < n := hNn u hu _ (List.getElem_mem hr)
    have hY0 : ∀ (h1 : start N u + r < (targets n N).length)
        (h2 : (targets n N)[start N u + r] < (offsets n N).length),
        (offsets n N)[(targets n N)[start N u + r]]'h2 = start N (N u)[r] := by
      intro h1 h2
      rw [← List.getD_eq_getElem _ 0]
      simp only [hTg]
      rw [offsets_getD N (by wr_omega)]
    have hY1 : ∀ (h1 : start N u + r < (targets n N).length)
        (h2 : (targets n N)[start N u + r] + 1 < (offsets n N).length),
        (offsets n N)[(targets n N)[start N u + r] + 1]'h2 =
          start N (N u)[r] + (N (N u)[r]).length := by
      intro h1 h2
      rw [← List.getD_eq_getElem _ 0]
      simp only [hTg]
      rw [offsets_getD N (by wr_omega), start_succ]
    sep_step
    · rw [getElem_wsSt, hTg] at hcond
      have hyD := (wsSt_eq_zero_iff hRD).mp hcond
      sep_step
      · simp only [hY0, hY1] at hcond_1
        sep_step
        sep_apply (adj_eq o nb n N)
        sep_entail
        intro _
        simp only [hTg, Nat.add_sub_cancel]
        exact ⟨List.getElem_mem hr, hyD, by wr_omega⟩
      · simp only [hY0, hY1] at hcond_1
        sep_run
        intro y hy' hyD'
        rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some] at hy'
        rcases List.mem_append.mp hy' with h | h
        · exact hinv_1 y h hyD'
        · rw [List.mem_singleton.mp h]; wr_omega
    · rw [getElem_wsSt, hTg] at hcond
      have hyD : (N u)[r] ∈ D := by
        by_contra h; exact hcond ((wsSt_eq_zero_iff hRD).mpr h)
      sep_run
      intro y hy' hyD'
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some] at hy'
      rcases List.mem_append.mp hy' with h | h
      · exact hinv_1 y h hyD'
      · rw [List.mem_singleton.mp h] at hyD'; exact absurd hyD hyD'
  · rw [show start N u + (N u).length - start N u = (N u).length by wr_omega,
      List.take_length] at hinv_1
    sep_apply (adj_eq o nb n N)
    sep_run

/-- The credits of a turn of a loop over `D` that returns after a call of cost
`45 d + 30` with `d < s`. -/
lemma wsCredit_le {s d a i : ℕ} (hd : d < s) (hi : i < a) :
    (0 : ℤ) ≤ (45 * s + 50) * (a - i) + 3 - 10 - ((45 * d + 30 : ℕ) : ℤ) - 16 := by
  have h1 : (1 : ℤ) ≤ a - i := by wr_omega
  have h2 : (45 * (s : ℤ) + 50) ≤ (45 * s + 50) * (a - i) :=
    le_mul_of_one_le_right (by positivity) h1
  push_cast
  wr_omega

/-- Return `w + 1` for a neighbour `w` of state `0` and degree `< s` of some vertex of state `1`
among the first `a` entries at `dP`, or `0` if there is none. -/
wram_def wsScan (fu : ℕ) (o, nb, s, st, dP, a) {
  r := 0
  for i in 0 .. a {
    if mem[st + mem[dP + i]] == 1 {
      r := fu(o, nb, s, st, mem[dP + i])
      if r == 0 { skip } else { return r }
    }
  }
  return 0
}

/-- `wsScan` finds a vertex `w ∉ D` of degree `< s` adjacent to some `u ∈ D \ R`, if there is
one, for `D` given by the list `Dl`, a prefix of `buf`. -/
def wsScanSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ × List ℕ × Finset ℕ) where
  pre := fun (n, N, s, Dl, buf, R) args => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (dP : ℕ),
    ⌜args = [o, nb, s, st, dP, Dl.length] ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧ (∀ u ∈ Dl, u < n) ∧
      (∀ u ∈ Dl, (N u).length < s) ∧ Dl <+: buf ∧ R ⊆ Dl.toFinset ∧ 2 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list dP buf
  post := fun (n, N, s, Dl, buf, R) args r => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (dP : ℕ),
    ⌜args = [o, nb, s, st, dP, Dl.length] ∧
      (r = 0 → ∀ u ∈ Dl.toFinset \ R, ∀ y ∈ N u, y ∉ Dl.toFinset → s ≤ (N y).length) ∧
      (r ≠ 0 → ∃ u ∈ Dl.toFinset \ R, r - 1 ∈ N u ∧ r - 1 ∉ Dl.toFinset ∧
        (N (r - 1)).length < s)⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list dP buf

theorem wsScan_meets {w : ℕ} {p : Program} {f fu : ℕ} (hp : p.procs[f]? = some (wsScan fu))
    (hfu : Meets w p fu (wsFindUSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.2).length + 30)) :
    Meets w p f ((wsScanSpec w).withCost fun x _ =>
      x.2.2.2.1.length * (45 * x.2.2.1 + 60) + 20) := by
  sep_enter ⟨n, N, s, Dl, buf, R⟩ with hNn hDn hDs hpre hRD hw
  sep_step
  have h0 : ∀ u ∈ Dl.take 0, u ∉ R → ∀ y ∈ N u, y ∉ Dl.toFinset → s ≤ (N y).length := by simp
  have hlen := hpre.length_le
  sep_for fun i => ⟨[o, nb, s, st, dP, Dl.length, 0, i],
    i ≤ Dl.length ∧ ∀ u ∈ Dl.take i, u ∉ R → ∀ y ∈ N u, y ∉ Dl.toFinset → s ≤ (N y).length,
    (45 * s + 50) * (Dl.length - i) + 3,
    [Assn.adj o nb n N, Assn.list st (wsSt n Dl.toFinset R), Assn.list dP buf]⟩
  · have hb : buf[i]'(by wr_omega) = Dl[i] := (hpre.getElem hhi).symm
    have hu : Dl[i] < n := hDn _ (List.getElem_mem hhi)
    have hus : (N Dl[i]).length < s := hDs _ (List.getElem_mem hhi)
    have htk : Dl.take (i + 1) = Dl.take i ++ [Dl[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    sep_step
    · rw [getElem_wsSt, hb] at hcond
      have hC := wsSt_eq_one_iff.mp hcond
      sep_step from (n, N, s, Dl.toFinset, R, Dl[i])
      sep_step
      · sep_run
        intro u hu' huR y hy hyD
        rw [htk] at hu'
        rcases List.mem_append.mp hu' with h' | h'
        · exact hinv_1 u h' huR y hy hyD
        · rw [List.mem_singleton.mp h'] at hy; exact h hcond_1 y hy hyD
      · have hcr := wsCredit_le (s := s) (d := (N Dl[i]).length) hus hhi
        sep_run
        exact fun _ => ⟨Dl[i], hC, h_1 hcond_1⟩
    · rw [getElem_wsSt, hb] at hcond
      have hR : Dl[i] ∈ R := by
        by_contra h
        exact hcond (wsSt_eq_one_iff.mpr (Finset.mem_sdiff.mpr ⟨mem_D_of_mem hhi, h⟩))
      sep_run
      intro u hu' huR y hy hyD
      rw [htk] at hu'
      rcases List.mem_append.mp hu' with h | h
      · exact hinv_1 u h huR y hy hyD
      · rw [List.mem_singleton.mp h] at huR; exact absurd hR huR
  · rw [List.take_length] at hinv_1
    sep_run
    intro _ u hu
    exact hinv_1 u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2

end MinorDecomp
