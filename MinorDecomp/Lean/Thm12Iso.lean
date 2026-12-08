module

public import MinorDecomp.Lean.Thm12Restrict
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the list of the vertices without edges, as a program

`thIso` writes the list `isoList G` of the vertices of `G` without edges, read from the offsets of
the incidence lists of `G`: a vertex `v` has no edges when `off[v] = off[v + 1]`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The vertices `v < n` with `F v = []`. -/
def isoL (F : ℕ → List ℕ) (n : ℕ) : List ℕ := (List.range n).filter fun v => decide (F v = [])

lemma isoL_succ (F : ℕ → List ℕ) (n : ℕ) :
    isoL F (n + 1) = isoL F n ++ (if F n = [] then [n] else []) := by
  unfold isoL
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : F n = []
  · simp [h]
  · simp [h]

lemma length_isoL_le (F : ℕ → List ℕ) (n : ℕ) : (isoL F n).length ≤ n := by
  unfold isoL
  exact (List.length_filter_le _ _).trans (List.length_range).le

lemma isoL_eq_isoList (G : Graph) : isoL (incNbrList G) G.n = isoList G := rfl

/-- Write the vertices `v < n` with `off[v] = off[v + 1]` at `pI`. Returns their number. -/
wram_def thIso (off, n, pI) {
  q := 0
  for i in 0 .. n {
    a := mem[off + i]
    c := mem[off + i + 1]
    if a < c {
    } else {
      mem[pI + q] := i
      q := q + 1
    }
    a := 0
    c := 0
  }
  return q
}

/-- The spec of `thIso`. -/
def thIsoSpec (w : ℕ) : Spec ((ℕ → List ℕ) × ℕ) where
  pre := fun (F, n) args => ⨆ (off : ℕ) (pI : ℕ),
    ⌜args = [off, n, pI] ∧ off + n + 1 < 2 ^ w ∧ pI + n < 2 ^ w⌝ *
    Assn.list off (offsets n F) * Assn.list pI (List.replicate n 0)
  post := fun (F, n) args r => ⨆ (off : ℕ) (pI : ℕ),
    ⌜args = [off, n, pI] ∧ r = (isoL F n).length⌝ *
    Assn.list off (offsets n F) *
      Assn.list pI (isoL F n ++ List.replicate (n - (isoL F n).length) 0)

set_option maxHeartbeats 2000000 in
theorem thIso_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some thIso) :
    Meets w p f ((thIsoSpec w).withCost fun x _ => 60 * x.2 + 30) := by
  sep_enter ⟨F, n⟩ with hoff hpI
  have hol : (offsets n F).length = n + 1 := length_offsets n F
  sep_apply (show Assn.list pI (List.replicate n 0) =
    Assn.list pI (isoL F 0 ++ List.replicate (n - (isoL F 0).length) 0) by simp [isoL])
  sep_step
  sep_for fun i => ⟨[off, n, pI, (isoL F i).length, i, 0, 0],
    i ≤ n,
    50 * (n - i) + 10,
    [Assn.list off (offsets n F),
      Assn.list pI (isoL F i ++ List.replicate (n - (isoL F i).length) 0)]⟩
  · have hi : i < n := by wr_omega
    have hsucc := isoL_succ F i
    have hle := length_isoL_le F i
    have ho1 : (offsets n F)[i]'(by wr_omega) = start F i := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD F (by wr_omega)]
    have ho2 : (offsets n F)[i + 1]'(by wr_omega) = start F i + (F i).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD F (by wr_omega), start_succ]
    sep_step
    sep_step
    sep_step
    · rw [ha, hc, ho1, ho2] at hcond
      have hne : F i ≠ [] := by
        intro h; rw [h] at hcond; simp at hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), List.append_nil] at hsucc
      rw [← hsucc]
      sep_run
    · rw [ha, hc, ho1, ho2] at hcond
      have he : F i = [] := by
        by_contra h
        have : 0 < (F i).length := List.length_pos_iff.mpr h
        wr_omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true he)] at hsucc
      have hle1 : (isoL F (i + 1)).length ≤ i + 1 := length_isoL_le F (i + 1)
      have hlen : (isoL F i).length < n := by
        rw [hsucc, List.length_append] at hle1; simp at hle1; wr_omega
      sep_step
      sep_step
      rw [gs_wf_write _ _ rfl (by wr_omega), ← hsucc,
        show n - (isoL F i).length - 1 = n - (isoL F (i + 1)).length by
          rw [hsucc, List.length_append]; simp; wr_omega]
      sep_run
  · sep_step

end MinorDecomp
