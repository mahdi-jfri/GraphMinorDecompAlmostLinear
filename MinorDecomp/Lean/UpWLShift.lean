module

public import MinorDecomp.Lean.DownWLPartState
import WordRAM.Std.ListFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Moving the ends of segments

The program of Lemma 9.6 (`pwPart`) lists the ends of its parts from the start of its own segment
(`pwEnds 0`). When Lemma 10.1 runs it on one class `C_i` that starts at place `d` of the array,
`kpShift` adds `d` to these ends, so that they count from the start of the array
(`pwEnds_shift`). It takes `O(cnt + 1)` steps for `cnt` ends.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

lemma pwEnds_shift (d e : ℕ) (Q : List (List ℕ)) :
    (pwEnds e Q).map (· + d) = pwEnds (e + d) Q := by
  induction Q generalizing e with
  | nil => rfl
  | cons C Q ih =>
    simp only [pwEnds_cons, List.map_cons, ih]
    rw [show e + C.length + d = e + d + C.length by wr_omega]

wram_def kpShift (oP, cnt, d) {
  for j in 0 .. cnt {
    x := mem[oP + j]
    mem[oP + j] := x + d
  }
  return 0
}

/-- `kpShift` adds `d` to the first `cnt` entries of the array at `oP`. -/
@[expose] def kpShiftSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (L, cnt, d) args => ⨆ (oP : ℕ),
    ⌜args = [oP, cnt, d] ∧ cnt ≤ L.length ∧ (∀ x ∈ L.take cnt, x + d < 2 ^ w) ∧
      cnt + 1 < 2 ^ w⌝ * Assn.list oP L
  post := fun (L, cnt, d) args v => ⨆ (oP : ℕ),
    ⌜args = [oP, cnt, d] ∧ v = 0⌝ * Assn.list oP ((L.map (· + d)).take cnt ++ L.drop cnt)

theorem kpShift_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some kpShift) :
    Meets w p f ((kpShiftSpec w).withCost fun x _ => 30 * x.2.1 + 20) := by
  sep_enter ⟨L, cnt, d⟩ with hc hx hw
  sep_for (fun j (t : ℕ) => ⟨[oP, cnt, d, j, t], j ≤ cnt, 20 * (cnt - j) + 10,
      [Assn.list oP ((L.map (· + d)).take j ++ L.drop j)]⟩) with t0
  · have hjL : j < L.length := by wr_omega
    have hlen : ((L.map (· + d)).take j ++ L.drop j).length = L.length := by simp; wr_omega
    have hg : ((L.map (· + d)).take j ++ L.drop j)[j]'(by wr_omega) = L[j] := by
      rw [List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left (Nat.le_of_lt hjL)]
    have hmem : L[j] ∈ L.take cnt := List.mem_iff_getElem.mpr ⟨j, by simp; wr_omega, by simp⟩
    have hxw := hx _ hmem
    sep_step
    rw [hg] at hx_1
    subst hx_1
    sep_step
    have hset := set_take_append_drop (P := L.map (· + d)) (Y := L) (i := j) (by simp; wr_omega)
      (by simp) (v := L[j] + d) (by simp)
    rw [hset]
  · sep_run

end MinorDecomp
