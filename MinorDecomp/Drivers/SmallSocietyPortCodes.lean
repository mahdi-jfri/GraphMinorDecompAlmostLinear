module

public import MinorDecomp.Drivers.SmallSocietyFaceOrder
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts

/-!
# Packing terminals for a face-order check

The flag table uses zero for no label. Write the label codes of a list of
terminals into the scratch array used by the face-order check.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Convert the vertex IDs to the nonzero words used in the flag label table. -/
wram_def writePortCodes (a, b, n) {
  for i in 0 .. n {
    mem[b + i] := mem[a + i] + 1
  }
  return 0
}

/-- A checked terminal list fits together with the increment required by `labCode`. -/
def writePortCodesSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ ys.length = xs.length ∧ a + xs.length < 2 ^ w ∧
      b + xs.length < 2 ^ w ∧ 1 < 2 ^ w ∧ (∀ x ∈ xs, x + 1 < 2 ^ w)⌝ *
    Assn.list a xs * Assn.list b ys * $ ((40 * xs.length + 40 : ℕ) : ℤ)
  post := fun (xs, _) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ r = 0⌝ *
    Assn.list a xs * Assn.list b (xs.map (· + 1))

/-- Incrementing the terminals preserves their order and leaves the original list intact. -/
theorem writePortCodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writePortCodes) : Meets w p f (writePortCodesSpec w) := by
  sep_enter ⟨xs, ys⟩ with hLen ha hb hw hFit
  sep_for (fun i =>
    ⟨[a, b, xs.length, i], i ≤ xs.length, 25 * (xs.length - i) + 5,
      [Assn.list a xs, Assn.list b (((xs.map (· + 1)).take i) ++ ys.drop i)]⟩)
  · have hword := hFit xs[i] (List.getElem_mem hhi)
    have hArr : ((xs.map (· + 1)).take i ++ ys.drop i).length = xs.length := by
      rw [List.length_append, List.length_take, List.length_map, Nat.min_eq_left (by wr_omega),
        List.length_drop, hLen]
      wr_omega
    sep_run
    exact WordRAM.Std.set_take_append_drop (by simpa) (by simp [hLen]) (by simp)
  · sep_run
    exact WordRAM.Std.take_append_drop_eq (by simp) (by wr_omega)

end MinorDecomp
