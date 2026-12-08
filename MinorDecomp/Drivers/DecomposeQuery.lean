module

public import MinorDecomp.Drivers.UnrootedTest
import MinorDecomp.Drivers.Contracts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the target and graph from the driver input

The input of Theorem 2.1 begins with the target graph. Its edge count gives
the position of the second graph. The procedure uses that position to test
for the target before any component separation.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- First step of Decompose, reading the target length from the input header. -/
wram_def decomposeQuery (testP : ℕ) (input, h) {
  m := mem[input + 1]
  len := 2 + m + m
  g := input + len
  v := testP(input, len, g, h)
  return v
}

/-- The first query of Theorem 2.1 on the actual concatenated input words. -/
def decomposeQuerySpec (w : ℕ) (T : ℕ × ℕ → ℕ → ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, r) args => ⨆ (a : ℕ) (h : ℕ),
    let rows := (encodeConcreteRows [unrootedRow H]).length
    let budget := T (0, H.n) (G.size + rows)
    ⌜args = [a, h] ∧ H.IsSimple ∧ G.IsSimple ∧ 2 < 2 ^ w ∧
      a + (H.encode ++ G.encode).length < 2 ^ w ∧ h + rows + budget + r < 2 ^ w⌝ *
    Assn.list a (H.encode ++ G.encode) * Assn.free h (rows + (budget + r)) *
    $ ((budget + 17 * H.encode.length + 150 : ℕ) : ℤ)
  post := fun (H, G, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, h]⌝ *
    (testUnrootedSpec w T).post (H, G, r) [a, H.encode.length, a + H.encode.length, h] v

/-- The driver locates both graphs and calls the unrooted request with
constant overhead beyond the query preparation. -/
theorem decomposeQuery_meets {w : ℕ} {p : Program} {f testP : ℕ}
    {T : ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (decomposeQuery testP))
    (htest : Meets w p testP (testUnrootedSpec w T)) :
    Meets w p f (decomposeQuerySpec w T) := by
  sep_enter ⟨H, G, r⟩ with hH hG hw ha hh
  have henc : H.encode.length = 2 + H.m + H.m := by
    rw [graph_encode_length]
    wr_omega
  have hm : 1 < H.encode.length := by wr_omega
  have hget : H.encode[1]'hm = H.m := rfl
  have hboth : (H.encode ++ G.encode).length = H.encode.length + G.encode.length :=
    List.length_append
  have hfitH : a + H.encode.length < 2 ^ w := by wr_omega
  have hfitG : a + H.encode.length + G.encode.length < 2 ^ w := by wr_omega
  have hw' : 1 < 2 ^ w := by wr_omega
  sep_apply Assn.list_append a H.encode G.encode
  sep_step
  have hval : m = H.m := hm_1.trans hget
  rw [hval]
  sep_step
  have hLen : len = H.encode.length := hlen.trans henc.symm
  rw [hLen]
  sep_step
  rw [hg]
  sep_step from (H, G, r)
  have hvfit : v < 2 ^ w := by wr_omega
  sep_run

end MinorDecomp
