module

public import MinorDecomp.Drivers.SmallSocietyDepthTest
import WordRAM.Sep.Tactic

/-!
# The fixed argument record for vortex depth checking

The scan passes one pointer to the candidate test. Its seven words hold
the two input arrays, the graph size, the order, and the scratch address.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Pack seven arguments into the record read by the depth candidate test. -/
wram_def writeDepthContext (info, ea, m, cap, ps, np, order, scratch) {
  mem[info] := ea
  mem[info + 1] := m
  mem[info + 2] := cap
  mem[info + 3] := ps
  mem[info + 4] := np
  mem[info + 5] := order
  mem[info + 6] := scratch
  return 0
}

/-- The output words are exactly the argument record of the candidate test. -/
def writeDepthContextSpec (w : ℕ) : Spec DepthTestData where
  pre := fun x args => ⨆ info : ℕ,
    ⌜args = [info, x.edgesAddr, x.society.graph.m, x.society.graph.n, x.portsAddr,
      x.society.sites.length, x.order, x.scratch] ∧ info + 7 < 2 ^ w⌝ * Assn.block info 7 * $ 70
  post := fun x args r => ⨆ info : ℕ,
    ⌜args = [info, x.edgesAddr, x.society.graph.m, x.society.graph.n, x.portsAddr,
      x.society.sites.length, x.order, x.scratch] ∧ r = 0⌝ * Assn.list info x.fields

private theorem depth_record (xs : List ℕ) (h : xs.length = 7) :
    ∃ y0 y1 y2 y3 y4 y5 y6 : ℕ, xs = [y0, y1, y2, y3, y4, y5, y6] := by
  obtain ⟨a, t1, h0, l1⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, t2, h1, l2⟩ := List.length_eq_succ_iff.mp l1
  obtain ⟨c, t3, h2, l3⟩ := List.length_eq_succ_iff.mp l2
  obtain ⟨d, t4, h3, l4⟩ := List.length_eq_succ_iff.mp l3
  obtain ⟨e, t5, h4, l5⟩ := List.length_eq_succ_iff.mp l4
  obtain ⟨f, t6, h5, l6⟩ := List.length_eq_succ_iff.mp l5
  obtain ⟨g, t7, h6, l7⟩ := List.length_eq_succ_iff.mp l6
  exact ⟨a, b, c, d, e, f, g, by rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6,
    List.length_eq_zero_iff.mp l7]⟩

private theorem depth_rec_array (info y0 y1 y2 y3 y4 y5 y6 : ℕ) :
    Assn.list info [y0, y1, y2, y3, y4, y5, y6] =
      (info ↦ y0) * ((info + 1) ↦ y1) * ((info + 2) ↦ y2) * ((info + 3) ↦ y3) *
      ((info + 4) ↦ y4) * ((info + 5) ↦ y5) * ((info + 6) ↦ y6) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  have h2 : info + 1 + 1 = info + 2 := by wr_omega
  have h3 : info + 2 + 1 = info + 3 := by wr_omega
  have h4 : info + 3 + 1 = info + 4 := by wr_omega
  have h5 : info + 4 + 1 = info + 5 := by wr_omega
  have h6 : info + 5 + 1 = info + 6 := by wr_omega
  rw [h2, h3, h4, h5, h6]
  ac_rfl

/-- Packing the argument record takes constant space and time. -/
theorem writeDepthContext_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeDepthContext) :
    Meets w p f (writeDepthContextSpec w) := by
  sep_enter x with hi
  sep_apply (show Assn.block info 7 = ⨆ xs : List ℕ, ⌜xs.length = 7⌝ * Assn.list info xs from rfl)
  obtain ⟨a, b, c, d, e, f, g, h⟩ := depth_record xs (by assumption)
  subst xs
  sep_apply depth_rec_array info a b c d e f g
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (depthTest_context_layout info x).symm
  sep_run

end MinorDecomp
