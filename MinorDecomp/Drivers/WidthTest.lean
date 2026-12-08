module

public import MinorDecomp.Drivers.WidthScanTree
public import MinorDecomp.Lean.Contract
import WordRAM.Syntax
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Width test from a lean tree

Lemma 5.3 first asks for a lean tree of order parameter two above the tested
width. The scan then classifies the result. The procedure keeps the buffer of
the lean call and uses an empty output on a large-treewidth certificate.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- The Word-RAM wrapper for Lemma 5.3. The scan reuses the encoded tree
returned by the lean call, and uses a zero-filled marker array after it. -/
wram_def widthTest (leanP scanP : ℕ) (k, a, len, h) {
  n := mem[a]
  v := leanP(k + 2, a, len, h)
  ptr := mem[h]
  limit := 3 * (k + 1)
  ok := scanP(ptr, v, limit)
  if ok {
    return v + n
  } else {
    mem[h + 1] := 0
    return v + n
  }
}

/-- Budget for Lemma 5.3, including the lean tree, markers, and scan. -/
def widthTestCoefficient (C : ℕ → ℕ) (CE k : ℕ) : ℕ :=
  150 * (C (k + 2) + CE + k + 5)

private theorem width_budget {C : ℕ → ℕ} {CE k : ℕ} (G : Graph) :
    130 * leanBudget (C (k + 2)) CE G + G.n + widthTestBound k + 100 ≤
      widthTestCoefficient C CE k * (G.size + 1) := by
  have hn : G.n + 1 ≤ G.size + 1 := by simp [Graph.size]
  have hm : G.m + 1 ≤ G.size + 1 := by simp [Graph.size, Nat.add_comm]
  have h1 := Nat.mul_le_mul_left (C (k + 2)) hn
  have h2 := Nat.mul_le_mul_left CE hm
  have h3 := Nat.mul_le_mul_left (k + 5) (show 1 ≤ G.size + 1 by wr_omega)
  have h4 := Nat.mul_le_mul_left 1 hn
  simp only [leanBudget, widthTestCoefficient, widthTestBound]
  wr_nlinarith only [h1, h2, h3, h4, Nat.zero_le (C (k + 2) * (G.size + 1)),
    Nat.zero_le (CE * (G.size + 1))]

private theorem widthScan_getN (G : Graph) (h : 0 < G.encode.length) :
    G.encode[0]'h = G.n := rfl

/-- Lemma 5.3, machine entry. The verified linear bag scan is run on the
output of the lean entry, with no change to the encoded input graph. -/
theorem widthTest_meets {w : ℕ} {p : Program} {f leanP scanP : ℕ}
    {C : ℕ → ℕ} {CE : ℕ}
    (hp : p.procs[f]? = some (widthTest leanP scanP))
    (hl : Meets w p leanP (leanSpec w C CE))
    (hs : Meets w p scanP ((scanLeanTreeSpec w).withCost
      fun x _ => 120 * x.2.1.encode.length + 45)) :
    Meets w p f (widthTestSpec w (widthTestCoefficient C CE)) := by
  sep_enter ⟨k, G, r⟩ with hG hk hA hSpace
  let B := leanBudget (C (k + 2)) CE G
  let total := widthTestCoefficient C CE k * (G.size + 1)
  have hbud : 130 * B + G.n + widthTestBound k + 100 ≤ total := width_budget G
  have hspl : total + r = B + (G.n + (total - (B + G.n) + r)) := by wr_omega
  have hw : 1 < 2 ^ w := by wr_omega
  have hlim : widthTestBound k < 2 ^ w := by wr_omega
  have hk2 : k + 2 < 2 ^ w := by unfold widthTestBound at hlim; wr_omega
  have hlen : 0 < G.encode.length := by simp [Graph.encode]
  have hvalid := hG.1
  change h + total + r < 2 ^ w at hSpace
  change SE _ _ _ _ (total : ℤ) _ _ _
  sep_step
  have hn' : n = G.n := hn.trans (widthScan_getN G hlen)
  rw [hn', hspl]
  sep_step from (k + 2, G, G.n + (total - (B + G.n) + r))
  change v ≤ h + B at h_3
  have hspaceScan : v + G.n < 2 ^ w := by wr_omega
  have hencFit : outPtr + D.encode.length < 2 ^ w := by wr_omega
  have hencBudget : D.encode.length ≤ B := by wr_omega
  have hrSplit : total - (B + G.n) + r = r + (total - (B + G.n)) := Nat.add_comm ..
  rw [hrSplit]
  sep_apply Assn.free_add v G.n (r + (total - (B + G.n)))
  sep_apply Assn.free_add' (v + G.n) r (total - (B + G.n))
  sep_step
  sep_step
  sep_step from (G, D, k)
  have hvout : v + G.n ≤ h + total := by wr_omega
  have hitTail : v + G.n - (outPtr + D.encode.length) =
      (v - (outPtr + D.encode.length)) + G.n := by wr_omega
  have missTail : v + G.n - outPtr =
      D.encode.length + (v - (outPtr + D.encode.length)) + G.n := by wr_omega
  have htagBlock : Assn.list v tags ≤ Assn.block v G.n := Assn.list_le_block h_5
  sep_apply htagBlock
  rcases h_6 with ⟨hok, hgood⟩ | ⟨hok, hlarge⟩
  · rw [hok]
    sep_step
    have hadd : outPtr + D.encode.length + (v - (outPtr + D.encode.length)) = v := by wr_omega
    have hmerge : Assn.block (outPtr + D.encode.length) (v + G.n - (outPtr + D.encode.length)) =
        Assn.block (outPtr + D.encode.length) (v - (outPtr + D.encode.length)) * Assn.block v G.n := by
      rw [hitTail, Assn.block_add, hadd]
    sep_apply hmerge.symm
    sep_run
    sep_exists a, h, outPtr, (some D)
    all_goals simp only [widthTestWords]
    all_goals first | wr_omega | sep_entail
  · rw [hok]
    sep_step
    sep_step
    have hDblock : Assn.list outPtr D.encode ≤ Assn.block outPtr D.encode.length :=
      Assn.list_le_block rfl
    sep_apply hDblock
    have hadd : outPtr + (D.encode.length + (v - (outPtr + D.encode.length))) = v := by wr_omega
    have hmerge : Assn.block outPtr (v + G.n - outPtr) =
        Assn.block outPtr D.encode.length *
        Assn.block (outPtr + D.encode.length) (v - (outPtr + D.encode.length)) * Assn.block v G.n := by
      rw [missTail, Assn.block_add outPtr _ G.n, hadd, Assn.block_add]
    sep_apply hmerge.symm
    sep_run
    sep_exists a, h, outPtr, (none : Option TreeDecomp)
    all_goals simp only [widthTestWords, List.length_nil, Nat.add_zero, Assn.list_nil, one_mul]
    all_goals first | wr_omega | sep_entail

end MinorDecomp
