module

public import MinorDecomp.Drivers.SmallSocietyRenditionArrays
import Mathlib.Tactic.GCongr

/-!
# Bounds for the raw rendition checker

The input word count bounds the flag count and the size and number of
cell records. Reserve scratch for these bounds before checking the arrays.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

private theorem renditionArraysCost_mono (S : Society) (x y : RenditionWords) (d : ℕ)
    (hf : x.flags ≤ y.flags) (hk : x.cells.length ≤ y.cells.length)
    (hl : (x.cells.flatMap Cell.encode).length ≤ (y.cells.flatMap Cell.encode).length) :
    renditionArraysCost S x d ≤ renditionArraysCost S y d := by
  simp only [renditionArraysCost, mapCheckBudget, mapCheckSpace, renditionMapCheckCost,
    decodedRenditionCost, outerFaceCost, renditionOwnerCost, renditionCellsAndFacesCost,
    packedCellBudget, packedCellCost, renditionCellCost, cellDepthCost, cellCheckSociety,
    depthTestCost, DepthTestData.limit, scanDepthRoundCost, decodedCrookedBudget,
    pathListRoundCost, segmentPairCost, List.length_replicate]
  gcongr

/-- Use the word bound for each independent size in the array checker. -/
def renditionArraysBudget (S : Society) (n d : ℕ) : ℕ :=
  renditionArraysCost S ⟨n, [], [], [], [], 0, List.replicate n ⟨[], [], [], 0⟩, 0⟩ d

private theorem emptyCells_wordLength (n : ℕ) :
    ((List.replicate n (⟨[], [], [], 0⟩ : Cell)).flatMap Cell.encode).length = 4 * n := by
  simp [List.length_flatMap, Cell.encode, encList]
  wr_omega

/-- Reserving room for longer candidates only increases the credit budget. -/
theorem renditionArraysBudget_mono (S : Society) {n m d : ℕ} (h : n ≤ m) :
    renditionArraysBudget S n d ≤ renditionArraysBudget S m d := by
  unfold renditionArraysBudget
  apply renditionArraysCost_mono
  · exact h
  · simpa using h
  · simp only [emptyCells_wordLength]
    exact Nat.mul_le_mul_left 4 h

/-- All three sizes in the checker fit under the bound from the complete encoding. -/
theorem renditionArraysCost_le (S : Society) (x : RenditionWords) (n d : ℕ)
    (hx : x.WellSized) (h : x.encode.length ≤ n) :
    renditionArraysCost S x d ≤ renditionArraysBudget S n d := by
  let c : Cell := ⟨[], [], [], 0⟩
  let y : RenditionWords := ⟨n, [], [], [], [], 0, List.replicate n c, 0⟩
  have hl : (x.cells.flatMap Cell.encode).length ≤ n := by
    simp only [RenditionWords.encode, List.length_append] at h
    wr_omega
  have hk : x.cells.length ≤ n := (cells_length_le_words x.cells).trans hl
  have hF : x.flags ≤ n := by
    have hx0 := hx.1
    simp only [RenditionWords.encode, List.length_append, hx0] at h
    wr_omega
  have hY : (y.cells.flatMap Cell.encode).length = 4 * n := emptyCells_wordLength n
  apply renditionArraysCost_mono S x y d hF (by simpa [y] using hk)
  rw [hY]
  wr_omega

/-- Bound the reusable map block, society vertex-code array, face array, and cell workspace. -/
def taggedRenditionSpace (S : Society) (n : ℕ) : ℕ :=
  mapCheckSpace n + S.sites.length + (n + 1) + (n + cellDepthSpace S.graph) + 3

end MinorDecomp
