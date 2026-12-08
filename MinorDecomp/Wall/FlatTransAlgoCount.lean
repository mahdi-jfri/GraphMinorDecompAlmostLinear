module

public import MinorDecomp.Wall.FlatTransAlgoCollect
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Pairwise
import MinorDecomp.Wram.FastArithHook

/-!
# The clean-block count for the flat-transaction program

The deletion branch of `OrthTransData.jump_elim` in GSW Lemma 7.1
(arXiv:2504.02532v1) tests `M + k` disjoint blocks of width `B`. At most `M`
columns are marked, so at least `k` blocks are clean. This file proves that
bound for the actual lists written by the block-marking and collection scans.
The argument charges each dirty block to a marked column in that block, as in
`extract_clean_blocks` in `JumpElim.lean`.
-/

namespace MinorDecomp.Wall

public section

/-- A flag written by `flatMarkBlocks` has the meaning of its corresponding block. -/
theorem flatBlockFlags_getD (marks : List ℕ) (B blocks j : ℕ) (hj : j < blocks) :
    (flatBlockFlags marks B blocks).getD j 0 = flatBlockFlag marks (j * B) B := by
  rw [List.getD_eq_getElem _ _ (by simp [flatBlockFlags]; exact hj)]
  simp [flatBlockFlags]

/-- At least `k` of the first `M + k` fixed-width blocks are returned by the scans
when at most `M` columns are marked. This is the counting step of `jump_elim`. -/
theorem flatCleanStarts_count {marks : List ℕ} {B M k : ℕ} (hB : 1 ≤ B)
    (hw : (M + k) * B ≤ marks.length) (Y : Finset ℕ)
    (hY : Y.card ≤ M)
    (hmarks : ∀ i < marks.length, marks.getD i 0 ≠ 0 ↔ i ∈ Y) :
    k ≤ (flatCleanStartsPrefix (flatBlockFlags marks B (M + k)) B (M + k)).length := by
  classical
  let flags := flatBlockFlags marks B (M + k)
  let clean := (Finset.range (M + k)).filter (fun j => flags.getD j 0 ≠ 0)
  let dirty := Finset.range (M + k) \ clean
  have hdirty : dirty.card ≤ Y.card := by
    have hsub : dirty ⊆ Y.image (fun i => i / B) := by
      intro j hj
      obtain ⟨hjrange, hjnot⟩ := Finset.mem_sdiff.mp hj
      have hjlt : j < M + k := Finset.mem_range.mp hjrange
      have hflag : flags.getD j 0 = 0 := by
        by_contra hn
        exact hjnot (Finset.mem_filter.mpr ⟨hjrange, hn⟩)
      have hnotclean : ¬ ∀ d < B, marks.getD (j * B + d) 0 = 0 := by
        intro hc
        have h := (flatBlockFlag_eq_one_iff marks (j * B) B).mpr hc
        have hg := flatBlockFlags_getD marks B (M + k) j hjlt
        change flags.getD j 0 = _ at hg
        rw [hflag] at hg
        wr_omega
      push Not at hnotclean
      obtain ⟨d, hd, hmark⟩ := hnotclean
      have hi : j * B + d < marks.length := by
        have hm := Nat.mul_le_mul_right B (show j + 1 ≤ M + k by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at hm
        wr_omega
      refine Finset.mem_image.mpr ⟨j * B + d, (hmarks _ hi).mp hmark, ?_⟩
      calc (j * B + d) / B = (B * j + d) / B := by rw [Nat.mul_comm]
        _ = j + d / B := Nat.mul_add_div (by wr_omega) j d
        _ = j := by rw [Nat.div_eq_of_lt hd, Nat.add_zero]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsum : clean.card + dirty.card = M + k := by
    have h := Finset.card_sdiff_add_card_inter (Finset.range (M + k)) clean
    have hclean : clean ⊆ Finset.range (M + k) := Finset.filter_subset _ _
    rw [Finset.inter_eq_right.mpr hclean, Finset.card_range] at h
    change dirty.card + clean.card = M + k at h
    wr_omega
  have hcard : k ≤ clean.card := by wr_omega
  let cleanList := (List.range (M + k)).filter (fun j => flags.getD j 0 != 0)
  have hset : cleanList.toFinset = clean := by
    ext j
    simp [cleanList, clean, List.mem_toFinset, List.mem_range]
  have hnd : cleanList.Nodup := List.nodup_range.filter _
  have hlen : clean.card = cleanList.length := by
    rw [← hset]
    exact List.toFinset_card_of_nodup hnd
  rw [flatCleanStartsPrefix_eq, List.length_map]
  change k ≤ cleanList.length
  wr_omega

/-- Every returned start belongs to a clean block of the fixed partition. -/
theorem flatCleanStarts_mem {marks : List ℕ} {B blocks start : ℕ}
    (hstart : start ∈ flatCleanStartsPrefix (flatBlockFlags marks B blocks) B blocks) :
    ∃ j < blocks, start = j * B ∧ ∀ d < B, marks.getD (start + d) 0 = 0 := by
  rw [flatCleanStartsPrefix_eq] at hstart
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp hstart
  obtain ⟨hjrange, hjflag⟩ := List.mem_filter.mp hj
  have hjlt : j < blocks := List.mem_range.mp hjrange
  have hn : (flatBlockFlags marks B blocks).getD j 0 ≠ 0 := bne_iff_ne.mp hjflag
  rw [flatBlockFlags_getD marks B blocks j hjlt] at hn
  have hle : flatBlockFlag marks (j * B) B ≤ 1 := by
    unfold flatBlockFlag; split <;> wr_omega
  have hone : flatBlockFlag marks (j * B) B = 1 := by wr_omega
  refine ⟨j, hjlt, heq.symm, ?_⟩
  rw [← heq]
  exact (flatBlockFlag_eq_one_iff _ _ _).mp hone

/-- Blocks returned in different positions do not overlap. -/
theorem flatCleanStarts_order (marks : List ℕ) (B blocks : ℕ) :
    (flatCleanStartsPrefix (flatBlockFlags marks B blocks) B blocks).Pairwise
      (fun x y => x + B ≤ y) := by
  rw [flatCleanStartsPrefix_eq, List.pairwise_map]
  apply List.Pairwise.imp (R := fun a b : ℕ => a < b) _
    (List.pairwise_lt_range.filter _)
  intro a b hab
  have hm := Nat.mul_le_mul_right B (show a + 1 ≤ b by wr_omega)
  rwa [Nat.add_mul, Nat.one_mul] at hm

/-- Each returned block lies in the supplied column array. -/
theorem flatCleanStarts_bound {marks : List ℕ} {B blocks : ℕ}
    (hbound : blocks * B ≤ marks.length) {start : ℕ}
    (hstart : start ∈ flatCleanStartsPrefix (flatBlockFlags marks B blocks) B blocks) :
    start + B ≤ marks.length := by
  obtain ⟨j, hj, rfl, _⟩ := flatCleanStarts_mem hstart
  have hm := Nat.mul_le_mul_right B (show j + 1 ≤ blocks by wr_omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  exact hm.trans hbound

end

end MinorDecomp.Wall
