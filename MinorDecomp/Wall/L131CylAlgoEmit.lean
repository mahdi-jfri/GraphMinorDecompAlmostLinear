module

public import MinorDecomp.Wall.L131CylAlgoMath
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Helper Procedures for the Cylinder-Words Driver `l131Cyl` (Piece c-5)

Provides two small verified Word-RAM helpers called by `l131Cyl` (`L131CylAlgo.lean`):

1. `l131PairEncLen` (`l131PairEncLenSpec`, `l131PairEncLen_meets`): scans a `l131PairEnc` list
   (either `encodeCycles (List.ofFn C)` or `Transaction.encode ⟨List.ofFn P⟩`) in `35 * σ + 45`
   steps with zero scratch memory to compute its total word length.
2. `l131ZeroBlock` (`l131ZeroBlockSpec`, `l131ZeroBlock_meets`): zeroes a contiguous
   `Assn.block p n` into `Assn.free p n` in `25 * n + 35` steps.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Procedures and Specifications -/

@[expose] public section

/-- Scan a `l131PairEnc xs` list of `σ = xs.length` `(verts, edges)` items and return its total
word length `(l131PairEnc xs).length`. -/
wram_def l131PairEncLen (pX, σ) {
  pos := 1
  for i in 0 .. σ {
    lv := mem[pX + pos]
    pos := pos + 1 + lv
    le := mem[pX + pos]
    pos := pos + 1 + le
  }
  return pos
}

/-- Step bound for `l131PairEncLen`. -/
def l131PairEncLenCost (σ : ℕ) : ℕ := 35 * σ + 45

/-- Specification of `l131PairEncLen`. -/
def l131PairEncLenSpec (w : ℕ) : Spec (List (List ℕ × List ℕ)) where
  pre := fun xs args =>
    ⨆ pX : ℕ,
      ⌜args = [pX, xs.length] ∧ pX + (l131PairEnc xs).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pX (l131PairEnc xs)
  post := fun xs args ret =>
    ⨆ pX : ℕ,
      ⌜args = [pX, xs.length] ∧ ret = (l131PairEnc xs).length⌝ *
      Assn.list pX (l131PairEnc xs)

/-- Zero `n` consecutive words starting at `p`, returning `0`. -/
wram_def l131ZeroBlock (p, n) {
  for i in 0 .. n {
    mem[p + i] := 0
  }
  return 0
}

/-- Step bound for `l131ZeroBlock`. -/
def l131ZeroBlockCost (n : ℕ) : ℕ := 25 * n + 35

/-- Specification of `l131ZeroBlock`: turns `Assn.block p n` into `Assn.free p n`. -/
def l131ZeroBlockSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⨆ p : ℕ, ⌜args = [p, n] ∧ p + n < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.block p n
  post := fun n args ret =>
    ⨆ p : ℕ, ⌜args = [p, n] ∧ ret = 0⌝ * Assn.free p n

end

/-! ## 2. Correctness Proofs -/

/-- `l131PairEncLen` meets `l131PairEncLenSpec`. -/
public theorem l131PairEncLen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131PairEncLen) :
    Meets w p f ((l131PairEncLenSpec w).withCost fun xs _ => l131PairEncLenCost xs.length) := by
  sep_enter xs with hpX hw1
  dsimp only [l131PairEncLenCost]
  sep_step
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pX, xs.length, l131EmitItemStart xs i, i, st.1, st.2],
     i ≤ xs.length,
     25 * (xs.length - i) + 15,
     [Assn.list pX (l131PairEnc xs)]⟩) with st
  · have hi : i < xs.length := by wr_omega
    obtain ⟨hnext, hle, hlv, _, hle_v, _⟩ := l131PairEnc_item_slice xs hi
    sep_step; subst lv; rw [hlv]
    sep_step; subst pos
    sep_step; subst le; rw [hle_v]
    sep_step
  · rw [l131EmitItemStart_full]
    sep_step

private lemma zero_block_step {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (List.replicate i 0 ++ L.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ L.drop (i + 1) := by
  have h1 : (List.replicate i 0 ++ L.drop i).set i 0 =
      List.replicate i 0 ++ (L.drop i).set 0 0 := by
    rw [List.set_append]
    simp
  rw [h1, List.drop_eq_getElem_cons hi, List.set_cons_zero,
      List.replicate_succ', List.append_assoc, List.singleton_append]

/-- `l131ZeroBlock` meets `l131ZeroBlockSpec`. -/
public theorem l131ZeroBlock_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131ZeroBlock) :
    Meets w p f ((l131ZeroBlockSpec w).withCost fun n _ => l131ZeroBlockCost n) := by
  sep_enter n with hp_w hw1
  dsimp only [l131ZeroBlockCost]
  sep_apply (show Assn.block p_1 n = ⨆ L : List ℕ, ⌜L.length = n⌝ * Assn.list p_1 L from rfl)
  have hinit : Assn.list p_1 L = Assn.list p_1 (List.replicate 0 0 ++ L.drop 0) := by simp
  sep_apply hinit
  sep_for (fun i =>
    ⟨[p_1, n, i],
     i ≤ n,
     12 * (n - i) + 15,
     [Assn.list p_1 (List.replicate i 0 ++ L.drop i)]⟩)
  · have hi : i < n := by wr_omega
    have hlen : (List.replicate i 0 ++ L.drop i).length = n := by simp [h]; wr_omega
    have hstep := zero_block_step (L := L) (i := i) (by wr_omega)
    sep_step
  · have hdone : List.replicate n 0 ++ L.drop n = List.replicate n 0 := by simp [h]
    rw [hdone]
    sep_apply (show Assn.list p_1 (List.replicate n 0) = Assn.free p_1 n from rfl)
    sep_step

end MinorDecomp.Wall
