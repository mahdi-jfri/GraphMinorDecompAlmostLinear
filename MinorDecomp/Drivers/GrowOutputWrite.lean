module

public import MinorDecomp.Drivers.GrowOutputLoop
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the tagged Grow answer

The saved counts locate the streams in the answer. Write the headers
and use the checked copy loop to fill the streams in traversal order.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Serialize the saved Grow forest after its component trees have been joined. -/
wram_def writeGrowOutput (copyP : ℕ) (state, cursor, out) {
  count := mem[state + 1]
  bagLen := mem[state + 3]
  drawLen := mem[state + 4]
  first := mem[state + 5]
  numEdges := count - 1
  bag := out + 2
  edgeHeader := bag + bagLen
  edge := edgeHeader + 1
  drawHeader := edge + numEdges + numEdges
  draw := drawHeader + 1
  mem[out] := 1
  mem[out + 1] := count
  mem[edgeHeader] := numEdges
  mem[drawHeader] := count
  mem[cursor] := bag
  mem[cursor + 1] := edge
  mem[cursor + 2] := draw
  tmp := copyP(first, count, cursor)
  return draw + drawLen - out
}

def writeGrowOutputSpec (w : ℕ) : Spec (List GrowSavedNode) where
  pre := fun xs args => ⨆ (state : ℕ) (cursor : ℕ) (out : ℕ),
    let words := 1 :: (growSavedDecomposition xs).encode
    ⌜args = [state, cursor, out] ∧ 5 < 2 ^ w ∧ state + 5 < 2 ^ w ∧ cursor + 2 < 2 ^ w ∧
      out + words.length < 2 ^ w ∧
      (∀ x ∈ xs, x.address + 5 + (encList x.bag).length < 2 ^ w ∧
        x.drawingAddress + (splitDrawingWords x.drawing).length < 2 ^ w)⌝ *
    growOutputCounters state (growSavedLast (state + 5) xs) (growSavedCounts xs) *
    growSavedPrefix (state + 5) xs * (growSavedLast (state + 5) xs ↦ 0) *
    Assn.free cursor 3 * Assn.free out words.length
  post := fun xs args ret => ⨆ (state : ℕ) (cursor : ℕ) (out : ℕ),
    let words := 1 :: (growSavedDecomposition xs).encode
    ⌜args = [state, cursor, out] ∧ ret = words.length⌝ *
    Assn.list out words * growSavedBlocks xs * Assn.block (state + 1) 5 * Assn.block cursor 3

private theorem outputHeaderAtoms (out : ℕ) (n edgeCount : ℕ) (B E D : List ℕ) :
    Assn.list out ([1, n] ++ B ++ [edgeCount] ++ E ++ [n] ++ D) =
      (out ↦ 1) * (out + 1 ↦ n) * Assn.list (out + 2) B *
      (out + 2 + B.length ↦ edgeCount) * Assn.list (out + 2 + B.length + 1) E *
      (out + 2 + B.length + 1 + E.length ↦ n) *
      Assn.list (out + 2 + B.length + 1 + E.length + 1) D := by
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Assn.list_cons, show out + 1 + 1 = out + 2 by wr_omega, mul_assoc]
  rw [Assn.list_append (out + 2) B, Assn.list_cons, Assn.list_append, Assn.list_cons]

private theorem outputFreeAtoms (out b e d : ℕ) :
    Assn.free out (2 + b + 1 + e + 1 + d) =
      (out ↦ 0) * (out + 1 ↦ 0) * Assn.free (out + 2) b *
      (out + 2 + b ↦ 0) * Assn.free (out + 2 + b + 1) e *
      (out + 2 + b + 1 + e ↦ 0) * Assn.free (out + 2 + b + 1 + e + 1) d := by
  have hn : 2 + b + 1 + e + 1 + d = 1 + (1 + (b + (1 + (e + (1 + d))))) := by wr_omega
  rw [hn]
  simp only [Assn.free_add', show ∀ a, Assn.free a 1 = (a ↦ 0) by intro; simp [Assn.free_succ],
    show out + 1 + 1 = out + 2 by wr_omega, mul_assoc]

/-- Writing the tagged answer costs linear time in the total output length. -/
theorem writeGrowOutput_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (writeGrowOutput copyP))
    (hc : Meets w p copyP ((copyGrowOutputSpec w).withCost fun (xs, _, _, _) _ =>
      17 * ((growBagStream xs).length + (growDrawingStream xs).length) + 200 * xs.length + 40)) :
    Meets w p f ((writeGrowOutputSpec w).withCost fun xs _ =>
      17 * ((growBagStream xs).length + (growDrawingStream xs).length) + 200 * xs.length + 220) := by
  sep_enter xs with hw hstate hcursor hfit hrecords
  let B := growBagStream xs
  let E := growEdgeStream 0 xs
  let D := growDrawingStream xs
  let n := xs.length
  let eCount := n - 1
  let words := 1 :: (growSavedDecomposition xs).encode
  have hE : E.length = eCount + eCount := by
    unfold E
    rw [growEdgeStream_eq, length_edgeCells, growSavedTreeEdges_length]
  have hout : words = [1, n] ++ B ++ [eCount] ++ E ++ [n] ++ D :=
    growSavedDecomposition_words xs
  have hlen : words.length = 2 + B.length + 1 + E.length + 1 + D.length := by
    rw [hout]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hf : out + (2 + B.length + 1 + E.length + 1 + D.length) < 2 ^ w := by
    rw [← hlen]
    exact hfit
  have hb : (growSavedCounts xs).bags = B.length := (growBagStream_length xs).symm
  have hd : (growSavedCounts xs).drawings = D.length := (growDrawingStream_length xs).symm
  have hcounters : growOutputCounters state (growSavedLast (state + 5) xs) (growSavedCounts xs) =
      (state + 1 ↦ n) * (state + 2 ↦ growSavedLast (state + 5) xs) *
      (state + 3 ↦ B.length) * (state + 4 ↦ D.length) := by
    unfold growOutputCounters
    rw [hb, hd]
    rfl
  have hlen' : (growSavedDecomposition xs).encode.length + 1 = _ := hlen
  rw [hlen']
  sep_apply outputFreeAtoms out B.length E.length D.length
  sep_apply (show Assn.free cursor 3 = (cursor ↦ 0) * (cursor + 1 ↦ 0) * (cursor + 2 ↦ 0) by
    simp [Assn.free_succ, mul_assoc])
  sep_apply hcounters
  sep_apply growSavedPrefix_close (state + 5) xs
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hdrawHeaderEq : drawHeader = out + 2 + B.length + 1 + E.length := by
    rw [hE]
    wr_omega
  rw [hedgeHeader, hdrawHeaderEq]
  sep_step
  rw [hdraw]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (cursor_split cursor (out + 2) (out + 2 + B.length + 1)
    (out + 2 + B.length + 1 + E.length + 1)).symm
  sep_step from (xs, out + 2, out + 2 + B.length + 1, out + 2 + B.length + 1 + E.length + 1)
  sep_apply (outputHeaderAtoms out n eCount B E D).symm
  have hst_blk : (state + 1 ↦ n) * (state + 2 ↦ growSavedLast (state + 5) xs) *
      (state + 3 ↦ B.length) * (state + 4 ↦ D.length) * (state + 5 ↦ growSavedHead xs) ≤
      Assn.block (state + 1) 5 := by
    have hlist : (state + 1 ↦ n) * (state + 2 ↦ growSavedLast (state + 5) xs) *
        (state + 3 ↦ B.length) * (state + 4 ↦ D.length) * (state + 5 ↦ growSavedHead xs) =
        Assn.list (state + 1) [n, growSavedLast (state + 5) xs, B.length, D.length, growSavedHead xs] := by
      simp [Assn.list_cons, mul_assoc]
    rw [hlist]
    exact Assn.list_le_block rfl
  sep_apply hst_blk
  rw [← hout]
  sep_run
  dsimp only [D, B, E] at *
  wr_omega

end MinorDecomp
