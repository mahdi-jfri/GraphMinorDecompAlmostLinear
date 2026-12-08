module

public import MinorDecomp.Drivers.UnrootedProgram
public import MinorDecomp.Drivers.SkipEncodedLists
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the minor-model answer

A hit in the unrooted query contains branch-vertex lists, branch-tree edge
lists, and joining edge IDs. Copy the first and last parts and put the minor
answer tag in front.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Extract the encoded answer from the original-tree witness returned by
the unrooted request in Theorem 2.1. Return the length of the tagged answer. -/
wram_def writeUnrootedAnswer (skipP copyP : ℕ) (a, out) {
  n := mem[a]
  trees := skipP(a + 1, n)
  t := mem[trees]
  edges := skipP(trees + 1, t)
  m := mem[edges]
  branchLen := trees - a
  edgeLen := m + 1
  mem[out] := 0
  tmp := copyP(a, out + 1, branchLen)
  tmp := copyP(edges, out + 1 + branchLen, edgeLen)
  return 1 + branchLen + edgeLen
}

/-- The output words are exactly the minor-model encoding of Theorem 2.1. -/
def writeUnrootedAnswerSpec (w : ℕ) : Spec RowWitness where
  pre := fun W args => ⨆ (a : ℕ) (out : ℕ),
    let branches := encLists W.branches
    let joins := encList W.joinEdges
    ⌜args = [a, out] ∧ 1 < 2 ^ w ∧ a + W.encode.length < 2 ^ w ∧
      out + 1 + branches.length + joins.length < 2 ^ w⌝ *
    Assn.list a W.encode * (out ↦ 0) *
    Assn.list (out + 1) (List.replicate branches.length 0) *
    Assn.list (out + 1 + branches.length) (List.replicate joins.length 0)
  post := fun W args v => ⨆ (a : ℕ) (out : ℕ),
    let words := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
    ⌜args = [a, out] ∧ v = words.length⌝ * Assn.list a W.encode * Assn.list out words

private theorem encLists_length_lower (xs : List (List ℕ)) :
    xs.length ≤ (encLists xs).length := by
  have h : xs.length ≤ (xs.flatMap encList).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, encList]
      wr_omega
  simp only [encLists, List.length_cons]
  wr_omega

/-- Copying the unrooted answer takes time linear in the witness size. -/
theorem writeUnrootedAnswer_meets {w : ℕ} {p : Program} {f skipP copyP : ℕ}
    (hp : p.procs[f]? = some (writeUnrootedAnswer skipP copyP))
    (hskip : p.procs[skipP]? = some (skipEncodedLists skipP))
    (hc : p.procs[copyP]? = some WordRAM.Std.copy) :
    Meets w p f ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150) := by
  have hscan := skipEncodedLists_meets (w := w) hskip
  have hcopy := WordRAM.Std.copy_meets (w := w) hc
  sep_enter W with hw ha ho
  have henc : W.encode =
      (encLists W.branches ++ encLists W.branchTrees) ++ encList W.joinEdges := rfl
  have hlen : W.encode.length = (encLists W.branches).length +
      (encLists W.branchTrees).length + (encList W.joinEdges).length := by
    rw [henc, List.length_append, List.length_append]
  have hbranches := encLists_length_lower W.branches
  have htrees := encLists_length_lower W.branchTrees
  let b := a + (encLists W.branches).length
  let e := b + (encLists W.branchTrees).length
  let B := encLists W.branches
  let T := encLists W.branchTrees
  let E := encList W.joinEdges
  have hB : B = W.branches.length :: W.branches.flatMap encList := rfl
  have hT : T = W.branchTrees.length :: W.branchTrees.flatMap encList := rfl
  have hBlen : B.length = (W.branches.flatMap encList).length + 1 := rfl
  have hTlen : T.length = (W.branchTrees.flatMap encList).length + 1 := rfl
  rw [henc]
  sep_apply Assn.list_append a (B ++ T) E
  sep_apply Assn.list_append a B T
  have he : a + (B ++ T).length = e := by simp [e, b, B, T, Nat.add_assoc]
  rw [he]
  rw [hB]
  sep_apply Assn.list_cons a W.branches.length _
  sep_step
  sep_step from W.branches
  have htb : trees = b := by
    change trees = a + B.length
    wr_omega
  have hbAddr : a + ((W.branches.flatMap encList).length + 1) = b := rfl
  rw [htb, hbAddr, hT]
  sep_apply Assn.list_cons b W.branchTrees.length _
  have hfitT : b + 1 + (W.branchTrees.flatMap encList).length < 2 ^ w := by
    have hb : b = a + (encLists W.branches).length := rfl
    have htlen : (encLists W.branchTrees).length = (W.branchTrees.flatMap encList).length + 1 :=
      hTlen
    wr_omega
  sep_step
  sep_step from W.branchTrees
  have hee : edges = e := by
    change edges = b + T.length
    wr_omega
  rw [hee]
  have hE : E = W.joinEdges.length :: W.joinEdges := rfl
  rw [hE]
  sep_apply Assn.list_cons e W.joinEdges.length _
  have hBL : b - a = (encLists W.branches).length := by simp [b]
  have hEL : W.joinEdges.length + 1 = (encList W.joinEdges).length := rfl
  sep_step
  sep_step
  sep_step
  sep_step
  rw [hBL, hm, hEL]
  sep_apply (Assn.list_cons a W.branches.length _).symm
  sep_apply (Assn.list_cons e W.joinEdges.length _).symm
  sep_step from (encLists W.branches, List.replicate (encLists W.branches).length 0)
  sep_step from (encList W.joinEdges, List.replicate (encList W.joinEdges).length 0)
  sep_apply (Assn.list_cons b W.branchTrees.length _).symm
  sep_apply (Assn.list_append a B T).symm
  rw [← he]
  sep_apply (Assn.list_append a (B ++ T) E).symm
  sep_apply (Assn.list_append (out + 1) B E).symm
  sep_apply (Assn.list_cons out 0 (B ++ E)).symm
  have hwEq : 0 :: (B ++ E) = 0 :: (MinorModel.mk W.branches W.joinEdges).encode := rfl
  have hvEq : (0 :: (MinorModel.mk W.branches W.joinEdges).encode).length =
      1 + B.length + E.length := by
    rw [← hwEq, List.length_cons, List.length_append]
    wr_omega
  sep_run
  simp only [MinorModel.encode, List.length_append]
  wr_omega

end MinorDecomp
