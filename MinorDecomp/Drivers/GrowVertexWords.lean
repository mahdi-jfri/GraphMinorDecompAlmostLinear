module

public import WordRAM.Sep.Layout
public import WordRAM.Sep.CostSpec
import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Restoring vertex words in place

The vertex labels in bags, apices, and the two ends of each edge are
ordinary indices. The lookup pass replaces each index by its parent label
without changing the length of the list or needing a second buffer.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Restore a contiguous list of vertex labels in a Grow output. -/
wram_def restoreGrowVertices (table, a, len) {
  for i in 0 .. len {
    v := mem[a + i]
    mem[a + i] := mem[table + v]
    v := 0
  }
  return 0
}

def restoreGrowVerticesSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (labels, xs) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + xs.length < 2 ^ w ∧ (∀ v ∈ xs, v < labels.length)⌝ *
    Assn.list a labels * Assn.list b xs
  post := fun (labels, xs) args result => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ result = 0⌝ *
    Assn.list a labels * Assn.list b (xs.map fun v => labels.getD v 0)

/-- In-place label restoration takes linear time in the number of vertex words. -/
theorem restoreGrowVertices_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some restoreGrowVertices) :
    Meets w p f ((restoreGrowVerticesSpec w).withCost fun x _ => 45 * x.2.length + 25) := by
  sep_enter ⟨labels, xs⟩ with hw ha hb hidx
  let out := xs.map fun v => labels.getD v 0
  have hlen : out.length = xs.length := by simp [out]
  sep_for fun i => ⟨[a, b, xs.length, i, 0], i ≤ xs.length,
    32 * (xs.length - i) + 10, [Assn.list a labels, Assn.list b (out.take i ++ xs.drop i)]⟩
  · have hsplit : (out.take i).length = i := by simp [List.length_take, hlen, hinv]
    have hsz : (out.take i ++ xs.drop i).length = xs.length := by
      simp only [List.length_append, List.length_drop, hsplit]
      wr_omega
    have hread : (out.take i ++ xs.drop i)[i]'(by wr_omega) = xs[i] := by
      simp only [List.getElem_append_right (by wr_omega : (out.take i).length ≤ i),
        hsplit, Nat.sub_self, List.getElem_drop, Nat.add_zero]
    have hi : i < out.length := by wr_omega
    have hv := hidx _ (List.getElem_mem hhi)
    have hval : out[i] = labels[xs[i]] := by
      change (xs.map (fun v => labels.getD v 0))[i] = _
      rw [List.getElem_map, List.getD_eq_getElem _ _ hv]
    sep_step
    rw [hread] at hv_1
    sep_run
    exact WordRAM.Std.set_take_append_drop hi hlen.le (by simpa [hv_1] using hval)
  · have he : out.take xs.length = out := List.take_of_length_le hlen.le
    rw [he, List.drop_length, List.append_nil]
    sep_run

/-- Restore a list with a count word. A record has one vertex for a bag or
two vertices for an edge. Return the address immediately after the list. -/
wram_def restoreGrowRecords (verticesP : ℕ) (table, a, stride) {
  count := mem[a]
  len := count * stride
  tmp := verticesP(table, a + 1, len)
  return a + 1 + len
}

def restoreGrowRecordsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (labels, xs, count, stride) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, stride] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + 1 + xs.length < 2 ^ w ∧ xs.length = count * stride ∧
      (∀ v ∈ xs, v < labels.length)⌝ *
    Assn.list a labels * Assn.list b (count :: xs)
  post := fun (labels, xs, count, stride) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, stride] ∧ finish = b + 1 + xs.length⌝ *
    Assn.list a labels * Assn.list b (count :: xs.map fun v => labels.getD v 0)

/-- Restoring a counted block takes linear time in its encoded length. -/
theorem restoreGrowRecords_meets {w : ℕ} {p : Program} {f verticesP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowRecords verticesP))
    (hv : p.procs[verticesP]? = some restoreGrowVertices) :
    Meets w p f ((restoreGrowRecordsSpec w).withCost fun x _ => 45 * x.2.1.length + 65) := by
  have hverts := restoreGrowVertices_meets (w := w) hv
  sep_enter ⟨labels, xs, count, stride⟩ with hw ha hb hlen hidx
  sep_apply Assn.list_cons b count xs
  sep_step
  sep_step
  rw [← hlen]
  sep_step from (labels, xs)
  sep_apply (Assn.list_cons b count (xs.map fun v => labels.getD v 0)).symm
  sep_run

end MinorDecomp
