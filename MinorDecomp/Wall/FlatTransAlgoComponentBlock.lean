module

public import MinorDecomp.Wram.ComponentsOff
public import WordRAM.Sep.Layouts
import MinorDecomp.Wram.FastArithHook

/-!
# Reclaiming a component computation's owned workspace

The repeated component searches in GSW Lemma 7.1 reuse one
contiguous workspace. Its component labels, boundary arrays, unused tails,
and BFS work cells cover that entire region. This file forgets their values
and joins their ownership into one block for the verified reset procedure.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

public section

/-- The native component output and its BFS work cells occupy one complete
contiguous block, with no ownership lost between the boundary-array prefixes. -/
theorem flatCompOff_memory_block {G : Graph} {X : Set ℕ} {c : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hO : IsCompOff G X c L N)
    (hstart : start N c ≤ G.m + G.m) (h : ℕ) :
    Assn.list h L *
      Assn.adj (h + G.n) (h + G.n + G.n + 1) c N *
      Assn.block (h + G.n + (c + 1)) (G.n - c) *
      Assn.block (h + G.n + G.n + 1 + start N c) (G.m + G.m - start N c) *
      Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) ≤
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) * Assn.gc := by
  have hc : c ≤ G.n := hO.2.1
  sep_apply (Assn.list_le_block (a := h) hO.1)
  sep_apply (adj_eq (h + G.n) (h + G.n + G.n + 1) c N).symm
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  sep_apply (Assn.list_le_block (a := h + G.n) (length_offsets c N))
  sep_apply (Assn.list_le_block (a := h + G.n + G.n + 1) (length_targets c N))
  have hoff : Assn.block (h + G.n) (c + 1) *
      Assn.block (h + G.n + (c + 1)) (G.n - c) = Assn.block (h + G.n) (G.n + 1) := by
    rw [← Assn.block_add]
    congr 1
    wr_omega
  have hnb : Assn.block (h + G.n + G.n + 1) (start N c) *
      Assn.block (h + G.n + G.n + 1 + start N c) (G.m + G.m - start N c) =
      Assn.block (h + G.n + G.n + 1) (G.m + G.m) := by
    rw [← Assn.block_add, Nat.add_sub_of_le hstart]
  sep_apply hoff
  sep_apply hnb
  have hjoin : Assn.block h G.n * Assn.block (h + G.n) (G.n + 1) *
      Assn.block (h + G.n + G.n + 1) (G.m + G.m) *
      Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) =
      Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) := by
    rw [← Assn.block_add,
      show h + G.n + G.n + 1 = h + (G.n + (G.n + 1)) by wr_omega,
      ← Assn.block_add,
      show h + (G.n + (G.n + 1)) + (G.m + G.m) =
        h + (G.n + (G.n + 1) + (G.m + G.m)) by wr_omega,
      ← Assn.block_add]
    congr 1
    wr_omega
  sep_apply hjoin
  sep_entail

end

end MinorDecomp.Wall
