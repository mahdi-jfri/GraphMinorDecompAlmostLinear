module

public import MinorDecomp.Lean.TangleUnbrAlgoViolator
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Selecting a chip from a multiplicity-3 violator

Claim 2 of Korhonen's Lemma 11.4 (arXiv:2411.02658v1, Section 11) takes any two
hyperedges of a returned multiplicity-3 violator. This procedure uses the standard
array-copy procedure to copy the first two. The pair is a valid doubly well-linked
split with boundary at most the rank, by `multViolator_pair_chip`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Copy two edges of a multiplicity violator into the candidate buffer. -/
wram_def connChipViolatorPair (copyP : ℕ) (mP, cP) {
  z := copyP(mP, 0, cP, 0, 2)
  return 2
}

/-- Claim 2 of Lemma 11.4, the multiplicity-violator branch. The source list is
preserved, and the destination holds a pair with the chipping properties. -/
def connChipViolatorPairSpec (w : ℕ) : Spec (HGraph ℕ ℕ × List ℕ × List ℕ) where
  pre := fun (G, mb, dst) args => ⨆ (mP : ℕ) (cP : ℕ),
    ⌜args = [mP, cP] ∧ mb.Nodup ∧ G.IsMultViolator 3 mb.toFinset ∧
      dst.length = 2 ∧ 2 < 2 ^ w⌝ * Assn.list mP mb * Assn.list cP dst
  post := fun (G, mb, _) args r => ⨆ (mP : ℕ) (cP : ℕ),
    let C := (mb.take 2).toFinset
    ⌜args = [mP, cP] ∧ r = 2 ∧ (mb.take 2).Nodup ∧ C.card = 2 ∧
      C ⊆ G.edges ∧ 2 ≤ (G.compl C).card ∧ G.IsDoublyWellLinked C ∧ G.lam C ≤ G.rank⌝ *
      Assn.list mP mb * Assn.list cP (mb.take 2)

/-- The pair selection costs at most 80 steps, independently of every parameter. -/
theorem connChipViolatorPair_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (connChipViolatorPair copyP))
    (hc : Meets w prog copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w prog f ((connChipViolatorPairSpec w).withCost fun _ _ => 80) := by
  sep_enter ⟨G, mb, dst⟩ with hnd hviol hd hw
  have hlen : mb.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact hviol.2.1
  have hpairnd : (mb.take 2).Nodup := hnd.take
  have hpaircard : (mb.take 2).toFinset.card = 2 := by
    rw [List.toFinset_card_of_nodup hpairnd, List.length_take, hlen]
    rfl
  have hsub : (mb.take 2).toFinset ⊆ mb.toFinset := fun e he =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
  obtain ⟨hCE, _, hco, hdwl, hlam⟩ := HGraph.multViolator_pair_chip hviol hsub hpaircard
  sep_step from (mb, dst, 0, 0, 2)
  have hdrop : dst.drop 2 = [] := List.drop_eq_nil_of_le (by wr_omega)
  simp only [List.take_zero, List.drop_zero, List.nil_append, hdrop, List.append_nil]
  sep_run

end MinorDecomp
