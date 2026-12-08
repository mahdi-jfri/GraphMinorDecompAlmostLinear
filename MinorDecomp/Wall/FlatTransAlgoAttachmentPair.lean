module

public import MinorDecomp.Wall.FlatTransAlgoAttachmentBlock
public import MinorDecomp.Wall.FlatTransAlgoPairTest
import MinorDecomp.Wram.FastArithHook

/-!
# Reading a terminal pair from the attachment tables

For a wide component in GSW Lemma 7.1, the stored extreme-column
witnesses are available independent terminals on its boundary. This file
verifies reading those two witnesses into a pair buffer. The buffer is then
an input to the singleton-endpoint escape search.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- A wide component's two stored witnesses pass the available-pair test and
both occur in that component's boundary list. -/
theorem flatExtremaRep_available_pair {count : ℕ}
    {labels columns low high lowSite highSite : List ℕ} {rows : ℕ → List ℕ}
    (hrep : FlatExtremaRep count columns.length (flatAllAttachmentTrace labels columns rows count)
      low high lowSite highSite) {c : ℕ} (hc : c < count)
    (hwide : low.getD c 0 + 1 < high.getD c 0) :
    FlatAvailablePair labels columns (lowSite.getD c 0) (highSite.getD c 0) ∧
      lowSite.getD c 0 ∈ rows c ∧ highSite.getD c 0 ∈ rows c := by
  obtain ⟨lo, hi, hind, hl, hh⟩ := flatExtremaRep_wide hrep hc hwide
  have hL := flatAllAttachmentTrace_mem hl
  have hH := flatAllAttachmentTrace_mem hh
  refine ⟨?_, hL.2.1, hH.2.1⟩
  refine ⟨by rw [hL.2.2.1]; wr_omega, by rw [hH.2.2.1]; wr_omega, ?_, ?_, ?_⟩
  · simpa only [hL.2.2.1, Nat.add_sub_cancel] using hL.2.2.2
  · simpa only [hH.2.2.1, Nat.add_sub_cancel] using hH.2.2.2
  · simpa only [hL.2.2.1, hH.2.2.1, Nat.add_sub_cancel, SeqIndep] using hind

/-- Read both terminal witnesses of a selected wide component. -/
wram_def flatReadAttachmentPair (lv, hv, count, c, pair) {
  left := mem[lv + c]
  right := mem[hv + c]
  mem[pair] := left
  mem[pair + 1] := right
  return 0
}

/-- Reading the selected witnesses preserves the tables and writes exactly the
ordered pair used by the escape search. -/
def flatReadAttachmentPairSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (lowSite, highSite, c) args => ⨆ (lv : ℕ) (hv : ℕ) (pair : ℕ),
    ⌜args = [lv, hv, lowSite.length, c, pair] ∧ highSite.length = lowSite.length ∧
      c < lowSite.length ∧ 1 < 2 ^ w⌝ *
    Assn.list lv lowSite * Assn.list hv highSite * Assn.block pair 2
  post := fun (lowSite, highSite, c) args ret => ⨆ (lv : ℕ) (hv : ℕ) (pair : ℕ),
    ⌜args = [lv, hv, lowSite.length, c, pair] ∧ ret = 0⌝ *
    Assn.list lv lowSite * Assn.list hv highSite *
    Assn.list pair [lowSite.getD c 0, highSite.getD c 0]

/-- Extracting the two stored terminals takes at most 40 steps. -/
theorem flatReadAttachmentPair_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some flatReadAttachmentPair) :
    Meets w p f ((flatReadAttachmentPairSpec w).withCost fun _ _ => 40) := by
  sep_enter ⟨lowSite, highSite, c⟩ with hlen hc hw
  have hh : c < highSite.length := by wr_omega
  have hlget := List.getD_eq_getElem lowSite 0 hc
  have hhget := List.getD_eq_getElem highSite 0 hh
  sep_apply Assn.block_succ pair 1
  sep_apply Assn.block_succ (pair + 1) 0
  simp only [Assn.block_zero]
  sep_run
  simp only [hlget, hhget, Assn.list_cons, Assn.list_nil, mul_one]
  sep_entail

/-- Witness extraction has no random instructions. -/
theorem flatReadAttachmentPair_noRand : flatReadAttachmentPair.NoRand := by
  simp [flatReadAttachmentPair, Stmt.NoRand]

end

end MinorDecomp.Wall
