/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoPlanarRunBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Copying One Part of a Word List (`lpRunCyclesFetch`)

Stage (d) of the planar picture program (`lpRunCycles`, call 20) reads cycles and radial paths of
the cylinder, which sit as parts of `encParts` lists. The callees want each list as a table of its
own. `lpRunCyclesFetch` copies part `j` of `encParts ls` into a free buffer, in time linear in the
length of the part. It reads the two part starts from the header and calls `layerCopyOff`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Copy part `j` of the `encParts` list at `pEnc` to `pDst`, and return its length. -/
wram_def lpRunCyclesFetch (copyP : ℕ) (pEnc, j, pDst) {
  a := mem[pEnc + j + 1]
  b := mem[pEnc + j + 2]
  len := b - a
  r := copyP(pEnc, a, pDst, 0, len)
  return len
}

/-- Spec of `lpRunCyclesFetch`: the input is the list of parts `ls` and the index `j`. -/
def lpRunCyclesFetchSpec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun (ls, j) args =>
    ⨆ (pEnc : ℕ) (pDst : ℕ),
      ⌜args = [pEnc, j, pDst] ∧ j < ls.length ∧
        pEnc + (encParts ls).length < 2 ^ w ∧ pDst + (ls.getD j []).length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pEnc (encParts ls) * Assn.free pDst (ls.getD j []).length
  post := fun (ls, j) args ret =>
    ⨆ (pEnc : ℕ) (pDst : ℕ),
      ⌜args = [pEnc, j, pDst] ∧ ret = (ls.getD j []).length⌝ *
      Assn.list pEnc (encParts ls) * Assn.list pDst (ls.getD j [])

/-- Time of `lpRunCyclesFetch`. -/
def lpRunCyclesFetchCost (len : ℕ) : ℕ := 45 * len + 60

end

public theorem lpRunCyclesFetch_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesFetch copyP))
    (hcp : Meets w p copyP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunCyclesFetchSpec w).withCost fun x _ =>
      lpRunCyclesFetchCost (x.1.getD x.2 []).length) := by
  sep_enter ⟨ls, j⟩ with hj hpEnc hpDst hw1
  dsimp only [lpRunCyclesFetchCost]
  have hlen := encParts_length ls
  have hle := partStart_add_le ls hj
  have hlt1 : j + 1 < (encParts ls).length := by wr_omega
  have hlt2 : j + 2 < (encParts ls).length := by wr_omega
  have hs : (encParts ls)[j + 1]'hlt1 = partStart ls j := by
    rw [← List.getD_eq_getElem _ 0 hlt1]
    exact encParts_getD_start ls (Nat.le_of_lt hj)
  have he : (encParts ls)[j + 2]'hlt2 = partStart ls (j + 1) := by
    rw [← List.getD_eq_getElem _ 0 hlt2]
    exact encParts_getD_start ls (Nat.succ_le_of_lt hj)
  have hsub : partStart ls (j + 1) - partStart ls j = (ls.getD j []).length := by
    rw [partStart_succ ls hj]; wr_omega
  have hfree : Assn.free pDst (ls.getD j []).length =
      Assn.list pDst (List.replicate (ls.getD j []).length 0) := by simp [Assn.free]
  have hcopy : (List.replicate (ls.getD j []).length 0).take 0 ++
      ((encParts ls).drop (partStart ls j)).take (ls.getD j []).length ++
      (List.replicate (ls.getD j []).length 0).drop (0 + (ls.getD j []).length) =
      ls.getD j [] := by
    rw [encParts_drop_take ls hj]; simp
  sep_apply hfree
  sep_step; (try subst a); rw [hs]
  sep_step; (try subst b); rw [he]
  sep_step; (try subst len); rw [hsub]
  sep_step from (encParts ls, partStart ls j, (ls.getD j []).length,
    List.replicate (ls.getD j []).length 0, 0)
  rw [hcopy]
  sep_run

end MinorDecomp
