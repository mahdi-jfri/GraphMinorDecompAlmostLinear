/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunBase
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Pointer Tables of a Sphere Peel (`lpRunSpheresPtrs`)

`lpPeelSphere` (call 21) reads the 39 pointers of its tables from three tables in memory. An
opening sphere of stage (e) keeps its tables in slots of `S` words from a base `b`: slot `k`
starts at `b + k * S`. `lpRunSpheresPtrs` writes the three pointer tables into slots `0`, `1`,
`2`: the pointers of the tables of the refined band map and of its cells (arguments), and those
of the slots `3` to `26` (`lpRunSphMapPtrs`, `lpRunSphCellPtrs`, `lpRunSphTrPtrs`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The 16 pointers of the map tables of `lpPeelSphere`: the four tables of the refined map,
then slots `3` to `14`. -/
def lpRunSphMapPtrs (b S pT0 pT1 pT2 pLab : ℕ) : List ℕ :=
  [pT0, pT1, pT2, pLab, b + 3 * S, b + 4 * S, b + 5 * S, b + 6 * S, b + 7 * S, b + 8 * S,
    b + 9 * S, b + 10 * S, b + 11 * S, b + 12 * S, b + 13 * S, b + 14 * S]

/-- The 19 pointers of the cell tables of `lpPeelSphere`: the nine tables of the cells of the
refined band, then slots `15` to `24`. -/
def lpRunSphCellPtrs (b S pFA pFB pPF pPO pVF pVO pEF pEO pCh : ℕ) : List ℕ :=
  [pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, b + 15 * S, b + 16 * S, b + 17 * S, b + 18 * S,
    b + 19 * S, b + 20 * S, b + 21 * S, b + 22 * S, b + 23 * S, b + 24 * S]

/-- The 4 pointers of the trace tables of `lpPeelSphere`: the CSR table of the traces, then slots
`25` and `26`. -/
def lpRunSphTrPtrs (b S pGF pGO : ℕ) : List ℕ := [pGF, pGO, b + 25 * S, b + 26 * S]

/-- Write the three pointer tables of `lpPeelSphere` into slots `0`, `1`, `2`. -/
wram_def lpRunSpheresPtrs
    (b, S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF, pGO) {
  mem[b + 0] := pT0
  mem[b + 1] := pT1
  mem[b + 2] := pT2
  mem[b + 3] := pLab
  mem[b + 4] := b + 3 * S
  mem[b + 5] := b + 4 * S
  mem[b + 6] := b + 5 * S
  mem[b + 7] := b + 6 * S
  mem[b + 8] := b + 7 * S
  mem[b + 9] := b + 8 * S
  mem[b + 10] := b + 9 * S
  mem[b + 11] := b + 10 * S
  mem[b + 12] := b + 11 * S
  mem[b + 13] := b + 12 * S
  mem[b + 14] := b + 13 * S
  mem[b + 15] := b + 14 * S
  c := b + S
  mem[c + 0] := pFA
  mem[c + 1] := pFB
  mem[c + 2] := pPF
  mem[c + 3] := pPO
  mem[c + 4] := pVF
  mem[c + 5] := pVO
  mem[c + 6] := pEF
  mem[c + 7] := pEO
  mem[c + 8] := pCh
  mem[c + 9] := b + 15 * S
  mem[c + 10] := b + 16 * S
  mem[c + 11] := b + 17 * S
  mem[c + 12] := b + 18 * S
  mem[c + 13] := b + 19 * S
  mem[c + 14] := b + 20 * S
  mem[c + 15] := b + 21 * S
  mem[c + 16] := b + 22 * S
  mem[c + 17] := b + 23 * S
  mem[c + 18] := b + 24 * S
  t := b + 2 * S
  mem[t + 0] := pGF
  mem[t + 1] := pGO
  mem[t + 2] := b + 25 * S
  mem[t + 3] := b + 26 * S
  return 0
}

/-- Spec of `lpRunSpheresPtrs`: the input is the slot size `S`. -/
def lpRunSpheresPtrsSpec (w : ℕ) : Spec ℕ where
  pre := fun S args =>
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pFB : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCh : ℕ) (pGF : ℕ) (pGO : ℕ),
      ⌜args = [b, S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF,
          pGO] ∧ 19 ≤ S ∧ b + 27 * S < 2 ^ w ∧ pT0 < 2 ^ w ∧ pT1 < 2 ^ w ∧ pT2 < 2 ^ w ∧
        pLab < 2 ^ w ∧ pFA < 2 ^ w ∧ pFB < 2 ^ w ∧ pPF < 2 ^ w ∧ pPO < 2 ^ w ∧
        pVF < 2 ^ w ∧ pVO < 2 ^ w ∧ pEF < 2 ^ w ∧ pEO < 2 ^ w ∧ pCh < 2 ^ w ∧
        pGF < 2 ^ w ∧ pGO < 2 ^ w⌝ *
      Assn.free b 16 * Assn.free (b + S) 19 * Assn.free (b + 2 * S) 4
  post := fun S args ret =>
    ⨆ (b : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ) (pFB : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCh : ℕ) (pGF : ℕ) (pGO : ℕ),
      ⌜args = [b, S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF,
          pGO] ∧ ret = 0⌝ *
      Assn.list b (lpRunSphMapPtrs b S pT0 pT1 pT2 pLab) *
      Assn.list (b + S) (lpRunSphCellPtrs b S pFA pFB pPF pPO pVF pVO pEF pEO pCh) *
      Assn.list (b + 2 * S) (lpRunSphTrPtrs b S pGF pGO)

/-- Time of `lpRunSpheresPtrs`. -/
def lpRunSpheresPtrsCost : ℕ := 500

end

/-- Four lists of at most six words, one after the other. -/
private theorem lpRunSphPt_join (p : ℕ) (a b c d : List ℕ) (ha : a.length = 6)
    (hb : b.length = 6) (hc : c.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c * Assn.list (p + 18) d =
      Assn.list p (a ++ b ++ c ++ d) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append,
    show p + 18 = p + (a ++ b ++ c).length by simp [ha, hb, hc], ← Assn.list_append]

private theorem lpRunSphPt_join3 (p : ℕ) (a b c : List ℕ) (ha : a.length = 6)
    (hb : b.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c = Assn.list p (a ++ b ++ c) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append]

private theorem lpRunSphPt_free16 (p : ℕ) :
    Assn.free p 16 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0] := by
  rw [lpRunSphPt_join3 p _ _ _ rfl rfl]; rfl

private theorem lpRunSphPt_free19 (p : ℕ) :
    Assn.free p 19 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0, 0] * Assn.list (p + 18) [0] := by
  rw [lpRunSphPt_join p _ _ _ _ rfl rfl rfl]; rfl

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresPtrs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunSpheresPtrs) :
    Meets w p fn ((lpRunSpheresPtrsSpec w).withCost fun _ _ => lpRunSpheresPtrsCost) := by
  sep_enter S with hS hb h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  dsimp only [lpRunSpheresPtrsCost]
  sep_apply (lpRunSphPt_free16 b)
  sep_apply (lpRunSphPt_free19 (b + S))
  sep_apply (show Assn.free (b + 2 * S) 4 = Assn.list (b + 2 * S) [0, 0, 0, 0] from rfl)
  iterate 16 sep_step
  sep_step
  iterate 19 sep_step
  sep_step
  iterate 4 sep_step
  sep_apply (lpRunSphPt_join3 b _ _ _ rfl rfl)
  sep_apply (lpRunSphPt_join (b + S) _ _ _ _ rfl rfl rfl)
  sep_run
  · rfl
  · subst ht
    simp only [lpRunSphTrPtrs, show ∀ k, b + 2 * S + k - (b + 2 * S) = k
      from fun k => by wr_omega]
    rfl

end MinorDecomp
