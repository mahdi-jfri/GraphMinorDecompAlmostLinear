/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSpecs
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic

/-!
# Stage (d): The Source Cell Tables of the Sphere (`lhRunSphPackSrcs`)

The cells of the sphere come from three source tables: the outer cells of the annulus and the
cells of the two rectangles. `lhRunSphereCells` reads, for each source, 11 words: the number of
cells and ten table pointers. `lhRunSphPackSrcs` copies these words from the descriptors of
stages (a) to (c) to `pSrcsBuf`. It then writes four capacities (cells, terminals, vertices and
edges). Each is four times the count of the annulus plus twice the count of each rectangle,
since the eight pieces of the cell collector read the annulus four times and each rectangle
twice. It makes no calls and runs a fixed number of steps.

`lhRunSphPackSrcs_meets` proves the published spec `lhRunSphPackSrcsSpec` with the cost
`lhRunSphPackSrcsCost` (`BandAlgoLetterHandleRunSphereSpecs.lean`). As in
`BandAlgoLetterHandleRunSpherePackLvlIn.lean`, the proof hides the six descriptors behind
variables, so that no side goal of `sep_step` unfolds them.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The 37 free words at `pSrcsBuf` as four lists of zeros: three of 11 words and one of 4. -/
private lemma lhRunSphPackSrcs_free (q : ℕ) :
    Assn.free q 37 = Assn.list q [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
      (Assn.list (q + 11) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
      (Assn.list (q + 22) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (q + 33) [0, 0, 0, 0])) := by
  rw [show (37 : ℕ) = 11 + (11 + (11 + 4)) from rfl, lhRunSph_free_peel q 11,
    lhRunSph_free_peel (q + 11) 11, lhRunSph_free_peel (q + 11 + 11) 11,
    show q + 11 + 11 = q + 22 by wr_omega, show q + 22 + 11 = q + 33 by wr_omega]
  rfl

set_option maxHeartbeats 1000000 in
/-- Verification of `lhRunSphPackSrcs` against its published spec and cost. -/
public theorem lhRunSphPackSrcs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hfn : p.procs[fn]? = some lhRunSphPackSrcs) :
    Meets w p fn ((lhRunSphPackSrcsSpec w).withCost fun _ _ => lhRunSphPackSrcsCost) := by
  sep_enter x with hcr hrc0 hrc1 hfa hf0 hf1 hsb hcN hcP hcV hcE hw1
  have hcrL : (x.pCr.desc x.idx).length = 52 := rfl
  have hrc0L : (x.pRc0.desc (lhRcD x.idx x.st 0)).length = 38 := rfl
  have hrc1L : (x.pRc1.desc (lhRcD x.idx x.st 1)).length = 38 := rfl
  have hfaL : (x.pRf.ann.desc (letterHandleCropDet x.idx).ring.M_out
    (letterHandleCropDet x.idx).ring.outerCells).length = 11 := rfl
  have hf0L : (x.pRf.recA.desc (lhRcD x.idx x.st 0).M_rect
    (lhRcD x.idx x.st 0).rectCells).length = 11 := rfl
  have hf1L : (x.pRf.recB.desc (lhRcD x.idx x.st 1).M_rect
    (lhRcD x.idx x.st 1).rectCells).length = 11 := rfl
  -- Hide the descriptors, so that no side goal below unfolds them.
  generalize hDc : x.pCr.desc x.idx = Dc at *
  generalize hD0 : x.pRc0.desc (lhRcD x.idx x.st 0) = D0 at *
  generalize hD1 : x.pRc1.desc (lhRcD x.idx x.st 1) = D1 at *
  generalize hFa : x.pRf.ann.desc (letterHandleCropDet x.idx).ring.M_out
    (letterHandleCropDet x.idx).ring.outerCells = Fa at *
  generalize hF0 : x.pRf.recA.desc (lhRcD x.idx x.st 0).M_rect
    (lhRcD x.idx x.st 0).rectCells = F0 at *
  generalize hF1 : x.pRf.recB.desc (lhRcD x.idx x.st 1).M_rect
    (lhRcD x.idx x.st 1).rectCells = F1 at *
  have hN : 4 * Dc[9] + 2 * D0[4] + 2 * D1[4] < 2 ^ w := by subst hDc hD0 hD1; exact hcN
  have hP : 4 * Dc[20] + 2 * D0[13] + 2 * D1[13] < 2 ^ w := by subst hDc hD0 hD1; exact hcP
  have hV : 4 * Dc[21] + 2 * D0[14] + 2 * D1[14] < 2 ^ w := by subst hDc hD0 hD1; exact hcV
  have hE : 4 * Dc[22] + 2 * D0[15] + 2 * D1[15] < 2 ^ w := by subst hDc hD0 hD1; exact hcE
  clear hcN hcP hcV hcE
  sep_apply lhRunSphPackSrcs_free pSrcsBuf
  -- The annulus: four counts, then the 11 words of its source tables.
  iterate 4 sep_step
  sep_step; simp only [List.set_cons_zero]
  iterate 10 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- The rectangle of family `0`.
  iterate 4 sep_step
  sep_step; simp only [List.set_cons_zero]
  iterate 10 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- The rectangle of family `1`.
  iterate 4 sep_step
  sep_step; simp only [List.set_cons_zero]
  iterate 10 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- The four capacities.
  iterate 4 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  -- The four lists are the words of the post.
  have hWa : (lhRunSphSrcPtrsA x.pCr x.pRf.ann).words
      (letterHandleCropDet x.idx).ring.outerCells.length =
      [Dc[9], Dc[27], Fa[6], Fa[7], Fa[8], Dc[29], Dc[30], Dc[31], Dc[32], Dc[33], Dc[34]] := by
    subst hDc hFa; rfl
  have hW0 : (lhRunSphSrcPtrsR x.pRc0 x.pRf.recA).words (lhRcD x.idx x.st 0).rectCells.length =
      [D0[4], D0[24], F0[6], F0[7], F0[8], D0[26], D0[27], D0[28], D0[29], D0[30], D0[31]] := by
    subst hD0 hF0; rfl
  have hW1 : (lhRunSphSrcPtrsR x.pRc1 x.pRf.recB).words (lhRcD x.idx x.st 1).rectCells.length =
      [D1[4], D1[24], F1[6], F1[7], F1[8], D1[26], D1[27], D1[28], D1[29], D1[30], D1[31]] := by
    subst hD1 hF1; rfl
  have hWc : [4 * (letterHandleCropDet x.idx).ring.outerCells.length +
        2 * (lhRcD x.idx x.st 0).rectCells.length + 2 * (lhRcD x.idx x.st 1).rectCells.length,
      4 * ((letterHandleCropDet x.idx).ring.outerCells.map Cell.ports).flatten.length +
        2 * ((lhRcD x.idx x.st 0).rectCells.map Cell.ports).flatten.length +
        2 * ((lhRcD x.idx x.st 1).rectCells.map Cell.ports).flatten.length,
      4 * ((letterHandleCropDet x.idx).ring.outerCells.map Cell.verts).flatten.length +
        2 * ((lhRcD x.idx x.st 0).rectCells.map Cell.verts).flatten.length +
        2 * ((lhRcD x.idx x.st 1).rectCells.map Cell.verts).flatten.length,
      4 * ((letterHandleCropDet x.idx).ring.outerCells.map Cell.edges).flatten.length +
        2 * ((lhRcD x.idx x.st 0).rectCells.map Cell.edges).flatten.length +
        2 * ((lhRcD x.idx x.st 1).rectCells.map Cell.edges).flatten.length] =
      [4 * Dc[9] + 2 * D0[4] + 2 * D1[4], 4 * Dc[20] + 2 * D0[13] + 2 * D1[13],
        4 * Dc[21] + 2 * D0[14] + 2 * D1[14], 4 * Dc[22] + 2 * D0[15] + 2 * D1[15]] := by
    subst hDc hD0 hD1; rfl
  rw [← hWa, ← hW0, ← hW1, ← hWc]
  sep_step
  dsimp only [lhRunSphPackSrcsCost]
  wr_omega

end MinorDecomp
