/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSpecs
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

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
  -- Abstract postcondition `Q` into 1-node `Q'`.
  refine se_abstract_post fun Q' hQ => ?_
  -- Atoms: [0:pCr, 1:pRc0, 2:pRc1, 3:ann, 4:recA, 5:recB, 6:buf0, 7:buf1, 8:buf2, 9:buf3]
  -- The annulus: only [pCr, ann, buf0] are touched (4 atoms instead of 10!).
  refine se_hide_mask [true, false, false, true, false, false, true, false, false, false]
    fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  iterate 4 sep_step
  sep_step; simp only [List.set_cons_zero]
  iterate 10 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  refine se_unpack_idx 3 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:pCr, 1:ann, 2:buf0, 3:pRc0, 4:pRc1, 5:recA, 6:recB, 7:buf1, 8:buf2, 9:buf3]
  -- The rectangle of family `0`: only [pRc0, recA, buf1] are touched (4 atoms instead of 10!).
  refine se_hide_mask [false, false, false, true, false, true, false, true, false, false]
    fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  iterate 4 sep_step
  sep_step; simp only [List.set_cons_zero]
  iterate 10 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  refine se_unpack_idx 3 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:pRc0, 1:recA, 2:buf1, 3:pCr, 4:ann, 5:buf0, 6:pRc1, 7:recB, 8:buf2, 9:buf3]
  -- The rectangle of family `1`: only [pRc1, recB, buf2] are touched (4 atoms instead of 10!).
  refine se_hide_mask [false, false, false, false, false, false, true, true, true, false]
    fun H3 hH3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3 ⊢
  iterate 4 sep_step
  sep_step; simp only [List.set_cons_zero]
  iterate 10 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  refine se_unpack_idx 3 rfl hH3 ?_; clear hH3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:pRc1, 1:recB, 2:buf2, 3:pRc0, 4:recA, 5:buf1, 6:pCr, 7:ann, 8:buf0, 9:buf3]
  -- The four capacities: only [buf3] is touched (2 atoms instead of 10!).
  refine se_hide_mask [false, false, false, false, false, false, false, false, false, true]
    fun H4 hH4 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH4 ⊢
  iterate 4 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  refine se_unpack_idx 1 rfl hH4 ?_; clear hH4
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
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
  rw [← hWa, ← hW0, ← hW1, ← hWc, hQ]
  sep_step
  dsimp only [lhRunSphPackSrcsCost]
  wr_omega

end MinorDecomp
