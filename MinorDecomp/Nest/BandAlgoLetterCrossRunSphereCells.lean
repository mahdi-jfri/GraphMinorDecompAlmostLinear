/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereCellsStep
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Sphere Cells, Node Mask, and Edge-Cell Table (`BandAlgoLetterCrossRunSphereCells`)

Implements and verifies `lcRunSphereCells` (Stage (d), Call 20): runs four piece-collection steps
(`stepAP`, `stepRP`, `stepAP`, `stepRP`) over `(W1, S1, W2, S2)` to collect all kept sphere cells,
faces, CSR port/vertex/edge arrays, and 10-word chord rows, closes the three CSR offset arrays
with their final sentinels, and computes `lcNodeMaskDet A_sph nG` and `lcEdgeCellTabDet sphCells mG`
(6 calls total, `O(S)` time and `82 * S + 7` words of workspace).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Workspace Layout, Program, and Specification -/

@[expose] public section

/-- Workspace size of `lcRunSphereCells`: `82 * S + 7` words holding `[kc, tp, tv, te]` (4),
`sphNodeMask` (`S`), `sphEdgeCell` (`S`), `sphFace`, `sphNp`, `sphPF`, `sphPO` (`4*S+1`),
`sphVF`, `sphVO` (`4*S+1`), `sphEF`, `sphEO` (`4*S+1`), `sphFA`, `sphFB`, and `sphChord` (`40*S`). -/
def lcRunSphereCellsSpace (S : ℕ) : ℕ := 82 * S + 7

/-- Collect all kept cells from `W1, S1, W2, S2` via four calls to `stepAP`/`stepRP`, close the
three CSR offset sentinels, and build `sphNodeMask` and `sphEdgeCell` (6 calls total). -/
wram_def lcRunSphereCells (stepAP stepRP nodeMaskP edgeCellP : ℕ)
    (pCropDesc, pRectDesc, pRefDesc, pWork, pPasteBuf, nG, mG, S, pCellsBuf) {
  FA := mem[pRefDesc + 14]
  FR := mem[pRefDesc + 15]
  blk := 37 * S + 18
  pB0 := pWork + 33 * S + 15
  pMp0 := pPasteBuf + 18
  pMp1 := pMp0 + FA
  pMp2 := pMp1 + FR
  pMp3 := pMp2 + FA
  r := stepAP(pCropDesc, pRefDesc, pB0 + 21 * S + 8, pMp0, S, pCellsBuf)
  r := stepRP(pRectDesc, pRefDesc, pB0 + blk + 21 * S + 8, pMp1, S, pCellsBuf)
  r := stepAP(pCropDesc, pRefDesc, pB0 + 2 * blk + 21 * S + 8, pMp2, S, pCellsBuf)
  r := stepRP(pRectDesc, pRefDesc, pB0 + 3 * blk + 21 * S + 8, pMp3, S, pCellsBuf)
  kc := mem[pCellsBuf + 0]
  tp := mem[pCellsBuf + 1]
  tv := mem[pCellsBuf + 2]
  te := mem[pCellsBuf + 3]
  mem[pCellsBuf + 14 * S + 4 + kc] := tp
  mem[pCellsBuf + 22 * S + 5 + kc] := tv
  mem[pCellsBuf + 30 * S + 6 + kc] := te
  Fsph := mem[pPasteBuf + 9]
  pSphLb := pPasteBuf + 256 * S + 162
  r := nodeMaskP(pSphLb, Fsph, nG, pCellsBuf + 4)
  r := edgeCellP(pCellsBuf + 26 * S + 6, pCellsBuf + 30 * S + 6, kc, pCellsBuf + S + 4, mG)
  return kc
}

/-- Input of `lcRunSphereCells`. -/
structure LcRunSphereCellsInput where
  outerCells : List Cell
  rectCells : List Cell
  fAsA : List ℕ
  fBsA : List ℕ
  chA : List ℕ
  fAsR : List ℕ
  fBsR : List ℕ
  chR : List ℕ
  side0 : List ℕ
  side1 : List ℕ
  side2 : List ℕ
  side3 : List ℕ
  mp0 : List ℕ
  mp1 : List ℕ
  mp2 : List ℕ
  mp3 : List ℕ
  A_sph : NodeMap
  fOpen : ℕ
  fOut : ℕ
  dCrop : List ℕ
  dRect : List ℕ
  dRef : List ℕ
  FA : ℕ
  FR : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  pFaceA : ℕ
  pPFA : ℕ
  pPOA : ℕ
  pVFA : ℕ
  pVOA : ℕ
  pEFA : ℕ
  pEOA : ℕ
  pFAA : ℕ
  pFBA : ℕ
  pChA : ℕ
  pFaceR : ℕ
  pPFR : ℕ
  pPOR : ℕ
  pVFR : ℕ
  pVOR : ℕ
  pEFR : ℕ
  pEOR : ℕ
  pFAR : ℕ
  pFBR : ℕ
  pChR : ℕ

/-- The combined list of kept `(cell, fA, fB, chordRow10)` records across `W1, S1, W2, S2`. -/
def LcRunSphereCellsInput.outRecs (u : LcRunSphereCellsInput) :
    List (Cell × ℕ × ℕ × List ℕ) :=
  let o1 := lcPieceRecPref [] u.outerCells u.fAsA u.fBsA u.side0 u.mp0 u.chA u.outerCells.length
  let o2 := lcPieceRecPref o1 u.rectCells u.fAsR u.fBsR u.side1 u.mp1 u.chR u.rectCells.length
  let o3 := lcPieceRecPref o2 u.outerCells u.fAsA u.fBsA u.side2 u.mp2 u.chA u.outerCells.length
  lcPieceRecPref o3 u.rectCells u.fAsR u.fBsR u.side3 u.mp3 u.chR u.rectCells.length

/-- Explicit linear cost of `lcRunSphereCells`: `O(S + 1)`. -/
def lcRunSphereCellsCost (S : ℕ) : ℕ := 16000 * S + 7500

/-- Read-only tables read by `lcRunSphereCells`. -/
def lcRunSphereCellsRO (u : LcRunSphereCellsInput)
    (pCropDesc pRectDesc pRefDesc pWork pPasteBuf : ℕ) : Assn :=
  let blk := lcRunChordPieceBlockSpace u.S
  let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
  let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
  let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
  let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
  let psA := u.outerCells.map Cell.ports
  let vsA := u.outerCells.map Cell.verts
  let esA := u.outerCells.map Cell.edges
  let psR := u.rectCells.map Cell.ports
  let vsR := u.rectCells.map Cell.verts
  let esR := u.rectCells.map Cell.edges
  Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
  Assn.list u.pFaceA (u.outerCells.map Cell.face) * Assn.list u.pFAA u.fAsA * Assn.list u.pFBA u.fBsA *
  Assn.list u.pChA u.chA *
  Assn.list u.pPFA psA.flatten * Assn.list u.pPOA (csrListOffs psA) *
  Assn.list u.pVFA vsA.flatten * Assn.list u.pVOA (csrListOffs vsA) *
  Assn.list u.pEFA esA.flatten * Assn.list u.pEOA (csrListOffs esA) *
  Assn.list u.pFaceR (u.rectCells.map Cell.face) * Assn.list u.pFAR u.fAsR * Assn.list u.pFBR u.fBsR *
  Assn.list u.pChR u.chR *
  Assn.list u.pPFR psR.flatten * Assn.list u.pPOR (csrListOffs psR) *
  Assn.list u.pVFR vsR.flatten * Assn.list u.pVOR (csrListOffs vsR) *
  Assn.list u.pEFR esR.flatten * Assn.list u.pEOR (csrListOffs esR) *
  Assn.list b0.pTank u.side0 * Assn.list b1.pTank u.side1 *
  Assn.list b2.pTank u.side2 * Assn.list b3.pTank u.side3 *
  Assn.list (pPasteBuf + lcRunPasteMetaOff) [u.A_sph.F, u.fOpen, u.fOut] *
  Assn.list (pPasteBuf + lcRunPasteMpOff) u.mp0 *
  Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA) u.mp1 *
  Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA + u.FR) u.mp2 *
  Assn.list (pPasteBuf + lcRunPasteMpOff + 2 * u.FA + u.FR) u.mp3 *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph)

/-- Output tables delivered inside `pCellsBuf` by `lcRunSphereCells`. -/
def lcRunSphereCellsOut (u : LcRunSphereCellsInput) (pCellsBuf : ℕ) : Assn :=
  let O := u.outRecs
  let cells := O.map (fun r => r.1)
  let ops := cells.map Cell.ports
  let ovs := cells.map Cell.verts
  let oes := cells.map Cell.edges
  let och := (O.map (·.2.2.2)).flatten
  Assn.list pCellsBuf [cells.length, ops.flatten.length, ovs.flatten.length, oes.flatten.length] *
  Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
  Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet cells u.mG) *
  Assn.list (pCellsBuf + 2 * u.S + 4) (cells.map Cell.face) *
  Assn.list (pCellsBuf + 6 * u.S + 4) (cells.map fun c => c.ports.length) *
  Assn.list (pCellsBuf + 10 * u.S + 4) ops.flatten *
  Assn.list (pCellsBuf + 14 * u.S + 4) (csrListOffs ops) *
  Assn.list (pCellsBuf + 18 * u.S + 5) ovs.flatten *
  Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs ovs) *
  Assn.list (pCellsBuf + 26 * u.S + 6) oes.flatten *
  Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs oes) *
  Assn.list (pCellsBuf + 34 * u.S + 7) (O.map (·.2.1)) *
  Assn.list (pCellsBuf + 38 * u.S + 7) (O.map (·.2.2.1)) *
  Assn.list (pCellsBuf + 42 * u.S + 7) och

/-- Bundled pure preconditions of `lcRunSphereCells`. -/
def LcRunSphereCellsPre (w : ℕ) (u : LcRunSphereCellsInput)
    (pCropDesc pRectDesc pRefDesc pWork pPasteBuf pCellsBuf : ℕ) : Prop :=
  let psA := u.outerCells.map Cell.ports
  let vsA := u.outerCells.map Cell.verts
  let esA := u.outerCells.map Cell.edges
  let psR := u.rectCells.map Cell.ports
  let vsR := u.rectCells.map Cell.verts
  let esR := u.rectCells.map Cell.edges
  u.outerCells.length ≤ u.S ∧ u.rectCells.length ≤ u.S ∧
  psA.flatten.length ≤ u.S ∧ vsA.flatten.length ≤ u.S ∧ esA.flatten.length ≤ u.S ∧
  psR.flatten.length ≤ u.S ∧ vsR.flatten.length ≤ u.S ∧ esR.flatten.length ≤ u.S ∧
  u.FA ≤ u.S ∧ u.FR ≤ u.S ∧ u.nG ≤ u.S ∧ u.mG ≤ u.S ∧ u.A_sph.F ≤ 84 * u.S + 48 ∧
  u.fAsA.length = u.outerCells.length ∧ u.fBsA.length = u.outerCells.length ∧
  u.chA.length = 10 * u.outerCells.length ∧
  u.fAsR.length = u.rectCells.length ∧ u.fBsR.length = u.rectCells.length ∧
  u.chR.length = 10 * u.rectCells.length ∧
  u.side0.length = u.FA ∧ u.side1.length = u.FR ∧
  u.side2.length = u.FA ∧ u.side3.length = u.FR ∧
  u.mp0.length = u.FA ∧ u.mp1.length = u.FR ∧
  u.mp2.length = u.FA ∧ u.mp3.length = u.FR ∧
  (∀ i < u.outerCells.length, u.fAsA.getD i 0 < u.FA ∧ u.fBsA.getD i 0 < u.FA) ∧
  (∀ i < u.outerCells.length, ∀ s, 4 ≤ s → s < 10 → u.chA.getD (10 * i + s) 0 < u.FA) ∧
  (∀ i < u.rectCells.length, u.fAsR.getD i 0 < u.FR ∧ u.fBsR.getD i 0 < u.FR) ∧
  (∀ i < u.rectCells.length, ∀ s, 4 ≤ s → s < 10 → u.chR.getD (10 * i + s) 0 < u.FR) ∧
  u.dCrop.length = 46 ∧ u.dRect.length = 38 ∧ u.dRef.length = 16 ∧
  u.dCrop[7]! = u.pFaceA ∧ u.dCrop[9]! = u.pPFA ∧ u.dCrop[10]! = u.pPOA ∧
  u.dCrop[11]! = u.pVFA ∧ u.dCrop[12]! = u.pVOA ∧ u.dCrop[13]! = u.pEFA ∧ u.dCrop[14]! = u.pEOA ∧
  u.dCrop[35]! = u.outerCells.length ∧
  u.dRect[8]! = u.pFaceR ∧ u.dRect[10]! = u.pPFR ∧ u.dRect[11]! = u.pPOR ∧
  u.dRect[12]! = u.pVFR ∧ u.dRect[13]! = u.pVOR ∧ u.dRect[14]! = u.pEFR ∧ u.dRect[15]! = u.pEOR ∧
  u.dRect[26]! = u.rectCells.length ∧
  u.dRef[4]! = u.pFAA ∧ u.dRef[5]! = u.pFBA ∧ u.dRef[6]! = u.pChA ∧
  u.dRef[11]! = u.pFAR ∧ u.dRef[12]! = u.pFBR ∧ u.dRef[13]! = u.pChR ∧
  u.dRef[14]! = u.FA ∧ u.dRef[15]! = u.FR ∧
  pCropDesc + 46 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧ pRefDesc + 16 < 2 ^ w ∧
  pWork + lcRunChordsWorkSpace u.S < 2 ^ w ∧
  pPasteBuf + lcRunSpherePasteSpace u.S < 2 ^ w ∧
  pCellsBuf + lcRunSphereCellsSpace u.S < 2 ^ w ∧
  u.pFaceA + u.outerCells.length < 2 ^ w ∧ u.pFAA + u.outerCells.length < 2 ^ w ∧
  u.pFBA + u.outerCells.length < 2 ^ w ∧ u.pChA + 10 * u.outerCells.length < 2 ^ w ∧
  u.pPFA + psA.flatten.length < 2 ^ w ∧ u.pPOA + u.outerCells.length + 1 < 2 ^ w ∧
  u.pVFA + vsA.flatten.length < 2 ^ w ∧ u.pVOA + u.outerCells.length + 1 < 2 ^ w ∧
  u.pEFA + esA.flatten.length < 2 ^ w ∧ u.pEOA + u.outerCells.length + 1 < 2 ^ w ∧
  u.pFaceR + u.rectCells.length < 2 ^ w ∧ u.pFAR + u.rectCells.length < 2 ^ w ∧
  u.pFBR + u.rectCells.length < 2 ^ w ∧ u.pChR + 10 * u.rectCells.length < 2 ^ w ∧
  u.pPFR + psR.flatten.length < 2 ^ w ∧ u.pPOR + u.rectCells.length + 1 < 2 ^ w ∧
  u.pVFR + vsR.flatten.length < 2 ^ w ∧ u.pVOR + u.rectCells.length + 1 < 2 ^ w ∧
  u.pEFR + esR.flatten.length < 2 ^ w ∧ u.pEOR + u.rectCells.length + 1 < 2 ^ w ∧
  10 < 2 ^ w

/-- Specification of `lcRunSphereCells`. -/
def lcRunSphereCellsSpec (w : ℕ) : Spec LcRunSphereCellsInput where
  pre := fun u args =>
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pWork : ℕ) (pPasteBuf : ℕ) (pCellsBuf : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pRefDesc, pWork, pPasteBuf, u.nG, u.mG, u.S, pCellsBuf] ∧
        LcRunSphereCellsPre w u pCropDesc pRectDesc pRefDesc pWork pPasteBuf pCellsBuf⌝ *
      lcRunSphereCellsRO u pCropDesc pRectDesc pRefDesc pWork pPasteBuf *
      Assn.free pCellsBuf (lcRunSphereCellsSpace u.S)
  post := fun u args ret =>
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pWork : ℕ) (pPasteBuf : ℕ) (pCellsBuf : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pRefDesc, pWork, pPasteBuf, u.nG, u.mG, u.S, pCellsBuf] ∧
        ret = u.outRecs.length⌝ *
      lcRunSphereCellsRO u pCropDesc pRectDesc pRefDesc pWork pPasteBuf *
      lcRunSphereCellsOut u pCellsBuf

end

/-! ## 2. Record Bounds, Sentinel Lemma & Proof of `lcRunSphereCells_meets` -/

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_shrink {q n cap : ℕ} (h : n ≤ cap) :
    Assn.free q cap ≤ Assn.free q n * Assn.gc := by
  rw [show cap = n + (cap - n) by wr_omega, free_peel]
  exact Assn.mul_le_mul_gc (Assn.noDebt_free _ _)

private lemma list_pad_drop (q : ℕ) (xs : List ℕ) (cap : ℕ) :
    Assn.list q (xs ++ List.replicate (cap - xs.length) 0) ≤ Assn.list q xs * Assn.gc := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_gc (Assn.noDebt_list _ _)

private lemma tab_eq_lab (p : ℕ) (M : NodeMap) :
    Assn.list p (nodeMapLabEnc M) = Assn.list p (tab M.F M.labN) := by
  have h := lcRun_tab_lab_merge p M (cap := M.F) le_rfl
  simpa [Assn.free, Assn.list] using h

private lemma lcOffsPref_set_sentinel (xss : List (List ℕ)) (cap : ℕ) (hcap : xss.length ≤ cap) :
    (lcOffsPref xss ++ List.replicate (cap + 1 - xss.length) 0).set xss.length xss.flatten.length =
      csrListOffs xss ++ List.replicate (cap - xss.length) 0 := by
  rw [glue_set_after (lcOffsPref xss) xss.flatten.length (by wr_omega) (lcOffsPref_length xss).symm,
    ← csrListOffs_eq_lcOffsPref]
  congr 2; wr_omega

private lemma lcPieceRecPref_bounds (O0 : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) (hk : k ≤ cells.length)
    (hO0 : ∀ r ∈ O0, r.2.2.2.length = 10) :
    let O := lcPieceRecPref O0 cells fAs fBs side mp srcCh k
    (∀ r ∈ O, r.2.2.2.length = 10) ∧
    O.length ≤ O0.length + k ∧
    (O.map (fun r => r.1.ports)).flatten.length ≤
      (O0.map (fun r => r.1.ports)).flatten.length + ((cells.take k).map Cell.ports).flatten.length ∧
    (O.map (fun r => r.1.verts)).flatten.length ≤
      (O0.map (fun r => r.1.verts)).flatten.length + ((cells.take k).map Cell.verts).flatten.length ∧
    (O.map (fun r => r.1.edges)).flatten.length ≤
      (O0.map (fun r => r.1.edges)).flatten.length + ((cells.take k).map Cell.edges).flatten.length := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [lcPieceRecPref], by simp [lcPieceRecPref], by simp [lcPieceRecPref],
      by simp [lcPieceRecPref]⟩
    intro r hr; simp only [lcPieceRecPref, List.range_zero, List.filterMap_nil, List.append_nil] at hr
    exact hO0 r hr
  | succ k ih =>
    obtain ⟨h10, hL, hP, hV, hE⟩ := ih (by wr_omega)
    have htk : cells.take (k + 1) = cells.take k ++ [cells[k]'(by wr_omega)] :=
      List.take_succ_eq_append_getElem (by wr_omega)
    have hgd : cells.getD k emptyCell = cells[k]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hstep : lcPieceRecPref O0 cells fAs fBs side mp srcCh (k + 1) =
        lcPieceRecPref O0 cells fAs fBs side mp srcCh k ++
          (match lcPieceCellRec cells fAs fBs side mp srcCh k with | none => [] | some r => [r]) := by
      simp only [lcPieceRecPref, List.range_succ, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, List.append_assoc]
      cases lcPieceCellRec cells fAs fBs side mp srcCh k <;> simp
    dsimp only
    rw [hstep]
    unfold lcPieceCellRec
    split_ifs
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact h10 r hr
        · simp [lcMapChordRowDet]
      · simp only [List.length_append, List.length_singleton]; wr_omega
      · rw [htk]; simp only [List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.length_append, hgd]; wr_omega
      · rw [htk]; simp only [List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.length_append, hgd]; wr_omega
      · rw [htk]; simp only [List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.length_append, hgd]; wr_omega
    · simp only [List.append_nil]
      refine ⟨h10, by wr_omega, ?_, ?_, ?_⟩
      · rw [htk]; simp only [List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.length_append]; wr_omega
      · rw [htk]; simp only [List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.length_append]; wr_omega
      · rw [htk]; simp only [List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.length_append]; wr_omega

private lemma peel_cells_buf_acc (pCellsBuf S : ℕ) :
    Assn.free pCellsBuf (lcRunSphereCellsSpace S) =
      lcRunCellsAccOwn [] S pCellsBuf *
      Assn.free (pCellsBuf + 4) S * Assn.free (pCellsBuf + S + 4) S := by
  have h1 : lcRunSphereCellsSpace S = 4 + (S + (S + (4 * S + (4 * S + (4 * S + ((4 * S + 1) +
      (4 * S + ((4 * S + 1) + (4 * S + ((4 * S + 1) + (4 * S + (4 * S + 40 * S)))))))))))) := by
    unfold lcRunSphereCellsSpace; wr_omega
  rw [h1,
    free_peel pCellsBuf 4,
    free_peel (pCellsBuf + 4) S,
    show pCellsBuf + 4 + S = pCellsBuf + S + 4 by wr_omega,
    free_peel (pCellsBuf + S + 4) S,
    show pCellsBuf + S + 4 + S = pCellsBuf + 2 * S + 4 by wr_omega,
    free_peel (pCellsBuf + 2 * S + 4) (4 * S),
    show pCellsBuf + 2 * S + 4 + 4 * S = pCellsBuf + 6 * S + 4 by wr_omega,
    free_peel (pCellsBuf + 6 * S + 4) (4 * S),
    show pCellsBuf + 6 * S + 4 + 4 * S = pCellsBuf + 10 * S + 4 by wr_omega,
    free_peel (pCellsBuf + 10 * S + 4) (4 * S),
    show pCellsBuf + 10 * S + 4 + 4 * S = pCellsBuf + 14 * S + 4 by wr_omega,
    free_peel (pCellsBuf + 14 * S + 4) (4 * S + 1),
    show pCellsBuf + 14 * S + 4 + (4 * S + 1) = pCellsBuf + 18 * S + 5 by wr_omega,
    free_peel (pCellsBuf + 18 * S + 5) (4 * S),
    show pCellsBuf + 18 * S + 5 + 4 * S = pCellsBuf + 22 * S + 5 by wr_omega,
    free_peel (pCellsBuf + 22 * S + 5) (4 * S + 1),
    show pCellsBuf + 22 * S + 5 + (4 * S + 1) = pCellsBuf + 26 * S + 6 by wr_omega,
    free_peel (pCellsBuf + 26 * S + 6) (4 * S),
    show pCellsBuf + 26 * S + 6 + 4 * S = pCellsBuf + 30 * S + 6 by wr_omega,
    free_peel (pCellsBuf + 30 * S + 6) (4 * S + 1),
    show pCellsBuf + 30 * S + 6 + (4 * S + 1) = pCellsBuf + 34 * S + 7 by wr_omega,
    free_peel (pCellsBuf + 34 * S + 7) (4 * S),
    show pCellsBuf + 34 * S + 7 + 4 * S = pCellsBuf + 38 * S + 7 by wr_omega,
    free_peel (pCellsBuf + 38 * S + 7) (4 * S),
    show pCellsBuf + 38 * S + 7 + 4 * S = pCellsBuf + 42 * S + 7 by wr_omega]
  unfold lcRunCellsAccOwn
  have hnil : lcOffsPref ([] : List (List ℕ)) = [] := by
    have h := lcOffsPref_length ([] : List (List ℕ))
    exact List.eq_nil_of_length_eq_zero h
  simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.sub_zero, List.nil_append, hnil]
  change _ = (Assn.free pCellsBuf 4 * Assn.free _ _ * Assn.free _ _ * Assn.free _ _ * Assn.free _ _ *
    Assn.free _ _ * Assn.free _ _ * Assn.free _ _ * Assn.free _ _ * Assn.free _ _ * Assn.free _ _ *
    Assn.free _ _) * _ * _
  ac_rfl

private lemma cells_ro_step_split (u : LcRunSphereCellsInput)
    (pCropDesc pRectDesc pRefDesc pWork pPasteBuf : ℕ) :
    lcRunSphereCellsRO u pCropDesc pRectDesc pRefDesc pWork pPasteBuf =
      Assn.list pRefDesc u.dRef *
      lcSepBox (Assn.list pCropDesc u.dCrop *
        Assn.list u.pFaceA (u.outerCells.map Cell.face) * Assn.list u.pFAA u.fAsA * Assn.list u.pFBA u.fBsA *
        Assn.list u.pChA u.chA *
        Assn.list u.pPFA (u.outerCells.map Cell.ports).flatten *
        Assn.list u.pPOA (csrListOffs (u.outerCells.map Cell.ports)) *
        Assn.list u.pVFA (u.outerCells.map Cell.verts).flatten *
        Assn.list u.pVOA (csrListOffs (u.outerCells.map Cell.verts)) *
        Assn.list u.pEFA (u.outerCells.map Cell.edges).flatten *
        Assn.list u.pEOA (csrListOffs (u.outerCells.map Cell.edges))) *
      lcSepBox (Assn.list pRectDesc u.dRect *
        Assn.list u.pFaceR (u.rectCells.map Cell.face) * Assn.list u.pFAR u.fAsR * Assn.list u.pFBR u.fBsR *
        Assn.list u.pChR u.chR *
        Assn.list u.pPFR (u.rectCells.map Cell.ports).flatten *
        Assn.list u.pPOR (csrListOffs (u.rectCells.map Cell.ports)) *
        Assn.list u.pVFR (u.rectCells.map Cell.verts).flatten *
        Assn.list u.pVOR (csrListOffs (u.rectCells.map Cell.verts)) *
        Assn.list u.pEFR (u.rectCells.map Cell.edges).flatten *
        Assn.list u.pEOR (csrListOffs (u.rectCells.map Cell.edges))) *
      Assn.list (pWork + 33 * u.S + 15 + 21 * u.S + 8) u.side0 *
      Assn.list (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 21 * u.S + 8) u.side1 *
      Assn.list (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 21 * u.S + 8) u.side2 *
      Assn.list (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 21 * u.S + 8) u.side3 *
      Assn.list (pPasteBuf + 9) [u.A_sph.F, u.fOpen, u.fOut] *
      Assn.list (pPasteBuf + 18) u.mp0 *
      Assn.list (pPasteBuf + 18 + u.FA) u.mp1 *
      Assn.list (pPasteBuf + 18 + u.FA + u.FR) u.mp2 *
      Assn.list (pPasteBuf + 18 + u.FA + u.FR + u.FA) u.mp3 *
      Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph) := by
  rw [lcSepBox_eq, lcSepBox_eq]
  unfold lcRunSphereCellsRO lcRunPasteMpOff lcRunPasteMetaOff
  dsimp only [lcRunChordPieceBlockSpace, lcRunChordPieceBufPtrs]
  rw [show pPasteBuf + 18 + 2 * u.FA + u.FR = pPasteBuf + 18 + u.FA + u.FR + u.FA by wr_omega]
  ac_rfl

private lemma pack_stepA_ro (u : LcRunSphereCellsInput) (O : List (Cell × ℕ × ℕ × List ℕ))
    (side mp : List ℕ) (pCropDesc pRefDesc pSide pMp : ℕ) :
    Assn.list pRefDesc u.dRef *
      lcSepBox (Assn.list pCropDesc u.dCrop *
        Assn.list u.pFaceA (u.outerCells.map Cell.face) * Assn.list u.pFAA u.fAsA * Assn.list u.pFBA u.fBsA *
        Assn.list u.pChA u.chA *
        Assn.list u.pPFA (u.outerCells.map Cell.ports).flatten *
        Assn.list u.pPOA (csrListOffs (u.outerCells.map Cell.ports)) *
        Assn.list u.pVFA (u.outerCells.map Cell.verts).flatten *
        Assn.list u.pVOA (csrListOffs (u.outerCells.map Cell.verts)) *
        Assn.list u.pEFA (u.outerCells.map Cell.edges).flatten *
        Assn.list u.pEOA (csrListOffs (u.outerCells.map Cell.edges))) *
      Assn.list pSide side * Assn.list pMp mp =
      lcRunCellsStepRO
        ⟨O, u.outerCells, u.fAsA, u.fBsA, side, mp, u.chA, u.dCrop, u.dRef, u.FA, u.S,
          u.pFaceA, u.pPFA, u.pPOA, u.pVFA, u.pVOA, u.pEFA, u.pEOA, u.pFAA, u.pFBA, u.pChA⟩
        pCropDesc pRefDesc pSide pMp := by
  rw [lcSepBox_eq]; unfold lcRunCellsStepRO; ac_rfl

private lemma pack_stepR_ro (u : LcRunSphereCellsInput) (O : List (Cell × ℕ × ℕ × List ℕ))
    (side mp : List ℕ) (pRectDesc pRefDesc pSide pMp : ℕ) :
    Assn.list pRefDesc u.dRef *
      lcSepBox (Assn.list pRectDesc u.dRect *
        Assn.list u.pFaceR (u.rectCells.map Cell.face) * Assn.list u.pFAR u.fAsR * Assn.list u.pFBR u.fBsR *
        Assn.list u.pChR u.chR *
        Assn.list u.pPFR (u.rectCells.map Cell.ports).flatten *
        Assn.list u.pPOR (csrListOffs (u.rectCells.map Cell.ports)) *
        Assn.list u.pVFR (u.rectCells.map Cell.verts).flatten *
        Assn.list u.pVOR (csrListOffs (u.rectCells.map Cell.verts)) *
        Assn.list u.pEFR (u.rectCells.map Cell.edges).flatten *
        Assn.list u.pEOR (csrListOffs (u.rectCells.map Cell.edges))) *
      Assn.list pSide side * Assn.list pMp mp =
      lcRunCellsStepRO
        ⟨O, u.rectCells, u.fAsR, u.fBsR, side, mp, u.chR, u.dRect, u.dRef, u.FR, u.S,
          u.pFaceR, u.pPFR, u.pPOR, u.pVFR, u.pVOR, u.pEFR, u.pEOR, u.pFAR, u.pFBR, u.pChR⟩
        pRectDesc pRefDesc pSide pMp := by
  rw [lcSepBox_eq]; unfold lcRunCellsStepRO; ac_rfl

private lemma acc_open_for_sentinels (O : List (Cell × ℕ × ℕ × List ℕ)) (S pCellsBuf : ℕ) :
    lcRunCellsAccOwn O S pCellsBuf =
      Assn.list pCellsBuf
        [O.length, (O.map fun r => r.1.ports).flatten.length,
         (O.map fun r => r.1.verts).flatten.length, (O.map fun r => r.1.edges).flatten.length] *
      Assn.list (pCellsBuf + 2 * S + 4) ((O.map fun r => r.1.face) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 6 * S + 4) ((O.map fun r => r.1.ports.length) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 10 * S + 4) ((O.map fun r => r.1.ports).flatten ++ List.replicate (4 * S - (O.map fun r => r.1.ports).flatten.length) 0) *
      Assn.list (pCellsBuf + 14 * S + 4) (lcOffsPref (O.map fun r => r.1.ports) ++ List.replicate (4 * S + 1 - O.length) 0) *
      Assn.list (pCellsBuf + 18 * S + 5) ((O.map fun r => r.1.verts).flatten ++ List.replicate (4 * S - (O.map fun r => r.1.verts).flatten.length) 0) *
      Assn.list (pCellsBuf + 22 * S + 5) (lcOffsPref (O.map fun r => r.1.verts) ++ List.replicate (4 * S + 1 - O.length) 0) *
      Assn.list (pCellsBuf + 26 * S + 6) ((O.map fun r => r.1.edges).flatten ++ List.replicate (4 * S - (O.map fun r => r.1.edges).flatten.length) 0) *
      Assn.list (pCellsBuf + 30 * S + 6) (lcOffsPref (O.map fun r => r.1.edges) ++ List.replicate (4 * S + 1 - O.length) 0) *
      Assn.list (pCellsBuf + 34 * S + 7) ((O.map (·.2.1)) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 38 * S + 7) ((O.map (·.2.2.1)) ++ List.replicate (4 * S - O.length) 0) *
      Assn.list (pCellsBuf + 42 * S + 7) ((O.map (·.2.2.2)).flatten ++ List.replicate (40 * S - (O.map (·.2.2.2)).flatten.length) 0) := rfl

attribute [local irreducible] lcRunSphereCellsRO lcRunSphereCellsOut lcRunCellsAccOwn
  lcRunCellsStepRO lcPieceRecPref lcNodeMaskDet lcEdgeCellTabDet

set_option maxHeartbeats 1600000 in
public theorem lcRunSphereCells_meets {w : ℕ} {p : Program}
    {fn stepAP stepRP nodeMaskP edgeCellP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereCells stepAP stepRP nodeMaskP edgeCellP))
    (hSA : Meets w p stepAP ((lcRunSphereCellsStepASpec w).withCost fun x _ => lcRunCellsStepCost x.S))
    (hSR : Meets w p stepRP ((lcRunSphereCellsStepRSpec w).withCost fun x _ => lcRunCellsStepCost x.S))
    (hNM : Meets w p nodeMaskP ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F))
    (hEC : Meets w p edgeCellP ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length)) :
    Meets w p fn ((lcRunSphereCellsSpec w).withCost fun u _ => lcRunSphereCellsCost u.S) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereCellsCost]
  rcases hPre with ⟨hAL, hRL, hPA, hVA, hEA, hPR, hVR, hER, hFA, hFR, hnG, hmG, hSphF,
    hfAL, hfBL, hchAL, hfARL, hfBRL, hchRL,
    hs0L, hs1L, hs2L, hs3L, hm0L, hm1L, hm2L, hm3L,
    hfABd, hchABd, hfRBd, hchRBd,
    hCrL, hRcL, hRfL,
    hCr7, hCr9, hCr10, hCr11, hCr12, hCr13, hCr14, hCr35,
    hRc8, hRc10, hRc11, hRc12, hRc13, hRc14, hRc15, hRc26,
    hRf4, hRf5, hRf6, hRf11, hRf12, hRf13, hRf14, hRf15,
    hpCr, hpRc, hpRf, hpWk, hpPa, hpCe,
    hpFA1, hpFAA1, hpFBA1, hpChA1, hpPFA1, hpPOA1, hpVFA1, hpVOA1, hpEFA1, hpEOA1,
    hpFR1, hpFAR1, hpFBR1, hpChR1, hpPFR1, hpPOR1, hpVFR1, hpVOR1, hpEFR1, hpEOR1, hw10⟩
  dsimp only [lcRunChordsWorkSpace, lcRunSpherePasteSpace, lcRunSphereCellsSpace] at hpWk hpPa hpCe
  have hw1566 : 1566 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hpPa
  have : 42 < 2 ^ w := lt_trans (by decide) hw1566
  have : 256 < 2 ^ w := lt_trans (by decide) hw1566
  have hRf14' : u.dRef[14]'(by wr_omega) = u.FA := by rw [← getElem!_pos u.dRef 14 (by wr_omega)]; exact hRf14
  have hRf15' : u.dRef[15]'(by wr_omega) = u.FR := by rw [← getElem!_pos u.dRef 15 (by wr_omega)]; exact hRf15
  sep_apply cells_ro_step_split u pCropDesc pRectDesc pRefDesc pWork pPasteBuf
  sep_apply peel_cells_buf_acc pCellsBuf u.S
  -- Read FA, FR and compute piece pointers
  sep_step; rw [hRf14'] at hFA_1; subst FA
  sep_step; rw [hRf15'] at hFR_1; subst FR
  sep_step; subst blk
  sep_step; subst pB0
  sep_step
  sep_step; subst pMp1
  sep_step; subst pMp2
  sep_step; subst pMp3
  -- Prefix bounds for O1, O2, O3, O4
  wr_set O1 := lcPieceRecPref [] u.outerCells u.fAsA u.fBsA u.side0 u.mp0 u.chA u.outerCells.length with hO1_def
  wr_set O2 := lcPieceRecPref O1 u.rectCells u.fAsR u.fBsR u.side1 u.mp1 u.chR u.rectCells.length with hO2_def
  wr_set O3 := lcPieceRecPref O2 u.outerCells u.fAsA u.fBsA u.side2 u.mp2 u.chA u.outerCells.length with hO3_def
  wr_set O4 := lcPieceRecPref O3 u.rectCells u.fAsR u.fBsR u.side3 u.mp3 u.chR u.rectCells.length with hO4_def
  obtain ⟨hO1_10, hO1_L, hO1_P, hO1_V, hO1_E⟩ :=
    lcPieceRecPref_bounds [] u.outerCells u.fAsA u.fBsA u.side0 u.mp0 u.chA u.outerCells.length le_rfl (by simp)
  rw [List.take_length] at hO1_P hO1_V hO1_E
  rw [← hO1_def] at hO1_10 hO1_L hO1_P hO1_V hO1_E
  simp only [List.length_nil, List.map_nil, List.flatten_nil, Nat.zero_add] at hO1_L hO1_P hO1_V hO1_E
  obtain ⟨hO2_10, hO2_L, hO2_P, hO2_V, hO2_E⟩ :=
    lcPieceRecPref_bounds O1 u.rectCells u.fAsR u.fBsR u.side1 u.mp1 u.chR u.rectCells.length le_rfl hO1_10
  rw [List.take_length] at hO2_P hO2_V hO2_E
  rw [← hO2_def] at hO2_10 hO2_L hO2_P hO2_V hO2_E
  obtain ⟨hO3_10, hO3_L, hO3_P, hO3_V, hO3_E⟩ :=
    lcPieceRecPref_bounds O2 u.outerCells u.fAsA u.fBsA u.side2 u.mp2 u.chA u.outerCells.length le_rfl hO2_10
  rw [List.take_length] at hO3_P hO3_V hO3_E
  rw [← hO3_def] at hO3_10 hO3_L hO3_P hO3_V hO3_E
  obtain ⟨hO4_10, hO4_L, hO4_P, hO4_V, hO4_E⟩ :=
    lcPieceRecPref_bounds O3 u.rectCells u.fAsR u.fBsR u.side3 u.mp3 u.chR u.rectCells.length le_rfl hO3_10
  rw [List.take_length] at hO4_P hO4_V hO4_E
  rw [← hO4_def] at hO4_10 hO4_L hO4_P hO4_V hO4_E
  have hw42 : 42 < 2 ^ w := lt_trans (by decide) hw1566
  have hO0_nil : ([] : List (Cell × ℕ × ℕ × List ℕ)).length = 0 := rfl
  -- Call 1 (`W1` on `outerCells`)
  have hCore1 : LcRunCellsStepPreCore w
      ⟨[], u.outerCells, u.fAsA, u.fBsA, u.side0, u.mp0, u.chA, u.dCrop, u.dRef, u.FA, u.S,
        u.pFaceA, u.pPFA, u.pPOA, u.pVFA, u.pVOA, u.pEFA, u.pEOA, u.pFAA, u.pFBA, u.pChA⟩
      pRefDesc (pWork + 33 * u.S + 15 + 21 * u.S + 8) (pPasteBuf + 18) pCellsBuf :=
    ⟨by simp,
     by dsimp only; simp only [List.length_nil, Nat.zero_add]; wr_omega,
     by dsimp only; simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add]; wr_omega,
     by dsimp only; simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add]; wr_omega,
     by dsimp only; simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add]; wr_omega,
     hAL, hPA, hVA, hEA, hFA, hfAL, hfBL, hchAL, hs0L, hm0L, hfABd, hchABd,
     hRfL, hpRf, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hpFA1, hpFAA1, hpFBA1, hpChA1, hpPFA1, hpPOA1, hpVFA1, hpVOA1, hpEFA1, hpEOA1, hw42⟩
  sep_apply pack_stepA_ro u [] u.side0 u.mp0 pCropDesc pRefDesc
    (pWork + 33 * u.S + 15 + 21 * u.S + 8) (pPasteBuf + 18)
  sep_step from (⟨[], u.outerCells, u.fAsA, u.fBsA, u.side0, u.mp0, u.chA, u.dCrop, u.dRef, u.FA, u.S,
    u.pFaceA, u.pPFA, u.pPOA, u.pVFA, u.pVOA, u.pEFA, u.pEOA, u.pFAA, u.pFBA, u.pChA⟩ : LcRunCellsStepInput)
  sep_apply (pack_stepA_ro u [] u.side0 u.mp0 pCropDesc pRefDesc
    (pWork + 33 * u.S + 15 + 21 * u.S + 8) (pPasteBuf + 18)).symm
  -- Call 2 (`S1` on `rectCells`)
  have hCore2 : LcRunCellsStepPreCore w
      ⟨O1, u.rectCells, u.fAsR, u.fBsR, u.side1, u.mp1, u.chR, u.dRect, u.dRef, u.FR, u.S,
        u.pFaceR, u.pPFR, u.pPOR, u.pVFR, u.pVOR, u.pEFR, u.pEOR, u.pFAR, u.pFBR, u.pChR⟩
      pRefDesc (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA) pCellsBuf :=
    ⟨hO1_10, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hRL, hPR, hVR, hER, hFR, hfARL, hfBRL, hchRL, hs1L, hm1L, hfRBd, hchRBd,
     hRfL, hpRf, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hpFR1, hpFAR1, hpFBR1, hpChR1, hpPFR1, hpPOR1, hpVFR1, hpVOR1, hpEFR1, hpEOR1, hw42⟩
  sep_apply pack_stepR_ro u O1 u.side1 u.mp1 pRectDesc pRefDesc
    (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA)
  sep_step from (⟨O1, u.rectCells, u.fAsR, u.fBsR, u.side1, u.mp1, u.chR, u.dRect, u.dRef, u.FR, u.S,
    u.pFaceR, u.pPFR, u.pPOR, u.pVFR, u.pVOR, u.pEFR, u.pEOR, u.pFAR, u.pFBR, u.pChR⟩ : LcRunCellsStepInput)
  sep_apply (pack_stepR_ro u O1 u.side1 u.mp1 pRectDesc pRefDesc
    (pWork + 33 * u.S + 15 + (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA)).symm
  -- Call 3 (`W2` on `outerCells`)
  have hCore3 : LcRunCellsStepPreCore w
      ⟨O2, u.outerCells, u.fAsA, u.fBsA, u.side2, u.mp2, u.chA, u.dCrop, u.dRef, u.FA, u.S,
        u.pFaceA, u.pPFA, u.pPOA, u.pVFA, u.pVOA, u.pEFA, u.pEOA, u.pFAA, u.pFBA, u.pChA⟩
      pRefDesc (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA + u.FR) pCellsBuf :=
    ⟨hO2_10, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hAL, hPA, hVA, hEA, hFA, hfAL, hfBL, hchAL, hs2L, hm2L, hfABd, hchABd,
     hRfL, hpRf, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hpFA1, hpFAA1, hpFBA1, hpChA1, hpPFA1, hpPOA1, hpVFA1, hpVOA1, hpEFA1, hpEOA1, hw42⟩
  sep_apply pack_stepA_ro u O2 u.side2 u.mp2 pCropDesc pRefDesc
    (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA + u.FR)
  sep_step from (⟨O2, u.outerCells, u.fAsA, u.fBsA, u.side2, u.mp2, u.chA, u.dCrop, u.dRef, u.FA, u.S,
    u.pFaceA, u.pPFA, u.pPOA, u.pVFA, u.pVOA, u.pEFA, u.pEOA, u.pFAA, u.pFBA, u.pChA⟩ : LcRunCellsStepInput)
  sep_apply (pack_stepA_ro u O2 u.side2 u.mp2 pCropDesc pRefDesc
    (pWork + 33 * u.S + 15 + 2 * (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA + u.FR)).symm
  -- Call 4 (`S2` on `rectCells`)
  have hCore4 : LcRunCellsStepPreCore w
      ⟨O3, u.rectCells, u.fAsR, u.fBsR, u.side3, u.mp3, u.chR, u.dRect, u.dRef, u.FR, u.S,
        u.pFaceR, u.pPFR, u.pPOR, u.pVFR, u.pVOR, u.pEFR, u.pEOR, u.pFAR, u.pFBR, u.pChR⟩
      pRefDesc (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA + u.FR + u.FA) pCellsBuf :=
    ⟨hO3_10, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hRL, hPR, hVR, hER, hFR, hfARL, hfBRL, hchRL, hs3L, hm3L, hfRBd, hchRBd,
     hRfL, hpRf, by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega,
     hpFR1, hpFAR1, hpFBR1, hpChR1, hpPFR1, hpPOR1, hpVFR1, hpVOR1, hpEFR1, hpEOR1, hw42⟩
  sep_apply pack_stepR_ro u O3 u.side3 u.mp3 pRectDesc pRefDesc
    (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA + u.FR + u.FA)
  sep_step from (⟨O3, u.rectCells, u.fAsR, u.fBsR, u.side3, u.mp3, u.chR, u.dRect, u.dRef, u.FR, u.S,
    u.pFaceR, u.pPFR, u.pPOR, u.pVFR, u.pVOR, u.pEFR, u.pEOR, u.pFAR, u.pFBR, u.pChR⟩ : LcRunCellsStepInput)
  sep_apply (pack_stepR_ro u O3 u.side3 u.mp3 pRectDesc pRefDesc
    (pWork + 33 * u.S + 15 + 3 * (37 * u.S + 18) + 21 * u.S + 8) (pPasteBuf + 18 + u.FA + u.FR + u.FA)).symm
  clear hCore1 hCore2 hCore3 hCore4
  -- Open accumulator, read `[kc, tp, tv, te]`, write 3 CSR sentinels
  have hO4L : O4.length ≤ 4 * u.S := by wr_omega
  have hO4P : (O4.map fun r => r.1.ports).flatten.length ≤ 4 * u.S := by wr_omega
  have hO4V : (O4.map fun r => r.1.verts).flatten.length ≤ 4 * u.S := by wr_omega
  have hO4E : (O4.map fun r => r.1.edges).flatten.length ≤ 4 * u.S := by wr_omega
  clear hO1_10 hO1_L hO1_P hO1_V hO1_E hO2_10 hO2_L hO2_P hO2_V hO2_E
    hO3_10 hO3_L hO3_P hO3_V hO3_E hO0_nil hO4_10 hO4_L hO4_P hO4_V hO4_E
    hCr7 hCr9 hCr10 hCr11 hCr12 hCr13 hCr14 hCr35 hRc8 hRc10 hRc11 hRc12 hRc13 hRc14 hRc15 hRc26
    hRf4 hRf5 hRf6 hRf11 hRf12 hRf13 hRf14 hRf15 hRf14' hRf15'
    hfABd hchABd hfRBd hchRBd hs0L hs1L hs2L hs3L hm0L hm1L hm2L hm3L
  sep_apply acc_open_for_sentinels O4 u.S pCellsBuf
  have hO4_eq : O4 = u.outRecs := rfl
  wr_set cells := O4.map (fun r => r.1)
  have hCellsL : cells.length = O4.length := by simp [cells]
  have hOpsEq : O4.map (fun r => r.1.ports) = cells.map Cell.ports := by simp [cells]
  have hOvsEq : O4.map (fun r => r.1.verts) = cells.map Cell.verts := by simp [cells]
  have hOesEq : O4.map (fun r => r.1.edges) = cells.map Cell.edges := by simp [cells]
  have hCellsEL : (cells.map Cell.edges).flatten.length =
      (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.edges) O4).flatten.length := by rw [← hOesEq]
  sep_step; simp only [List.getElem_cons_zero] at hkc; subst kc
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htp; subst tp
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htv; subst tv
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hte; subst te
  have hSetP := lcOffsPref_set_sentinel (O4.map fun r => r.1.ports) (4 * u.S) (by simp; wr_omega)
  have hSetV := lcOffsPref_set_sentinel (O4.map fun r => r.1.verts) (4 * u.S) (by simp; wr_omega)
  have hSetE := lcOffsPref_set_sentinel (O4.map fun r => r.1.edges) (4 * u.S) (by simp; wr_omega)
  have hLenP : (lcOffsPref (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports) O4) ++ List.replicate (4 * u.S + 1 - O4.length) 0).length = 4 * u.S + 1 := by
    simp [lcOffsPref_length]; wr_omega
  have hLenV : (lcOffsPref (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.verts) O4) ++ List.replicate (4 * u.S + 1 - O4.length) 0).length = 4 * u.S + 1 := by
    simp [lcOffsPref_length]; wr_omega
  have hLenE : (lcOffsPref (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.edges) O4) ++ List.replicate (4 * u.S + 1 - O4.length) 0).length = 4 * u.S + 1 := by
    simp [lcOffsPref_length]; wr_omega
  simp only [List.length_map] at hSetP hSetV hSetE
  sep_step
  sep_step
  sep_step
  -- Drop trailing padding from all 11 arrays
  sep_apply list_pad_drop (pCellsBuf + 2 * u.S + 4) (O4.map fun r => r.1.face) (4 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 6 * u.S + 4) (O4.map fun r => r.1.ports.length) (4 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 34 * u.S + 7) (O4.map (·.2.1)) (4 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 38 * u.S + 7) (O4.map (·.2.2.1)) (4 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 42 * u.S + 7) (O4.map (·.2.2.2)).flatten (40 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 10 * u.S + 4) (O4.map fun r => r.1.ports).flatten (4 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 18 * u.S + 5) (O4.map fun r => r.1.verts).flatten (4 * u.S)
  sep_apply list_pad_drop (pCellsBuf + 26 * u.S + 6) (O4.map fun r => r.1.edges).flatten (4 * u.S)
  have hDropP : Assn.list (pCellsBuf + 14 * u.S + 4)
      ((lcOffsPref (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports) O4) ++ List.replicate (4 * u.S + 1 - O4.length) 0).set
        O4.length (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports) O4).flatten.length) ≤
      Assn.list (pCellsBuf + 14 * u.S + 4) (csrListOffs (cells.map Cell.ports)) * Assn.gc := by
    rw [hSetP, hOpsEq, Assn.list_append]; exact Assn.mul_le_mul_gc (Assn.noDebt_list _ _)
  have hDropV : Assn.list (pCellsBuf + 22 * u.S + 5)
      ((lcOffsPref (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.verts) O4) ++ List.replicate (4 * u.S + 1 - O4.length) 0).set
        O4.length (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.verts) O4).flatten.length) ≤
      Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs (cells.map Cell.verts)) * Assn.gc := by
    rw [hSetV, hOvsEq, Assn.list_append]; exact Assn.mul_le_mul_gc (Assn.noDebt_list _ _)
  have hDropE : Assn.list (pCellsBuf + 30 * u.S + 6)
      ((lcOffsPref (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.edges) O4) ++ List.replicate (4 * u.S + 1 - O4.length) 0).set
        O4.length (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.edges) O4).flatten.length) ≤
      Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs (cells.map Cell.edges)) * Assn.gc := by
    rw [hSetE, hOesEq, Assn.list_append]; exact Assn.mul_le_mul_gc (Assn.noDebt_list _ _)
  sep_apply hDropP
  sep_apply hDropV
  sep_apply hDropE
  -- Shrink nodeMask & edgeCell output buffers and run Calls 5–6
  sep_apply free_shrink (q := pCellsBuf + 4) (n := u.nG) (cap := u.S) hnG
  sep_apply free_shrink (q := pCellsBuf + u.S + 4) (n := u.mG) (cap := u.S) hmG
  have hLbOff : pPasteBuf + lcRunPasteSphTabOff u.S 3 = pPasteBuf + 256 * u.S + 162 := by
    unfold lcRunPasteSphTabOff; wr_omega
  have hLbToTab : Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc u.A_sph) =
      Assn.list (pPasteBuf + 256 * u.S + 162) (tab u.A_sph.F u.A_sph.labN) := by
    rw [hLbOff, tab_eq_lab]
  sep_apply hLbToTab
  sep_step; simp only [List.getElem_cons_zero] at hFsph; subst Fsph
  sep_step
  sep_step from (u.A_sph, u.A_sph.F, u.nG)
  sep_apply hLbToTab.symm
  have hEdgeEq : Assn.list (pCellsBuf + 26 * u.S + 6) (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.edges) O4).flatten =
      Assn.list (pCellsBuf + 26 * u.S + 6) (cells.map Cell.edges).flatten := by rw [hOesEq]
  sep_apply hEdgeEq
  sep_step from (cells, u.mG)
  -- Pack RO & Out and return `kc`
  sep_apply (cells_ro_step_split u pCropDesc pRectDesc pRefDesc pWork pPasteBuf).symm
  have hPackOut : Assn.list pCellsBuf
        [O4.length, (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports) O4).flatten.length,
          (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.verts) O4).flatten.length,
          (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.edges) O4).flatten.length] *
      Assn.list (pCellsBuf + 4) (lcNodeMaskDet u.A_sph u.nG) *
      Assn.list (pCellsBuf + u.S + 4) (lcEdgeCellTabDet cells u.mG) *
      Assn.list (pCellsBuf + 2 * u.S + 4) (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.face) O4) *
      Assn.list (pCellsBuf + 6 * u.S + 4) (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports.length) O4) *
      Assn.list (pCellsBuf + 10 * u.S + 4) (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.ports) O4).flatten *
      Assn.list (pCellsBuf + 14 * u.S + 4) (csrListOffs (cells.map Cell.ports)) *
      Assn.list (pCellsBuf + 18 * u.S + 5) (List.map (fun r : Cell × ℕ × ℕ × List ℕ => r.1.verts) O4).flatten *
      Assn.list (pCellsBuf + 22 * u.S + 5) (csrListOffs (cells.map Cell.verts)) *
      Assn.list (pCellsBuf + 26 * u.S + 6) (cells.map Cell.edges).flatten *
      Assn.list (pCellsBuf + 30 * u.S + 6) (csrListOffs (cells.map Cell.edges)) *
      Assn.list (pCellsBuf + 34 * u.S + 7) (O4.map (·.2.1)) *
      Assn.list (pCellsBuf + 38 * u.S + 7) (O4.map (·.2.2.1)) *
      Assn.list (pCellsBuf + 42 * u.S + 7) (O4.map (·.2.2.2)).flatten =
      lcRunSphereCellsOut u pCellsBuf := by
    unfold lcRunSphereCellsOut
    simp only [hO4_eq, cells, List.length_map, List.map_map]
    rfl
  sep_apply hPackOut
  dsimp only [lcRunCellsStepCost, lcNodeMaskCost, lcEdgeCellTabCost]
  sep_step

end MinorDecomp
