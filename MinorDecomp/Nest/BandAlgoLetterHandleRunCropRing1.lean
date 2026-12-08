/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropFacts
public import MinorDecomp.Nest.BandAlgoGlueCells
public import MinorDecomp.Nest.BandAlgoGlueChordTab
import all MinorDecomp.Nest.BandAlgoGlueChordTab
public import MinorDecomp.Nest.BandAlgoRectMain
public import MinorDecomp.Nest.BandAlgoCropMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Cycle Part 1: Unpack Cylinder & Scan Block Radial Paths
(`BandAlgoLetterHandleRunCropRing1`)

Implements and verifies the first three sub-procedures of Stage (a) (`lhRunCrop`):

1. `lhRunCropUnpackMap` (call 2): unpacks `T.map` into both `tab`-form and plain peel tables,
   and builds `isNodeTab`.
2. `lhRunCropUnpackCells` (call 3): reads `R.cells` arrays, terminal codes, `edgeCellTab`, 10-word
   `chordTab`, and `shrunkFlags`.
3. `lhRunCropScanRays` (call 7 radial path loop): scans `nRays` consecutive radial path vertex parts
   of `cylEnc` against `omMask` via `"bc.readPartMeta"` and `"bc.lastInMask"`, writing `b0[k]` and
   the restriction vertex `pts[k] = ray[k].verts[b0[k]]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `lhRunCropUnpackMap`: Unpack `T.map` Tables and Node Mask (Call 2) -/

@[expose] public section

/-- Unpack `T.map` from part `4` of `pCyl` into `tab`-form tables, plain peel tables, and the
vertex node mask `isNodeTab`. -/
wram_def lhRunCropUnpackMap (unpackMap unpackPeel nodeMask : ℕ)
    (pTM, FT, n, pT0t, pT1t, pT2t, pLbt, pT0, pT1, pT2, pLab, pIsNode) {
  r1 := unpackMap(pTM, pT0t, pT1t, pT2t, pLbt)
  r2 := unpackPeel(pT0t, pT1t, pT2t, pLbt, FT, pT0, pT1, pT2, pLab)
  r3 := nodeMask(pLbt, FT, n, pIsNode)
  return 0
}

/-- Cost of `lhRunCropUnpackMap`: `O(T.map.F + 1)`. -/
def lhRunCropUnpackMapCost (FT : ℕ) : ℕ :=
  lcUnpackMapCost FT + rectUnpackPeelTablesCost FT + lcNodeMaskCost FT + 80

/-- Specification of `lhRunCropUnpackMap` on `(M, n)`. -/
def lhRunCropUnpackMapSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, n) args =>
    let F := M.F
    ⨆ (pTM : ℕ) (pT0t : ℕ) (pT1t : ℕ) (pT2t : ℕ) (pLbt : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pIsNode : ℕ),
      ⌜args = [pTM, F, n, pT0t, pT1t, pT2t, pLbt, pT0, pT1, pT2, pLab, pIsNode] ∧
        pTM + M.encode.length < 2 ^ w ∧
        pT0t + F < 2 ^ w ∧ pT1t + F < 2 ^ w ∧ pT2t + F < 2 ^ w ∧ pLbt + F < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pIsNode + n < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pTM M.encode *
      Assn.free pT0t F * Assn.free pT1t F * Assn.free pT2t F * Assn.free pLbt F *
      Assn.free pT0 F * Assn.free pT1 F * Assn.free pT2 F * Assn.free pLab F *
      Assn.free pIsNode n
  post := fun (M, n) args ret =>
    let F := M.F
    ⨆ (pTM : ℕ) (pT0t : ℕ) (pT1t : ℕ) (pT2t : ℕ) (pLbt : ℕ)
      (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pIsNode : ℕ),
      ⌜args = [pTM, F, n, pT0t, pT1t, pT2t, pLbt, pT0, pT1, pT2, pLab, pIsNode] ∧ ret = 0⌝ *
      Assn.list pTM M.encode *
      Assn.list pT0t (tab F M.t0N) * Assn.list pT1t (tab F M.t1N) *
      Assn.list pT2t (tab F M.t2N) * Assn.list pLbt (tab F M.labN) *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pIsNode (lcNodeMaskDet M n)

end

public theorem lhRunCropUnpackMap_meets {w : ℕ} {p : Program}
    {fn unpackMap unpackPeel nodeMask : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropUnpackMap unpackMap unpackPeel nodeMask))
    (hUM : Meets w p unpackMap ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F))
    (hUP : Meets w p unpackPeel ((rectUnpackPeelTablesSpec w).withCost fun x _ =>
      rectUnpackPeelTablesCost x.1.F))
    (hNM : Meets w p nodeMask ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F)) :
    Meets w p fn ((lhRunCropUnpackMapSpec w).withCost fun x _ => lhRunCropUnpackMapCost x.1.F) := by
  sep_enter ⟨M, n⟩ with hpTM hp0t hp1t hp2t hpLbt hp0 hp1 hp2 hpLab hpIN hw3
  dsimp only [lhRunCropUnpackMapCost]
  have hle : M.F ≤ M.F := le_rfl
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from ((M, M.F) : NodeMap × ℕ)
  sep_step from ((M, M.F) : NodeMap × ℕ)
  sep_step from ((M, M.F, n) : NodeMap × ℕ × ℕ)
  sep_step

/-! ## 2. `lhRunCropUnpackCells`: Unpack `R.cells`, Chord Table, and Shrunk Faces (Call 3) -/

@[expose] public section

/-- Read `R.cells` CSR arrays from part `3` of `pCyl`, build terminal codes, `edgeCellTab`,
10-word `chordTab`, and `shrunkFlags`. -/
wram_def lhRunCropUnpackCells (readCells portCodes edgeCell cylChord selectShrunk : ℕ)
    (pCyl, s, K, nc, m, pR, cellsStart,
     pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO,
     pC0, pC1, pC2, pEdgeCell, pChordTab, pShrunk) {
  r4 := readCells(pR, cellsStart, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO)
  r5 := portCodes(pNp, pPF, pPO, nc, pC0, pC1, pC2)
  r6 := edgeCell(pEF, pEO, nc, pEdgeCell, m)
  base := 9 + 3 * s + 2 * K
  r7 := cylChord(pCyl, base, nc, pNp, pC0, pC1, pC2, pChordTab)
  r8 := selectShrunk(pCyl, nc, pShrunk)
  return 0
}

/-- Logical input of `lhRunCropUnpackCells`. -/
structure LhRunCropUnpackCellsIn where
  idx : Lemma107Idx

/-- Cost of `lhRunCropUnpackCells`: linear in `R.encode.length` and `R.cells.length`. -/
def lhRunCropUnpackCellsCost (rLen nc : ℕ) : ℕ :=
  lcReadCellsCost nc rLen + lcPortCodesCost nc + lcEdgeCellTabCost rLen nc +
  lcCylChordTabCost nc + lcSelectShrunkCost nc + 140

/-- Specification of `lhRunCropUnpackCells`. -/
noncomputable def lhRunCropUnpackCellsSpec (w : ℕ) : Spec LhRunCropUnpackCellsIn where
  pre := fun x args =>
    let idx := x.idx
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let rLen := idx.R.encode.length
    let nc := idx.R.cells.length
    let m := idx.S.graph.m
    let cellsStart := 1 + 4 * idx.R.map.F + 2
    ⨆ (pCyl : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ) (pEdgeCell : ℕ) (pChordTab : ℕ) (pShrunk : ℕ),
      ⌜args = [pCyl, idx.s, idx.K, nc, m, pCyl + partStart ls 3, cellsStart,
               pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO,
               pC0, pC1, pC2, pEdgeCell, pChordTab, pShrunk] ∧
        (∀ v ∈ (idx.R.cells.map Cell.ports).flatten, v + 1 < 2 ^ w) ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        (9 + 3 * idx.s + 2 * idx.K) + idx.cylEnc.length < 2 ^ w ∧
        cellsStart + rLen < 2 ^ w ∧
        pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + rLen < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + rLen < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + rLen < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pC0 + nc < 2 ^ w ∧ pC1 + nc < 2 ^ w ∧ pC2 + nc < 2 ^ w ∧
        pEdgeCell + m < 2 ^ w ∧ pChordTab + 10 * nc < 2 ^ w ∧ pShrunk + nc < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.free pFace nc * Assn.free pNp nc *
      Assn.free pPF rLen * Assn.free pPO (nc + 1) *
      Assn.free pVF rLen * Assn.free pVO (nc + 1) *
      Assn.free pEF rLen * Assn.free pEO (nc + 1) *
      Assn.free pC0 nc * Assn.free pC1 nc * Assn.free pC2 nc *
      Assn.free pEdgeCell m * Assn.free pChordTab (10 * nc) * Assn.free pShrunk nc
  post := fun x args ret =>
    let idx := x.idx
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let rLen := idx.R.encode.length
    let nc := idx.R.cells.length
    let m := idx.S.graph.m
    let cellsStart := 1 + 4 * idx.R.map.F + 2
    let ps := idx.R.cells.map Cell.ports
    let vs := idx.R.cells.map Cell.verts
    let es := idx.R.cells.map Cell.edges
    let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
    ⨆ (pCyl : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ) (pEdgeCell : ℕ) (pChordTab : ℕ) (pShrunk : ℕ),
      ⌜args = [pCyl, idx.s, idx.K, nc, m, pCyl + partStart ls 3, cellsStart,
               pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO,
               pC0, pC1, pC2, pEdgeCell, pChordTab, pShrunk] ∧ ret = 0⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pFace (idx.R.cells.map Cell.face) *
      Assn.list pNp (idx.R.cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (rLen - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (rLen - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (rLen - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pC0 (idx.R.cells.map fun c => cellPortCode c 0) *
      Assn.list pC1 (idx.R.cells.map fun c => cellPortCode c 1) *
      Assn.list pC2 (idx.R.cells.map fun c => cellPortCode c 2) *
      Assn.list pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
      Assn.list pChordTab cTab *
      Assn.list pShrunk shrunk

end

set_option maxHeartbeats 800000 in
public theorem lhRunCropUnpackCells_meets {w : ℕ} {p : Program}
    {fn readCells portCodes edgeCell cylChord selectShrunk : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropUnpackCells readCells portCodes edgeCell cylChord selectShrunk))
    (hRC : Meets w p readCells ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length))
    (hPC : Meets w p portCodes ((lcPortCodesSpec w).withCost fun x _ => lcPortCodesCost x.1.length))
    (hEC : Meets w p edgeCell ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length))
    (hCC : Meets w p cylChord ((lcCylChordTabSpec w).withCost fun x _ =>
      lcCylChordTabCost x.cells.length))
    (hSS : Meets w p selectShrunk ((lcSelectShrunkSpec w).withCost fun x _ =>
      lcSelectShrunkCost x.2)) :
    Meets w p fn ((lhRunCropUnpackCellsSpec w).withCost fun x _ =>
      lhRunCropUnpackCellsCost x.idx.R.encode.length x.idx.R.cells.length) := by
  sep_enter x with hPortsW hpCyl hBaseFit hCellsStFit hpFa hpNp hpPF hpPO hpVF hpVO hpEF hpEO
    hpC0 hpC1 hpC2 hpEC hpCh hpSh hw10
  rcases x with ⟨idx⟩
  dsimp only at *
  dsimp only [lhRunCropUnpackCellsCost]
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hlsLen : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  have hpart3 : ls.getD 3 [] = idx.R.encode :=
    cylParts_getD_rendition idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hst3 : partStart ls 3 + idx.R.encode.length ≤ (encParts ls).length := by
    rw [← hpart3]; exact partStart_add_le ls (by wr_omega)
  obtain ⟨hPfl, hVfl, hEfl, hCfl, hncLe, hRencEq⟩ := lhRun_cells_flat_le_rend idx.R
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw9 : 9 < 2 ^ w := by wr_omega
  -- Call 1: lcReadCells on part 3
  have hsp3 := lhRun_encParts_split1 pCyl ls (i := 3) (by wr_omega)
  dsimp only at hsp3; rw [hpart3, ← hcyl_eq] at hsp3
  sep_apply hsp3
  have hpR_fit : pCyl + partStart ls 3 + idx.R.encode.length < 2 ^ w := by
    rw [hcyl_eq] at hpCyl; wr_omega
  have hpre_cells : idx.R.cells.flatMap Cell.encode <+:
      idx.R.encode.drop (1 + 4 * idx.R.map.F + 2) := by
    have hR : idx.R.encode = (idx.R.map.encode ++ [idx.R.outer, idx.R.cells.length]) ++
        idx.R.cells.flatMap Cell.encode ++ [idx.R.center] := by
      simp [Rendition.encode, List.append_assoc]
    have hlen_pref : (idx.R.map.encode ++ [idx.R.outer, idx.R.cells.length]).length =
        1 + 4 * idx.R.map.F + 2 := by
      simp [glueNodeMap_encode_length]
    rw [hR, List.append_assoc, List.drop_left' hlen_pref]
    exact List.prefix_append _ _
  sep_step from (⟨idx.R.encode, 1 + 4 * idx.R.map.F + 2, idx.R.cells, idx.R.encode.length⟩ :
    ReadCellsInput)
  sep_apply hsp3.symm
  -- Call 2: lcPortCodes
  sep_step from ((idx.R.cells, idx.R.encode.length) : List Cell × ℕ)
  -- Call 3: lcEdgeCellTab (split padded pEF temporarily, then merge back)
  have hspEF := lhRun_list_pad_split pEF (idx.R.cells.map Cell.edges).flatten
    (idx.R.encode.length - (idx.R.cells.map Cell.edges).flatten.length)
  sep_apply hspEF
  have hpEF_fl : pEF + (idx.R.cells.map Cell.edges).flatten.length < 2 ^ w := by wr_omega
  have hnc_w : idx.R.cells.length < 2 ^ w := by wr_omega
  sep_step from ((idx.R.cells, idx.S.graph.m) : List Cell × ℕ)
  sep_apply hspEF.symm
  -- Call 4: lcCylChordTab
  sep_step; subst base
  have hCylL : pCyl + (encParts ls).length < 2 ^ w := hpCyl
  have hBaseL : 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length ≤ ls.length := by wr_omega
  have hBaseEnc : 9 + 3 * idx.s + 2 * idx.K + (encParts ls).length < 2 ^ w := hBaseFit
  sep_step from (⟨ls, 9 + 3 * idx.s + 2 * idx.K, idx.R.cells⟩ : CylChordTabInput)
  -- Call 5: lcSelectShrunk
  have h9le : 9 ≤ ls.length := by wr_omega
  have h6 : (ls.getD 6 []).length = idx.R.cells.length := by
    rw [cylParts_getD_faceA]; simp
  have h7 : (ls.getD 7 []).length = idx.R.cells.length := by
    rw [cylParts_getD_faceB]; simp
  have h8 : (ls.getD 8 []).length = idx.R.cells.length := by
    rw [cylParts_getD_arcs]; simp
  sep_step from ((ls, idx.R.cells.length) : List (List ℕ) × ℕ)
  have hshr_eq : lcSelectShrunkDet (ls.getD 6 []) (ls.getD 7 []) (ls.getD 8 []) idx.R.cells.length =
      List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1 :=
    lcSelectShrunkDet_cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  rw [hshr_eq]
  have hcost1 : lcReadCellsCost idx.R.cells.length (idx.R.cells.flatMap Cell.encode).length ≤
      lcReadCellsCost idx.R.cells.length idx.R.encode.length := by
    dsimp only [lcReadCellsCost]; wr_omega
  have hcost2 : lcEdgeCellTabCost (idx.R.cells.map Cell.edges).flatten.length idx.R.cells.length ≤
      lcEdgeCellTabCost idx.R.encode.length idx.R.cells.length := by
    dsimp only [lcEdgeCellTabCost]; wr_omega
  sep_step

/-! ## 3. `lhRunCropScanRays`: Scan `nRays` Radial Path Vertex Parts Against `omMask` (Call 7) -/

@[expose] public section

/-- Scan parts `base .. base + nRays - 1` of `encParts` at `pCyl` against `mask` at `pMask`
(length `n`), writing `b0[k] = lastIdxInMask mask ray[k]` to `pB0 + k` and `ray[k][b0[k]]` to
`pPts + k`. Restores the 2-word scratch `pTmp2` to zeros after each step. -/
wram_def lhRunCropScanRays (readMeta lastInMask : ℕ)
    (pCyl, base, nRays, pMask, n, pB0, pPts, pTmp2) {
  for k in 0 .. nRays {
    len := readMeta(pCyl, base + k, pTmp2)
    st := mem[pTmp2 + 0]
    b := lastInMask(pMask, pCyl + st, len)
    v := mem[pCyl + st + b]
    mem[pB0 + k] := b
    mem[pPts + k] := v
    mem[pTmp2 + 0] := 0
    mem[pTmp2 + 1] := 0
    nop := 0
  }
  return 0
}

/-- Input of `lhRunCropScanRays`: the encoded parts `ls`, starting part index `base`, count
`nRays`, and vertex mask `mask`. -/
structure LhRunScanRaysIn where
  ls : List (List ℕ)
  base : ℕ
  nRays : ℕ
  mask : List ℕ

/-- Total length of the `nRays` scanned parts. -/
def lhRunScanRaysLenSum (ls : List (List ℕ)) (base nRays : ℕ) : ℕ :=
  ((List.range nRays).map fun k => (ls.getD (base + k) []).length).sum

/-- Cost of `lhRunCropScanRays`: linear in `nRays` and total scanned radial path length. -/
def lhRunCropScanRaysCost (x : LhRunScanRaysIn) : ℕ :=
  260 * x.nRays + 120 * lhRunScanRaysLenSum x.ls x.base x.nRays + 60

/-- Specification of `lhRunCropScanRays`. -/
def lhRunCropScanRaysSpec (w : ℕ) : Spec LhRunScanRaysIn where
  pre := fun x args =>
    let E := encParts x.ls
    ⨆ (pCyl : ℕ) (pMask : ℕ) (pB0 : ℕ) (pPts : ℕ) (pTmp2 : ℕ),
      ⌜args = [pCyl, x.base, x.nRays, pMask, x.mask.length, pB0, pPts, pTmp2] ∧
        x.base + x.nRays ≤ x.ls.length ∧
        (∀ k < x.nRays, ∀ v ∈ x.ls.getD (x.base + k) [], v < x.mask.length) ∧
        (∀ k < x.nRays, lastIdxInMask x.mask (x.ls.getD (x.base + k) []) <
          (x.ls.getD (x.base + k) []).length) ∧
        pCyl + E.length < 2 ^ w ∧ pMask + x.mask.length < 2 ^ w ∧
        pB0 + x.nRays < 2 ^ w ∧ pPts + x.nRays < 2 ^ w ∧ pTmp2 + 2 < 2 ^ w ∧
        x.base + x.nRays < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pCyl E * Assn.list pMask x.mask *
      Assn.free pB0 x.nRays * Assn.free pPts x.nRays * Assn.free pTmp2 2
  post := fun x args ret =>
    let E := encParts x.ls
    let b0 := (List.range x.nRays).map fun k => lastIdxInMask x.mask (x.ls.getD (x.base + k) [])
    let pts := (List.range x.nRays).map fun k =>
      (x.ls.getD (x.base + k) []).getD (b0.getD k 0) 0
    ⨆ (pCyl : ℕ) (pMask : ℕ) (pB0 : ℕ) (pPts : ℕ) (pTmp2 : ℕ),
      ⌜args = [pCyl, x.base, x.nRays, pMask, x.mask.length, pB0, pPts, pTmp2] ∧ ret = 0⌝ *
      Assn.list pCyl E * Assn.list pMask x.mask *
      Assn.list pB0 b0 * Assn.list pPts pts * Assn.free pTmp2 2

end

private lemma list_set_take_replicate (L : List ℕ) {n k : ℕ} (hL : L.length = n) (hk : k < n) :
    (L.take k ++ List.replicate (n - k) 0).set k (L[k]'(hL.symm ▸ hk)) =
      L.take (k + 1) ++ List.replicate (n - (k + 1)) 0 := by
  have htk : (L.take k).length = k := by simp [hL]; wr_omega
  rw [List.set_append, ite_eq_right (by wr_omega), htk, Nat.sub_self,
    show n - k = (n - (k + 1)) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero,
    List.take_succ_eq_append_getElem (hL.symm ▸ hk), List.append_assoc, List.singleton_append]

private lemma scanRays_lenSum_split (ls : List (List ℕ)) (base nRays k : ℕ) (hk : k < nRays) :
    ((List.range (nRays - k)).map fun j => (ls.getD (base + (k + j)) []).length).sum =
      (ls.getD (base + k) []).length +
      ((List.range (nRays - (k + 1))).map fun j => (ls.getD (base + (k + 1 + j)) []).length).sum := by
  have hsub : nRays - k = (nRays - (k + 1)) + 1 := by wr_omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero, List.map_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  congr 2; wr_omega

set_option maxHeartbeats 800000 in
public theorem lhRunCropScanRays_meets {w : ℕ} {p : Program} {fn readMeta lastInMask : ℕ}
    (hp : p.procs[fn]? = some (lhRunCropScanRays readMeta lastInMask))
    (hRM : Meets w p readMeta ((cropReadPartMetaSpec w).withCost fun _ _ => cropReadPartMetaCost))
    (hLM : Meets w p lastInMask ((cropLastInMaskSpec w).withCost fun x _ =>
      cropLastInMaskCost x.2.length)) :
    Meets w p fn ((lhRunCropScanRaysSpec w).withCost fun x _ => lhRunCropScanRaysCost x) := by
  sep_enter x with hbn hVlt hBlt hpCyl hpMask hpB0 hpPts hpTmp hbnW hw2
  rcases x with ⟨ls, base, nRays, mask⟩
  dsimp only at *
  dsimp only [lhRunCropScanRaysCost, lhRunScanRaysLenSum]
  wr_set E := encParts ls with hE_def
  let b0 := (List.range nRays).map fun k => lastIdxInMask mask (ls.getD (base + k) [])
  let pts := (List.range nRays).map fun k => (ls.getD (base + k) []).getD (b0.getD k 0) 0
  have hb0L : b0.length = nRays := by simp [b0]
  have hptsL : pts.length = nRays := by simp [pts]
  let remSum (k : ℕ) : ℕ :=
    ((List.range (nRays - k)).map fun j => (ls.getD (base + (k + j)) []).length).sum
  have hrem0 : remSum 0 = ((List.range nRays).map fun k => (ls.getD (base + k) []).length).sum := by
    simp [remSum]
  let bPref (k : ℕ) := b0.take k ++ List.replicate (nRays - k) 0
  let pPref (k : ℕ) := pts.take k ++ List.replicate (nRays - k) 0
  have hbInit : Assn.free pB0 nRays = Assn.list pB0 (bPref 0) := by simp [Assn.free, bPref]
  have hpInit : Assn.free pPts nRays = Assn.list pPts (pPref 0) := by simp [Assn.free, pPref]
  sep_apply hbInit; sep_apply hpInit
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, base, nRays, pMask, mask.length, pB0, pPts, pTmp2, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     k ≤ nRays,
     240 * (nRays - k) + 120 * remSum k + 20,
     [Assn.list pCyl E, Assn.list pMask mask,
      Assn.list pB0 (bPref k), Assn.list pPts (pPref k), Assn.free pTmp2 2]⟩) with st
  · have hk : k < nRays := by wr_omega
    have hbk : base + k < ls.length := by wr_omega
    have hremStep : remSum k = (ls.getD (base + k) []).length + remSum (k + 1) :=
      scanRays_lenSum_split ls base nRays k hk
    sep_step from ((ls, base + k) : List (List ℕ) × ℕ)
    sep_step; subst st_1
    have hsp := lhRun_encParts_split1 pCyl ls hbk
    dsimp only at hsp; rw [← hE_def] at hsp
    sep_apply hsp
    have hst_le : partStart ls (base + k) + (ls.getD (base + k) []).length ≤ E.length :=
      partStart_add_le ls hbk
    have hRayFit : pCyl + partStart ls (base + k) + (ls.getD (base + k) []).length < 2 ^ w := by
      wr_omega
    have hVlt_k := hVlt k hk
    sep_step from ((mask, ls.getD (base + k) []) : List ℕ × List ℕ)
    try subst b
    have hBlt_k := hBlt k hk
    sep_step; try subst v
    sep_apply hsp.symm
    have hbPrefL : (bPref k).length = nRays := by simp [bPref, hb0L]; wr_omega
    have hpPrefL : (pPref k).length = nRays := by simp [pPref, hptsL]; wr_omega
    have hbEq : lastIdxInMask mask (ls.getD (base + k) []) = b0[k]'(hb0L.symm ▸ hk) := by
      simp [b0]
    have hbSet : (bPref k).set k (lastIdxInMask mask (ls.getD (base + k) [])) = bPref (k + 1) := by
      rw [hbEq]; exact list_set_take_replicate b0 hb0L hk
    have hvEq : (ls.getD (base + k) [])[lastIdxInMask mask (ls.getD (base + k) [])]'hBlt_k =
        pts[k]'(hptsL.symm ▸ hk) := by
      simp only [pts, List.getElem_map, List.getElem_range]
      have hbGet : b0.getD k 0 = lastIdxInMask mask (ls.getD (base + k) []) := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [b0]
      rw [hbGet, List.getD_eq_getElem _ _ hBlt_k]
    have hpSet : (pPref k).set k ((ls.getD (base + k) [])[lastIdxInMask mask (ls.getD (base + k) [])]'hBlt_k) =
        pPref (k + 1) := by
      rw [hvEq]; exact list_set_take_replicate pts hptsL hk
    sep_step; rw [hbSet]
    sep_step; rw [hpSet]
    sep_step
    sep_step
    have htmp0 : (([partStart ls (base + k), (ls.getD (base + k) []).length].set 0 0).set 1 0) =
        [0, 0] := rfl
    rw [htmp0]
    sep_apply (show Assn.list pTmp2 [0, 0] = Assn.free pTmp2 2 by simp [Assn.free])
    dsimp only [cropReadPartMetaCost, cropLastInMaskCost]
    sep_step
  · have hbFin : bPref nRays = b0 := by simp [bPref, hb0L]
    have hpFin : pPref nRays = pts := by simp [pPref, hptsL]
    rw [hbFin, hpFin]
    sep_step

end MinorDecomp
