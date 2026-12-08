/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropFacts
public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoGlueCells
public import MinorDecomp.Nest.BandAlgoGlueChordTab
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoRectMain
import all MinorDecomp.Nest.BandAlgoGlueChordTab
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Initialization (Calls 1–3) for Crosscap Lemma 10.7 (`BandAlgoLetterCrossRunCropA`)

Implements and verifies Stage 1 initialization (`lcRunCropInit`, via sub-helpers
`lcRunCropInitMap` and `lcRunCropInitCells`): unpacks `idx.T.map` (`lcUnpackMap`,
`rectUnpackPeelTables`), builds `nodeMask` (`lcNodeMask`), unpacks `idx.R.cells` (`lcReadCells`,
`lcPortCodes`), builds the 10-word chord table (`lcCylChordTab`), edge-to-cell table
(`lcEdgeCellTab`), and `shrunkFlags` (`lcSelectShrunk`), writing all working pointers and cylinder
scalars to `pWork`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Working Table Layout for Stage 1 (`LcRunCropWorkPtrs`) -/

@[expose] public section

/-- Pointers allocated by `lcRunCropInit` for Stage 1's map, cell, and trace tables. -/
structure LcRunCropWorkPtrs where
  pWork : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLb : ℕ
  pPT0 : ℕ
  pPT1 : ℕ
  pPT2 : ℕ
  pPLab : ℕ
  pNodeMask : ℕ
  pFace : ℕ
  pNp : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pChTab : ℕ
  pEdgeCell : ℕ
  pShr : ℕ

/-- 30-word work descriptor written at `wp.pWork` by `lcRunCropInit`:
- slots `0..19`: the 20 working table pointers (`pT0` .. `pShr`);
- slots `20..29`: cylinder scalars `[s, K, nc, n, m, F, outerFlag, centerFlag, rCap, sG]`. -/
noncomputable def lcRunCropWorkDesc (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : List ℕ :=
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  [ wp.pT0, wp.pT1, wp.pT2, wp.pLb, wp.pPT0, wp.pPT1, wp.pPT2, wp.pPLab,
    wp.pNodeMask, wp.pFace, wp.pNp, wp.pPF, wp.pPO, wp.pVF, wp.pVO, wp.pEF, wp.pEO,
    wp.pChTab, wp.pEdgeCell, wp.pShr,
    idx.s, idx.K, idx.R.cells.length, idx.S.graph.n, idx.S.graph.m, idx.T.map.F,
    idx.T.outerFlag.1, idx.T.centerFlag.1, idx.R.encode.length, partStart ls 1 ]

/-- Separation-logic ownership of the map tables built by `lcRunCropInitMap`. -/
noncomputable def lcRunCropMapAssn (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : Assn :=
  let M := idx.T.map; let G := idx.S.graph
  Assn.list wp.pT0 (tab M.F M.t0N) * Assn.list wp.pT1 (tab M.F M.t1N) *
  Assn.list wp.pT2 (tab M.F M.t2N) * Assn.list wp.pLb (tab M.F M.labN) *
  Assn.list wp.pPT0 (mapT0Table M.toMap) * Assn.list wp.pPT1 (mapT1Table M.toMap) *
  Assn.list wp.pPT2 (mapT2Table M.toMap) * Assn.list wp.pPLab (nodeMapLabTable M) *
  Assn.list wp.pNodeMask (lcNodeMaskDet M G.n)

/-- Separation-logic ownership of the cell/chord/shrunk tables built by `lcRunCropInitCells`. -/
noncomputable def lcRunCropCellsAssn (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : Assn :=
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  let G := idx.S.graph; let R := idx.R; let rCap := R.encode.length
  let ps := R.cells.map Cell.ports
  let vs := R.cells.map Cell.verts
  let es := R.cells.map Cell.edges
  let shrunkFlags := List.ofFn fun i : Fin R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1
  let cTab := lcChordTabDet R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
  Assn.list wp.pFace (R.cells.map Cell.face) *
  Assn.list wp.pNp (R.cells.map fun c => c.ports.length) *
  Assn.list wp.pPF (ps.flatten ++ List.replicate (rCap - ps.flatten.length) 0) *
  Assn.list wp.pPO (csrListOffs ps) *
  Assn.list wp.pVF (vs.flatten ++ List.replicate (rCap - vs.flatten.length) 0) *
  Assn.list wp.pVO (csrListOffs vs) *
  Assn.list wp.pEF (es.flatten ++ List.replicate (rCap - es.flatten.length) 0) *
  Assn.list wp.pEO (csrListOffs es) *
  Assn.list wp.pChTab cTab *
  Assn.list wp.pEdgeCell (lcEdgeCellTabDet R.cells G.m) *
  Assn.list wp.pShr shrunkFlags

/-- Combined separation-logic ownership of all Stage 1 working tables. -/
noncomputable def lcRunCropWorkAssn (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : Assn :=
  Assn.list wp.pWork (lcRunCropWorkDesc idx wp) *
  lcRunCropMapAssn idx wp *
  lcRunCropCellsAssn idx wp

/-- Word-size fit predicate for all Stage 1 working pointers. -/
def LcRunCropWorkPtrs.Fits (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) (w : ℕ) : Prop :=
  let M := idx.T.map; let G := idx.S.graph; let R := idx.R
  let rCap := R.encode.length; let nc := R.cells.length
  wp.pWork + 30 < 2 ^ w ∧
  wp.pT0 + M.F < 2 ^ w ∧ wp.pT1 + M.F < 2 ^ w ∧ wp.pT2 + M.F < 2 ^ w ∧ wp.pLb + M.F < 2 ^ w ∧
  wp.pPT0 + M.F < 2 ^ w ∧ wp.pPT1 + M.F < 2 ^ w ∧ wp.pPT2 + M.F < 2 ^ w ∧ wp.pPLab + M.F < 2 ^ w ∧
  wp.pNodeMask + G.n < 2 ^ w ∧
  wp.pFace + nc < 2 ^ w ∧ wp.pNp + nc < 2 ^ w ∧
  wp.pPF + rCap < 2 ^ w ∧ wp.pPO + nc + 1 < 2 ^ w ∧
  wp.pVF + rCap < 2 ^ w ∧ wp.pVO + nc + 1 < 2 ^ w ∧
  wp.pEF + rCap < 2 ^ w ∧ wp.pEO + nc + 1 < 2 ^ w ∧
  wp.pChTab + 10 * nc < 2 ^ w ∧ wp.pEdgeCell + G.m < 2 ^ w ∧ wp.pShr + nc < 2 ^ w

/-! ## 2. Sub-helpers `lcRunCropInitMap`, `lcRunCropInitCells`, and `lcRunCropInit` -/

/-- Helper 1a: unpack `T.map` and build peel tables and `nodeMask`. -/
wram_def lcRunCropInitMap (unpackMap unpackPeel nodeMask : ℕ)
    (pCyl, sM, F, n, pT0, pT1, pT2, pLb, pPT0, pPT1, pPT2, pPLab, pNode) {
  r1 := unpackMap(pCyl + sM, pT0, pT1, pT2, pLb)
  r2 := unpackPeel(pT0, pT1, pT2, pLb, F, pPT0, pPT1, pPT2, pPLab)
  r3 := nodeMask(pLb, F, n, pNode)
  return 0
}

/-- Cost of `lcRunCropInitMap`. -/
def lcRunCropInitMapCost (F : ℕ) : ℕ := 300 * F + 200

/-- Specification of `lcRunCropInitMap`. -/
noncomputable def lcRunCropInitMapSpec (w : ℕ) : Spec Lemma107Idx where
  pre := fun idx args =>
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let M := idx.T.map; let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ)
      (pPT0 : ℕ) (pPT1 : ℕ) (pPT2 : ℕ) (pPLab : ℕ) (pNode : ℕ),
      ⌜args = [pCyl, partStart ls 4, M.F, G.n, pT0, pT1, pT2, pLb, pPT0, pPT1, pPT2, pPLab, pNode] ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧ pLb + M.F < 2 ^ w ∧
        pPT0 + M.F < 2 ^ w ∧ pPT1 + M.F < 2 ^ w ∧ pPT2 + M.F < 2 ^ w ∧ pPLab + M.F < 2 ^ w ∧
        pNode + G.n < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.free pT0 M.F * Assn.free pT1 M.F * Assn.free pT2 M.F * Assn.free pLb M.F *
      Assn.free pPT0 M.F * Assn.free pPT1 M.F * Assn.free pPT2 M.F * Assn.free pPLab M.F *
      Assn.free pNode G.n
  post := fun idx args ret =>
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let M := idx.T.map; let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ)
      (pPT0 : ℕ) (pPT1 : ℕ) (pPT2 : ℕ) (pPLab : ℕ) (pNode : ℕ),
      ⌜args = [pCyl, partStart ls 4, M.F, G.n, pT0, pT1, pT2, pLb, pPT0, pPT1, pPT2, pPLab, pNode] ∧
        ret = 0⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pT0 (tab M.F M.t0N) * Assn.list pT1 (tab M.F M.t1N) *
      Assn.list pT2 (tab M.F M.t2N) * Assn.list pLb (tab M.F M.labN) *
      Assn.list pPT0 (mapT0Table M.toMap) * Assn.list pPT1 (mapT1Table M.toMap) *
      Assn.list pPT2 (mapT2Table M.toMap) * Assn.list pPLab (nodeMapLabTable M) *
      Assn.list pNode (lcNodeMaskDet M G.n)

/-- Helper 1b: unpack `R.cells`, build terminal codes, 10-word chord table, edge-to-cell table, and
`shrunkFlags`. -/
wram_def lcRunCropInitCells (readCells portCodes cylChord edgeCell selectShrunk : ℕ)
    (pCyl, cellStart, chBase, nc, m, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO,
     pC0, pC1, pC2, pCh, pEC, pShr) {
  r4 := readCells(pCyl, cellStart, nc, pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO)
  r5 := portCodes(pNp, pPF, pPO, nc, pC0, pC1, pC2)
  r6 := cylChord(pCyl, chBase, nc, pNp, pC0, pC1, pC2, pCh)
  r7 := edgeCell(pEF, pEO, nc, pEC, m)
  r8 := selectShrunk(pCyl, nc, pShr)
  return 0
}

/-- Cost of `lcRunCropInitCells`. -/
def lcRunCropInitCellsCost (cylLen : ℕ) : ℕ := 1400 * cylLen + 300

/-- Specification of `lcRunCropInitCells`. -/
noncomputable def lcRunCropInitCellsSpec (w : ℕ) : Spec Lemma107Idx where
  pre := fun idx args =>
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let R := idx.R; let G := idx.S.graph
    let nc := R.cells.length; let rCap := R.encode.length
    ⨆ (pCyl : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ)
      (pEF : ℕ) (pEO : ℕ) (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ) (pCh : ℕ) (pEC : ℕ) (pShr : ℕ),
      ⌜args = [pCyl, partStart ls 3 + 4 * R.map.F + 3, 9 + 3 * idx.s + 2 * idx.K, nc, G.m,
          pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO, pC0, pC1, pC2, pCh, pEC, pShr] ∧
        LcRunCropFacts idx ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧
        pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + rCap < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + rCap < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + rCap < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pC0 + nc < 2 ^ w ∧ pC1 + nc < 2 ^ w ∧ pC2 + nc < 2 ^ w ∧
        pCh + 10 * nc < 2 ^ w ∧ pEC + G.m < 2 ^ w ∧ pShr + nc < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.free pFace nc * Assn.free pNp nc *
      Assn.free pPF rCap * Assn.free pPO (nc + 1) *
      Assn.free pVF rCap * Assn.free pVO (nc + 1) *
      Assn.free pEF rCap * Assn.free pEO (nc + 1) *
      Assn.free pC0 nc * Assn.free pC1 nc * Assn.free pC2 nc *
      Assn.free pCh (10 * nc) * Assn.free pEC G.m * Assn.free pShr nc
  post := fun idx args ret =>
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let R := idx.R; let G := idx.S.graph
    let nc := R.cells.length; let rCap := R.encode.length
    let ps := R.cells.map Cell.ports
    let vs := R.cells.map Cell.verts
    let es := R.cells.map Cell.edges
    let shrunkFlags := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
    let cTab := lcChordTabDet R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
    ⨆ (pCyl : ℕ) (pFace : ℕ) (pNp : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ)
      (pEF : ℕ) (pEO : ℕ) (pC0 : ℕ) (pC1 : ℕ) (pC2 : ℕ) (pCh : ℕ) (pEC : ℕ) (pShr : ℕ),
      ⌜args = [pCyl, partStart ls 3 + 4 * R.map.F + 3, 9 + 3 * idx.s + 2 * idx.K, nc, G.m,
          pFace, pNp, pPF, pPO, pVF, pVO, pEF, pEO, pC0, pC1, pC2, pCh, pEC, pShr] ∧
        ret = 0⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pFace (R.cells.map Cell.face) *
      Assn.list pNp (R.cells.map fun c => c.ports.length) *
      Assn.list pPF (ps.flatten ++ List.replicate (rCap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (rCap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (rCap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pCh cTab *
      Assn.list pEC (lcEdgeCellTabDet R.cells G.m) *
      Assn.list pShr shrunkFlags * Assn.gc

/-- Heap space (in words) consumed by `lcRunCropInit`. -/
def lcRunCropInitSpace (cylLen : ℕ) : ℕ := 35 * cylLen + 50

/-- Time cost (with explicit numeral constant) of `lcRunCropInit`. -/
def lcRunCropInitCost (cylLen : ℕ) : ℕ := 2000 * cylLen + 1200

/-- Stage 1 initialization (calls 1–3): reads cylinder headers, allocates working buffers, writes
`lcRunCropWorkDesc` at `hp`, calls `lcRunCropInitMap` and `lcRunCropInitCells`, and returns
`newHp`. -/
wram_def lcRunCropInit (write10 initMap initCells : ℕ) (pCyl, hp) {
  s0 := mem[pCyl + 1]
  s := mem[pCyl + s0]
  K := mem[pCyl + s0 + 1]
  nc := mem[pCyl + s0 + 2]
  sG := mem[pCyl + 2]
  n := mem[pCyl + sG]
  m := mem[pCyl + sG + 1]
  sR := mem[pCyl + 4]
  sM := mem[pCyl + 5]
  rCap := sM - sR
  fR := mem[pCyl + sR]
  cellStart := sR + 4 * fR + 3
  F := mem[pCyl + sM]
  sFlags := mem[pCyl + 6]
  outerF := mem[pCyl + sFlags]
  centerF := mem[pCyl + sFlags + 1]
  pT0 := hp + 30
  pFace := pT0 + 8 * F + n
  pPF := pFace + 2 * nc
  pVF := pPF + rCap + nc + 1
  pEF := pVF + rCap + nc + 1
  pC0 := pEF + rCap + nc + 1
  pEC := pC0 + 13 * nc
  cur := pEC + m + nc
  t := write10(hp, 0, pT0, pT0 + F, pT0 + 2 * F, pT0 + 3 * F, pT0 + 4 * F,
    pT0 + 5 * F, pT0 + 6 * F, pT0 + 7 * F, pT0 + 8 * F, pFace)
  t := write10(hp, 10, pFace + nc, pPF, pPF + rCap, pVF, pVF + rCap,
    pEF, pEF + rCap, pC0 + 3 * nc, pEC, pEC + m)
  t := write10(hp, 20, s, K, nc, n, m, F, outerF, centerF, rCap, sG)
  t := initMap(pCyl, sM, F, n, pT0, pT0 + F, pT0 + 2 * F, pT0 + 3 * F,
    pT0 + 4 * F, pT0 + 5 * F, pT0 + 6 * F, pT0 + 7 * F, pT0 + 8 * F)
  chBase := 9 + 3 * s + 2 * K
  t := initCells(pCyl, cellStart, chBase, nc, m, pFace, pFace + nc,
    pPF, pPF + rCap, pVF, pVF + rCap, pEF, pEF + rCap,
    pC0, pC0 + nc, pC0 + 2 * nc, pC0 + 3 * nc, pEC, pEC + m)
  return cur
}

/-- Specification of `lcRunCropInit`. -/
noncomputable def lcRunCropInitSpec (w : ℕ) : Spec (Lemma107Idx × ℕ) where
  pre := fun (idx, rem) args =>
    ⨆ (pCyl : ℕ) (hp : ℕ),
      ⌜args = [pCyl, hp] ∧ LcRunCropFacts idx ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧
        hp + lcRunCropInitSpace idx.cylEnc.length + rem < 2 ^ w ∧
        idx.cylEnc.length + idx.cylEnc.length < 2 ^ w ∧ 30 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.free hp (lcRunCropInitSpace idx.cylEnc.length + rem)
  post := fun (idx, rem) args newHp =>
    ⨆ (pCyl : ℕ) (hp : ℕ) (wp : LcRunCropWorkPtrs),
      ⌜args = [pCyl, hp] ∧ wp.pWork = hp ∧ wp.Fits idx w ∧
        newHp ≤ hp + lcRunCropInitSpace idx.cylEnc.length⌝ *
      Assn.list pCyl idx.cylEnc *
      lcRunCropWorkAssn idx wp *
      Assn.free newHp rem * Assn.gc

end

/-! ## 3. Shared `cylParts` Indexing and Size-Bound Lemmas -/

public section

theorem lcRun_graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode encPairs Graph.m
  simp only [List.length_cons]
  have h : (G.edges.flatMap fun e => [e.1, e.2]).length = 2 * G.edges.length := by
    induction G.edges with
    | nil => simp
    | cons a tl ih => simp [ih]; wr_omega
  rw [h]; wr_omega

theorem lcRun_cylParts_len (idx : Lemma107Idx) :
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).length =
      9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
  unfold cylParts
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  wr_omega

theorem lcRun_cylParts_getD_rayV (idx : Lemma107Idx) {k : ℕ} (hk : k < idx.K) :
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 2 * idx.s + k) [] =
      (idx.P ⟨k, hk⟩).verts := by
  unfold cylParts
  wr_set hdr : List (List ℕ) :=
    [[idx.s, idx.K, idx.R.cells.length], idx.S.graph.encode, idx.S.sites, idx.R.encode,
     idx.T.map.encode, [idx.T.outerFlag.1, idx.T.centerFlag.1],
     List.ofFn (fun i => (idx.T.shrunkFace (fun _ => false) i).1),
     List.ofFn (fun i => (idx.T.shrunkFace (fun _ => true) i).1),
     List.ofFn (fun i => (idx.arcChoice i).toNat)]
  have hhdr : hdr.length = 9 := rfl
  have hlen : 9 + 2 * idx.s + k <
      (hdr ++ List.ofFn (fun i => (idx.C i).verts) ++ List.ofFn (fun i => (idx.C i).edges) ++
        List.ofFn (fun k => (idx.P k).verts) ++ List.ofFn (fun k => (idx.P k).edges) ++
        List.ofFn (fun i => idx.T.innerMask idx.arcChoice
          (idx.T.fullTrace idx.hR (idx.hN.grounded i) (idx.hN.avoids_center i))) ++
        List.ofFn idx.T.chordWords).length := by
    simp [hhdr]; wr_omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by wr_omega),
    List.getElem_append_right (by simp [hhdr]; wr_omega),
    List.getElem_append_right (by simp [hhdr]; wr_omega),
    List.getElem_append_left (by simp [hhdr]; wr_omega)]
  simp only [List.getElem_ofFn]
  congr 2; exact Fin.ext (by simp [hhdr]; wr_omega)

theorem lcRun_cylParts_size_bounds (idx : Lemma107Idx) (hf : LcRunCropFacts idx) :
    idx.T.map.F ≤ idx.cylEnc.length ∧
    idx.R.encode.length ≤ idx.cylEnc.length ∧
    idx.S.graph.n ≤ idx.cylEnc.length ∧
    idx.S.graph.m ≤ idx.cylEnc.length ∧
    idx.R.cells.length ≤ idx.cylEnc.length ∧
    idx.s ≤ idx.cylEnc.length ∧ idx.K ≤ idx.cylEnc.length ∧ idx.r ≤ idx.cylEnc.length ∧
    (idx.R.cells.flatMap Cell.encode).length ≤ idx.R.encode.length ∧
    (idx.R.cells.map Cell.ports).flatten.length ≤ idx.R.encode.length ∧
    (idx.R.cells.map Cell.verts).flatten.length ≤ idx.R.encode.length ∧
    (idx.R.cells.map Cell.edges).flatten.length ≤ idx.R.encode.length := by
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have henc : idx.cylEnc = encParts ls := rfl
  rw [henc]
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRun_cylParts_len idx
  have hE_ge_ls : ls.length < (encParts ls).length := by rw [encParts_length]; wr_omega
  have h1 : idx.S.graph.encode.length ≤ (encParts ls).length :=
    lcRun_part_len_le_encParts ls (i := 1) (by wr_omega)
  have h3 : idx.R.encode.length ≤ (encParts ls).length :=
    lcRun_part_len_le_encParts ls (i := 3) (by wr_omega)
  have h4 : idx.T.map.encode.length ≤ (encParts ls).length :=
    lcRun_part_len_le_encParts ls (i := 4) (by wr_omega)
  have hMenc := glueNodeMap_encode_length idx.T.map
  have hGenc := lcRun_graph_encode_len idx.S.graph
  have hnR := lcRun_n_le_rend idx.hR
  obtain ⟨hpF, hvF, heF, hfm, hnc, _⟩ := lcRun_cells_flat_le_rend idx.R
  have h2r := hf.h2r_le_K
  wr_omega

end

private theorem rend_cells_prefix_encParts (idx : Lemma107Idx) :
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    idx.R.cells.flatMap Cell.encode <+:
      (encParts ls).drop (partStart ls 3 + (4 * idx.R.map.F + 3)) := by
  intro ls
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRun_cylParts_len idx
  have hdt : ((encParts ls).drop (partStart ls 3)).take idx.R.encode.length = idx.R.encode :=
    encParts_drop_take ls (i := 3) (by wr_omega)
  have hR_split : idx.R.encode =
      (idx.R.map.encode ++ [idx.R.outer, idx.R.cells.length]) ++
        (idx.R.cells.flatMap Cell.encode ++ [idx.R.center]) := by
    unfold Rendition.encode
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hhdr_len : (idx.R.map.encode ++ [idx.R.outer, idx.R.cells.length]).length =
      4 * idx.R.map.F + 3 := by
    rw [List.length_append, glueNodeMap_encode_length]; simp; wr_omega
  have hpref_R : idx.R.encode <+: (encParts ls).drop (partStart ls 3) := by
    rw [← hdt]; exact List.take_prefix _ _
  obtain ⟨t, ht⟩ := hpref_R
  refine ⟨[idx.R.center] ++ t, ?_⟩
  rw [← List.drop_drop, ← ht, hR_split, List.append_assoc,
    List.drop_append_of_le_length (by wr_omega), ← hhdr_len, List.drop_length,
    List.nil_append, List.append_assoc]

/-! ## 4. Verification of `lcRunCropInitMap`, `lcRunCropInitCells`, `lcRunCropInit` -/

set_option maxHeartbeats 400000 in
/-- Verification of `lcRunCropInitMap`. -/
public theorem lcRunCropInitMap_meets {w : ℕ} {p : Program}
    {fn unpackMap unpackPeel nodeMask : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropInitMap unpackMap unpackPeel nodeMask))
    (hUM : Meets w p unpackMap ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F))
    (hUP : Meets w p unpackPeel ((rectUnpackPeelTablesSpec w).withCost fun x _ => rectUnpackPeelTablesCost x.1.F))
    (hNM : Meets w p nodeMask ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F)) :
    Meets w p fn ((lcRunCropInitMapSpec w).withCost fun idx _ => lcRunCropInitMapCost idx.T.map.F) := by
  sep_enter idx with hpCyl hp0 hp1 hp2 hpL hpP0 hpP1 hpP2 hpPL hpN hw3
  generalize hls : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls
  have henc_eq : idx.cylEnc = encParts ls := by rw [← hls]; rfl
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
    rw [← hls]; exact lcRun_cylParts_len idx
  have hls4 : ls.getD 4 [] = idx.T.map.encode := by rw [← hls]; rfl
  have hle4 : partStart ls 4 + idx.T.map.encode.length ≤ (encParts ls).length := by
    rw [← hls4]; exact partStart_add_le ls (i := 4) (by wr_omega)
  have hencL : (encParts ls).length = idx.cylEnc.length := congrArg List.length henc_eq.symm
  have hpCyl4 : pCyl + partStart ls 4 + idx.T.map.encode.length < 2 ^ w := by wr_omega
  have hsplit := lcRun_encParts_split1 pCyl ls (i := 4) (by wr_omega)
  rw [hls4, ← henc_eq] at hsplit
  sep_apply hsplit
  sep_step from (idx.T.map, idx.T.map.F)
  sep_apply hsplit.symm
  sep_step from (idx.T.map, idx.T.map.F)
  sep_step from (idx.T.map, idx.T.map.F, idx.S.graph.n)
  sep_run
  dsimp only [lcUnpackMapCost, rectUnpackPeelTablesCost, lcNodeMaskCost, lcRunCropInitMapCost]
  wr_omega

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropInitCells`. -/
public theorem lcRunCropInitCells_meets {w : ℕ} {p : Program}
    {fn readCells portCodes cylChord edgeCell selectShrunk : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropInitCells readCells portCodes cylChord edgeCell selectShrunk))
    (hRC : Meets w p readCells ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length))
    (hPC : Meets w p portCodes ((lcPortCodesSpec w).withCost fun x _ => lcPortCodesCost x.1.length))
    (hCC : Meets w p cylChord ((lcCylChordTabSpec w).withCost fun x _ => lcCylChordTabCost x.cells.length))
    (hEC : Meets w p edgeCell ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length))
    (hSS : Meets w p selectShrunk ((lcSelectShrunkSpec w).withCost fun x _ => lcSelectShrunkCost x.2)) :
    Meets w p fn ((lcRunCropInitCellsSpec w).withCost fun idx _ => lcRunCropInitCellsCost idx.cylEnc.length) := by
  sep_enter idx with hf hpCyl h2cyl hpFace hpNp hpPF hpPO hpVF hpVO hpEF hpEO hpC0 hpC1 hpC2 hpCh hpEC hpShr hw10
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  wr_set R := idx.R; wr_set G := idx.S.graph; wr_set nc := R.cells.length; wr_set rCap := R.encode.length
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + nc := lcRun_cylParts_len idx
  have hencL : (encParts ls).length = idx.cylEnc.length := rfl
  have hE_ge_ls : ls.length < (encParts ls).length := by rw [encParts_length]; wr_omega
  obtain ⟨_, hR_le, hn_le, _, hnc_le, _, _, _, hfm_le, hpF_le, hvF_le, heF_le⟩ :=
    lcRun_cylParts_size_bounds idx hf
  have hle3 : partStart ls 3 + rCap ≤ (encParts ls).length := partStart_add_le ls (i := 3) (by wr_omega)
  have hR_mapF : 4 * R.map.F + 3 ≤ rCap := by have := (lcRun_cells_flat_le_rend R).2.2.2.2.2; wr_omega
  have hpref : R.cells.flatMap Cell.encode <+:
      (encParts ls).drop (partStart ls 3 + 4 * R.map.F + 3) := by
    simpa [Nat.add_assoc] using rend_cells_prefix_encParts idx
  have hports_w : ∀ a ∈ (R.cells.map Cell.ports).flatten, a + 1 < 2 ^ w := fun a ha => by
    have := hf.hPorts_lt a ha; wr_omega
  have hls6 : (ls.getD 6 []).length = nc := by unfold ls cylParts; simp [nc, R]
  have hls7 : (ls.getD 7 []).length = nc := by unfold ls cylParts; simp [nc, R]
  have hls8 : (ls.getD 8 []).length = nc := by unfold ls cylParts; simp [nc, R]
  have hpCyl' : pCyl + (encParts ls).length < 2 ^ w := by wr_omega
  have hstart_w : partStart ls 3 + 4 * R.map.F + 3 + (encParts ls).length < 2 ^ w := by wr_omega
  have hbase_w : 9 + 3 * idx.s + 2 * idx.K + (encParts ls).length < 2 ^ w := by wr_omega
  sep_apply (show Assn.list pCyl idx.cylEnc = Assn.list pCyl (encParts ls) from rfl)
  sep_step from ({ enc := encParts ls, start := partStart ls 3 + 4 * R.map.F + 3, cells := R.cells, cap := rCap } : ReadCellsInput)
  sep_step from (R.cells, rCap)
  sep_step from ({ ls := ls, base := 9 + 3 * idx.s + 2 * idx.K, cells := R.cells } : CylChordTabInput)
  sep_apply (lcRun_list_pad_split pEF (R.cells.map Cell.edges).flatten (rCap - (R.cells.map Cell.edges).flatten.length))
  have hpEF_flat : pEF + (R.cells.map Cell.edges).flatten.length < 2 ^ w := by
    dsimp only [R, rCap] at *; wr_omega
  sep_step from (R.cells, G.m)
  sep_apply (lcRun_list_pad_split pEF (R.cells.map Cell.edges).flatten (rCap - (R.cells.map Cell.edges).flatten.length)).symm
  sep_step from (ls, nc)
  have hsh_eq : lcSelectShrunkDet (ls.getD 6 []) (ls.getD 7 []) (ls.getD 8 []) nc =
      List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1 :=
    lcSelectShrunkDet_cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  rw [hsh_eq]
  sep_apply (show Assn.list pCyl (encParts ls) = Assn.list pCyl idx.cylEnc from rfl)
  sep_run
  dsimp only [lcReadCellsCost, lcPortCodesCost, lcCylChordTabCost, lcEdgeCellTabCost,
    lcSelectShrunkCost, lcRunCropInitCellsCost, R, nc] at hfm_le heF_le hnc_le ⊢
  wr_omega

private theorem lcRun_cylEnc_hdrs (idx : Lemma107Idx) :
    ∃ (s0 sG sR sM sFl : ℕ),
      sG = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 ∧
      sR = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 3 ∧
      sM = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 4 ∧
      6 < idx.cylEnc.length ∧
      s0 + 3 ≤ idx.cylEnc.length ∧ sG + idx.S.graph.encode.length ≤ idx.cylEnc.length ∧
      sR + idx.R.encode.length ≤ idx.cylEnc.length ∧ sM + idx.T.map.encode.length ≤ idx.cylEnc.length ∧
      sFl + 2 ≤ idx.cylEnc.length ∧
      sM = sR + idx.R.encode.length ∧
      idx.cylEnc.getD 1 0 = s0 ∧ idx.cylEnc.getD 2 0 = sG ∧ idx.cylEnc.getD 4 0 = sR ∧
      idx.cylEnc.getD 5 0 = sM ∧ idx.cylEnc.getD 6 0 = sFl ∧
      idx.cylEnc.getD s0 0 = idx.s ∧ idx.cylEnc.getD (s0 + 1) 0 = idx.K ∧
      idx.cylEnc.getD (s0 + 2) 0 = idx.R.cells.length ∧
      idx.cylEnc.getD sG 0 = idx.S.graph.n ∧ idx.cylEnc.getD (sG + 1) 0 = idx.S.graph.m ∧
      idx.cylEnc.getD sR 0 = idx.R.map.F ∧ idx.cylEnc.getD sM 0 = idx.T.map.F ∧
      idx.cylEnc.getD sFl 0 = idx.T.outerFlag.1 ∧
      idx.cylEnc.getD (sFl + 1) 0 = idx.T.centerFlag.1 := by
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := lcRun_cylParts_len idx
  have hE : idx.cylEnc = encParts ls := rfl
  have hls_lt : ls.length < idx.cylEnc.length := by rw [hE, encParts_length]; wr_omega
  have hGenc_len : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m := lcRun_graph_encode_len idx.S.graph
  have hMenc_len : idx.T.map.encode.length = 1 + 4 * idx.T.map.F := glueNodeMap_encode_length idx.T.map
  have hR_mapF : 4 * idx.R.map.F + 3 ≤ idx.R.encode.length := by
    have := (lcRun_cells_flat_le_rend idx.R).2.2.2.2.2; wr_omega
  have hpart0 : ∀ j < 3, idx.cylEnc.getD (partStart ls 0 + j) 0 = [idx.s, idx.K, idx.R.cells.length].getD j 0 :=
    fun j hj => encParts_getD_part ls (i := 0) (by wr_omega) (j := j) hj
  have hpart1 : ∀ j < 2, idx.cylEnc.getD (partStart ls 1 + j) 0 = idx.S.graph.encode.getD j 0 :=
    fun j hj => encParts_getD_part ls (i := 1) (by wr_omega) (j := j) (by change j < idx.S.graph.encode.length; wr_omega)
  have hpart5 : ∀ j < 2, idx.cylEnc.getD (partStart ls 5 + j) 0 = [idx.T.outerFlag.1, idx.T.centerFlag.1].getD j 0 :=
    fun j hj => encParts_getD_part ls (i := 5) (by wr_omega) (j := j) hj
  refine ⟨partStart ls 0, partStart ls 1, partStart ls 3, partStart ls 4, partStart ls 5,
    rfl, rfl, rfl, by wr_omega,
    partStart_add_le ls (i := 0) (by wr_omega), partStart_add_le ls (i := 1) (by wr_omega),
    partStart_add_le ls (i := 3) (by wr_omega), partStart_add_le ls (i := 4) (by wr_omega),
    partStart_add_le ls (i := 5) (by wr_omega), partStart_succ ls (i := 3) (by wr_omega),
    encParts_getD_start ls (i := 0) (by wr_omega), encParts_getD_start ls (i := 1) (by wr_omega),
    encParts_getD_start ls (i := 3) (by wr_omega), encParts_getD_start ls (i := 4) (by wr_omega),
    encParts_getD_start ls (i := 5) (by wr_omega),
    by simpa using hpart0 0 (by wr_omega), by simpa using hpart0 1 (by wr_omega),
    by simpa using hpart0 2 (by wr_omega),
    by simpa [Graph.encode] using hpart1 0 (by wr_omega),
    by simpa [Graph.encode, encPairs, Graph.m] using hpart1 1 (by wr_omega),
    ?_, ?_, by simpa using hpart5 0 (by wr_omega), by simpa using hpart5 1 (by wr_omega)⟩
  · have h := encParts_getD_part ls (i := 3) (by wr_omega) (j := 0) (by change 0 < idx.R.encode.length; wr_omega)
    rw [Nat.add_zero] at h; rw [hE, h]; rfl
  · have h := encParts_getD_part ls (i := 4) (by wr_omega) (j := 0) (by change 0 < idx.T.map.encode.length; wr_omega)
    rw [Nat.add_zero] at h; rw [hE, h]; rfl

private theorem lcRunCropInit_fits_helper {idx : Lemma107Idx} {w hp Elen rem pFace pPF pVF pEF pC0 pEC cur : ℕ}
    (hhp : hp + (35 * Elen + 50) + rem < 2 ^ w)
    (hF : idx.T.map.F ≤ Elen) (hR : idx.R.encode.length ≤ Elen) (hn : idx.S.graph.n ≤ Elen)
    (hm : idx.S.graph.m ≤ Elen) (hnc : idx.R.cells.length ≤ Elen)
    (hpFace : pFace = hp + 30 + 8 * idx.T.map.F + idx.S.graph.n)
    (hpPF : pPF = pFace + 2 * idx.R.cells.length)
    (hpVF : pVF = pPF + idx.R.encode.length + idx.R.cells.length + 1)
    (hpEF : pEF = pVF + idx.R.encode.length + idx.R.cells.length + 1)
    (hpC0 : pC0 = pEF + idx.R.encode.length + idx.R.cells.length + 1)
    (hpEC : pEC = pC0 + 13 * idx.R.cells.length)
    (hcur : cur = pEC + idx.S.graph.m + idx.R.cells.length) :
    let Fv := idx.T.map.F; let ncv := idx.R.cells.length
    let rCapv := idx.R.encode.length; let mv := idx.S.graph.m; let pT0 := hp + 30
    LcRunCropWorkPtrs.Fits idx
      { pWork := hp, pT0 := pT0, pT1 := pT0 + Fv, pT2 := pT0 + 2 * Fv, pLb := pT0 + 3 * Fv,
        pPT0 := pT0 + 4 * Fv, pPT1 := pT0 + 5 * Fv, pPT2 := pT0 + 6 * Fv, pPLab := pT0 + 7 * Fv,
        pNodeMask := pT0 + 8 * Fv, pFace := pFace, pNp := pFace + ncv, pPF := pPF,
        pPO := pPF + rCapv, pVF := pVF, pVO := pVF + rCapv, pEF := pEF, pEO := pEF + rCapv,
        pChTab := pC0 + 3 * ncv, pEdgeCell := pEC, pShr := pEC + mv } w := by
  dsimp only [LcRunCropWorkPtrs.Fits]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropInit` (calls 1–3) with explicit linear space and cost. -/
public theorem lcRunCropInit_meets {w : ℕ} {p : Program}
    {fn write10 initMap initCells : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropInit write10 initMap initCells))
    (hW10 : Meets w p write10 ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost))
    (hMap : Meets w p initMap ((lcRunCropInitMapSpec w).withCost fun idx _ => lcRunCropInitMapCost idx.T.map.F))
    (hCells : Meets w p initCells ((lcRunCropInitCellsSpec w).withCost fun idx _ => lcRunCropInitCellsCost idx.cylEnc.length)) :
    Meets w p fn ((lcRunCropInitSpec w).withCost fun x _ => lcRunCropInitCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, rem⟩ with hf hpCyl hhp h2cyl hw30
  obtain ⟨hF_le, hR_le, hn_le, hm_le, hnc_le, hs_le, hK_le, hr_le, hfm_le, hpF_le, hvF_le, heF_le⟩ :=
    lcRun_cylParts_size_bounds idx hf
  have hR_mapF : 4 * idx.R.map.F + 3 ≤ idx.R.encode.length := by
    have := (lcRun_cells_flat_le_rend idx.R).2.2.2.2.2; wr_omega
  have hGenc_len : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m := lcRun_graph_encode_len idx.S.graph
  have hMenc_len : idx.T.map.encode.length = 1 + 4 * idx.T.map.F := glueNodeMap_encode_length idx.T.map
  obtain ⟨s0v, sGv, sRv, sMv, sFlv, hsG_eq, hsR_eq, hsM_eq, hE_gt6,
    hle0, hle1, hle3, hle4, hle5, hsucc3,
    hst0, hst1, hst3, hst4, hst5,
    he_s, he_K, he_nc, he_n, he_m, he_fR, he_F, he_out, he_ctr⟩ := lcRun_cylEnc_hdrs idx
  generalize hE_eq : idx.cylEnc = E at *
  dsimp only [lcRunCropInitSpace] at hhp
  have hLinks : idx.cylEnc = E ∧
      sGv = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 1 ∧
      sRv = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 3 ∧
      sMv = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 4 :=
    ⟨hE_eq, hsG_eq, hsR_eq, hsM_eq⟩
  clear hE_eq hsG_eq hsR_eq hsM_eq
  sep_apply (lcRun_free_split hp 30 (lcRunCropInitSpace E.length + rem) (by
    dsimp only [lcRunCropInitSpace]; wr_omega))
  -- Convert small `E[k]` lookups for instant rewriting (no `idx.cylEnc` unfolding!)
  have hE1 : E[1]'(by wr_omega) = s0v := by rw [← List.getD_eq_getElem _ 0]; exact hst0
  have hE2 : E[2]'(by wr_omega) = sGv := by rw [← List.getD_eq_getElem _ 0]; exact hst1
  have hE4 : E[4]'(by wr_omega) = sRv := by rw [← List.getD_eq_getElem _ 0]; exact hst3
  have hE5 : E[5]'(by wr_omega) = sMv := by rw [← List.getD_eq_getElem _ 0]; exact hst4
  have hE6 : E[6]'(by wr_omega) = sFlv := by rw [← List.getD_eq_getElem _ 0]; exact hst5
  have hEs0 : E[s0v]'(by wr_omega) = idx.s := by rw [← List.getD_eq_getElem _ 0]; exact he_s
  have hEsG : E[sGv]'(by wr_omega) = idx.S.graph.n := by rw [← List.getD_eq_getElem _ 0]; exact he_n
  have hEsR : E[sRv]'(by wr_omega) = idx.R.map.F := by rw [← List.getD_eq_getElem _ 0]; exact he_fR
  have hEsM : E[sMv]'(by wr_omega) = idx.T.map.F := by rw [← List.getD_eq_getElem _ 0]; exact he_F
  have hEsFl : E[sFlv]'(by wr_omega) = idx.T.outerFlag.1 := by rw [← List.getD_eq_getElem _ 0]; exact he_out
  have hsubR : sMv - sRv = idx.R.encode.length := by wr_omega
  -- Read header fields directly from opaque `E` (zero `cylParts` unfolding!)
  sep_step; rw [hE1]
  sep_step; rw [hEs0]
  sep_step; have hK' : K = idx.K := by rw [hK, ← List.getD_eq_getElem _ 0]; exact he_K
  subst hK'
  sep_step; have hnc' : nc = idx.R.cells.length := by rw [hnc, ← List.getD_eq_getElem _ 0]; exact he_nc
  subst hnc'
  sep_step; rw [hE2]
  sep_step; rw [hEsG]
  sep_step; have hm' : m = idx.S.graph.m := by rw [hm, ← List.getD_eq_getElem _ 0]; exact he_m
  subst hm'
  sep_step; rw [hE4]
  sep_step; rw [hE5]
  sep_step; rw [hsubR]
  sep_step; rw [hEsR]
  sep_step
  sep_step; rw [hEsM]
  sep_step; rw [hE6]
  sep_step; rw [hEsFl]
  sep_step; have hctr' : centerF = idx.T.centerFlag.1 := by rw [hcenterF, ← List.getD_eq_getElem _ 0]; exact he_ctr
  subst hctr'
  -- Clear all 39 header-reading facts so `omega` stays tiny during pointer bumps
  clear hst0 hst1 hst3 hst4 hst5 he_s he_K he_nc he_n he_m he_fR he_F he_out he_ctr
    hE1 hE2 hE4 hE5 hE6 hEs0 hEsG hEsR hEsM hEsFl hsubR hE_gt6 hle0 hle1 hle3 hle4 hle5 hsucc3
    hGenc_len hMenc_len hR_mapF hfm_le hpF_le hvF_le heF_le hK hnc hm hcenterF
  -- Run the 8 compact pointer bumps up to `write10` calls
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let Fv := idx.T.map.F; let ncv := idx.R.cells.length
  let rCapv := idx.R.encode.length; let nv := idx.S.graph.n; let mv := idx.S.graph.m
  let pT0 := hp + 30
  have houter_lt : idx.T.outerFlag.1 < Fv := idx.T.outerFlag.2
  have hcenter_lt : idx.T.centerFlag.1 < Fv := idx.T.centerFlag.2
  have hcur_le : cur ≤ hp + lcRunCropInitSpace E.length := by
    dsimp only [lcRunCropInitSpace]; wr_omega
  sep_apply (show Assn.free hp 30 = Assn.list hp ([] ++ List.replicate 30 0) from rfl)
  sep_step from (⟨[], 30, pT0, pT0 + Fv, pT0 + 2 * Fv, pT0 + 3 * Fv, pT0 + 4 * Fv,
    pT0 + 5 * Fv, pT0 + 6 * Fv, pT0 + 7 * Fv, pT0 + 8 * Fv, pFace⟩ : Write10Input)
  sep_step from (⟨[pT0, pT0 + Fv, pT0 + 2 * Fv, pT0 + 3 * Fv, pT0 + 4 * Fv,
    pT0 + 5 * Fv, pT0 + 6 * Fv, pT0 + 7 * Fv, pT0 + 8 * Fv, pFace], 20,
    pFace + ncv, pPF, pPF + rCapv, pVF, pVF + rCapv,
    pEF, pEF + rCapv, pC0 + 3 * ncv, pEC, pEC + mv⟩ : Write10Input)
  sep_step from (⟨[pT0, pT0 + Fv, pT0 + 2 * Fv, pT0 + 3 * Fv, pT0 + 4 * Fv,
    pT0 + 5 * Fv, pT0 + 6 * Fv, pT0 + 7 * Fv, pT0 + 8 * Fv, pFace,
    pFace + ncv, pPF, pPF + rCapv, pVF, pVF + rCapv,
    pEF, pEF + rCapv, pC0 + 3 * ncv, pEC, pEC + mv], 10,
    idx.s, idx.K, ncv, nv, mv, Fv,
    idx.T.outerFlag.1, idx.T.centerFlag.1, rCapv, sGv⟩ : Write10Input)
  let wp : LcRunCropWorkPtrs :=
    { pWork := hp, pT0 := pT0, pT1 := pT0 + Fv, pT2 := pT0 + 2 * Fv, pLb := pT0 + 3 * Fv,
      pPT0 := pT0 + 4 * Fv, pPT1 := pT0 + 5 * Fv, pPT2 := pT0 + 6 * Fv, pPLab := pT0 + 7 * Fv,
      pNodeMask := pT0 + 8 * Fv,
      pFace := pFace, pNp := pFace + ncv, pPF := pPF, pPO := pPF + rCapv,
      pVF := pVF, pVO := pVF + rCapv, pEF := pEF, pEO := pEF + rCapv,
      pChTab := pC0 + 3 * ncv, pEdgeCell := pEC, pShr := pEC + mv }
  have hdesc_eq : ((([] ++ [pT0, pT0 + Fv, pT0 + 2 * Fv, pT0 + 3 * Fv, pT0 + 4 * Fv,
      pT0 + 5 * Fv, pT0 + 6 * Fv, pT0 + 7 * Fv, pT0 + 8 * Fv, pFace]) ++
      [pFace + ncv, pPF, pPF + rCapv, pVF, pVF + rCapv,
       pEF, pEF + rCapv, pC0 + 3 * ncv, pEC, pEC + mv]) ++
      [idx.s, idx.K, ncv, nv, mv, Fv,
       idx.T.outerFlag.1, idx.T.centerFlag.1, rCapv, sGv] ++
      List.replicate (10 - 10) 0) = lcRunCropWorkDesc idx wp := by
    rw [hLinks.2.1]; rfl
  sep_apply (congrArg (Assn.list hp) hdesc_eq)
  wr_set mapSz : ℕ := 8 * Fv + nv
  wr_set cellsSz : ℕ := 2 * ncv + 3 * (rCapv + (ncv + 1)) + 13 * ncv + mv + ncv
  have htot_le : 30 + mapSz + cellsSz ≤ lcRunCropInitSpace E.length := by
    dsimp only [mapSz, cellsSz, Fv, nv, ncv, rCapv, mv, lcRunCropInitSpace]; wr_omega
  sep_apply (lcRun_free_split (hp + 30) mapSz (lcRunCropInitSpace E.length + rem - 30) (by wr_omega))
  sep_apply (lcRun_free_split (hp + 30 + mapSz) cellsSz (lcRunCropInitSpace E.length + rem - 30 - mapSz) (by wr_omega))
  sep_apply (lcRun_free_split (hp + 30 + mapSz + cellsSz) rem
    (lcRunCropInitSpace E.length + rem - 30 - mapSz - cellsSz) (by wr_omega))
  -- Split `mapSz` into 9 buffers and call `initMap`
  have hsplitMap : Assn.free (hp + 30) mapSz =
      Assn.free pT0 Fv * Assn.free (pT0 + Fv) Fv * Assn.free (pT0 + 2 * Fv) Fv *
      Assn.free (pT0 + 3 * Fv) Fv * Assn.free (pT0 + 4 * Fv) Fv * Assn.free (pT0 + 5 * Fv) Fv *
      Assn.free (pT0 + 6 * Fv) Fv * Assn.free (pT0 + 7 * Fv) Fv * Assn.free (pT0 + 8 * Fv) nv := by
    have hms : mapSz = Fv + Fv + Fv + Fv + Fv + Fv + Fv + Fv + nv := by dsimp only [mapSz]; wr_omega
    rw [hms]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; dsimp only [pT0]; wr_omega)
  sep_apply hsplitMap
  sep_apply (congrArg (Assn.list pCyl) hLinks.1.symm)
  have hpCyl0 : pCyl + idx.cylEnc.length < 2 ^ w := hLinks.1.symm ▸ hpCyl
  have h2cyl0 : idx.cylEnc.length + idx.cylEnc.length < 2 ^ w := hLinks.1.symm ▸ h2cyl
  have hsMv_eq : sMv = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 4 := hLinks.2.2.2
  sep_step from idx
  clear hsMv_eq h_4
  sep_apply (show Assn.list pT0 (tab Fv idx.T.map.t0N) *
      Assn.list (pT0 + Fv) (tab Fv idx.T.map.t1N) *
      Assn.list (pT0 + 2 * Fv) (tab Fv idx.T.map.t2N) *
      Assn.list (pT0 + 3 * Fv) (tab Fv idx.T.map.labN) *
      Assn.list (pT0 + 4 * Fv) (mapT0Table idx.T.map.toMap) *
      Assn.list (pT0 + 5 * Fv) (mapT1Table idx.T.map.toMap) *
      Assn.list (pT0 + 6 * Fv) (mapT2Table idx.T.map.toMap) *
      Assn.list (pT0 + 7 * Fv) (nodeMapLabTable idx.T.map) *
      Assn.list (pT0 + 8 * Fv) (lcNodeMaskDet idx.T.map nv) = lcRunCropMapAssn idx wp from rfl)
  -- Split `cellsSz` into 14 buffers and call `initCells`
  sep_step
  have hsplitCells : Assn.free (hp + 30 + mapSz) cellsSz =
      Assn.free pFace ncv * Assn.free (pFace + ncv) ncv *
      Assn.free pPF rCapv * Assn.free (pPF + rCapv) (ncv + 1) *
      Assn.free pVF rCapv * Assn.free (pVF + rCapv) (ncv + 1) *
      Assn.free pEF rCapv * Assn.free (pEF + rCapv) (ncv + 1) *
      Assn.free pC0 ncv * Assn.free (pC0 + ncv) ncv *
      Assn.free (pC0 + 2 * ncv) ncv * Assn.free (pC0 + 3 * ncv) (10 * ncv) *
      Assn.free pEC mv * Assn.free (pEC + mv) ncv := by
    have h0 : hp + 30 + mapSz = pFace := by dsimp only [mapSz, Fv, nv]; wr_omega
    generalize hncv1 : ncv + 1 = ncv1
    have hcs : cellsSz = ncv + ncv + rCapv + ncv1 + rCapv + ncv1 +
        rCapv + ncv1 + ncv + ncv + ncv + 10 * ncv + mv + ncv := by
      dsimp only [cellsSz]; wr_omega
    rw [h0, hcs]; simp only [Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (congr 1; dsimp only [Fv, nv, ncv, rCapv, mv] at hncv1 ⊢; wr_omega)
  sep_apply hsplitCells
  have hsRv_eq : sRv = partStart (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P) 3 := hLinks.2.2.1
  sep_step from idx
  clear hsRv_eq hpCyl0 h2cyl0 hsplitMap hsplitCells hdesc_eq h_1 h_2 h_3 htot_le
  sep_apply (show Assn.list pFace (idx.R.cells.map Cell.face) *
      Assn.list (pFace + ncv) (idx.R.cells.map fun c => c.ports.length) *
      Assn.list pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (rCapv - (idx.R.cells.map Cell.ports).flatten.length) 0) *
      Assn.list (pPF + rCapv) (csrListOffs (idx.R.cells.map Cell.ports)) *
      Assn.list pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (rCapv - (idx.R.cells.map Cell.verts).flatten.length) 0) *
      Assn.list (pVF + rCapv) (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (rCapv - (idx.R.cells.map Cell.edges).flatten.length) 0) *
      Assn.list (pEF + rCapv) (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list (pC0 + 3 * ncv) (lcChordTabDet idx.R.cells fun k =>
        (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
      Assn.list pEC (lcEdgeCellTabDet idx.R.cells mv) *
      Assn.list (pEC + mv) (List.ofFn fun i : Fin ncv => (idx.T.shrunkFace idx.arcChoice i).1) =
      lcRunCropCellsAssn idx wp from rfl)
  sep_apply (show Assn.list hp (lcRunCropWorkDesc idx wp) * lcRunCropMapAssn idx wp *
      lcRunCropCellsAssn idx wp = lcRunCropWorkAssn idx wp from rfl)
  sep_apply (show Assn.free (hp + 30 + mapSz + cellsSz) rem = Assn.free cur rem by
    congr 1; dsimp only [mapSz, cellsSz, Fv, nv, ncv, rCapv, mv]; wr_omega)
  have hwp_fits : wp.Fits idx w :=
    lcRunCropInit_fits_helper hhp hF_le hR_le hn_le hm_le hnc_le hpFace hpPF hpVF hpEF hpC0 hpEC hcur
  have hcur_le0 : cur ≤ hp + lcRunCropInitSpace idx.cylEnc.length := hLinks.1.symm ▸ hcur_le
  have hEL : idx.cylEnc.length = E.length := congrArg List.length hLinks.1
  dsimp only [lcWrite10Cost, lcRunCropInitMapCost, lcRunCropInitCellsCost, lcRunCropInitCost] at *
  sep_step

end MinorDecomp
