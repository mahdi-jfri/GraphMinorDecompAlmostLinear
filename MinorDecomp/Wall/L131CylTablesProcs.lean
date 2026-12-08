module

public import MinorDecomp.Wall.L131CylTablesRefine
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Map and Cell Unpacking Procedures for the Lemma 13.1 Cylinder Tables

This file implements and verifies `l131UnpackMap` and `l131UnpackCells` (with single-loop helpers
`l131StorePortCode`, `l131CopySlice`, `l131MarkEdges`, `l131UnpackOneCell`) for piece c-2 of the
cylinder-words program of Lemma 13.1 (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026). Together with `l131RefineWithBase` (re-exported from
`L131CylTablesRefine`), these are the three worker procedures of `l131CylTables`:

1. `l131UnpackMap`: reads `R.map` from `R.encode` into padded tables `tab cap R.map.t0N`,
   `tab cap R.map.t1N`, `tab cap R.map.t2N`, `tab cap R.map.labN` and populates the exact
   node-indicator table `l131IsNodeTable R.map n` (handling unlabeled flags `R.map.lab z = none`),
   in `O(R.map.F + 1)` time.
2. `l131UnpackCells`: scans `R.cells` from `R.encode` without relabeling into `pPO`
   (`offsets nC fP`), `pPD` (`R.cells.flatMap Cell.ports`), `pFace`, `pNPorts`, `pP0`, `pP1`, `pP2`,
   and `pEC` (`edgeToCellPrefix R.cells m nC`), returning `R.center`, in `O(R.encode.length + 1)`
   time.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

private lemma c1_list_set_pref_at {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

private lemma c1_getD_drop_take (L : List ℕ) (a k t : ℕ) (hak : a + k ≤ L.length) (htk : t < k) :
    ((L.drop a).take k).getD t 0 = L.getD (a + t) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
      List.getElem_take, List.getElem_drop]

private lemma c1_cell_enc_rem_step (R : Rendition) (i : ℕ) (hi : i < R.cells.length) :
    let c := R.cells[i]'hi
    ((R.cells.take (i + 1)).flatMap Cell.encode).length =
      ((R.cells.take i).flatMap Cell.encode).length +
        (c.ports.length + c.verts.length + c.edges.length + 4) := by
  intro c
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.length_append,
      List.flatMap_singleton, cell_encode_length]

@[expose] public section

/-! ## 1. `l131UnpackMap`: Map Tables (`tab cap`) and Exact `isNode` Array -/

/-- Unpack `R.map` from `R.encode` into padded tables `t0, t1, t2, lab` of capacity `capF`
(storing `labCode` in `labPtr`) and mark `isNodePtr[v] := 1` for every labeled flag `v`.
Returns `R.map.F`. -/
wram_def l131UnpackMap (rPtr, t0Ptr, t1Ptr, t2Ptr, labPtr, isNodePtr) {
  f0 := mem[rPtr + 0]
  off1 := 1 + f0
  off2 := off1 + f0
  off3 := off2 + f0
  for z in 0 .. f0 {
    a0 := mem[rPtr + 1 + z]
    mem[t0Ptr + z] := a0
    a1 := mem[rPtr + off1 + z]
    mem[t1Ptr + z] := a1
    a2 := mem[rPtr + off2 + z]
    mem[t2Ptr + z] := a2
    code := mem[rPtr + off3 + z]
    mem[labPtr + z] := code
    if code == 0 {
      v := 0
    } else {
      v := code - 1
      mem[isNodePtr + v] := 1
    }
  }
  return f0
}

/-- Specification of `l131UnpackMap`. -/
def l131UnpackMapSpec (w : ℕ) : Spec (Rendition × ℕ × ℕ) where
  pre := fun (R, capF, nG) args =>
    ⨆ (pR : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pIsN : ℕ),
      ⌜args = [pR, pT0, pT1, pT2, pLab, pIsN] ∧
        R.map.F ≤ capF ∧
        (∀ v, R.map.IsNode v → v < nG) ∧
        pR + R.encode.length < 2 ^ w ∧
        pT0 + capF < 2 ^ w ∧ pT1 + capF < 2 ^ w ∧ pT2 + capF < 2 ^ w ∧ pLab + capF < 2 ^ w ∧
        pIsN + nG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pR R.encode *
      Assn.free pT0 capF * Assn.free pT1 capF * Assn.free pT2 capF * Assn.free pLab capF *
      Assn.free pIsN nG
  post := fun (R, capF, nG) args ret =>
    ⨆ (pR : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pIsN : ℕ),
      ⌜args = [pR, pT0, pT1, pT2, pLab, pIsN] ∧ ret = R.map.F⌝ *
      Assn.list pR R.encode *
      Assn.list pT0 (tab capF R.map.t0N) *
      Assn.list pT1 (tab capF R.map.t1N) *
      Assn.list pT2 (tab capF R.map.t2N) *
      Assn.list pLab (tab capF R.map.labN) *
      Assn.list pIsN (l131IsNodeTable R.map nG)

/-- Linear step bound for `l131UnpackMap`. -/
def l131UnpackMapCost (F : ℕ) : ℕ := 140 * F + 60

/-! ## 2. Single-Loop Helpers for `l131UnpackCells` -/

/-- Store `cellPortCode c j` at `pPj + i` when `j < kp` (leaving `0` from `Assn.free` otherwise). -/
wram_def l131StorePortCode (rPtr, pos, kp, j, i, pPj) {
  if j < kp {
    u := mem[rPtr + pos + j]
    mem[pPj + i] := u + 1
    return 0
  } else {
    return 0
  }
}

/-- Specification of `l131StorePortCode`. -/
def l131StorePortCodeSpec (w : ℕ) : Spec (List ℕ × ℕ × List Cell × ℕ × ℕ) where
  pre := fun (S, pos, cells, j, i) args =>
    let nC := cells.length
    let c := cells.getD i emptyCell
    ⨆ (pS : ℕ) (pPj : ℕ),
      ⌜args = [pS, pos, c.ports.length, j, i, pPj] ∧
        i < nC ∧
        pos + c.ports.length ≤ S.length ∧
        (S.drop pos).take c.ports.length = c.ports ∧
        (∀ u ∈ c.ports, u + 1 < 2 ^ w) ∧
        j < 2 ^ w ∧
        pS + S.length < 2 ^ w ∧ pPj + nC < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pS S *
      Assn.list pPj ((cells.map fun c => cellPortCode c j).take i ++ (List.replicate nC 0).drop i)
  post := fun (S, pos, cells, j, i) args ret =>
    let nC := cells.length
    let c := cells.getD i emptyCell
    ⨆ (pS : ℕ) (pPj : ℕ),
      ⌜args = [pS, pos, c.ports.length, j, i, pPj] ∧ ret = 0⌝ *
      Assn.list pS S *
      Assn.list pPj ((cells.map fun c => cellPortCode c j).take (i + 1) ++
        (List.replicate nC 0).drop (i + 1))

def l131StorePortCodeCost : ℕ := 35

/-- Copy `len` words from `src + srcOff` to `dst + dstOff`. -/
wram_def l131CopySlice (src, srcOff, len, dst, dstOff) {
  for t in 0 .. len {
    u := mem[src + srcOff + t]
    mem[dst + dstOff + t] := u
  }
  return 0
}

/-- Specification of `l131CopySlice`. -/
def l131CopySliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (S, srcOff, len, dst, dstOff) args =>
    ⨆ (pS : ℕ) (pD : ℕ),
      ⌜args = [pS, srcOff, len, pD, dstOff] ∧
        srcOff + len ≤ S.length ∧
        dstOff + len ≤ dst.length ∧
        pS + S.length < 2 ^ w ∧ pD + dst.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pD dst
  post := fun (S, srcOff, len, dst, dstOff) args ret =>
    ⨆ (pS : ℕ) (pD : ℕ),
      ⌜args = [pS, srcOff, len, pD, dstOff] ∧ ret = 0⌝ *
      Assn.list pS S *
      Assn.list pD (dst.take dstOff ++ (S.drop srcOff).take len ++ dst.drop (dstOff + len))

def l131CopySliceCost (len : ℕ) : ℕ := 40 * len + 25

/-- Mark `eToC[e] := cellIdx` for the `len` edges starting at `src + srcOff`. -/
wram_def l131MarkEdges (src, srcOff, len, cellIdx, eToC) {
  for t in 0 .. len {
    e := mem[src + srcOff + t]
    mem[eToC + e] := cellIdx
  }
  return 0
}

/-- Specification of `l131MarkEdges`. -/
def l131MarkEdgesSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (S, srcOff, len, cellIdx, eToC) args =>
    ⨆ (pS : ℕ) (pEC : ℕ),
      ⌜args = [pS, srcOff, len, cellIdx, pEC] ∧
        srcOff + len ≤ S.length ∧
        cellIdx < 2 ^ w ∧
        (∀ t < len, S.getD (srcOff + t) 0 < eToC.length) ∧
        pS + S.length < 2 ^ w ∧ pEC + eToC.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pEC eToC
  post := fun (S, srcOff, len, cellIdx, eToC) args ret =>
    ⨆ (pS : ℕ) (pEC : ℕ),
      ⌜args = [pS, srcOff, len, cellIdx, pEC] ∧ ret = 0⌝ *
      Assn.list pS S *
      Assn.list pEC (markEdgesFold eToC ((S.drop srcOff).take len) cellIdx len)

def l131MarkEdgesCost (len : ℕ) : ℕ := 40 * len + 25

/-! ## 3. `l131UnpackOneCell` and `l131UnpackCells` -/

/-- Unpack cell `i` starting at `pos` inside `rPtr`, writing its terminals into CSR `(pPO, pPD)`,
its terminal count and first three terminal codes into `(pNPorts, pP0, pP1, pP2)`, skipping its
vertex list, marking `pEC[e] := i` for its edges, and storing `pFace[i]`. Returns
`cellEncOffset R (i + 1)`. -/
wram_def l131UnpackOneCell (portP copyP markP : ℕ)
    (rPtr, pos, i, pPO, pPD, pFace, pNPorts, pP0, pP1, pP2, pEC) {
  dstP := mem[pPO + i]
  kp := mem[rPtr + pos]
  pos := pos + 1
  mem[pNPorts + i] := kp
  tmp := portP(rPtr, pos, kp, 0, i, pP0)
  tmp := portP(rPtr, pos, kp, 1, i, pP1)
  tmp := portP(rPtr, pos, kp, 2, i, pP2)
  tmp := copyP(rPtr, pos, kp, pPD, dstP)
  dstP := dstP + kp
  pos := pos + kp
  mem[pPO + i + 1] := dstP
  kv := mem[rPtr + pos]
  pos := pos + 1 + kv
  ke := mem[rPtr + pos]
  pos := pos + 1
  tmp := markP(rPtr, pos, ke, i, pEC)
  pos := pos + ke
  fc := mem[rPtr + pos]
  pos := pos + 1
  mem[pFace + i] := fc
  return pos
}

/-- Bundled state for `l131UnpackOneCell`. -/
structure L131UnpackOneState where
  R : Rendition
  capP : ℕ
  mC : ℕ
  i : ℕ

/-- Specification of `l131UnpackOneCell`. -/
def l131UnpackOneCellSpec (w : ℕ) : Spec L131UnpackOneState where
  pre := fun s args =>
    let nC := s.R.cells.length
    let fP := fun k => (s.R.cells.getD k emptyCell).ports
    ⨆ (pR : ℕ) (pPO : ℕ) (pPD : ℕ) (pFace : ℕ) (pNP : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pEC : ℕ),
      ⌜args = [pR, cellEncOffset s.R s.i, s.i, pPO, pPD, pFace, pNP, pP0, pP1, pP2, pEC] ∧
        s.i < nC ∧
        start fP (s.i + 1) ≤ s.capP ∧
        (∀ c ∈ s.R.cells, (∀ u ∈ c.ports, u + 1 < 2 ^ w) ∧ (∀ e ∈ c.edges, e < s.mC)) ∧
        pR + s.R.encode.length < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pPD + s.capP < 2 ^ w ∧
        pFace + nC < 2 ^ w ∧ pNP + nC < 2 ^ w ∧
        pP0 + nC < 2 ^ w ∧ pP1 + nC < 2 ^ w ∧ pP2 + nC < 2 ^ w ∧
        pEC + s.mC < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pR s.R.encode *
      Assn.list pPO (csrOffPref fP s.i ++ (List.replicate (nC + 1) 0).drop (s.i + 1)) *
      Assn.list pPD (csrFlatPref fP s.i ++ (List.replicate s.capP 0).drop (start fP s.i)) *
      Assn.list pFace ((s.R.cells.map Cell.face).take s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pNP ((s.R.cells.map fun c => c.ports.length).take s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pP0 ((s.R.cells.map fun c => cellPortCode c 0).take s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pP1 ((s.R.cells.map fun c => cellPortCode c 1).take s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pP2 ((s.R.cells.map fun c => cellPortCode c 2).take s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pEC (edgeToCellPrefix s.R.cells s.mC s.i)
  post := fun s args ret =>
    let nC := s.R.cells.length
    let fP := fun k => (s.R.cells.getD k emptyCell).ports
    ⨆ (pR : ℕ) (pPO : ℕ) (pPD : ℕ) (pFace : ℕ) (pNP : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pEC : ℕ),
      ⌜args = [pR, cellEncOffset s.R s.i, s.i, pPO, pPD, pFace, pNP, pP0, pP1, pP2, pEC] ∧
        ret = cellEncOffset s.R (s.i + 1)⌝ *
      Assn.list pR s.R.encode *
      Assn.list pPO (csrOffPref fP (s.i + 1) ++ (List.replicate (nC + 1) 0).drop (s.i + 1 + 1)) *
      Assn.list pPD (csrFlatPref fP (s.i + 1) ++ (List.replicate s.capP 0).drop (start fP (s.i + 1))) *
      Assn.list pFace ((s.R.cells.map Cell.face).take (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pNP ((s.R.cells.map fun c => c.ports.length).take (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pP0 ((s.R.cells.map fun c => cellPortCode c 0).take (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pP1 ((s.R.cells.map fun c => cellPortCode c 1).take (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pP2 ((s.R.cells.map fun c => cellPortCode c 2).take (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pEC (edgeToCellPrefix s.R.cells s.mC (s.i + 1))

def l131UnpackOneCellCost (s : L131UnpackOneState) : ℕ :=
  let c := s.R.cells.getD s.i emptyCell
  l131CopySliceCost c.ports.length + l131MarkEdgesCost c.edges.length + 260

/-- Unpack all cells of `R.encode` without relabeling, returning `R.center`. -/
wram_def l131UnpackCells (unpackOneP : ℕ)
    (rPtr, pPO, pPD, pFace, pNPorts, pP0, pP1, pP2, pEC) {
  f0 := mem[rPtr + 0]
  pos := 1 + 4 * f0 + 1
  nC := mem[rPtr + pos]
  pos := pos + 1
  mem[pPO + 0] := 0
  for i in 0 .. nC {
    pos := unpackOneP(rPtr, pos, i, pPO, pPD, pFace, pNPorts, pP0, pP1, pP2, pEC)
    tmp := 0
  }
  ctr := mem[rPtr + pos]
  return ctr
}

/-- Specification of `l131UnpackCells`. -/
def l131UnpackCellsSpec (w : ℕ) : Spec (Rendition × ℕ × ℕ) where
  pre := fun (R, capP, mC) args =>
    let nC := R.cells.length
    ⨆ (pR : ℕ) (pPO : ℕ) (pPD : ℕ) (pFace : ℕ) (pNP : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pEC : ℕ),
      ⌜args = [pR, pPO, pPD, pFace, pNP, pP0, pP1, pP2, pEC] ∧
        (R.cells.flatMap Cell.ports).length ≤ capP ∧
        (∀ c ∈ R.cells, (∀ u ∈ c.ports, u + 1 < 2 ^ w) ∧ (∀ e ∈ c.edges, e < mC)) ∧
        pR + R.encode.length < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pPD + capP < 2 ^ w ∧
        pFace + nC < 2 ^ w ∧ pNP + nC < 2 ^ w ∧
        pP0 + nC < 2 ^ w ∧ pP1 + nC < 2 ^ w ∧ pP2 + nC < 2 ^ w ∧
        pEC + mC < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pR R.encode *
      Assn.free pPO (nC + 1) * Assn.free pPD capP *
      Assn.free pFace nC * Assn.free pNP nC *
      Assn.free pP0 nC * Assn.free pP1 nC * Assn.free pP2 nC *
      Assn.free pEC mC
  post := fun (R, capP, mC) args ret =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    ⨆ (pR : ℕ) (pPO : ℕ) (pPD : ℕ) (pFace : ℕ) (pNP : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pEC : ℕ),
      ⌜args = [pR, pPO, pPD, pFace, pNP, pP0, pP1, pP2, pEC] ∧ ret = R.center⌝ *
      Assn.list pR R.encode *
      Assn.list pPO (offsets nC fP) *
      Assn.list pPD (R.cells.flatMap Cell.ports) *
      Assn.free (pPD + (R.cells.flatMap Cell.ports).length) (capP - (R.cells.flatMap Cell.ports).length) *
      Assn.list pFace (R.cells.map Cell.face) *
      Assn.list pNP (R.cells.map fun c => c.ports.length) *
      Assn.list pP0 (R.cells.map fun c => cellPortCode c 0) *
      Assn.list pP1 (R.cells.map fun c => cellPortCode c 1) *
      Assn.list pP2 (R.cells.map fun c => cellPortCode c 2) *
      Assn.list pEC (edgeToCellPrefix R.cells mC nC)

def l131UnpackCellsCost (rLen : ℕ) : ℕ := 100 * rLen + 100

end

/-! ## 4. Verification Theorems -/

/-- `l131UnpackMap` meets `l131UnpackMapSpec` in `140 * R.map.F + 60` steps. -/
public theorem l131UnpackMap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131UnpackMap) :
    Meets w p f ((l131UnpackMapSpec w).withCost fun x _ => l131UnpackMapCost x.1.map.F) := by
  sep_enter ⟨R, capF, nG⟩ with hFcap hNodeLt hpR hpT0 hpT1 hpT2 hpLab hpIsN hw1
  dsimp only [l131UnpackMapCost]
  let F0 := R.map.F
  let D := List.replicate capF 0
  have hDlen : D.length = capF := List.length_replicate
  obtain ⟨hRlen, hF0_get, hmap_get, _, _, _⟩ := rendition_encode_map_getElem R
  have hT0_l : (mapT0Table R.map.toMap).length = F0 := mapT0Table_length _
  have hT1_l : (mapT1Table R.map.toMap).length = F0 := mapT1Table_length _
  have hT2_l : (mapT2Table R.map.toMap).length = F0 := mapT2Table_length _
  have hLC_l : (nodeMapLabCodeTable R.map).length = F0 := nodeMapLabCodeTable_length _
  let prefT0 (k : ℕ) := (mapT0Table R.map.toMap).take k ++ D.drop k
  let prefT1 (k : ℕ) := (mapT1Table R.map.toMap).take k ++ D.drop k
  let prefT2 (k : ℕ) := (mapT2Table R.map.toMap).take k ++ D.drop k
  let prefLC (k : ℕ) := (nodeMapLabCodeTable R.map).take k ++ D.drop k
  have hfT0 : Assn.free pT0 capF = Assn.list pT0 (prefT0 0) := by simp [Assn.free, prefT0, D]
  have hfT1 : Assn.free pT1 capF = Assn.list pT1 (prefT1 0) := by simp [Assn.free, prefT1, D]
  have hfT2 : Assn.free pT2 capF = Assn.list pT2 (prefT2 0) := by simp [Assn.free, prefT2, D]
  have hfLC : Assn.free pLab capF = Assn.list pLab (prefLC 0) := by simp [Assn.free, prefLC, D]
  have hfIsN : Assn.free pIsN nG = Assn.list pIsN (l131IsNodePrefix R.map nG 0) := rfl
  sep_apply hfT0; sep_apply hfT1; sep_apply hfT2; sep_apply hfLC; sep_apply hfIsN
  sep_step; try subst f0; rw [hF0_get]
  sep_step; try subst off1
  sep_step; try subst off2
  sep_step; try subst off3
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pR, pT0, pT1, pT2, pLab, pIsN, F0, 1 + F0, 1 + F0 + F0, 1 + F0 + F0 + F0, z,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     z ≤ F0,
     120 * (F0 - z) + 15,
     [Assn.list pR R.encode,
      Assn.list pT0 (prefT0 z), Assn.list pT1 (prefT1 z), Assn.list pT2 (prefT2 z),
      Assn.list pLab (prefLC z), Assn.list pIsN (l131IsNodePrefix R.map nG z)]⟩) with st
  · have hz : z < F0 := by wr_omega
    obtain ⟨ht0_g, ht1_g, ht2_g, hlc_g⟩ := hmap_get ⟨z, hz⟩
    have hpt0_l : (prefT0 z).length = capF := by simp [prefT0, hT0_l, hDlen]; wr_omega
    have hpt1_l : (prefT1 z).length = capF := by simp [prefT1, hT1_l, hDlen]; wr_omega
    have hpt2_l : (prefT2 z).length = capF := by simp [prefT2, hT2_l, hDlen]; wr_omega
    have hplc_l : (prefLC z).length = capF := by simp [prefLC, hLC_l, hDlen]; wr_omega
    have hisn_l : (l131IsNodePrefix R.map nG z).length = nG := l131IsNodePrefix_length R.map nG z
    have hR_t0 : (mapT0Table R.map.toMap)[z]'(by rw [hT0_l]; exact hz) = (R.map.t0 ⟨z, hz⟩).1 := by
      simp [mapT0Table]
    have hR_t1 : (mapT1Table R.map.toMap)[z]'(by rw [hT1_l]; exact hz) = (R.map.t1 ⟨z, hz⟩).1 := by
      simp [mapT1Table]
    have hR_t2 : (mapT2Table R.map.toMap)[z]'(by rw [hT2_l]; exact hz) = (R.map.t2 ⟨z, hz⟩).1 := by
      simp [mapT2Table]
    have hR_lc : (nodeMapLabCodeTable R.map)[z]'(by rw [hLC_l]; exact hz) =
        labCode (R.map.lab ⟨z, hz⟩) := by
      simp [nodeMapLabCodeTable]
    have hsetT0 : (prefT0 z).set z (R.map.t0 ⟨z, hz⟩).1 = prefT0 (z + 1) := by
      have h1 := c1_list_set_pref_at (D := D) (pref := (mapT0Table R.map.toMap).take z) (i := z)
        (v := (R.map.t0 ⟨z, hz⟩).1) (by simp [hT0_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR_t0, List.take_succ_eq_append_getElem]
    have hsetT1 : (prefT1 z).set z (R.map.t1 ⟨z, hz⟩).1 = prefT1 (z + 1) := by
      have h1 := c1_list_set_pref_at (D := D) (pref := (mapT1Table R.map.toMap).take z) (i := z)
        (v := (R.map.t1 ⟨z, hz⟩).1) (by simp [hT1_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR_t1, List.take_succ_eq_append_getElem]
    have hsetT2 : (prefT2 z).set z (R.map.t2 ⟨z, hz⟩).1 = prefT2 (z + 1) := by
      have h1 := c1_list_set_pref_at (D := D) (pref := (mapT2Table R.map.toMap).take z) (i := z)
        (v := (R.map.t2 ⟨z, hz⟩).1) (by simp [hT2_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR_t2, List.take_succ_eq_append_getElem]
    have hsetLC : (prefLC z).set z (labCode (R.map.lab ⟨z, hz⟩)) = prefLC (z + 1) := by
      have h1 := c1_list_set_pref_at (D := D) (pref := (nodeMapLabCodeTable R.map).take z) (i := z)
        (v := labCode (R.map.lab ⟨z, hz⟩)) (by simp [hLC_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR_lc, List.take_succ_eq_append_getElem]
    have he1 : R.encode[z + 1]'(by wr_omega) = (R.map.t0 ⟨z, hz⟩).1 := by
      convert ht0_g using 2; dsimp only; wr_omega
    have he2 : R.encode[F0 + z + 1]'(by wr_omega) = (R.map.t1 ⟨z, hz⟩).1 := by
      convert ht1_g using 2; dsimp only; wr_omega
    have he3 : R.encode[F0 + F0 + z + 1]'(by wr_omega) = (R.map.t2 ⟨z, hz⟩).1 := by
      convert ht2_g using 2; dsimp only; wr_omega
    have he4 : R.encode[F0 + F0 + F0 + z + 1]'(by wr_omega) = labCode (R.map.lab ⟨z, hz⟩) := by
      have : R.encode[F0 + F0 + F0 + z + 1]'(by wr_omega) = R.encode[1 + 3 * F0 + z]'(by wr_omega) := by
        congr 1; wr_omega
      rw [this, hlc_g]
    sep_step; subst a0; rw [he1]
    sep_step; rw [hsetT0]
    sep_step; subst a1; rw [he2]
    sep_step; rw [hsetT1]
    sep_step; subst a2; rw [he3]
    sep_step; rw [hsetT2]
    sep_step; subst code; rw [he4]
    sep_step; rw [hsetLC]
    sep_step
    · have hnone : R.map.lab ⟨z, hz⟩ = none := by
        rcases Option.eq_none_or_eq_some (R.map.lab ⟨z, hz⟩) with h | ⟨u, h⟩
        · exact h
        · rw [h] at hcond; simp [labCode] at hcond
      have hsame : l131IsNodePrefix R.map nG z = l131IsNodePrefix R.map nG (z + 1) := by
        have hz' : z < R.map.F := hz
        simp only [l131IsNodePrefix, dite_eq_left hz', hnone]
      rw [hsame]
      sep_step
    · obtain ⟨vz, hvz⟩ : ∃ vz, R.map.lab ⟨z, hz⟩ = some vz := by
        rcases Option.eq_none_or_eq_some (R.map.lab ⟨z, hz⟩) with h | ⟨u, h⟩
        · rw [h] at hcond; exact absurd rfl hcond
        · exact ⟨u, h⟩
      have hvz_lt : vz < nG := hNodeLt vz ⟨⟨z, hz⟩, hvz⟩
      have hcode_eq : labCode (R.map.lab ⟨z, hz⟩) = vz + 1 := by rw [hvz]; rfl
      have hsetIsN : (l131IsNodePrefix R.map nG z).set vz 1 = l131IsNodePrefix R.map nG (z + 1) := by
        have hz' : z < R.map.F := hz
        simp only [l131IsNodePrefix, dite_eq_left hz', hvz]
      rw [hcode_eq]
      sep_step
      sep_step
  · have hfin0 : prefT0 F0 = tab capF R.map.t0N := by
      simp only [prefT0, List.take_of_length_le hT0_l.le, D, List.drop_replicate]
      exact (tab_t0N_eq R.map.toMap hFcap).symm
    have hfin1 : prefT1 F0 = tab capF R.map.t1N := by
      simp only [prefT1, List.take_of_length_le hT1_l.le, D, List.drop_replicate]
      exact (tab_t1N_eq R.map.toMap hFcap).symm
    have hfin2 : prefT2 F0 = tab capF R.map.t2N := by
      simp only [prefT2, List.take_of_length_le hT2_l.le, D, List.drop_replicate]
      exact (tab_t2N_eq R.map.toMap hFcap).symm
    have hfinL : prefLC F0 = tab capF R.map.labN := by
      simp only [prefLC, List.take_of_length_le hLC_l.le, D, List.drop_replicate]
      exact (tab_labN_eq R.map hFcap).symm
    have hfinN : l131IsNodePrefix R.map nG F0 = l131IsNodeTable R.map nG :=
      l131IsNodePrefix_eq_l131IsNodeTable R.map nG
    rw [hfin0, hfin1, hfin2, hfinL, hfinN]
    sep_step

/-- `l131StorePortCode` meets `l131StorePortCodeSpec` in `35` steps. -/
public theorem l131StorePortCode_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131StorePortCode) :
    Meets w p f ((l131StorePortCodeSpec w).withCost fun _ _ => l131StorePortCodeCost) := by
  sep_enter ⟨S, pos, cells, j, i⟩ with hi hpos_le hsl hportsW hjw hpS hpPj hw1
  dsimp only [l131StorePortCodeCost]
  let nC := cells.length
  let ci := cells[i]'hi
  have hci_getD : cells.getD i emptyCell = ci := List.getD_eq_getElem _ _ hi
  rw [hci_getD] at hpos_le hsl hportsW ⊢
  have hcur_l : ((cells.map fun c => cellPortCode c j).take i ++
      (List.replicate nC 0).drop i).length = nC := by
    simp [nC]; wr_omega
  sep_step
  · have hpos_j : pos + j < S.length := by wr_omega
    have hget_port : S[pos + j]'hpos_j = ci.ports[j]'hcond := by
      have h1 := c1_getD_drop_take S pos ci.ports.length j hpos_le hcond
      rw [hsl, List.getD_eq_getElem _ _ hcond, List.getD_eq_getElem _ _ (by wr_omega)] at h1
      exact h1.symm
    have hu_fit : ci.ports[j]'hcond + 1 < 2 ^ w := hportsW _ (List.getElem_mem hcond)
    have hset : ((cells.map fun c => cellPortCode c j).take i ++
        (List.replicate nC 0).drop i).set i (ci.ports[j]'hcond + 1) =
        (cells.map fun c => cellPortCode c j).take (i + 1) ++
          (List.replicate nC 0).drop (i + 1) := by
      have h1 := c1_list_set_pref_at (D := List.replicate nC 0)
        (pref := (cells.map fun c => cellPortCode c j).take i) (i := i)
        (v := ci.ports[j]'hcond + 1) (by simp; wr_omega) (by simp [nC]; wr_omega)
      rw [h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
      simp [cellPortCode, dite_eq_left hcond, ci]
    sep_step; subst u; rw [hget_port]
    sep_step; rw [hset]
    sep_step
  · have hsame : (cells.map fun c => cellPortCode c j).take i ++ (List.replicate nC 0).drop i =
        (cells.map fun c => cellPortCode c j).take (i + 1) ++ (List.replicate nC 0).drop (i + 1) := by
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega), List.append_assoc, List.singleton_append]
      congr 1
      have hpc0 : (cells.map fun c => cellPortCode c j)[i]'(by simp; wr_omega) = 0 := by
        have hj_not : ¬ j < (cells[i]'hi).ports.length := by dsimp only [ci] at hcond; wr_omega
        simp [cellPortCode, dite_eq_right hj_not]
      rw [hpc0]
      have hlt : i < (List.replicate nC 0).length := by simp [nC]; wr_omega
      rw [← List.cons_getElem_drop_succ (h := hlt)]; simp
    rw [hsame]
    sep_step

/-- `l131CopySlice` meets `l131CopySliceSpec` in `40 * len + 25` steps. -/
public theorem l131CopySlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131CopySlice) :
    Meets w p f ((l131CopySliceSpec w).withCost fun x _ => l131CopySliceCost x.2.2.1) := by
  sep_enter ⟨S, srcOff, len, dst, dstOff⟩ with hsle hdle hpS hpD hw1
  dsimp only [l131CopySliceCost]
  let slPref (k : ℕ) := (S.drop srcOff).take k
  have hsl_l : ∀ k ≤ len, (slPref k).length = k := fun k hk => by simp [slPref]; wr_omega
  have hinit : Assn.list pD dst = Assn.list pD (dst.take dstOff ++ slPref 0 ++ dst.drop (dstOff + 0)) := by
    simp [slPref, List.take_append_drop]
  sep_apply hinit
  sep_for (fun t (u_t : ℕ) =>
    ⟨[pS, srcOff, len, pD, dstOff, t, u_t],
     t ≤ len,
     25 * (len - t) + 12,
     [Assn.list pS S,
      Assn.list pD (dst.take dstOff ++ slPref t ++ dst.drop (dstOff + t))]⟩) with u_t
  · have ht : t < len := by wr_omega
    have hcur_l : (dst.take dstOff ++ slPref t ++ dst.drop (dstOff + t)).length = dst.length := by
      simp [hsl_l t (by wr_omega)]; wr_omega
    have hS_g : S[srcOff + t]'(by wr_omega) = S.getD (srcOff + t) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hset : (dst.take dstOff ++ slPref t ++ dst.drop (dstOff + t)).set (dstOff + t)
        (S.getD (srcOff + t) 0) =
        dst.take dstOff ++ slPref (t + 1) ++ dst.drop (dstOff + (t + 1)) := by
      have hpl : (dst.take dstOff ++ slPref t).length = dstOff + t := by
        simp [hsl_l t (by wr_omega)]; wr_omega
      have h1 := c1_list_set_pref_at (D := dst) (pref := dst.take dstOff ++ slPref t)
        (v := S.getD (srcOff + t) 0) hpl (by wr_omega)
      rw [show dstOff + (t + 1) = dstOff + t + 1 by wr_omega, h1]
      congr 1; rw [List.append_assoc]; congr 1
      simp only [slPref]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
      simp [List.getElem_drop, hS_g]
    sep_step; subst u; rw [hS_g]
    sep_step
  · sep_step

/-- `l131MarkEdges` meets `l131MarkEdgesSpec` in `40 * len + 25` steps. -/
public theorem l131MarkEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131MarkEdges) :
    Meets w p f ((l131MarkEdgesSpec w).withCost fun x _ => l131MarkEdgesCost x.2.2.1) := by
  sep_enter ⟨S, srcOff, len, cellIdx, eToC⟩ with hsle hcw helt hpS hpEC hw1
  dsimp only [l131MarkEdgesCost]
  let sl := (S.drop srcOff).take len
  sep_for (fun t (e_t : ℕ) =>
    ⟨[pS, srcOff, len, cellIdx, pEC, t, e_t],
     t ≤ len,
     25 * (len - t) + 12,
     [Assn.list pS S, Assn.list pEC (markEdgesFold eToC sl cellIdx t)]⟩) with e_t
  · have ht : t < len := by wr_omega
    have he_lt : S.getD (srcOff + t) 0 < eToC.length := helt t ht
    have hec_l : (markEdgesFold eToC sl cellIdx t).length = eToC.length :=
      markEdgesFold_length eToC sl cellIdx t
    have hS_g : S[srcOff + t]'(by wr_omega) = S.getD (srcOff + t) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hsl_get : sl.getD t 0 = S.getD (srcOff + t) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [sl]; wr_omega)]
      simp [sl, List.getElem_drop, hS_g]
    have hsetEC : (markEdgesFold eToC sl cellIdx t).set (S.getD (srcOff + t) 0) cellIdx =
        markEdgesFold eToC sl cellIdx (t + 1) := by
      simp only [markEdgesFold, hsl_get]
    sep_step; subst e; rw [hS_g]
    sep_step
  · sep_step

set_option maxHeartbeats 800000 in
/-- `l131UnpackOneCell` meets `l131UnpackOneCellSpec`. -/
public theorem l131UnpackOneCell_meets {w : ℕ} {p : Program} {f portP copyP markP : ℕ}
    (hp : p.procs[f]? = some (l131UnpackOneCell portP copyP markP))
    (hPort : Meets w p portP ((l131StorePortCodeSpec w).withCost fun _ _ => l131StorePortCodeCost))
    (hCopy : Meets w p copyP ((l131CopySliceSpec w).withCost fun x _ => l131CopySliceCost x.2.2.1))
    (hMark : Meets w p markP ((l131MarkEdgesSpec w).withCost fun x _ => l131MarkEdgesCost x.2.2.1)) :
    Meets w p f ((l131UnpackOneCellSpec w).withCost fun s _ => l131UnpackOneCellCost s) := by
  sep_enter s with hi hstP_le hcellsP hpR hpPO hpPD hpFace hpNP hpP0 hpP1 hpP2 hpEC hw4
  rcases s with ⟨R, capP, mC, i⟩
  dsimp only [l131UnpackOneCellCost] at *
  let nC := R.cells.length
  let fP : ℕ → List ℕ := fun k => (R.cells.getD k emptyCell).ports
  let ci := R.cells[i]'hi
  have hci_getD : R.cells.getD i emptyCell = ci := List.getD_eq_getElem _ _ hi
  rw [hci_getD]
  obtain ⟨hportsW, hedgesLt⟩ := hcellsP ci (List.getElem_mem hi)
  obtain ⟨hpos_next, hpos_lt, hkp_g, hP_sl, hkv_g, hke_g, hE_sl, hfc_g⟩ :=
    c1_rendition_encode_cell_slice R i hi
  have hpos_lt' : cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length + 1 +
      ci.edges.length + 1 < R.encode.length := hpos_lt
  have hst_succ : start fP (i + 1) = start fP i + ci.ports.length := by
    rw [start_succ]; dsimp only [fP]; rw [hci_getD]
  have hstP_le' : start fP (i + 1) ≤ capP := hstP_le
  have hcurO_l : (csrOffPref (fun k => (R.cells.getD k emptyCell).ports) i ++
      (List.replicate (R.cells.length + 1) 0).drop (i + 1)).length = R.cells.length + 1 := by
    simp [csrOffPref_length]; wr_omega
  have hcurD_l : (csrFlatPref (fun k => (R.cells.getD k emptyCell).ports) i ++
      (List.replicate capP 0).drop (start (fun k => (R.cells.getD k emptyCell).ports) i)).length = capP := by
    have hle : start (fun k => (R.cells.getD k emptyCell).ports) i ≤ capP := by
      change start fP i ≤ capP; wr_omega
    simp only [List.length_append, csrFlatPref_length, List.length_drop, List.length_replicate]; wr_omega
  have hcurD_l' : (csrFlatPref fP i ++ (List.replicate capP 0).drop (start fP i)).length = capP :=
    hcurD_l
  have hcurNP_l : ((R.cells.map fun c : Cell => c.ports.length).take i ++
      (List.replicate nC 0).drop i).length = nC := by simp [nC]; wr_omega
  have hcurF_l : ((R.cells.map Cell.face).take i ++ (List.replicate nC 0).drop i).length = nC := by
    simp [nC]; wr_omega
  have hcurEC_l : (edgeToCellPrefix R.cells mC i).length = mC := edgeToCellPrefix_length _ _ _
  have hgetO : (csrOffPref (fun k => (R.cells.getD k emptyCell).ports) i ++
      (List.replicate (R.cells.length + 1) 0).drop (i + 1))[i]'(by rw [hcurO_l]; wr_omega) =
      start fP i := by
    rw [List.getElem_append_left (by simp [csrOffPref_length])]; exact csrOffPref_last fP i
  have hkp_e : R.encode[cellEncOffset R i]'(by wr_omega) = ci.ports.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hkp_g
  have hkv_e : R.encode[cellEncOffset R i + 1 + ci.ports.length]'(by wr_omega) = ci.verts.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hkv_g
  have hke_e : R.encode[cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length]'(by wr_omega) =
      ci.edges.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hke_g
  have hfc_e : R.encode[cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length + 1 +
      ci.edges.length]'(by wr_omega) = ci.face := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hfc_g
  have hedge_elt : ∀ t < ci.edges.length,
      R.encode.getD (cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length + 1 + t) 0 <
        (edgeToCellPrefix R.cells mC i).length := by
    intro t ht
    rw [hcurEC_l, ← c1_getD_drop_take R.encode _ ci.edges.length t (by wr_omega) ht, hE_sl,
        List.getD_eq_getElem _ _ ht]
    exact hedgesLt _ (List.getElem_mem ht)
  have hsetNP : ((R.cells.map fun c : Cell => c.ports.length).take i ++
      (List.replicate nC 0).drop i).set i ci.ports.length =
      (R.cells.map fun c : Cell => c.ports.length).take (i + 1) ++ (List.replicate nC 0).drop (i + 1) := by
    have h1 := c1_list_set_pref_at (D := List.replicate nC 0)
      (pref := (R.cells.map fun c => c.ports.length).take i) (i := i) (v := ci.ports.length)
      (by simp; wr_omega) (by simp [nC]; wr_omega)
    rw [h1]; congr 1; rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]; simp [ci]
  have hsetO : (csrOffPref fP i ++ (List.replicate (nC + 1) 0).drop (i + 1)).set (i + 1)
      (start fP (i + 1)) =
      csrOffPref fP (i + 1) ++ (List.replicate (nC + 1) 0).drop (i + 1 + 1) := by
    have h1 := c1_list_set_pref_at (D := List.replicate (nC + 1) 0) (pref := csrOffPref fP i)
      (i := i + 1) (v := start fP (i + 1)) (csrOffPref_length fP i) (by simp; wr_omega)
    rw [h1, csrOffPref_succ]
  have hsetF : ((R.cells.map Cell.face).take i ++ (List.replicate nC 0).drop i).set i ci.face =
      (R.cells.map Cell.face).take (i + 1) ++ (List.replicate nC 0).drop (i + 1) := by
    have h1 := c1_list_set_pref_at (D := List.replicate nC 0)
      (pref := (R.cells.map Cell.face).take i) (i := i) (v := ci.face)
      (by simp; wr_omega) (by simp [nC]; wr_omega)
    rw [h1]; congr 1; rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]; simp [ci]
  sep_step; subst dstP; rw [hgetO]
  sep_step; subst kp; rw [hkp_e]
  sep_step; subst pos
  sep_step; rw [hsetNP]
  have hci_eq : R.cells.getD i emptyCell = ci := hci_getD
  have hp0_pre : (R.encode.drop (cellEncOffset R i + 1)).take (R.cells.getD i emptyCell).ports.length =
      (R.cells.getD i emptyCell).ports := by rw [hci_eq]; exact hP_sl
  have hp0_w : ∀ u ∈ (R.cells.getD i emptyCell).ports, u + 1 < 2 ^ w := by
    rw [hci_eq]; exact hportsW
  have hp0_len : cellEncOffset R i + 1 + (R.cells.getD i emptyCell).ports.length ≤ R.encode.length := by
    rw [hci_eq]; wr_omega
  sep_step from (R.encode, cellEncOffset R i + 1, R.cells, 0, i)
  sep_step from (R.encode, cellEncOffset R i + 1, R.cells, 1, i)
  sep_step from (R.encode, cellEncOffset R i + 1, R.cells, 2, i)
  sep_step from (R.encode, cellEncOffset R i + 1, ci.ports.length,
    csrFlatPref fP i ++ (List.replicate capP 0).drop (start fP i), start fP i)
  have hPD_after : (csrFlatPref fP i ++ (List.replicate capP 0).drop (start fP i)).take (start fP i) ++
      (R.encode.drop (cellEncOffset R i + 1)).take ci.ports.length ++
      (csrFlatPref fP i ++ (List.replicate capP 0).drop (start fP i)).drop (start fP i + ci.ports.length) =
      csrFlatPref fP (i + 1) ++ (List.replicate capP 0).drop (start fP (i + 1)) := by
    rw [hP_sl, List.take_append_of_le_length (by rw [csrFlatPref_length]),
        List.take_of_length_le (by rw [csrFlatPref_length]),
        List.drop_append, List.drop_of_length_le (by rw [csrFlatPref_length]; wr_omega), List.nil_append,
        csrFlatPref_length, List.drop_drop, csrFlatPref_succ]
    congr 1
    · congr 1; dsimp only [fP]; rw [hci_getD]
    · congr 1; wr_omega
  rw [hPD_after]
  sep_step; try subst dstP; rw [← hst_succ]
  sep_step; subst pos
  sep_step; rw [hsetO]
  sep_step; subst kv; rw [hkv_e]
  sep_step; subst pos
  sep_step; subst ke; rw [hke_e]
  sep_step; subst pos
  sep_step from (R.encode, cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length + 1,
    ci.edges.length, i, edgeToCellPrefix R.cells mC i)
  have hEC_after : markEdgesFold (edgeToCellPrefix R.cells mC i)
      ((R.encode.drop (cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length + 1)).take ci.edges.length)
      i ci.edges.length =
      edgeToCellPrefix R.cells mC (i + 1) := by
    rw [hE_sl]; simp only [edgeToCellPrefix, dite_eq_left hi]; rfl
  rw [hEC_after]
  sep_step; subst pos
  sep_step; subst hfc; rw [hfc_e]
  sep_step; subst pos; rw [show cellEncOffset R i + 1 + ci.ports.length + 1 + ci.verts.length + 1 +
      ci.edges.length + 1 = cellEncOffset R (i + 1) from hpos_next]
  sep_step; rw [hsetF]
  sep_step
  · dsimp only [l131StorePortCodeCost]; wr_omega

set_option maxHeartbeats 800000 in
/-- `l131UnpackCells` meets `l131UnpackCellsSpec` in `90 * R.encode.length + 100` steps. -/
public theorem l131UnpackCells_meets {w : ℕ} {p : Program} {f unpackOneP : ℕ}
    (hp : p.procs[f]? = some (l131UnpackCells unpackOneP))
    (hOne : Meets w p unpackOneP ((l131UnpackOneCellSpec w).withCost fun s _ => l131UnpackOneCellCost s)) :
    Meets w p f ((l131UnpackCellsSpec w).withCost fun x _ => l131UnpackCellsCost x.1.encode.length) := by
  sep_enter ⟨R, capP, mC⟩ with hcapP hcellsP hpR hpPO hpPD hpFace hpNP hpP0 hpP1 hpP2 hpEC hw4
  dsimp only [l131UnpackCellsCost]
  let F0 := R.map.F
  let nC := R.cells.length
  let fP : ℕ → List ℕ := fun k => (R.cells.getD k emptyCell).ports
  have hcapP' : start fP nC ≤ capP := by rw [rendition_start_fP_eq R]; exact hcapP
  obtain ⟨hRlen, hF0_get, _, _, hnC_get, hctr_get⟩ := rendition_encode_map_getElem R
  let totEnc := (R.cells.flatMap Cell.encode).length
  have htot_le : totEnc ≤ R.encode.length := by wr_omega
  have hnC_le : 4 * R.cells.length ≤ totEnc := by
    dsimp only [totEnc]; rw [rendition_cells_encode_length R]; wr_omega
  let DPO := List.replicate (nC + 1) 0
  let DP := List.replicate capP 0
  let DN := List.replicate nC 0
  have hfPO : Assn.free pPO (nC + 1) = Assn.list pPO DPO := rfl
  have hfPD : Assn.free pPD capP = Assn.list pPD (csrFlatPref fP 0 ++ DP.drop (start fP 0)) := by
    simp [Assn.free, csrFlatPref, start, DP]
  have hfF : Assn.free pFace nC = Assn.list pFace ((R.cells.map Cell.face).take 0 ++ DN.drop 0) := by
    simp [Assn.free, DN]
  have hfNP : Assn.free pNP nC =
      Assn.list pNP ((R.cells.map fun c => c.ports.length).take 0 ++ DN.drop 0) := by
    simp [Assn.free, DN]
  have hfP0 : Assn.free pP0 nC =
      Assn.list pP0 ((R.cells.map fun c => cellPortCode c 0).take 0 ++ DN.drop 0) := by
    simp [Assn.free, DN]
  have hfP1 : Assn.free pP1 nC =
      Assn.list pP1 ((R.cells.map fun c => cellPortCode c 1).take 0 ++ DN.drop 0) := by
    simp [Assn.free, DN]
  have hfP2 : Assn.free pP2 nC =
      Assn.list pP2 ((R.cells.map fun c => cellPortCode c 2).take 0 ++ DN.drop 0) := by
    simp [Assn.free, DN]
  have hfEC : Assn.free pEC mC = Assn.list pEC (edgeToCellPrefix R.cells mC 0) := rfl
  sep_apply hfPO; sep_apply hfPD; sep_apply hfF; sep_apply hfNP
  sep_apply hfP0; sep_apply hfP1; sep_apply hfP2; sep_apply hfEC
  sep_step; subst f0; rw [hF0_get]
  sep_step; subst pos
  sep_step; subst nC_1; rw [hnC_get]
  sep_step; try subst pos
  have hsetPO0 : DPO.set 0 0 = csrOffPref fP 0 ++ DPO.drop 1 := by
    have h := c1_list_set_pref_at (D := DPO) (pref := []) (i := 0) (v := 0) rfl (by simp [DPO])
    simpa [csrOffPref, offsets, start] using h
  sep_step; rw [hsetPO0]
  have hpos0_eq : 1 + 4 * R.map.F + 1 + 1 = cellEncOffset R 0 := by simp [cellEncOffset]
  rw [hpos0_eq]
  sep_for (fun i =>
    ⟨[pR, pPO, pPD, pFace, pNP, pP0, pP1, pP2, pEC, F0, cellEncOffset R i, nC, i, 0, 0],
     i ≤ nC,
     85 * (totEnc - ((R.cells.take i).flatMap Cell.encode).length) + 25,
     [Assn.list pR R.encode,
      Assn.list pPO (csrOffPref fP i ++ DPO.drop (i + 1)),
      Assn.list pPD (csrFlatPref fP i ++ DP.drop (start fP i)),
      Assn.list pFace ((R.cells.map Cell.face).take i ++ DN.drop i),
      Assn.list pNP ((R.cells.map fun c => c.ports.length).take i ++ DN.drop i),
      Assn.list pP0 ((R.cells.map fun c => cellPortCode c 0).take i ++ DN.drop i),
      Assn.list pP1 ((R.cells.map fun c => cellPortCode c 1).take i ++ DN.drop i),
      Assn.list pP2 ((R.cells.map fun c => cellPortCode c 2).take i ++ DN.drop i),
      Assn.list pEC (edgeToCellPrefix R.cells mC i)]⟩)
  · have hi : i < nC := by wr_omega
    have hstP_le : start fP (i + 1) ≤ capP :=
      le_trans (start_mono fP (by wr_omega : i + 1 ≤ nC)) hcapP'
    have hrem_step := c1_cell_enc_rem_step R i hi
    have hrem_le : ((R.cells.take (i + 1)).flatMap Cell.encode).length ≤ totEnc := by
      have hsp : R.cells = R.cells.take (i + 1) ++ R.cells.drop (i + 1) :=
        (List.take_append_drop (i + 1) R.cells).symm
      have : totEnc = ((R.cells.take (i + 1)).flatMap Cell.encode).length +
          ((R.cells.drop (i + 1)).flatMap Cell.encode).length := by
        dsimp only [totEnc]; conv_lhs => rw [hsp]; simp only [List.flatMap_append, List.length_append]
      wr_omega
    have hci_g : R.cells.getD i emptyCell = R.cells[i]'hi := List.getD_eq_getElem _ _ hi
    sep_step from (⟨R, capP, mC, i⟩ : L131UnpackOneState)
    sep_step
    · dsimp only [l131UnpackOneCellCost, l131CopySliceCost, l131MarkEdgesCost]
      rw [hci_g]; clear * - hrem_step hrem_le; dsimp only at hrem_step; wr_omega
  · have hpos_fin : cellEncOffset R nC = 1 + 4 * F0 + 2 + totEnc := by
      simp [cellEncOffset, F0, nC, totEnc]
    have hPO_fin : csrOffPref fP nC ++ DPO.drop (nC + 1) = offsets nC fP := by
      simp [DPO, csrOffPref_eq_offsets]
    have hPD_fin : Assn.list pPD (csrFlatPref fP nC ++ DP.drop (start fP nC)) =
        Assn.list pPD (R.cells.flatMap Cell.ports) *
          Assn.free (pPD + (R.cells.flatMap Cell.ports).length)
            (capP - (R.cells.flatMap Cell.ports).length) := by
      rw [Assn.list_append, csrFlatPref_length, csrFlatPref_eq_targets, rendition_targets_fP_eq,
          rendition_start_fP_eq, List.drop_replicate]; rfl
    have hF_fin : (R.cells.map Cell.face).take nC ++ DN.drop nC = R.cells.map Cell.face := by
      simp [DN, nC]
    have hNP_fin : (R.cells.map fun c => c.ports.length).take nC ++ DN.drop nC =
        R.cells.map fun c => c.ports.length := by simp [DN, nC]
    have hP0_fin : (R.cells.map fun c => cellPortCode c 0).take nC ++ DN.drop nC =
        R.cells.map fun c => cellPortCode c 0 := by simp [DN, nC]
    have hP1_fin : (R.cells.map fun c => cellPortCode c 1).take nC ++ DN.drop nC =
        R.cells.map fun c => cellPortCode c 1 := by simp [DN, nC]
    have hP2_fin : (R.cells.map fun c => cellPortCode c 2).take nC ++ DN.drop nC =
        R.cells.map fun c => cellPortCode c 2 := by simp [DN, nC]
    rw [hpos_fin, hPO_fin, hF_fin, hNP_fin, hP0_fin, hP1_fin, hP2_fin]
    sep_apply hPD_fin
    sep_step; subst ctr; rw [hctr_get]
    sep_step
    · simp only [List.take_length]; clear * -; dsimp only [totEnc]; wr_omega

end MinorDecomp.Wall
