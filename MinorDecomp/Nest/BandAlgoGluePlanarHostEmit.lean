/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostRend
public import MinorDecomp.Nest.BandAlgoGluePlanar2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar two-hole host (`lpPeelHost`)

Double-peels `rb.M_ref` along `Γ1Top` and `Γ2Top`, filters `rb.surfCells` keeping cells on both
sides, appends the two vortex cells `holeCell0 = ⟨topL0, topL0, [], hf1'⟩` and
`holeCell1 = ⟨topL1, topL1, [], hf2⟩`, and emits `host.encode`, `hole = [outCells.length,
outCells.length + 1]`, and `rev = [0, 0]`, matching `planarSpheresHostDet` verbatim in linear
time.

This file provides:
1. `lpEmitHostOutCells`: emits `outCells.flatMap Cell.encode` into a zero-padded output buffer
   and writes `outCells.length` to `pCount`.
2. `lpEmitHostRend`: emits `host.encode = ⟨M_h2, outer_h2, outCells ++ [holeCell0, holeCell1],
   0⟩.encode`, `hole`, and `rev` in linear time.
3. `lpPeelHost`: runs both peels (`lcPeelCycle`), maps `Γ2Top` through `otn1`
   (`lcMapSliceOff`), and invokes `lpEmitHostRend`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure helper lemmas for `lpPeelHost` -/

/-- Host output cell for surface cell `k`, kept iff `side1[fA] = 1 ∧ side2[otn1[fA]] = 1`. -/
@[expose] def lpHostOutCellRec (cells : List Cell) (faceAs side1 otn1 side2 otn2 : List ℕ)
    (k : ℕ) : Option Cell :=
  let fA := faceAs.getD k 0
  if decide (side1.getD fA 0 = 1 ∧ side2.getD (otn1.getD fA 0) 0 = 1) then
    let c := cells.getD k emptyCell
    some (Cell.mk c.ports c.verts c.edges (otn2.getD (otn1.getD fA 0) 0))
  else none

/-- Prefix of kept host output cells over `0 .. k - 1`. -/
@[expose] def lpHostOutCellsPref (cells : List Cell) (faceAs side1 otn1 side2 otn2 : List ℕ)
    (k : ℕ) : List Cell :=
  (List.range k).filterMap (lpHostOutCellRec cells faceAs side1 otn1 side2 otn2)

theorem lpHostOutCellsPref_succ (cells : List Cell) (faceAs side1 otn1 side2 otn2 : List ℕ)
    (k : ℕ) :
    lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 (k + 1) =
      lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 k ++
        (lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k).toList := by
  simp only [lpHostOutCellsPref, List.range_succ, List.filterMap_append]
  cases h : lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k <;> simp [h]

theorem lpHostOutCellsPref_eq_filter_map (cells : List Cell) (faceAs side1 otn1 side2 otn2 : List ℕ)
    (k : ℕ) :
    lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 k =
      ((List.range k).filter fun j =>
        let fA := faceAs.getD j 0
        decide (side1.getD fA 0 = 1 ∧ side2.getD (otn1.getD fA 0) 0 = 1)).map fun j =>
          let c := cells.getD j emptyCell
          let fA := faceAs.getD j 0
          Cell.mk c.ports c.verts c.edges (otn2.getD (otn1.getD fA 0) 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lpHostOutCellsPref_succ, ih, List.range_succ, List.filter_append, List.map_append]
    congr 1
    unfold lpHostOutCellRec
    by_cases h : side1.getD (faceAs.getD k 0) 0 = 1 ∧
        side2.getD (otn1.getD (faceAs.getD k 0) 0) 0 = 1
    · simp only [h, and_self, decide_true, ↓reduceIte, Option.toList_some,
        List.filter_cons, List.filter_nil, List.map_cons, List.map_nil]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
        List.filter_cons, List.filter_nil, List.map_nil]

theorem lpHostOutCellsPref_length_le (cells : List Cell) (faceAs side1 otn1 side2 otn2 : List ℕ)
    (k : ℕ) : (lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 k).length ≤ k := by
  induction k with
  | zero => simp [lpHostOutCellsPref]
  | succ k ih =>
    rw [lpHostOutCellsPref_succ]
    cases lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k <;> simp <;> wr_omega

theorem lpHostOutCellsPref_encLen_le (cells : List Cell) (faceAs side1 otn1 side2 otn2 : List ℕ)
    (k : ℕ) (hk : k ≤ cells.length) :
    ((lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 k).flatMap Cell.encode).length ≤
      ((cells.take k).flatMap Cell.encode).length := by
  induction k with
  | zero => simp [lpHostOutCellsPref]
  | succ k ih =>
    have ih := ih (by wr_omega)
    have hk' : k < cells.length := by wr_omega
    have htake : (cells.take (k + 1)).flatMap Cell.encode =
        (cells.take k).flatMap Cell.encode ++ cells[k].encode := by
      rw [List.take_succ_eq_append_getElem hk', List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [lpHostOutCellsPref_succ, List.flatMap_append, List.length_append, htake, List.length_append]
    cases hr : lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k with
    | none => simp only [Option.toList_none, List.flatMap_nil, List.length_nil]; wr_omega
    | some c' =>
      have hlen : c'.encode.length = cells[k].encode.length := by
        unfold lpHostOutCellRec at hr
        dsimp only at hr
        split_ifs at hr
        cases hr
        rw [List.getD_eq_getElem _ _ hk']
        simp [Cell.encode, encList]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, hlen]
      wr_omega

/-- Exact decomposition of `Rendition.encode` for the planar two-hole host. -/
theorem lpHostRend_encode (M : NodeMap) (outer : ℕ) (outCells : List Cell)
    (holeCell0 holeCell1 : Cell) :
    (Rendition.mk M outer (outCells ++ [holeCell0, holeCell1]) 0).encode =
      M.encode ++ [outer, outCells.length + 2] ++
        (outCells.flatMap Cell.encode ++ holeCell0.encode ++ holeCell1.encode) ++ [0] := by
  simp [Rendition.encode, List.append_assoc]

/-- Connects `planarSpheresHostDet` to the two peels and `lpHostOutCellsPref`. -/
theorem lpPeelHostDet_fields (I : Lemma107PlanarInput) (rc2 : PlanarRectDet)
    (rb : PlanarRefBandDet) (cyc : PlanarCyclesDet)
    (hout : rb.outer_ref < rb.M_ref.F)
    (hout1 : (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
      ⟨rb.outer_ref, hout⟩).2.2.1.getD rb.outer_ref 0 <
      (lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref (cyc.Γ1.getD (3 * I.n + 1) []))
        ⟨rb.outer_ref, hout⟩).1.F) :
    let sh := planarSpheresHostDet I rc2 rb cyc
    let topIdx := 3 * I.n + 1
    let Γ1Top := cyc.Γ1.getD topIdx []
    let Γ2Top := cyc.Γ2.getD topIdx []
    let pl1 := lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ1Top) ⟨rb.outer_ref, hout⟩
    let outer_h1 := pl1.2.2.1.getD rb.outer_ref 0
    let Γ2_h1 := Γ2Top.map fun z => pl1.2.2.1.getD z 0
    let pl2 := lcPeelDet pl1.1 (lcFlagsFin pl1.1 Γ2_h1) ⟨outer_h1, hout1⟩
    let outCells := lpHostOutCellsPref rb.surfCells rb.surfFaceAs
      pl1.2.1 pl1.2.2.1 pl2.2.1 pl2.2.2.1 rb.surfCells.length
    let holeCell0 : Cell := ⟨sh.sph0.topList, sh.sph0.topList, [], pl2.2.2.1.getD pl1.2.2.2 0⟩
    let holeCell1 : Cell := ⟨sh.sph1.topList, sh.sph1.topList, [], pl2.2.2.2⟩
    sh.host = ⟨pl2.1, pl2.2.2.1.getD outer_h1 0, outCells ++ [holeCell0, holeCell1], 0⟩ ∧
    sh.hole0 = outCells.length ∧
    sh.hole1 = outCells.length + 1 ∧
    sh.rev0 = false ∧
    sh.rev1 = false := by
  intro sh topIdx Γ1Top Γ2Top pl1 outer_h1 Γ2_h1 pl2 outCells holeCell0 holeCell1
  have houtCells : outCells =
      ((List.range rb.surfCells.length).filter fun k =>
        let fA := rb.surfFaceAs.getD k 0
        decide (pl1.2.1.getD fA 0 = 1 ∧
                pl2.2.1.getD (pl1.2.2.1.getD fA 0) 0 = 1)).map fun k =>
        let c := rb.surfCells.getD k emptyCell
        let fA := rb.surfFaceAs.getD k 0
        Cell.mk c.ports c.verts c.edges (pl2.2.2.1.getD (pl1.2.2.1.getD fA 0) 0) :=
    lpHostOutCellsPref_eq_filter_map rb.surfCells rb.surfFaceAs
      pl1.2.1 pl1.2.2.1 pl2.2.1 pl2.2.2.1 rb.surfCells.length
  have hsph0 : sh.sph0 = lpPeelSphereDet I.S.graph I.n rb rb.f_open1
      (bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1) cyc.D1 cyc.Γ1 Γ2Top := by
    simp only [sh, planarSpheresHostDet, hout, ↓reduceDIte]
    split_ifs <;> rfl
  have hsph1 : sh.sph1 = lpPeelSphereDet I.S.graph I.n rb rb.f_open2
      (bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2) cyc.D2 cyc.Γ2 Γ1Top := by
    simp only [sh, planarSpheresHostDet, hout, ↓reduceDIte]
    split_ifs <;> rfl
  have hsh : sh =
      { sph0 := sh.sph0, sph1 := sh.sph1
        host := ⟨pl2.1, pl2.2.2.1.getD outer_h1 0, outCells ++ [holeCell0, holeCell1], 0⟩
        hole0 := outCells.length, hole1 := outCells.length + 1
        rev0 := false, rev1 := false } := by
    have hsp0 : sh.sph0 = lpPeelSphereDet I.S.graph I.n rb rb.f_open1
        (bandOpeningDet rc2.xR rc2.yR rc2.inR rb.inG1) cyc.D1 cyc.Γ1 Γ2Top := hsph0
    have hsp1 : sh.sph1 = lpPeelSphereDet I.S.graph I.n rb rb.f_open2
        (bandOpeningDet rc2.y1 rc2.x1 rc2.inL rb.inG2) cyc.D2 cyc.Γ2 Γ1Top := hsph1
    conv_rhs => rw [hsp0, hsp1]
    dsimp only [sh, planarSpheresHostDet]
    rw [dite_eq_left hout, dite_eq_left hout1]
    simp only [houtCells, holeCell0, holeCell1, hsp0, hsp1]
    rfl
  refine ⟨by rw [hsh], by rw [hsh], by rw [hsh], by rw [hsh], by rw [hsh]⟩

end

/-! ## 1. `lpEmitHostOutCells`: emit kept surface cells into the host output buffer -/

@[expose] public section

/-- Emit the encoded cells of `lpHostOutCellsPref` into the zero-padded buffer at `pOut`, write
their count at `pCount`, and return the encoded length. -/
wram_def lpEmitHostOutCells (emitCellP : ℕ)
    (pFA, nc, pSide1, pOTN1, pSide2, pOTN2, pPF, pPO, pVF, pVO, pEF, pEO, pOut, pCount) {
  pos := 0
  cnt := 0
  for k in 0 .. nc {
    fA := mem[pFA + k]
    s1 := mem[pSide1 + fA]
    if s1 == 1 {
      f1 := mem[pOTN1 + fA]
      s2 := mem[pSide2 + f1]
      if s2 == 1 {
        f2 := mem[pOTN2 + f1]
        pos := emitCellP(pPF, pPO, pVF, pVO, pEF, pEO, k, f2, pOut, pos)
        cnt := cnt + 1
      } else {
        cnt := cnt
      }
    } else {
      cnt := cnt
    }
  }
  mem[pCount + 0] := cnt
  return pos
}

/-- Input of `lpEmitHostOutCells`. -/
structure EmitHostOutCellsInput where
  cells : List Cell
  padP : List ℕ
  padV : List ℕ
  padE : List ℕ
  faceAs : List ℕ
  side1 : List ℕ
  otn1 : List ℕ
  side2 : List ℕ
  otn2 : List ℕ
  mOut : ℕ

/-- Specification of `lpEmitHostOutCells`. -/
def lpEmitHostOutCellsSpec (w : ℕ) : Spec EmitHostOutCellsInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    ⨆ (pFA : ℕ) (pSide1 : ℕ) (pOTN1 : ℕ) (pSide2 : ℕ) (pOTN2 : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pOut : ℕ) (pCount : ℕ),
      ⌜args = [pFA, nc, pSide1, pOTN1, pSide2, pOTN2, pPF, pPO, pVF, pVO, pEF, pEO,
          pOut, pCount] ∧
        x.faceAs.length = nc ∧
        x.side1.length = x.otn1.length ∧ x.side2.length = x.otn2.length ∧
        (∀ f ∈ x.faceAs, f < x.otn1.length) ∧
        (∀ f ∈ x.otn1, f < x.otn2.length) ∧
        (x.cells.flatMap Cell.encode).length ≤ x.mOut ∧
        pFA + nc < 2 ^ w ∧
        pSide1 + x.side1.length < 2 ^ w ∧ pOTN1 + x.otn1.length < 2 ^ w ∧
        pSide2 + x.side2.length < 2 ^ w ∧ pOTN2 + x.otn2.length < 2 ^ w ∧
        pPF + (ps.flatten ++ x.padP).length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + (vs.flatten ++ x.padV).length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + (es.flatten ++ x.padE).length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pOut + x.mOut < 2 ^ w ∧ pCount + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFA x.faceAs *
      Assn.list pSide1 x.side1 * Assn.list pOTN1 x.otn1 *
      Assn.list pSide2 x.side2 * Assn.list pOTN2 x.otn2 *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.free pOut x.mOut * Assn.free pCount 1
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let outCells := lpHostOutCellsPref x.cells x.faceAs x.side1 x.otn1 x.side2 x.otn2 nc
    let enc := outCells.flatMap Cell.encode
    ⨆ (pFA : ℕ) (pSide1 : ℕ) (pOTN1 : ℕ) (pSide2 : ℕ) (pOTN2 : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pOut : ℕ) (pCount : ℕ),
      ⌜args = [pFA, nc, pSide1, pOTN1, pSide2, pOTN2, pPF, pPO, pVF, pVO, pEF, pEO,
          pOut, pCount] ∧ ret = enc.length⌝ *
      Assn.list pFA x.faceAs *
      Assn.list pSide1 x.side1 * Assn.list pOTN1 x.otn1 *
      Assn.list pSide2 x.side2 * Assn.list pOTN2 x.otn2 *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pOut (enc ++ List.replicate (x.mOut - enc.length) 0) *
      Assn.list pCount [outCells.length]

/-- Cost of `lpEmitHostOutCells`: linear in `nc` and total encoded cell length. -/
def lpEmitHostOutCellsCost (cells : List Cell) : ℕ :=
  280 * cells.length + 60 * (cells.flatMap Cell.encode).length + 60

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitHostOutCells_meets {w : ℕ} {p : Program} {fn emitCellP : ℕ}
    (hp : p.procs[fn]? = some (lpEmitHostOutCells emitCellP))
    (hemit : Meets w p emitCellP ((lcEmitCellSpec w).withCost fun x _ =>
      lcEmitCellCost (x.cells.getD x.k emptyCell))) :
    Meets w p fn ((lpEmitHostOutCellsSpec w).withCost fun x _ =>
      lpEmitHostOutCellsCost x.cells) := by
  sep_enter x with hfaL hs1L hs2L hfa1 hot1 hmOut hpFA hpS1 hpO1 hpS2 hpO2
    hpPF hpPO hpVF hpVO hpEF hpEO hpOut hpCnt hw
  rcases x with ⟨cells, padP, padV, padE, faceAs, side1, otn1, side2, otn2, mOut⟩
  dsimp only [lpEmitHostOutCellsCost] at *
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set vs := cells.map Cell.verts with hvs
  wr_set es := cells.map Cell.edges with hes
  sep_step; sep_step
  sep_apply (show Assn.free pOut mOut = Assn.list pOut (List.replicate mOut 0) from rfl)
  sep_apply (show Assn.free pCount 1 = Assn.list pCount [0] from rfl)
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let O := lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 k
    let enc := O.flatMap Cell.encode
    ⟨[pFA, nc, pSide1, pOTN1, pSide2, pOTN2, pPF, pPO, pVF, pVO, pEF, pEO, pOut, pCount,
      enc.length, O.length, k, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     k ≤ nc,
     270 * (nc - k) +
       60 * ((cells.flatMap Cell.encode).length - ((cells.take k).flatMap Cell.encode).length) + 20,
     [Assn.list pFA faceAs, Assn.list pSide1 side1, Assn.list pOTN1 otn1,
      Assn.list pSide2 side2, Assn.list pOTN2 otn2,
      Assn.list pPF (ps.flatten ++ padP), Assn.list pPO (csrListOffs ps),
      Assn.list pVF (vs.flatten ++ padV), Assn.list pVO (csrListOffs vs),
      Assn.list pEF (es.flatten ++ padE), Assn.list pEO (csrListOffs es),
      Assn.list pOut (enc ++ List.replicate (mOut - enc.length) 0),
      Assn.list pCount [0]]⟩)
    with ⟨fA0, s10, f10, s20, f20⟩
  · have hk : k < nc := by wr_omega
    wr_set O := lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 k with hOdef
    wr_set enc := O.flatMap Cell.encode with hencDef
    have hfa_lt : faceAs[k]'(by wr_omega) < otn1.length := hfa1 _ (List.getElem_mem _)
    have hgfa : faceAs.getD k 0 = faceAs[k]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgc : cells.getD k emptyCell = cells[k] := List.getD_eq_getElem _ _ hk
    have hOL : O.length ≤ k := lpHostOutCellsPref_length_le cells faceAs side1 otn1 side2 otn2 k
    have hOenc : enc.length ≤ ((cells.take k).flatMap Cell.encode).length :=
      lpHostOutCellsPref_encLen_le cells faceAs side1 otn1 side2 otn2 k hinv
    have htakeS : ((cells.take (k + 1)).flatMap Cell.encode).length =
        ((cells.take k).flatMap Cell.encode).length + cells[k].encode.length := by
      rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
    have htakeLe : ((cells.take (k + 1)).flatMap Cell.encode).length ≤
        (cells.flatMap Cell.encode).length := by
      have : cells = cells.take (k + 1) ++ cells.drop (k + 1) := (List.take_append_drop _ _).symm
      conv_rhs => rw [this]
      rw [List.flatMap_append, List.length_append]; wr_omega
    have hcellEncL : cells[k].encode.length =
        cells[k].ports.length + cells[k].verts.length + cells[k].edges.length + 4 := by
      simp [Cell.encode, encList]; wr_omega
    sep_step; sep_step; sep_step
    · have hf1_lt : otn1[faceAs[k]'(by wr_omega)]'(by wr_omega) < otn2.length :=
        hot1 _ (List.getElem_mem _)
      sep_step
      subst f1
      sep_step
      sep_step
      · sep_step
        subst f2
        have hs1_1 : side1.getD (faceAs.getD k 0) 0 = 1 := by
          rw [hgfa, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        have hf1_eq : otn1.getD (faceAs.getD k 0) 0 = otn1[faceAs[k]'(by wr_omega)]'(by wr_omega) := by
          rw [hgfa, List.getD_eq_getElem _ _ hfa_lt]
        have hs2_1 : side2.getD (otn1.getD (faceAs.getD k 0) 0) 0 = 1 := by
          rw [hf1_eq, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        wr_set f2v := otn2.getD (otn1.getD (faceAs.getD k 0) 0) 0 with hf2v
        have hf2_eq : otn2[otn1[faceAs[k]'(by wr_omega)]'(by wr_omega)]'hf1_lt = f2v := by
          rw [hf2v, hf1_eq, List.getD_eq_getElem _ _ hf1_lt]
        wr_set c' : Cell := ⟨cells[k].ports, cells[k].verts, cells[k].edges, f2v⟩ with hc'
        have hc'EncL : c'.encode.length = cells[k].encode.length := by
          simp [c', Cell.encode, encList]
        have hsome : lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k = some c' := by
          unfold lpHostOutCellRec
          simp only [hs1_1, hs2_1, and_self, decide_true, ↓reduceIte, hgc, c', hf2v]
        have hO1 : lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 (k + 1) =
            O ++ [c'] := by rw [lpHostOutCellsPref_succ, hsome]; rfl
        have henc1 : (lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 (k + 1)).flatMap
            Cell.encode = enc ++ c'.encode := by rw [hO1]; simp [enc]
        have hOL1 : (lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 (k + 1)).length =
            O.length + 1 := by rw [hO1]; simp
        rw [hf2_eq]
        sep_step from (⟨cells, padP, padV, padE, k, f2v, enc, mOut - enc.length⟩ :
          LcEmitCellInput)
        have hcellOut :
            Assn.list pOut ((enc ++ (Cell.mk (cells.getD k emptyCell).ports
              (cells.getD k emptyCell).verts (cells.getD k emptyCell).edges f2v).encode) ++
              List.replicate (mOut - enc.length - (Cell.mk (cells.getD k emptyCell).ports
              (cells.getD k emptyCell).verts (cells.getD k emptyCell).edges f2v).encode.length) 0) =
            Assn.list pOut ((lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2
              (k + 1)).flatMap Cell.encode ++
              List.replicate (mOut - ((lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2
              (k + 1)).flatMap Cell.encode).length) 0) := by
          rw [hgc, show Cell.mk cells[k].ports cells[k].verts cells[k].edges f2v = c' from rfl,
            henc1, List.length_append, Nat.sub_sub]
        sep_apply hcellOut
        have hpos1 : pos = ((lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2
            (k + 1)).flatMap Cell.encode).length := by
          rw [hpos, henc1, List.length_append, hgc]
        subst hpos1
        dsimp only [lcEmitCellCost]
        rw [hgc]
        sep_step
      · have hf1_eq : otn1.getD (faceAs.getD k 0) 0 = otn1[faceAs[k]'(by wr_omega)]'(by wr_omega) := by
          rw [hgfa, List.getD_eq_getElem _ _ hfa_lt]
        have hne2 : side2.getD (otn1.getD (faceAs.getD k 0) 0) 0 ≠ 1 := by
          rw [hf1_eq, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        have hnone : lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k = none := by
          unfold lpHostOutCellRec
          rw [ite_eq_right (by intro h; exact hne2 (of_decide_eq_true h).2)]
        have hstay : lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 (k + 1) = O := by
          rw [lpHostOutCellsPref_succ, hnone, Option.toList_none, List.append_nil]
        rw [hstay]
        sep_run
    · have hne1 : side1.getD (faceAs.getD k 0) 0 ≠ 1 := by
        rw [hgfa, List.getD_eq_getElem _ _ (by wr_omega), ← hs1]; wr_omega
      have hnone : lpHostOutCellRec cells faceAs side1 otn1 side2 otn2 k = none := by
        unfold lpHostOutCellRec
        rw [ite_eq_right (by intro h; exact hne1 (of_decide_eq_true h).1)]
      have hstay : lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 (k + 1) = O := by
        rw [lpHostOutCellsPref_succ, hnone, Option.toList_none, List.append_nil]
      rw [hstay]
      sep_run
  · sep_step
    have ht : (cells.take nc).flatMap Cell.encode = cells.flatMap Cell.encode := by simp [nc]
    rw [ht]
    sep_run

/-! ## 2. `lpEmitHostRend`: assemble `host.encode`, `hole`, and `rev` -/

@[expose] public section

/-- Emit the encoded two-hole planar host rendition at `pOut`, `hole = [outCells.length,
outCells.length + 1]` at `pHole`, and `rev = [0, 0]` at `pRev`. Returns `host.encode.length`. -/
wram_def lpEmitHostRend (emitMapP emitOutP emitHoleP : ℕ)
    (pHostPtrs, pNT0, pNT1, pNT2, pNLab, pSide1, pOTN1, pSide2, pOTN2,
     F2, outerH2, nc, hf1', hf2, top0Len, top1Len, pOut) {
  pFA := mem[pHostPtrs + 0]
  pPF := mem[pHostPtrs + 1]
  pPO := mem[pHostPtrs + 2]
  pVF := mem[pHostPtrs + 3]
  pVO := mem[pHostPtrs + 4]
  pEF := mem[pHostPtrs + 5]
  pEO := mem[pHostPtrs + 6]
  pTop0 := mem[pHostPtrs + 7]
  pTop1 := mem[pHostPtrs + 8]
  pCount := mem[pHostPtrs + 9]
  pHole := mem[pHostPtrs + 10]
  pRev := mem[pHostPtrs + 11]
  mapLen := emitMapP(pNT0, pNT1, pNT2, pNLab, F2, pOut)
  mem[pOut + mapLen] := outerH2
  base := pOut + (mapLen + 2)
  cur := emitOutP(pFA, nc, pSide1, pOTN1, pSide2, pOTN2, pPF, pPO, pVF, pVO, pEF, pEO,
    base, pCount)
  cnt := mem[pCount + 0]
  mem[pOut + (mapLen + 1)] := cnt + 2
  cur := emitHoleP(pTop0, top0Len, hf1', base, cur)
  cur := emitHoleP(pTop1, top1Len, hf2, base, cur)
  mem[base + cur] := 0
  mem[pHole + 0] := cnt
  mem[pHole + 1] := cnt + 1
  mem[pRev + 0] := 0
  mem[pRev + 1] := 0
  return mapLen + 2 + cur + 1
}

/-- Input of `lpEmitHostRend`, together with the 12 table pointers stored at `pHostPtrs` so that
`post` speaks of the same tables as `pre`. -/
structure EmitHostRendInput where
  M2 : NodeMap
  outerH2 : ℕ
  cells : List Cell
  padP : List ℕ
  padV : List ℕ
  padE : List ℕ
  faceAs : List ℕ
  side1 : List ℕ
  otn1 : List ℕ
  side2 : List ℕ
  otn2 : List ℕ
  hf1' : ℕ
  hf2 : ℕ
  topL0 : List ℕ
  topL1 : List ℕ
  mCellsOut : ℕ
  pFA : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pTop0 : ℕ
  pTop1 : ℕ
  pCount : ℕ
  pHole : ℕ
  pRev : ℕ

/-- Specification of `lpEmitHostRend`. The 12 table pointers in `pHostPtrs` stay fixed via `x`. -/
def lpEmitHostRendSpec (w : ℕ) : Spec EmitHostRendInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let mapLen := 1 + 4 * x.M2.F
    let totalCap := mapLen + 2 + x.mCellsOut + 1
    let pFA := x.pFA; let pPF := x.pPF; let pPO := x.pPO
    let pVF := x.pVF; let pVO := x.pVO; let pEF := x.pEF; let pEO := x.pEO
    let pTop0 := x.pTop0; let pTop1 := x.pTop1
    let pCount := x.pCount; let pHole := x.pHole; let pRev := x.pRev
    ⨆ (pHostPtrs : ℕ) (pOut : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pSide1 : ℕ) (pOTN1 : ℕ) (pSide2 : ℕ) (pOTN2 : ℕ),
      ⌜args = [pHostPtrs, pNT0, pNT1, pNT2, pNLab, pSide1, pOTN1, pSide2, pOTN2,
          x.M2.F, x.outerH2, nc, x.hf1', x.hf2, x.topL0.length, x.topL1.length, pOut] ∧
        x.faceAs.length = nc ∧
        x.side1.length = x.otn1.length ∧ x.side2.length = x.otn2.length ∧
        (∀ f ∈ x.faceAs, f < x.otn1.length) ∧
        (∀ f ∈ x.otn1, f < x.otn2.length) ∧
        (x.cells.flatMap Cell.encode).length + (2 * x.topL0.length + 4) +
          (2 * x.topL1.length + 4) ≤ x.mCellsOut ∧
        x.M2.F + 4 < 2 ^ w ∧ x.outerH2 < 2 ^ w ∧ x.hf1' < 2 ^ w ∧ x.hf2 < 2 ^ w ∧
        nc + 2 < 2 ^ w ∧
        pHostPtrs + 12 < 2 ^ w ∧
        pNT0 + x.M2.F < 2 ^ w ∧ pNT1 + x.M2.F < 2 ^ w ∧
        pNT2 + x.M2.F < 2 ^ w ∧ pNLab + x.M2.F < 2 ^ w ∧
        pFA + nc < 2 ^ w ∧
        pSide1 + x.side1.length < 2 ^ w ∧ pOTN1 + x.otn1.length < 2 ^ w ∧
        pSide2 + x.side2.length < 2 ^ w ∧ pOTN2 + x.otn2.length < 2 ^ w ∧
        pPF + (ps.flatten ++ x.padP).length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + (vs.flatten ++ x.padV).length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + (es.flatten ++ x.padE).length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pTop0 + x.topL0.length < 2 ^ w ∧ pTop1 + x.topL1.length < 2 ^ w ∧
        pCount + 1 < 2 ^ w ∧ pHole + 2 < 2 ^ w ∧ pRev + 2 < 2 ^ w ∧
        pOut + totalCap < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pHostPtrs [pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev] *
      Assn.list pNT0 (mapT0Table x.M2.toMap) * Assn.list pNT1 (mapT1Table x.M2.toMap) *
      Assn.list pNT2 (mapT2Table x.M2.toMap) * Assn.list pNLab (nodeMapLabEnc x.M2) *
      Assn.list pFA x.faceAs *
      Assn.list pSide1 x.side1 * Assn.list pOTN1 x.otn1 *
      Assn.list pSide2 x.side2 * Assn.list pOTN2 x.otn2 *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pTop0 x.topL0 * Assn.list pTop1 x.topL1 *
      Assn.free pCount 1 * Assn.free pHole 2 * Assn.free pRev 2 *
      Assn.free pOut totalCap
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let mapLen := 1 + 4 * x.M2.F
    let totalCap := mapLen + 2 + x.mCellsOut + 1
    let outCells := lpHostOutCellsPref x.cells x.faceAs x.side1 x.otn1 x.side2 x.otn2 nc
    let holeCell0 : Cell := ⟨x.topL0, x.topL0, [], x.hf1'⟩
    let holeCell1 : Cell := ⟨x.topL1, x.topL1, [], x.hf2⟩
    let host : Rendition := ⟨x.M2, x.outerH2, outCells ++ [holeCell0, holeCell1], 0⟩
    let pFA := x.pFA; let pPF := x.pPF; let pPO := x.pPO
    let pVF := x.pVF; let pVO := x.pVO; let pEF := x.pEF; let pEO := x.pEO
    let pTop0 := x.pTop0; let pTop1 := x.pTop1
    let pCount := x.pCount; let pHole := x.pHole; let pRev := x.pRev
    ⨆ (pHostPtrs : ℕ) (pOut : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ)
      (pSide1 : ℕ) (pOTN1 : ℕ) (pSide2 : ℕ) (pOTN2 : ℕ),
      ⌜args = [pHostPtrs, pNT0, pNT1, pNT2, pNLab, pSide1, pOTN1, pSide2, pOTN2,
          x.M2.F, x.outerH2, nc, x.hf1', x.hf2, x.topL0.length, x.topL1.length, pOut] ∧
        ret = host.encode.length⌝ *
      Assn.list pHostPtrs [pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev] *
      Assn.list pNT0 (mapT0Table x.M2.toMap) * Assn.list pNT1 (mapT1Table x.M2.toMap) *
      Assn.list pNT2 (mapT2Table x.M2.toMap) * Assn.list pNLab (nodeMapLabEnc x.M2) *
      Assn.list pFA x.faceAs *
      Assn.list pSide1 x.side1 * Assn.list pOTN1 x.otn1 *
      Assn.list pSide2 x.side2 * Assn.list pOTN2 x.otn2 *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pTop0 x.topL0 * Assn.list pTop1 x.topL1 *
      Assn.list pCount [outCells.length] *
      Assn.list pHole [outCells.length, outCells.length + 1] *
      Assn.list pRev [0, 0] *
      Assn.list pOut (host.encode ++ List.replicate (totalCap - host.encode.length) 0)

/-- Cost of `lpEmitHostRend`: linear in `M2.F`, cell sizes, and vortex lists. -/
def lpEmitHostRendCost (x : EmitHostRendInput) : ℕ :=
  140 * x.M2.F + 280 * x.cells.length + 60 * (x.cells.flatMap Cell.encode).length +
    120 * (x.topL0.length + x.topL1.length) + 700

end

set_option maxHeartbeats 6000000 in
public theorem lpEmitHostRend_meets {w : ℕ} {p : Program}
    {fn emitMapP emitOutP emitHoleP : ℕ}
    (hp : p.procs[fn]? = some (lpEmitHostRend emitMapP emitOutP emitHoleP))
    (hmap : Meets w p emitMapP ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50))
    (hout : Meets w p emitOutP ((lpEmitHostOutCellsSpec w).withCost fun x _ =>
      lpEmitHostOutCellsCost x.cells))
    (hhole : Meets w p emitHoleP ((lcEmitHoleCellSpec w).withCost fun x _ =>
      lcEmitHoleCellCost x.topNodes.length)) :
    Meets w p fn ((lpEmitHostRendSpec w).withCost fun x _ => lpEmitHostRendCost x) := by
  sep_enter x with hfaL hs1L hs2L hfa1 hot1 hmC hF2w houtW hf1W hf2W hncW hpPtr
    hpN0 hpN1 hpN2 hpNL hpFA hpS1 hpO1 hpS2 hpO2 hpPF hpPO hpVF hpVO hpEF hpEO
    hpT0 hpT1 hpCnt hpHl hpRv hpOut hw
  rcases x with ⟨M2, outerH2, cells, padP, padV, padE, faceAs, side1, otn1, side2, otn2,
    hf1', hf2, topL0, topL1, mCellsOut,
    pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev⟩
  dsimp only [lpEmitHostRendCost] at *
  wr_set nc := cells.length with hnc
  wr_set mapLen := 1 + 4 * M2.F with hmapLen
  wr_set totalCap := mapLen + 2 + mCellsOut + 1 with htotCap
  wr_set outCells := lpHostOutCellsPref cells faceAs side1 otn1 side2 otn2 nc with houtCells
  wr_set holeCell0 : Cell := ⟨topL0, topL0, [], hf1'⟩ with hhc0
  wr_set holeCell1 : Cell := ⟨topL1, topL1, [], hf2⟩ with hhc1
  wr_set host : Rendition := ⟨M2, outerH2, outCells ++ [holeCell0, holeCell1], 0⟩ with hhost
  have hMEncL : M2.encode.length = mapLen := glueNodeMap_encode_length M2
  have hhc0L : holeCell0.encode.length = 2 * topL0.length + 4 := by
    simp [holeCell0, Cell.encode, encList]; wr_omega
  have hhc1L : holeCell1.encode.length = 2 * topL1.length + 4 := by
    simp [holeCell1, Cell.encode, encList]; wr_omega
  have houtEncLe : (outCells.flatMap Cell.encode).length ≤ (cells.flatMap Cell.encode).length := by
    simpa [outCells, nc] using
      lpHostOutCellsPref_encLen_le cells faceAs side1 otn1 side2 otn2 nc le_rfl
  have houtCntLe : outCells.length ≤ nc :=
    lpHostOutCellsPref_length_le cells faceAs side1 otn1 side2 otn2 nc
  sep_step; subst pFA_1; sep_step; subst pPF_1; sep_step; subst pPO_1; sep_step; subst pVF_1
  sep_step; subst pVO_1; sep_step; subst pEF_1; sep_step; subst pEO_1; sep_step; subst pTop0_1
  sep_step; subst pTop1_1; sep_step; subst pCount_1; sep_step; subst pHole_1; sep_step; subst pRev_1
  sep_apply (show Assn.free pOut totalCap =
      Assn.free pOut mapLen * Assn.free (pOut + mapLen) 2 *
      Assn.free (pOut + (mapLen + 2)) (mCellsOut + 1) by
    rw [show totalCap = mapLen + 2 + (mCellsOut + 1) by wr_omega,
      Assn.free_add', Assn.free_add', Nat.add_assoc])
  sep_apply (show Assn.list pNT0 (mapT0Table M2.toMap) = Assn.list pNT0 (tab M2.F M2.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pNT1 (mapT1Table M2.toMap) = Assn.list pNT1 (tab M2.F M2.t1N) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list pNT2 (mapT2Table M2.toMap) = Assn.list pNT2 (tab M2.F M2.t2N) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list pNLab (nodeMapLabEnc M2) = Assn.list pNLab (tab M2.F M2.labN) from rfl)
  sep_step from (M2, M2.F)
  sep_apply (show Assn.list pNT0 (tab M2.F M2.t0N) = Assn.list pNT0 (mapT0Table M2.toMap) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pNT1 (tab M2.F M2.t1N) = Assn.list pNT1 (mapT1Table M2.toMap) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list pNT2 (tab M2.F M2.t2N) = Assn.list pNT2 (mapT2Table M2.toMap) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list pNLab (tab M2.F M2.labN) = Assn.list pNLab (nodeMapLabEnc M2) from rfl)
  have hml' : mapLen_1 = mapLen := by assumption
  subst hml'
  sep_apply (show Assn.free (pOut + mapLen) 2 = Assn.list (pOut + mapLen) [0, 0] from rfl)
  sep_step
  sep_step; subst base
  sep_step from (⟨cells, padP, padV, padE, faceAs, side1, otn1, side2, otn2, mCellsOut + 1⟩ :
    EmitHostOutCellsInput)
  have hcur0 : cur = (outCells.flatMap Cell.encode).length := by assumption
  subst hcur0
  sep_step
  have hcnt' : cnt = outCells.length := by assumption
  subst hcnt'
  sep_step
  sep_step from (⟨topL0, hf1', outCells.flatMap Cell.encode,
    mCellsOut + 1 - (outCells.flatMap Cell.encode).length⟩ : LcEmitHoleCellInput)
  have hcur1 : cur = (outCells.flatMap Cell.encode ++ holeCell0.encode).length := by
    rw [List.length_append]; exact hcur_1
  subst hcur1
  have hbuf1 : Assn.list (pOut + (mapLen + 2))
      ((outCells.flatMap Cell.encode ++ holeCell0.encode) ++
        List.replicate (mCellsOut + 1 - (outCells.flatMap Cell.encode).length -
          holeCell0.encode.length) 0) =
      Assn.list (pOut + (mapLen + 2))
      ((outCells.flatMap Cell.encode ++ holeCell0.encode) ++
        List.replicate (mCellsOut + 1 -
          (outCells.flatMap Cell.encode ++ holeCell0.encode).length) 0) := by
    rw [List.length_append, Nat.sub_sub]
  sep_apply hbuf1
  sep_step from (⟨topL1, hf2, outCells.flatMap Cell.encode ++ holeCell0.encode,
    mCellsOut + 1 - (outCells.flatMap Cell.encode ++ holeCell0.encode).length⟩ :
    LcEmitHoleCellInput)
  have hcur2 : cur =
      (outCells.flatMap Cell.encode ++ holeCell0.encode ++ holeCell1.encode).length := by
    rw [List.length_append]; exact hcur_2
  subst hcur2
  wr_set cellsEnc := outCells.flatMap Cell.encode ++ holeCell0.encode ++ holeCell1.encode with hce
  have hceL : cellsEnc.length ≤ mCellsOut := by
    simp only [cellsEnc, List.length_append, hhc0L, hhc1L]; wr_omega
  have hbuf2 : Assn.list (pOut + (mapLen + 2))
      (cellsEnc ++ List.replicate (mCellsOut + 1 -
        (outCells.flatMap Cell.encode ++ holeCell0.encode).length - holeCell1.encode.length) 0) =
      Assn.list (pOut + (mapLen + 2))
      (cellsEnc ++ List.replicate (mCellsOut + 1 - cellsEnc.length) 0) := by
    simp only [cellsEnc, List.length_append, Nat.sub_sub]
  sep_apply hbuf2
  sep_step
  rw [glue_set_after cellsEnc 0 (by wr_omega) rfl]
  sep_apply (show Assn.free pHole 2 = Assn.list pHole [0, 0] from rfl)
  sep_apply (show Assn.free pRev 2 = Assn.list pRev [0, 0] from rfl)
  sep_step; sep_step; sep_step; sep_step
  have hhostEnc : host.encode = M2.encode ++ [outerH2, outCells.length + 2] ++
      cellsEnc ++ [0] := lpHostRend_encode M2 outerH2 outCells holeCell0 holeCell1
  have hhostLen : host.encode.length = mapLen + 2 + cellsEnc.length + 1 := by
    rw [hhostEnc]; simp [hMEncL]; wr_omega
  have hmerge :
      Assn.list pOut M2.encode *
      Assn.list (pOut + mapLen) (([0, 0].set 0 outerH2).set 1 (outCells.length + 2)) *
      Assn.list (pOut + (mapLen + 2))
        ((cellsEnc ++ [0]) ++ List.replicate (mCellsOut + 1 - cellsEnc.length - 1) 0) =
      Assn.list pOut (host.encode ++ List.replicate (totalCap - host.encode.length) 0) := by
    have h2 : (([0, 0].set 0 outerH2).set 1 (outCells.length + 2)) =
        [outerH2, outCells.length + 2] := rfl
    rw [h2, hhostLen, hhostEnc,
      show totalCap - (mapLen + 2 + cellsEnc.length + 1) =
        mCellsOut + 1 - cellsEnc.length - 1 by wr_omega]
    rw [show (M2.encode ++ [outerH2, outCells.length + 2] ++ cellsEnc ++ [0]) ++
        List.replicate (mCellsOut + 1 - cellsEnc.length - 1) 0 =
        (M2.encode ++ [outerH2, outCells.length + 2]) ++
        ((cellsEnc ++ [0]) ++ List.replicate (mCellsOut + 1 - cellsEnc.length - 1) 0) by
      simp [List.append_assoc]]
    conv_rhs => rw [Assn.list_append, Assn.list_append, List.length_append, hMEncL]
    simp only [List.length_cons, List.length_nil, Nat.add_assoc]
  sep_apply hmerge
  dsimp only [lpEmitHostOutCellsCost, lcEmitHoleCellCost]
  sep_run
  exact hhostLen.symm

/-! ## 3. `lpPeelHost`: double peel and emit two-hole planar host -/


end MinorDecomp
