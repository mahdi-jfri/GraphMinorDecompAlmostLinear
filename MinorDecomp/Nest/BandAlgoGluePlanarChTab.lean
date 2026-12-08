/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarFilt
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar sphere chord-table filter

Provides:
1. `lpFilterSphereChTab`: filters and remaps the 10-word chord table of kept surface cells in
   `O(nc + 1)`.
2. `lpFilterSphereCells`: unpacks `pCellPtrs` and calls `lpFilterSphereArrays` and
   `lpFilterSphereChTab`, writing both the filtered cell arrays and the remapped 10-word chord
   table in linear time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `lpFilterSphereChTab`: filter and remap the 10-word chord table -/

@[expose] public section

/-- Filter and remap the 10-word chord table rows of kept cells (`side[fA] = 1 ∧ side[fB] = 1`)
into `qChTab`, returning the number of kept cells. -/
wram_def lpFilterSphereChTab (remapRow : ℕ) (nc, pFA, pFB, pSide, pOTN, pChTab, qChTab) {
  kc := 0
  for i in 0 .. nc {
    fA := mem[pFA + i]
    fB := mem[pFB + i]
    sA := mem[pSide + fA]
    sB := mem[pSide + fB]
    if sA == 1 {
      if sB == 1 {
        u := remapRow(pChTab, i, pOTN, qChTab, kc)
        kc := kc + 1
      } else {
        kc := kc
      }
    } else {
      kc := kc
    }
  }
  return kc
}

/-- Input of `lpFilterSphereChTab`. -/
structure FilterSphereChTabInput where
  cells : List Cell
  faceAs : List ℕ
  faceBs : List ℕ
  side : List ℕ
  otn : List ℕ
  chTab : List ℕ

/-- Specification of `lpFilterSphereChTab`. -/
def lpFilterSphereChTabSpec (w : ℕ) : Spec FilterSphereChTabInput where
  pre := fun x args =>
    let nc := x.cells.length
    ⨆ (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pOTN : ℕ) (pChTab : ℕ) (qChTab : ℕ),
      ⌜args = [nc, pFA, pFB, pSide, pOTN, pChTab, qChTab] ∧
        x.faceAs.length = nc ∧ x.faceBs.length = nc ∧ x.side.length = x.otn.length ∧
        10 * nc ≤ x.chTab.length ∧
        (∀ f ∈ x.faceAs, f < x.otn.length) ∧ (∀ f ∈ x.faceBs, f < x.otn.length) ∧
        (∀ k < nc, ∀ z ∈ (x.chTab.drop (10 * k + 4)).take 6, z < x.otn.length) ∧
        pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pSide + x.side.length < 2 ^ w ∧ pOTN + x.otn.length < 2 ^ w ∧
        pChTab + x.chTab.length < 2 ^ w ∧ qChTab + 10 * nc < 2 ^ w ∧
        10 * nc + 10 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFA x.faceAs * Assn.list pFB x.faceBs *
      Assn.list pSide x.side * Assn.list pOTN x.otn *
      Assn.list pChTab x.chTab * Assn.free qChTab (10 * nc)
  post := fun x args ret =>
    let nc := x.cells.length
    let recs := lpSphereRecsPref x.cells x.faceAs x.faceBs x.side x.otn x.chTab nc
    let chTab' := (recs.map (·.2.2)).flatten
    ⨆ (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pOTN : ℕ) (pChTab : ℕ) (qChTab : ℕ),
      ⌜args = [nc, pFA, pFB, pSide, pOTN, pChTab, qChTab] ∧ ret = recs.length⌝ *
      Assn.list pFA x.faceAs * Assn.list pFB x.faceBs *
      Assn.list pSide x.side * Assn.list pOTN x.otn *
      Assn.list pChTab x.chTab *
      Assn.list qChTab (chTab' ++ List.replicate (10 * nc - 10 * recs.length) 0)

/-- Cost of `lpFilterSphereChTab`: `O(nc + 1)`. -/
def lpFilterSphereChTabCost (nc : ℕ) : ℕ := 640 * nc + 40

end

set_option maxHeartbeats 2000000 in
public theorem lpFilterSphereChTab_meets {w : ℕ} {p : Program} {fn remapRow : ℕ}
    (hp : p.procs[fn]? = some (lpFilterSphereChTab remapRow))
    (hrm : Meets w p remapRow ((lpRemapChordRowSpec w).withCost fun _ _ => lpRemapChordRowCost)) :
    Meets w p fn ((lpFilterSphereChTabSpec w).withCost fun x _ =>
      lpFilterSphereChTabCost x.cells.length) := by
  sep_enter x with hfaL hfbL hsdL hchL hfaF hfbF hchF hpFA hpFB hpSd hpOT hpCh hqCh h10w hw
  rcases x with ⟨cells, faceAs, faceBs, side, otn, chTab⟩
  dsimp only [lpFilterSphereChTabCost] at *
  wr_set nc := cells.length with hnc
  sep_step
  sep_apply (show Assn.free qChTab (10 * nc) = Assn.list qChTab (List.replicate (10 * nc) 0)
    from rfl)
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let R := lpSphereRecsPref cells faceAs faceBs side otn chTab i
    let CT := (R.map (·.2.2)).flatten
    ⟨[nc, pFA, pFB, pSide, pOTN, pChTab, qChTab, R.length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     i ≤ nc, 630 * (nc - i) + 4,
     [Assn.list pFA faceAs, Assn.list pFB faceBs,
      Assn.list pSide side, Assn.list pOTN otn, Assn.list pChTab chTab,
      Assn.list qChTab (CT ++ List.replicate (10 * nc - 10 * R.length) 0)]⟩)
    with ⟨fA0, fB0, sA0, sB0, u0⟩
  · have hi : i < nc := by wr_omega
    wr_set R := lpSphereRecsPref cells faceAs faceBs side otn chTab i with hRdef
    wr_set CT := (R.map (·.2.2)).flatten with hCTdef
    have hfa_lt : faceAs[i]'(by wr_omega) < otn.length := hfaF _ (List.getElem_mem _)
    have hfb_lt : faceBs[i]'(by wr_omega) < otn.length := hfbF _ (List.getElem_mem _)
    have hRL : R.length ≤ i := lpSphereRecsPref_length_le cells faceAs faceBs side otn chTab i
    have hCTL : CT.length = 10 * R.length :=
      lpSphereRecsPref_chTab_length cells faceAs faceBs side otn chTab (by wr_omega)
    have hgfa : faceAs.getD i 0 = faceAs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgfb : faceBs.getD i 0 = faceBs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step; sep_step; sep_step; sep_step; sep_step
    · sep_step
      · have hsA1 : side.getD (faceAs.getD i 0) 0 = 1 := by
          rw [hgfa, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        have hsB1 : side.getD (faceBs.getD i 0) 0 = 1 := by
          rw [hgfb, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        have hgc : cells.getD i emptyCell = cells[i] := List.getD_eq_getElem _ _ hi
        wr_set c' : Cell := ⟨cells[i].ports, cells[i].verts, cells[i].edges,
          otn.getD (faceAs.getD i 0) 0⟩
        wr_set row' := lpRemapRow10 otn chTab i
        have hsome : lpSphereCellRec cells faceAs faceBs side otn chTab i =
            some (c', otn.getD (faceBs.getD i 0) 0, row') := by
          unfold lpSphereCellRec
          simp only [hsA1, hsB1, and_self, decide_true, ↓reduceIte, hgc, c', row']
        have hR1 : lpSphereRecsPref cells faceAs faceBs side otn chTab (i + 1) =
            R ++ [(c', otn.getD (faceBs.getD i 0) 0, row')] := by
          rw [lpSphereRecsPref_succ, hsome]; rfl
        have hRL1 : (lpSphereRecsPref cells faceAs faceBs side otn chTab (i + 1)).length =
            R.length + 1 := by rw [hR1]; simp
        have hCT1 : ((lpSphereRecsPref cells faceAs faceBs side otn chTab (i + 1)).map
            (·.2.2)).flatten = CT ++ row' := by rw [hR1]; simp [CT]
        have hchF_i : ∀ z ∈ (chTab.drop (10 * i + 4)).take 6, z < otn.length := hchF i hi
        sep_step from (⟨chTab, i, otn, CT, R.length, 10 * nc - 10 * R.length⟩ : RemapChordRowInput)
        rw [show 10 * nc - 10 * R.length - 10 = 10 * nc - 10 * (R.length + 1) by wr_omega,
          ← hCT1, ← hRL1]
        dsimp only [lpRemapChordRowCost]
        sep_step
      · have hneB : side.getD (faceBs.getD i 0) 0 ≠ 1 := by
          rw [hgfb, List.getD_eq_getElem _ _ (by wr_omega), ← hsB]; wr_omega
        have hnone : lpSphereCellRec cells faceAs faceBs side otn chTab i = none := by
          unfold lpSphereCellRec
          rw [ite_eq_right (by intro h; exact hneB (of_decide_eq_true h).2)]
        have hstay : lpSphereRecsPref cells faceAs faceBs side otn chTab (i + 1) = R := by
          rw [lpSphereRecsPref_succ, hnone, Option.toList_none, List.append_nil]
        rw [hstay]
        sep_run
    · have hneA : side.getD (faceAs.getD i 0) 0 ≠ 1 := by
        rw [hgfa, List.getD_eq_getElem _ _ (by wr_omega), ← hsA]; wr_omega
      have hnone : lpSphereCellRec cells faceAs faceBs side otn chTab i = none := by
        unfold lpSphereCellRec
        rw [ite_eq_right (by intro h; exact hneA (of_decide_eq_true h).1)]
      have hstay : lpSphereRecsPref cells faceAs faceBs side otn chTab (i + 1) = R := by
        rw [lpSphereRecsPref_succ, hnone, Option.toList_none, List.append_nil]
      rw [hstay]
      sep_run
  · sep_run

/-! ## 2. `lpFilterSphereCells`: unpack `pCellPtrs` and run both passes -/

@[expose] public section

/-- Filter surface cells and remap their faces and 10-word chord table, reading all 19 cell
pointers from `pCellPtrs`. Returns the number of kept cells. -/
wram_def lpFilterSphereCells (filterArr filterChTab : ℕ) (pCellPtrs, nc, pSide, pOTN) {
  pFA := mem[pCellPtrs + 0]
  pFB := mem[pCellPtrs + 1]
  pPF := mem[pCellPtrs + 2]
  pPO := mem[pCellPtrs + 3]
  pVF := mem[pCellPtrs + 4]
  pVO := mem[pCellPtrs + 5]
  pEF := mem[pCellPtrs + 6]
  pEO := mem[pCellPtrs + 7]
  pChTab := mem[pCellPtrs + 8]
  qFA := mem[pCellPtrs + 9]
  qFB := mem[pCellPtrs + 10]
  qNp := mem[pCellPtrs + 11]
  qPF := mem[pCellPtrs + 12]
  qPO := mem[pCellPtrs + 13]
  qVF := mem[pCellPtrs + 14]
  qVO := mem[pCellPtrs + 15]
  qEF := mem[pCellPtrs + 16]
  qEO := mem[pCellPtrs + 17]
  qChTab := mem[pCellPtrs + 18]
  kc := filterArr(nc, pFA, pFB, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
    qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO)
  kc2 := filterChTab(nc, pFA, pFB, pSide, pOTN, pChTab, qChTab)
  return kc
}

/-- Input of `lpFilterSphereCells`, together with the 19 table pointers stored at `pCellPtrs` so
that `post` speaks of the same tables as `pre`. -/
structure FilterSphereCellsInput where
  cells : List Cell
  faceAs : List ℕ
  faceBs : List ℕ
  side : List ℕ
  otn : List ℕ
  chTab : List ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  pFA : ℕ
  pFB : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pChTab : ℕ
  qFA : ℕ
  qFB : ℕ
  qNp : ℕ
  qPF : ℕ
  qPO : ℕ
  qVF : ℕ
  qVO : ℕ
  qEF : ℕ
  qEO : ℕ
  qChTab : ℕ

/-- Specification of `lpFilterSphereCells`. The 19 table pointers stay fixed via `x`. -/
def lpFilterSphereCellsSpec (w : ℕ) : Spec FilterSphereCellsInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let pFA := x.pFA
    let pFB := x.pFB
    let pPF := x.pPF
    let pPO := x.pPO
    let pVF := x.pVF
    let pVO := x.pVO
    let pEF := x.pEF
    let pEO := x.pEO
    let pChTab := x.pChTab
    let qFA := x.qFA
    let qFB := x.qFB
    let qNp := x.qNp
    let qPF := x.qPF
    let qPO := x.qPO
    let qVF := x.qVF
    let qVO := x.qVO
    let qEF := x.qEF
    let qEO := x.qEO
    let qChTab := x.qChTab
    ⨆ (pCellPtrs : ℕ) (pSide : ℕ) (pOTN : ℕ),
      ⌜args = [pCellPtrs, nc, pSide, pOTN] ∧
        x.faceAs.length = nc ∧ x.faceBs.length = nc ∧ x.side.length = x.otn.length ∧
        10 * nc ≤ x.chTab.length ∧
        (∀ f ∈ x.faceAs, f < x.otn.length) ∧ (∀ f ∈ x.faceBs, f < x.otn.length) ∧
        (∀ k < nc, ∀ z ∈ (x.chTab.drop (10 * k + 4)).take 6, z < x.otn.length) ∧
        ps.flatten.length ≤ x.capP ∧ vs.flatten.length ≤ x.capV ∧ es.flatten.length ≤ x.capE ∧
        pCellPtrs + 19 < 2 ^ w ∧ pSide + x.side.length < 2 ^ w ∧ pOTN + x.otn.length < 2 ^ w ∧
        pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pPF + x.capP < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + x.capV < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + x.capE < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pChTab + x.chTab.length < 2 ^ w ∧
        qFA + nc < 2 ^ w ∧ qFB + nc < 2 ^ w ∧ qNp + nc < 2 ^ w ∧
        qPF + x.capP < 2 ^ w ∧ qPO + nc + 1 < 2 ^ w ∧
        qVF + x.capV < 2 ^ w ∧ qVO + nc + 1 < 2 ^ w ∧
        qEF + x.capE < 2 ^ w ∧ qEO + nc + 1 < 2 ^ w ∧
        qChTab + 10 * nc < 2 ^ w ∧ 10 * nc + 10 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCellPtrs [pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
        qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab] *
      Assn.list pSide x.side * Assn.list pOTN x.otn *
      Assn.list pFA x.faceAs * Assn.list pFB x.faceBs *
      Assn.list pPF (ps.flatten ++ List.replicate (x.capP - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.capV - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.capE - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pChTab x.chTab *
      Assn.free qFA nc * Assn.free qFB nc * Assn.free qNp nc *
      Assn.free qPF x.capP * Assn.free qPO (nc + 1) *
      Assn.free qVF x.capV * Assn.free qVO (nc + 1) *
      Assn.free qEF x.capE * Assn.free qEO (nc + 1) *
      Assn.free qChTab (10 * nc)
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let recs := lpSphereRecsPref x.cells x.faceAs x.faceBs x.side x.otn x.chTab nc
    let cells' := recs.map (·.1)
    let fBs' := recs.map (·.2.1)
    let chTab' := (recs.map (·.2.2)).flatten
    let ps' := cells'.map Cell.ports
    let vs' := cells'.map Cell.verts
    let es' := cells'.map Cell.edges
    let pFA := x.pFA
    let pFB := x.pFB
    let pPF := x.pPF
    let pPO := x.pPO
    let pVF := x.pVF
    let pVO := x.pVO
    let pEF := x.pEF
    let pEO := x.pEO
    let pChTab := x.pChTab
    let qFA := x.qFA
    let qFB := x.qFB
    let qNp := x.qNp
    let qPF := x.qPF
    let qPO := x.qPO
    let qVF := x.qVF
    let qVO := x.qVO
    let qEF := x.qEF
    let qEO := x.qEO
    let qChTab := x.qChTab
    ⨆ (pCellPtrs : ℕ) (pSide : ℕ) (pOTN : ℕ),
      ⌜args = [pCellPtrs, nc, pSide, pOTN] ∧ ret = cells'.length⌝ *
      Assn.list pCellPtrs [pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
        qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab] *
      Assn.list pSide x.side * Assn.list pOTN x.otn *
      Assn.list pFA x.faceAs * Assn.list pFB x.faceBs *
      Assn.list pPF (ps.flatten ++ List.replicate (x.capP - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.capV - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.capE - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pChTab x.chTab *
      Assn.list qFA (cells'.map Cell.face ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qFB (fBs' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qNp (cells'.map (fun c => c.ports.length) ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qPF (ps'.flatten ++ List.replicate (x.capP - ps'.flatten.length) 0) *
      Assn.list qPO (csrListOffs ps' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qVF (vs'.flatten ++ List.replicate (x.capV - vs'.flatten.length) 0) *
      Assn.list qVO (csrListOffs vs' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qEF (es'.flatten ++ List.replicate (x.capE - es'.flatten.length) 0) *
      Assn.list qEO (csrListOffs es' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qChTab (chTab' ++ List.replicate (10 * nc - 10 * cells'.length) 0)

/-- Cost of `lpFilterSphereCells`: linear in `nc` and the three flat cell-list lengths. -/
def lpFilterSphereCellsCost (x : FilterSphereCellsInput) : ℕ :=
  1000 * x.cells.length +
    50 * ((x.cells.map Cell.ports).flatten.length +
          (x.cells.map Cell.verts).flatten.length +
          (x.cells.map Cell.edges).flatten.length) + 300

end

set_option maxHeartbeats 4000000 in
public theorem lpFilterSphereCells_meets {w : ℕ} {p : Program} {fn filterArr filterChTab : ℕ}
    (hp : p.procs[fn]? = some (lpFilterSphereCells filterArr filterChTab))
    (harr : Meets w p filterArr ((lpFilterSphereArraysSpec w).withCost fun x _ =>
      lpFilterSphereArraysCost x))
    (hch : Meets w p filterChTab ((lpFilterSphereChTabSpec w).withCost fun x _ =>
      lpFilterSphereChTabCost x.cells.length)) :
    Meets w p fn ((lpFilterSphereCellsSpec w).withCost fun x _ => lpFilterSphereCellsCost x) := by
  sep_enter x with hfaL hfbL hsdL hchL hfaF hfbF hchF hcpP hcpV hcpE
    hpPtr hpSd hpOT hpFA hpFB hpPF hpPO hpVF hpVO hpEF hpEO hpCh
    hqFA hqFB hqNp hqPF hqPO hqVF hqVO hqEF hqEO hqCh h10w hw
  rcases x with ⟨cells, faceAs, faceBs, side, otn, chTab, capP, capV, capE,
    pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
    qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab⟩
  dsimp only [lpFilterSphereCellsCost] at *
  have hirrel := lpSphereRecsPref_cells_chTab_irrel cells faceAs faceBs side otn [] chTab
    cells.length
  sep_step; subst pFA_1; sep_step; subst pFB_1; sep_step; subst pPF_1; sep_step; subst pPO_1
  sep_step; subst pVF_1; sep_step; subst pVO_1; sep_step; subst pEF_1; sep_step; subst pEO_1
  sep_step; subst pChTab_1
  sep_step; subst qFA_1; sep_step; subst qFB_1; sep_step; subst qNp_1; sep_step; subst qPF_1
  sep_step; subst qPO_1; sep_step; subst qVF_1; sep_step; subst qVO_1; sep_step; subst qEF_1
  sep_step; subst qEO_1; sep_step; subst qChTab_1
  sep_step from (⟨cells, faceAs, faceBs, side, otn, capP, capV, capE⟩ : FilterSphereArraysInput)
  sep_step from (⟨cells, faceAs, faceBs, side, otn, chTab⟩ : FilterSphereChTabInput)
  rw [hirrel.1, hirrel.2]
  simp only [List.length_map]
  dsimp only [lpFilterSphereArraysCost, lpFilterSphereChTabCost]
  sep_run

end MinorDecomp
