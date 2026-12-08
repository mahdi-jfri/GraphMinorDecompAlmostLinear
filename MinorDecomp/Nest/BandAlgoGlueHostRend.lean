/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostLists
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: encoding host cells and host renditions

Second part of `letterCrossHostDet` and `letterHandleHostDet`:

1. `lcEmitCell`: write `(Cell.mk c.ports c.verts c.edges face).encode` from CSR cell arrays into
   a zero-padded output buffer (`O(|c.encode|)`).
2. `lcEmitHoleCell`: write `(Cell.mk topNodes topNodes [] holeFace).encode` into a zero-padded
   output buffer (`O(|topNodes| + 1)`).
3. `lcEmitFarCells`: emit `(lhFarCells cs fAs fBs side otn (mpTab.getD · 0)).flatMap Cell.encode`
   into a zero-padded buffer, updating `[cnt, pos]` (`O(|cs| + Σ(|ports| + |verts| + |edges|))`).
   With `fBs = fAs`, this also emits `nearCells`.
4. `lcBuildHostRend`: assemble `Rendition.encode (lhHostRend H_map outerF holeCell rest).H` from
   `H_map.encode`, `outerF`, `topNodes`, `holeF`, and `rest.flatMap Cell.encode`
   (`O(|H.encode|)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## Pure helper lemmas -/

public section

theorem cell_encode_eq_parts (p v e : List ℕ) (f : ℕ) :
    (Cell.mk p v e f).encode =
      ([p.length] ++ p) ++ ([v.length] ++ v) ++ ([e.length] ++ e) ++ [f] := by
  simp [Cell.encode, encList]

theorem holeCell_encode_eq (top : List ℕ) (f : ℕ) :
    (Cell.mk top top [] f).encode =
      ([top.length] ++ top) ++ ([top.length] ++ top) ++ [0, f] := by
  simp [Cell.encode, encList, List.append_assoc]

theorem hostRend_encode_eq (M : NodeMap) (outer : ℕ) (hole : Cell) (rest : List Cell) :
    (lhHostRend M outer hole rest).H.encode =
      M.encode ++ [outer, rest.length + 1] ++ hole.encode ++ rest.flatMap Cell.encode ++ [0] := by
  simp [lhHostRend, Rendition.encode, List.append_assoc]

end

/-! ## 1. `lcEmitCell`: encode one cell from CSR arrays into an output buffer -/

@[expose] public section

/-- Write `(Cell.mk c.ports c.verts c.edges face).encode` at `pOut + pos` from CSR cell arrays and
return the updated cursor `pos + c.encode.length`. -/
wram_def lcEmitCell (copyOffP : ℕ) (pPF, pPO, pVF, pVO, pEF, pEO, k, face, pOut, pos) {
  pLo := mem[pPO + k]
  pHi := mem[pPO + k + 1]
  np := pHi - pLo
  mem[pOut + pos] := np
  r := copyOffP(pPF, pLo, pOut, pos + 1, np)
  pos := pos + 1 + np
  vLo := mem[pVO + k]
  vHi := mem[pVO + k + 1]
  nv := vHi - vLo
  mem[pOut + pos] := nv
  r := copyOffP(pVF, vLo, pOut, pos + 1, nv)
  pos := pos + 1 + nv
  eLo := mem[pEO + k]
  eHi := mem[pEO + k + 1]
  ne := eHi - eLo
  mem[pOut + pos] := ne
  r := copyOffP(pEF, eLo, pOut, pos + 1, ne)
  pos := pos + 1 + ne
  mem[pOut + pos] := face
  return pos + 1
}

/-- Input of `lcEmitCell`. -/
structure LcEmitCellInput where
  cells : List Cell
  padP : List ℕ
  padV : List ℕ
  padE : List ℕ
  k : ℕ
  face : ℕ
  pref : List ℕ
  mOut : ℕ

/-- Specification of `lcEmitCell`: appends `(Cell.mk c.ports c.verts c.edges face).encode` to
`pref` inside the zero-padded output buffer and returns the new cursor position. -/
def lcEmitCellSpec (w : ℕ) : Spec LcEmitCellInput where
  pre := fun x args =>
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let c := x.cells.getD x.k emptyCell
    let cEncLen := c.ports.length + c.verts.length + c.edges.length + 4
    ⨆ (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pOut : ℕ),
      ⌜args = [pPF, pPO, pVF, pVO, pEF, pEO, x.k, x.face, pOut, x.pref.length] ∧
        x.k < x.cells.length ∧ cEncLen ≤ x.mOut ∧
        pPF + (ps.flatten ++ x.padP).length < 2 ^ w ∧ pPO + x.cells.length + 1 < 2 ^ w ∧
        pVF + (vs.flatten ++ x.padV).length < 2 ^ w ∧ pVO + x.cells.length + 1 < 2 ^ w ∧
        pEF + (es.flatten ++ x.padE).length < 2 ^ w ∧ pEO + x.cells.length + 1 < 2 ^ w ∧
        pOut + x.pref.length + x.mOut < 2 ^ w ∧ x.face < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pOut (x.pref ++ List.replicate x.mOut 0)
  post := fun x args ret =>
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let c := x.cells.getD x.k emptyCell
    let cEnc := (Cell.mk c.ports c.verts c.edges x.face).encode
    ⨆ (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pOut : ℕ),
      ⌜args = [pPF, pPO, pVF, pVO, pEF, pEO, x.k, x.face, pOut, x.pref.length] ∧
        ret = x.pref.length + cEnc.length⌝ *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pOut ((x.pref ++ cEnc) ++ List.replicate (x.mOut - cEnc.length) 0)

/-- Cost of `lcEmitCell`: `O(|c.ports| + |c.verts| + |c.edges| + 1)`. -/
def lcEmitCellCost (c : Cell) : ℕ :=
  60 * (c.ports.length + c.verts.length + c.edges.length) + 200

end

private theorem csr_slice_info (xss : List (List ℕ)) (pad : List ℕ) {k : ℕ} (hk : k < xss.length) :
    (csrListOffs xss)[k]'(by simp [csrListOffs]; wr_omega) = (xss.take k).flatten.length ∧
    (csrListOffs xss)[k + 1]'(by simp [csrListOffs]; wr_omega) =
      (xss.take k).flatten.length + xss[k].length ∧
    ((xss.flatten ++ pad).drop (xss.take k).flatten.length).take xss[k].length = xss[k] ∧
    (xss.take k).flatten.length + xss[k].length ≤ (xss.flatten ++ pad).length := by
  have hsl := glue_flatten_slice xss hk pad
  have hsucc := glueFlat_take_succ xss hk
  have hle := glueFlat_take_length_le xss (k + 1)
  refine ⟨by simp only [csrListOffs, List.getElem_ofFn], ?_, hsl.1, ?_⟩
  · simp only [csrListOffs, List.getElem_ofFn]
    rw [hsucc, List.length_append]
  · simp only [List.length_append]
    rw [hsucc, List.length_append] at hle
    wr_omega

set_option maxHeartbeats 1000000 in
public theorem lcEmitCell_meets {w : ℕ} {p : Program} {fn copyOffP : ℕ}
    (hp : p.procs[fn]? = some (lcEmitCell copyOffP))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcEmitCellSpec w).withCost fun x _ =>
      lcEmitCellCost (x.cells.getD x.k emptyCell)) := by
  sep_enter x with hk hroom hpPF hpPO hpVF hpVO hpEF hpEO hpOut hfaceW hw1
  rcases x with ⟨cells, padP, padV, padE, k, face, pref, mOut⟩
  dsimp only [lcEmitCellCost] at *
  wr_set c := cells.getD k emptyCell with hc_def
  have hck : c = cells[k] := List.getD_eq_getElem cells emptyCell hk
  wr_set ps := cells.map Cell.ports
  wr_set vs := cells.map Cell.verts
  wr_set es := cells.map Cell.edges
  have hpsL : ps.length = cells.length := by simp [ps]
  have hvsL : vs.length = cells.length := by simp [vs]
  have hesL : es.length = cells.length := by simp [es]
  have hpInfo := csr_slice_info ps padP (by wr_omega : k < ps.length)
  have hvInfo := csr_slice_info vs padV (by wr_omega : k < vs.length)
  have heInfo := csr_slice_info es padE (by wr_omega : k < es.length)
  have hpk : ps[k]'(by wr_omega) = c.ports := by simp [ps, hck]
  have hvk : vs[k]'(by wr_omega) = c.verts := by simp [vs, hck]
  have hek : es[k]'(by wr_omega) = c.edges := by simp [es, hck]
  rw [hpk] at hpInfo; rw [hvk] at hvInfo; rw [hek] at heInfo
  obtain ⟨hp0, hp1, hpS, hpLe⟩ := hpInfo
  obtain ⟨hv0, hv1, hvS, hvLe⟩ := hvInfo
  obtain ⟨he0, he1, heS, heLe⟩ := heInfo
  have hpoL : (csrListOffs ps).length = cells.length + 1 := by simp [csrListOffs, hpsL]
  have hvoL : (csrListOffs vs).length = cells.length + 1 := by simp [csrListOffs, hvsL]
  have heoL : (csrListOffs es).length = cells.length + 1 := by simp [csrListOffs, hesL]
  wr_set P := c.ports; wr_set V := c.verts; wr_set E := c.edges
  have henc : (Cell.mk P V E face).encode =
      ((((((pref ++ [P.length]) ++ P) ++ [V.length]) ++ V) ++ [E.length]) ++ E ++ [face]).drop
        pref.length := by
    rw [cell_encode_eq_parts]; simp [List.append_assoc]
  have hEncEq : (Cell.mk P V E face).encode =
      ([P.length] ++ P) ++ ([V.length] ++ V) ++ ([E.length] ++ E) ++ [face] :=
    cell_encode_eq_parts P V E face
  have hEncL : (Cell.mk P V E face).encode.length = P.length + V.length + E.length + 4 := by
    rw [hEncEq]; simp; wr_omega
  sep_step; rw [hp0] at hpLo; subst hpLo
  sep_step; rw [hp1] at hpHi; subst hpHi
  sep_step; rw [Nat.add_sub_cancel_left] at hnp; subst hnp
  sep_step
  rw [glue_set_after pref P.length (by wr_omega) rfl]
  sep_step from (ps.flatten ++ padP, (ps.take k).flatten.length, P.length,
    (pref ++ [P.length]) ++ List.replicate (mOut - 1) 0, pref.length + 1)
  rw [hpS, glue_copy_after_of (pref ++ [P.length]) P (by simp) rfl, Nat.sub_sub]
  sep_step; subst hpos
  sep_step; rw [hv0] at hvLo; subst hvLo
  sep_step; rw [hv1] at hvHi; subst hvHi
  sep_step; rw [Nat.add_sub_cancel_left] at hnv; subst hnv
  sep_step
  rw [glue_set_after ((pref ++ [P.length]) ++ P) V.length (by wr_omega) (by simp; wr_omega), Nat.sub_sub]
  sep_step from (vs.flatten ++ padV, (vs.take k).flatten.length, V.length,
    (((pref ++ [P.length]) ++ P) ++ [V.length]) ++ List.replicate (mOut - (1 + P.length + 1)) 0,
    pref.length + 1 + P.length + 1)
  rw [hvS, glue_copy_after_of (((pref ++ [P.length]) ++ P) ++ [V.length]) V (by simp; wr_omega) rfl,
    Nat.sub_sub]
  sep_step; subst hpos
  sep_step; rw [he0] at heLo; subst heLo
  sep_step; rw [he1] at heHi; subst heHi
  sep_step; rw [Nat.add_sub_cancel_left] at hne; subst hne
  sep_step
  rw [glue_set_after ((((pref ++ [P.length]) ++ P) ++ [V.length]) ++ V) E.length (by wr_omega)
    (by simp; wr_omega), Nat.sub_sub]
  sep_step from (es.flatten ++ padE, (es.take k).flatten.length, E.length,
    (((((pref ++ [P.length]) ++ P) ++ [V.length]) ++ V) ++ [E.length]) ++
      List.replicate (mOut - (1 + P.length + 1 + V.length + 1)) 0,
    pref.length + 1 + P.length + 1 + V.length + 1)
  rw [heS, glue_copy_after_of (((((pref ++ [P.length]) ++ P) ++ [V.length]) ++ V) ++ [E.length]) E
    (by simp; wr_omega) rfl, Nat.sub_sub]
  sep_step; subst hpos
  sep_step
  rw [glue_set_after ((((((pref ++ [P.length]) ++ P) ++ [V.length]) ++ V) ++ [E.length]) ++ E)
    face (by wr_omega) (by simp; wr_omega), Nat.sub_sub]
  have hfinL : (((((((pref ++ [P.length]) ++ P) ++ [V.length]) ++ V) ++ [E.length]) ++ E) ++
      [face]) = pref ++ (Cell.mk P V E face).encode := by
    rw [hEncEq]; simp [List.append_assoc]
  have hsubE : mOut - (1 + P.length + 1 + V.length + 1 + E.length + 1) =
      mOut - (Cell.mk P V E face).encode.length := by rw [hEncL]; wr_omega
  rw [hfinL, hsubE]
  sep_run
  rw [← hc_def, show { ports := c.ports, verts := c.verts, edges := c.edges, face := face } =
    Cell.mk P V E face from rfl, hEncL]
  wr_omega

/-! ## 2. `lcEmitHoleCell`: encode a vortex hole cell into an output buffer -/

@[expose] public section

/-- Write `(Cell.mk topNodes topNodes [] holeFace).encode` at `pOut + pos` inside a zero-padded
buffer and return `pos + 2 * topNodes.length + 4`. -/
wram_def lcEmitHoleCell (copyOffP : ℕ) (pTop, nTop, holeFace, pOut, pos) {
  mem[pOut + pos] := nTop
  r := copyOffP(pTop, 0, pOut, pos + 1, nTop)
  pos := pos + 1 + nTop
  mem[pOut + pos] := nTop
  r := copyOffP(pTop, 0, pOut, pos + 1, nTop)
  pos := pos + 1 + nTop
  mem[pOut + pos] := 0
  mem[pOut + pos + 1] := holeFace
  return pos + 2
}

/-- Input of `lcEmitHoleCell`. -/
structure LcEmitHoleCellInput where
  topNodes : List ℕ
  holeFace : ℕ
  pref : List ℕ
  mOut : ℕ

/-- Specification of `lcEmitHoleCell`. -/
def lcEmitHoleCellSpec (w : ℕ) : Spec LcEmitHoleCellInput where
  pre := fun x args =>
    let cEncLen := 2 * x.topNodes.length + 4
    ⨆ (pTop : ℕ) (pOut : ℕ),
      ⌜args = [pTop, x.topNodes.length, x.holeFace, pOut, x.pref.length] ∧
        cEncLen ≤ x.mOut ∧
        pTop + x.topNodes.length < 2 ^ w ∧ pOut + x.pref.length + x.mOut < 2 ^ w ∧
        x.holeFace < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pTop x.topNodes * Assn.list pOut (x.pref ++ List.replicate x.mOut 0)
  post := fun x args ret =>
    let cEnc := (Cell.mk x.topNodes x.topNodes [] x.holeFace).encode
    ⨆ (pTop : ℕ) (pOut : ℕ),
      ⌜args = [pTop, x.topNodes.length, x.holeFace, pOut, x.pref.length] ∧
        ret = x.pref.length + cEnc.length⌝ *
      Assn.list pTop x.topNodes *
      Assn.list pOut ((x.pref ++ cEnc) ++ List.replicate (x.mOut - cEnc.length) 0)

/-- Cost of `lcEmitHoleCell`: `O(|topNodes| + 1)`. -/
def lcEmitHoleCellCost (nTop : ℕ) : ℕ := 110 * nTop + 120

end

public theorem lcEmitHoleCell_meets {w : ℕ} {p : Program} {fn copyOffP : ℕ}
    (hp : p.procs[fn]? = some (lcEmitHoleCell copyOffP))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcEmitHoleCellSpec w).withCost fun x _ =>
      lcEmitHoleCellCost x.topNodes.length) := by
  sep_enter x with hroom hpT hpO hfW hw2
  rcases x with ⟨top, holeFace, pref, mOut⟩
  dsimp only [lcEmitHoleCellCost] at *
  have hEncEq := holeCell_encode_eq top holeFace
  have hEncL : (Cell.mk top top [] holeFace).encode.length = 2 * top.length + 4 := by
    rw [hEncEq]; simp; wr_omega
  sep_step
  rw [glue_set_after pref top.length (by wr_omega) rfl]
  sep_step from (top, 0, top.length, (pref ++ [top.length]) ++ List.replicate (mOut - 1) 0,
    pref.length + 1)
  rw [List.drop_zero, List.take_length, glue_copy_after_of (pref ++ [top.length]) top (by simp) rfl,
    Nat.sub_sub]
  sep_step; subst hpos
  sep_step
  rw [glue_set_after ((pref ++ [top.length]) ++ top) top.length (by wr_omega) (by simp; wr_omega),
    Nat.sub_sub]
  sep_step from (top, 0, top.length,
    (((pref ++ [top.length]) ++ top) ++ [top.length]) ++ List.replicate (mOut - (1 + top.length + 1)) 0,
    pref.length + 1 + top.length + 1)
  rw [List.drop_zero, List.take_length,
    glue_copy_after_of (((pref ++ [top.length]) ++ top) ++ [top.length]) top (by simp; wr_omega) rfl,
    Nat.sub_sub]
  sep_step; subst hpos
  sep_step
  rw [glue_set_after ((((pref ++ [top.length]) ++ top) ++ [top.length]) ++ top) 0 (by wr_omega)
    (by simp; wr_omega), Nat.sub_sub]
  sep_step
  rw [glue_set_after (((((pref ++ [top.length]) ++ top) ++ [top.length]) ++ top) ++ [0]) holeFace
    (by wr_omega) (by simp; wr_omega), Nat.sub_sub]
  have hfinL : ((((((pref ++ [top.length]) ++ top) ++ [top.length]) ++ top) ++ [0]) ++ [holeFace]) =
      pref ++ (Cell.mk top top [] holeFace).encode := by
    rw [hEncEq]; simp [List.append_assoc]
  have hsubE : mOut - (1 + top.length + 1 + top.length + 1 + 1) =
      mOut - (Cell.mk top top [] holeFace).encode.length := by rw [hEncL]; wr_omega
  rw [hfinL, hsubE]
  sep_run

/-! ## 3. `lcEmitFarCells`: emit `lhFarCells` into a buffer -/

private def farCellsPref (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) (k : ℕ) :
    List Cell :=
  ((List.range k).filter fun j =>
    decide (side.getD (fAs.getD j 0) 0 = 1 ∨ side.getD (fBs.getD j 0) 0 = 1)).map fun j =>
      let c := cs.getD j emptyCell; let fA := fAs.getD j 0; let fB := fBs.getD j 0
      Cell.mk c.ports c.verts c.edges (mp (otn.getD (if side.getD fA 0 = 1 then fA else fB) 0))

private theorem farCellsPref_zero (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    farCellsPref cs fAs fBs side otn mp 0 = [] := rfl

private theorem farCellsPref_full (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    farCellsPref cs fAs fBs side otn mp cs.length = lhFarCells cs fAs fBs side otn mp := rfl

private theorem farCellsPref_succ (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ)
    (k : ℕ) :
    farCellsPref cs fAs fBs side otn mp (k + 1) =
      farCellsPref cs fAs fBs side otn mp k ++
        if side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1 then
          let c := cs.getD k emptyCell; let fA := fAs.getD k 0; let fB := fBs.getD k 0
          [Cell.mk c.ports c.verts c.edges (mp (otn.getD (if side.getD fA 0 = 1 then fA else fB) 0))]
        else [] := by
  unfold farCellsPref
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1
  · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.map_nil]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil]

private theorem farCellsPref_flatMap_le (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ)
    {k : ℕ} (hk : k ≤ cs.length) :
    ((farCellsPref cs fAs fBs side otn mp k).flatMap Cell.encode).length ≤
      ((lhFarCells cs fAs fBs side otn mp).flatMap Cell.encode).length := by
  have hsplit : lhFarCells cs fAs fBs side otn mp =
      farCellsPref cs fAs fBs side otn mp k ++
        (((List.range cs.length).drop k).filter fun j =>
          decide (side.getD (fAs.getD j 0) 0 = 1 ∨ side.getD (fBs.getD j 0) 0 = 1)).map fun j =>
            let c := cs.getD j emptyCell; let fA := fAs.getD j 0; let fB := fBs.getD j 0
            Cell.mk c.ports c.verts c.edges
              (mp (otn.getD (if side.getD fA 0 = 1 then fA else fB) 0)) := by
    unfold lhFarCells farCellsPref
    rw [← List.map_append, ← List.filter_append,
      show List.range k = (List.range cs.length).take k by
        apply List.ext_getElem (by simp; wr_omega); intro i h1 h2; simp,
      List.take_append_drop]
  rw [hsplit, List.flatMap_append, List.length_append]
  wr_omega

private theorem farCellsPref_length_le (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ)
    (k : ℕ) : (farCellsPref cs fAs fBs side otn mp k).length ≤ k := by
  unfold farCellsPref
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem cells_items_take_succ (cs : List Cell) {k : ℕ} (hk : k < cs.length) :
    ((cs.map Cell.ports).take (k + 1)).flatten.length +
      ((cs.map Cell.verts).take (k + 1)).flatten.length +
      ((cs.map Cell.edges).take (k + 1)).flatten.length =
    ((cs.map Cell.ports).take k).flatten.length +
      ((cs.map Cell.verts).take k).flatten.length +
      ((cs.map Cell.edges).take k).flatten.length +
      (cs[k].ports.length + cs[k].verts.length + cs[k].edges.length) := by
  have hp := glueFlat_take_succ (cs.map Cell.ports) (by simpa using hk)
  have hv := glueFlat_take_succ (cs.map Cell.verts) (by simpa using hk)
  have he := glueFlat_take_succ (cs.map Cell.edges) (by simpa using hk)
  simp only [List.getElem_map] at hp hv he
  rw [hp, hv, he, List.length_append, List.length_append, List.length_append]
  wr_omega

@[expose] public section

/-- Append `(lhFarCells cs fAs fBs side otn (mpTab.getD · 0)).flatMap Cell.encode` to the buffer
at `pOut`, reading and updating the `[cnt, pos]` cursor at `pCur`, and return the new count. -/
wram_def lcEmitFarCells (emitCellP : ℕ)
    (nc, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pSide, pOtn, pMp, pOut, pCur) {
  cnt := mem[pCur + 0]
  pos := mem[pCur + 1]
  for k in 0 .. nc {
    fA := mem[pFA + k]
    sA := mem[pSide + fA]
    fB := mem[pFB + k]
    sB := mem[pSide + fB]
    kA := sA == 1
    kB := sB == 1
    keep := kA + kB
    if 0 < keep {
      f := kA * fA + (1 - kA) * fB
      o := mem[pOtn + f]
      face := mem[pMp + o]
      pos := emitCellP(pPF, pPO, pVF, pVO, pEF, pEO, k, face, pOut, pos)
      cnt := cnt + 1
    }
  }
  mem[pCur + 0] := cnt
  mem[pCur + 1] := pos
  return cnt
}

/-- Input of `lcEmitFarCells`. -/
structure LcEmitFarCellsInput where
  cells : List Cell
  padP : List ℕ
  padV : List ℕ
  padE : List ℕ
  fAs : List ℕ
  fBs : List ℕ
  side : List ℕ
  otn : List ℕ
  mpTab : List ℕ
  cnt0 : ℕ
  pref : List ℕ
  mOut : ℕ

/-- Specification of `lcEmitFarCells`: appends the encoded `lhFarCells` to `pref` in `pOut` and
updates `[cnt, pos]` in `pCur`. -/
def lcEmitFarCellsSpec (w : ℕ) : Spec LcEmitFarCellsInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let emitted := lhFarCells x.cells x.fAs x.fBs x.side x.otn (fun z => x.mpTab.getD z 0)
    ⨆ (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pOtn : ℕ) (pMp : ℕ) (pOut : ℕ) (pCur : ℕ),
      ⌜args = [nc, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pSide, pOtn, pMp, pOut, pCur] ∧
        x.fAs.length = nc ∧ x.fBs.length = nc ∧
        (∀ u ∈ x.fAs, u < x.side.length ∧ u < x.otn.length) ∧
        (∀ u ∈ x.fBs, u < x.side.length ∧ u < x.otn.length) ∧
        (∀ u ∈ x.otn, u < x.mpTab.length) ∧
        (emitted.flatMap Cell.encode).length ≤ x.mOut ∧
        x.cnt0 + nc < 2 ^ w ∧
        pPF + (ps.flatten ++ x.padP).length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + (vs.flatten ++ x.padV).length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + (es.flatten ++ x.padE).length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pSide + x.side.length < 2 ^ w ∧ pOtn + x.otn.length < 2 ^ w ∧
        pMp + x.mpTab.length < 2 ^ w ∧
        pOut + x.pref.length + x.mOut < 2 ^ w ∧ pCur + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pFA x.fAs * Assn.list pFB x.fBs *
      Assn.list pSide x.side * Assn.list pOtn x.otn * Assn.list pMp x.mpTab *
      Assn.list pOut (x.pref ++ List.replicate x.mOut 0) *
      Assn.list pCur [x.cnt0, x.pref.length]
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let emitted := lhFarCells x.cells x.fAs x.fBs x.side x.otn (fun z => x.mpTab.getD z 0)
    let emEnc := emitted.flatMap Cell.encode
    ⨆ (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pOtn : ℕ) (pMp : ℕ) (pOut : ℕ) (pCur : ℕ),
      ⌜args = [nc, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pSide, pOtn, pMp, pOut, pCur] ∧
        ret = x.cnt0 + emitted.length⌝ *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pFA x.fAs * Assn.list pFB x.fBs *
      Assn.list pSide x.side * Assn.list pOtn x.otn * Assn.list pMp x.mpTab *
      Assn.list pOut ((x.pref ++ emEnc) ++ List.replicate (x.mOut - emEnc.length) 0) *
      Assn.list pCur [x.cnt0 + emitted.length, x.pref.length + emEnc.length]

/-- Cost of `lcEmitFarCells`: `O(|cells| + Σ(|ports| + |verts| + |edges|))`. -/
def lcEmitFarCellsCost (cells : List Cell) : ℕ :=
  350 * cells.length + 60 * ((cells.map Cell.ports).flatten.length +
    (cells.map Cell.verts).flatten.length + (cells.map Cell.edges).flatten.length) + 80

end

set_option maxHeartbeats 1600000 in
public theorem lcEmitFarCells_meets {w : ℕ} {p : Program} {fn emitCellP : ℕ}
    (hp : p.procs[fn]? = some (lcEmitFarCells emitCellP))
    (hec : Meets w p emitCellP ((lcEmitCellSpec w).withCost fun x _ =>
      lcEmitCellCost (x.cells.getD x.k emptyCell))) :
    Meets w p fn ((lcEmitFarCellsSpec w).withCost fun x _ => lcEmitFarCellsCost x.cells) := by
  sep_enter x with hfAL hfBL hfAB hfBB hotB hemB hcntW hpPF hpPO hpVF hpVO hpEF hpEO hpFA hpFB
    hpS hpOt hpMp hpOut hpCur hw2
  rcases x with ⟨cells, padP, padV, padE, fAs, fBs, side, otn, mpTab, cnt0, pref, mOut⟩
  dsimp only [lcEmitFarCellsCost] at *
  wr_set nc := cells.length
  wr_set ps := cells.map Cell.ports
  wr_set vs := cells.map Cell.verts
  wr_set es := cells.map Cell.edges
  wr_set mp : ℕ → ℕ := fun z => mpTab.getD z 0
  wr_set totItems := ps.flatten.length + vs.flatten.length + es.flatten.length
  sep_step; dsimp only [List.getElem_cons_zero] at hcnt; subst cnt
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpos; subst pos
  sep_apply (show Assn.list pOut (pref ++ List.replicate mOut 0) =
      Assn.list pOut ((pref ++ (farCellsPref cells fAs fBs side otn mp 0).flatMap Cell.encode) ++
        List.replicate (mOut - ((farCellsPref cells fAs fBs side otn mp 0).flatMap Cell.encode).length) 0)
    by simp [farCellsPref_zero])
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let F := farCellsPref cells fAs fBs side otn mp k
    let enc := F.flatMap Cell.encode
    let done := (ps.take k).flatten.length + (vs.take k).flatten.length + (es.take k).flatten.length
    ⟨[nc, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pSide, pOtn, pMp, pOut, pCur,
      cnt0 + F.length, pref.length + enc.length, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
     k ≤ nc, 320 * (nc - k) + 60 * (totItems - done) + 30,
     [Assn.list pPF (ps.flatten ++ padP), Assn.list pPO (csrListOffs ps),
      Assn.list pVF (vs.flatten ++ padV), Assn.list pVO (csrListOffs vs),
      Assn.list pEF (es.flatten ++ padE), Assn.list pEO (csrListOffs es),
      Assn.list pFA fAs, Assn.list pFB fBs,
      Assn.list pSide side, Assn.list pOtn otn, Assn.list pMp mpTab,
      Assn.list pOut ((pref ++ enc) ++ List.replicate (mOut - enc.length) 0),
      Assn.list pCur [cnt0, pref.length]]⟩)
    with ⟨fA0, sA0, fB0, sB0, kA0, kB0, keep0, f0, o0, face0⟩
  · have hk : k < cells.length := by wr_omega
    have hdoneSucc : (ps.take (k + 1)).flatten.length + (vs.take (k + 1)).flatten.length +
        (es.take (k + 1)).flatten.length =
        (ps.take k).flatten.length + (vs.take k).flatten.length + (es.take k).flatten.length +
        (cells[k].ports.length + cells[k].verts.length + cells[k].edges.length) :=
      cells_items_take_succ cells hk
    have hdoneLe : (ps.take (k + 1)).flatten.length + (vs.take (k + 1)).flatten.length +
        (es.take (k + 1)).flatten.length ≤ totItems := by
      have h1 := glueFlat_take_length_le ps (k + 1)
      have h2 := glueFlat_take_length_le vs (k + 1)
      have h3 := glueFlat_take_length_le es (k + 1)
      wr_omega
    have hFlenLe := farCellsPref_length_le cells fAs fBs side otn mp k
    have hFencLe := farCellsPref_flatMap_le cells fAs fBs side otn mp (le_of_lt hk)
    have hFsuccEncLe := farCellsPref_flatMap_le cells fAs fBs side otn mp (by wr_omega : k + 1 ≤ cells.length)
    have hfAg : fAs[k]'(by wr_omega) = fAs.getD k 0 := (List.getD_eq_getElem fAs 0 (by wr_omega)).symm
    have hfBg : fBs[k]'(by wr_omega) = fBs.getD k 0 := (List.getD_eq_getElem fBs 0 (by wr_omega)).symm
    have hfAbnd := hfAB (fAs[k]'(by wr_omega)) (List.getElem_mem (by wr_omega))
    have hfBbnd := hfBB (fBs[k]'(by wr_omega)) (List.getElem_mem (by wr_omega))
    rw [hfAg] at hfAbnd; rw [hfBg] at hfBbnd
    have hsAg : side[fAs.getD k 0]'(by wr_omega) = side.getD (fAs.getD k 0) 0 :=
      (List.getD_eq_getElem side 0 (by wr_omega)).symm
    have hsBg : side[fBs.getD k 0]'(by wr_omega) = side.getD (fBs.getD k 0) 0 :=
      (List.getD_eq_getElem side 0 (by wr_omega)).symm
    sep_step; rw [hfAg]
    sep_step; rw [hsAg] at hsA; subst hsA
    sep_step; rw [hfBg]
    sep_step; rw [hsBg] at hsB; subst hsB
    sep_step; subst hkA
    sep_step; subst hkB
    have hkAB : (if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) +
        (if side.getD (fBs.getD k 0) 0 = 1 then 1 else 0) < 2 ^ w := by
      split_ifs <;> wr_omega
    sep_step; subst hkeep
    sep_step
    · have hOr : side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1 := by
        split_ifs at hcond <;> wr_omega
      have hsel : (if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) * fAs.getD k 0 +
          (1 - if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) * fBs.getD k 0 =
          if side.getD (fAs.getD k 0) 0 = 1 then fAs.getD k 0 else fBs.getD k 0 := by
        split_ifs <;> simp
      wr_set fSel := if side.getD (fAs.getD k 0) 0 = 1 then fAs.getD k 0 else fBs.getD k 0 with hfSel
      have hfSelLt : fSel < otn.length := by
        rw [hfSel]; split_ifs <;> wr_omega
      have hfSelW : fSel < 2 ^ w := by wr_omega
      have hotBnd := hotB (otn[fSel]'hfSelLt) (List.getElem_mem hfSelLt)
      have hotg : otn[fSel]'hfSelLt = otn.getD fSel 0 := (List.getD_eq_getElem otn 0 hfSelLt).symm
      rw [hotg] at hotBnd
      have hmpg : mpTab[otn.getD fSel 0]'hotBnd = mp (otn.getD fSel 0) :=
        (List.getD_eq_getElem mpTab 0 hotBnd).symm
      have hmulW1 : (if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) * fAs.getD k 0 < 2 ^ w := by
        split_ifs <;> simp only [Nat.one_mul, Nat.zero_mul] <;> wr_omega
      have hmulW2 : (1 - if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) * fBs.getD k 0 < 2 ^ w := by
        split_ifs <;> simp only [Nat.sub_self, Nat.sub_zero, Nat.one_mul, Nat.zero_mul] <;> wr_omega
      have hsumW : (if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) * fAs.getD k 0 +
          (1 - if side.getD (fAs.getD k 0) 0 = 1 then 1 else 0) * fBs.getD k 0 < 2 ^ w := by
        rw [hsel]; exact hfSelW
      sep_step; rw [hsel] at hf; subst hf
      sep_step; rw [hotg]
      sep_step; rw [hmpg] at hface; subst hface
      have hFsucc : farCellsPref cells fAs fBs side otn mp (k + 1) =
          farCellsPref cells fAs fBs side otn mp k ++
            [Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
              (cells.getD k emptyCell).edges (mp (otn.getD fSel 0))] := by
        rw [farCellsPref_succ, ite_eq_left hOr]
      have hEncSucc : (farCellsPref cells fAs fBs side otn mp (k + 1)).flatMap Cell.encode =
          (farCellsPref cells fAs fBs side otn mp k).flatMap Cell.encode ++
            (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
              (cells.getD k emptyCell).edges (mp (otn.getD fSel 0))).encode := by
        rw [hFsucc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hCellEncL : (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
          (cells.getD k emptyCell).edges (mp (otn.getD fSel 0))).encode.length =
          (cells.getD k emptyCell).ports.length + (cells.getD k emptyCell).verts.length +
            (cells.getD k emptyCell).edges.length + 4 := by
        rw [cell_encode_eq_parts]; simp; wr_omega
      have hroomK : (cells.getD k emptyCell).ports.length + (cells.getD k emptyCell).verts.length +
          (cells.getD k emptyCell).edges.length + 4 ≤
          mOut - ((farCellsPref cells fAs fBs side otn mp k).flatMap Cell.encode).length := by
        rw [hEncSucc, List.length_append, hCellEncL] at hFsuccEncLe
        wr_omega
      have hck : cells.getD k emptyCell = cells[k] := List.getD_eq_getElem cells emptyCell hk
      sep_step from ⟨cells, padP, padV, padE, k, mp (otn.getD fSel 0),
        pref ++ (farCellsPref cells fAs fBs side otn mp k).flatMap Cell.encode,
        mOut - ((farCellsPref cells fAs fBs side otn mp k).flatMap Cell.encode).length⟩
      have houtEq : ((pref ++ (farCellsPref cells fAs fBs side otn mp k).flatMap Cell.encode) ++
          (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
            (cells.getD k emptyCell).edges (mp (otn.getD fSel 0))).encode) ++
          List.replicate (mOut - ((farCellsPref cells fAs fBs side otn mp k).flatMap Cell.encode).length -
            (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
              (cells.getD k emptyCell).edges (mp (otn.getD fSel 0))).encode.length) 0 =
          (pref ++ (farCellsPref cells fAs fBs side otn mp (k + 1)).flatMap Cell.encode) ++
          List.replicate (mOut - ((farCellsPref cells fAs fBs side otn mp (k + 1)).flatMap Cell.encode).length) 0 := by
        rw [List.append_assoc pref, ← hEncSucc, Nat.sub_sub, ← List.length_append, ← hEncSucc]
      have hcntEq : cnt0 + (farCellsPref cells fAs fBs side otn mp k).length + 1 =
          cnt0 + (farCellsPref cells fAs fBs side otn mp (k + 1)).length := by
        rw [hFsucc, List.length_append, List.length_singleton]; wr_omega
      have hposEq : pos = pref.length +
          ((farCellsPref cells fAs fBs side otn mp (k + 1)).flatMap Cell.encode).length := by
        rw [hpos, hEncSucc, List.length_append, List.length_append]; wr_omega
      rw [houtEq]
      sep_step
      dsimp only [lcEmitCellCost, totItems]; rw [hck]; wr_omega
    · have hNotOr : ¬ (side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1) := by
        split_ifs at hcond <;> wr_omega
      have hFsucc : farCellsPref cells fAs fBs side otn mp (k + 1) =
          farCellsPref cells fAs fBs side otn mp k := by
        rw [farCellsPref_succ, ite_eq_right hNotOr, List.append_nil]
      rw [← hFsucc]
      sep_run
  · rw [farCellsPref_full]
    sep_step
    sep_step
    dsimp only [List.set]
    sep_run
    rw [show ps.take nc = ps by simp [ps, nc], show vs.take nc = vs by simp [vs, nc],
      show es.take nc = es by simp [es, nc]]
    dsimp only [totItems]; wr_omega

/-! ## 4. `lcBuildHostRend`: assemble `Rendition.encode` of the host -/

@[expose] public section

/-- Assemble `Rendition.encode ⟨H_map, outerF, ⟨topNodes, topNodes, [], holeF⟩ :: rest, 0⟩` at
`pOut` from `H_map.encode`, `outerF`, `topNodes`, `holeF`, and `rest.flatMap Cell.encode` (of
length `cellsLen`, `numRest = rest.length`), returning `H.encode.length`. -/
wram_def lcBuildHostRend (copyOffP emitHoleP : ℕ)
    (pMap, mapLen, outerF, pTop, nTop, holeF, pCells, cellsLen, numRest, pOut) {
  r := copyOffP(pMap, 0, pOut, 0, mapLen)
  mem[pOut + mapLen] := outerF
  mem[pOut + mapLen + 1] := numRest + 1
  pos := emitHoleP(pTop, nTop, holeF, pOut, mapLen + 2)
  r := copyOffP(pCells, 0, pOut, pos, cellsLen)
  mem[pOut + pos + cellsLen] := 0
  return pos + cellsLen + 1
}

/-- Input of `lcBuildHostRend`. -/
structure LcBuildHostRendInput where
  H_map : NodeMap
  outerF : ℕ
  topNodes : List ℕ
  holeF : ℕ
  rest : List Cell
  capOut : ℕ

/-- Specification of `lcBuildHostRend`: writes `Rendition.encode (lhHostRend ...).H` to `pOut`
and returns its length. -/
def lcBuildHostRendSpec (w : ℕ) : Spec LcBuildHostRendInput where
  pre := fun x args =>
    let hole : Cell := ⟨x.topNodes, x.topNodes, [], x.holeF⟩
    let H := (lhHostRend x.H_map x.outerF hole x.rest).H
    let restEnc := x.rest.flatMap Cell.encode
    ⨆ (pMap : ℕ) (pTop : ℕ) (pCells : ℕ) (pOut : ℕ),
      ⌜args = [pMap, x.H_map.encode.length, x.outerF, pTop, x.topNodes.length, x.holeF,
          pCells, restEnc.length, x.rest.length, pOut] ∧
        H.encode.length ≤ x.capOut ∧
        pMap + x.H_map.encode.length < 2 ^ w ∧ pTop + x.topNodes.length < 2 ^ w ∧
        pCells + restEnc.length < 2 ^ w ∧ pOut + x.capOut < 2 ^ w ∧
        x.outerF < 2 ^ w ∧ x.holeF < 2 ^ w ∧ x.rest.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pMap x.H_map.encode * Assn.list pTop x.topNodes *
      Assn.list pCells restEnc * Assn.free pOut x.capOut
  post := fun x args ret =>
    let hole : Cell := ⟨x.topNodes, x.topNodes, [], x.holeF⟩
    let H := (lhHostRend x.H_map x.outerF hole x.rest).H
    let restEnc := x.rest.flatMap Cell.encode
    ⨆ (pMap : ℕ) (pTop : ℕ) (pCells : ℕ) (pOut : ℕ),
      ⌜args = [pMap, x.H_map.encode.length, x.outerF, pTop, x.topNodes.length, x.holeF,
          pCells, restEnc.length, x.rest.length, pOut] ∧ ret = H.encode.length⌝ *
      Assn.list pMap x.H_map.encode * Assn.list pTop x.topNodes *
      Assn.list pCells restEnc *
      Assn.list pOut (H.encode ++ List.replicate (x.capOut - H.encode.length) 0)

/-- Cost of `lcBuildHostRend`: `O(|H.encode|)`. -/
def lcBuildHostRendCost (x : LcBuildHostRendInput) : ℕ :=
  60 * x.H_map.encode.length + 120 * x.topNodes.length +
    60 * (x.rest.flatMap Cell.encode).length + 300

end

set_option maxHeartbeats 800000 in
public theorem lcBuildHostRend_meets {w : ℕ} {p : Program} {fn copyOffP emitHoleP : ℕ}
    (hp : p.procs[fn]? = some (lcBuildHostRend copyOffP emitHoleP))
    (hcp : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (heh : Meets w p emitHoleP ((lcEmitHoleCellSpec w).withCost fun x _ =>
      lcEmitHoleCellCost x.topNodes.length)) :
    Meets w p fn ((lcBuildHostRendSpec w).withCost fun x _ => lcBuildHostRendCost x) := by
  sep_enter x with hcap hpM hpT hpC hpO houtW hholW hnrW hw2
  rcases x with ⟨H_map, outerF, topNodes, holeF, rest, capOut⟩
  dsimp only [lcBuildHostRendCost] at *
  wr_set hole : Cell := ⟨topNodes, topNodes, [], holeF⟩
  wr_set restEnc := rest.flatMap Cell.encode
  have hHEnc := hostRend_encode_eq H_map outerF hole rest
  have hHoleL : hole.encode.length = 2 * topNodes.length + 4 := by
    rw [holeCell_encode_eq]; simp; wr_omega
  have hHoleL' : ({ ports := topNodes, verts := topNodes, edges := [], face := holeF } : Cell).encode.length =
      2 * topNodes.length + 4 := hHoleL
  have hHL : (lhHostRend H_map outerF hole rest).H.encode.length =
      H_map.encode.length + 2 + hole.encode.length + restEnc.length + 1 := by
    rw [hHEnc]; simp [restEnc]; wr_omega
  sep_apply (show Assn.free pOut capOut = Assn.list pOut (List.replicate capOut 0) from rfl)
  sep_step from (H_map.encode, 0, H_map.encode.length, List.replicate capOut 0, 0)
  rw [show (List.replicate capOut 0).take 0 ++ (H_map.encode.drop 0).take H_map.encode.length ++
      (List.replicate capOut 0).drop (0 + H_map.encode.length) =
      H_map.encode ++ List.replicate (capOut - H_map.encode.length) 0 by
    simp [List.drop_replicate]]
  sep_step
  rw [glue_set_after H_map.encode outerF (by wr_omega) rfl]
  sep_step
  rw [glue_set_after (H_map.encode ++ [outerF]) (rest.length + 1) (by wr_omega) (by simp), Nat.sub_sub]
  sep_step from ⟨topNodes, holeF, (H_map.encode ++ [outerF]) ++ [rest.length + 1],
    capOut - (H_map.encode.length + 2)⟩
  subst hpos
  have hcopyRm : ((H_map.encode ++ [outerF]) ++ [rest.length + 1]).length + hole.encode.length +
      restEnc.length ≤
      ((((H_map.encode ++ [outerF]) ++ [rest.length + 1]) ++ hole.encode) ++
        List.replicate (capOut - (H_map.encode.length + 2) - hole.encode.length) 0).length := by
    simp; wr_omega
  sep_step from (restEnc, 0, restEnc.length,
    (((H_map.encode ++ [outerF]) ++ [rest.length + 1]) ++ hole.encode) ++
      List.replicate (capOut - (H_map.encode.length + 2) - hole.encode.length) 0,
    ((H_map.encode ++ [outerF]) ++ [rest.length + 1]).length + hole.encode.length)
  rw [List.drop_zero, List.take_length,
    glue_copy_after_of (((H_map.encode ++ [outerF]) ++ [rest.length + 1]) ++ hole.encode) restEnc
      (by simp; wr_omega) rfl, Nat.sub_sub]
  have hlastLt : ((H_map.encode ++ [outerF]) ++ [rest.length + 1]).length +
      hole.encode.length + restEnc.length <
      (((((H_map.encode ++ [outerF]) ++ [rest.length + 1]) ++ hole.encode) ++ restEnc) ++
        List.replicate (capOut - (H_map.encode.length + 2) - (hole.encode.length + restEnc.length)) 0).length := by
    simp; wr_omega
  sep_step
  rw [glue_set_after ((((H_map.encode ++ [outerF]) ++ [rest.length + 1]) ++ hole.encode) ++ restEnc)
    0 (by wr_omega) (by simp; wr_omega), Nat.sub_sub]
  have hfinEq : (((((H_map.encode ++ [outerF]) ++ [rest.length + 1]) ++ hole.encode) ++ restEnc) ++
      [0]) = (lhHostRend H_map outerF hole rest).H.encode := by
    rw [hHEnc]; simp [restEnc, List.append_assoc]
  have hsubEq : capOut - (H_map.encode.length + 2) - (hole.encode.length + restEnc.length + 1) =
      capOut - (lhHostRend H_map outerF hole rest).H.encode.length := by
    rw [hHL]; wr_omega
  rw [hfinEq, hsubEq]
  have hretEq : (H_map.encode ++ [outerF] ++ [rest.length + 1]).length +
      hole.encode.length + restEnc.length + 1 =
      (lhHostRend H_map outerF hole rest).H.encode.length := by
    rw [hHL]; simp
  dsimp only [lcEmitHoleCellCost]
  sep_run

end MinorDecomp
