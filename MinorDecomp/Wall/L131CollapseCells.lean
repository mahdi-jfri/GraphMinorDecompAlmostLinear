module

public import MinorDecomp.Wall.L131CollapseProcs
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Cell-Filtering Emitter for the Working-Disk Collapse

Implements and verifies `filterEmitExtCells`: scans `R.cells.flatMap Cell.encode` inside
`SurfaceRendition.encode R` in a single linear pass, emits every cell whose face lies on the
`side = 1` side with its face reindexed through `oldToNewTable R.map.toMap side`, writes the total
cell count `1 + extCells.length` to `pCnt`, and returns the total emitted body length in time
`O(R.encode.length + 1)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Pure Prefix Lemmas for Cell Filtering -/

@[expose] public section

/-- Filtered exterior cells among the first `k` cells of `R`. -/
def l131CollExtPref (R : SurfaceRendition) (side : List ℕ) (k : ℕ) : List Cell :=
  ((R.cells.take k).filter fun c => side.getD c.face 0 == 1).map (l131CollExtCell R.map.toMap side)

/-- Encoded bytes of `l131CollExtPref R side k`. -/
def l131CollExtBytes (R : SurfaceRendition) (side : List ℕ) (k : ℕ) : List ℕ :=
  (l131CollExtPref R side k).flatMap Cell.encode

/-- Remaining encoded bytes of `R.cells.drop k`. -/
def surfCellsRemBytes (R : SurfaceRendition) (k : ℕ) : ℕ :=
  ((R.cells.drop k).flatMap Cell.encode).length

end

private lemma l131CollExtPref_full (R : SurfaceRendition) (side : List ℕ) :
    l131CollExtPref R side R.cells.length = l131CollExtCells R side := by
  simp [l131CollExtPref, l131CollExtCells]

private lemma l131CollExtPref_succ (R : SurfaceRendition) (side : List ℕ) {i : ℕ}
    (hi : i < R.cells.length) :
    let c := R.cells[i]'hi
    l131CollExtPref R side (i + 1) =
      if side.getD c.face 0 == 1 then
        l131CollExtPref R side i ++ [l131CollExtCell R.map.toMap side c]
      else l131CollExtPref R side i := by
  intro c
  unfold l131CollExtPref
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons, List.filter_nil]
  cases h : (side.getD c.face 0 == 1) <;> simp [c]

private lemma surfCellsRemBytes_step (R : SurfaceRendition) {i : ℕ} (hi : i < R.cells.length) :
    surfCellsRemBytes R i = (R.cells[i]'hi).encode.length + surfCellsRemBytes R (i + 1) := by
  unfold surfCellsRemBytes
  rw [← List.cons_getElem_drop_succ (h := hi), List.flatMap_cons, List.length_append]

private lemma l131CollExtBytes_add_rem_le (R : SurfaceRendition) (side : List ℕ) (k : ℕ) :
    (l131CollExtBytes R side k).length + surfCellsRemBytes R k ≤
      (R.cells.flatMap Cell.encode).length := by
  have h1 : (l131CollExtBytes R side k).length ≤ ((R.cells.take k).flatMap Cell.encode).length :=
    flatMap_cell_encode_filter_le (R.cells.take k) (fun c => side.getD c.face 0 == 1)
      (fun c => (oldToNewTable R.map.toMap side).getD c.face 0)
  have h2 : ((R.cells.take k).flatMap Cell.encode).length +
      ((R.cells.drop k).flatMap Cell.encode).length = (R.cells.flatMap Cell.encode).length := by
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
  unfold surfCellsRemBytes
  wr_omega

private lemma l131CollExtCell_encode (M : Map) (side : List ℕ) (c : Cell) :
    (l131CollExtCell M side c).encode =
      (encList c.ports ++ encList c.verts ++ encList c.edges) ++
        [(oldToNewTable M side).getD c.face 0] := by
  simp [l131CollExtCell, Cell.encode, List.append_assoc]

/-! ## `filterEmitExtCells`: Scan `R.encode`, Emit `side = 1` Cells, Write Cell Count -/

@[expose] public section

/-- Scan all `numCells` cells in `SurfaceRendition.encode R` at `pR`, copy each cell whose face has
`side[face] = 1` into `pBody + pos` with its face replaced by `otn[face]`, write `1 + extCells.length`
to `pCnt`, and return the final `pos`. -/
wram_def filterEmitExtCells (copyRawP : ℕ)
    (pR, F, numCells, pSide, pOTN, pCnt, pBody, pos) {
  rPos := 1 + F
  rPos := rPos + F
  rPos := rPos + F
  rPos := rPos + F
  rPos := rPos + 1
  cnt := 1
  for i in 0 .. numCells {
    pLen := mem[pR + rPos]
    vOff := rPos + 1
    vOff := vOff + pLen
    vLen := mem[pR + vOff]
    eOff := vOff + 1
    eOff := eOff + vLen
    eLen := mem[pR + eOff]
    fOff := eOff + 1
    fOff := fOff + eLen
    oldFace := mem[pR + fOff]
    s := mem[pSide + oldFace]
    if s == 1 {
      bodyLen := fOff - rPos
      pos := copyRawP(pR, rPos, bodyLen, pBody, pos)
      newFace := mem[pOTN + oldFace]
      mem[pBody + pos] := newFace
      pos := pos + 1
      cnt := cnt + 1
    }
    rPos := fOff + 1
  }
  mem[pCnt + 0] := cnt
  return pos
}

structure FilterEmitCellsInput where
  R : SurfaceRendition
  side : List ℕ
  pref : List ℕ
  rem : ℕ

def filterEmitExtCellsSpec (w : ℕ) : Spec FilterEmitCellsInput where
  pre := fun s args =>
    let F := s.R.map.F
    ⨆ (pR : ℕ) (pSide : ℕ) (pOTN : ℕ) (pCnt : ℕ) (pBody : ℕ),
      ⌜args = [pR, F, s.R.cells.length, pSide, pOTN, pCnt, pBody, s.pref.length] ∧
        s.side.length = F ∧
        (∀ c ∈ s.R.cells, c.face < F) ∧
        (s.R.cells.flatMap Cell.encode).length ≤ s.rem ∧
        pR + s.R.encode.length < 2 ^ w ∧
        pSide + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧ pCnt < 2 ^ w ∧
        pBody + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pR s.R.encode *
      Assn.list pSide s.side *
      Assn.list pOTN (oldToNewTable s.R.map.toMap s.side) *
      (pCnt ↦ 0) *
      Assn.list pBody s.pref *
      Assn.free (pBody + s.pref.length) s.rem
  post := fun s args ret =>
    let F := s.R.map.F
    let extCells := l131CollExtCells s.R s.side
    let extBytes := extCells.flatMap Cell.encode
    ⨆ (pR : ℕ) (pSide : ℕ) (pOTN : ℕ) (pCnt : ℕ) (pBody : ℕ),
      ⌜args = [pR, F, s.R.cells.length, pSide, pOTN, pCnt, pBody, s.pref.length] ∧
        ret = s.pref.length + extBytes.length⌝ *
      Assn.list pR s.R.encode *
      Assn.list pSide s.side *
      Assn.list pOTN (oldToNewTable s.R.map.toMap s.side) *
      (pCnt ↦ (1 + extCells.length)) *
      Assn.list pBody (s.pref ++ extBytes) *
      Assn.free (pBody + (s.pref.length + extBytes.length)) (s.rem - extBytes.length)

def filterEmitExtCellsCost (R : SurfaceRendition) : ℕ :=
  220 * R.cells.length + 55 * (R.cells.flatMap Cell.encode).length + 90

end

public theorem filterEmitExtCells_meets {w : ℕ} {p : Program} {f copyRawP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (filterEmitExtCells copyRawP))
    (hCopy : Meets w p copyRawP ((copyRawToFreeSpec w).withCost fun x _ => copyRawToFreeCost x.2.2.1)) :
    Meets w p f ((filterEmitExtCellsSpec w).withCost fun s _ => filterEmitExtCellsCost s.R) := by
  sep_enter s with hsideL hfaces hrem hpR hpSide hpOTN hpCnt hpBody
  rcases s with ⟨R, side, pref, rem⟩
  dsimp only [filterEmitExtCellsCost] at *
  let F := R.map.F
  let otn := oldToNewTable R.map.toMap side
  have hotnL : otn.length = F := oldToNewPrefix_length R.map.toMap side F
  have hRlen : R.encode.length = 1 + 4 * F + 1 + (R.cells.flatMap Cell.encode).length :=
    surfaceRendition_encode_length R
  have hR_off0 : 1 + F + F + F + F + 1 = surfCellEncOffset R 0 := by
    simp [surfCellEncOffset]; wr_omega
  sep_step; try subst rPos
  sep_step; try subst rPos
  sep_step; try subst rPos
  sep_step; try subst rPos
  sep_step; try subst rPos
  rw [hR_off0]
  sep_step -- cnt := 1
  have hinit_b : Assn.list pBody pref = Assn.list pBody (pref ++ l131CollExtBytes R side 0) := by
    simp [l131CollExtBytes, l131CollExtPref]
  have hinit_f : Assn.free (pBody + pref.length) rem =
      Assn.free (pBody + (pref.length + (l131CollExtBytes R side 0).length))
        (rem - (l131CollExtBytes R side 0).length) := by
    simp [l131CollExtBytes, l131CollExtPref]
  have hinit_p : pref.length = pref.length + (l131CollExtBytes R side 0).length := by
    simp [l131CollExtBytes, l131CollExtPref]
  have hinit_c : (1 : ℕ) = 1 + (l131CollExtPref R side 0).length := by
    simp [l131CollExtPref]
  have hrem0 : surfCellsRemBytes R 0 = (R.cells.flatMap Cell.encode).length := by
    simp [surfCellsRemBytes]
  sep_apply hinit_b; sep_apply hinit_f
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pR, F, R.cells.length, pSide, pOTN, pCnt, pBody,
      pref.length + (l131CollExtBytes R side i).length,
      surfCellEncOffset R i,
      1 + (l131CollExtPref R side i).length,
      i, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2],
     i ≤ R.cells.length,
     200 * (R.cells.length - i) + 55 * surfCellsRemBytes R i + 25,
     [Assn.list pR R.encode, Assn.list pSide side, Assn.list pOTN otn, (pCnt ↦ 0),
      Assn.list pBody (pref ++ l131CollExtBytes R side i),
      Assn.free (pBody + (pref.length + (l131CollExtBytes R side i).length))
        (rem - (l131CollExtBytes R side i).length)]⟩) with st
  · have hi : i < R.cells.length := by wr_omega
    let c := R.cells[i]'hi
    have hface_lt : c.face < F := hfaces c (List.getElem_mem hi)
    obtain ⟨hpos3_eq, hpos3_le, hpLen_g, hvLen_g, heLen_g, hface_g, hbody_sl⟩ :=
      surfRend_encode_cell_slice R i hi
    have hpos3_eq' : surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length + 1 =
        surfCellEncOffset R (i + 1) := hpos3_eq
    have hpos3_le' : surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length + 1 ≤
        R.encode.length := hpos3_le
    have hrem_step : surfCellsRemBytes R i = c.encode.length + surfCellsRemBytes R (i + 1) :=
      surfCellsRemBytes_step R hi
    have hbound := l131CollExtBytes_add_rem_le R side i
    have hc_len : c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 :=
      cell_encode_length c
    have hpos0_lt : surfCellEncOffset R i < R.encode.length := by wr_omega
    have hpos1_lt : surfCellEncOffset R i + 1 + c.ports.length < R.encode.length := by wr_omega
    have hpos2_lt : surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length < R.encode.length := by wr_omega
    have hpos3_lt : surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length <
        R.encode.length := by wr_omega
    have hpLen_e : R.encode[surfCellEncOffset R i]'hpos0_lt = c.ports.length := by
      rw [← List.getD_eq_getElem _ _ hpos0_lt]; exact hpLen_g
    have hvLen_e : R.encode[surfCellEncOffset R i + 1 + c.ports.length]'hpos1_lt = c.verts.length := by
      rw [← List.getD_eq_getElem _ _ hpos1_lt]; exact hvLen_g
    have heLen_e : R.encode[surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length]'hpos2_lt =
        c.edges.length := by
      rw [← List.getD_eq_getElem _ _ hpos2_lt]; exact heLen_g
    have hface_e : R.encode[surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length]'hpos3_lt =
        c.face := by
      rw [← List.getD_eq_getElem _ _ hpos3_lt]; exact hface_g
    have hside_e : side[c.face]'(by wr_omega) = side.getD c.face 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hotn_e : otn[c.face]'(by wr_omega) = otn.getD c.face 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; (try subst pLen); rw [hpLen_e]
    sep_step; try subst vOff
    sep_step; try subst vOff
    sep_step; (try subst vLen); rw [hvLen_e]
    sep_step; try subst eOff
    sep_step; try subst eOff
    sep_step; (try subst eLen); rw [heLen_e]
    sep_step; try subst fOff
    sep_step; try subst fOff
    sep_step; (try subst oldFace); rw [hface_e]
    sep_step; (try subst s); rw [hside_e]
    sep_step -- reassociate `;;` before `if s == 1`
    sep_step -- `if s == 1`
    · -- Case `side.getD c.face 0 = 1`: emit cell `c` with face `otn[c.face]`
      have hs1 : (side.getD c.face 0 == 1) = true := beq_iff_eq.mpr hcond
      have hpref_succ : l131CollExtPref R side (i + 1) =
          l131CollExtPref R side i ++ [l131CollExtCell R.map.toMap side c] := by
        rw [l131CollExtPref_succ R side hi, hs1]; rfl
      have hbytes_succ : l131CollExtBytes R side (i + 1) =
          l131CollExtBytes R side i ++ (l131CollExtCell R.map.toMap side c).encode := by
        simp [l131CollExtBytes, hpref_succ]
      have hbytes_len_succ : (l131CollExtBytes R side (i + 1)).length =
          (l131CollExtBytes R side i).length + c.encode.length := by
        rw [hbytes_succ, List.length_append, cell_encode_length, l131CollExtCell, hc_len]
      have hcnt_succ : (l131CollExtPref R side (i + 1)).length = (l131CollExtPref R side i).length + 1 := by
        rw [hpref_succ]; simp
      have hcur_l : (pref ++ l131CollExtBytes R side i).length = pref.length + (l131CollExtBytes R side i).length :=
        List.length_append
      have hbody_len : surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length -
          surfCellEncOffset R i = c.ports.length + c.verts.length + c.edges.length + 3 := by wr_omega
      have hcur_rem : c.ports.length + c.verts.length + c.edges.length + 4 ≤ rem - (l131CollExtBytes R side i).length := by
        wr_omega
      sep_step; try subst bodyLen
      rw [hbody_len]
      rw [← hcur_l]
      sep_step -- reassociate `;;` before `copyRawP` call
      sep_step from (R.encode, surfCellEncOffset R i, c.ports.length + c.verts.length + c.edges.length + 3,
        pref ++ l131CollExtBytes R side i, rem - (l131CollExtBytes R side i).length)
      try subst pos
      have hsl_len : ((R.encode.drop (surfCellEncOffset R i)).take
          (c.ports.length + c.verts.length + c.edges.length + 3)).length =
          c.ports.length + c.verts.length + c.edges.length + 3 := by
        simp; wr_omega
      have hafter_l : (pref ++ l131CollExtBytes R side i ++
          (R.encode.drop (surfCellEncOffset R i)).take
            (c.ports.length + c.verts.length + c.edges.length + 3)).length =
          (pref ++ l131CollExtBytes R side i).length + (c.ports.length + c.verts.length + c.edges.length + 3) := by
        rw [List.length_append, hsl_len]
      have hsp1 : Assn.free (pBody + ((pref ++ l131CollExtBytes R side i).length +
            (c.ports.length + c.verts.length + c.edges.length + 3)))
          (rem - (l131CollExtBytes R side i).length - (c.ports.length + c.verts.length + c.edges.length + 3)) =
          (pBody + ((pref ++ l131CollExtBytes R side i).length +
            (c.ports.length + c.verts.length + c.edges.length + 3)) ↦ 0) *
          Assn.free (pBody + (pref.length + (l131CollExtBytes R side (i + 1)).length))
            (rem - (l131CollExtBytes R side (i + 1)).length) := by
        have hsub : rem - (l131CollExtBytes R side i).length -
            (c.ports.length + c.verts.length + c.edges.length + 3) =
            1 + (rem - (l131CollExtBytes R side (i + 1)).length) := by wr_omega
        rw [hsub, Assn.free_add', Assn.free_succ, Assn.free_zero, mul_one]
        congr 2; wr_omega
      sep_apply hsp1
      sep_step -- reassociate `;;` before `newFace := mem[pOTN + oldFace]`
      sep_step; (try subst newFace); rw [hotn_e]
      sep_step -- reassociate `;;` before `mem[pBody + pos] := newFace`
      sep_step -- mem[pBody + pos] := otn.getD c.face 0
      have hjoin : Assn.list pBody (pref ++ l131CollExtBytes R side i ++
            (R.encode.drop (surfCellEncOffset R i)).take
              (c.ports.length + c.verts.length + c.edges.length + 3)) *
          (pBody + ((pref ++ l131CollExtBytes R side i).length +
            (c.ports.length + c.verts.length + c.edges.length + 3)) ↦ otn.getD c.face 0) =
          Assn.list pBody (pref ++ l131CollExtBytes R side (i + 1)) := by
        rw [← hafter_l, show Assn.list pBody _ * (pBody + _ ↦ _) =
            Assn.list pBody ((pref ++ l131CollExtBytes R side i ++
              (R.encode.drop (surfCellEncOffset R i)).take
                (c.ports.length + c.verts.length + c.edges.length + 3)) ++ [otn.getD c.face 0]) by
              rw [Assn.list_append pBody _ [otn.getD c.face 0], Assn.list_cons, Assn.list_nil, mul_one]]
        congr 1
        rw [hbytes_succ, l131CollExtCell_encode R.map.toMap side c, ← hbody_len]
        have hbs : (R.encode.drop (surfCellEncOffset R i)).take
            (surfCellEncOffset R i + 1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length -
              surfCellEncOffset R i) = encList c.ports ++ encList c.verts ++ encList c.edges := hbody_sl
        rw [hbs]; simp only [List.append_assoc, otn]
      sep_apply hjoin
      have hcnt_le : (l131CollExtPref R side i).length ≤ i := by
        calc (l131CollExtPref R side i).length
            = ((R.cells.take i).filter _).length := List.length_map _
          _ ≤ (R.cells.take i).length := List.length_filter_le _ _
          _ ≤ i := List.length_take_le _ _
      have hcells_le_enc : R.cells.length ≤ (R.cells.flatMap Cell.encode).length := by
        have h : ∀ l : List Cell, l.length ≤ (l.flatMap Cell.encode).length := fun l => by
          induction l with
          | nil => simp
          | cons a t ih => simp [cell_encode_length]; wr_omega
        exact h R.cells
      sep_step -- reassociate `;;` before `pos := pos + 1`
      sep_step -- pos := pos + 1
      sep_step -- cnt := cnt + 1
      dsimp only [copyRawToFreeCost]
      have hpos_eq : (pref ++ l131CollExtBytes R side i).length +
          (c.ports.length + c.verts.length + c.edges.length + 3) + 1 =
          pref.length + (l131CollExtBytes R side (i + 1)).length := by wr_omega
      have hcnt_eq : 1 + (l131CollExtPref R side i).length + 1 = 1 + (l131CollExtPref R side (i + 1)).length := by wr_omega
      sep_step -- rPos := fOff + 1
    · -- Case `side.getD c.face 0 ≠ 1`: skip cell `c`
      have hs0 : (side.getD c.face 0 == 1) = false := beq_false_of_ne hcond
      have hpref_succ : l131CollExtPref R side (i + 1) = l131CollExtPref R side i := by
        rw [l131CollExtPref_succ R side hi, hs0]; rfl
      have hbytes_succ : l131CollExtBytes R side (i + 1) = l131CollExtBytes R side i := by
        simp [l131CollExtBytes, hpref_succ]
      sep_step -- skip
      rw [hbytes_succ, hpref_succ]
      sep_step -- rPos := fOff + 1
  · have hfin_p : l131CollExtPref R side R.cells.length = l131CollExtCells R side := l131CollExtPref_full R side
    have hfin_b : l131CollExtBytes R side R.cells.length = (l131CollExtCells R side).flatMap Cell.encode := by
      simp [l131CollExtBytes, hfin_p]
    rw [hfin_p, hfin_b]
    sep_step -- mem[pCnt + 0] := cnt
    sep_step

end MinorDecomp.Wall
