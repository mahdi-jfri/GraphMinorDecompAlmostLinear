module

public import MinorDecomp.Wall.L131CylEmitProcs
public import MinorDecomp.Wall.Lemma131TraceAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Bulk Emitter Procedures for Piece c-4 of Lemma 13.1

This file implements and verifies the remaining worker procedures of the Lemma 13.1 cylinder
emitter (piece c-4, `lem:wall-state`, Section 13 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)):

1. `l131EmitPairItemsField`: scans `l131PairEnc xs` (`encodeCycles` or `Transaction.encode`) and
   emits the `σ` vertex parts (`which = 0`) or `σ` edge parts (`which = 1`) into `encParts ps` in
   `35 * (l131PairEnc xs).length + 65 * σ + 70` steps.
2. `l131EmitMasks`: copies `σ` contiguous edge masks of length `m` into `encParts ps` in
   `(35 * m + 90) * σ + 65` steps.
3. `l131EmitCellChordsRow`, `l131EmitCellChords`, `l131EmitChords`: emits the `nC` chord-word parts
   `List.ofFn (fun i : Fin nC => l131PinChordWords R i)` using `lookupChord`
   (`Lemma131TraceAlgo.lean`) in `1650 * nC + 100` steps.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

private lemma l131Emit2_set_pref {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

private lemma l131Emit_take_flatMap_ports_len (R : Rendition) (k : ℕ) (hk : k ≤ R.cells.length) :
    ((R.cells.take k).flatMap Cell.ports).length =
      start (fun j => (R.cells.getD j emptyCell).ports) k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by wr_omega), List.flatMap_append, List.length_append,
        List.flatMap_singleton, ih (by wr_omega), start_succ]
    congr 1
    rw [List.getD_eq_getElem _ _ (by wr_omega)]

private lemma l131Emit_flatMap_ports_getElem (R : Rendition) {ci : ℕ} (hci : ci < R.cells.length)
    {k : ℕ} (hk : k < (R.cells[ci]'hci).ports.length) :
    let fP := fun j => (R.cells.getD j emptyCell).ports
    start fP ci + k < (R.cells.flatMap Cell.ports).length ∧
    (R.cells.flatMap Cell.ports)[start fP ci + k]'(by
      have hle : start fP ci + (R.cells[ci]'hci).ports.length ≤ (R.cells.flatMap Cell.ports).length := by
        rw [← rendition_start_fP_eq R]
        have hlen : (R.cells[ci]'hci).ports.length = (fP ci).length := by
          dsimp only [fP]; rw [List.getD_eq_getElem _ _ hci]
        rw [hlen, ← start_succ]
        exact start_mono fP (by wr_omega)
      wr_omega) = (R.cells[ci]'hci).ports[k]'hk := by
  intro fP
  have hsplit : R.cells = R.cells.take ci ++ (R.cells[ci]'hci) :: R.cells.drop (ci + 1) := by
    have h := (List.take_append_drop ci R.cells).symm
    rwa [← List.cons_getElem_drop_succ (h := hci)] at h
  have hfm : R.cells.flatMap Cell.ports =
      (R.cells.take ci).flatMap Cell.ports ++
      ((R.cells[ci]'hci).ports ++ (R.cells.drop (ci + 1)).flatMap Cell.ports) := by
    rw [← List.flatMap_cons, ← List.flatMap_append, ← hsplit]
  have hpref : ((R.cells.take ci).flatMap Cell.ports).length = start fP ci :=
    l131Emit_take_flatMap_ports_len R ci (le_of_lt hci)
  have hlt : start fP ci + k < (R.cells.flatMap Cell.ports).length := by
    rw [hfm]; simp only [List.length_append, hpref]; wr_omega
  refine ⟨hlt, ?_⟩
  simp only [hfm]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega)]
  congr 1; wr_omega

private lemma l131Emit_chordRow_take_len (R : Rendition) (ci : ℕ) (ports : List ℕ) (k : ℕ)
    (hk : k ≤ ports.length) :
    ((ports.take k).flatMap fun a => ports.map fun b => l131PinChord R ci a b).length =
      k * ports.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by wr_omega), List.flatMap_append, List.length_append,
        List.flatMap_singleton, List.length_map, ih (by wr_omega)]
    ring

@[expose] public section

/-! ## 1. `l131EmitPairItemsField`: Emit `verts` or `edges` of `encodeCycles` / `Transaction.encode`
-/

/-- Scan `l131PairEnc xs` at `pSrc` (`σ = xs.length`) and emit the `σ` parts `j0 .. j0 + σ - 1`:
`verts` when `which = 0`, `edges` when `which ≠ 0`. Returns the updated output offset `pos`. -/
wram_def l131EmitPairItemsField (copyP : ℕ) (pSrc, σ, which, out, pos, hdr, j0) {
  spos := 1
  for i in 0 .. σ {
    l1 := mem[pSrc + spos]
    s1 := spos + 1
    s2p := s1 + l1
    l2 := mem[pSrc + s2p]
    s2 := s2p + 1
    if which == 0 {
      pos := copyP(pSrc + s1, l1, out, pos, hdr, j0 + i)
    } else {
      pos := copyP(pSrc + s2, l2, out, pos, hdr, j0 + i)
    }
    spos := s2 + l2
  }
  return pos
}

/-- Specification of `l131EmitPairItemsField`. -/
def l131EmitPairItemsFieldSpec (w : ℕ) :
    Spec (List (List ℕ × List ℕ) × Bool × List (List ℕ) × ℕ) where
  pre := fun (xs, which, ps, j0) args =>
    let σ := xs.length
    ⨆ (pSrc : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pSrc, σ, if which then 1 else 0, pOut, partStart ps j0, pHdr, j0] ∧
        j0 + σ ≤ ps.length ∧
        (∀ i (hi : i < σ), ps.getD (j0 + i) [] = if which then (xs[i]'hi).2 else (xs[i]'hi).1) ∧
        pSrc + (l131PairEnc xs).length < 2 ^ w ∧
        pOut + (encParts ps).length < 2 ^ w ∧
        pHdr + (ps.length + 2) < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pSrc (l131PairEnc xs) *
      Assn.list pHdr (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0)
  post := fun (xs, _which, ps, j0) args ret =>
    let σ := xs.length
    ⨆ (pSrc : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pSrc, σ, if _which then 1 else 0, pOut, partStart ps j0, pHdr, j0] ∧
        ret = partStart ps (j0 + σ)⌝ *
      Assn.list pSrc (l131PairEnc xs) *
      Assn.list pHdr (l131EncHdrPref ps (j0 + σ)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + σ)).flatten *
      Assn.free (pOut + partStart ps (j0 + σ)) ((encParts ps).length - partStart ps (j0 + σ))

/-- Step bound for `l131EmitPairItemsField`. -/
def l131EmitPairItemsFieldCost (encLen σ : ℕ) : ℕ := 35 * encLen + 65 * σ + 70

/-! ## 2. `l131EmitMasks`: Emit `σ` Edge Masks of Length `m` -/

/-- Copy `σ` contiguous mask slices of length `m` from `pMask` into parts `j0 .. j0 + σ - 1`. -/
wram_def l131EmitMasks (copyP : ℕ) (pMask, σ, m, out, pos, hdr, j0) {
  src := pMask
  for i in 0 .. σ {
    pos := copyP(src, m, out, pos, hdr, j0 + i)
    src := src + m
  }
  return pos
}

/-- Specification of `l131EmitMasks`. -/
def l131EmitMasksSpec (w : ℕ) :
    Spec (Σ σ : ℕ, (Fin σ → List ℕ) × ℕ × List (List ℕ) × ℕ) where
  pre := fun ⟨σ, masks, m, ps, j0⟩ args =>
    ⨆ (pMask : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pMask, σ, m, pOut, partStart ps j0, pHdr, j0] ∧
        (∀ i : Fin σ, (masks i).length = m) ∧
        j0 + σ ≤ ps.length ∧
        (∀ i : Fin σ, ps.getD (j0 + i.1) [] = masks i) ∧
        pMask + σ * m < 2 ^ w ∧
        pOut + (encParts ps).length < 2 ^ w ∧
        pHdr + (ps.length + 2) < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pMask (List.flatten (List.ofFn masks)) *
      Assn.list pHdr (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0)
  post := fun ⟨σ, masks, m, ps, j0⟩ args ret =>
    ⨆ (pMask : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pMask, σ, m, pOut, partStart ps j0, pHdr, j0] ∧
        ret = partStart ps (j0 + σ)⌝ *
      Assn.list pMask (List.flatten (List.ofFn masks)) *
      Assn.list pHdr (l131EncHdrPref ps (j0 + σ)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + σ)).flatten *
      Assn.free (pOut + partStart ps (j0 + σ)) ((encParts ps).length - partStart ps (j0 + σ))

/-- Step bound for `l131EmitMasks`. -/
def l131EmitMasksCost (σ m : ℕ) : ℕ := (35 * m + 90) * σ + 65

/-! ## 3. `l131EmitCellChordsRow`, `l131EmitCellChords`, `l131EmitChords` -/

/-- Emit one row `ports.map (fun b => l131PinChord R ci a b)` for terminal `a` of non-vortex cell
`ci`. -/
wram_def l131EmitCellChordsRow (lookupP : ℕ)
    (pPO, pPD, pFace, pBase, pLab, ci, p0, kp, a, out, pos) {
  for bIdx in 0 .. kp {
    b := mem[pPD + p0 + bIdx]
    ch := lookupP(pPO, pFace, pBase, pLab, ci, a, b)
    mem[out + pos + bIdx] := ch
  }
  res := pos + kp
  return res
}

/-- Specification of `l131EmitCellChordsRow`. -/
def l131EmitCellChordsRowSpec (w : ℕ) :
    Spec (Society × Rendition × L131CylTabPtrs × ℕ × ℕ × ℕ) where
  pre := fun (S, R, pt, ci, a, pos) args =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let kp := (R.cells.getD ci emptyCell).ports.length
    ⨆ (pOut : ℕ),
      ⌜args = [pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pLab, ci, start fP ci, kp, a, pOut, pos] ∧
        R.IsRendition S ∧ R.IsCylindrical ∧
        ci < nC ∧ ci ≠ R.center ∧
        a < 2 ^ w ∧
        pt.Fits R S w ∧
        pOut + pos + kp < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list pt.pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.free (pOut + pos) kp
  post := fun (_, R, pt, ci, a, pos) args ret =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let ports := (R.cells.getD ci emptyCell).ports
    ⨆ (pOut : ℕ),
      ⌜args = [pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pLab, ci, start fP ci, ports.length, a, pOut, pos] ∧
        ret = pos + ports.length⌝ *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list pt.pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.list (pOut + pos) (ports.map fun b => l131PinChord R ci a b)

/-- Step bound for `l131EmitCellChordsRow`. -/
def l131EmitCellChordsRowCost (kp : ℕ) : ℕ := 150 * kp + 50

/-- Emit `l131PinChordWords R ⟨ci, hci⟩` at `out + pos`, returning the updated offset. -/
wram_def l131EmitCellChords (rowP : ℕ) (pPO, pPD, pFace, pBase, pLab, ctr, ci, out, pos) {
  if ci == ctr {
    return pos
  } else {
    p0 := mem[pPO + ci]
    p1 := mem[pPO + ci + 1]
    kp := p1 - p0
    pa := p0
    for aIdx in 0 .. kp {
      a := mem[pPD + pa]
      pos := rowP(pPO, pPD, pFace, pBase, pLab, ci, p0, kp, a, out, pos)
      pa := pa + 1
    }
    return pos
  }
}

/-- Input bundle for `l131EmitCellChords`. -/
structure L131CellChordsState where
  S : Society
  R : Rendition
  pt : L131CylTabPtrs
  ci : Fin R.cells.length
  pos : ℕ

/-- Specification of `l131EmitCellChords`. -/
def l131EmitCellChordsSpec (w : ℕ) : Spec L131CellChordsState where
  pre := fun s args =>
    let R := s.R
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let cw := l131PinChordWords R s.ci
    ⨆ (pOut : ℕ),
      ⌜args = [s.pt.pPO, s.pt.pPD, s.pt.pFace, s.pt.pBase, s.pt.pLab, R.center, s.ci.1, pOut, s.pos] ∧
        R.IsRendition s.S ∧ R.IsCylindrical ∧
        R.center < 2 ^ w ∧
        s.pt.Fits R s.S w ∧
        pOut + s.pos + cw.length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list s.pt.pPO (offsets nC fP) *
      Assn.list s.pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list s.pt.pFace (R.cells.map Cell.face) *
      Assn.list s.pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list s.pt.pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.free (pOut + s.pos) cw.length
  post := fun s args ret =>
    let R := s.R
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let cw := l131PinChordWords R s.ci
    ⨆ (pOut : ℕ),
      ⌜args = [s.pt.pPO, s.pt.pPD, s.pt.pFace, s.pt.pBase, s.pt.pLab, R.center, s.ci.1, pOut, s.pos] ∧
        ret = s.pos + cw.length⌝ *
      Assn.list s.pt.pPO (offsets nC fP) *
      Assn.list s.pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list s.pt.pFace (R.cells.map Cell.face) *
      Assn.list s.pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list s.pt.pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.list (pOut + s.pos) cw

/-- Constant step bound for `l131EmitCellChords` (each non-vortex cell has at most 3 terminals,
hence at most 9 chord lookups). -/
def l131EmitCellChordsCost : ℕ := 1700

/-- Emit all `nC` chord-word parts `j0 .. j0 + nC - 1` of `ps` from `pTab`. -/
wram_def l131EmitChords (cellChordsP : ℕ) (pTab, nC, ctr, out, pos, hdr, j0) {
  pLab := mem[pTab + 3]
  pPO := mem[pTab + 6]
  pPD := mem[pTab + 7]
  pFace := mem[pTab + 8]
  pBase := mem[pTab + 9]
  j := j0
  for i in 0 .. nC {
    mem[hdr + j + 1] := pos
    pos := cellChordsP(pPO, pPD, pFace, pBase, pLab, ctr, i, out, pos)
    j := j + 1
  }
  return pos
}

/-- Specification of `l131EmitChords`. -/
def l131EmitChordsSpec (w : ℕ) : Spec (Society × Rendition × L131CylTabPtrs × List (List ℕ) × ℕ) where
  pre := fun (S, R, pt, ps, j0) args =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    ⨆ (pTab : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pTab, nC, R.center, pOut, partStart ps j0, pHdr, j0] ∧
        R.IsRendition S ∧ R.IsCylindrical ∧
        j0 + nC ≤ ps.length ∧
        (∀ i : Fin nC, ps.getD (j0 + i.1) [] = l131PinChordWords R i) ∧
        pt.Fits R S w ∧
        pTab + 12 < 2 ^ w ∧
        R.center < 2 ^ w ∧
        pOut + (encParts ps).length < 2 ^ w ∧
        pHdr + (ps.length + 2) < 2 ^ w ∧
        12 < 2 ^ w⌝ *
      Assn.list pTab (pt.desc (l131PinMap R).F) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list pt.pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.list pHdr (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0)
  post := fun (_, R, pt, ps, j0) args ret =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    ⨆ (pTab : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pTab, nC, R.center, pOut, partStart ps j0, pHdr, j0] ∧
        ret = partStart ps (j0 + nC)⌝ *
      Assn.list pTab (pt.desc (l131PinMap R).F) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pPD (R.cells.flatMap Cell.ports) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list pt.pLab (nodeMapLabTable (l131PinMap R)) *
      Assn.list pHdr (l131EncHdrPref ps (j0 + nC)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + nC)).flatten *
      Assn.free (pOut + partStart ps (j0 + nC)) ((encParts ps).length - partStart ps (j0 + nC))

/-- Step bound for `l131EmitChords`. -/
def l131EmitChordsCost (nC : ℕ) : ℕ := 1780 * nC + 120

end

/-! ## Proofs -/

/-- `l131EmitPairItemsField` meets `l131EmitPairItemsFieldSpec`. -/
public theorem l131EmitPairItemsField_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l131EmitPairItemsField copyP))
    (hCopy : Meets w p copyP ((l131EmitCopySpec w).withCost fun x _ => l131EmitCopyCost x.2.2.1)) :
    Meets w p f ((l131EmitPairItemsFieldSpec w).withCost fun x _ =>
      l131EmitPairItemsFieldCost (l131PairEnc x.1).length x.1.length) := by
  sep_enter ⟨xs, which, ps, j0⟩ with hj0 hparts hpSrc hpOut hpHdr hw1
  dsimp only [l131EmitPairItemsFieldCost]
  let σ := xs.length
  let encL := (l131PairEnc xs).length
  have hstart0 : l131EmitItemStart xs 0 = 1 := l131EmitItemStart_zero xs
  have hstart_full : l131EmitItemStart xs xs.length = encL := l131EmitItemStart_full xs
  have hfree0 : Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) := rfl
  sep_apply hfree0
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pSrc, σ, if which then 1 else 0, pOut, partStart ps (j0 + i), pHdr, j0,
      l131EmitItemStart xs i, i, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     i ≤ σ,
     35 * (encL - l131EmitItemStart xs i) + 50 * (σ - i) + 25,
     [Assn.list pSrc (l131PairEnc xs),
      Assn.list pHdr (l131EncHdrPref ps (j0 + i)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten,
      Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i))]⟩) with st
  · have hi : i < σ := by wr_omega
    have hji : j0 + i < ps.length := by wr_omega
    obtain ⟨hpos2_eq, hpos2_le, hl1_get, hs1_take, hl2_get, hs2_take⟩ := l131PairEnc_item_slice xs hi
    let p_i := xs[i]'hi
    let pos0 := l131EmitItemStart xs i
    let pos1 := pos0 + 1 + p_i.1.length
    let pos2 := pos1 + 1 + p_i.2.length
    have hhdr_len : (l131EncHdrPref ps (j0 + i)).length = ps.length + 2 :=
      l131EncHdrPref_length ps (by wr_omega)
    have hps_i : ps[j0 + i]'hji = if which then p_i.2 else p_i.1 := by
      rw [← List.getD_eq_getElem _ [] hji]; exact hparts i hi
    have hps_succ : partStart ps (j0 + (i + 1)) = partStart ps (j0 + i) + (ps[j0 + i]'hji).length := by
      rw [← Nat.add_assoc]; exact partStart_succ ps hji
    have hps_le : partStart ps (j0 + (i + 1)) ≤ (encParts ps).length :=
      partStart_le_encParts ps (j0 + (i + 1))
    have hhdr_step : (l131EncHdrPref ps (j0 + i)).set (j0 + i + 1) (partStart ps (j0 + i)) =
        l131EncHdrPref ps (j0 + (i + 1)) := by
      rw [← Nat.add_assoc]; exact l131EncHdrPref_set_step ps (le_of_lt hji)
    have hfree_sp : Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i)) =
        Assn.free (pOut + partStart ps (j0 + i)) (ps[j0 + i]'hji).length *
        Assn.free (pOut + partStart ps (j0 + (i + 1))) ((encParts ps).length - partStart ps (j0 + (i + 1))) := by
      rw [← Nat.add_assoc]; exact assn_encParts_step pOut ps hji
    have happ : Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten *
        Assn.list (pOut + partStart ps (j0 + i)) (ps[j0 + i]'hji) =
        Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + (i + 1))).flatten := by
      rw [← Nat.add_assoc]; exact assn_encParts_append_part pOut ps hji
    sep_step; subst l1; rw [hl1_get]
    sep_step; try subst s1
    sep_step; try subst s2p
    sep_step; subst l2; rw [hl2_get]
    sep_step; try subst s2
    sep_step
    · -- which = false (verts)
      have hwb : which = false := by cases which <;> simp at hcond ⊢
      have hps_eq : ps[j0 + i]'hji = p_i.1 := by rw [hps_i, hwb]; rfl
      have hfree_sp' : Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i)) =
          Assn.free (pOut + partStart ps (j0 + i)) p_i.1.length *
          Assn.free (pOut + partStart ps (j0 + (i + 1))) ((encParts ps).length - partStart ps (j0 + (i + 1))) := by
        rwa [hps_eq] at hfree_sp
      have hpOut_i : pOut + partStart ps (j0 + i) + p_i.1.length < 2 ^ w := by rw [← hps_eq]; wr_omega
      have hpos1_le : pos0 + 1 + p_i.1.length ≤ (l131PairEnc xs).length := by
        dsimp only [pos0, p_i]; wr_omega
      sep_apply hfree_sp'
      sep_step from (l131PairEnc xs, pos0 + 1, p_i.1.length, l131EncHdrPref ps (j0 + i), j0 + i, partStart ps (j0 + i))
      have hpS_eq : pS = pSrc := by wr_omega
      subst pS; subst pos
      rw [hhdr_step, hs1_take, ← hps_eq, ← hps_succ]
      sep_apply happ
      have hpos2_fit : l131EmitItemStart xs i + 1 + ps[j0 + i].length + 1 + xs[i].2.length < 2 ^ w := by
        rw [hps_eq]; dsimp only [p_i]; wr_omega
      sep_step
      · dsimp only [l131EmitCopyCost, encL, pos2, pos1, pos0, p_i] at hpos2_eq hpos2_le ⊢
        rw [hps_eq]; dsimp only [p_i]; wr_omega
      · rw [hps_eq]; exact hpos2_eq
    · -- which = true (edges)
      have hwb : which = true := by cases which <;> simp at hcond ⊢
      have hps_eq : ps[j0 + i]'hji = p_i.2 := by rw [hps_i, hwb]; rfl
      have hfree_sp' : Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i)) =
          Assn.free (pOut + partStart ps (j0 + i)) p_i.2.length *
          Assn.free (pOut + partStart ps (j0 + (i + 1))) ((encParts ps).length - partStart ps (j0 + (i + 1))) := by
        rwa [hps_eq] at hfree_sp
      have hpOut_i : pOut + partStart ps (j0 + i) + p_i.2.length < 2 ^ w := by rw [← hps_eq]; wr_omega
      have hpos2_le' : pos1 + 1 + p_i.2.length ≤ (l131PairEnc xs).length := by
        dsimp only [pos1, pos0, p_i]; wr_omega
      sep_apply hfree_sp'
      sep_step from (l131PairEnc xs, pos1 + 1, p_i.2.length, l131EncHdrPref ps (j0 + i), j0 + i, partStart ps (j0 + i))
      have hpS_eq : pS = pSrc := by dsimp only [pos1, pos0, p_i] at *; wr_omega
      subst pS; subst pos
      rw [hhdr_step, hs2_take, ← hps_eq, ← hps_succ]
      sep_apply happ
      have hpos2_fit : l131EmitItemStart xs i + 1 + xs[i].1.length + 1 + ps[j0 + i].length < 2 ^ w := by
        rw [hps_eq]; dsimp only [p_i]; wr_omega
      sep_step
      · dsimp only [l131EmitCopyCost, encL, pos2, pos1, pos0, p_i] at hpos2_eq hpos2_le ⊢
        rw [hps_eq]; dsimp only [p_i]; wr_omega
      · rw [hps_eq]; exact hpos2_eq
  · sep_step

/-- `l131EmitMasks` meets `l131EmitMasksSpec`. -/
public theorem l131EmitMasks_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l131EmitMasks copyP))
    (hCopy : Meets w p copyP ((l131EmitCopySpec w).withCost fun x _ => l131EmitCopyCost x.2.2.1)) :
    Meets w p f ((l131EmitMasksSpec w).withCost fun x _ => l131EmitMasksCost x.1 x.2.2.1) := by
  sep_enter ⟨σ, masks, m, ps, j0⟩ with hm hj0 hparts hpMask hpOut hpHdr hw1
  dsimp only [l131EmitMasksCost]
  have hflat_len : (List.flatten (List.ofFn masks)).length = σ * m :=
    flatten_ofFn_masks_length masks hm
  have hfree0 : Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) := rfl
  sep_apply hfree0
  sep_step
  sep_for (fun i =>
    ⟨[pMask, σ, m, pOut, partStart ps (j0 + i), pHdr, j0, pMask + i * m, i],
     i ≤ σ,
     (35 * m + 75) * (σ - i) + 25,
     [Assn.list pMask (List.flatten (List.ofFn masks)),
      Assn.list pHdr (l131EncHdrPref ps (j0 + i)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten,
      Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i))]⟩)
  · have hi : i < σ := by wr_omega
    have hji : j0 + i < ps.length := by wr_omega
    have hhdr_len : (l131EncHdrPref ps (j0 + i)).length = ps.length + 2 :=
      l131EncHdrPref_length ps (by wr_omega)
    have hps_i : ps[j0 + i]'hji = masks ⟨i, hi⟩ := by
      rw [← List.getD_eq_getElem _ [] hji]; exact hparts ⟨i, hi⟩
    have hmi : (masks ⟨i, hi⟩).length = m := hm ⟨i, hi⟩
    have hps_succ : partStart ps (j0 + (i + 1)) = partStart ps (j0 + i) + m := by
      rw [← Nat.add_assoc, partStart_succ ps hji, hps_i, hmi]
    have hps_le : partStart ps (j0 + (i + 1)) ≤ (encParts ps).length :=
      partStart_le_encParts ps (j0 + (i + 1))
    have hhdr_step : (l131EncHdrPref ps (j0 + i)).set (j0 + i + 1) (partStart ps (j0 + i)) =
        l131EncHdrPref ps (j0 + (i + 1)) := by
      rw [← Nat.add_assoc]; exact l131EncHdrPref_set_step ps (le_of_lt hji)
    have hfree_sp : Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i)) =
        Assn.free (pOut + partStart ps (j0 + i)) m *
        Assn.free (pOut + partStart ps (j0 + (i + 1))) ((encParts ps).length - partStart ps (j0 + (i + 1))) := by
      have h := assn_encParts_step pOut ps hji
      rw [Nat.add_assoc j0 i 1] at h
      rwa [hps_i, hmi] at h
    have happ : Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten *
        Assn.list (pOut + partStart ps (j0 + i)) (ps[j0 + i]'hji) =
        Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + (i + 1))).flatten := by
      rw [← Nat.add_assoc]; exact assn_encParts_append_part pOut ps hji
    have hslice := flatten_ofFn_masks_slice masks hm ⟨i, hi⟩
    have hoff_le : i * m + m ≤ (List.flatten (List.ofFn masks)).length := by
      rw [hflat_len]
      have : (i + 1) * m ≤ σ * m := Nat.mul_le_mul_right m (by wr_omega)
      wr_nlinarith
    sep_apply hfree_sp
    sep_step from (List.flatten (List.ofFn masks), i * m, m, l131EncHdrPref ps (j0 + i), j0 + i, partStart ps (j0 + i))
    have hpS_eq : pS = pMask := by wr_omega
    subst pS; subst pos
    rw [hhdr_step, hslice, ← hps_i, ← hps_succ]
    sep_apply happ
    have hsrc_next : pMask + i * m + m = pMask + (i + 1) * m := by ring
    have hsrc_fit : pMask + i * m + m < 2 ^ w := by
      have : (i + 1) * m ≤ σ * m := Nat.mul_le_mul_right m (by wr_omega)
      wr_omega
    sep_step
    · dsimp only [l131EmitCopyCost]
      have hsub : (σ : ℤ) - (i : ℤ) = 1 + ((σ : ℤ) - ((i + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [hsub]
      have hmul : (35 * (m : ℤ) + 75) * (1 + ((σ : ℤ) - ((i + 1 : ℕ) : ℤ))) =
          (35 * (m : ℤ) + 75) + (35 * (m : ℤ) + 75) * ((σ : ℤ) - ((i + 1 : ℕ) : ℤ)) := by ring
      rw [hmul]; push_cast; wr_linarith
  · sep_step

/-- `l131EmitCellChordsRow` meets `l131EmitCellChordsRowSpec`. -/
public theorem l131EmitCellChordsRow_meets {w : ℕ} {p : Program} {f lookupP : ℕ}
    (hp : p.procs[f]? = some (l131EmitCellChordsRow lookupP))
    (hLook : Meets w p lookupP ((lookupChordSpec w).withCost fun _ _ => lookupChordCost)) :
    Meets w p f ((l131EmitCellChordsRowSpec w).withCost fun x _ =>
      l131EmitCellChordsRowCost (x.2.1.cells.getD x.2.2.2.1 emptyCell).ports.length) := by
  sep_enter ⟨S, R, pt, ci, a, pos⟩ with hR hCyl hci hne haW hFits hpOut hw1
  dsimp only [l131EmitCellChordsRowCost]
  have hpLab : pt.pLab + (l131PinMap R).F < 2 ^ w := hFits.2.2.2.1
  have hpPO : pt.pPO + R.cells.length + 1 < 2 ^ w := hFits.2.2.2.2.2.1
  have hpPD : pt.pPD + (R.cells.flatMap Cell.ports).length < 2 ^ w := hFits.2.2.2.2.2.2.1
  have hpFace : pt.pFace + R.cells.length < 2 ^ w := hFits.2.2.2.2.2.2.2.1
  have hpBase : pt.pBase + R.cells.length < 2 ^ w := hFits.2.2.2.2.2.2.2.2.1
  clear hFits
  let nC := R.cells.length
  let fP := fun k => (R.cells.getD k emptyCell).ports
  let ports := (R.cells[ci]'hci).ports
  have hgetD : R.cells.getD ci emptyCell = R.cells[ci]'hci := List.getD_eq_getElem _ _ hci
  rw [hgetD] at hpOut ⊢
  let kp := ports.length
  let row := ports.map fun b => l131PinChord R ci a b
  let D := List.replicate kp 0
  have hrow_l : row.length = kp := by simp [row, kp]
  have hDlen : D.length = kp := List.length_replicate
  have hinit : Assn.free (pOut + pos) kp = Assn.list (pOut + pos) (row.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinit
  obtain ⟨hb2, hb3⟩ := l131PinBase_add_le_l131PinMap_F hR hCyl ⟨ci, hci⟩ hne
  dsimp only [Fin.getElem_fin] at hb2 hb3
  have hopt_len : (R.cells[ci]?.map fun c => c.ports.length).getD 0 = (R.cells[ci]'hci).ports.length := by
    simp [hci]
  have hb2' : (R.cells[ci]?.map fun c => c.ports.length).getD 0 = 2 → l131PinBase R ci + 4 ≤ (l131PinMap R).F := by
    rw [hopt_len]; exact hb2
  have hb3' : (R.cells[ci]?.map fun c => c.ports.length).getD 0 = 3 → l131PinBase R ci + 12 ≤ (l131PinMap R).F := by
    rw [hopt_len]; exact hb3
  sep_for (fun bIdx (st : ℕ × ℕ) =>
    ⟨[pt.pPO, pt.pPD, pt.pFace, pt.pBase, pt.pLab, ci, start fP ci, kp, a, pOut, pos,
      bIdx, st.1, st.2, 0],
     bIdx ≤ kp,
     135 * ((R.cells[ci]'hci).ports.length - bIdx) + 25,
     [Assn.list pt.pPO (offsets nC fP),
      Assn.list pt.pPD (R.cells.flatMap Cell.ports),
      Assn.list pt.pFace (R.cells.map Cell.face),
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)),
      Assn.list pt.pLab (nodeMapLabTable (l131PinMap R)),
      Assn.list (pOut + pos) (row.take bIdx ++ D.drop bIdx)]⟩) with st
  · have hbIdx : bIdx < kp := by wr_omega
    obtain ⟨hfm_lt, hfm_get⟩ := l131Emit_flatMap_ports_getElem R hci hbIdx
    have hcur_len : (row.take bIdx ++ D.drop bIdx).length = kp := by
      simp [hrow_l, hDlen]; wr_omega
    have hset : (row.take bIdx ++ D.drop bIdx).set bIdx (l131PinChord R ci a (ports[bIdx]'hbIdx)) =
        row.take (bIdx + 1) ++ D.drop (bIdx + 1) := by
      rw [l131Emit2_set_pref (by simp [hrow_l]; wr_omega) (by wr_omega),
          List.take_succ_eq_append_getElem (by wr_omega)]
      congr 2; simp [row]
    sep_step; subst b; rw [hfm_get]
    sep_step from (l131PinMap R, R.cells, l131PinBase R, ci, a, ports[bIdx]'hbIdx)
    sep_step
    · dsimp only [lookupChordCost]; wr_omega
  · have hfin : row.take kp ++ D.drop kp = row := by simp [D, List.take_of_length_le hrow_l.le]
    have hpos_kp : pos + kp < 2 ^ w := by dsimp only [kp, ports]; wr_omega
    rw [hfin]
    sep_step
    sep_step

/-- `l131EmitCellChords` meets `l131EmitCellChordsSpec` in `1700` steps. -/
public theorem l131EmitCellChords_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (l131EmitCellChords rowP))
    (hRow : Meets w p rowP ((l131EmitCellChordsRowSpec w).withCost fun x _ =>
      l131EmitCellChordsRowCost (x.2.1.cells.getD x.2.2.2.1 emptyCell).ports.length)) :
    Meets w p f ((l131EmitCellChordsSpec w).withCost fun _ _ => l131EmitCellChordsCost) := by
  sep_enter s with hR hCyl hctrW hFits hpOut hw1
  dsimp only [l131EmitCellChordsCost]
  have hpPO : s.pt.pPO + s.R.cells.length + 1 < 2 ^ w := hFits.2.2.2.2.2.1
  have hpPD : s.pt.pPD + (s.R.cells.flatMap Cell.ports).length < 2 ^ w := hFits.2.2.2.2.2.2.1
  let R := s.R
  let nC := R.cells.length
  let fP := fun k => (R.cells.getD k emptyCell).ports
  let ci := s.ci.1
  have hci : ci < nC := s.ci.2
  sep_step
  · -- ci = R.center
    have hcw : l131PinChordWords s.R s.ci = [] := by unfold l131PinChordWords; rw [ite_eq_left hcond]
    have hfree0 : Assn.free (pOut + s.pos) (l131PinChordWords s.R s.ci).length =
        Assn.list (pOut + s.pos) (l131PinChordWords s.R s.ci) := by
      rw [hcw]; simp [Assn.free]
    sep_apply hfree0
    sep_step
  · -- ci ≠ R.center
    let ports := (R.cells[ci]'hci).ports
    let kp := ports.length
    have hkp3 : kp ≤ 3 := hCyl.2 s.ci hcond
    have hcw : l131PinChordWords R s.ci =
        ports.flatMap (fun a => ports.map fun b => l131PinChord R ci a b) := by
      unfold l131PinChordWords; rw [ite_eq_right hcond]; rfl
    have hcw_len : (l131PinChordWords R s.ci).length = kp * kp := by
      rw [hcw]
      have h := l131Emit_chordRow_take_len R ci ports kp le_rfl
      rwa [List.take_length] at h
    have hPO_l : (offsets s.R.cells.length fun k => (s.R.cells.getD k emptyCell).ports).length =
        s.R.cells.length + 1 := by simp [offsets]
    have hPO_i : (offsets nC fP)[ci]'(by simp [offsets]; wr_omega) = start fP ci := by simp [offsets, fP]
    have hPO_i1 : (offsets nC fP)[ci + 1]'(by simp [offsets]; wr_omega) = start fP (ci + 1) := by simp [offsets, fP]
    have hkp_eq : start fP (ci + 1) - start fP ci = kp := by
      rw [start_succ, Nat.add_sub_cancel_left]
      dsimp only [fP]; rw [List.getD_eq_getElem _ _ hci]
    have hstart_le : start fP ci ≤ start fP (ci + 1) := start_mono fP (by wr_omega)
    have hinit : Assn.free (pOut + s.pos) (l131PinChordWords R s.ci).length =
        Assn.list (pOut + s.pos) ((ports.take 0).flatMap fun a => ports.map fun b => l131PinChord R ci a b) *
        Assn.free (pOut + (s.pos + 0 * kp)) ((kp - 0) * kp) := by
      simp [hcw_len]
    sep_apply hinit
    sep_step; subst p0; rw [hPO_i]
    sep_step; subst p1; rw [hPO_i1]
    sep_step; subst kp_1; rw [hkp_eq]
    sep_step
    sep_for (fun aIdx (st : ℕ) =>
      ⟨[s.pt.pPO, s.pt.pPD, s.pt.pFace, s.pt.pBase, s.pt.pLab, R.center, ci, pOut,
        s.pos + aIdx * kp, start fP ci, start fP (ci + 1), kp, start fP ci + aIdx, aIdx, st],
       aIdx ≤ kp,
       530 * (kp - aIdx) + 25,
       [Assn.list s.pt.pPO (offsets nC fP),
        Assn.list s.pt.pPD (R.cells.flatMap Cell.ports),
        Assn.list s.pt.pFace (R.cells.map Cell.face),
        Assn.list s.pt.pBase ((List.range nC).map (l131PinBase R)),
        Assn.list s.pt.pLab (nodeMapLabTable (l131PinMap R)),
        Assn.list (pOut + s.pos) ((ports.take aIdx).flatMap fun a => ports.map fun b => l131PinChord R ci a b),
        Assn.free (pOut + (s.pos + aIdx * kp)) ((kp - aIdx) * kp)]⟩) with st
    · have haIdx : aIdx < kp := by wr_omega
      obtain ⟨hfm_lt, hfm_get⟩ := l131Emit_flatMap_ports_getElem R hci haIdx
      have hfree_sp : Assn.free (pOut + (s.pos + aIdx * kp)) ((kp - aIdx) * kp) =
          Assn.free (pOut + (s.pos + aIdx * kp)) kp *
          Assn.free (pOut + (s.pos + (aIdx + 1) * kp)) ((kp - (aIdx + 1)) * kp) := by
        have hmul : (kp - aIdx) * kp = kp + (kp - (aIdx + 1)) * kp := by
          have : kp - aIdx = 1 + (kp - (aIdx + 1)) := by wr_omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rw [hmul, Assn.free_add',
            show pOut + (s.pos + aIdx * kp) + kp = pOut + (s.pos + (aIdx + 1) * kp) by ring]
      have hgetD : R.cells.getD ci emptyCell = R.cells[ci]'hci := List.getD_eq_getElem _ _ hci
      have hfit_row : pOut + (s.pos + aIdx * kp) + kp < 2 ^ w := by
        have : (aIdx + 1) * kp ≤ kp * kp := Nat.mul_le_mul_right kp (by wr_omega)
        wr_nlinarith
      sep_apply hfree_sp
      sep_step; subst a; rw [hfm_get]
      sep_step from (s.S, R, s.pt, ci, ports[aIdx]'haIdx, s.pos + aIdx * kp)
      subst pos
      have hjoin : Assn.list (pOut + s.pos) ((ports.take aIdx).flatMap fun a => ports.map fun b => l131PinChord R ci a b) *
          Assn.list (pOut + (s.pos + aIdx * kp)) (ports.map fun b => l131PinChord R ci (ports[aIdx]'haIdx) b) =
          Assn.list (pOut + s.pos) ((ports.take (aIdx + 1)).flatMap fun a => ports.map fun b => l131PinChord R ci a b) := by
        rw [List.take_succ_eq_append_getElem haIdx, List.flatMap_append, List.flatMap_singleton,
            Assn.list_append, l131Emit_chordRow_take_len R ci ports aIdx (le_of_lt haIdx),
            show pOut + s.pos + aIdx * kp = pOut + (s.pos + aIdx * kp) by wr_omega]
      sep_apply hjoin
      have hpos_next : s.pos + aIdx * kp + ports.length = s.pos + (aIdx + 1) * kp := by ring
      rw [hgetD, hpos_next]
      have hpa_fit : start fP ci + aIdx + 1 < 2 ^ w := by
        have hfm_lt' : start fP ci + aIdx < (s.R.cells.flatMap Cell.ports).length := hfm_lt
        wr_omega
      sep_step
      · dsimp only [l131EmitCellChordsRowCost, kp, ports] at hkp3 ⊢; wr_omega
    · have hfin_l : (ports.take kp).flatMap (fun a => ports.map fun b => l131PinChord R ci a b) =
          l131PinChordWords R s.ci := by
        rw [hcw, List.take_of_length_le le_rfl]
      have hfin_f : Assn.free (pOut + (s.pos + kp * kp)) ((kp - kp) * kp) = 1 := by simp
      rw [hfin_l, hfin_f]
      sep_step
      · rw [hcw_len]

/-- `l131EmitChords` meets `l131EmitChordsSpec`. -/
public theorem l131EmitChords_meets {w : ℕ} {p : Program} {f cellChordsP : ℕ}
    (hp : p.procs[f]? = some (l131EmitChords cellChordsP))
    (hCell : Meets w p cellChordsP ((l131EmitCellChordsSpec w).withCost fun _ _ => l131EmitCellChordsCost)) :
    Meets w p f ((l131EmitChordsSpec w).withCost fun x _ => l131EmitChordsCost x.2.1.cells.length) := by
  sep_enter ⟨S, R, pt, ps, j0⟩ with hR hCyl hj0 hparts hFits hpTab hctrW hpOut hpHdr hw12
  dsimp only [l131EmitChordsCost]
  let nC := R.cells.length
  let fP := fun k => (R.cells.getD k emptyCell).ports
  have hdesc3 : (pt.desc (l131PinMap R).F)[3]'(by simp [L131CylTabPtrs.desc]) = pt.pLab := rfl
  have hdesc6 : (pt.desc (l131PinMap R).F)[6]'(by simp [L131CylTabPtrs.desc]) = pt.pPO := rfl
  have hdesc7 : (pt.desc (l131PinMap R).F)[7]'(by simp [L131CylTabPtrs.desc]) = pt.pPD := rfl
  have hdesc8 : (pt.desc (l131PinMap R).F)[8]'(by simp [L131CylTabPtrs.desc]) = pt.pFace := rfl
  have hdesc9 : (pt.desc (l131PinMap R).F)[9]'(by simp [L131CylTabPtrs.desc]) = pt.pBase := rfl
  have hdesc_l : (pt.desc (l131PinMap R).F).length = 12 := rfl
  have hfree0 : Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) := rfl
  sep_apply hfree0
  sep_step; subst pLab; rw [hdesc3]
  sep_step; subst pPO; rw [hdesc6]
  sep_step; subst pPD; rw [hdesc7]
  sep_step; subst pFace; rw [hdesc8]
  sep_step; subst pBase; rw [hdesc9]
  sep_step
  sep_for (fun i =>
    ⟨[pTab, nC, R.center, pOut, partStart ps (j0 + i), pHdr, j0,
      pt.pLab, pt.pPO, pt.pPD, pt.pFace, pt.pBase, j0 + i, i],
     i ≤ nC,
     1760 * (R.cells.length - i) + 25,
     [Assn.list pTab (pt.desc (l131PinMap R).F),
      Assn.list pt.pPO (offsets nC fP),
      Assn.list pt.pPD (R.cells.flatMap Cell.ports),
      Assn.list pt.pFace (R.cells.map Cell.face),
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)),
      Assn.list pt.pLab (nodeMapLabTable (l131PinMap R)),
      Assn.list pHdr (l131EncHdrPref ps (j0 + i)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten,
      Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i))]⟩)
  · have hi : i < nC := by wr_omega
    have hji : j0 + i < ps.length := by wr_omega
    have hhdr_len : (l131EncHdrPref ps (j0 + i)).length = ps.length + 2 :=
      l131EncHdrPref_length ps (by wr_omega)
    have hps_i : ps[j0 + i]'hji = l131PinChordWords R ⟨i, hi⟩ := by
      rw [← List.getD_eq_getElem _ [] hji]; exact hparts ⟨i, hi⟩
    have hps_succ : partStart ps (j0 + (i + 1)) = partStart ps (j0 + i) + (l131PinChordWords R ⟨i, hi⟩).length := by
      rw [← Nat.add_assoc, partStart_succ ps hji, hps_i]
    have hps_le : partStart ps (j0 + (i + 1)) ≤ (encParts ps).length :=
      partStart_le_encParts ps (j0 + (i + 1))
    have hhdr_step : (l131EncHdrPref ps (j0 + i)).set (j0 + i + 1) (partStart ps (j0 + i)) =
        l131EncHdrPref ps (j0 + (i + 1)) := by
      rw [← Nat.add_assoc]; exact l131EncHdrPref_set_step ps (le_of_lt hji)
    have hfree_sp : Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i)) =
        Assn.free (pOut + partStart ps (j0 + i)) (l131PinChordWords R ⟨i, hi⟩).length *
        Assn.free (pOut + partStart ps (j0 + (i + 1))) ((encParts ps).length - partStart ps (j0 + (i + 1))) := by
      have h := assn_encParts_step pOut ps hji
      rw [Nat.add_assoc j0 i 1] at h
      rwa [hps_i] at h
    have happ : Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten *
        Assn.list (pOut + partStart ps (j0 + i)) (ps[j0 + i]'hji) =
        Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + (i + 1))).flatten := by
      rw [← Nat.add_assoc]; exact assn_encParts_append_part pOut ps hji
    sep_step; rw [hhdr_step]
    sep_apply hfree_sp
    sep_step from (⟨S, R, pt, ⟨i, hi⟩, partStart ps (j0 + i)⟩ : L131CellChordsState)
    subst pos
    rw [← hps_succ, ← hps_i]
    sep_apply happ
    sep_step
    · dsimp only [l131EmitCellChordsCost]; wr_omega
  · sep_step

end MinorDecomp.Wall
