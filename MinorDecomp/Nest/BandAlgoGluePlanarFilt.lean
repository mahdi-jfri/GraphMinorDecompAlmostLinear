/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueOuter
public import MinorDecomp.Nest.BandAlgoGluePlanarRef
public import MinorDecomp.Nest.BandAlgoGluePiece
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar sphere cell filter

Filters the surface cells of `rb.M_ref` after peeling a sphere (`lpPeelSphereDet`), keeping each
cell `k` whose two refined faces `faceAs[k]` and `faceBs[k]` both lie on `side`, remapping its
faces and slots `4..9` of its 10-word chord table row through `otn`.

This file provides:
1. `lpRemapChordRow`: copies slots `0..3` and remaps slots `4..9` of one 10-word chord row via
   `pOTN` in `O(1)` time.
2. `lpFilterSphereArrays`: filters the cell arrays (`qFA`, `qFB`, `qNp`, `qPF/qPO`, `qVF/qVO`,
   `qEF/qEO`) in linear time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure definitions and lemmas for filtered planar sphere cells -/

/-- One 10-word chord table row for cell `k`, keeping slots `0..3` and remapping slots `4..9`
through `otn`. -/
@[expose] def lpRemapRow10 (otn chTab : List ℕ) (k : ℕ) : List ℕ :=
  ((chTab.drop (10 * k)).take 4) ++ ((chTab.drop (10 * k + 4)).take 6).map (otn.getD · 0)

theorem lpRemapRow10_length {otn chTab : List ℕ} {k : ℕ} (hk : 10 * k + 10 ≤ chTab.length) :
    (lpRemapRow10 otn chTab k).length = 10 := by
  unfold lpRemapRow10
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
  wr_omega

theorem lpRemapRow10_getD_lo {otn chTab : List ℕ} {k j : ℕ} (hk : 10 * k + 10 ≤ chTab.length)
    (hj : j < 4) :
    (lpRemapRow10 otn chTab k).getD j 0 = chTab.getD (10 * k + j) 0 := by
  unfold lpRemapRow10
  have hl : ((chTab.drop (10 * k)).take 4).length = 4 := by simp; wr_omega
  rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
    List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by wr_omega)]

theorem lpRemapRow10_getD_hi {otn chTab : List ℕ} {k j : ℕ} (hk : 10 * k + 10 ≤ chTab.length)
    (hj1 : 4 ≤ j) (hj2 : j < 10) :
    (lpRemapRow10 otn chTab k).getD j 0 = otn.getD (chTab.getD (10 * k + j) 0) 0 := by
  unfold lpRemapRow10
  have hl : ((chTab.drop (10 * k)).take 4).length = 4 := by simp; wr_omega
  rw [List.getD_append_right _ _ _ _ (by wr_omega), hl,
    List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_take,
    List.getElem_drop, List.getD_eq_getElem (l := chTab) (n := 10 * k + j) (d := 0) (by wr_omega)]
  have heq : 10 * k + 4 + (j - 4) = 10 * k + j := by wr_omega
  simp only [heq]

/-- Kept cell record `(cell', faceB', chordRow10)` for index `k`, when both faces lie on `side`. -/
@[expose] def lpSphereCellRec (cells : List Cell) (fAs fBs side otn chTab : List ℕ) (k : ℕ) :
    Option (Cell × ℕ × List ℕ) :=
  if decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1) then
    let c := cells.getD k emptyCell
    let fA' := otn.getD (fAs.getD k 0) 0
    let fB' := otn.getD (fBs.getD k 0) 0
    some (Cell.mk c.ports c.verts c.edges fA', fB', lpRemapRow10 otn chTab k)
  else none

/-- Prefix of kept cell records over `0 .. k - 1`. -/
@[expose] def lpSphereRecsPref (cells : List Cell) (fAs fBs side otn chTab : List ℕ) (k : ℕ) :
    List (Cell × ℕ × List ℕ) :=
  (List.range k).filterMap (lpSphereCellRec cells fAs fBs side otn chTab)

theorem lpSphereRecsPref_succ (cells : List Cell) (fAs fBs side otn chTab : List ℕ) (k : ℕ) :
    lpSphereRecsPref cells fAs fBs side otn chTab (k + 1) =
      lpSphereRecsPref cells fAs fBs side otn chTab k ++
        (lpSphereCellRec cells fAs fBs side otn chTab k).toList := by
  simp only [lpSphereRecsPref, List.range_succ, List.filterMap_append]
  cases h : lpSphereCellRec cells fAs fBs side otn chTab k <;> simp [h]

theorem lpSphereRecsPref_length_le (cells : List Cell) (fAs fBs side otn chTab : List ℕ) (k : ℕ) :
    (lpSphereRecsPref cells fAs fBs side otn chTab k).length ≤ k := by
  induction k with
  | zero => simp [lpSphereRecsPref]
  | succ k ih =>
    rw [lpSphereRecsPref_succ]
    cases lpSphereCellRec cells fAs fBs side otn chTab k <;> simp <;> wr_omega

theorem lpSphereCellRec_lists {cells : List Cell} {fAs fBs side otn chTab : List ℕ} {k : ℕ}
    {r : Cell × ℕ × List ℕ} (h : lpSphereCellRec cells fAs fBs side otn chTab k = some r) :
    r.1.ports = (cells.getD k emptyCell).ports ∧
      r.1.verts = (cells.getD k emptyCell).verts ∧
      r.1.edges = (cells.getD k emptyCell).edges ∧
      r.2.2 = lpRemapRow10 otn chTab k := by
  unfold lpSphereCellRec at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lpSphereRecsPref_flat_le (cells : List Cell) (fAs fBs side otn chTab : List ℕ)
    (f : Cell → List ℕ)
    (hf : ∀ k r, lpSphereCellRec cells fAs fBs side otn chTab k = some r →
      f r.1 = f (cells.getD k emptyCell))
    (k : ℕ) (hk : k ≤ cells.length) :
    ((lpSphereRecsPref cells fAs fBs side otn chTab k).map (fun r => f r.1)).flatten.length ≤
      ((cells.map f).take k).flatten.length := by
  induction k with
  | zero => simp [lpSphereRecsPref]
  | succ k ih =>
    have ih := ih (by wr_omega)
    have hk' : k < cells.length := by wr_omega
    have hsucc : ((cells.map f).take (k + 1)).flatten.length =
        ((cells.map f).take k).flatten.length + (f cells[k]).length := by
      rw [glueFlat_take_succ (cells.map f) (by simpa using hk'), List.length_append,
        List.getElem_map]
    rw [lpSphereRecsPref_succ, hsucc]
    cases hr : lpSphereCellRec cells fAs fBs side otn chTab k with
    | none => simp only [Option.toList_none, List.append_nil]; wr_omega
    | some r =>
      have hfr := hf k r hr
      rw [List.getD_eq_getElem _ _ hk'] at hfr
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hfr]
      wr_omega

theorem lpSphereRecsPref_chTab_length (cells : List Cell) (fAs fBs side otn chTab : List ℕ)
    {k : ℕ} (hk : 10 * k ≤ chTab.length) :
    ((lpSphereRecsPref cells fAs fBs side otn chTab k).map (·.2.2)).flatten.length =
      10 * (lpSphereRecsPref cells fAs fBs side otn chTab k).length := by
  induction k with
  | zero => simp [lpSphereRecsPref]
  | succ k ih =>
    have ih := ih (by wr_omega)
    rw [lpSphereRecsPref_succ]
    cases hr : lpSphereCellRec cells fAs fBs side otn chTab k with
    | none => simpa using ih
    | some r =>
      have hrow := (lpSphereCellRec_lists hr).2.2.2
      have hlen : r.2.2.length = 10 := by rw [hrow]; exact lpRemapRow10_length (by wr_omega)
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_nil, ih, hlen]
      wr_omega

/-- Exact correspondence between `lpSphereRecsPref ... cells.length` and the filter-map in
`lpPeelSphereDet`. -/
theorem lpSphereRecsPref_eq_filter_map (cells : List Cell) (fAs fBs side otn chTab : List ℕ)
    (k : ℕ) :
    lpSphereRecsPref cells fAs fBs side otn chTab k =
      ((List.range k).filter fun j =>
        decide (side.getD (fAs.getD j 0) 0 = 1 ∧ side.getD (fBs.getD j 0) 0 = 1)).map fun j =>
          let c := cells.getD j emptyCell
          (Cell.mk c.ports c.verts c.edges (otn.getD (fAs.getD j 0) 0),
           otn.getD (fBs.getD j 0) 0,
           lpRemapRow10 otn chTab j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lpSphereRecsPref_succ, ih, List.range_succ, List.filter_append, List.map_append]
    congr 1
    unfold lpSphereCellRec
    by_cases h : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
    · simp only [h, and_self, decide_true, ↓reduceIte, Option.toList_some,
        List.filter_cons, List.filter_nil, List.map_cons, List.map_nil]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
        List.filter_cons, List.filter_nil, List.map_nil]

private lemma flatten_fixed10_getD {rows : List (List ℕ)} (h10 : ∀ r ∈ rows, r.length = 10)
    {i j : ℕ} (hi : i < rows.length) (hj : j < 10) :
    rows.flatten.getD (10 * i + j) 0 = (rows[i]'hi).getD j 0 := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hr : r.length = 10 := h10 r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, r'.length = 10 := fun r' hr' => h10 r' (List.mem_cons_of_mem r hr')
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by wr_omega)]
    | succ i =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hidx : 10 * (i + 1) + j = r.length + (10 * i + j) := by wr_omega
      rw [hidx, List.getD_append_right _ _ _ _ (by wr_omega), Nat.add_sub_cancel_left]
      exact ih hrs (by simpa using hi)

/-- `lpChordLookup10` on the remapped chord table agrees with `otn.getD (chord k a b) 0` on
every kept cell. -/
theorem lpSphereRecsPref_chord_lookup (cells : List Cell) (fAs fBs side otn chTab : List ℕ)
    (chord : ℕ → ℕ → ℕ → ℕ) (hchLen : 10 * cells.length ≤ chTab.length)
    (hch : ∀ k < cells.length, ∀ a ∈ (cells.getD k emptyCell).ports,
      ∀ b ∈ (cells.getD k emptyCell).ports, lpChordLookup10 chTab k a b = chord k a b) :
    let keptIdx := (List.range cells.length).filter fun j =>
      decide (side.getD (fAs.getD j 0) 0 = 1 ∧ side.getD (fBs.getD j 0) 0 = 1)
    let recs := lpSphereRecsPref cells fAs fBs side otn chTab cells.length
    let chTab' := (recs.map (·.2.2)).flatten
    ∀ k' (hk' : k' < keptIdx.length),
      let k := keptIdx[k']'hk'
      ∀ a ∈ (cells.getD k emptyCell).ports, ∀ b ∈ (cells.getD k emptyCell).ports,
        lpChordLookup10 chTab' k' a b = otn.getD (chord k a b) 0 := by
  intro keptIdx recs chTab' k' hk' k a ha b hb
  have hrecs : recs = keptIdx.map fun j =>
      let c := cells.getD j emptyCell
      (Cell.mk c.ports c.verts c.edges (otn.getD (fAs.getD j 0) 0),
       otn.getD (fBs.getD j 0) 0,
       lpRemapRow10 otn chTab j) :=
    lpSphereRecsPref_eq_filter_map cells fAs fBs side otn chTab cells.length
  have hrows : recs.map (·.2.2) = keptIdx.map (lpRemapRow10 otn chTab) := by
    rw [hrecs, List.map_map]; rfl
  have hk_lt : k < cells.length :=
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hk')).1
  have h10 : ∀ r ∈ keptIdx.map (lpRemapRow10 otn chTab), r.length = 10 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
    have hj_lt : j < cells.length := List.mem_range.mp (List.mem_filter.mp hj).1
    exact lpRemapRow10_length (by wr_omega)
  have hget : ∀ j < 10, chTab'.getD (10 * k' + j) 0 = (lpRemapRow10 otn chTab k).getD j 0 := by
    intro j hj
    show (recs.map (·.2.2)).flatten.getD (10 * k' + j) 0 = _
    rw [hrows, flatten_fixed10_getD h10 (by simpa using hk') hj]
    simp [k]
  rw [lpChordLookup10_remap chTab chTab' (otn.getD · 0) (k := k) (k' := k')
    (fun j hj => by rw [hget j (by wr_omega), lpRemapRow10_getD_lo (by wr_omega) hj])
    (fun j hj1 hj2 => by rw [hget j hj2, lpRemapRow10_getD_hi (by wr_omega) hj1 hj2]),
    hch k hk_lt a ha b hb]

end

/-! ## 1. `lpRemapChordRow`: copy slots `0..3` and remap slots `4..9` via `otn` -/

@[expose] public section

/-- Copy slots `0..3` of row `k` at `pChTab` and remap slots `4..9` through `pOTN` into row `kc`
at `qChTab`. -/
wram_def lpRemapChordRow (copyOff mapSlice : ℕ) (pChTab, k, pOTN, qChTab, kc) {
  u := copyOff(pChTab, 10 * k, qChTab, 10 * kc, 4)
  v := mapSlice(pChTab, 10 * k + 4, 6, pOTN, qChTab, 10 * kc + 4)
  return 0
}

/-- Input of `lpRemapChordRow`. -/
structure RemapChordRowInput where
  chTab : List ℕ
  k : ℕ
  otn : List ℕ
  pref : List ℕ
  kc : ℕ
  mRem : ℕ

/-- Specification of `lpRemapChordRow`. -/
def lpRemapChordRowSpec (w : ℕ) : Spec RemapChordRowInput where
  pre := fun x args =>
    ⨆ (pChTab : ℕ) (pOTN : ℕ) (qChTab : ℕ),
      ⌜args = [pChTab, x.k, pOTN, qChTab, x.kc] ∧
        10 * x.k + 10 ≤ x.chTab.length ∧
        x.pref.length = 10 * x.kc ∧
        10 ≤ x.mRem ∧
        (∀ z ∈ (x.chTab.drop (10 * x.k + 4)).take 6, z < x.otn.length) ∧
        pChTab + x.chTab.length < 2 ^ w ∧
        pOTN + x.otn.length < 2 ^ w ∧
        qChTab + 10 * x.kc + x.mRem < 2 ^ w ∧
        10 * x.k + 10 < 2 ^ w ∧ 10 * x.kc + 10 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pChTab x.chTab *
      Assn.list pOTN x.otn *
      Assn.list qChTab (x.pref ++ List.replicate x.mRem 0)
  post := fun x args ret =>
    ⨆ (pChTab : ℕ) (pOTN : ℕ) (qChTab : ℕ),
      ⌜args = [pChTab, x.k, pOTN, qChTab, x.kc] ∧ ret = 0⌝ *
      Assn.list pChTab x.chTab *
      Assn.list pOTN x.otn *
      Assn.list qChTab ((x.pref ++ lpRemapRow10 x.otn x.chTab x.k) ++
        List.replicate (x.mRem - 10) 0)

/-- Cost of `lpRemapChordRow`: `O(1)`. -/
def lpRemapChordRowCost : ℕ := 560

end

public theorem lpRemapChordRow_meets {w : ℕ} {p : Program} {fn copyOff mapSlice : ℕ}
    (hp : p.procs[fn]? = some (lpRemapChordRow copyOff mapSlice))
    (hcp : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hmp : Meets w p mapSlice ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20)) :
    Meets w p fn ((lpRemapChordRowSpec w).withCost fun _ _ => lpRemapChordRowCost) := by
  sep_enter x with hk hpref hmRem hv hpCh hpOT hqCh hkw hkcw hw
  rcases x with ⟨chTab, k, otn, pref, kc, mRem⟩
  dsimp only [lpRemapChordRowCost] at *
  wr_set lo4 := (chTab.drop (10 * k)).take 4 with hlo4
  wr_set hi6 := ((chTab.drop (10 * k + 4)).take 6).map (otn.getD · 0) with hhi6
  have hlo4L : lo4.length = 4 := by simp [lo4]; wr_omega
  have hhi6L : hi6.length = 6 := by simp [hi6]; wr_omega
  have hdstL : (pref ++ List.replicate mRem 0).length = 10 * kc + mRem := by simp [hpref]
  sep_step from (chTab, 10 * k, 4, pref ++ List.replicate mRem 0, 10 * kc)
  have hmid : (pref ++ List.replicate mRem 0).take (10 * kc) ++ lo4 ++
      (pref ++ List.replicate mRem 0).drop (10 * kc + 4) =
      (pref ++ lo4) ++ List.replicate (mRem - 4) 0 := by
    rw [glue_copy_after_of pref lo4 hpref.symm hlo4L.symm, hlo4L]
  rw [hmid]
  have hmidL : ((pref ++ lo4) ++ List.replicate (mRem - 4) 0).length = 10 * kc + mRem := by
    simp [hpref, hlo4L]; wr_omega
  sep_step from (⟨chTab, 10 * k + 4, 6, otn, (pref ++ lo4) ++ List.replicate (mRem - 4) 0,
    10 * kc + 4⟩ : MapSliceOffInput)
  have hfin : ((pref ++ lo4) ++ List.replicate (mRem - 4) 0).take (10 * kc + 4) ++ hi6 ++
      ((pref ++ lo4) ++ List.replicate (mRem - 4) 0).drop (10 * kc + 4 + 6) =
      (pref ++ lpRemapRow10 otn chTab k) ++ List.replicate (mRem - 10) 0 := by
    rw [glue_copy_after_of (pref ++ lo4) hi6 (by simp [hpref, hlo4L]) hhi6L.symm, hhi6L]
    simp only [lpRemapRow10, lo4, hi6, List.append_assoc, Nat.sub_sub]
  rw [hfin]
  sep_run

/-! ## 2. `lpFilterSphereArrays`: filter the cell arrays of kept cells -/

@[expose] public section

/-- Filter surface cell arrays (`qFA`, `qFB`, `qNp`, `qPF/qPO`, `qVF/qVO`, `qEF/qEO`) for kept
cells (`side[fA] = 1 ∧ side[fB] = 1`), returning the number of kept cells. -/
wram_def lpFilterSphereArrays (copyCsr : ℕ)
    (nc, pFA, pFB, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
     qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO) {
  kc := 0
  tp := 0
  tv := 0
  te := 0
  for i in 0 .. nc {
    fA := mem[pFA + i]
    fB := mem[pFB + i]
    sA := mem[pSide + fA]
    sB := mem[pSide + fB]
    if sA == 1 {
      if sB == 1 {
        fA' := mem[pOTN + fA]
        fB' := mem[pOTN + fB]
        mem[qFA + kc] := fA'
        mem[qFB + kc] := fB'
        np := copyCsr(pPF, pPO, i, qPF, qPO, kc, tp)
        mem[qNp + kc] := np
        tp := tp + np
        nv := copyCsr(pVF, pVO, i, qVF, qVO, kc, tv)
        tv := tv + nv
        ne := copyCsr(pEF, pEO, i, qEF, qEO, kc, te)
        te := te + ne
        kc := kc + 1
      } else {
        kc := kc
      }
    } else {
      kc := kc
    }
  }
  mem[qPO + kc] := tp
  mem[qVO + kc] := tv
  mem[qEO + kc] := te
  return kc
}

/-- Input of `lpFilterSphereArrays`. -/
structure FilterSphereArraysInput where
  cells : List Cell
  faceAs : List ℕ
  faceBs : List ℕ
  side : List ℕ
  otn : List ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ

/-- Specification of `lpFilterSphereArrays`. -/
def lpFilterSphereArraysSpec (w : ℕ) : Spec FilterSphereArraysInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    ⨆ (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pOTN : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (qFA : ℕ) (qFB : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ),
      ⌜args = [nc, pFA, pFB, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
          qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO] ∧
        x.faceAs.length = nc ∧ x.faceBs.length = nc ∧ x.side.length = x.otn.length ∧
        (∀ f ∈ x.faceAs, f < x.otn.length) ∧ (∀ f ∈ x.faceBs, f < x.otn.length) ∧
        ps.flatten.length ≤ x.capP ∧ vs.flatten.length ≤ x.capV ∧ es.flatten.length ≤ x.capE ∧
        pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pSide + x.side.length < 2 ^ w ∧ pOTN + x.otn.length < 2 ^ w ∧
        pPF + x.capP < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + x.capV < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + x.capE < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        qFA + nc < 2 ^ w ∧ qFB + nc < 2 ^ w ∧ qNp + nc < 2 ^ w ∧
        qPF + x.capP < 2 ^ w ∧ qPO + nc + 1 < 2 ^ w ∧
        qVF + x.capV < 2 ^ w ∧ qVO + nc + 1 < 2 ^ w ∧
        qEF + x.capE < 2 ^ w ∧ qEO + nc + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFA x.faceAs * Assn.list pFB x.faceBs *
      Assn.list pSide x.side * Assn.list pOTN x.otn *
      Assn.list pPF (ps.flatten ++ List.replicate (x.capP - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.capV - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.capE - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.free qFA nc * Assn.free qFB nc * Assn.free qNp nc *
      Assn.free qPF x.capP * Assn.free qPO (nc + 1) *
      Assn.free qVF x.capV * Assn.free qVO (nc + 1) *
      Assn.free qEF x.capE * Assn.free qEO (nc + 1)
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let recs := lpSphereRecsPref x.cells x.faceAs x.faceBs x.side x.otn [] nc
    let cells' := recs.map (·.1)
    let fBs' := recs.map (·.2.1)
    let ps' := cells'.map Cell.ports
    let vs' := cells'.map Cell.verts
    let es' := cells'.map Cell.edges
    ⨆ (pFA : ℕ) (pFB : ℕ) (pSide : ℕ) (pOTN : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (qFA : ℕ) (qFB : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ),
      ⌜args = [nc, pFA, pFB, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
          qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO] ∧ ret = cells'.length⌝ *
      Assn.list pFA x.faceAs * Assn.list pFB x.faceBs *
      Assn.list pSide x.side * Assn.list pOTN x.otn *
      Assn.list pPF (ps.flatten ++ List.replicate (x.capP - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.capV - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.capE - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list qFA (cells'.map Cell.face ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qFB (fBs' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qNp (cells'.map (fun c => c.ports.length) ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qPF (ps'.flatten ++ List.replicate (x.capP - ps'.flatten.length) 0) *
      Assn.list qPO (csrListOffs ps' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qVF (vs'.flatten ++ List.replicate (x.capV - vs'.flatten.length) 0) *
      Assn.list qVO (csrListOffs vs' ++ List.replicate (nc - cells'.length) 0) *
      Assn.list qEF (es'.flatten ++ List.replicate (x.capE - es'.flatten.length) 0) *
      Assn.list qEO (csrListOffs es' ++ List.replicate (nc - cells'.length) 0)

/-- Cost of `lpFilterSphereArrays`: linear in `nc` and the three flat cell-list lengths. -/
def lpFilterSphereArraysCost (x : FilterSphereArraysInput) : ℕ :=
  340 * x.cells.length +
    50 * ((x.cells.map Cell.ports).flatten.length +
          (x.cells.map Cell.verts).flatten.length +
          (x.cells.map Cell.edges).flatten.length) + 80

theorem lpSphereRecsPref_cells_chTab_irrel (cells : List Cell) (fAs fBs side otn c1 c2 : List ℕ)
    (k : ℕ) :
    (lpSphereRecsPref cells fAs fBs side otn c1 k).map (·.1) =
      (lpSphereRecsPref cells fAs fBs side otn c2 k).map (·.1) ∧
    (lpSphereRecsPref cells fAs fBs side otn c1 k).map (·.2.1) =
      (lpSphereRecsPref cells fAs fBs side otn c2 k).map (·.2.1) := by
  rw [lpSphereRecsPref_eq_filter_map, lpSphereRecsPref_eq_filter_map]
  constructor <;> (rw [List.map_map, List.map_map]; rfl)

end

set_option maxHeartbeats 4000000 in
public theorem lpFilterSphereArrays_meets {w : ℕ} {p : Program} {fn copyCsr : ℕ}
    (hp : p.procs[fn]? = some (lpFilterSphereArrays copyCsr))
    (hcp : Meets w p copyCsr ((lcCopyCsrItemSpec w).withCost fun x _ =>
      45 * (x.xss.getD x.i []).length + 60)) :
    Meets w p fn ((lpFilterSphereArraysSpec w).withCost fun x _ => lpFilterSphereArraysCost x) := by
  sep_enter x with hfaL hfbL hsdL hfaF hfbF hcpP hcpV hcpE
    hpFA hpFB hpSd hpOT hpPF hpPO hpVF hpVO hpEF hpEO
    hqFA hqFB hqNp hqPF hqPO hqVF hqVO hqEF hqEO hw
  rcases x with ⟨cells, faceAs, faceBs, side, otn, capP, capV, capE⟩
  dsimp only [lpFilterSphereArraysCost] at *
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set vs := cells.map Cell.verts with hvs
  wr_set es := cells.map Cell.edges with hes
  sep_step; sep_step; sep_step; sep_step
  have hoff0 : lcOffsPref [] = [] := List.eq_nil_of_length_eq_zero (lcOffsPref_length [])
  sep_apply (show Assn.free qFA nc = Assn.list qFA (List.replicate nc 0) from rfl)
  sep_apply (show Assn.free qFB nc = Assn.list qFB (List.replicate nc 0) from rfl)
  sep_apply (show Assn.free qNp nc = Assn.list qNp (List.replicate nc 0) from rfl)
  sep_apply (show Assn.free qPF capP = Assn.list qPF (List.replicate capP 0) from rfl)
  sep_apply (show Assn.free qPO (nc + 1) =
    Assn.list qPO (lcOffsPref [] ++ List.replicate (nc + 1) 0) by rw [hoff0, List.nil_append]; rfl)
  sep_apply (show Assn.free qVF capV = Assn.list qVF (List.replicate capV 0) from rfl)
  sep_apply (show Assn.free qVO (nc + 1) =
    Assn.list qVO (lcOffsPref [] ++ List.replicate (nc + 1) 0) by rw [hoff0, List.nil_append]; rfl)
  sep_apply (show Assn.free qEF capE = Assn.list qEF (List.replicate capE 0) from rfl)
  sep_apply (show Assn.free qEO (nc + 1) =
    Assn.list qEO (lcOffsPref [] ++ List.replicate (nc + 1) 0) by rw [hoff0, List.nil_append]; rfl)
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let R := lpSphereRecsPref cells faceAs faceBs side otn [] i
    let O := R.map (·.1)
    let FB := R.map (·.2.1)
    ⟨[nc, pFA, pFB, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
      qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO,
      O.length, (O.map Cell.ports).flatten.length, (O.map Cell.verts).flatten.length,
      (O.map Cell.edges).flatten.length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
     i ≤ nc,
     330 * (nc - i) + 50 * ((ps.flatten.length - (ps.take i).flatten.length) +
       (vs.flatten.length - (vs.take i).flatten.length) +
       (es.flatten.length - (es.take i).flatten.length)) + 25,
     [Assn.list pFA faceAs, Assn.list pFB faceBs,
      Assn.list pSide side, Assn.list pOTN otn,
      Assn.list pPF (ps.flatten ++ List.replicate (capP - ps.flatten.length) 0),
      Assn.list pPO (csrListOffs ps),
      Assn.list pVF (vs.flatten ++ List.replicate (capV - vs.flatten.length) 0),
      Assn.list pVO (csrListOffs vs),
      Assn.list pEF (es.flatten ++ List.replicate (capE - es.flatten.length) 0),
      Assn.list pEO (csrListOffs es),
      Assn.list qFA (O.map Cell.face ++ List.replicate (nc - O.length) 0),
      Assn.list qFB (FB ++ List.replicate (nc - O.length) 0),
      Assn.list qNp (O.map (fun c => c.ports.length) ++ List.replicate (nc - O.length) 0),
      Assn.list qPF ((O.map Cell.ports).flatten ++
        List.replicate (capP - (O.map Cell.ports).flatten.length) 0),
      Assn.list qPO (lcOffsPref (O.map Cell.ports) ++
        List.replicate (nc + 1 - (O.map Cell.ports).length) 0),
      Assn.list qVF ((O.map Cell.verts).flatten ++
        List.replicate (capV - (O.map Cell.verts).flatten.length) 0),
      Assn.list qVO (lcOffsPref (O.map Cell.verts) ++
        List.replicate (nc + 1 - (O.map Cell.verts).length) 0),
      Assn.list qEF ((O.map Cell.edges).flatten ++
        List.replicate (capE - (O.map Cell.edges).flatten.length) 0),
      Assn.list qEO (lcOffsPref (O.map Cell.edges) ++
        List.replicate (nc + 1 - (O.map Cell.edges).length) 0)]⟩)
    with ⟨fA0, fB0, sA0, sB0, fA'0, fB'0, np0, nv0, ne0⟩
  · have hi : i < nc := by wr_omega
    wr_set R := lpSphereRecsPref cells faceAs faceBs side otn [] i with hRdef
    wr_set O := R.map (·.1) with hOdef
    wr_set FB := R.map (·.2.1) with hFBdef
    have hfa_lt : faceAs[i]'(by wr_omega) < otn.length := hfaF _ (List.getElem_mem _)
    have hfb_lt : faceBs[i]'(by wr_omega) < otn.length := hfbF _ (List.getElem_mem _)
    have hRL : R.length ≤ i := lpSphereRecsPref_length_le cells faceAs faceBs side otn [] i
    have hOL : O.length = R.length := by simp [O]
    have hFBL : FB.length = R.length := by simp [FB]
    have hOp : (O.map Cell.ports).flatten.length ≤ (ps.take i).flatten.length := by
      have h := lpSphereRecsPref_flat_le cells faceAs faceBs side otn [] Cell.ports
        (fun _ _ h => (lpSphereCellRec_lists h).1) i hinv
      simpa [O, R, ps, List.map_map, Function.comp_def] using h
    have hOv : (O.map Cell.verts).flatten.length ≤ (vs.take i).flatten.length := by
      have h := lpSphereRecsPref_flat_le cells faceAs faceBs side otn [] Cell.verts
        (fun _ _ h => (lpSphereCellRec_lists h).2.1) i hinv
      simpa [O, R, vs, List.map_map, Function.comp_def] using h
    have hOe : (O.map Cell.edges).flatten.length ≤ (es.take i).flatten.length := by
      have h := lpSphereRecsPref_flat_le cells faceAs faceBs side otn [] Cell.edges
        (fun _ _ h => (lpSphereCellRec_lists h).2.2.1) i hinv
      simpa [O, R, es, List.map_map, Function.comp_def] using h
    have hpS : ((ps.take (i + 1)).flatten).length =
        (ps.take i).flatten.length + cells[i].ports.length := by
      rw [glueFlat_take_succ ps (by simp [ps]; wr_omega), List.length_append]; simp [ps]
    have hvS : ((vs.take (i + 1)).flatten).length =
        (vs.take i).flatten.length + cells[i].verts.length := by
      rw [glueFlat_take_succ vs (by simp [vs]; wr_omega), List.length_append]; simp [vs]
    have heS : ((es.take (i + 1)).flatten).length =
        (es.take i).flatten.length + cells[i].edges.length := by
      rw [glueFlat_take_succ es (by simp [es]; wr_omega), List.length_append]; simp [es]
    have hpL := glueFlat_take_length_le ps (i + 1)
    have hvL := glueFlat_take_length_le vs (i + 1)
    have heL := glueFlat_take_length_le es (i + 1)
    have hgfa : faceAs.getD i 0 = faceAs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgfb : faceBs.getD i 0 = faceBs[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgc : cells.getD i emptyCell = cells[i] := List.getD_eq_getElem _ _ hi
    have hpi : ps.getD i [] = cells[i].ports := by
      rw [List.getD_eq_getElem _ _ (by simp [ps]; wr_omega)]; simp [ps]
    have hvi : vs.getD i [] = cells[i].verts := by
      rw [List.getD_eq_getElem _ _ (by simp [vs]; wr_omega)]; simp [vs]
    have hei : es.getD i [] = cells[i].edges := by
      rw [List.getD_eq_getElem _ _ (by simp [es]; wr_omega)]; simp [es]
    sep_step; sep_step; sep_step; sep_step; sep_step
    · sep_step
      ·   have hsA1 : side.getD (faceAs.getD i 0) 0 = 1 := by
            rw [hgfa, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
          have hsB1 : side.getD (faceBs.getD i 0) 0 = 1 := by
            rw [hgfb, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
          wr_set c' : Cell := ⟨cells[i].ports, cells[i].verts, cells[i].edges,
            otn.getD (faceAs.getD i 0) 0⟩ with hc'
          wr_set fBval := otn.getD (faceBs.getD i 0) 0 with hfBval
          have hsome : lpSphereCellRec cells faceAs faceBs side otn [] i =
              some (c', fBval, lpRemapRow10 otn [] i) := by
            unfold lpSphereCellRec
            simp only [hsA1, hsB1, and_self, decide_true, ↓reduceIte, hgc, c', fBval]
          have hR1 : lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1) =
              R ++ [(c', fBval, lpRemapRow10 otn [] i)] := by
            rw [lpSphereRecsPref_succ, hsome]; rfl
          have hO1 : (lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1) =
              O ++ [c'] := by rw [hR1]; simp [O]
          have hFB1 : (lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.2.1) =
              FB ++ [fBval] := by rw [hR1]; simp [FB]
          have hBp : ((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).map
              Cell.ports = O.map Cell.ports ++ [ps.getD i []] := by rw [hO1, hpi]; simp [c']
          have hBv : ((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).map
              Cell.verts = O.map Cell.verts ++ [vs.getD i []] := by rw [hO1, hvi]; simp [c']
          have hBe : ((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).map
              Cell.edges = O.map Cell.edges ++ [es.getD i []] := by rw [hO1, hei]; simp [c']
          have hOL1 : ((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).length =
              O.length + 1 := by rw [hO1]; simp
          have hTp : (((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).map
              Cell.ports).flatten.length =
              (O.map Cell.ports).flatten.length + (ps.getD i []).length := by rw [hBp]; simp
          have hTv : (((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).map
              Cell.verts).flatten.length =
              (O.map Cell.verts).flatten.length + (vs.getD i []).length := by rw [hBv]; simp
          have hTe : (((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).map
              Cell.edges).flatten.length =
              (O.map Cell.edges).flatten.length + (es.getD i []).length := by rw [hBe]; simp
          have hOpCap : (O.map Cell.ports).flatten.length + (ps.getD i []).length ≤ capP := by
            rw [hpi]; wr_omega
          have hOvCap : (O.map Cell.verts).flatten.length + (vs.getD i []).length ≤ capV := by
            rw [hvi]; wr_omega
          have hOeCap : (O.map Cell.edges).flatten.length + (es.getD i []).length ≤ capE := by
            rw [hei]; wr_omega
          have hpk : (ps.getD i []).length ≤ capP - (O.map Cell.ports).flatten.length := by wr_omega
          have hvk : (vs.getD i []).length ≤ capV - (O.map Cell.verts).flatten.length := by wr_omega
          have hek : (es.getD i []).length ≤ capE - (O.map Cell.edges).flatten.length := by wr_omega
          have hpsL : ps.length = nc := by simp [ps, nc]
          have hvsL : vs.length = nc := by simp [vs, nc]
          have hesL : es.length = nc := by simp [es, nc]
          sep_step
          have hfA'' : fA' = c'.face := by
            rw [hfA', hc']; dsimp only; rw [hgfa, List.getD_eq_getElem _ _ hfa_lt]
          sep_step
          have hfB'' : fB' = fBval := by
            rw [hfB', hfBval, hgfb, List.getD_eq_getElem _ _ hfb_lt]
          sep_step
          rw [glue_set_after (m := nc - O.length) (o := O.length) (O.map Cell.face) _ (by wr_omega)
            (by simp)]
          sep_step
          rw [glue_set_after (m := nc - O.length) (o := O.length) FB _ (by wr_omega) (by wr_omega)]
          sep_step from (⟨ps, List.replicate (capP - ps.flatten.length) 0, i, O.map Cell.ports,
            capP - (O.map Cell.ports).flatten.length, nc + 1 - (O.map Cell.ports).length⟩ :
            CsrItemInput)
          rw [glue_pad_flat_step capP hBp, glue_pad_offs_step (nc + 1) hBp]
          have hnp' : np = c'.ports.length := by rw [hnp, hpi]
          sep_step
          rw [glue_set_after (m := nc - O.length) (o := O.length) (O.map fun c => c.ports.length) _
            (by wr_omega) (by simp)]
          sep_step
          sep_step from (⟨vs, List.replicate (capV - vs.flatten.length) 0, i, O.map Cell.verts,
            capV - (O.map Cell.verts).flatten.length, nc + 1 - (O.map Cell.verts).length⟩ :
            CsrItemInput)
          rw [glue_pad_flat_step capV hBv, glue_pad_offs_step (nc + 1) hBv]
          sep_step
          sep_step from (⟨es, List.replicate (capE - es.flatten.length) 0, i, O.map Cell.edges,
            capE - (O.map Cell.edges).flatten.length, nc + 1 - (O.map Cell.edges).length⟩ :
            CsrItemInput)
          rw [glue_pad_flat_step capE hBe, glue_pad_offs_step (nc + 1) hBe,
            glue_pad_word_step Cell.face nc hO1 hfA'',
            glue_pad_word_step (fun c => c.ports.length) nc hO1 hnp',
            show (FB ++ [fB']) ++ List.replicate (nc - O.length - 1) 0 =
              (lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.2.1) ++
                List.replicate (nc -
                  ((lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1)).map (·.1)).length) 0 by
              rw [hFB1, hfB'', hOL1, Nat.sub_sub]]
          have hpS' : ((ps.take (i + 1)).flatten).length =
              (ps.take i).flatten.length + (ps.getD i []).length := by rw [hpi]; exact hpS
          have hvS' : ((vs.take (i + 1)).flatten).length =
              (vs.take i).flatten.length + (vs.getD i []).length := by rw [hvi]; exact hvS
          have heS' : ((es.take (i + 1)).flatten).length =
              (es.take i).flatten.length + (es.getD i []).length := by rw [hei]; exact heS
          sep_step
          sep_step
      · have hneB : side.getD (faceBs.getD i 0) 0 ≠ 1 := by
          rw [hgfb, List.getD_eq_getElem _ _ (by wr_omega), ← hsB]; wr_omega
        have hnone : lpSphereCellRec cells faceAs faceBs side otn [] i = none := by
          unfold lpSphereCellRec
          rw [ite_eq_right (by intro h; exact hneB (of_decide_eq_true h).2)]
        have hstay : lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1) = R := by
          rw [lpSphereRecsPref_succ, hnone, Option.toList_none, List.append_nil]
        rw [hstay]
        sep_run
    · have hneA : side.getD (faceAs.getD i 0) 0 ≠ 1 := by
        rw [hgfa, List.getD_eq_getElem _ _ (by wr_omega), ← hsA]; wr_omega
      have hnone : lpSphereCellRec cells faceAs faceBs side otn [] i = none := by
        unfold lpSphereCellRec
        rw [ite_eq_right (by intro h; exact hneA (of_decide_eq_true h).1)]
      have hstay : lpSphereRecsPref cells faceAs faceBs side otn [] (i + 1) = R := by
        rw [lpSphereRecsPref_succ, hnone, Option.toList_none, List.append_nil]
      rw [hstay]
      sep_run
  · wr_set R := lpSphereRecsPref cells faceAs faceBs side otn [] nc with hRdef
    wr_set O := R.map (·.1) with hOdef
    have hRL : R.length ≤ nc := lpSphereRecsPref_length_le cells faceAs faceBs side otn [] nc
    have hOL : O.length = R.length := by simp [O]
    have e1 : nc + 1 - (O.map Cell.ports).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have e2 : nc + 1 - (O.map Cell.verts).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have e3 : nc + 1 - (O.map Cell.edges).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have hl1 := lcOffsPref_length (O.map Cell.ports)
    have hl2 := lcOffsPref_length (O.map Cell.verts)
    have hl3 := lcOffsPref_length (O.map Cell.edges)
    simp only [List.length_map] at hl1 hl2 hl3
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.ports).length) (o := O.length)
      (lcOffsPref (O.map Cell.ports)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e1]
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.verts).length) (o := O.length)
      (lcOffsPref (O.map Cell.verts)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e2]
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.edges).length) (o := O.length)
      (lcOffsPref (O.map Cell.edges)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e3]
    have ht1 := glueFlat_take_length_le ps nc
    have ht2 := glueFlat_take_length_le vs nc
    have ht3 := glueFlat_take_length_le es nc
    sep_run

end MinorDecomp
