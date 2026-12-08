/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarEnc
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoPlanarDet
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar chord lookup and ref-words emitter

1. `lpChordLookup10`: exact 10-word chord table lookup matching `lcRefineChordFn` for all pairs
   `(a, b)` including diagonal pairs `a = b` (`lpChordLookup10_refineChordTab`,
   `lpChordLookup10_remap`), and its `O(1)` procedure `lpChordLookup10Proc`.
2. `lpEmitRefRow` and `lpEmitRefWords`: emit `lpRefWords sp k` (`[faceA, faceB]` followed by all
   `|ports|^2` chord flags) in `O(|lpRefWords sp k|)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure definitions and lemmas for `lpChordLookup10` and `lpRefWords` -/

/-- Full 10-word chord table lookup on row `k`, matching `lcRefineChordFn` for all `(a, b)`
including diagonal pairs `a = b`, and commuting with slot-`4..9` flag remapping. -/
@[expose] def lpChordLookup10 (tbl : List ℕ) (k a b : ℕ) : ℕ :=
  let base := 10 * k
  let np := tbl.getD base 0
  let p0 := tbl.getD (base + 1) 0
  let p1 := tbl.getD (base + 2) 0
  let p2 := tbl.getD (base + 3) 0
  if np = 2 then
    if a = p0 then tbl.getD (base + 4) 0 else tbl.getD (base + 5) 0
  else if np = 3 then
    if a = p0 then (if b = p1 then tbl.getD (base + 4) 0 else tbl.getD (base + 9) 0)
    else if a = p1 then (if b = p2 then tbl.getD (base + 6) 0 else tbl.getD (base + 5) 0)
    else if b = p0 then tbl.getD (base + 8) 0 else tbl.getD (base + 7) 0
  else tbl.getD (base + 4) 0

/-- On any non-center cell `k` of `lcRefineChordTabDet`, `lpChordLookup10` equals
`lcRefineChordFn` for all pairs `(a, b)` (for 2-terminal cells, whenever `a ∈ c.ports` and the two
terminals are distinct; for 3-terminal and other cells, unconditionally for all `a, b`). -/
theorem lpChordLookup10_refineChordTab (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center : ℕ)
    {k a b : ℕ} (hk : k < cells.length) (hnc : k ≠ center)
    (h2 : (cells.getD k emptyCell).ports.length = 2 →
      a ∈ (cells.getD k emptyCell).ports ∧ (cells.getD k emptyCell).ports.Nodup) :
    lpChordLookup10 (lcRefineChordTabDet F0 M' cells center) k a b =
      lcRefineChordFn F0 M' cells center k a b := by
  unfold lpChordLookup10 lcRefineChordFn lcCellRefMeta
  dsimp only
  wr_set c := cells.getD k emptyCell
  wr_set base := lcRefineCellBase F0 cells center k
  have hslot : ∀ j < 10, (lcRefineChordTabDet F0 M' cells center).getD (10 * k + j) 0 =
      (lcRefineChordRow M' c false base).getD j 0 := fun j hj => by
    have := lcRefineChordTabDet_slot F0 M' cells center hk hj
    simpa [c, base, hnc] using this
  have hslot0 : (lcRefineChordTabDet F0 M' cells center).getD (10 * k) 0 =
      (lcRefineChordRow M' c false base).getD 0 0 := by
    simpa using hslot 0 (by wr_omega)
  simp only [hslot0, hslot 1 (by wr_omega), hslot 2 (by wr_omega), hslot 3 (by wr_omega),
    hslot 4 (by wr_omega), hslot 5 (by wr_omega), hslot 6 (by wr_omega), hslot 7 (by wr_omega),
    hslot 8 (by wr_omega), hslot 9 (by wr_omega)]
  by_cases hc2 : c.ports.length = 2
  · obtain ⟨ha, hnd⟩ := h2 hc2
    rcases List.length_eq_two.mp hc2 with ⟨p0, p1, hp⟩
    rw [hp] at ha hnd
    have hpne : p0 ≠ p1 := by simpa using hnd
    have hp0 : c.ports.getD 0 0 = p0 := by simp [hp]
    have hp1 : c.ports.getD 1 0 = p1 := by simp [hp]
    have hrow : lcRefineChordRow M' c false base =
        [2, p0, p1, 0, if p0 = M'.labN base - 1 then base else base + 1,
          if p1 = M'.labN base - 1 then base else base + 1, 0, 0, 0, 0] := by
      unfold lcRefineChordRow; simp only [Bool.false_eq_true, ↓reduceIte, hc2, hp0, hp1]
    rw [hrow]; simp only [hc2, ↓reduceIte]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp
    · simp [hpne.symm]
  · by_cases hc3 : c.ports.length = 3
    · have hrow : lcRefineChordRow M' c false base =
          [3, M'.labN (base + 2) - 1, M'.labN (base + 6) - 1, M'.labN (base + 10) - 1,
            base + 2, base + 3, base + 6, base + 7, base + 10, base + 11] := by
        simp [lcRefineChordRow, hc3]
      rw [hrow]; simp [hc3]
    · have hrow : lcRefineChordRow M' c false base =
          [0, 0, 0, 0, c.face, c.face, c.face, c.face, c.face, c.face] := by
        simp [lcRefineChordRow, hc2, hc3]
      rw [hrow]; simp [hc2, hc3]

/-- Remapping slots `4..9` of row `k` of a 10-word chord table by `f` (keeping slots `0..3`
fixed) commutes with `lpChordLookup10` for all `a, b`. -/
theorem lpChordLookup10_remap (tb tb' : List ℕ) (f : ℕ → ℕ) {k k' a b : ℕ}
    (h03 : ∀ j < 4, tb'.getD (10 * k' + j) 0 = tb.getD (10 * k + j) 0)
    (h49 : ∀ j, 4 ≤ j → j < 10 → tb'.getD (10 * k' + j) 0 = f (tb.getD (10 * k + j) 0)) :
    lpChordLookup10 tb' k' a b = f (lpChordLookup10 tb k a b) := by
  unfold lpChordLookup10
  have h0 := h03 0 (by wr_omega); simp only [Nat.add_zero] at h0
  have h1 := h03 1 (by wr_omega)
  have h2 := h03 2 (by wr_omega)
  have h3 := h03 3 (by wr_omega)
  have h4 := h49 4 (by wr_omega) (by wr_omega)
  have h5 := h49 5 (by wr_omega) (by wr_omega)
  have h6 := h49 6 (by wr_omega) (by wr_omega)
  have h7 := h49 7 (by wr_omega) (by wr_omega)
  have h8 := h49 8 (by wr_omega) (by wr_omega)
  have h9 := h49 9 (by wr_omega) (by wr_omega)
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  split_ifs <;> rfl

/-- Length of `lpRefWords sp k` is `2 + ports.length ^ 2`. -/
theorem lpRefWords_length (sp : PlanarSphereDet) (k : ℕ) :
    (lpRefWords sp k).length =
      2 + (sp.cells.getD k emptyCell).ports.length * (sp.cells.getD k emptyCell).ports.length := by
  unfold lpRefWords
  wr_set ps := (sp.cells.getD k emptyCell).ports
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
  have hmap : (ps.map fun a => (ps.map fun b => sp.chord k a b).length) =
      List.replicate ps.length ps.length := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

end

/-! ## 1. `lpChordLookup10Proc`: `O(1)` lookup matching `lpChordLookup10` -/

@[expose] public section

/-- Constant-time lookup matching `lpChordLookup10`. -/
wram_def lpChordLookup10Proc (pChTab, k, a, b) {
  base := 10 * k
  np := mem[pChTab + base]
  p0 := mem[pChTab + (base + 1)]
  p1 := mem[pChTab + (base + 2)]
  if np == 2 {
    if a == p0 {
      r := mem[pChTab + (base + 4)]
      return r
    } else {
      r := mem[pChTab + (base + 5)]
      return r
    }
  } else {
    if np == 3 {
      if a == p0 {
        if b == p1 {
          r := mem[pChTab + (base + 4)]
          return r
        } else {
          r := mem[pChTab + (base + 9)]
          return r
        }
      } else {
        if a == p1 {
          p2 := mem[pChTab + (base + 3)]
          if b == p2 {
            r := mem[pChTab + (base + 6)]
            return r
          } else {
            r := mem[pChTab + (base + 5)]
            return r
          }
        } else {
          if b == p0 {
            r := mem[pChTab + (base + 8)]
            return r
          } else {
            r := mem[pChTab + (base + 7)]
            return r
          }
        }
      }
    } else {
      r := mem[pChTab + (base + 4)]
      return r
    }
  }
}

/-- Specification of `lpChordLookup10Proc`: returns `lpChordLookup10 chTab k a b` in `O(1)`. -/
def lpChordLookup10Spec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (chTab, k, a, b) args =>
    ⨆ (pChTab : ℕ),
      ⌜args = [pChTab, k, a, b] ∧
        10 * k + 10 ≤ chTab.length ∧ pChTab + chTab.length < 2 ^ w ∧
        a < 2 ^ w ∧ b < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pChTab chTab
  post := fun (chTab, k, a, b) args ret =>
    ⨆ (pChTab : ℕ),
      ⌜args = [pChTab, k, a, b] ∧ ret = lpChordLookup10 chTab k a b⌝ *
      Assn.list pChTab chTab

/-- Cost of `lpChordLookup10Proc`: constant `80`. -/
def lpChordLookup10Cost : ℕ := 80

end

set_option maxHeartbeats 4000000 in
public theorem lpChordLookup10Proc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpChordLookup10Proc) :
    Meets w p fn ((lpChordLookup10Spec w).withCost fun _ _ => lpChordLookup10Cost) := by
  sep_enter s with hlen hpCh ha hb h10
  rcases s with ⟨chTab, k, a, b⟩
  dsimp only [lpChordLookup10Cost] at *
  have hget : ∀ j (hj : j < 10), chTab[10 * k + j]'(by wr_omega) = chTab.getD (10 * k + j) 0 :=
    fun j hj => (List.getD_eq_getElem chTab 0 (by wr_omega)).symm
  have hget0 : chTab[10 * k]'(by wr_omega) = chTab.getD (10 * k) 0 :=
    (List.getD_eq_getElem chTab 0 (by wr_omega)).symm
  sep_words
  sep_step
  sep_step; rw [hget0] at hnp; subst np
  sep_step; rw [hget 1 (by wr_omega)] at hp0; subst p0
  sep_step; rw [hget 2 (by wr_omega)] at hp1; subst p1
  sep_step
  · sep_step
    · sep_step; rw [hget 4 (by wr_omega)] at hr; subst r
      have hres : chTab.getD (10 * k + 4) 0 = lpChordLookup10 chTab k a b := by
        unfold lpChordLookup10; dsimp only; split_ifs; rfl
      sep_run
    · sep_step; rw [hget 5 (by wr_omega)] at hr; subst r
      have hres : chTab.getD (10 * k + 5) 0 = lpChordLookup10 chTab k a b := by
        unfold lpChordLookup10; dsimp only; split_ifs; rfl
      sep_run
  · sep_step
    · sep_step
      · sep_step
        · sep_step; rw [hget 4 (by wr_omega)] at hr; subst r
          have hres : chTab.getD (10 * k + 4) 0 = lpChordLookup10 chTab k a b := by
            unfold lpChordLookup10; dsimp only; split_ifs <;> rfl
          sep_run
        · sep_step; rw [hget 9 (by wr_omega)] at hr; subst r
          have hres : chTab.getD (10 * k + 9) 0 = lpChordLookup10 chTab k a b := by
            unfold lpChordLookup10; dsimp only; split_ifs <;> first | rfl | wr_omega
          sep_run
      · sep_step
        · sep_step; rw [hget 3 (by wr_omega)] at hp2; subst p2
          sep_step
          · sep_step; rw [hget 6 (by wr_omega)] at hr; subst r
            have hres : chTab.getD (10 * k + 6) 0 = lpChordLookup10 chTab k a b := by
              unfold lpChordLookup10; dsimp only; split_ifs <;> first | rfl | wr_omega
            sep_run
          · sep_step; rw [hget 5 (by wr_omega)] at hr; subst r
            have hres : chTab.getD (10 * k + 5) 0 = lpChordLookup10 chTab k a b := by
              unfold lpChordLookup10; dsimp only; split_ifs <;> rfl
            sep_run
        · sep_step
          · sep_step; rw [hget 8 (by wr_omega)] at hr; subst r
            have hres : chTab.getD (10 * k + 8) 0 = lpChordLookup10 chTab k a b := by
              unfold lpChordLookup10; dsimp only; split_ifs <;> first | rfl | wr_omega
            sep_run
          · sep_step; rw [hget 7 (by wr_omega)] at hr; subst r
            have hres : chTab.getD (10 * k + 7) 0 = lpChordLookup10 chTab k a b := by
              unfold lpChordLookup10; dsimp only; split_ifs <;> first | rfl | wr_omega
            sep_run
    · sep_step; rw [hget 4 (by wr_omega)] at hr; subst r
      have hres : chTab.getD (10 * k + 4) 0 = lpChordLookup10 chTab k a b := by
        unfold lpChordLookup10; dsimp only; split_ifs <;> first | rfl | wr_omega
      sep_run

/-! ## 2. `lpEmitRefRow` and `lpEmitRefWords`: emit `lpRefWords sp k` -/

@[expose] public section

/-- Write one row `ports.map fun b => lpChordLookup10 chTab k a b` at `pOut`, reading `ports` from
`pPortF[lo .. lo + np)`. -/
wram_def lpEmitRefRow (lookupP : ℕ) (pPortF, lo, np, pChTab, k, a, pOut) {
  for j in 0 .. np {
    b := mem[pPortF + (lo + j)]
    ch := lookupP(pChTab, k, a, b)
    mem[pOut + j] := ch
  }
  return np
}

/-- Input of `lpEmitRefRow`. -/
structure EmitRefRowInput where
  portF : List ℕ
  lo : ℕ
  np : ℕ
  chTab : List ℕ
  k : ℕ
  a : ℕ

/-- Specification of `lpEmitRefRow`. -/
def lpEmitRefRowSpec (w : ℕ) : Spec EmitRefRowInput where
  pre := fun x args =>
    ⨆ (pPortF : ℕ) (pChTab : ℕ) (pOut : ℕ),
      ⌜args = [pPortF, x.lo, x.np, pChTab, x.k, x.a, pOut] ∧
        x.lo + x.np ≤ x.portF.length ∧ 10 * x.k + 10 ≤ x.chTab.length ∧
        pPortF + x.portF.length < 2 ^ w ∧ pChTab + x.chTab.length < 2 ^ w ∧
        pOut + x.np < 2 ^ w ∧ x.a < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pPortF x.portF * Assn.list pChTab x.chTab * Assn.free pOut x.np
  post := fun x args ret =>
    ⨆ (pPortF : ℕ) (pChTab : ℕ) (pOut : ℕ),
      let ps := (x.portF.drop x.lo).take x.np
      ⌜args = [pPortF, x.lo, x.np, pChTab, x.k, x.a, pOut] ∧ ret = x.np⌝ *
      Assn.list pPortF x.portF * Assn.list pChTab x.chTab *
      Assn.list pOut (ps.map fun b => lpChordLookup10 x.chTab x.k x.a b)

/-- Cost of `lpEmitRefRow`: `140 * np + 30`. -/
def lpEmitRefRowCost (np : ℕ) : ℕ := 140 * np + 30

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitRefRow_meets {w : ℕ} {p : Program} {fn lookupP : ℕ}
    (hp : p.procs[fn]? = some (lpEmitRefRow lookupP))
    (hlook : Meets w p lookupP ((lpChordLookup10Spec w).withCost fun _ _ => lpChordLookup10Cost)) :
    Meets w p fn ((lpEmitRefRowSpec w).withCost fun x _ => lpEmitRefRowCost x.np) := by
  sep_enter x with hlo hch hpPF hpCh hpOut ha h10
  rcases x with ⟨portF, lo, np, chTab, k, a⟩
  dsimp only [lpEmitRefRowCost] at *
  wr_set ps := (portF.drop lo).take np with hpsdef
  have hpsL : ps.length = np := by rw [hpsdef, List.length_take, List.length_drop]; wr_omega
  let f : ℕ → ℕ := fun j => if j < np then lpChordLookup10 chTab k a (ps.getD j 0) else 0
  have hfull : glueTabPref np np f = ps.map (fun b => lpChordLookup10 chTab k a b) := by
    rw [glueTabPref_full (hF := le_rfl) (hzero := fun z hz => by simp [f, show ¬ z < np by wr_omega])]
    apply List.ext_getElem (by simp [hpsL])
    intro j hj1 hj2
    have hjlt : j < np := by simpa using hj1
    rw [surf_getElem_tab, List.getElem_map]
    simp only [f, hjlt, ↓reduceIte]
    rw [List.getD_eq_getElem ps 0 (by wr_omega)]
  sep_words
  sep_apply (show Assn.free pOut np = Assn.list pOut (glueTabPref np 0 f) by
    simp [glueTabPref]; rfl)
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[pPortF, lo, np, pChTab, k, a, pOut, j, st.1, st.2],
     j ≤ np, 125 * (np - j) + 20,
     [Assn.list pPortF portF, Assn.list pChTab chTab, Assn.list pOut (glueTabPref np j f)]⟩)
    with ⟨b0, ch0⟩
  · have hj : j < np := by wr_omega
    have hbj : portF[lo + j]'(by wr_omega) = ps.getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [hpsdef]
    have hbw : portF[lo + j]'(by wr_omega) < 2 ^ w :=
      (by assumption : ∀ v ∈ portF, v < 2 ^ w) _ (List.getElem_mem (by wr_omega))
    sep_step
    rw [hbj] at hb hbw
    subst b
    sep_step from (chTab, k, a, ps.getD j 0)
    subst ch
    have hfj : lpChordLookup10 chTab k a (ps.getD j 0) = f j := by simp [f, hj]
    sep_step
    rw [hfj, glueTabPref_set f hj]
    dsimp only [lpChordLookup10Cost]
    wr_omega
  · rw [hfull]; sep_run

@[expose] public section

/-- Write `lpRefWords sp k` at `pOut` and return its length `2 + np * np`. -/
wram_def lpEmitRefWords (emitRow : ℕ) (pPortF, pPortO, pFA, pFB, pChTab, k, pOut) {
  fA := mem[pFA + k]
  fB := mem[pFB + k]
  mem[pOut + 0] := fA
  mem[pOut + 1] := fB
  lo := mem[pPortO + k]
  hi := mem[pPortO + (k + 1)]
  np := hi - lo
  pos := 2
  for i in 0 .. np {
    a := mem[pPortF + (lo + i)]
    u := emitRow(pPortF, lo, np, pChTab, k, a, pOut + pos)
    pos := pos + np
  }
  return pos
}

/-- Input of `lpEmitRefWords`. -/
structure EmitRefWordsInput where
  sp : PlanarSphereDet
  chTab : List ℕ
  k : ℕ

/-- Specification of `lpEmitRefWords`: writes `lpRefWords x.sp x.k` at `pOut` and returns its
length, whenever `lpChordLookup10 x.chTab x.k` agrees with `x.sp.chord x.k` on pairs of terminals of
cell `x.k`. -/
def lpEmitRefWordsSpec (w : ℕ) : Spec EmitRefWordsInput where
  pre := fun x args =>
    ⨆ (pPortF : ℕ) (pPortO : ℕ) (pFA : ℕ) (pFB : ℕ) (pChTab : ℕ) (pOut : ℕ),
      let portsFlat := (x.sp.cells.map Cell.ports).flatten
      let portsOffs := csrListOffs (x.sp.cells.map Cell.ports)
      let c := x.sp.cells.getD x.k emptyCell
      ⌜args = [pPortF, pPortO, pFA, pFB, pChTab, x.k, pOut] ∧
        x.k < x.sp.cells.length ∧
        x.sp.faceAs.length = x.sp.cells.length ∧
        x.sp.faceBs.length = x.sp.cells.length ∧
        10 * x.k + 10 ≤ x.chTab.length ∧
        (∀ a ∈ c.ports, ∀ b ∈ c.ports, lpChordLookup10 x.chTab x.k a b = x.sp.chord x.k a b) ∧
        pPortF + portsFlat.length < 2 ^ w ∧ pPortO + portsOffs.length < 2 ^ w ∧
        pFA + x.sp.faceAs.length < 2 ^ w ∧ pFB + x.sp.faceBs.length < 2 ^ w ∧
        pChTab + x.chTab.length < 2 ^ w ∧ pOut + (lpRefWords x.sp x.k).length < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list pPortF portsFlat * Assn.list pPortO portsOffs *
      Assn.list pFA x.sp.faceAs * Assn.list pFB x.sp.faceBs *
      Assn.list pChTab x.chTab * Assn.free pOut (lpRefWords x.sp x.k).length
  post := fun x args ret =>
    ⨆ (pPortF : ℕ) (pPortO : ℕ) (pFA : ℕ) (pFB : ℕ) (pChTab : ℕ) (pOut : ℕ),
      let portsFlat := (x.sp.cells.map Cell.ports).flatten
      let portsOffs := csrListOffs (x.sp.cells.map Cell.ports)
      ⌜args = [pPortF, pPortO, pFA, pFB, pChTab, x.k, pOut] ∧
        ret = (lpRefWords x.sp x.k).length⌝ *
      Assn.list pPortF portsFlat * Assn.list pPortO portsOffs *
      Assn.list pFA x.sp.faceAs * Assn.list pFB x.sp.faceBs *
      Assn.list pChTab x.chTab * Assn.list pOut (lpRefWords x.sp x.k)

/-- Cost of `lpEmitRefWords`: linear in `(lpRefWords sp k).length = 2 + np^2`. -/
def lpEmitRefWordsCost (sp : PlanarSphereDet) (k : ℕ) : ℕ :=
  280 * (lpRefWords sp k).length + 60

end

private lemma lpEmitRefWords_flatMap_take {α : Type} (l : List α) (f : α → List ℕ) (np : ℕ)
    (hf : ∀ a ∈ l, (f a).length = np) {i : ℕ} (hi : i < l.length) :
    ((l.take (i + 1)).flatMap f) = (l.take i).flatMap f ++ f (l[i]'hi) ∧
    ((l.take i).flatMap f).length = i * np := by
  refine ⟨by rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton],
    ?_⟩
  rw [List.length_flatMap]
  have hmap : ((l.take i).map fun a => (f a).length) = List.replicate i np := by
    apply List.ext_getElem (by simp; wr_omega)
    intro j hj _
    simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
    exact hf _ (List.getElem_mem (by simp at hj; wr_omega))
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma lpEmitRefWords_step_cost (np : ℕ) :
    140 * np + 30 + 35 ≤ 200 * np + 65 := by wr_omega

private lemma lpEmitRefWords_total_cost (np : ℕ) :
    (200 * np + 65) * np + 9 * np + 80 ≤ 280 * (2 + np * np) + 60 := by
  by_cases h0 : np = 0
  · subst h0; wr_omega
  · have h1 : np ≤ np * np := Nat.le_mul_self np
    wr_nlinarith

set_option maxHeartbeats 4000000 in
public theorem lpEmitRefWords_meets {w : ℕ} {p : Program} {fn emitRow : ℕ}
    (hp : p.procs[fn]? = some (lpEmitRefWords emitRow))
    (hrow : Meets w p emitRow ((lpEmitRefRowSpec w).withCost fun x _ => lpEmitRefRowCost x.np)) :
    Meets w p fn ((lpEmitRefWordsSpec w).withCost fun x _ => lpEmitRefWordsCost x.sp x.k) := by
  sep_enter x with hk hFA hFB hch hagree hpPF hpPO hpFA hpFB hpCh hpOut h10
  rcases x with ⟨sp, chTab, k⟩
  dsimp only [lpEmitRefWordsCost] at *
  wr_set portsL := sp.cells.map Cell.ports with hportsLdef
  wr_set portsFlat := portsL.flatten with hpfdef
  wr_set portsOffs := csrListOffs portsL with hpodef
  have hpOL : portsOffs.length = sp.cells.length + 1 := by simp [portsOffs, portsL, csrListOffs]
  have hkPL : k < portsL.length := by simp [portsL, hk]
  have hc_ports : (sp.cells.getD k emptyCell).ports = portsL[k]'hkPL := by
    rw [List.getD_eq_getElem _ _ hk]; simp [portsL]
  wr_set ps := portsL[k]'hkPL with hpsdef
  have hps_eq : (sp.cells.getD k emptyCell).ports = ps := hc_ports
  have hslice := lpCsr_flatten_slice portsL hkPL
  wr_set loV := portsOffs[k]'(by wr_omega) with hlodef
  wr_set hiV := portsOffs[k + 1]'(by wr_omega) with hhidef
  have hlo_le : loV ≤ hiV := hslice.1
  have hhi_le : hiV ≤ portsFlat.length := hslice.2.1
  have hnp_eq : hiV - loV = ps.length := hslice.2.2.1
  have hps_slice : (portsFlat.drop loV).take ps.length = ps := by
    rw [← hnp_eq]; exact hslice.2.2.2
  have hrefL : (lpRefWords sp k).length = 2 + ps.length * ps.length := by
    rw [lpRefWords_length, hps_eq]
  have hfA_eq : sp.faceAs[k]'(by wr_omega) = sp.faceAs.getD k 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hfB_eq : sp.faceBs[k]'(by wr_omega) = sp.faceBs.getD k 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hrowFn : ∀ a ∈ ps, (ps.map fun b => lpChordLookup10 chTab k a b) =
      (ps.map fun b => sp.chord k a b) := fun a ha => by
    apply List.map_congr_left
    intro b hb
    exact hagree a (by rw [hps_eq]; exact ha) b (by rw [hps_eq]; exact hb)
  sep_words
  sep_step; rw [hfA_eq] at hfA; subst fA
  sep_step; rw [hfB_eq] at hfB; subst fB
  sep_apply (show Assn.free pOut (lpRefWords sp k).length =
      Assn.free pOut 2 * Assn.free (pOut + 2) (ps.length * ps.length) by
    rw [hrefL, Assn.free_add'])
  sep_step
  sep_step
  sep_apply (show Assn.list pOut (((List.replicate 2 0).set 0 (sp.faceAs.getD k 0)).set 1
      (sp.faceBs.getD k 0)) =
      Assn.list pOut [sp.faceAs.getD k 0, sp.faceBs.getD k 0] by rfl)
  sep_step
  sep_step; subst hi
  sep_step; rw [hnp_eq] at hnp; subst np
  sep_step
  wr_set rowF : ℕ → List ℕ := fun a => ps.map fun b => sp.chord k a b
  have hrowFL : ∀ a ∈ ps, (rowF a).length = ps.length := fun _ _ => by simp [rowF]
  sep_apply (show Assn.list pOut [sp.faceAs.getD k 0, sp.faceBs.getD k 0] *
      Assn.free (pOut + 2) (ps.length * ps.length) =
      Assn.list pOut ([sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++ (ps.take 0).flatMap rowF) *
      Assn.free (pOut + (2 + 0 * ps.length)) ((ps.length - 0) * ps.length) by
    simp)
  have htot := lpEmitRefWords_total_cost ps.length
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pPortF, pPortO, pFA, pFB, pChTab, k, pOut,
      sp.faceAs.getD k 0, sp.faceBs.getD k 0, loV, hiV, ps.length, 2 + i * ps.length, i, st.1, st.2],
     i ≤ ps.length,
     (200 * ps.length + 65) * (ps.length - i) + 20,
     [Assn.list pPortF portsFlat, Assn.list pPortO portsOffs,
      Assn.list pFA sp.faceAs, Assn.list pFB sp.faceBs, Assn.list pChTab chTab,
      Assn.list pOut ([sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++ (ps.take i).flatMap rowF),
      Assn.free (pOut + (2 + i * ps.length)) ((ps.length - i) * ps.length)]⟩)
    with ⟨a0, u0⟩
  · have hi_lt : i < ps.length := by wr_omega
    have hai : portsFlat[loV + i]'(by wr_omega) = ps[i]'hi_lt := by
      have h1 := congrArg (fun l : List ℕ => l[i]?) hps_slice
      rw [List.getElem?_take_of_lt hi_lt, List.getElem?_drop,
        List.getElem?_eq_getElem (by wr_omega), List.getElem?_eq_getElem hi_lt] at h1
      exact Option.some.inj h1
    have haw : ps[i]'hi_lt < 2 ^ w := by
      rw [← hai]
      exact (by assumption : ∀ v ∈ portsFlat, v < 2 ^ w) _ (List.getElem_mem (by wr_omega))
    have hrem : (ps.length - i) * ps.length = ps.length + (ps.length - (i + 1)) * ps.length := by
      rw [show ps.length - i = 1 + (ps.length - (i + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
    have hmul_le : (i + 1) * ps.length ≤ ps.length * ps.length :=
      Nat.mul_le_mul_right ps.length hi_lt
    have hpos_eq : 2 + i * ps.length + ps.length = 2 + (i + 1) * ps.length := by
      rw [Nat.succ_mul]; wr_omega
    sep_step
    rw [hai] at ha; subst a
    sep_apply (show Assn.free (pOut + (2 + i * ps.length)) ((ps.length - i) * ps.length) =
        Assn.free (pOut + (2 + i * ps.length)) ps.length *
        Assn.free (pOut + (2 + (i + 1) * ps.length)) ((ps.length - (i + 1)) * ps.length) by
      rw [hrem, Assn.free_add', show pOut + (2 + i * ps.length) + ps.length =
        pOut + (2 + (i + 1) * ps.length) by wr_omega])
    sep_step from (⟨portsFlat, loV, ps.length, chTab, k, ps[i]'hi_lt⟩ : EmitRefRowInput)
    obtain ⟨hfm, hfmlen⟩ := lpEmitRefWords_flatMap_take ps rowF ps.length hrowFL hi_lt
    sep_apply (show Assn.list pOut ([sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++ (ps.take i).flatMap rowF) *
        Assn.list (pOut + (2 + i * ps.length))
          (((portsFlat.drop loV).take ps.length).map fun b => lpChordLookup10 chTab k (ps[i]'hi_lt) b) =
        Assn.list pOut ([sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++ (ps.take (i + 1)).flatMap rowF) by
      rw [hps_slice, hrowFn (ps[i]'hi_lt) (List.getElem_mem hi_lt),
        show 2 + i * ps.length = ([sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++ (ps.take i).flatMap rowF).length by
          simp [hfmlen]; wr_omega,
        ← Assn.list_append, List.append_assoc]
      congr 2; exact hfm.symm)
    have hcost_it := lpEmitRefWords_step_cost ps.length
    dsimp only [lpEmitRefRowCost]
    sep_step
  · sep_apply (show Assn.list pOut ([sp.faceAs.getD k 0, sp.faceBs.getD k 0] ++ (ps.take ps.length).flatMap rowF) *
        Assn.free (pOut + (2 + ps.length * ps.length)) ((ps.length - ps.length) * ps.length) =
        Assn.list pOut (lpRefWords sp k) by
      rw [Nat.sub_self, Nat.zero_mul, Assn.free_zero, mul_one, List.take_length]
      unfold lpRefWords; rw [hps_eq])
    sep_run
  · rw [hrefL, Nat.sub_zero]; zify at htot; push_cast; wr_linarith

end MinorDecomp
