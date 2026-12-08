/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarChTab
public import MinorDecomp.Nest.BandAlgoGlueAlign
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar sphere peeling (`lpPeelSphere`)

Peels one opening sphere from `rb.M_ref` along the other opening's top trace `Γ_other`, computes
`fOpen`, `fOut`, the filtered and remapped cell arrays and 10-word chord table, the remapped
level traces `Γ_sp`, and `topList`, matching `lpPeelSphereDet` verbatim in linear time.

This file provides:
1. `lpMapSphereTraces`: maps all traces `Γs` through `pOTN` (via `lcMapSliceOff`) and extracts
   `topList` from trace `topIdx` (via `lcFlagLabels`).
2. `lpPeelSphere`: composes `lcPeelCycle`, `lpFilterSphereCells`, and
   `lpMapSphereTraces`, writing `sp.M`, `[sp.M.F, sp.fOpen, sp.fOut, sp.cells.length]`, the cell
   arrays of `sp.cells`, `sp.faceBs`, a remapped 10-word chord table matching `sp.chord`,
   `sp.Γ.flatten`, and `sp.topList`, where `sp = lpPeelSphereDet …`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure helper lemmas for `lpPeelSphere` -/

theorem keptFlagsPrefix_mono (M : Map) (side : List ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (keptFlagsPrefix M side k₁).length ≤ (keptFlagsPrefix M side k₂).length := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by wr_omega
    subst h0; exact le_rfl
  | succ m ih =>
    by_cases h1 : k₁ ≤ m
    · have := ih h1
      by_cases hm : m < M.F
      · rw [keptFlagsPrefix_succ M side hm]
        split_ifs <;> simp <;> wr_omega
      · unfold keptFlagsPrefix at *
        have ht : (List.finRange M.F).take (m + 1) = (List.finRange M.F).take m := by
          rw [List.take_of_length_le (by simp; wr_omega), List.take_of_length_le (by simp; wr_omega)]
        rw [ht]; exact this
    · have : k₁ = m + 1 := by wr_omega
      subst this; exact le_rfl

theorem oldToNewPrefix_getD_lt (M : Map) (side : List ℕ)
    (hpos : 0 < (keptFlagsBySide M side).length) (k : ℕ) :
    ∀ z, (oldToNewPrefix M side k).getD z 0 < (keptFlagsBySide M side).length := by
  induction k with
  | zero =>
    intro z
    by_cases hz : z < M.F
    · simp [oldToNewPrefix, hz, hpos]
    · rw [List.getD_eq_default _ _ (by simp [oldToNewPrefix]; wr_omega)]; exact hpos
  | succ m ih =>
    intro z
    simp only [oldToNewPrefix]
    split_ifs with hm hcond
    · by_cases hz : z = m
      · subst hz
        have hlen := oldToNewPrefix_length M side z
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hm),
          List.getElem_set_self (by rw [List.length_set, hlen]; exact hm)]
        have hsucc := keptFlagsPrefix_succ M side hm
        dsimp only at hsucc
        rw [ite_eq_left hcond] at hsucc
        have hle := keptFlagsPrefix_mono M side (k₁ := z + 1) (k₂ := M.F) (by wr_omega)
        rw [keptFlagsPrefix_full, hsucc, List.length_append, List.length_singleton] at hle
        wr_omega
      · by_cases hzF : z < M.F
        · have hlen := oldToNewPrefix_length M side m
          rw [List.getD_eq_getElem _ _ (by simp [hlen, hzF]),
            List.getElem_set_ne (Ne.symm hz) (by simp [hlen, hzF]),
            ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hzF)]
          exact ih z
        · have hlen := oldToNewPrefix_length M side m
          rw [List.getD_eq_default _ _ (by simp [hlen]; wr_omega)]
          exact hpos
    · exact ih z
    · exact ih z

/-- Every entry of `(lcPeelDet M C f_side).2.2.1` is strictly less than `(lcPeelDet M C f_side).1.F`. -/
theorem lcPeelDet_otn_getD_lt {M : NodeMap} {C : List (Fin M.F)} {f_side : Fin M.F}
    (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.toMap.IsCycle C) :
    ∀ z, (lcPeelDet M C f_side).2.2.1.getD z 0 < (lcPeelDet M C f_side).1.F := by
  have hsideL : (lcSideMaskDet M.toMap C f_side).length = M.F := by simp [lcSideMaskDet]
  have hiff : ∀ z : Fin M.F,
      (lcSideMaskDet M.toMap C f_side).getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z := by
    intro z
    rw [List.getD_eq_getElem _ _ (by rw [hsideL]; exact z.2)]
    simp only [lcSideMaskDet, List.getElem_ofFn, Fin.eta]
    split_ifs with h <;> simp [h]
  obtain ⟨_, hkept_mem⟩ := keptFlagsBySide_spec C f_side (lcSideMaskDet M.toMap C f_side) hiff
  have hC'_side := M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  have hposC : 0 < (M.toMap.alignCycleToSide C f_side).length := by
    rw [Map.alignCycleToSide_length]; exact hC.1
  have h0mem : (M.toMap.alignCycleToSide C f_side).getD 0 f_side ∈
      M.toMap.alignCycleToSide C f_side := by
    rw [List.getD_eq_getElem _ _ hposC]; exact List.getElem_mem hposC
  have ht2_kept : M.t2 ((M.toMap.alignCycleToSide C f_side).getD 0 f_side) ∈
      keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side) := by
    apply (hkept_mem _).mpr; right; rw [hM.1.t2_t2]
    exact (hC'_sfs _ _).mp (hC'_side _ h0mem)
  have hpos : 0 < (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side)).length :=
    List.length_pos_of_mem ht2_kept
  intro z
  have hF : (lcPeelDet M C f_side).1.F =
      (keptFlagsBySide M.toMap (lcSideMaskDet M.toMap C f_side)).length := by
    rfl
  rw [hF]
  exact oldToNewPrefix_getD_lt M.toMap (lcSideMaskDet M.toMap C f_side) hpos M.F z

theorem lpMapTraces_flatten (Γs : List (List ℕ)) (f : ℕ → ℕ) :
    (Γs.map (List.map f)).flatten = Γs.flatten.map f := by
  induction Γs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

/-- Unpacks all geometric fields of `lpPeelSphereDet` (independent of the `hfo` branch). -/
theorem lpPeelSphereDet_fields (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (hout : rb.outer_ref < rb.M_ref.F)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ))
    (Γ_other chTab : List ℕ) :
    let sp := lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other
    let pl := lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other) ⟨rb.outer_ref, hout⟩
    let recs := lpSphereRecsPref rb.surfCells rb.surfFaceAs rb.surfFaceBs pl.2.1 pl.2.2.1 chTab
      rb.surfCells.length
    sp.M = pl.1 ∧
    sp.fOpen = pl.2.2.1.getD fOpenRef 0 ∧
    sp.fOut = pl.2.2.1.getD rb.outer_ref 0 ∧
    sp.cells = recs.map (·.1) ∧
    sp.faceAs = (recs.map (·.1)).map Cell.face ∧
    sp.faceBs = recs.map (·.2.1) ∧
    sp.Γ = Γs.map (fun γ => γ.map fun z => pl.2.2.1.getD z 0) ∧
    sp.topList = (sp.Γ.getD (3 * n + 1) []).map (fun z => sp.M.labN z - 1) := by
  intro sp pl recs
  have hrecs := lpSphereRecsPref_eq_filter_map rb.surfCells rb.surfFaceAs rb.surfFaceBs
    pl.2.1 pl.2.2.1 chTab rb.surfCells.length
  have hcells : recs.map (·.1) =
      (((List.range rb.surfCells.length).filter fun k =>
        decide (pl.2.1.getD (rb.surfFaceAs.getD k 0) 0 = 1 ∧
                pl.2.1.getD (rb.surfFaceBs.getD k 0) 0 = 1)).map fun k =>
          let c := rb.surfCells.getD k emptyCell
          let fA' := pl.2.2.1.getD (rb.surfFaceAs.getD k 0) 0
          let fB' := pl.2.2.1.getD (rb.surfFaceBs.getD k 0) 0
          (Cell.mk c.ports c.verts c.edges fA', fA', fB',
            fun a b => pl.2.2.1.getD (rb.surfChord k a b) 0)).map (·.1) := by
    dsimp only [recs]; rw [hrecs, List.map_map, List.map_map]; rfl
  have hfAs : (recs.map (·.1)).map Cell.face =
      (((List.range rb.surfCells.length).filter fun k =>
        decide (pl.2.1.getD (rb.surfFaceAs.getD k 0) 0 = 1 ∧
                pl.2.1.getD (rb.surfFaceBs.getD k 0) 0 = 1)).map fun k =>
          let c := rb.surfCells.getD k emptyCell
          let fA' := pl.2.2.1.getD (rb.surfFaceAs.getD k 0) 0
          let fB' := pl.2.2.1.getD (rb.surfFaceBs.getD k 0) 0
          (Cell.mk c.ports c.verts c.edges fA', fA', fB',
            fun a b => pl.2.2.1.getD (rb.surfChord k a b) 0)).map (·.2.1) := by
    dsimp only [recs]; rw [hrecs, List.map_map, List.map_map, List.map_map]; rfl
  have hfBs : recs.map (·.2.1) =
      (((List.range rb.surfCells.length).filter fun k =>
        decide (pl.2.1.getD (rb.surfFaceAs.getD k 0) 0 = 1 ∧
                pl.2.1.getD (rb.surfFaceBs.getD k 0) 0 = 1)).map fun k =>
          let c := rb.surfCells.getD k emptyCell
          let fA' := pl.2.2.1.getD (rb.surfFaceAs.getD k 0) 0
          let fB' := pl.2.2.1.getD (rb.surfFaceBs.getD k 0) 0
          (Cell.mk c.ports c.verts c.edges fA', fA', fB',
            fun a b => pl.2.2.1.getD (rb.surfChord k a b) 0)).map (·.2.2.1) := by
    dsimp only [recs]; rw [hrecs, List.map_map, List.map_map]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [sp, lpPeelSphereDet, hout, ↓reduceDIte, pl]; split_ifs <;>
      first | rfl | exact hcells.symm | exact hfAs.symm | exact hfBs.symm)

/-- The remapped 10-word chord table produced by `lpPeelSphere` matches `sp.chord` on all terminals
of every kept cell, directly satisfying `lpPackSphereWordsSpec`. -/
theorem lpPeelSphereDet_chord_lookup (G : Graph) (n : ℕ) (rb : PlanarRefBandDet)
    (hout : rb.outer_ref < rb.M_ref.F)
    (fOpenRef : ℕ) (ports : List ℕ) (Ds : List Cycle) (Γs : List (List ℕ))
    (Γ_other chTab : List ℕ)
    (hchLen : 10 * rb.surfCells.length ≤ chTab.length)
    (hch : ∀ k < rb.surfCells.length, ∀ a ∈ (rb.surfCells.getD k emptyCell).ports,
      ∀ b ∈ (rb.surfCells.getD k emptyCell).ports,
        lpChordLookup10 chTab k a b = rb.surfChord k a b) :
    let sp := lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other
    let pl := lcPeelDet rb.M_ref (lcFlagsFin rb.M_ref Γ_other) ⟨rb.outer_ref, hout⟩
    let recs := lpSphereRecsPref rb.surfCells rb.surfFaceAs rb.surfFaceBs pl.2.1 pl.2.2.1 chTab
      rb.surfCells.length
    let chTab' := (recs.map (·.2.2)).flatten
    ∀ k' < sp.cells.length, ∀ a ∈ (sp.cells.getD k' emptyCell).ports,
      ∀ b ∈ (sp.cells.getD k' emptyCell).ports,
        lpChordLookup10 chTab' k' a b = sp.chord k' a b := by
  intro sp pl recs chTab' k' hk' a ha b hb
  wr_set keptIdx := (List.range rb.surfCells.length).filter fun j =>
    decide (pl.2.1.getD (rb.surfFaceAs.getD j 0) 0 = 1 ∧
            pl.2.1.getD (rb.surfFaceBs.getD j 0) 0 = 1) with hkept
  have hrecs := lpSphereRecsPref_eq_filter_map rb.surfCells rb.surfFaceAs rb.surfFaceBs
    pl.2.1 pl.2.2.1 chTab rb.surfCells.length
  have hsp_cells : sp.cells = recs.map (·.1) :=
    (lpPeelSphereDet_fields G n rb hout fOpenRef ports Ds Γs Γ_other chTab).2.2.2.1
  have hk'_lt : k' < keptIdx.length := by
    rw [hsp_cells] at hk'; dsimp only [recs] at hk'; rw [hrecs] at hk'; simpa [keptIdx] using hk'
  have hports : (sp.cells.getD k' emptyCell).ports =
      (rb.surfCells.getD (keptIdx[k']'hk'_lt) emptyCell).ports := by
    rw [hsp_cells]; dsimp only [recs]
    rw [hrecs, List.map_map, List.getD_eq_getElem _ _ (by simpa [keptIdx] using hk'_lt)]
    simp [keptIdx]
  rw [hports] at ha hb
  have hlk := lpSphereRecsPref_chord_lookup rb.surfCells rb.surfFaceAs rb.surfFaceBs
    pl.2.1 pl.2.2.1 chTab rb.surfChord hchLen hch k' hk'_lt a ha b hb
  have hsp_chord : sp.chord k' a b = pl.2.2.1.getD (rb.surfChord (keptIdx[k']'hk'_lt) a b) 0 := by
    simp only [sp, lpPeelSphereDet, hout, ↓reduceDIte]
    split_ifs
    · dsimp only
      rw [List.getD_eq_getElem _ _ (by simpa [keptIdx] using hk'_lt), List.getElem_map]
    · dsimp only
      rw [List.getD_eq_getElem _ _ (by simpa [keptIdx] using hk'_lt), List.getElem_map]
  rw [hsp_chord]
  exact hlk

end

/-! ## 1. `lpMapSphereTraces`: remap `Γs` via `otn` and extract `topList` -/

@[expose] public section

/-- Map all traces in CSR `(pGF, pGO)` through `pOTN` into `qGF`, and extract `topList` of trace
`topIdx` using `pNLab` into `pTop`. Returns `(Γ_sp.getD topIdx []).length`. -/
wram_def lpMapSphereTraces (mapSlice flagLabels : ℕ)
    (pGF, pGO, gFlatLen, topIdx, pOTN, pNLab, qGF, pTop) {
  u := mapSlice(pGF, 0, gFlatLen, pOTN, qGF, 0)
  lo := mem[pGO + topIdx]
  hi := mem[pGO + (topIdx + 1)]
  v := flagLabels(pNLab, qGF + lo, hi - lo, pTop)
  return hi - lo
}

/-- Input of `lpMapSphereTraces`. -/
structure MapSphereTracesInput where
  M_sp : NodeMap
  otn : List ℕ
  Γs : List (List ℕ)
  topIdx : ℕ

/-- Specification of `lpMapSphereTraces`. -/
def lpMapSphereTracesSpec (w : ℕ) : Spec MapSphereTracesInput where
  pre := fun x args =>
    let Γ_sp := x.Γs.map fun γ => γ.map fun z => x.otn.getD z 0
    ⨆ (pGF : ℕ) (pGO : ℕ) (pOTN : ℕ) (pNLab : ℕ) (qGF : ℕ) (pTop : ℕ),
      ⌜args = [pGF, pGO, x.Γs.flatten.length, x.topIdx, pOTN, pNLab, qGF, pTop] ∧
        x.topIdx < x.Γs.length ∧
        (∀ z ∈ x.Γs.flatten, z < x.otn.length) ∧
        (∀ z ∈ Γ_sp.getD x.topIdx [], z < x.M_sp.F) ∧
        pGF + x.Γs.flatten.length < 2 ^ w ∧
        pGO + x.Γs.length + 1 < 2 ^ w ∧
        pOTN + x.otn.length < 2 ^ w ∧
        pNLab + x.M_sp.F < 2 ^ w ∧
        qGF + x.Γs.flatten.length < 2 ^ w ∧
        pTop + (x.Γs.getD x.topIdx []).length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pGF x.Γs.flatten *
      Assn.list pGO (csrListOffs x.Γs) *
      Assn.list pOTN x.otn *
      Assn.list pNLab (nodeMapLabEnc x.M_sp) *
      Assn.free qGF x.Γs.flatten.length *
      Assn.free pTop (x.Γs.getD x.topIdx []).length
  post := fun x args ret =>
    let Γ_sp := x.Γs.map fun γ => γ.map fun z => x.otn.getD z 0
    ⨆ (pGF : ℕ) (pGO : ℕ) (pOTN : ℕ) (pNLab : ℕ) (qGF : ℕ) (pTop : ℕ),
      ⌜args = [pGF, pGO, x.Γs.flatten.length, x.topIdx, pOTN, pNLab, qGF, pTop] ∧
        ret = (Γ_sp.getD x.topIdx []).length⌝ *
      Assn.list pGF x.Γs.flatten *
      Assn.list pGO (csrListOffs x.Γs) *
      Assn.list pOTN x.otn *
      Assn.list pNLab (nodeMapLabEnc x.M_sp) *
      Assn.list qGF Γ_sp.flatten *
      Assn.list pTop ((Γ_sp.getD x.topIdx []).map fun z => x.M_sp.labN z - 1)

/-- Cost of `lpMapSphereTraces`: linear in `Γs.flatten.length`. -/
def lpMapSphereTracesCost (x : MapSphereTracesInput) : ℕ :=
  50 * x.Γs.flatten.length + 40 * (x.Γs.getD x.topIdx []).length + 80

end

public theorem lpMapSphereTraces_meets {w : ℕ} {p : Program} {fn mapSlice flagLabels : ℕ}
    (hp : p.procs[fn]? = some (lpMapSphereTraces mapSlice flagLabels))
    (hmp : Meets w p mapSlice ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20))
    (hfl : Meets w p flagLabels ((lcFlagLabelsSpec w).withCost fun x _ =>
      lcFlagLabelsCost x.2.2.length)) :
    Meets w p fn ((lpMapSphereTracesSpec w).withCost fun x _ => lpMapSphereTracesCost x) := by
  sep_enter x with htop hGf hGt hpGF hpGO hpOT hpNL hqGF hpTop hw
  rcases x with ⟨M_sp, otn, Γs, topIdx⟩
  dsimp only [lpMapSphereTracesCost] at *
  wr_set Γ_sp := Γs.map fun γ => γ.map fun z => otn.getD z 0 with hGsp
  have hflat : Γ_sp.flatten = Γs.flatten.map (otn.getD · 0) :=
    lpMapTraces_flatten Γs (otn.getD · 0)
  have hflatL : Γ_sp.flatten.length = Γs.flatten.length := by rw [hflat, List.length_map]
  have htop_sp : topIdx < Γ_sp.length := by simp [Γ_sp, htop]
  have htopLen : (Γ_sp.getD topIdx []).length = (Γs.getD topIdx []).length := by
    rw [List.getD_eq_getElem _ _ htop_sp, List.getD_eq_getElem _ _ htop]
    simp [Γ_sp]
  sep_apply (show Assn.free qGF Γs.flatten.length =
    Assn.list qGF (List.replicate Γs.flatten.length 0) from rfl)
  have hGf' : ∀ v ∈ (Γs.flatten.drop 0).take Γs.flatten.length, v < otn.length := by
    rw [List.drop_zero, List.take_length]; exact hGf
  sep_step from (⟨Γs.flatten, 0, Γs.flatten.length, otn,
    List.replicate Γs.flatten.length 0, 0⟩ : MapSliceOffInput)
  have hmapped : (List.replicate Γs.flatten.length 0).take 0 ++
      ((Γs.flatten.drop 0).take Γs.flatten.length).map (otn.getD · 0) ++
      (List.replicate Γs.flatten.length 0).drop (0 + Γs.flatten.length) = Γ_sp.flatten := by
    rw [List.take_zero, List.drop_zero, List.take_length, Nat.zero_add,
      List.drop_of_length_le (by simp), List.nil_append, List.append_nil, hflat]
  rw [hmapped]
  have hoL : (csrListOffs Γs).length = Γs.length + 1 := by simp [csrListOffs]
  have hlo_eq : (csrListOffs Γs)[topIdx]'(by wr_omega) = (Γ_sp.take topIdx).flatten.length := by
    simp only [csrListOffs, List.getElem_ofFn, Γ_sp, ← List.map_take, lpMapTraces_flatten,
      List.length_map]
  have hhi_eq : (csrListOffs Γs)[topIdx + 1]'(by wr_omega) =
      (Γ_sp.take topIdx).flatten.length + (Γ_sp.getD topIdx []).length := by
    simp only [csrListOffs, List.getElem_ofFn]
    rw [glueFlat_take_succ Γs htop, List.length_append, List.getD_eq_getElem _ _ htop_sp]
    simp only [Γ_sp, ← List.map_take, lpMapTraces_flatten, List.length_map, List.getElem_map]
  sep_step
  have hlo' : lo = (Γ_sp.take topIdx).flatten.length := hlo.trans hlo_eq
  subst hlo'
  sep_step
  have hhi' : hi = (Γ_sp.take topIdx).flatten.length + (Γ_sp.getD topIdx []).length :=
    hhi.trans hhi_eq
  subst hhi'
  wr_set Ctop : List (Fin M_sp.F) := lcFlagsFin M_sp (Γ_sp.getD topIdx []) with hCtop
  have hCtop_val : Ctop.map Fin.val = Γ_sp.getD topIdx [] :=
    glue_lcFlagsFin_map_val M_sp (Γ_sp.getD topIdx []) hGt
  have hCtop_len : Ctop.length = (Γ_sp.getD topIdx []).length := by
    rw [← List.length_map (f := Fin.val), hCtop_val]
  have hsplit : Γ_sp.flatten = (Γ_sp.take topIdx).flatten ++ Ctop.map Fin.val ++
      (Γ_sp.drop (topIdx + 1)).flatten := by
    rw [hCtop_val, List.getD_eq_getElem _ _ htop_sp]
    have h1 : Γ_sp = Γ_sp.take topIdx ++ [Γ_sp[topIdx]'htop_sp] ++ Γ_sp.drop (topIdx + 1) := by
      rw [← List.take_succ_eq_append_getElem htop_sp, List.take_append_drop]
    have h2 := congrArg List.flatten h1
    rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h2
    exact h2
  have hle_end : (Γ_sp.take topIdx).flatten.length + Ctop.length ≤ Γs.flatten.length := by
    have := congrArg List.length hsplit
    rw [hflatL, List.length_append, List.length_append, List.length_map] at this
    wr_omega
  sep_apply (show Assn.list qGF Γ_sp.flatten =
      Assn.list qGF (Γ_sp.take topIdx).flatten *
      Assn.list (qGF + (Γ_sp.take topIdx).flatten.length) (Ctop.map Fin.val) *
      Assn.list (qGF + (Γ_sp.take topIdx).flatten.length + (Ctop.map Fin.val).length)
        (Γ_sp.drop (topIdx + 1)).flatten by
    rw [hsplit, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc])
  sep_apply (show Assn.list pNLab (nodeMapLabEnc M_sp) = Assn.list pNLab (tab M_sp.F M_sp.labN)
    from rfl)
  sep_apply (show Assn.free pTop (Γs.getD topIdx []).length = Assn.free pTop Ctop.length by
    rw [hCtop_len, htopLen])
  sep_step from (⟨M_sp, M_sp.F, Ctop⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  have hlabs : Ctop.map (fun z => M_sp.labN z.1 - 1) =
      (Γ_sp.getD topIdx []).map (fun z => M_sp.labN z - 1) := by
    rw [← hCtop_val, List.map_map]; rfl
  rw [hlabs]
  sep_apply (show Assn.list qGF (Γ_sp.take topIdx).flatten *
      Assn.list (qGF + (Γ_sp.take topIdx).flatten.length) (Ctop.map Fin.val) *
      Assn.list (qGF + (Γ_sp.take topIdx).flatten.length + (Ctop.map Fin.val).length)
        (Γ_sp.drop (topIdx + 1)).flatten = Assn.list qGF Γ_sp.flatten by
    rw [hsplit, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc])
  dsimp only [lcFlagLabelsCost]
  sep_run

/-! ## 2. `lpPeelSphere`: peel one opening sphere from `rb.M_ref` -/

@[expose] public section

/-- **`lpPeelSphere`**: peels one opening sphere from `rb.M_ref` along `Γ_other`,
writes `sp.M` to `(pNT0..pNLab)`, `[sp.M.F, sp.fOpen, sp.fOut, sp.cells.length]` to `pMeta`,
the filtered cell arrays and remapped 10-word chord table via `pCellPtrs`, and `sp.Γ.flatten`
plus `sp.topList` via `pTrPtrs`. Returns `sp.M.F`. -/
wram_def lpPeelSphere (peelCycle filterCells mapTraces : ℕ)
    (pMapPtrs, pCellPtrs, pTrPtrs, F, gOthLen, outerRef, fOpenRef, nc, gFlatLen, topIdx) {
  pT0 := mem[pMapPtrs + 0]
  pT1 := mem[pMapPtrs + 1]
  pT2 := mem[pMapPtrs + 2]
  pLab := mem[pMapPtrs + 3]
  pGoth := mem[pMapPtrs + 4]
  pOnC := mem[pMapPtrs + 5]
  pTank := mem[pMapPtrs + 6]
  pCycA := mem[pMapPtrs + 7]
  pKept := mem[pMapPtrs + 8]
  pOTN := mem[pMapPtrs + 9]
  pNT0 := mem[pMapPtrs + 10]
  pNT1 := mem[pMapPtrs + 11]
  pNT2 := mem[pMapPtrs + 12]
  pNLab := mem[pMapPtrs + 13]
  pBdry := mem[pMapPtrs + 14]
  pMeta := mem[pMapPtrs + 15]
  F' := peelCycle(pT0, pT1, pT2, pLab, F, pGoth, gOthLen, outerRef,
    pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry)
  fOpen := mem[pOTN + fOpenRef]
  fOut := mem[pOTN + outerRef]
  kc := filterCells(pCellPtrs, nc, pTank, pOTN)
  pGF := mem[pTrPtrs + 0]
  pGO := mem[pTrPtrs + 1]
  qGF := mem[pTrPtrs + 2]
  pTop := mem[pTrPtrs + 3]
  topLen := mapTraces(pGF, pGO, gFlatLen, topIdx, pOTN, pNLab, qGF, pTop)
  mem[pMeta + 0] := F'
  mem[pMeta + 1] := fOpen
  mem[pMeta + 2] := fOut
  mem[pMeta + 3] := kc
  return F'
}

/-- Input of `lpPeelSphere`, together with the 39 table pointers stored in `pMapPtrs`,
`pCellPtrs`, and `pTrPtrs`, so that `post` speaks of the same tables as `pre`. -/
structure PeelSphereInput where
  G : Graph
  n : ℕ
  rb : PlanarRefBandDet
  hout : rb.outer_ref < rb.M_ref.F
  fOpenRef : ℕ
  ports : List ℕ
  Ds : List Cycle
  Γs : List (List ℕ)
  Γ_other : List ℕ
  chTab : List ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  rTank : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLab : ℕ
  pGoth : ℕ
  pOnC : ℕ
  pTank : ℕ
  pCycA : ℕ
  pKept : ℕ
  pOTN : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pNT2 : ℕ
  pNLab : ℕ
  pBdry : ℕ
  pMeta : ℕ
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
  pGF : ℕ
  pGO : ℕ
  qGF : ℕ
  pTop : ℕ

/-- Specification of `lpPeelSphere`: writes all peeled sphere data of
`sp = lpPeelSphereDet x.G x.n x.rb x.fOpenRef x.ports x.Ds x.Γs x.Γ_other`. All 39 table pointers
stay fixed via `x`. -/
def lpPeelSphereSpec (w : ℕ) : Spec PeelSphereInput where
  pre := fun x args =>
    let M := x.rb.M_ref
    let F := M.F
    let nc := x.rb.surfCells.length
    let ps := x.rb.surfCells.map Cell.ports
    let vs := x.rb.surfCells.map Cell.verts
    let es := x.rb.surfCells.map Cell.edges
    let topIdx := 3 * x.n + 1
    let pT0 := x.pT0; let pT1 := x.pT1; let pT2 := x.pT2; let pLab := x.pLab
    let pGoth := x.pGoth; let pOnC := x.pOnC; let pTank := x.pTank; let pCycA := x.pCycA
    let pKept := x.pKept; let pOTN := x.pOTN; let pNT0 := x.pNT0; let pNT1 := x.pNT1
    let pNT2 := x.pNT2; let pNLab := x.pNLab; let pBdry := x.pBdry; let pMeta := x.pMeta
    let pFA := x.pFA; let pFB := x.pFB; let pPF := x.pPF; let pPO := x.pPO
    let pVF := x.pVF; let pVO := x.pVO; let pEF := x.pEF; let pEO := x.pEO
    let pChTab := x.pChTab
    let qFA := x.qFA; let qFB := x.qFB; let qNp := x.qNp; let qPF := x.qPF
    let qPO := x.qPO; let qVF := x.qVF; let qVO := x.qVO; let qEF := x.qEF
    let qEO := x.qEO; let qChTab := x.qChTab
    let pGF := x.pGF; let pGO := x.pGO; let qGF := x.qGF; let pTop := x.pTop
    ⨆ (pMapPtrs : ℕ) (pCellPtrs : ℕ) (pTrPtrs : ℕ),
      ⌜args = [pMapPtrs, pCellPtrs, pTrPtrs, F, x.Γ_other.length, x.rb.outer_ref, x.fOpenRef,
          nc, x.Γs.flatten.length, topIdx] ∧
        M.IsValid ∧ M.eulerChar = 2 ∧ M.toMap.IsCycle (lcFlagsFin M x.Γ_other) ∧
        (∀ z ∈ x.Γ_other, z < F) ∧
        x.fOpenRef < F ∧ topIdx < x.Γs.length ∧
        (∀ z ∈ x.Γs.flatten, z < F) ∧
        x.rb.surfFaceAs.length = nc ∧ x.rb.surfFaceBs.length = nc ∧
        10 * nc ≤ x.chTab.length ∧
        (∀ f ∈ x.rb.surfFaceAs, f < F) ∧ (∀ f ∈ x.rb.surfFaceBs, f < F) ∧
        (∀ k < nc, ∀ z ∈ (x.chTab.drop (10 * k + 4)).take 6, z < F) ∧
        ps.flatten.length ≤ x.capP ∧ vs.flatten.length ≤ x.capV ∧ es.flatten.length ≤ x.capE ∧
        pMapPtrs + 16 < 2 ^ w ∧ pCellPtrs + 19 < 2 ^ w ∧ pTrPtrs + 4 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pGoth + x.Γ_other.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + x.Γ_other.length < 2 ^ w ∧ pKept + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pBdry + 1 < 2 ^ w ∧ pMeta + 4 < 2 ^ w ∧
        pFA + nc < 2 ^ w ∧ pFB + nc < 2 ^ w ∧
        pPF + x.capP < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + x.capV < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + x.capE < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pChTab + x.chTab.length < 2 ^ w ∧
        qFA + nc < 2 ^ w ∧ qFB + nc < 2 ^ w ∧ qNp + nc < 2 ^ w ∧
        qPF + x.capP < 2 ^ w ∧ qPO + nc + 1 < 2 ^ w ∧
        qVF + x.capV < 2 ^ w ∧ qVO + nc + 1 < 2 ^ w ∧
        qEF + x.capE < 2 ^ w ∧ qEO + nc + 1 < 2 ^ w ∧
        qChTab + 10 * nc < 2 ^ w ∧ 10 * nc + 10 < 2 ^ w ∧
        pGF + x.Γs.flatten.length < 2 ^ w ∧ pGO + x.Γs.length + 1 < 2 ^ w ∧
        qGF + x.Γs.flatten.length < 2 ^ w ∧ pTop + (x.Γs.getD topIdx []).length < 2 ^ w ∧
        4 < 2 ^ w⌝ *
      Assn.list pMapPtrs [pT0, pT1, pT2, pLab, pGoth, pOnC, pTank, pCycA, pKept, pOTN,
        pNT0, pNT1, pNT2, pNLab, pBdry, pMeta] *
      Assn.list pCellPtrs [pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
        qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab] *
      Assn.list pTrPtrs [pGF, pGO, qGF, pTop] *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
      Assn.list pGoth x.Γ_other *
      Assn.free pOnC F * Assn.tank pTank (F + F + x.rTank) *
      Assn.free pCycA x.Γ_other.length * Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pBdry 1 * Assn.free pMeta 4 *
      Assn.list pFA x.rb.surfFaceAs * Assn.list pFB x.rb.surfFaceBs *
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
      Assn.free qChTab (10 * nc) *
      Assn.list pGF x.Γs.flatten * Assn.list pGO (csrListOffs x.Γs) *
      Assn.free qGF x.Γs.flatten.length * Assn.free pTop (x.Γs.getD topIdx []).length
  post := fun x args ret =>
    let M := x.rb.M_ref
    let F := M.F
    let nc := x.rb.surfCells.length
    let ps := x.rb.surfCells.map Cell.ports
    let vs := x.rb.surfCells.map Cell.verts
    let es := x.rb.surfCells.map Cell.edges
    let topIdx := 3 * x.n + 1
    let sp := lpPeelSphereDet x.G x.n x.rb x.fOpenRef x.ports x.Ds x.Γs x.Γ_other
    let pl := lcPeelDet M (lcFlagsFin M x.Γ_other) ⟨x.rb.outer_ref, x.hout⟩
    let recs := lpSphereRecsPref x.rb.surfCells x.rb.surfFaceAs x.rb.surfFaceBs
      pl.2.1 pl.2.2.1 x.chTab nc
    let chTab' := (recs.map (·.2.2)).flatten
    let ps' := sp.cells.map Cell.ports
    let vs' := sp.cells.map Cell.verts
    let es' := sp.cells.map Cell.edges
    let pT0 := x.pT0; let pT1 := x.pT1; let pT2 := x.pT2; let pLab := x.pLab
    let pGoth := x.pGoth; let pOnC := x.pOnC; let pTank := x.pTank; let pCycA := x.pCycA
    let pKept := x.pKept; let pOTN := x.pOTN; let pNT0 := x.pNT0; let pNT1 := x.pNT1
    let pNT2 := x.pNT2; let pNLab := x.pNLab; let pBdry := x.pBdry; let pMeta := x.pMeta
    let pFA := x.pFA; let pFB := x.pFB; let pPF := x.pPF; let pPO := x.pPO
    let pVF := x.pVF; let pVO := x.pVO; let pEF := x.pEF; let pEO := x.pEO
    let pChTab := x.pChTab
    let qFA := x.qFA; let qFB := x.qFB; let qNp := x.qNp; let qPF := x.qPF
    let qPO := x.qPO; let qVF := x.qVF; let qVO := x.qVO; let qEF := x.qEF
    let qEO := x.qEO; let qChTab := x.qChTab
    let pGF := x.pGF; let pGO := x.pGO; let qGF := x.qGF; let pTop := x.pTop
    ⨆ (pMapPtrs : ℕ) (pCellPtrs : ℕ) (pTrPtrs : ℕ),
      ⌜args = [pMapPtrs, pCellPtrs, pTrPtrs, F, x.Γ_other.length, x.rb.outer_ref, x.fOpenRef,
          nc, x.Γs.flatten.length, topIdx] ∧
        ret = sp.M.F⌝ *
      Assn.list pMapPtrs [pT0, pT1, pT2, pLab, pGoth, pOnC, pTank, pCycA, pKept, pOTN,
        pNT0, pNT1, pNT2, pNLab, pBdry, pMeta] *
      Assn.list pCellPtrs [pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
        qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab] *
      Assn.list pTrPtrs [pGF, pGO, qGF, pTop] *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
      Assn.list pGoth x.Γ_other *
      Assn.list pOnC (cycleMarkArray M.toMap (lcFlagsFin M x.Γ_other)) *
      Assn.list pTank pl.2.1 * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) x.rTank *
      Assn.list pCycA ((alignCycleBySideDet M.toMap (lcFlagsFin M x.Γ_other) pl.2.1).map Fin.val) *
      Assn.list pKept ((keptFlagsBySide M.toMap pl.2.1).map Fin.val) *
      Assn.free (pKept + sp.M.F) (F - sp.M.F) *
      Assn.list pOTN pl.2.2.1 *
      Assn.list pNT0 (mapT0Table sp.M.toMap) * Assn.free (pNT0 + sp.M.F) (F - sp.M.F) *
      Assn.list pNT1 (mapT1Table sp.M.toMap) * Assn.free (pNT1 + sp.M.F) (F - sp.M.F) *
      Assn.list pNT2 (mapT2Table sp.M.toMap) * Assn.free (pNT2 + sp.M.F) (F - sp.M.F) *
      Assn.list pNLab (nodeMapLabEnc sp.M) * Assn.free (pNLab + sp.M.F) (F - sp.M.F) *
      Assn.list pBdry [pl.2.2.2] *
      Assn.list pMeta [sp.M.F, sp.fOpen, sp.fOut, sp.cells.length] *
      Assn.list pFA x.rb.surfFaceAs * Assn.list pFB x.rb.surfFaceBs *
      Assn.list pPF (ps.flatten ++ List.replicate (x.capP - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.capV - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.capE - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pChTab x.chTab *
      Assn.list qFA (sp.faceAs ++ List.replicate (nc - sp.cells.length) 0) *
      Assn.list qFB (sp.faceBs ++ List.replicate (nc - sp.cells.length) 0) *
      Assn.list qNp (sp.cells.map (fun c => c.ports.length) ++
        List.replicate (nc - sp.cells.length) 0) *
      Assn.list qPF (ps'.flatten ++ List.replicate (x.capP - ps'.flatten.length) 0) *
      Assn.list qPO (csrListOffs ps' ++ List.replicate (nc - sp.cells.length) 0) *
      Assn.list qVF (vs'.flatten ++ List.replicate (x.capV - vs'.flatten.length) 0) *
      Assn.list qVO (csrListOffs vs' ++ List.replicate (nc - sp.cells.length) 0) *
      Assn.list qEF (es'.flatten ++ List.replicate (x.capE - es'.flatten.length) 0) *
      Assn.list qEO (csrListOffs es' ++ List.replicate (nc - sp.cells.length) 0) *
      Assn.list qChTab (chTab' ++ List.replicate (10 * nc - 10 * sp.cells.length) 0) *
      Assn.list pGF x.Γs.flatten * Assn.list pGO (csrListOffs x.Γs) *
      Assn.list qGF sp.Γ.flatten * Assn.list pTop sp.topList

/-- Cost of `lpPeelSphere`: linear in `M_ref.F`, `|Γ_other|`, `nc`, total cell-list size, and
`|Γs.flatten|`. -/
def lpPeelSphereCost (x : PeelSphereInput) : ℕ :=
  lcPeelCycleCost x.rb.M_ref.F x.Γ_other.length +
    1000 * x.rb.surfCells.length +
    50 * ((x.rb.surfCells.map Cell.ports).flatten.length +
          (x.rb.surfCells.map Cell.verts).flatten.length +
          (x.rb.surfCells.map Cell.edges).flatten.length) +
    50 * x.Γs.flatten.length + 40 * (x.Γs.getD (3 * x.n + 1) []).length + 600

end

private lemma list_set4_eq (a0 a1 a2 a3 : ℕ) :
    ((((List.replicate 4 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3 = [a0, a1, a2, a3] := rfl

set_option maxHeartbeats 2000000 in
/-- **`lpPeelSphere`** meets `lpPeelSphereSpec` in linear time `lpPeelSphereCost`. -/
public theorem lpPeelSphere_meets {w : ℕ} {p : Program}
    {fn peelCycle filterCells mapTraces : ℕ}
    (hp : p.procs[fn]? = some (lpPeelSphere peelCycle filterCells mapTraces))
    (hpeel : Meets w p peelCycle ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length))
    (hfilt : Meets w p filterCells ((lpFilterSphereCellsSpec w).withCost fun x _ =>
      lpFilterSphereCellsCost x))
    (hmap : Meets w p mapTraces ((lpMapSphereTracesSpec w).withCost fun x _ =>
      lpMapSphereTracesCost x)) :
    Meets w p fn ((lpPeelSphereSpec w).withCost fun x _ => lpPeelSphereCost x) := by
  sep_enter x with hM hχ hCyc hGoF hfOp htop hGf hfaL hfbL hchL hfaF hfbF hchF hcpP hcpV hcpE
    hpMP hpCP hpTP hp0 hp1 hp2 hpL hpGo hpOn hpTk hpCA hpKp hpOT hpN0 hpN1 hpN2 hpNL hpBd hpMe
    hpFA hpFB hpPF hpPO hpVF hpVO hpEF hpEO hpCh
    hqFA hqFB hqNp hqPF hqPO hqVF hqVO hqEF hqEO hqCh h10w hpGF hpGO hqGF hpTop hw
  refine se_abstract_post fun Q' hQ => ?_
  rcases x with ⟨G, n, rb, hout, fOpenRef, ports, Ds, Γs, Γ_other, chTab, capP, capV, capE, rTank,
    pT0, pT1, pT2, pLab, pGoth, pOnC, pTank, pCycA, pKept, pOTN,
    pNT0, pNT1, pNT2, pNLab, pBdry, pMeta,
    pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
    qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab,
    pGF, pGO, qGF, pTop⟩
  dsimp only [lpPeelSphereCost] at *
  wr_set M := rb.M_ref with hMdef
  wr_set F := M.F with hFdef
  wr_set nc := rb.surfCells.length with hnc
  wr_set topIdx := 3 * n + 1 with htopIdx
  wr_set C := lcFlagsFin M Γ_other with hCdef
  have hCval : C.map Fin.val = Γ_other := glue_lcFlagsFin_map_val M Γ_other hGoF
  have hClen : C.length = Γ_other.length := glue_lcFlagsFin_length M Γ_other hGoF
  wr_set pl := lcPeelDet M C ⟨rb.outer_ref, hout⟩ with hpl
  wr_set sp := lpPeelSphereDet G n rb fOpenRef ports Ds Γs Γ_other with hsp
  have hfields := lpPeelSphereDet_fields G n rb hout fOpenRef ports Ds Γs Γ_other chTab
  rcases hfields with ⟨hspM, hspfO, hspOut, hspCells, hspFA, hspFB, hspG, hspTop⟩
  have hsideL : (lcPeelDet M C ⟨rb.outer_ref, hout⟩).2.1.length = M.F := by
    simp [lcPeelDet, lcSideMaskDet]
  have hsideL_pl : pl.2.1.length = F := hsideL
  have hotnL : (lcPeelDet M C ⟨rb.outer_ref, hout⟩).2.2.1.length = M.F :=
    oldToNewPrefix_length M.toMap _ M.F
  have hotnL_pl : pl.2.2.1.length = F := hotnL
  have hotnLt : ∀ z, pl.2.2.1.getD z 0 < pl.1.F := lcPeelDet_otn_getD_lt hM hχ hCyc
  have hMspF : pl.1.F ≤ F := by
    show (keptFlagsBySide M.toMap _).length ≤ M.F
    exact le_trans (List.length_filter_le _ _) (by simp)
  -- Phase 1: 16 loads from `pMapPtrs` (index 0) over 2 atoms
  refine se_hide_mask (true :: List.replicate 41 false) fun Hrest hHrest => ?_
  dsimp only [listFilterBy, List.replicate, List.cons_append, List.nil_append] at hHrest ⊢
  iterate 16 sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT0_1 hpT1_1 hpT2_1 hpLab_1 hpGoth_1 hpOnC_1 hpTank_1 hpCycA_1 hpKept_1 hpOTN_1 hpNT0_1 hpNT1_1 hpNT2_1 hpNLab_1 hpBdry_1 hpMeta_1
  subst pT0_1 pT1_1 pT2_1 pLab_1 pGoth_1 pOnC_1 pTank_1 pCycA_1 pKept_1 pOTN_1 pNT0_1 pNT1_1 pNT2_1 pNLab_1 pBdry_1 pMeta_1
  refine se_unpack_idx 1 rfl hHrest ?_; clear hHrest
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 2: Call 1 (`peelCycle`) over 16 atoms
  refine se_hide_mask ([false, false, false] ++ List.replicate 15 true ++ List.replicate 24 false) fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.replicate, List.cons_append, List.nil_append] at hH1 ⊢
  sep_apply (show Assn.list pGoth Γ_other = Assn.list pGoth (C.map Fin.val) by rw [hCval])
  sep_apply (show Assn.free pCycA Γ_other.length = Assn.free pCycA C.length by rw [hClen])
  sep_step from (⟨M, C, ⟨rb.outer_ref, hout⟩, rTank⟩ : PeelMapInput)
  sep_apply (show Assn.list pGoth (C.map Fin.val) = Assn.list pGoth Γ_other by rw [hCval])
  have hF'eq : F' = pl.1.F := by assumption
  subst hF'eq
  -- Hide all 19 completed peelCycle atoms into `HpeelDone`
  refine se_hide_mask
    [true, false, false, false, false, false, false, true,
     false, false, false, false, false, true,
     false, false, false, false, false, false, true, false, false] fun HpeelDone hHpeelDone => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHpeelDone ⊢
  sep_step
  have hfOpen' : fOpen = pl.2.2.1.getD fOpenRef 0 := by
    rw [hfOpen, List.getD_eq_getElem _ _ (by wr_omega)]
  subst hfOpen'
  sep_step
  have hfOut' : fOut = pl.2.2.1.getD rb.outer_ref 0 := by
    rw [hfOut, List.getD_eq_getElem _ _ (by wr_omega)]
  subst hfOut'
  have hfaF_pl : ∀ f ∈ rb.surfFaceAs, f < pl.2.2.1.length := by simpa [hotnL_pl] using hfaF
  have hfbF_pl : ∀ f ∈ rb.surfFaceBs, f < pl.2.2.1.length := by simpa [hotnL_pl] using hfbF
  have hchF_pl : ∀ k < nc, ∀ z ∈ (chTab.drop (10 * k + 4)).take 6, z < pl.2.2.1.length := by
    simpa [hotnL_pl] using hchF
  have hGf_pl : ∀ z ∈ Γs.flatten, z < pl.2.2.1.length := by simpa [hotnL_pl] using hGf
  have hGt_pl : ∀ z ∈ (Γs.map fun γ => γ.map fun z => pl.2.2.1.getD z 0).getD topIdx [],
      z < pl.1.F := by
    intro z hz
    rw [List.getD_eq_getElem _ _ (by simp [htop]), List.getElem_map] at hz
    rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩
    exact hotnLt w0
  refine se_unpack_idx 0 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 3: Call 2 (`filterCells`) over 23 atoms
  refine se_hide_mask
    ([false, true, false, false] ++ List.replicate 19 true ++
     [false, false, false, false, true, true, false, false]) fun HtrMeta hHtrMeta => ?_
  dsimp only [listFilterBy, List.replicate, List.cons_append, List.nil_append] at hHtrMeta ⊢
  sep_step from (⟨rb.surfCells, rb.surfFaceAs, rb.surfFaceBs, pl.2.1, pl.2.2.1, chTab,
    capP, capV, capE, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pChTab,
    qFA, qFB, qNp, qPF, qPO, qVF, qVO, qEF, qEO, qChTab⟩ : FilterSphereCellsInput)
  subst kc
  refine se_hide_mask ([true, false, false, true] ++ List.replicate 19 false) fun HcellsDone hHcellsDone => ?_
  dsimp only [listFilterBy, List.replicate, List.cons_append, List.nil_append] at hHcellsDone ⊢
  refine se_unpack_idx 0 rfl hHtrMeta ?_; clear hHtrMeta
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 4a: 4 loads from `pTrPtrs` over 2 atoms
  refine se_hide_mask
    [false, true, false, false, false, false, false, false, false, false, false] fun HpreTr hHpreTr => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHpreTr ⊢
  iterate 4 sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpGF_1 hpGO_1 hqGF_1 hpTop_1
  subst pGF_1 pGO_1 qGF_1 pTop_1
  refine se_unpack_idx 1 rfl hHpreTr ?_; clear hHpreTr
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 4b: Call 3 (`mapTraces`) over 7 atoms
  refine se_hide_mask
    [false, false, false, true, true, true, true, true, false, true, false] fun Hpm hHpm => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHpm ⊢
  sep_step from (⟨pl.1, pl.2.2.1, Γs, topIdx⟩ : MapSphereTracesInput)
  refine se_hide_mask [true, false, false, false, false, false, false] fun HtrDone hHtrDone => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHtrDone ⊢
  refine se_unpack_idx 0 rfl hHpm ?_; clear hHpm
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Phase 5: 4 stores to `pMeta` over 2 atoms
  refine se_hide_mask [false, false, true, false, false, false] fun Hfin hHfin => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHfin ⊢
  sep_apply (show Assn.free pMeta 4 = Assn.list pMeta (List.replicate 4 0) from rfl)
  sep_step; sep_step; sep_step; sep_step
  rw [list_set4_eq]
  refine se_unpack_idx 1 rfl hHfin ?_; clear hHfin
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_unpack_idx 5 rfl hHtrDone ?_; clear hHtrDone
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_unpack_idx 4 rfl hHcellsDone ?_; clear hHcellsDone
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_unpack_idx 3 rfl hHpeelDone ?_; clear hHpeelDone
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  rw [← hspM, ← hspfO, ← hspOut, ← hspFA, ← hspCells, ← hspFB, ← hspG, ← hspTop]
  dsimp only [lpFilterSphereCellsCost, lpMapSphereTracesCost]
  rw [hClen, hFdef, hQ]
  sep_run

end MinorDecomp
