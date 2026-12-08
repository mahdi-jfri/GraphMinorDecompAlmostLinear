module

public import MinorDecomp.Wall.L131CollapseMath
public import MinorDecomp.Wall.Lemma131EmitEncode
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf Word-RAM Procedures for the Working-Disk Collapse

Implements and verifies four single-loop deterministic linear-time Word-RAM procedures used by
the working-disk collapse program (`L131CollapseCells`, `L131CollapseAlgo`):

1. `unpackSurfMap`: unpacks `t0, t1, t2, lab` from `SurfaceRendition.encode R` into four flat
   arrays of length `R.map.F` (`O(R.map.F + 1)`).
2. `extractCollCycle`: computes `Γ_coll.map Fin.val` and `Ω_work` from the aligned cycle `C'`,
   `oldToNewTable`, and `nodeMapLabTable` (`O(|C| + 1)`).
3. `emitCollapsedMap`: serializes `(concretePeelMap R.map C' kept).encode` directly from
   `nt0, nt1, nt2, kept` and the raw encoded labels in `R.encode`, supporting both `some v` and
   `none` flag labels (`O(kept.length + 1)`).
4. `copyRawToFree`: copies a raw slice `(src.drop off).take len` into a free output tail
   (`O(len + 1)`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. `unpackSurfMap`: Unpack `t0, t1, t2, lab` from `SurfaceRendition.encode` -/

@[expose] public section

/-- Unpack `t0, t1, t2, lab` from `SurfaceRendition.encode R` at `pR` into four flat arrays of
length `F`, returning `F`. -/
wram_def unpackSurfMap (pR, pT0, pT1, pT2, pLab) {
  F := mem[pR + 0]
  off1 := 1 + F
  off2 := off1 + F
  off3 := off2 + F
  for z in 0 .. F {
    a0 := mem[pR + 1 + z]
    mem[pT0 + z] := a0
    a1 := mem[pR + off1 + z]
    mem[pT1 + z] := a1
    a2 := mem[pR + off2 + z]
    mem[pT2 + z] := a2
    code := mem[pR + off3 + z]
    lv := code - 1
    mem[pLab + z] := lv
  }
  return F
}

def unpackSurfMapSpec (w : ℕ) : Spec SurfaceRendition where
  pre := fun R args =>
    let F := R.map.F
    ⨆ (pR : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [pR, pT0, pT1, pT2, pLab] ∧
        pR + R.encode.length < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w⌝ *
      Assn.list pR R.encode *
      Assn.free pT0 F * Assn.free pT1 F * Assn.free pT2 F * Assn.free pLab F
  post := fun R args ret =>
    let F := R.map.F
    ⨆ (pR : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [pR, pT0, pT1, pT2, pLab] ∧ ret = F⌝ *
      Assn.list pR R.encode *
      Assn.list pT0 (mapT0Table R.map.toMap) * Assn.list pT1 (mapT1Table R.map.toMap) *
      Assn.list pT2 (mapT2Table R.map.toMap) * Assn.list pLab (nodeMapLabTable R.map)

def unpackSurfMapCost (F : ℕ) : ℕ := 140 * F + 60

end

set_option maxHeartbeats 400000 in
public theorem unpackSurfMap_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some unpackSurfMap) :
    Meets w p f ((unpackSurfMapSpec w).withCost fun R _ => unpackSurfMapCost R.map.F) := by
  sep_enter R with hpR hpT0 hpT1 hpT2 hpLab
  dsimp only [unpackSurfMapCost]
  let F := R.map.F
  let D := List.replicate F 0
  have hDlen : D.length = F := List.length_replicate
  obtain ⟨hRlen, hF_get, hmap_get, _⟩ := surfRend_encode_map_getElem R
  have hT0_l : (mapT0Table R.map.toMap).length = F := mapT0Table_length _
  have hT1_l : (mapT1Table R.map.toMap).length = F := mapT1Table_length _
  have hT2_l : (mapT2Table R.map.toMap).length = F := mapT2Table_length _
  have hLab_l : (nodeMapLabTable R.map).length = F := nodeMapLabTable_length _
  let prefT0 (k : ℕ) := (mapT0Table R.map.toMap).take k ++ D.drop k
  let prefT1 (k : ℕ) := (mapT1Table R.map.toMap).take k ++ D.drop k
  let prefT2 (k : ℕ) := (mapT2Table R.map.toMap).take k ++ D.drop k
  let prefLab (k : ℕ) := (nodeMapLabTable R.map).take k ++ D.drop k
  have hf0 : Assn.free pT0 F = Assn.list pT0 (prefT0 0) := by simp [Assn.free, prefT0, D]
  have hf1 : Assn.free pT1 F = Assn.list pT1 (prefT1 0) := by simp [Assn.free, prefT1, D]
  have hf2 : Assn.free pT2 F = Assn.list pT2 (prefT2 0) := by simp [Assn.free, prefT2, D]
  have hfL : Assn.free pLab F = Assn.list pLab (prefLab 0) := by simp [Assn.free, prefLab, D]
  sep_apply hf0; sep_apply hf1; sep_apply hf2; sep_apply hfL
  sep_step; (try subst F_1); rw [hF_get]
  sep_step; try subst off1
  sep_step; try subst off2
  sep_step; try subst off3
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pR, pT0, pT1, pT2, pLab, F, 1 + F, 1 + F + F, 1 + F + F + F, z,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     z ≤ F,
     120 * (F - z) + 15,
     [Assn.list pR R.encode,
      Assn.list pT0 (prefT0 z), Assn.list pT1 (prefT1 z),
      Assn.list pT2 (prefT2 z), Assn.list pLab (prefLab z)]⟩) with st
  · have hz : z < F := by wr_omega
    have hRlen' : 1 + 4 * F ≤ R.encode.length := by dsimp only [F]; wr_omega
    obtain ⟨h0g, h1g, h2g, hLg⟩ := hmap_get ⟨z, hz⟩
    have h0g' : R.encode[z + 1]'(by wr_omega) = (R.map.t0 ⟨z, hz⟩).1 := by
      have : z + 1 = 1 + z := by wr_omega
      simpa only [this] using h0g
    have h1g' : R.encode[F + z + 1]'(by wr_omega) = (R.map.t1 ⟨z, hz⟩).1 := by
      have : F + z + 1 = 1 + F + z := by wr_omega
      simpa only [this] using h1g
    have h2g' : R.encode[F + F + z + 1]'(by wr_omega) = (R.map.t2 ⟨z, hz⟩).1 := by
      have : F + F + z + 1 = 1 + 2 * F + z := by wr_omega
      simpa only [this] using h2g
    have hLg' : R.encode[F + F + F + z + 1]'(by wr_omega) = labCode (R.map.lab ⟨z, hz⟩) := by
      have : F + F + F + z + 1 = 1 + 3 * F + z := by wr_omega
      simpa only [this] using hLg
    have h0l : (prefT0 z).length = F := by simp [prefT0, hT0_l, hDlen]; wr_omega
    have h1l : (prefT1 z).length = F := by simp [prefT1, hT1_l, hDlen]; wr_omega
    have h2l : (prefT2 z).length = F := by simp [prefT2, hT2_l, hDlen]; wr_omega
    have hLl : (prefLab z).length = F := by simp [prefLab, hLab_l, hDlen]; wr_omega
    have hset0 : (prefT0 z).set z (R.map.t0 ⟨z, hz⟩).1 = prefT0 (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT0Table R.map.toMap).take z) (i := z)
        (v := (R.map.t0 ⟨z, hz⟩).1) (by simp [hT0_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show prefT0 z = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hT0_l]; exact hz)]; simp [mapT0Table]
    have hset1 : (prefT1 z).set z (R.map.t1 ⟨z, hz⟩).1 = prefT1 (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT1Table R.map.toMap).take z) (i := z)
        (v := (R.map.t1 ⟨z, hz⟩).1) (by simp [hT1_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show prefT1 z = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hT1_l]; exact hz)]; simp [mapT1Table]
    have hset2 : (prefT2 z).set z (R.map.t2 ⟨z, hz⟩).1 = prefT2 (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT2Table R.map.toMap).take z) (i := z)
        (v := (R.map.t2 ⟨z, hz⟩).1) (by simp [hT2_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show prefT2 z = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hT2_l]; exact hz)]; simp [mapT2Table]
    have hsetL : (prefLab z).set z (labCode (R.map.lab ⟨z, hz⟩) - 1) = prefLab (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (nodeMapLabTable R.map).take z) (i := z)
        (v := labCode (R.map.lab ⟨z, hz⟩) - 1) (by simp [hLab_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show prefLab z = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hLab_l]; exact hz)]
      simp [nodeMapLabTable, labCode_sub_one]
    sep_step; (try subst a0); rw [h0g']
    sep_step; rw [hset0]
    sep_step; (try subst a1); rw [h1g']
    sep_step; rw [hset1]
    sep_step; (try subst a2); rw [h2g']
    sep_step; rw [hset2]
    sep_step; (try subst code); rw [hLg']
    sep_step; try subst lv
    sep_step
  · have hfin0 : prefT0 F = mapT0Table R.map.toMap := by simp [prefT0, hT0_l, D]
    have hfin1 : prefT1 F = mapT1Table R.map.toMap := by simp [prefT1, hT1_l, D]
    have hfin2 : prefT2 F = mapT2Table R.map.toMap := by simp [prefT2, hT2_l, D]
    have hfinL : prefLab F = nodeMapLabTable R.map := by simp [prefLab, hLab_l, D]
    rw [hfin0, hfin1, hfin2, hfinL]
    sep_step

/-! ## 2. `extractCollCycle`: Build `Γ_coll.map Fin.val` and `Ω_work` in `O(|C| + 1)` -/

@[expose] public section

/-- Map each flag of the aligned cycle `C'` through `oldToNew` (producing `Γ_coll.map Fin.val`)
and through `lab` (producing `Ω_work`). -/
wram_def extractCollCycle (pCycA, len, pOTN, pLab, pOutCyc, pOm) {
  for i in 0 .. len {
    c := mem[pCycA + i]
    cn := mem[pOTN + c]
    mem[pOutCyc + i] := cn
    v := mem[pLab + c]
    mem[pOm + i] := v
  }
  return 0
}

structure ExtractCycleInput where
  M : NodeMap
  C : List (Fin M.F)
  f_ext : Fin M.F
  side : List ℕ

def extractCollCycleSpec (w : ℕ) : Spec ExtractCycleInput where
  pre := fun s args =>
    let C' := s.M.toMap.alignCycleToSide s.C s.f_ext
    ⨆ (pCycA : ℕ) (pOTN : ℕ) (pLab : ℕ) (pOutCyc : ℕ) (pOm : ℕ),
      ⌜args = [pCycA, s.C.length, pOTN, pLab, pOutCyc, pOm] ∧
        s.M.IsValid ∧ (∀ c ∈ s.C, ∃ v, s.M.lab c = some v) ∧
        pCycA + s.C.length < 2 ^ w ∧ pOTN + s.M.F < 2 ^ w ∧ pLab + s.M.F < 2 ^ w ∧
        pOutCyc + s.C.length < 2 ^ w ∧ pOm + s.C.length < 2 ^ w⌝ *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pOTN (oldToNewTable s.M.toMap s.side) *
      Assn.list pLab (nodeMapLabTable s.M) *
      Assn.free pOutCyc s.C.length * Assn.free pOm s.C.length
  post := fun s args ret =>
    let C' := s.M.toMap.alignCycleToSide s.C s.f_ext
    ⨆ (pCycA : ℕ) (pOTN : ℕ) (pLab : ℕ) (pOutCyc : ℕ) (pOm : ℕ),
      ⌜args = [pCycA, s.C.length, pOTN, pLab, pOutCyc, pOm] ∧ ret = 0⌝ *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pOTN (oldToNewTable s.M.toMap s.side) *
      Assn.list pLab (nodeMapLabTable s.M) *
      Assn.list pOutCyc (l131CollCycleVals s.M.toMap s.C s.f_ext s.side) *
      Assn.list pOm (s.C.filterMap s.M.lab)

def extractCollCycleCost (len : ℕ) : ℕ := 95 * len + 30

end

private lemma filterMap_lab_length_p {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) : (l.filterMap M.lab).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a List.mem_cons_self
    simp only [List.filterMap_cons, hv, List.length_cons]
    exact congrArg (· + 1) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

private lemma filterMap_lab_getElem_p {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) (i : ℕ) (hi : i < l.length) :
    M.lab (l[i]'hi) = some ((l.filterMap M.lab)[i]'(by rw [filterMap_lab_length_p l hl]; exact hi)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a List.mem_cons_self
    cases i with
    | zero => simp [hv]
    | succ k =>
      simp only [List.getElem_cons_succ, List.filterMap_cons, hv]
      exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) k (Nat.lt_of_succ_lt_succ hi)

public theorem extractCollCycle_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some extractCollCycle) :
    Meets w p f ((extractCollCycleSpec w).withCost fun s _ => extractCollCycleCost s.C.length) := by
  sep_enter s with hMv hlab hpCycA hpOTN hpLab hpOutCyc hpOm
  rcases s with ⟨M, C, f_ext, side⟩
  dsimp only [extractCollCycleCost] at *
  let C' := M.toMap.alignCycleToSide C f_ext
  let otn := oldToNewTable M.toMap side
  let cycVals := l131CollCycleVals M.toMap C f_ext side
  let Ω := C.filterMap M.lab
  let D := List.replicate C.length 0
  have hDlen : D.length = C.length := List.length_replicate
  have hC'_len : C'.length = C.length := Map.alignCycleToSide_length M.toMap C f_ext
  have hotn_l : otn.length = M.F := oldToNewPrefix_length M.toMap side M.F
  have hLab_l : (nodeMapLabTable M).length = M.F := nodeMapLabTable_length M
  have hcv_l : cycVals.length = C.length := by simp [cycVals, l131CollCycleVals, hC'_len, C']
  have hΩ_l : Ω.length = C.length := filterMap_lab_length_p C hlab
  let prefC (k : ℕ) := cycVals.take k ++ D.drop k
  let prefOm (k : ℕ) := Ω.take k ++ D.drop k
  have hfC : Assn.free pOutCyc C.length = Assn.list pOutCyc (prefC 0) := by simp [Assn.free, prefC, D]
  have hfOm : Assn.free pOm C.length = Assn.list pOm (prefOm 0) := by simp [Assn.free, prefOm, D]
  sep_apply hfC; sep_apply hfOm
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pCycA, C.length, pOTN, pLab, pOutCyc, pOm, i, st.1, st.2.1, st.2.2],
     i ≤ C.length,
     80 * (C.length - i) + 12,
     [Assn.list pCycA (C'.map Fin.val), Assn.list pOTN otn, Assn.list pLab (nodeMapLabTable M),
      Assn.list pOutCyc (prefC i), Assn.list pOm (prefOm i)]⟩) with st
  · have hi : i < C.length := by wr_omega
    have hi' : i < C'.length := hC'_len.symm ▸ hi
    let ci := C'[i]'hi'
    have hci_lt : ci.1 < M.F := ci.2
    have hCi_g : (C'.map Fin.val)[i]'(by simp [hi']) = ci.1 := by simp [ci]
    have hotn_g : otn[ci.1]'(by rw [hotn_l]; exact hci_lt) = otn.getD ci.1 0 :=
      (List.getD_eq_getElem _ _ (by rw [hotn_l]; exact hci_lt)).symm
    have hLab_g : (nodeMapLabTable M)[ci.1]'(by rw [hLab_l]; exact hci_lt) = Ω[i]'(hΩ_l.symm ▸ hi) := by
      simp only [nodeMapLabTable, List.getElem_map, List.getElem_finRange]
      have hl1 := M.alignCycleToSide_lab hMv C f_ext i hi'
      have hl2 := filterMap_lab_getElem_p C hlab i hi
      change (M.lab ci).getD 0 = _
      rw [show ci = C'[i]'hi' from rfl, hl1, hl2]; rfl
    have hpc_l : (prefC i).length = C.length := by simp [prefC, hcv_l, hDlen]; wr_omega
    have hpo_l : (prefOm i).length = C.length := by simp [prefOm, hΩ_l, hDlen]; wr_omega
    have hsetC : (prefC i).set i (otn.getD ci.1 0) = prefC (i + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := cycVals.take i) (i := i)
        (v := otn.getD ci.1 0) (by simp [hcv_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show prefC i = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hcv_l]; exact hi)]
      simp [cycVals, l131CollCycleVals, ci, C', otn]
    have hsetOm : (prefOm i).set i (Ω[i]'(hΩ_l.symm ▸ hi)) = prefOm (i + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := Ω.take i) (i := i)
        (v := Ω[i]'(hΩ_l.symm ▸ hi)) (by simp [hΩ_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show prefOm i = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hΩ_l]; exact hi)]
    sep_step; (try subst c); rw [hCi_g]
    sep_step; (try subst cn); rw [hotn_g]
    sep_step; rw [hsetC]
    sep_step; (try subst v); rw [hLab_g]
    sep_step
  · have hfinC : prefC C.length = cycVals := by simp [prefC, hcv_l, D]
    have hfinOm : prefOm C.length = Ω := by simp [prefOm, hΩ_l, D]
    rw [hfinC, hfinOm]
    sep_step

/-! ## 3. `emitCollapsedMap`: Emit `(concretePeelMap R.map C' kept).encode` -/

@[expose] public section

/-- Write `(concretePeelMap R.map C' kept).encode` at `pOut`, copying raw encoded labels
`labCode (R.map.lab z)` directly from `R.encode` so both `some v` and `none` labels are exact.
Returns `1 + 4 * kept.length`. -/
wram_def emitCollapsedMap (pR, F, pNT0, pNT1, pNT2, pKept, F', pOut) {
  mem[pOut + 0] := F'
  b1 := 1 + F'
  b2 := b1 + F'
  b3 := b2 + F'
  labOff := 1 + F
  labOff := labOff + F
  labOff := labOff + F
  for x in 0 .. F' {
    a0 := mem[pNT0 + x]; mem[pOut + 1 + x] := a0
    a1 := mem[pNT1 + x]; mem[pOut + b1 + x] := a1
    a2 := mem[pNT2 + x]; mem[pOut + b2 + x] := a2
    z := mem[pKept + x]
    lc := mem[pR + labOff + z]
    mem[pOut + b3 + x] := lc
  }
  res := b3 + F'
  return res
}

structure EmitCollMapInput where
  R : SurfaceRendition
  C' : List (Fin R.map.F)
  kept : List (Fin R.map.F)
  rem : ℕ

def emitCollapsedMapSpec (w : ℕ) : Spec EmitCollMapInput where
  pre := fun s args =>
    let F := s.R.map.F
    let F' := s.kept.length
    let M' := concretePeelMap s.R.map s.C' s.kept
    ⨆ (pR : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pKept : ℕ) (pOut : ℕ),
      ⌜args = [pR, F, pNT0, pNT1, pNT2, pKept, F', pOut] ∧
        1 + 4 * F' ≤ s.rem ∧
        pR + s.R.encode.length < 2 ^ w ∧
        pNT0 + F' < 2 ^ w ∧ pNT1 + F' < 2 ^ w ∧ pNT2 + F' < 2 ^ w ∧ pKept + F' < 2 ^ w ∧
        pOut + s.rem < 2 ^ w⌝ *
      Assn.list pR s.R.encode *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.list pNT1 (mapT1Table M'.toMap) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.list pKept (s.kept.map Fin.val) *
      Assn.free pOut s.rem
  post := fun s args ret =>
    let F := s.R.map.F
    let F' := s.kept.length
    let M' := concretePeelMap s.R.map s.C' s.kept
    ⨆ (pR : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pKept : ℕ) (pOut : ℕ),
      ⌜args = [pR, F, pNT0, pNT1, pNT2, pKept, F', pOut] ∧ ret = 1 + 4 * F'⌝ *
      Assn.list pR s.R.encode *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.list pNT1 (mapT1Table M'.toMap) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.list pKept (s.kept.map Fin.val) *
      Assn.list pOut M'.encode * Assn.free (pOut + (1 + 4 * F')) (s.rem - (1 + 4 * F'))

def emitCollapsedMapCost (F' : ℕ) : ℕ := 170 * F' + 80

end

private lemma free_split_collMap (pOut F' rem : ℕ) (hrem : 1 + 4 * F' ≤ rem) :
    let D := List.replicate F' 0
    Assn.free pOut rem =
      (pOut ↦ 0) * Assn.list (pOut + 1) D * Assn.list (pOut + (1 + F')) D *
      Assn.list (pOut + (1 + F' + F')) D * Assn.list (pOut + (1 + F' + F' + F')) D *
      Assn.free (pOut + (1 + 4 * F')) (rem - (1 + 4 * F')) := by
  intro D
  have h1 := Assn.free_add' pOut 1 (rem - 1)
  rw [show 1 + (rem - 1) = rem by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
  have h2 := Assn.free_add (pOut + 1) F' (rem - (1 + F'))
  rw [show F' + (rem - (1 + F')) = rem - 1 by wr_omega] at h2
  have h3 := Assn.free_add (pOut + (1 + F')) F' (rem - (1 + 2 * F'))
  rw [show F' + (rem - (1 + 2 * F')) = rem - (1 + F') by wr_omega] at h3
  have h4 := Assn.free_add (pOut + (1 + F' + F')) F' (rem - (1 + 3 * F'))
  rw [show F' + (rem - (1 + 3 * F')) = rem - (1 + 2 * F') by wr_omega] at h4
  have h5 := Assn.free_add (pOut + (1 + F' + F' + F')) F' (rem - (1 + 4 * F'))
  rw [show F' + (rem - (1 + 4 * F')) = rem - (1 + 3 * F') by wr_omega] at h5
  rw [h1, h2, show pOut + 1 + F' = pOut + (1 + F') by wr_omega, h3,
      show pOut + (1 + F') + F' = pOut + (1 + F' + F') by wr_omega, h4,
      show pOut + (1 + F' + F') + F' = pOut + (1 + F' + F' + F') by wr_omega, h5,
      show pOut + (1 + F' + F' + F') + F' = pOut + (1 + 4 * F') by wr_omega]
  simp only [D, mul_assoc]

public theorem emitCollapsedMap_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitCollapsedMap) :
    Meets w p f ((emitCollapsedMapSpec w).withCost fun s _ => emitCollapsedMapCost s.kept.length) := by
  sep_enter s with hrem hpR hpNT0 hpNT1 hpNT2 hpKept hpOut
  rcases s with ⟨R, C', kept, rem⟩
  dsimp only [emitCollapsedMapCost] at *
  let F := R.map.F
  let F' := kept.length
  let M' := concretePeelMap R.map C' kept
  let D := List.replicate F' 0
  have hDlen : D.length = F' := List.length_replicate
  obtain ⟨hRlen, _, hmap_get, _⟩ := surfRend_encode_map_getElem R
  have hT0_l : (mapT0Table M'.toMap).length = F' := mapT0Table_length _
  have hT1_l : (mapT1Table M'.toMap).length = F' := mapT1Table_length _
  have hT2_l : (mapT2Table M'.toMap).length = F' := mapT2Table_length _
  let labCodes := kept.map fun z => labCode (R.map.lab z)
  have hLC_l : labCodes.length = F' := List.length_map _
  sep_apply free_split_collMap pOut F' rem hrem
  sep_step -- mem[pOut + 0] := F'
  sep_step; try subst b1
  sep_step; try subst b2
  sep_step; try subst b3
  sep_step; try subst labOff
  sep_step; try subst labOff
  sep_step; try subst labOff
  let t0P (k : ℕ) := (mapT0Table M'.toMap).take k ++ D.drop k
  let t1P (k : ℕ) := (mapT1Table M'.toMap).take k ++ D.drop k
  let t2P (k : ℕ) := (mapT2Table M'.toMap).take k ++ D.drop k
  let lcP (k : ℕ) := labCodes.take k ++ D.drop k
  have hinit0 : Assn.list (pOut + 1) D = Assn.list (pOut + 1) (t0P 0) := by simp [t0P]
  have hinit1 : Assn.list (pOut + (1 + F')) D = Assn.list (pOut + (1 + F')) (t1P 0) := by simp [t1P]
  have hinit2 : Assn.list (pOut + (1 + F' + F')) D = Assn.list (pOut + (1 + F' + F')) (t2P 0) := by simp [t2P]
  have hinit3 : Assn.list (pOut + (1 + F' + F' + F')) D = Assn.list (pOut + (1 + F' + F' + F')) (lcP 0) := by simp [lcP]
  sep_apply hinit0; sep_apply hinit1; sep_apply hinit2; sep_apply hinit3
  sep_for (fun x (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pR, F, pNT0, pNT1, pNT2, pKept, F', pOut, 1 + F', 1 + F' + F', 1 + F' + F' + F',
      1 + F + F + F, x, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
     x ≤ F',
     145 * (F' - x) + 18,
     [Assn.list pR R.encode,
      Assn.list pNT0 (mapT0Table M'.toMap), Assn.list pNT1 (mapT1Table M'.toMap),
      Assn.list pNT2 (mapT2Table M'.toMap), Assn.list pKept (kept.map Fin.val),
      (pOut ↦ F'),
      Assn.list (pOut + 1) (t0P x),
      Assn.list (pOut + (1 + F')) (t1P x),
      Assn.list (pOut + (1 + F' + F')) (t2P x),
      Assn.list (pOut + (1 + F' + F' + F')) (lcP x),
      Assn.free (pOut + (1 + 4 * F')) (rem - (1 + 4 * F'))]⟩) with st
  · have hx : x < F' := by wr_omega
    let zx := kept[x]'hx
    have hzx_lt : zx.1 < F := zx.2
    have hK_g : (kept.map Fin.val)[x]'(by simpa using hhi) = zx.1 := by simp [zx]
    have hLC_g : R.encode[F + F + F + zx.1 + 1]'(by wr_omega) = labCode (R.map.lab zx) := by
      have : F + F + F + zx.1 + 1 = 1 + 3 * F + zx.1 := by wr_omega
      simpa only [this] using (hmap_get zx).2.2.2
    have h0l : (t0P x).length = F' := by simp [t0P, hT0_l, hDlen]; wr_omega
    have h1l : (t1P x).length = F' := by simp [t1P, hT1_l, hDlen]; wr_omega
    have h2l : (t2P x).length = F' := by simp [t2P, hT2_l, hDlen]; wr_omega
    have h3l : (lcP x).length = F' := by simp [lcP, hLC_l, hDlen]; wr_omega
    have hset0 : (t0P x).set x ((mapT0Table M'.toMap)[x]'(by rw [hT0_l]; exact hx)) = t0P (x + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT0Table M'.toMap).take x) (i := x)
        (v := (mapT0Table M'.toMap)[x]'(by rw [hT0_l]; exact hx)) (by simp [hT0_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t0P x = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset1 : (t1P x).set x ((mapT1Table M'.toMap)[x]'(by rw [hT1_l]; exact hx)) = t1P (x + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT1Table M'.toMap).take x) (i := x)
        (v := (mapT1Table M'.toMap)[x]'(by rw [hT1_l]; exact hx)) (by simp [hT1_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t1P x = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset2 : (t2P x).set x ((mapT2Table M'.toMap)[x]'(by rw [hT2_l]; exact hx)) = t2P (x + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT2Table M'.toMap).take x) (i := x)
        (v := (mapT2Table M'.toMap)[x]'(by rw [hT2_l]; exact hx)) (by simp [hT2_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t2P x = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset3 : (lcP x).set x (labCode (R.map.lab zx)) = lcP (x + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := labCodes.take x) (i := x)
        (v := labCode (R.map.lab zx)) (by simp [hLC_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show lcP x = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by rw [hLC_l]; exact hx)]
      simp [labCodes, zx]
    sep_step; try subst a0
    sep_step; rw [hset0]
    sep_step; try subst a1
    sep_step; rw [hset1]
    sep_step; try subst a2
    sep_step; rw [hset2]
    sep_step; (try subst z); rw [hK_g]
    sep_step; (try subst lc); rw [hLC_g]
    sep_step
  · have hfin0 : t0P F' = mapT0Table M'.toMap := by simp [t0P, hT0_l, D]
    have hfin1 : t1P F' = mapT1Table M'.toMap := by simp [t1P, hT1_l, D]
    have hfin2 : t2P F' = mapT2Table M'.toMap := by simp [t2P, hT2_l, D]
    have hfin3 : lcP F' = labCodes := by simp [lcP, hLC_l, D]
    have hjoin : (pOut ↦ F') *
        Assn.list (pOut + 1) (mapT0Table M'.toMap) *
        Assn.list (pOut + (1 + F')) (mapT1Table M'.toMap) *
        Assn.list (pOut + (1 + F' + F')) (mapT2Table M'.toMap) *
        Assn.list (pOut + (1 + F' + F' + F')) labCodes =
        Assn.list pOut M'.encode := by
      rw [concretePeelMap_encode_eq R.map C' kept]
      simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
        hT0_l, hT1_l, hT2_l, List.length_append, List.length_cons, List.length_nil, F', labCodes, M']
    rw [hfin0, hfin1, hfin2, hfin3]
    sep_apply hjoin
    sep_step; try subst res
    sep_step

/-! ## 4. `copyRawToFree`: Copy a Raw Slice into a Free Output Tail in `O(len + 1)` -/

@[expose] public section

/-- Copy `src[off .. off + len - 1]` verbatim into `out + pos`, returning `pos + len`. -/
wram_def copyRawToFree (src, off, len, out, pos) {
  for t in 0 .. len {
    x := mem[src + off + t]
    mem[out + pos + t] := x
  }
  pos := pos + len
  return pos
}

def copyRawToFreeSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (src, off, len, pref, rem) args =>
    ⨆ (pSrc : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, off, len, pOut, pref.length] ∧
        off + len ≤ src.length ∧ len ≤ rem ∧
        pSrc + src.length < 2 ^ w ∧ pOut + pref.length + rem < 2 ^ w⌝ *
      Assn.list pSrc src * Assn.list pOut pref * Assn.free (pOut + pref.length) rem
  post := fun (src, off, len, pref, rem) args ret =>
    let sl := (src.drop off).take len
    ⨆ (pSrc : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, off, len, pOut, pref.length] ∧ ret = pref.length + len⌝ *
      Assn.list pSrc src * Assn.list pOut (pref ++ sl) * Assn.free (pOut + (pref.length + len)) (rem - len)

def copyRawToFreeCost (len : ℕ) : ℕ := 45 * len + 25

end

public theorem copyRawToFree_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyRawToFree) :
    Meets w p f ((copyRawToFreeSpec w).withCost fun x _ => copyRawToFreeCost x.2.2.1) := by
  sep_enter ⟨src, off, len, pref, rem⟩ with hsrc hrem hpSrc hpOut
  dsimp only [copyRawToFreeCost]
  let D := List.replicate len 0
  let slPref (k : ℕ) := (src.drop off).take k
  have hDlen : D.length = len := List.length_replicate
  have hsp : Assn.free (pOut + pref.length) rem =
      Assn.list (pOut + pref.length) (slPref 0 ++ D.drop 0) *
      Assn.free (pOut + (pref.length + len)) (rem - len) := by
    have h1 := Assn.free_add (pOut + pref.length) len (rem - len)
    rw [show len + (rem - len) = rem by wr_omega, show pOut + pref.length + len = pOut + (pref.length + len) by wr_omega] at h1
    simpa [slPref, D] using h1
  sep_apply hsp
  sep_for (fun t (x_t : ℕ) =>
    ⟨[pSrc, off, len, pOut, pref.length, t, x_t],
     t ≤ len,
     30 * (len - t) + 15,
     [Assn.list pSrc src, Assn.list pOut pref,
      Assn.list (pOut + pref.length) (slPref t ++ D.drop t),
      Assn.free (pOut + (pref.length + len)) (rem - len)]⟩) with x_t
  · have ht : t < len := by wr_omega
    have hcur_l : (slPref t ++ D.drop t).length = len := by simp [slPref, hDlen]; wr_omega
    have hset : (slPref t ++ D.drop t).set t (src[off + t]'(by wr_omega)) =
        slPref (t + 1) ++ D.drop (t + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := slPref t) (i := t) (v := src[off + t]'(by wr_omega))
        (by simp [slPref]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1
      simp only [slPref]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
      simp [List.getElem_drop]
    sep_step; try subst x
    sep_step
  · have hfin : slPref len ++ D.drop len = (src.drop off).take len := by simp [slPref, D]
    rw [hfin]
    have hjoin : Assn.list pOut pref * Assn.list (pOut + pref.length) ((src.drop off).take len) =
        Assn.list pOut (pref ++ (src.drop off).take len) := (Assn.list_append _ _ _).symm
    sep_apply hjoin
    sep_step -- pos := pos + len
    sep_step

end MinorDecomp.Wall
