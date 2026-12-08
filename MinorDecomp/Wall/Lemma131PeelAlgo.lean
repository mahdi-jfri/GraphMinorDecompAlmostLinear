module

public import MinorDecomp.Wall.Lemma131PeelHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Map Peeling Driver for Lemma 13.1

Completes deterministic linear-time Word-RAM map peeling along a directed flag cycle `C` toward a
designated side flag `f_side` (Lemma 13.1), matching `concretePeelMap` verbatim:

- `copyPeeledTables`: copies and reindexes `t0, t1, t2, lab` onto `0 .. F' - 1` (`O(F' + 1)`).
- `rewirePeelT1`: runs the `O(|C|)` boundary rewiring loop (`peelRewireLoop`, `O(|C| + 1)`).
- `peelMapScan` / `peelMapBuild` / `peelMapSide`: orchestrate the 6 linear-time stages (`markCycleFlags`,
  `traceSideScan`, `alignCycleBySideAlgo`, `collectKeptFlags`, `copyPeeledTables`, `rewirePeelT1`),
  leaving `side`, `C'`, `kept`, `oldToNew`, and the peeled map tables `(nt0, nt1, nt2, nlab)` live
  in memory (`O(F + |C| + 1)`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. `copyPeeledTables`: Copy and Reindex `t0, t1, t2, lab` in `O(F' + 1)` -/

@[expose] public section

wram_def copyPeeledTables (t0Ptr, t1Ptr, t2Ptr, labPtr, keptPtr, F', oldToNewPtr,
    nt0Ptr, nt1Ptr, nt2Ptr, nlabPtr) {
  for x in 0 .. F' {
    z := mem[keptPtr + x]
    a0 := mem[t0Ptr + z]
    u0 := mem[oldToNewPtr + a0]
    mem[nt0Ptr + x] := u0
    a1 := mem[t1Ptr + z]
    u1 := mem[oldToNewPtr + a1]
    mem[nt1Ptr + x] := u1
    a2 := mem[t2Ptr + z]
    u2 := mem[oldToNewPtr + a2]
    mem[nt2Ptr + x] := u2
    lv := mem[labPtr + z]
    mem[nlabPtr + x] := lv
  }
  return 0
}

def copyPeeledTablesSpec (w : ℕ) : Spec (Σ M : NodeMap, List (Fin M.F) × List ℕ) where
  pre := fun ⟨M, kept, otn⟩ args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, pKept, kept.length, pOTN, pNT0, pNT1, pNT2, pNLab] ∧
        otn.length = M.F ∧
        pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧ pLab + M.F < 2 ^ w ∧
        pKept + kept.length < 2 ^ w ∧ pOTN + M.F < 2 ^ w ∧
        pNT0 + kept.length < 2 ^ w ∧ pNT1 + kept.length < 2 ^ w ∧
        pNT2 + kept.length < 2 ^ w ∧ pNLab + kept.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pKept (kept.map Fin.val) * Assn.list pOTN otn *
      Assn.free pNT0 kept.length * Assn.free pNT1 kept.length *
      Assn.free pNT2 kept.length * Assn.free pNLab kept.length
  post := fun ⟨M, kept, otn⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, pKept, kept.length, pOTN, pNT0, pNT1, pNT2, pNLab] ∧ ret = 0⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pKept (kept.map Fin.val) * Assn.list pOTN otn *
      Assn.list pNT0 (peelTablePref M.toMap kept otn M.t0 kept.length) *
      Assn.list pNT1 (peelTablePref M.toMap kept otn M.t1 kept.length) *
      Assn.list pNT2 (peelTablePref M.toMap kept otn M.t2 kept.length) *
      Assn.list pNLab (peelLabPref M kept kept.length)

def copyPeeledTablesCost (F' : ℕ) : ℕ := 160 * F' + 30

end

public theorem copyPeeledTables_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyPeeledTables) :
    Meets w p f ((copyPeeledTablesSpec w).withCost fun x _ => copyPeeledTablesCost x.2.1.length) := by
  sep_enter ⟨M, kept, otn⟩ with hotnL hpT0 hpT1 hpT2 hpLab hpKept hpOTN hpNT0 hpNT1 hpNT2 hpNLab
  dsimp only [copyPeeledTablesCost]
  let D := List.replicate kept.length 0
  have hDlen : D.length = kept.length := List.length_replicate
  have hinit0 : Assn.free pNT0 kept.length = Assn.list pNT0 (peelTablePref M.toMap kept otn M.t0 0 ++ D.drop 0) := by
    simp [Assn.free, peelTablePref, D]
  have hinit1 : Assn.free pNT1 kept.length = Assn.list pNT1 (peelTablePref M.toMap kept otn M.t1 0 ++ D.drop 0) := by
    simp [Assn.free, peelTablePref, D]
  have hinit2 : Assn.free pNT2 kept.length = Assn.list pNT2 (peelTablePref M.toMap kept otn M.t2 0 ++ D.drop 0) := by
    simp [Assn.free, peelTablePref, D]
  have hinitL : Assn.free pNLab kept.length = Assn.list pNLab (peelLabPref M kept 0 ++ D.drop 0) := by
    simp [Assn.free, peelLabPref, D]
  sep_apply hinit0; sep_apply hinit1; sep_apply hinit2; sep_apply hinitL
  sep_for (fun x (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT1, pT2, pLab, pKept, kept.length, pOTN, pNT0, pNT1, pNT2, pNLab, x,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
     x ≤ kept.length,
     140 * (kept.length - x) + 12,
     [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap), Assn.list pLab (nodeMapLabTable M),
      Assn.list pKept (kept.map Fin.val), Assn.list pOTN otn,
      Assn.list pNT0 (peelTablePref M.toMap kept otn M.t0 x ++ D.drop x),
      Assn.list pNT1 (peelTablePref M.toMap kept otn M.t1 x ++ D.drop x),
      Assn.list pNT2 (peelTablePref M.toMap kept otn M.t2 x ++ D.drop x),
      Assn.list pNLab (peelLabPref M kept x ++ D.drop x)]⟩) with st
  · have hx : x < kept.length := by wr_omega
    let z := kept[x]'hx
    have hz_lt : z.1 < M.F := z.2
    have hT0_l : (mapT0Table M.toMap).length = M.F := mapT0Table_length M.toMap
    have hT1_l : (mapT1Table M.toMap).length = M.F := mapT1Table_length M.toMap
    have hT2_l : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
    have hLab_l : (nodeMapLabTable M).length = M.F := nodeMapLabTable_length M
    have hcur0_l : (peelTablePref M.toMap kept otn M.t0 x ++ D.drop x).length = kept.length := by
      simp [peelTablePref, hDlen]; wr_omega
    have hcur1_l : (peelTablePref M.toMap kept otn M.t1 x ++ D.drop x).length = kept.length := by
      simp [peelTablePref, hDlen]; wr_omega
    have hcur2_l : (peelTablePref M.toMap kept otn M.t2 x ++ D.drop x).length = kept.length := by
      simp [peelTablePref, hDlen]; wr_omega
    have hcurL_l : (peelLabPref M kept x ++ D.drop x).length = kept.length := by
      simp [peelLabPref, hDlen]; wr_omega
    have hK_g : (kept.map Fin.val)[x]'(by simp [hx]) = z.1 := by simp [z]
    have hT0_z : (mapT0Table M.toMap)[z.1]'(by rw [hT0_l]; exact hz_lt) = (M.t0 z).1 := by simp [mapT0Table]
    have hT1_z : (mapT1Table M.toMap)[z.1]'(by rw [hT1_l]; exact hz_lt) = (M.t1 z).1 := by simp [mapT1Table]
    have hT2_z : (mapT2Table M.toMap)[z.1]'(by rw [hT2_l]; exact hz_lt) = (M.t2 z).1 := by simp [mapT2Table]
    have hLab_z : (nodeMapLabTable M)[z.1]'(by rw [hLab_l]; exact hz_lt) = (M.lab z).getD 0 := by
      simp [nodeMapLabTable]
    have ha0_lt : (M.t0 z).1 < M.F := (M.t0 z).2
    have ha1_lt : (M.t1 z).1 < M.F := (M.t1 z).2
    have ha2_lt : (M.t2 z).1 < M.F := (M.t2 z).2
    have ho0 : otn[(M.t0 z).1]'(by wr_omega) = otn.getD (M.t0 z).1 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have ho1 : otn[(M.t1 z).1]'(by wr_omega) = otn.getD (M.t1 z).1 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have ho2 : otn[(M.t2 z).1]'(by wr_omega) = otn.getD (M.t2 z).1 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hset_fn : ∀ fn : Fin M.F → Fin M.F,
        (peelTablePref M.toMap kept otn fn x ++ D.drop x).set x (otn.getD (fn z).1 0) =
          peelTablePref M.toMap kept otn fn (x + 1) ++ D.drop (x + 1) := fun fn => by
      have h1 := list_set_pref_at_peel (D := D) (pref := peelTablePref M.toMap kept otn fn x) (i := x)
        (v := otn.getD (fn z).1 0) (by simp [peelTablePref]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; simp only [peelTablePref, List.take_succ_eq_append_getElem hx, List.map_append,
        List.map_singleton, z]
    have hsetL : (peelLabPref M kept x ++ D.drop x).set x ((M.lab z).getD 0) =
        peelLabPref M kept (x + 1) ++ D.drop (x + 1) := by
      have h1 := list_set_pref_at_peel (D := D) (pref := peelLabPref M kept x) (i := x)
        (v := (M.lab z).getD 0) (by simp [peelLabPref]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; simp only [peelLabPref, List.take_succ_eq_append_getElem hx, List.map_append,
        List.map_singleton, z]
    sep_step; (try subst z_1); rw [hK_g]
    sep_step; (try subst a0); rw [hT0_z]
    sep_step; (try subst u0); rw [ho0]
    sep_step; rw [hset_fn M.t0]
    sep_step; (try subst a1); rw [hT1_z]
    sep_step; (try subst u1); rw [ho1]
    sep_step; rw [hset_fn M.t1]
    sep_step; (try subst a2); rw [hT2_z]
    sep_step; (try subst u2); rw [ho2]
    sep_step; rw [hset_fn M.t2]
    sep_step; (try subst lv); rw [hLab_z]
    sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_step

/-! ## 2. `rewirePeelT1`: Boundary `t1'` Rewiring Loop in `O(|C'| + 1)` -/

@[expose] public section

wram_def rewirePeelT1 (t0Ptr, t2Ptr, cycAPtr, len, oldToNewPtr, nt1Ptr) {
  for i in 0 .. len {
    c := mem[cycAPtr + i]
    c2 := mem[t2Ptr + c]
    a := mem[t0Ptr + c2]
    nxt := i + 1
    if nxt == len {
      nxt := 0
    }
    cn := mem[cycAPtr + nxt]
    b := mem[t2Ptr + cn]
    xa := mem[oldToNewPtr + a]
    xb := mem[oldToNewPtr + b]
    mem[nt1Ptr + xa] := xb
    mem[nt1Ptr + xb] := xa
  }
  return 0
}

structure RewirePeelInput where
  M : Map
  C' : List (Fin M.F)
  kept : List (Fin M.F)
  otn : List ℕ
  t1Init : List ℕ

def rewirePeelT1Spec (w : ℕ) : Spec RewirePeelInput where
  pre := fun s args =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pCycA : ℕ) (pOTN : ℕ) (pNT1 : ℕ),
      ⌜args = [pT0, pT2, pCycA, s.C'.length, pOTN, pNT1] ∧
        s.otn.length = s.M.F ∧ s.t1Init.length = s.kept.length ∧
        (∀ c ∈ s.C', s.M.t2 c ∈ s.kept ∧ s.M.t0 (s.M.t2 c) ∈ s.kept) ∧
        (∀ z ∈ s.kept, s.otn.getD z.1 0 = s.kept.idxOf z) ∧
        pT0 + s.M.F < 2 ^ w ∧ pT2 + s.M.F < 2 ^ w ∧
        pCycA + s.C'.length < 2 ^ w ∧ pOTN + s.M.F < 2 ^ w ∧ pNT1 + s.kept.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.M) * Assn.list pT2 (mapT2Table s.M) *
      Assn.list pCycA (s.C'.map Fin.val) * Assn.list pOTN s.otn * Assn.list pNT1 s.t1Init
  post := fun s args ret =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pCycA : ℕ) (pOTN : ℕ) (pNT1 : ℕ),
      ⌜args = [pT0, pT2, pCycA, s.C'.length, pOTN, pNT1] ∧ ret = 0⌝ *
      Assn.list pT0 (mapT0Table s.M) * Assn.list pT2 (mapT2Table s.M) *
      Assn.list pCycA (s.C'.map Fin.val) * Assn.list pOTN s.otn *
      Assn.list pNT1 (peelRewireLoop s.M s.C' s.kept s.t1Init s.C'.length)

def rewirePeelT1Cost (len : ℕ) : ℕ := 165 * len + 35

end

public theorem rewirePeelT1_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some rewirePeelT1) :
    Meets w p f ((rewirePeelT1Spec w).withCost fun s _ => rewirePeelT1Cost s.C'.length) := by
  sep_enter s with hotnL ht1L hC'kept hotnEq hpT0 hpT2 hpCycA hpOTN hpNT1
  rcases s with ⟨M, C', kept, otn, t1Init⟩
  dsimp only [rewirePeelT1Cost] at *
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT2, pCycA, C'.length, pOTN, pNT1, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
     i ≤ C'.length,
     130 * (C'.length - i) + 12,
     [Assn.list pT0 (mapT0Table M), Assn.list pT2 (mapT2Table M),
      Assn.list pCycA (C'.map Fin.val), Assn.list pOTN otn,
      Assn.list pNT1 (peelRewireLoop M C' kept t1Init i)]⟩) with st
  · have hi : i < C'.length := by wr_omega
    have hL : 0 < C'.length := by wr_omega
    let ci := C'[i]'hi
    let nxtIdx := (i + 1) % C'.length
    have hnxt_lt : nxtIdx < C'.length := Nat.mod_lt _ hL
    let cn0 := C'[nxtIdx]'hnxt_lt
    let a0 := M.t0 (M.t2 ci)
    let b0 := M.t2 cn0
    have ha_mem : a0 ∈ kept := (hC'kept ci (List.getElem_mem hi)).2
    have hb_mem : b0 ∈ kept := (hC'kept cn0 (List.getElem_mem hnxt_lt)).1
    have hxa_lt : kept.idxOf a0 < kept.length := List.idxOf_lt_length_of_mem ha_mem
    have hxb_lt : kept.idxOf b0 < kept.length := List.idxOf_lt_length_of_mem hb_mem
    have hT0_l : (mapT0Table M).length = M.F := mapT0Table_length M
    have hT2_l : (mapT2Table M).length = M.F := mapT2Table_length M
    have hcur_l : (peelRewireLoop M C' kept t1Init i).length = kept.length := by
      rw [peelRewireLoop_length, ht1L]
    have hCi_g : (C'.map Fin.val)[i]'(by simp [hi]) = ci.1 := by simp [ci]
    have hT2_ci : (mapT2Table M)[ci.1]'(by rw [hT2_l]; exact ci.2) = (M.t2 ci).1 := by simp [mapT2Table]
    have hT0_c2 : (mapT0Table M)[(M.t2 ci).1]'(by rw [hT0_l]; exact (M.t2 ci).2) = a0.1 := by
      simp [mapT0Table, a0]
    have hT2_cn : (mapT2Table M)[cn0.1]'(by rw [hT2_l]; exact cn0.2) = b0.1 := by simp [mapT2Table, b0]
    have hoa : otn[a0.1]'(by have := a0.2; wr_omega) = kept.idxOf a0 := by
      rw [← List.getD_eq_getElem _ _ (by have := a0.2; wr_omega)]; exact hotnEq a0 ha_mem
    have hob : otn[b0.1]'(by have := b0.2; wr_omega) = kept.idxOf b0 := by
      rw [← List.getD_eq_getElem _ _ (by have := b0.2; wr_omega)]; exact hotnEq b0 hb_mem
    have ha_ltF : a0.1 < M.F := a0.2
    have hb_ltF : b0.1 < M.F := b0.2
    have hci_ltF : ci.1 < M.F := ci.2
    have hc2_ltF : (M.t2 ci).1 < M.F := (M.t2 ci).2
    have hcn_ltF : cn0.1 < M.F := cn0.2
    have hstep : ((peelRewireLoop M C' kept t1Init i).set (kept.idxOf a0) (kept.idxOf b0)).set
        (kept.idxOf b0) (kept.idxOf a0) = peelRewireLoop M C' kept t1Init (i + 1) := by
      conv_rhs => unfold peelRewireLoop; unfold peelRewireStep
      rw [dite_eq_left hL, dite_eq_left hi]
    sep_step; (try subst c); rw [hCi_g]
    sep_step; (try subst c2); rw [hT2_ci]
    sep_step; (try subst a); rw [hT0_c2]
    sep_step
    sep_step -- if nxt == len
    · have hnxt0 : nxtIdx = 0 := by dsimp only [nxtIdx]; rw [show i + 1 = C'.length by wr_omega, Nat.mod_self]
      have hCn_g : (C'.map Fin.val)[0]'(by simp [hL]) = cn0.1 := by simp [cn0, hnxt0]
      sep_step -- nxt := 0
      sep_step; (try subst cn); rw [hCn_g]
      sep_step; (try subst b); rw [hT2_cn]
      sep_step; (try subst xa); rw [hoa]
      sep_step; (try subst xb); rw [hob]
      sep_step; sep_step
    · have hnxt1 : nxtIdx = i + 1 := Nat.mod_eq_of_lt (by wr_omega)
      have hCn_g : (C'.map Fin.val)[i + 1]'(by simp; wr_omega) = cn0.1 := by simp [cn0, hnxt1]
      sep_step -- nop
      sep_step; (try subst cn); rw [hCn_g]
      sep_step; (try subst b); rw [hT2_cn]
      sep_step; (try subst xa); rw [hoa]
      sep_step; (try subst xb); rw [hob]
      sep_step; sep_step
  · sep_step

/-! ## 3. `peelMapScan` & `peelMapBuild` & `peelMapSide`: Complete Peeling Driver -/

@[expose] public section

/-- Phase 1 of map peeling: mark `onC`, run `traceSideScan`, and align `C` to `side = 1`. -/
wram_def peelMapScan (markP scanP alignP : ℕ)
    (t0Ptr, t1Ptr, t2Ptr, F, cycPtr, len, fSide, onCPtr, sideTank, cycAPtr) {
  tmp := markP(t0Ptr, t2Ptr, cycPtr, len, onCPtr)
  tmp := scanP(t0Ptr, t1Ptr, t2Ptr, onCPtr, F, fSide, sideTank)
  tmp := alignP(t2Ptr, cycPtr, len, sideTank, cycAPtr)
  return 0
}

structure PeelMapInput where
  M : NodeMap
  C : List (Fin M.F)
  f_side : Fin M.F
  rTank : ℕ

def peelMapScanSpec (w : ℕ) : Spec PeelMapInput where
  pre := fun s args =>
    let F := s.M.F
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pCyc : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ),
      ⌜args = [pT0, pT1, pT2, F, pCyc, s.C.length, s.f_side.1, pOnC, pTank, pCycA] ∧
        s.M.IsValid ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧
        pCyc + s.C.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧
        pTank + F + F < 2 ^ w ∧ pCycA + s.C.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pCyc (s.C.map Fin.val) *
      Assn.free pOnC F * Assn.tank pTank (F + F + s.rTank) * Assn.free pCycA s.C.length
  post := fun s args ret =>
    let F := s.M.F
    let C' := s.M.toMap.alignCycleToSide s.C s.f_side
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pCyc : ℕ) (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (side : List ℕ),
      ⌜args = [pT0, pT1, pT2, F, pCyc, s.C.length, s.f_side.1, pOnC, pTank, pCycA] ∧
        ret = 0 ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ s.M.toMap.SameFaceSide s.C s.f_side z) ∧
        (∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1)⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pCyc (s.C.map Fin.val) *
      Assn.list pOnC (cycleMarkArray s.M.toMap s.C) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) s.rTank *
      Assn.list pCycA (C'.map Fin.val)

def peelMapScanCost (F len : ℕ) : ℕ :=
  markCycleFlagsCost len + traceSideScanCost F + alignCycleBySideCost len + 60

end

public theorem peelMapScan_meets {w : ℕ} {p : Program} {f markP scanP alignP : ℕ}
    (hp : p.procs[f]? = some (peelMapScan markP scanP alignP))
    (hMark : Meets w p markP ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length))
    (hScan : Meets w p scanP ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1))
    (hAlign : Meets w p alignP ((alignCycleBySideSpec w).withCost fun x _ => alignCycleBySideCost x.2.1.length)) :
    Meets w p f ((peelMapScanSpec w).withCost fun s _ => peelMapScanCost s.M.F s.C.length) := by
  sep_enter s with hM hpT0 hpT1 hpT2 hpCyc hpOnC hpTank hpCycA
  rcases s with ⟨M, C, f_side, rTank⟩
  dsimp only [peelMapScanCost] at *
  have ht0_len : (mapT0Table M.toMap).length = M.F := mapT0Table_length M.toMap
  have ht1_len : (mapT1Table M.toMap).length = M.F := mapT1Table_length M.toMap
  have ht2_len : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
  have honC_spec := cycleMarkArray_spec hM.1 C
  have htab_lt : ∀ u < M.F, (mapT0Table M.toMap).getD u 0 < M.F ∧
      (mapT1Table M.toMap).getD u 0 < M.F ∧ (mapT2Table M.toMap).getD u 0 < M.F := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by rw [ht0_len]; exact hu),
        List.getD_eq_getElem _ _ (by rw [ht1_len]; exact hu),
        List.getD_eq_getElem _ _ (by rw [ht2_len]; exact hu)]
    simp only [mapT0Table, mapT1Table, mapT2Table, List.getElem_map, List.getElem_finRange]
    exact ⟨(M.t0 ⟨u, hu⟩).2, (M.t1 ⟨u, hu⟩).2, (M.t2 ⟨u, hu⟩).2⟩
  have hfs_lt : f_side.1 < M.F := f_side.2
  sep_step from (⟨M.toMap, C⟩ : Σ M : Map, List (Fin M.F))
  sep_step from (M.F, mapT0Table M.toMap, mapT1Table M.toMap, mapT2Table M.toMap,
    cycleMarkArray M.toMap C, f_side.1, rTank)
  have hside_iff : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z :=
    isFaceSideArray_iff_sameFaceSide hM.1 C f_side
      (fun z => by rw [List.getD_eq_getElem _ _ (by rw [ht0_len]; exact z.2)]; simp [mapT0Table])
      (fun z => by rw [List.getD_eq_getElem _ _ (by rw [ht1_len]; exact z.2)]; simp [mapT1Table])
      (fun z => by rw [List.getD_eq_getElem _ _ (by rw [ht2_len]; exact z.2)]; simp [mapT2Table])
      (fun z => (honC_spec.2 z).1) h
  have hsideL : side.length = M.F := h.1
  have hsideB : ∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := h.2.1
  sep_step from (⟨M.toMap, C, side⟩ : Σ M : Map, List (Fin M.F) × List ℕ)
  rw [alignCycleBySide_eq C f_side side hside_iff]
  sep_step

@[expose] public section

/-- Phase 2 of map peeling: collect `kept` & `oldToNew`, copy peeled tables, and rewire `nt1`. -/
wram_def peelMapBuild (keptP copyP rewireP : ℕ)
    (t0Ptr, t1Ptr, t2Ptr, labPtr, F, cycAPtr, len, sidePtr,
     keptPtr, otnPtr, nt0Ptr, nt1Ptr, nt2Ptr, nlabPtr) {
  F' := keptP(t2Ptr, F, sidePtr, keptPtr, otnPtr)
  tmp := copyP(t0Ptr, t1Ptr, t2Ptr, labPtr, keptPtr, F', otnPtr, nt0Ptr, nt1Ptr, nt2Ptr, nlabPtr)
  tmp := rewireP(t0Ptr, t2Ptr, cycAPtr, len, otnPtr, nt1Ptr)
  return F'
}

structure PeelBuildInput where
  M : NodeMap
  C : List (Fin M.F)
  f_side : Fin M.F
  side : List ℕ

def peelMapBuildSpec (w : ℕ) : Spec PeelBuildInput where
  pre := fun s args =>
    let F := s.M.F
    let C' := s.M.toMap.alignCycleToSide s.C s.f_side
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCycA : ℕ) (pSide : ℕ)
      (pKept : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCycA, s.C.length, pSide,
               pKept, pOTN, pNT0, pNT1, pNT2, pNLab] ∧
        s.M.IsValid ∧ s.M.eulerChar = 2 ∧ s.M.toMap.IsCycle s.C ∧
        s.side.length = F ∧
        (∀ z : Fin F, s.side.getD z.1 0 = 1 ↔ s.M.toMap.SameFaceSide s.C s.f_side z) ∧
        (∀ z < F, s.side.getD z 0 = 0 ∨ s.side.getD z 0 = 1) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCycA + s.C.length < 2 ^ w ∧ pSide + F < 2 ^ w ∧ pKept + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabTable s.M) *
      Assn.list pCycA (C'.map Fin.val) * Assn.list pSide s.side *
      Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F
  post := fun s args ret =>
    let F := s.M.F
    let C' := s.M.toMap.alignCycleToSide s.C s.f_side
    let kept := keptFlagsBySide s.M.toMap s.side
    let M' := concretePeelMap s.M C' kept
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCycA : ℕ) (pSide : ℕ)
      (pKept : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCycA, s.C.length, pSide,
               pKept, pOTN, pNT0, pNT1, pNT2, pNLab] ∧ ret = M'.F⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabTable s.M) *
      Assn.list pCycA (C'.map Fin.val) * Assn.list pSide s.side *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M'.F) (F - M'.F) *
      Assn.list pOTN (oldToNewTable s.M.toMap s.side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabTable M') * Assn.free (pNLab + M'.F) (F - M'.F)

def peelMapBuildCost (F len : ℕ) : ℕ :=
  collectKeptFlagsCost F + copyPeeledTablesCost F + rewirePeelT1Cost len + 120

end

public theorem peelMapBuild_meets {w : ℕ} {p : Program} {f keptP copyP rewireP : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (peelMapBuild keptP copyP rewireP))
    (hKept : Meets w p keptP ((collectKeptFlagsSpec w).withCost fun x _ => collectKeptFlagsCost x.1.F))
    (hCopy : Meets w p copyP ((copyPeeledTablesSpec w).withCost fun x _ => copyPeeledTablesCost x.2.1.length))
    (hRew : Meets w p rewireP ((rewirePeelT1Spec w).withCost fun s _ => rewirePeelT1Cost s.C'.length)) :
    Meets w p f ((peelMapBuildSpec w).withCost fun s _ => peelMapBuildCost s.M.F s.C.length) := by
  sep_enter s with hM hχ hC hsideL hside_iff hsideB hpT0 hpT1 hpT2 hpLab hpCycA hpSide hpKept hpOTN hpNT0 hpNT1 hpNT2 hpNLab
  rcases s with ⟨M, C, f_side, side⟩
  dsimp only [peelMapBuildCost] at *
  sep_step from (M.toMap, side)
  try subst F'
  let kept := keptFlagsBySide M.toMap side
  let otn := oldToNewTable M.toMap side
  let C' := M.toMap.alignCycleToSide C f_side
  have hkept_le : kept.length ≤ M.F := by
    dsimp only [kept]; rw [← keptFlagsPrefix_full]; exact keptFlagsPrefix_length_le M.toMap side M.F
  have hC'_len : C'.length = C.length := by simp [C', Map.alignCycleToSide]
  have hotnL : otn.length = M.F := oldToNewPrefix_length M.toMap side M.F
  have hsp0 : Assn.free pNT0 M.F = Assn.free pNT0 kept.length * Assn.free (pNT0 + kept.length) (M.F - kept.length) := by
    rw [← Assn.free_add', show kept.length + (M.F - kept.length) = M.F by wr_omega]
  have hsp1 : Assn.free pNT1 M.F = Assn.free pNT1 kept.length * Assn.free (pNT1 + kept.length) (M.F - kept.length) := by
    rw [← Assn.free_add', show kept.length + (M.F - kept.length) = M.F by wr_omega]
  have hsp2 : Assn.free pNT2 M.F = Assn.free pNT2 kept.length * Assn.free (pNT2 + kept.length) (M.F - kept.length) := by
    rw [← Assn.free_add', show kept.length + (M.F - kept.length) = M.F by wr_omega]
  have hspL : Assn.free pNLab M.F = Assn.free pNLab kept.length * Assn.free (pNLab + kept.length) (M.F - kept.length) := by
    rw [← Assn.free_add', show kept.length + (M.F - kept.length) = M.F by wr_omega]
  sep_apply hsp0; sep_apply hsp1; sep_apply hsp2; sep_apply hspL
  sep_step from (⟨M, kept, otn⟩ : Σ M : NodeMap, List (Fin M.F) × List ℕ)
  have hC'_side := M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  obtain ⟨_, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside_iff
  have hC'kept : ∀ c ∈ C', M.t2 c ∈ kept ∧ M.t0 (M.t2 c) ∈ kept := fun c hc => by
    have hcs := hC'_side c hc
    constructor
    · exact (hkept_mem0 _).mpr (Or.inr (by rw [hM.1.t2_t2]; exact (hC'_sfs _ _).mp hcs))
    · exact (hkept_mem0 _).mpr (Or.inr (by
        rw [← hM.1.t0_t2, hM.1.t2_t2]
        exact (hC'_sfs _ _).mp (.trans _ _ _ hcs (.rel _ _ (Or.inl (Or.inl rfl))))))
  have hotnEq : ∀ z ∈ kept, otn.getD z.1 0 = kept.idxOf z := oldToNewTable_getD_eq M.toMap side
  have ht1InitL : (peelTablePref M.toMap kept otn M.t1 kept.length).length = kept.length := by
    simp [peelTablePref]
  rw [← hC'_len]
  sep_step from (⟨M.toMap, C', kept, otn, peelTablePref M.toMap kept otn M.t1 kept.length⟩ : RewirePeelInput)
  have htabs := peelTablePref_t0_t2_eq hM hχ hC f_side side hside_iff
  have ht1_eq : peelRewireLoop M.toMap C' kept (peelTablePref M.toMap kept otn M.t1 kept.length) C'.length =
      mapT1Table (concretePeelMap M C' kept).toMap := by
    apply peelRewireLoop_eq_of_agree hM hχ hC f_side side hside_iff _ ht1InitL
    intro x hmem
    simp only [peelTablePref, List.take_length, List.getElem_map, Fin.getElem_fin]
    exact hotnEq _ hmem
  have hkept_le' : (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F ≤ M.F :=
    hkept_le
  have hMF_eq : (keptFlagsBySide M.toMap side).length =
      (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F := rfl
  rw [htabs.1, htabs.2.1, htabs.2.2, ht1_eq, hC'_len]
  dsimp only [C', kept, otn, collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost] at *
  rw [hMF_eq]
  sep_step

@[expose] public section

/-- Complete Word-RAM map peeling along cycle `C` toward side flag `f_side`. -/
wram_def peelMapSide (scanPhaseP buildPhaseP : ℕ)
    (t0Ptr, t1Ptr, t2Ptr, labPtr, F, cycPtr, len, fSide,
     onCPtr, sideTank, cycAPtr, keptPtr, otnPtr, nt0Ptr, nt1Ptr, nt2Ptr, nlabPtr) {
  tmp := scanPhaseP(t0Ptr, t1Ptr, t2Ptr, F, cycPtr, len, fSide, onCPtr, sideTank, cycAPtr)
  F' := buildPhaseP(t0Ptr, t1Ptr, t2Ptr, labPtr, F, cycAPtr, len, sideTank,
    keptPtr, otnPtr, nt0Ptr, nt1Ptr, nt2Ptr, nlabPtr)
  return F'
}

def peelMapSideSpec (w : ℕ) : Spec PeelMapInput where
  pre := fun s args =>
    let F := s.M.F
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, s.C.length, s.f_side.1,
               pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab] ∧
        s.M.IsValid ∧ s.M.eulerChar = 2 ∧ s.M.toMap.IsCycle s.C ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pCyc + s.C.length < 2 ^ w ∧ pOnC + F < 2 ^ w ∧ pTank + F + F < 2 ^ w ∧
        pCycA + s.C.length < 2 ^ w ∧ pKept + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabTable s.M) *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.free pOnC F * Assn.tank pTank (F + F + s.rTank) *
      Assn.free pCycA s.C.length * Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F
  post := fun s args ret =>
    let F := s.M.F
    let C' := s.M.toMap.alignCycleToSide s.C s.f_side
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pCyc : ℕ)
      (pOnC : ℕ) (pTank : ℕ) (pCycA : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (side : List ℕ),
      let kept := keptFlagsBySide s.M.toMap side
      let M' := concretePeelMap s.M C' kept
      ⌜args = [pT0, pT1, pT2, pLab, F, pCyc, s.C.length, s.f_side.1,
               pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab] ∧
        ret = M'.F ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ s.M.toMap.SameFaceSide s.C s.f_side z) ∧
        (∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1)⌝ *
      Assn.list pT0 (mapT0Table s.M.toMap) * Assn.list pT1 (mapT1Table s.M.toMap) *
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabTable s.M) *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.list pOnC (cycleMarkArray s.M.toMap s.C) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) s.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M'.F) (F - M'.F) *
      Assn.list pOTN (oldToNewTable s.M.toMap side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabTable M') * Assn.free (pNLab + M'.F) (F - M'.F)

def peelMapSideCost (F len : ℕ) : ℕ :=
  peelMapScanCost F len + peelMapBuildCost F len + 50

end

public theorem peelMapSide_meets {w : ℕ} {p : Program} {f scanPhaseP buildPhaseP : ℕ}
    (hp : p.procs[f]? = some (peelMapSide scanPhaseP buildPhaseP))
    (hScanP : Meets w p scanPhaseP ((peelMapScanSpec w).withCost fun s _ => peelMapScanCost s.M.F s.C.length))
    (hBuildP : Meets w p buildPhaseP ((peelMapBuildSpec w).withCost fun s _ => peelMapBuildCost s.M.F s.C.length)) :
    Meets w p f ((peelMapSideSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length) := by
  sep_enter s with hM hχ hC hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKept hpOTN hpNT0 hpNT1 hpNT2 hpNLab
  rcases s with ⟨M, C, f_side, rTank⟩
  dsimp only [peelMapSideCost] at *
  sep_step from (⟨M, C, f_side, rTank⟩ : PeelMapInput)
  sep_step from (⟨M, C, f_side, side⟩ : PeelBuildInput)
  try subst F'
  sep_step

end MinorDecomp.Wall
