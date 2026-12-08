module

public import MinorDecomp.Wall.Lemma131PeelAlgo
public import MinorDecomp.Surface.PasteMaps
public import MinorDecomp.Nest.L107ChildRefineMath
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Encoded-Label Map Peeling Bridge (`L107ChildPeelLabN`)

Bridges `NodeMap.encode` / `tab M.F M.labN` with `Wall.copyPeeledTables`, `Wall.peelMapBuild`,
and `Wall.peelMapSide` so map peeling preserves exact `Option ℕ` labels (`0` for `none`, `v + 1`
for `some v`) without losing `none` vs `some 0`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Pure table bridges between `NodeMap.encode`, `mapT*Table`, and `tab` -/

@[expose] public section

/-- Encoded label table of a `NodeMap`: `0` for `none`, `v + 1` for `some v`, matching
`NodeMap.encode` and `tab M.F M.labN`. -/
def nodeMapLabEnc (M : NodeMap) : List ℕ :=
  tab M.F M.labN

/-- Prefix of copied encoded labels over `0 .. k - 1`. -/
def peelLabEncPref (M : NodeMap) (kept : List (Fin M.F)) (k : ℕ) : List ℕ :=
  (kept.take k).map fun z => labCode (M.lab z)

end

public section

lemma mapT0Table_eq_tab (M : Map) : mapT0Table M = tab M.F M.t0N := by
  apply List.ext_getElem (by simp [mapT0Table])
  intro i _ h2
  have hi : i < M.F := by simpa using h2
  simp [mapT0Table, Map.t0N, hi]

lemma mapT1Table_eq_tab (M : Map) : mapT1Table M = tab M.F M.t1N := by
  apply List.ext_getElem (by simp [mapT1Table])
  intro i _ h2
  have hi : i < M.F := by simpa using h2
  simp [mapT1Table, Map.t1N, hi]

lemma mapT2Table_eq_tab (M : Map) : mapT2Table M = tab M.F M.t2N := by
  apply List.ext_getElem (by simp [mapT2Table])
  intro i _ h2
  have hi : i < M.F := by simpa using h2
  simp [mapT2Table, Map.t2N, hi]

lemma nodeMapLabEnc_length (M : NodeMap) : (nodeMapLabEnc M).length = M.F := by
  simp [nodeMapLabEnc]

lemma nodeMapLabEnc_getElem (M : NodeMap) (z : Fin M.F) :
    (nodeMapLabEnc M)[z.1]'(by rw [nodeMapLabEnc_length]; exact z.2) = labCode (M.lab z) := by
  simp [nodeMapLabEnc, NodeMap.labN, z.2]

lemma nodeMapLabEnc_eq_ofFn (M : NodeMap) :
    nodeMapLabEnc M = List.ofFn fun z : Fin M.F => labCode (M.lab z) := by
  apply List.ext_getElem (by simp [nodeMapLabEnc])
  intro i h1 _
  have hi : i < M.F := by simpa [nodeMapLabEnc] using h1
  simp [nodeMapLabEnc, NodeMap.labN, hi]

lemma nodeMap_encode_eq_tables (M : NodeMap) :
    M.encode = M.F :: (mapT0Table M.toMap ++ mapT1Table M.toMap ++
      mapT2Table M.toMap ++ nodeMapLabEnc M) := by
  simp only [NodeMap.encode, Map.encode, List.cons_append, List.append_assoc,
    mapT0Table_eq_tab, mapT1Table_eq_tab, mapT2Table_eq_tab, nodeMapLabEnc_eq_ofFn]
  congr 1
  have h0 : (List.ofFn fun x : Fin M.F => (M.t0 x : ℕ)) = tab M.F M.t0N := by
    apply List.ext_getElem (by simp)
    intro i _ h2; have hi : i < M.F := by simpa using h2
    simp [Map.t0N, hi]
  have h1 : (List.ofFn fun x : Fin M.F => (M.t1 x : ℕ)) = tab M.F M.t1N := by
    apply List.ext_getElem (by simp)
    intro i _ h2; have hi : i < M.F := by simpa using h2
    simp [Map.t1N, hi]
  have h2 : (List.ofFn fun x : Fin M.F => (M.t2 x : ℕ)) = tab M.F M.t2N := by
    apply List.ext_getElem (by simp)
    intro i _ h2; have hi : i < M.F := by simpa using h2
    simp [Map.t2N, hi]
  rw [h0, h1, h2]

lemma tab_eq_append_replicate {n cap : ℕ} {f : ℕ → ℕ} (hcap : n ≤ cap)
    (hzero : ∀ z, n ≤ z → f z = 0) :
    tab cap f = tab n f ++ List.replicate (cap - n) 0 := by
  apply List.ext_getElem (by simp; wr_omega)
  intro i h1 _
  have hi : i < cap := by simpa using h1
  rw [surf_getElem_tab, List.getElem_append]
  split_ifs with hlt
  · simp
  · simp only [surf_length_tab] at hlt
    simp [hzero i (by wr_omega)]

lemma tab_t0N_eq_append_free (M : Map) {cap : ℕ} (hcap : M.F ≤ cap) :
    tab cap M.t0N = mapT0Table M ++ List.replicate (cap - M.F) 0 := by
  rw [mapT0Table_eq_tab]
  exact tab_eq_append_replicate hcap (fun _ hz => surf_t0N_of_le M hz)

lemma tab_t1N_eq_append_free (M : Map) {cap : ℕ} (hcap : M.F ≤ cap) :
    tab cap M.t1N = mapT1Table M ++ List.replicate (cap - M.F) 0 := by
  rw [mapT1Table_eq_tab]
  exact tab_eq_append_replicate hcap (fun _ hz => surf_t1N_of_le M hz)

lemma tab_t2N_eq_append_free (M : Map) {cap : ℕ} (hcap : M.F ≤ cap) :
    tab cap M.t2N = mapT2Table M ++ List.replicate (cap - M.F) 0 := by
  rw [mapT2Table_eq_tab]
  exact tab_eq_append_replicate hcap (fun _ hz => surf_t2N_of_le M hz)

lemma tab_labN_eq_append_free (M : NodeMap) {cap : ℕ} (hcap : M.F ≤ cap) :
    tab cap M.labN = nodeMapLabEnc M ++ List.replicate (cap - M.F) 0 :=
  tab_eq_append_replicate hcap (fun _ hz => surf_labN_of_le M hz)

lemma l107ChildAddEdgeMap_eq (M : NodeMap) (x y : Fin M.F) :
    l107ChildAddEdgeMap M x y = M.addEdge x y := by
  cases M with | mk toMap lab =>
  simp only [l107ChildAddEdgeMap, NodeMap.addEdge]

lemma peelLabEncPref_full (M : NodeMap) (C' : List (Fin M.F)) (kept : List (Fin M.F)) :
    peelLabEncPref M kept kept.length = nodeMapLabEnc (concretePeelMap M C' kept) := by
  apply List.ext_getElem
  · simp [peelLabEncPref, nodeMapLabEnc, concretePeelMap]
  · intro i h1 _
    have hi : i < kept.length := by simpa [peelLabEncPref] using h1
    simp [peelLabEncPref, nodeMapLabEnc, concretePeelMap, NodeMap.labN, hi]

lemma oldToNewTable_lt {M : Map} {side : List ℕ} (hpos : 0 < (keptFlagsBySide M side).length)
    (z : ℕ) : (oldToNewTable M side).getD z 0 < (keptFlagsBySide M side).length := by
  have hinv : ∀ k ≤ M.F, ∀ j, (oldToNewPrefix M side k).getD j 0 < (keptFlagsBySide M side).length := by
    intro k
    induction k with
    | zero =>
      intro _ j
      by_cases hj : j < M.F
      · rw [List.getD_eq_getElem _ _ (by simp [oldToNewPrefix, hj])]; simp [oldToNewPrefix, hpos]
      · rw [List.getD_eq_default _ _ (by simp [oldToNewPrefix]; wr_omega)]; exact hpos
    | succ k ih =>
      intro hk j
      have hkl : k < M.F := by wr_omega
      have hlen : (oldToNewPrefix M side k).length = M.F := oldToNewPrefix_length M side k
      rw [oldToNewPrefix, dite_eq_left hkl]
      by_cases hc : ((side.getD k 0 == 1) || (side.getD (M.t2 ⟨k, hkl⟩).1 0 == 1)) = true
      · simp only [hc, ↓reduceIte]
        by_cases hjk : j = k
        · rw [hjk, List.getD_eq_getElem _ _ (by simp [hlen, hkl]), List.getElem_set_self]
          have hpref_lt : (keptFlagsPrefix M side k).length < (keptFlagsPrefix M side (k + 1)).length := by
            unfold keptFlagsPrefix
            rw [List.take_succ_eq_append_getElem (by simp [hkl]), List.filter_append]
            simp
            simpa [List.getD_eq_getElem?_getD] using hc
          have hle : (keptFlagsPrefix M side (k + 1)).length ≤ (keptFlagsBySide M side).length := by
            obtain ⟨t, ht⟩ := List.take_prefix (k + 1) (List.finRange M.F)
            have := congrArg (fun l => (l.filter fun z : Fin M.F =>
              (side.getD z.1 0 == 1) || (side.getD (M.t2 z).1 0 == 1)).length) ht
            simp only [List.filter_append, List.length_append] at this
            unfold keptFlagsPrefix keptFlagsBySide
            wr_omega
          wr_omega
        · by_cases hj : j < M.F
          · rw [List.getD_eq_getElem _ _ (by simp [hlen, hj]), List.getElem_set_ne (Ne.symm hjk)]
            rw [← List.getD_eq_getElem _ _ (by wr_omega)]
            exact ih (by wr_omega) j
          · rw [List.getD_eq_default _ _ (by simp [hlen]; wr_omega)]; exact hpos
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih (by wr_omega) j
  exact hinv M.F le_rfl z

end

/-! ## 2. Reusing `Wall.copyPeeledTables`, `Wall.peelMapBuild`, `Wall.peelMapSide` with `labN` -/

@[expose] public section

def copyPeeledTablesLabNSpec (w : ℕ) : Spec (Σ M : NodeMap, List (Fin M.F) × List ℕ) where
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
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
      Assn.list pKept (kept.map Fin.val) * Assn.list pOTN otn *
      Assn.free pNT0 kept.length * Assn.free pNT1 kept.length *
      Assn.free pNT2 kept.length * Assn.free pNLab kept.length
  post := fun ⟨M, kept, otn⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pKept : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, pKept, kept.length, pOTN, pNT0, pNT1, pNT2, pNLab] ∧ ret = 0⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
      Assn.list pKept (kept.map Fin.val) * Assn.list pOTN otn *
      Assn.list pNT0 (peelTablePref M.toMap kept otn M.t0 kept.length) *
      Assn.list pNT1 (peelTablePref M.toMap kept otn M.t1 kept.length) *
      Assn.list pNT2 (peelTablePref M.toMap kept otn M.t2 kept.length) *
      Assn.list pNLab (peelLabEncPref M kept kept.length)

def peelMapBuildLabNSpec (w : ℕ) : Spec PeelBuildInput where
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
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabEnc s.M) *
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
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabEnc s.M) *
      Assn.list pCycA (C'.map Fin.val) * Assn.list pSide s.side *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M'.F) (F - M'.F) *
      Assn.list pOTN (oldToNewTable s.M.toMap s.side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabEnc M') * Assn.free (pNLab + M'.F) (F - M'.F)

def peelMapSideLabNSpec (w : ℕ) : Spec PeelMapInput where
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
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabEnc s.M) *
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
      Assn.list pT2 (mapT2Table s.M.toMap) * Assn.list pLab (nodeMapLabEnc s.M) *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.list pOnC (cycleMarkArray s.M.toMap s.C) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) s.rTank *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M'.F) (F - M'.F) *
      Assn.list pOTN (oldToNewTable s.M.toMap side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabEnc M') * Assn.free (pNLab + M'.F) (F - M'.F)

end

public theorem copyPeeledTables_labN_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyPeeledTables) :
    Meets w p f ((copyPeeledTablesLabNSpec w).withCost fun x _ => copyPeeledTablesCost x.2.1.length) := by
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
  have hinitL : Assn.free pNLab kept.length = Assn.list pNLab (peelLabEncPref M kept 0 ++ D.drop 0) := by
    simp [Assn.free, peelLabEncPref, D]
  sep_apply hinit0; sep_apply hinit1; sep_apply hinit2; sep_apply hinitL
  sep_for (fun x (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT1, pT2, pLab, pKept, kept.length, pOTN, pNT0, pNT1, pNT2, pNLab, x,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
     x ≤ kept.length,
     140 * (kept.length - x) + 12,
     [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap), Assn.list pLab (nodeMapLabEnc M),
      Assn.list pKept (kept.map Fin.val), Assn.list pOTN otn,
      Assn.list pNT0 (peelTablePref M.toMap kept otn M.t0 x ++ D.drop x),
      Assn.list pNT1 (peelTablePref M.toMap kept otn M.t1 x ++ D.drop x),
      Assn.list pNT2 (peelTablePref M.toMap kept otn M.t2 x ++ D.drop x),
      Assn.list pNLab (peelLabEncPref M kept x ++ D.drop x)]⟩) with st
  · have hx : x < kept.length := by wr_omega
    let z := kept[x]'hx
    have hz_lt : z.1 < M.F := z.2
    have hT0_l : (mapT0Table M.toMap).length = M.F := mapT0Table_length M.toMap
    have hT1_l : (mapT1Table M.toMap).length = M.F := mapT1Table_length M.toMap
    have hT2_l : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
    have hLab_l : (nodeMapLabEnc M).length = M.F := nodeMapLabEnc_length M
    have hcur0_l : (peelTablePref M.toMap kept otn M.t0 x ++ D.drop x).length = kept.length := by
      simp [peelTablePref, hDlen]; wr_omega
    have hcur1_l : (peelTablePref M.toMap kept otn M.t1 x ++ D.drop x).length = kept.length := by
      simp [peelTablePref, hDlen]; wr_omega
    have hcur2_l : (peelTablePref M.toMap kept otn M.t2 x ++ D.drop x).length = kept.length := by
      simp [peelTablePref, hDlen]; wr_omega
    have hcurL_l : (peelLabEncPref M kept x ++ D.drop x).length = kept.length := by
      simp [peelLabEncPref, hDlen]; wr_omega
    have hK_g : (kept.map Fin.val)[x]'(by simp [hx]) = z.1 := by simp [z]
    have hT0_z : (mapT0Table M.toMap)[z.1]'(by rw [hT0_l]; exact hz_lt) = (M.t0 z).1 := by simp [mapT0Table]
    have hT1_z : (mapT1Table M.toMap)[z.1]'(by rw [hT1_l]; exact hz_lt) = (M.t1 z).1 := by simp [mapT1Table]
    have hT2_z : (mapT2Table M.toMap)[z.1]'(by rw [hT2_l]; exact hz_lt) = (M.t2 z).1 := by simp [mapT2Table]
    have hLab_z : (nodeMapLabEnc M)[z.1]'(by rw [hLab_l]; exact hz_lt) = labCode (M.lab z) :=
      nodeMapLabEnc_getElem M z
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
    have hsetL : (peelLabEncPref M kept x ++ D.drop x).set x (labCode (M.lab z)) =
        peelLabEncPref M kept (x + 1) ++ D.drop (x + 1) := by
      have h1 := list_set_pref_at_peel (D := D) (pref := peelLabEncPref M kept x) (i := x)
        (v := labCode (M.lab z)) (by simp [peelLabEncPref]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; simp only [peelLabEncPref, List.take_succ_eq_append_getElem hx, List.map_append,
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

public theorem peelMapBuild_labN_meets {w : ℕ} {p : Program} {f keptP copyP rewireP : ℕ}
    (hp : p.procs[f]? = some (peelMapBuild keptP copyP rewireP))
    (hKept : Meets w p keptP ((collectKeptFlagsSpec w).withCost fun x _ => collectKeptFlagsCost x.1.F))
    (hCopy : Meets w p copyP ((copyPeeledTablesLabNSpec w).withCost fun x _ => copyPeeledTablesCost x.2.1.length))
    (hRew : Meets w p rewireP ((rewirePeelT1Spec w).withCost fun s _ => rewirePeelT1Cost s.C'.length)) :
    Meets w p f ((peelMapBuildLabNSpec w).withCost fun s _ => peelMapBuildCost s.M.F s.C.length) := by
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
  have hlab_eq : peelLabEncPref M kept kept.length = nodeMapLabEnc (concretePeelMap M C' kept) :=
    peelLabEncPref_full M C' kept
  have hMF_eq : (keptFlagsBySide M.toMap side).length =
      (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F := rfl
  rw [htabs.1, htabs.2.1, hlab_eq, ht1_eq, hC'_len]
  dsimp only [C', kept, otn, collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost] at *
  rw [hMF_eq]
  sep_step

public theorem peelMapSide_labN_meets {w : ℕ} {p : Program} {f scanPhaseP buildPhaseP : ℕ}
    (hp : p.procs[f]? = some (peelMapSide scanPhaseP buildPhaseP))
    (hScanP : Meets w p scanPhaseP ((peelMapScanSpec w).withCost fun s _ => peelMapScanCost s.M.F s.C.length))
    (hBuildP : Meets w p buildPhaseP ((peelMapBuildLabNSpec w).withCost fun s _ => peelMapBuildCost s.M.F s.C.length)) :
    Meets w p f ((peelMapSideLabNSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length) := by
  sep_enter s with hM hχ hC hpT0 hpT1 hpT2 hpLab hpCyc hpOnC hpTank hpCycA hpKept hpOTN hpNT0 hpNT1 hpNT2 hpNLab
  rcases s with ⟨M, C, f_side, rTank⟩
  dsimp only [peelMapSideCost] at *
  sep_step from (⟨M, C, f_side, rTank⟩ : PeelMapInput)
  sep_step from (⟨M, C, f_side, side⟩ : PeelBuildInput)
  try subst F'
  sep_step

end MinorDecomp
