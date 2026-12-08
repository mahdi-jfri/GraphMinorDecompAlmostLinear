module

public import MinorDecomp.Wall.Lemma131SphereAlgo
public import MinorDecomp.Wall.Lemma131WorkMath
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Working-Cylinder Assembly Procedures for Lemma 13.1

Implements deterministic linear-time Word-RAM extraction of `annIdxs0`, `vs_work` / `vToWork`,
`edges_work` / `eToWork` / `ewOwner`, `S_work.encode`, and the non-vortex cells of `R_work.encode`
(Lemma 13.1, Section 13):

- `filterSubCellsAndFaces`: filters `keptSphIdxs0` by `side₂[cellFace₁[i]] = 1` and maps
  `cellFace₁[i]` through `otn₂` (`O(kSph + 1)`).
- `collectWorkVerts`: extracts `vs_work` and its inverse lookup table `vToWork` (`O(G.n + 1)`).
- `collectWorkEdges`: extracts `edges_work`, its inverse table `eToWork`, and the compact
  per-working-edge owner array `ewOwner` for `bucketByOwner` (`O(G.m + 1)`).
- `emitWorkSociety`: serializes `concreteWorkSociety.encode` (`O(|edges_work| + |Ω_work| + 1)`).
- `emitWorkOrdCells`: iterates `emitCellRelabel` over `annIdxs0` using buckets `1 .. kAnn`
  (`O(kAnn + totalCellEnc + 1)`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Models and Bridges to `concreteWorkSociety` / `concreteWorkRend` -/

@[expose] public section

/-- Filtered subset of `idxs[0 .. k - 1]` with `side[cFace[i]] = 1`. -/
def filterSubCellsPref (idxs cFace side : List ℕ) (k : ℕ) : List ℕ :=
  (idxs.take k).filter fun i => decide (side.getD (cFace.getD i 0) 0 = 1)

/-- Updated `outFace` table after writing `outFace[idxs[t]] := otn[cFace[idxs[t]]]` for `t < k`. -/
def mapSubFacesFold (idxs cFace otn : List ℕ) (nC : ℕ) : ℕ → List ℕ
  | 0 => List.replicate nC 0
  | k + 1 =>
    let i := idxs.getD k 0
    (mapSubFacesFold idxs cFace otn nC k).set i (otn.getD (cFace.getD i 0) 0)

/-- Working vertices `v < k` with `inZ[v] = 0 ∧ wVMark[v] ≠ 0`. -/
def workVertsPref (inZ wVMark : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun v => decide (inZ.getD v 0 = 0 ∧ wVMark.getD v 0 ≠ 0)

/-- Inverse lookup table `vToWork` after scanning `0 .. k - 1`. -/
def vToWorkFold (inZ wVMark : List ℕ) (nG : ℕ) : ℕ → List ℕ
  | 0 => List.replicate nG 0
  | k + 1 =>
    let prev := vToWorkFold inZ wVMark nG k
    if inZ.getD k 0 = 0 ∧ wVMark.getD k 0 ≠ 0 then prev.set k (workVertsPref inZ wVMark k).length
    else prev

/-- Working edges `e < k` with `wEOwner[e] ≠ 0`. -/
def workEdgesPref (wEOwner : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun e => decide (wEOwner.getD e 0 ≠ 0)

/-- Inverse lookup table `eToWork` after scanning `0 .. k - 1`. -/
def eToWorkFold (wEOwner : List ℕ) (mG : ℕ) : ℕ → List ℕ
  | 0 => List.replicate mG 0
  | k + 1 =>
    let prev := eToWorkFold wEOwner mG k
    if wEOwner.getD k 0 ≠ 0 then prev.set k (workEdgesPref wEOwner k).length else prev

/-- Compact owner array `ewOwner` over `workEdgesPref wEOwner k`: `ewOwner[t] = wEOwner[edgesWork[t]]`. -/
def workEdgeOwners (wEOwner : List ℕ) (k : ℕ) : List ℕ :=
  (workEdgesPref wEOwner k).map fun e => wEOwner.getD e 0

end

lemma filterSubCellsPref_length_le (idxs cFace side : List ℕ) (k : ℕ) :
    (filterSubCellsPref idxs cFace side k).length ≤ k :=
  le_trans (List.length_filter_le _ _) (by simp)

lemma filterSubCellsPref_succ (idxs cFace side : List ℕ) {k : ℕ} (hk : k < idxs.length) :
    filterSubCellsPref idxs cFace side (k + 1) =
      if side.getD (cFace.getD (idxs[k]'hk) 0) 0 = 1 then
        filterSubCellsPref idxs cFace side k ++ [idxs[k]'hk]
      else filterSubCellsPref idxs cFace side k := by
  unfold filterSubCellsPref
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : side.getD (cFace.getD (idxs[k]'hk) 0) 0 = 1
  · rw [ite_eq_left h, decide_eq_true h]; simp
  · rw [ite_eq_right h, decide_eq_false h]; simp

lemma mapSubFacesFold_length (idxs cFace otn : List ℕ) (nC k : ℕ) :
    (mapSubFacesFold idxs cFace otn nC k).length = nC := by
  induction k with
  | zero => simp [mapSubFacesFold]
  | succ k ih => simp [mapSubFacesFold, ih]

public lemma mapSubFacesFold_getD (idxs cFace otn : List ℕ) (nC : ℕ)
    (hlt : ∀ i ∈ idxs, i < nC) :
    ∀ k ≤ idxs.length, ∀ t < k,
      (mapSubFacesFold idxs cFace otn nC k).getD (idxs.getD t 0) 0 =
        otn.getD (cFace.getD (idxs.getD t 0) 0) 0 := by
  intro k
  induction k with
  | zero => intro _ t ht; wr_omega
  | succ m ih =>
    intro hm t ht
    have hml : m < idxs.length := by wr_omega
    have hlen := mapSubFacesFold_length idxs cFace otn nC m
    have hi_lt : idxs.getD t 0 < nC := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hlt _ (List.getElem_mem (by wr_omega))
    simp only [mapSubFacesFold]
    by_cases heq : idxs.getD m 0 = idxs.getD t 0
    · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hi_lt), List.getElem_set_self]
    · have htm : t ≠ m := fun h => heq (by rw [h])
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hi_lt), List.getElem_set_ne heq,
          ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hi_lt)]
      exact ih (by wr_omega) t (by wr_omega)

lemma workVertsPref_length_le (inZ wVMark : List ℕ) (k : ℕ) :
    (workVertsPref inZ wVMark k).length ≤ k := by
  simpa [workVertsPref] using List.length_filter_le _ (List.range k)

lemma workVertsPref_succ (inZ wVMark : List ℕ) (k : ℕ) :
    workVertsPref inZ wVMark (k + 1) =
      if inZ.getD k 0 = 0 ∧ wVMark.getD k 0 ≠ 0 then workVertsPref inZ wVMark k ++ [k]
      else workVertsPref inZ wVMark k := by
  by_cases h : inZ.getD k 0 = 0 ∧ wVMark.getD k 0 ≠ 0
  · rw [ite_eq_left h]
    simp only [workVertsPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, decide_eq_true h, ↓reduceIte]
  · rw [ite_eq_right h]
    simp only [workVertsPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.append_nil]

lemma vToWorkFold_length (inZ wVMark : List ℕ) (nG k : ℕ) :
    (vToWorkFold inZ wVMark nG k).length = nG := by
  induction k with
  | zero => simp [vToWorkFold]
  | succ k ih => simp only [vToWorkFold]; split_ifs <;> simp [ih]

public lemma vToWorkFold_getD_eq (inZ wVMark : List ℕ) (nG : ℕ) :
    ∀ v ∈ workVertsPref inZ wVMark nG,
      (vToWorkFold inZ wVMark nG nG).getD v 0 = (workVertsPref inZ wVMark nG).idxOf v := by
  have hinv : ∀ k ≤ nG, ∀ v < k, v ∈ workVertsPref inZ wVMark k →
      (vToWorkFold inZ wVMark nG k).getD v 0 = (workVertsPref inZ wVMark k).idxOf v := by
    intro k
    induction k with
    | zero => intro _ v hv; wr_omega
    | succ m ih =>
      intro hm v hvm hmem
      have hlen := vToWorkFold_length inZ wVMark nG m
      have hws := workVertsPref_succ inZ wVMark m
      simp only [vToWorkFold]
      by_cases hc : inZ.getD m 0 = 0 ∧ wVMark.getD m 0 ≠ 0
      · rw [ite_eq_left hc] at hws ⊢
        by_cases hvm' : v = m
        · subst hvm'
          rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set_self, hws]
          have hnot : v ∉ workVertsPref inZ wVMark v := by
            intro h; have := List.mem_range.mp (List.mem_of_mem_filter h); wr_omega
          rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]
        · rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set_ne (Ne.symm hvm'),
              ← List.getD_eq_getElem _ _ (by rw [hlen]; wr_omega), hws]
          rw [hws] at hmem
          have hm' : v ∈ workVertsPref inZ wVMark m := by
            rcases List.mem_append.mp hmem with h | h
            · exact h
            · simp only [List.mem_singleton] at h; exact (hvm' h).elim
          rw [List.idxOf_append_of_mem hm', ih (by wr_omega) v (by wr_omega) hm']
      · rw [ite_eq_right hc] at hws ⊢
        rw [hws] at hmem ⊢
        have hltm : v < m := List.mem_range.mp (List.mem_of_mem_filter hmem)
        exact ih (by wr_omega) v hltm hmem
  intro v hv
  exact hinv nG le_rfl v (List.mem_range.mp (List.mem_of_mem_filter hv)) hv

lemma workEdgesPref_length_le (wEOwner : List ℕ) (k : ℕ) :
    (workEdgesPref wEOwner k).length ≤ k := by
  simpa [workEdgesPref] using List.length_filter_le _ (List.range k)

lemma workEdgesPref_succ (wEOwner : List ℕ) (k : ℕ) :
    workEdgesPref wEOwner (k + 1) =
      if wEOwner.getD k 0 ≠ 0 then workEdgesPref wEOwner k ++ [k]
      else workEdgesPref wEOwner k := by
  by_cases h : wEOwner.getD k 0 ≠ 0
  · rw [ite_eq_left h]
    simp only [workEdgesPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, decide_eq_true h, ↓reduceIte]
  · rw [ite_eq_right h]
    simp only [workEdgesPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.append_nil]

lemma eToWorkFold_length (wEOwner : List ℕ) (mG k : ℕ) :
    (eToWorkFold wEOwner mG k).length = mG := by
  induction k with
  | zero => simp [eToWorkFold]
  | succ k ih => simp only [eToWorkFold]; split_ifs <;> simp [ih]

public lemma eToWorkFold_getD_eq (wEOwner : List ℕ) (mG : ℕ) :
    ∀ e ∈ workEdgesPref wEOwner mG,
      (eToWorkFold wEOwner mG mG).getD e 0 = (workEdgesPref wEOwner mG).idxOf e := by
  have hinv : ∀ k ≤ mG, ∀ e < k, e ∈ workEdgesPref wEOwner k →
      (eToWorkFold wEOwner mG k).getD e 0 = (workEdgesPref wEOwner k).idxOf e := by
    intro k
    induction k with
    | zero => intro _ e he; wr_omega
    | succ m ih =>
      intro hm e hem hmem
      have hlen := eToWorkFold_length wEOwner mG m
      have hws := workEdgesPref_succ wEOwner m
      simp only [eToWorkFold]
      by_cases hc : wEOwner.getD m 0 ≠ 0
      · rw [ite_eq_left hc] at hws ⊢
        by_cases hem' : e = m
        · subst hem'
          rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set_self, hws]
          have hnot : e ∉ workEdgesPref wEOwner e := by
            intro h; have := List.mem_range.mp (List.mem_of_mem_filter h); wr_omega
          rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]
        · rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set_ne (Ne.symm hem'),
              ← List.getD_eq_getElem _ _ (by rw [hlen]; wr_omega), hws]
          rw [hws] at hmem
          have hm' : e ∈ workEdgesPref wEOwner m := by
            rcases List.mem_append.mp hmem with h | h
            · exact h
            · simp only [List.mem_singleton] at h; exact (hem' h).elim
          rw [List.idxOf_append_of_mem hm', ih (by wr_omega) e (by wr_omega) hm']
      · rw [ite_eq_right hc] at hws ⊢
        rw [hws] at hmem ⊢
        have hltm : e < m := List.mem_range.mp (List.mem_of_mem_filter hmem)
        exact ih (by wr_omega) e hltm hmem
  intro e he
  exact hinv mG le_rfl e (List.mem_range.mp (List.mem_of_mem_filter he)) he

/-! ## 2. `filterSubCellsAndFaces`: Filter `keptSphIdxs0` to `annIdxs0` (`O(kSph + 1)`) -/

@[expose] public section

wram_def filterSubCellsAndFaces (idxs, k, cFace, side, otn, outIdxs, outFace) {
  cnt := 0
  for t in 0 .. k {
    i := mem[idxs + t]
    fc := mem[cFace + i]
    nf := mem[otn + fc]
    mem[outFace + i] := nf
    s := mem[side + fc]
    if s == 1 {
      mem[outIdxs + cnt] := i
      cnt := cnt + 1
    } else {
      tmp := 0
    }
  }
  return cnt
}

structure FilterSubCellsInput where
  idxs : List ℕ
  cFace : List ℕ
  side : List ℕ
  otn : List ℕ

def filterSubCellsAndFacesSpec (w : ℕ) : Spec FilterSubCellsInput where
  pre := fun s args =>
    let k := s.idxs.length
    let nC := s.cFace.length
    ⨆ (pIdxs : ℕ) (pF : ℕ) (pSide : ℕ) (pOTN : ℕ) (pOutI : ℕ) (pOutF : ℕ),
      ⌜args = [pIdxs, k, pF, pSide, pOTN, pOutI, pOutF] ∧
        (∀ i ∈ s.idxs, i < nC ∧ s.cFace.getD i 0 < s.side.length ∧ s.cFace.getD i 0 < s.otn.length) ∧
        pIdxs + k < 2 ^ w ∧ pF + nC < 2 ^ w ∧ pSide + s.side.length < 2 ^ w ∧
        pOTN + s.otn.length < 2 ^ w ∧ pOutI + k < 2 ^ w ∧ pOutF + nC < 2 ^ w⌝ *
      Assn.list pIdxs s.idxs * Assn.list pF s.cFace * Assn.list pSide s.side * Assn.list pOTN s.otn *
      Assn.free pOutI k * Assn.free pOutF nC
  post := fun s args ret =>
    let k := s.idxs.length
    let nC := s.cFace.length
    let ann := filterSubCellsPref s.idxs s.cFace s.side k
    ⨆ (pIdxs : ℕ) (pF : ℕ) (pSide : ℕ) (pOTN : ℕ) (pOutI : ℕ) (pOutF : ℕ),
      ⌜args = [pIdxs, k, pF, pSide, pOTN, pOutI, pOutF] ∧ ret = ann.length⌝ *
      Assn.list pIdxs s.idxs * Assn.list pF s.cFace * Assn.list pSide s.side * Assn.list pOTN s.otn *
      Assn.list pOutI ann * Assn.free (pOutI + ann.length) (k - ann.length) *
      Assn.list pOutF (mapSubFacesFold s.idxs s.cFace s.otn nC k)

def filterSubCellsAndFacesCost (k : ℕ) : ℕ := 105 * k + 30

end

public theorem filterSubCellsAndFaces_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some filterSubCellsAndFaces) :
    Meets w p f ((filterSubCellsAndFacesSpec w).withCost fun s _ => filterSubCellsAndFacesCost s.idxs.length) := by
  sep_enter s with hok hpIdxs hpF hpSide hpOTN hpOutI hpOutF
  rcases s with ⟨idxs, cFace, side, otn⟩
  dsimp only [filterSubCellsAndFacesCost] at *
  let D := List.replicate idxs.length 0
  have hDlen : D.length = idxs.length := List.length_replicate
  have hinitI : Assn.free pOutI idxs.length =
      Assn.list pOutI (filterSubCellsPref idxs cFace side 0 ++ D.drop (filterSubCellsPref idxs cFace side 0).length) := by
    simp [Assn.free, filterSubCellsPref, D]
  have hinitF : Assn.free pOutF cFace.length = Assn.list pOutF (mapSubFacesFold idxs cFace otn cFace.length 0) := rfl
  sep_apply hinitI; sep_apply hinitF
  sep_step -- cnt := 0
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pIdxs, idxs.length, pF, pSide, pOTN, pOutI, pOutF, (filterSubCellsPref idxs cFace side t).length, t,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     t ≤ idxs.length,
     90 * (idxs.length - t) + 12,
     [Assn.list pIdxs idxs, Assn.list pF cFace, Assn.list pSide side, Assn.list pOTN otn,
      Assn.list pOutI (filterSubCellsPref idxs cFace side t ++ D.drop (filterSubCellsPref idxs cFace side t).length),
      Assn.list pOutF (mapSubFacesFold idxs cFace otn cFace.length t)]⟩) with st
  · have ht : t < idxs.length := by wr_omega
    let i0 := idxs[t]'ht
    have hi0_g : idxs.getD t 0 = i0 := List.getD_eq_getElem _ _ ht
    have ⟨hi0_lt, hfc_s, hfc_o⟩ := hok i0 (List.getElem_mem ht)
    have hkle := filterSubCellsPref_length_le idxs cFace side t
    have hcurI_l : (filterSubCellsPref idxs cFace side t ++ D.drop (filterSubCellsPref idxs cFace side t).length).length =
        idxs.length := by simp [hDlen]; wr_omega
    have hcurF_l : (mapSubFacesFold idxs cFace otn cFace.length t).length = cFace.length :=
      mapSubFacesFold_length idxs cFace otn cFace.length t
    have hfc_g : cFace[i0]'hi0_lt = cFace.getD i0 0 := (List.getD_eq_getElem _ _ hi0_lt).symm
    have hnf_g : otn[cFace.getD i0 0]'hfc_o = otn.getD (cFace.getD i0 0) 0 := (List.getD_eq_getElem _ _ hfc_o).symm
    have hs_g : side[cFace.getD i0 0]'hfc_s = side.getD (cFace.getD i0 0) 0 := (List.getD_eq_getElem _ _ hfc_s).symm
    have hsetF : (mapSubFacesFold idxs cFace otn cFace.length t).set i0 (otn.getD (cFace.getD i0 0) 0) =
        mapSubFacesFold idxs cFace otn cFace.length (t + 1) := by
      simp only [mapSubFacesFold, hi0_g]
    sep_step
    sep_step; (try subst fc); rw [hfc_g]
    sep_step; (try subst nf); rw [hnf_g]
    sep_step; rw [hsetF]
    sep_step; (try subst s); rw [hs_g]
    sep_step -- if s == 1
    · have hk1 : filterSubCellsPref idxs cFace side (t + 1) = filterSubCellsPref idxs cFace side t ++ [i0] := by
        rw [filterSubCellsPref_succ idxs cFace side ht, ite_eq_left hcond]
      have hsetI : (filterSubCellsPref idxs cFace side t ++ D.drop (filterSubCellsPref idxs cFace side t).length).set
          (filterSubCellsPref idxs cFace side t).length i0 =
          filterSubCellsPref idxs cFace side (t + 1) ++ D.drop (filterSubCellsPref idxs cFace side (t + 1)).length := by
        have h1 := list_set_pref_at_emit (D := D) (pref := filterSubCellsPref idxs cFace side t)
          (i := (filterSubCellsPref idxs cFace side t).length) (v := i0) rfl (by rw [hDlen]; wr_omega)
        rw [h1, hk1]; simp
      have hlen1 : (filterSubCellsPref idxs cFace side (t + 1)).length = (filterSubCellsPref idxs cFace side t).length + 1 := by
        rw [hk1]; simp
      sep_step; rw [hsetI]
      sep_step
    · have hk1 : filterSubCellsPref idxs cFace side (t + 1) = filterSubCellsPref idxs cFace side t := by
        rw [filterSubCellsPref_succ idxs cFace side ht, ite_eq_right hcond]
      rw [hk1]; sep_step
  · have hkle := filterSubCellsPref_length_le idxs cFace side idxs.length
    have hspI : Assn.list pOutI (filterSubCellsPref idxs cFace side idxs.length ++
        D.drop (filterSubCellsPref idxs cFace side idxs.length).length) =
        Assn.list pOutI (filterSubCellsPref idxs cFace side idxs.length) *
        Assn.free (pOutI + (filterSubCellsPref idxs cFace side idxs.length).length)
          (idxs.length - (filterSubCellsPref idxs cFace side idxs.length).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hspI; sep_step

/-! ## 3. `collectWorkVerts` & `collectWorkEdges`: Extract `vs_work` and `edges_work` -/

@[expose] public section

wram_def collectWorkVerts (nG, inZ, wVMark, outVs, vToWork) {
  cnt := 0
  for v in 0 .. nG {
    z := mem[inZ + v]
    if z == 0 {
      m := mem[wVMark + v]
      if m == 0 {
        tmp := 0
      } else {
        mem[outVs + cnt] := v
        mem[vToWork + v] := cnt
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

def collectWorkVertsSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (inZ, wVMark) args =>
    let nG := inZ.length
    ⨆ (pZ : ℕ) (pM : ℕ) (pOut : ℕ) (pVTW : ℕ),
      ⌜args = [nG, pZ, pM, pOut, pVTW] ∧ wVMark.length = nG ∧
        pZ + nG < 2 ^ w ∧ pM + nG < 2 ^ w ∧ pOut + nG < 2 ^ w ∧ pVTW + nG < 2 ^ w⌝ *
      Assn.list pZ inZ * Assn.list pM wVMark * Assn.free pOut nG * Assn.free pVTW nG
  post := fun (inZ, wVMark) args ret =>
    let nG := inZ.length
    let vs := workVertsPref inZ wVMark nG
    ⨆ (pZ : ℕ) (pM : ℕ) (pOut : ℕ) (pVTW : ℕ),
      ⌜args = [nG, pZ, pM, pOut, pVTW] ∧ ret = vs.length⌝ *
      Assn.list pZ inZ * Assn.list pM wVMark *
      Assn.list pOut vs * Assn.free (pOut + vs.length) (nG - vs.length) *
      Assn.list pVTW (vToWorkFold inZ wVMark nG nG)

def collectWorkVertsCost (nG : ℕ) : ℕ := 90 * nG + 30

end

public theorem collectWorkVerts_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some collectWorkVerts) :
    Meets w p f ((collectWorkVertsSpec w).withCost fun x _ => collectWorkVertsCost x.1.length) := by
  sep_enter ⟨inZ, wVMark⟩ with hmL hpZ hpM hpOut hpVTW
  dsimp only [collectWorkVertsCost]
  let nG := inZ.length
  let D := List.replicate nG 0
  have hDlen : D.length = nG := List.length_replicate
  have hinitO : Assn.free pOut nG =
      Assn.list pOut (workVertsPref inZ wVMark 0 ++ D.drop (workVertsPref inZ wVMark 0).length) := by
    simp [Assn.free, workVertsPref, D]
  have hinitV : Assn.free pVTW nG = Assn.list pVTW (vToWorkFold inZ wVMark nG 0) := rfl
  sep_apply hinitO; sep_apply hinitV
  sep_step -- cnt := 0
  sep_for (fun v (st : ℕ × ℕ × ℕ) =>
    ⟨[nG, pZ, pM, pOut, pVTW, (workVertsPref inZ wVMark v).length, v, st.1, st.2.1, st.2.2],
     v ≤ nG,
     75 * (nG - v) + 12,
     [Assn.list pZ inZ, Assn.list pM wVMark,
      Assn.list pOut (workVertsPref inZ wVMark v ++ D.drop (workVertsPref inZ wVMark v).length),
      Assn.list pVTW (vToWorkFold inZ wVMark nG v)]⟩) with st
  · have hv : v < nG := by wr_omega
    have hle := workVertsPref_length_le inZ wVMark v
    have hcurO_l : (workVertsPref inZ wVMark v ++ D.drop (workVertsPref inZ wVMark v).length).length = nG := by
      simp [hDlen]; wr_omega
    have hcurV_l : (vToWorkFold inZ wVMark nG v).length = nG := vToWorkFold_length inZ wVMark nG v
    have hz_g : inZ[v]'hv = inZ.getD v 0 := (List.getD_eq_getElem _ _ hv).symm
    have hm_g : wVMark[v]'(by wr_omega) = wVMark.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [hz_g]
    sep_step -- if z == 0
    · have hz0 : inZ.getD v 0 = 0 := hcond; clear hcond
      sep_step; rw [hm_g]
      sep_step -- if m == 0
      · have hno : ¬ (inZ.getD v 0 = 0 ∧ wVMark.getD v 0 ≠ 0) := fun ⟨_, h⟩ => h hcond
        have hw1 : workVertsPref inZ wVMark (v + 1) = workVertsPref inZ wVMark v := by
          rw [workVertsPref_succ, ite_eq_right hno]
        have hv1 : vToWorkFold inZ wVMark nG (v + 1) = vToWorkFold inZ wVMark nG v := by
          simp only [vToWorkFold, ite_eq_right hno]
        rw [hw1, hv1]; sep_step
      · have hyes : inZ.getD v 0 = 0 ∧ wVMark.getD v 0 ≠ 0 := ⟨hz0, hcond⟩
        have hw1 : workVertsPref inZ wVMark (v + 1) = workVertsPref inZ wVMark v ++ [v] := by
          rw [workVertsPref_succ, ite_eq_left hyes]
        have hv1 : vToWorkFold inZ wVMark nG (v + 1) =
            (vToWorkFold inZ wVMark nG v).set v (workVertsPref inZ wVMark v).length := by
          simp only [vToWorkFold, ite_eq_left hyes]
        have hsetO : (workVertsPref inZ wVMark v ++ D.drop (workVertsPref inZ wVMark v).length).set
            (workVertsPref inZ wVMark v).length v =
            workVertsPref inZ wVMark (v + 1) ++ D.drop (workVertsPref inZ wVMark (v + 1)).length := by
          have h1 := list_set_pref_at_emit (D := D) (pref := workVertsPref inZ wVMark v)
            (i := (workVertsPref inZ wVMark v).length) (v := v) rfl (by rw [hDlen]; wr_omega)
          rw [h1, hw1]; simp
        have hlen1 : (workVertsPref inZ wVMark (v + 1)).length = (workVertsPref inZ wVMark v).length + 1 := by
          rw [hw1]; simp
        sep_step; rw [hsetO]
        sep_step; rw [← hv1]
        sep_step
    · have hno : ¬ (inZ.getD v 0 = 0 ∧ wVMark.getD v 0 ≠ 0) := fun ⟨h, _⟩ => hcond h
      have hw1 : workVertsPref inZ wVMark (v + 1) = workVertsPref inZ wVMark v := by
        rw [workVertsPref_succ, ite_eq_right hno]
      have hv1 : vToWorkFold inZ wVMark nG (v + 1) = vToWorkFold inZ wVMark nG v := by
        simp only [vToWorkFold, ite_eq_right hno]
      rw [hw1, hv1]; sep_step
  · have hle := workVertsPref_length_le inZ wVMark nG
    have hsp : Assn.list pOut (workVertsPref inZ wVMark nG ++ D.drop (workVertsPref inZ wVMark nG).length) =
        Assn.list pOut (workVertsPref inZ wVMark nG) *
        Assn.free (pOut + (workVertsPref inZ wVMark nG).length) (nG - (workVertsPref inZ wVMark nG).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsp; sep_step

@[expose] public section

wram_def collectWorkEdges (mG, wEOwner, outEdges, eToWork, ewOwner) {
  cnt := 0
  for e in 0 .. mG {
    ow := mem[wEOwner + e]
    if ow == 0 {
      tmp := 0
    } else {
      mem[outEdges + cnt] := e
      mem[eToWork + e] := cnt
      mem[ewOwner + cnt] := ow
      cnt := cnt + 1
    }
  }
  return cnt
}

def collectWorkEdgesSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun wEOwner args =>
    let mG := wEOwner.length
    ⨆ (pOw : ℕ) (pOut : ℕ) (pETW : ℕ) (pEWOw : ℕ),
      ⌜args = [mG, pOw, pOut, pETW, pEWOw] ∧
        pOw + mG < 2 ^ w ∧ pOut + mG < 2 ^ w ∧ pETW + mG < 2 ^ w ∧ pEWOw + mG < 2 ^ w⌝ *
      Assn.list pOw wEOwner * Assn.free pOut mG * Assn.free pETW mG * Assn.free pEWOw mG
  post := fun wEOwner args ret =>
    let mG := wEOwner.length
    let es := workEdgesPref wEOwner mG
    ⨆ (pOw : ℕ) (pOut : ℕ) (pETW : ℕ) (pEWOw : ℕ),
      ⌜args = [mG, pOw, pOut, pETW, pEWOw] ∧ ret = es.length⌝ *
      Assn.list pOw wEOwner *
      Assn.list pOut es * Assn.free (pOut + es.length) (mG - es.length) *
      Assn.list pETW (eToWorkFold wEOwner mG mG) *
      Assn.list pEWOw (workEdgeOwners wEOwner mG) * Assn.free (pEWOw + es.length) (mG - es.length)

def collectWorkEdgesCost (mG : ℕ) : ℕ := 95 * mG + 30

end

public theorem collectWorkEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some collectWorkEdges) :
    Meets w p f ((collectWorkEdgesSpec w).withCost fun x _ => collectWorkEdgesCost x.length) := by
  sep_enter wEOwner with hpOw hpOut hpETW hpEWOw
  dsimp only [collectWorkEdgesCost]
  let mG := wEOwner.length
  let D := List.replicate mG 0
  have hDlen : D.length = mG := List.length_replicate
  have hinitO : Assn.free pOut mG =
      Assn.list pOut (workEdgesPref wEOwner 0 ++ D.drop (workEdgesPref wEOwner 0).length) := by
    simp [Assn.free, workEdgesPref, D]
  have hinitE : Assn.free pETW mG = Assn.list pETW (eToWorkFold wEOwner mG 0) := rfl
  have hinitW : Assn.free pEWOw mG =
      Assn.list pEWOw (workEdgeOwners wEOwner 0 ++ D.drop (workEdgesPref wEOwner 0).length) := by
    simp [Assn.free, workEdgeOwners, workEdgesPref, D]
  sep_apply hinitO; sep_apply hinitE; sep_apply hinitW
  sep_step -- cnt := 0
  sep_for (fun e (st : ℕ × ℕ) =>
    ⟨[mG, pOw, pOut, pETW, pEWOw, (workEdgesPref wEOwner e).length, e, st.1, st.2],
     e ≤ mG,
     80 * (mG - e) + 12,
     [Assn.list pOw wEOwner,
      Assn.list pOut (workEdgesPref wEOwner e ++ D.drop (workEdgesPref wEOwner e).length),
      Assn.list pETW (eToWorkFold wEOwner mG e),
      Assn.list pEWOw (workEdgeOwners wEOwner e ++ D.drop (workEdgesPref wEOwner e).length)]⟩) with st
  · have he : e < mG := by wr_omega
    have hle := workEdgesPref_length_le wEOwner e
    have hcurO_l : (workEdgesPref wEOwner e ++ D.drop (workEdgesPref wEOwner e).length).length = mG := by
      simp [hDlen]; wr_omega
    have hcurE_l : (eToWorkFold wEOwner mG e).length = mG := eToWorkFold_length wEOwner mG e
    have hcurW_l : (workEdgeOwners wEOwner e ++ D.drop (workEdgesPref wEOwner e).length).length = mG := by
      rw [List.length_append, List.length_drop, hDlen,
          show (workEdgeOwners wEOwner e).length = (workEdgesPref wEOwner e).length by simp [workEdgeOwners]]
      wr_omega
    have how_g : wEOwner[e]'he = wEOwner.getD e 0 := (List.getD_eq_getElem _ _ he).symm
    sep_step; rw [how_g]
    sep_step -- if ow == 0
    · have hw1 : workEdgesPref wEOwner (e + 1) = workEdgesPref wEOwner e := by
        rw [workEdgesPref_succ, ite_eq_right (by wr_omega)]
      have he1 : eToWorkFold wEOwner mG (e + 1) = eToWorkFold wEOwner mG e := by
        dsimp only [eToWorkFold]; rw [if_neg (by wr_omega)]
      have hwo1 : workEdgeOwners wEOwner (e + 1) = workEdgeOwners wEOwner e := by
        simp only [workEdgeOwners, hw1]
      rw [hw1, he1, hwo1]; sep_step
    · have hw1 : workEdgesPref wEOwner (e + 1) = workEdgesPref wEOwner e ++ [e] := by
        rw [workEdgesPref_succ, ite_eq_left hcond]
      have he1 : eToWorkFold wEOwner mG (e + 1) =
          (eToWorkFold wEOwner mG e).set e (workEdgesPref wEOwner e).length := by
        simp only [eToWorkFold, ite_eq_left hcond]
      have hwo1 : workEdgeOwners wEOwner (e + 1) = workEdgeOwners wEOwner e ++ [wEOwner.getD e 0] := by
        simp only [workEdgeOwners, hw1, List.map_append, List.map_singleton]
      have hsetO : (workEdgesPref wEOwner e ++ D.drop (workEdgesPref wEOwner e).length).set
          (workEdgesPref wEOwner e).length e =
          workEdgesPref wEOwner (e + 1) ++ D.drop (workEdgesPref wEOwner (e + 1)).length := by
        have h1 := list_set_pref_at_emit (D := D) (pref := workEdgesPref wEOwner e)
          (i := (workEdgesPref wEOwner e).length) (v := e) rfl (by rw [hDlen]; wr_omega)
        rw [h1, hw1]; simp
      have hsetW : (workEdgeOwners wEOwner e ++ D.drop (workEdgesPref wEOwner e).length).set
          (workEdgesPref wEOwner e).length (wEOwner.getD e 0) =
          workEdgeOwners wEOwner (e + 1) ++ D.drop (workEdgesPref wEOwner (e + 1)).length := by
        have h1 := list_set_pref_at_emit (D := D) (pref := workEdgeOwners wEOwner e)
          (i := (workEdgesPref wEOwner e).length) (v := wEOwner.getD e 0) (by simp [workEdgeOwners]) (by rw [hDlen]; wr_omega)
        rw [h1, hwo1, hw1]; simp
      have hlen1 : (workEdgesPref wEOwner (e + 1)).length = (workEdgesPref wEOwner e).length + 1 := by
        rw [hw1]; simp
      sep_step; rw [hsetO]
      sep_step; rw [← he1]
      sep_step; rw [hsetW]
      sep_step
  · have hle := workEdgesPref_length_le wEOwner mG
    have hspO : Assn.list pOut (workEdgesPref wEOwner mG ++ D.drop (workEdgesPref wEOwner mG).length) =
        Assn.list pOut (workEdgesPref wEOwner mG) *
        Assn.free (pOut + (workEdgesPref wEOwner mG).length) (mG - (workEdgesPref wEOwner mG).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    have hspW : Assn.list pEWOw (workEdgeOwners wEOwner mG ++ D.drop (workEdgesPref wEOwner mG).length) =
        Assn.list pEWOw (workEdgeOwners wEOwner mG) *
        Assn.free (pEWOw + (workEdgesPref wEOwner mG).length) (mG - (workEdgesPref wEOwner mG).length) := by
      rw [Assn.list_append, show (workEdgeOwners wEOwner mG).length = (workEdgesPref wEOwner mG).length by
        simp [workEdgeOwners], List.drop_replicate]; rfl
    sep_apply hspO; sep_apply hspW; sep_step

/-! ## 4. `emitWorkSociety`: Serialize `concreteWorkSociety.encode` -/

@[expose] public section

/-- Write `(concreteWorkSociety G vs_work edges_work Ω_work).encode` at `out + pos`, returning the
updated output cursor `pos + 2 + 2 * mW + omLen + 1`. -/
wram_def emitWorkSociety (relSliceP : ℕ) (gEnc, edgesW, mW, nW, vToWork, omW, omLen, out, pos) {
  mem[out + pos] := nW
  mem[out + pos + 1] := mW
  pos := pos + 2
  for k in 0 .. mW {
    e := mem[edgesW + k]
    e2 := e + e
    u := mem[gEnc + 2 + e2]
    v := mem[gEnc + 3 + e2]
    nu := mem[vToWork + u]
    nv := mem[vToWork + v]
    k2 := k + k
    mem[out + pos + k2] := nu
    mem[out + pos + k2 + 1] := nv
  }
  pos := pos + mW
  pos := pos + mW
  pos := relSliceP(omW, 0, omLen, vToWork, out, pos)
  return pos
}

structure EmitWorkSocInput where
  G : Graph
  vs_work : List ℕ
  edges_work : List (Fin G.m)
  vToWork : List ℕ
  omW : List ℕ
  pref : List ℕ
  rem : ℕ

def emitWorkSocietySpec (w : ℕ) : Spec EmitWorkSocInput where
  pre := fun s args =>
    let mW := s.edges_work.length
    ⨆ (pG : ℕ) (pEW : ℕ) (pVTW : ℕ) (pOm : ℕ) (pOut : ℕ),
      ⌜args = [pG, pEW, mW, s.vs_work.length, pVTW, pOm, s.omW.length, pOut, s.pref.length] ∧
        s.G.IsValid ∧ s.vToWork.length = s.G.n ∧
        (∀ e ∈ s.edges_work, (s.G.edge e).1 ∈ s.vs_work ∧ (s.G.edge e).2 ∈ s.vs_work) ∧
        (∀ v ∈ s.omW, v < s.G.n ∧ v ∈ s.vs_work) ∧
        (∀ v ∈ s.vs_work, s.vToWork.getD v 0 = s.vs_work.idxOf v) ∧
        2 + 2 * mW + s.omW.length + 1 ≤ s.rem ∧
        s.vs_work.length < 2 ^ w ∧
        pG + s.G.encode.length < 2 ^ w ∧ pEW + mW < 2 ^ w ∧ pVTW + s.G.n < 2 ^ w ∧
        pOm + s.omW.length < 2 ^ w ∧ pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pG s.G.encode * Assn.list pEW (s.edges_work.map Fin.val) *
      Assn.list pVTW s.vToWork * Assn.list pOm s.omW *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let mW := s.edges_work.length
    let len := 2 + 2 * mW + s.omW.length + 1
    let Sw := concreteWorkSociety s.G s.vs_work s.edges_work s.omW
    ⨆ (pG : ℕ) (pEW : ℕ) (pVTW : ℕ) (pOm : ℕ) (pOut : ℕ),
      ⌜args = [pG, pEW, mW, s.vs_work.length, pVTW, pOm, s.omW.length, pOut, s.pref.length] ∧
        ret = s.pref.length + len⌝ *
      Assn.list pG s.G.encode * Assn.list pEW (s.edges_work.map Fin.val) *
      Assn.list pVTW s.vToWork * Assn.list pOm s.omW *
      Assn.list pOut (s.pref ++ Sw.encode) * Assn.free (pOut + (s.pref.length + len)) (s.rem - len)

def emitWorkSocietyCost (mW omLen : ℕ) : ℕ :=
  145 * mW + emitRelabelSliceCost omLen + 90

end

private lemma flatMap_pair_len (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]; wr_omega

public theorem emitWorkSociety_meets {w : ℕ} {p : Program} {f relSliceP : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (emitWorkSociety relSliceP))
    (hRel : Meets w p relSliceP ((emitRelabelSliceSpec w).withCost fun s _ => emitRelabelSliceCost s.len)) :
    Meets w p f ((emitWorkSocietySpec w).withCost fun s _ => emitWorkSocietyCost s.edges_work.length s.omW.length) := by
  sep_enter s with hG hvtwL heMem homMem hvtwEq hrem hnwW hpG hpEW hpVTW hpOm hpOut
  rcases s with ⟨G, vs_work, edges_work, vToWork, omW, pref, rem⟩
  dsimp only [emitWorkSocietyCost] at *
  let mW := edges_work.length
  let pairs := edges_work.map fun e => (vs_work.idxOf (G.edge e).1, vs_work.idxOf (G.edge e).2)
  let flatP (k : ℕ) := (pairs.take k).flatMap fun p => [p.1, p.2]
  have hfl_len : ∀ k ≤ mW, (flatP k).length = 2 * k := fun k hk => by
    have hp_l : (pairs.take k).length = k := by simp [pairs]; wr_omega
    dsimp only [flatP]; rw [flatMap_pair_len, hp_l]
  let D := List.replicate (2 * mW) 0
  have hDlen : D.length = 2 * mW := List.length_replicate
  have hsp : Assn.free (pOut + pref.length) rem =
      (pOut + pref.length ↦ 0) * (pOut + pref.length + 1 ↦ 0) *
      Assn.list (pOut + (pref.length + 2)) (flatP 0 ++ D.drop 0) *
      Assn.free (pOut + (pref.length + 2 + 2 * mW)) (rem - (2 + 2 * mW)) := by
    have h1 := Assn.free_add' (pOut + pref.length) 2 (rem - 2)
    rw [show 2 + (rem - 2) = rem by wr_omega, Assn.free_succ, Assn.free_succ, Assn.free_zero, mul_one] at h1
    have h2 := Assn.free_add (pOut + (pref.length + 2)) (2 * mW) (rem - (2 + 2 * mW))
    rw [show 2 * mW + (rem - (2 + 2 * mW)) = rem - 2 by wr_omega] at h2
    rw [h1, show pOut + pref.length + 1 + 1 = pOut + (pref.length + 2) by wr_omega, h2,
        show pOut + (pref.length + 2) + 2 * mW = pOut + (pref.length + 2 + 2 * mW) by wr_omega]
    simp [flatP, D, mul_assoc]
  sep_apply hsp
  sep_step -- mem[out + pos] := nW
  sep_step -- mem[out + pos + 1] := mW
  sep_step; try subst pos
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pG, pEW, mW, vs_work.length, pVTW, pOm, omW.length, pOut, pref.length + 2, k,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
     k ≤ mW,
     125 * (mW - k) + emitRelabelSliceCost omW.length + 40,
     [Assn.list pG G.encode, Assn.list pEW (edges_work.map Fin.val), Assn.list pVTW vToWork,
      Assn.list pOm omW, Assn.list pOut pref, (pOut + pref.length ↦ vs_work.length),
      (pOut + pref.length + 1 ↦ mW),
      Assn.list (pOut + (pref.length + 2)) (flatP k ++ D.drop (2 * k)),
      Assn.free (pOut + (pref.length + 2 + 2 * mW)) (rem - (2 + 2 * mW))]⟩) with st
  · have hk : k < mW := by wr_omega
    let ek := edges_work[k]'hk
    have hfl_k := hfl_len k (by wr_omega)
    have hcur_l : (flatP k ++ D.drop (2 * k)).length = 2 * mW := by simp [hfl_k, hDlen]; wr_omega
    have hEW_g : (edges_work.map Fin.val)[k]'(by simp; wr_omega) = ek.1 := by simp [ek]
    obtain ⟨hgL, _, hgu, hgv⟩ := graph_encode_edges_getElem G ek.1 ek.2
    have he_eq : G.edges[ek.1]'ek.2 = G.edge ek := rfl
    have heu_idx : G.encode[ek.1 + ek.1 + 2]'(by rw [hgL]; wr_omega) = (G.edge ek).1 := by
      rw [← he_eq]; convert hgu using 2; wr_omega
    have hev_idx : G.encode[ek.1 + ek.1 + 3]'(by rw [hgL]; wr_omega) = (G.edge ek).2 := by
      rw [← he_eq]; convert hgv using 2; wr_omega
    have hu_lt : (G.edge ek).1 < G.n := (hG _ (List.getElem_mem ek.2)).1
    have hv_lt : (G.edge ek).2 < G.n := (hG _ (List.getElem_mem ek.2)).2
    have ⟨hu_mem, hv_mem⟩ := heMem ek (List.getElem_mem hk)
    have hnu_g : vToWork[(G.edge ek).1]'(by wr_omega) = vs_work.idxOf (G.edge ek).1 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hvtwEq _ hu_mem
    have hnv_g : vToWork[(G.edge ek).2]'(by wr_omega) = vs_work.idxOf (G.edge ek).2 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hvtwEq _ hv_mem
    have hset1 : (flatP k ++ D.drop (2 * k)).set (k + k) (vs_work.idxOf (G.edge ek).1) =
        (flatP k ++ [vs_work.idxOf (G.edge ek).1]) ++ D.drop (2 * k + 1) := by
      rw [show k + k = 2 * k by wr_omega]
      exact list_set_pref_at_emit (D := D) (pref := flatP k) (i := 2 * k)
        (v := vs_work.idxOf (G.edge ek).1) hfl_k (by rw [hDlen]; wr_omega)
    have hk_p : k < pairs.length := by simp [pairs]; exact hk
    have hset2 : ((flatP k ++ [vs_work.idxOf (G.edge ek).1]) ++ D.drop (2 * k + 1)).set (k + k + 1)
        (vs_work.idxOf (G.edge ek).2) = flatP (k + 1) ++ D.drop (2 * (k + 1)) := by
      rw [show k + k + 1 = 2 * k + 1 by wr_omega, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega]
      have h1 := list_set_pref_at_emit (D := D) (pref := flatP k ++ [vs_work.idxOf (G.edge ek).1])
        (i := 2 * k + 1) (v := vs_work.idxOf (G.edge ek).2) (by simp [hfl_k]) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1
      dsimp only [flatP]
      rw [List.take_succ_eq_append_getElem hk_p, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      simp [pairs, ek]
    sep_step; (try subst e); rw [hEW_g]
    sep_step; try subst e2
    sep_step; (try subst u); rw [heu_idx]
    sep_step; (try subst v); rw [hev_idx]
    sep_step; (try subst nu); rw [hnu_g]
    sep_step; (try subst nv); rw [hnv_g]
    sep_step; try subst k2
    sep_step; rw [hset1]
    sep_step
  · have htk : pairs.take mW = pairs := List.take_of_length_le (by simp [pairs, mW])
    have hfin : flatP mW ++ D.drop (2 * mW) = pairs.flatMap fun p => [p.1, p.2] := by
      simp [flatP, D, htk]
    have hgenc : (concreteWorkSociety G vs_work edges_work omW).graph.encode =
        [vs_work.length, mW] ++ (pairs.flatMap fun p => [p.1, p.2]) := by
      change [vs_work.length, pairs.length] ++ (pairs.flatMap fun p => [p.1, p.2]) = _
      rw [show pairs.length = mW by simp [pairs, mW]]
    have hjoinG : Assn.list pOut pref * (pOut + pref.length ↦ vs_work.length) *
        (pOut + pref.length + 1 ↦ mW) *
        Assn.list (pOut + (pref.length + 2)) (pairs.flatMap fun p => [p.1, p.2]) =
        Assn.list pOut (pref ++ (concreteWorkSociety G vs_work edges_work omW).graph.encode) := by
      conv_rhs => rw [hgenc, ← List.append_assoc, Assn.list_append, Assn.list_append]
      simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc, mul_assoc]
    rw [hfin]; sep_apply hjoinG
    sep_step; try subst pos
    sep_step; try subst pos
    have hglen : (pref ++ (concreteWorkSociety G vs_work edges_work omW).graph.encode).length =
        pref.length + 2 + 2 * mW := by
      rw [List.length_append, hgenc, List.length_append, flatMap_pair_len]
      simp [pairs]; wr_omega
    rw [show pref.length + 2 + mW + mW = (pref ++ (concreteWorkSociety G vs_work edges_work omW).graph.encode).length by
      wr_omega]
    have hom_lt : ∀ t < omW.length, omW.getD (0 + t) 0 < vToWork.length := fun t ht => by
      rw [Nat.zero_add, List.getD_eq_getElem _ _ ht, hvtwL]
      exact (homMem _ (List.getElem_mem ht)).1
    sep_step from (⟨omW, 0, omW.length, vToWork,
      pref ++ (concreteWorkSociety G vs_work edges_work omW).graph.encode, rem - (2 + 2 * mW)⟩ : EmitRelabInput)
    try subst pos
    have hom_eq : ((omW.drop 0).take omW.length).map (fun v => vToWork.getD v 0) =
        (concreteWorkSociety G vs_work edges_work omW).sites := by
      simp only [List.drop_zero, List.take_length, concreteWorkSociety]
      apply List.map_congr_left
      intro v hv; exact hvtwEq v (homMem v hv).2
    rw [hom_eq, List.append_assoc]
    have hsenc : (concreteWorkSociety G vs_work edges_work omW).graph.encode ++
        encList (concreteWorkSociety G vs_work edges_work omW).sites =
        (concreteWorkSociety G vs_work edges_work omW).encode := rfl
    rw [hsenc, hglen, show pref.length + 2 + 2 * mW + omW.length + 1 =
      pref.length + (2 + 2 * mW + omW.length + 1) by wr_omega, Nat.sub_sub,
      show 2 + 2 * mW + (omW.length + 1) = 2 + 2 * mW + omW.length + 1 by wr_omega]
    sep_step

end MinorDecomp.Wall
