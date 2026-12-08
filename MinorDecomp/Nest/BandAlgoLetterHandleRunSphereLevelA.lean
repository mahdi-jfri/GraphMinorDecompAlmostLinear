/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoCropProcs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 4a: Level Contact Finder (`lhRunSphContacts`)

Marks `Ci.verts` in a reusable zeroed mask `pMask` (`N` words) via `lcSetSlice`, runs
`cropLastInMask` on all 8 level radial paths in a `for j in 0 .. 8` loop to record both their
contact indices (`pOutIdx[0..7]`) and contact vertices (`pOutVert[0..7]`), and clears `pMask` back
to all zeros via `lcSetSlice`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphContacts`. -/
structure LhRunSphContactsInput where
  ciVerts : List ℕ
  N : ℕ
  radVs : List (List ℕ)
  radVPtrs : List ℕ

/-- Linear cost bound for `lhRunSphContacts`. -/
def lhRunSphContactsCost (ciLen flatRadLen : ℕ) : ℕ :=
  110 * ciLen + 120 * flatRadLen + 1800

/-- Precondition bundle for `lhRunSphContacts`. -/
structure LhRunSphContactsValid (w : ℕ) (x : LhRunSphContactsInput)
    (pCV pMask pRadVP pRadVL pOutIdx pOutVert : ℕ) : Prop where
  hR8 : x.radVs.length = 8
  hRP8 : x.radVPtrs.length = 8
  hRPos : ∀ j < 8, 0 < (x.radVs.getD j []).length
  hCiLt : ∀ v ∈ x.ciVerts, v < x.N
  hRadLt : ∀ j < 8, ∀ v ∈ x.radVs.getD j [], v < x.N
  hpCV : pCV + x.ciVerts.length < 2 ^ w
  hpMask : pMask + x.N < 2 ^ w
  hpRadVP : pRadVP + 8 < 2 ^ w
  hpRadVL : pRadVL + 8 < 2 ^ w
  hRadFit : ∀ j < 8, x.radVPtrs.getD j 0 + (x.radVs.getD j []).length < 2 ^ w
  hpOutIdx : pOutIdx + 8 < 2 ^ w
  hpOutVert : pOutVert + 8 < 2 ^ w
  hw2 : 2 < 2 ^ w

/-- Mark `Ci.verts`, compute the 8 radial contact indices and vertices, and clear `pMask`. -/
wram_def lhRunSphContacts (setSliceP lastInMaskP : ℕ)
    (pCV, lenC, pMask, N, pRadVP, pRadVL, pOutIdx, pOutVert) {
  d0 := setSliceP(pCV, 0, lenC, pMask, N, 1)
  for j in 0 .. 8 {
    pV := mem[pRadVP + j]
    lV := mem[pRadVL + j]
    k := lastInMaskP(pMask, pV, lV)
    u := mem[pV + k]
    mem[pOutIdx + j] := k
    mem[pOutVert + j] := u
  }
  d1 := setSliceP(pCV, 0, lenC, pMask, N, 0)
  return 0
}

/-- Specification of `lhRunSphContacts`. -/
def lhRunSphContactsSpec (w : ℕ) : Spec LhRunSphContactsInput where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pMask : ℕ) (pRadVP : ℕ) (pRadVL : ℕ) (pOutIdx : ℕ) (pOutVert : ℕ),
      ⌜args = [pCV, x.ciVerts.length, pMask, x.N, pRadVP, pRadVL, pOutIdx, pOutVert] ∧
        LhRunSphContactsValid w x pCV pMask pRadVP pRadVL pOutIdx pOutVert⌝ *
      Assn.list pCV x.ciVerts *
      Assn.list pMask (List.replicate x.N 0) *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadVL (x.radVs.map List.length) *
      lhRunListArrAssn x.radVPtrs x.radVs *
      Assn.free pOutIdx 8 *
      Assn.free pOutVert 8
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pMask : ℕ) (pRadVP : ℕ) (pRadVL : ℕ) (pOutIdx : ℕ) (pOutVert : ℕ),
      let mask := markListMask x.N x.ciVerts
      let idxs := x.radVs.map (lastIdxInMask mask)
      let verts := x.radVs.map fun vs => vs.getD (lastIdxInMask mask vs) 0
      ⌜args = [pCV, x.ciVerts.length, pMask, x.N, pRadVP, pRadVL, pOutIdx, pOutVert] ∧
        ret = 0⌝ *
      Assn.list pCV x.ciVerts *
      Assn.list pMask (List.replicate x.N 0) *
      Assn.list pRadVP x.radVPtrs *
      Assn.list pRadVL (x.radVs.map List.length) *
      lhRunListArrAssn x.radVPtrs x.radVs *
      Assn.list pOutIdx idxs *
      Assn.list pOutVert verts

end

public lemma lhRun_lastIdxInMaskAux_lt (mask : List ℕ) (vs : List ℕ) (idx best : ℕ)
    (hbest : best < idx + vs.length) :
    lastIdxInMaskAux mask vs idx best < idx + vs.length := by
  induction vs generalizing idx best with
  | nil => simpa [lastIdxInMaskAux] using hbest
  | cons v rest ih =>
    simp only [lastIdxInMaskAux, List.length_cons] at hbest ⊢
    have h1 : idx + 1 + rest.length = idx + (rest.length + 1) := by wr_omega
    rw [← h1]
    apply ih
    split_ifs <;> wr_omega

public lemma lhRun_lastIdxInMask_lt (mask vs : List ℕ) (hpos : 0 < vs.length) :
    lastIdxInMask mask vs < vs.length := by
  simpa [lastIdxInMask] using lhRun_lastIdxInMaskAux_lt mask vs 0 0 (by wr_omega)

private lemma lhRun_lcSetFold_getD (xs : List ℕ) (val : ℕ) :
    ∀ (acc : List ℕ) (u : ℕ), u < acc.length →
      (lcSetFold xs val acc).getD u 0 = if u ∈ xs then val else acc.getD u 0 := by
  induction xs with
  | nil => intro acc u _; simp [lcSetFold]
  | cons v rest ih =>
    intro acc u hu
    change (lcSetFold rest val (if v < acc.length then acc.set v val else acc)).getD u 0 = _
    have hlen : (if v < acc.length then acc.set v val else acc).length = acc.length := by
      split_ifs <;> simp
    rw [ih _ u (by wr_omega)]
    by_cases hmem : u ∈ rest
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, hu]
        rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_set_self]
      · simp only [huv, ↓reduceIte]
        split_ifs with hv
        · rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_set_ne (Ne.symm huv),
            ← List.getD_eq_getElem _ _ hu]
        · rfl

private lemma lhRun_lcSetFold_one_eq_markListMask (N : ℕ) (vs : List ℕ) :
    lcSetFold vs 1 (List.replicate N 0) = markListMask N vs := by
  apply List.ext_getElem (by rw [lcSetFold_length, List.length_replicate]; simp [markListMask])
  intro u hu1 hu2
  have huN : u < N := by simpa [markListMask] using hu2
  rw [← List.getD_eq_getElem _ _ hu1, lhRun_lcSetFold_getD vs 1 (List.replicate N 0) u (by simp [huN])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with hm
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp [huN]), List.getElem_replicate]

private lemma lhRun_lcSetFold_zero_clear (vs : List ℕ) (N : ℕ) :
    lcSetFold vs 0 (markListMask N vs) = List.replicate N 0 := by
  have hml : (markListMask N vs).length = N := by simp [markListMask]
  apply List.ext_getElem (by rw [lcSetFold_length, hml, List.length_replicate])
  intro u hu1 hu2
  have huN : u < N := by simpa using hu2
  rw [List.getElem_replicate, ← List.getD_eq_getElem _ _ hu1,
    lhRun_lcSetFold_getD vs 0 (markListMask N vs) u (by wr_omega)]
  split_ifs with hm
  · rfl
  · rw [List.getD_eq_getElem _ _ (by wr_omega)]
    simp [markListMask, hm]

set_option maxHeartbeats 600000 in
/-- Verification of `lhRunSphContacts`. -/
public theorem lhRunSphContacts_meets {w : ℕ} {p : Program} {fn setSliceP lastInMaskP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphContacts setSliceP lastInMaskP))
    (hSet : Meets w p setSliceP ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hLast : Meets w p lastInMaskP ((cropLastInMaskSpec w).withCost fun x _ =>
      cropLastInMaskCost x.2.length)) :
    Meets w p fn ((lhRunSphContactsSpec w).withCost fun x _ =>
      lhRunSphContactsCost x.ciVerts.length x.radVs.flatten.length) := by
  sep_enter x with hVal
  rcases x with ⟨ciVerts, N, radVs, radVPtrs⟩
  obtain ⟨hR8, hRP8, hRPos, hCiLt, hRadLt, hpCV, hpMask, hpRadVP, hpRadVL, hRadFit,
    hpOutIdx, hpOutVert, hw2⟩ := hVal
  change radVs.length = 8 at hR8
  change radVPtrs.length = 8 at hRP8
  dsimp only [lhRunSphContactsCost] at *
  wr_set mask := markListMask N ciVerts
  have hMaskLen : mask.length = N := by simp [mask, markListMask]
  sep_step from (ciVerts, 0, ciVerts.length, List.replicate N 0, 1)
  have hDropTake : (ciVerts.drop 0).take ciVerts.length = ciVerts := by simp
  sep_apply (show Assn.list pMask (lcSetFold ((ciVerts.drop 0).take ciVerts.length) 1
      (List.replicate N 0)) = Assn.list pMask mask by
    rw [hDropTake]; exact congrArg (Assn.list pMask) (lhRun_lcSetFold_one_eq_markListMask N ciVerts))
  let idxs := radVs.map (lastIdxInMask mask)
  let verts := radVs.map fun vs => vs.getD (lastIdxInMask mask vs) 0
  let prefI (j : ℕ) : List ℕ := idxs.take j ++ List.replicate (8 - j) 0
  let prefV (j : ℕ) : List ℕ := verts.take j ++ List.replicate (8 - j) 0
  sep_apply (show Assn.free pOutIdx 8 = Assn.list pOutIdx (prefI 0) by rfl)
  sep_apply (show Assn.free pOutVert 8 = Assn.list pOutVert (prefV 0) by rfl)
  let remCost (j : ℕ) : ℕ :=
    120 * (radVs.drop j).flatten.length + 140 * (8 - j) + 55 * ciVerts.length + 100
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCV, ciVerts.length, pMask, N, pRadVP, pRadVL, pOutIdx, pOutVert, 0, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2, 0],
     j ≤ 8, remCost j,
     [Assn.list pCV ciVerts, Assn.list pMask mask,
      Assn.list pRadVP radVPtrs, Assn.list pRadVL (radVs.map List.length),
      lhRunListArrAssn radVPtrs radVs,
      Assn.list pOutIdx (prefI j), Assn.list pOutVert (prefV j)]⟩)
    with ⟨pV0, lV0, k0, u0⟩
  · have hj : j < 8 := by wr_omega
    have hSplit := lhRunListArrAssn_split radVPtrs radVs (i := j) (by wr_omega) (by wr_omega)
    sep_apply hSplit
    sep_step; sep_step
    subst_vars
    have hpVeq : radVPtrs[j]'(by wr_omega) = radVPtrs.getD j 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hVseq : radVs[j]'(by wr_omega) = radVs.getD j [] :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hRadLtJ : ∀ v ∈ radVs[j]'(by wr_omega), v < mask.length := fun v hv => by
      rw [hMaskLen]; exact hRadLt j hj v (by rw [← hVseq]; exact hv)
    have hRadFitJ : radVPtrs[j]'(by wr_omega) + (radVs[j]'(by wr_omega)).length < 2 ^ w := by
      rw [hpVeq, hVseq]; exact hRadFit j hj
    sep_step from (mask, radVs[j]'(by wr_omega))
    subst hk
    have hkLt : lastIdxInMask mask (radVs[j]'(by wr_omega)) < (radVs[j]'(by wr_omega)).length :=
      lhRun_lastIdxInMask_lt mask _ (by rw [hVseq]; exact hRPos j hj)
    have hPIlen : (prefI j).length = 8 := by simp [prefI, idxs, hR8]; wr_omega
    have hPVlen : (prefV j).length = 8 := by simp [prefV, verts, hR8]; wr_omega
    sep_step
    sep_apply hSplit.symm
    have hSetI : (prefI j).set j (lastIdxInMask mask (radVs[j]'(by wr_omega))) = prefI (j + 1) := by
      dsimp only [prefI]
      have hsub : 8 - j = 1 + (8 - (j + 1)) := by wr_omega
      have htlen : (idxs.take j).length = j := by simp [idxs, hR8]; wr_omega
      rw [hsub, List.replicate_add, List.replicate_one, List.set_append]
      simp only [htlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.cons_append,
        List.nil_append, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem (by simp [idxs, hR8]; wr_omega)]
      simp [idxs, List.append_assoc]
    have hSetV : (prefV j).set j
        ((radVs[j]'(by wr_omega))[lastIdxInMask mask (radVs[j]'(by wr_omega))]'hkLt) =
        prefV (j + 1) := by
      dsimp only [prefV]
      have hsub : 8 - j = 1 + (8 - (j + 1)) := by wr_omega
      have htlen : (verts.take j).length = j := by simp [verts, hR8]; wr_omega
      rw [hsub, List.replicate_add, List.replicate_one, List.set_append]
      simp only [htlen, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.cons_append,
        List.nil_append, List.set_cons_zero]
      rw [List.take_succ_eq_append_getElem (by simp [verts, hR8]; wr_omega)]
      simp only [verts, List.getElem_map, List.getD_eq_getElem _ _ hkLt, List.append_assoc,
        List.singleton_append]
    have hDropStep : (radVs.drop j).flatten.length =
        (radVs[j]'(by wr_omega)).length + (radVs.drop (j + 1)).flatten.length := by
      rw [List.drop_eq_getElem_cons (by wr_omega), List.flatten_cons, List.length_append]
    sep_step
    sep_apply (show Assn.list pOutIdx _ = Assn.list pOutIdx (prefI (j + 1)) from
      congrArg (Assn.list pOutIdx) hSetI)
    subst hu
    sep_step
    dsimp only [remCost, cropLastInMaskCost]; rw [hDropStep]; wr_omega
  · sep_step from (ciVerts, 0, ciVerts.length, mask, 0)
    have hClear : lcSetFold ((ciVerts.drop 0).take ciVerts.length) 0 mask = List.replicate N 0 := by
      rw [hDropTake]; exact lhRun_lcSetFold_zero_clear ciVerts N
    sep_apply (show Assn.list pMask _ = Assn.list pMask (List.replicate N 0) by rw [hClear])
    have hPI8 : prefI 8 = idxs := by simp [prefI, idxs, hR8]
    have hPV8 : prefV 8 = verts := by simp [prefV, verts, hR8]
    sep_apply (show Assn.list pOutIdx (prefI 8) = Assn.list pOutIdx idxs by rw [hPI8])
    sep_apply (show Assn.list pOutVert (prefV 8) = Assn.list pOutVert verts by rw [hPV8])
    sep_step
    dsimp only [remCost]; wr_omega
  · dsimp only [remCost]; simp only [List.drop_zero]; wr_omega

end MinorDecomp
