module

public import MinorDecomp.Nest.L107ChildCylBounds
public import MinorDecomp.Nest.L107ChildRefineAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere Slice Loader and Map Refinement Helper (`L107ChildCylPrep`)

Two self-contained Word-RAM helpers for `l107ChildCylCore`:
1. `l107LoadPeelSlices`: reads `(F, fOpen, fOut, nCells, topLen, mLen)` from `sphP` (`B.words`)
   and copies `t0, t1, t2, lab, topCyc, mCyc` into contiguous scratch buffers via `l107CopySlice`.
2. `l107ChildCylBuildMaps`: extracts `topList` and `ctrPorts`, relabels `M_c.lab` into `rcLab`,
   copies the host tables into `tr*`, prepares boundary 2-terminal refinement via `l107PrepRefine`,
   and runs `l107ChildRefineBdry` in place to build `T_c.map`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. `l107LoadPeelSlices`: copy peeling tables & cycles from `B.words` -/

@[expose] public section

/-- Read sphere metadata `[F, fOpen, fOut, nCells, topLen, mLen]` from `sphP` (`B.words`) and
copy `(t0, t1, t2, lab, topCyc, mCyc)` into scratch arrays via `copySliceP`. -/
wram_def l107LoadPeelSlices (copySliceP : ℕ)
    (n, m, sphP, pT0, pT1, pT2, pLab, pTop, pMCyc, metaP) {
  p0 := mem[sphP + 1]
  F := mem[sphP + p0]
  p1 := mem[sphP + 2]
  fOpen := mem[sphP + p1]
  fOut := mem[sphP + p1 + 1]
  nCells := mem[sphP + p1 + 2]
  t0 := copySliceP(sphP, p0 + 1, pT0, F)
  t1 := copySliceP(sphP, p0 + 1 + F, pT1, F)
  t2 := copySliceP(sphP, p0 + 1 + 2 * F, pT2, F)
  t3 := copySliceP(sphP, p0 + 1 + 3 * F, pLab, F)
  topIdx := 3 + 2 * nCells + 2 * (3 * n + 2) + (3 * n + 1)
  topS := mem[sphP + 1 + topIdx]
  topE := mem[sphP + 2 + topIdx]
  topLen := topE - topS
  t4 := copySliceP(sphP, topS, pTop, topLen)
  mem[metaP] := F
  mem[metaP + 1] := fOpen
  mem[metaP + 2] := fOut
  mem[metaP + 3] := nCells
  mem[metaP + 4] := topLen
  if m == 0 {
    mem[metaP + 5] := 0
    return 0
  } else {
    mIdx := 3 + 2 * nCells + 2 * (3 * n + 2) + (m - 1)
    mS := mem[sphP + 1 + mIdx]
    mE := mem[sphP + 2 + mIdx]
    mLen := mE - mS
    t5 := copySliceP(sphP, mS, pMCyc, mLen)
    mem[metaP + 5] := mLen
    return 0
  }
}

def l107LoadPeelSlicesCost (sphLen : ℕ) : ℕ := 120 * sphLen + 350

def l107LoadPeelSlicesSpec (w : ℕ) : Spec L107PeelInput where
  pre := fun s args =>
    let F := s.B.M.F
    let topW := (s.B.Γ (BandSphere.top s.n)).map Fin.val
    let mW := s.mCycWords
    ⨆ (sphP : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ) (metaP : ℕ),
      ⌜args = [s.n, s.m, sphP, pT0, pT1, pT2, pLab, pTop, pMCyc, metaP] ∧ 2 < 2 ^ w ∧
        sphP + s.B.words.length < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pTop + topW.length < 2 ^ w ∧ pMCyc + mW.length < 2 ^ w ∧ metaP + 6 < 2 ^ w⌝ *
      Assn.list sphP s.B.words *
      Assn.free pT0 F * Assn.free pT1 F * Assn.free pT2 F * Assn.free pLab F *
      Assn.free pTop topW.length * Assn.free pMCyc mW.length * Assn.free metaP 6
  post := fun s args ret =>
    let F := s.B.M.F
    let topW := (s.B.Γ (BandSphere.top s.n)).map Fin.val
    let mW := s.mCycWords
    ⨆ (sphP : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ) (metaP : ℕ),
      ⌜args = [s.n, s.m, sphP, pT0, pT1, pT2, pLab, pTop, pMCyc, metaP] ∧ ret = 0⌝ *
      Assn.list sphP s.B.words *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop topW * Assn.list pMCyc mW *
      Assn.list metaP [F, s.B.fOpen.1, s.B.fOut.1, s.B.cells.length, topW.length, mW.length]

end

private lemma l107_free6_pts' (p : ℕ) :
    Assn.free p 6 =
      (p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) * (p + 3 ↦ 0) * (p + 4 ↦ 0) * (p + 5 ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, ← mul_assoc]

set_option maxHeartbeats 800000 in
public theorem l107LoadPeelSlices_meets {w : ℕ} {p : Program} {f copySliceP : ℕ}
    (hp : p.procs[f]? = some (l107LoadPeelSlices copySliceP))
    (hCopy : Meets w p copySliceP ((l107CopySliceSpec w).withCost fun s _ => l107CopySliceCost s.len)) :
    Meets w p f ((l107LoadPeelSlicesSpec w).withCost fun s _ => l107LoadPeelSlicesCost s.B.words.length) := by
  sep_enter s with hw2 hsphP hpT0 hpT1 hpT2 hpLab hpTop hpMCyc hmetaP
  rcases s with ⟨G, n, B, m, hm⟩
  dsimp only [l107LoadPeelSlicesCost, l107CopySliceCost] at *
  let F := B.M.F
  let topW := (B.Γ (BandSphere.top n)).map Fin.val
  let mW := L107PeelInput.mCycWords ⟨G, n, B, m, hm⟩
  have hplen := B.sphParts_length
  have hF_le : 4 * F + 1 ≤ B.words.length := B.sph_F_le_words
  have hp0_lt : 0 < B.parts.length := by wr_omega
  have hp1_lt : 1 < B.parts.length := by wr_omega
  have hps0 : B.words.getD 1 0 = partStart B.parts 0 :=
    encParts_getD_start B.parts (Nat.le_of_lt hp0_lt)
  have hps1 : B.words.getD 2 0 = partStart B.parts 1 :=
    encParts_getD_start B.parts (Nat.le_of_lt hp1_lt)
  have hp0_add : partStart B.parts 0 + (4 * F + 1) ≤ B.words.length := by
    have h := partStart_add_le B.parts hp0_lt
    rw [B.sphParts_getD_map, nodeMap_encode_eq_tables] at h
    simp [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length] at h
    change partStart B.parts 0 + (4 * F + 1) ≤ (encParts B.parts).length; wr_omega
  have hp1_add : partStart B.parts 1 + 3 ≤ B.words.length := by
    have h := partStart_add_le B.parts hp1_lt
    rw [B.sphParts_getD_hdr] at h
    change partStart B.parts 1 + 3 ≤ (encParts B.parts).length; simpa using h
  have hF_get : B.words.getD (partStart B.parts 0) 0 = F := by
    have h := encParts_getD_part B.parts hp0_lt (j := 0) (by rw [B.sphParts_getD_map, nodeMap_encode_eq_tables]; simp)
    rw [show B.words = encParts B.parts from rfl, ← Nat.add_zero (partStart B.parts 0), h,
      B.sphParts_getD_map, nodeMap_encode_eq_tables]; rfl
  have hfOpen_get : B.words.getD (partStart B.parts 1) 0 = B.fOpen.1 := by
    have h := encParts_getD_part B.parts hp1_lt (j := 0) (by rw [B.sphParts_getD_hdr]; simp)
    rw [show B.words = encParts B.parts from rfl, ← Nat.add_zero (partStart B.parts 1), h,
      B.sphParts_getD_hdr]; rfl
  have hfOut_get : B.words.getD (partStart B.parts 1 + 1) 0 = B.fOut.1 := by
    have h := encParts_getD_part B.parts hp1_lt (j := 1) (by rw [B.sphParts_getD_hdr]; simp)
    rw [show B.words = encParts B.parts from rfl, h, B.sphParts_getD_hdr]; rfl
  have hnc_get : B.words.getD (partStart B.parts 1 + 2) 0 = B.cells.length := by
    have h := encParts_getD_part B.parts hp1_lt (j := 2) (by rw [B.sphParts_getD_hdr]; simp)
    rw [show B.words = encParts B.parts from rfl, h, B.sphParts_getD_hdr]; rfl
  have htopPart : B.parts.getD (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) [] = topW := by
    simpa [BandSphere.top, topW] using B.sphParts_getD_Γ (BandSphere.top n)
  have htopIdx : 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1) < B.parts.length := by wr_omega
  have htopS_get : B.words.getD ((3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) + 1) 0 =
      partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) :=
    encParts_getD_start B.parts (Nat.le_of_lt htopIdx)
  have htopE_get : B.words.getD ((3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) + 2) 0 =
      partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1) + 1) := by
    have h := encParts_getD_start B.parts (i := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1) + 1) (by wr_omega)
    exact h
  have htopSub : partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1) + 1) -
      partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) = topW.length := by
    rw [encParts_partStart_sub B.parts htopIdx, htopPart]
  have htopAdd : partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) +
      topW.length ≤ B.words.length := by
    have h := partStart_add_le B.parts htopIdx
    rw [htopPart] at h; exact h
  have htop_le : topW.length ≤ B.words.length := by wr_omega
  have hparts_le : B.parts.length + 2 ≤ B.words.length := by
    unfold BandSphere.words encParts; simp [partStarts_length]
  have hget : ∀ (i : ℕ) (hi : i < B.words.length), B.words[i]'hi = B.words.getD i 0 :=
    fun i hi => (List.getD_eq_getElem B.words 0 hi).symm
  sep_apply (l107_free6_pts' metaP)
  sep_step; rw [hget, hps0] at hp0; subst hp0
  sep_step; rw [hget, hF_get] at hF_1; subst hF_1
  sep_step; rw [hget, hps1] at hp1; subst hp1
  sep_step; rw [hget, hfOpen_get] at hfOpen; subst hfOpen
  sep_step; rw [hget, hfOut_get] at hfOut; subst hfOut
  sep_step; rw [hget, hnc_get] at hnCells; subst hnCells
  sep_step from (⟨B.words, partStart B.parts 0 + 1, F⟩ : L107CopySliceInput)
  sep_apply (show Assn.list pT0 ((B.words.drop (partStart B.parts 0 + 1)).take F) =
      Assn.list pT0 (mapT0Table B.M.toMap) by rw [l107p_words_slice_t0 B])
  sep_step from (⟨B.words, partStart B.parts 0 + 1 + F, F⟩ : L107CopySliceInput)
  sep_apply (show Assn.list pT1 ((B.words.drop (partStart B.parts 0 + 1 + F)).take F) =
      Assn.list pT1 (mapT1Table B.M.toMap) by rw [l107p_words_slice_t1 B])
  sep_step from (⟨B.words, partStart B.parts 0 + 1 + 2 * F, F⟩ : L107CopySliceInput)
  sep_apply (show Assn.list pT2 ((B.words.drop (partStart B.parts 0 + 1 + 2 * F)).take F) =
      Assn.list pT2 (mapT2Table B.M.toMap) by rw [l107p_words_slice_t2 B])
  sep_step from (⟨B.words, partStart B.parts 0 + 1 + 3 * F, F⟩ : L107CopySliceInput)
  sep_apply (show Assn.list pLab ((B.words.drop (partStart B.parts 0 + 1 + 3 * F)).take F) =
      Assn.list pLab (nodeMapLabEnc B.M) by rw [l107_sph_slice_lab B])
  sep_step; subst topIdx
  sep_step
  have htopS' : topS = partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)) := by
    rw [htopS, hget, ← htopS_get]; congr 1; wr_omega
  subst htopS'
  sep_step
  have htopE' : topE = partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1) + 1) := by
    rw [htopE, hget, ← htopE_get]; congr 1; wr_omega
  subst htopE'
  sep_step; rw [htopSub] at htopLen; subst htopLen
  sep_step from (⟨B.words, partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)),
    topW.length⟩ : L107CopySliceInput)
  have htopSlice : (B.words.drop (partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (3 * n + 1)))).take
      topW.length = topW := by
    have h := l107_sph_slice_part B htopIdx
    rwa [htopPart] at h
  rw [htopSlice]
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hmeta_join : ∀ v5,
      (metaP ↦ F) * (metaP + 1 ↦ B.fOpen.1) * (metaP + 2 ↦ B.fOut.1) *
      (metaP + 3 ↦ B.cells.length) * (metaP + 4 ↦ topW.length) * (metaP + 5 ↦ v5) =
      Assn.list metaP [F, B.fOpen.1, B.fOut.1, B.cells.length, topW.length, v5] := fun v5 => by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, ← mul_assoc]
  sep_step
  · -- m = 0
    have hm0 : m = 0 := by wr_omega
    have hmW_nil : mW = [] := by simp [mW, L107PeelInput.mCycWords, hm0]
    sep_step
    sep_apply (hmeta_join 0)
    sep_apply (show Assn.list metaP [F, B.fOpen.1, B.fOut.1, B.cells.length, topW.length, 0] =
        Assn.list metaP [F, B.fOpen.1, B.fOut.1, B.cells.length, topW.length, mW.length] by
      simp [hmW_nil])
    sep_apply (show Assn.free pMCyc mW.length = Assn.list pMCyc mW by simp [hmW_nil])
    sep_step
  · -- m > 0
    have hmpos : 0 < m := by wr_omega
    have hmIdx : 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1) < B.parts.length := by wr_omega
    have hmW_eq : mW = (B.Γ ⟨m - 1, by wr_omega⟩).map Fin.val := by
      simp [mW, L107PeelInput.mCycWords, Nat.ne_of_gt hmpos]
    have hmS_get : B.words.getD ((3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)) + 1) 0 =
        partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)) :=
      encParts_getD_start B.parts (Nat.le_of_lt hmIdx)
    have hmE_get : B.words.getD ((3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)) + 2) 0 =
        partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1) + 1) := by
      have h := encParts_getD_start B.parts (i := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1) + 1) (by wr_omega)
      exact h
    have hmSub : partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1) + 1) -
        partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)) = mW.length := by
      rw [encParts_partStart_sub B.parts hmIdx, B.sphParts_getD_Γ ⟨m - 1, by wr_omega⟩, hmW_eq]
    have hmAdd : partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)) +
        mW.length ≤ B.words.length := by
      have h := partStart_add_le B.parts hmIdx
      rwa [B.sphParts_getD_Γ ⟨m - 1, by wr_omega⟩, ← hmW_eq] at h
    have hmLen_le : mW.length ≤ B.words.length := by wr_omega
    -- Bound topW.length + mW.length ≤ B.words.length since top ≠ m - 1
    have htop_m_sum : topW.length + mW.length ≤ B.words.length := by
      have hne : (BandSphere.top n : Fin (3 * n + 2)) ≠ ⟨m - 1, by wr_omega⟩ := fun h => by
        have := congrArg Fin.val h; simp [BandSphere.top] at this; wr_omega
      have hsub := sum_ofFn_inj_le (fun i : Fin (3 * n + 2) => ((B.Γ i).map Fin.val).length)
        (fun b : Fin 2 => if b.1 = 0 then BandSphere.top n else ⟨m - 1, by wr_omega⟩)
        (fun a b hab => by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab hne
          · exact absurd hab.symm hne
          · rfl)
      have hB := B.sph_Γ_sum_le_words
      simp only [List.map_ofFn, Function.comp_def] at hB
      have h2 := hsub.trans hB
      simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
        Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.add_zero] at h2
      rw [hmW_eq]; exact h2
    sep_step; subst mIdx
    sep_step
    have hmS' : mS = partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)) := by
      rw [hmS, hget, ← hmS_get]; congr 1; wr_omega
    subst hmS'
    sep_step
    have hmE' : mE = partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1) + 1) := by
      rw [hmE, hget, ← hmE_get]; congr 1; wr_omega
    subst hmE'
    sep_step; rw [hmSub] at hmLen; subst hmLen
    sep_step from (⟨B.words, partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)),
      mW.length⟩ : L107CopySliceInput)
    have hmSlice : (B.words.drop (partStart B.parts (3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)))).take
        mW.length = mW := by
      have h := l107_sph_slice_part B hmIdx
      rwa [B.sphParts_getD_Γ ⟨m - 1, by wr_omega⟩, ← hmW_eq] at h
    rw [hmSlice]
    sep_step
    sep_apply (hmeta_join mW.length)
    sep_step

/-! ## 3. `l107ChildCylBuildMaps`: extract traces, relabel host map, refine boundary cells -/

@[expose] public section

/-- Extract `topList` and `ctrPorts`, relabel `M_c.lab` into `rcLab`, copy `(t0, t1, t2, rcLab)`
into `tr*` (capacity `cap`), prepare boundary 2-terminal refinement via `prepRefP`, run `refineP`
in place, and write `[ctrPortsLen, Ftr]` at `res2P`. -/
wram_def l107ChildCylBuildMaps (copyP copySliceP extractP copyLabP prepRefP refineP : ℕ)
    (m, nCells, nSurv, Fc, topLen, mLen, sphP, pLab, pTop, pMCyc, vInvP,
      survKsP, isIntP, otnP, mT0P, mT1P, mT2P, mLabP,
      topBufP, ctrBufP, rcLabP, trT0P, trT1P, trT2P, trLabP, pFaces, pU, pV, res2P) {
  t0 := extractP(pTop, topLen, pLab, topBufP)
  t1 := copyLabP(mLabP, vInvP, rcLabP, Fc)
  t2 := copyP(mT0P, trT0P, Fc)
  t3 := copyP(mT1P, trT1P, Fc)
  t4 := copyP(mT2P, trT2P, Fc)
  t5 := copyP(rcLabP, trLabP, Fc)
  nBdry := prepRefP(sphP, nCells, survKsP, isIntP, nSurv, otnP, vInvP, pFaces, pU, pV)
  Ftr := refineP(trT0P, trT1P, trT2P, trLabP, Fc, pFaces, pU, pV, nBdry)
  mem[res2P + 1] := Ftr
  if m == 0 {
    p2S := mem[sphP + 3]
    p2E := mem[sphP + 4]
    cLen := p2E - p2S
    t6 := copySliceP(sphP, p2S, ctrBufP, cLen)
    mem[res2P] := cLen
    return 0
  } else {
    t6 := extractP(pMCyc, mLen, pLab, ctrBufP)
    mem[res2P] := mLen
    return 0
  }
}

structure L107CylBuildMapsInput where
  m : ℕ
  nCells : ℕ
  sphW : List ℕ
  portsStart : ℕ
  ports : List ℕ
  lab : List ℕ
  topCyc : List ℕ
  mCyc : List ℕ
  vInv : List ℕ
  survKs : List ℕ
  isIntW : List ℕ
  otn : List ℕ
  mLab : List ℕ
  R_c_map : NodeMap
  bdryCells : List Cell
  bdryFaces : Fin bdryCells.length → Fin R_c_map.F
  cap : ℕ

def l107ChildCylBuildMapsCost (Fc topLen ctrLen nSurv : ℕ) : ℕ :=
  280 * Fc + 60 * topLen + 60 * ctrLen + 600 * nSurv + 400

def l107ChildCylBuildMapsSpec (w : ℕ) : Spec L107CylBuildMapsInput where
  pre := fun s args =>
    let Fc := s.R_c_map.F
    let nSurv := s.survKs.length
    let ctrLen := if s.m = 0 then s.ports.length else s.mCyc.length
    let outPR := l107PrepRefineLists s.sphW s.nCells s.survKs s.isIntW s.otn s.vInv
    ⨆ (sphP : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ) (vInvP : ℕ)
      (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (mT0P : ℕ) (mT1P : ℕ) (mT2P : ℕ) (mLabP : ℕ)
      (topBufP : ℕ) (ctrBufP : ℕ) (rcLabP : ℕ)
      (trT0P : ℕ) (trT1P : ℕ) (trT2P : ℕ) (trLabP : ℕ)
      (pFaces : ℕ) (pU : ℕ) (pV : ℕ) (res2P : ℕ),
      ⌜args = [s.m, s.nCells, nSurv, Fc, s.topCyc.length, s.mCyc.length,
          sphP, pLab, pTop, pMCyc, vInvP, survKsP, isIntP, otnP, mT0P, mT1P, mT2P, mLabP,
          topBufP, ctrBufP, rcLabP, trT0P, trT1P, trT2P, trLabP, pFaces, pU, pV, res2P] ∧
        1 < 2 ^ w ∧
        s.isIntW.length = nSurv ∧ s.mLab.length = Fc ∧
        (s.mLab.map fun c => if c = 0 then 0 else s.vInv.getD (c - 1) 0 + 1) =
          nodeMapLabEnc s.R_c_map ∧
        (∀ c ∈ s.mLab, c = 0 ∨ c - 1 < s.vInv.length) ∧
        (∀ v < s.vInv.length, s.vInv.getD v 0 + 1 < 2 ^ w) ∧
        (∀ z ∈ s.topCyc, z < s.lab.length) ∧
        (s.m = 0 → 4 < s.sphW.length ∧ s.sphW.getD 3 0 = s.portsStart ∧
          s.sphW.getD 4 0 = s.portsStart + s.ports.length ∧
          s.portsStart + s.ports.length ≤ s.sphW.length ∧
          (s.sphW.drop s.portsStart).take s.ports.length = s.ports) ∧
        (s.m ≠ 0 → ∀ z ∈ s.mCyc, z < s.lab.length) ∧
        outPR.1 = (List.ofFn fun p : Fin s.bdryCells.length => (s.bdryFaces p).1) ∧
        outPR.2.1 = (s.bdryCells.map fun c => c.ports.getD 0 0) ∧
        outPR.2.2 = (s.bdryCells.map fun c => c.ports.getD 1 0) ∧
        (∀ j < nSurv, s.isIntW.getD j 0 = 0 →
          let k := s.survKs.getD j 0
          4 + s.nCells + k < s.sphW.length ∧
          s.sphW.getD (4 + s.nCells + k) 0 < s.sphW.length ∧
          s.sphW.getD (s.sphW.getD (4 + s.nCells + k) 0) 0 < s.otn.length ∧
          4 + k < s.sphW.length ∧
          s.sphW.getD (4 + k) 0 + 2 < s.sphW.length ∧
          s.sphW.getD (s.sphW.getD (4 + k) 0 + 1) 0 < s.vInv.length ∧
          s.sphW.getD (s.sphW.getD (4 + k) 0 + 2) 0 < s.vInv.length) ∧
        s.R_c_map.IsValid ∧
        (∀ i : Fin s.bdryCells.length, s.bdryCells[i].ports.length = 2) ∧
        (∀ i : Fin s.bdryCells.length, s.bdryCells[i].ports.Nodup) ∧
        (∀ i : Fin s.bdryCells.length, s.R_c_map.AppearsAround (s.bdryFaces i) s.bdryCells[i].ports) ∧
        (∀ i j : Fin s.bdryCells.length, i ≠ j → ¬ s.R_c_map.SameFace (s.bdryFaces i) (s.bdryFaces j)) ∧
        (∀ i : Fin s.bdryCells.length, s.bdryCells[i].ports.getD 0 0 + 1 < 2 ^ w ∧
          s.bdryCells[i].ports.getD 1 0 + 1 < 2 ^ w) ∧
        Fc + 4 * s.bdryCells.length ≤ s.cap ∧ s.cap < 2 ^ w ∧
        s.bdryCells.length ≤ nSurv ∧
        sphP + s.sphW.length < 2 ^ w ∧ pLab + s.lab.length < 2 ^ w ∧
        pTop + s.topCyc.length < 2 ^ w ∧ pMCyc + s.mCyc.length < 2 ^ w ∧
        vInvP + s.vInv.length < 2 ^ w ∧ survKsP + nSurv < 2 ^ w ∧ isIntP + nSurv < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧ mLabP + Fc < 2 ^ w ∧
        topBufP + s.topCyc.length < 2 ^ w ∧ ctrBufP + ctrLen < 2 ^ w ∧ rcLabP + Fc < 2 ^ w ∧
        trT0P + s.cap < 2 ^ w ∧ trT1P + s.cap < 2 ^ w ∧
        trT2P + s.cap < 2 ^ w ∧ trLabP + s.cap < 2 ^ w ∧
        pFaces + nSurv < 2 ^ w ∧ pU + nSurv < 2 ^ w ∧ pV + nSurv < 2 ^ w ∧
        res2P + 2 < 2 ^ w⌝ *
      Assn.list sphP s.sphW * Assn.list pLab s.lab *
      Assn.list pTop s.topCyc * Assn.list pMCyc s.mCyc *
      Assn.list vInvP s.vInv * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn *
      Assn.list mT0P (mapT0Table s.R_c_map.toMap) *
      Assn.list mT1P (mapT1Table s.R_c_map.toMap) *
      Assn.list mT2P (mapT2Table s.R_c_map.toMap) *
      Assn.list mLabP s.mLab *
      Assn.free topBufP s.topCyc.length * Assn.free ctrBufP ctrLen *
      Assn.free rcLabP Fc *
      Assn.free trT0P s.cap * Assn.free trT1P s.cap *
      Assn.free trT2P s.cap * Assn.free trLabP s.cap *
      Assn.free pFaces nSurv * Assn.free pU nSurv * Assn.free pV nSurv *
      Assn.free res2P 2
  post := fun s args ret =>
    let Fc := s.R_c_map.F
    let nSurv := s.survKs.length
    let M_tr := l107ChildRefineList s.R_c_map s.bdryCells s.bdryFaces
    let topList := s.topCyc.map fun z => s.lab.getD z 0 - 1
    let ctrPorts := if s.m = 0 then s.ports else s.mCyc.map fun z => s.lab.getD z 0 - 1
    ⨆ (sphP : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ) (vInvP : ℕ)
      (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (mT0P : ℕ) (mT1P : ℕ) (mT2P : ℕ) (mLabP : ℕ)
      (topBufP : ℕ) (ctrBufP : ℕ) (rcLabP : ℕ)
      (trT0P : ℕ) (trT1P : ℕ) (trT2P : ℕ) (trLabP : ℕ)
      (pFaces : ℕ) (pU : ℕ) (pV : ℕ) (res2P : ℕ),
      ⌜args = [s.m, s.nCells, nSurv, Fc, s.topCyc.length, s.mCyc.length,
          sphP, pLab, pTop, pMCyc, vInvP, survKsP, isIntP, otnP, mT0P, mT1P, mT2P, mLabP,
          topBufP, ctrBufP, rcLabP, trT0P, trT1P, trT2P, trLabP, pFaces, pU, pV, res2P] ∧
        ret = 0⌝ *
      Assn.list sphP s.sphW * Assn.list pLab s.lab *
      Assn.list pTop s.topCyc * Assn.list pMCyc s.mCyc *
      Assn.list vInvP s.vInv * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn *
      Assn.list mT0P (mapT0Table s.R_c_map.toMap) *
      Assn.list mT1P (mapT1Table s.R_c_map.toMap) *
      Assn.list mT2P (mapT2Table s.R_c_map.toMap) *
      Assn.list mLabP s.mLab *
      Assn.list topBufP topList * Assn.list ctrBufP ctrPorts *
      Assn.list rcLabP (nodeMapLabEnc s.R_c_map) *
      Assn.list trT0P (mapT0Table M_tr.toMap) * Assn.free (trT0P + M_tr.F) (s.cap - M_tr.F) *
      Assn.list trT1P (mapT1Table M_tr.toMap) * Assn.free (trT1P + M_tr.F) (s.cap - M_tr.F) *
      Assn.list trT2P (mapT2Table M_tr.toMap) * Assn.free (trT2P + M_tr.F) (s.cap - M_tr.F) *
      Assn.list trLabP (nodeMapLabEnc M_tr) * Assn.free (trLabP + M_tr.F) (s.cap - M_tr.F) *
      Assn.block pFaces nSurv * Assn.block pU nSurv * Assn.block pV nSurv *
      Assn.list res2P [ctrPorts.length, M_tr.F]

end

private lemma tab_eq_table_append_zero (cap : ℕ) (M : NodeMap) (hcap : M.F ≤ cap) :
    tab cap M.t0N = mapT0Table M.toMap ++ List.replicate (cap - M.F) 0 ∧
    tab cap M.t1N = mapT1Table M.toMap ++ List.replicate (cap - M.F) 0 ∧
    tab cap M.t2N = mapT2Table M.toMap ++ List.replicate (cap - M.F) 0 ∧
    tab cap M.labN = nodeMapLabEnc M ++ List.replicate (cap - M.F) 0 := by
  have haux : ∀ (f : ℕ → ℕ) (xs : List ℕ) (hxs : xs.length = M.F),
      (∀ i (hi : i < M.F), xs[i]'(by wr_omega) = f i) → (∀ i, M.F ≤ i → f i = 0) →
      tab cap f = xs ++ List.replicate (cap - M.F) 0 := by
    intro f xs hxs hlt hge
    apply List.ext_getElem (by simp [tab, hxs]; wr_omega)
    intro i h1 _
    simp only [tab, List.getElem_map, List.getElem_range]
    by_cases hi : i < M.F
    · rw [List.getElem_append_left (by wr_omega)]; exact (hlt i hi).symm
    · rw [List.getElem_append_right (by wr_omega), List.getElem_replicate]; exact hge i (by wr_omega)
  refine ⟨haux M.t0N (mapT0Table M.toMap) (mapT0Table_length _)
      (fun i hi => by simp [mapT0Table, Map.t0N, hi])
      (fun i hi => by simp [Map.t0N, show ¬ i < M.F by wr_omega]),
    haux M.t1N (mapT1Table M.toMap) (mapT1Table_length _)
      (fun i hi => by simp [mapT1Table, Map.t1N, hi])
      (fun i hi => by simp [Map.t1N, show ¬ i < M.F by wr_omega]),
    haux M.t2N (mapT2Table M.toMap) (mapT2Table_length _)
      (fun i hi => by simp [mapT2Table, Map.t2N, hi])
      (fun i hi => by simp [Map.t2N, show ¬ i < M.F by wr_omega]),
    haux M.labN (nodeMapLabEnc M) (nodeMapLabEnc_length _)
      (fun i hi => by simp [nodeMapLabEnc, tab])
      (fun i hi => by simp [NodeMap.labN, show ¬ i < M.F by wr_omega])⟩

set_option maxHeartbeats 1200000 in
public theorem l107ChildCylBuildMaps_meets {w : ℕ} {p : Program}
    {f copyP copySliceP extractP copyLabP prepRefP refineP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylBuildMaps copyP copySliceP extractP copyLabP prepRefP refineP))
    (hCopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hSlice : Meets w p copySliceP ((l107CopySliceSpec w).withCost fun s _ => l107CopySliceCost s.len))
    (hExt : Meets w p extractP ((l107ExtractTraceLabelsSpec w).withCost fun x _ =>
      l107ExtractTraceLabelsCost x.1.length))
    (hLab : Meets w p copyLabP ((l107CopyLabMapSpec w).withCost fun x _ => l107CopyLabMapCost x.1.length))
    (hPrep : Meets w p prepRefP ((l107PrepRefineSpec w).withCost fun s _ =>
      l107PrepRefineCost s.survKs.length))
    (hRef : Meets w p refineP ((l107ChildRefineBdrySpec w).withCost fun s _ =>
      l107ChildRefineBdryCost s.M.F s.cells.length)) :
    Meets w p f ((l107ChildCylBuildMapsSpec w).withCost fun s _ =>
      l107ChildCylBuildMapsCost s.R_c_map.F s.topCyc.length
        (if s.m = 0 then s.ports.length else s.mCyc.length) s.survKs.length) := by
  sep_enter s with hw1 hisL hmLabL hmLabEq hmLabD hvInvW htopD hm0D hmPosD ho1 ho21 ho22 hprD
    hMVal hlen2 hnd happ hdisj hpW hcap hcapW hbdryLe
    hsphP hpLab hpTop hpMCyc hvInvP hskP hisP hotnP hmLabP htopBufP hctrBufP hrcLabP
    htr0P htr1P htr2P htrLabP hpFP hpUP hpVP hres2P
  rcases s with ⟨m, nCells, sphW, portsStart, ports, lab, topCyc, mCyc, vInv, survKs, isIntW, otn,
    mLab, R_c_map, bdryCells, bdryFaces, cap⟩
  dsimp only [l107ChildCylBuildMapsCost, l107CopySliceCost, l107ExtractTraceLabelsCost,
    l107CopyLabMapCost, l107PrepRefineCost, l107ChildRefineBdryCost] at *
  let Fc := R_c_map.F
  let nSurv := survKs.length
  let M_tr := l107ChildRefineList R_c_map bdryCells bdryFaces
  have hMtrF : M_tr.F = Fc + 4 * bdryCells.length := l107ChildRefineList_F R_c_map bdryCells bdryFaces
  have hsplit_tr : ∀ a, Assn.free a cap =
      Assn.list a (List.replicate Fc 0) * Assn.free (a + Fc) (cap - Fc) := fun a => by
    rw [l107_free_split_sub a Fc cap (by wr_omega)]; rfl
  sep_apply (hsplit_tr trT0P)
  sep_apply (hsplit_tr trT1P)
  sep_apply (hsplit_tr trT2P)
  sep_apply (hsplit_tr trLabP)
  sep_apply (show Assn.free res2P 2 = (res2P ↦ 0) * (res2P + 1 ↦ 0) by
    simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one])
  -- 1. Extract topList
  sep_step from (topCyc, lab)
  -- 2. Relabel M_c.lab into rcLabP
  sep_step from (mLab, vInv)
  rw [hmLabEq]
  -- 3. Copy mT0..mT2, rcLab into trT0..trLab
  have ht0L := mapT0Table_length R_c_map.toMap
  have ht1L := mapT1Table_length R_c_map.toMap
  have ht2L := mapT2Table_length R_c_map.toMap
  have hlbL := nodeMapLabEnc_length R_c_map
  sep_step from (mapT0Table R_c_map.toMap, List.replicate Fc 0)
  sep_step from (mapT1Table R_c_map.toMap, List.replicate Fc 0)
  sep_step from (mapT2Table R_c_map.toMap, List.replicate Fc 0)
  sep_step from (nodeMapLabEnc R_c_map, List.replicate Fc 0)
  -- Join into `tab cap R_c_map.*`
  obtain ⟨htab0, htab1, htab2, htabL⟩ := tab_eq_table_append_zero cap R_c_map (by wr_omega)
  sep_apply (show Assn.list trT0P (mapT0Table R_c_map.toMap) * Assn.free (trT0P + Fc) (cap - Fc) =
      Assn.list trT0P (tab cap R_c_map.t0N) by rw [htab0, Assn.list_append, ht0L]; rfl)
  sep_apply (show Assn.list trT1P (mapT1Table R_c_map.toMap) * Assn.free (trT1P + Fc) (cap - Fc) =
      Assn.list trT1P (tab cap R_c_map.t1N) by rw [htab1, Assn.list_append, ht1L]; rfl)
  sep_apply (show Assn.list trT2P (mapT2Table R_c_map.toMap) * Assn.free (trT2P + Fc) (cap - Fc) =
      Assn.list trT2P (tab cap R_c_map.t2N) by rw [htab2, Assn.list_append, ht2L]; rfl)
  sep_apply (show Assn.list trLabP (nodeMapLabEnc R_c_map) * Assn.free (trLabP + Fc) (cap - Fc) =
      Assn.list trLabP (tab cap R_c_map.labN) by rw [htabL, Assn.list_append, hlbL]; rfl)
  -- 4. Prepare boundary refinement arrays
  let facesL := List.ofFn fun p : Fin bdryCells.length => (bdryFaces p).1
  let uL := bdryCells.map fun c => c.ports.getD 0 0
  let vL := bdryCells.map fun c => c.ports.getD 1 0
  have ho1' : facesL = (l107PrepRefineLists sphW nCells survKs isIntW otn vInv).1 := ho1.symm
  have ho21' : uL = (l107PrepRefineLists sphW nCells survKs isIntW otn vInv).2.1 := ho21.symm
  have ho22' : vL = (l107PrepRefineLists sphW nCells survKs isIntW otn vInv).2.2 := ho22.symm
  sep_step from (⟨sphW, nCells, survKs, isIntW, otn, vInv, facesL, uL, vL⟩ : L107PrepRefineInput)
  -- 5. Refine boundary cells in place
  sep_step from (⟨R_c_map, cap, bdryCells, bdryFaces⟩ : L107RefineBdryInput)
  -- Split `tab cap M_tr.*` back into `table ++ free (cap - M_tr.F)`
  obtain ⟨htr0, htr1, htr2, htrL⟩ := tab_eq_table_append_zero cap M_tr (by wr_omega)
  sep_apply (show Assn.list trT0P (tab cap M_tr.t0N) =
      Assn.list trT0P (mapT0Table M_tr.toMap) * Assn.free (trT0P + M_tr.F) (cap - M_tr.F) by
    rw [htr0, Assn.list_append, mapT0Table_length]; rfl)
  sep_apply (show Assn.list trT1P (tab cap M_tr.t1N) =
      Assn.list trT1P (mapT1Table M_tr.toMap) * Assn.free (trT1P + M_tr.F) (cap - M_tr.F) by
    rw [htr1, Assn.list_append, mapT1Table_length]; rfl)
  sep_apply (show Assn.list trT2P (tab cap M_tr.t2N) =
      Assn.list trT2P (mapT2Table M_tr.toMap) * Assn.free (trT2P + M_tr.F) (cap - M_tr.F) by
    rw [htr2, Assn.list_append, mapT2Table_length]; rfl)
  sep_apply (show Assn.list trLabP (tab cap M_tr.labN) =
      Assn.list trLabP (nodeMapLabEnc M_tr) * Assn.free (trLabP + M_tr.F) (cap - M_tr.F) by
    rw [htrL, Assn.list_append, nodeMapLabEnc_length]; rfl)
  -- Merge pFaces, pU, pV into Assn.block
  have hmerge_b : ∀ a (xs : List ℕ), xs.length ≤ nSurv →
      Assn.list a xs * Assn.free (a + xs.length) (nSurv - xs.length) ≤
        Assn.block a nSurv := fun a xs hxs => by
    calc _ ≤ Assn.block a xs.length * Assn.block (a + xs.length) (nSurv - xs.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
      _ = Assn.block a nSurv := by rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply (hmerge_b pFaces facesL (by simpa [facesL] using hbdryLe))
  sep_apply (hmerge_b pU uL (by simpa [uL] using hbdryLe))
  sep_apply (hmerge_b pV vL (by simpa [vL] using hbdryLe))
  sep_step
  -- 6. Branch on m == 0 for ctrPorts
  sep_step
  · have hm0 : m = 0 := by wr_omega
    obtain ⟨h4lt, hg3, hg4, hadd, hslice⟩ := hm0D hm0
    have hg3' : sphW[3]'(by wr_omega) = portsStart := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hg3
    have hg4' : sphW[4]'(by wr_omega) = portsStart + ports.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hg4
    simp only [hm0, ↓reduceIte] at hctrBufP ⊢
    sep_step; rw [hg3']
    sep_step; rw [hg4']
    sep_step
    sep_step from (⟨sphW, portsStart, ports.length⟩ : L107CopySliceInput)
    rw [hslice]
    sep_step
    sep_apply (show (res2P ↦ ports.length) * (res2P + 1 ↦ M_tr.F) =
        Assn.list res2P [ports.length, M_tr.F] by
      simp only [Assn.list_cons, Assn.list_nil, mul_one])
    sep_step
  · have hmne : m ≠ 0 := by wr_omega
    have hmCycD := hmPosD hmne
    simp only [hmne, ↓reduceIte] at hctrBufP ⊢
    sep_step from (mCyc, lab)
    sep_step
    sep_apply (show (res2P ↦ mCyc.length) * (res2P + 1 ↦ M_tr.F) =
        Assn.list res2P [(mCyc.map fun z => lab.getD z 0 - 1).length, M_tr.F] by
      simp only [List.length_map, Assn.list_cons, Assn.list_nil, mul_one])
    sep_step
    simp only [hmne, ↓reduceIte, M_tr]

end MinorDecomp
