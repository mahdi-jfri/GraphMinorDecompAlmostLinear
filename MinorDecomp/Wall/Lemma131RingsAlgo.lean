module

public import MinorDecomp.Wall.Lemma131WorkAlgo
public import MinorDecomp.Wall.Lemma131WallCycles
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Working-Cell and Nest-Cycle Encoders for Lemma 13.1

This file supplies the deterministic parameter-linear Word-RAM procedures that serialize the
non-vortex cells of `R_work` and extract and encode the `σ` concentric nest cycles `C_work`
(layers `4 .. σ + 3`) of the flat subwall `B` inside `S_work` for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `emitWorkOrdCells`: iterates `emitCellRelabel` over `annIdxs0` using bucket `t + 1` of the
  `edges_work` CSR (`O(kAnn + totalCellEnc + 1)`), matching
  `(annIdxs0.map concreteWorkOrdCell).flatMap Cell.encode`.
- `emitRelabCycle`: writes `Cycle.encode ⟨vs.map vToWork, es⟩` at `out + pos` via
  `emitRelabelSlice` + `emitSlice`.
- `zeroFour`: clears four scratch prefixes `(p1, n1), …, (p4, n4)` back to `Assn.free` via
  `zeroArr`.
- `liftOneRing` / `liftAllRings`: traces layers `ell = 4 .. σ + 3` of `B` using
  `emitLayerCoords`, `traceWallCoordCycle` (with `eMap = eToWork`), `emitRelabCycle`, and
  `zeroFour`, writing `encodeCycles C_work` in `O(σ * (h + G.m) + 1)` time.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. `emitWorkOrdCells`: Emit `(annIdxs0.map concreteWorkOrdCell).flatMap Cell.encode` -/

@[expose] public section

/-- Emit the `k = idxs.length` non-vortex cells of `R_work` (reading bucket `t + 1` for cell `t`
and relabeling `ports`/`verts` through `vToWork`), returning the new `pos`. -/
wram_def emitWorkOrdCells (emitCellRelP : ℕ)
    (idxsPtr, k, pOff, pDat, vOff, vDat, bOff, bDat, cFacePtr, vToWorkPtr, out, pos) {
  for t in 0 .. k {
    i := mem[idxsPtr + t]
    p0 := mem[pOff + i]; p1 := mem[pOff + i + 1]; pLen := p1 - p0
    v0 := mem[vOff + i]; v1 := mem[vOff + i + 1]; vLen := v1 - v0
    b1 := t + 1
    e0 := mem[bOff + b1]; e1 := mem[bOff + b1 + 1]; eLen := e1 - e0
    fc := mem[cFacePtr + i]
    pos := emitCellRelP(pDat, p0, pLen, vDat, v0, vLen, bDat, e0, eLen, fc, vToWorkPtr, out, pos)
    b1 := 0
  }
  return pos
}

structure EmitWorkOrdInput where
  idxs : List ℕ
  nC : ℕ
  (fP fV fE : ℕ → List ℕ)
  (cellFace vToWork pref : List ℕ)
  rem : ℕ

def EmitWorkOrdInput.mkCell (s : EmitWorkOrdInput) (t : ℕ) : Cell :=
  let i := s.idxs.getD t 0
  { ports := (s.fP i).map (fun v => s.vToWork.getD v 0)
    verts := (s.fV i).map (fun v => s.vToWork.getD v 0)
    edges := s.fE (t + 1)
    face := s.cellFace.getD i 0 }

def EmitWorkOrdInput.encoded (s : EmitWorkOrdInput) (m : ℕ) : List ℕ :=
  ((List.range m).map s.mkCell).flatMap Cell.encode

def emitWorkOrdCellsSpec (w : ℕ) : Spec EmitWorkOrdInput where
  pre := fun s args =>
    let k := s.idxs.length
    let enc := s.encoded k
    ⨆ (pIdxs : ℕ) (pPO : ℕ) (pPD : ℕ) (pVO : ℕ) (pVD : ℕ) (pBO : ℕ) (pBD : ℕ)
      (pCF : ℕ) (pVTW : ℕ) (pOut : ℕ),
      ⌜args = [pIdxs, k, pPO, pPD, pVO, pVD, pBO, pBD, pCF, pVTW, pOut, s.pref.length] ∧
        s.cellFace.length = s.nC ∧
        (∀ i ∈ s.idxs, i < s.nC ∧
          (∀ v ∈ s.fP i, v < s.vToWork.length) ∧
          (∀ v ∈ s.fV i, v < s.vToWork.length) ∧
          s.cellFace.getD i 0 < 2 ^ w) ∧
        enc.length ≤ s.rem ∧
        pIdxs + k < 2 ^ w ∧
        pPO + s.nC + 1 < 2 ^ w ∧ pPD + start s.fP s.nC < 2 ^ w ∧
        pVO + s.nC + 1 < 2 ^ w ∧ pVD + start s.fV s.nC < 2 ^ w ∧
        pBO + (k + 1) + 1 < 2 ^ w ∧ pBD + start s.fE (k + 1) < 2 ^ w ∧
        pCF + s.nC < 2 ^ w ∧ pVTW + s.vToWork.length < 2 ^ w ∧
        pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pIdxs s.idxs *
      Assn.adj pPO pPD s.nC s.fP * Assn.adj pVO pVD s.nC s.fV * Assn.adj pBO pBD (k + 1) s.fE *
      Assn.list pCF s.cellFace * Assn.list pVTW s.vToWork *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let k := s.idxs.length
    let enc := s.encoded k
    ⨆ (pIdxs : ℕ) (pPO : ℕ) (pPD : ℕ) (pVO : ℕ) (pVD : ℕ) (pBO : ℕ) (pBD : ℕ)
      (pCF : ℕ) (pVTW : ℕ) (pOut : ℕ),
      ⌜args = [pIdxs, k, pPO, pPD, pVO, pVD, pBO, pBD, pCF, pVTW, pOut, s.pref.length] ∧
        ret = s.pref.length + enc.length⌝ *
      Assn.list pIdxs s.idxs *
      Assn.adj pPO pPD s.nC s.fP * Assn.adj pVO pVD s.nC s.fV * Assn.adj pBO pBD (k + 1) s.fE *
      Assn.list pCF s.cellFace * Assn.list pVTW s.vToWork *
      Assn.list pOut (s.pref ++ enc) *
      Assn.free (pOut + (s.pref.length + enc.length)) (s.rem - enc.length)

def emitWorkOrdCellsCost (s : EmitWorkOrdInput) : ℕ :=
  75 * (s.encoded s.idxs.length).length + 70 * s.idxs.length + 50

end

private lemma targets_len_rings (g : ℕ → List ℕ) (k : ℕ) : (targets k g).length = start g k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hsp : targets (m + 1) g = targets m g ++ g m := by
      change (List.range (m + 1)).flatMap g = (List.range m).flatMap g ++ g m
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hsp, List.length_append, ih, start_succ]

private lemma targets_drop_take_rings (n : ℕ) (g : ℕ → List ℕ) {i : ℕ} (hi : i < n) :
    ((targets n g).drop (start g i)).take (g i).length = g i := by
  induction n with
  | zero => wr_omega
  | succ m ih =>
    have hsp : targets (m + 1) g = targets m g ++ g m := by
      change (List.range (m + 1)).flatMap g = (List.range m).flatMap g ++ g m
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hml : (targets m g).length = start g m := targets_len_rings g m
    rw [hsp]
    by_cases him : i < m
    · have hle : start g i + (g i).length ≤ (targets m g).length := by
        rw [hml, ← start_succ]; exact start_mono g (by wr_omega)
      rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by simp; wr_omega)]
      exact ih him
    · have heq : i = m := by wr_omega
      subst heq
      rw [List.drop_append_of_le_length (by wr_omega), List.drop_of_length_le (by rw [hml]),
          List.nil_append, List.take_length]

private lemma targets_getD_rings (n : ℕ) (g : ℕ → List ℕ) {i t : ℕ} (hi : i < n)
    (ht : t < (g i).length) :
    (targets n g).getD (start g i + t) 0 = (g i)[t]'ht := by
  have hdt := targets_drop_take_rings n g hi
  have hle : start g i + (g i).length ≤ (targets n g).length := by
    rw [targets_len_rings, ← start_succ]; exact start_mono g (by wr_omega)
  have hget : (targets n g)[start g i + t]'(by wr_omega) = (g i)[t]'ht := by
    have h1 : (((targets n g).drop (start g i)).take (g i).length)[t]'(by rw [hdt]; exact ht) =
        (g i)[t]'ht := by simp [hdt]
    simpa [List.getElem_take, List.getElem_drop] using h1
  rw [List.getD_eq_getElem _ _ (by wr_omega), hget]

public theorem emitWorkOrdCells_meets {w : ℕ} {p : Program} {f emitCellRelP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitWorkOrdCells emitCellRelP))
    (hEC : Meets w p emitCellRelP ((emitCellRelabelSpec w).withCost fun s _ =>
      emitCellRelabelCost s.pLen s.vLen s.eLen)) :
    Meets w p f ((emitWorkOrdCellsSpec w).withCost fun s _ => emitWorkOrdCellsCost s) := by
  sep_enter s with hcfL hidxOk hrem hpIdxs hpPO hpPD hpVO hpVD hpBO hpBD hpCF hpVTW hpOut
  rcases s with ⟨idxs, nC, fP, fV, fE, cellFace, vToWork, pref, rem⟩
  let S : EmitWorkOrdInput := ⟨idxs, nC, fP, fV, fE, cellFace, vToWork, pref, rem⟩
  dsimp only [emitWorkOrdCellsCost] at *
  have hadjP : Assn.adj pPO pPD nC fP = Assn.list pPO (offsets nC fP) * Assn.list pPD (targets nC fP) := rfl
  have hadjV : Assn.adj pVO pVD nC fV = Assn.list pVO (offsets nC fV) * Assn.list pVD (targets nC fV) := rfl
  have hadjE : Assn.adj pBO pBD (idxs.length + 1) fE =
      Assn.list pBO (offsets (idxs.length + 1) fE) * Assn.list pBD (targets (idxs.length + 1) fE) := rfl
  sep_apply hadjP; sep_apply hadjV; sep_apply hadjE
  have hPO_l : (offsets nC fP).length = nC + 1 := by simp [offsets]
  have hVO_l : (offsets nC fV).length = nC + 1 := by simp [offsets]
  have hBO_l : (offsets (idxs.length + 1) fE).length = idxs.length + 2 := by simp [offsets]
  have hPD_l : (targets nC fP).length = start fP nC := targets_len_rings fP nC
  have hVD_l : (targets nC fV).length = start fV nC := targets_len_rings fV nC
  have hBD_l : (targets (idxs.length + 1) fE).length = start fE (idxs.length + 1) :=
    targets_len_rings fE (idxs.length + 1)
  let totLen := (S.encoded idxs.length).length
  have henc_step : ∀ t, S.encoded (t + 1) = S.encoded t ++ (S.mkCell t).encode := fun t => by
    simp [EmitWorkOrdInput.encoded, List.range_succ, List.flatMap_append]
  have henc_le : ∀ t ≤ idxs.length, (S.encoded t).length ≤ totLen := fun t ht => by
    have hsp : List.range idxs.length = List.range t ++ (List.range idxs.length).drop t := by
      have htk : (List.range idxs.length).take t = List.range t := by
        apply List.ext_getElem; · simp; wr_omega
        · intro _ _ _; simp
      rw [← htk, List.take_append_drop]
    have : totLen = (S.encoded t).length +
        (((List.range idxs.length).drop t).map S.mkCell |>.flatMap Cell.encode).length := by
      dsimp only [totLen, EmitWorkOrdInput.encoded]
      conv_lhs => rw [hsp]; simp only [List.map_append, List.flatMap_append, List.length_append]
    wr_omega
  have hinit0 : Assn.list pOut pref * Assn.free (pOut + pref.length) rem =
      Assn.list pOut (pref ++ S.encoded 0) *
      Assn.free (pOut + (pref.length + (S.encoded 0).length)) (rem - (S.encoded 0).length) := by
    simp [EmitWorkOrdInput.encoded]
  sep_apply hinit0
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pIdxs, idxs.length, pPO, pPD, pVO, pVD, pBO, pBD, pCF, pVTW, pOut,
      pref.length + (S.encoded t).length, t,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2],
     t ≤ idxs.length,
     75 * (totLen - (S.encoded t).length) + 60 * (idxs.length - t) + 15,
     [Assn.list pIdxs idxs,
      Assn.list pPO (offsets nC fP), Assn.list pPD (targets nC fP),
      Assn.list pVO (offsets nC fV), Assn.list pVD (targets nC fV),
      Assn.list pBO (offsets (idxs.length + 1) fE), Assn.list pBD (targets (idxs.length + 1) fE),
      Assn.list pCF cellFace, Assn.list pVTW vToWork,
      Assn.list pOut (pref ++ S.encoded t),
      Assn.free (pOut + (pref.length + (S.encoded t).length)) (rem - (S.encoded t).length)]⟩) with st
  · have ht : t < idxs.length := by wr_omega
    let i0 := idxs[t]'ht
    have hi0_ok := hidxOk i0 (List.getElem_mem ht)
    have hi0 : i0 < nC := hi0_ok.1
    have hi0_g : idxs.getD t 0 = i0 := List.getD_eq_getElem _ _ ht
    have hP0 : (offsets nC fP)[i0]'(by rw [hPO_l]; wr_omega) = start fP i0 := by simp [offsets]
    have hP1 : (offsets nC fP)[i0 + 1]'(by rw [hPO_l]; wr_omega) = start fP (i0 + 1) := by simp [offsets]
    have hPL : start fP (i0 + 1) - start fP i0 = (fP i0).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hV0 : (offsets nC fV)[i0]'(by rw [hVO_l]; wr_omega) = start fV i0 := by simp [offsets]
    have hV1 : (offsets nC fV)[i0 + 1]'(by rw [hVO_l]; wr_omega) = start fV (i0 + 1) := by simp [offsets]
    have hVL : start fV (i0 + 1) - start fV i0 = (fV i0).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hE0 : (offsets (idxs.length + 1) fE)[t + 1]'(by rw [hBO_l]; wr_omega) = start fE (t + 1) := by simp [offsets]
    have hE1 : (offsets (idxs.length + 1) fE)[t + 1 + 1]'(by rw [hBO_l]; wr_omega) = start fE (t + 2) := by simp [offsets]
    have hEL : start fE (t + 2) - start fE (t + 1) = (fE (t + 1)).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hfc_g : cellFace[i0]'(by wr_omega) = cellFace.getD i0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hclen : (S.mkCell t).encode.length = (fP i0).length + (fV i0).length + (fE (t + 1)).length + 4 := by
      simp only [EmitWorkOrdInput.mkCell, S, cell_encode_length, List.length_map]; rw [hi0_g]
    have henc1 : (S.encoded (t + 1)).length =
        (S.encoded t).length + ((fP i0).length + (fV i0).length + (fE (t + 1)).length + 4) := by
      rw [henc_step, List.length_append, hclen]
    have henc1_le : (S.encoded (t + 1)).length ≤ totLen := henc_le (t + 1) (by wr_omega)
    have htot_le : totLen ≤ rem := hrem
    have hrem_t : (fP i0).length + (fV i0).length + (fE (t + 1)).length + 4 ≤ rem - (S.encoded t).length := by wr_omega
    have hP_le : start fP i0 + (fP i0).length ≤ (targets nC fP).length := by
      rw [hPD_l, ← start_succ]; exact start_mono fP (by wr_omega)
    have hV_le : start fV i0 + (fV i0).length ≤ (targets nC fV).length := by
      rw [hVD_l, ← start_succ]; exact start_mono fV (by wr_omega)
    have hE_le : start fE (t + 1) + (fE (t + 1)).length ≤ (targets (idxs.length + 1) fE).length := by
      rw [hBD_l, ← start_succ]; exact start_mono fE (by wr_omega)
    have hpRelOk : ∀ u < (fP i0).length, (targets nC fP).getD (start fP i0 + u) 0 < vToWork.length := by
      intro u hu; rw [targets_getD_rings nC fP hi0 hu]; exact hi0_ok.2.1 _ (List.getElem_mem hu)
    have hvRelOk : ∀ u < (fV i0).length, (targets nC fV).getD (start fV i0 + u) 0 < vToWork.length := by
      intro u hu; rw [targets_getD_rings nC fV hi0 hu]; exact hi0_ok.2.2.1 _ (List.getElem_mem hu)
    have hpref_l : (pref ++ S.encoded t).length = pref.length + (S.encoded t).length := List.length_append
    have hpo_t : pOut + (pref ++ S.encoded t).length + (rem - (S.encoded t).length) < 2 ^ w := by
      rw [hpref_l]; have := henc_le t (by wr_omega); wr_omega
    have hfc_w : cellFace.getD i0 0 < 2 ^ w := hi0_ok.2.2.2
    sep_step
    sep_step; (try subst p0); rw [hP0]
    sep_step; (try subst p1); rw [hP1]
    sep_step; (try subst pLen); rw [hPL]
    sep_step; (try subst v0); rw [hV0]
    sep_step; (try subst v1); rw [hV1]
    sep_step; (try subst vLen); rw [hVL]
    sep_step -- b1 := t + 1
    sep_step; (try subst e0); rw [hE0]
    sep_step; (try subst e1); rw [hE1]
    sep_step; (try subst eLen); rw [hEL]
    sep_step; (try subst fc); rw [hfc_g]
    rw [← hpref_l]
    sep_step from (⟨targets nC fP, start fP i0, (fP i0).length,
      targets nC fV, start fV i0, (fV i0).length,
      targets (idxs.length + 1) fE, start fE (t + 1), (fE (t + 1)).length,
      cellFace.getD i0 0, vToWork, pref ++ S.encoded t, rem - (S.encoded t).length⟩ : EmitCellRelabInput)
    try subst pos
    have hcell_eq : (EmitCellRelabInput.mk (targets nC fP) (start fP i0) (fP i0).length
        (targets nC fV) (start fV i0) (fV i0).length
        (targets (idxs.length + 1) fE) (start fE (t + 1)) (fE (t + 1)).length
        (cellFace.getD i0 0) vToWork (pref ++ S.encoded t) (rem - (S.encoded t).length)).toCell =
        S.mkCell t := by
      simp only [EmitCellRelabInput.toCell, EmitWorkOrdInput.mkCell, S, hi0_g,
        targets_drop_take_rings nC fP hi0, targets_drop_take_rings nC fV hi0,
        targets_drop_take_rings (idxs.length + 1) fE (by wr_omega : t + 1 < idxs.length + 1)]
    rw [hcell_eq, List.append_assoc, ← henc_step, hpref_l, Nat.add_assoc, ← henc1, Nat.sub_sub, ← henc1]
    sep_step -- b1 := 0
    · dsimp only [emitCellRelabelCost, emitRelabelSliceCost, emitSliceCost]
      clear * - ht henc1 henc1_le; wr_omega
  · sep_apply hadjP.symm; sep_apply hadjV.symm; sep_apply hadjE.symm
    sep_step
  · have h0 : (S.encoded 0).length = 0 := rfl
    have htot_eq : (S.encoded idxs.length).length =
        (EmitWorkOrdInput.mk idxs nC fP fV fE cellFace vToWork pref rem |>.encoded idxs.length).length := rfl
    dsimp only [totLen]; rw [h0, htot_eq]; clear * -; wr_omega

/-! ## 2. `emitRelabCycle` and `zeroFour` -/

@[expose] public section

/-- Write `Cycle.encode ⟨vs.map vToWork, es⟩` at `out + pos` using `relSliceP` and `sliceP`. -/
wram_def emitRelabCycle (relSliceP sliceP : ℕ) (srcV, srcE, len, vToWork, out, pos) {
  pos := relSliceP(srcV, 0, len, vToWork, out, pos)
  pos := sliceP(srcE, 0, len, out, pos)
  return pos
}

structure EmitRelabCycInput where
  (vs es vToWork pref : List ℕ)
  rem : ℕ

def EmitRelabCycInput.toCycle (s : EmitRelabCycInput) : Cycle where
  verts := s.vs.map (fun v => s.vToWork.getD v 0)
  edges := s.es

def emitRelabCycleSpec (w : ℕ) : Spec EmitRelabCycInput where
  pre := fun s args =>
    ⨆ (pV : ℕ) (pE : ℕ) (pVTW : ℕ) (pOut : ℕ),
      ⌜args = [pV, pE, s.vs.length, pVTW, pOut, s.pref.length] ∧
        s.es.length = s.vs.length ∧
        (∀ v ∈ s.vs, v < s.vToWork.length) ∧
        2 * s.vs.length + 2 ≤ s.rem ∧
        pV + s.vs.length < 2 ^ w ∧ pE + s.es.length < 2 ^ w ∧
        pVTW + s.vToWork.length < 2 ^ w ∧ pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pV s.vs * Assn.list pE s.es * Assn.list pVTW s.vToWork *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let len := 2 * s.vs.length + 2
    ⨆ (pV : ℕ) (pE : ℕ) (pVTW : ℕ) (pOut : ℕ),
      ⌜args = [pV, pE, s.vs.length, pVTW, pOut, s.pref.length] ∧ ret = s.pref.length + len⌝ *
      Assn.list pV s.vs * Assn.list pE s.es * Assn.list pVTW s.vToWork *
      Assn.list pOut (s.pref ++ s.toCycle.encode) *
      Assn.free (pOut + (s.pref.length + len)) (s.rem - len)

def emitRelabCycleCost (len : ℕ) : ℕ :=
  emitRelabelSliceCost len + emitSliceCost len + 40

/-- Zero four scratch arrays `(p1, n1), …, (p4, n4)` using `zeroP`. -/
wram_def zeroFour (zeroP : ℕ) (p1, n1, p2, n2, p3, n3, p4, n4) {
  tmp := zeroP(p1, n1)
  tmp := zeroP(p2, n2)
  tmp := zeroP(p3, n3)
  tmp := zeroP(p4, n4)
  return 0
}

def zeroFourSpec (w : ℕ) :
    Spec ((ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ)) where
  pre := fun ((n1, L1), (n2, L2), (n3, L3), (n4, L4)) args =>
    ⨆ (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (p4 : ℕ),
      ⌜args = [p1, n1, p2, n2, p3, n3, p4, n4] ∧
        L1.length = n1 ∧ L2.length = n2 ∧ L3.length = n3 ∧ L4.length = n4 ∧
        p1 + n1 < 2 ^ w ∧ p2 + n2 < 2 ^ w ∧ p3 + n3 < 2 ^ w ∧ p4 + n4 < 2 ^ w⌝ *
      Assn.list p1 L1 * Assn.list p2 L2 * Assn.list p3 L3 * Assn.list p4 L4
  post := fun ((n1, _), (n2, _), (n3, _), (n4, _)) args ret =>
    ⨆ (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (p4 : ℕ),
      ⌜args = [p1, n1, p2, n2, p3, n3, p4, n4] ∧ ret = 0⌝ *
      Assn.free p1 n1 * Assn.free p2 n2 * Assn.free p3 n3 * Assn.free p4 n4

def zeroFourCost (n1 n2 n3 n4 : ℕ) : ℕ :=
  40 * (n1 + n2 + n3 + n4) + 180

end

public theorem emitRelabCycle_meets {w : ℕ} {p : Program} {f relSliceP sliceP : ℕ} (_hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitRelabCycle relSliceP sliceP))
    (hRel : Meets w p relSliceP ((emitRelabelSliceSpec w).withCost fun s _ => emitRelabelSliceCost s.len))
    (hSl : Meets w p sliceP ((emitSliceSpec w).withCost fun x _ => emitSliceCost x.2.2.1)) :
    Meets w p f ((emitRelabCycleSpec w).withCost fun s _ => emitRelabCycleCost s.vs.length) := by
  sep_enter s with heL hvOk hrem hpV hpE hpVTW hpOut
  rcases s with ⟨vs, es, vToWork, pref, rem⟩
  dsimp only [emitRelabCycleCost] at *
  have hvRel : ∀ t < vs.length, vs.getD (0 + t) 0 < vToWork.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hvOk _ (List.getElem_mem ht)
  sep_step from (⟨vs, 0, vs.length, vToWork, pref, rem⟩ : EmitRelabInput)
  try subst pos
  let vs' := vs.map (fun v => vToWork.getD v 0)
  have hvs'_eq : ((vs.drop 0).take vs.length).map (fun v => vToWork.getD v 0) = vs' := by
    simp [vs']
  rw [hvs'_eq]
  have h1l : (pref ++ encList vs').length = pref.length + vs.length + 1 := by
    simp [encList, vs']; wr_omega
  rw [← h1l]
  sep_step from (es, 0, vs.length, pref ++ encList vs', rem - (vs.length + 1))
  try subst pos
  have hes_eq : (es.drop 0).take vs.length = es := by rw [List.drop_zero, ← heL, List.take_length]
  rw [hes_eq, List.append_assoc]
  have hcyc : encList vs' ++ encList es = (EmitRelabCycInput.mk vs es vToWork pref rem).toCycle.encode := rfl
  rw [hcyc, h1l, Nat.sub_sub,
      show pref.length + vs.length + 1 + vs.length + 1 = pref.length + (2 * vs.length + 2) by wr_omega,
      show vs.length + 1 + (vs.length + 1) = 2 * vs.length + 2 by wr_omega]
  sep_step

public theorem zeroFour_meets {w : ℕ} {p : Program} {f zeroP : ℕ} (_hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (zeroFour zeroP))
    (hZ : Meets w p zeroP ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35)) :
    Meets w p f ((zeroFourSpec w).withCost fun x _ =>
      zeroFourCost x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1) := by
  sep_enter ⟨⟨n1, L1⟩, ⟨n2, L2⟩, ⟨n3, L3⟩, ⟨n4, L4⟩⟩ with hl1 hl2 hl3 hl4 h1 h2 h3 h4
  dsimp only [zeroFourCost]
  have hf1 : Assn.list p1 (List.replicate n1 0) = Assn.free p1 n1 := rfl
  have hf2 : Assn.list p2 (List.replicate n2 0) = Assn.free p2 n2 := rfl
  have hf3 : Assn.list p3 (List.replicate n3 0) = Assn.free p3 n3 := rfl
  have hf4 : Assn.list p4 (List.replicate n4 0) = Assn.free p4 n4 := rfl
  sep_step from (n1, L1); sep_apply hf1; sep_step from (n2, L2); sep_apply hf2
  sep_step from (n3, L3); sep_apply hf3; sep_step from (n4, L4); sep_apply hf4
  sep_step

/-! ## 3. `WallDesc`, `traceFromWallDesc`, `liftOneRing`, and `liftAllRings` -/

@[expose] public section

/-- Bundled wall CSR + branch-table assertion (reduces framed atoms from 5 to 1). -/
def wallReadAssn (pOH pVH pOHE pHE pOV pVV pOVE pVE pBT Q : ℕ)
    (gHV gHE gVV gVE : ℕ → List ℕ) (bt : List ℕ) : Assn :=
  Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
  Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
  Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV *
  Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
  Assn.list pBT bt

/-- Descriptor bundle for an `h × h` interior subwall `(rInt, jInt)` of a `Q × Q` wall `W₀`. -/
structure WallDesc where
  (pOH pVH pOHE pHE pOV pVV pOVE pVE pBT Q rInt jInt h : ℕ)
  (gHV gHE gVV gVE : ℕ → List ℕ)
  bt : List ℕ

/-- The 13-word in-memory descriptor array for `d : WallDesc`. -/
def WallDesc.words (d : WallDesc) : List ℕ :=
  [d.pOH, d.pVH, d.pOHE, d.pHE, d.pOV, d.pVV, d.pOVE, d.pVE, d.pBT, d.Q, d.rInt, d.jInt, d.h]

/-- Pure address-fit and wall-dimension side conditions for `d : WallDesc`. -/
def WallDesc.Fits (w : ℕ) (d : WallDesc) : Prop :=
  2 ≤ d.Q ∧ d.bt.length = d.Q * (2 * d.Q) ∧ 4 * d.h + 4 < 2 ^ w ∧
  d.pOH + d.Q * (2 * d.Q - 1) + 1 < 2 ^ w ∧ d.pVH + start d.gHV (d.Q * (2 * d.Q - 1)) < 2 ^ w ∧
  d.pOHE + d.Q * (2 * d.Q - 1) + 1 < 2 ^ w ∧ d.pHE + start d.gHE (d.Q * (2 * d.Q - 1)) < 2 ^ w ∧
  d.pOV + (d.Q - 1) * (2 * d.Q) + 1 < 2 ^ w ∧ d.pVV + start d.gVV ((d.Q - 1) * (2 * d.Q)) < 2 ^ w ∧
  d.pOVE + (d.Q - 1) * (2 * d.Q) + 1 < 2 ^ w ∧ d.pVE + start d.gVE ((d.Q - 1) * (2 * d.Q)) < 2 ^ w ∧
  d.pBT + d.Q * (2 * d.Q) < 2 ^ w

/-- Combined memory assertion for a `WallDesc` stored at `pWD`. -/
def WallDesc.assn (d : WallDesc) (pWD : ℕ) : Assn :=
  Assn.list pWD d.words *
  wallReadAssn d.pOH d.pVH d.pOHE d.pHE d.pOV d.pVV d.pOVE d.pVE d.pBT d.Q d.gHV d.gHE d.gVV d.gVE d.bt

/-- Irreducible wrapper around `elemWallLayerCoords` so `whnf` never expands it during `sep_step`. -/
irreducible_def layerCoords (h ell : ℕ) : List (ℕ × ℕ) :=
  elemWallLayerCoords h ell

/-- Raw wall vertex list of layer `ell` of an `h × h` interior subwall `d : WallDesc`. -/
irreducible_def layerRawVs (d : WallDesc) (ell : ℕ) : List ℕ :=
  let cs := layerCoords d.h ell
  wallCoordCycleV d.gHV d.gVV d.bt d.Q d.rInt d.jInt (cs.map Prod.fst) (cs.map Prod.snd) cs.length

/-- Raw remapped edge list of layer `ell` of `d : WallDesc`. -/
irreducible_def layerRawEs (d : WallDesc) (eMap : List ℕ) (ell : ℕ) : List ℕ :=
  let cs := layerCoords d.h ell
  wallCoordCycleE d.gHV d.gHE d.gVV d.gVE d.bt eMap d.Q d.rInt d.jInt (cs.map Prod.fst) (cs.map Prod.snd) cs.length

/-- Lifted working-cylinder cycle for layer `ell` of `d : WallDesc`. -/
irreducible_def layerLiftedCycle (d : WallDesc) (vToWork eToWork : List ℕ) (ell : ℕ) : Cycle :=
  { verts := (layerRawVs d ell).map (fun v => vToWork.getD v 0)
    edges := layerRawEs d eToWork ell }

/-- Unpack `wDesc` and call `traceWallCoordCycle` on `(pCR, pCC, cLen)`. -/
wram_def traceFromWallDesc (traceP : ℕ) (wDesc, pCR, pCC, cLen, pEM, pDV, pDE) {
  oh := mem[wDesc + 0]; vh := mem[wDesc + 1]
  ohe := mem[wDesc + 2]; hE := mem[wDesc + 3]
  ov := mem[wDesc + 4]; vv := mem[wDesc + 5]
  ove := mem[wDesc + 6]; vE := mem[wDesc + 7]
  bt := mem[wDesc + 8]; Q := mem[wDesc + 9]
  rInt := mem[wDesc + 10]; jInt := mem[wDesc + 11]
  res := traceP(oh, vh, ohe, hE, ov, vv, ove, vE, bt, Q, rInt, jInt,
    pCR, pCC, cLen, pEM, pDV, pDE)
  return res
}

structure TraceDescInput where
  pWD : ℕ
  d : WallDesc
  (cR cC eMap : List ℕ)
  capV : ℕ

def traceFromWallDescSpec (w : ℕ) : Spec TraceDescInput where
  pre := fun s args =>
    let es := wallCoordCycleE s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt s.eMap s.d.Q s.d.rInt s.d.jInt
      s.cR s.cC s.cR.length
    ⨆ (pCR : ℕ) (pCC : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [s.pWD, pCR, pCC, s.cR.length, pEM, pDV, pDE] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.eMap s.d.Q s.d.rInt s.d.jInt s.cR s.cC ∧
        es.length ≤ s.capV ∧
        pCR + s.cR.length < 2 ^ w ∧ pCC + s.cC.length < 2 ^ w ∧ s.cR.length + 1 < 2 ^ w ∧
        pEM + s.eMap.length < 2 ^ w ∧ pDV + s.capV < 2 ^ w ∧ pDE + s.capV < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pCR s.cR * Assn.list pCC s.cC * Assn.list pEM s.eMap *
      Assn.free pDV s.capV * Assn.free pDE s.capV
  post := fun s args ret =>
    let vs := wallCoordCycleV s.d.gHV s.d.gVV s.d.bt s.d.Q s.d.rInt s.d.jInt s.cR s.cC s.cR.length
    let es := wallCoordCycleE s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt s.eMap s.d.Q s.d.rInt s.d.jInt
      s.cR s.cC s.cR.length
    ⨆ (pCR : ℕ) (pCC : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [s.pWD, pCR, pCC, s.cR.length, pEM, pDV, pDE] ∧ ret = es.length⌝ *
      s.d.assn s.pWD * Assn.list pCR s.cR * Assn.list pCC s.cC * Assn.list pEM s.eMap *
      Assn.list pDV vs * Assn.free (pDV + vs.length) (s.capV - vs.length) *
      Assn.list pDE es * Assn.free (pDE + es.length) (s.capV - es.length)

def traceFromWallDescCost (L tot : ℕ) : ℕ := traceWallCoordCycleCost L tot + 140

end

public theorem traceFromWallDesc_meets {w : ℕ} {p : Program} {f traceP : ℕ} (_hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (traceFromWallDesc traceP))
    (hTr : Meets w p traceP ((traceWallCoordCycleSpec w).withCost fun x _ =>
      traceWallCoordCycleCost x.2.2.2.2.2.2.2.2.1.length
        (wallCoordCycleE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.1.length).length)) :
    Meets w p f ((traceFromWallDescSpec w).withCost fun s _ =>
      traceFromWallDescCost s.cR.length
        (wallCoordCycleE s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt s.eMap s.d.Q s.d.rInt s.d.jInt
          s.cR s.cC s.cR.length).length) := by
  sep_enter s with hFits hpWD hVal hcapV hpCR hpCC hLfit hpEM hpDV hpDE
  rcases s with ⟨pWD, d, cR, cC, eMap, capV⟩
  rcases d with ⟨pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h, gHV, gHE, gVV, gVE, bt⟩
  rcases hFits with ⟨hQ2, hbtl, hhfit, hpOH, hpVH, hpOHE, hpHE, hpOV, hpVV, hpOVE, hpVE, hpBT⟩
  dsimp only [traceFromWallDescCost] at *
  have hunp : (WallDesc.mk pOH pVH pOHE pHE pOV pVV pOVE pVE pBT Q rInt jInt h gHV gHE gVV gVE bt).assn pWD =
      Assn.list pWD [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h] *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV * Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV * Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt := by
    simp only [WallDesc.assn, WallDesc.words, wallReadAssn, mul_assoc]
  sep_apply hunp
  sep_step; try subst oh; sep_step; try subst vh
  sep_step; try subst ohe; sep_step; try subst hE
  sep_step; try subst ov; sep_step; try subst vv
  sep_step; try subst ove; sep_step; try subst vE
  sep_step; try subst bt_1; sep_step; try subst Q_1
  sep_step; try subst rInt_1; sep_step; try subst jInt_1
  sep_step from (gHV, gHE, gVV, gVE, bt, Q, rInt, jInt, cR, cC, eMap, capV)
  sep_apply hunp.symm
  sep_step

@[expose] public section

/-- Trace layer `ell` of `wDesc`, emit its lifted `Cycle.encode` into `pOut + pos`, and zero scratch. -/
wram_def liftOneRing (emitCoordsP traceDescP emitCycP zeroFourP : ℕ)
    (wDesc, ell, pVTW, pETW, pCR, pCC, pDV, pDE, pOut, pos) {
  h := mem[wDesc + 12]
  cLen := emitCoordsP(h, ell, pCR, pCC)
  cycLen := traceDescP(wDesc, pCR, pCC, cLen, pETW, pDV, pDE)
  pos := emitCycP(pDV, pDE, cycLen, pVTW, pOut, pos)
  tmp := zeroFourP(pCR, cLen, pCC, cLen, pDV, cycLen, pDE, cycLen)
  return pos
}

structure LiftRingInput where
  pWD : ℕ
  d : WallDesc
  ell : ℕ
  (vToWork eToWork : List ℕ)
  (capC capV : ℕ)
  pref : List ℕ
  rem : ℕ

def liftOneRingSpec (w : ℕ) : Spec LiftRingInput where
  pre := fun s args =>
    let cs := layerCoords s.d.h s.ell
    let rawVs := layerRawVs s.d s.ell
    let rawEs := layerRawEs s.d s.eToWork s.ell
    let cyc := layerLiftedCycle s.d s.vToWork s.eToWork s.ell
    ⨆ (pVTW : ℕ) (pETW : ℕ) (pCR : ℕ) (pCC : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.ell, pVTW, pETW, pCR, pCC, pDV, pDE, pOut, s.pref.length] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        2 * s.ell + 2 < s.d.h ∧ 8 * s.d.h ≤ s.capC ∧
        WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.eToWork s.d.Q s.d.rInt s.d.jInt
          (cs.map Prod.fst) (cs.map Prod.snd) ∧
        rawEs.length ≤ s.capV ∧
        (∀ v ∈ rawVs, v < s.vToWork.length) ∧
        cyc.encode.length ≤ s.rem ∧
        pVTW + s.vToWork.length < 2 ^ w ∧ pETW + s.eToWork.length < 2 ^ w ∧
        pCR + s.capC < 2 ^ w ∧ pCC + s.capC < 2 ^ w ∧
        pDV + s.capV < 2 ^ w ∧ pDE + s.capV < 2 ^ w ∧
        pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pVTW s.vToWork * Assn.list pETW s.eToWork *
      Assn.free pCR s.capC * Assn.free pCC s.capC *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let cyc := layerLiftedCycle s.d s.vToWork s.eToWork s.ell
    ⨆ (pVTW : ℕ) (pETW : ℕ) (pCR : ℕ) (pCC : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.ell, pVTW, pETW, pCR, pCC, pDV, pDE, pOut, s.pref.length] ∧
        ret = s.pref.length + cyc.encode.length⌝ *
      s.d.assn s.pWD * Assn.list pVTW s.vToWork * Assn.list pETW s.eToWork *
      Assn.free pCR s.capC * Assn.free pCC s.capC *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.list pOut (s.pref ++ cyc.encode) *
      Assn.free (pOut + (s.pref.length + cyc.encode.length)) (s.rem - cyc.encode.length)

def liftOneRingCost (h cycLen : ℕ) : ℕ :=
  3500 * h + 300 * cycLen + 900

end

public theorem liftOneRing_meets {w : ℕ} {p : Program} {f emitCoordsP traceDescP emitCycP zeroFourP : ℕ}
    (_hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (liftOneRing emitCoordsP traceDescP emitCycP zeroFourP))
    (hEC : Meets w p emitCoordsP ((emitLayerCoordsSpec w).withCost fun x _ => emitLayerCoordsCost x.1))
    (hTr : Meets w p traceDescP ((traceFromWallDescSpec w).withCost fun s _ =>
      traceFromWallDescCost s.cR.length
        (wallCoordCycleE s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt s.eMap s.d.Q s.d.rInt s.d.jInt
          s.cR s.cC s.cR.length).length))
    (hCy : Meets w p emitCycP ((emitRelabCycleSpec w).withCost fun s _ => emitRelabCycleCost s.vs.length))
    (hZ4 : Meets w p zeroFourP ((zeroFourSpec w).withCost fun x _ =>
      zeroFourCost x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1)) :
    Meets w p f ((liftOneRingSpec w).withCost fun s _ =>
      liftOneRingCost s.d.h (layerRawEs s.d s.eToWork s.ell).length) := by
  sep_enter s with hFits hpWD hll hcapC hVal hcapV hvOk hrem hpVTW hpETW hpCR hpCC hpDV hpDE hpOut
  rcases s with ⟨pWD, d, ell, vToWork, eToWork, capC, capV, pref, rem⟩
  dsimp only [liftOneRingCost] at *
  have hhfit : 4 * d.h + 4 < 2 ^ w := hFits.2.2.1
  have hcs_def : elemWallLayerCoords d.h ell = layerCoords d.h ell := (layerCoords_def d.h ell).symm
  have hcs_len : (layerCoords d.h ell).length = 8 * (d.h - 1 - 2 * ell) - 2 := by
    rw [layerCoords_def]; exact elemWallLayerCoords_length hll
  have hcs_le : (layerCoords d.h ell).length ≤ capC := by wr_omega
  have hcs_l : ((layerCoords d.h ell).map Prod.fst).length = (layerCoords d.h ell).length := List.length_map ..
  have hcs_r : ((layerCoords d.h ell).map Prod.snd).length = (layerCoords d.h ell).length := List.length_map ..
  have hvs_eq : wallCoordCycleV d.gHV d.gVV d.bt d.Q d.rInt d.jInt
      ((layerCoords d.h ell).map Prod.fst) ((layerCoords d.h ell).map Prod.snd)
      ((layerCoords d.h ell).map Prod.fst).length = layerRawVs d ell := by
    rw [layerRawVs_def, hcs_l]
  have hes_eq : wallCoordCycleE d.gHV d.gHE d.gVV d.gVE d.bt eToWork d.Q d.rInt d.jInt
      ((layerCoords d.h ell).map Prod.fst) ((layerCoords d.h ell).map Prod.snd)
      ((layerCoords d.h ell).map Prod.fst).length = layerRawEs d eToWork ell := by
    rw [layerRawEs_def, hcs_l]
  have hrawV_len : (layerRawVs d ell).length = (layerRawEs d eToWork ell).length := by
    rw [← hvs_eq, ← hes_eq]; exact wallCoordCycleV_length_eq (bt := d.bt) hVal le_rfl
  have hcyc_len : (layerLiftedCycle d vToWork eToWork ell).encode.length =
      2 * (layerRawEs d eToWork ell).length + 2 := by
    rw [layerLiftedCycle_def, cycle_encode_length]; simp only [List.length_map]; wr_omega
  have hwd_unp : d.assn pWD = Assn.list pWD d.words *
      wallReadAssn d.pOH d.pVH d.pOHE d.pHE d.pOV d.pVV d.pOVE d.pVE d.pBT d.Q d.gHV d.gHE d.gVV d.gVE d.bt := rfl
  have hwd_len : d.words.length = 13 := rfl
  have hwd_12 : d.words[12]'(by wr_omega) = d.h := rfl
  sep_apply hwd_unp
  sep_step; (try subst h); rw [hwd_12]
  sep_apply hwd_unp.symm
  sep_step from (d.h, ell, capC)
  try subst cLen
  rw [hcs_def]
  have hLfit : ((layerCoords d.h ell).map Prod.fst).length + 1 < 2 ^ w := by rw [hcs_l]; wr_omega
  have hcapV_es : (wallCoordCycleE d.gHV d.gHE d.gVV d.gVE d.bt eToWork d.Q d.rInt d.jInt
      ((layerCoords d.h ell).map Prod.fst) ((layerCoords d.h ell).map Prod.snd)
      ((layerCoords d.h ell).map Prod.fst).length).length ≤ capV := by rw [hes_eq]; exact hcapV
  rw [← hcs_l]
  sep_step from (⟨pWD, d, (layerCoords d.h ell).map Prod.fst, (layerCoords d.h ell).map Prod.snd, eToWork, capV⟩ : TraceDescInput)
  try subst cycLen
  rw [hvs_eq, hes_eq, ← hrawV_len]
  sep_step from (⟨layerRawVs d ell, layerRawEs d eToWork ell, vToWork, pref, rem⟩ : EmitRelabCycInput)
  try subst pos
  have htoC : (EmitRelabCycInput.mk (layerRawVs d ell) (layerRawEs d eToWork ell) vToWork pref rem).toCycle =
      layerLiftedCycle d vToWork eToWork ell := by
    rw [layerLiftedCycle_def]; rfl
  rw [htoC, hrawV_len, ← hcyc_len, hcs_l]
  sep_step from (((layerCoords d.h ell).length, (layerCoords d.h ell).map Prod.fst),
    ((layerCoords d.h ell).length, (layerCoords d.h ell).map Prod.snd),
    ((layerRawEs d eToWork ell).length, layerRawVs d ell),
    ((layerRawEs d eToWork ell).length, layerRawEs d eToWork ell))
  have hjoinCR : Assn.free pCR (layerCoords d.h ell).length * Assn.free (pCR + (layerCoords d.h ell).length) (capC - (layerCoords d.h ell).length) = Assn.free pCR capC := by rw [← Assn.free_add', Nat.add_sub_of_le hcs_le]
  have hjoinCC : Assn.free pCC (layerCoords d.h ell).length * Assn.free (pCC + (layerCoords d.h ell).length) (capC - (layerCoords d.h ell).length) = Assn.free pCC capC := by rw [← Assn.free_add', Nat.add_sub_of_le hcs_le]
  have hjoinDV : Assn.free pDV (layerRawEs d eToWork ell).length * Assn.free (pDV + (layerRawVs d ell).length) (capV - (layerRawVs d ell).length) = Assn.free pDV capV := by rw [hrawV_len, ← Assn.free_add', Nat.add_sub_of_le hcapV]
  have hjoinDE : Assn.free pDE (layerRawEs d eToWork ell).length * Assn.free (pDE + (layerRawEs d eToWork ell).length) (capV - (layerRawEs d eToWork ell).length) = Assn.free pDE capV := by rw [← Assn.free_add', Nat.add_sub_of_le hcapV]
  sep_apply hjoinCR; sep_apply hjoinCC; sep_apply hjoinDV; sep_apply hjoinDE
  sep_step
  · dsimp only [emitLayerCoordsCost, traceFromWallDescCost, traceWallCoordCycleCost,
      emitRelabCycleCost, emitRelabelSliceCost, emitSliceCost, zeroFourCost]
    clear * - hcs_len hll; wr_omega

@[expose] public section

/-- Write `encodeCycles` for layers `4 .. σ + 3` of `wDesc`. -/
wram_def liftAllRings (liftOneP : ℕ) (wDesc, sigma, pVTW, pETW, pCR, pCC, pDV, pDE, pOut) {
  mem[pOut + 0] := sigma
  pos := 1
  for r in 0 .. sigma {
    ell := r + 4
    pos := liftOneP(wDesc, ell, pVTW, pETW, pCR, pCC, pDV, pDE, pOut, pos)
    ell := 0
  }
  return pos
}

structure LiftAllRingsInput where
  pWD : ℕ
  d : WallDesc
  sigma : ℕ
  (vToWork eToWork : List ℕ)
  (capC capV rem : ℕ)

def LiftAllRingsInput.rings (s : LiftAllRingsInput) (k : ℕ) : List Cycle :=
  (List.range k).map fun r => layerLiftedCycle s.d s.vToWork s.eToWork (r + 4)

def liftAllRingsSpec (w : ℕ) : Spec LiftAllRingsInput where
  pre := fun s args =>
    let enc := encodeCycles (s.rings s.sigma)
    ⨆ (pVTW : ℕ) (pETW : ℕ) (pCR : ℕ) (pCC : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.sigma, pVTW, pETW, pCR, pCC, pDV, pDE, pOut] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        2 * (s.sigma + 4) + 2 < s.d.h ∧ 8 * s.d.h ≤ s.capC ∧
        (∀ r < s.sigma,
          let cs := layerCoords s.d.h (r + 4)
          WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.eToWork s.d.Q s.d.rInt s.d.jInt
            (cs.map Prod.fst) (cs.map Prod.snd) ∧
          (layerRawEs s.d s.eToWork (r + 4)).length ≤ s.capV ∧
          (∀ v ∈ layerRawVs s.d (r + 4), v < s.vToWork.length)) ∧
        enc.length ≤ s.rem ∧
        pVTW + s.vToWork.length < 2 ^ w ∧ pETW + s.eToWork.length < 2 ^ w ∧
        pCR + s.capC < 2 ^ w ∧ pCC + s.capC < 2 ^ w ∧
        pDV + s.capV < 2 ^ w ∧ pDE + s.capV < 2 ^ w ∧
        pOut + s.rem < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pVTW s.vToWork * Assn.list pETW s.eToWork *
      Assn.free pCR s.capC * Assn.free pCC s.capC *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.free pOut s.rem
  post := fun s args ret =>
    let enc := encodeCycles (s.rings s.sigma)
    ⨆ (pVTW : ℕ) (pETW : ℕ) (pCR : ℕ) (pCC : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.sigma, pVTW, pETW, pCR, pCC, pDV, pDE, pOut] ∧ ret = enc.length⌝ *
      s.d.assn s.pWD * Assn.list pVTW s.vToWork * Assn.list pETW s.eToWork *
      Assn.free pCR s.capC * Assn.free pCC s.capC *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.list pOut enc * Assn.free (pOut + enc.length) (s.rem - enc.length)

def liftAllRingsCost (sigma h capV : ℕ) : ℕ :=
  sigma * (liftOneRingCost h capV + 40) + 50

end

public theorem liftAllRings_meets {w : ℕ} {p : Program} {f liftOneP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (liftAllRings liftOneP))
    (hOne : Meets w p liftOneP ((liftOneRingSpec w).withCost fun s _ =>
      liftOneRingCost s.d.h (layerRawEs s.d s.eToWork s.ell).length)) :
    Meets w p f ((liftAllRingsSpec w).withCost fun s _ => liftAllRingsCost s.sigma s.d.h s.capV) := by
  sep_enter s with hFits hpWD hsh hcapC hAll hrem hpVTW hpETW hpCR hpCC hpDV hpDE hpOut
  rcases s with ⟨pWD, d, sigma, vToWork, eToWork, capC, capV, rem⟩
  dsimp only [liftAllRingsCost] at *
  have hhfit : 4 * d.h + 4 < 2 ^ w := hFits.2.2.1
  let ring (r : ℕ) : Cycle := layerLiftedCycle d vToWork eToWork (r + 4)
  let rings (k : ℕ) : List Cycle := (List.range k).map ring
  let pref (k : ℕ) : List ℕ := sigma :: (rings k).flatMap Cycle.encode
  have hpref_step : ∀ k, pref (k + 1) = pref k ++ (ring k).encode := fun k => by
    simp [pref, rings, List.range_succ, List.flatMap_append]
  have hpref_fin : pref sigma = encodeCycles (rings sigma) := by
    simp [pref, encodeCycles, rings]
  have hpref_le : ∀ k ≤ sigma, (pref k).length ≤ (encodeCycles (rings sigma)).length := fun k hk => by
    have hsp : List.range sigma = List.range k ++ (List.range sigma).drop k := by
      have htk : (List.range sigma).take k = List.range k := by
        apply List.ext_getElem; · simp; wr_omega
        · intro _ _ _; simp
      rw [← htk, List.take_append_drop]
    have : (encodeCycles (rings sigma)).length = (pref k).length +
        (((List.range sigma).drop k).map ring |>.flatMap Cycle.encode).length := by
      rw [← hpref_fin]; simp only [pref, rings, List.length_cons]
      conv_lhs => rw [hsp]; simp only [List.map_append, List.flatMap_append, List.length_append]
      wr_omega
    wr_omega
  have hrem_pos : 1 ≤ rem := by
    have : 1 ≤ (encodeCycles (rings sigma)).length := by simp [encodeCycles]
    have : (encodeCycles (rings sigma)).length ≤ rem := hrem
    wr_omega
  have hsp0 : Assn.free pOut rem = (pOut ↦ 0) * Assn.free (pOut + 1) (rem - 1) := by
    have h1 := Assn.free_add' pOut 1 (rem - 1)
    rw [show 1 + (rem - 1) = rem by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
    exact h1
  sep_apply hsp0
  sep_step -- mem[pOut + 0] := sigma
  have hinit0 : (pOut ↦ sigma) * Assn.free (pOut + 1) (rem - 1) =
      Assn.list pOut (pref 0) * Assn.free (pOut + (pref 0).length) (rem - (pref 0).length) := by
    simp [pref, rings, Assn.list_cons, Assn.list_nil]
  sep_apply hinit0
  sep_step -- pos := 1
  sep_for (fun r (ell_v : ℕ) =>
    ⟨[pWD, sigma, pVTW, pETW, pCR, pCC, pDV, pDE, pOut, (pref r).length, r, ell_v],
     r ≤ sigma,
     (sigma - r) * (liftOneRingCost d.h capV + 30) + 15,
     [d.assn pWD, Assn.list pVTW vToWork, Assn.list pETW eToWork,
      Assn.free pCR capC, Assn.free pCC capC, Assn.free pDV capV, Assn.free pDE capV,
      Assn.list pOut (pref r), Assn.free (pOut + (pref r).length) (rem - (pref r).length)]⟩) with ell_v
  · have hr : r < sigma := by wr_omega
    obtain ⟨hVal_r, hcapV_r, hvOk_r⟩ := hAll r hr
    have hlen1 := hpref_le (r + 1) (by wr_omega)
    have hstep_len : (pref (r + 1)).length = (pref r).length + (ring r).encode.length := by
      rw [hpref_step, List.length_append]
    have hrem_tot : (encodeCycles (rings sigma)).length ≤ rem := hrem
    have hrem_r : (ring r).encode.length ≤ rem - (pref r).length := by wr_omega
    have hpo_r : pOut + (pref r).length + (rem - (pref r).length) < 2 ^ w := by
      have := hpref_le r (by wr_omega); wr_omega
    sep_step -- ell := r + 4
    sep_step from (⟨pWD, d, r + 4, vToWork, eToWork, capC, capV, pref r, rem - (pref r).length⟩ : LiftRingInput)
    try subst pos
    rw [← hpref_step, ← hstep_len, Nat.sub_sub, ← hstep_len]
    sep_step -- ell := 0
    · have hcost_le : liftOneRingCost d.h (layerRawEs d eToWork (r + 4)).length ≤
          liftOneRingCost d.h capV := by
        dsimp only [liftOneRingCost]; wr_omega
      have hmul : ((sigma : ℤ) - r) * ((liftOneRingCost d.h capV : ℤ) + 30) =
          (liftOneRingCost d.h capV : ℤ) + 30 +
          ((sigma : ℤ) - ((r + 1 : ℕ) : ℤ)) * ((liftOneRingCost d.h capV : ℤ) + 30) := by
        push_cast; ring
      wr_omega
  · have hrings_eq : rings sigma =
        (LiftAllRingsInput.mk pWD d sigma vToWork eToWork capC capV rem).rings sigma := rfl
    rw [hpref_fin, hrings_eq]
    sep_step

end MinorDecomp.Wall
