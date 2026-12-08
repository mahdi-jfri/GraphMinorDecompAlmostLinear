module

public import MinorDecomp.Folio.GenericFolioJoinMat
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b of `[KPS, Lemma 8.1]`: matched-branch header (`gfAssembleMatchedHdr`) and copy (`gfAssembleMatchedCopy`)

This file splits the single-iteration body of `gfAssembleMatched` into two small straight-line
procedures with disjoint memory footprints (8 atoms each) so every file compiles quickly:
- `gfAssembleMatchedHdr`: reads path `r`'s header from `winFlow`, writes `cVOff[r]`, `cTOff[r]`,
  `namesA[r]`, `slotToT[r]`, `matched[t]`, and returns `t`.
- `gfAssembleMatchedCopy`: copies path `r`'s vertex and tree-edge slices together with branch `t`
  via `gfCopyTwo`, updates `outMeta[0..1]`, and returns the next offset `fOff'`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Header half of `gfAssembleMatchedStep`: writes `cVOff[r]`, `cTOff[r]`, `namesA[r]`,
`slotToT[r]`, `matched[t]` and returns the target branch index `t`. -/
wram_def gfAssembleMatchedHdr
    (r, fOff, brId, winFlow, matched, slotToT, namesA, cVOff, cTOff, outMeta) {
  cvPos := mem[outMeta]
  ctPos := mem[outMeta + 1]
  mem[cVOff + r] := cvPos
  mem[cTOff + r] := ctPos
  lv := mem[winFlow + fOff]
  vOffF := fOff + 1
  mem[namesA + r] := mem[winFlow + vOffF]
  lastV := mem[winFlow + vOffF + lv - 1]
  t := mem[brId + lastV]
  mem[slotToT + r] := t
  mem[matched + t] := 1
  return t
}

/-- Copy half of `gfAssembleMatchedStep`: copies path `r`'s vertices/edges and branch `t`'s
vertices/tree-edges into `cVBuf`/`cTBuf`, updates `outMeta[0..1]`, and returns `fOff'`. -/
wram_def gfAssembleMatchedCopy (copyTwoP : ℕ)
    (fOff, t, vOff, vBuf, teOff, teBuf, winFlow, cVBuf, cTBuf, outMeta) {
  cvPos := mem[outMeta]
  ctPos := mem[outMeta + 1]
  lv := mem[winFlow + fOff]
  vOffF := fOff + 1
  le := mem[winFlow + vOffF + lv]
  eOffF := vOffF + lv + 1
  cvPos := copyTwoP(winFlow, vOffF, lv - 1, vOff, vBuf, t, cVBuf, cvPos)
  ctPos := copyTwoP(winFlow, eOffF, le, teOff, teBuf, t, cTBuf, ctPos)
  mem[outMeta] := cvPos
  mem[outMeta + 1] := ctPos
  fOff := eOffF + le
  return fOff
}

/-- Specification of `gfAssembleMatchedHdr`. -/
def gfAssembleMatchedHdrSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (brIdF, winOut, matchedArr, slotArr, namesArr, cVOffArr, cTOffArr,
              r, fOff, cvPos, ctPos, lv, tr) args =>
    ⨆ (brIdA : ℕ) (winFlow : ℕ) (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ)
      (cVOffA : ℕ) (cTOffA : ℕ) (outMeta : ℕ),
    ⌜args = [r, fOff, brIdA, winFlow, matchedA, slotA, namesA, cVOffA, cTOffA, outMeta] ∧
      r < namesArr.length ∧ r < slotArr.length ∧ r < cVOffArr.length ∧ r < cTOffArr.length ∧
      tr < matchedArr.length ∧
      1 ≤ lv ∧ fOff + 1 + lv < winOut.length ∧
      winOut.getD fOff 0 = lv ∧
      winOut.getD (fOff + 1 + lv - 1) 0 < brIdF.length ∧
      brIdF.getD (winOut.getD (fOff + 1 + lv - 1) 0) 0 = tr ∧
      winOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brIdA brIdF *
      Assn.list winFlow winOut *
      Assn.list matchedA matchedArr *
      Assn.list slotA slotArr *
      Assn.list namesA namesArr *
      Assn.list cVOffA cVOffArr *
      Assn.list cTOffA cTOffArr *
      Assn.list outMeta [cvPos, ctPos]
  post := fun (brIdF, winOut, matchedArr, slotArr, namesArr, cVOffArr, cTOffArr,
               r, fOff, cvPos, ctPos, _, tr) args ret =>
    ⨆ (brIdA : ℕ) (winFlow : ℕ) (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ)
      (cVOffA : ℕ) (cTOffA : ℕ) (outMeta : ℕ),
    ⌜args = [r, fOff, brIdA, winFlow, matchedA, slotA, namesA, cVOffA, cTOffA, outMeta] ∧
      ret = tr⌝ *
      Assn.list brIdA brIdF *
      Assn.list winFlow winOut *
      Assn.list matchedA (matchedArr.set tr 1) *
      Assn.list slotA (slotArr.set r tr) *
      Assn.list namesA (namesArr.set r (winOut.getD (fOff + 1) 0)) *
      Assn.list cVOffA (cVOffArr.set r cvPos) *
      Assn.list cTOffA (cTOffArr.set r ctPos) *
      Assn.list outMeta [cvPos, ctPos]

set_option maxHeartbeats 400000 in
theorem gfAssembleMatchedHdr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some gfAssembleMatchedHdr) :
    Meets w p f ((gfAssembleMatchedHdrSpec w).withCost fun _ _ => 75) := by
  sep_enter ⟨brIdF, winOut, matchedArr, slotArr, namesArr, cVOffArr, cTOffArr,
    r, fOff, cvPos, ctPos, lv, tr⟩
    with hr_n hr_s hr_v hr_t htr_m hlv_pos hf_le hlv_g hlast_lt hbr_tr hwin_w hw1
  sep_words
  have hlv_idx : fOff < winOut.length := by wr_omega
  have hlv_eq : winOut[fOff]'hlv_idx = lv := by rw [← List.getD_eq_getElem _ 0]; exact hlv_g
  have hfirst_idx : fOff + 1 < winOut.length := by wr_omega
  have hlast_idx : fOff + 1 + lv - 1 < winOut.length := by wr_omega
  have hwin_fit : winFlow + winOut.length ≤ 2 ^ w :=
    (by assumption : winOut ≠ [] → winFlow + winOut.length ≤ 2 ^ w) (by intro h; simp [h] at hlv_idx)
  have hfit_f1 : fOff + 1 < 2 ^ w := by wr_omega
  have hfit_wf1 : winFlow + (fOff + 1) < 2 ^ w := by wr_omega
  have hfit_f2 : fOff + 1 + winOut[fOff]'hlv_idx < 2 ^ w := by rw [hlv_eq]; wr_omega
  have hfit_wf2 : winFlow + (fOff + 1) + winOut[fOff]'hlv_idx < 2 ^ w := by rw [hlv_eq]; wr_omega
  sep_step; sep_step -- cvPos, ctPos
  sep_step; sep_step -- mem[cVOff + r] := cvPos, mem[cTOff + r] := ctPos
  sep_step; sep_step -- lv, vOffF
  sep_step -- mem[namesA + r] := mem[winFlow + vOffF]
  sep_step -- lastV := mem[winFlow + vOffF + lv - 1]
  have hlast_eq : lastV = winOut.getD (fOff + 1 + lv - 1) 0 := by
    have h1 : lastV = winOut[fOff + winOut[fOff]'hlv_idx + 1 - 1]'(by wr_omega) := by assumption
    rw [h1, List.getD_eq_getElem _ 0 hlast_idx]
    congr 1; rw [hlv_eq]; wr_omega
  subst hlast_eq
  sep_step -- t := mem[brId + lastV]
  have ht_eq : t = tr := by
    have h1 : t = brIdF[winOut.getD (fOff + 1 + lv - 1) 0]'hlast_lt := by assumption
    rw [h1, ← List.getD_eq_getElem _ 0 hlast_lt]; exact hbr_tr
  subst ht_eq
  sep_step -- mem[slotToT + r] := tr
  sep_step -- mem[matched + tr] := 1
  sep_apply (congrArg (fun x => Assn.list namesA (namesArr.set r x))
    (List.getD_eq_getElem winOut 0 hfirst_idx).symm)
  sep_step -- return t

/-- Input bundle for `gfAssembleMatchedCopySpec`. -/
structure AssmCopyInput where
  winOut : List ℕ
  vOffL : List ℕ
  vBufL : List ℕ
  teOffL : List ℕ
  teBufL : List ℕ
  cVBufArr : List ℕ
  cTBufArr : List ℕ
  fOff : ℕ
  tr : ℕ
  cvPos : ℕ
  ctPos : ℕ
  lv : ℕ
  le : ℕ

/-- Specification of `gfAssembleMatchedCopy`. -/
def gfAssembleMatchedCopySpec (w : ℕ) : Spec AssmCopyInput where
  pre := fun inp args =>
    let loV := inp.vOffL.getD inp.tr 0
    let lenV := inp.vOffL.getD (inp.tr + 1) 0 - loV
    let loT := inp.teOffL.getD inp.tr 0
    let lenT := inp.teOffL.getD (inp.tr + 1) 0 - loT
    ⨆ (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ)
      (cVBufA : ℕ) (cTBufA : ℕ) (outMeta : ℕ),
    ⌜args = [inp.fOff, inp.tr, vOffA, vBufA, teOffA, teBufA, winFlow, cVBufA, cTBufA, outMeta] ∧
      1 ≤ inp.lv ∧ inp.fOff + 1 + inp.lv + 1 + inp.le ≤ inp.winOut.length ∧
      inp.winOut.getD inp.fOff 0 = inp.lv ∧
      inp.winOut.getD (inp.fOff + 1 + inp.lv) 0 = inp.le ∧
      inp.tr + 1 < inp.vOffL.length ∧ inp.tr + 1 < inp.teOffL.length ∧
      loV ≤ inp.vOffL.getD (inp.tr + 1) 0 ∧ inp.vOffL.getD (inp.tr + 1) 0 ≤ inp.vBufL.length ∧
      loT ≤ inp.teOffL.getD (inp.tr + 1) 0 ∧ inp.teOffL.getD (inp.tr + 1) 0 ≤ inp.teBufL.length ∧
      inp.cvPos + (inp.lv - 1) + lenV ≤ inp.cVBufArr.length ∧
      inp.ctPos + inp.le + lenT ≤ inp.cTBufArr.length ∧
      inp.winOut.length < 2 ^ w ∧ inp.cVBufArr.length < 2 ^ w ∧ inp.cTBufArr.length < 2 ^ w ∧
      inp.vOffL.getD (inp.tr + 1) 0 < 2 ^ w ∧ inp.teOffL.getD (inp.tr + 1) 0 < 2 ^ w ∧
      1 < 2 ^ w⌝ *
      Assn.list vOffA inp.vOffL *
      Assn.list vBufA inp.vBufL *
      Assn.list teOffA inp.teOffL *
      Assn.list teBufA inp.teBufL *
      Assn.list winFlow inp.winOut *
      Assn.list cVBufA inp.cVBufArr *
      Assn.list cTBufA inp.cTBufArr *
      Assn.list outMeta [inp.cvPos, inp.ctPos]
  post := fun inp args ret =>
    let loV := inp.vOffL.getD inp.tr 0
    let lenV := inp.vOffL.getD (inp.tr + 1) 0 - loV
    let loT := inp.teOffL.getD inp.tr 0
    let lenT := inp.teOffL.getD (inp.tr + 1) 0 - loT
    let dstV1 := inp.cVBufArr.take inp.cvPos ++
      ((inp.winOut.drop (inp.fOff + 1)).take (inp.lv - 1) ++ inp.cVBufArr.drop (inp.cvPos + (inp.lv - 1)))
    let dstV2 := dstV1.take (inp.cvPos + (inp.lv - 1)) ++
      ((inp.vBufL.drop loV).take lenV ++ dstV1.drop (inp.cvPos + (inp.lv - 1) + lenV))
    let dstT1 := inp.cTBufArr.take inp.ctPos ++
      ((inp.winOut.drop (inp.fOff + 1 + inp.lv + 1)).take inp.le ++ inp.cTBufArr.drop (inp.ctPos + inp.le))
    let dstT2 := dstT1.take (inp.ctPos + inp.le) ++
      ((inp.teBufL.drop loT).take lenT ++ dstT1.drop (inp.ctPos + inp.le + lenT))
    ⨆ (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ)
      (cVBufA : ℕ) (cTBufA : ℕ) (outMeta : ℕ),
    ⌜args = [inp.fOff, inp.tr, vOffA, vBufA, teOffA, teBufA, winFlow, cVBufA, cTBufA, outMeta] ∧
      ret = inp.fOff + 1 + inp.lv + 1 + inp.le⌝ *
      Assn.list vOffA inp.vOffL *
      Assn.list vBufA inp.vBufL *
      Assn.list teOffA inp.teOffL *
      Assn.list teBufA inp.teBufL *
      Assn.list winFlow inp.winOut *
      Assn.list cVBufA dstV2 *
      Assn.list cTBufA dstT2 *
      Assn.list outMeta [inp.cvPos + (inp.lv - 1) + lenV, inp.ctPos + inp.le + lenT]

set_option maxHeartbeats 500000 in
theorem gfAssembleMatchedCopy_meets {w : ℕ} {p : Program} {f copyTwoP : ℕ}
    (hp : p.procs[f]? = some (gfAssembleMatchedCopy copyTwoP))
    (hcopy2 : Meets w p copyTwoP ((gfCopyTwoSpec w).withCost fun x _ =>
      21 * (x.2.2.1 + (x.2.2.2.1.getD (x.2.2.2.2.2.1 + 1) 0 - x.2.2.2.1.getD x.2.2.2.2.2.1 0)) + 80)) :
    Meets w p f ((gfAssembleMatchedCopySpec w).withCost fun inp _ =>
      21 * ((inp.lv - 1) + (inp.vOffL.getD (inp.tr + 1) 0 - inp.vOffL.getD inp.tr 0)) +
      21 * (inp.le + (inp.teOffL.getD (inp.tr + 1) 0 - inp.teOffL.getD inp.tr 0)) + 240) := by
  sep_enter ⟨winOut, vOffL, vBufL, teOffL, teBufL, cVBufArr, cTBufArr, fOff, tr, cvPos, ctPos, lv, le0⟩
    with hlv_pos hf_le hlv_g hle_g htr_v htr_t hloV_le hhiV_le hloT_le hhiT_le hcv_le hct_le
      hwin_w hcvB_w hctB_w hvO1_w htO1_w hw1
  sep_words
  have hlv_idx : fOff < winOut.length := by wr_omega
  have hlv_eq : winOut[fOff]'hlv_idx = lv := by rw [← List.getD_eq_getElem _ 0]; exact hlv_g
  have hle_idx : fOff + 1 + lv < winOut.length := by wr_omega
  have hle_eq : winOut[fOff + 1 + lv]'hle_idx = le0 := by rw [← List.getD_eq_getElem _ 0]; exact hle_g
  have hwin_fit : winFlow + winOut.length ≤ 2 ^ w :=
    (by assumption : winOut ≠ [] → winFlow + winOut.length ≤ 2 ^ w) (by intro h; simp [h] at hlv_idx)
  have hfit_f1 : fOff + 1 < 2 ^ w := by wr_omega
  have hfit_wf1 : winFlow + (fOff + 1) < 2 ^ w := by wr_omega
  have hfit_f2 : fOff + 1 + winOut[fOff]'hlv_idx < 2 ^ w := by rw [hlv_eq]; wr_omega
  have hfit_f3 : fOff + 1 + winOut[fOff]'hlv_idx + 1 < 2 ^ w := by rw [hlv_eq]; wr_omega
  have hfit_wf2 : winFlow + (fOff + 1) + winOut[fOff]'hlv_idx < 2 ^ w := by rw [hlv_eq]; wr_omega
  sep_step; sep_step -- cvPos, ctPos
  sep_step; sep_step -- lv, vOffF
  sep_step -- le := mem[winFlow + vOffF + lv]
  have hle_r : le = le0 := by
    have h1 : le = winOut[fOff + winOut[fOff]'hlv_idx + 1]'(by wr_omega) := by assumption
    rw [h1]
    have hidx : fOff + winOut[fOff]'hlv_idx + 1 = fOff + 1 + lv := by rw [hlv_eq]; wr_omega
    simp only [hidx]; exact hle_eq
  rcases hle_r.symm with rfl
  sep_step -- eOffF := vOffF + lv + 1
  have heOffF_r : eOffF = fOff + 1 + lv + 1 := by rw [heOffF, hlv_eq]
  subst heOffF_r
  sep_step from (winOut, fOff + 1, lv - 1, vOffL, vBufL, tr, cVBufArr, cvPos)
  sep_step from (winOut, fOff + 1 + lv + 1, le0, teOffL, teBufL, tr, cTBufArr, ctPos)
  sep_step -- mem[outMeta] := cvPos
  sep_step -- mem[outMeta + 1] := ctPos
  have hfit_fend : fOff + 1 + lv + 1 + le0 < 2 ^ w := by wr_omega
  sep_step -- fOff := eOffF + le
  sep_step -- return fOff

end

end MinorDecomp
