/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Prims
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Glue procedures of the band programs: handle far-cycle builder

Implements `lhFarCycleStep` and `lhFarCycleProc`, computing `lhFarCycleDet M f len chs` for any
nonempty list of `k` chords (used for both the 4-chord `farA` cycle and the 2-chord `farR φ`
cycles of `letterHandleHostDet`) in linear time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 4. `lhFarCycleStep` and `lhFarCycleProc`: compute `lhFarCycleDet` -/

public section

/-- One chord contribution of `lhFarCycleDet`: the face arc from `pi1` to `ci2` followed by the
reversed chord mapped through `M.t0`. -/
@[expose] def lhFarPieceFlags (M : NodeMap) (f : Fin M.F) (len pi1 ci2 : ℕ) (Φ : List ℕ) :
    List (Fin M.F) :=
  letterArcFlags M.toMap f pi1 (letterSteps len ci2 pi1) ++ (lcFlagsFin M Φ).reverse.map M.t0

theorem lhFarPieceFlags_length (M : NodeMap) (f : Fin M.F) (len pi1 ci2 : ℕ) (Φ : List ℕ)
    (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lhFarPieceFlags M f len pi1 ci2 Φ).length = letterSteps len ci2 pi1 + Φ.length := by
  simp [lhFarPieceFlags, letterArcFlags, glue_lcFlagsFin_length M Φ hΦ]

theorem letterSteps_lt_of_lt {len ci2 pi1 : ℕ} (h1 : pi1 < len) (h2 : ci2 < len) :
    letterSteps len ci2 pi1 =
      if ci2 + len - pi1 < len then ci2 + len - pi1 else ci2 + len - pi1 - len := by
  unfold letterSteps
  by_cases h : ci2 + len - pi1 < len
  · simp [h, Nat.mod_eq_of_lt h]
  · simp [h, Nat.mod_eq_sub_mod (by wr_omega : len ≤ ci2 + len - pi1),
      Nat.mod_eq_of_lt (by wr_omega : ci2 + len - pi1 - len < len)]

/-- Prefix of `lhFarCycleDet.1` over the first `j` chords. -/
@[expose] def lhFarCyclePref (M : NodeMap) (f : Fin M.F) (len : ℕ)
    (chs : List (ℕ × ℕ × List ℕ)) (j : ℕ) : List (Fin M.F) :=
  let k := chs.length
  (List.range j).flatMap fun r =>
    let prev := chs.getD ((r + k - 1) % k) (0, 0, [])
    let c := chs.getD r (0, 0, [])
    lhFarPieceFlags M f len prev.1 c.2.1 c.2.2

theorem lhFarCyclePref_full (M : NodeMap) (f : Fin M.F) (len : ℕ)
    (chs : List (ℕ × ℕ × List ℕ)) :
    lhFarCyclePref M f len chs chs.length = (lhFarCycleDet M f len chs).1 := rfl

theorem lhFarCyclePref_succ (M : NodeMap) (f : Fin M.F) (len : ℕ)
    (chs : List (ℕ × ℕ × List ℕ)) (j : ℕ) :
    lhFarCyclePref M f len chs (j + 1) =
      lhFarCyclePref M f len chs j ++
        lhFarPieceFlags M f len (chs.getD ((j + chs.length - 1) % chs.length) (0, 0, [])).1
          (chs.getD j (0, 0, [])).2.1 (chs.getD j (0, 0, [])).2.2 := by
  simp [lhFarCyclePref, List.range_succ, List.flatMap_append]

end

@[expose] public section

/-- Append `lhFarPieceFlags M f len pi1 ci2 Φ` (mapped to `Fin.val`) at `(pCyc, pos)` and return
the updated cursor. -/
wram_def lhFarCycleStep (facePowP : ℕ)
    (pT0, pT1, f, len, pi1, ci2, pPhiF, lo, hi, pCyc, pos) {
  d := ci2 + len - pi1
  steps := d
  if d < len {
    steps := d
  } else {
    steps := d - len
  }
  z := facePowP(pT0, pT1, f, pi1)
  for r in 0 .. steps {
    mem[pCyc + pos] := z
    pos := pos + 1
    t := mem[pT0 + z]
    z := mem[pT1 + t]
  }
  plen := hi - lo
  for r in 0 .. plen {
    w := mem[pPhiF + (hi - 1 - r)]
    t := mem[pT0 + w]
    mem[pCyc + pos] := t
    pos := pos + 1
  }
  return pos
}

/-- Input of `lhFarCycleStep`. -/
structure FarCycleStepInput where
  M : NodeMap
  cap : ℕ
  f : Fin M.F
  len : ℕ
  pi1 : ℕ
  ci2 : ℕ
  phiFlat : List ℕ
  lo : ℕ
  hi : ℕ
  pref : List ℕ
  mRem : ℕ

/-- Specification of `lhFarCycleStep`. -/
def lhFarCycleStepSpec (w : ℕ) : Spec FarCycleStepInput where
  pre := fun x args =>
    let Φ := (x.phiFlat.drop x.lo).take (x.hi - x.lo)
    let piece := (lhFarPieceFlags x.M x.f x.len x.pi1 x.ci2 Φ).map Fin.val
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pPhiF : ℕ) (pCyc : ℕ),
      ⌜args = [pT0, pT1, x.f.1, x.len, x.pi1, x.ci2, pPhiF, x.lo, x.hi, pCyc, x.pref.length] ∧
        x.M.F ≤ x.cap ∧
        x.pi1 < x.len ∧ x.ci2 < x.len ∧ x.lo ≤ x.hi ∧ x.hi ≤ x.phiFlat.length ∧
        (∀ z ∈ Φ, z < x.M.F) ∧
        piece.length ≤ x.mRem ∧
        x.ci2 + x.len < 2 ^ w ∧
        pT0 + x.cap < 2 ^ w ∧ pT1 + x.cap < 2 ^ w ∧
        pPhiF + x.phiFlat.length < 2 ^ w ∧
        pCyc + x.pref.length + x.mRem < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab x.cap x.M.t0N) * Assn.list pT1 (tab x.cap x.M.t1N) *
      Assn.list pPhiF x.phiFlat *
      Assn.list pCyc (x.pref ++ List.replicate x.mRem 0)
  post := fun x args ret =>
    let Φ := (x.phiFlat.drop x.lo).take (x.hi - x.lo)
    let piece := (lhFarPieceFlags x.M x.f x.len x.pi1 x.ci2 Φ).map Fin.val
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pPhiF : ℕ) (pCyc : ℕ),
      ⌜args = [pT0, pT1, x.f.1, x.len, x.pi1, x.ci2, pPhiF, x.lo, x.hi, pCyc, x.pref.length] ∧
        ret = x.pref.length + piece.length⌝ *
      Assn.list pT0 (tab x.cap x.M.t0N) * Assn.list pT1 (tab x.cap x.M.t1N) *
      Assn.list pPhiF x.phiFlat *
      Assn.list pCyc ((x.pref ++ piece) ++ List.replicate (x.mRem - piece.length) 0)

/-- Cost of `lhFarCycleStep`: `O(len + (hi - lo) + 1)`. -/
def lhFarCycleStepCost (len plen : ℕ) : ℕ := 130 * len + 65 * plen + 110

end

set_option maxHeartbeats 4000000 in
public theorem lhFarCycleStep_meets {w : ℕ} {p : Program} {fn facePowP : ℕ}
    (hp : p.procs[fn]? = some (lhFarCycleStep facePowP))
    (hpow : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ =>
      lcFaceStepPowCost x.2.2.2)) :
    Meets w p fn ((lhFarCycleStepSpec w).withCost fun x _ =>
      lhFarCycleStepCost x.len (x.hi - x.lo)) := by
  sep_enter x with hcap hpi1 hci2 hlohi hhiL hΦF hrm hci2W hp0 hp1 hpPF hpC hw
  rcases x with ⟨M, cap, f, len, pi1, ci2, phiFlat, lo, hi, pref, mRem⟩
  dsimp only [lhFarCycleStepCost] at *
  wr_set Φ := (phiFlat.drop lo).take (hi - lo) with hΦdef
  have hΦL : Φ.length = hi - lo := by simp [Φ]; wr_omega
  wr_set stp := letterSteps len ci2 pi1 with hstp
  have hstpLt : stp < len := Nat.mod_lt _ (by wr_omega)
  have hstpEq : stp = if ci2 + len - pi1 < len then ci2 + len - pi1 else ci2 + len - pi1 - len :=
    letterSteps_lt_of_lt hpi1 hci2
  wr_set arc := (letterArcFlags M.toMap f pi1 stp).map Fin.val with harc
  wr_set revCh := ((lcFlagsFin M Φ).reverse.map M.t0).map Fin.val with hrevCh
  have harcL : arc.length = stp := by simp [arc, letterArcFlags]
  have hrevL : revCh.length = hi - lo := by
    simp [revCh, glue_lcFlagsFin_length M Φ hΦF, hΦL]
  have hpiece : (lhFarPieceFlags M f len pi1 ci2 Φ).map Fin.val = arc ++ revCh := by
    simp [lhFarPieceFlags, arc, revCh, stp]
  have hpieceL : ((lhFarPieceFlags M f len pi1 ci2 Φ).map Fin.val).length = stp + (hi - lo) := by
    rw [hpiece, List.length_append, harcL, hrevL]
  rw [hpieceL] at hrm
  sep_step; sep_step; sep_step
  · have hstp1 : ci2 + len - pi1 = stp := by
      rw [hstpEq]; simp [show ci2 + len - pi1 < len by wr_omega]
    sep_step
    rw [hd, hstp1]
    sep_step from (⟨M, cap, f, pi1⟩ : Σ M : NodeMap, ℕ × Fin M.F × ℕ)
    dsimp only [lcFaceStepPowCost]
    sep_for (fun r (st : ℕ) =>
      ⟨[pT0, pT1, f.1, len, pi1, ci2, pPhiF, lo, hi, pCyc, pref.length + r,
        ci2 + len - pi1, stp, (M.faceStep^[pi1 + r] f).1, r, st, 0, 0],
       r ≤ stp, 55 * (stp - r) + 60 * (hi - lo) + 40,
       [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N),
        Assn.list pPhiF phiFlat,
        Assn.list pCyc ((pref ++ arc.take r) ++ List.replicate (mRem - r) 0)]⟩) with t0
    · have hr : r < stp := by wr_omega
      have haT : arc.take (r + 1) = arc.take r ++ [(M.faceStep^[pi1 + r] f).1] := by
        rw [List.take_succ_eq_append_getElem (by wr_omega)]
        simp [arc, letterArcFlags]
      sep_step
      rw [glue_set_after (pref ++ arc.take r) (M.faceStep^[pi1 + r] f).1 (by wr_omega)
        (by simp; wr_omega), show mRem - r - 1 = mRem - (r + 1) by wr_omega,
        List.append_assoc pref, ← haT]
      sep_step
      sep_step
      have htn : t = (M.t0 (M.faceStep^[pi1 + r] f)).1 := by
        rw [ht, surf_getElem_tab]; simp [Map.t0N, (M.faceStep^[pi1 + r] f).2]
      subst htn
      have hzn : (tab cap M.t1N)[(M.t0 (M.faceStep^[pi1 + r] f)).1]'(by
          simp; have := (M.t0 (M.faceStep^[pi1 + r] f)).2; wr_omega) =
          (M.faceStep^[pi1 + (r + 1)] f).1 := by
        rw [surf_getElem_tab]
        simp only [Map.t1N, (M.t0 (M.faceStep^[pi1 + r] f)).2, ↓reduceDIte]
        rw [show pi1 + (r + 1) = (pi1 + r) + 1 by wr_omega, Function.iterate_succ_apply']
        rfl
      sep_step
    · rw [List.take_of_length_le (by wr_omega)]
      sep_step
      sep_for (fun r (st : ℕ × ℕ) =>
        ⟨[pT0, pT1, f.1, len, pi1, ci2, pPhiF, lo, hi, pCyc, pref.length + stp + r,
          ci2 + len - pi1, stp, (M.faceStep^[pi1 + stp] f).1, r, st.1, hi - lo, st.2],
         r ≤ hi - lo, 50 * (hi - lo - r) + 10,
         [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N),
          Assn.list pPhiF phiFlat,
          Assn.list pCyc ((pref ++ arc ++ revCh.take r) ++
            List.replicate (mRem - stp - r) 0)]⟩) with ⟨t1, w0⟩
      · have hr : r < hi - lo := by wr_omega
        have hidx : hi - 1 - r < phiFlat.length := by wr_omega
        have hΦval : (lcFlagsFin M Φ).map Fin.val = Φ := glue_lcFlagsFin_map_val M Φ hΦF
        have hΦget : phiFlat[hi - 1 - r]'hidx = Φ[hi - lo - 1 - r]'(by wr_omega) := by
          simp only [Φ, List.getElem_take, List.getElem_drop]
          congr 1; wr_omega
        have hwf : phiFlat[hi - 1 - r]'hidx < M.F := by
          rw [hΦget]; exact hΦF _ (List.getElem_mem _)
        have hrevGet : revCh[r]'(by wr_omega) = (M.t0 ⟨phiFlat[hi - 1 - r]'hidx, hwf⟩).1 := by
          have hCL := glue_lcFlagsFin_length M Φ hΦF
          have hrev_idx : ((lcFlagsFin M Φ).reverse[r]'(by simp [hCL, hΦL]; wr_omega)).1 =
              phiFlat[hi - 1 - r]'hidx := by
            rw [List.getElem_reverse]
            have h1 : ((lcFlagsFin M Φ).map Fin.val)[(lcFlagsFin M Φ).length - 1 - r]'(by
                simp [hCL, hΦL]; wr_omega) =
                ((lcFlagsFin M Φ)[(lcFlagsFin M Φ).length - 1 - r]'(by wr_omega)).1 :=
              List.getElem_map ..
            rw [← h1]
            simp only [hΦval, hCL, hΦL, hΦget]
          simp only [revCh, List.getElem_map]
          congr 2; exact Fin.ext hrev_idx
        have hrevT : revCh.take (r + 1) =
            revCh.take r ++ [(M.t0 ⟨phiFlat[hi - 1 - r]'hidx, hwf⟩).1] := by
          rw [List.take_succ_eq_append_getElem (by wr_omega), hrevGet]
        sep_step
        subst w_1
        sep_step
        have ht' : t = (M.t0 ⟨phiFlat[hi - 1 - r]'hidx, hwf⟩).1 := by
          rw [ht, surf_getElem_tab]; simp [Map.t0N, hwf]
        sep_step
        rw [glue_set_after (pref ++ arc ++ revCh.take r) t (by wr_omega)
          (by simp [harcL]; wr_omega), ht',
          show mRem - stp - r - 1 = mRem - stp - (r + 1) by wr_omega,
          List.append_assoc (pref ++ arc), ← hrevT]
        sep_step
      · rw [List.take_of_length_le (by wr_omega), List.append_assoc pref, ← hpiece,
          show mRem - stp - (hi - lo) =
            mRem - ((lhFarPieceFlags M f len pi1 ci2 Φ).map Fin.val).length by wr_omega]
        sep_run
        rw [← hΦdef, hpieceL]; wr_omega
  · have hstp2 : ci2 + len - pi1 - len = stp := by
      rw [hstpEq]; simp [show ¬(ci2 + len - pi1 < len) by wr_omega]
    sep_step
    rw [hd, hstp2]
    sep_step from (⟨M, cap, f, pi1⟩ : Σ M : NodeMap, ℕ × Fin M.F × ℕ)
    dsimp only [lcFaceStepPowCost]
    sep_for (fun r (st : ℕ) =>
      ⟨[pT0, pT1, f.1, len, pi1, ci2, pPhiF, lo, hi, pCyc, pref.length + r,
        ci2 + len - pi1, stp, (M.faceStep^[pi1 + r] f).1, r, st, 0, 0],
       r ≤ stp, 55 * (stp - r) + 60 * (hi - lo) + 40,
       [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N),
        Assn.list pPhiF phiFlat,
        Assn.list pCyc ((pref ++ arc.take r) ++ List.replicate (mRem - r) 0)]⟩) with t0
    · have hr : r < stp := by wr_omega
      have haT : arc.take (r + 1) = arc.take r ++ [(M.faceStep^[pi1 + r] f).1] := by
        rw [List.take_succ_eq_append_getElem (by wr_omega)]
        simp [arc, letterArcFlags]
      sep_step
      rw [glue_set_after (pref ++ arc.take r) (M.faceStep^[pi1 + r] f).1 (by wr_omega)
        (by simp; wr_omega), show mRem - r - 1 = mRem - (r + 1) by wr_omega,
        List.append_assoc pref, ← haT]
      sep_step
      sep_step
      have htn : t = (M.t0 (M.faceStep^[pi1 + r] f)).1 := by
        rw [ht, surf_getElem_tab]; simp [Map.t0N, (M.faceStep^[pi1 + r] f).2]
      subst htn
      have hzn : (tab cap M.t1N)[(M.t0 (M.faceStep^[pi1 + r] f)).1]'(by
          simp; have := (M.t0 (M.faceStep^[pi1 + r] f)).2; wr_omega) =
          (M.faceStep^[pi1 + (r + 1)] f).1 := by
        rw [surf_getElem_tab]
        simp only [Map.t1N, (M.t0 (M.faceStep^[pi1 + r] f)).2, ↓reduceDIte]
        rw [show pi1 + (r + 1) = (pi1 + r) + 1 by wr_omega, Function.iterate_succ_apply']
        rfl
      sep_step
    · rw [List.take_of_length_le (by wr_omega)]
      sep_step
      sep_for (fun r (st : ℕ × ℕ) =>
        ⟨[pT0, pT1, f.1, len, pi1, ci2, pPhiF, lo, hi, pCyc, pref.length + stp + r,
          ci2 + len - pi1, stp, (M.faceStep^[pi1 + stp] f).1, r, st.1, hi - lo, st.2],
         r ≤ hi - lo, 50 * (hi - lo - r) + 10,
         [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N),
          Assn.list pPhiF phiFlat,
          Assn.list pCyc ((pref ++ arc ++ revCh.take r) ++
            List.replicate (mRem - stp - r) 0)]⟩) with ⟨t1, w0⟩
      · have hr : r < hi - lo := by wr_omega
        have hidx : hi - 1 - r < phiFlat.length := by wr_omega
        have hΦval : (lcFlagsFin M Φ).map Fin.val = Φ := glue_lcFlagsFin_map_val M Φ hΦF
        have hΦget : phiFlat[hi - 1 - r]'hidx = Φ[hi - lo - 1 - r]'(by wr_omega) := by
          simp only [Φ, List.getElem_take, List.getElem_drop]
          congr 1; wr_omega
        have hwf : phiFlat[hi - 1 - r]'hidx < M.F := by
          rw [hΦget]; exact hΦF _ (List.getElem_mem _)
        have hrevGet : revCh[r]'(by wr_omega) = (M.t0 ⟨phiFlat[hi - 1 - r]'hidx, hwf⟩).1 := by
          have hCL := glue_lcFlagsFin_length M Φ hΦF
          have hrev_idx : ((lcFlagsFin M Φ).reverse[r]'(by simp [hCL, hΦL]; wr_omega)).1 =
              phiFlat[hi - 1 - r]'hidx := by
            rw [List.getElem_reverse]
            have h1 : ((lcFlagsFin M Φ).map Fin.val)[(lcFlagsFin M Φ).length - 1 - r]'(by
                simp [hCL, hΦL]; wr_omega) =
                ((lcFlagsFin M Φ)[(lcFlagsFin M Φ).length - 1 - r]'(by wr_omega)).1 :=
              List.getElem_map ..
            rw [← h1]
            simp only [hΦval, hCL, hΦL, hΦget]
          simp only [revCh, List.getElem_map]
          congr 2; exact Fin.ext hrev_idx
        have hrevT : revCh.take (r + 1) =
            revCh.take r ++ [(M.t0 ⟨phiFlat[hi - 1 - r]'hidx, hwf⟩).1] := by
          rw [List.take_succ_eq_append_getElem (by wr_omega), hrevGet]
        sep_step
        subst w_1
        sep_step
        have ht' : t = (M.t0 ⟨phiFlat[hi - 1 - r]'hidx, hwf⟩).1 := by
          rw [ht, surf_getElem_tab]; simp [Map.t0N, hwf]
        sep_step
        rw [glue_set_after (pref ++ arc ++ revCh.take r) t (by wr_omega)
          (by simp [harcL]; wr_omega), ht',
          show mRem - stp - r - 1 = mRem - stp - (r + 1) by wr_omega,
          List.append_assoc (pref ++ arc), ← hrevT]
        sep_step
      · rw [List.take_of_length_le (by wr_omega), List.append_assoc pref, ← hpiece,
          show mRem - stp - (hi - lo) =
            mRem - ((lhFarPieceFlags M f len pi1 ci2 Φ).map Fin.val).length by wr_omega]
        sep_run
        rw [← hΦdef, hpieceL]; wr_omega

@[expose] public section

/-- Compute `lhFarCycleDet M f len chs` for a nonempty list of `k` chords stored as `(pI1, pI2)`
and CSR `(pPhiF, pPhiO)`. Writes `tc.1.map Fin.val` to `pCyc` (zero-padded to `capCyc`) and
`[tc.1.length, tc.2.1]` to `pOutMeta`, returning `tc.1.length`. -/
wram_def lhFarCycleProc (facePowP stepP : ℕ)
    (pT0, pT1, pT2, f, len, k, pI1, pI2, pPhiF, pPhiO, pCyc, pOutMeta) {
  pos := 0
  for j in 0 .. k {
    prev := j - 1
    if j == 0 {
      prev := k - 1
    } else {
      prev := j - 1
    }
    pi1 := mem[pI1 + prev]
    ci2 := mem[pI2 + j]
    lo := mem[pPhiO + j]
    hi := mem[pPhiO + (j + 1)]
    pos := stepP(pT0, pT1, f, len, pi1, ci2, pPhiF, lo, hi, pCyc, pos)
  }
  lastI1 := mem[pI1 + (k - 1)]
  w := facePowP(pT0, pT1, f, lastI1)
  fSide := mem[pT2 + w]
  mem[pOutMeta + 0] := pos
  mem[pOutMeta + 1] := fSide
  return pos
}

/-- Input of `lhFarCycleProc`. -/
structure FarCycleInput where
  M : NodeMap
  cap : ℕ
  f : Fin M.F
  len : ℕ
  chs : List (ℕ × ℕ × List ℕ)
  capCyc : ℕ

/-- Specification of `lhFarCycleProc`. -/
def lhFarCycleProcSpec (w : ℕ) : Spec FarCycleInput where
  pre := fun x args =>
    let k := x.chs.length
    let i1s := x.chs.map (·.1)
    let i2s := x.chs.map (·.2.1)
    let phis := x.chs.map (·.2.2)
    let tc := lhFarCycleDet x.M x.f x.len x.chs
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pI1 : ℕ) (pI2 : ℕ)
      (pPhiF : ℕ) (pPhiO : ℕ) (pCyc : ℕ) (pOutMeta : ℕ),
      ⌜args = [pT0, pT1, pT2, x.f.1, x.len, k, pI1, pI2, pPhiF, pPhiO, pCyc, pOutMeta] ∧
        x.M.F ≤ x.cap ∧ 0 < k ∧
        (∀ c ∈ x.chs, c.1 < x.len ∧ c.2.1 < x.len ∧ ∀ z ∈ c.2.2, z < x.M.F) ∧
        tc.1.length ≤ x.capCyc ∧
        2 * x.len < 2 ^ w ∧
        pT0 + x.cap < 2 ^ w ∧ pT1 + x.cap < 2 ^ w ∧ pT2 + x.cap < 2 ^ w ∧
        pI1 + k < 2 ^ w ∧ pI2 + k < 2 ^ w ∧
        pPhiF + phis.flatten.length < 2 ^ w ∧ pPhiO + k + 1 < 2 ^ w ∧
        pCyc + x.capCyc < 2 ^ w ∧ pOutMeta + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pT0 (tab x.cap x.M.t0N) *
      Assn.list pT1 (tab x.cap x.M.t1N) *
      Assn.list pT2 (tab x.cap x.M.t2N) *
      Assn.list pI1 i1s * Assn.list pI2 i2s *
      Assn.list pPhiF phis.flatten * Assn.list pPhiO (csrListOffs phis) *
      Assn.free pCyc x.capCyc * Assn.free pOutMeta 2
  post := fun x args ret =>
    let k := x.chs.length
    let i1s := x.chs.map (·.1)
    let i2s := x.chs.map (·.2.1)
    let phis := x.chs.map (·.2.2)
    let tc := lhFarCycleDet x.M x.f x.len x.chs
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pI1 : ℕ) (pI2 : ℕ)
      (pPhiF : ℕ) (pPhiO : ℕ) (pCyc : ℕ) (pOutMeta : ℕ),
      ⌜args = [pT0, pT1, pT2, x.f.1, x.len, k, pI1, pI2, pPhiF, pPhiO, pCyc, pOutMeta] ∧
        ret = tc.1.length⌝ *
      Assn.list pT0 (tab x.cap x.M.t0N) *
      Assn.list pT1 (tab x.cap x.M.t1N) *
      Assn.list pT2 (tab x.cap x.M.t2N) *
      Assn.list pI1 i1s * Assn.list pI2 i2s *
      Assn.list pPhiF phis.flatten * Assn.list pPhiO (csrListOffs phis) *
      Assn.list pCyc (tc.1.map Fin.val ++ List.replicate (x.capCyc - tc.1.length) 0) *
      Assn.list pOutMeta [tc.1.length, tc.2.1]

/-- Cost of `lhFarCycleProc`: `O((k + 1) * len + ∑ |Φ_j| + 1)`. -/
def lhFarCycleProcCost (x : FarCycleInput) : ℕ :=
  (130 * x.len + 185) * x.chs.length + 65 * (x.chs.map (·.2.2)).flatten.length + 70 * x.len + 120

end

private lemma list_getLastD_eq {α : Type*} (l : List α) (d : α) (h : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(by wr_omega) := by
  cases l with
  | nil => simp at h
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => simpa using ih b

private lemma csrListOffs_getElem (xss : List (List ℕ)) (j : ℕ) (hj : j ≤ xss.length) :
    (csrListOffs xss)[j]'(by simp [csrListOffs]; wr_omega) = (xss.take j).flatten.length := by
  cases j with
  | zero => simp [csrListOffs]
  | succ m =>
    simp only [csrListOffs, List.getElem_ofFn, List.length_flatten,
      List.take_succ_eq_append_getElem (by wr_omega : m < xss.length), List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]

private lemma lhFarCyclePref_length_le (M : NodeMap) (f : Fin M.F) (len : ℕ)
    (chs : List (ℕ × ℕ × List ℕ)) (j : ℕ) (hj : j ≤ chs.length) :
    (lhFarCyclePref M f len chs j).length ≤ (lhFarCycleDet M f len chs).1.length := by
  have h1 : lhFarCyclePref M f len chs chs.length = lhFarCyclePref M f len chs j ++
      ((List.range chs.length).drop j).flatMap fun r =>
        lhFarPieceFlags M f len (chs.getD ((r + chs.length - 1) % chs.length) (0, 0, [])).1
          (chs.getD r (0, 0, [])).2.1 (chs.getD r (0, 0, [])).2.2 := by
    unfold lhFarCyclePref
    rw [← List.flatMap_append, show List.range j = (List.range chs.length).take j by
      rw [List.take_range, Nat.min_eq_left hj], List.take_append_drop]
  have h2 := congrArg List.length h1
  rw [lhFarCyclePref_full, List.length_append] at h2
  wr_omega

set_option maxHeartbeats 6000000 in
public theorem lhFarCycleProc_meets {w : ℕ} {p : Program} {fn facePowP stepP : ℕ}
    (hp : p.procs[fn]? = some (lhFarCycleProc facePowP stepP))
    (hpow : Meets w p facePowP ((lcFaceStepPowSpec w).withCost fun x _ =>
      lcFaceStepPowCost x.2.2.2))
    (hstep : Meets w p stepP ((lhFarCycleStepSpec w).withCost fun x _ =>
      lhFarCycleStepCost x.len (x.hi - x.lo))) :
    Meets w p fn ((lhFarCycleProcSpec w).withCost fun x _ => lhFarCycleProcCost x) := by
  sep_enter x with hcap hk hchs hcapC h2len hp0 hp1 hp2 hpI1 hpI2 hpPF hpPO hpC hpOM hw
  rcases x with ⟨M, cap, f, len, chs, capCyc⟩
  dsimp only [lhFarCycleProcCost] at *
  wr_set k := chs.length with hkdef
  wr_set i1s := chs.map (·.1) with hi1s
  wr_set i2s := chs.map (·.2.1) with hi2s
  wr_set phis := chs.map (·.2.2) with hphis
  have hi1L : i1s.length = k := by simp [i1s, k]
  have hi2L : i2s.length = k := by simp [i2s, k]
  have hphisL : phis.length = k := by simp [phis, k]
  have hpoL : (csrListOffs phis).length = k + 1 := by simp [csrListOffs, phis, k]
  wr_set tc := lhFarCycleDet M f len chs with htc
  sep_step
  sep_apply (show Assn.free pCyc capCyc = Assn.list pCyc (List.replicate capCyc 0) from rfl)
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pref := (lhFarCyclePref M f len chs j).map Fin.val
    ⟨[pT0, pT1, pT2, f.1, len, k, pI1, pI2, pPhiF, pPhiO, pCyc, pOutMeta,
      pref.length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0, 0, 0],
     j ≤ k,
     (130 * len + 170) * (k - j) +
       65 * (phis.flatten.length - (phis.take j).flatten.length) + 70 * len + 60,
     [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N), Assn.list pT2 (tab cap M.t2N),
      Assn.list pI1 i1s, Assn.list pI2 i2s,
      Assn.list pPhiF phis.flatten, Assn.list pPhiO (csrListOffs phis),
      Assn.list pCyc (pref ++ List.replicate (capCyc - pref.length) 0),
      Assn.free pOutMeta 2]⟩)
    with ⟨pr0, pi0, ci0, lo0, hi0⟩
  · have hj : j < k := by wr_omega
    wr_set pref := (lhFarCyclePref M f len chs j).map Fin.val with hpref
    have hprefLe : pref.length ≤ tc.1.length := by
      simpa [pref] using lhFarCyclePref_length_le M f len chs j (by wr_omega)
    have hnextLe : (lhFarCyclePref M f len chs (j + 1)).length ≤ tc.1.length :=
      lhFarCyclePref_length_le M f len chs (j + 1) (by wr_omega)
    have hsl := glue_flatten_slice phis (by simpa [phis] using hj) []
    simp only [List.append_nil] at hsl
    have htakeS : (phis.take (j + 1)).flatten.length =
        (phis.take j).flatten.length + (chs[j]'hj).2.2.length := by
      rw [glueFlat_take_succ phis (by simpa [phis] using hj), List.length_append]; simp [phis]
    have htakeLe := glueFlat_take_length_le phis (j + 1)
    have hlo_eq : (csrListOffs phis)[j]'(by simp [csrListOffs, phis]; wr_omega) =
        (phis.take j).flatten.length := csrListOffs_getElem phis j (by wr_omega)
    have hhi_eq : (csrListOffs phis)[j + 1]'(by simp [csrListOffs, phis]; wr_omega) =
        (phis.take j).flatten.length + (chs[j]'hj).2.2.length := by
      rw [csrListOffs_getElem phis (j + 1) (by wr_omega)]; exact htakeS
    have hΦeq : (phis.flatten.drop (phis.take j).flatten.length).take (chs[j]'hj).2.2.length =
        (chs[j]'hj).2.2 := by simpa [phis] using hsl.1
    have hcj := hchs (chs[j]'hj) (List.getElem_mem hj)
    sep_step; sep_step
    · have hj0 : j = 0 := by assumption
      have hprIdx : (j + k - 1) % k = k - 1 := by rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]
      have hcpr := hchs (chs[k - 1]'(by wr_omega)) (List.getElem_mem _)
      sep_step; sep_step; sep_step; sep_step; sep_step
      have hlo' : lo = (phis.take j).flatten.length := hlo_1.trans hlo_eq
      have hhi' : hi = (phis.take j).flatten.length + (chs[j]'hj).2.2.length := hhi_1.trans hhi_eq
      subst hlo' hhi'
      have hsub : (phis.take j).flatten.length + (chs[j]'hj).2.2.length -
          (phis.take j).flatten.length = (chs[j]'hj).2.2.length := by wr_omega
      have hpi1_val : (chs.getD ((j + k - 1) % k) (0, 0, [])).1 = i1s[k - 1]'(by wr_omega) := by
        rw [hprIdx, List.getD_eq_getElem _ _ (by wr_omega)]; simp [i1s]
      have hci2_val : (chs.getD j (0, 0, [])).2.1 = i2s[j]'(by wr_omega) := by
        rw [List.getD_eq_getElem _ _ hj]; simp [i2s]
      have hsuccP : (lhFarCyclePref M f len chs (j + 1)).map Fin.val =
          pref ++ (lhFarPieceFlags M f len (chs.getD ((j + k - 1) % k) (0, 0, [])).1
            (chs.getD j (0, 0, [])).2.1 (chs[j]'hj).2.2).map Fin.val := by
        rw [lhFarCyclePref_succ, List.map_append, List.getD_eq_getElem _ _ hj]
      have hpi1Lt : (chs.getD ((j + k - 1) % k) (0, 0, [])).1 < len := by
        rw [hprIdx, List.getD_eq_getElem _ _ (by wr_omega)]; exact hcpr.1
      have hci2Lt : (chs.getD j (0, 0, [])).2.1 < len := by
        rw [List.getD_eq_getElem _ _ hj]; exact hcj.2.1
      have hΦF' : ∀ z ∈ (phis.flatten.drop (phis.take j).flatten.length).take
          ((phis.take j).flatten.length + (chs[j]'hj).2.2.length -
            (phis.take j).flatten.length), z < M.F := by
        rw [hsub, hΦeq]; exact hcj.2.2
      have hpieceLe : ((lhFarPieceFlags M f len (chs.getD ((j + k - 1) % k) (0, 0, [])).1
          (chs.getD j (0, 0, [])).2.1
          ((phis.flatten.drop (phis.take j).flatten.length).take
            ((phis.take j).flatten.length + (chs[j]'hj).2.2.length -
              (phis.take j).flatten.length))).map Fin.val).length ≤ capCyc - pref.length := by
        rw [hsub, hΦeq]
        have hlenS := congrArg List.length hsuccP
        rw [List.length_append, List.length_map] at hlenS; wr_omega
      sep_step from (⟨M, cap, f, len, (chs.getD ((j + k - 1) % k) (0, 0, [])).1,
        (chs.getD j (0, 0, [])).2.1, phis.flatten, (phis.take j).flatten.length,
        (phis.take j).flatten.length + (chs[j]'hj).2.2.length, pref, capCyc - pref.length⟩ :
        FarCycleStepInput)
      rw [hsub, hΦeq, ← hsuccP]
      have hlenS := congrArg List.length hsuccP
      rw [List.length_append] at hlenS
      rw [Nat.sub_sub, ← hlenS]
      dsimp only [lhFarCycleStepCost]
      · have hlin : (130 * (len : ℤ) + 170) * ((k : ℤ) - j) =
            (130 * (len : ℤ) + 170) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) + (130 * (len : ℤ) + 170) := by
          push_cast; ring
        wr_omega
      · rw [h_2, hsub, hΦeq, hsuccP, List.length_append]
    · have hjpos : 0 < j := by wr_omega
      have hprIdx : (j + k - 1) % k = j - 1 := by
        rw [show j + k - 1 = (j - 1) + k by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      have hcpr := hchs (chs[j - 1]'(by wr_omega)) (List.getElem_mem _)
      sep_step; sep_step; sep_step; sep_step; sep_step
      have hlo' : lo = (phis.take j).flatten.length := hlo_1.trans hlo_eq
      have hhi' : hi = (phis.take j).flatten.length + (chs[j]'hj).2.2.length := hhi_1.trans hhi_eq
      subst hlo' hhi'
      have hsub : (phis.take j).flatten.length + (chs[j]'hj).2.2.length -
          (phis.take j).flatten.length = (chs[j]'hj).2.2.length := by wr_omega
      have hpi1_val : (chs.getD ((j + k - 1) % k) (0, 0, [])).1 = i1s[j - 1]'(by wr_omega) := by
        rw [hprIdx, List.getD_eq_getElem _ _ (by wr_omega)]; simp [i1s]
      have hci2_val : (chs.getD j (0, 0, [])).2.1 = i2s[j]'(by wr_omega) := by
        rw [List.getD_eq_getElem _ _ hj]; simp [i2s]
      have hsuccP : (lhFarCyclePref M f len chs (j + 1)).map Fin.val =
          pref ++ (lhFarPieceFlags M f len (chs.getD ((j + k - 1) % k) (0, 0, [])).1
            (chs.getD j (0, 0, [])).2.1 (chs[j]'hj).2.2).map Fin.val := by
        rw [lhFarCyclePref_succ, List.map_append, List.getD_eq_getElem _ _ hj]
      have hpi1Lt : (chs.getD ((j + k - 1) % k) (0, 0, [])).1 < len := by
        rw [hprIdx, List.getD_eq_getElem _ _ (by wr_omega)]; exact hcpr.1
      have hci2Lt : (chs.getD j (0, 0, [])).2.1 < len := by
        rw [List.getD_eq_getElem _ _ hj]; exact hcj.2.1
      have hΦF' : ∀ z ∈ (phis.flatten.drop (phis.take j).flatten.length).take
          ((phis.take j).flatten.length + (chs[j]'hj).2.2.length -
            (phis.take j).flatten.length), z < M.F := by
        rw [hsub, hΦeq]; exact hcj.2.2
      have hpieceLe : ((lhFarPieceFlags M f len (chs.getD ((j + k - 1) % k) (0, 0, [])).1
          (chs.getD j (0, 0, [])).2.1
          ((phis.flatten.drop (phis.take j).flatten.length).take
            ((phis.take j).flatten.length + (chs[j]'hj).2.2.length -
              (phis.take j).flatten.length))).map Fin.val).length ≤ capCyc - pref.length := by
        rw [hsub, hΦeq]
        have hlenS := congrArg List.length hsuccP
        rw [List.length_append, List.length_map] at hlenS; wr_omega
      sep_step from (⟨M, cap, f, len, (chs.getD ((j + k - 1) % k) (0, 0, [])).1,
        (chs.getD j (0, 0, [])).2.1, phis.flatten, (phis.take j).flatten.length,
        (phis.take j).flatten.length + (chs[j]'hj).2.2.length, pref, capCyc - pref.length⟩ :
        FarCycleStepInput)
      rw [hsub, hΦeq, ← hsuccP]
      have hlenS := congrArg List.length hsuccP
      rw [List.length_append] at hlenS
      rw [Nat.sub_sub, ← hlenS]
      dsimp only [lhFarCycleStepCost]
      · have hlin : (130 * (len : ℤ) + 170) * ((k : ℤ) - j) =
            (130 * (len : ℤ) + 170) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) + (130 * (len : ℤ) + 170) := by
          push_cast; ring
        wr_omega
      · rw [h_2, hsub, hΦeq, hsuccP, List.length_append]
  · rw [lhFarCyclePref_full]
    have hlast := hchs (chs[k - 1]'(by wr_omega)) (List.getElem_mem _)
    have hlastEq : (chs.getLastD (0, 0, [])).1 = (chs[k - 1]'(by wr_omega)).1 := by
      rw [list_getLastD_eq chs (0, 0, []) hk]
    have hlastLt : (chs.getLastD (0, 0, [])).1 < len := by rw [hlastEq]; exact hlast.1
    have htakeFull : (phis.take k).flatten.length = phis.flatten.length := by
      rw [List.take_of_length_le (by wr_omega)]
    sep_step
    have hlI1 : lastI1 = (chs.getLastD (0, 0, [])).1 := by
      rw [hlastI1, hlastEq]; simp [i1s]
    subst hlI1
    sep_step from (⟨M, cap, f, (chs.getLastD (0, 0, [])).1⟩ : Σ M : NodeMap, ℕ × Fin M.F × ℕ)
    wr_set w0 : Fin M.F := M.faceStep^[(chs.getLastD (0, 0, [])).1] f with hw0
    have hw' : w_1 = w0.1 := by assumption
    subst hw'
    sep_step
    have hfS' : fSide = tc.2.1 := by
      rw [hfSide, surf_getElem_tab]; simp [Map.t2N, tc, lhFarCycleDet, w0]
    sep_apply (show Assn.free pOutMeta 2 = Assn.list pOutMeta [0, 0] from rfl)
    sep_step; sep_step
    have hmeta : ([0, 0].set 0 (tc.1.map Fin.val).length).set 1 fSide = [tc.1.length, tc.2.1] := by
      rw [hfS', List.length_map]; rfl
    rw [hmeta, List.length_map]
    dsimp only [lcFaceStepPowCost]
    sep_run

end MinorDecomp
