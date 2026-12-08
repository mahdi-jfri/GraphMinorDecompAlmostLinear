/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesSplit
public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Wram.FastArithHook

/-!
# The Facts and the Size of Stage (d) (`BandAlgoPlanarRunCyclesFacts`)

- `LpRunCyclesFacts I st surfCh`: the facts that stage (d) needs on its plain data
  `lpRunCycData I st surfCh`: the facts `LpRunCycIn.Ok` of the loop, and that the level
  functions `cycD`, `cycΓ` of the data give the lists of `planarCyclesDet`.
- `lpRunCyclesCap`, `lpRunCyclesSpace`, `lpRunCyclesCost`: the slot size, the free words and the
  time of stage (d).
- `lpRunCycOut_eq`: with these facts, the output `lpRunCycOut` of `lpRunCyclesRun` is
  `lpRunCyclesTabs`; `lpRunCycOutPtrs_fits`: its pointers fit in a word.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The facts of stage (d): the facts of the loop on the plain data, and that the level functions
of the data give the cycles and traces of `planarCyclesDet`. -/
structure LpRunCyclesFacts (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ) :
    Prop where
  hok : (lpRunCycData I st surfCh).Ok
  hD1 : (List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycD 0) =
    (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).D1
  hD2 : (List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycD 1) =
    (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).D2
  hG1 : (List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycΓ 0) =
    (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).Γ1
  hG2 : (List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycΓ 1) =
    (planarCyclesDet I (planarCropDet I) (planarRectDet I (planarCropDet I) st)
      (planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st))).Γ2

/-- The slot size of stage (d): `3 E + |rails words| + 8`. -/
noncomputable def lpRunCyclesCap (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  3 * I.enc.length +
    (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode.length + 8

/-- The free words of stage (d): the descriptor, the node mask, the edge-cell table, the path
starts, the six tables of `capV = nLev * cap` words, and the `nLev` slots of `27 * cap` words. -/
noncomputable def lpRunCyclesSpace (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  18 + I.S.graph.n + I.S.graph.m + (planarRectDet I (planarCropDet I) st).rails_S.length +
    (6 * ((3 * I.n + 2) * lpRunCyclesCap I st + (3 * I.n + 2) + 1) +
      (3 * I.n + 2) * (27 * lpRunCyclesCap I st))

/-- The time of stage (d). -/
noncomputable def lpRunCyclesCost (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let rb := planarRefBandDet (planarCropDet I) (planarRectDet I (planarCropDet I) st)
  60 * rb.M_ref.F + 70 * (rb.surfCells.map Cell.edges).flatten.length +
    130 * rb.surfCells.length + 80 * (planarRectDet I (planarCropDet I) st).rails_S.length +
    (3 * I.n + 2) * (6200 * lpRunCyclesCap I st + 5000) + 1500

end

public section

/-- The output of the run is the output of stage (d). -/
theorem lpRunCycOut_eq {I : Lemma107PlanarInput} {st : PlanarStripOut} {surfCh : List ℕ}
    (hf : LpRunCyclesFacts I st surfCh) (pt : LpRunCyclesPtrs) :
    lpRunCycOut (lpRunCycData I st surfCh) pt = lpRunCyclesTabs I st pt := by
  have hnl : (lpRunCycData I st surfCh).nLev = 3 * I.n + 2 := rfl
  have hV : ∀ o, (lpRunCycData I st surfCh).lvV o (3 * I.n + 2) =
      ((List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycD o)).map Cycle.verts := by
    intro o; simp [LpRunCycIn.lvV, Function.comp_def]
  have hE : ∀ o, (lpRunCycData I st surfCh).lvE o (3 * I.n + 2) =
      ((List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycD o)).map Cycle.edges := by
    intro o; simp [LpRunCycIn.lvE, Function.comp_def]
  have hG : ∀ o, (lpRunCycData I st surfCh).lvG o (3 * I.n + 2) =
      (List.range (3 * I.n + 2)).map ((lpRunCycData I st surfCh).cycΓ o) := fun o => rfl
  unfold lpRunCycOut lpRunCyclesTabs lpRunCycOutDesc lpRunCyclesDesc
  rw [hnl, hV 0, hV 1, hE 0, hE 1, hG 0, hG 1, hf.hD1, hf.hD2, hf.hG1, hf.hG2]

/-- The pointers of the output of the run fit in a word. -/
theorem lpRunCycOutPtrs_fits {I : Lemma107PlanarInput} {st : PlanarStripOut} {surfCh : List ℕ}
    (hf : LpRunCyclesFacts I st surfCh) {w pd t : ℕ}
    (ht : t + (⟨lpRunCycData I st surfCh, lpRunCyclesCap I st⟩ : LpRunCycRunIn).space < 2 ^ w)
    (hpd : pd + 18 < 2 ^ w) :
    (lpRunCycOutPtrs pd t ((lpRunCycData I st surfCh).nLev * lpRunCyclesCap I st)
      (lpRunCycData I st surfCh).nLev).Fits I st w := by
  wr_set x := lpRunCycData I st surfCh with hx
  have hcap : x.capOf ≤ lpRunCyclesCap I st := le_refl _
  obtain ⟨a1, a2, a3⟩ := LpRunCycIn.lv_flat_le hf.hok hcap (o := 0) (by wr_omega) x.nLev le_rfl
  obtain ⟨b1, b2, b3⟩ := LpRunCycIn.lv_flat_le hf.hok hcap (o := 1) (by wr_omega) x.nLev le_rfl
  have hnl : x.nLev = 3 * I.n + 2 := rfl
  have hV : ∀ o, x.lvV o x.nLev = ((List.range x.nLev).map (x.cycD o)).map Cycle.verts := by
    intro o; simp [LpRunCycIn.lvV, Function.comp_def]
  have hE : ∀ o, x.lvE o x.nLev = ((List.range x.nLev).map (x.cycD o)).map Cycle.edges := by
    intro o; simp [LpRunCycIn.lvE, Function.comp_def]
  have hG : ∀ o, x.lvG o x.nLev = (List.range x.nLev).map (x.cycΓ o) := fun o => rfl
  rw [hV, hnl, hf.hD1] at a1
  rw [hE, hnl, hf.hD1] at a2
  rw [hG, hnl, hf.hG1] at a3
  rw [hV, hnl, hf.hD2] at b1
  rw [hE, hnl, hf.hD2] at b2
  rw [hG, hnl, hf.hG2] at b3
  have hsp : (⟨x, lpRunCyclesCap I st⟩ : LpRunCycRunIn).space =
      6 * (x.nLev * lpRunCyclesCap I st + x.nLev + 1) + x.nLev * (27 * lpRunCyclesCap I st) :=
    rfl
  rw [hsp, hnl] at ht
  unfold LpRunCyclesPtrs.Fits lpRunCycOutPtrs
  dsimp only
  rw [hnl]
  wr_omega

end

end MinorDecomp
