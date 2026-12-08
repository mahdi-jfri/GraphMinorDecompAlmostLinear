/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopWrapA
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Level Loop and Its Neighbours in the Terms of `lhRunSphereBack`

After the cell collector, `lhRunSphereBack` packs the input of the level loop, runs the level
loop, and writes the descriptor of stage (d). This file turns the published specs of these three
calls into the specs `lhRunSphTopPackSpec`, `lhRunSphTopLevelsSpec` and `lhRunSphTopDescSpec` of
`BandAlgoLetterHandleRunSphereTopBackSpec.lean` (Theorems `lhRunSphTop_pack_meets`,
`lhRunSphTop_levels_meets` and `lhRunSphTop_desc_meets`).

The level loop reads the lists that `lhRunSphLevelsInAssn` names. Lemma
`lhRunSphTop_levelsFrame_eq` takes them out of the folded tables of stages (a) to (c), the
unpacked sphere map and the cell tables of the sphere. The writer of the descriptor gives the
tables of stage (d) through the agreement Lemma `lhRunSphMain_tabs_eq`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet lhRunSphPieceRecs lhRunSphChordTab

/-! ## 1. Facts on the named value -/

/-- The first restricted path fits in a word, by the restriction pointers fitting. -/
public theorem lhRunSphTop_pcropA_fit {pt : LhRunCropPtrs} {idx : Lemma107Idx} {w : ℕ}
    (h : pt.Fits idx w) :
    pt.pPcropA + ((letterHandleCropDet idx).P_crop 0).encode.length < 2 ^ w :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

public theorem lhRunSphTopLvlIn_space (y : LhRunSphBackIn) :
    lhRunSphLevelsSpace (lhRunSphTopLvlIn y) = lhRunSphTopLvlSpace y.idx y.st := rfl

public theorem lhRunSphTopLvlIn_rem (y : LhRunSphBackIn) : (lhRunSphTopLvlIn y).rem = y.rem := rfl

/-- The input that `lhRunSphPackLvlIn` packs is the input of the level loop
(Lemma `lhRunSphMain_packLvlWords_eq`). -/
public theorem lhRunSphTop_packWords (y : LhRunSphBackIn) :
    lhRunSphPackLvlInWords (lhRunSphMain_packLvlIn y.idx y.st y.pIn y.pCr y.pRc0 y.pRc1 y.pSphEnc
      (lhRunSphTopPLift y.idx y.st y.hp2) (y.hp + 102) y.hp3
      (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n)) =
    (lhRunSphTopLvlIn y).words :=
  lhRunSphMain_packLvlWords_eq y.idx y.st y.hfo y.pIn y.pCr y.pRc0 y.pRc1 y.pSphEnc _ _ _ _ _

/-- The cycles and the level cycles that the level loop computes are those of the sphere
(Lemma `lhRunSphMain_levels_eq`). They give the first four words of the summary of the level
loop. -/
public theorem lhRunSphTop_lvl_eqs (y : LhRunSphBackIn) (f : LhRunSphereFacts y.idx y.st) :
    lhRunSphLevelsDs (lhRunSphTopLvlIn y) = (lhSpD y.idx y.st).D ∧
      lhRunSphLevelsGams (lhRunSphTopLvlIn y) = (lhSpD y.idx y.st).lv.Γ := by
  obtain ⟨hDs, hGams, -⟩ := lhRunSphMain_levels_eq y.idx y.st f y.hfo y.pIn y.pCr y.pRc0 y.pRc1
    y.hp3 (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n) y.rem
  exact ⟨hDs, hGams⟩

public theorem lhRunSphTopLvlIn_n (y : LhRunSphBackIn) : (lhRunSphTopLvlIn y).n = y.idx.n := rfl

/-! ## 2. The lists of the level loop inside the folded tables -/

/-- The rest of the tables that the level loop does not read. -/
@[expose] public noncomputable def lhRunSphTopLevelsRest (y : LhRunSphBackIn) : Assn :=
  let idx := y.idx
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx y.st
  let G := idx.S.graph
  lhRunSphTopInRest idx y.pIn *
  Assn.list y.pCr.pPcropA (cr.P_crop 0).encode * lhRunSphTopCropRest idx y.pCr *
  Assn.list y.pRc0.pDesc (y.pRc0.desc (rc 0)) * lhRunSphTopRectRest G (rc 0) y.pRc0 *
  Assn.list y.pRc1.pDesc (y.pRc1.desc (rc 1)) * lhRunSphTopRectRest G (rc 1) y.pRc1 *
  lhRunSphTopKeepRest idx y.st (y.hp3 + lhRunSphUnpackSpace (lhSpD idx y.st).A_sph.F G.n)

/-- Regrouping of a product of assertions, used by Lemma `lhRunSphTop_levelsFrame_eq`. -/
theorem lhRunSphTop_regroupL
    {In IR Pc B0 CR D0 S0 Ra0 RR0 D1 S1 Ra1 RR1 T0 T1 T2 Lb IsN K L KR : Assn}
    (hL : In * S0 * S1 * B0 * Ra0 * Ra1 * T0 * T1 * T2 * Lb * IsN * K = L * KR) :
    In * IR * (Pc * B0 * CR) * (D0 * S0 * Ra0 * RR0) * (D1 * S1 * Ra1 * RR1) *
      T0 * T1 * T2 * Lb * IsN * K =
      L * (IR * Pc * CR * D0 * RR0 * D1 * RR1 * KR) := by
  calc _ = (In * S0 * S1 * B0 * Ra0 * Ra1 * T0 * T1 * T2 * Lb * IsN * K) *
        (IR * Pc * CR * D0 * RR0 * D1 * RR1) := by ac_rfl
    _ = _ := by rw [hL]; ac_rfl

/-- The tables that the level loop reads are `lhRunSphLevelsInAssn` of its input and the rest
(Lemma `lhRunSphTop_levels_view`). -/
public theorem lhRunSphTop_levelsFrame_eq (y : LhRunSphBackIn) (f : LhRunSphereFacts y.idx y.st)
    (pf : LhRunSphPasteFacts y.idx y.st) :
    lhRunInputTabs y.idx y.pIn * lhRunSphTopCropTail y.idx y.pCr *
      lhRunRectTabs y.idx.S.graph (lhRcD y.idx y.st 0) y.pRc0 *
      lhRunRectTabs y.idx.S.graph (lhRcD y.idx y.st 1) y.pRc1 *
      Assn.list y.hp3 (mapT0Table (lhSpD y.idx y.st).A_sph.toMap) *
      Assn.list (y.hp3 + (lhSpD y.idx y.st).A_sph.F) (mapT1Table (lhSpD y.idx y.st).A_sph.toMap) *
      Assn.list (y.hp3 + 2 * (lhSpD y.idx y.st).A_sph.F)
        (mapT2Table (lhSpD y.idx y.st).A_sph.toMap) *
      Assn.list (y.hp3 + 3 * (lhSpD y.idx y.st).A_sph.F) (nodeMapLabEnc (lhSpD y.idx y.st).A_sph) *
      Assn.list (y.hp3 + 5 * (lhSpD y.idx y.st).A_sph.F)
        (lcNodeMaskDet (lhSpD y.idx y.st).A_sph y.idx.S.graph.n) *
      lhRunSphCellsKeepAssn (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) y.idx.S.graph.m
        (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n)
        (lhRunSphMain_capN y.idx y.st) (lhRunSphMain_capP y.idx y.st)
        (lhRunSphMain_capV y.idx y.st) (lhRunSphMain_capE y.idx y.st) =
    lhRunSphLevelsInAssn (lhRunSphTopLvlIn y) * lhRunSphTopLevelsRest y := by
  rw [lhRunSphTop_input_view, lhRunSphTop_crop_view, lhRunSphTop_rect_view,
    lhRunSphTop_rect_view]
  exact lhRunSphTop_regroupL (lhRunSphTop_levels_view y.idx y.st f pf y.hfo y.pIn y.pCr y.pRc0
    y.pRc1 y.pRf y.po y.hp2 y.hp3
    (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n)
    (lhRunSphTopLvlSpace y.idx y.st + y.rem) y.rem)

/-! ## 3. The packing of the input of the level loop -/

set_option maxHeartbeats 2000000 in
/-- `lhRunSphPackLvlIn` meets `lhRunSphTopPackSpec` when it meets its published spec. -/
public theorem lhRunSphTop_pack_meets {w : ℕ} {p : Program} {fn : ℕ}
    (h : Meets w p fn ((lhRunSphPackLvlInSpec w).withCost fun _ _ => lhRunSphPackLvlInCost)) :
    Meets w p fn ((lhRunSphTopPackSpec w).withCost fun _ _ => lhRunSphPackLvlInCost) := by
  refine lhRunSphTop_meets_wrapA
    (fun y => lhRunSphMain_packLvlIn y.idx y.st y.pIn y.pCr y.pRc0 y.pRc1 y.pSphEnc
      (lhRunSphTopPLift y.idx y.st y.hp2) (y.hp + 102) y.hp3
      (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n))
    (fun y => [y.idx.n, y.pIn.cylPtr, y.pCr.pDesc, y.pRc0.pDesc, y.pRc1.pDesc, y.hp + 98,
      y.hp + 102, y.hp + 145, y.hp + 108,
      y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n, y.hp + 149])
    (LhRunSphBackOk w)
    (fun y => lhRunSphTopInRest y.idx y.pIn *
      Assn.list y.pCr.pB0 (letterHandleCropDet y.idx).ring.b0 * lhRunSphTopCropRest y.idx y.pCr *
      Assn.list y.pRc0.pSelAll (lhRcD y.idx y.st 0).selAll *
      Assn.list y.pRc0.pRailsS (Transaction.mk (lhRcD y.idx y.st 0).rails_S).encode *
      lhRunSphTopRectRest y.idx.S.graph (lhRcD y.idx y.st 0) y.pRc0 *
      Assn.list y.pRc1.pSelAll (lhRcD y.idx y.st 1).selAll *
      Assn.list y.pRc1.pRailsS (Transaction.mk (lhRcD y.idx y.st 1).rails_S).encode *
      lhRunSphTopRectRest y.idx.S.graph (lhRcD y.idx y.st 1) y.pRc1) h ?_ ?_
  · intro y args
    dsimp only [lhRunSphTopPackSpec, lhRunSphPackLvlInSpec]
    rw [lhRunSphTop_input_view, lhRunSphTop_crop_view, lhRunSphTop_rect_view,
      lhRunSphTop_rect_view]
    refine Assn.pure_mul_le.2 fun hφ => Assn.le_pure_mul hφ ?_
    obtain ⟨-, hok⟩ := hφ
    have hhp := hok.hhp
    have hfit := hok.hfit
    have hIn := hok.hIn.1
    have hCr := hok.hCr.1
    have hR0 := hok.hRc0.1
    have hR1 := hok.hRc1.1
    have hPc := lhRunSphTop_pcropA_fit hok.hCr
    have hEnc := hok.hEnc
    have hw := hok.hw
    simp only [lhRunSphTopLvlSpace, lhRunSphTopCellsSpace, lhRunSphCellsSpace] at hfit
    dsimp only [lhRunSphMain_packLvlIn, lhRunSphCellsQPtrs]
    sep_entail
  · intro y v hok
    dsimp only [lhRunSphTopPackSpec, lhRunSphPackLvlInSpec]
    rw [lhRunSphTop_packWords, lhRunSphTop_input_view, lhRunSphTop_crop_view,
      lhRunSphTop_rect_view, lhRunSphTop_rect_view]
    dsimp only [lhRunSphMain_packLvlIn]
    sep_entail

/-! ## 4. The level loop -/

set_option maxHeartbeats 2000000 in
/-- `lhRunSphereLevels` meets `lhRunSphTopLevelsSpec` when it meets its published spec. -/
public theorem lhRunSphTop_levels_meets {w : ℕ} {p : Program} {fn : ℕ}
    (h : Meets w p fn ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x)) :
    Meets w p fn ((lhRunSphTopLevelsSpec w).withCost
      fun y _ => lhRunSphLevelsCost (lhRunSphTopLvlIn y)) := by
  refine lhRunSphTop_meets_wrapA lhRunSphTopLvlIn
    (fun y => [y.hp + 149, y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F
      y.idx.S.graph.n + lhRunSphTopCellsSpace y.idx y.st, y.hp + 182])
    (LhRunSphBackOk w) lhRunSphTopLevelsRest h ?_ ?_
  · intro y args
    dsimp only [lhRunSphTopLevelsSpec, lhRunSphereLevelsSpec]
    rw [lhRunSphTopLvlIn_space, lhRunSphTopLvlIn_rem]
    refine Assn.pure_mul_le.2 fun hφ => Assn.le_pure_mul hφ ?_
    obtain ⟨-, hok⟩ := hφ
    rw [lhRunSphTop_levelsFrame_eq y (lhRunSphereFacts_of y.idx hok.hℓ hok.hpre hok.hst)
      (lhRunSphPasteFacts_of y.idx hok.hℓ hok.hpre hok.hst)]
    have hhp := hok.hhp
    have hfit := hok.hfit
    have hV := hok.needs.levels y.hfo y.hp3 (y.hp + 149) (y.hp + 182) y.rem hok.hw (by wr_omega)
      (by wr_omega) hfit
    sep_entail
  · intro y v hok
    dsimp only [lhRunSphTopLevelsSpec, lhRunSphereLevelsSpec]
    rw [lhRunSphTopLvlIn_space, lhRunSphTopLvlIn_rem,
      lhRunSphTop_levelsFrame_eq y (lhRunSphereFacts_of y.idx hok.hℓ hok.hpre hok.hst)
        (lhRunSphPasteFacts_of y.idx hok.hℓ hok.hpre hok.hst)]
    sep_entail
    rw [Assn.credits_zero, one_mul]
    exact Assn.NoDebt.le_gc (by assumption)

/-! ## 5. The writer of the descriptor -/

set_option maxHeartbeats 2000000 in
/-- `lhRunSphereWriteDesc` meets `lhRunSphTopDescSpec` when it meets its published spec. The
tables of stage (d) come from Lemma `lhRunSphMain_tabs_eq`. -/
public theorem lhRunSphTop_desc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (h : Meets w p fn ((lhRunSphereWriteDescSpec w).withCost fun _ _ => lhRunSphWriteDescCost)) :
    Meets w p fn ((lhRunSphTopDescSpec w).withCost fun _ _ => lhRunSphWriteDescCost) := by
  refine lhRunSphTop_meets_wrapA
    (fun y => (lhRunSphMain_writeDescIn y.idx y.st y.po y.pSphEnc
        (lhRunSphTopPLift y.idx y.st y.hp2) y.hp3
        (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n) y.hp
        (lhRunSphLevelsOutWords (lhRunSphTopLvlIn y)
          (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n +
            lhRunSphTopCellsSpace y.idx y.st)),
      lhRunSphLevelsOutPtrs (lhRunSphTopLvlIn y)
        (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n +
          lhRunSphTopCellsSpace y.idx y.st)))
    (fun y => [y.hp + 66, y.hp + 98, y.hp + 102, y.hp + 145, y.hp + 108,
      y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n, y.hp + 182, y.hp])
    (LhRunSphBackOk w)
    (fun y =>
      let sp := lhSpD y.idx y.st
      let F := sp.A_sph.F
      let hp4 := y.hp3 + lhRunSphUnpackSpace F y.idx.S.graph.n
      lhRunChordKeepTabs sp y.po *
      Assn.list y.hp3 (mapT0Table sp.A_sph.toMap) *
      Assn.list (y.hp3 + F) (mapT1Table sp.A_sph.toMap) *
      Assn.list (y.hp3 + 2 * F) (mapT2Table sp.A_sph.toMap) *
      Assn.list (y.hp3 + 3 * F) (nodeMapLabEnc sp.A_sph) *
      Assn.list (y.hp3 + 4 * F) (nodeMapLabTable sp.A_sph) *
      Assn.list (y.hp3 + 5 * F) (lcNodeMaskDet sp.A_sph y.idx.S.graph.n) *
      lhRunSphCellsKeepAssn (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) y.idx.S.graph.m hp4
        (lhRunSphMain_capN y.idx y.st) (lhRunSphMain_capP y.idx y.st)
        (lhRunSphMain_capV y.idx y.st) (lhRunSphMain_capE y.idx y.st) *
      lhRunSphLevelsKeepAssn (lhRunSphTopLvlIn y) (hp4 + lhRunSphTopCellsSpace y.idx y.st))
    h ?_ ?_
  · intro y args
    dsimp only [lhRunSphTopDescSpec, lhRunSphereWriteDescSpec]
    refine Assn.pure_mul_le.2 fun hφ => Assn.le_pure_mul hφ ?_
    obtain ⟨-, hok⟩ := hφ
    obtain ⟨hDs, hGams⟩ := lhRunSphTop_lvl_eqs y (lhRunSphereFacts_of y.idx hok.hℓ hok.hpre hok.hst)
    have hhp := hok.hhp
    have hfit := hok.hfit
    have hEnc := hok.hEnc
    have hw := hok.hw
    simp only [lhRunSphTopCellsSpace, lhRunSphCellsSpace] at hfit
    dsimp only [lhRunSphMain_writeDescIn, lhRunSphCellsQPtrs]
    sep_entail
    all_goals simp only [hDs, hGams, lhRunSphTopLvlIn_n]
  · intro y v hok
    have e := lhRunSphMain_tabs_eq y.idx y.st (lhRunSphereFacts_of y.idx hok.hℓ hok.hpre hok.hst)
      (lhRunSphPasteFacts_of y.idx hok.hℓ hok.hpre hok.hst) y.hfo y.pIn y.pCr y.pRc0 y.pRc1
      y.pRf y.po y.pSphEnc (lhRunSphTopPLift y.idx y.st y.hp2) y.hp2 y.hp3
      (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n)
      (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n +
        lhRunSphTopCellsSpace y.idx y.st) y.hp (lhRunSphTopLvlSpace y.idx y.st + y.rem) y.rem
    dsimp only at e
    dsimp only [lhRunSphTopDescSpec, lhRunSphereWriteDescSpec]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (le_of_eq e)) le_rfl)
    dsimp only [lhRunSphMain_writeDescIn]
    sep_entail

end MinorDecomp
