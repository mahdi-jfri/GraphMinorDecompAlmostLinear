/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopWrapB
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): `lhRunSphereBack` Meets Its Spec

`lhRunSphereBack` is the second half of stage (d). It reads three pointers from the buffers
that the first half filled, then calls the cell collector, the packing of the input of the
level loop, the level loop and the writer of the descriptor. Theorem `lhRunSphereBack_meets`
proves that it meets `lhRunSphereBackSpec` when its four calls meet their published specs. The
proof runs the body with the specs of the calls in the terms of stage (d)
(`BandAlgoLetterHandleRunSphereTopWrapA.lean` and `BandAlgoLetterHandleRunSphereTopWrapB.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet lhRunSphPieceRecs lhRunSphChordTab

set_option maxHeartbeats 2000000 in
/-- `lhRunSphereBack` meets its spec when its four calls meet their specs in the terms of
stage (d). -/
theorem lhRunSphereBack_meets_of {w : ℕ} {p : Program} {fn cellsP packP levelsP descP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereBack cellsP packP levelsP descP))
    (hC : Meets w p cellsP ((lhRunSphTopCellsSpec w).withCost
      fun y _ => lhRunSphCellsCost (lhRunSphTopCellsIn y)))
    (hP : Meets w p packP ((lhRunSphTopPackSpec w).withCost fun _ _ => lhRunSphPackLvlInCost))
    (hL : Meets w p levelsP ((lhRunSphTopLevelsSpec w).withCost
      fun y _ => lhRunSphLevelsCost (lhRunSphTopLvlIn y)))
    (hD : Meets w p descP ((lhRunSphTopDescSpec w).withCost fun _ _ => lhRunSphWriteDescCost)) :
    Meets w p fn ((lhRunSphereBackSpec w).withCost fun y _ => lhRunSphBackCost y) := by
  sep_enter ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩ with hok
  have hhp : hp + 199 < 2 ^ w := hok.hhp
  have hmwl : (po.metaWords (lhRcD idx st) (lhSpD idx st)).length = 32 := rfl
  have hcdl : (pCr.desc idx).length = 52 := rfl
  sep_apply (lhRunSphTop_crop_split idx pCr)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- simplify loaded pSides and mG
  have hpSides' : pSides = po.pSides := hpSides
  have hmG' : mG = idx.S.graph.m := hmG
  sep_step from ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩
  sep_step from ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩
  sep_step from ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩
  sep_step from ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩
  sep_apply (lhRunSphTop_crop_split idx pCr).symm
  have hfit : hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
      lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st + rem < 2 ^ w := hok.hfit
  have hneeds : LhRunSphereNeeds w idx st pIn pCr pRc0 pRc1 pRf := hok.needs
  have hfits := hneeds.fits po hfo hp hp3 pSphEnc (lhRunSphTopPLift idx st hp2) rem
    (lhRunSphLevelsOutWords
      (lhRunSphTopLvlIn ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3, rem, hfo⟩)
      (hp3 + lhRunSphUnpackSpace (lhSpD idx st).A_sph.F idx.S.graph.n +
        lhRunSphTopCellsSpace idx st)) hok.hpo hok.hw (by wr_omega) (by wr_omega)
  have hcost : lhRunSphBackCost ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp, hp2, hp3,
      rem, hfo⟩ = lhRunSphCellsCost (lhRunSphTopCellsIn ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po,
        pSphEnc, hp, hp2, hp3, rem, hfo⟩) + lhRunSphPackLvlInCost +
      lhRunSphLevelsCost (lhRunSphTopLvlIn ⟨idx, st, pIn, pCr, pRc0, pRc1, pRf, po, pSphEnc, hp,
        hp2, hp3, rem, hfo⟩) + lhRunSphWriteDescCost + 1000 := rfl
  sep_step

/-- `lhRunSphereBack` meets its spec when its four calls meet their published specs. -/
public theorem lhRunSphereBack_meets {w : ℕ} {p : Program} {fn cellsP packP levelsP descP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereBack cellsP packP levelsP descP))
    (hC : Meets w p cellsP ((lhRunSphereCellsSpec w).withCost fun x _ => lhRunSphCellsCost x))
    (hP : Meets w p packP ((lhRunSphPackLvlInSpec w).withCost fun _ _ => lhRunSphPackLvlInCost))
    (hL : Meets w p levelsP ((lhRunSphereLevelsSpec w).withCost fun x _ => lhRunSphLevelsCost x))
    (hD : Meets w p descP ((lhRunSphereWriteDescSpec w).withCost
      fun _ _ => lhRunSphWriteDescCost)) :
    Meets w p fn ((lhRunSphereBackSpec w).withCost fun y _ => lhRunSphBackCost y) :=
  lhRunSphereBack_meets_of hfn (lhRunSphTop_cells_meets hC) (lhRunSphTop_pack_meets hP)
    (lhRunSphTop_levels_meets hL) (lhRunSphTop_desc_meets hD)

end MinorDecomp
