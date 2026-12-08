/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop
public import MinorDecomp.Nest.BandAlgoPlanarRunMainSpecs
public import Mathlib.Computability.Partrec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Entry for the Planar Picture Program (`BandAlgoPlanarRunCropMain`)

Bridges `lpCropStage` (`BandAlgoPlanarRunCrop.lean`) to the Stage (a) specification
`lpRunMainCropSpec w lpRunCropC` (`BandAlgoPlanarRunMainSpecs.lean`) consumed by
`bandPlanarPictureRun`:

- `lpRunCropC`: explicit computable constant `fun _ => 15000` (`lpRunCropC_computable`).
- `lpRunCrop`: thin 1-call entry taking `[p, n, c, r, inPtr, inLen, hp]` and forwarding
  `(p, c, r, inPtr, inLen, hp)` to `lpCropStage`.
- `lpRunCrop_meets`: verifies that `lpRunCrop` meets
  `(lpRunMainCropSpec w lpRunCropC).withCost fun x _ => planarPictureCost lpRunCropC x.1`,
  converting `lpRunCropTabs I pt * Q ≤ Assn.block hp (newHp - hp)` into
  `lpRunCropTabs I pt * Assn.gc` via zero-credit preservation of `Assn.list` and `Assn.block`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Zero-Credit Preservation for `lpRunCropTabs` and `Assn.block` -/

private lemma lpCMain_mul_zero_credits {P Q : Assn}
    (hP : ∀ h c, P h c → c = 0) (hQ : ∀ h c, Q h c → c = 0) :
    ∀ h c, (P * Q) h c → c = 0 := by
  rintro h c ⟨h₁, h₂, c₁, c₂, _, _, rfl, hp, hq⟩
  rw [hP h₁ c₁ hp, hQ h₂ c₂ hq]; wr_omega

private lemma lpCMain_list_zero_credits (a : ℕ) (xs : List ℕ) :
    ∀ h c, Assn.list a xs h c → c = 0 := by
  induction xs generalizing a with
  | nil =>
    intro h c hL
    exact hL.2
  | cons x xs ih =>
    intro h c hL
    exact lpCMain_mul_zero_credits (fun _ _ hp => hp.2) (ih (a + 1)) h c hL

private lemma lpCMain_cropTabs_zero_credits (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    ∀ h c, lpRunCropTabs I pt h c → c = 0 := by
  dsimp only [lpRunCropTabs]
  repeat first
    | (with_reducible apply lpCMain_mul_zero_credits)
    | (with_reducible exact lpCMain_list_zero_credits _ _)

private lemma lpCMain_drop_Q {P Q : Assn} {a n : ℕ}
    (hP0 : ∀ h c, P h c → c = 0) (hblk : P * Q ≤ Assn.block a n) :
    P * Q ≤ P * Assn.gc := by
  rintro h c ⟨h₁, h₂, c₁, c₂, hdisj, hunion, hc, hP, hQ⟩
  have hB : 0 ≤ c := Assn.noDebt_block a n h c
    (hblk h c ⟨h₁, h₂, c₁, c₂, hdisj, hunion, hc, hP, hQ⟩)
  have hc1 : c₁ = 0 := hP0 h₁ c₁ hP
  exact ⟨h₁, h₂, c₁, c₂, hdisj, hunion, hc, hP, by show (0 : ℤ) ≤ c₂; wr_omega⟩

/-! ## 2. Stage (a) Entry `lpRunCrop` and `lpRunCrop_meets` -/

@[expose] public section

/-- Explicit constant factor for Stage (a) (`lpRunCrop`) in `planarPictureCost`. -/
def lpRunCropC : ℕ × ℕ → ℕ := fun _ => 15000

/-- Stage (a) entry for `bandPlanarPictureRun`: forwards `(p, c, r, inPtr, inLen, hp)` to
`lpCropStage` and returns the next free heap pointer `newHp`. -/
wram_def lpRunCrop (cropStageP : ℕ) (p, n, c, r, inPtr, inLen, hp) {
  newHp := cropStageP(p, c, r, inPtr, inLen, hp)
  return newHp
}

end

/-- `lpRunCropC` is computable. -/
public theorem lpRunCropC_computable : Computable lpRunCropC :=
  Computable.const 15000

attribute [local irreducible] planarCropDet lpRunCropTabs LpRunCropPtrs.Fits
  Lemma107PlanarInput.Pre

/-- **Stage (a) entry verification:** `lpRunCrop` meets `lpRunMainCropSpec w lpRunCropC` with
explicit linear cost `planarPictureCost lpRunCropC I`. -/
public theorem lpRunCrop_meets {w : ℕ} {prog : Program} {fn cropStageP : ℕ}
    (hproc : prog.procs[fn]? = some (lpRunCrop cropStageP))
    (hCrop : Meets w prog cropStageP ((lpCropStageSpec w).withCost fun x _ =>
      lpCropStageCost x.1.enc.length)) :
    Meets w prog fn ((lpRunMainCropSpec w lpRunCropC).withCost fun x _ =>
      planarPictureCost lpRunCropC x.1) := by
  sep_enter ⟨I, rem⟩ with hpre hinFit hhpFit
  wr_set E := I.enc.length
  have hsp : lpCropStageSpace E ≤ planarPictureCost lpRunCropC I := by
    dsimp [lpCropStageSpace, planarPictureCost, lpRunCropC]; wr_omega
  have hcost : lpCropStageCost E + 40 ≤ planarPictureCost lpRunCropC I := by
    dsimp [lpCropStageCost, planarPictureCost, lpRunCropC]; wr_omega
  wr_set rem' := planarPictureCost lpRunCropC I - lpCropStageSpace E + rem
  have hrem_eq : planarPictureCost lpRunCropC I + rem = lpCropStageSpace E + rem' := by
    dsimp [rem']; wr_omega
  have hhp_fit' : hp + lpCropStageSpace E + rem' < 2 ^ w := by wr_omega
  rw [hrem_eq]
  sep_step from (⟨I, rem'⟩ : Lemma107PlanarInput × ℕ)
  have hptDesc : pt.pDesc = hp := by assumption
  have hlo : hp ≤ newHp := by assumption
  have hhi : newHp ≤ hp + lpCropStageSpace E := by assumption
  have hptFits : pt.Fits I w := by assumption
  have hblk : lpRunCropTabs I pt * Q ≤ Assn.block hp (newHp - hp) := by assumption
  have hhi' : newHp ≤ hp + planarPictureCost lpRunCropC I := by wr_omega
  have hfree_eq : hp + lpCropStageSpace E - newHp + rem' =
      rem + (hp + planarPictureCost lpRunCropC I - newHp) := by
    dsimp [rem']; wr_omega
  sep_apply (show Assn.free newHp (hp + lpCropStageSpace E - newHp + rem') =
      Assn.free newHp rem * Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp) by
    rw [hfree_eq]; exact Assn.free_add' newHp rem _)
  have hdrop : lpRunCropTabs I pt * Q ≤ lpRunCropTabs I pt * Assn.gc :=
    lpCMain_drop_Q (lpCMain_cropTabs_zero_credits I pt) hblk
  refine SE.ret (v := newHp) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpRunMainCropSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of inPtr (Assn.le_iSup_of hp (Assn.le_iSup_of newHp
      (Assn.le_iSup_of pt le_rfl)))) le_rfl)
  have hrearr :
      [Assn.list inPtr I.enc, lpRunCropTabs I pt, Q, Assn.free newHp rem,
        Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp)].prod ≤
      Assn.list inPtr I.enc * lpRunCropTabs I pt * Assn.free newHp rem *
        Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp) * Assn.gc := by
    calc [Assn.list inPtr I.enc, lpRunCropTabs I pt, Q, Assn.free newHp rem,
            Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp)].prod
        = Assn.list inPtr I.enc * (lpRunCropTabs I pt * Q) * Assn.free newHp rem *
            Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp) := by
          simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
      _ ≤ Assn.list inPtr I.enc * (lpRunCropTabs I pt * Assn.gc) * Assn.free newHp rem *
            Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp) := by
          gcongr
      _ = Assn.list inPtr I.enc * lpRunCropTabs I pt * Assn.free newHp rem *
            Assn.free (newHp + rem) (hp + planarPictureCost lpRunCropC I - newHp) * Assn.gc := by
          ac_rfl
  refine le_trans (Assn.mul_le_mul_of_le le_rfl hrearr) ?_
  sep_entail
  dsimp only [E] at hcost; wr_omega

end MinorDecomp
