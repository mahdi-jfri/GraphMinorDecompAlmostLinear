/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueMap
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Part 2: Unpack Pasted Sphere Map (`lhRunSphereUnpack`)

Unpacks an encoded `NodeMap` (`pEnc`) onto the bump heap in 3 calls:
1. `lcUnpackMap`: allocates and fills `pT0, pT1, pT2, pLb` (`4 * M.F` words),
2. `lhRunLabEncToTab`: fills `pLabTab` (`nodeMapLabTable M`, `M.F` words),
3. `lcNodeMask`: fills `pIsNode` (`lcNodeMaskDet M nV`, `nV` words),
writing `[pT0, pT1, pT2, pLb, pLabTab, pIsNode]` to `pOut[0..5]` and returning `hp + 5 * M.F + nV`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphereUnpack`. -/
structure LhRunSphUnpackInput where
  M : NodeMap
  nV : ℕ
  rem : ℕ

/-- Bump space consumed by `lhRunSphereUnpack` (`5 * F + nV`, zero waste). -/
def lhRunSphUnpackSpace (F nV : ℕ) : ℕ :=
  5 * F + nV

/-- Linear cost bound for `lhRunSphereUnpack`. -/
def lhRunSphUnpackCost (F : ℕ) : ℕ :=
  270 * F + 400

/-- Precondition bundle for `lhRunSphereUnpack`. -/
structure LhRunSphUnpackValid (w : ℕ) (x : LhRunSphUnpackInput)
    (pEnc hp pOut : ℕ) : Prop where
  hpEnc : pEnc + x.M.encode.length < 2 ^ w
  hhpFit : hp + lhRunSphUnpackSpace x.M.F x.nV + x.rem < 2 ^ w
  hpOut : pOut + 6 < 2 ^ w
  hw3 : 3 < 2 ^ w

/-- Unpack `pEnc` (`M.encode`) into `T0, T1, T2, Lb, LabTab, IsNode` on the bump heap. -/
wram_def lhRunSphereUnpack (unpackP labTabP nodeMaskP : ℕ)
    (pEnc, F, nV, hp, pOut) {
  pT0 := hp
  pT1 := pT0 + F
  pT2 := pT1 + F
  pLb := pT2 + F
  pLabTab := pLb + F
  pIsNode := pLabTab + F
  hp1 := pIsNode + nV
  d0 := unpackP(pEnc, pT0, pT1, pT2, pLb)
  d1 := labTabP(pLb, F, pLabTab)
  d2 := nodeMaskP(pLb, F, nV, pIsNode)
  mem[pOut + 0] := pT0
  mem[pOut + 1] := pT1
  mem[pOut + 2] := pT2
  mem[pOut + 3] := pLb
  mem[pOut + 4] := pLabTab
  mem[pOut + 5] := pIsNode
  return hp1
}

/-- Specification of `lhRunSphereUnpack`. -/
def lhRunSphereUnpackSpec (w : ℕ) : Spec LhRunSphUnpackInput where
  pre := fun x args =>
    ⨆ (pEnc : ℕ) (hp : ℕ) (pOut : ℕ),
      let space := lhRunSphUnpackSpace x.M.F x.nV
      ⌜args = [pEnc, x.M.F, x.nV, hp, pOut] ∧
        LhRunSphUnpackValid w x pEnc hp pOut⌝ *
      Assn.list pEnc x.M.encode *
      Assn.free hp (space + x.rem) *
      Assn.free pOut 6
  post := fun x args ret =>
    ⨆ (pEnc : ℕ) (hp : ℕ) (pOut : ℕ),
      let F := x.M.F
      let space := lhRunSphUnpackSpace F x.nV
      ⌜args = [pEnc, F, x.nV, hp, pOut] ∧
        ret = hp + space ∧
        Assn.list hp (mapT0Table x.M.toMap) *
          Assn.list (hp + F) (mapT1Table x.M.toMap) *
          Assn.list (hp + 2 * F) (mapT2Table x.M.toMap) *
          Assn.list (hp + 3 * F) (nodeMapLabEnc x.M) *
          Assn.list (hp + 4 * F) (nodeMapLabTable x.M) *
          Assn.list (hp + 5 * F) (lcNodeMaskDet x.M x.nV) ≤ Assn.block hp (ret - hp)⌝ *
      Assn.list pEnc x.M.encode *
      Assn.list hp (mapT0Table x.M.toMap) *
      Assn.list (hp + F) (mapT1Table x.M.toMap) *
      Assn.list (hp + 2 * F) (mapT2Table x.M.toMap) *
      Assn.list (hp + 3 * F) (nodeMapLabEnc x.M) *
      Assn.list (hp + 4 * F) (nodeMapLabTable x.M) *
      Assn.list (hp + 5 * F) (lcNodeMaskDet x.M x.nV) *
      Assn.free ret x.rem *
      Assn.list pOut [hp, hp + F, hp + 2 * F, hp + 3 * F, hp + 4 * F, hp + 5 * F]

end

private lemma lhRun_nodeMaskDet_len (M : NodeMap) (n : ℕ) : (lcNodeMaskDet M n).length = n := by
  unfold lcNodeMaskDet
  suffices ∀ (xs : List ℕ) (acc : List ℕ),
      (xs.foldl (fun (a : List ℕ) z =>
        let c := M.labN z
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a) acc).length =
      acc.length by
    simpa using this (List.range M.F) (List.replicate n 0)
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons z zs ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs <;> simp

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunSphereUnpack`. -/
public theorem lhRunSphereUnpack_meets {w : ℕ} {p : Program} {fn unpackP labTabP nodeMaskP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphereUnpack unpackP labTabP nodeMaskP))
    (hUnpack : Meets w p unpackP ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F))
    (hLabTab : Meets w p labTabP ((lhRunLabEncToTabSpec w).withCost fun M _ =>
      lhRunLabEncToTabCost M.F))
    (hNodeMask : Meets w p nodeMaskP ((lcNodeMaskSpec w).withCost fun x _ =>
      lcNodeMaskCost x.1.F)) :
    Meets w p fn ((lhRunSphereUnpackSpec w).withCost fun x _ => lhRunSphUnpackCost x.M.F) := by
  sep_enter x with hVal
  rcases x with ⟨M, nV, rem⟩
  obtain ⟨hpEnc, hhpFit, hpOut, hw3⟩ := hVal
  dsimp only [lhRunSphUnpackCost, lhRunSphUnpackSpace] at *
  wr_set F := M.F
  wr_set space := 5 * F + nV
  sep_apply (show Assn.free hp (space + rem) =
      Assn.free hp F * Assn.free (hp + F) F * Assn.free (hp + 2 * F) F *
      Assn.free (hp + 3 * F) F * Assn.free (hp + 4 * F) F *
      Assn.free (hp + 5 * F) nV * Assn.free (hp + space) rem by
    have hsp : space + rem = F + (F + (F + (F + (F + (nV + rem))))) := by dsimp only [space]; wr_omega
    rw [hsp, lhRunSph_free_peel, lhRunSph_free_peel, lhRunSph_free_peel,
      lhRunSph_free_peel, lhRunSph_free_peel, lhRunSph_free_peel]
    have e1 : hp + F + F = hp + 2 * F := by wr_omega
    have e2 : hp + F + F + F = hp + 3 * F := by wr_omega
    have e3 : hp + F + F + F + F = hp + 4 * F := by wr_omega
    have e4 : hp + F + F + F + F + F = hp + 5 * F := by wr_omega
    have e5 : hp + F + F + F + F + F + nV = hp + space := by dsimp only [space]; wr_omega
    rw [e5, e4, e3, e2, e1]; ac_rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (M, F)
  sep_apply (show Assn.list (hp + 3 * F) (tab F M.labN) =
      Assn.list (hp + 3 * F) (nodeMapLabEnc M) by rfl)
  sep_step from M
  sep_apply (show Assn.list (hp + 3 * F) (nodeMapLabEnc M) =
      Assn.list (hp + 3 * F) (tab F M.labN) by rfl)
  sep_step from (M, F, nV)
  sep_apply (show Assn.list hp (tab F M.t0N) = Assn.list hp (mapT0Table M.toMap) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list (hp + F) (tab F M.t1N) = Assn.list (hp + F) (mapT1Table M.toMap) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list (hp + 2 * F) (tab F M.t2N) = Assn.list (hp + 2 * F) (mapT2Table M.toMap) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list (hp + 3 * F) (tab F M.labN) =
      Assn.list (hp + 3 * F) (nodeMapLabEnc M) by rfl)
  sep_apply (show Assn.free pOut 6 = Assn.list pOut [0, 0, 0, 0, 0, 0] by rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hp1Eq : hp1 = hp + space := by dsimp only [space]; wr_omega
  have hp1Eq' : hp1 = hp + lhRunSphUnpackSpace M.F nV := hp1Eq
  have hblk : Assn.list hp (mapT0Table M.toMap) *
      Assn.list (hp + F) (mapT1Table M.toMap) *
      Assn.list (hp + 2 * F) (mapT2Table M.toMap) *
      Assn.list (hp + 3 * F) (nodeMapLabEnc M) *
      Assn.list (hp + 4 * F) (nodeMapLabTable M) *
      Assn.list (hp + 5 * F) (lcNodeMaskDet M nV) ≤ Assn.block hp (hp1 - hp) := by
    have h1 : Assn.list hp (mapT0Table M.toMap) ≤ Assn.block hp F :=
      Assn.list_le_block (mapT0Table_length M.toMap)
    have h2 : Assn.list (hp + F) (mapT1Table M.toMap) ≤ Assn.block (hp + F) F :=
      Assn.list_le_block (mapT1Table_length M.toMap)
    have h3 : Assn.list (hp + 2 * F) (mapT2Table M.toMap) ≤ Assn.block (hp + 2 * F) F :=
      Assn.list_le_block (mapT2Table_length M.toMap)
    have h4 : Assn.list (hp + 3 * F) (nodeMapLabEnc M) ≤ Assn.block (hp + 3 * F) F :=
      Assn.list_le_block (nodeMapLabEnc_length M)
    have h5 : Assn.list (hp + 4 * F) (nodeMapLabTable M) ≤ Assn.block (hp + 4 * F) F :=
      Assn.list_le_block (nodeMapLabTable_length M)
    have h6 : Assn.list (hp + 5 * F) (lcNodeMaskDet M nV) ≤ Assn.block (hp + 5 * F) nV :=
      Assn.list_le_block (lhRun_nodeMaskDet_len M nV)
    have hall : Assn.block hp F * Assn.block (hp + F) F * Assn.block (hp + 2 * F) F *
        Assn.block (hp + 3 * F) F * Assn.block (hp + 4 * F) F * Assn.block (hp + 5 * F) nV =
        Assn.block hp (hp1 - hp) := by
      rw [lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega)]
      congr 1; dsimp only [space] at hp1Eq; wr_omega
    rw [← hall]; gcongr
  sep_apply (show Assn.free (hp + space) rem = Assn.free hp1 rem by rw [hp1Eq])
  have hOutEq : (((((([0, 0, 0, 0, 0, 0].set 0 hp).set 1 (hp + F)).set 2 (hp + 2 * F)).set 3
      (hp + 3 * F)).set 4 (hp + 4 * F)).set 5 (hp + 5 * F)) =
      [hp, hp + F, hp + 2 * F, hp + 3 * F, hp + 4 * F, hp + 5 * F] := rfl
  have hpT2Eq : pT2 = hp + 2 * F := by wr_omega
  have hpLbEq : pT2 + F = hp + 3 * F := by wr_omega
  have hpLabEq : pLabTab = hp + 4 * F := by wr_omega
  have hpNodeEq : pLabTab + F = hp + 5 * F := by wr_omega
  sep_apply (show Assn.list pOut
        (((((([0, 0, 0, 0, 0, 0].set 0 hp).set 1 (hp + F)).set 2 pT2).set 3 (pT2 + F)).set 4
          pLabTab).set 5 (pLabTab + F)) =
      Assn.list pOut [hp, hp + F, hp + 2 * F, hp + 3 * F, hp + 4 * F, hp + 5 * F] by
    rw [hpLbEq, hpNodeEq, hpT2Eq, hpLabEq, hOutEq])
  sep_step
  dsimp only [lcUnpackMapCost, lhRunLabEncToTabCost, lcNodeMaskCost, F]; wr_omega

end MinorDecomp
