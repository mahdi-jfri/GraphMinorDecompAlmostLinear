/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Parameter Block of the Level Loop (`lhRunSphPackLvlIn`)

Before the level loop, stage (d) of the handle program packs 33 words for `lhRunSphereLevels`.
They are scalars read from the descriptors of stages (a) to (d), a few table pointers, and the
pointers into the cell tables of the sphere. `lhRunSphPackLvlIn` makes no calls and runs a fixed
number of steps.

`lhRunSphPackLvlIn_meets` proves the published spec `lhRunSphPackLvlInSpec` with the cost
`lhRunSphPackLvlInCost` (`BandAlgoLetterHandleRunSphereSpecs.lean`). Three facts about the words
it reads come first: word `k + 1` of the cylinder holds its length when `k` is the number of parts
(Lemma `lhRunSphPack_cyl`), word `0` of the cut paths of family `0` is `r`, and word `0` of a map
is its number of flags.

The proof hides the large lists (the descriptors, the cylinder, the sphere) behind variables
before the first step. Otherwise each side goal of `sep_step` tries `assumption`, and comparing
facts makes Lean unfold the stage functions inside these lists. After each store, the list at
`pLvlIn` is put back in the form of a list of 33 words, for the same reason.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- In `encParts ls`, word `0` is the number `k` of parts and word `k + 1` is the length. -/
private lemma lhRunSphPack_encParts (ls : List (List ℕ)) :
    ls.length + 1 < (encParts ls).length ∧ (encParts ls).getD 0 0 = ls.length ∧
      (encParts ls).getD (ls.length + 1) 0 = (encParts ls).length := by
  have hL := encParts_length ls
  refine ⟨by wr_omega, encParts_getD_zero ls, ?_⟩
  rw [encParts_getD_start ls (le_refl ls.length), partStart_length]

/-- Word `k + 1` of the cylinder holds its length, where `k` is word `0`. -/
private lemma lhRunSphPack_cyl (idx : Lemma107Idx) :
    ∃ k, k + 1 < idx.cylEnc.length ∧ idx.cylEnc.getD 0 0 = k ∧
      idx.cylEnc.getD (k + 1) 0 = idx.cylEnc.length := by
  unfold Lemma107Idx.cylEnc encodeCylinder
  exact ⟨_, lhRunSphPack_encParts _⟩

/-- Word `0` of the cut paths of family `0` is the number `r` of paths. -/
private lemma lhRunSphPack_pcrop (idx : Lemma107Idx) :
    0 < ((letterHandleCropDet idx).P_crop 0).encode.length ∧
      ((letterHandleCropDet idx).P_crop 0).encode.getD 0 0 = idx.r := by
  refine ⟨by simp [Transaction.encode], ?_⟩
  simp only [Transaction.encode, List.getD_cons_zero]
  unfold letterHandleCropDet
  simp

/-- Word `0` of a map with labels is its number of flags. -/
private lemma lhRunSphPack_nodeMap (M : NodeMap) :
    0 < M.encode.length ∧ M.encode.getD 0 0 = M.F := by
  refine ⟨by simp [NodeMap.encode, Map.encode], ?_⟩
  simp [NodeMap.encode, Map.encode]

set_option maxHeartbeats 1000000 in
/-- Verification of `lhRunSphPackLvlIn` against its published spec and cost. -/
public theorem lhRunSphPackLvlIn_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hfn : p.procs[fn]? = some lhRunSphPackLvlIn) :
    Meets w p fn ((lhRunSphPackLvlInSpec w).withCost fun _ _ => lhRunSphPackLvlInCost) := by
  sep_enter x with hcyl hcr hrc0 hrc1 hpc hsph hsk hun hco hsb hlv hray hrail hmid hD hq hw1
  obtain ⟨k, hk, hk0, hkL⟩ := lhRunSphPack_cyl x.idx
  obtain ⟨hpc0, hpcr⟩ := lhRunSphPack_pcrop x.idx
  obtain ⟨hsp0, hspF⟩ := lhRunSphPack_nodeMap (lhSpD x.idx x.st).A_sph
  have hcrL : (x.pCr.desc x.idx).length = 52 := rfl
  have hrc0L : (x.pRc0.desc (lhRcD x.idx x.st 0)).length = 38 := rfl
  have hrc1L : (x.pRc1.desc (lhRcD x.idx x.st 1)).length = 38 := rfl
  have hq' : x.hpCells + 25 + 16 * x.capN + x.capP + x.capV + x.capE + x.capN + 1 < 2 ^ w := hq
  clear hq
  -- Hide the large terms, so that no side goal below unfolds them.
  generalize hC : x.idx.cylEnc = C at *
  generalize hP : ((letterHandleCropDet x.idx).P_crop 0).encode = P at *
  generalize hA : (lhSpD x.idx x.st).A_sph.encode = A at *
  generalize hR0 : (Transaction.mk (lhRcD x.idx x.st 0).rails_S).encode.length = R0 at *
  generalize hR1 : (Transaction.mk (lhRcD x.idx x.st 1).rails_S).encode.length = R1 at *
  generalize hDc : x.pCr.desc x.idx = Dc at *
  generalize hD0 : x.pRc0.desc (lhRcD x.idx x.st 0) = D0 at *
  generalize hD1 : x.pRc1.desc (lhRcD x.idx x.st 1) = D1 at *
  generalize hS : lhSpD x.idx x.st = S at *
  have eP : P[0] = x.idx.r := (List.getD_eq_getElem P 0 hpc0).symm.trans hpcr
  have eA : A[0] = S.A_sph.F := (List.getD_eq_getElem A 0 hsp0).symm.trans hspF
  have eC0 : C[0] = k := (List.getD_eq_getElem C 0 (by wr_omega)).symm.trans hk0
  have eCk : C[k + 1] = C.length := (List.getD_eq_getElem C 0 hk).symm.trans hkL
  have eDc : Dc[41] = x.pCr.pPcropA := by subst hDc; rfl
  have eD0 : D0[1] = R0 := by subst hD0 hR0; rfl
  have eD1 : D1[1] = R1 := by subst hD1 hR1; rfl
  sep_apply (show Assn.free pLvlIn 33 = Assn.list pLvlIn [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by rfl)
  -- The scalars of the restricted graph, and `r` from the cut paths of family `0`.
  iterate 4 sep_step
  rw [eDc]
  sep_step
  rw [eP]
  -- `N`, `M`, the sphere scalars and the number of cells.
  iterate 3 sep_step
  have e2 : pSphEnc = x.pSphEnc := hpSphEnc
  subst e2
  sep_step
  rw [eA]
  iterate 3 sep_step
  -- The lengths of the cylinder and of the paths, the buffer sizes and the four capacities.
  rw [eC0]
  sep_step
  rw [eCk] at hcylLen
  subst hcylLen
  iterate 2 sep_step
  rw [eD0, eD1]
  iterate 9 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcapN hcapP hcapV hcapE
  subst hcapN hcapP hcapV hcapE
  -- The pointers into the cell tables.
  iterate 7 sep_step
  have fFA : qFA = (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qFA := hqFA
  have fCh : qCh = (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qCh := by
    simp only [lhRunSphCellsQPtrs]; wr_omega
  have fVF : qVF = (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qVF := by
    simp only [lhRunSphCellsQPtrs]; wr_omega
  have fVO : qVO = (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qVO := by
    simp only [lhRunSphCellsQPtrs]; wr_omega
  have fEF : qEF = (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qEF := by
    simp only [lhRunSphCellsQPtrs]; wr_omega
  have fEO : qEO = (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qEO := by
    simp only [lhRunSphCellsQPtrs]; wr_omega
  have fEC : qEdgeCell =
      (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qEO + x.capN + 1 := by
    simp only [lhRunSphCellsQPtrs]; wr_omega
  clear hqFA hqCh hqVF hqVO hqEF hqEO hqEdgeCell
  subst fFA fCh fVF fVO fEF fEO fEC
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hfOpen hnCells
  subst hfOpen hnCells
  clear hpSphEnc hcyl hcr hrc0 hrc1 hpc hsph hsk hun hco hsb hray hrail hmid hD hq'
  -- The 33 stores.
  iterate 16 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  iterate 5 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  iterate 5 (sep_step; sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  iterate 7 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ht ht_1 ht_2 ht_3 ht_4
  subst ht ht_1 ht_2 ht_3 ht_4 hcapRayBuf hcapRailBuf hcapMid hcapD
  have hW : lhRunSphPackLvlInWords x =
      [x.idx.n, Dc[0], Dc[1], Dc[2], x.idx.r, Dc[4], Dc[5], S.A_sph.F, S.fOpen, S.sphCells.length,
        18 * C.length, 4 * (R0 + R1), 8 * (2 * C.length + (R0 + R1) + 1),
        12 * C.length + 4 * (R0 + R1) + 4, C.length, x.pIn.cylPtr, D0[18], D1[18], Dc[49],
        D0[19], D1[19], x.pSphT0, x.pSphT1, x.pSphT2, x.pSphLb, x.pSphIsNode,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qEO + x.capN + 1,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qVF,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qVO,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qEF,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qEO,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qFA,
        (lhRunSphCellsQPtrs x.hpCells x.capN x.capP x.capV x.capE).qCh] := by
    subst hDc hD0 hD1 hS hC hR0 hR1
    rfl
  rw [← hW]
  sep_step
  dsimp only [lhRunSphPackLvlInCost]
  wr_omega

end MinorDecomp
