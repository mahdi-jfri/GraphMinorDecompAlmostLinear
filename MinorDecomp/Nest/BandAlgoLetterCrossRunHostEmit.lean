/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueAlign
public import MinorDecomp.Nest.BandAlgoGlueHostRend
public import MinorDecomp.Nest.BandAlgoGlueMap
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Host Rendition Emitters (`lcRunHostEmitNear`, `lcRunHostEmitRend`)

Two compact, linear-time Word-RAM helpers for emitting the projective-plane host rendition:

1. `lcRunHostEmitNear` (3 calls: `lcFlagLabels`, `layerCopyOff`, `lcEmitFarCells`): computes
   `topNodes = Γ_top.map (fun z => A_sph.labN z - 1)`, copies `sphFaceAs` into scratch so
   `lcEmitFarCells` receives disjoint `pFA, pFB`, and emits `nearCells` into `pCells` while
   initializing `[cnt, pos]` at `pCur`.
2. `lcRunHostEmitRend` (1 call: `lcBuildHostRend`): reads `outerH`, `holeH`, `hMapLen`, `numRest`,
   and `cellsLen` from the peeled/pasted tables and cursor, assembles `Rendition.encode` at
   `pHostEnc`, and returns its length.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. `lcRunHostEmitNear`: Top Nodes + Near Sphere Cells -/

/-- Compute `topNodes`, copy `sphFaceAs`, and emit `nearCells` into `(pCells, pCur)`. -/
wram_def lcRunHostEmitNear (flagLabelsP copyOffP emitFarCellsP : ℕ)
    (pSphLb, pGamTop, gamLen, nSphC,
     pSphPF, pSphPO, pSphVF, pSphVO, pSphEF, pSphEO,
     pSphFA, pSideN, pOtnN, pMpN,
     pTop, pSphFB, pCur, pCells) {
  d1 := flagLabelsP(pSphLb, pGamTop, gamLen, pTop)
  d2 := copyOffP(pSphFA, 0, pSphFB, 0, nSphC)
  d3 := emitFarCellsP(nSphC, pSphPF, pSphPO, pSphVF, pSphVO, pSphEF, pSphEO,
    pSphFA, pSphFB, pSideN, pOtnN, pMpN, pCells, pCur)
  return 0
}

/-- Input of `lcRunHostEmitNear`. -/
structure LcRunHostEmitNearIn where
  A_sph : NodeMap
  Γ_top : List (Fin A_sph.F)
  sphCells : List Cell
  sphFA : List ℕ
  sideN : List ℕ
  otnN : List ℕ
  mpN : List ℕ
  capCells : ℕ

/-- Top-boundary vertex list `Γ_top.map (fun z => A_sph.labN z - 1)`. -/
def LcRunHostEmitNearIn.topNodes (x : LcRunHostEmitNearIn) : List ℕ :=
  x.Γ_top.map fun z => x.A_sph.labN z.1 - 1

/-- Emitted near cells from `sphCells`. -/
def LcRunHostEmitNearIn.emN (x : LcRunHostEmitNearIn) : List Cell :=
  lhFarCells x.sphCells x.sphFA x.sphFA x.sideN x.otnN (fun z => x.mpN.getD z 0)

/-- Linear cost of `lcRunHostEmitNear`. -/
def lcRunHostEmitNearCost (x : LcRunHostEmitNearIn) : ℕ :=
  lcFlagLabelsCost x.Γ_top.length + (45 * x.sphCells.length + 20) +
    lcEmitFarCellsCost x.sphCells + 120

/-- Specification of `lcRunHostEmitNear`. -/
def lcRunHostEmitNearSpec (w : ℕ) : Spec LcRunHostEmitNearIn where
  pre := fun x args =>
    let sps := x.sphCells.map Cell.ports
    let svs := x.sphCells.map Cell.verts
    let ses := x.sphCells.map Cell.edges
    ⨆ (pSphLb : ℕ) (pGamTop : ℕ)
      (pSphPF : ℕ) (pSphPO : ℕ) (pSphVF : ℕ) (pSphVO : ℕ) (pSphEF : ℕ) (pSphEO : ℕ)
      (pSphFA : ℕ) (pSideN : ℕ) (pOtnN : ℕ) (pMpN : ℕ)
      (pTop : ℕ) (pSphFB : ℕ) (pCur : ℕ) (pCells : ℕ),
      ⌜args = [pSphLb, pGamTop, x.Γ_top.length, x.sphCells.length,
          pSphPF, pSphPO, pSphVF, pSphVO, pSphEF, pSphEO,
          pSphFA, pSideN, pOtnN, pMpN,
          pTop, pSphFB, pCur, pCells] ∧
        x.sphFA.length = x.sphCells.length ∧
        (∀ u ∈ x.sphFA, u < x.sideN.length ∧ u < x.otnN.length) ∧
        (∀ u ∈ x.otnN, u < x.mpN.length) ∧
        (x.emN.flatMap Cell.encode).length ≤ x.capCells ∧
        x.sphCells.length < 2 ^ w ∧
        pSphLb + x.A_sph.F < 2 ^ w ∧ pGamTop + x.Γ_top.length < 2 ^ w ∧
        pSphPF + sps.flatten.length < 2 ^ w ∧ pSphPO + x.sphCells.length + 1 < 2 ^ w ∧
        pSphVF + svs.flatten.length < 2 ^ w ∧ pSphVO + x.sphCells.length + 1 < 2 ^ w ∧
        pSphEF + ses.flatten.length < 2 ^ w ∧ pSphEO + x.sphCells.length + 1 < 2 ^ w ∧
        pSphFA + x.sphCells.length < 2 ^ w ∧
        pSideN + x.sideN.length < 2 ^ w ∧ pOtnN + x.otnN.length < 2 ^ w ∧
        pMpN + x.mpN.length < 2 ^ w ∧
        pTop + x.Γ_top.length < 2 ^ w ∧ pSphFB + x.sphCells.length < 2 ^ w ∧
        pCur + 2 < 2 ^ w ∧ pCells + x.capCells < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pSphLb (tab x.A_sph.F x.A_sph.labN) *
      Assn.list pGamTop (x.Γ_top.map Fin.val) *
      Assn.list pSphPF sps.flatten * Assn.list pSphPO (csrListOffs sps) *
      Assn.list pSphVF svs.flatten * Assn.list pSphVO (csrListOffs svs) *
      Assn.list pSphEF ses.flatten * Assn.list pSphEO (csrListOffs ses) *
      Assn.list pSphFA x.sphFA * Assn.list pSideN x.sideN *
      Assn.list pOtnN x.otnN * Assn.list pMpN x.mpN *
      Assn.free pTop x.Γ_top.length * Assn.free pSphFB x.sphCells.length *
      Assn.free pCur 2 * Assn.free pCells x.capCells
  post := fun x args ret =>
    let sps := x.sphCells.map Cell.ports
    let svs := x.sphCells.map Cell.verts
    let ses := x.sphCells.map Cell.edges
    let emEnc := x.emN.flatMap Cell.encode
    ⨆ (pSphLb : ℕ) (pGamTop : ℕ)
      (pSphPF : ℕ) (pSphPO : ℕ) (pSphVF : ℕ) (pSphVO : ℕ) (pSphEF : ℕ) (pSphEO : ℕ)
      (pSphFA : ℕ) (pSideN : ℕ) (pOtnN : ℕ) (pMpN : ℕ)
      (pTop : ℕ) (pSphFB : ℕ) (pCur : ℕ) (pCells : ℕ),
      ⌜args = [pSphLb, pGamTop, x.Γ_top.length, x.sphCells.length,
          pSphPF, pSphPO, pSphVF, pSphVO, pSphEF, pSphEO,
          pSphFA, pSideN, pOtnN, pMpN,
          pTop, pSphFB, pCur, pCells] ∧ ret = 0⌝ *
      Assn.list pSphLb (tab x.A_sph.F x.A_sph.labN) *
      Assn.list pGamTop (x.Γ_top.map Fin.val) *
      Assn.list pSphPF sps.flatten * Assn.list pSphPO (csrListOffs sps) *
      Assn.list pSphVF svs.flatten * Assn.list pSphVO (csrListOffs svs) *
      Assn.list pSphEF ses.flatten * Assn.list pSphEO (csrListOffs ses) *
      Assn.list pSphFA x.sphFA * Assn.list pSideN x.sideN *
      Assn.list pOtnN x.otnN * Assn.list pMpN x.mpN *
      Assn.list pTop x.topNodes * Assn.block pSphFB x.sphCells.length *
      Assn.list pCur [x.emN.length, emEnc.length] *
      Assn.list pCells (emEnc ++ List.replicate (x.capCells - emEnc.length) 0)

/-! ## 2. `lcRunHostEmitRend`: Assemble `H.encode` from Pasted Map & Emitted Cells -/

/-- Read `outerH`, `holeH`, `hMapLen`, `numRest`, `cellsLen`, and call `lcBuildHostRend`. -/
wram_def lcRunHostEmitRend (buildHostRendP : ℕ)
    (pHMap, pMpA, pMpN, pOtnA, outerOut, bdryN, pTop, gamLen, pCells, pCur, pHostEnc) {
  oIdx := mem[pOtnA + outerOut]
  outerH := mem[pMpA + oIdx]
  holeH := mem[pMpN + bdryN]
  hMapF := mem[pHMap]
  hMapLen := 1 + 4 * hMapF
  numRest := mem[pCur + 0]
  cellsLen := mem[pCur + 1]
  hLen := buildHostRendP(pHMap, hMapLen, outerH, pTop, gamLen, holeH,
    pCells, cellsLen, numRest, pHostEnc)
  return hLen
}

/-- Input of `lcRunHostEmitRend`. -/
structure LcRunHostEmitRendIn where
  H_map : NodeMap
  mpA : List ℕ
  mpN : List ℕ
  otnA : List ℕ
  outerOut : ℕ
  bdryN : ℕ
  topNodes : List ℕ
  rest : List Cell
  capCells : ℕ
  capOut : ℕ

/-- Outer face in `H_map`. -/
def LcRunHostEmitRendIn.outerH (x : LcRunHostEmitRendIn) : ℕ :=
  x.mpA.getD (x.otnA.getD x.outerOut 0) 0

/-- Hole face in `H_map`. -/
def LcRunHostEmitRendIn.holeH (x : LcRunHostEmitRendIn) : ℕ :=
  x.mpN.getD x.bdryN 0

/-- Assembled host rendition. -/
def LcRunHostEmitRendIn.hostRend (x : LcRunHostEmitRendIn) : Rendition :=
  (lhHostRend x.H_map x.outerH ⟨x.topNodes, x.topNodes, [], x.holeH⟩ x.rest).H

/-- Linear cost of `lcRunHostEmitRend`. -/
def lcRunHostEmitRendCost (x : LcRunHostEmitRendIn) : ℕ :=
  lcBuildHostRendCost ⟨x.H_map, x.outerH, x.topNodes, x.holeH, x.rest, x.capOut⟩ + 160

/-- Specification of `lcRunHostEmitRend`. -/
def lcRunHostEmitRendSpec (w : ℕ) : Spec LcRunHostEmitRendIn where
  pre := fun x args =>
    let restEnc := x.rest.flatMap Cell.encode
    ⨆ (pHMap : ℕ) (pMpA : ℕ) (pMpN : ℕ) (pOtnA : ℕ)
      (pTop : ℕ) (pCells : ℕ) (pCur : ℕ) (pHostEnc : ℕ),
      ⌜args = [pHMap, pMpA, pMpN, pOtnA, x.outerOut, x.bdryN, pTop, x.topNodes.length,
          pCells, pCur, pHostEnc] ∧
        x.outerOut < x.otnA.length ∧
        (∀ u ∈ x.otnA, u < x.mpA.length) ∧
        x.bdryN < x.mpN.length ∧
        restEnc.length ≤ x.capCells ∧
        x.hostRend.encode.length ≤ x.capOut ∧
        x.outerH < 2 ^ w ∧ x.holeH < 2 ^ w ∧ x.rest.length + 1 < 2 ^ w ∧
        pHMap + x.H_map.encode.length < 2 ^ w ∧
        pMpA + x.mpA.length < 2 ^ w ∧ pMpN + x.mpN.length < 2 ^ w ∧
        pOtnA + x.otnA.length < 2 ^ w ∧
        pTop + x.topNodes.length < 2 ^ w ∧
        pCells + x.capCells < 2 ^ w ∧ pCur + 2 < 2 ^ w ∧
        pHostEnc + x.capOut < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pHMap x.H_map.encode *
      Assn.list pMpA x.mpA * Assn.list pMpN x.mpN * Assn.list pOtnA x.otnA *
      Assn.list pTop x.topNodes *
      Assn.list pCells (restEnc ++ List.replicate (x.capCells - restEnc.length) 0) *
      Assn.list pCur [x.rest.length, restEnc.length] *
      Assn.free pHostEnc x.capOut
  post := fun x args ret =>
    ⨆ (pHMap : ℕ) (pMpA : ℕ) (pMpN : ℕ) (pOtnA : ℕ)
      (pTop : ℕ) (pCells : ℕ) (pCur : ℕ) (pHostEnc : ℕ),
      ⌜args = [pHMap, pMpA, pMpN, pOtnA, x.outerOut, x.bdryN, pTop, x.topNodes.length,
          pCells, pCur, pHostEnc] ∧
        ret = x.hostRend.encode.length⌝ *
      Assn.list pHMap x.H_map.encode *
      Assn.list pMpA x.mpA * Assn.list pMpN x.mpN * Assn.list pOtnA x.otnA *
      Assn.block pTop x.topNodes.length *
      Assn.block pCells x.capCells *
      Assn.block pCur 2 *
      Assn.list pHostEnc x.hostRend.encode *
      Assn.block (pHostEnc + x.hostRend.encode.length) (x.capOut - x.hostRend.encode.length)

end

set_option maxHeartbeats 800000 in
/-- Correctness and linear cost of `lcRunHostEmitNear`. -/
public theorem lcRunHostEmitNear_meets {w : ℕ} {p : Program}
    {fn flagLabelsP copyOffP emitFarCellsP : ℕ}
    (hp : p.procs[fn]? = some (lcRunHostEmitNear flagLabelsP copyOffP emitFarCellsP))
    (hFL : Meets w p flagLabelsP ((lcFlagLabelsSpec w).withCost fun x _ =>
      lcFlagLabelsCost x.2.2.length))
    (hCP : Meets w p copyOffP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hEF : Meets w p emitFarCellsP ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells)) :
    Meets w p fn ((lcRunHostEmitNearSpec w).withCost fun x _ => lcRunHostEmitNearCost x) := by
  sep_enter x with hsfaL hsfaB hotnB hemC hncW hpSLb hpGT
    hpSPF hpSPO hpSVF hpSVO hpSEF hpSEO hpSFA hpSN hpON hpMN hpTop hpSFB hpCur hpCells hw2
  rcases x with ⟨A_sph, Γ_top, sphCells, sphFA, sideN, otnN, mpN, capCells⟩
  dsimp only [LcRunHostEmitNearIn.topNodes, LcRunHostEmitNearIn.emN, lcRunHostEmitNearCost] at *
  sep_apply (show Assn.free pSphFB sphCells.length =
      Assn.list pSphFB (List.replicate sphCells.length 0) from rfl)
  sep_apply (show Assn.free pCur 2 = Assn.list pCur [0, 0] by rfl)
  sep_apply (show Assn.free pCells capCells =
      Assn.list pCells ([] ++ List.replicate capCells 0) by simp [Assn.free])
  -- 1. `flagLabelsP`
  sep_step from (⟨A_sph, A_sph.F, Γ_top⟩ : Σ M : NodeMap, ℕ × List (Fin M.F))
  -- 2. `copyOffP`
  sep_step from (sphFA, 0, sphCells.length, List.replicate sphCells.length 0, 0)
  rw [show (List.replicate sphCells.length 0).take 0 ++ (sphFA.drop 0).take sphCells.length ++
      (List.replicate sphCells.length 0).drop (0 + sphCells.length) = sphFA by
    simp [hsfaL]]
  -- 3. `emitFarCellsP`
  sep_apply (show Assn.list pSphPF (sphCells.map Cell.ports).flatten =
      Assn.list pSphPF ((sphCells.map Cell.ports).flatten ++ []) by simp)
  sep_apply (show Assn.list pSphVF (sphCells.map Cell.verts).flatten =
      Assn.list pSphVF ((sphCells.map Cell.verts).flatten ++ []) by simp)
  sep_apply (show Assn.list pSphEF (sphCells.map Cell.edges).flatten =
      Assn.list pSphEF ((sphCells.map Cell.edges).flatten ++ []) by simp)
  let ef : LcEmitFarCellsInput :=
    ⟨sphCells, [], [], [], sphFA, sphFA, sideN, otnN, mpN, 0, [], capCells⟩
  have hefP : pSphPF + ((ef.cells.map Cell.ports).flatten ++ ef.padP).length < 2 ^ w := by
    simpa [ef] using hpSPF
  have hefV : pSphVF + ((ef.cells.map Cell.verts).flatten ++ ef.padV).length < 2 ^ w := by
    simpa [ef] using hpSVF
  have hefE : pSphEF + ((ef.cells.map Cell.edges).flatten ++ ef.padE).length < 2 ^ w := by
    simpa [ef] using hpSEF
  sep_step from ef
  sep_apply (show Assn.list pSphPF ((sphCells.map Cell.ports).flatten ++ []) =
      Assn.list pSphPF (sphCells.map Cell.ports).flatten by simp)
  sep_apply (show Assn.list pSphVF ((sphCells.map Cell.verts).flatten ++ []) =
      Assn.list pSphVF (sphCells.map Cell.verts).flatten by simp)
  sep_apply (show Assn.list pSphEF ((sphCells.map Cell.edges).flatten ++ []) =
      Assn.list pSphEF (sphCells.map Cell.edges).flatten by simp)
  sep_apply (Assn.list_le_block (a := pSphFB) (l := sphFA) (n := sphCells.length) hsfaL)
  dsimp only [ef, lcRunHostEmitNearSpec, LcRunHostEmitNearIn.topNodes, LcRunHostEmitNearIn.emN,
    lcRunHostEmitNearCost]
  simp only [List.length_nil, Nat.zero_add, List.nil_append]
  sep_run
  · simp [ef, hncW]

set_option maxHeartbeats 800000 in
/-- Correctness and linear cost of `lcRunHostEmitRend`. -/
public theorem lcRunHostEmitRend_meets {w : ℕ} {p : Program} {fn buildHostRendP : ℕ}
    (hp : p.procs[fn]? = some (lcRunHostEmitRend buildHostRendP))
    (hBH : Meets w p buildHostRendP ((lcBuildHostRendSpec w).withCost fun x _ =>
      lcBuildHostRendCost x)) :
    Meets w p fn ((lcRunHostEmitRendSpec w).withCost fun x _ => lcRunHostEmitRendCost x) := by
  sep_enter x with houtOutB hotnAB hbdryNB hcapC hcapO houtW hholW hnrW
    hpHM hpMA hpMN hpOA hpTop hpCells hpCur hpHE hw4
  rcases x with ⟨H_map, mpA, mpN, otnA, outerOut, bdryN, topNodes, rest, capCells, capOut⟩
  dsimp only [LcRunHostEmitRendIn.outerH, LcRunHostEmitRendIn.holeH,
    LcRunHostEmitRendIn.hostRend, lcRunHostEmitRendCost] at *
  wr_set restEnc := rest.flatMap Cell.encode
  wr_set outerH := mpA.getD (otnA.getD outerOut 0) 0
  wr_set holeH := mpN.getD bdryN 0
  have hHML : H_map.encode.length = 1 + 4 * H_map.F := glueNodeMap_encode_length H_map
  have hHM0 : H_map.encode[0]'(by rw [hHML]; wr_omega) = H_map.F := by
    have h0 := glueNodeMap_encode_getD_zero H_map
    rwa [List.getD_eq_getElem _ _ (by rw [hHML]; wr_omega)] at h0
  have hoIdx_lt : otnA[outerOut]'houtOutB < mpA.length := hotnAB _ (List.getElem_mem houtOutB)
  have houterH_eq : outerH = mpA[otnA[outerOut]'houtOutB]'hoIdx_lt := by
    simp only [outerH, List.getD_eq_getElem _ _ houtOutB, List.getD_eq_getElem _ _ hoIdx_lt]
  have hholeH_eq : holeH = mpN[bdryN]'hbdryNB := by
    simp only [holeH, List.getD_eq_getElem _ _ hbdryNB]
  -- Split `pCells` into `restEnc` and trailing zeros
  sep_apply (show
      Assn.list pCells (restEnc ++ List.replicate (capCells - restEnc.length) 0) =
      Assn.list pCells restEnc *
      Assn.list (pCells + restEnc.length) (List.replicate (capCells - restEnc.length) 0) by
    exact Assn.list_append _ _ _)
  -- Read `oIdx, outerH, holeH, hMapF, hMapLen, numRest, cellsLen`
  sep_step
  sep_step; subst outerH_1
  sep_step
  sep_step; subst hMapF
  sep_step; subst hMapLen
  sep_step; subst numRest
  sep_step; subst cellsLen
  simp only [hHM0, ← hHML, ← houterH_eq, ← hholeH_eq]
  have hrestEncW : pCells + (List.flatMap Cell.encode rest).length < 2 ^ w := by
    change pCells + restEnc.length < 2 ^ w; wr_omega
  let bh : LcBuildHostRendInput := ⟨H_map, outerH, topNodes, holeH, rest, capOut⟩
  sep_step from bh
  -- Split `pHostEnc` into `H.encode` and trailing block; fold `pTop, pCells, pCur` into blocks
  wr_set H := (lhHostRend H_map outerH ⟨topNodes, topNodes, [], holeH⟩ rest).H
  sep_apply (show Assn.list pHostEnc (H.encode ++ List.replicate (capOut - H.encode.length) 0) =
      Assn.list pHostEnc H.encode *
      Assn.list (pHostEnc + H.encode.length) (List.replicate (capOut - H.encode.length) 0) by
    exact Assn.list_append _ _ _)
  sep_apply (Assn.list_le_block (a := pHostEnc + H.encode.length)
    (l := List.replicate (capOut - H.encode.length) 0) (n := capOut - H.encode.length)
    List.length_replicate)
  sep_apply (Assn.list_le_block (a := pTop) (l := topNodes) (n := topNodes.length) rfl)
  sep_apply (Assn.list_le_block (a := pCells) (l := restEnc) (n := restEnc.length) rfl)
  sep_apply (Assn.list_le_block (a := pCells + restEnc.length)
    (l := List.replicate (capCells - restEnc.length) 0) (n := capCells - restEnc.length)
    List.length_replicate)
  sep_apply (show Assn.block pCells restEnc.length *
      Assn.block (pCells + restEnc.length) (capCells - restEnc.length) =
      Assn.block pCells capCells by
    rw [← Assn.block_add pCells restEnc.length (capCells - restEnc.length),
      show restEnc.length + (capCells - restEnc.length) = capCells by wr_omega])
  sep_apply (Assn.list_le_block (a := pCur) (l := [rest.length, restEnc.length]) (n := 2) rfl)
  dsimp only [bh, lcRunHostEmitRendSpec, LcRunHostEmitRendIn.outerH, LcRunHostEmitRendIn.holeH,
    LcRunHostEmitRendIn.hostRend, lcRunHostEmitRendCost]
  sep_run
