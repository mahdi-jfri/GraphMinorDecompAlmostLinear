/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarHostEmit
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar two-hole host (`lpPeelHost`)

Double-peels `rb.M_ref` along `Γ1Top` and `Γ2Top`, maps `Γ2Top` through `otn1`, and invokes
`lpEmitHostRend` to emit `host.encode`, `hole`, and `rev` matching `planarSpheresHostDet`
verbatim in linear time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- **`lpPeelHost`**: peels `rb.M_ref` along `Γ1Top`, maps `Γ2Top` through `otn1`,
peels along `Γ2_h1`, and emits `host.encode`, `hole`, and `rev` matching `planarSpheresHostDet`.
Returns `host.encode.length`. -/
wram_def lpPeelHost (peelCycleP mapSliceP emitHostP : ℕ)
    (pPeel1Ptrs, pPeel2Ptrs, pHostPtrs, F, g1Len, g2Len, outerRef, nc, top0Len, top1Len, pOut) {
  pT0 := mem[pPeel1Ptrs + 0]
  pT1 := mem[pPeel1Ptrs + 1]
  pT2 := mem[pPeel1Ptrs + 2]
  pLab := mem[pPeel1Ptrs + 3]
  pG1 := mem[pPeel1Ptrs + 4]
  pOnC1 := mem[pPeel1Ptrs + 5]
  pTank1 := mem[pPeel1Ptrs + 6]
  pCycA1 := mem[pPeel1Ptrs + 7]
  pKept1 := mem[pPeel1Ptrs + 8]
  pOTN1 := mem[pPeel1Ptrs + 9]
  pNT0_1 := mem[pPeel1Ptrs + 10]
  pNT1_1 := mem[pPeel1Ptrs + 11]
  pNT2_1 := mem[pPeel1Ptrs + 12]
  pNLab_1 := mem[pPeel1Ptrs + 13]
  pBdry1 := mem[pPeel1Ptrs + 14]
  pG2 := mem[pPeel1Ptrs + 15]
  pG2h1 := mem[pPeel1Ptrs + 16]
  F1 := peelCycleP(pT0, pT1, pT2, pLab, F, pG1, g1Len, outerRef,
    pOnC1, pTank1, pCycA1, pKept1, pOTN1, pNT0_1, pNT1_1, pNT2_1, pNLab_1, pBdry1)
  outer1 := mem[pOTN1 + outerRef]
  hf1 := mem[pBdry1 + 0]
  u := mapSliceP(pG2, 0, g2Len, pOTN1, pG2h1, 0)
  pOnC2 := mem[pPeel2Ptrs + 0]
  pTank2 := mem[pPeel2Ptrs + 1]
  pCycA2 := mem[pPeel2Ptrs + 2]
  pKept2 := mem[pPeel2Ptrs + 3]
  pOTN2 := mem[pPeel2Ptrs + 4]
  pNT0_2 := mem[pPeel2Ptrs + 5]
  pNT1_2 := mem[pPeel2Ptrs + 6]
  pNT2_2 := mem[pPeel2Ptrs + 7]
  pNLab_2 := mem[pPeel2Ptrs + 8]
  pBdry2 := mem[pPeel2Ptrs + 9]
  F2 := peelCycleP(pNT0_1, pNT1_1, pNT2_1, pNLab_1, F1, pG2h1, g2Len, outer1,
    pOnC2, pTank2, pCycA2, pKept2, pOTN2, pNT0_2, pNT1_2, pNT2_2, pNLab_2, pBdry2)
  outer2 := mem[pOTN2 + outer1]
  hf1' := mem[pOTN2 + hf1]
  hf2 := mem[pBdry2 + 0]
  outLen := emitHostP(pHostPtrs, pNT0_2, pNT1_2, pNT2_2, pNLab_2, pTank1, pOTN1, pTank2, pOTN2,
    F2, outer2, nc, hf1', hf2, top0Len, top1Len, pOut)
  return outLen
}

set_option genInjectivity false in
/-- Input of `lpPeelHost`, together with the 39 table pointers stored in `pPeel1Ptrs`,
`pPeel2Ptrs`, and `pHostPtrs`, so that `post` speaks of the same tables as `pre`. -/
structure PeelHostInput where
  I : Lemma107PlanarInput
  rc2 : PlanarRectDet
  rb : PlanarRefBandDet
  cyc : PlanarCyclesDet
  hout : rb.outer_ref < rb.M_ref.F
  padP : List ℕ
  padV : List ℕ
  padE : List ℕ
  rTank1 : ℕ
  rTank2 : ℕ
  mCellsOut : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLab : ℕ
  pG1 : ℕ
  pOnC1 : ℕ
  pTank1 : ℕ
  pCycA1 : ℕ
  pKept1 : ℕ
  pOTN1 : ℕ
  pNT0_1 : ℕ
  pNT1_1 : ℕ
  pNT2_1 : ℕ
  pNLab_1 : ℕ
  pBdry1 : ℕ
  pG2 : ℕ
  pG2h1 : ℕ
  pOnC2 : ℕ
  pTank2 : ℕ
  pCycA2 : ℕ
  pKept2 : ℕ
  pOTN2 : ℕ
  pNT0_2 : ℕ
  pNT1_2 : ℕ
  pNT2_2 : ℕ
  pNLab_2 : ℕ
  pBdry2 : ℕ
  pFA : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pTop0 : ℕ
  pTop1 : ℕ
  pCount : ℕ
  pHole : ℕ
  pRev : ℕ

/-- Specification of `lpPeelHost`: writes `sh.host.encode`, `[sh.hole0, sh.hole1]`, and
`[0, 0]` (`sh.rev0 = false`, `sh.rev1 = false`), where `sh = planarSpheresHostDet …`. All 39 table
pointers stay fixed via `x`. -/
def lpPeelHostSpec (w : ℕ) : Spec PeelHostInput where
  pre := fun x args =>
    let M := x.rb.M_ref
    let F := M.F
    let nc := x.rb.surfCells.length
    let topIdx := 3 * x.I.n + 1
    let Γ1Top := x.cyc.Γ1.getD topIdx []
    let Γ2Top := x.cyc.Γ2.getD topIdx []
    let pl1 := lcPeelDet M (lcFlagsFin M Γ1Top) ⟨x.rb.outer_ref, x.hout⟩
    let F1 := pl1.1.F
    let Γ2_h1 := Γ2Top.map fun z => pl1.2.2.1.getD z 0
    let sh := planarSpheresHostDet x.I x.rc2 x.rb x.cyc
    let ps := x.rb.surfCells.map Cell.ports
    let vs := x.rb.surfCells.map Cell.verts
    let es := x.rb.surfCells.map Cell.edges
    let totalCap := 1 + 4 * sh.host.map.F + 2 + x.mCellsOut + 1
    let pT0 := x.pT0; let pT1 := x.pT1; let pT2 := x.pT2; let pLab := x.pLab
    let pG1 := x.pG1; let pOnC1 := x.pOnC1; let pTank1 := x.pTank1; let pCycA1 := x.pCycA1
    let pKept1 := x.pKept1; let pOTN1 := x.pOTN1
    let pNT0_1 := x.pNT0_1; let pNT1_1 := x.pNT1_1; let pNT2_1 := x.pNT2_1; let pNLab_1 := x.pNLab_1
    let pBdry1 := x.pBdry1; let pG2 := x.pG2; let pG2h1 := x.pG2h1
    let pOnC2 := x.pOnC2; let pTank2 := x.pTank2; let pCycA2 := x.pCycA2
    let pKept2 := x.pKept2; let pOTN2 := x.pOTN2
    let pNT0_2 := x.pNT0_2; let pNT1_2 := x.pNT1_2; let pNT2_2 := x.pNT2_2; let pNLab_2 := x.pNLab_2
    let pBdry2 := x.pBdry2
    let pFA := x.pFA; let pPF := x.pPF; let pPO := x.pPO
    let pVF := x.pVF; let pVO := x.pVO; let pEF := x.pEF; let pEO := x.pEO
    let pTop0 := x.pTop0; let pTop1 := x.pTop1
    let pCount := x.pCount; let pHole := x.pHole; let pRev := x.pRev
    ⨆ (pPeel1Ptrs : ℕ) (pPeel2Ptrs : ℕ) (pHostPtrs : ℕ) (pOut : ℕ),
      ⌜args = [pPeel1Ptrs, pPeel2Ptrs, pHostPtrs, F, Γ1Top.length, Γ2Top.length,
          x.rb.outer_ref, nc, sh.sph0.topList.length, sh.sph1.topList.length, pOut] ∧
        M.IsValid ∧ M.eulerChar = 2 ∧ M.toMap.IsCycle (lcFlagsFin M Γ1Top) ∧
        pl1.1.IsValid ∧ pl1.1.eulerChar = 2 ∧ pl1.1.toMap.IsCycle (lcFlagsFin pl1.1 Γ2_h1) ∧
        (∀ z ∈ Γ1Top, z < F) ∧ (∀ z ∈ Γ2Top, z < F) ∧
        x.rb.surfFaceAs.length = nc ∧
        (∀ f ∈ x.rb.surfFaceAs, f < F) ∧
        (x.rb.surfCells.flatMap Cell.encode).length + (2 * sh.sph0.topList.length + 4) +
          (2 * sh.sph1.topList.length + 4) ≤ x.mCellsOut ∧
        F + 4 < 2 ^ w ∧ nc + 2 < 2 ^ w ∧
        pPeel1Ptrs + 17 < 2 ^ w ∧ pPeel2Ptrs + 10 < 2 ^ w ∧ pHostPtrs + 12 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pG1 + Γ1Top.length < 2 ^ w ∧ pOnC1 + F < 2 ^ w ∧ pTank1 + F + F < 2 ^ w ∧
        pCycA1 + Γ1Top.length < 2 ^ w ∧ pKept1 + F < 2 ^ w ∧ pOTN1 + F < 2 ^ w ∧
        pNT0_1 + F < 2 ^ w ∧ pNT1_1 + F < 2 ^ w ∧ pNT2_1 + F < 2 ^ w ∧ pNLab_1 + F < 2 ^ w ∧
        pBdry1 + 1 < 2 ^ w ∧ pG2 + Γ2Top.length < 2 ^ w ∧ pG2h1 + Γ2Top.length < 2 ^ w ∧
        pOnC2 + F1 < 2 ^ w ∧ pTank2 + F1 + F1 < 2 ^ w ∧
        pCycA2 + Γ2Top.length < 2 ^ w ∧ pKept2 + F1 < 2 ^ w ∧ pOTN2 + F1 < 2 ^ w ∧
        pNT0_2 + F1 < 2 ^ w ∧ pNT1_2 + F1 < 2 ^ w ∧ pNT2_2 + F1 < 2 ^ w ∧ pNLab_2 + F1 < 2 ^ w ∧
        pBdry2 + 1 < 2 ^ w ∧
        pFA + nc < 2 ^ w ∧
        pPF + (ps.flatten ++ x.padP).length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pVF + (vs.flatten ++ x.padV).length < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧
        pEF + (es.flatten ++ x.padE).length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pTop0 + sh.sph0.topList.length < 2 ^ w ∧ pTop1 + sh.sph1.topList.length < 2 ^ w ∧
        pCount + 1 < 2 ^ w ∧ pHole + 2 < 2 ^ w ∧ pRev + 2 < 2 ^ w ∧
        pOut + totalCap < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pPeel1Ptrs [pT0, pT1, pT2, pLab, pG1, pOnC1, pTank1, pCycA1, pKept1, pOTN1,
        pNT0_1, pNT1_1, pNT2_1, pNLab_1, pBdry1, pG2, pG2h1] *
      Assn.list pPeel2Ptrs [pOnC2, pTank2, pCycA2, pKept2, pOTN2,
        pNT0_2, pNT1_2, pNT2_2, pNLab_2, pBdry2] *
      Assn.list pHostPtrs [pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev] *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
      Assn.list pG1 Γ1Top * Assn.list pG2 Γ2Top *
      Assn.free pOnC1 F * Assn.tank pTank1 (F + F + x.rTank1) *
      Assn.free pCycA1 Γ1Top.length * Assn.free pKept1 F * Assn.free pOTN1 F *
      Assn.free pNT0_1 F * Assn.free pNT1_1 F * Assn.free pNT2_1 F * Assn.free pNLab_1 F *
      Assn.free pBdry1 1 * Assn.free pG2h1 Γ2Top.length *
      Assn.free pOnC2 F1 * Assn.tank pTank2 (F1 + F1 + x.rTank2) *
      Assn.free pCycA2 Γ2Top.length * Assn.free pKept2 F1 * Assn.free pOTN2 F1 *
      Assn.free pNT0_2 F1 * Assn.free pNT1_2 F1 * Assn.free pNT2_2 F1 * Assn.free pNLab_2 F1 *
      Assn.free pBdry2 1 *
      Assn.list pFA x.rb.surfFaceAs *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pTop0 sh.sph0.topList * Assn.list pTop1 sh.sph1.topList *
      Assn.free pCount 1 * Assn.free pHole 2 * Assn.free pRev 2 *
      Assn.free pOut totalCap
  post := fun x args ret =>
    let M := x.rb.M_ref
    let F := M.F
    let nc := x.rb.surfCells.length
    let topIdx := 3 * x.I.n + 1
    let Γ1Top := x.cyc.Γ1.getD topIdx []
    let Γ2Top := x.cyc.Γ2.getD topIdx []
    let sh := planarSpheresHostDet x.I x.rc2 x.rb x.cyc
    let ps := x.rb.surfCells.map Cell.ports
    let vs := x.rb.surfCells.map Cell.verts
    let es := x.rb.surfCells.map Cell.edges
    let totalCap := 1 + 4 * sh.host.map.F + 2 + x.mCellsOut + 1
    let pT0 := x.pT0; let pT1 := x.pT1; let pT2 := x.pT2; let pLab := x.pLab
    let pG1 := x.pG1; let pOnC1 := x.pOnC1; let pTank1 := x.pTank1; let pCycA1 := x.pCycA1
    let pKept1 := x.pKept1; let pOTN1 := x.pOTN1
    let pNT0_1 := x.pNT0_1; let pNT1_1 := x.pNT1_1; let pNT2_1 := x.pNT2_1; let pNLab_1 := x.pNLab_1
    let pBdry1 := x.pBdry1; let pG2 := x.pG2; let pG2h1 := x.pG2h1
    let pOnC2 := x.pOnC2; let pTank2 := x.pTank2; let pCycA2 := x.pCycA2
    let pKept2 := x.pKept2; let pOTN2 := x.pOTN2
    let pNT0_2 := x.pNT0_2; let pNT1_2 := x.pNT1_2; let pNT2_2 := x.pNT2_2; let pNLab_2 := x.pNLab_2
    let pBdry2 := x.pBdry2
    let pFA := x.pFA; let pPF := x.pPF; let pPO := x.pPO
    let pVF := x.pVF; let pVO := x.pVO; let pEF := x.pEF; let pEO := x.pEO
    let pTop0 := x.pTop0; let pTop1 := x.pTop1
    let pCount := x.pCount; let pHole := x.pHole; let pRev := x.pRev
    ⨆ (pPeel1Ptrs : ℕ) (pPeel2Ptrs : ℕ) (pHostPtrs : ℕ) (pOut : ℕ),
      ⌜args = [pPeel1Ptrs, pPeel2Ptrs, pHostPtrs, F, Γ1Top.length, Γ2Top.length,
          x.rb.outer_ref, nc, sh.sph0.topList.length, sh.sph1.topList.length, pOut] ∧
        ret = sh.host.encode.length ∧
        sh.rev0 = false ∧ sh.rev1 = false⌝ *
      Assn.list pPeel1Ptrs [pT0, pT1, pT2, pLab, pG1, pOnC1, pTank1, pCycA1, pKept1, pOTN1,
        pNT0_1, pNT1_1, pNT2_1, pNLab_1, pBdry1, pG2, pG2h1] *
      Assn.list pPeel2Ptrs [pOnC2, pTank2, pCycA2, pKept2, pOTN2,
        pNT0_2, pNT1_2, pNT2_2, pNLab_2, pBdry2] *
      Assn.list pHostPtrs [pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev] *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M) *
      Assn.list pG1 Γ1Top * Assn.list pG2 Γ2Top *
      Assn.list pFA x.rb.surfFaceAs *
      Assn.list pPF (ps.flatten ++ x.padP) * Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ x.padV) * Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ x.padE) * Assn.list pEO (csrListOffs es) *
      Assn.list pTop0 sh.sph0.topList * Assn.list pTop1 sh.sph1.topList *
      Assn.list pHole [sh.hole0, sh.hole1] *
      Assn.list pRev [0, 0] *
      Assn.list pOut (sh.host.encode ++ List.replicate (totalCap - sh.host.encode.length) 0)

/-- Cost of `lpPeelHost`: linear in `M_ref.F`, trace lengths, cell sizes, and vortex lists. -/
noncomputable def lpPeelHostCost (x : PeelHostInput) : ℕ :=
  let F := x.rb.M_ref.F
  let topIdx := 3 * x.I.n + 1
  let Γ1Top := x.cyc.Γ1.getD topIdx []
  let Γ2Top := x.cyc.Γ2.getD topIdx []
  let sh := planarSpheresHostDet x.I x.rc2 x.rb x.cyc
  lcPeelCycleCost F Γ1Top.length + lcPeelCycleCost F Γ2Top.length +
    50 * Γ2Top.length + 140 * F + 280 * x.rb.surfCells.length +
    60 * (x.rb.surfCells.flatMap Cell.encode).length +
    120 * (sh.sph0.topList.length + sh.sph1.topList.length) + 1100

end

private lemma peelMapSideCost_mono_F {F1 F2 len : ℕ} (h : F1 ≤ F2) :
    peelMapSideCost F1 len ≤ peelMapSideCost F2 len := by
  unfold peelMapSideCost peelMapScanCost peelMapBuildCost
    markCycleFlagsCost alignCycleBySideCost rewirePeelT1Cost
    traceSideScanCost collectKeptFlagsCost copyPeeledTablesCost
  wr_omega

private lemma lcPeelDet_bdry_lt {M : NodeMap} {C : List (Fin M.F)} {f_side : Fin M.F}
    (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.toMap.IsCycle C) :
    (lcPeelDet M C f_side).2.2.2 < (lcPeelDet M C f_side).1.F := by
  have hsideL : (lcSideMaskDet M.toMap C f_side).length = M.F := by simp [lcSideMaskDet]
  have hpe := lcPeelDet_eq_of_scan hM hχ hC f_side hsideL
    (fun z => by
      rw [List.getD_eq_getElem _ _ (by rw [hsideL]; exact z.2)]
      simp only [lcSideMaskDet, List.getElem_ofFn, Fin.eta]
      split_ifs with h <;> simp [h])
    (fun z hz => by
      rw [List.getD_eq_getElem _ _ (by rw [hsideL]; exact hz)]
      simp only [lcSideMaskDet, List.getElem_ofFn]
      split_ifs <;> simp)
  rw [← hpe.2.2.2.2]
  exact lcPeelDet_otn_getD_lt hM hχ hC _

set_option maxHeartbeats 2000000 in
/-- **`lpPeelHost`** meets `lpPeelHostSpec` in linear time `lpPeelHostCost`. -/
public theorem lpPeelHost_meets {w : ℕ} {p : Program}
    {fn peelCycleP mapSliceP emitHostP : ℕ}
    (hp : p.procs[fn]? = some (lpPeelHost peelCycleP mapSliceP emitHostP))
    (hpeel : Meets w p peelCycleP ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length))
    (hmap : Meets w p mapSliceP ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20))
    (hemit : Meets w p emitHostP ((lpEmitHostRendSpec w).withCost fun x _ =>
      lpEmitHostRendCost x)) :
    Meets w p fn ((lpPeelHostSpec w).withCost fun x _ => lpPeelHostCost x) := by
  sep_enter x with hM hχ hC1 hM1 hχ1 hC2 hG1F hG2F hfaL hfaF hmC hFw hncW
    hpP1 hpP2 hpHP hp0 hp1 hp2 hpL hpG1 hpOn1 hpTk1 hpCA1 hpKp1 hpOT1
    hpN01 hpN11 hpN21 hpNL1 hpBd1 hpG2 hpG2h
    hpOn2 hpTk2 hpCA2 hpKp2 hpOT2 hpN02 hpN12 hpN22 hpNL2 hpBd2
    hpFA hpPF hpPO hpVF hpVO hpEF hpEO hpT0 hpT1 hpCnt hpHl hpRv hpOut hw
  rcases x with ⟨I, rc2, rb, cyc, hout, padP, padV, padE, rTank1, rTank2, mCellsOut,
    pT0, pT1, pT2, pLab, pG1, pOnC1, pTank1, pCycA1, pKept1, pOTN1,
    pNT0_1, pNT1_1, pNT2_1, pNLab_1, pBdry1, pG2, pG2h1,
    pOnC2, pTank2, pCycA2, pKept2, pOTN2, pNT0_2, pNT1_2, pNT2_2, pNLab_2, pBdry2,
    pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev⟩
  dsimp only [lpPeelHostCost] at *
  wr_set M := rb.M_ref with hMdef
  wr_set F := M.F with hFdef
  wr_set nc := rb.surfCells.length with hnc
  wr_set topIdx := 3 * I.n + 1 with htopIdx
  wr_set Γ1Top := cyc.Γ1.getD topIdx [] with hG1def
  wr_set Γ2Top := cyc.Γ2.getD topIdx [] with hG2def
  wr_set C1 := lcFlagsFin M Γ1Top with hC1def
  have hC1val : C1.map Fin.val = Γ1Top := glue_lcFlagsFin_map_val M Γ1Top hG1F
  have hC1len : C1.length = Γ1Top.length := glue_lcFlagsFin_length M Γ1Top hG1F
  wr_set pl1 := lcPeelDet M C1 ⟨rb.outer_ref, hout⟩ with hpl1
  have hotn1L : (lcPeelDet M C1 ⟨rb.outer_ref, hout⟩).2.2.1.length = M.F :=
    oldToNewPrefix_length M.toMap _ M.F
  have hotn1L_pl : pl1.2.2.1.length = F := hotn1L
  have hside1L : (lcPeelDet M C1 ⟨rb.outer_ref, hout⟩).2.1.length = M.F := by
    simp [lcPeelDet, lcSideMaskDet]
  have hside1L_pl : pl1.2.1.length = F := hside1L
  have hotn1Lt : ∀ z, pl1.2.2.1.getD z 0 < pl1.1.F := lcPeelDet_otn_getD_lt hM hχ hC1
  have hF1le : pl1.1.F ≤ F := by
    show (keptFlagsBySide M.toMap _).length ≤ M.F
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hout1 : pl1.2.2.1.getD rb.outer_ref 0 < pl1.1.F := hotn1Lt rb.outer_ref
  have hhf1Lt : pl1.2.2.2 < pl1.1.F := lcPeelDet_bdry_lt hM hχ hC1
  wr_set Γ2_h1 := Γ2Top.map fun z => pl1.2.2.1.getD z 0 with hG2h1def
  have hG2h1F : ∀ z ∈ Γ2_h1, z < pl1.1.F := by
    intro z hz; rcases List.mem_map.mp hz with ⟨w0, _, rfl⟩; exact hotn1Lt w0
  wr_set C2 := lcFlagsFin pl1.1 Γ2_h1 with hC2def
  have hC2val : C2.map Fin.val = Γ2_h1 := glue_lcFlagsFin_map_val pl1.1 Γ2_h1 hG2h1F
  have hC2len : C2.length = Γ2Top.length := by
    rw [glue_lcFlagsFin_length pl1.1 Γ2_h1 hG2h1F]; simp [Γ2_h1]
  wr_set pl2 := lcPeelDet pl1.1 C2 ⟨pl1.2.2.1.getD rb.outer_ref 0, hout1⟩ with hpl2
  have hotn2L : (lcPeelDet pl1.1 C2 ⟨pl1.2.2.1.getD rb.outer_ref 0, hout1⟩).2.2.1.length =
      pl1.1.F := oldToNewPrefix_length pl1.1.toMap _ pl1.1.F
  have hotn2L_pl : pl2.2.2.1.length = pl1.1.F := hotn2L
  have hside2L : (lcPeelDet pl1.1 C2 ⟨pl1.2.2.1.getD rb.outer_ref 0, hout1⟩).2.1.length =
      pl1.1.F := by simp [lcPeelDet, lcSideMaskDet]
  have hside2L_pl : pl2.2.1.length = pl1.1.F := hside2L
  have hotn2Lt : ∀ z, pl2.2.2.1.getD z 0 < pl2.1.F := lcPeelDet_otn_getD_lt hM1 hχ1 hC2
  have hF2le : pl2.1.F ≤ pl1.1.F := by
    show (keptFlagsBySide pl1.1.toMap _).length ≤ pl1.1.F
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hshF := lpPeelHostDet_fields I rc2 rb cyc hout hout1
  rcases hshF with ⟨hshHost, hshH0, hshH1, hshR0, hshR1⟩
  have hshMap : (planarSpheresHostDet I rc2 rb cyc).host.map = pl2.1 := by rw [hshHost]
  have hhf2Lt : pl2.2.2.2 < pl2.1.F := lcPeelDet_bdry_lt hM1 hχ1 hC2
  -- Abstract postcondition `Q` into 1-node `Q'`.
  refine se_abstract_post fun Q' hQ => ?_
  -- Phase 1: Hide 42 atoms after `pPeel1Ptrs` in 1-node `R1` for the 17 loads (2 atoms total!).
  refine se_hide_mask [true] fun R1 hR1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hR1 ⊢
  sep_step; subst pT0_1; sep_step; subst pT1_1; sep_step; subst pT2_1; sep_step; subst pLab_1
  sep_step; subst pG1_1; sep_step; subst pOnC1_1; sep_step; subst pTank1_1; sep_step; subst pCycA1_1
  sep_step; subst pKept1_1; sep_step; subst pOTN1_1; sep_step; subst pNT0_1_1; sep_step; subst pNT1_1_1
  sep_step; subst pNT2_1_1; sep_step; subst pNLab_1_1; sep_step; subst pBdry1_1
  sep_step; subst pG2_1; sep_step; subst pG2h1_1
  -- Phase 2: Unpack `R1`, hide all 26 atoms not used by Calls 1 & 2 (`pPeel1Ptrs`, `pPeel2Ptrs`,
  -- `pHostPtrs`, 10 Peel-2, 13 Host) in 1-node `R2` (18 atoms total instead of 43!).
  refine se_unpack_idx 1 rfl hR1 ?_; clear hR1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_hide_mask [false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true] fun R2 hR2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hR2 ⊢
  sep_apply (show Assn.list pG1 Γ1Top = Assn.list pG1 (C1.map Fin.val) by rw [hC1val])
  sep_apply (show Assn.free pCycA1 Γ1Top.length = Assn.free pCycA1 C1.length by rw [hC1len])
  sep_step from (⟨M, C1, ⟨rb.outer_ref, hout⟩, rTank1⟩ : PeelMapInput)
  sep_apply (show Assn.list pG1 (C1.map Fin.val) = Assn.list pG1 Γ1Top by rw [hC1val])
  have hF1eq : F1 = pl1.1.F := by assumption
  subst hF1eq
  sep_step
  have hout1' : outer1 = pl1.2.2.1.getD rb.outer_ref 0 := by
    rw [houter1, List.getD_eq_getElem _ _ (by wr_omega)]
  subst hout1'
  sep_step
  have hhf1' : hf1 = pl1.2.2.2 := by assumption
  subst hhf1'
  sep_apply (show Assn.free pG2h1 Γ2Top.length =
    Assn.list pG2h1 (List.replicate Γ2Top.length 0) from rfl)
  have hG2F' : ∀ v ∈ (Γ2Top.drop 0).take Γ2Top.length, v < pl1.2.2.1.length := by
    rw [List.drop_zero, List.take_length, hotn1L_pl]; exact hG2F
  sep_step from (⟨Γ2Top, 0, Γ2Top.length, pl1.2.2.1,
    List.replicate Γ2Top.length 0, 0⟩ : MapSliceOffInput)
  have hG2m : (List.replicate Γ2Top.length 0).take 0 ++
      ((Γ2Top.drop 0).take Γ2Top.length).map (pl1.2.2.1.getD · 0) ++
      (List.replicate Γ2Top.length 0).drop (0 + Γ2Top.length) = C2.map Fin.val := by
    rw [List.take_zero, List.drop_zero, List.take_length, Nat.zero_add,
      List.drop_of_length_le (by simp), List.nil_append, List.append_nil, hC2val]
  rw [hG2m]
  -- Phase 3: Hide the 19 Peel-1 post atoms not needed by Call 3 into 1-node `P1Rest`, unpack `R2`
  -- (at index 0), load `pPeel2Ptrs` over 2 atoms, then hide non-Call-3 atoms into 1-node `R3`!
  -- Atoms now: [0:R2, 1..5:pT0..pG1, 6:pOnC1, 7:pTank1, 8:pTank1_b, 9:pTank1_t, 10:pCycA1,
  --   11:pKept1, 12:pKept1_f, 13:pNT0_1, 14:pNT0_1_f, 15:pNT1_1, 16:pNT1_1_f, 17:pNT2_1,
  --   18:pNT2_1_f, 19:pNLab_1, 20:pNLab_1_f, 21:pBdry1, 22:pG2, 23:pOTN1, 24:pG2h1]
  refine se_hide_mask [true,
    false, false, false, false, false, false, false, false, false, false, false, false,
    true, false, true, false, true, false, true, false, false, false, false, true]
    fun P1Rest hP1Rest => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hP1Rest ⊢
  -- Now Hs = [0:R2, 1:pNT0_1, 2:pNT1_1, 3:pNT2_1, 4:pNLab_1, 5:pG2h1, 6:P1Rest]
  refine se_unpack_idx 0 rfl hR2 ?_; clear hR2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:pPeel1Ptrs, 1:pPeel2Ptrs, 2:pHostPtrs, 3..12:10 Peel2, 13..25:13 Host,
  --   26..30:5 Peel1 inputs, 31:P1Rest]
  refine se_hide_mask [false, true] fun Ra hRa => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hRa ⊢
  sep_step; subst pOnC2_1; sep_step; subst pTank2_1; sep_step; subst pCycA2_1
  sep_step; subst pKept2_1; sep_step; subst pOTN2_1; sep_step; subst pNT0_2_1
  sep_step; subst pNT1_2_1; sep_step; subst pNT2_2_1; sep_step; subst pNLab_2_1
  sep_step; subst pBdry2_1
  refine se_unpack_idx 1 rfl hRa ?_; clear hRa
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:pPeel2Ptrs, 1:pPeel1Ptrs, 2:pHostPtrs, 3..12:10 Peel2, 13..25:13 Host,
  --   26..30:5 Peel1 inputs, 31:P1Rest]
  -- Phase 4: Keep ONLY the 15 atoms for Call 3 (indices 3..12 and 26..30) + 1-node `R3`!
  -- Call 3 runs over JUST 16 atoms instead of 38!
  refine se_hide_mask [false, false, false,
    true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, false] fun R3 hR3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hR3 ⊢
  sep_apply (show Assn.free pCycA2 Γ2Top.length = Assn.free pCycA2 C2.length by rw [hC2len])
  sep_step from (⟨pl1.1, C2, ⟨pl1.2.2.1.getD rb.outer_ref 0, hout1⟩, rTank2⟩ : PeelMapInput)
  have hF2eq : F2 = pl2.1.F := by assumption
  subst hF2eq
  sep_step
  have hout2' : outer2 = pl2.2.2.1.getD (pl1.2.2.1.getD rb.outer_ref 0) 0 := by
    rw [houter2]
    exact (List.getD_eq_getElem pl2.2.2.1 0 (by wr_omega)).symm
  subst hout2'
  sep_step
  have hhf1'' : hf1' = pl2.2.2.1.getD pl1.2.2.2 0 := by
    rw [hhf1']
    exact (List.getD_eq_getElem pl2.2.2.1 0 (by wr_omega)).symm
  subst hhf1''
  sep_step
  have hhf2' : hf2 = pl2.2.2.2 := by assumption
  subst hhf2'
  -- Phase 5: Hide all 14 dead Peel-2 post atoms into 1-node `D2` (keeping `R3`, `pTank2`, `pOTN2`,
  -- `pNT0_2`, `pNT1_2`, `pNT2_2`, `pNLab_2`), unpack `R3` and `P1Rest`, hide dead Peel-1 atoms +
  -- kept-for-post atoms into `D1` and `Keep`, so Call 4 runs over ONLY 24 atoms instead of 52!
  -- After Call 3, Hs = [0:R3, 1..5:pNT0_1..pG2h1(dead), 6:pOnC2(dead), 7:pTank2, 8:pTank2_b,
  --   9:pTank2_t, 10:pCycA2, 11:pKept2, 12:pKept2_f, 13:pOTN2, 14:pNT0_2, 15:pNT0_2_f,
  --   16:pNT1_2, 17:pNT1_2_f, 18:pNT2_2, 19:pNT2_2_f, 20:pNLab_2, 21:pNLab_2_f, 22:pBdry2]
  refine se_hide_mask [true,
    false, false, false, false, false, false,
    true, false, false, false, false, false,
    true, true, false, true, false, true, false, true, false, false] fun D2 hD2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hD2 ⊢
  -- Now Hs = [0:R3, 1:pTank2, 2:pOTN2, 3:pNT0_2, 4:pNT1_2, 5:pNT2_2, 6:pNLab_2, 7:D2]
  refine se_unpack_idx 0 rfl hR3 ?_; clear hR3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:pPeel2Ptrs, 1:pPeel1Ptrs, 2:pHostPtrs, 3..15:13 Host, 16:P1Rest,
  --   17..22:6 Peel2 outputs, 23:D2]
  refine se_unpack_idx 16 rfl hP1Rest ?_; clear hP1Rest
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Inside P1Rest (indices 16..34):
  --   16..20: pT0..pG1 (KEEP for post), 21:pOnC1(dead), 22:pTank1(CALL 4!), 23..27:dead,
  --   28..32:pNT0_1_f..pBdry1(dead), 33:pG2(KEEP for post), 34:pOTN1(CALL 4!)
  --   35..40: 6 Peel2 outputs (CALL 4!), 41:D2 (dead)
  -- First hide all 12 dead atoms (indices 21, 23..32, 41) into 1-node `DeadAll`!
  refine se_hide_mask [true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, true, false, false, false, false, false,
    false, false, false, false, false, true, true,
    true, true, true, true, true, true, false] fun DeadAll hDeadAll => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hDeadAll ⊢
  -- Next hide the 8 post-only atoms (`pPeel2Ptrs`, `pPeel1Ptrs`, `pT0..pG1`, `pG2`) + `DeadAll`
  -- into 1-node `PostKeep`, leaving ONLY the 22 Call-4 atoms + `PostKeep` = 23 atoms total!
  -- Indices now: 0:pPeel2Ptrs, 1:pPeel1Ptrs, 2:pHostPtrs, 3..15:13 Host, 16..20:pT0..pG1,
  --   21:pTank1, 22:pG2, 23:pOTN1, 24..29:6 Peel2 outputs, 30:DeadAll
  refine se_hide_mask [false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, true, false, true,
    true, true, true, true, true, true, false] fun PostKeep hPostKeep => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hPostKeep ⊢
  have hfaF_pl : ∀ f ∈ rb.surfFaceAs, f < pl1.2.2.1.length := by simpa [hotn1L_pl] using hfaF
  have hot1_lt2 : ∀ f ∈ pl1.2.2.1, f < pl2.2.2.1.length := by
    intro f hf
    rw [hotn2L_pl]
    rcases List.mem_iff_getElem.mp hf with ⟨idx, hidx, rfl⟩
    rw [← List.getD_eq_getElem _ _ hidx]
    exact hotn1Lt idx
  have houter2W : pl2.2.2.1.getD (pl1.2.2.1.getD rb.outer_ref 0) 0 < 2 ^ w := by
    have := hotn2Lt (pl1.2.2.1.getD rb.outer_ref 0); wr_omega
  have hhf1'W : pl2.2.2.1.getD pl1.2.2.2 0 < 2 ^ w := by
    have := hotn2Lt pl1.2.2.2; wr_omega
  have hhf2W : pl2.2.2.2 < 2 ^ w := by wr_omega
  have hpOut' : pOut + (1 + 4 * pl2.1.F + 2 + mCellsOut + 1) < 2 ^ w := by
    rw [← hshMap]; exact hpOut
  sep_apply (show Assn.free pOut (1 + 4 * (planarSpheresHostDet I rc2 rb cyc).host.map.F + 2 +
      mCellsOut + 1) = Assn.free pOut (1 + 4 * pl2.1.F + 2 + mCellsOut + 1) by rw [hshMap])
  sep_step from (⟨pl2.1, pl2.2.2.1.getD (pl1.2.2.1.getD rb.outer_ref 0) 0,
    rb.surfCells, padP, padV, padE, rb.surfFaceAs, pl1.2.1, pl1.2.2.1, pl2.2.1, pl2.2.2.1,
    pl2.2.2.1.getD pl1.2.2.2 0, pl2.2.2.2,
    (planarSpheresHostDet I rc2 rb cyc).sph0.topList,
    (planarSpheresHostDet I rc2 rb cyc).sph1.topList, mCellsOut,
    pFA, pPF, pPO, pVF, pVO, pEF, pEO, pTop0, pTop1, pCount, pHole, pRev⟩ : EmitHostRendInput)
  -- Unpack `PostKeep` (at index 0), keeping `DeadAll` packed as 1 atom for `sep_run`!
  refine se_unpack_idx 0 rfl hPostKeep ?_; clear hPostKeep
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  have hcost2 : lcPeelCycleCost pl1.1.F C2.length ≤ lcPeelCycleCost rb.M_ref.F Γ2Top.length := by
    rw [hC2len]; unfold lcPeelCycleCost
    have := peelMapSideCost_mono_F (len := Γ2Top.length) (show pl1.1.F ≤ rb.M_ref.F from hF1le)
    wr_omega
  have hcost1 : lcPeelCycleCost M.F Γ1Top.length = lcPeelCycleCost rb.M_ref.F Γ1Top.length := rfl
  have hshFLe : (planarSpheresHostDet I rc2 rb cyc).host.map.F ≤ rb.M_ref.F := by
    rw [hshMap]; exact le_trans hF2le hF1le
  have houtLen' : outLen = (planarSpheresHostDet I rc2 rb cyc).host.encode.length := by
    rwa [hshHost]
  rw [hQ]
  rw [← hshHost, ← hshH1, ← hshH0, ← hshMap]
  dsimp only [lpEmitHostRendCost]
  rw [hC1len]
  sep_run
  have hD2ND : D2.NoDebt := assn_noDebt_of_eq hD2 fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals first | exact Assn.noDebt_list _ _ | exact Assn.noDebt_block _ _ |
      exact (Assn.noDebt_free _ _).mul (Assn.noDebt_credits (Int.natCast_nonneg _))
  have hDeadND : DeadAll.NoDebt := assn_noDebt_of_eq hDeadAll fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hD2ND | exact Assn.noDebt_list _ _ | exact Assn.noDebt_block _ _ |
      exact (Assn.noDebt_free _ _).mul (Assn.noDebt_credits (Int.natCast_nonneg _))
  refine (Assn.noDebt_credits (by wr_omega)).mul ?_
  repeat' apply Assn.NoDebt.mul
  all_goals first | exact hDeadND | exact Assn.noDebt_list _ _ |
    exact Assn.noDebt_pointsTo _ _

end MinorDecomp
