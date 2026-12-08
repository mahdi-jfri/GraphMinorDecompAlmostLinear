module

public import MinorDecomp.Dyn.WramLeanRcPrep

import MinorDecomp.Dyn.WramDynOpsUnifShallow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# End-to-End Shallow Binary Tree Decomposition Driver (`tdLeanToShallow`, `leanShallowMod`)

Completes Stage 2 (`tdLeanRcRun`, `tdLeanRcStage`) and composes it with Stage 1 (`tdLeanBinStage`)
into the single deterministic Word-RAM procedure `tdLeanToShallow` (`leanShallowMod`), proving:
* Valid binary `RootedTD (Fin ms)` of `(G.adj, Finset.range G.n)` on the exact flat output arrays
  `rcOutArraysAssn pOutPar capOut out` rooted at `rootOut`;
* Width `≤ 9 * w + 8`, height `≤ 24 * Nat.log 2 K_orig + 25`, and node count `ms ≤ 4 * K_orig`;
* Linear time `O((leanBudget (C (w + 2)) C' G + 1) * (w + 1))` and linear bump space.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section LeanShallowSpaces

/-- Bump space needed by Stage 2 (`tdLeanRcStage`) for `mBin ≤ 2 * B`. -/
def leanRcStageSpace (B B0 : ℕ) : ℕ :=
  (2 * B) * (14 + 7 * B0) + 6 * B0 + 32

/-- Total bump space needed by `tdLeanToShallow`. -/
def leanShallowSpace (cV cE w : ℕ) (G : Graph) : ℕ :=
  8 + leanBinStageSpace cV cE w G + leanRcStageSpace (leanBudget cV cE G) (3 * w + 3)

private lemma rcStage_space_le {m B B0 : ℕ} (hm : m ≤ 2 * B) :
    (6 * m + m * B0) + (4 * (2 * m) + (2 * m) * (3 * B0)) + (2 * (3 * B0) + 16) ≤
      leanRcStageSpace B B0 := by
  unfold leanRcStageSpace
  have h1 : m * B0 ≤ (2 * B) * B0 := Nat.mul_le_mul_right B0 hm
  have h2 : (2 * m) * (3 * B0) = 6 * (m * B0) := by ring
  have h3 : (2 * B) * (14 + 7 * B0) = 14 * (2 * B) + 7 * ((2 * B) * B0) := by ring
  wr_omega

private lemma rcStage_credit {m B B0 Krem Krg Kcopy Kfill Kwid Krc : ℕ}
    (hm : m ≤ 2 * B) :
    ((3 * (Krem * (m + 1)) + 2 * (Krg * (m + 1)) + 2 * (Kfill * (m + 1)) +
        Kcopy * (m + 1) + Kcopy * (m * B0 + 1) + 140) +
      (3 * (Kfill * (2 * m + 1)) + Kcopy * (m + 1) + Kwid * (m * (B0 + 1) + 1) + 120) + 80) +
      (Krc * (m * (B0 + 1) + 1) + 210) + 260 ≤
      (6 * Krem + 4 * Krg + 6 * Kcopy + 16 * Kfill + 2 * Kwid + 2 * Krc + 860) *
        ((B + 1) * (B0 + 1)) := by
  have h0 : 1 ≤ (B + 1) * (B0 + 1) := by wr_nlinarith
  have hm1 : m + 1 ≤ 2 * ((B + 1) * (B0 + 1)) := by wr_nlinarith
  have h2m1 : 2 * m + 1 ≤ 4 * ((B + 1) * (B0 + 1)) := by wr_nlinarith
  have hmB1 : m * B0 + 1 ≤ 2 * ((B + 1) * (B0 + 1)) := by wr_nlinarith
  have hmB2 : m * (B0 + 1) + 1 ≤ 2 * ((B + 1) * (B0 + 1)) := by wr_nlinarith
  have hrem := Nat.mul_le_mul_left Krem hm1
  have hrg := Nat.mul_le_mul_left Krg hm1
  have hcopy1 := Nat.mul_le_mul_left Kcopy hm1
  have hcopy2 := Nat.mul_le_mul_left Kcopy hmB1
  have hfill1 := Nat.mul_le_mul_left Kfill hm1
  have hfill2 := Nat.mul_le_mul_left Kfill h2m1
  have hwid := Nat.mul_le_mul_left Kwid hmB2
  have hrc := Nat.mul_le_mul_left Krc hmB2
  wr_linarith

end LeanShallowSpaces

/-! ## Substage 2a: `tdLeanRcRun` (`rcShallowLoop` + root parent clear + `tdWriteHdr9`) -/

section LeanRcRun

wram_def tdLeanRcRun (rcLoopP writeHdr9P : ℕ)
    (m, capOut, B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, pRes2, hp5, pOutPar, pTmp, pOutHdr) {
  pAct := hp5
  pActNext := pAct + m
  pRole := pActNext + m
  pPartner := pRole + m
  pOutNode := pPartner + m
  pBotBL := pOutNode + m
  pBotBag := pBotBL + m
  pOutLeft := pOutPar + capOut
  pOutRight := pOutLeft + capOut
  pOutBL := pOutRight + capOut
  pOutBag := pOutBL + capOut
  B3 := 3 * B0
  capTmp := 2 * B3 + 16
  hpEnd := pTmp + capTmp
  ms := rcLoopP(pAct, pActNext, m, pRole, pPartner,
                pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
                pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, pRes2,
                m, capOut, B0, m)
  rootIdx := mem[pAct]
  rootOut := mem[pOutNode + rootIdx]
  mem[pOutPar + rootOut] := capOut
  _h := writeHdr9P(pOutHdr, rootOut, ms, capOut, pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, hpEnd)
  return hpEnd
}

structure LeanRcRunIn where
  G : Graph
  m : ℕ
  capOut : ℕ
  B0 : ℕ
  Dbin : RootedTD (Fin m)
  topBL : List ℕ
  topBag : List ℕ
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ
  out0 : RcOutTD

def tdLeanRcRunSpec (ws : ℕ) : Spec LeanRcRunIn where
  pre := fun d args =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes2 : ℕ)
      (hp5 : ℕ) (pOutPar : ℕ) (pTmp : ℕ) (pOutHdr : ℕ),
      let capTmp := 2 * (3 * d.B0) + 16
      let st0 : RcPassState :=
        { cPar := d.cPar, cLeft := d.cLeft, cRight := d.cRight,
          outNode := List.range d.m, botBL := d.topBL, botBag := d.topBag,
          out := d.out0, nextOut := d.m }
      ⌜args = [d.m, d.capOut, d.B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, pRes2,
               hp5, pOutPar, pTmp, pOutHdr] ∧
        1 ≤ d.m ∧ 2 * d.m ≤ d.capOut ∧ 1 ≤ d.B0 ∧
        d.Dbin.IsRootedTD d.G.adj (Finset.range d.G.n) ∧
        (∀ x : Fin d.m, (d.Dbin.bag x).card ≤ d.B0) ∧
        RcLoopInv d.G.adj (Finset.range d.G.n) d.Dbin d.capOut d.B0 d.topBL d.topBag
          d.m (List.range d.m) st0 ∧
        pRes2 + 2 < 2 ^ ws ∧ pOutHdr + 9 < 2 ^ ws ∧
        hp5 + 6 * d.m + d.m * d.B0 < 2 ^ ws ∧
        pOutPar + 4 * d.capOut + d.capOut * (3 * d.B0) < 2 ^ ws ∧
        pTmp + capTmp + 16 < 2 ^ ws ∧
        d.m * d.B0 + d.capOut * (3 * d.B0) + capTmp + 3 * d.B0 + 2 * d.m + 64 < 2 ^ ws⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.list pCPar d.cPar * Assn.list pCLeft d.cLeft * Assn.list pCRight d.cRight *
      Assn.block pRes2 2 *
      rcWorkPrefixAssn hp5 d.m (List.range d.m) (List.range d.m) d.topBL d.topBag *
      rcOutArraysAssn pOutPar d.capOut d.out0 *
      Assn.block pTmp capTmp *
      Assn.block pOutHdr 9
  post := fun d args hpEnd =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes2 : ℕ)
      (hp5 : ℕ) (pOutPar : ℕ) (pTmp : ℕ) (pOutHdr : ℕ)
      (cParF : List ℕ) (cLeftF : List ℕ) (cRightF : List ℕ)
      (rootOut : ℕ) (outFinal : RcOutTD),
      let ms := 2 * d.m - 1
      let capTmp := 2 * (3 * d.B0) + 16
      ⌜args = [d.m, d.capOut, d.B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, pRes2,
               hp5, pOutPar, pTmp, pOutHdr] ∧
        hpEnd = pTmp + capTmp ∧
        cParF.length = d.m ∧ cLeftF.length = d.m ∧ cRightF.length = d.m ∧
        outFinal.outPar.getD rootOut d.capOut = d.capOut ∧
        ∃ D_out : RootedTD (Fin ms),
          D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧
          D_out.tree.IsBinary ∧
          D_out.WidthAtMost (3 * d.B0 - 1) ∧
          D_out.tree.height D_out.tree.root ≤ 4 * Nat.log 2 d.m + 4 ∧
          (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (3 * d.B0) * (9 * d.m)) ∧
          D_out.tree.root.1 = rootOut ∧
          FlatOutTDMatches D_out outFinal d.capOut (3 * d.B0)⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.list pCPar cParF * Assn.list pCLeft cLeftF * Assn.list pCRight cRightF *
      Assn.block pRes2 2 *
      Assn.block hp5 (6 * d.m + d.m * d.B0) *
      rcOutArraysAssn pOutPar d.capOut outFinal *
      Assn.block pTmp capTmp *
      Assn.list pOutHdr [rootOut, ms, d.capOut, pOutPar, pOutPar + d.capOut,
        pOutPar + d.capOut + d.capOut, pOutPar + d.capOut + d.capOut + d.capOut,
        pOutPar + d.capOut + d.capOut + d.capOut + d.capOut, hpEnd]

private lemma rcOut_set_root_matches {ms capOut B3 rootOut : ℕ}
    {D_out : RootedTD (Fin ms)} {out : RcOutTD}
    (hflat : FlatOutTDMatches D_out out capOut B3)
    (hroot : D_out.tree.root.1 = rootOut) :
    let outFinal : RcOutTD := { out with outPar := out.outPar.set rootOut capOut }
    outFinal.outPar.getD rootOut capOut = capOut ∧
    FlatOutTDMatches D_out outFinal capOut B3 := by
  have hroot_lt : rootOut < capOut := by have := D_out.tree.root.2; have := hflat.1; wr_omega
  have hpar_len : out.outPar.length = capOut := hflat.2.1
  refine ⟨?_, hflat.1, by simp [hpar_len], hflat.2.2.1, hflat.2.2.2.1,
    hflat.2.2.2.2.1, hflat.2.2.2.2.2.1, fun x => ?_⟩
  · dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [hpar_len, hroot_lt]), List.getElem_set_self]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hflat.2.2.2.2.2.2 x
    refine ⟨h1, h2, fun hxne p hp => ?_, h4, h5, h6⟩
    have hxne_r : x.1 ≠ rootOut := fun h => hxne (Fin.ext (h.trans hroot.symm))
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [hpar_len]; have := x.2; have := hflat.1; wr_omega),
      List.getElem_set_ne (Ne.symm hxne_r),
      ← List.getD_eq_getElem _ _ (by have := x.2; have := hflat.1; wr_omega)]
    exact h3 hxne p hp

private lemma list_take_one_eq_head {xs : List ℕ} (h : 0 < xs.length) :
    xs.take 1 = [xs[0]'h] := by
  cases xs with
  | nil => simp at h
  | cons a tl => simp

theorem tdLeanRcRun_meets {ws : ℕ} {prog : Program} {f rcLoopP writeHdr9P : ℕ} {Krc : ℕ}
    (hf : prog.procs[f]? = some (tdLeanRcRun rcLoopP writeHdr9P))
    (hrc : Meets ws prog rcLoopP ((rcShallowLoopSpec ws).withCost fun d _ => Krc * (d.alive0 * (d.B0 + 1) + 1)))
    (hhdr : Meets ws prog writeHdr9P ((tdWriteHdr9Spec ws).withCost fun _ _ => 70)) :
    Meets ws prog f ((tdLeanRcRunSpec ws).withCost fun d _ => Krc * (d.m * (d.B0 + 1) + 1) + 210) := by
  sep_enter d with hm1 hcap2 hB0 hDbin hWbin hLoop0 hpR2 hpOut hhp5 hpOP hpTmp hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  wr_set capTmp := 2 * (3 * d.B0) + 16
  sep_step -- pAct := hp5
  sep_step -- pActNext := pAct + m
  try subst hpActNext
  sep_step -- pRole := pActNext + m
  try subst hpRole
  sep_step -- pPartner := pRole + m
  try subst hpPartner
  sep_step -- pOutNode := pPartner + m
  try subst hpOutNode
  sep_step -- pBotBL := pOutNode + m
  try subst hpBotBL
  sep_step -- pBotBag := pBotBL + m
  try subst hpBotBag
  sep_step -- pOutLeft := pOutPar + capOut
  try subst hpOutLeft
  sep_step -- pOutRight := pOutLeft + capOut
  try subst hpOutRight
  sep_step -- pOutBL := pOutRight + capOut
  try subst hpOutBL
  sep_step -- pOutBag := pOutBL + capOut
  try subst hpOutBag
  sep_step -- B3 := 3 * B0
  try subst hB3
  sep_step -- capTmp := 2 * B3 + 16
  try subst hcapTmp_1
  sep_step -- hpEnd := pTmp + capTmp
  try subst hhpEnd
  sep_apply (rcWorkPrefixAssn_def hp5 d.m (List.range d.m) (List.range d.m) d.topBL d.topBag)
  sep_apply (rcOutArraysAssn_def pOutPar d.capOut d.out0)
  let stInit : RcPassState :=
    { cPar := d.cPar, cLeft := d.cLeft, cRight := d.cRight,
      outNode := List.range d.m, botBL := d.topBL, botBag := d.topBag,
      out := d.out0, nextOut := d.m }
  let dRc : RcLoopIn :=
    { m := d.m, alive0 := d.m, capOut := d.capOut, B0 := d.B0,
      active0 := List.range d.m, topBL := d.topBL, topBag := d.topBag,
      st0 := stInit, capTmp := capTmp,
      Inv := RcLoopInv d.G.adj (Finset.range d.G.n) d.Dbin d.capOut d.B0 d.topBL d.topBag }
  have hrc_step : ∀ alive active st, 1 < alive → dRc.Inv alive active st →
      let res := rcRoundModel dRc.m dRc.capOut dRc.B0 dRc.topBL dRc.topBag active alive st
      RcRoundPre ws dRc.m alive dRc.capOut dRc.B0 dRc.capTmp active dRc.topBL dRc.topBag st ∧
      res.2.1 ≤ alive ∧ alive + 1 ≤ 6 * (alive - res.2.1) ∧
      dRc.Inv res.2.1 (res.1 ++ active.drop res.2.1) res.2.2 := fun alive active st hgt hInv =>
    rcLoopInv_round hDbin hWbin (by wr_omega : 2 * d.B0 ≤ capTmp)
      (by wr_omega : d.m * d.B0 + d.capOut * (3 * d.B0) + capTmp + 3 * d.B0 + 2 * d.m + 64 < 2 ^ ws)
      hgt hInv
  sep_step from dRc
  have hInvF : ∃ aliveF ≤ 1, dRc.Inv aliveF actF stF := by assumption
  obtain ⟨aliveF, halF, hLoopF⟩ := hInvF
  obtain ⟨hal1, hnextOut_eq, D_out, hD_out, hbin_out, hW_out, hh_out, hpot_out, hroot_out, hflat_out⟩ :=
    rcLoopInv_final_flatTD hDbin hB0 hLoopF halF
  rcases hLoopF with ⟨_, _, _, _, hactF_l, _, _, _, hI⟩
  have hparF_l : stF.cPar.length = d.m := hI.hOk.1
  have hleftF_l : stF.cLeft.length = d.m := hI.hOk.2.1
  have hrightF_l : stF.cRight.length = d.m := hI.hOk.2.2.1
  have houtN_l : stF.outNode.length = d.m := hI.hOk.2.2.2.1
  have hbotBL_l : stF.botBL.length = d.m := hI.hOk.2.2.2.2.1
  have hbotBag_l : stF.botBag.length = d.m * d.B0 := hI.hOk.2.2.2.2.2.1
  have hact0_eq : actF[0]'(by wr_omega) = d.Dbin.tree.root.1 := by
    have hr_mem : d.Dbin.tree.root.1 ∈ (actF.take aliveF).toFinset := hI.hroot_eq.1
    rw [hal1, list_take_one_eq_head (by wr_omega)] at hr_mem
    simpa [Eq.comm] using hr_mem
  have hrootIdx_lt : d.Dbin.tree.root.1 < d.m := d.Dbin.tree.root.2
  have hroot_lt_ms : stF.outNode.getD d.Dbin.tree.root.1 0 < 2 * d.m - 1 := by
    rw [← hroot_out]; exact D_out.tree.root.2
  have hroot_get : ∀ h, stF.outNode[d.Dbin.tree.root.1]'h = stF.outNode.getD d.Dbin.tree.root.1 0 :=
    fun h => (List.getD_eq_getElem _ _ h).symm
  sep_step -- rootIdx := mem[pAct]
  simp only [hact0_eq]
  sep_step -- rootOut := mem[pOutNode + rootIdx]
  rw [hroot_get] at hrootOut; subst hrootOut
  have hpar_len : stF.out.outPar.length = d.capOut := hflat_out.2.1
  sep_step -- mem[pOutPar + rootOut] := capOut
  let outFinal : RcOutTD := { stF.out with outPar := stF.out.outPar.set (stF.outNode.getD d.Dbin.tree.root.1 0) d.capOut }
  obtain ⟨houtFinal_root, houtFinal_matches⟩ := rcOut_set_root_matches hflat_out hroot_out
  simp only [hnextOut_eq]
  sep_step from (⟨stF.outNode.getD d.Dbin.tree.root.1 0, 2 * d.m - 1, d.capOut, pOutPar, pOutPar + d.capOut,
    pOutPar + d.capOut + d.capOut, pOutPar + d.capOut + d.capOut + d.capOut,
    pOutPar + d.capOut + d.capOut + d.capOut + d.capOut, pTmp + capTmp⟩ : WriteHdr9In)
  sep_apply (rcWorkPrefixAssn_def hp5 d.m actF stF.outNode stF.botBL stF.botBag).symm
  sep_apply reclaim_rc_work_prefix_lp hactF_l houtN_l hbotBL_l hbotBag_l
  sep_apply (rcOutArraysAssn_def pOutPar d.capOut outFinal).symm
  have hex_D : ∃ D_out : RootedTD (Fin (2 * d.m - 1)),
      D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧ D_out.tree.IsBinary ∧
      D_out.WidthAtMost (3 * d.B0 - 1) ∧ D_out.tree.height D_out.tree.root ≤ 4 * Nat.log 2 d.m + 4 ∧
      (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (3 * d.B0) * (9 * d.m)) ∧
      D_out.tree.root.1 = stF.outNode.getD d.Dbin.tree.root.1 0 ∧ FlatOutTDMatches D_out outFinal d.capOut (3 * d.B0) :=
    ⟨D_out, hD_out, hbin_out, hW_out, hh_out, hpot_out, hroot_out, houtFinal_matches⟩
  sep_step -- return hpEnd
  dsimp only [dRc]; wr_omega

end LeanRcRun

/-! ## Substage 2b: `tdLeanRcPrep` (`tdLeanRcPrepA` + `tdLeanRcPrepB`) & `tdLeanRcStage` -/

section LeanRcStage

wram_def tdLeanRcPrep (prepAP prepBP : ℕ)
    (mBin, mCap, capOut, B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5) {
  pOutPar := prepAP(mBin, mCap, B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5)
  pTmp := prepBP(mBin, capOut, B0, pTopBL, pTopBag, pOutPar)
  return pTmp
}

structure LeanRcPrepIn where
  m : ℕ
  mCap : ℕ
  capOut : ℕ
  B0 : ℕ
  topBL : List ℕ
  topBag : List ℕ
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ

def tdLeanRcPrepSpec (ws : ℕ) : Spec LeanRcPrepIn where
  pre := fun d args =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (hp5 : ℕ),
      ⌜args = [d.m, d.mCap, d.capOut, d.B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5] ∧
        1 ≤ d.m ∧ d.m ≤ d.mCap ∧ d.m ≤ d.capOut ∧ 1 ≤ d.B0 ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        d.cPar.length = d.m ∧ d.cLeft.length = d.m ∧ d.cRight.length = d.m ∧
        pTopBL + d.m < 2 ^ ws ∧ pTopBag + d.m * d.B0 < 2 ^ ws ∧
        pCPar + d.m < 2 ^ ws ∧ pCLeft + d.m < 2 ^ ws ∧ pCRight + d.m < 2 ^ ws ∧
        hp5 + 6 * d.m + d.m * d.B0 + 32 < 2 ^ ws ∧
        hp5 + 6 * d.m + d.m * d.B0 + 4 * d.capOut + d.capOut * (3 * d.B0) + 32 < 2 ^ ws ∧
        d.mCap + d.m + d.m * d.B0 + d.B0 + 32 < 2 ^ ws ∧
        d.capOut * (3 * d.B0) + d.capOut + 3 * d.B0 + d.m + 32 < 2 ^ ws⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.list pCPar d.cPar * Assn.list pCLeft d.cLeft * Assn.list pCRight d.cRight *
      Assn.free hp5 (6 * d.m + d.m * d.B0) *
      Assn.free (hp5 + 6 * d.m + d.m * d.B0) (4 * d.capOut + d.capOut * (3 * d.B0))
  post := fun d args pTmp =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (hp5 : ℕ),
      let pOutPar := hp5 + 6 * d.m + d.m * d.B0
      ⌜args = [d.m, d.mCap, d.capOut, d.B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5] ∧
        pTmp = pOutPar + 4 * d.capOut + d.capOut * (3 * d.B0)⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.list pCPar (d.cPar.map fun v => if v = d.mCap then d.m else v) *
      Assn.list pCLeft (d.cLeft.map fun v => if v = d.mCap then d.m else v) *
      Assn.list pCRight (d.cRight.map fun v => if v = d.mCap then d.m else v) *
      rcWorkPrefixAssn hp5 d.m (List.range d.m) (List.range d.m) d.topBL d.topBag *
      rcOutArraysAssn pOutPar d.capOut (rcInitOutTD d.m d.capOut d.B0 d.topBL d.topBag)

theorem tdLeanRcPrep_meets {ws : ℕ} {prog : Program} {f prepAP prepBP : ℕ}
    {Krem Krg Kcopy Kfill Kwid : ℕ}
    (hf : prog.procs[f]? = some (tdLeanRcPrep prepAP prepBP))
    (hA : Meets ws prog prepAP ((tdLeanRcPrepASpec ws).withCost fun d _ =>
      3 * (Krem * (d.m + 1)) + 2 * (Krg * (d.m + 1)) + 2 * (Kfill * (d.m + 1)) +
        Kcopy * (d.m + 1) + Kcopy * (d.m * d.B0 + 1) + 140))
    (hB : Meets ws prog prepBP ((tdLeanRcPrepBSpec ws).withCost fun d _ =>
      3 * (Kfill * (d.capOut + 1)) + Kcopy * (d.m + 1) + Kwid * (d.m * (d.B0 + 1) + 1) + 120)) :
    Meets ws prog f ((tdLeanRcPrepSpec ws).withCost fun d _ =>
      (3 * (Krem * (d.m + 1)) + 2 * (Krg * (d.m + 1)) + 2 * (Kfill * (d.m + 1)) +
          Kcopy * (d.m + 1) + Kcopy * (d.m * d.B0 + 1) + 140) +
        (3 * (Kfill * (d.capOut + 1)) + Kcopy * (d.m + 1) + Kwid * (d.m * (d.B0 + 1) + 1) + 120) + 80) := by
  sep_enter d with hm1 hm_cap hm_out hB0 hbl hbag hp hl hr hpBL hpBag hpP hpL hpR hws1 hws2 hws3 hws4
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step from (⟨d.m, d.mCap, d.B0, d.topBL, d.topBag, d.cPar, d.cLeft, d.cRight⟩ : RcPrepAIn)
  subst hpOutPar
  sep_step from (⟨d.m, d.capOut, d.B0, d.topBL, d.topBag⟩ : RcPrepBIn)
  subst hpTmp
  sep_step -- return pTmp

wram_def tdLeanRcStage (rcPrepP runP : ℕ) (B0, pMid, hp5, pOutHdr) {
  K := mem[pMid]
  mBin := mem[pMid + 1]
  pTopBL := mem[pMid + 2]
  pTopBag := mem[pMid + 3]
  pCPar := mem[pMid + 4]
  pCLeft := mem[pMid + 5]
  pCRight := mem[pMid + 6]
  pRes2 := mem[pMid + 7]
  mCap := 3 * K
  capOut := 2 * mBin
  pTmp := rcPrepP(mBin, mCap, capOut, B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5)
  pOutPar := hp5 + 6 * mBin + mBin * B0
  hpEnd := runP(mBin, capOut, B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, pRes2, hp5, pOutPar, pTmp, pOutHdr)
  return hpEnd
}

structure LeanRcStageIn where
  G : Graph
  D : TreeDecomp
  dist : List ℕ
  stF : BinTreeState
  hp1 : ℕ
  B : ℕ
  B0 : ℕ
  r : ℕ

def tdLeanRcStageSpec (ws : ℕ) : Spec LeanRcStageIn where
  pre := fun d args =>
    ⨆ (pMid : ℕ) (hp5 : ℕ) (pOutHdr : ℕ),
      let mCap := 3 * d.D.k
      let pTopBag := d.hp1 + mCap
      let pCPar := pTopBag + mCap * d.B0
      let pCLeft := pCPar + mCap
      let pCRight := pCLeft + mCap
      let pRes2 := pCRight + mCap
      let Ga := adjOf (dupPairs d.D.treeEdges)
      ⌜args = [d.B0, pMid, hp5, pOutHdr] ∧
        d.D.IsTreeDecomposition d.G ∧
        1 ≤ d.B0 ∧
        (∀ t : Fin d.D.k, (d.D.bag t.1).card ≤ d.B0) ∧
        d.D.k ≤ d.B ∧
        BfsDist d.D.k Ga 0 d.dist ∧
        d.stF = binTreeModel Ga d.dist mCap d.B0 (binInitState d.D d.B0) d.D.k ∧
        pRes2 + 2 ≤ hp5 ∧
        pMid + 8 < 2 ^ ws ∧ pOutHdr + 9 < 2 ^ ws ∧
        hp5 + leanRcStageSpace d.B d.B0 + d.r + 128 < 2 ^ ws ∧
        leanRcStageSpace d.B d.B0 + mCap * d.B0 + mCap + 128 < 2 ^ ws⌝ *
      binArraysAssn d.hp1 pTopBag pCPar pCLeft pCRight pRes2 d.stF *
      Assn.free hp5 (leanRcStageSpace d.B d.B0 + d.r) *
      Assn.list pMid [d.D.k, d.stF.nextId, d.hp1, pTopBag, pCPar, pCLeft, pCRight, pRes2] *
      Assn.block pOutHdr 9
  post := fun d args hpEnd =>
    ⨆ (pMid : ℕ) (hp5 : ℕ) (pOutHdr : ℕ)
      (rootOut : ℕ) (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ) (out : RcOutTD),
      let mCap := 3 * d.D.k
      ⌜args = [d.B0, pMid, hp5, pOutHdr] ∧
        1 ≤ ms ∧ ms ≤ 4 * d.D.k ∧ ms ≤ capOut ∧ capOut ≤ 4 * d.D.k ∧
        out.outPar.getD rootOut capOut = capOut ∧
        hp5 ≤ pOutPar ∧ pOutPar + 4 * capOut + capOut * (3 * d.B0) ≤ hpEnd ∧
        hpEnd ≤ hp5 + leanRcStageSpace d.B d.B0 ∧
        ∃ D_out : RootedTD (Fin ms),
          D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧
          D_out.tree.IsBinary ∧
          D_out.WidthAtMost (3 * d.B0 - 1) ∧
          D_out.tree.height D_out.tree.root ≤ 4 * Nat.log 2 (2 * d.D.k) + 4 ∧
          (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (3 * d.B0) * (18 * d.D.k)) ∧
          D_out.tree.root.1 = rootOut ∧
          FlatOutTDMatches D_out out capOut (3 * d.B0)⌝ *
      Assn.block d.hp1 (4 * mCap + mCap * d.B0 + 2) *
      Assn.block hp5 (pOutPar - hp5) *
      rcOutArraysAssn pOutPar capOut out *
      Assn.block (pOutPar + 4 * capOut + capOut * (3 * d.B0))
        (hpEnd - (pOutPar + 4 * capOut + capOut * (3 * d.B0))) *
      Assn.free hpEnd d.r *
      Assn.block pMid 8 *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd]

private lemma carve_rcStage_free (hp5 m B0 slack r : ℕ) :
    let capOut := 2 * m
    let capTmp := 2 * (3 * B0) + 16
    Assn.free hp5 ((6 * m + m * B0) + (4 * capOut + capOut * (3 * B0)) + capTmp + (r + slack)) ≤
      Assn.free hp5 (6 * m + m * B0) *
      Assn.free (hp5 + 6 * m + m * B0) (4 * capOut + capOut * (3 * B0)) *
      Assn.block (hp5 + 6 * m + m * B0 + 4 * capOut + capOut * (3 * B0)) capTmp *
      Assn.free (hp5 + 6 * m + m * B0 + 4 * capOut + capOut * (3 * B0) + capTmp) r *
      Assn.free (hp5 + 6 * m + m * B0 + 4 * capOut + capOut * (3 * B0) + capTmp + r) slack := by
  dsimp only
  rw [show (6 * m + m * B0) + (4 * (2 * m) + 2 * m * (3 * B0)) + (2 * (3 * B0) + 16) + (r + slack) =
        (6 * m + m * B0) + ((4 * (2 * m) + 2 * m * (3 * B0)) + ((2 * (3 * B0) + 16) + (r + slack))) by wr_omega,
    free_split_le hp5 (6 * m + m * B0),
    show hp5 + (6 * m + m * B0) = hp5 + 6 * m + m * B0 by wr_omega,
    free_split_le (hp5 + 6 * m + m * B0) (4 * (2 * m) + 2 * m * (3 * B0)),
    show hp5 + 6 * m + m * B0 + (4 * (2 * m) + 2 * m * (3 * B0)) =
      hp5 + 6 * m + m * B0 + 4 * (2 * m) + 2 * m * (3 * B0) by wr_omega,
    free_split_le (hp5 + 6 * m + m * B0 + 4 * (2 * m) + 2 * m * (3 * B0)) (2 * (3 * B0) + 16),
    free_split_le (hp5 + 6 * m + m * B0 + 4 * (2 * m) + 2 * m * (3 * B0) + (2 * (3 * B0) + 16)) r]
  have h1 := free_le_block_lb (hp5 + 6 * m + m * B0 + 4 * (2 * m) + 2 * m * (3 * B0)) (2 * (3 * B0) + 16)
  exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl))) (le_of_eq (by ac_rfl))

/-- Bundled untouched tail slices of the 5 `binArrays` beyond index `m` (reduces `sep_step` atom count). -/
irreducible_def binArraysTailAssn (pTopBL mCap B0 m : ℕ) (stF : BinTreeState) : Assn :=
  let pTopBag := pTopBL + mCap
  let pCPar := pTopBag + mCap * B0
  let pCLeft := pCPar + mCap
  let pCRight := pCLeft + mCap
  Assn.list (pTopBL + m) (stF.topBL.drop m) *
  Assn.list (pTopBag + m * B0) (stF.topBag.drop (m * B0)) *
  Assn.list (pCPar + m) (stF.cPar.drop m) *
  Assn.list (pCLeft + m) (stF.cLeft.drop m) *
  Assn.list (pCRight + m) (stF.cRight.drop m)

private lemma split_binArrays_at_m {pTopBL mCap B0 m : ℕ} {stF : BinTreeState}
    (hm : m ≤ mCap) (hbl : stF.topBL.length = mCap) (hbag : stF.topBag.length = mCap * B0)
    (hp : stF.cPar.length = mCap) (hl : stF.cLeft.length = mCap) (hr : stF.cRight.length = mCap) :
    let pTopBag := pTopBL + mCap
    let pCPar := pTopBag + mCap * B0
    let pCLeft := pCPar + mCap
    let pCRight := pCLeft + mCap
    let pRes2 := pCRight + mCap
    binArraysAssn pTopBL pTopBag pCPar pCLeft pCRight pRes2 stF =
      Assn.list pTopBL (stF.topBL.take m) *
      Assn.list pTopBag (stF.topBag.take (m * B0)) *
      Assn.list pCPar (stF.cPar.take m) *
      Assn.list pCLeft (stF.cLeft.take m) *
      Assn.list pCRight (stF.cRight.take m) *
      binArraysTailAssn pTopBL mCap B0 m stF *
      Assn.block pRes2 2 := by
  dsimp only
  have hmB : m * B0 ≤ mCap * B0 := Nat.mul_le_mul_right B0 hm
  rw [binArraysAssn_def, binArraysTailAssn_def]
  dsimp only
  have s1 : Assn.list pTopBL stF.topBL = Assn.list pTopBL (stF.topBL.take m) * Assn.list (pTopBL + m) (stF.topBL.drop m) := by
    conv_lhs => rw [← List.take_append_drop m stF.topBL]
    rw [Assn.list_append, List.length_take, hbl, Nat.min_eq_left hm]
  have s2 : Assn.list (pTopBL + mCap) stF.topBag =
      Assn.list (pTopBL + mCap) (stF.topBag.take (m * B0)) * Assn.list (pTopBL + mCap + m * B0) (stF.topBag.drop (m * B0)) := by
    conv_lhs => rw [← List.take_append_drop (m * B0) stF.topBag]
    rw [Assn.list_append, List.length_take, hbag, Nat.min_eq_left hmB]
  have s3 : Assn.list (pTopBL + mCap + mCap * B0) stF.cPar =
      Assn.list (pTopBL + mCap + mCap * B0) (stF.cPar.take m) * Assn.list (pTopBL + mCap + mCap * B0 + m) (stF.cPar.drop m) := by
    conv_lhs => rw [← List.take_append_drop m stF.cPar]
    rw [Assn.list_append, List.length_take, hp, Nat.min_eq_left hm]
  have s4 : Assn.list (pTopBL + mCap + mCap * B0 + mCap) stF.cLeft =
      Assn.list (pTopBL + mCap + mCap * B0 + mCap) (stF.cLeft.take m) *
      Assn.list (pTopBL + mCap + mCap * B0 + mCap + m) (stF.cLeft.drop m) := by
    conv_lhs => rw [← List.take_append_drop m stF.cLeft]
    rw [Assn.list_append, List.length_take, hl, Nat.min_eq_left hm]
  have s5 : Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap) stF.cRight =
      Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap) (stF.cRight.take m) *
      Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap + m) (stF.cRight.drop m) := by
    conv_lhs => rw [← List.take_append_drop m stF.cRight]
    rw [Assn.list_append, List.length_take, hr, Nat.min_eq_left hm]
  rw [s1, s2, s3, s4, s5]; ac_rfl

private lemma reclaim_binArrays_with_tail {pTopBL mCap B0 m : ℕ} {stF : BinTreeState}
    {topBL1 topBag1 cParF cLeftF cRightF : List ℕ}
    (hm : m ≤ mCap) (hbl : stF.topBL.length = mCap) (hbag : stF.topBag.length = mCap * B0)
    (hp : stF.cPar.length = mCap) (hl : stF.cLeft.length = mCap) (hr : stF.cRight.length = mCap)
    (h1 : topBL1.length = m) (h2 : topBag1.length = m * B0)
    (h3 : cParF.length = m) (h4 : cLeftF.length = m) (h5 : cRightF.length = m) :
    let pTopBag := pTopBL + mCap
    let pCPar := pTopBag + mCap * B0
    let pCLeft := pCPar + mCap
    let pCRight := pCLeft + mCap
    let pRes2 := pCRight + mCap
    Assn.list pTopBL topBL1 *
    Assn.list pTopBag topBag1 *
    Assn.list pCPar cParF *
    Assn.list pCLeft cLeftF *
    Assn.list pCRight cRightF *
    binArraysTailAssn pTopBL mCap B0 m stF *
    Assn.block pRes2 2 ≤
      Assn.block pTopBL (4 * mCap + mCap * B0 + 2) := by
  dsimp only
  rw [binArraysTailAssn_def]
  dsimp only
  refine le_trans (le_of_eq (by ac_rfl))
    (reclaim_bin_arrays_lp hm hbl hbag hp hl hr h1 h2 h3 h4 h5)

theorem tdLeanRcStage_meets {ws : ℕ} {prog : Program} {f rcPrepP runP : ℕ}
    {Krem Krg Kcopy Kfill Kwid Krc : ℕ}
    (hf : prog.procs[f]? = some (tdLeanRcStage rcPrepP runP))
    (hPrep : Meets ws prog rcPrepP ((tdLeanRcPrepSpec ws).withCost fun d _ =>
      (3 * (Krem * (d.m + 1)) + 2 * (Krg * (d.m + 1)) + 2 * (Kfill * (d.m + 1)) +
          Kcopy * (d.m + 1) + Kcopy * (d.m * d.B0 + 1) + 140) +
        (3 * (Kfill * (d.capOut + 1)) + Kcopy * (d.m + 1) + Kwid * (d.m * (d.B0 + 1) + 1) + 120) + 80))
    (hRun : Meets ws prog runP ((tdLeanRcRunSpec ws).withCost fun d _ => Krc * (d.m * (d.B0 + 1) + 1) + 210)) :
    Meets ws prog f ((tdLeanRcStageSpec ws).withCost fun d _ =>
      (6 * Krem + 4 * Krg + 6 * Kcopy + 16 * Kfill + 2 * Kwid + 2 * Krc + 860) *
        ((d.B + 1) * (d.B0 + 1))) := by
  sep_enter d with hD hB0 hW hK_le hbfs hstF_eq hhp5_ge hpMid hpOut hhp5_ws hsp_ws
  sep_words
  wr_set mCap := 3 * d.D.k
  wr_set m := d.stF.nextId
  wr_set capOut := 2 * m
  wr_set capTmp := 2 * (3 * d.B0) + 16
  obtain ⟨hnext0, hbl0, hbag0, hp0, hl0, hr0, hbag_init⟩ := binInitState_props hW
  have houter := binTreeModel_outer_inv hD (by wr_omega : 2 * d.D.k ≤ mCap) hbfs
    hnext0 hbl0 hbag0 hp0 hl0 hr0 hbag_init
  dsimp only at houter
  rw [← hstF_eq] at houter
  have hK_pos : 1 ≤ d.D.k := by
    obtain ⟨t⟩ := hD.2.2.1.1.nonempty; exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  have hm_ge : d.D.k ≤ m := houter.1
  have hm_le : m ≤ 2 * d.D.k - 1 := houter.2.1
  have hm_pos : 1 ≤ m := by wr_omega
  have hm_cap : m ≤ mCap := by wr_omega
  have hm_2B : m ≤ 2 * d.B := by wr_omega
  rcases houter.2.2 with ⟨_, _, hblF, hbagF, hpF, hlF, hrF, _⟩
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hsp_le := rcStage_space_le (B0 := d.B0) hm_2B
  have hmB_le : m * d.B0 ≤ mCap * d.B0 := Nat.mul_le_mul_right d.B0 hm_cap
  -- Read 8-word header from `pMid`:
  sep_step; simp only [List.getElem_cons_zero] at hK; subst hK
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmBin; subst hmBin
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpTopBL; subst hpTopBL
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpTopBag; subst hpTopBag
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCPar; subst hpCPar
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCLeft; subst hpCLeft
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpCRight; subst hpCRight
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpRes2; subst hpRes2
  sep_step -- mCap := 3 * K
  try subst hmCap_1
  sep_step -- capOut := 2 * mBin
  try subst hcapOut_1
  -- Split `binArraysAssn` and carve `Assn.free hp5`:
  sep_apply split_binArrays_at_m hm_cap hblF hbagF hpF hlF hrF
  wr_set slack := leanRcStageSpace d.B d.B0 -
    ((6 * m + m * d.B0) + (4 * capOut + capOut * (3 * d.B0)) + capTmp)
  have hcarve : leanRcStageSpace d.B d.B0 + d.r =
      (6 * m + m * d.B0) + (4 * capOut + capOut * (3 * d.B0)) + capTmp + (d.r + slack) := by
    dsimp only [capOut, capTmp, slack]; wr_omega
  rw [hcarve]
  sep_apply carve_rcStage_free hp5 m d.B0 slack d.r
  have htopBL_l : (d.stF.topBL.take m).length = m := by simp [hblF, hm_cap]
  have htopBag_l : (d.stF.topBag.take (m * d.B0)).length = m * d.B0 := by simp [hbagF, hmB_le]
  have hcPar_l : (d.stF.cPar.take m).length = m := by simp [hpF, hm_cap]
  have hcLeft_l : (d.stF.cLeft.take m).length = m := by simp [hlF, hm_cap]
  have hcRight_l : (d.stF.cRight.take m).length = m := by simp [hrF, hm_cap]
  -- Pre-prove all nonlinear `< 2 ^ ws` bounds linearly so `sep_step` never invokes `nlinarith`:
  have hcapOut_B3_eq : capOut * (3 * d.B0) = 6 * (m * d.B0) := by dsimp only [capOut]; ring
  have h3B0_le : 3 * d.B0 ≤ mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega)
  have hprepA_ws1 : hp5 + 6 * m + m * d.B0 + 32 < 2 ^ ws := by wr_omega
  have hprepA_ws2 : mCap + m + m * d.B0 + d.B0 + 32 < 2 ^ ws := by wr_omega
  have hprepB_ws1 : hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0) + 32 < 2 ^ ws := by
    dsimp only [capOut, capTmp] at hsp_le ⊢; wr_omega
  have hprepB_ws2 : capOut * (3 * d.B0) + capOut + 3 * d.B0 + m + 32 < 2 ^ ws := by
    dsimp only [capOut, capTmp] at hsp_le ⊢; wr_omega
  have hrun_ws1 : hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0) + capTmp + 16 < 2 ^ ws := by
    dsimp only [capOut, capTmp] at hsp_le ⊢; wr_omega
  have hrun_ws2 : m * d.B0 + capOut * (3 * d.B0) + capTmp + 3 * d.B0 + 2 * m + 64 < 2 ^ ws := by
    dsimp only [capOut, capTmp] at hsp_le ⊢; wr_omega
  have hpBL_ws : d.hp1 + m < 2 ^ ws := by wr_omega
  have hpBag_ws : d.hp1 + mCap + m * d.B0 < 2 ^ ws := by wr_omega
  have hpP_ws : d.hp1 + mCap + mCap * d.B0 + m < 2 ^ ws := by wr_omega
  have hpL_ws : d.hp1 + mCap + mCap * d.B0 + mCap + m < 2 ^ ws := by wr_omega
  have hpR_ws : d.hp1 + mCap + mCap * d.B0 + mCap + mCap + m < 2 ^ ws := by wr_omega
  have hpR2_ws : d.hp1 + mCap + mCap * d.B0 + mCap + mCap + mCap + 2 < 2 ^ ws := by wr_omega
  sep_step from (⟨m, mCap, capOut, d.B0, d.stF.topBL.take m, d.stF.topBag.take (m * d.B0),
    d.stF.cPar.take m, d.stF.cLeft.take m, d.stF.cRight.take m⟩ : LeanRcPrepIn)
  subst hpTmp
  sep_step -- pOutPar := hp5 + 6 * mBin + mBin * B0
  try subst hpOutPar
  -- Invoke `binTreeModel_to_rootedTD`:
  wr_set out0 := rcInitOutTD m capOut d.B0 (d.stF.topBL.take m) (d.stF.topBag.take (m * d.B0))
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hleaves⟩ := rcInitOutTD_props (by wr_omega : m ≤ capOut) htopBL_l htopBag_l
  have hleaves' : ∀ x < m,
      out0.outLeft.getD x capOut = capOut ∧ out0.outRight.getD x capOut = capOut ∧
      out0.outBL.getD x 0 = d.stF.topBL.getD x 0 ∧
      flatRow out0.outBag (3 * d.B0) x = flatRow d.stF.topBag d.B0 x ++ List.replicate (2 * d.B0) 0 := by
    intro x hx
    obtain ⟨a, b, c, e⟩ := hleaves x hx
    refine ⟨a, b, ?_, ?_⟩
    · rw [c, List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take,
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    · rw [e]; congr 1
      unfold flatRow
      have hx1 : (x + 1) * d.B0 ≤ m * d.B0 := Nat.mul_le_mul_right d.B0 hx
      have hx2 : x * d.B0 + d.B0 = (x + 1) * d.B0 := by ring
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
  have htoR := binTreeModel_to_rootedTD hD hW (by wr_omega : 2 * d.D.k ≤ mCap) hbfs
    hnext0 hbl0 hbag0 hp0 hl0 hr0 hbag_init (out0 := out0)
    (by rw [← hstF_eq]) ⟨hl1, hl2, hl3, hl4, hl5⟩ (by rw [← hstF_eq]; exact hleaves')
  dsimp only at htoR
  rw [← hstF_eq] at htoR
  obtain ⟨_, _, Dbin, hDbin, hWbin, hLoop0⟩ := htoR
  -- Rewrite syntactic `List.map` / `2 * m` / `2 * (3 * d.B0) + 16` into `remapSentinel` / `capOut` / `capTmp` before `sep_step`:
  sep_apply (show Assn.list (d.hp1 + mCap + mCap * d.B0)
      ((d.stF.cPar.take m).map (fun v => if v = mCap then m else v)) =
      Assn.list (d.hp1 + mCap + mCap * d.B0) (remapSentinel mCap m d.stF.cPar) from rfl)
  sep_apply (show Assn.list (d.hp1 + mCap + mCap * d.B0 + mCap)
      ((d.stF.cLeft.take m).map (fun v => if v = mCap then m else v)) =
      Assn.list (d.hp1 + mCap + mCap * d.B0 + mCap) (remapSentinel mCap m d.stF.cLeft) from rfl)
  sep_apply (show Assn.list (d.hp1 + mCap + mCap * d.B0 + mCap + mCap)
      ((d.stF.cRight.take m).map (fun v => if v = mCap then m else v)) =
      Assn.list (d.hp1 + mCap + mCap * d.B0 + mCap + mCap) (remapSentinel mCap m d.stF.cRight) from rfl)
  sep_step from (⟨d.G, m, capOut, d.B0, Dbin, d.stF.topBL.take m, d.stF.topBag.take (m * d.B0),
    remapSentinel mCap m d.stF.cPar, remapSentinel mCap m d.stF.cLeft, remapSentinel mCap m d.stF.cRight, out0⟩ : LeanRcRunIn)
  subst hhpEnd
  -- Reclaim `binArrays` and `pMid`:
  sep_apply reclaim_binArrays_with_tail hm_cap hblF hbagF hpF hlF hrF htopBL_l htopBag_l
    (by assumption) (by assumption) (by assumption)
  sep_apply (show Assn.list pMid [d.D.k, m, d.hp1, d.hp1 + mCap, d.hp1 + mCap + mCap * d.B0,
      d.hp1 + mCap + mCap * d.B0 + mCap, d.hp1 + mCap + mCap * d.B0 + mCap + mCap,
      d.hp1 + mCap + mCap * d.B0 + mCap + mCap + mCap] ≤ Assn.block pMid 8 from list_le_block_lb pMid _)
  have hex_D2 : ∃ D_out : RootedTD (Fin (2 * m - 1)),
      D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧ D_out.tree.IsBinary ∧
      D_out.WidthAtMost (3 * d.B0 - 1) ∧ D_out.tree.height D_out.tree.root ≤ 4 * Nat.log 2 (2 * d.D.k) + 4 ∧
      (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (3 * d.B0) * (18 * d.D.k)) ∧
      D_out.tree.root.1 = rootOut ∧ FlatOutTDMatches D_out outFinal capOut (3 * d.B0) := by
    obtain ⟨D_out, h1, h2, h3, h4, hpot, h5, h6⟩ := (by assumption : ∃ D_out : RootedTD (Fin (2 * m - 1)), _)
    have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * d.D.k) := Nat.log_mono_right (by wr_omega)
    exact ⟨D_out, h1, h2, h3, by wr_omega,
      fun ℓ => le_trans (hpot ℓ) (Nat.mul_le_mul_left _ (by wr_omega)), h5, h6⟩
  have hsub1 : hp5 + 6 * m + m * d.B0 - hp5 = 6 * m + m * d.B0 := by wr_omega
  have hsub2 : hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0) + capTmp -
      (hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0)) = capTmp := by wr_omega
  sep_apply (show Assn.block hp5 (6 * m + m * d.B0) =
      Assn.block hp5 (hp5 + 6 * m + m * d.B0 - hp5) from congrArg (Assn.block hp5) hsub1.symm)
  sep_apply (show Assn.block (hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0)) capTmp =
      Assn.block (hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0))
        (hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0) + capTmp -
          (hp5 + 6 * m + m * d.B0 + 4 * capOut + capOut * (3 * d.B0))) from
      congrArg (Assn.block _) hsub2.symm)
  have hcr_lin : ((3 * (Krem * (m + 1)) + 2 * (Krg * (m + 1)) + 2 * (Kfill * (m + 1)) +
        Kcopy * (m + 1) + Kcopy * (m * d.B0 + 1) + 140) +
      (3 * (Kfill * (capOut + 1)) + Kcopy * (m + 1) + Kwid * (m * (d.B0 + 1) + 1) + 120) + 80) +
      (Krc * (m * (d.B0 + 1) + 1) + 210) + 260 ≤
      (6 * Krem + 4 * Krg + 6 * Kcopy + 16 * Kfill + 2 * Kwid + 2 * Krc + 860) *
        ((d.B + 1) * (d.B0 + 1)) :=
    rcStage_credit (m := m) (B := d.B) (B0 := d.B0)
      (Krem := Krem) (Krg := Krg) (Kcopy := Kcopy) (Kfill := Kfill) (Kwid := Kwid) (Krc := Krc) hm_2B
  clear houter hleaves hleaves' hLoop0 hDbin hWbin hnext0 hbl0 hbag0 hp0 hl0 hr0 hbag_init
  sep_step -- return hpEnd

end LeanRcStage

/-! ## Top-Level End-to-End Driver: `tdLeanToShallow` & `leanShallowMod` -/

section LeanToShallowTop

wram_def tdLeanToShallow (binStageP rcStageP : ℕ) (w, pG, lenG, hp, pOutHdr) {
  pMid := hp
  hp0 := hp + 8
  hp5 := binStageP(w, pG, lenG, hp0, pMid)
  B0 := 3 * w + 3
  hpEnd := rcStageP(B0, pMid, hp5, pOutHdr)
  return hpEnd
}

/-- Top-level specification of `tdLeanToShallow`. -/
def tdLeanToShallowSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec LeanBinStageIn where
  pre := fun d args =>
    ⨆ (pG : ℕ) (hp : ℕ) (pOutHdr : ℕ),
      ⌜args = [d.w, pG, d.G.encode.length, hp, pOutHdr] ∧
        d.G.IsSimple ∧ ¬ d.G.TreewidthGt d.w ∧
        pG + d.G.encode.length < 2 ^ ws ∧
        pOutHdr + 9 < 2 ^ ws ∧
        hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G + d.r + 256 < 2 ^ ws ∧
        leanShallowSpace (C (d.w + 2)) C' d.w d.G + 3 * d.w + 256 < 2 ^ ws⌝ *
      Assn.list pG d.G.encode *
      Assn.free hp (leanShallowSpace (C (d.w + 2)) C' d.w d.G + d.r) *
      Assn.block pOutHdr 9
  post := fun d args hpEnd =>
    ⨆ (pG : ℕ) (hp : ℕ) (pOutHdr : ℕ)
      (K_orig : ℕ) (rootOut : ℕ) (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ) (out : RcOutTD),
      ⌜args = [d.w, pG, d.G.encode.length, hp, pOutHdr] ∧
        1 ≤ K_orig ∧ K_orig ≤ leanBudget (C (d.w + 2)) C' d.G ∧
        1 ≤ ms ∧ ms ≤ 4 * K_orig ∧ ms ≤ capOut ∧ capOut ≤ 4 * K_orig ∧
        out.outPar.getD rootOut capOut = capOut ∧
        hp ≤ pOutPar ∧ pOutPar + 4 * capOut + capOut * (9 * d.w + 9) ≤ hpEnd ∧
        hpEnd ≤ hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G ∧
        ∃ D_out : RootedTD (Fin ms),
          D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧
          D_out.tree.IsBinary ∧
          D_out.WidthAtMost (9 * d.w + 8) ∧
          D_out.tree.height D_out.tree.root ≤ 24 * Nat.log 2 K_orig + 25 ∧
          (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (9 * d.w + 9) * (18 * K_orig)) ∧
          D_out.tree.root.1 = rootOut ∧
          FlatOutTDMatches D_out out capOut (9 * d.w + 9)⌝ *
      Assn.list pG d.G.encode *
      Assn.block hp (pOutPar - hp) *
      rcOutArraysAssn pOutPar capOut out *
      Assn.block (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))
        (hpEnd - (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))) *
      Assn.free hpEnd d.r *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd]

private lemma reclaim_shallow_prefix {hp hp1 mCap B0 hp5 pOutPar : ℕ}
    (h1 : hp + 8 ≤ hp1)
    (h2 : hp1 + 4 * mCap + mCap * B0 + 2 ≤ hp5)
    (h3 : hp5 ≤ pOutPar) :
    Assn.block hp 8 * Assn.block (hp + 8) (hp1 - (hp + 8)) *
      Assn.block hp1 (4 * mCap + mCap * B0 + 2) *
      Assn.block (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2)
        (hp5 - (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2)) *
      Assn.block hp5 (pOutPar - hp5) =
      Assn.block hp (pOutPar - hp) := by
  have hstep1 : Assn.block hp 8 * Assn.block (hp + 8) (hp1 - (hp + 8)) =
      Assn.block hp (hp1 - hp) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have hstep2 : Assn.block hp (hp1 - hp) * Assn.block hp1 (4 * mCap + mCap * B0 + 2) =
      Assn.block hp (hp1 - hp + (4 * mCap + mCap * B0 + 2)) := by
    have heq : hp1 = hp + (hp1 - hp) := by wr_omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]
  have hstep3 : Assn.block hp (hp1 - hp + (4 * mCap + mCap * B0 + 2)) *
      Assn.block (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2)
        (hp5 - (hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2)) =
      Assn.block hp (hp5 - hp) := by
    have heq : hp1 + mCap + mCap * B0 + mCap + mCap + mCap + 2 =
        hp + (hp1 - hp + (4 * mCap + mCap * B0 + 2)) := by wr_omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]; congr 1; wr_omega
  have hstep4 : Assn.block hp (hp5 - hp) * Assn.block hp5 (pOutPar - hp5) =
      Assn.block hp (pOutPar - hp) := by
    have heq : hp5 = hp + (hp5 - hp) := by wr_omega
    conv_lhs => arg 2; rw [heq]
    rw [← Assn.block_add]; congr 1; wr_omega
  rw [hstep1, hstep2, hstep3, hstep4]

theorem tdLeanToShallow_meets {ws : ℕ} {prog : Program} {f binStageP rcStageP : ℕ}
    {C : ℕ → ℕ} {C' K1 K2 : ℕ}
    (hf : prog.procs[f]? = some (tdLeanToShallow binStageP rcStageP))
    (h1 : Meets ws prog binStageP ((tdLeanBinStageSpec ws C C').withCost fun d _ =>
      K1 * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))))
    (h2 : Meets ws prog rcStageP ((tdLeanRcStageSpec ws).withCost fun d _ =>
      K2 * ((d.B + 1) * (d.B0 + 1)))) :
    Meets ws prog f ((tdLeanToShallowSpec ws C C').withCost fun d _ =>
      (K1 + K2 + 60) * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) := by
  sep_enter d with hsimp htw hpG hpOut hhp hsp_ws
  sep_words
  wr_set B := leanBudget (C (d.w + 2)) C' d.G
  wr_set B0 := 3 * d.w + 3
  have hsp_def : leanShallowSpace (C (d.w + 2)) C' d.w d.G =
      8 + leanBinStageSpace (C (d.w + 2)) C' d.w d.G + leanRcStageSpace B B0 := rfl
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- pMid := hp
  sep_step -- hp0 := hp + 8
  have hcarve0 : leanShallowSpace (C (d.w + 2)) C' d.w d.G + d.r =
      8 + (leanBinStageSpace (C (d.w + 2)) C' d.w d.G + (leanRcStageSpace B B0 + d.r)) := by wr_omega
  rw [hcarve0]
  sep_apply free_split_le hp 8 _
  sep_apply free_le_block_lb hp 8
  sep_step from (⟨d.w, d.G, leanRcStageSpace B B0 + d.r⟩ : LeanBinStageIn)
  have hK_eq : K = D.k := by assumption
  subst hK_eq
  have hDlean : D.IsLean d.G (d.w + 2) := by assumption
  have hD : D.IsTreeDecomposition d.G := hDlean.1
  have hK_le : D.k ≤ B := by assumption
  have hmCap_B : 3 * D.k * B0 ≤ 3 * B * B0 := Nat.mul_le_mul_right B0 (by wr_omega)
  have hcd_def : leanBinStageSpace (C (d.w + 2)) C' d.w d.G =
      8 + (B + (3 * B) * (B0 + 4) + 8) + (12 * B + 16) := rfl
  have h3B_exp : (3 * B) * (B0 + 4) = (3 * B) * B0 + 12 * B := by ring
  have hsp_rc_ws : leanRcStageSpace B B0 + 3 * D.k * B0 + 3 * D.k + 128 < 2 ^ ws := by wr_omega
  sep_step -- B0 := 3 * w + 3
  try subst hB0_1
  sep_step from (⟨d.G, D, dist, stF, hp1, B, B0, d.r⟩ : LeanRcStageIn)
  sep_apply reclaim_shallow_prefix (hp := hp) (hp1 := hp1) (mCap := 3 * D.k) (B0 := B0)
    (hp5 := hp5) (pOutPar := pOutPar) (by wr_omega) (by dsimp only [B0] at *; wr_omega) (by wr_omega)
  sep_step -- return hpEnd
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le pG (le_iSup_of_le hp (le_iSup_of_le pOutHdr (le_iSup_of_le D.k
      (le_iSup_of_le rootOut (le_iSup_of_le ms (le_iSup_of_le capOut
        (le_iSup_of_le pOutPar (le_iSup_of_le out le_rfl))))))))) le_rfl)
  have hK_pos : 1 ≤ D.k := by
    obtain ⟨t⟩ := hD.2.2.1.1.nonempty; exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  have h3B0 : 3 * B0 = 9 * d.w + 9 := by dsimp only [B0]; wr_omega
  have h3B0m1 : 3 * B0 - 1 = 9 * d.w + 8 := by dsimp only [B0]; wr_omega
  have hex_D : ∃ D_out : RootedTD (Fin ms),
      D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧ D_out.tree.IsBinary ∧
      D_out.WidthAtMost (9 * d.w + 8) ∧ D_out.tree.height D_out.tree.root ≤ 24 * Nat.log 2 D.k + 25 ∧
      (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (9 * d.w + 9) * (18 * D.k)) ∧
      D_out.tree.root.1 = rootOut ∧ FlatOutTDMatches D_out out capOut (9 * d.w + 9) := by
    obtain ⟨D_out, ha, hb, hc, hd, hpot, he, hf⟩ := (by assumption : ∃ D_out : RootedTD (Fin ms), _)
    have hlog2 : Nat.log 2 (2 * D.k) ≤ Nat.log 2 D.k + 1 := by
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by wr_omega : 2 ≤ 2 * D.k),
        Nat.mul_div_cancel_left D.k (by decide : 0 < 2)]
    rw [h3B0m1] at hc; rw [h3B0] at hf hpot
    exact ⟨D_out, ha, hb, hc, by wr_omega, hpot, he, hf⟩
  have hpure : [d.w, pG, d.G.encode.length, hp, pOutHdr] = [d.w, pG, d.G.encode.length, hp, pOutHdr] ∧
      1 ≤ D.k ∧ D.k ≤ B ∧ 1 ≤ ms ∧ ms ≤ 4 * D.k ∧ ms ≤ capOut ∧ capOut ≤ 4 * D.k ∧
      out.outPar.getD rootOut capOut = capOut ∧ hp ≤ pOutPar ∧
      pOutPar + 4 * capOut + capOut * (9 * d.w + 9) ≤ hpEnd ∧
      hpEnd ≤ hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G ∧
      (∃ D_out : RootedTD (Fin ms),
        D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧ D_out.tree.IsBinary ∧
        D_out.WidthAtMost (9 * d.w + 8) ∧ D_out.tree.height D_out.tree.root ≤ 24 * Nat.log 2 D.k + 25 ∧
        (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (9 * d.w + 9) * (18 * D.k)) ∧
        D_out.tree.root.1 = rootOut ∧ FlatOutTDMatches D_out out capOut (9 * d.w + 9)) := by
    refine ⟨rfl, hK_pos, hK_le, by assumption, by assumption, by assumption, by assumption,
      by assumption, by wr_omega, ?_, by wr_omega, hex_D⟩
    rwa [← h3B0]
  rw [eq_true hpure, Assn.pure_true, one_mul]
  have hcr : (0 : ℤ) ≤
      ↑((K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4))) - 8 -
      ↑(K1 * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) - 14 -
      ↑(K2 * ((B + 1) * (B0 + 1))) - 8 := by
    have hB01 : B0 + 1 = 3 * d.w + 4 := by wr_omega
    have hsum : K1 * ((B + 1) * (3 * d.w + 4)) + K2 * ((B + 1) * (B0 + 1)) + 60 ≤
        (K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4)) := by
      rw [hB01]
      have h60 : 60 ≤ 60 * ((B + 1) * (3 * d.w + 4)) :=
        Nat.le_mul_of_pos_right 60 (Nat.mul_pos (by wr_omega) (by wr_omega))
      have hdist : (K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4)) =
          K1 * ((B + 1) * (3 * d.w + 4)) + K2 * ((B + 1) * (3 * d.w + 4)) + 60 * ((B + 1) * (3 * d.w + 4)) := by ring
      wr_omega
    have hZ : ((K1 * ((B + 1) * (3 * d.w + 4)) + K2 * ((B + 1) * (B0 + 1)) + 60 : ℕ) : ℤ) ≤
        (((K1 + K2 + 60) * ((B + 1) * (3 * d.w + 4)) : ℕ) : ℤ) := by exact_mod_cast hsum
    dsimp only [B, B0] at hZ ⊢; push_cast at hZ ⊢
    rw [show (3 * (d.w : ℤ) + 3 + 1) = 3 * (d.w : ℤ) + 4 by ring] at hZ ⊢
    wr_linarith
  refine le_trans (le_of_eq (by rw [← h3B0]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))
    (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hcr))

/-- Deterministic Word-RAM module for `tdLeanToShallow` parameterized by the name `leanName` of
`LeanContract.entry`. -/
def leanShallowMod (leanName : String) : Module String :=
  ⟨[
    ("tdWriteHdr8", fun _ => tdWriteHdr8),
    ("tdInitSentinels3", fun i => tdInitSentinels3 (i "fill")),
    ("tdAllocBinArrays", fun i => tdAllocBinArrays (i "tdDecodeBags") (i "tdInitSentinels3") (i "tdWriteHdr8")),
    ("tdLeanCallDecode", fun i => tdLeanCallDecode (i leanName) (i "tdAllocBinArrays")),
    ("tdLeanBfsBin", fun i => tdLeanBfsBin
      (i "tdDupEdges") (i "adjBuild") (i "bfs") (i "tdBinarizeTree") (i "tdWriteHdr8")),
    ("tdLeanBinStage", fun i => tdLeanBinStage (i "tdLeanCallDecode") (i "tdLeanBfsBin")),
    ("tdWriteHdr9", fun _ => tdWriteHdr9),
    ("tdLeanRcPrepA", fun i => tdLeanRcPrepA
      (i "tdRemapSentinel") (i "tdInitRange") (i "copy") (i "fill")),
    ("tdLeanRcPrepB", fun i => tdLeanRcPrepB (i "copy") (i "fill") (i "tdWidenBagRows")),
    ("tdLeanRcPrep", fun i => tdLeanRcPrep (i "tdLeanRcPrepA") (i "tdLeanRcPrepB")),
    ("tdLeanRcRun", fun i => tdLeanRcRun (i "rcShallowLoop") (i "tdWriteHdr9")),
    ("tdLeanRcStage", fun i => tdLeanRcStage (i "tdLeanRcPrep") (i "tdLeanRcRun")),
    ("tdLeanToShallow", fun i => tdLeanToShallow (i "tdLeanBinStage") (i "tdLeanRcStage"))
  ]⟩

theorem leanShallowMod_noRand (leanName : String) : (leanShallowMod leanName).NoRand := by
  unfold leanShallowMod; wram_no_rand

/-- End-to-end linking theorem for `leanShallowMod` with a single program-independent constant:
in every program placing all dependency modules and a `LeanContract` implementation `leanName`,
`"tdLeanToShallow"` meets `tdLeanToShallowSpec ws C C'` in linear time. -/
theorem leanShallowMod_meetsO :
    ∃ Klean : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ}
      {leanName : String} {C : ℕ → ℕ} {C' : ℕ},
      arrayMod.Placed prog idx →
      adjMod.Placed prog idx →
      bfsMod.Placed prog idx →
      tdDecodeBagsMod.Placed prog idx →
      tdDecodeTreeMod.Placed prog idx →
      tdBinarizeMod.Placed prog idx →
      leanInitMod.Placed prog idx →
      shallowTDMod.Placed prog idx →
      shallowDriverMod.Placed prog idx →
      (leanShallowMod leanName).Placed prog idx →
      Meets ws prog (idx leanName) (leanSpec ws C C') →
      Meets ws prog (idx "tdLeanToShallow")
        ((tdLeanToShallowSpec ws C C').withCost fun d _ =>
          Klean * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) := by
  refine ⟨((1 + kTdDecodeBags + 9 * kUnifFill + 260) +
      (90 + 3 * 120 + 3 * 100 + 3 * kTdBinarizeTree + 250) + 60) +
    (6 * 60 + 4 * 35 + 6 * kUnifCopy + 16 * kUnifFill + 2 * kTdWidenBagRows +
      2 * kRcShallowLoop + 860) + 60,
    fun {ws prog idx leanName C C'} ha hadj hbfs hdb hdt hbin hli hs hsd hls hlean => ?_⟩
  have hp_top := hls "tdLeanToShallow" (fun i => tdLeanToShallow (i "tdLeanBinStage")
    (i "tdLeanRcStage")) (by first | mem_step | simp [leanShallowMod])
  by_cases hw : 1 < 2 ^ ws
  · have hcopy := copy_meets_unif (ws := ws) ha
    have hfill := fill_meets_unif (ws := ws) ha
    have hadjM := adjBuild_meets_unif (ws := ws) hw ha hadj
    have hbfsM := bfs_meets_unif (ws := ws) hbfs
    have hdecM := tdDecodeBags_meets_unif (ws := ws) ha hdb
    have hdupM : Meets ws prog (idx "tdDupEdges")
        ((tdDupEdgesSpec ws).withCost fun es _ => 90 * (es.length + 1)) :=
      (tdDupEdges_meets (hdt "tdDupEdges" (fun _ => tdDupEdges)
        (by first | mem_step | simp [tdDecodeTreeMod]))).withCost_mono fun es _ => by wr_omega
    have hbinM := tdBinarizeTree_meets_unif (ws := ws) ha hdt hbin
    have hremM : Meets ws prog (idx "tdRemapSentinel")
        ((tdRemapSentinelSpec ws).withCost fun (m, _, _) _ => 60 * (m + 1)) :=
      (tdRemapSentinel_meets (hli "tdRemapSentinel" (fun _ => tdRemapSentinel)
        (by first | mem_step | simp [leanInitMod]))).withCost_mono fun (m, _, _) _ => by dsimp only; wr_omega
    have hrgM : Meets ws prog (idx "tdInitRange")
        ((tdInitRangeSpec ws).withCost fun m _ => 35 * (m + 1)) :=
      (tdInitRange_meets (hli "tdInitRange" (fun _ => tdInitRange)
        (by first | mem_step | simp [leanInitMod]))).withCost_mono fun m _ => by wr_omega
    have hwidM : Meets ws prog (idx "tdWidenBagRows")
        ((tdWidenBagRowsSpec ws).withCost fun (m, B0, _) _ => kTdWidenBagRows * (m * (B0 + 1) + 1)) :=
      tdWidenBagRows_meets (hli "tdWidenBagRows" (fun i => tdWidenBagRows (i "copy"))
        (by first | mem_step | simp [leanInitMod])) hcopy
    have hrcM := rcShallowLoop_meets_unif (ws := ws) ha hs hsd
    have hw8 := tdWriteHdr8_meets (ws := ws)
      (hls "tdWriteHdr8" (fun _ => tdWriteHdr8) (by first | mem_step | simp [leanShallowMod]))
    have hs3 := tdInitSentinels3_meets
      (hls "tdInitSentinels3" (fun i => tdInitSentinels3 (i "fill")) (by first | mem_step | simp [leanShallowMod])) hfill
    have hall := tdAllocBinArrays_meets
      (hls "tdAllocBinArrays" (fun i => tdAllocBinArrays (i "tdDecodeBags") (i "tdInitSentinels3")
        (i "tdWriteHdr8")) (by first | mem_step | simp [leanShallowMod])) hdecM hs3 hw8
    have hcd := tdLeanCallDecode_meets
      (hls "tdLeanCallDecode" (fun i => tdLeanCallDecode (i leanName) (i "tdAllocBinArrays"))
        (by first | mem_step | simp [leanShallowMod])) hlean hall
    have hbb := tdLeanBfsBin_meets
      (hls "tdLeanBfsBin" (fun i => tdLeanBfsBin (i "tdDupEdges") (i "adjBuild") (i "bfs")
        (i "tdBinarizeTree") (i "tdWriteHdr8")) (by first | mem_step | simp [leanShallowMod]))
      hdupM hadjM hbfsM hbinM hw8
    have hbs := tdLeanBinStage_meets
      (hls "tdLeanBinStage" (fun i => tdLeanBinStage (i "tdLeanCallDecode") (i "tdLeanBfsBin"))
        (by first | mem_step | simp [leanShallowMod])) hcd hbb
    have hw9 := tdWriteHdr9_meets (ws := ws)
      (hls "tdWriteHdr9" (fun _ => tdWriteHdr9) (by first | mem_step | simp [leanShallowMod]))
    have hpA := tdLeanRcPrepA_meets
      (hls "tdLeanRcPrepA" (fun i => tdLeanRcPrepA (i "tdRemapSentinel") (i "tdInitRange")
        (i "copy") (i "fill")) (by first | mem_step | simp [leanShallowMod])) hremM hrgM hcopy hfill
    have hpB := tdLeanRcPrepB_meets
      (hls "tdLeanRcPrepB" (fun i => tdLeanRcPrepB (i "copy") (i "fill") (i "tdWidenBagRows"))
        (by first | mem_step | simp [leanShallowMod])) hcopy hfill hwidM
    have hpP := tdLeanRcPrep_meets
      (hls "tdLeanRcPrep" (fun i => tdLeanRcPrep (i "tdLeanRcPrepA") (i "tdLeanRcPrepB"))
        (by first | mem_step | simp [leanShallowMod])) hpA hpB
    have hrun := tdLeanRcRun_meets
      (hls "tdLeanRcRun" (fun i => tdLeanRcRun (i "rcShallowLoop") (i "tdWriteHdr9"))
        (by first | mem_step | simp [leanShallowMod])) hrcM hw9
    have hrcS := tdLeanRcStage_meets
      (hls "tdLeanRcStage" (fun i => tdLeanRcStage (i "tdLeanRcPrep") (i "tdLeanRcRun"))
        (by first | mem_step | simp [leanShallowMod])) hpP hrun
    exact tdLeanToShallow_meets hp_top hbs hrcS
  · -- Vacuous case (`ws = 0`, where `pOutHdr + 9 < 2 ^ ws = 1` is impossible).
    refine ⟨_, hp_top, fun d args st ω h hf c hpre => ?_⟩
    exfalso
    rcases hpre with ⟨_, hrest, _, _, _, _, _, _, hspec⟩
    rcases hspec with ⟨hpre1, _, _, _, _, _, _, hpre1', _⟩
    simp only [tdLeanToShallowSpec, Assn.iSup_apply] at hpre1'
    obtain ⟨_, _, pOutHdr, hprod⟩ := hpre1'
    rcases hprod with ⟨hL, _, _, _, _, _, _, hL', _⟩
    rcases hL' with ⟨hL1, _, _, _, _, _, _, hL1', _⟩
    rcases hL1' with ⟨hL2, _, _, _, _, _, _, hpure, _⟩
    have h9 : pOutHdr + 9 < 2 ^ ws := (Assn.pure_apply.mp hpure).1.2.2.2.2.1
    wr_omega

end LeanToShallowTop

end MinorDecomp.Dyn
