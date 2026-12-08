module

public import MinorDecomp.Dyn.WramRefineGraftComp2b
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b-2 Outer Component-Tree Builder (`WramRefineGraftComp2c`)

Verifies the outer Phase 2b-2 procedures that build every component tree `T_C` and record its
local root and height-weight `(unitRoot[cid], unitWeight[cid])`:

1. `refGraftBuildUnbComp` (`refGraftBuildUnbComp_meets`): processes one unblocked component `cid`
   via Pass A (`refGraftMarkCompNodes`), Pass B (`refGraftBuildOneCompTree`), Pass C
   (`refGraftUnmarkCompNodes`), and records `unitRoot[cid] := mX + lastE`,
   `unitWeight[cid] := height[cnNode[lastE]]`.
2. `refGraftBuildOneComp` (`refGraftBuildOneComp_meets`): dispatches on `isUnb[cid] == 1` to
   `refGraftBuildUnbComp` or records an empty blockage unit `(S_base + bIdx, height[blk[bIdx]])`.
3. `refGraftBuildCompTreesPass` (`refGraftBuildCompTreesPass_meets`): iterates
   `cid = 0 .. numComps - 1`, calling `refGraftBuildOneComp`, in time
   `O(∑_{cid < numComps} compCount[cid] * (B² + 1) + numComps + 1)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

/-! ## Section 1: Bundled Outer Read-Only Assertion & Pure Models -/

section OuterCompModels

/-- Bundled read-only assertion for the `(cnNode, cnNext)` chain arrays. -/
irreducible_def RefGraftChainAssn (ctx : RefGraftCompCtx) (cnNode cnNext : List ℕ) : Assn :=
  Assn.list ctx.pCnNode cnNode * Assn.list ctx.pCnNext cnNext

/-- Bundled mutable assertion for the `(unitRoot, unitWeight)` output arrays. -/
irreducible_def RefGraftUnitAssn (pUnitRoot pUnitWeight : ℕ) (uRoot uWt : List ℕ) : Assn :=
  Assn.list pUnitRoot uRoot * Assn.list pUnitWeight uWt

/-- Bundled read-only assertion for `(compHead, compCount)`. -/
irreducible_def RefGraftUnbHeadAssn (ctx : RefGraftCompCtx) (compHead compCount : List ℕ) : Assn :=
  Assn.list ctx.pCompHead compHead * Assn.list ctx.pCompCount compCount

/-- Bundled read-only assertion for `(blkOfCid, blk)`. -/
irreducible_def RefGraftBlkIdxAssn (ctx : RefGraftCompCtx) (blkOfCid blk : List ℕ) : Assn :=
  Assn.list ctx.pBlkOfCid blkOfCid * Assn.list ctx.pBlk blk

/-- Bundled read-only assertion for the 6 outer arrays read by `refGraftBuildOneComp`. -/
irreducible_def RefGraftOuterROAssn (ctx : RefGraftCompCtx)
    (height isUnb blkOfCid blk compHead compCount : List ℕ) : Assn :=
  Assn.list ctx.pHeight height * Assn.list ctx.pIsUnb isUnb *
  Assn.list ctx.pBlkOfCid blkOfCid * Assn.list ctx.pBlk blk *
  Assn.list ctx.pCompHead compHead * Assn.list ctx.pCompCount compCount

lemma RefGraftOuterROAssn_split (ctx : RefGraftCompCtx)
    (height isUnb blkOfCid blk compHead compCount : List ℕ) :
    RefGraftOuterROAssn ctx height isUnb blkOfCid blk compHead compCount =
    Assn.list ctx.pHeight height * Assn.list ctx.pIsUnb isUnb *
    RefGraftBlkIdxAssn ctx blkOfCid blk * RefGraftUnbHeadAssn ctx compHead compCount := by
  rw [RefGraftOuterROAssn_def, RefGraftBlkIdxAssn_def, RefGraftUnbHeadAssn_def]; ac_rfl

/-- Pure state carried across the outer component loop: `(inF, st, unitRoot, unitWeight)`. -/
abbrev RefGraftOuterState := List ℕ × RefGraftLocState × List ℕ × List ℕ

/-- Pure unblocked-component step model for `refGraftBuildUnbComp`. -/
def refGraftBuildUnbCompModel (cap mX S_base localCap B numV cid : ℕ)
    (cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
     compHead compCount : List ℕ)
    (os : RefGraftOuterState) : RefGraftOuterState :=
  let head := compHead.getD cid 0
  let cnt := compCount.getD cid 0
  let inF1 := refGraftMarkCNModel cnNode cnNext mX head cnt os.1
  let res := refGraftBuildOneTreeModel cap mX S_base localCap B numV head cid
    cnNode cnNext leftL rightL bagLen bagFlat inX inF1 inBlk mapV compId ifaceLen ifaceFlat cnt 0 os.2.1
  let inF2 := refGraftUnmarkCNModel cnNode cnNext head cnt inF1
  let lastT := cnNode.getD res.1 0
  let hVal := height.getD lastT 0
  (inF2, res.2, os.2.2.1.set cid (mX + res.1), os.2.2.2.set cid hVal)

/-- Pure single-component step model for `refGraftBuildOneComp`. -/
def refGraftBuildOneCompModel (cap mX S_base localCap B numV cid : ℕ)
    (cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
     isUnb blkOfCid blk compHead compCount : List ℕ)
    (os : RefGraftOuterState) : RefGraftOuterState :=
  if isUnb.getD cid 0 == 1 then
    refGraftBuildUnbCompModel cap mX S_base localCap B numV cid
      cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
      compHead compCount os
  else
    let bIdx := blkOfCid.getD cid 0
    let b := blk.getD bIdx 0
    let hVal := height.getD b 0
    (os.1, os.2.1, os.2.2.1.set cid (S_base + bIdx), os.2.2.2.set cid hVal)

/-- Pure outer loop model iterating `cid = 0 .. k - 1`. -/
def refGraftBuildCompTreesModel (cap mX S_base localCap B numV : ℕ)
    (cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
     isUnb blkOfCid blk compHead compCount : List ℕ) :
    ℕ → RefGraftOuterState → RefGraftOuterState
  | 0, os => os
  | k + 1, os =>
    let os' := refGraftBuildCompTreesModel cap mX S_base localCap B numV
      cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
      isUnb blkOfCid blk compHead compCount k os
    refGraftBuildOneCompModel cap mX S_base localCap B numV k
      cnNode cnNext leftL rightL bagLen bagFlat height inX inBlk mapV compId ifaceLen ifaceFlat
      isUnb blkOfCid blk compHead compCount os'

/-- Validity predicate for one unblocked component `cid` in `refGraftBuildUnbComp`. -/
irreducible_def RefGraftUnbCompValid (cap mX S_base localCap B numV maxNodes numComps cid : ℕ)
    (cnNode cnNext leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
     compHead compCount : List ℕ)
    (os : RefGraftOuterState) : Prop :=
  let head := compHead.getD cid 0
  let cnt := compCount.getD cid 0
  let inF1 := refGraftMarkCNModel cnNode cnNext mX head cnt os.1
  let res := refGraftBuildOneTreeModel cap mX S_base localCap B numV head cid
    cnNode cnNext leftL rightL bagLen bagFlat inX inF1 inBlk mapV compId ifaceLen ifaceFlat cnt 0 os.2.1
  cid < numComps ∧ os.1.length = cap ∧ os.2.2.1.length = numComps ∧ os.2.2.2.length = numComps ∧
  0 < cnt ∧
  (∀ k < cnt, refGraftChainAt cnNext head k < maxNodes ∧
    cnNode.getD (refGraftChainAt cnNext head k) 0 < cap) ∧
  (∀ k < cnt,
    let r := refGraftBuildOneTreeModel cap mX S_base localCap B numV head cid
      cnNode cnNext leftL rightL bagLen bagFlat inX inF1 inBlk mapV compId ifaceLen ifaceFlat k 0 os.2.1
    RefGraftOneNodeValid cap mX S_base localCap B numV maxNodes numComps
      (refGraftChainAt cnNext head k) cid cnNode leftL rightL bagLen bagFlat inX inF1 inBlk mapV compId
      ifaceLen ifaceFlat r.2) ∧
  res.1 < maxNodes ∧ cnNode.getD res.1 0 < cap ∧ mX + res.1 < localCap

/-- Validity predicate for a single component `cid` in `refGraftBuildOneComp`. -/
irreducible_def RefGraftOneCompValid (cap mX S_base localCap B numV maxNodes numComps cid : ℕ)
    (cnNode cnNext leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
     isUnb blkOfCid blk compHead compCount : List ℕ)
    (os : RefGraftOuterState) : Prop :=
  cid < numComps ∧
  os.1.length = cap ∧ os.2.2.1.length = numComps ∧ os.2.2.2.length = numComps ∧
  (isUnb.getD cid 0 = 1 →
    RefGraftUnbCompValid cap mX S_base localCap B numV maxNodes numComps cid
      cnNode cnNext leftL rightL bagLen bagFlat inX inBlk mapV compId ifaceLen ifaceFlat
      compHead compCount os) ∧
  (isUnb.getD cid 0 ≠ 1 →
    let bIdx := blkOfCid.getD cid 0
    bIdx < blk.length ∧ blk.getD bIdx 0 < cap ∧ S_base + bIdx < localCap)

end OuterCompModels

/-! ## Section 2: Unblocked-Component Builder (`refGraftBuildUnbComp`) -/

section RefGraftUnbComp

wram_def refGraftBuildUnbComp (markP oneTreeP unmarkP : ℕ)
    (cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag, pUnitRoot, pUnitWeight) {
  mX := mem[pCtx + 1]
  pHeight := mem[pCtx + 10]
  pCnNode := mem[pCtx + 15]
  pCnNext := mem[pCtx + 16]
  pCompHead := mem[pCtx + 20]
  pCompCount := mem[pCtx + 21]
  head := mem[pCompHead + cid]
  cnt := mem[pCompCount + cid]
  _r1 := markP(head, cnt, mX, pCnNode, pCnNext, pInF)
  lastE := oneTreeP(head, cnt, cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag)
  _r2 := unmarkP(head, cnt, pCnNode, pCnNext, pInF)
  lastT := mem[pCnNode + lastE]
  hVal := mem[pHeight + lastT]
  mem[pUnitRoot + cid] := mX + lastE
  mem[pUnitWeight + cid] := hVal
  return 0
}

structure RefGraftBuildUnbCompIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  numComps : ℕ
  cid : ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  height : List ℕ
  inX : List ℕ
  inBlk : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  compHead : List ℕ
  compCount : List ℕ
  os : RefGraftOuterState

def refGraftBuildUnbCompSpec (ws : ℕ) : Spec RefGraftBuildUnbCompIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      ⌜args = [d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
               pUnitRoot, pUnitWeight] ∧
        d.cnNode.length = d.maxNodes ∧ d.cnNext.length = d.maxNodes ∧
        d.leftL.length = d.ctx.cap ∧ d.rightL.length = d.ctx.cap ∧
        d.bagLen.length = d.ctx.cap ∧ d.bagFlat.length = d.ctx.cap * d.ctx.B ∧
        d.height.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.mapV.length = d.inX.length ∧
        d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.ctx.B ∧
        d.compHead.length = d.numComps ∧ d.compCount.length = d.numComps ∧
        RefGraftUnbCompValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
          d.maxNodes d.numComps d.cid
          d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
          d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.numComps * d.ctx.B + d.ctx.cap + d.ctx.localCap + d.maxNodes +
          d.compCount.getD d.cid 0 + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * RefGraftChainAssn d.ctx d.cnNode d.cnNext *
      Assn.list pInF d.os.1 *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.os.2.1 *
      Assn.list d.ctx.pHeight d.height * RefGraftUnbHeadAssn d.ctx d.compHead d.compCount *
      RefGraftUnitAssn pUnitRoot pUnitWeight d.os.2.2.1 d.os.2.2.2
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      let r := refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os
      ⌜args = [d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
               pUnitRoot, pUnitWeight] ∧ o = 0⌝ *
      Assn.list pCtx d.ctx.toList * RefGraftChainAssn d.ctx d.cnNode d.cnNext *
      Assn.list pInF r.1 *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag r.2.1 *
      Assn.list d.ctx.pHeight d.height * RefGraftUnbHeadAssn d.ctx d.compHead d.compCount *
      RefGraftUnitAssn pUnitRoot pUnitWeight r.2.2.1 r.2.2.2

set_option maxHeartbeats 800000 in
theorem refGraftBuildUnbComp_meets {ws : ℕ} {prog : Program} {f markP oneTreeP unmarkP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildUnbComp markP oneTreeP unmarkP))
    (hmark : Meets ws prog markP ((refGraftMarkCNSpec ws).withCost fun d _ => 55 * d.cnt + 30))
    (htree : Meets ws prog oneTreeP ((refGraftBuildOneTreeSpec ws).withCost fun d _ =>
      d.cnt * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 860) + 35))
    (hunmark : Meets ws prog unmarkP ((refGraftUnmarkCNSpec ws).withCost fun d _ => 50 * d.cnt + 30)) :
    Meets ws prog f ((refGraftBuildUnbCompSpec ws).withCost fun d _ =>
      d.compCount.getD d.cid 0 * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) + 240) := by
  sep_enter d with hcnL hnxL hLL hRL hblL hbfL hhL hBL hML hIL hIFL hchL hccL hvalid hws
  sep_apply (RefGraftChainAssn_def d.ctx d.cnNode d.cnNext)
  sep_apply (RefGraftUnbHeadAssn_def d.ctx d.compHead d.compCount)
  sep_apply (RefGraftUnitAssn_def pUnitRoot pUnitWeight d.os.2.2.1 d.os.2.2.2)
  sep_words
  wr_set headVal := d.compHead.getD d.cid 0
  wr_set cntVal := d.compCount.getD d.cid 0
  rw [RefGraftUnbCompValid_def] at hvalid
  rcases hvalid with ⟨hcid_lt, hinFL, huRL, huWL, hcnt_pos, hchain, hvalAll, hlastE_lt, hlastT_lt, hroot_lt⟩
  obtain ⟨inF1, hinF1_def⟩ : ∃ v, v = refGraftMarkCNModel d.cnNode d.cnNext d.ctx.mX headVal cntVal d.os.1 :=
    ⟨_, rfl⟩
  obtain ⟨res, hres_def⟩ : ∃ v, v = refGraftBuildOneTreeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap
      d.ctx.B d.ctx.numV headVal d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX inF1
      d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat cntVal 0 d.os.2.1 := ⟨_, rfl⟩
  obtain ⟨inF2, hinF2_def⟩ : ∃ v, v = refGraftUnmarkCNModel d.cnNode d.cnNext headVal cntVal inF1 :=
    ⟨_, rfl⟩
  have hinF1_len : inF1.length = d.ctx.cap := by rw [hinF1_def, refGraftMarkCNModel_length, hinFL]
  rw [← hinF1_def] at hvalAll hlastE_lt hlastT_lt hroot_lt
  rw [← hres_def] at hlastE_lt hlastT_lt hroot_lt
  have hvalAll_box : True → (∀ k < cntVal,
      let r := refGraftBuildOneTreeModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        headVal d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX inF1 d.inBlk d.mapV
        d.compId d.ifaceLen d.ifaceFlat k 0 d.os.2.1
      RefGraftOneNodeValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.maxNodes d.numComps (refGraftChainAt d.cnNext headVal k) d.cid
        d.cnNode d.leftL d.rightL d.bagLen d.bagFlat d.inX inF1 d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat r.2) := fun _ => hvalAll
  clear hvalAll
  have hhead_get : d.compHead[d.cid]'(by wr_omega) = headVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hcnt_get : d.compCount[d.cid]'(by wr_omega) = cntVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  wr_set lastTVal := d.cnNode.getD res.1 0
  have hlastT_get : d.cnNode[res.1]'(by wr_omega) = lastTVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  wr_set hValV := d.height.getD lastTVal 0
  have hhVal_get : d.height[lastTVal]'(by wr_omega) = hValV := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := by
    have hw : d.ctx.toList ≠ [] → pCtx + d.ctx.toList.length ≤ 2 ^ ws := by assumption
    have := hw (by simp [RefGraftCompCtx.toList]); wr_omega
  have hpCH_c : d.ctx.pCompHead + d.cid < 2 ^ ws := by
    have hw : d.compHead ≠ [] → d.ctx.pCompHead + d.compHead.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpCC_c : d.ctx.pCompCount + d.cid < 2 ^ ws := by
    have hw : d.compCount ≠ [] → d.ctx.pCompCount + d.compCount.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpCn_e : d.ctx.pCnNode + res.1 < 2 ^ ws := by
    have hw : d.cnNode ≠ [] → d.ctx.pCnNode + d.cnNode.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpH_t : d.ctx.pHeight + lastTVal < 2 ^ ws := by
    have hw : d.height ≠ [] → d.ctx.pHeight + d.height.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpUR_c : pUnitRoot + d.cid < 2 ^ ws := by
    have hw : d.os.2.2.1 ≠ [] → pUnitRoot + d.os.2.2.1.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpUW_c : pUnitWeight + d.cid < 2 ^ ws := by
    have hw : d.os.2.2.2 ≠ [] → pUnitWeight + d.os.2.2.2.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hroot_ws : d.ctx.mX + res.1 < 2 ^ ws := by wr_omega
  sep_step -- mX := mem[pCtx + 1]
  have hmX1 : mX = d.ctx.mX := hmX; subst hmX1
  sep_step -- pHeight := mem[pCtx + 10]
  have hpH1 : pHeight = d.ctx.pHeight := hpHeight; subst hpH1
  sep_step -- pCnNode := mem[pCtx + 15]
  have hpCn1 : pCnNode = d.ctx.pCnNode := hpCnNode; subst hpCn1
  sep_step -- pCnNext := mem[pCtx + 16]
  have hpNx1 : pCnNext = d.ctx.pCnNext := hpCnNext; subst hpNx1
  sep_step -- pCompHead := mem[pCtx + 20]
  have hpCH1 : pCompHead = d.ctx.pCompHead := hpCompHead; subst hpCH1
  sep_step -- pCompCount := mem[pCtx + 21]
  have hpCC1 : pCompCount = d.ctx.pCompCount := hpCompCount; subst hpCC1
  sep_step -- head := mem[pCompHead + cid]
  have hh1 : head = headVal := hhead.trans hhead_get; subst hh1
  sep_step -- cnt := mem[pCompCount + cid]
  have hc1 : cnt = cntVal := hcnt.trans hcnt_get; subst hc1
  sep_step from (RefGraftMarkCNIn.mk headVal cntVal d.ctx.mX d.cnNode d.cnNext d.os.1)
  rw [← hinF1_def]
  have hvalAll := hvalAll_box trivial
  sep_step from (RefGraftBuildOneTreeIn.mk d.ctx d.maxNodes d.numComps headVal cntVal d.cid
    d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX inF1 d.inBlk d.mapV d.compId
    d.ifaceLen d.ifaceFlat d.os.2.1)
  clear hvalAll
  rw [← hres_def] at hlastE ⊢
  subst hlastE
  sep_step from (RefGraftUnmarkCNIn.mk headVal cntVal d.cnNode d.cnNext inF1)
  rw [← hinF2_def]
  sep_step -- lastT := mem[pCnNode + lastE]
  have hlt1 : lastT = lastTVal := hlastT.trans hlastT_get; subst hlt1
  sep_step -- hVal := mem[pHeight + lastT]
  have hhv1 : hVal = hValV := hhVal.trans hhVal_get; subst hhv1
  sep_step -- mem[pUnitRoot + cid] := mX + lastE
  sep_step -- mem[pUnitWeight + cid] := hVal
  have hmod : refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os =
      (inF2, res.2, d.os.2.2.1.set d.cid (d.ctx.mX + res.1), d.os.2.2.2.set d.cid hValV) := by
    unfold refGraftBuildUnbCompModel; dsimp only; rw [← hinF1_def, ← hres_def, ← hinF2_def]
  have hm1 : inF2 = (refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os).1 := by rw [hmod]
  have hm2 : res.2 = (refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os).2.1 := by rw [hmod]
  have hm3 : d.os.2.2.1.set d.cid (d.ctx.mX + res.1) =
      (refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os).2.2.1 := by rw [hmod]
  have hm4 : d.os.2.2.2.set d.cid hValV =
      (refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os).2.2.2 := by rw [hmod]
  rw [hm1, hm2, hm3, hm4]
  sep_apply (RefGraftChainAssn_def d.ctx d.cnNode d.cnNext).symm
  sep_apply (RefGraftUnbHeadAssn_def d.ctx d.compHead d.compCount).symm
  sep_apply (RefGraftUnitAssn_def pUnitRoot pUnitWeight
    (refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os).2.2.1
    (refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
      d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os).2.2.2).symm
  sep_step -- return 0
  · intro k hk; obtain ⟨h1, h2⟩ := hchain k hk; exact ⟨by rw [hcnL]; exact h1, by rw [hinF1_len]; exact h2⟩
  · intro k hk; obtain ⟨h1, h2⟩ := hchain k hk; exact ⟨by rw [hcnL]; exact h1, by rw [hinFL]; exact h2⟩

end RefGraftUnbComp

/-! ## Section 3: Empty-Blockage Helper (`refGraftBuildBlkComp`) & Dispatcher (`refGraftBuildOneComp`) -/

section RefGraftOneComp

wram_def refGraftBuildBlkComp (cid, pCtx, pUnitRoot, pUnitWeight) {
  S_base := mem[pCtx + 2]
  pHeight := mem[pCtx + 10]
  pBlkOfCid := mem[pCtx + 18]
  pBlk := mem[pCtx + 19]
  bIdx := mem[pBlkOfCid + cid]
  b := mem[pBlk + bIdx]
  hVal := mem[pHeight + b]
  mem[pUnitRoot + cid] := S_base + bIdx
  mem[pUnitWeight + cid] := hVal
  return 0
}

structure RefGraftBuildBlkCompIn where
  ctx : RefGraftCompCtx
  numComps : ℕ
  cid : ℕ
  height : List ℕ
  blkOfCid : List ℕ
  blk : List ℕ
  uRoot0 : List ℕ
  uWt0 : List ℕ

def refGraftBuildBlkCompSpec (ws : ℕ) : Spec RefGraftBuildBlkCompIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      ⌜args = [d.cid, pCtx, pUnitRoot, pUnitWeight] ∧
        d.cid < d.numComps ∧ d.height.length = d.ctx.cap ∧ d.blkOfCid.length = d.numComps ∧
        d.uRoot0.length = d.numComps ∧ d.uWt0.length = d.numComps ∧
        d.blkOfCid.getD d.cid 0 < d.blk.length ∧
        d.blk.getD (d.blkOfCid.getD d.cid 0) 0 < d.ctx.cap ∧
        d.ctx.S_base + d.blkOfCid.getD d.cid 0 < d.ctx.localCap ∧
        d.ctx.localCap + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pHeight d.height *
      RefGraftBlkIdxAssn d.ctx d.blkOfCid d.blk *
      RefGraftUnitAssn pUnitRoot pUnitWeight d.uRoot0 d.uWt0
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      let bIdx := d.blkOfCid.getD d.cid 0
      let b := d.blk.getD bIdx 0
      let hVal := d.height.getD b 0
      ⌜args = [d.cid, pCtx, pUnitRoot, pUnitWeight] ∧ o = 0⌝ *
      Assn.list pCtx d.ctx.toList * Assn.list d.ctx.pHeight d.height *
      RefGraftBlkIdxAssn d.ctx d.blkOfCid d.blk *
      RefGraftUnitAssn pUnitRoot pUnitWeight (d.uRoot0.set d.cid (d.ctx.S_base + bIdx))
        (d.uWt0.set d.cid hVal)

set_option maxHeartbeats 400000 in
theorem refGraftBuildBlkComp_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBuildBlkComp) :
    Meets ws prog f ((refGraftBuildBlkCompSpec ws).withCost fun _ _ => 100) := by
  sep_enter d with hcid_lt hhL hboL huRL huWL hbIdx_lt hb_lt hSroot_lt hws
  sep_apply (RefGraftBlkIdxAssn_def d.ctx d.blkOfCid d.blk)
  sep_apply (RefGraftUnitAssn_def pUnitRoot pUnitWeight d.uRoot0 d.uWt0)
  sep_words
  wr_set bIdxVal := d.blkOfCid.getD d.cid 0
  have hbIdx_get : d.blkOfCid[d.cid]'(by wr_omega) = bIdxVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  wr_set bVal := d.blk.getD bIdxVal 0
  have hb_get : d.blk[bIdxVal]'(by wr_omega) = bVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  wr_set hValV := d.height.getD bVal 0
  have hhVal_get : d.height[bVal]'(by wr_omega) = hValV := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := by
    have hw : d.ctx.toList ≠ [] → pCtx + d.ctx.toList.length ≤ 2 ^ ws := by assumption
    have := hw (by simp [RefGraftCompCtx.toList]); wr_omega
  have hpBo_c : d.ctx.pBlkOfCid + d.cid < 2 ^ ws := by
    have hw : d.blkOfCid ≠ [] → d.ctx.pBlkOfCid + d.blkOfCid.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBlk_b : d.ctx.pBlk + bIdxVal < 2 ^ ws := by
    have hw : d.blk ≠ [] → d.ctx.pBlk + d.blk.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpH_b : d.ctx.pHeight + bVal < 2 ^ ws := by
    have hw : d.height ≠ [] → d.ctx.pHeight + d.height.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpUR_c : pUnitRoot + d.cid < 2 ^ ws := by
    have hw : d.uRoot0 ≠ [] → pUnitRoot + d.uRoot0.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpUW_c : pUnitWeight + d.cid < 2 ^ ws := by
    have hw : d.uWt0 ≠ [] → pUnitWeight + d.uWt0.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hSroot_ws : d.ctx.S_base + bIdxVal < 2 ^ ws := by wr_omega
  sep_step -- S_base := mem[pCtx + 2]
  have hSb1 : S_base = d.ctx.S_base := hS_base; subst hSb1
  sep_step -- pHeight := mem[pCtx + 10]
  have hpH1 : pHeight = d.ctx.pHeight := hpHeight; subst hpH1
  sep_step -- pBlkOfCid := mem[pCtx + 18]
  have hpBo1 : pBlkOfCid = d.ctx.pBlkOfCid := hpBlkOfCid; subst hpBo1
  sep_step -- pBlk := mem[pCtx + 19]
  have hpBl1 : pBlk = d.ctx.pBlk := hpBlk; subst hpBl1
  sep_step -- bIdx := mem[pBlkOfCid + cid]
  have hbi1 : bIdx = bIdxVal := hbIdx.trans hbIdx_get; subst hbi1
  sep_step -- b := mem[pBlk + bIdx]
  have hb1 : b = bVal := hb.trans hb_get; subst hb1
  sep_step -- hVal := mem[pHeight + b]
  have hhv1 : hVal = hValV := hhVal.trans hhVal_get; subst hhv1
  sep_step -- mem[pUnitRoot + cid] := S_base + bIdx
  sep_step -- mem[pUnitWeight + cid] := hVal
  sep_apply (RefGraftBlkIdxAssn_def d.ctx d.blkOfCid d.blk).symm
  sep_apply (RefGraftUnitAssn_def pUnitRoot pUnitWeight
    (d.uRoot0.set d.cid (d.ctx.S_base + bIdxVal)) (d.uWt0.set d.cid hValV)).symm
  sep_step -- return 0

wram_def refGraftBuildOneComp (unbCompP blkCompP : ℕ)
    (cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag, pUnitRoot, pUnitWeight) {
  pIsUnb := mem[pCtx + 17]
  unb := mem[pIsUnb + cid]
  if unb == 1 {
    _r := unbCompP(cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
                   pUnitRoot, pUnitWeight)
  } else {
    _r := blkCompP(cid, pCtx, pUnitRoot, pUnitWeight)
  }
  return 0
}

structure RefGraftBuildOneCompIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  numComps : ℕ
  cid : ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  height : List ℕ
  inX : List ℕ
  inBlk : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  isUnb : List ℕ
  blkOfCid : List ℕ
  blk : List ℕ
  compHead : List ℕ
  compCount : List ℕ
  os : RefGraftOuterState

def refGraftBuildOneCompSpec (ws : ℕ) : Spec RefGraftBuildOneCompIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      ⌜args = [d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
               pUnitRoot, pUnitWeight] ∧
        d.cnNode.length = d.maxNodes ∧ d.cnNext.length = d.maxNodes ∧
        d.leftL.length = d.ctx.cap ∧ d.rightL.length = d.ctx.cap ∧
        d.bagLen.length = d.ctx.cap ∧ d.bagFlat.length = d.ctx.cap * d.ctx.B ∧
        d.height.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.mapV.length = d.inX.length ∧
        d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.ctx.B ∧
        d.isUnb.length = d.numComps ∧ d.blkOfCid.length = d.numComps ∧
        d.compHead.length = d.numComps ∧ d.compCount.length = d.numComps ∧
        RefGraftOneCompValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
          d.maxNodes d.numComps d.cid
          d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
          d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.numComps * d.ctx.B + d.ctx.cap + d.ctx.localCap + d.maxNodes +
          d.compCount.getD d.cid 0 + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * RefGraftChainAssn d.ctx d.cnNode d.cnNext *
      Assn.list pInF d.os.1 *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.os.2.1 *
      RefGraftOuterROAssn d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount *
      RefGraftUnitAssn pUnitRoot pUnitWeight d.os.2.2.1 d.os.2.2.2
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      let r := refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os
      ⌜args = [d.cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
               pUnitRoot, pUnitWeight] ∧ o = 0⌝ *
      Assn.list pCtx d.ctx.toList * RefGraftChainAssn d.ctx d.cnNode d.cnNext *
      Assn.list pInF r.1 *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag r.2.1 *
      RefGraftOuterROAssn d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount *
      RefGraftUnitAssn pUnitRoot pUnitWeight r.2.2.1 r.2.2.2

set_option maxHeartbeats 600000 in
theorem refGraftBuildOneComp_meets {ws : ℕ} {prog : Program} {f unbCompP blkCompP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildOneComp unbCompP blkCompP))
    (hunbP : Meets ws prog unbCompP ((refGraftBuildUnbCompSpec ws).withCost fun d _ =>
      d.compCount.getD d.cid 0 * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) + 240))
    (hblkP : Meets ws prog blkCompP ((refGraftBuildBlkCompSpec ws).withCost fun _ _ => 100)) :
    Meets ws prog f ((refGraftBuildOneCompSpec ws).withCost fun d _ =>
      (if d.isUnb.getD d.cid 0 = 1 then d.compCount.getD d.cid 0 else 0) *
        (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) + 280) := by
  sep_enter d with hcnL hnxL hLL hRL hblL hbfL hhL hBL hML hIL hIFL hunbL hboL hchL hccL hvalid hws
  sep_apply (RefGraftOuterROAssn_split d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount)
  sep_words
  rw [RefGraftOneCompValid_def] at hvalid
  rcases hvalid with ⟨hcid_lt, hinFL, huRL, huWL, hUnbCase, hBlkCase⟩
  have hctxL : d.ctx.toList.length = 24 := RefGraftCompCtx.toList_length d.ctx
  have hpCtx_end : pCtx + 24 ≤ 2 ^ ws := by
    have hw : d.ctx.toList ≠ [] → pCtx + d.ctx.toList.length ≤ 2 ^ ws := by assumption
    have := hw (by simp [RefGraftCompCtx.toList]); wr_omega
  have hpUnb_c : d.ctx.pIsUnb + d.cid < 2 ^ ws := by
    have hw : d.isUnb ≠ [] → d.ctx.pIsUnb + d.isUnb.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  wr_set unbVal := d.isUnb.getD d.cid 0
  have hunb_get : d.isUnb[d.cid]'(by wr_omega) = unbVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step -- pIsUnb := mem[pCtx + 17]
  have hpU1 : pIsUnb = d.ctx.pIsUnb := hpIsUnb; subst hpU1
  sep_step -- unb := mem[pIsUnb + cid]
  have hunb1 : unb = unbVal := hunb.trans hunb_get; subst hunb1
  sep_step -- if unb == 1
  · -- Branch: unbVal == 1
    have hunb_eq : unbVal = 1 := by wr_omega
    have hvalU := hUnbCase hunb_eq
    clear hUnbCase hBlkCase
    sep_step from (RefGraftBuildUnbCompIn.mk d.ctx d.maxNodes d.numComps d.cid
      d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os)
    sep_apply (RefGraftOuterROAssn_split d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount).symm
    have hmod : refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os =
        refGraftBuildUnbCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.compHead d.compCount d.os := by
      unfold refGraftBuildOneCompModel; dsimp only
      have hbeq : (unbVal == 1) = true := by rw [hunb_eq]; decide
      rw [hbeq]; simp only [ite_true]
    rw [← hmod]
    sep_step -- return 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hunb_eq h]; wr_omega
  · -- Branch: unbVal ≠ 1 (empty blockage unit)
    have hunb_ne : unbVal ≠ 1 := by wr_omega
    obtain ⟨hbIdx_lt, hb_lt, hSroot_lt⟩ := hBlkCase hunb_ne
    clear hUnbCase hBlkCase
    sep_step from (RefGraftBuildBlkCompIn.mk d.ctx d.numComps d.cid
      d.height d.blkOfCid d.blk d.os.2.2.1 d.os.2.2.2)
    sep_apply (RefGraftOuterROAssn_split d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount).symm
    have hmod : refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os =
        (d.os.1, d.os.2.1, d.os.2.2.1.set d.cid (d.ctx.S_base + d.blkOfCid.getD d.cid 0),
         d.os.2.2.2.set d.cid (d.height.getD (d.blk.getD (d.blkOfCid.getD d.cid 0) 0) 0)) := by
      unfold refGraftBuildOneCompModel; dsimp only
      have hbeq : (unbVal == 1) = false := beq_false_of_ne hunb_ne
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
    have hm1 : d.os.1 = (refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os).1 := by rw [hmod]
    have hm2 : d.os.2.1 = (refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os).2.1 := by rw [hmod]
    have hm3 : d.os.2.2.1.set d.cid (d.ctx.S_base + d.blkOfCid.getD d.cid 0) =
        (refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os).2.2.1 := by rw [hmod]
    have hm4 : d.os.2.2.2.set d.cid (d.height.getD (d.blk.getD (d.blkOfCid.getD d.cid 0) 0) 0) =
        (refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
        d.cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount d.os).2.2.2 := by rw [hmod]
    rw [hm1, hm2, hm3, hm4]
    sep_step -- return 0

end RefGraftOneComp

/-! ## Section 4: Outer Pass Loop (`refGraftBuildCompTreesPass`) -/

section RefGraftCompTreesPass

wram_def refGraftBuildCompTreesPass (oneCompP : ℕ)
    (numComps, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag, pUnitRoot, pUnitWeight) {
  cid := 0
  while cid < numComps {
    _r := oneCompP(cid, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
                   pUnitRoot, pUnitWeight)
    cid := cid + 1
  }
  return 0
}

structure RefGraftCompTreesPassIn where
  ctx : RefGraftCompCtx
  maxNodes : ℕ
  numComps : ℕ
  cnNode : List ℕ
  cnNext : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  height : List ℕ
  inX : List ℕ
  inBlk : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  isUnb : List ℕ
  blkOfCid : List ℕ
  blk : List ℕ
  compHead : List ℕ
  compCount : List ℕ
  os0 : RefGraftOuterState

/-- Total number of component-tree nodes built across all unblocked components. -/
def RefGraftCompTreesPassIn.totalCompNodes (d : RefGraftCompTreesPassIn) : ℕ :=
  (Finset.range d.numComps).sum fun cid =>
    if d.isUnb.getD cid 0 = 1 then d.compCount.getD cid 0 else 0

def refGraftBuildCompTreesPassSpec (ws : ℕ) : Spec RefGraftCompTreesPassIn where
  pre := fun d args =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      ⌜args = [d.numComps, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
               pUnitRoot, pUnitWeight] ∧
        d.cnNode.length = d.maxNodes ∧ d.cnNext.length = d.maxNodes ∧
        d.leftL.length = d.ctx.cap ∧ d.rightL.length = d.ctx.cap ∧
        d.bagLen.length = d.ctx.cap ∧ d.bagFlat.length = d.ctx.cap * d.ctx.B ∧
        d.height.length = d.ctx.cap ∧ d.inBlk.length = d.ctx.cap ∧
        d.mapV.length = d.inX.length ∧
        d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.ctx.B ∧
        d.isUnb.length = d.numComps ∧ d.blkOfCid.length = d.numComps ∧
        d.compHead.length = d.numComps ∧ d.compCount.length = d.numComps ∧
        (∀ cid < d.numComps,
          let os := refGraftBuildCompTreesModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap
            d.ctx.B d.ctx.numV d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX
            d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead
            d.compCount cid d.os0
          RefGraftOneCompValid d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
            d.maxNodes d.numComps cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat
            d.inX d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead
            d.compCount os ∧
          d.compCount.getD cid 0 ≤ d.maxNodes) ∧
        d.ctx.cap * d.ctx.B + d.ctx.localCap * d.ctx.B + d.maxNodes * d.ctx.B +
          d.numComps * d.ctx.B + d.ctx.cap + d.ctx.localCap + 2 * d.maxNodes +
          d.numComps + d.ctx.B + 64 < 2 ^ ws⌝ *
      Assn.list pCtx d.ctx.toList * RefGraftChainAssn d.ctx d.cnNode d.cnNext *
      Assn.list pInF d.os0.1 *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag d.os0.2.1 *
      RefGraftOuterROAssn d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount *
      RefGraftUnitAssn pUnitRoot pUnitWeight d.os0.2.2.1 d.os0.2.2.2
  post := fun d args o =>
    ⨆ (pCtx : ℕ) (pInF : ℕ) (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ)
      (pLocBL : ℕ) (pLocBag : ℕ) (pXBagLen : ℕ) (pXBag : ℕ) (pUnitRoot : ℕ) (pUnitWeight : ℕ),
      let r := refGraftBuildCompTreesModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap
        d.ctx.B d.ctx.numV d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX
        d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead
        d.compCount d.numComps d.os0
      ⌜args = [d.numComps, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
               pUnitRoot, pUnitWeight] ∧ o = 0⌝ *
      Assn.list pCtx d.ctx.toList * RefGraftChainAssn d.ctx d.cnNode d.cnNext *
      Assn.list pInF r.1 *
      RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
        d.ifaceLen d.ifaceFlat *
      RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag r.2.1 *
      RefGraftOuterROAssn d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount *
      RefGraftUnitAssn pUnitRoot pUnitWeight r.2.2.1 r.2.2.2

private irreducible_def RefGraftCompTreesPassInv (d : RefGraftCompTreesPassIn)
    (cid : ℕ) (osCur : RefGraftOuterState) : Prop :=
  cid ≤ d.numComps ∧
  osCur = refGraftBuildCompTreesModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap
    d.ctx.B d.ctx.numV d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX
    d.inBlk d.mapV d.compId d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead
    d.compCount cid d.os0

set_option maxHeartbeats 800000 in
theorem refGraftBuildCompTreesPass_meets {ws : ℕ} {prog : Program} {f oneCompP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBuildCompTreesPass oneCompP))
    (hone : Meets ws prog oneCompP ((refGraftBuildOneCompSpec ws).withCost fun d _ =>
      (if d.isUnb.getD d.cid 0 = 1 then d.compCount.getD d.cid 0 else 0) *
        (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) + 280)) :
    Meets ws prog f ((refGraftBuildCompTreesPassSpec ws).withCost fun d _ =>
      d.totalCompNodes * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) + 320 * d.numComps + 30) := by
  sep_enter d with hcnL hnxL hLL hRL hblL hbfL hhL hBL hML hIL hIFL hunbL hboL hchL hccL hvalAll hws
  sep_words
  let remNodes := fun cid : ℕ =>
    (Finset.Ico cid d.numComps).sum fun j =>
      if d.isUnb.getD j 0 = 1 then d.compCount.getD j 0 else 0
  have hrem_zero : remNodes 0 = d.totalCompNodes := by
    simp only [remNodes, RefGraftCompTreesPassIn.totalCompNodes, Nat.Ico_zero_eq_range]
  have hrem_step : ∀ cid < d.numComps,
      remNodes cid = (if d.isUnb.getD cid 0 = 1 then d.compCount.getD cid 0 else 0) + remNodes (cid + 1) := by
    intro cid hc
    simp only [remNodes]
    exact Finset.sum_eq_sum_Ico_succ_bot hc
      (f := fun j => if d.isUnb.getD j 0 = 1 then d.compCount.getD j 0 else 0)
  sep_step -- cid := 0
  sep_while (fun st : ℕ × RefGraftOuterState × ℕ =>
    (⟨[d.numComps, pCtx, pInF, pLocPar, pLocLeft, pLocRight, pLocBL, pLocBag, pXBagLen, pXBag,
       pUnitRoot, pUnitWeight, st.1, st.2.2],
      RefGraftCompTreesPassInv d st.1 st.2.1,
      remNodes st.1 * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) + 320 * (d.numComps - st.1) + 14,
      [Assn.list pCtx d.ctx.toList, RefGraftChainAssn d.ctx d.cnNode d.cnNext,
       Assn.list pInF st.2.1.1,
       RefGraftNodeROAssn d.ctx d.leftL d.rightL d.bagLen d.bagFlat d.inX d.inBlk d.mapV d.compId
         d.ifaceLen d.ifaceFlat,
       RefGraftLocAssn pLocPar pLocLeft pLocRight pLocBL pLocBag pXBagLen pXBag st.2.1.2.1,
       RefGraftOuterROAssn d.ctx d.height d.isUnb d.blkOfCid d.blk d.compHead d.compCount,
       RefGraftUnitAssn pUnitRoot pUnitWeight st.2.1.2.2.1 st.2.1.2.2.2]⟩ : SInv))
    (fun st => d.numComps - st.1)
    from (0, d.os0, 0)
    with ⟨cid, osCur, r0⟩
  · rw [RefGraftCompTreesPassInv_def] at hinv
    rcases hinv with ⟨hcid_le, hos_eq⟩
    have hcid_lt : cid < d.numComps := by wr_omega
    obtain ⟨hval_c, hcnt_le⟩ := hvalAll cid hcid_lt
    rw [← hos_eq] at hval_c
    have hrem := hrem_step cid hcid_lt
    have hmul_step : remNodes cid * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) =
        (if d.isUnb.getD cid 0 = 1 then d.compCount.getD cid 0 else 0) *
          (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) +
          remNodes (cid + 1) * (595 * (d.ctx.B * d.ctx.B) + 1220 * d.ctx.B + 965) := by
      rw [hrem, Nat.add_mul]
    sep_step from (RefGraftBuildOneCompIn.mk d.ctx d.maxNodes d.numComps cid
      d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
      d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount osCur)
    have hinv' : RefGraftCompTreesPassInv d (cid + 1)
        (refGraftBuildOneCompModel d.ctx.cap d.ctx.mX d.ctx.S_base d.ctx.localCap d.ctx.B d.ctx.numV
          cid d.cnNode d.cnNext d.leftL d.rightL d.bagLen d.bagFlat d.height d.inX d.inBlk d.mapV d.compId
          d.ifaceLen d.ifaceFlat d.isUnb d.blkOfCid d.blk d.compHead d.compCount osCur) := by
      rw [RefGraftCompTreesPassInv_def]; dsimp only [refGraftBuildCompTreesModel]
      rw [← hos_eq]; exact ⟨by wr_omega, rfl⟩
    sep_step -- cid := cid + 1
    · rw [hrem]
      split_ifs <;> (push_cast; ring_nf; wr_omega)
  · rw [RefGraftCompTreesPassInv_def] at hinv
    rcases hinv with ⟨hcid_le, hos_eq⟩
    have hcid_eq : cid = d.numComps := by wr_omega
    subst hcid_eq; subst hos_eq
    sep_step -- return 0
  · rw [hrem_zero]; push_cast; wr_omega
  · rw [RefGraftCompTreesPassInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftCompTreesPass

end MinorDecomp.Dyn
