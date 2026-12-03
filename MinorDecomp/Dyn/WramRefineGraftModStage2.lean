module

public import MinorDecomp.Dyn.WramRefineGraftModLens
public import MinorDecomp.Dyn.WramRefineGraftModStage1

import Mathlib.Tactic.GCongr
import WordRAM.Sep.Bridge
import WordRAM.Sep.Tactic

/-!
# The second stage of the graft (`refGraftStage2`)

`refGraftStage2` runs Phase 2 (`refGraftPhase2`) on the buffers that Phase 1 filled and on the
buffers `16` to `32`. It reads the number of explored nodes, the number of vertices and the
number of edges from the three words that Phase 1 left at the start of buffer `15`.

Its post names the interfaces of the units, the local trees and the roots and weights of the
trees of the units by the outputs of the pure phase spec (`RefGraftRun.d2`, `RefGraftRun.p2b`).
The buffers that no later stage reads (the units of Phase 1, the chains, the context and the
bags of the nodes of the trees) come back as blocks. Their lengths are in
`WramRefineGraftModLens`.

The proof has two parts. `refGraftStage2Raw_meets` runs the program on the buffers cut where
Phase 2 reads them, and ends with the post that Phase 2 gives (`refGraftStage2RawSpec`). The pure
lemmas `RefGraftRun.stage2_pre_eq` and `RefGraftRun.stage2_post_le` cut the buffers and put them
back together, and `refGraftMod_weaken` joins the parts. Doing the cuts outside the program
keeps the steps of the program fast.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-- A procedure that meets a spec meets a spec with a smaller pre and a larger post, with the
same cost. -/
theorem refGraftMod_weaken {α : Type} {w : ℕ} {p : Program} {f : ℕ} {S S' : Spec α}
    {T : α → List ℕ → ℕ} (h : Meets w p f (S.withCost T))
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v) :
    Meets w p f (S'.withCost T) :=
  Meets.weaken h fun x args _ hh c _ hx =>
    ⟨x, Assn.mul_le_mul_of_le (hpre x args) le_rfl hh c hx,
      fun v => le_trans (hpost x args v) (Assn.le_mul_gc _)⟩

/-- A list and the list after it fit in a block of their total length. -/
lemma refGraftMod_app_le_block {p N : ℕ} {l r : List ℕ} (h : l.length + r.length = N) :
    Assn.list p l * Assn.list (p + l.length) r ≤ Assn.block p N := by
  rw [← Assn.list_append]
  exact Assn.list_le_block (by rw [List.length_append]; exact h)

/-- A list cut at `k`, and the list after it, fit in a block of their total length. -/
lemma refGraftMod_takeDrop_le_block {p k N : ℕ} {xs r : List ℕ} (hk : k ≤ xs.length)
    (h : xs.length + r.length = N) :
    Assn.list p (xs.take k) * Assn.list (p + k) (xs.drop k) * Assn.list (p + xs.length) r ≤
      Assn.block p N := by
  rw [← refGraftP1_split hk]
  exact refGraftMod_app_le_block h

/-- The input of Phase 2 of a run, with fields that reduce. -/
noncomputable abbrev RefGraftRun.d2r {ws : ℕ} (R : RefGraftRun ws) : RefGraftPhase2In where
  numComps := R.p1.numComps
  nEdges := R.p1.nEdges
  nBlk := R.d.BV.length
  numV := R.p1.numV
  nTot := R.d.nTot
  cap := R.d.h.cap
  B := dynBagCap R.d.k
  mX := expandSubBase R.d.sBL R.d.ms R.d.ms
  S_base := R.d.sBase
  localCap := R.d.localCap
  maxNodes := R.d.maxNodes
  edgeU := R.p1.edgeU
  edgeV := R.p1.edgeV
  blk := R.d.blkL
  bagLen := R.d.a.bagLen
  bagFlat := R.d.a.bag
  inX := R.d.inX
  mapV := R.p1.mapV
  compId := R.p1.compId
  ifaceLen0 := (R.s 16).take R.p1.numComps
  ifaceFlat0 := (R.s 17).take (R.p1.numComps * dynBagCap R.d.k)
  expOrd := R.p1.expOrd
  head0 := (R.s 18).take R.p1.numComps
  count0 := (R.s 19).take R.p1.numComps
  last0 := (R.s 20).take R.p1.numComps
  cnNode0 := (R.s 21).take R.d.maxNodes
  cnNext0 := (R.s 22).take R.d.maxNodes
  ctx0 := (R.s 23).take 24
  leftL := R.d.a.left
  rightL := R.d.a.right
  height := R.d.a.height
  inBlk := R.p1.inBlk
  isUnb := R.p1.isUnb.take R.p1.numComps
  blkOfCid := R.p1.blkOfCid.take R.p1.numComps
  inF := R.d.inF
  locPar0 := (R.s 24).take R.d.localCap
  locLeft0 := (R.s 25).take R.d.localCap
  locRight0 := (R.s 26).take R.d.localCap
  locBL0 := (R.s 27).take R.d.localCap
  locBag0 := (R.s 28).take (R.d.localCap * dynBagCap R.d.k)
  xBagLen0 := (R.s 29).take R.d.maxNodes
  xBag0 := (R.s 30).take (R.d.maxNodes * dynBagCap R.d.k)
  unitRoot0 := (R.s 31).take R.p1.numComps
  unitWeight0 := (R.s 32).take R.p1.numComps

/-- The input of Phase 2 of a run is `RefGraftRun.d2`. -/
lemma RefGraftRun.d2r_eq {ws : ℕ} (R : RefGraftRun ws) : R.d2r = R.d2 := rfl


/-- Runs Phase 2 on the buffers of the scratch at `pScr`, of `L` words each. -/
wram_def refGraftStage2 (p2P : ℕ)
    (numComps, B, cap, mX, sBase, localCap, maxNodes, nBlk, pBlk, pBagLen, pBag, pInX, pMapV,
     pLeft, pRight, pHeight, pInBlk, pInF, pScr, L) {
  b15 := pScr + 15 * L
  nTot := mem[b15 + 0]
  numV := mem[b15 + 1]
  nEdges := mem[b15 + 2]
  b2 := pScr + 2 * L
  b3 := pScr + 3 * L
  b11 := pScr + 11 * L
  b12 := pScr + 12 * L
  b13 := pScr + 13 * L
  b16 := pScr + 16 * L
  b17 := pScr + 17 * L
  b18 := pScr + 18 * L
  b19 := pScr + 19 * L
  b20 := pScr + 20 * L
  b21 := pScr + 21 * L
  b22 := pScr + 22 * L
  b23 := pScr + 23 * L
  b24 := pScr + 24 * L
  b25 := pScr + 25 * L
  b26 := pScr + 26 * L
  b27 := pScr + 27 * L
  b28 := pScr + 28 * L
  b29 := pScr + 29 * L
  b30 := pScr + 30 * L
  b31 := pScr + 31 * L
  b32 := pScr + 32 * L
  nCN := p2P(numComps, nEdges, nBlk, numV, nTot, B, cap, mX, sBase, localCap, maxNodes,
    b2, b3, pBlk, pBagLen, pBag, pInX, pMapV, b11, b16, b17, pScr, b18, b19, b20, b21, b22, b23,
    pLeft, pRight, pHeight, pInBlk, b12, b13, pInF, b24, b25, b26, b27, b28, b29, b30, b31, b32)
  return nCN
}

/-- **Specification of `refGraftStage2`.** The pre is the post of `refGraftStage1` on the arrays
that Phase 2 reads, with the buffers `16` to `32` holding `R.s i`. In the post, the interfaces,
the local trees and the trees of the units are the outputs of the pure phase spec, and the
buffers that no later stage reads are blocks. The return value is the number of nodes of the
chains. -/
noncomputable def refGraftStage2Spec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d.inF *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.list (pScr + 11 * R.d.bufLen) (R.p1.compId ++ (R.s 11).drop R.d1.NH) *
      Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb ++ (R.s 12).drop R.d1.NH) *
      Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid ++ (R.s 13).drop R.d1.NH) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 16 * R.d.bufLen) (R.s 16) *
      Assn.list (pScr + 17 * R.d.bufLen) (R.s 17) *
      Assn.list (pScr + 18 * R.d.bufLen) (R.s 18) *
      Assn.list (pScr + 19 * R.d.bufLen) (R.s 19) *
      Assn.list (pScr + 20 * R.d.bufLen) (R.s 20) *
      Assn.list (pScr + 21 * R.d.bufLen) (R.s 21) *
      Assn.list (pScr + 22 * R.d.bufLen) (R.s 22) *
      Assn.list (pScr + 23 * R.d.bufLen) (R.s 23) *
      Assn.list (pScr + 24 * R.d.bufLen) (R.s 24) *
      Assn.list (pScr + 25 * R.d.bufLen) (R.s 25) *
      Assn.list (pScr + 26 * R.d.bufLen) (R.s 26) *
      Assn.list (pScr + 27 * R.d.bufLen) (R.s 27) *
      Assn.list (pScr + 28 * R.d.bufLen) (R.s 28) *
      Assn.list (pScr + 29 * R.d.bufLen) (R.s 29) *
      Assn.list (pScr + 30 * R.d.bufLen) (R.s 30) *
      Assn.list (pScr + 31 * R.d.bufLen) (R.s 31) *
      Assn.list (pScr + 32 * R.d.bufLen) (R.s 32)
  post := fun R args o =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        o = R.cn.nCN⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d.inF *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.block (pScr + 11 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 12 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 13 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
      Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2 *
      Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
        (R.p1.numComps * dynBagCap R.d.k)) *
      Assn.block (pScr + 18 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 19 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 20 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 21 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 22 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 23 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 24 * R.d.bufLen) R.p2b.locPar *
      Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap) *
      Assn.list (pScr + 25 * R.d.bufLen) R.p2b.locLeft *
      Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap) *
      Assn.list (pScr + 26 * R.d.bufLen) R.p2b.locRight *
      Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap) *
      Assn.list (pScr + 27 * R.d.bufLen) R.p2b.locBL *
      Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap) *
      Assn.list (pScr + 28 * R.d.bufLen) R.p2b.locBag *
      Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k) ((R.s 28).drop
        (R.d.localCap * dynBagCap R.d.k)) *
      Assn.block (pScr + 29 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 30 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot *
      Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
      Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight *
      Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps)

/-- The spec of `refGraftStage2` with the buffers cut where Phase 2 reads them, and with the post
that Phase 2 gives. `refGraftStage2_meets` turns it into `refGraftStage2Spec`. -/
noncomputable def refGraftStage2RawSpec (ws : ℕ) : Spec (RefGraftRun ws) where
  pre := fun R args =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d.inF *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 11 * R.d.bufLen) R.p1.compId *
        Assn.list (pScr + 11 * R.d.bufLen + R.p1.compId.length) ((R.s 11).drop R.d1.NH)) *
      (Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb.take R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.numComps) (R.p1.isUnb.drop R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.isUnb.length) ((R.s 12).drop R.d1.NH)) *
      (Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid.take R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.numComps) (R.p1.blkOfCid.drop R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.blkOfCid.length) ((R.s 13).drop R.d1.NH)) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.list (pScr + 16 * R.d.bufLen) ((R.s 16).take R.p1.numComps) *
        Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps)) *
      (Assn.list (pScr + 17 * R.d.bufLen) ((R.s 17).take (R.p1.numComps * dynBagCap R.d.k)) *
        Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
          (R.p1.numComps * dynBagCap R.d.k))) *
      (Assn.list (pScr + 18 * R.d.bufLen) ((R.s 18).take R.p1.numComps) *
        Assn.list (pScr + 18 * R.d.bufLen + R.p1.numComps) ((R.s 18).drop R.p1.numComps)) *
      (Assn.list (pScr + 19 * R.d.bufLen) ((R.s 19).take R.p1.numComps) *
        Assn.list (pScr + 19 * R.d.bufLen + R.p1.numComps) ((R.s 19).drop R.p1.numComps)) *
      (Assn.list (pScr + 20 * R.d.bufLen) ((R.s 20).take R.p1.numComps) *
        Assn.list (pScr + 20 * R.d.bufLen + R.p1.numComps) ((R.s 20).drop R.p1.numComps)) *
      (Assn.list (pScr + 21 * R.d.bufLen) ((R.s 21).take R.d.maxNodes) *
        Assn.list (pScr + 21 * R.d.bufLen + R.d.maxNodes) ((R.s 21).drop R.d.maxNodes)) *
      (Assn.list (pScr + 22 * R.d.bufLen) ((R.s 22).take R.d.maxNodes) *
        Assn.list (pScr + 22 * R.d.bufLen + R.d.maxNodes) ((R.s 22).drop R.d.maxNodes)) *
      (Assn.list (pScr + 23 * R.d.bufLen) ((R.s 23).take 24) *
        Assn.list (pScr + 23 * R.d.bufLen + 24) ((R.s 23).drop 24)) *
      (Assn.list (pScr + 24 * R.d.bufLen) ((R.s 24).take R.d.localCap) *
        Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap)) *
      (Assn.list (pScr + 25 * R.d.bufLen) ((R.s 25).take R.d.localCap) *
        Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap)) *
      (Assn.list (pScr + 26 * R.d.bufLen) ((R.s 26).take R.d.localCap) *
        Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap)) *
      (Assn.list (pScr + 27 * R.d.bufLen) ((R.s 27).take R.d.localCap) *
        Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap)) *
      (Assn.list (pScr + 28 * R.d.bufLen) ((R.s 28).take (R.d.localCap * dynBagCap R.d.k)) *
        Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k) ((R.s 28).drop
          (R.d.localCap * dynBagCap R.d.k))) *
      (Assn.list (pScr + 29 * R.d.bufLen) ((R.s 29).take R.d.maxNodes) *
        Assn.list (pScr + 29 * R.d.bufLen + R.d.maxNodes) ((R.s 29).drop R.d.maxNodes)) *
      (Assn.list (pScr + 30 * R.d.bufLen) ((R.s 30).take (R.d.maxNodes * dynBagCap R.d.k)) *
        Assn.list (pScr + 30 * R.d.bufLen + R.d.maxNodes * dynBagCap R.d.k) ((R.s 30).drop
          (R.d.maxNodes * dynBagCap R.d.k))) *
      (Assn.list (pScr + 31 * R.d.bufLen) ((R.s 31).take R.p1.numComps) *
        Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps)) *
      (Assn.list (pScr + 32 * R.d.bufLen) ((R.s 32).take R.p1.numComps) *
        Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps))
  post := fun R args o =>
    ⨆ (pBlk : ℕ) (pScr : ℕ),
      ⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        o = R.cn.nCN⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d2r.rT.1 *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 11 * R.d.bufLen) R.p1.compId *
        Assn.list (pScr + 11 * R.d.bufLen + R.p1.compId.length) ((R.s 11).drop R.d1.NH)) *
      (Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb.take R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.numComps) (R.p1.isUnb.drop R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.isUnb.length) ((R.s 12).drop R.d1.NH)) *
      (Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid.take R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.numComps) (R.p1.blkOfCid.drop R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.blkOfCid.length) ((R.s 13).drop R.d1.NH)) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 16 * R.d.bufLen) R.d2r.rIf.1 *
      Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2r.rIf.2 *
      Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
        (R.p1.numComps * dynBagCap R.d.k)) *
      (Assn.list (pScr + 18 * R.d.bufLen) R.d2r.rCN.2.1 *
        Assn.list (pScr + 18 * R.d.bufLen + R.p1.numComps) ((R.s 18).drop R.p1.numComps)) *
      (Assn.list (pScr + 19 * R.d.bufLen) R.d2r.rCN.2.2.1 *
        Assn.list (pScr + 19 * R.d.bufLen + R.p1.numComps) ((R.s 19).drop R.p1.numComps)) *
      (Assn.list (pScr + 20 * R.d.bufLen) R.d2r.rCN.2.2.2.1 *
        Assn.list (pScr + 20 * R.d.bufLen + R.p1.numComps) ((R.s 20).drop R.p1.numComps)) *
      (Assn.list (pScr + 21 * R.d.bufLen) R.d2r.rCN.2.2.2.2.1 *
        Assn.list (pScr + 21 * R.d.bufLen + R.d.maxNodes) ((R.s 21).drop R.d.maxNodes)) *
      (Assn.list (pScr + 22 * R.d.bufLen) R.d2r.rCN.2.2.2.2.2 *
        Assn.list (pScr + 22 * R.d.bufLen + R.d.maxNodes) ((R.s 22).drop R.d.maxNodes)) *
      (Assn.block (pScr + 23 * R.d.bufLen) 24 *
        Assn.list (pScr + 23 * R.d.bufLen + 24) ((R.s 23).drop 24)) *
      Assn.list (pScr + 24 * R.d.bufLen) R.d2r.rT.2.1.1 *
      Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap) *
      Assn.list (pScr + 25 * R.d.bufLen) R.d2r.rT.2.1.2.1 *
      Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap) *
      Assn.list (pScr + 26 * R.d.bufLen) R.d2r.rT.2.1.2.2.1 *
      Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap) *
      Assn.list (pScr + 27 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.1 *
      Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap) *
      Assn.list (pScr + 28 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.2.1 *
      Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k) ((R.s 28).drop
        (R.d.localCap * dynBagCap R.d.k)) *
      (Assn.list (pScr + 29 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.2.2.1 *
        Assn.list (pScr + 29 * R.d.bufLen + R.d.maxNodes) ((R.s 29).drop R.d.maxNodes)) *
      (Assn.list (pScr + 30 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.2.2.2 *
        Assn.list (pScr + 30 * R.d.bufLen + R.d.maxNodes * dynBagCap R.d.k) ((R.s 30).drop
          (R.d.maxNodes * dynBagCap R.d.k))) *
      Assn.list (pScr + 31 * R.d.bufLen) R.d2r.rT.2.2.1 *
      Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
      Assn.list (pScr + 32 * R.d.bufLen) R.d2r.rT.2.2.2 *
      Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps)

/-- The pre of `refGraftStage2Spec` is the pre of `refGraftStage2RawSpec`: the buffers are cut
where Phase 2 reads them. -/
lemma RefGraftRun.stage2_pre_eq {ws : ℕ} (R : RefGraftRun ws) (args : List ℕ) (pBlk pScr : ℕ) :
    (⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d.inF *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.list (pScr + 11 * R.d.bufLen) (R.p1.compId ++ (R.s 11).drop R.d1.NH) *
      Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb ++ (R.s 12).drop R.d1.NH) *
      Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid ++ (R.s 13).drop R.d1.NH) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 16 * R.d.bufLen) (R.s 16) *
      Assn.list (pScr + 17 * R.d.bufLen) (R.s 17) *
      Assn.list (pScr + 18 * R.d.bufLen) (R.s 18) *
      Assn.list (pScr + 19 * R.d.bufLen) (R.s 19) *
      Assn.list (pScr + 20 * R.d.bufLen) (R.s 20) *
      Assn.list (pScr + 21 * R.d.bufLen) (R.s 21) *
      Assn.list (pScr + 22 * R.d.bufLen) (R.s 22) *
      Assn.list (pScr + 23 * R.d.bufLen) (R.s 23) *
      Assn.list (pScr + 24 * R.d.bufLen) (R.s 24) *
      Assn.list (pScr + 25 * R.d.bufLen) (R.s 25) *
      Assn.list (pScr + 26 * R.d.bufLen) (R.s 26) *
      Assn.list (pScr + 27 * R.d.bufLen) (R.s 27) *
      Assn.list (pScr + 28 * R.d.bufLen) (R.s 28) *
      Assn.list (pScr + 29 * R.d.bufLen) (R.s 29) *
      Assn.list (pScr + 30 * R.d.bufLen) (R.s 30) *
      Assn.list (pScr + 31 * R.d.bufLen) (R.s 31) *
      Assn.list (pScr + 32 * R.d.bufLen) (R.s 32)) =
    (⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        pScr + 53 * R.d.bufLen < 2 ^ ws⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d.inF *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 11 * R.d.bufLen) R.p1.compId *
        Assn.list (pScr + 11 * R.d.bufLen + R.p1.compId.length) ((R.s 11).drop R.d1.NH)) *
      (Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb.take R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.numComps) (R.p1.isUnb.drop R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.isUnb.length) ((R.s 12).drop R.d1.NH)) *
      (Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid.take R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.numComps) (R.p1.blkOfCid.drop R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.blkOfCid.length) ((R.s 13).drop R.d1.NH)) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      (Assn.list (pScr + 16 * R.d.bufLen) ((R.s 16).take R.p1.numComps) *
        Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps)) *
      (Assn.list (pScr + 17 * R.d.bufLen) ((R.s 17).take (R.p1.numComps * dynBagCap R.d.k)) *
        Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
          (R.p1.numComps * dynBagCap R.d.k))) *
      (Assn.list (pScr + 18 * R.d.bufLen) ((R.s 18).take R.p1.numComps) *
        Assn.list (pScr + 18 * R.d.bufLen + R.p1.numComps) ((R.s 18).drop R.p1.numComps)) *
      (Assn.list (pScr + 19 * R.d.bufLen) ((R.s 19).take R.p1.numComps) *
        Assn.list (pScr + 19 * R.d.bufLen + R.p1.numComps) ((R.s 19).drop R.p1.numComps)) *
      (Assn.list (pScr + 20 * R.d.bufLen) ((R.s 20).take R.p1.numComps) *
        Assn.list (pScr + 20 * R.d.bufLen + R.p1.numComps) ((R.s 20).drop R.p1.numComps)) *
      (Assn.list (pScr + 21 * R.d.bufLen) ((R.s 21).take R.d.maxNodes) *
        Assn.list (pScr + 21 * R.d.bufLen + R.d.maxNodes) ((R.s 21).drop R.d.maxNodes)) *
      (Assn.list (pScr + 22 * R.d.bufLen) ((R.s 22).take R.d.maxNodes) *
        Assn.list (pScr + 22 * R.d.bufLen + R.d.maxNodes) ((R.s 22).drop R.d.maxNodes)) *
      (Assn.list (pScr + 23 * R.d.bufLen) ((R.s 23).take 24) *
        Assn.list (pScr + 23 * R.d.bufLen + 24) ((R.s 23).drop 24)) *
      (Assn.list (pScr + 24 * R.d.bufLen) ((R.s 24).take R.d.localCap) *
        Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap)) *
      (Assn.list (pScr + 25 * R.d.bufLen) ((R.s 25).take R.d.localCap) *
        Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap)) *
      (Assn.list (pScr + 26 * R.d.bufLen) ((R.s 26).take R.d.localCap) *
        Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap)) *
      (Assn.list (pScr + 27 * R.d.bufLen) ((R.s 27).take R.d.localCap) *
        Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap)) *
      (Assn.list (pScr + 28 * R.d.bufLen) ((R.s 28).take (R.d.localCap * dynBagCap R.d.k)) *
        Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k) ((R.s 28).drop
          (R.d.localCap * dynBagCap R.d.k))) *
      (Assn.list (pScr + 29 * R.d.bufLen) ((R.s 29).take R.d.maxNodes) *
        Assn.list (pScr + 29 * R.d.bufLen + R.d.maxNodes) ((R.s 29).drop R.d.maxNodes)) *
      (Assn.list (pScr + 30 * R.d.bufLen) ((R.s 30).take (R.d.maxNodes * dynBagCap R.d.k)) *
        Assn.list (pScr + 30 * R.d.bufLen + R.d.maxNodes * dynBagCap R.d.k) ((R.s 30).drop
          (R.d.maxNodes * dynBagCap R.d.k))) *
      (Assn.list (pScr + 31 * R.d.bufLen) ((R.s 31).take R.p1.numComps) *
        Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps)) *
      (Assn.list (pScr + 32 * R.d.bufLen) ((R.s 32).take R.p1.numComps) *
        Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps))) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := R.buf2
  have hnC : R.p1.numComps ≤ R.p1.numV + R.d.BV.length := R.p1.hnumComps_le
  have r16 : (R.s 16).length = R.d.bufLen := R.sL 16 (by norm_num)
  have r17 : (R.s 17).length = R.d.bufLen := R.sL 17 (by norm_num)
  have r18 : (R.s 18).length = R.d.bufLen := R.sL 18 (by norm_num)
  have r19 : (R.s 19).length = R.d.bufLen := R.sL 19 (by norm_num)
  have r20 : (R.s 20).length = R.d.bufLen := R.sL 20 (by norm_num)
  have r21 : (R.s 21).length = R.d.bufLen := R.sL 21 (by norm_num)
  have r22 : (R.s 22).length = R.d.bufLen := R.sL 22 (by norm_num)
  have r23 : (R.s 23).length = R.d.bufLen := R.sL 23 (by norm_num)
  have r24 : (R.s 24).length = R.d.bufLen := R.sL 24 (by norm_num)
  have r25 : (R.s 25).length = R.d.bufLen := R.sL 25 (by norm_num)
  have r26 : (R.s 26).length = R.d.bufLen := R.sL 26 (by norm_num)
  have r27 : (R.s 27).length = R.d.bufLen := R.sL 27 (by norm_num)
  have r28 : (R.s 28).length = R.d.bufLen := R.sL 28 (by norm_num)
  have r29 : (R.s 29).length = R.d.bufLen := R.sL 29 (by norm_num)
  have r30 : (R.s 30).length = R.d.bufLen := R.sL 30 (by norm_num)
  have r31 : (R.s 31).length = R.d.bufLen := R.sL 31 (by norm_num)
  have r32 : (R.s 32).length = R.d.bufLen := R.sL 32 (by norm_num)
  rw [Assn.list_append (pScr + 11 * R.d.bufLen) R.p1.compId ((R.s 11).drop R.d1.NH),
    Assn.list_append (pScr + 12 * R.d.bufLen) R.p1.isUnb ((R.s 12).drop R.d1.NH),
    Assn.list_append (pScr + 13 * R.d.bufLen) R.p1.blkOfCid ((R.s 13).drop R.d1.NH),
    refGraftP1_split (p := pScr + 12 * R.d.bufLen) (k := R.p1.numComps) (xs := R.p1.isUnb)
      (by rw [R.p1.hisUnb_len]; exact hnC),
    refGraftP1_split (p := pScr + 13 * R.d.bufLen) (k := R.p1.numComps) (xs := R.p1.blkOfCid)
      (by rw [R.p1.hblkOfCid_len]; exact hnC),
    refGraftP1_split (p := pScr + 16 * R.d.bufLen) (k := R.p1.numComps) (xs := R.s 16)
      (by rw [r16]; exact c1),
    refGraftP1_split (p := pScr + 17 * R.d.bufLen) (k := R.p1.numComps * dynBagCap R.d.k)
      (xs := R.s 17)
      (by rw [r17]; exact c2),
    refGraftP1_split (p := pScr + 18 * R.d.bufLen) (k := R.p1.numComps) (xs := R.s 18)
      (by rw [r18]; exact c1),
    refGraftP1_split (p := pScr + 19 * R.d.bufLen) (k := R.p1.numComps) (xs := R.s 19)
      (by rw [r19]; exact c1),
    refGraftP1_split (p := pScr + 20 * R.d.bufLen) (k := R.p1.numComps) (xs := R.s 20)
      (by rw [r20]; exact c1),
    refGraftP1_split (p := pScr + 21 * R.d.bufLen) (k := R.d.maxNodes) (xs := R.s 21)
      (by rw [r21]; exact c3),
    refGraftP1_split (p := pScr + 22 * R.d.bufLen) (k := R.d.maxNodes) (xs := R.s 22)
      (by rw [r22]; exact c3),
    refGraftP1_split (p := pScr + 23 * R.d.bufLen) (k := 24) (xs := R.s 23)
      (by rw [r23]; exact c7),
    refGraftP1_split (p := pScr + 24 * R.d.bufLen) (k := R.d.localCap) (xs := R.s 24)
      (by rw [r24]; exact c5),
    refGraftP1_split (p := pScr + 25 * R.d.bufLen) (k := R.d.localCap) (xs := R.s 25)
      (by rw [r25]; exact c5),
    refGraftP1_split (p := pScr + 26 * R.d.bufLen) (k := R.d.localCap) (xs := R.s 26)
      (by rw [r26]; exact c5),
    refGraftP1_split (p := pScr + 27 * R.d.bufLen) (k := R.d.localCap) (xs := R.s 27)
      (by rw [r27]; exact c5),
    refGraftP1_split (p := pScr + 28 * R.d.bufLen) (k := R.d.localCap * dynBagCap R.d.k)
      (xs := R.s 28)
      (by rw [r28]; exact c6),
    refGraftP1_split (p := pScr + 29 * R.d.bufLen) (k := R.d.maxNodes) (xs := R.s 29)
      (by rw [r29]; exact c3),
    refGraftP1_split (p := pScr + 30 * R.d.bufLen) (k := R.d.maxNodes * dynBagCap R.d.k)
      (xs := R.s 30)
      (by rw [r30]; exact c4),
    refGraftP1_split (p := pScr + 31 * R.d.bufLen) (k := R.p1.numComps) (xs := R.s 31)
      (by rw [r31]; exact c1),
    refGraftP1_split (p := pScr + 32 * R.d.bufLen) (k := R.p1.numComps) (xs := R.s 32)
      (by rw [r32]; exact c1)]

set_option maxHeartbeats 1000000 in
/-- The post of `refGraftStage2RawSpec` gives the post of `refGraftStage2Spec`: the buffers
that no later stage reads are blocks again, and the outputs are named by the pure phase spec
(`RefGraftRun.p2b_spec`, `RefGraftRun.cn_eq`). -/
lemma RefGraftRun.stage2_post_le {ws : ℕ} (R : RefGraftRun ws) (args : List ℕ) (o pBlk pScr : ℕ) :
    (⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        o = R.cn.nCN⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d2r.rT.1 *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      (Assn.list (pScr + 11 * R.d.bufLen) R.p1.compId *
        Assn.list (pScr + 11 * R.d.bufLen + R.p1.compId.length) ((R.s 11).drop R.d1.NH)) *
      (Assn.list (pScr + 12 * R.d.bufLen) (R.p1.isUnb.take R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.numComps) (R.p1.isUnb.drop R.p1.numComps) *
        Assn.list (pScr + 12 * R.d.bufLen + R.p1.isUnb.length) ((R.s 12).drop R.d1.NH)) *
      (Assn.list (pScr + 13 * R.d.bufLen) (R.p1.blkOfCid.take R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.numComps) (R.p1.blkOfCid.drop R.p1.numComps) *
        Assn.list (pScr + 13 * R.d.bufLen + R.p1.blkOfCid.length) ((R.s 13).drop R.d1.NH)) *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 16 * R.d.bufLen) R.d2r.rIf.1 *
      Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2r.rIf.2 *
      Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
        (R.p1.numComps * dynBagCap R.d.k)) *
      (Assn.list (pScr + 18 * R.d.bufLen) R.d2r.rCN.2.1 *
        Assn.list (pScr + 18 * R.d.bufLen + R.p1.numComps) ((R.s 18).drop R.p1.numComps)) *
      (Assn.list (pScr + 19 * R.d.bufLen) R.d2r.rCN.2.2.1 *
        Assn.list (pScr + 19 * R.d.bufLen + R.p1.numComps) ((R.s 19).drop R.p1.numComps)) *
      (Assn.list (pScr + 20 * R.d.bufLen) R.d2r.rCN.2.2.2.1 *
        Assn.list (pScr + 20 * R.d.bufLen + R.p1.numComps) ((R.s 20).drop R.p1.numComps)) *
      (Assn.list (pScr + 21 * R.d.bufLen) R.d2r.rCN.2.2.2.2.1 *
        Assn.list (pScr + 21 * R.d.bufLen + R.d.maxNodes) ((R.s 21).drop R.d.maxNodes)) *
      (Assn.list (pScr + 22 * R.d.bufLen) R.d2r.rCN.2.2.2.2.2 *
        Assn.list (pScr + 22 * R.d.bufLen + R.d.maxNodes) ((R.s 22).drop R.d.maxNodes)) *
      (Assn.block (pScr + 23 * R.d.bufLen) 24 *
        Assn.list (pScr + 23 * R.d.bufLen + 24) ((R.s 23).drop 24)) *
      Assn.list (pScr + 24 * R.d.bufLen) R.d2r.rT.2.1.1 *
      Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap) *
      Assn.list (pScr + 25 * R.d.bufLen) R.d2r.rT.2.1.2.1 *
      Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap) *
      Assn.list (pScr + 26 * R.d.bufLen) R.d2r.rT.2.1.2.2.1 *
      Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap) *
      Assn.list (pScr + 27 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.1 *
      Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap) *
      Assn.list (pScr + 28 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.2.1 *
      Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k) ((R.s 28).drop
        (R.d.localCap * dynBagCap R.d.k)) *
      (Assn.list (pScr + 29 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.2.2.1 *
        Assn.list (pScr + 29 * R.d.bufLen + R.d.maxNodes) ((R.s 29).drop R.d.maxNodes)) *
      (Assn.list (pScr + 30 * R.d.bufLen) R.d2r.rT.2.1.2.2.2.2.2.2 *
        Assn.list (pScr + 30 * R.d.bufLen + R.d.maxNodes * dynBagCap R.d.k) ((R.s 30).drop
          (R.d.maxNodes * dynBagCap R.d.k))) *
      Assn.list (pScr + 31 * R.d.bufLen) R.d2r.rT.2.2.1 *
      Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
      Assn.list (pScr + 32 * R.d.bufLen) R.d2r.rT.2.2.2 *
      Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps)) ≤
    (⌜args = [R.p1.numComps, dynBagCap R.d.k, R.d.h.cap, R.d.mX, R.d.sBase, R.d.localCap,
          R.d.maxNodes, R.d.BV.length, pBlk, R.d.h.pBagLen, R.d.h.pBag, R.d.pInX, R.d.pMapV,
          R.d.h.pLeft, R.d.h.pRight, R.d.h.pHeight, R.d.pInBlk, R.d.pInF, pScr, R.d.bufLen] ∧
        o = R.cn.nCN⌝ *
      Assn.list pBlk R.d.blkL *
      Assn.list R.d.h.pBagLen R.d.a.bagLen *
      Assn.list R.d.h.pBag R.d.a.bag *
      Assn.list R.d.pInX R.d.inX *
      Assn.list R.d.pMapV R.p1.mapV *
      Assn.list R.d.h.pLeft R.d.a.left *
      Assn.list R.d.h.pRight R.d.a.right *
      Assn.list R.d.h.pHeight R.d.a.height *
      Assn.list R.d.pInBlk R.p1.inBlk *
      Assn.list R.d.pInF R.d.inF *
      Assn.list pScr R.p1.expOrd *
      Assn.list (pScr + 2 * R.d.bufLen) R.p1.edgeU *
      Assn.list (pScr + 3 * R.d.bufLen) R.p1.edgeV *
      Assn.block (pScr + 11 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 12 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 13 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 15 * R.d.bufLen) [R.d.nTot, R.p1.numV, R.p1.nEdges] *
      Assn.list (pScr + 16 * R.d.bufLen) R.d2.rIf.1 *
      Assn.list (pScr + 16 * R.d.bufLen + R.p1.numComps) ((R.s 16).drop R.p1.numComps) *
      Assn.list (pScr + 17 * R.d.bufLen) R.d2.rIf.2 *
      Assn.list (pScr + 17 * R.d.bufLen + R.p1.numComps * dynBagCap R.d.k) ((R.s 17).drop
        (R.p1.numComps * dynBagCap R.d.k)) *
      Assn.block (pScr + 18 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 19 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 20 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 21 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 22 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 23 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 24 * R.d.bufLen) R.p2b.locPar *
      Assn.list (pScr + 24 * R.d.bufLen + R.d.localCap) ((R.s 24).drop R.d.localCap) *
      Assn.list (pScr + 25 * R.d.bufLen) R.p2b.locLeft *
      Assn.list (pScr + 25 * R.d.bufLen + R.d.localCap) ((R.s 25).drop R.d.localCap) *
      Assn.list (pScr + 26 * R.d.bufLen) R.p2b.locRight *
      Assn.list (pScr + 26 * R.d.bufLen + R.d.localCap) ((R.s 26).drop R.d.localCap) *
      Assn.list (pScr + 27 * R.d.bufLen) R.p2b.locBL *
      Assn.list (pScr + 27 * R.d.bufLen + R.d.localCap) ((R.s 27).drop R.d.localCap) *
      Assn.list (pScr + 28 * R.d.bufLen) R.p2b.locBag *
      Assn.list (pScr + 28 * R.d.bufLen + R.d.localCap * dynBagCap R.d.k) ((R.s 28).drop
        (R.d.localCap * dynBagCap R.d.k)) *
      Assn.block (pScr + 29 * R.d.bufLen) R.d.bufLen *
      Assn.block (pScr + 30 * R.d.bufLen) R.d.bufLen *
      Assn.list (pScr + 31 * R.d.bufLen) R.p2b.unitRoot *
      Assn.list (pScr + 31 * R.d.bufLen + R.p1.numComps) ((R.s 31).drop R.p1.numComps) *
      Assn.list (pScr + 32 * R.d.bufLen) R.p2b.unitWeight *
      Assn.list (pScr + 32 * R.d.bufLen + R.p1.numComps) ((R.s 32).drop R.p1.numComps)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := R.buf2
  have hnC : R.p1.numComps ≤ R.p1.numV + R.d.BV.length := R.p1.hnumComps_le
  have hNH : R.d1.NH = R.p1.numV + R.d.BV.length := by rw [R.p1_eq.2.1]; rfl
  have hNHL : R.d1.NH ≤ R.d.bufLen := by
    have h1 := R.NH_le
    have h2 := R.sizes2.2.2.2.2.2.2
    have h3 : R.d.localCap = R.d.mX + 2 * R.d.maxNodes + R.d.nReach + R.d.BV.length := rfl
    wr_omega
  have r11 : (R.s 11).length = R.d.bufLen := R.sL 11 (by norm_num)
  have r12 : (R.s 12).length = R.d.bufLen := R.sL 12 (by norm_num)
  have r13 : (R.s 13).length = R.d.bufLen := R.sL 13 (by norm_num)
  have r16 : (R.s 16).length = R.d.bufLen := R.sL 16 (by norm_num)
  have r17 : (R.s 17).length = R.d.bufLen := R.sL 17 (by norm_num)
  have r18 : (R.s 18).length = R.d.bufLen := R.sL 18 (by norm_num)
  have r19 : (R.s 19).length = R.d.bufLen := R.sL 19 (by norm_num)
  have r20 : (R.s 20).length = R.d.bufLen := R.sL 20 (by norm_num)
  have r21 : (R.s 21).length = R.d.bufLen := R.sL 21 (by norm_num)
  have r22 : (R.s 22).length = R.d.bufLen := R.sL 22 (by norm_num)
  have r23 : (R.s 23).length = R.d.bufLen := R.sL 23 (by norm_num)
  have r24 : (R.s 24).length = R.d.bufLen := R.sL 24 (by norm_num)
  have r25 : (R.s 25).length = R.d.bufLen := R.sL 25 (by norm_num)
  have r26 : (R.s 26).length = R.d.bufLen := R.sL 26 (by norm_num)
  have r27 : (R.s 27).length = R.d.bufLen := R.sL 27 (by norm_num)
  have r28 : (R.s 28).length = R.d.bufLen := R.sL 28 (by norm_num)
  have r29 : (R.s 29).length = R.d.bufLen := R.sL 29 (by norm_num)
  have r30 : (R.s 30).length = R.d.bufLen := R.sL 30 (by norm_num)
  have r31 : (R.s 31).length = R.d.bufLen := R.sL 31 (by norm_num)
  have r32 : (R.s 32).length = R.d.bufLen := R.sL 32 (by norm_num)
  have x11 :
      R.p1.compId.length + ((R.s 11).drop R.d1.NH).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 11 (by norm_num), R.p1.hcompId_len, ← hNH]
    exact Nat.add_sub_cancel' hNHL
  have x12 :
      R.p1.isUnb.length + ((R.s 12).drop R.d1.NH).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 12 (by norm_num), R.p1.hisUnb_len, ← hNH]
    exact Nat.add_sub_cancel' hNHL
  have x13 :
      R.p1.blkOfCid.length + ((R.s 13).drop R.d1.NH).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 13 (by norm_num), R.p1.hblkOfCid_len, ← hNH]
    exact Nat.add_sub_cancel' hNHL
  have x18 :
      R.p1.numComps + ((R.s 18).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 18 (by norm_num)]
    exact Nat.add_sub_cancel' c1
  have x19 :
      R.p1.numComps + ((R.s 19).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 19 (by norm_num)]
    exact Nat.add_sub_cancel' c1
  have x20 :
      R.p1.numComps + ((R.s 20).drop R.p1.numComps).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 20 (by norm_num)]
    exact Nat.add_sub_cancel' c1
  have x21 :
      R.d.maxNodes + ((R.s 21).drop R.d.maxNodes).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 21 (by norm_num)]
    exact Nat.add_sub_cancel' c3
  have x22 :
      R.d.maxNodes + ((R.s 22).drop R.d.maxNodes).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 22 (by norm_num)]
    exact Nat.add_sub_cancel' c3
  have x23 :
      24 + ((R.s 23).drop 24).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 23 (by norm_num)]
    exact Nat.add_sub_cancel' c7
  have x29 :
      R.d.maxNodes + ((R.s 29).drop R.d.maxNodes).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 29 (by norm_num)]
    exact Nat.add_sub_cancel' c3
  have x30 :
      R.d.maxNodes * dynBagCap R.d.k + ((R.s 30).drop
        (R.d.maxNodes * dynBagCap R.d.k)).length = R.d.bufLen := by
    rw [List.length_drop, R.sL 30 (by norm_num)]
    exact Nat.add_sub_cancel' c4
  clear r11 r12 r13 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := R.p2b_spec
  obtain ⟨-, g2, g3, g4, g5⟩ := R.cn_eq
  have l18 : R.d2.rCN.2.1.length = R.p1.numComps := by rw [← g2]; exact R.cn.hhead_len
  have l19 : R.d2.rCN.2.2.1.length = R.p1.numComps := by rw [← g3]; exact R.cn.hcnt_len
  have l20 : R.d2.rCN.2.2.2.1.length = R.p1.numComps := R.cnLast_len
  have l21 : R.d2.rCN.2.2.2.2.1.length = R.d.maxNodes := by rw [← g4]; exact R.cn.hnode_len
  have l22 : R.d2.rCN.2.2.2.2.2.length = R.d.maxNodes := by rw [← g5]; exact R.cn.hnext_len
  obtain ⟨l29, l30⟩ := R.xlens
  rw [RefGraftRun.d2r_eq, f1, ← f2, ← f3, ← f4, ← f5, ← f6, ← f7, ← f8]
  gcongr
  · exact refGraftMod_app_le_block x11
  · exact refGraftMod_takeDrop_le_block (by rw [R.p1.hisUnb_len]; exact hnC) x12
  · exact refGraftMod_takeDrop_le_block (by rw [R.p1.hblkOfCid_len]; exact hnC) x13
  · exact refGraftP1_join_le_block l18 x18
  · exact refGraftP1_join_le_block l19 x19
  · exact refGraftP1_join_le_block l20 x20
  · exact refGraftP1_join_le_block l21 x21
  · exact refGraftP1_join_le_block l22 x22
  · exact refGraftMod_block_join x23
  · exact refGraftP1_join_le_block l29 x29
  · exact refGraftP1_join_le_block l30 x30

set_option maxHeartbeats 1000000 in
/-- `refGraftStage2` meets `refGraftStage2RawSpec`, for a Phase 2 with the given constant. -/
theorem refGraftStage2Raw_meets {ws : ℕ} {prog : Program} {f p2P K : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage2 p2P))
    (hp2 : Meets ws prog p2P ((refGraftPhase2Spec ws).withCost fun d _ =>
      K * refGraftPhase2Cost d)) :
    Meets ws prog f ((refGraftStage2RawSpec ws).withCost fun R _ =>
      K * refGraftPhase2Cost R.d2 + 300) := by
  sep_enter R with hws
  sep_words
  have hb4 : 4 ≤ R.d.bufLen := by have := R.bufLen_eq; wr_omega
  have hv : RefGraftPhase2Valid ws R.d2r := R.valid2
  have hmX : R.d.mX = expandSubBase R.d.sBL R.d.ms R.d.ms := R.hp.mX_eq
  have hcost : K * refGraftPhase2Cost R.d2r = K * refGraftPhase2Cost R.d2 := rfl
  have hnC : R.cn.nCN = R.d2r.rCN.1 := R.cn_eq.1
  have h64 : 64 < 2 ^ ws := by wr_omega
  have hw : R.d.bufLen < 2 ^ ws := by wr_omega
  -- `L` stands for `R.d.bufLen` while the addresses are computed.
  generalize hL0 : R.d.bufLen = L at *
  replace hL0 : R.d.bufLen = L ∧ True := ⟨hL0, trivial⟩
  obtain ⟨hm2, ha2⟩ := refGraftMod_addr_lt (i := 2) (by norm_num) hws
  obtain ⟨hm3, ha3⟩ := refGraftMod_addr_lt (i := 3) (by norm_num) hws
  obtain ⟨hm11, ha11⟩ := refGraftMod_addr_lt (i := 11) (by norm_num) hws
  obtain ⟨hm12, ha12⟩ := refGraftMod_addr_lt (i := 12) (by norm_num) hws
  obtain ⟨hm13, ha13⟩ := refGraftMod_addr_lt (i := 13) (by norm_num) hws
  obtain ⟨hm15, ha15⟩ := refGraftMod_addr_lt (i := 15) (by norm_num) hws
  obtain ⟨hm16, ha16⟩ := refGraftMod_addr_lt (i := 16) (by norm_num) hws
  obtain ⟨hm17, ha17⟩ := refGraftMod_addr_lt (i := 17) (by norm_num) hws
  obtain ⟨hm18, ha18⟩ := refGraftMod_addr_lt (i := 18) (by norm_num) hws
  obtain ⟨hm19, ha19⟩ := refGraftMod_addr_lt (i := 19) (by norm_num) hws
  obtain ⟨hm20, ha20⟩ := refGraftMod_addr_lt (i := 20) (by norm_num) hws
  obtain ⟨hm21, ha21⟩ := refGraftMod_addr_lt (i := 21) (by norm_num) hws
  obtain ⟨hm22, ha22⟩ := refGraftMod_addr_lt (i := 22) (by norm_num) hws
  obtain ⟨hm23, ha23⟩ := refGraftMod_addr_lt (i := 23) (by norm_num) hws
  obtain ⟨hm24, ha24⟩ := refGraftMod_addr_lt (i := 24) (by norm_num) hws
  obtain ⟨hm25, ha25⟩ := refGraftMod_addr_lt (i := 25) (by norm_num) hws
  obtain ⟨hm26, ha26⟩ := refGraftMod_addr_lt (i := 26) (by norm_num) hws
  obtain ⟨hm27, ha27⟩ := refGraftMod_addr_lt (i := 27) (by norm_num) hws
  obtain ⟨hm28, ha28⟩ := refGraftMod_addr_lt (i := 28) (by norm_num) hws
  obtain ⟨hm29, ha29⟩ := refGraftMod_addr_lt (i := 29) (by norm_num) hws
  obtain ⟨hm30, ha30⟩ := refGraftMod_addr_lt (i := 30) (by norm_num) hws
  obtain ⟨hm31, ha31⟩ := refGraftMod_addr_lt (i := 31) (by norm_num) hws
  obtain ⟨hm32, ha32⟩ := refGraftMod_addr_lt (i := 32) (by norm_num) hws
  sep_step
  subst_vars
  sep_step
  sep_step
  sep_step
  iterate 22 sep_step
  subst_vars
  obtain ⟨hL0, -⟩ := hL0
  subst hL0
  rw [hmX]
  sep_step from R.d2r
  rw [← hnC] at hnCN
  sep_step

/-- **`refGraftStage2` meets its spec**, for a Phase 2 with the given constant. -/
theorem refGraftStage2_meets {ws : ℕ} {prog : Program} {f p2P K : ℕ}
    (hp : prog.procs[f]? = some (refGraftStage2 p2P))
    (hp2 : Meets ws prog p2P ((refGraftPhase2Spec ws).withCost fun d _ =>
      K * refGraftPhase2Cost d)) :
    Meets ws prog f ((refGraftStage2Spec ws).withCost fun R _ =>
      K * refGraftPhase2Cost R.d2 + 300) :=
  refGraftMod_weaken (refGraftStage2Raw_meets hp hp2)
    (fun R args => iSup_mono fun pBlk => iSup_mono fun pScr =>
      (R.stage2_pre_eq args pBlk pScr).le)
    (fun R args o => iSup_mono fun pBlk => iSup_mono fun pScr => R.stage2_post_le args o pBlk pScr)

end MinorDecomp.Dyn
