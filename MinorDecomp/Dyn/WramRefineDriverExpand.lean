module

public import MinorDecomp.Dyn.WramLeanRcPrep
public import MinorDecomp.Dyn.WramRefineSubset2
public import MinorDecomp.Dyn.WramRefineExpand

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The expansion stage of the refinement driver (`refExpandStage`)

The shallow stage of `refRefine` (`refShallowStage`) leaves a binary tree decomposition `D_s` of
the torso graph on `Fin |X|`, in the flat arrays named by its 9-word header. The fourth step of
`refRefine` turns it into the decomposition `D_X` of `[Dyn2023, Lemma 5.5]`, which the grafting
step takes:

* `refRemapAllBags` maps each bag of `D_s` back to the vertices of `X` through `xToV`, and sorts
  it;
* `refExpandAllSubsets` copies each node of `D_s` twice and hangs below it a complete binary tree
  with a leaf for every subset of its bag.

`refExpandStage` reads the header of `D_s`, makes the two calls, lays out the arrays of `D_X` in
the space at `hp`, and writes the 9-word header of `D_X`,
`[rootX, mX, capX, pXPar, pXLeft, pXRight, pXBagLen, pXBag, pXSubBase]`, the input format of
the graft. It also gives a cost bound for `refRemapAllBags` from the module `refineSubsetMod`,
which has no theorem of costs of its own (`refRemapAllBags_meetsO`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp

section RefExpandStage

/-! ## The cost of `refRemapAllBags` -/

/-- The cost of `refRemapAllBags` up to a constant, in every program that places
`refineSubsetMod`. The constant is the same for every word size, program and placement. -/
theorem refRemapAllBags_meetsO :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ}, refineSubsetMod.Placed prog idx →
      Meets ws prog (idx "refRemapAllBags") ((refRemapAllBagsSpec ws).withCost fun d _ =>
        K * (d.ms * (d.B * d.B + 1) + 1)) := by
  refine ⟨400, fun {ws prog idx} hs => ?_⟩
  have hmin := refSelSortMin_meets (ws := ws)
    (hs "refSelSortMin" (fun _ => refSelSortMin) (by first | mem_step | simp [refineSubsetMod]))
  have hsort := refSelSort_meets (Kmin := 45)
    (hs "refSelSort" (fun i => refSelSort (i "refSelSortMin")) (by first | mem_step | simp [refineSubsetMod]))
    hmin
  have hone := refRemapOneBag_meets (Tsort := fun n => (45 + 80) * n * n + 80 * n + 35)
    (hs "refRemapOneBag" (fun i => refRemapOneBag (i "refSelSort")) (by first | mem_step | simp [refineSubsetMod]))
    hsort
  have hone' : Meets ws prog (idx "refRemapOneBag") ((refRemapOneBagSpec ws).withCost
      fun (bag, _) _ => 325 * (bag.length * bag.length + 1)) :=
    hone.withCost_mono fun (bag, _) _ => by
      dsimp only
      have : bag.length ≤ bag.length * bag.length + 1 := by wr_nlinarith
      wr_nlinarith
  have hall := refRemapAllBags_meets
    (hs "refRemapAllBags" (fun i => refRemapAllBags (i "refRemapOneBag"))
      (by first | mem_step | simp [refineSubsetMod]))
    hone'
  refine hall.withCost_mono fun d _ => ?_
  wr_nlinarith

/-! ## The layout of `D_X` -/

/-- The capacity of `D_X`: two copies of each of the `ms` nodes, and a subset tree of
`2 ^ (B + 1) - 1` nodes for each. -/
def refExpandCap (ms B : ℕ) : ℕ :=
  2 * ms + ms * (2 ^ (B + 1) - 1)

/-- The space of `refExpandStage`: four arrays of `capX` words, the bags of `D_X`, the starts of
the subset trees, and the two scratch arrays of `refExpandAllSubsets`. -/
def refExpandSpace (ms B : ℕ) : ℕ :=
  4 * refExpandCap ms B + refExpandCap ms B * B + ms + 2 * (2 ^ (B + 1) - 1)

/-- The space of `refExpandStage`, cut into the arrays of `D_X`. -/
lemma refExpand_block_split (hp ms B : ℕ) :
    Assn.block hp (refExpandSpace ms B) =
      Assn.block hp (refExpandCap ms B) *
      Assn.block (hp + refExpandCap ms B) (refExpandCap ms B) *
      Assn.block (hp + refExpandCap ms B + refExpandCap ms B) (refExpandCap ms B) *
      Assn.block (hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B)
        (refExpandCap ms B) *
      Assn.block (hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B +
        refExpandCap ms B) (refExpandCap ms B * B) *
      Assn.block (hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B +
        refExpandCap ms B + refExpandCap ms B * B) ms *
      Assn.block (hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B +
        refExpandCap ms B + refExpandCap ms B * B + ms) (2 ^ (B + 1) - 1) *
      Assn.block (hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B +
        refExpandCap ms B + refExpandCap ms B * B + ms + (2 ^ (B + 1) - 1))
        (2 ^ (B + 1) - 1) := by
  have h : refExpandSpace ms B = refExpandCap ms B + (refExpandCap ms B + (refExpandCap ms B +
      (refExpandCap ms B + (refExpandCap ms B * B + (ms + ((2 ^ (B + 1) - 1) +
        (2 ^ (B + 1) - 1))))))) := by
    unfold refExpandSpace; ring
  rw [h]
  simp only [Assn.block_add, Nat.add_assoc, mul_assoc]

/-- Two blocks of the same size, one after the other, form one block. -/
lemma refExpand_block_merge (p x : ℕ) :
    Assn.block p x * Assn.block (p + x) x = Assn.block p (2 * x) := by
  rw [two_mul, Assn.block_add]

/-! ## The procedure -/

/-- The expansion stage of `refRefine`. Reads the header of `D_s` at `pOutHdr`, maps its bags
back through `xToV` with `remapP` (`refRemapAllBags`), builds `D_X` in the space at `hp` with
`expandP` (`refExpandAllSubsets`), and writes the header of `D_X` at `pXHdr` with `hdrP`
(`tdWriteHdr9`). Returns the number `mX` of nodes of `D_X`. -/
wram_def refExpandStage (remapP expandP hdrP : ℕ) (pOutHdr, bW, pXToV, hp, pXHdr) {
  rootIn := mem[pOutHdr]
  ms := mem[pOutHdr + 1]
  capIn := mem[pOutHdr + 2]
  pInPar := mem[pOutHdr + 3]
  pInLeft := mem[pOutHdr + 4]
  pInRight := mem[pOutHdr + 5]
  pInBL := mem[pOutHdr + 6]
  pInBag := mem[pOutHdr + 7]
  _r := remapP(ms, bW, pInBL, pInBag, pXToV)
  sub := (1 <<< (bW + 1)) - 1
  capX := 2 * ms + ms * sub
  pXLeft := hp + capX
  pXRight := pXLeft + capX
  pXBL := pXRight + capX
  pXBag := pXBL + capX
  pSubBase := pXBag + capX * bW
  pMasks := pSubBase + ms
  pSubDep := pMasks + sub
  mX := expandP(ms, bW, capIn, rootIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
    capX, hp, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep)
  _h := hdrP(pXHdr, rootIn, mX, capX, hp, pXLeft, pXRight, pXBL, pXBag, pSubBase)
  return mX
}

/-- Input of `refExpandStage`: the root, size and capacity of `D_s`, the stride `B` of its bags,
its flat arrays `out`, the map `xToV`, the bags `bagOf r` of its nodes `r < ms`, and the start
`pOutPar` of the arrays of `D_s` and the end `hpEnd` of its space, as its header holds them. The
two addresses are fields, so that the post names the same arrays as the pre. -/
structure RefExpandStageIn where
  rootIn : ℕ
  ms : ℕ
  capIn : ℕ
  B : ℕ
  out : RcOutTD
  xToV : List ℕ
  bagOf : ℕ → Finset ℕ
  pOutPar : ℕ
  hpEnd : ℕ

/-- The 9-word header of `D_s`, as `tdLeanToShallow` writes it. -/
def refOutHdrList (d : RefExpandStageIn) (pOutPar hpEnd : ℕ) : List ℕ :=
  [d.rootIn, d.ms, d.capIn, pOutPar, pOutPar + d.capIn, pOutPar + d.capIn + d.capIn,
    pOutPar + d.capIn + d.capIn + d.capIn, pOutPar + d.capIn + d.capIn + d.capIn + d.capIn,
    hpEnd]

/-- The facts that `refExpandStage` needs, besides the places of its arrays: the arrays of `D_s`
have their lengths, its bags are the rows of `out.outBag` and are mapped by `xToV`, and its links
point to nodes below `ms`. -/
def RefExpandStagePre (ws : ℕ) (d : RefExpandStageIn) : Prop :=
  1 ≤ d.B ∧ d.rootIn < d.ms ∧ d.ms ≤ d.capIn ∧
  d.out.outPar.length = d.capIn ∧ d.out.outLeft.length = d.capIn ∧
  d.out.outRight.length = d.capIn ∧ d.out.outBL.length = d.capIn ∧
  d.out.outBag.length = d.capIn * d.B ∧
  d.xToV.Nodup ∧
  (∀ r < d.ms,
    (d.bagOf r).card ≤ d.B ∧
    d.out.outBL.getD r 0 = (d.bagOf r).card ∧
    flatRow d.out.outBag d.B r = encodeBagRow d.B (d.bagOf r) ∧
    (∀ a ∈ d.bagOf r, a < d.xToV.length) ∧
    (d.out.outPar.getD r d.capIn < d.capIn → d.out.outPar.getD r d.capIn < d.ms) ∧
    (d.out.outLeft.getD r d.capIn < d.capIn → d.out.outLeft.getD r d.capIn < d.ms) ∧
    (d.out.outRight.getD r d.capIn < d.capIn → d.out.outRight.getD r d.capIn < d.ms)) ∧
  d.capIn * d.B + d.xToV.length + 64 < 2 ^ ws ∧
  refExpandCap d.ms d.B * d.B + d.capIn * d.B + 2 ^ (d.B + 1) + 2 * d.B + 64 < 2 ^ ws

/-- The 9-word header of `D_X` at `hp`, in the input format of the graft:
`[rootX, mX, capX, pXPar, pXLeft, pXRight, pXBagLen, pXBag, pXSubBase]`. -/
def refXHdrList (rootIn mX ms B hp : ℕ) : List ℕ :=
  [rootIn, mX, refExpandCap ms B, hp, hp + refExpandCap ms B,
    hp + refExpandCap ms B + refExpandCap ms B,
    hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B,
    hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B,
    hp + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B + refExpandCap ms B +
      refExpandCap ms B * B]

/-- Specification of `refExpandStage`. The pre owns the header and arrays of `D_s`, the map
`xToV`, the space at `hp` and the header block at `pXHdr`. The post owns `D_s` with its mapped
bags `bagF` (`RemapAllInv`), the arrays of `D_X` (`ExpandAllInv`) and the header of `D_X`. -/
def refExpandStageSpec (ws : ℕ) : Spec RefExpandStageIn where
  pre := fun d args =>
    ⨆ (pOutHdr : ℕ) (pXToV : ℕ) (hp : ℕ) (pXHdr : ℕ),
      ⌜args = [pOutHdr, d.B, pXToV, hp, pXHdr] ∧
        RefExpandStagePre ws d ∧
        hp + refExpandSpace d.ms d.B < 2 ^ ws ∧ pXHdr + 9 < 2 ^ ws⌝ *
      Assn.list pOutHdr (refOutHdrList d d.pOutPar d.hpEnd) *
      rcOutArraysAssn d.pOutPar d.capIn d.out *
      Assn.list pXToV d.xToV *
      Assn.block hp (refExpandSpace d.ms d.B) *
      Assn.block pXHdr 9
  post := fun d args mX =>
    ⨆ (pOutHdr : ℕ) (pXToV : ℕ) (hp : ℕ) (pXHdr : ℕ)
      (bagF : List ℕ) (xPar : List ℕ) (xLeft : List ℕ) (xRight : List ℕ) (xBL : List ℕ)
      (xBag : List ℕ) (subBase : List ℕ),
      ⌜args = [pOutHdr, d.B, pXToV, hp, pXHdr] ∧
        mX = expandSubBase d.out.outBL d.ms d.ms ∧ mX ≤ refExpandCap d.ms d.B ∧
        RemapAllInv d.capIn d.B d.ms d.out.outBag bagF d.xToV d.bagOf d.ms ∧
        ExpandAllInv d.ms d.B d.capIn (refExpandCap d.ms d.B)
          d.out.outPar d.out.outLeft d.out.outRight d.out.outBL bagF
          xPar xLeft xRight xBL xBag subBase d.ms⌝ *
      Assn.list pOutHdr (refOutHdrList d d.pOutPar d.hpEnd) *
      rcOutArraysAssn d.pOutPar d.capIn
        ⟨d.out.outPar, d.out.outLeft, d.out.outRight, d.out.outBL, bagF⟩ *
      Assn.list pXToV d.xToV *
      Assn.list hp xPar *
      Assn.list (hp + refExpandCap d.ms d.B) xLeft *
      Assn.list (hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B) xRight *
      Assn.list (hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B)
        xBL *
      Assn.list (hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B +
        refExpandCap d.ms d.B) xBag *
      Assn.list (hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B +
        refExpandCap d.ms d.B + refExpandCap d.ms d.B * d.B) subBase *
      Assn.block (hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B +
        refExpandCap d.ms d.B + refExpandCap d.ms d.B * d.B + d.ms) (2 * (2 ^ (d.B + 1) - 1)) *
      Assn.list pXHdr (refXHdrList d.rootIn mX d.ms d.B hp)

/-- The cost of `refExpandAllSubsets` in `refineExpandMod_meetsO`, as a named function. A power
of two inside the cost of a hypothesis confuses the tactic `sep_step`, so the meets theorem below
takes the cost in this form. -/
def refExpandAllCost (d : RefExpandAllIn) : ℕ :=
  d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1

theorem refExpandStage_meets {ws : ℕ} {prog : Program} {f remapP expandP hdrP : ℕ}
    {Krm Kex : ℕ}
    (hf : prog.procs[f]? = some (refExpandStage remapP expandP hdrP))
    (hrm : Meets ws prog remapP ((refRemapAllBagsSpec ws).withCost fun d _ =>
      Krm * (d.ms * (d.B * d.B + 1) + 1)))
    (hex : Meets ws prog expandP ((refExpandAllSubsetsSpec ws).withCost fun d _ =>
      Kex * refExpandAllCost d))
    (hhdr : Meets ws prog hdrP ((tdWriteHdr9Spec ws).withCost fun _ _ => 70)) :
    Meets ws prog f ((refExpandStageSpec ws).withCost fun d _ =>
      Krm * (d.ms * (d.B * d.B + 1) + 1) +
      Kex * (d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1) + 300) := by
  sep_enter d with hpre hhp hpX
  obtain ⟨hB1, hroot, hmsc, hparL, hleftL, hrightL, hblL, hbagL, hnd, hrows, hws1, hws2⟩ :=
    hpre
  sep_apply (rcOutArraysAssn_def d.pOutPar d.capIn d.out)
  sep_apply (show Assn.list pOutHdr (refOutHdrList d d.pOutPar d.hpEnd) =
    Assn.list pOutHdr [d.rootIn, d.ms, d.capIn, d.pOutPar, d.pOutPar + d.capIn,
      d.pOutPar + d.capIn + d.capIn, d.pOutPar + d.capIn + d.capIn + d.capIn,
      d.pOutPar + d.capIn + d.capIn + d.capIn + d.capIn, d.hpEnd] from rfl)
  sep_apply refExpand_block_split hp d.ms d.B
  sep_words
  sep_step -- rootIn
  sep_step -- ms
  sep_step -- capIn
  sep_step -- pInPar
  sep_step -- pInLeft
  sep_step -- pInRight
  sep_step -- pInBL
  sep_step -- pInBag
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrootIn hms hcapIn hpInPar
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpInLeft hpInRight hpInBL hpInBag
  subst hrootIn hms hcapIn hpInPar hpInLeft hpInRight hpInBL hpInBag
  have hrows4 : ∀ r < d.ms, (d.bagOf r).card ≤ d.B ∧ d.out.outBL.getD r 0 = (d.bagOf r).card ∧
      flatRow d.out.outBag d.B r = encodeBagRow d.B (d.bagOf r) ∧
      (∀ a ∈ d.bagOf r, a < d.xToV.length) :=
    fun r hr => ⟨(hrows r hr).1, (hrows r hr).2.1, (hrows r hr).2.2.1, (hrows r hr).2.2.2.1⟩
  sep_step from (⟨d.ms, d.capIn, d.B, d.out.outBL, d.out.outBag, d.xToV, d.bagOf⟩ :
    RefRemapAllIn) with hremap
  have hsh : 1 <<< (d.B + 1) = 2 ^ (d.B + 1) := Nat.one_shiftLeft _
  have hpow1 : 1 ≤ 2 ^ (d.B + 1) := Nat.one_le_two_pow
  have h2p : 2 ^ (d.B + 1) < 2 ^ ws := by wr_omega
  have hcapB : refExpandCap d.ms d.B ≤ refExpandCap d.ms d.B * d.B :=
    Nat.le_mul_of_pos_right _ hB1
  have hspace : refExpandSpace d.ms d.B = 4 * refExpandCap d.ms d.B +
      refExpandCap d.ms d.B * d.B + d.ms + 2 * (2 ^ (d.B + 1) - 1) := rfl
  have hcapE : 2 * d.ms + d.ms * (2 ^ (d.B + 1) - 1) = refExpandCap d.ms d.B := rfl
  sep_step -- sub
  rw [hsh] at hsub
  subst hsub
  have hmsub : d.ms * (2 ^ (d.B + 1) - 1) ≤ refExpandCap d.ms d.B := by wr_omega
  sep_step -- capX
  rw [hcapE] at hcapX
  subst hcapX
  sep_step -- pXLeft
  sep_step -- pXRight
  sep_step -- pXBL
  sep_step -- pXBag
  sep_step -- pSubBase
  sep_step -- pMasks
  sep_step -- pSubDep
  have hbagF : bagF.length = d.capIn * d.B := hremap.1
  have hblB : ∀ r < d.ms, d.out.outBL.getD r 0 ≤ d.B := fun r hr => by
    rw [(hrows r hr).2.1]; exact (hrows r hr).1
  have hparR : ∀ r < d.ms, d.out.outPar.getD r d.capIn < d.capIn →
      d.out.outPar.getD r d.capIn < d.ms := fun r hr => (hrows r hr).2.2.2.2.1
  have hleftR : ∀ r < d.ms, d.out.outLeft.getD r d.capIn < d.capIn →
      d.out.outLeft.getD r d.capIn < d.ms := fun r hr => (hrows r hr).2.2.2.2.2.1
  have hrightR : ∀ r < d.ms, d.out.outRight.getD r d.capIn < d.capIn →
      d.out.outRight.getD r d.capIn < d.ms := fun r hr => (hrows r hr).2.2.2.2.2.2
  have hcapLe : 2 * d.ms + d.ms * (2 ^ (d.B + 1) - 1) ≤ refExpandCap d.ms d.B := hcapE.le
  sep_step from (⟨d.ms, d.B, d.capIn, d.rootIn, d.out.outPar, d.out.outLeft, d.out.outRight,
    d.out.outBL, bagF, refExpandCap d.ms d.B⟩ : RefExpandAllIn) with hexpInv hmXle hmXeq
  subst hpXLeft hpXRight hpXBL hpXBag hpSubBase hpMasks hpSubDep
  have hrootW : d.rootIn < 2 ^ ws := by wr_omega
  have hmXW : mX < 2 ^ ws := by wr_omega
  sep_step from (⟨d.rootIn, mX, refExpandCap d.ms d.B, hp, hp + refExpandCap d.ms d.B,
    hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B,
    hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B,
    hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B +
      refExpandCap d.ms d.B,
    hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B +
      refExpandCap d.ms d.B + refExpandCap d.ms d.B * d.B⟩ : WriteHdr9In)
  sep_apply (rcOutArraysAssn_def d.pOutPar d.capIn
    ⟨d.out.outPar, d.out.outLeft, d.out.outRight, d.out.outBL, bagF⟩).symm
  sep_apply (show Assn.list pOutHdr [d.rootIn, d.ms, d.capIn, d.pOutPar, d.pOutPar + d.capIn,
      d.pOutPar + d.capIn + d.capIn, d.pOutPar + d.capIn + d.capIn + d.capIn,
      d.pOutPar + d.capIn + d.capIn + d.capIn + d.capIn, d.hpEnd] =
    Assn.list pOutHdr (refOutHdrList d d.pOutPar d.hpEnd) from rfl)
  sep_apply refExpand_block_merge (hp + refExpandCap d.ms d.B + refExpandCap d.ms d.B +
    refExpandCap d.ms d.B + refExpandCap d.ms d.B + refExpandCap d.ms d.B * d.B + d.ms)
    (2 ^ (d.B + 1) - 1)
  sep_step -- return mX
  simp only [refExpandAllCost]
  wr_omega

/-- The cost of `refExpandStage` up to a constant: the costs of `refRemapAllBags` and of
`refExpandAllSubsets`, `O(ms * B ^ 2 + ms * 2 ^ B * B + 1)`, for callees with the given constants
`Kr` and `Ke`. The constant is the same for every word size and program. -/
theorem refExpandStage_meetsO (Kr Ke : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f remapP expandP hdrP : ℕ},
      prog.procs[f]? = some (refExpandStage remapP expandP hdrP) →
      Meets ws prog remapP ((refRemapAllBagsSpec ws).withCost fun d _ =>
        Kr * (d.ms * (d.B * d.B + 1) + 1)) →
      Meets ws prog expandP ((refExpandAllSubsetsSpec ws).withCost fun d _ =>
        Ke * (d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1)) →
      prog.procs[hdrP]? = some tdWriteHdr9 →
      Meets ws prog f ((refExpandStageSpec ws).withCost fun d _ =>
        K * (d.ms * (d.B * d.B + 1) + d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1)) := by
  refine ⟨Kr + Ke + 300, fun {ws prog f remapP expandP hdrP} hf hKr hKe hhdr => ?_⟩
  have hKe' : Meets ws prog expandP ((refExpandAllSubsetsSpec ws).withCost fun d _ =>
      Ke * refExpandAllCost d) := hKe
  refine (refExpandStage_meets hf hKr hKe' (tdWriteHdr9_meets hhdr)).withCost_mono fun d _ => ?_
  wr_set R := d.ms * (d.B * d.B + 1)
  wr_set E := d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1)
  have h1 : Kr * (R + 1) ≤ Kr * (R + E + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Ke * (E + 1) ≤ Ke * (R + E + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : 300 ≤ 300 * (R + E + 1) := by wr_omega
  wr_nlinarith

/-! ## From the shallow stage to the expansion stage -/

/-- The bag of node `r` of a decomposition on `Fin ms`, and `∅` when `r ≥ ms`. -/
def refBagOf {ms : ℕ} (D : RootedTD (Fin ms)) (r : ℕ) : Finset ℕ :=
  if h : r < ms then D.bag ⟨r, h⟩ else ∅

/-- The decomposition `D_s` that the shallow stage writes meets the pure part of the pre of the
expansion stage, with the bags `refBagOf D`. The bags lie in `Fin |X|` since `D_s` decomposes
the torso on `Fin |X|`, and the links of `D_s` point to its nodes by `FlatOutTDMatches`. -/
lemma refExpand_pre_of_shallow {ws w ms capOut pOutPar hpEnd : ℕ} {G : Graph} {out : RcOutTD}
    {D : RootedTD (Fin ms)} {xToV : List ℕ}
    (hD : D.IsRootedTD G.adj (Finset.range G.n)) (hW : D.WidthAtMost (9 * w + 8))
    (hroot : out.outPar.getD D.tree.root.1 capOut = capOut)
    (hflat : FlatOutTDMatches D out capOut (9 * w + 9))
    (hnd : xToV.Nodup) (hn : G.n = xToV.length)
    (hws1 : capOut * (9 * w + 9) + xToV.length + 64 < 2 ^ ws)
    (hws2 : refExpandCap ms (9 * w + 9) * (9 * w + 9) + capOut * (9 * w + 9) +
      2 ^ (9 * w + 9 + 1) + 2 * (9 * w + 9) + 64 < 2 ^ ws) :
    RefExpandStagePre ws ⟨D.tree.root.1, ms, capOut, 9 * w + 9, out, xToV, refBagOf D, pOutPar,
      hpEnd⟩ := by
  obtain ⟨hms, hparL, hleftL, hrightL, hblL, hbagL, hnode⟩ := hflat
  unfold RefExpandStagePre
  dsimp only
  refine ⟨by wr_omega, D.tree.root.2, hms, hparL, hleftL, hrightL, hblL, hbagL, hnd,
    fun r hr => ?_, hws1, hws2⟩
  have hb : refBagOf D r = D.bag ⟨r, hr⟩ := by simp only [refBagOf, hr, ↓reduceDIte]
  obtain ⟨hbl, hrow, hpar, hleft, hright, -⟩ := hnode ⟨r, hr⟩
  rw [hb]
  refine ⟨hW _, hbl, hrow, fun a ha => ?_, fun hp => ?_, fun hl => ?_, fun hr' => ?_⟩
  · rw [← hn]; exact Finset.mem_range.mp (hD.1 _ ha)
  · by_cases hroot' : (⟨r, hr⟩ : Fin ms) = D.tree.root
    · rw [show r = D.tree.root.1 from congrArg Fin.val hroot', hroot] at hp
      wr_omega
    · obtain ⟨p, hpp⟩ := Option.ne_none_iff_exists'.mp
        (fun h => hroot' ((RootedTree.parent_eq_none_iff _).mp h))
      rw [hpar hroot' p hpp]; exact p.2
  · rcases hleft with h | ⟨h, -⟩
    · simp only at h; wr_omega
    · exact h
  · rcases hright with h | ⟨h, -⟩
    · simp only at h; wr_omega
    · exact h

end RefExpandStage

end MinorDecomp.Dyn
