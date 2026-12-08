module

public import MinorDecomp.Lean.TangleUnbrAlgoStarBuild
public import MinorDecomp.Lean.TangleUnbrAlgoSharedMark
import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Allocating and building the initial star of Lemma 11.4

The standard stored-superbranch initializer partitions already-zero tank
memory and writes its descriptors in constant time. This entry calls it with no
`gMark` array, points the word `gMarkP` of the new descriptor to a shared array of
`capVG` zero words (`mkSBDLayoutG`), and then calls the semantic star builder. So
the tank holds no array of `capVG` words. The specification accounts for all
reserved space and returns the remaining tank.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Allocate a fresh star at `h` with its `gMark` array at `gmP`, and build the star. -/
wram_def connChipStarAlloc (allocP buildP : ℕ)
    (srcDescP, h, edgeP, m, labelP, n, singleP, vP, bP, mapP, hdr,
      capN, capTE, capA, capV, capE, capI, gmP) {
  next := allocP(capN, capTE, capA, capV, capE, capI, 0, h)
  mem[h + 22] := gmP
  z := buildP(srcDescP, h, edgeP, m, labelP, n, singleP, vP, bP, mapP, hdr)
  return next
}

/-- The exact semantic and word conditions of the existing star builder,
with its fresh store replaced by zeroed tank ownership and a shared zero
`gMark` array at `gmP`. The capacities are all run-time arguments. -/
def connChipStarAllocSpec (w : ℕ) : Spec (HGraph ℕ ℕ × ConnChipStarInitIn × ℕ) where
  pre := fun (G,x,rem) args => ⨆ (h : ℕ) (edgeP : ℕ) (labelP : ℕ) (singleP : ℕ)
      (vP : ℕ) (bP : ℕ) (mapP : ℕ) (hdr : ℕ) (scratch : ℕ) (a0 : ℕ) (a1 : ℕ) (gmP : ℕ),
    let y := x.loop
    let S := y.S
    let space := sbdSpace S.capN S.capTE S.capA S.hg.capV S.hg.capE S.hg.capI 0
    ⌜args = [y.srcL.descP,h,edgeP,y.m,labelP,x.vertexLabels.length,singleP,vP,bP,mapP,hdr,
        S.capN,S.capTE,S.capA,S.hg.capV,S.hg.capE,S.hg.capI,gmP] ∧
      y.L = mkSBDLayoutG h S.capN S.capTE S.capA S.hg.capV S.hg.capE S.hg.capI gmP ∧
      S = emptySBDState S.capN S.capTE S.capA S.hg.capV S.hg.capE S.hg.capI S.capVG ∧
      connChipStarSemanticData G x ∧
      connChipStarInitConditions w x edgeP labelP singleP vP bP mapP hdr ∧
      h + space < 2^w ∧ 28 < 2^w ∧ gmP + S.capVG < 2^w⌝ *
    hgAssn y.srcL y.src * Assn.tank h (space+rem) *
    Assn.list edgeP x.edgeLabels * Assn.list labelP x.vertexLabels *
    Assn.list singleP [scratch] * Assn.list vP y.vertices * Assn.list bP y.boundary *
    Assn.list mapP y.mapped * (hdr ↦ a0) * (hdr+1 ↦ a1) * Assn.list gmP (List.replicate S.capVG 0)
  post := fun (G,x,rem) args result => ⨆ (h : ℕ) (edgeP : ℕ) (labelP : ℕ) (singleP : ℕ)
      (vP : ℕ) (bP : ℕ) (mapP : ℕ) (hdr : ℕ) (q : ConnChipStarLoopState) (gmP : ℕ),
    let y := x.loop
    let S := y.S
    let space := sbdSpace S.capN S.capTE S.capA S.hg.capV S.hg.capE S.hg.capI 0
    ⌜args = [y.srcL.descP,h,edgeP,y.m,labelP,x.vertexLabels.length,singleP,vP,bP,mapP,hdr,
        S.capN,S.capTE,S.capA,S.hg.capV,S.hg.capE,S.hg.capI,gmP] ∧
      result = h+space ∧ ConnChipStarLoopInv x.prepared q ∧ q.i = y.m ∧
      (x.result q).StructValid ∧ (x.result q).ValidAdh G⌝ *
    hgAssn y.srcL y.src * sbdAssn y.L (x.result q) * Assn.tank (h+space) rem *
    Assn.list edgeP x.edgeLabels * Assn.list labelP x.vertexLabels *
    Assn.list singleP [q.singleton] * Assn.list vP q.vertices * Assn.list bP q.boundary *
    Assn.list mapP q.mapped * (hdr ↦ q.vLen) * (hdr+1 ↦ q.bLen)

/-- Fresh allocation and semantic star construction reuse the two existing
verified entries and return the exact unused tank, in linear source work. -/
theorem connChipStarAlloc_meets {w : ℕ} {prog : Program} {f allocP buildP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarAlloc allocP buildP))
    (halloc : Meets w prog allocP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hbuild : Meets w prog buildP ((connChipStarBuildSpec w).withCost fun x _ =>
      2000*x.2.loop.src.toHGraph.size + 550*x.2.loop.m + 60*x.2.vertexLabels.length + 2400)) :
    Meets w prog f ((connChipStarAllocSpec w).withCost fun x _ =>
      2000*x.2.1.loop.src.toHGraph.size + 550*x.2.1.loop.m + 60*x.2.1.vertexLabels.length + 3300) := by
  sep_enter ⟨G,x,rem⟩ with hLayout hFresh hData hCond hspace hw28 hgw
  have hSV := hData.1
  have hTE : 1 ≤ x.loop.S.capTE := hSV.teNext_pos.trans hSV.teNext_le
  have hA : 1 ≤ x.loop.S.capA := hSV.adhNext_pos.trans hSV.adhNext_le
  have hI : 1 ≤ x.loop.S.hg.capI := hSV.hg_valid.incNext_pos.trans hSV.hg_valid.incNext_le
  have hdesc : x.loop.L.descP = h := by rw [hLayout]; rfl
  sep_step from (x.loop.S.capN,x.loop.S.capTE,x.loop.S.capA,x.loop.S.hg.capV,
    x.loop.S.hg.capE,x.loop.S.hg.capI,0,rem)
  sep_apply (sbd_alloc_open h x.loop.S.capN x.loop.S.capTE x.loop.S.capA x.loop.S.hg.capV
    x.loop.S.hg.capE x.loop.S.hg.capI)
  sep_step
  sep_apply (sbd_alloc_close h x.loop.S.capN x.loop.S.capTE x.loop.S.capA x.loop.S.hg.capV
    x.loop.S.hg.capE x.loop.S.hg.capI gmP x.loop.S.capVG)
  sep_apply (congrArg (fun L => sbdAssn L
    (emptySBDState x.loop.S.capN x.loop.S.capTE x.loop.S.capA x.loop.S.hg.capV
      x.loop.S.hg.capE x.loop.S.hg.capI x.loop.S.capVG)) hLayout.symm)
  sep_apply (congrArg (sbdAssn x.loop.L) hFresh.symm)
  sep_step from (G,x)
  have hnext : next = h+sbdSpace x.loop.S.capN x.loop.S.capTE x.loop.S.capA
      x.loop.S.hg.capV x.loop.S.hg.capE x.loop.S.hg.capI 0 := by assumption
  refine SE.ret (EvalsTo.reg 18) rfl rfl ?_
  sep_exists h, edgeP, labelP, singleP, vP, bP, mapP, hdr, q, gmP
  simp only [Expr.size]
  wr_omega
  exact hnext

end MinorDecomp
