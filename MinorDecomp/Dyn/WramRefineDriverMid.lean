module

public import MinorDecomp.Dyn.WramRefineDriverFront
public import MinorDecomp.Dyn.WramRefineDriverExpand
public import MinorDecomp.Dyn.WramRefineDriverDfs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The middle of `refRefine`: expansion and blockage search

After the front (`refRefineFront`), `refRefine` runs two stages that do not use each other's
output.

* The expansion stage (`refExpandStage`) maps the bags of `D_s` to the names of the vertices of
  the graph and expands `D_s` into `D_X`, with the header of `D_X` in the input format of the
  graft.
* The blockage search (`refDfsStage`) explores the nodes outside `W` from the appendices of `W`
  and lists the explored nodes and the blockages.

The procedure `refRefineMid` runs both. Its pre takes the facts that the front gives, in a form
that names the choice `lam` of the closure. So the closure `X = lambdaVerts D W lam` in the post
is the same set as in the pre, and the caller can match it with its own.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section RefMid

/-! ## The procedure -/

/-- The middle of `refRefine`: the expansion stage with `expandP` and then the blockage search
with `dfsP`. Returns the number of explored nodes. -/
wram_def refRefineMid (expandP dfsP : ℕ)
    (pOutHdr, bs, pXToV, hp, pXHdr, c, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges,
     pClState, pInX, pProf, pOrder, nApp, pCfg, pStack, pExp, pBlk, pRes, pScr) {
  _m := expandP(pOutHdr, bs, pXToV, hp, pXHdr)
  bD := ell + 1
  nExp := dfsP(c, ell, cap, bD, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pClState, pInX,
    pProf, pOrder, nApp, pCfg, pStack, pExp, pBlk, pRes, pScr)
  return nExp
}

/-! ## The specification -/

/-- The input of `refRefineMid`: the input `d` of the front, the appendices `A`, the choice `lam`
of the closure, the marks and maps of the closure, the torso graph `G`, the shallow
decomposition `D_s` (its root, size, capacity, stride `bs` and arrays `out`), and the profile
array. -/
structure RefMidIn where
  d : RefClosurePhaseIn
  A : List (Fin d.m)
  lam : Fin d.m → ℕ × FinGraph
  inXF : List ℕ
  xToVF : List ℕ
  vToXF : List ℕ
  G : Graph
  K : ℕ
  rootOut : ℕ
  ms : ℕ
  capOut : ℕ
  bs : ℕ
  pOutPar : ℕ
  out : RcOutTD
  profF : List ℕ

/-- **Specification of `refRefineMid`.**

* Pre: the input facts of `refRefine`, the appendices `A`, the closure `X = lambdaVerts D W lam`
  with its marks, the shallow decomposition of the torso graph `G` with stride
  `bs = 9 (2k + 1) + 9`, the valid profile rows of `W`, and bounds on the word size. The memory
  holds the header and arrays of `D_s`, the map `xToV`, the space of the expansion at `hp`, the
  header block of `D_X`, the arrays that the search reads, the order `App(W) ++ W`, and the
  blocks of the search.
* Post: a decomposition `Dsh` of `G` that the arrays of `D_s` hold, the facts of the expansion
  (`RemapAllInv`, `ExpandAllInv`) with the header of `D_X`, and the facts of the search
  (`RefDfsDone`). The return value is the number of explored nodes. -/
noncomputable def refRefineMidSpec (ws : ℕ) : Spec RefMidIn where
  pre := fun d args =>
    ⨆ (pOutHdr : ℕ) (hpEnd : ℕ) (pXToV : ℕ) (hp : ℕ) (pXHdr : ℕ) (pInX : ℕ) (pProf : ℕ)
      (pOrder : ℕ) (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [pOutHdr, d.d.h.ell_aut, pXToV, hp, pXHdr, d.d.h.cCl, d.d.h.ell_aut, d.d.h.cap,
          d.d.h.Scl, d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen, d.d.h.pBag,
          d.d.h.pEdges, d.d.h.pClState, pInX, pProf, pOrder, d.A.length, pCfg, pStack, pExp,
          pBlk, pRes, pScr] ∧
        d.bs = 9 * (2 * d.d.k + 1) + 9 ∧
        RefDynValid d.d.M d.d.k d.d.φ d.d.h d.d.a d.d.s d.d.D d.d.nid d.d.Wl.toFinset ∧
        RefPrefixOk d.d.D d.d.Wl ∧
        d.A.Nodup ∧ (∀ y, y ∈ d.A ↔ y ∈ d.d.D.tree.appendices d.d.Wl.toFinset) ∧
        (∀ hAT : d.d.D.IsAnnotatedTD d.d.s.adj (Finset.range d.d.s.n),
          IsLambdaOn (leanSmallClosureC d.d.k) d.d.D hAT
            (d.d.D.tree.appendices d.d.Wl.toFinset) d.lam) ∧
        MarkSetRep d.d.s.n d.inXF d.xToVF d.vToXF (lambdaVerts d.d.D d.d.Wl.toFinset d.lam) ∧
        d.G.n = d.xToVF.length ∧
        RefShallowTD (2 * d.d.k + 1) d.G d.K d.rootOut d.ms d.capOut d.out ∧
        d.out.outPar.getD d.rootOut d.capOut = d.capOut ∧
        d.profF.length = d.d.h.cap * ((dynEllAut d.d.k + 1) * (dynEllAut d.d.k + 1)) ∧
        (∀ v ∈ d.d.Wl.toFinset, ProfRowValid d.d.s.adj (Finset.range d.d.s.n)
          (lambdaVerts d.d.D d.d.Wl.toFinset d.lam) d.d.D (dynEllAut d.d.k + 1) d.profF
          d.d.nid v) ∧
        hp + refExpandSpace d.ms d.bs < 2 ^ ws ∧ pXHdr + 9 < 2 ^ ws ∧
        d.capOut * (9 * (2 * d.d.k + 1) + 9) + d.xToVF.length + 64 < 2 ^ ws ∧
        refExpandCap d.ms (9 * (2 * d.d.k + 1) + 9) * (9 * (2 * d.d.k + 1) + 9) +
          d.capOut * (9 * (2 * d.d.k + 1) + 9) + 2 ^ (9 * (2 * d.d.k + 1) + 9 + 1) +
          2 * (9 * (2 * d.d.k + 1) + 9) + 64 < 2 ^ ws ∧
        d.d.h.cap * dynScl d.d.k + d.d.h.cap * (dynBagCap d.d.k * dynBagCap d.d.k) + d.d.s.n +
          clMaxVerts (leanSmallClosureC d.d.k) (dynEllAut d.d.k) *
            clMaxVerts (leanSmallClosureC d.d.k) (dynEllAut d.d.k) + 2 * dynBagCap d.d.k + 128 <
          2 ^ ws ∧
        pCfg + 16 < 2 ^ ws ∧ pRes + 3 < 2 ^ ws⌝ *
      Assn.list pOutHdr [d.rootOut, d.ms, d.capOut, d.pOutPar, d.pOutPar + d.capOut,
        d.pOutPar + d.capOut + d.capOut, d.pOutPar + d.capOut + d.capOut + d.capOut,
        d.pOutPar + d.capOut + d.capOut + d.capOut + d.capOut, hpEnd] *
      rcOutArraysAssn d.pOutPar d.capOut d.out *
      Assn.list pXToV d.xToVF *
      Assn.block hp (refExpandSpace d.ms d.bs) *
      Assn.block pXHdr 9 *
      Assn.list d.d.h.pPar d.d.a.par * Assn.list d.d.h.pLeft d.d.a.left *
      Assn.list d.d.h.pRight d.d.a.right * Assn.list d.d.h.pBagLen d.d.a.bagLen *
      Assn.list d.d.h.pBag d.d.a.bag * Assn.list d.d.h.pEdges d.d.a.edges *
      Assn.list d.d.h.pClState d.d.a.clState * Assn.list pInX d.inXF *
      Assn.block pCfg 16 * Assn.list pProf d.profF *
      Assn.list pOrder ((d.A ++ d.d.Wl).map d.d.nid) *
      Assn.block pStack d.d.h.cap * Assn.block pExp d.d.h.cap * Assn.block pBlk d.d.h.cap *
      Assn.block pRes 3 * Assn.block pScr (2 * (dynEllAut d.d.k + 1))
  post := fun d args r =>
    ⨆ (pOutHdr : ℕ) (hpEnd : ℕ) (pXToV : ℕ) (hp : ℕ) (pXHdr : ℕ) (pInX : ℕ) (pProf : ℕ)
      (pOrder : ℕ) (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ)
      (Dsh : RootedTD (Fin d.ms)) (mX : ℕ) (bagF : List ℕ) (xPar : List ℕ) (xLeft : List ℕ)
      (xRight : List ℕ) (xBL : List ℕ) (xBag : List ℕ) (subBase : List ℕ)
      (stF : RefLazyDfsState),
      ⌜args = [pOutHdr, d.d.h.ell_aut, pXToV, hp, pXHdr, d.d.h.cCl, d.d.h.ell_aut, d.d.h.cap,
          d.d.h.Scl, d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen, d.d.h.pBag,
          d.d.h.pEdges, d.d.h.pClState, pInX, pProf, pOrder, d.A.length, pCfg, pStack, pExp,
          pBlk, pRes, pScr] ∧
        r = stF.dfs.nExp ∧ stF.dfs.top = 0 ∧
        Dsh.IsRootedTD d.G.adj (Finset.range d.G.n) ∧ Dsh.tree.IsBinary ∧
        Dsh.WidthAtMost (9 * (2 * d.d.k + 1) + 8) ∧
        Dsh.tree.height Dsh.tree.root ≤ 24 * Nat.log 2 d.K + 25 ∧
        (∀ ℓ : ℕ, tdPotential ℓ Dsh ≤ gFun ℓ (9 * (2 * d.d.k + 1) + 9) * (18 * d.K)) ∧
        Dsh.tree.root.1 = d.rootOut ∧
        FlatOutTDMatches Dsh d.out d.capOut (9 * (2 * d.d.k + 1) + 9) ∧
        mX = expandSubBase d.out.outBL d.ms d.ms ∧ mX ≤ refExpandCap d.ms d.bs ∧
        RemapAllInv d.capOut d.bs d.ms d.out.outBag bagF d.xToVF (refBagOf Dsh) d.ms ∧
        ExpandAllInv d.ms d.bs d.capOut (refExpandCap d.ms d.bs)
          d.out.outPar d.out.outLeft d.out.outRight d.out.outBL bagF
          xPar xLeft xRight xBL xBag subBase d.ms ∧
        RefDfsDone d.d.s.adj (Finset.range d.d.s.n) (lambdaVerts d.d.D d.d.Wl.toFinset d.lam)
          d.d.D d.d.Wl.toFinset d.d.nid
          ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n, d.d.a.par, d.d.a.left,
            d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState, d.inXF⟩ stF⌝ *
      Assn.list pOutHdr [d.rootOut, d.ms, d.capOut, d.pOutPar, d.pOutPar + d.capOut,
        d.pOutPar + d.capOut + d.capOut, d.pOutPar + d.capOut + d.capOut + d.capOut,
        d.pOutPar + d.capOut + d.capOut + d.capOut + d.capOut, hpEnd] *
      rcOutArraysAssn d.pOutPar d.capOut
        ⟨d.out.outPar, d.out.outLeft, d.out.outRight, d.out.outBL, bagF⟩ *
      Assn.list pXToV d.xToVF *
      Assn.list hp xPar *
      Assn.list (hp + refExpandCap d.ms d.bs) xLeft *
      Assn.list (hp + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs) xRight *
      Assn.list (hp + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs)
        xBL *
      Assn.list (hp + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs +
        refExpandCap d.ms d.bs) xBag *
      Assn.list (hp + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs +
        refExpandCap d.ms d.bs + refExpandCap d.ms d.bs * d.bs) subBase *
      Assn.block (hp + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs + refExpandCap d.ms d.bs +
        refExpandCap d.ms d.bs + refExpandCap d.ms d.bs * d.bs + d.ms) (2 * (2 ^ (d.bs + 1) - 1)) *
      Assn.list pXHdr (refXHdrList d.rootOut mX d.ms d.bs hp) *
      Assn.list d.d.h.pPar d.d.a.par * Assn.list d.d.h.pLeft d.d.a.left *
      Assn.list d.d.h.pRight d.d.a.right * Assn.list d.d.h.pBagLen d.d.a.bagLen *
      Assn.list d.d.h.pBag d.d.a.bag * Assn.list d.d.h.pEdges d.d.a.edges *
      Assn.list d.d.h.pClState d.d.a.clState * Assn.list pInX d.inXF *
      Assn.block pCfg 16 * Assn.list pProf stF.profFlat *
      Assn.list pOrder ((d.A ++ d.d.Wl).map d.d.nid) *
      Assn.list pStack stF.dfs.stack * Assn.list pExp stF.dfs.explored *
      Assn.list pBlk stF.dfs.blocks * Assn.list pRes [0, stF.dfs.nExp, stF.dfs.nBlk] *
      Assn.block pScr (2 * (dynEllAut d.d.k + 1))

/-! ## The proof -/

/-- The cost of the expansion stage, as a named function: a power of two inside the cost of a
hypothesis confuses `sep_step`. -/
def refExpandStageCost (d : RefExpandStageIn) : ℕ :=
  d.ms * (d.B * d.B + 1) + d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1

/-- The cost of the expansion stage of `refRefineMid`. -/
def refMidExpandCost (d : RefMidIn) : ℕ :=
  d.ms * (d.bs * d.bs + 1) + d.ms * ((2 ^ (d.bs + 1) - 1) * (d.bs + 1) + 1) + 1

/-- The cost of the blockage search of `refRefineMid`. -/
noncomputable def refMidDfsCost (d : RefMidIn) : ℕ :=
  (refDfsReach d.d.s.adj (Finset.range d.d.s.n) (lambdaVerts d.d.D d.d.Wl.toFinset d.lam) d.d.D
    d.d.Wl.toFinset).card * refComputeProfCost (leanSmallClosureC d.d.k) (dynEllAut d.d.k) +
    d.A.length + 1

set_option maxHeartbeats 1000000 in
/-- `refRefineMid` meets `refRefineMidSpec`, with the costs of its two stages and a constant.
The search runs on the nodes `Fin m` for every `m`, so its hypothesis has one constant for every
type of nodes. -/
theorem refRefineMid_meets {ws : ℕ} {prog : Program} {f expandP dfsP : ℕ} {Ke Kd : ℕ}
    (hf : prog.procs[f]? = some (refRefineMid expandP dfsP))
    (hexp : Meets ws prog expandP ((refExpandStageSpec ws).withCost fun d _ =>
      Ke * refExpandStageCost d))
    (hdfs : ∀ (V : Type) [Fintype V] [DecidableEq V], Meets ws prog dfsP
      ((refDfsStageSpec (V := V) ws).withCost fun d _ => Kd * refDfsStageCost d)) :
    Meets ws prog f ((refRefineMidSpec ws).withCost fun d _ =>
      Ke * refMidExpandCost d + Kd * refMidDfsCost d + 50) := by
  sep_enter d with hbs hv hW hAnd hAmem hlamOn hmark hGn hsh hroot hprofL hrows hwsE hpX hws1
    hws2 hwsD hpC hpR
  obtain ⟨-, hk, -, hell, -, hcCl, -, -, -, -, hScl, -, -, hM⟩ := hv.params
  obtain ⟨Dsh, hDis, hbin, hwid, hht, hpot, hrootEq, hflat⟩ := hsh
  have hpreE := refExpand_pre_of_shallow (ws := ws) (w := 2 * d.d.k + 1) (pOutPar := d.pOutPar)
    (hpEnd := hpEnd) hDis hwid
    (by rw [hrootEq]; exact hroot) hflat hmark.2.2.2.2.1 hGn hws1 hws2
  rw [hrootEq, ← hbs] at hpreE
  have hbsE : d.d.h.ell_aut = d.bs := by
    rw [hell, hbs]; unfold dynEllAut leanDynWidth; wr_omega
  sep_apply (show Assn.list pOutHdr [d.rootOut, d.ms, d.capOut, d.pOutPar, d.pOutPar + d.capOut,
      d.pOutPar + d.capOut + d.capOut, d.pOutPar + d.capOut + d.capOut + d.capOut,
      d.pOutPar + d.capOut + d.capOut + d.capOut + d.capOut, hpEnd] =
    Assn.list pOutHdr (refOutHdrList ⟨d.rootOut, d.ms, d.capOut, d.bs, d.out, d.xToVF,
      refBagOf Dsh, d.pOutPar, hpEnd⟩ d.pOutPar hpEnd) from rfl)
  sep_step from (⟨d.rootOut, d.ms, d.capOut, d.bs, d.out, d.xToVF, refBagOf Dsh, d.pOutPar,
    hpEnd⟩ : RefExpandStageIn) with hae hrm hex hmxle
  sep_apply (show Assn.list pOutHdr (refOutHdrList ⟨d.rootOut, d.ms, d.capOut, d.bs, d.out,
      d.xToVF, refBagOf Dsh, d.pOutPar, hpEnd⟩ d.pOutPar hpEnd) =
    Assn.list pOutHdr [d.rootOut, d.ms, d.capOut, d.pOutPar, d.pOutPar + d.capOut,
      d.pOutPar + d.capOut + d.capOut, d.pOutPar + d.capOut + d.capOut + d.capOut,
      d.pOutPar + d.capOut + d.capOut + d.capOut + d.capOut, hpEnd] from rfl)
  sep_step -- bD
  subst hbD
  -- The facts for the search.
  have hne : d.d.Wl.toFinset.Nonempty := (List.toFinset_nonempty_iff d.d.Wl).mpr hW.ne
  obtain ⟨qsOf, hro⟩ := refDfsROValid_of_dyn hv hW.isPrefix hne (hlamOn hv.isAnn) hmark hwsD
  have hro' : RefDfsROValid ws d.d.s.adj (Finset.range d.d.s.n)
      (lambdaVerts d.d.D d.d.Wl.toFinset d.lam) d.d.D hv.isAnn d.d.Wl.toFinset
      (refClosureRun (leanSmallClosureC d.d.k) (dynEllAut d.d.k) d.d.D hv.isAnn hv.isBin)
      d.d.nid qsOf ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩ := hro
  clear hro
  have hroB : RefDfsROData.B
        ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩ = d.d.h.ell_aut + 1 := by rw [hell]; rfl
  have hroS : RefDfsROData.S_cl ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩ = d.d.h.Scl := by rw [hScl]; rfl
  sep_apply (show Assn.list d.d.h.pPar d.d.a.par * Assn.list d.d.h.pLeft d.d.a.left *
      Assn.list d.d.h.pRight d.d.a.right * Assn.list d.d.h.pBagLen d.d.a.bagLen *
      Assn.list d.d.h.pBag d.d.a.bag * Assn.list d.d.h.pEdges d.d.a.edges *
      Assn.list d.d.h.pClState d.d.a.clState * Assn.list pInX d.inXF =
    refDfsROArrays ⟨d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen,
        d.d.h.pBag, d.d.h.pEdges, d.d.h.pClState, pInX, pProf⟩
        ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩ from rfl)
  sep_apply (show Assn.block pScr (2 * (dynEllAut d.d.k + 1)) =
    Assn.block pScr (2 * RefDfsROData.B
        ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩) from rfl)
  sep_apply (show Assn.list pOrder ((d.A ++ d.d.Wl).map d.d.nid) =
    Assn.list pOrder (d.A.map d.d.nid ++ d.d.Wl.map d.d.nid) by rw [List.map_append])
  have hdfsM := hdfs (Fin d.d.m)
  sep_step from (⟨d.d.s.adj, Finset.range d.d.s.n, lambdaVerts d.d.D d.d.Wl.toFinset d.lam,
    d.d.D, hv.isAnn, d.d.Wl.toFinset, hW.isPrefix,
    refClosureRun (leanSmallClosureC d.d.k) (dynEllAut d.d.k) d.d.D hv.isAnn hv.isBin, d.d.nid,
    qsOf, ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩,
        ⟨d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen,
        d.d.h.pBag, d.d.h.pEdges, d.d.h.pClState, pInX, pProf⟩, d.A, d.d.Wl.map d.d.nid, d.profF⟩ :
      RefDfsStageIn (Fin d.d.m)) with ha1 ha2 htop0 hdone
  -- The memory of the post.
  sep_apply (show refDfsROArrays ⟨d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen,
        d.d.h.pBag, d.d.h.pEdges, d.d.h.pClState, pInX, pProf⟩
        ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩ =
    Assn.list d.d.h.pPar d.d.a.par * Assn.list d.d.h.pLeft d.d.a.left *
      Assn.list d.d.h.pRight d.d.a.right * Assn.list d.d.h.pBagLen d.d.a.bagLen *
      Assn.list d.d.h.pBag d.d.a.bag * Assn.list d.d.h.pEdges d.d.a.edges *
      Assn.list d.d.h.pClState d.d.a.clState * Assn.list pInX d.inXF from rfl)
  sep_apply (Assn.list_le_block (a := pCfg) (n := 16)
    (l := refDfsCfgList ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩
        ⟨d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen,
        d.d.h.pBag, d.d.h.pEdges, d.d.h.pClState, pInX, pProf⟩) rfl)
  sep_apply (show Assn.block pScr (2 * RefDfsROData.B
        ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩) =
    Assn.block pScr (2 * (dynEllAut d.d.k + 1)) from rfl)
  sep_apply (show Assn.list pOrder (d.A.map d.d.nid ++ d.d.Wl.map d.d.nid) =
    Assn.list pOrder ((d.A ++ d.d.Wl).map d.d.nid) by rw [List.map_append])
  have hcE : refExpandStageCost ⟨d.rootOut, d.ms, d.capOut, d.bs, d.out, d.xToVF, refBagOf Dsh,
      d.pOutPar, hpEnd⟩ = refMidExpandCost d := rfl
  have hcD : refDfsStageCost (⟨d.d.s.adj, Finset.range d.d.s.n,
      lambdaVerts d.d.D d.d.Wl.toFinset d.lam, d.d.D, hv.isAnn, d.d.Wl.toFinset, hW.isPrefix,
      refClosureRun (leanSmallClosureC d.d.k) (dynEllAut d.d.k) d.d.D hv.isAnn hv.isBin, d.d.nid,
      qsOf, ⟨leanSmallClosureC d.d.k, dynEllAut d.d.k, d.d.h.cap, d.d.s.n,
        d.d.a.par, d.d.a.left, d.d.a.right, d.d.a.bagLen, d.d.a.bag, d.d.a.edges, d.d.a.clState,
        d.inXF⟩,
        ⟨d.d.h.pPar, d.d.h.pLeft, d.d.h.pRight, d.d.h.pBagLen,
        d.d.h.pBag, d.d.h.pEdges, d.d.h.pClState, pInX, pProf⟩, d.A, d.d.Wl.map d.d.nid, d.profF⟩ :
        RefDfsStageIn (Fin d.d.m)) = refMidDfsCost d := rfl
  have hcE' := Nat.mul_le_mul_left Ke hcE.le
  have hcD' := Nat.mul_le_mul_left Kd hcD.le
  sep_step -- return
  sep_exists pOutHdr, hpEnd, pXToV, hp, pXHdr, pInX, pProf, pOrder, pCfg, pStack, pExp, pBlk,
    pRes, pScr, Dsh, expandSubBase d.out.outBL d.ms d.ms, bagF, xPar, xLeft, xRight, xBL, xBag,
    subBase, stF

/-- The cost of `refRefineMid` up to a constant: the expansion stage and the blockage search. -/
noncomputable def refMidCost (d : RefMidIn) : ℕ :=
  refMidExpandCost d + refMidDfsCost d

/-- The cost form of `refRefineMid_meets`, for stages with the given constants `Ke` and `Kd`.
The search stage needs its constant for every type of nodes, as `refDfsStage_meetsO` gives it.
The constant is the same for every word size and program. -/
theorem refRefineMid_meetsO (Ke Kd : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f expandP dfsP : ℕ},
      prog.procs[f]? = some (refRefineMid expandP dfsP) →
      Meets ws prog expandP ((refExpandStageSpec ws).withCost fun d _ =>
        Ke * refExpandStageCost d) →
      (∀ (V : Type) [Fintype V] [DecidableEq V], Meets ws prog dfsP
        ((refDfsStageSpec (V := V) ws).withCost fun d _ => Kd * refDfsStageCost d)) →
      Meets ws prog f ((refRefineMidSpec ws).withCost fun d _ => K * refMidCost d) := by
  refine ⟨Ke + Kd + 50, fun hf hKe hKd =>
    (refRefineMid_meets hf hKe hKd).withCost_mono fun d _ => ?_⟩
  unfold refMidCost
  have h1 : 1 ≤ refMidExpandCost d := by unfold refMidExpandCost; wr_omega
  wr_set a := refMidExpandCost d
  wr_set b := refMidDfsCost d
  have ha : Ke * a ≤ Ke * (a + b) := Nat.mul_le_mul_left _ (by wr_omega)
  have hb : Kd * b ≤ Kd * (a + b) := Nat.mul_le_mul_left _ (by wr_omega)
  have hR : (Ke + Kd + 50) * (a + b) = Ke * (a + b) + Kd * (a + b) + 50 * (a + b) := by ring
  wr_omega

end RefMid

end MinorDecomp.Dyn
