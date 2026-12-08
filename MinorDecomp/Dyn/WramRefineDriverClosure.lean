module

public import MinorDecomp.Dyn.WramRefineDriverZetaPre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The closure phase of `refRefine`

Step 1 of `refRefine` finds a weight-minimal small closure `X` of the prefix `W`. It runs three
stages on the arrays of the dynamic structure.

* `refPrepStage` lists the appendices `App(W)`, writes the order `App(W) ++ W` and the appendix
  marks.
* `refZetaCfgBuild` writes the 22-word configuration of the closure DP.
* `refZetaStage` runs the closure DP and its traceback, and marks `X`.

The phase `refClosurePhase` runs the three in a row. It places the scratch of the DP right after
its tables, using the sizes that the configuration holds. Its post (`refClosurePhaseSpec`) is the
post of `refZetaStage` for the context `refZetaCtx` of the dynamic structure, with the list `A`
of the appendices. It writes `[|A|, |X|]` at `pRes`. The closure DP reads the depths of the nodes
of `W ∪ App(W)` in the array `dep`, so the pre asks for them there. The other entries of `dep` may
hold anything.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section RefClosurePhase

/-- The run of the closure DP: reads the sizes of the tables from the configuration at `pCfg`,
places the scratch of the DP right after the tables, and calls `zetaP`. -/
wram_def refClosureZetaRun (zetaP : ℕ)
    (pCfg, pOrder, ordLen, root, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, cap) {
  tabCap := mem[pCfg + 5]
  z := mem[pCfg + 6]
  tz := tabCap * z
  pScr := pTabs + cap * tz
  nX := zetaP(pCfg, pOrder, ordLen, root, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr)
  return nX
}

/-- The closure phase of `refRefine`: the prep stage with `prepP`, the configuration with
`cfgP`, and the closure DP with `runP` (`refClosureZetaRun`). Writes the number of appendices
and the size of `X` at `pRes`. -/
wram_def refClosurePhase (prepP cfgP runP : ℕ)
    (k, c, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pClState, root,
     pW, kW, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX,
     pRes) {
  nApp := prepP(pW, kW, pLeft, pRight, pMark, cap, pOrder, pIsApp)
  _z := cfgP(k, c, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pClState,
    pIsApp, pCfgZ)
  ordLen := nApp + kW
  nX := runP(pCfgZ, pOrder, ordLen, root, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX,
    cap)
  mem[pRes] := nApp
  mem[pRes + 1] := nX
  return 0
}

section RefClosureZetaRun

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The input of `refClosureZetaRun`: the input `z` of the closure DP, the capacity `cap` of the
decomposition, and a bound `budget` on the cost of the DP. -/
structure RefZetaRunIn (V : Type*) [Fintype V] [DecidableEq V] where
  z : RefZetaStageIn V
  cap : ℕ
  budget : ℕ

/-- Specification of `refClosureZetaRun`: the one of `refZetaStage`, with the scratch right after
the tables. -/
noncomputable def refClosureZetaRunSpec (ws : ℕ) : Spec (RefZetaRunIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ)
      (pXToV : ℕ) (pVToX : ℕ),
      ⌜args = [pCfg, pOrder, d.z.dp.ordV.length, d.z.dp.ctx.nid d.z.dp.ctx.AT.tree.root, pTabs,
          pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, d.cap] ∧
        RefZetaStagePre ws d.z ∧ d.cap = d.z.dp.ctx.cfg.cap ∧ 1 ≤ d.cap ∧
        refZetaRunCost d.z ≤ d.budget ∧
        pTabs + d.cap * (d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z) +
          zetaCfgScrWords d.z.dp.ctx.cfg < 2 ^ ws⌝ *
      d.z.dp.ctx.heap pCfg *
      Assn.list pOrder (d.z.dp.ordV.map d.z.dp.ctx.nid) *
      Assn.list pTabs d.z.dp.tabs0 *
      Assn.list pLens d.z.dp.lens0 *
      Assn.list pSelIdx d.z.selIdx0 *
      Assn.list pLamIdx d.z.lamIdx0 *
      Assn.list pInX d.z.inX0 *
      Assn.block pXToV d.z.n *
      Assn.list pVToX d.z.vToX0 *
      Assn.block (pTabs + d.cap * (d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z))
        (zetaCfgScrWords d.z.dp.ctx.cfg)
  post := fun d args nXOut =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ)
      (pXToV : ℕ) (pVToX : ℕ) (tabsF : List ℕ) (lensF : List ℕ)
      (selIdxF : List ℕ) (lamIdxF : List ℕ) (inXF : List ℕ) (xToVF : List ℕ) (vToXF : List ℕ),
      ⌜args = [pCfg, pOrder, d.z.dp.ordV.length, d.z.dp.ctx.nid d.z.dp.ctx.AT.tree.root, pTabs,
          pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, d.cap] ∧
        nXOut = xToVF.length ∧
        ∃ esOf qsOf, RefZetaStageOut ws d.z tabsF lensF esOf qsOf selIdxF lamIdxF inXF xToVF
          vToXF⌝ *
      d.z.dp.ctx.heap pCfg *
      Assn.list pOrder (d.z.dp.ordV.map d.z.dp.ctx.nid) *
      Assn.list pTabs tabsF *
      Assn.list pLens lensF *
      Assn.list pSelIdx selIdxF *
      Assn.list pLamIdx lamIdxF *
      Assn.list pInX inXF *
      Assn.list pXToV xToVF *
      Assn.block (pXToV + xToVF.length) (d.z.n - xToVF.length) *
      Assn.list pVToX vToXF *
      Assn.block (pTabs + d.cap * (d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z))
        (zetaCfgScrWords d.z.dp.ctx.cfg)

set_option maxHeartbeats 1000000 in
/-- `refClosureZetaRun` meets its specification: two reads, two products and the call. -/
theorem refClosureZetaRun_meets {ws : ℕ} {prog : Program} {f zetaP : ℕ} {Kz : ℕ}
    (hf : prog.procs[f]? = some (refClosureZetaRun zetaP))
    (hzeta : Meets ws prog zetaP ((refZetaStageSpec (V := V) ws).withCost fun d _ =>
      Kz * refZetaRunCost d)) :
    Meets ws prog f ((refClosureZetaRunSpec (V := V) ws).withCost fun d _ =>
      Kz * d.budget + 40) := by
  sep_enter d with hpre hcap hcap1 hbud hscr
  have hcfg_len : (encodeZetaCfg d.z.dp.ctx.cfg).length = 22 := encodeZetaCfg_length _
  have hH : ZetaTDCtx.heap pCfg d.z.dp.ctx =
      Assn.list pCfg (encodeZetaCfg d.z.dp.ctx.cfg) *
      Assn.list d.z.dp.ctx.cfg.pPar d.z.dp.ctx.parList *
      Assn.list d.z.dp.ctx.cfg.pLeft d.z.dp.ctx.leftList *
      Assn.list d.z.dp.ctx.cfg.pRight d.z.dp.ctx.rightList *
      Assn.list d.z.dp.ctx.cfg.pBagLen d.z.dp.ctx.blList *
      Assn.list d.z.dp.ctx.cfg.pBag d.z.dp.ctx.bagFlat *
      Assn.list d.z.dp.ctx.cfg.pEdges d.z.dp.ctx.edgesFlat *
      Assn.list d.z.dp.ctx.cfg.pDep d.z.dp.ctx.depList *
      Assn.list d.z.dp.ctx.cfg.pClState d.z.dp.ctx.clStateFlat *
      Assn.list d.z.dp.ctx.cfg.pIsApp d.z.dp.ctx.isAppList := rfl
  sep_apply hH
  sep_step -- tabCap
  sep_step -- z
  have e5 : tabCap = d.z.dp.ctx.cfg.tabCap := htabCap
  have e6 : z = d.z.dp.ctx.cfg.Z := hz
  clear htabCap hz
  subst e5 e6
  have hTZc : d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z ≤
      d.cap * (d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z) := Nat.le_mul_of_pos_left _ hcap1
  have hPT : pTabs + d.cap * (d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z) < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hscr
  have hCT : d.cap * (d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z) < 2 ^ ws :=
    lt_of_le_of_lt (Nat.le_add_left _ _) hPT
  have hTZ : d.z.dp.ctx.cfg.tabCap * d.z.dp.ctx.cfg.Z < 2 ^ ws := lt_of_le_of_lt hTZc hCT
  sep_step -- tz
  subst htz
  sep_step -- pScr
  subst hpScr
  have hcost : Kz * refZetaRunCost d.z ≤ Kz * d.budget := Nat.mul_le_mul_left _ hbud
  sep_apply hH.symm
  sep_step from d.z
  sep_step

end RefClosureZetaRun

universe u

/-- `refClosureZetaRun_meets` with one constant for every vertex type `V`, word size and
program, from the given constant `Kz` of the closure stage (`refZetaStage_meetsO`). -/
theorem refClosureZetaRun_meetsO (Kz : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f zetaP : ℕ},
      prog.procs[f]? = some (refClosureZetaRun zetaP) →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog zetaP ((refZetaStageSpec (V := V) ws).withCost fun d _ =>
          Kz * refZetaRunCost d)) →
      ∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog f ((refClosureZetaRunSpec (V := V) ws).withCost fun d _ =>
          K * d.budget + 40) :=
  ⟨Kz, fun hf hK V _ _ => refClosureZetaRun_meets hf (hK V)⟩

/-- The input of the closure phase: the graph `s` with the formula `φ`, the parameters `M` and
`k`, the decomposition `D` with its node names `nid`, the prefix `Wl`, and the header `h` with
the arrays `a` of the dynamic structure. -/
structure RefClosurePhaseIn where
  numColors : ℕ
  φ : MSO2Formula numColors
  s : ColoredGraph numColors
  M : ℕ
  k : ℕ
  m : ℕ
  D : AnnotatedTD (Fin m)
  nid : Fin m → ℕ
  Wl : List (Fin m)
  h : DynHdr
  a : DynTDArrays

/-- The words of the tables of the closure DP and of its scratch, for the dynamic structure
`h` at `k`. -/
def refZetaTabWords (k : ℕ) (h : DynHdr) : ℕ :=
  let cfg := (refZetaCfgIn k h 0).cfg
  h.cap * (cfg.tabCap * cfg.Z) + zetaCfgScrWords cfg

/-- The bound on the word size that the closure phase needs, besides the place of the tables. -/
def refClosureWords (k : ℕ) (h : DynHdr) (n m kW : ℕ) : ℕ :=
  let cfg := (refZetaCfgIn k h 0).cfg
  refZetaTabWords k h + h.cap * cfg.clRowW + h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) +
    (leanSmallClosureC k + dynEllAut k + 1) * (leanSmallClosureC k + dynEllAut k + 1) +
    cfg.tabCap + bkMaxNodes (leanSmallClosureC k + dynEllAut k) + leanSmallClosureC k * m +
    2 * n + 3 * kW + h.cap + 1024

/-- The configuration of the closure DP with its sizes taken from the header `h`. It equals
`refZetaCfgIn k h pIsApp` when the header matches the parameters (`refZetaCfgInH_eq`). The phase
passes these header fields, so that no register holds a closed form in `k`. -/
def refZetaCfgInH (h : DynHdr) (pIsApp : ℕ) : RefZetaCfgIn :=
  ⟨h.k, h.cCl, h.ell_aut, h.cap, h.Scl, h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
    h.pDep, h.pClState, pIsApp⟩

lemma refZetaCfgInH_eq {h : DynHdr} {M k numColors Q n : ℕ}
    (hp : h.ParamsMatch M k numColors Q n) (pIsApp : ℕ) :
    refZetaCfgInH h pIsApp = refZetaCfgIn k h pIsApp := by
  obtain ⟨-, hk, -, hell, -, hcCl, -, -, -, -, hScl, -, -, -⟩ := hp
  unfold refZetaCfgInH refZetaCfgIn
  rw [hk, hell, hcCl, hScl]

/-- The memory of the context of the closure DP, with its configuration in the names of the
header. -/
lemma refZetaCtx_heap_H {M k numColors m : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    {nid : Fin m → ℕ} {W : Finset (Fin m)} (hv : RefDynValid M k φ h a s D nid W)
    (hpref : D.tree.IsPrefix W) (hne : W.Nonempty) (pIsApp : ℕ) (isApp : List ℕ) (pCfg : ℕ) :
    Assn.list pCfg (encodeZetaCfg (refZetaCfgInH h pIsApp).cfg) *
      Assn.list h.pPar a.par * Assn.list h.pLeft a.left * Assn.list h.pRight a.right *
      Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag *
      Assn.list h.pEdges a.edges * Assn.list h.pDep a.dep *
      Assn.list h.pClState a.clState * Assn.list pIsApp isApp =
    ZetaTDCtx.heap pCfg (refZetaCtx hv hpref hne pIsApp isApp) := by
  rw [refZetaCfgInH_eq hv.params]
  rfl

/-- The input of the closure DP for the closure phase, with the context of the dynamic structure
and the order `A ++ Wl`. Only its context and `n` matter for `RefZetaStageOut`. -/
noncomputable def refClosureZetaIn (d : RefClosurePhaseIn)
    (hv : RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset) (hW : RefPrefixOk d.D d.Wl)
    (pIsApp : ℕ) (isApp : List ℕ) (A : List (Fin d.m)) : RefZetaStageIn (Fin d.m) :=
  ⟨⟨refZetaCtx hv hW.isPrefix ((List.toFinset_nonempty_iff d.Wl).mpr hW.ne) pIsApp isApp,
    A ++ d.Wl, [], []⟩, d.s.n, [], [], [], []⟩

/-- Specification of `refClosurePhase`. The array `dep` holds the depths of the nodes of
`W ∪ App(W)` (`dpNodes`). -/
noncomputable def refClosurePhaseSpec (ws : ℕ) : Spec RefClosurePhaseIn where
  pre := fun d args =>
    ⨆ (pW : ℕ) (pMark : ℕ) (pOrder : ℕ) (pIsApp : ℕ) (pCfgZ : ℕ) (pTabs : ℕ) (pLens : ℕ)
      (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pRes : ℕ),
      ⌜args = [d.h.k, d.h.cCl, d.h.ell_aut, d.h.cap, d.h.Scl, d.h.pPar,
          d.h.pLeft, d.h.pRight, d.h.pBagLen, d.h.pBag, d.h.pEdges, d.h.pDep, d.h.pClState,
          d.h.root, pW, d.Wl.length, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens,
          pSelIdx, pLamIdx, pInX, pXToV, pVToX, pRes] ∧
        RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset ∧
        RefPrefixOk d.D d.Wl ∧
        (∀ v ∈ dpNodes d.D.tree d.Wl.toFinset, d.a.dep.getD (d.nid v) 0 = d.D.tree.depth v) ∧
        TreewidthAtMost d.s.adj (Finset.range d.s.n) d.k ∧
        pTabs + refClosureWords d.k d.h d.s.n d.m d.Wl.length < 2 ^ ws ∧
        pCfgZ + 22 < 2 ^ ws ∧ pRes + 2 < 2 ^ ws⌝ *
      Assn.list d.h.pPar d.a.par * Assn.list d.h.pLeft d.a.left *
      Assn.list d.h.pRight d.a.right * Assn.list d.h.pBagLen d.a.bagLen *
      Assn.list d.h.pBag d.a.bag * Assn.list d.h.pEdges d.a.edges *
      Assn.list d.h.pDep d.a.dep * Assn.list d.h.pClState d.a.clState *
      Assn.list pW (d.Wl.map d.nid) * Assn.list pMark (List.replicate d.h.cap 0) *
      Assn.list pInX (List.replicate d.s.n 0) *
      Assn.block pOrder (3 * d.Wl.length) * Assn.block pIsApp d.h.cap * Assn.block pCfgZ 22 *
      Assn.block pTabs (refZetaTabWords d.k d.h) * Assn.block pLens d.h.cap *
      Assn.block pSelIdx d.h.cap * Assn.block pLamIdx d.h.cap * Assn.block pXToV d.s.n *
      Assn.block pVToX d.s.n * Assn.block pRes 2
  post := fun d args r =>
    ⨆ (pW : ℕ) (pMark : ℕ) (pOrder : ℕ) (pIsApp : ℕ) (pCfgZ : ℕ) (pTabs : ℕ) (pLens : ℕ)
      (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pRes : ℕ)
      (A : List (Fin d.m)) (isAppF : List ℕ) (tabsF : List ℕ) (lensF : List ℕ)
      (selIdxF : List ℕ) (lamIdxF : List ℕ) (inXF : List ℕ) (xToVF : List ℕ) (vToXF : List ℕ),
      ⌜args = [d.h.k, d.h.cCl, d.h.ell_aut, d.h.cap, d.h.Scl, d.h.pPar,
          d.h.pLeft, d.h.pRight, d.h.pBagLen, d.h.pBag, d.h.pEdges, d.h.pDep, d.h.pClState,
          d.h.root, pW, d.Wl.length, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens,
          pSelIdx, pLamIdx, pInX, pXToV, pVToX, pRes] ∧ r = 0 ∧
        A.Nodup ∧ (∀ y, y ∈ A ↔ y ∈ d.D.tree.appendices d.Wl.toFinset) ∧
        A.length ≤ 2 * d.Wl.length ∧ isAppF.length = d.h.cap ∧
        ∃ (hv : RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset)
          (hW : RefPrefixOk d.D d.Wl) (esOf : _) (qsOf : _),
          RefZetaStageOut ws (refClosureZetaIn d hv hW pIsApp isAppF A) tabsF lensF esOf qsOf
            selIdxF lamIdxF inXF xToVF vToXF⌝ *
      Assn.list d.h.pPar d.a.par * Assn.list d.h.pLeft d.a.left *
      Assn.list d.h.pRight d.a.right * Assn.list d.h.pBagLen d.a.bagLen *
      Assn.list d.h.pBag d.a.bag * Assn.list d.h.pEdges d.a.edges *
      Assn.list d.h.pDep d.a.dep * Assn.list d.h.pClState d.a.clState *
      Assn.list pW (d.Wl.map d.nid) * Assn.list pMark (List.replicate d.h.cap 0) *
      Assn.list pInX inXF *
      Assn.list pOrder ((A ++ d.Wl).map d.nid) *
      Assn.block (pOrder + (A ++ d.Wl).length) (3 * d.Wl.length - (A ++ d.Wl).length) *
      Assn.list pIsApp isAppF * Assn.block pCfgZ 22 *
      Assn.block pTabs (refZetaTabWords d.k d.h) * Assn.block pLens d.h.cap *
      Assn.block pSelIdx d.h.cap * Assn.list pLamIdx lamIdxF * Assn.list pXToV xToVF *
      Assn.block (pXToV + xToVF.length) (d.s.n - xToVF.length) *
      Assn.list pVToX vToXF * Assn.list pRes [A.length, xToVF.length]

set_option maxRecDepth 4000 in
/-- The word bounds of the closure phase, from the bound on `refClosureWords`. -/
lemma refClosureWords_bounds {ws p k n m kW : ℕ} {h : DynHdr} (hcap : 1 ≤ h.cap)
    (hws : p + refClosureWords k h n m kW < 2 ^ ws) :
    h.cap + 3 * kW + leanSmallClosureC k * m + 2 * n + 1024 + refZetaTabWords k h ≤
      refClosureWords k h n m kW ∧
    p + h.cap * ((refZetaCfgIn k h 0).cfg.tabCap * (refZetaCfgIn k h 0).cfg.Z) +
      zetaCfgScrWords (refZetaCfgIn k h 0).cfg < 2 ^ ws ∧
    (refZetaCfgIn k h 0).cfg.tabCap + zetaCfgScrWords (refZetaCfgIn k h 0).cfg +
      (refZetaCfgIn k h 0).cfg.clRowW +
      bkMaxNodes ((refZetaCfgIn k h 0).cfg.c + (refZetaCfgIn k h 0).cfg.ell) + 64 < 2 ^ ws ∧
    h.cap * ((refZetaCfgIn k h 0).cfg.tabCap * (refZetaCfgIn k h 0).cfg.Z) +
      h.cap * (refZetaCfgIn k h 0).cfg.clRowW +
      h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) + zetaCfgScrWords (refZetaCfgIn k h 0).cfg +
      (leanSmallClosureC k + dynEllAut k + 1) * (leanSmallClosureC k + dynEllAut k + 1) + n +
      512 < 2 ^ ws := by
  have h1 : (refZetaCfgIn k h 0).cfg.clRowW ≤ h.cap * (refZetaCfgIn k h 0).cfg.clRowW :=
    Nat.le_mul_of_pos_left _ hcap
  have hc : (refZetaCfgIn k h 0).cfg.c + (refZetaCfgIn k h 0).cfg.ell =
      leanSmallClosureC k + dynEllAut k := rfl
  rw [hc]
  unfold refClosureWords at hws ⊢
  unfold refZetaTabWords at hws ⊢
  dsimp only at hws ⊢
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- `refClosurePhase` meets its specification. Its cost is the prep stage, the configuration, and
the closure DP on the order `App(W) ++ W` of at most `3 |W|` nodes. -/
theorem refClosurePhase_meets {ws : ℕ} {prog : Program} {f prepP cfgP runP : ℕ}
    {Kp Kc Kz : ℕ}
    (hf : prog.procs[f]? = some (refClosurePhase prepP cfgP runP))
    (hprep : Meets ws prog prepP ((refPrepStageSpec ws).withCost fun d _ =>
      Kp * (d.W.length + 1)))
    (hcfg : Meets ws prog cfgP ((refZetaCfgBuildSpec ws).withCost fun d _ =>
      Kc * (bkMaxNodes (d.c + d.ell) + 1)))
    (hrun : ∀ m, Meets ws prog runP ((refClosureZetaRunSpec (V := Fin m) ws).withCost
      fun d _ => Kz * d.budget + 40)) :
    Meets ws prog f ((refClosurePhaseSpec ws).withCost fun d _ =>
      let cfg := (refZetaCfgIn d.k d.h 0).cfg
      Kp * (d.Wl.length + 1) + Kc * (bkMaxNodes (cfg.c + cfg.ell) + 1) +
        Kz * (3 * d.Wl.length * (zetaNodeStepCost cfg.tw cfg.W cfg.c cfg.ell cfg.tabCap +
          zetaTraceStepCost cfg.tw cfg.W cfg.c cfg.ell cfg.tabCap) + cfg.tabCap + 1) + 150) := by
  sep_enter d with hv hW hdep htw hws hpC hpR
  have hR := hv.clRep
  have hWS := hR.wellSized
  unfold FlatTD.WellSized at hWS
  obtain ⟨-, -, hll, hrl, -, -, -, -, -, -, -, -⟩ := hWS
  have hll' : d.a.left.length = d.h.cap := hll
  have hrl' : d.a.right.length = d.h.cap := hrl
  clear hll hrl
  have hWlt : ∀ t ∈ d.Wl.map d.nid, t < d.h.cap := by
    intro t ht
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht
    exact hR.nid_lt w
  have hcap1 : 1 ≤ d.h.cap := by
    obtain ⟨w, -⟩ := List.exists_mem_of_ne_nil d.Wl hW.ne
    have : d.nid w < d.h.cap := hR.nid_lt w
    wr_omega
  obtain ⟨hcw, hbZS, hbCfg, hbZ2⟩ := refClosureWords_bounds hcap1 hws
  -- The prep stage: the appendices `A` and the order `A ++ Wl`.
  sep_apply (show Assn.block pIsApp d.h.cap =
    ⨆ l : List ℕ, ⌜l.length = d.h.cap⌝ * Assn.list pIsApp l from rfl)
  rename' l => isApp0, h => hiL
  have hWlen : (refPrepIn d.h d.a d.nid d.Wl isApp0).W.length = d.Wl.length := by
    simp [refPrepIn]
  have hcapP : (refPrepIn d.h d.a d.nid d.Wl isApp0).cap = d.h.cap := rfl
  have hllP : (refPrepIn d.h d.a d.nid d.Wl isApp0).leftList.length = (refPrepIn d.h d.a d.nid d.Wl isApp0).cap := hll'
  have hrlP : (refPrepIn d.h d.a d.nid d.Wl isApp0).rightList.length = (refPrepIn d.h d.a d.nid d.Wl isApp0).cap := hrl'
  have hiLP : (refPrepIn d.h d.a d.nid d.Wl isApp0).isApp0.length = (refPrepIn d.h d.a d.nid d.Wl isApp0).cap := hiL
  sep_apply (show Assn.block pOrder (3 * d.Wl.length) =
    Assn.block pOrder (3 * (refPrepIn d.h d.a d.nid d.Wl isApp0).W.length) by simp [refPrepIn])
  sep_step from (refPrepIn d.h d.a d.nid d.Wl isApp0)
  clear h_1 h_5
  obtain ⟨A, hAnd, hAmem, hAmap⟩ := refPrepApps_lift hv hW.nodup isApp0
  rw [← hAmap, List.length_map] at hnApp h_2
  rw [hWlen] at h_2
  subst hnApp
  sep_apply (show Assn.list pW (refPrepIn d.h d.a d.nid d.Wl isApp0).W =
    Assn.list pW (d.Wl.map d.nid) from rfl)
  sep_apply (show Assn.list d.h.pLeft (refPrepIn d.h d.a d.nid d.Wl isApp0).leftList =
    Assn.list d.h.pLeft d.a.left from rfl)
  sep_apply (show Assn.list d.h.pRight (refPrepIn d.h d.a d.nid d.Wl isApp0).rightList =
    Assn.list d.h.pRight d.a.right from rfl)
  sep_apply (show Assn.list pMark (List.replicate (refPrepIn d.h d.a d.nid d.Wl isApp0).cap 0) =
    Assn.list pMark (List.replicate d.h.cap 0) from rfl)
  sep_apply (show Assn.list pOrder (refPrepApps (refPrepIn d.h d.a d.nid d.Wl isApp0) ++
      (refPrepIn d.h d.a d.nid d.Wl isApp0).W) = Assn.list pOrder ((A ++ d.Wl).map d.nid) by
    rw [← hAmap, List.map_append]; rfl)
  sep_apply (show Assn.block
      (pOrder + (refPrepApps (refPrepIn d.h d.a d.nid d.Wl isApp0)).length +
        (refPrepIn d.h d.a d.nid d.Wl isApp0).W.length)
      (3 * (refPrepIn d.h d.a d.nid d.Wl isApp0).W.length -
        (refPrepApps (refPrepIn d.h d.a d.nid d.Wl isApp0)).length -
        (refPrepIn d.h d.a d.nid d.Wl isApp0).W.length) =
      Assn.block (pOrder + (A ++ d.Wl).length) (3 * d.Wl.length - (A ++ d.Wl).length) by
    rw [← hAmap, hWlen, List.length_map, List.length_append, Nat.add_assoc, Nat.sub_sub])
  obtain ⟨isAppF, hisAppF⟩ : ∃ l, l = refPrepIsApp (refPrepIn d.h d.a d.nid d.Wl isApp0) :=
    ⟨_, rfl⟩
  sep_apply (show Assn.list pIsApp (refPrepIsApp (refPrepIn d.h d.a d.nid d.Wl isApp0)) =
    Assn.list pIsApp isAppF by rw [hisAppF])
  have hiLF : isAppF.length = d.h.cap := by
    rw [hisAppF]; unfold refPrepIsApp; rw [setMarksModel_length, setMarksModel_length]; exact hiL
  have hisApp := refPrepIsApp_dp hv hiL hAmem hAmap
  rw [← hisAppF] at hisApp
  have hne : d.Wl.toFinset.Nonempty := (List.toFinset_nonempty_iff d.Wl).mpr hW.ne
  have hcfgEq := refZetaCfgInH_eq hv.params pIsApp
  have hroot : d.h.root = d.nid d.D.tree.root := hR.root_eq
  -- Facts on the context of the DP, in the form that stays after it is generalized.
  have eT : (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.tabCap =
      (refZetaCfgIn d.k d.h 0).cfg.tabCap := rfl
  have eZ : (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.Z =
      (refZetaCfgIn d.k d.h 0).cfg.Z := rfl
  have eS : zetaCfgScrWords (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg =
      zetaCfgScrWords (refZetaCfgIn d.k d.h 0).cfg := rfl
  have eC : d.h.cap = (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.cap := rfl
  -- The cells of the result, the tables with the scratch of the DP, and the arrays of the
  -- traceback.
  sep_apply (show Assn.block pRes 2 = (⨆ v, pRes ↦ v) * (⨆ v, pRes + 1 ↦ v) by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Assn.block_add, block_one_lb, block_one_lb])
  have hsplit : Assn.block pTabs (refZetaTabWords d.k d.h) =
      Assn.block pTabs (d.h.cap * ((refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.tabCap *
        (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.Z)) *
      Assn.block (pTabs + d.h.cap * ((refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.tabCap *
        (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.Z))
        (zetaCfgScrWords (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg) := by
    rw [← Assn.block_add, eT, eZ, eS]; rfl
  sep_apply hsplit
  sep_apply (show Assn.block pTabs (d.h.cap *
      ((refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.tabCap *
        (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.Z)) = ⨆ l : List ℕ, ⌜l.length =
        d.h.cap * ((refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.tabCap *
          (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.Z)⌝ * Assn.list pTabs l from rfl)
  rename' l => tabs0, h => htabs0
  sep_apply (show Assn.block pLens d.h.cap =
    ⨆ l : List ℕ, ⌜l.length = d.h.cap⌝ * Assn.list pLens l from rfl)
  rename' l => lens0, h => hlens0
  sep_apply (show Assn.block pSelIdx d.h.cap =
    ⨆ l : List ℕ, ⌜l.length = d.h.cap⌝ * Assn.list pSelIdx l from rfl)
  rename' l => sel0, h => hsel0
  sep_apply (show Assn.block pLamIdx d.h.cap =
    ⨆ l : List ℕ, ⌜l.length = d.h.cap⌝ * Assn.list pLamIdx l from rfl)
  rename' l => lam0, h => hlam0
  sep_apply (show Assn.block pVToX d.s.n =
    ⨆ l : List ℕ, ⌜l.length = d.s.n⌝ * Assn.list pVToX l from rfl)
  rename' l => vToX0, h => hvToX0
  -- The precondition of the closure DP, and the place of its scratch.
  have hZP := refZetaStagePre_of_dyn (ws := ws) hv hW rfl hAnd hAmem htw (pIsApp := pIsApp)
    hiLF hisApp hdep (tabs0 := tabs0) (lens0 := lens0) (selIdx0 := sel0) (lamIdx0 := lam0)
    (vToX0 := vToX0) htabs0 hlens0 hsel0 hlam0 hvToX0 (by rw [List.length_append]; wr_omega) hbZ2
  have hZS : pTabs + d.h.cap * ((refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.tabCap *
      (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg.Z) +
      zetaCfgScrWords (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).cfg < 2 ^ ws := by
    rw [eT, eZ, eS]; exact hbZS
  have hlen3 : (A ++ d.Wl).length ≤ 3 * d.Wl.length := by rw [List.length_append]; wr_omega
  have hbud : refZetaRunCost (⟨⟨refZetaCtx hv hW.isPrefix hne pIsApp isAppF, A ++ d.Wl, tabs0,
      lens0⟩, d.s.n, sel0, lam0, List.replicate d.s.n 0, vToX0⟩ : RefZetaStageIn (Fin d.m)) ≤
      3 * d.Wl.length *
        (zetaNodeStepCost (refZetaCfgIn d.k d.h 0).cfg.tw (refZetaCfgIn d.k d.h 0).cfg.W
          (refZetaCfgIn d.k d.h 0).cfg.c (refZetaCfgIn d.k d.h 0).cfg.ell
          (refZetaCfgIn d.k d.h 0).cfg.tabCap +
         zetaTraceStepCost (refZetaCfgIn d.k d.h 0).cfg.tw (refZetaCfgIn d.k d.h 0).cfg.W
          (refZetaCfgIn d.k d.h 0).cfg.c (refZetaCfgIn d.k d.h 0).cfg.ell
          (refZetaCfgIn d.k d.h 0).cfg.tabCap) +
        (refZetaCfgIn d.k d.h 0).cfg.tabCap + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen3) _) _
  -- The facts of the call of the configuration, in the names of the header.
  have hsclH : (refZetaCfgInH d.h pIsApp).scl =
      clStateRowWords (refZetaCfgInH d.h pIsApp).c (refZetaCfgInH d.h pIsApp).ell := by
    rw [hcfgEq]; rfl
  have hBH : zetaMaxEntries (2 * (refZetaCfgInH d.h pIsApp).k + 1)
      ((refZetaCfgInH d.h pIsApp).c + (refZetaCfgInH d.h pIsApp).ell)
      (refZetaCfgInH d.h pIsApp).ell + zetaCfgScrWords (refZetaCfgInH d.h pIsApp).cfg +
      clStateRowWords (refZetaCfgInH d.h pIsApp).c (refZetaCfgInH d.h pIsApp).ell +
      bkMaxNodes ((refZetaCfgInH d.h pIsApp).c + (refZetaCfgInH d.h pIsApp).ell) + 64 <
        2 ^ ws := by
    rw [hcfgEq]
    exact hbCfg
  have hcp : Kp * ((refPrepIn d.h d.a d.nid d.Wl isApp0).W.length + 1) =
      Kp * (d.Wl.length + 1) := by rw [hWlen]
  have hcc : Kc * (bkMaxNodes ((refZetaCfgInH d.h pIsApp).c + (refZetaCfgInH d.h pIsApp).ell) +
      1) = Kc * (bkMaxNodes ((refZetaCfgIn d.k d.h 0).cfg.c + (refZetaCfgIn d.k d.h 0).cfg.ell) +
      1) := by rw [hcfgEq]; rfl
  have hOL : A.length + d.Wl.length < 2 ^ ws := by wr_omega
  have hheapB := (refZetaCtx_heap_H hv hW.isPrefix hne pIsApp isAppF pCfgZ).symm
  have horder : Assn.list pOrder (List.map d.nid (A ++ d.Wl)) =
      Assn.list pOrder (List.map (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).nid (A ++ d.Wl)) :=
    rfl
  have hroot' : (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).nid
      (refZetaCtx hv hW.isPrefix hne pIsApp isAppF).AT.tree.root = d.h.root := hroot.symm
  sep_apply horder
  clear hws hcw hbZS hbCfg hbZ2 hWlt hisApp hroot horder hlen3 hiL hWlen hcapP hAmap hisAppF
  -- The configuration.
  sep_step from (refZetaCfgInH d.h pIsApp)
  clear h h_1 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_z hsclH hBH
  sep_apply (refZetaCtx_heap_H hv hW.isPrefix hne pIsApp isAppF pCfgZ)
  -- The run of the DP, with its context as an unknown.
  sep_step -- ordLen
  have hOrd : ordLen = (A ++ d.Wl).length := by rw [hordLen, List.length_append]
  clear hordLen
  subst hOrd
  generalize hctx : refZetaCtx hv hW.isPrefix hne pIsApp isAppF = ctx at *
  generalize hr : d.h.root = r at *
  subst hroot'
  have hkeep := fun (_ : Unit) => And.intro hctx (And.intro hheapB hcfgEq)
  clear hctx hheapB hcfgEq
  have hz := hrun d.m
  sep_step from (⟨⟨⟨ctx, A ++ d.Wl, tabs0, lens0⟩, d.s.n, sel0, lam0, List.replicate d.s.n 0,
    vToX0⟩, d.h.cap, 3 * d.Wl.length *
      (zetaNodeStepCost (refZetaCfgIn d.k d.h 0).cfg.tw (refZetaCfgIn d.k d.h 0).cfg.W
        (refZetaCfgIn d.k d.h 0).cfg.c (refZetaCfgIn d.k d.h 0).cfg.ell
        (refZetaCfgIn d.k d.h 0).cfg.tabCap +
       zetaTraceStepCost (refZetaCfgIn d.k d.h 0).cfg.tw (refZetaCfgIn d.k d.h 0).cfg.W
        (refZetaCfgIn d.k d.h 0).cfg.c (refZetaCfgIn d.k d.h 0).cfg.ell
        (refZetaCfgIn d.k d.h 0).cfg.tabCap) +
      (refZetaCfgIn d.k d.h 0).cfg.tabCap + 1⟩ : RefZetaRunIn (Fin d.m)) with hOut
  obtain ⟨esOf, qsOf, hOutZ⟩ := hOut
  have htF : tabsF.length = d.h.cap * (ctx.cfg.tabCap * ctx.cfg.Z) := by
    have := hOutZ.1.2.1
    rw [eC]
    exact this
  have hlF : lensF.length = d.h.cap := by
    have := hOutZ.1.2.2.1
    rw [eC]
    exact this
  have hsF : selIdxF.length = d.h.cap := by
    have := hOutZ.2.1
    rw [eC]
    exact this
  have hfin : ∃ (hv' : RefDynValid d.M d.k d.φ d.h d.a d.s d.D d.nid d.Wl.toFinset)
      (hW' : RefPrefixOk d.D d.Wl) (esOf' : _) (qsOf' : _),
      RefZetaStageOut ws (refClosureZetaIn d hv' hW' pIsApp isAppF A) tabsF lensF esOf' qsOf'
        selIdxF lamIdxF inXF xToVF vToXF := by
    obtain ⟨hctx, -, -⟩ := hkeep ()
    subst hctx
    exact ⟨hv, hW, esOf, qsOf, hOutZ⟩
  -- The memory back in the form of the post.
  obtain ⟨hctx, hheapB, -⟩ := hkeep ()
  sep_apply hheapB
  sep_apply (show Assn.list pOrder (List.map ctx.nid (A ++ d.Wl)) =
      Assn.list pOrder (List.map d.nid (A ++ d.Wl)) by rw [← hctx]; rfl)
  clear hkeep hctx hheapB hOutZ hZP hbud
  sep_apply (Assn.list_le_block (encodeZetaCfg_length (refZetaCfgInH d.h pIsApp).cfg) :
    Assn.list pCfgZ (encodeZetaCfg (refZetaCfgInH d.h pIsApp).cfg) ≤ Assn.block pCfgZ 22)
  sep_apply (Assn.list_le_block htF :
    Assn.list pTabs tabsF ≤ Assn.block pTabs (d.h.cap * (ctx.cfg.tabCap * ctx.cfg.Z)))
  sep_apply hsplit.symm
  sep_apply (Assn.list_le_block hlF : Assn.list pLens lensF ≤ Assn.block pLens d.h.cap)
  sep_apply (Assn.list_le_block hsF : Assn.list pSelIdx selIdxF ≤ Assn.block pSelIdx d.h.cap)
  -- The result.
  sep_step
  sep_step
  sep_apply (show (pRes ↦ A.length) * (pRes + 1 ↦ xToVF.length) =
    Assn.list pRes [A.length, xToVF.length] by rw [Assn.list_cons, Assn.list_singleton])
  sep_step
  sep_exists pW, pMark, pOrder, pIsApp, pCfgZ, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX,
    pRes, A, isAppF, tabsF, lensF, selIdxF, lamIdxF, inXF, xToVF, vToXF

/-- The cost of the closure phase up to a constant: the closure DP on `O(|W|)` nodes, the
configuration, and the size of the table. -/
def refClosurePhaseCost (d : RefClosurePhaseIn) : ℕ :=
  let cfg := (refZetaCfgIn d.k d.h 0).cfg
  d.Wl.length * (zetaNodeStepCost cfg.tw cfg.W cfg.c cfg.ell cfg.tabCap +
    zetaTraceStepCost cfg.tw cfg.W cfg.c cfg.ell cfg.tabCap) + bkMaxNodes (cfg.c + cfg.ell) +
    cfg.tabCap + 1

/-- The cost bound of `refClosurePhase_meets`, by `refClosurePhaseCost`. -/
lemma refClosurePhase_cost_le (Kp Kc Kz L S B T : ℕ) (hS : 1 ≤ S) :
    Kp * (L + 1) + Kc * (B + 1) + Kz * (3 * L * S + T + 1) + 150 ≤
      (Kp + Kc + 3 * Kz + 150) * (L * S + B + T + 1) := by
  have hL : L ≤ L * S := Nat.le_mul_of_pos_right L hS
  have e1 : 3 * L * S = 3 * (L * S) := by ring
  rw [e1]
  wr_set X := L * S + B + T + 1 with hX
  have h1 : Kp * (L + 1) ≤ Kp * X := Nat.mul_le_mul_left Kp (by wr_omega)
  have h2 : Kc * (B + 1) ≤ Kc * X := Nat.mul_le_mul_left Kc (by wr_omega)
  have h3 : Kz * (3 * (L * S) + T + 1) ≤ Kz * (3 * X) := Nat.mul_le_mul_left Kz (by wr_omega)
  have h4 : 150 ≤ 150 * X := by wr_omega
  have e2 : (Kp + Kc + 3 * Kz + 150) * X = Kp * X + Kc * X + 3 * (Kz * X) + 150 * X := by ring
  have e3 : Kz * (3 * X) = 3 * (Kz * X) := by ring
  wr_omega

/-- The cost of `refClosurePhase` up to a constant, for callees with the given constants `Kp`,
`Kc` and `Kz`. The closure DP needs one constant for every vertex type, since the phase runs it
on the nodes `Fin m` for every `m`. The constant is the same for every word size and program. -/
theorem refClosurePhase_meetsO (Kp Kc Kz : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f prepP cfgP runP : ℕ},
      prog.procs[f]? = some (refClosurePhase prepP cfgP runP) →
      Meets ws prog prepP ((refPrepStageSpec ws).withCost fun d _ => Kp * (d.W.length + 1)) →
      Meets ws prog cfgP ((refZetaCfgBuildSpec ws).withCost fun d _ =>
        Kc * (bkMaxNodes (d.c + d.ell) + 1)) →
      (∀ (V : Type) [Fintype V] [DecidableEq V],
        Meets ws prog runP ((refClosureZetaRunSpec (V := V) ws).withCost fun d _ =>
          Kz * d.budget + 40)) →
      Meets ws prog f ((refClosurePhaseSpec ws).withCost fun d _ =>
        K * refClosurePhaseCost d) := by
  refine ⟨Kp + Kc + 3 * Kz + 150, fun hf hKp hKc hKz =>
    (refClosurePhase_meets hf hKp hKc fun m => hKz (Fin m)).withCost_mono fun d _ => ?_⟩
  unfold refClosurePhaseCost
  dsimp only
  have hS := zetaNodeStepCost_pos (refZetaCfgIn d.k d.h 0).cfg.tw (refZetaCfgIn d.k d.h 0).cfg.W
    (refZetaCfgIn d.k d.h 0).cfg.c (refZetaCfgIn d.k d.h 0).cfg.ell
    (refZetaCfgIn d.k d.h 0).cfg.tabCap
  exact refClosurePhase_cost_le _ _ _ _ _ _ _ (le_trans hS (Nat.le_add_right _ _))

end RefClosurePhase

end MinorDecomp.Dyn
