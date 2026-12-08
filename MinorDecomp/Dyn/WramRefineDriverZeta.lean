module

public import MinorDecomp.Dyn.WramZetaTrace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The closure stage of the refinement driver (`refZetaStage`)

The refinement driver `refRefine` first finds the closure `X`
of the prefix that it rebuilds (`[Dyn2023, Lemma 4.23, Step 1]`). This file does that step as
one procedure, `refZetaStage`, which makes two calls:

* `zetaDPOnTD` runs the dynamic program bottom-up over the prefix and its appendices, and returns
  the index of the first accepting entry of the root table;
* `zetaTraceback` walks the tables top-down from that entry, and marks the chosen set `X`.

The second call needs an accepting entry at the root. The root table has one when the prefix has
a `c`-small `k`-closure (`refZeta_root_accepts`), and this is a hypothesis of the stage. The
post of `refZetaStageSpec` then also gives the facts of `zetaTrace_root_optimal`: `X` is a
weight-minimal `c`-small `k`-closure, and the graph of the chosen pieces is the torso of `X`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section RefZetaStage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The math of the stage -/

/-- The run of the closure automaton on an annotated tree decomposition. -/
noncomputable abbrev refClosureRun (c ℓ : ℕ) {G : SimpleGraph ℕ} {VG : Finset ℕ}
    (AT : AnnotatedTD V) (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary) :
    V → ClosureState :=
  (closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ)
    (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin

/-- When the prefix has a `c`-small `k`-closure, a table that represents the root values of the
dynamic program has an accepting entry. The root value at the empty state is finite by
`zetaDP_root_spec`, and the table holds an entry for each finite value. -/
lemma refZeta_root_accepts {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hW : AT.WidthAtMost ℓ) {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    (hne : Tpref.Nonempty)
    {es : List (ZetaEntry (2 * k + 1) (c + ℓ))}
    (hrep : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion AT.tree.root) es
      (zetaDPIso c k ℓ AT hbin Tpref (refClosureRun c ℓ AT hAT hbin) AT.tree.root))
    (hY : ∃ Y : Finset ℕ, IsKClosure G VG k (AT.bags Tpref) Y ∧
      IsCSmall AT.toRootedTD Tpref c Y) :
    ∃ j, ∃ hj : j < es.length,
      BKCharIso (es[j]'hj).2.2.2 (emptyBKState (2 * k + 1) (c + ℓ)) := by
  obtain ⟨hiff, -⟩ := zetaDP_root_spec (c := c) (k := k) hAT hbin hW hpref hne
  rcases hv : zetaDP c k ℓ AT hbin Tpref (refClosureRun c ℓ AT hAT hbin) AT.tree.root
      (emptyBKState (2 * k + 1) (c + ℓ)) ∅ with _ | p
  · obtain ⟨Y, hY1, hY2⟩ := hY
    exact absurd ⟨hY1, hY2⟩ (hiff.mp hv Y)
  · have hval : zetaDPIso c k ℓ AT hbin Tpref (refClosureRun c ℓ AT hAT hbin) AT.tree.root
        (emptyBKState (2 * k + 1) (c + ℓ)) ∅ = dpVal (ofLex p).1 (ofLex p).2 := by
      rw [zetaDPIso_root_eq_zetaDP, hv]; rfl
    obtain ⟨e, he, -, hiso, -, -⟩ := hrep.2.2 _ _ _ _ hval
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨j, hj, hiso⟩

/-- The traced context after the dynamic program, with the root table chosen as the table
`esRoot` that `zetaDPOnTD` returns. It is the context of `zetaTraceCtx_of_dpDone`, changed at the
root. -/
lemma refZeta_traceCtx {ws : ℕ} {ctx : ZetaTDCtx V} {n : ℕ} {tabs lens : List ℕ}
    {esRoot : List (ZetaEntry (2 * ctx.k + 1) (ctx.c + ctx.ell))}
    (hV : ctx.Valid ws)
    (htl : tabs.length = ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z))
    (hll : lens.length = ctx.cfg.cap)
    (hdone : ∀ v ∈ dpNodes ctx.AT.tree ctx.Tpref, ZetaNodeDone ctx tabs lens v)
    (hlenR : lens.getD (ctx.nid ctx.AT.tree.root) 0 = esRoot.length)
    (hcapR : esRoot.length ≤ ctx.cfg.tabCap)
    (hrowR : (flatRow tabs (ctx.cfg.tabCap * ctx.cfg.Z) (ctx.nid ctx.AT.tree.root)).take
        (esRoot.length * ctx.cfg.Z) =
      encodeZetaTable (ctx.cfg.cap + 1) (2 * ctx.k + 1) (ctx.c + ctx.ell) ctx.ell
        (ctx.AT.adhesion ctx.AT.tree.root) esRoot)
    (hrepR : ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion ctx.AT.tree.root)
      esRoot (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap
        ctx.AT.tree.root))
    (hv_pref : ∀ v ∈ ctx.Tpref, ∀ x ∈ ctx.AT.bag v, x < n)
    (hv_app : ∀ a ∈ ctx.AT.tree.appendices ctx.Tpref, ∀ p ∈ ctx.repMap a, ∀ x ∈ p.2.verts, x < n)
    (hws_n : ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z) + ctx.cfg.cap * ctx.cfg.clRowW +
      ctx.cfg.cap * ((ctx.ell + 1) * (ctx.ell + 1)) + zetaCfgScrWords ctx.cfg +
      (ctx.c + ctx.ell + 1) * (ctx.c + ctx.ell + 1) + n + 512 < 2 ^ ws) :
    ∃ (esOf : V → List (ZetaEntry (2 * ctx.k + 1) (ctx.c + ctx.ell)))
      (qsOf : V → List (ℕ × FinGraph)),
      esOf ctx.AT.tree.root = esRoot ∧ (ZetaTraceCtx.mk ctx n tabs lens esOf qsOf).Valid ws := by
  obtain ⟨esOf, qsOf, hval⟩ :=
    zetaTraceCtx_of_dpDone hV htl hll hdone hv_pref hv_app hws_n
  refine ⟨Function.update esOf ctx.AT.tree.root esRoot, qsOf, by simp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hval
  refine ⟨h1, h2, h3, fun v hv => ?_, h5, h6, h7⟩
  by_cases hvr : v = ctx.AT.tree.root
  · subst hvr
    simp only [Function.update_self]
    exact ⟨hlenR, hcapR, hrowR, hrepR⟩
  · simp only [Function.update_of_ne hvr]
    exact h4 v hv

/-! ## The procedure -/

/-- The closure stage of `refRefine`: the dynamic program `dpP` (`zetaDPOnTD`), then the
traceback `traceP` (`zetaTraceback`) from the accepting root entry. Returns `|X|`. -/
wram_def refZetaStage (dpP traceP : ℕ)
    (pCfg, pOrder, ordLen, root, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr) {
  idx := dpP(pCfg, pOrder, ordLen, root, pTabs, pLens, pScr)
  nX := traceP(pCfg, pOrder, ordLen, root, idx, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV,
    pVToX, pScr)
  return nX
}

/-- Input of `refZetaStage`: the input of the dynamic program, the bound `n` on the vertices,
and the first contents of the arrays of the traceback. -/
structure RefZetaStageIn (V : Type*) [Fintype V] [DecidableEq V] where
  dp : ZetaDPOnTDIn V
  n : ℕ
  selIdx0 : List ℕ
  lamIdx0 : List ℕ
  inX0 : List ℕ
  vToX0 : List ℕ

/-- The facts that `refZetaStage` needs, besides the place of its scratch. The repair map of the
context is the run of the closure automaton, and the prefix has a `c`-small `k`-closure. -/
def RefZetaStagePre (ws : ℕ) (d : RefZetaStageIn V) : Prop :=
  let ctx := d.dp.ctx
  ctx.Valid ws ∧
  IsBottomUpDPOrder ctx.AT ctx.Tpref d.dp.ordV ∧
  d.dp.tabs0.length = ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z) ∧
  d.dp.lens0.length = ctx.cfg.cap ∧
  d.selIdx0.length = ctx.cfg.cap ∧
  d.lamIdx0.length = ctx.cfg.cap ∧
  MarkSetRep d.n d.inX0 [] d.vToX0 ∅ ∧
  ctx.repMap = refClosureRun ctx.c ctx.ell ctx.AT ctx.hAT ctx.hbin ∧
  (∃ Y : Finset ℕ, IsKClosure ctx.G ctx.VG ctx.k (ctx.AT.bags ctx.Tpref) Y ∧
    IsCSmall ctx.AT.toRootedTD ctx.Tpref ctx.c Y) ∧
  (∀ v ∈ ctx.Tpref, ∀ x ∈ ctx.AT.bag v, x < d.n) ∧
  (∀ a ∈ ctx.AT.tree.appendices ctx.Tpref, ∀ p ∈ ctx.repMap a, ∀ x ∈ p.2.verts, x < d.n) ∧
  d.dp.ordV.length + 64 < 2 ^ ws ∧
  ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z) + ctx.cfg.cap * ctx.cfg.clRowW +
    ctx.cfg.cap * ((ctx.ell + 1) * (ctx.ell + 1)) + zetaCfgScrWords ctx.cfg +
    (ctx.c + ctx.ell + 1) * (ctx.c + ctx.ell + 1) + d.n + 512 < 2 ^ ws

/-- What `refZetaStage` gives, for the traced context `tc` with root tables `esOf` and
representative lists `qsOf`. The traceback choices `selIdx`, `lamIdx` are consistent, the marks
`(inX, xToV, vToX)` hold the set `X` of the chosen pieces, and `X` is a weight-minimal `c`-small
`k`-closure whose torso is the graph of the chosen pieces. -/
def RefZetaStageOut (ws : ℕ) (d : RefZetaStageIn V) (tabs lens : List ℕ)
    (esOf : V → List (ZetaEntry (2 * d.dp.ctx.k + 1) (d.dp.ctx.c + d.dp.ctx.ell)))
    (qsOf : V → List (ℕ × FinGraph)) (selIdx lamIdx inX xToV vToX : List ℕ) : Prop :=
  let ctx := d.dp.ctx
  let tc : ZetaTraceCtx V := ⟨ctx, d.n, tabs, lens, esOf, qsOf⟩
  let lam := decodeLamEntry tc lamIdx
  let X := lambdaVerts ctx.AT ctx.Tpref lam
  tc.Valid ws ∧
  selIdx.length = ctx.cfg.cap ∧
  lamIdx.length = ctx.cfg.cap ∧
  (∀ a ∈ ctx.AT.tree.appendices ctx.Tpref, lamIdx.getD (ctx.nid a) 0 < (qsOf a).length) ∧
  (∀ w ∈ dpNodes ctx.AT.tree ctx.Tpref,
    TraceChoiceAt ctx.AT ctx.Tpref ctx.repMap (decodeSelEntry tc selIdx) lam w) ∧
  MarkSetRep d.n inX xToV vToX X ∧
  IsLambdaOn ctx.c ctx.AT ctx.hAT (ctx.AT.tree.appendices ctx.Tpref) lam ∧
  TreewidthAtMost (lambdaGraph ctx.AT ctx.Tpref lam) X (2 * ctx.k + 1) ∧
  (∀ u v, (lambdaGraph ctx.AT ctx.Tpref lam).Adj u v ↔ (torso ctx.G ctx.VG X).Adj u v) ∧
  IsWeightMinimal ctx.G ctx.VG ctx.AT.toRootedTD ctx.Tpref ctx.k ctx.c
    (fun v => (ctx.AT.toRootedTD.depthFun ctx.hAT.1 v : ℤ)) X

/-- Specification of `refZetaStage`. The pre owns the context of the dynamic program, its order,
its tables, the arrays of the traceback and the scratch. The post owns the filled tables, the
choices, and the marks of `X`. -/
noncomputable def refZetaStageSpec (ws : ℕ) : Spec (RefZetaStageIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ)
      (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pOrder, d.dp.ordV.length, d.dp.ctx.nid d.dp.ctx.AT.tree.root, pTabs, pLens,
          pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr] ∧
        RefZetaStagePre ws d ∧
        pScr + zetaCfgScrWords d.dp.ctx.cfg < 2 ^ ws⌝ *
      d.dp.ctx.heap pCfg *
      Assn.list pOrder (d.dp.ordV.map d.dp.ctx.nid) *
      Assn.list pTabs d.dp.tabs0 *
      Assn.list pLens d.dp.lens0 *
      Assn.list pSelIdx d.selIdx0 *
      Assn.list pLamIdx d.lamIdx0 *
      Assn.list pInX d.inX0 *
      Assn.block pXToV d.n *
      Assn.list pVToX d.vToX0 *
      Assn.block pScr (zetaCfgScrWords d.dp.ctx.cfg)
  post := fun d args nXOut =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ)
      (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ) (tabsF : List ℕ) (lensF : List ℕ)
      (selIdxF : List ℕ) (lamIdxF : List ℕ) (inXF : List ℕ) (xToVF : List ℕ) (vToXF : List ℕ),
      ⌜args = [pCfg, pOrder, d.dp.ordV.length, d.dp.ctx.nid d.dp.ctx.AT.tree.root, pTabs, pLens,
          pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr] ∧
        nXOut = xToVF.length ∧
        ∃ esOf qsOf, RefZetaStageOut ws d tabsF lensF esOf qsOf selIdxF lamIdxF inXF xToVF vToXF⌝ *
      d.dp.ctx.heap pCfg *
      Assn.list pOrder (d.dp.ordV.map d.dp.ctx.nid) *
      Assn.list pTabs tabsF *
      Assn.list pLens lensF *
      Assn.list pSelIdx selIdxF *
      Assn.list pLamIdx lamIdxF *
      Assn.list pInX inXF *
      Assn.list pXToV xToVF *
      Assn.block (pXToV + xToVF.length) (d.n - xToVF.length) *
      Assn.list pVToX vToXF *
      Assn.block pScr (zetaCfgScrWords d.dp.ctx.cfg)

/-- The math after the traceback: the post of `zetaTraceback`, with the root entry accepting and
the repair map equal to the closure run, gives `RefZetaStageOut` by `zetaTrace_root_optimal`. -/
lemma refZeta_out {ws : ℕ} {d : RefZetaStageIn V} {tabs lens : List ℕ}
    {esOf : V → List (ZetaEntry (2 * d.dp.ctx.k + 1) (d.dp.ctx.c + d.dp.ctx.ell))}
    {qsOf : V → List (ℕ × FinGraph)} {selIdx lamIdx inX xToV vToX : List ℕ} {idx : ℕ}
    (htcV : (ZetaTraceCtx.mk d.dp.ctx d.n tabs lens esOf qsOf).Valid ws)
    (hrepMap : d.dp.ctx.repMap = refClosureRun d.dp.ctx.c d.dp.ctx.ell d.dp.ctx.AT
      d.dp.ctx.hAT d.dp.ctx.hbin)
    (hidx_lt : idx < (esOf d.dp.ctx.AT.tree.root).length)
    (hidx_acc : BKCharIso ((esOf d.dp.ctx.AT.tree.root)[idx]'hidx_lt).2.2.2
      (emptyBKState (2 * d.dp.ctx.k + 1) (d.dp.ctx.c + d.dp.ctx.ell)))
    (hsel_len : selIdx.length = d.dp.ctx.cfg.cap)
    (hlam_len : lamIdx.length = d.dp.ctx.cfg.cap)
    (hsel_root : selIdx.getD (d.dp.ctx.nid d.dp.ctx.AT.tree.root) 0 = idx)
    (hlam : ∀ a ∈ d.dp.ctx.AT.tree.appendices d.dp.ctx.Tpref,
      lamIdx.getD (d.dp.ctx.nid a) 0 < (qsOf a).length)
    (htr : ∀ w ∈ dpNodes d.dp.ctx.AT.tree d.dp.ctx.Tpref,
      TraceChoiceAt d.dp.ctx.AT d.dp.ctx.Tpref d.dp.ctx.repMap
        (decodeSelEntry (ZetaTraceCtx.mk d.dp.ctx d.n tabs lens esOf qsOf) selIdx)
        (decodeLamEntry (ZetaTraceCtx.mk d.dp.ctx d.n tabs lens esOf qsOf) lamIdx) w)
    (hmark : MarkSetRep d.n inX xToV vToX
      (lambdaVerts d.dp.ctx.AT d.dp.ctx.Tpref
        (decodeLamEntry (ZetaTraceCtx.mk d.dp.ctx d.n tabs lens esOf qsOf) lamIdx))) :
    RefZetaStageOut ws d tabs lens esOf qsOf selIdx lamIdx inX xToV vToX := by
  have hroot_dp : d.dp.ctx.AT.tree.root ∈ dpNodes d.dp.ctx.AT.tree d.dp.ctx.Tpref :=
    Finset.mem_union_left _
      (d.dp.ctx.AT.tree.root_mem_of_isPrefix_nonempty d.dp.ctx.hpref d.dp.ctx.hne)
  have hsel_eq : decodeSelEntry (ZetaTraceCtx.mk d.dp.ctx d.n tabs lens esOf qsOf) selIdx
      d.dp.ctx.AT.tree.root = (esOf d.dp.ctx.AT.tree.root)[idx]'hidx_lt := by
    have h : selIdx.getD (d.dp.ctx.nid d.dp.ctx.AT.tree.root) 0 <
        (esOf d.dp.ctx.AT.tree.root).length := by
      rw [hsel_root]; exact hidx_lt
    rw [decodeSelEntry_eq h]
    simp only [hsel_root]
  have hrepR := (htcV.2.2.2.1 d.dp.ctx.AT.tree.root hroot_dp).2.2.2
  have hval := (hrepR.2.1 _ (List.getElem_mem hidx_lt)).2
  rw [hrepMap] at hval htr
  rw [← hsel_eq] at hval hidx_acc
  obtain ⟨hlamOn, htw, hadj, hmin⟩ := zetaTrace_root_optimal d.dp.ctx.hAT d.dp.ctx.hbin
    d.dp.ctx.hW d.dp.ctx.hpref d.dp.ctx.hne htr hval hidx_acc
  rw [← hrepMap] at htr
  exact ⟨htcV, hsel_len, hlam_len, hlam, htr, hmark, hlamOn, htw, hadj, hmin⟩

/-- `refZetaStage` meets `refZetaStageSpec`, with the costs of its two calls and a constant. -/
theorem refZetaStage_meets {ws : ℕ} {prog : Program} {f dpP traceP : ℕ} {Kdp Ktr : ℕ}
    (hf : prog.procs[f]? = some (refZetaStage dpP traceP))
    (hdp : Meets ws prog dpP ((zetaDPOnTDSpec (V := V) ws).withCost fun d _ =>
      Kdp * (d.ordV.length * zetaNodeStepCost d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell
        d.ctx.cfg.tabCap + d.ctx.cfg.tabCap + 1)))
    (htr : Meets ws prog traceP ((zetaTracebackSpec (V := V) ws).withCost fun d _ =>
      Ktr * (d.ordV.length * zetaTraceStepCost d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c
        d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 1))) :
    Meets ws prog f ((refZetaStageSpec (V := V) ws).withCost fun d _ =>
      Kdp * (d.dp.ordV.length * zetaNodeStepCost d.dp.ctx.cfg.tw d.dp.ctx.cfg.W d.dp.ctx.cfg.c
        d.dp.ctx.cfg.ell d.dp.ctx.cfg.tabCap + d.dp.ctx.cfg.tabCap + 1) +
      Ktr * (d.dp.ordV.length * zetaTraceStepCost d.dp.ctx.cfg.tw d.dp.ctx.cfg.W d.dp.ctx.cfg.c
        d.dp.ctx.cfg.ell d.dp.ctx.cfg.tabCap + 1) + 40) := by
  sep_enter d with hpre hscr
  obtain ⟨hV, hord, htabs0, hlens0, hsel0, hlam0, hmark0, hrepMap, hY, hv_pref, hv_app, hord_ws,
    hws_n⟩ := hpre
  sep_step from d.dp with htabsF hlensF hdone hlenR hcapR hrowR hrepR hidx_le hidx_first hidx_acc
  have hrepR' := hrepR
  rw [hrepMap] at hrepR'
  obtain ⟨j, hj, hjacc⟩ := refZeta_root_accepts d.dp.ctx.hAT d.dp.ctx.hbin d.dp.ctx.hW
    d.dp.ctx.hpref d.dp.ctx.hne hrepR' hY
  have hidx_lt : idx < esRoot.length := by
    by_contra hcon
    exact hidx_first j hj (by wr_omega) hjacc
  have hacc := hidx_acc hidx_lt
  obtain ⟨esOf, qsOf, hesR, htcV⟩ := refZeta_traceCtx hV htabsF hlensF hdone hlenR hcapR hrowR
    hrepR hv_pref hv_app hws_n
  subst hesR
  clear hidx_first hidx_acc hrepR' hj hjacc hrowR hrepR hdone
  sep_step from (⟨⟨d.dp.ctx, d.n, tabsF, lensF, esOf, qsOf⟩, d.dp.ordV, idx, d.selIdx0,
    d.lamIdx0, d.inX0, d.vToX0⟩ : ZetaTracebackIn V) with hselF hlamF hselR hlamV htrF hmarkF
  have hout : ∃ esOf qsOf,
      RefZetaStageOut ws d tabsF lensF esOf qsOf selIdxF lamIdxF inXF xToVF vToXF :=
    ⟨esOf, qsOf, refZeta_out htcV hrepMap hidx_lt hacc hselF hlamF hselR hlamV htrF hmarkF⟩
  clear htrF hmarkF hlamV htcV hacc
  sep_step -- return nX

/-- The cost of the closure stage `refZetaStage` on the input `d`: the DP and its traceback on
the order of `d`, and the size of the table. -/
def refZetaRunCost (d : RefZetaStageIn V) : ℕ :=
  d.dp.ordV.length * (zetaNodeStepCost d.dp.ctx.cfg.tw d.dp.ctx.cfg.W d.dp.ctx.cfg.c
    d.dp.ctx.cfg.ell d.dp.ctx.cfg.tabCap + zetaTraceStepCost d.dp.ctx.cfg.tw d.dp.ctx.cfg.W
    d.dp.ctx.cfg.c d.dp.ctx.cfg.ell d.dp.ctx.cfg.tabCap) + d.dp.ctx.cfg.tabCap + 1

/-- The cost of `refZetaStage_meets` is at most a constant times `refZetaRunCost`. -/
lemma refZetaStage_cost_le (Kdp Ktr L A B T : ℕ) :
    Kdp * (L * A + T + 1) + Ktr * (L * B + 1) + 40 ≤
      (Kdp + Ktr + 40) * (L * (A + B) + T + 1) := by
  have h1 : Kdp * (L * A + T + 1) ≤ Kdp * (L * (A + B) + T + 1) :=
    Nat.mul_le_mul_left Kdp (by wr_nlinarith)
  have h2 : Ktr * (L * B + 1) ≤ Ktr * (L * (A + B) + T + 1) :=
    Nat.mul_le_mul_left Ktr (by wr_nlinarith)
  have h3 : 40 ≤ 40 * (L * (A + B) + T + 1) := by wr_nlinarith
  wr_nlinarith

universe u

/-- **The cost of the closure stage with one constant**: for callees with the given constants
`Kdp` and `Ktr` for every vertex type `V`, the stage costs `K * refZetaRunCost d` for every `V`,
with `K` the same for every word size and program. -/
theorem refZetaStage_meetsO (Kdp Ktr : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f dpP traceP : ℕ},
      prog.procs[f]? = some (refZetaStage dpP traceP) →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog dpP ((zetaDPOnTDSpec (V := V) ws).withCost fun d _ =>
          Kdp * (d.ordV.length *
            zetaNodeStepCost d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap +
            d.ctx.cfg.tabCap + 1))) →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog traceP ((zetaTracebackSpec (V := V) ws).withCost fun d _ =>
          Ktr * (d.ordV.length * zetaTraceStepCost d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c
            d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 1))) →
      ∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog f ((refZetaStageSpec (V := V) ws).withCost fun d _ =>
          K * refZetaRunCost d) :=
  ⟨Kdp + Ktr + 40, fun hf hKdp hKtr V _ _ =>
    (refZetaStage_meets hf (hKdp V) (hKtr V)).withCost_mono fun _ _ =>
      refZetaStage_cost_le Kdp Ktr _ _ _ _⟩

end RefZetaStage

end MinorDecomp.Dyn
