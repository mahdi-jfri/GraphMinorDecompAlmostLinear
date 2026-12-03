module

public import MinorDecomp.Dyn.WramZetaTrace3

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Dyn.WramDynOpsUnifZeta
import WordRAM.Sep.Tactic

/-!
# Top-Down `zetaDP` Traceback Driver and Module (`WramZetaTrace`)

Implements and verifies `zetaTraceStepL`, `zetaTraceStepNoL`, `zetaTraceStep`, `zetaTraceback`,
and the composed deterministic module `zetaTraceMod` (`[Dyn2023, Lemma 4.23, Step 1]`):

* Runs top-down by scanning the bottom-up topological order `pOrder[0..ordLen)` in reverse
  (`i = ordLen - 1, ..., 0`), needing zero auxiliary DFS stack.
* Populates `pSelIdx[u]` for every `u ∈ dpNodes AT.tree Tpref`, `pLamIdx[a]` for every appendix
  `a ∈ App(Tpref)`, and marks `X = lambdaVerts AT Tpref lam` into `(pInX, pXToV, pVToX)` via
  `zetaMarkUnique` in `O_{k,c,ℓ}(|T_pref| + 1)` total time.
* Bridges the traced-back arrays directly to `zetaTrace_root_optimal`, yielding `IsLambdaOn`,
  `TreewidthAtMost (2*k+1)`, `lambdaGraph = torso G VG X`, and `IsWeightMinimal`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Traceback State and `zetaTraceStep` Dispatchers -/

section ZetaTraceDriver

/-- Handles the `l < cap` branch of `zetaTraceStep` (`twoP` if `r < cap`, else `oneP`). -/
wram_def zetaTraceStepL (oneP twoP : ℕ) (pCfg, pTabs, pLens, pSelIdx, pScr, u, l, r, cap) {
  if r < cap {
    _r := twoP(pCfg, pTabs, pLens, pSelIdx, pScr, u, l, r)
    return 0
  } else {
    _r := oneP(pCfg, pTabs, pLens, pSelIdx, pScr, u, l)
    return 0
  }
}

/-- Handles the `¬ l < cap` branch of `zetaTraceStep` (`oneP` if `r < cap`, else leaf no-op). -/
wram_def zetaTraceStepNoL (oneP : ℕ) (pCfg, pTabs, pLens, pSelIdx, pScr, u, r, cap) {
  if r < cap {
    _r := oneP(pCfg, pTabs, pLens, pSelIdx, pScr, u, r)
    return 0
  } else {
    return 0
  }
}

/-- Dispatches one node `u ∈ dpNodes AT.tree Tpref` during top-down traceback:
for an appendix `u`, resolves `lam[u]` and marks `H_best.verts` via `appP`; for a prefix node `u`,
marks `bag[u]` via `markP` and propagates selected child indices via `stepLP` / `stepNoLP`. -/
wram_def zetaTraceStep (appP markP stepLP stepNoLP : ℕ)
    (pCfg, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr, u, nX) {
  ell := mem[pCfg + 3]
  cap := mem[pCfg + 4]
  pLeft := mem[pCfg + 14]
  pRight := mem[pCfg + 15]
  pBagLen := mem[pCfg + 16]
  pBag := mem[pCfg + 17]
  pIsApp := mem[pCfg + 21]
  ia := mem[pIsApp + u]
  if ia == 1 {
    nX1 := appP(pCfg, pTabs, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr, u, nX)
    return nX1
  } else {
    B := ell + 1
    kB := mem[pBagLen + u]
    pBagU := pBag + u * B
    nX1 := markP(pBagU, kB, pInX, pXToV, pVToX, nX)
    l := mem[pLeft + u]
    r := mem[pRight + u]
    if l < cap {
      _r := stepLP(pCfg, pTabs, pLens, pSelIdx, pScr, u, l, r, cap)
      return nX1
    } else {
      _r := stepNoLP(pCfg, pTabs, pLens, pSelIdx, pScr, u, r, cap)
      return nX1
    }
  }
}

/-- Top-down `zetaDP` traceback over `pOrder[0..ordLen)` in reverse (`O_{k,c,ℓ}(|T_pref| + 1)`),
populating `pSelIdx`, `pLamIdx`, and marking `X = lambdaVerts AT Tpref lam` into
`(pInX, pXToV, pVToX)`. Returns `|X|`. -/
wram_def zetaTraceback (traceStepP : ℕ)
    (pCfg, pOrder, ordLen, root, idxOut, pTabs, pLens,
     pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr) {
  mem[pSelIdx + root] := idxOut
  nX := 0
  i := ordLen
  while 0 < i {
    i := i - 1
    u := mem[pOrder + i]
    nX := traceStepP(pCfg, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr, u, nX)
  }
  return nX
}

/-- Populated DP tables + decoded per-node entry and closure-representative lists on a `ZetaTDCtx`. -/
structure ZetaTraceCtx (V : Type*) [Fintype V] [DecidableEq V] where
  ctx : ZetaTDCtx V
  n : ℕ
  tabs : List ℕ
  lens : List ℕ
  esOf : V → List (ZetaEntry (2 * ctx.k + 1) (ctx.c + ctx.ell))
  qsOf : V → List (ℕ × FinGraph)

/-- Validity of a `ZetaTraceCtx`: `ctx.Valid ws`, every `v ∈ dpNodes` has its DP table represented
by `esOf v`, every appendix `a` has its closure row represented by `qsOf a`, and all vertices `< n`. -/
def ZetaTraceCtx.Valid {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) (tc : ZetaTraceCtx V) : Prop :=
  tc.ctx.Valid ws ∧
  tc.tabs.length = tc.ctx.cfg.cap * (tc.ctx.cfg.tabCap * tc.ctx.cfg.Z) ∧
  tc.lens.length = tc.ctx.cfg.cap ∧
  (∀ v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref,
    tc.lens.getD (tc.ctx.nid v) 0 = (tc.esOf v).length ∧
    (tc.esOf v).length ≤ tc.ctx.cfg.tabCap ∧
    (flatRow tc.tabs (tc.ctx.cfg.tabCap * tc.ctx.cfg.Z) (tc.ctx.nid v)).take
        ((tc.esOf v).length * tc.ctx.cfg.Z) =
      encodeZetaTable (tc.ctx.cfg.cap + 1) (2 * tc.ctx.k + 1) (tc.ctx.c + tc.ctx.ell) tc.ctx.ell
        (tc.ctx.AT.adhesion v) (tc.esOf v) ∧
    ZetaTableRep (2 * tc.ctx.k + 1) (tc.ctx.c + tc.ctx.ell) (tc.ctx.AT.adhesion v) (tc.esOf v)
      (zetaDPIso tc.ctx.c tc.ctx.k tc.ctx.ell tc.ctx.AT tc.ctx.hbin tc.ctx.Tpref tc.ctx.repMap v)) ∧
  (∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
    ClStateRep tc.ctx.c tc.ctx.ell (tc.ctx.AT.adhesion a) (tc.qsOf a) (tc.ctx.repMap a) ∧
    (flatRow tc.ctx.clStateFlat tc.ctx.cfg.clRowW (tc.ctx.nid a)).getD 0 0 = (tc.qsOf a).length ∧
    ((flatRow tc.ctx.clStateFlat tc.ctx.cfg.clRowW (tc.ctx.nid a)).drop 1).take
        ((tc.qsOf a).length * tc.ctx.cfg.E) =
      encodeClState tc.ctx.c tc.ctx.ell (tc.qsOf a) ∧
    (∀ p ∈ tc.ctx.repMap a, ∀ v ∈ p.2.verts, v < tc.n)) ∧
  (∀ v ∈ tc.ctx.Tpref, ∀ x ∈ tc.ctx.AT.bag v, x < tc.n) ∧
  tc.ctx.cfg.cap * (tc.ctx.cfg.tabCap * tc.ctx.cfg.Z) + tc.ctx.cfg.cap * tc.ctx.cfg.clRowW +
    tc.ctx.cfg.cap * ((tc.ctx.ell + 1) * (tc.ctx.ell + 1)) + zetaCfgScrWords tc.ctx.cfg +
    (tc.ctx.c + tc.ctx.ell + 1) * (tc.ctx.c + tc.ctx.ell + 1) + tc.n + 512 < 2 ^ ws

/-- Extracts a `ZetaTraceCtx` from `zetaDPOnTD`'s postcondition. -/
lemma zetaTraceCtx_of_dpDone {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {ctx : ZetaTDCtx V} {n : ℕ} {tabs lens : List ℕ}
    (hV : ctx.Valid ws)
    (htl : tabs.length = ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z))
    (hll : lens.length = ctx.cfg.cap)
    (hdone : ∀ v ∈ dpNodes ctx.AT.tree ctx.Tpref, ZetaNodeDone ctx tabs lens v)
    (hv_pref : ∀ v ∈ ctx.Tpref, ∀ x ∈ ctx.AT.bag v, x < n)
    (hv_app : ∀ a ∈ ctx.AT.tree.appendices ctx.Tpref, ∀ p ∈ ctx.repMap a, ∀ x ∈ p.2.verts, x < n)
    (hws_n : ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z) + ctx.cfg.cap * ctx.cfg.clRowW +
      ctx.cfg.cap * ((ctx.ell + 1) * (ctx.ell + 1)) + zetaCfgScrWords ctx.cfg +
      (ctx.c + ctx.ell + 1) * (ctx.c + ctx.ell + 1) + n + 512 < 2 ^ ws) :
    ∃ (esOf : V → List (ZetaEntry (2 * ctx.k + 1) (ctx.c + ctx.ell)))
      (qsOf : V → List (ℕ × FinGraph)),
      (ZetaTraceCtx.mk ctx n tabs lens esOf qsOf).Valid ws := by
  have hZeq : ctx.cfg.Z = zetaEntryWords (2 * ctx.k + 1) (ctx.c + ctx.ell) ctx.ell := by
    rw [hV.1.1, hV.2.1, hV.2.2.1, hV.2.2.2.2.1]
  have hEeq : ctx.cfg.E = clEntryWords ctx.c ctx.ell := by
    rw [hV.1.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1]
  have hcl_app := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let esOf : V → List (ZetaEntry (2 * ctx.k + 1) (ctx.c + ctx.ell)) := fun v =>
    if hv : v ∈ dpNodes ctx.AT.tree ctx.Tpref then (hdone v hv).choose else []
  let qsOf : V → List (ℕ × FinGraph) := fun a =>
    if ha : a ∈ ctx.AT.tree.appendices ctx.Tpref then (hcl_app a ha).1.choose else []
  refine ⟨esOf, qsOf, hV, htl, hll, ?_, ?_, hv_pref, hws_n⟩
  · intro v hv
    have hsp := (hdone v hv).choose_spec
    simp only [esOf, hv, ↓reduceDIte]
    rw [hZeq]; exact hsp
  · intro a ha
    have hsp := (hcl_app a ha).1.choose_spec
    simp only [qsOf, ha, ↓reduceDIte]
    exact ⟨hsp.1, hsp.2.2.1, by rw [hEeq]; exact hsp.2.2.2, hv_app a ha⟩

/-- Node `v` has a valid selected entry index in `selIdx`. -/
def SelValidAt {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (selIdx : List ℕ) (v : V) : Prop :=
  selIdx.getD (tc.ctx.nid v) 0 < (tc.esOf v).length

/-- Decoded selected `ZetaEntry` at `v` (using `emptyBKState` default if out of range). -/
noncomputable def decodeSelEntry {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (selIdx : List ℕ) (v : V) :
    ZetaEntry (2 * tc.ctx.k + 1) (tc.ctx.c + tc.ctx.ell) :=
  (tc.esOf v).getD (selIdx.getD (tc.ctx.nid v) 0) (0, 0, ∅, emptyBKState _ _)

/-- Decoded appendix representative `(d_a, H_a)` at `a`. -/
noncomputable def decodeLamEntry {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (lamIdx : List ℕ) (a : V) : ℕ × FinGraph :=
  (tc.qsOf a).getD (lamIdx.getD (tc.ctx.nid a) 0) (0, ⟨∅, ∅⟩)

lemma decodeSelEntry_eq {V : Type*} [Fintype V] [DecidableEq V]
    {tc : ZetaTraceCtx V} {selIdx : List ℕ} {v : V}
    (h : selIdx.getD (tc.ctx.nid v) 0 < (tc.esOf v).length) :
    decodeSelEntry tc selIdx v = (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'h :=
  List.getD_eq_getElem _ _ h

lemma decodeLamEntry_eq {V : Type*} [Fintype V] [DecidableEq V]
    {tc : ZetaTraceCtx V} {lamIdx : List ℕ} {a : V}
    (h : lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length) :
    decodeLamEntry tc lamIdx a = (tc.qsOf a)[lamIdx.getD (tc.ctx.nid a) 0]'h :=
  List.getD_eq_getElem _ _ h

/-- Vertices contributed by node `v` under `lamIdx`: `H_best.verts` if `v ∈ App`, else `AT.bag v`. -/
noncomputable def traceNodeVerts {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (lamIdx : List ℕ) (v : V) : Finset ℕ :=
  if v ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref then
    (decodeLamEntry tc lamIdx v).2.verts
  else
    tc.ctx.AT.bag v

/-- Local post-condition established when `zetaTraceStep` finishes node `v`. -/
def TraceStepDoneAt {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (selIdx lamIdx : List ℕ) (v : V) : Prop :=
  SelValidAt tc selIdx v ∧
  (v ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref → lamIdx.getD (tc.ctx.nid v) 0 < (tc.qsOf v).length) ∧
  (v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref → ∀ ch ∈ tc.ctx.AT.tree.children v, SelValidAt tc selIdx ch) ∧
  TraceChoiceAt tc.ctx.AT tc.ctx.Tpref tc.ctx.repMap
    (decodeSelEntry tc selIdx) (decodeLamEntry tc lamIdx) v

private lemma zetaTrace_leaf_choice {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {tc : ZetaTraceCtx V} {selIdx lamIdx : List ℕ} {v : V}
    (hV : tc.Valid ws) (hv_dp : v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref)
    (hv_napp : v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref)
    (hc0 : tc.ctx.AT.tree.children v = ∅)
    (hsel : SelValidAt tc selIdx v) :
    TraceChoiceAt tc.ctx.AT tc.ctx.Tpref tc.ctx.repMap
      (decodeSelEntry tc selIdx) (decodeLamEntry tc lamIdx) v := by
  unfold TraceChoiceAt
  simp only [hv_napp, hc0, ↓reduceIte]
  rw [decodeSelEntry_eq hsel]
  have hrep := (hV.2.2.2.1 v hv_dp).2.2.2
  have hval := (hrep.2.1 _ (List.getElem_mem hsel)).2
  rw [← zetaStepLeafFn_eq_zetaDPIso tc.ctx.hAT hv_napp hc0] at hval
  unfold zetaStepLeafFn at hval
  split_ifs at hval with hc
  · rcases hc with ⟨hW0, q', hq', hiso⟩
    have hinj := WithTop.coe_injective hval
    have hs0 : ((tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel).1 = 0 :=
      (congrArg (fun a : ℕ ×ₗ ℕ => (ofLex a).1) hinj).symm
    have hd0 : ((tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel).2.1 = 0 :=
      (congrArg (fun a : ℕ ×ₗ ℕ => (ofLex a).2) hinj).symm
    have hbg_eq : prefixLeafBG tc.ctx.AT v =
        mkLeafBG (tc.ctx.AT.bag v) (tc.ctx.AT.adhesion v) (tc.ctx.AT.edges v)
          (tc.ctx.AT.adhesion_subset_bag v) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbag_eq, _⟩ := hV.1
      have hcan := (hbag_eq v).2.2.2
      unfold prefixLeafBG mkLeafBG
      congr 1; ext u w
      simp only [not_and]
      constructor
      · rintro ⟨hne, hnadh, he⟩
        exact ⟨hne, (hcan s(u, w) he).2 u (Sym2.mem_mk_left u w),
          (hcan s(u, w) he).2 w (Sym2.mem_mk_right u w), hnadh, he⟩
      · rintro ⟨hne, _, _, hnadh, he⟩
        exact ⟨hne, hnadh, he⟩
    exact ⟨hs0, hd0, hW0, q', hbg_eq ▸ hq', bkCharIso_symm hiso⟩
  · exact absurd hval WithTop.top_ne_coe

private lemma zetaTrace_node_children_dp {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} {Tpref : Finset V} (_hpref : T.IsPrefix Tpref)
    {v w : V} (hv_dp : v ∈ dpNodes T Tpref) (hv_napp : v ∉ T.appendices Tpref)
    (hw : w ∈ T.children v) : w ∈ dpNodes T Tpref := by
  have hv_pref : v ∈ Tpref := (Finset.mem_union.mp hv_dp).resolve_right hv_napp
  have hpw : T.parent w = some v := (T.mem_children_iff).mp hw
  by_cases hwp : w ∈ Tpref
  · exact Finset.mem_union_left _ hwp
  · exact Finset.mem_union_right _ ((T.mem_appendices_iff).mpr ⟨hwp, v, hv_pref, hpw⟩)

/-- Input bundle for `zetaTraceStepLSpec` / `zetaTraceStepNoLSpec` (non-appendix child propagation). -/
structure ZetaTraceStepChildIn (V : Type*) [Fintype V] [DecidableEq V] where
  tc : ZetaTraceCtx V
  v : V
  selIdx : List ℕ

noncomputable def zetaTraceStepLSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaTraceStepChildIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ),
      let u := d.tc.ctx.nid d.v
      let l := d.tc.ctx.leftList.getD u d.tc.ctx.cfg.cap
      let r := d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, u, l, r, d.tc.ctx.cfg.cap] ∧
        pScr + zetaCfgScrWords d.tc.ctx.cfg < 2 ^ ws ∧
        d.tc.Valid ws ∧
        d.v ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref ∧
        d.v ∉ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref ∧
        l < d.tc.ctx.cfg.cap ∧
        d.selIdx.length = d.tc.ctx.cfg.cap ∧
        SelValidAt d.tc d.selIdx d.v⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ) (selIdx' : List ℕ),
      let u := d.tc.ctx.nid d.v
      let l := d.tc.ctx.leftList.getD u d.tc.ctx.cfg.cap
      let r := d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, u, l, r, d.tc.ctx.cfg.cap] ∧
        selIdx'.length = d.tc.ctx.cfg.cap ∧
        (∀ w : V, w ∉ d.tc.ctx.AT.tree.children d.v →
          selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0) ∧
        (∀ ch ∈ d.tc.ctx.AT.tree.children d.v, SelValidAt d.tc selIdx' ch) ∧
        (∀ lamIdx, TraceChoiceAt d.tc.ctx.AT d.tc.ctx.Tpref d.tc.ctx.repMap
          (decodeSelEntry d.tc selIdx') (decodeLamEntry d.tc lamIdx) d.v)⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx selIdx' *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)

noncomputable def zetaTraceStepNoLSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaTraceStepChildIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ),
      let u := d.tc.ctx.nid d.v
      let l := d.tc.ctx.leftList.getD u d.tc.ctx.cfg.cap
      let r := d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, u, r, d.tc.ctx.cfg.cap] ∧
        pScr + zetaCfgScrWords d.tc.ctx.cfg < 2 ^ ws ∧
        d.tc.Valid ws ∧
        d.v ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref ∧
        d.v ∉ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref ∧
        ¬ l < d.tc.ctx.cfg.cap ∧
        d.selIdx.length = d.tc.ctx.cfg.cap ∧
        SelValidAt d.tc d.selIdx d.v⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ) (selIdx' : List ℕ),
      let u := d.tc.ctx.nid d.v
      let r := d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, u, r, d.tc.ctx.cfg.cap] ∧
        selIdx'.length = d.tc.ctx.cfg.cap ∧
        (∀ w : V, w ∉ d.tc.ctx.AT.tree.children d.v →
          selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0) ∧
        (∀ ch ∈ d.tc.ctx.AT.tree.children d.v, SelValidAt d.tc selIdx' ch) ∧
        (∀ lamIdx, TraceChoiceAt d.tc.ctx.AT d.tc.ctx.Tpref d.tc.ctx.repMap
          (decodeSelEntry d.tc selIdx') (decodeLamEntry d.tc lamIdx) d.v)⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx selIdx' *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)

private lemma zetaTrace_one_cast_entries {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {tc : ZetaTraceCtx V} {v y : V} {selIdx : List ℕ}
    (hV : tc.Valid ws) (hv_dp : v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref)
    (hv_napp : v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref)
    (hc1 : tc.ctx.AT.tree.children v = {y}) (hsel : SelValidAt tc selIdx v) :
    let eU := (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel
    eU.2.2.1 ⊆ pairFinset (tc.ctx.AT.adhesion v) ∧
    ∃ ey ∈ tc.esOf y,
      ZetaOneMatch (2 * tc.ctx.k + 1) (tc.ctx.c + tc.ctx.ell)
        ⟨tc.ctx.AT.bag v, tc.ctx.AT.edges v⟩
        (tc.ctx.AT.adhesion v) (tc.ctx.AT.adhesion y) ey eU := by
  have hy_ch : y ∈ tc.ctx.AT.tree.children v := by rw [hc1]; exact Finset.mem_singleton_self y
  have hy_dp : y ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref :=
    zetaTrace_node_children_dp tc.ctx.hpref hv_dp hv_napp hy_ch
  have hrepU := (hV.2.2.2.1 v hv_dp).2.2.2
  have hrepY := (hV.2.2.2.1 y hy_dp).2.2.2
  have heU_mem : (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel ∈ tc.esOf v := List.getElem_mem hsel
  exact ⟨(hrepU.2.1 _ heU_mem).1,
    zetaTraceOne_exists hv_napp hc1 hrepU hrepY heU_mem⟩

private lemma zetaTrace_two_cast_entries {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {tc : ZetaTraceCtx V} {v y z : V} {selIdx : List ℕ}
    (hV : tc.Valid ws) (hv_dp : v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref)
    (hv_napp : v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref)
    (hyz_ne : y ≠ z) (hc2 : tc.ctx.AT.tree.children v = {y, z}) (hsel : SelValidAt tc selIdx v) :
    let eU := (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel
    eU.2.2.1 ⊆ pairFinset (tc.ctx.AT.adhesion v) ∧
    ∃ ey ∈ tc.esOf y, ∃ ez ∈ tc.esOf z,
      ZetaTwoMatch (2 * tc.ctx.k + 1) (tc.ctx.c + tc.ctx.ell)
        ⟨tc.ctx.AT.bag v, tc.ctx.AT.edges v⟩
        (tc.ctx.AT.adhesion v) (tc.ctx.AT.adhesion y) (tc.ctx.AT.adhesion z) ey ez eU := by
  have hy_ch : y ∈ tc.ctx.AT.tree.children v := by rw [hc2]; simp
  have hz_ch : z ∈ tc.ctx.AT.tree.children v := by rw [hc2]; simp
  have hy_dp := zetaTrace_node_children_dp tc.ctx.hpref hv_dp hv_napp hy_ch
  have hz_dp := zetaTrace_node_children_dp tc.ctx.hpref hv_dp hv_napp hz_ch
  have hrepU := (hV.2.2.2.1 v hv_dp).2.2.2
  have hrepY := (hV.2.2.2.1 y hy_dp).2.2.2
  have hrepZ := (hV.2.2.2.1 z hz_dp).2.2.2
  have heU_mem : (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel ∈ tc.esOf v := List.getElem_mem hsel
  exact ⟨(hrepU.2.1 _ heU_mem).1,
    zetaTraceTwo_exists hv_napp hyz_ne hc2 hrepU hrepY hrepZ heU_mem⟩

private lemma zetaTrace_one_choice_of_post {V : Type*} [Fintype V] [DecidableEq V]
    {tc : ZetaTraceCtx V} {v y : V} {selIdx : List ℕ} {iy : ℕ}
    {tw0 W0 : ℕ} (htw : tw0 = 2 * tc.ctx.k + 1) (hW : W0 = tc.ctx.c + tc.ctx.ell)
    (hv_napp : v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref)
    (hc1 : tc.ctx.AT.tree.children v = {y})
    (hnid_inj : Function.Injective tc.ctx.nid) (hy_lt : tc.ctx.nid y < tc.ctx.cfg.cap)
    (hsellen : selIdx.length = tc.ctx.cfg.cap) (hsel_v : SelValidAt tc selIdx v)
    (hne_vy : v ≠ y)
    {X Y : Finset ℕ} (hX : X = tc.ctx.AT.adhesion v) (hY : Y = tc.ctx.AT.adhesion y)
    {esU esY : List (ZetaEntry tw0 W0)}
    (hesU : esU = htw.symm ▸ hW.symm ▸ tc.esOf v)
    (hesY : esY = htw.symm ▸ hW.symm ▸ tc.esOf y)
    (hpost : ∃ hy : iy < esY.length, ∀ he : selIdx.getD (tc.ctx.nid v) 0 < esU.length,
      ZetaOneMatch tw0 W0 ⟨tc.ctx.AT.bag v, tc.ctx.AT.edges v⟩ X Y (esY[iy]'hy) (esU[selIdx.getD (tc.ctx.nid v) 0]'he)) :
    let selIdx' := selIdx.set (tc.ctx.nid y) iy
    selIdx'.length = tc.ctx.cfg.cap ∧
    (∀ w : V, w ∉ tc.ctx.AT.tree.children v →
      selIdx'.getD (tc.ctx.nid w) 0 = selIdx.getD (tc.ctx.nid w) 0) ∧
    (∀ ch ∈ tc.ctx.AT.tree.children v, SelValidAt tc selIdx' ch) ∧
    (∀ lamIdx, TraceChoiceAt tc.ctx.AT tc.ctx.Tpref tc.ctx.repMap
      (decodeSelEntry tc selIdx') (decodeLamEntry tc lamIdx) v) := by
  subst htw; subst hW; subst hX; subst hY; subst hesU; subst hesY
  rcases hpost with ⟨hiy_lt, hmatch⟩
  have hne_id : tc.ctx.nid v ≠ tc.ctx.nid y := fun h => hne_vy (hnid_inj h)
  have hsel'_len : (selIdx.set (tc.ctx.nid y) iy).length = tc.ctx.cfg.cap := by rw [List.length_set]; exact hsellen
  have hget_y : (selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid y) 0 = iy := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getElem_set_self]
  have hget_ne : ∀ w : V, w ≠ y → (selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid w) 0 = selIdx.getD (tc.ctx.nid w) 0 := by
    intro w hw
    by_cases hlt : tc.ctx.nid w < tc.ctx.cfg.cap
    · rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega),
          List.getElem_set_ne (fun h => hw (hnid_inj h.symm))]
    · rw [List.getD_eq_default _ 0 (by wr_omega), List.getD_eq_default _ 0 (by wr_omega)]
  refine ⟨hsel'_len, fun w hw => hget_ne w (by rw [hc1, Finset.mem_singleton] at hw; exact hw),
    fun ch hch => by rw [hc1, Finset.mem_singleton] at hch; subst hch; unfold SelValidAt; rwa [hget_y],
    fun lamIdx => ?_⟩
  unfold TraceChoiceAt
  have hne0 : tc.ctx.AT.tree.children v ≠ ∅ := by rw [hc1]; exact Finset.singleton_ne_empty y
  simp only [hv_napp, hne0, ↓reduceIte]
  refine ⟨fun y' hy' => ?_, fun y' z' hne' hyz' => ?_⟩
  · have heq : y' = y := Finset.singleton_injective (hy'.symm.trans hc1)
    subst y'
    have hv_sel' : (selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid v) 0 = selIdx.getD (tc.ctx.nid v) 0 :=
      hget_ne v hne_vy
    have hsel_v' : (selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid v) 0 < (tc.esOf v).length := by
      rw [hv_sel']; exact hsel_v
    have hsel_y' : (selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid y) 0 < (tc.esOf y).length := by
      rw [hget_y]; exact hiy_lt
    rw [decodeSelEntry_eq hsel_y', decodeSelEntry_eq hsel_v']
    have h1 : (tc.esOf y)[(selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid y) 0]'hsel_y' = (tc.esOf y)[iy]'hiy_lt := by
      congr 1
    have h2 : (tc.esOf v)[(selIdx.set (tc.ctx.nid y) iy).getD (tc.ctx.nid v) 0]'hsel_v' =
        (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel_v := by congr 1
    rw [h1, h2]; exact hmatch hsel_v
  · have hc := congrArg Finset.card (hc1.symm.trans hyz')
    rw [Finset.card_singleton, Finset.card_pair hne'] at hc; wr_omega

private lemma zetaTrace_two_choice_of_post {V : Type*} [Fintype V] [DecidableEq V]
    {tc : ZetaTraceCtx V} {v y z : V} {selIdx : List ℕ} {iy iz : ℕ}
    {tw0 W0 : ℕ} (htw : tw0 = 2 * tc.ctx.k + 1) (hW : W0 = tc.ctx.c + tc.ctx.ell)
    (hv_napp : v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref)
    (hyz_ne : y ≠ z) (hc2 : tc.ctx.AT.tree.children v = {y, z})
    (hnid_inj : Function.Injective tc.ctx.nid)
    (hy_lt : tc.ctx.nid y < tc.ctx.cfg.cap) (hz_lt : tc.ctx.nid z < tc.ctx.cfg.cap)
    (hsellen : selIdx.length = tc.ctx.cfg.cap) (hsel_v : SelValidAt tc selIdx v)
    (hne_vy : v ≠ y) (hne_vz : v ≠ z)
    {X Y Zs : Finset ℕ} (hX : X = tc.ctx.AT.adhesion v) (hY : Y = tc.ctx.AT.adhesion y)
    (hZs : Zs = tc.ctx.AT.adhesion z)
    {esU esY esZ : List (ZetaEntry tw0 W0)}
    (hesU : esU = htw.symm ▸ hW.symm ▸ tc.esOf v)
    (hesY : esY = htw.symm ▸ hW.symm ▸ tc.esOf y)
    (hesZ : esZ = htw.symm ▸ hW.symm ▸ tc.esOf z)
    (hpost : ∃ (hy : iy < esY.length) (hz : iz < esZ.length),
      ∀ he : selIdx.getD (tc.ctx.nid v) 0 < esU.length,
        ZetaTwoMatch tw0 W0 ⟨tc.ctx.AT.bag v, tc.ctx.AT.edges v⟩ X Y Zs
          (esY[iy]'hy) (esZ[iz]'hz) (esU[selIdx.getD (tc.ctx.nid v) 0]'he)) :
    let selIdx' := (selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz
    selIdx'.length = tc.ctx.cfg.cap ∧
    (∀ w : V, w ∉ tc.ctx.AT.tree.children v →
      selIdx'.getD (tc.ctx.nid w) 0 = selIdx.getD (tc.ctx.nid w) 0) ∧
    (∀ ch ∈ tc.ctx.AT.tree.children v, SelValidAt tc selIdx' ch) ∧
    (∀ lamIdx, TraceChoiceAt tc.ctx.AT tc.ctx.Tpref tc.ctx.repMap
      (decodeSelEntry tc selIdx') (decodeLamEntry tc lamIdx) v) := by
  subst htw; subst hW; subst hX; subst hY; subst hZs; subst hesU; subst hesY; subst hesZ
  rcases hpost with ⟨hiy_lt, hiz_lt, hmatch⟩
  have hsel'_len : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).length = tc.ctx.cfg.cap := by
    rw [List.length_set, List.length_set]; exact hsellen
  have hget_z : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid z) 0 = iz := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getElem_set_self]
  have hget_y : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid y) 0 = iy := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega),
        List.getElem_set_ne (fun h => hyz_ne (hnid_inj h.symm)),
        List.getElem_set_self]
  have hget_ne : ∀ w : V, w ≠ y → w ≠ z →
      ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid w) 0 =
        selIdx.getD (tc.ctx.nid w) 0 := by
    intro w hwy hwz
    by_cases hlt : tc.ctx.nid w < tc.ctx.cfg.cap
    · rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega),
          List.getElem_set_ne (fun h => hwz (hnid_inj h.symm)),
          List.getElem_set_ne (fun h => hwy (hnid_inj h.symm))]
    · rw [List.getD_eq_default _ 0 (by wr_omega), List.getD_eq_default _ 0 (by wr_omega)]
  refine ⟨hsel'_len, fun w hw => hget_ne w (by rw [hc2] at hw; simp at hw; exact hw.1)
      (by rw [hc2] at hw; simp at hw; exact hw.2),
    fun ch hch => by
      rw [hc2, Finset.mem_insert, Finset.mem_singleton] at hch
      rcases hch with rfl | rfl
      · unfold SelValidAt; rwa [hget_y]
      · unfold SelValidAt; rwa [hget_z],
    fun lamIdx => ?_⟩
  unfold TraceChoiceAt
  have hne0 : tc.ctx.AT.tree.children v ≠ ∅ := by rw [hc2]; exact Finset.insert_ne_empty y {z}
  simp only [hv_napp, hne0, ↓reduceIte]
  refine ⟨fun y' hy' => ?_, fun y' z' hne' hyz' => ?_⟩
  · have hc := congrArg Finset.card (hc2.symm.trans hy')
    rw [Finset.card_pair hyz_ne, Finset.card_singleton] at hc; wr_omega
  · have hpair : ({y', z'} : Finset V) = {y, z} := hyz'.symm.trans hc2
    have hv_sel' : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid v) 0 =
        selIdx.getD (tc.ctx.nid v) 0 := hget_ne v hne_vy hne_vz
    have hsel_v' : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid v) 0 < (tc.esOf v).length := by
      rw [hv_sel']; exact hsel_v
    have hsel_y' : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid y) 0 < (tc.esOf y).length := by
      rw [hget_y]; exact hiy_lt
    have hsel_z' : ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz).getD (tc.ctx.nid z) 0 < (tc.esOf z).length := by
      rw [hget_z]; exact hiz_lt
    have h1 : decodeSelEntry tc ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz) y = (tc.esOf y)[iy]'hiy_lt := by
      rw [decodeSelEntry_eq hsel_y']; congr 1
    have h2 : decodeSelEntry tc ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz) z = (tc.esOf z)[iz]'hiz_lt := by
      rw [decodeSelEntry_eq hsel_z']; congr 1
    have h3 : decodeSelEntry tc ((selIdx.set (tc.ctx.nid y) iy).set (tc.ctx.nid z) iz) v =
        (tc.esOf v)[selIdx.getD (tc.ctx.nid v) 0]'hsel_v := by
      rw [decodeSelEntry_eq hsel_v']; congr 1
    have hy'_m : y' ∈ ({y, z} : Finset V) := hpair ▸ Finset.mem_insert_self y' {z'}
    have hz'_m : z' ∈ ({y, z} : Finset V) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z')
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'_m hz'_m
    rcases hy'_m with rfl | rfl <;> rcases hz'_m with rfl | rfl
    · exact absurd rfl hne'
    · rw [h1, h2, h3]; exact hmatch hsel_v
    · rw [h1, h2, h3]
      obtain ⟨hs, hd, hW, q', hq', hiso⟩ := hmatch hsel_v
      dsimp only at hq'
      refine ⟨by rw [Nat.add_comm]; exact hs, by rw [Nat.add_comm]; exact hd, by rwa [Finset.union_comm], q', ?_, hiso⟩
      have hsym := bkAutomatonDet_isSymmetric (2 * tc.ctx.k + 1) (tc.ctx.c + tc.ctx.ell)
      rw [Finset.union_comm ((tc.esOf y')[iz]'hiz_lt).2.2.1]
      exact (hsym _ _ _ _ _ _ _).symm ▸ hq'
    · exact absurd rfl hne'

private lemma zetaTrace_two_sum_ws {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {tc : ZetaTraceCtx V} {y z : V}
    (hV : tc.Valid ws) (hy_dp : y ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref)
    (hz_dp : z ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref) :
    ∀ ey ∈ tc.esOf y, ∀ ez ∈ tc.esOf z, ey.1 + ez.1 < 2 ^ ws ∧
      (ey.2.1 + ez.2.1) / (tc.ctx.cfg.cap + 1) < 2 ^ ws ∧
      ey.2.1 % (tc.ctx.cfg.cap + 1) + ez.2.1 % (tc.ctx.cfg.cap + 1) < 2 ^ ws := by
  have hrepY := (hV.2.2.2.1 y hy_dp).2.2.2
  have hrepZ := (hV.2.2.2.1 z hz_dp).2.2.2
  have hval_bd := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmaxS := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmaxD := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL_ws := hV.1.cap_ws
  intro ey hey ez hez
  have hby := hval_bd y hy_dp ey.2.2.2 ey.2.2.1 ey.1 ey.2.1 (hrepY.2.1 ey hey).2
  have hbz := hval_bd z hz_dp ez.2.2.2 ez.2.2.1 ez.1 ez.2.1 (hrepZ.2.1 ez hez).2
  have hdiv : (ey.2.1 + ez.2.1) / (tc.ctx.cfg.cap + 1) ≤
      2 * tc.ctx.maxD / (tc.ctx.cfg.cap + 1) := Nat.div_le_div_right (by wr_omega)
  have hmy := Nat.mod_lt ey.2.1 (by wr_omega : 0 < tc.ctx.cfg.cap + 1)
  have hmz := Nat.mod_lt ez.2.1 (by wr_omega : 0 < tc.ctx.cfg.cap + 1)
  exact ⟨by wr_omega, by wr_omega, by wr_omega⟩

private lemma zetaTrace_par_helpers {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {ctx : ZetaTDCtx V} (hV : ctx.Valid ws) (v : V) :
    let u := ctx.nid v
    let B := ctx.ell + 1
    let bp : Finset ℕ := match ctx.AT.tree.parent v with | none => ∅ | some p => ctx.AT.bag p
    ctx.parList.getD u ctx.cfg.cap ≤ ctx.cfg.cap ∧
    (ctx.parList.getD u ctx.cfg.cap < ctx.cfg.cap →
      ctx.parList.getD u ctx.cfg.cap ≠ u ∧
      ctx.blList.getD (ctx.parList.getD u ctx.cfg.cap) 0 = bp.card ∧ bp.card ≤ B ∧
      flatRow ctx.bagFlat B (ctx.parList.getD u ctx.cfg.cap) = encodeBagRow B bp) ∧
    (if ctx.parList.getD u ctx.cfg.cap = ctx.cfg.cap then (∅ : Finset ℕ) else ctx.AT.bag v ∩ bp) =
      ctx.AT.adhesion v := by
  rcases hV with ⟨_, _, _, _, _, hnid_inj, hnid_lt, _, _, _, _, _, _, _, _, _, hpar_eq, _, hbag_eq, _⟩
  wr_set u := ctx.nid v
  wr_set B := ctx.ell + 1
  wr_set bp : Finset ℕ := match ctx.AT.tree.parent v with | none => ∅ | some p => ctx.AT.bag p
  refine ⟨?_, ?_, ?_⟩
  · rw [hpar_eq v]; cases ctx.AT.tree.parent v with
    | none => exact le_refl _
    | some p => exact le_of_lt (hnid_lt p)
  · intro hlt
    cases hp : ctx.AT.tree.parent v with
    | none =>
      have hpu : ctx.parList.getD u ctx.cfg.cap = ctx.cfg.cap := by simpa [hp, u] using hpar_eq v
      wr_omega
    | some p =>
      have hpu : ctx.parList.getD u ctx.cfg.cap = ctx.nid p := by simpa [hp, u] using hpar_eq v
      have hne_pv : p ≠ v := fun heq => by
        have hd := ctx.AT.tree.depth_eq_succ_of_parent hp; rw [heq] at hd; wr_omega
      have hbp_eq : bp = ctx.AT.bag p := by simp [bp, hp]
      rw [hpu, hbp_eq]
      exact ⟨fun h => hne_pv (hnid_inj h), (hbag_eq p).1, ctx.hW p, (hbag_eq p).2.1⟩
  · unfold RootedTD.adhesion
    cases hp : ctx.AT.tree.parent v with
    | none =>
      have hpu : ctx.parList.getD u ctx.cfg.cap = ctx.cfg.cap := by simpa [hp, u] using hpar_eq v
      exact ite_eq_left_iff.mpr fun h => absurd hpu h
    | some p =>
      have hpu : ctx.parList.getD u ctx.cfg.cap = ctx.nid p := by simpa [hp, u] using hpar_eq v
      have hlt := hnid_lt p
      have hne : ctx.parList.getD u ctx.cfg.cap ≠ ctx.cfg.cap := by wr_omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      simp [bp, hp]

private lemma zetaTrace_dOne_pre_build {ws tw W ell : ℕ} (cfg : ZetaCfg)
    (htw : cfg.tw = tw) (hW : cfg.W = W) (hell : cfg.ell = ell)
    (u y : ℕ) (parList blList bagFlat edgesFlat tabs lens selIdx : List ℕ)
    (HB : FinGraph) (bp by_ : Finset ℕ) (esU esY : List (ZetaEntry tw W))
    (hdims : cfg.DimsValid) (hu : u < cfg.cap) (hy : y < cfg.cap) (huy : u ≠ y)
    (hplen : parList.length = cfg.cap) (hbllen : blList.length = cfg.cap)
    (hbaglen : bagFlat.length = cfg.cap * (ell + 1))
    (hedgelen : edgesFlat.length = cfg.cap * ((ell + 1) * (ell + 1)))
    (htablen : tabs.length = cfg.cap * (cfg.tabCap * cfg.Z))
    (hlenslen : lens.length = cfg.cap) (hsellen : selIdx.length = cfg.cap)
    (hHBcan : HB.IsCanonical) (hHBcard : HB.verts.card ≤ ell + 1) (hBW : ell + 1 ≤ W + 1)
    (hblu : blList.getD u 0 = HB.verts.card)
    (hbagu : flatRow bagFlat (ell + 1) u = encodeBagRow (ell + 1) HB.verts)
    (hedgeu : flatRow edgesFlat ((ell + 1) * (ell + 1)) u = encodeClAdj (ell + 1) HB)
    (hpar_le : parList.getD u cfg.cap ≤ cfg.cap)
    (hpar_data : parList.getD u cfg.cap < cfg.cap →
      parList.getD u cfg.cap ≠ u ∧ blList.getD (parList.getD u cfg.cap) 0 = bp.card ∧
      bp.card ≤ ell + 1 ∧ flatRow bagFlat (ell + 1) (parList.getD u cfg.cap) = encodeBagRow (ell + 1) bp)
    (hpar_y : parList.getD y cfg.cap = u) (hbly : blList.getD y 0 = by_.card)
    (hby_B : by_.card ≤ ell + 1) (hbagy : flatRow bagFlat (ell + 1) y = encodeBagRow (ell + 1) by_)
    (hesU_cap : esU.length ≤ cfg.tabCap)
    (htabU : (flatRow tabs (cfg.tabCap * cfg.Z) u).take (esU.length * cfg.Z) =
      encodeZetaTable (cfg.cap + 1) tw W ell
          (if parList.getD u cfg.cap = cfg.cap then ∅ else HB.verts ∩ bp) esU)
    (hlenY : lens.getD y 0 = esY.length) (hesY_cap : esY.length ≤ cfg.tabCap)
    (hesY_W : ∀ ey ∈ esY, ey.2.2.1 ⊆ pairFinset (by_ ∩ HB.verts))
    (htabY : (flatRow tabs (cfg.tabCap * cfg.Z) y).take (esY.length * cfg.Z) =
      encodeZetaTable (cfg.cap + 1) tw W ell (by_ ∩ HB.verts) esY)
    (hsel : ∃ hlt : selIdx.getD u 0 < esU.length,
      (esU[selIdx.getD u 0]'hlt).2.2.1 ⊆ pairFinset (if parList.getD u cfg.cap = cfg.cap then ∅ else HB.verts ∩ bp) ∧
      ∃ ey ∈ esY, ZetaOneMatch tw W HB
        (if parList.getD u cfg.cap = cfg.cap then ∅ else HB.verts ∩ bp) (by_ ∩ HB.verts) ey (esU[selIdx.getD u 0]'hlt))
    (hws : cfg.cap * (cfg.tabCap * cfg.Z) + cfg.cap * ((ell + 1) * (ell + 1)) + zetaCfgScrWords cfg + 512 < 2 ^ ws) :
    (⟨cfg, u, y, parList, blList, bagFlat, edgesFlat, tabs, lens, selIdx,
      HB, bp, by_, htw.symm ▸ hW.symm ▸ esU, htw.symm ▸ hW.symm ▸ esY⟩ : ZetaTraceNodeOneIn).Pre ws := by
  cases cfg; dsimp only at *; subst htw; subst hW; subst hell
  exact ⟨hdims, hu, hy, huy, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen, hsellen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data, hpar_y, hbly, hby_B, hbagy,
    hesU_cap, htabU, hlenY, hesY_cap, hesY_W, htabY, hsel, hws⟩

private lemma zetaTrace_dTwo_pre_build {ws tw W ell : ℕ} (cfg : ZetaCfg)
    (htw : cfg.tw = tw) (hW : cfg.W = W) (hell : cfg.ell = ell)
    (u y z : ℕ) (parList blList bagFlat edgesFlat tabs lens selIdx : List ℕ)
    (HB : FinGraph) (bp by_ bz_ : Finset ℕ) (esU esY esZ : List (ZetaEntry tw W))
    (hdims : cfg.DimsValid) (hu : u < cfg.cap) (hy : y < cfg.cap) (hz : z < cfg.cap)
    (huy : u ≠ y) (huz : u ≠ z) (hyz : y ≠ z)
    (hplen : parList.length = cfg.cap) (hbllen : blList.length = cfg.cap)
    (hbaglen : bagFlat.length = cfg.cap * (ell + 1))
    (hedgelen : edgesFlat.length = cfg.cap * ((ell + 1) * (ell + 1)))
    (htablen : tabs.length = cfg.cap * (cfg.tabCap * cfg.Z))
    (hlenslen : lens.length = cfg.cap) (hsellen : selIdx.length = cfg.cap)
    (hHBcan : HB.IsCanonical) (hHBcard : HB.verts.card ≤ ell + 1) (hBW : ell + 1 ≤ W + 1)
    (hblu : blList.getD u 0 = HB.verts.card)
    (hbagu : flatRow bagFlat (ell + 1) u = encodeBagRow (ell + 1) HB.verts)
    (hedgeu : flatRow edgesFlat ((ell + 1) * (ell + 1)) u = encodeClAdj (ell + 1) HB)
    (hpar_le : parList.getD u cfg.cap ≤ cfg.cap)
    (hpar_data : parList.getD u cfg.cap < cfg.cap →
      parList.getD u cfg.cap ≠ u ∧ blList.getD (parList.getD u cfg.cap) 0 = bp.card ∧
      bp.card ≤ ell + 1 ∧ flatRow bagFlat (ell + 1) (parList.getD u cfg.cap) = encodeBagRow (ell + 1) bp)
    (hpar_y : parList.getD y cfg.cap = u) (hbly : blList.getD y 0 = by_.card)
    (hby_B : by_.card ≤ ell + 1) (hbagy : flatRow bagFlat (ell + 1) y = encodeBagRow (ell + 1) by_)
    (hpar_z : parList.getD z cfg.cap = u) (hblz : blList.getD z 0 = bz_.card)
    (hbz_B : bz_.card ≤ ell + 1) (hbagz : flatRow bagFlat (ell + 1) z = encodeBagRow (ell + 1) bz_)
    (hesU_cap : esU.length ≤ cfg.tabCap)
    (htabU : (flatRow tabs (cfg.tabCap * cfg.Z) u).take (esU.length * cfg.Z) =
      encodeZetaTable (cfg.cap + 1) tw W ell
          (if parList.getD u cfg.cap = cfg.cap then ∅ else HB.verts ∩ bp) esU)
    (hlenY : lens.getD y 0 = esY.length) (hesY_cap : esY.length ≤ cfg.tabCap)
    (hlenZ : lens.getD z 0 = esZ.length) (hesZ_cap : esZ.length ≤ cfg.tabCap)
    (hesY_W : ∀ ey ∈ esY, ey.2.2.1 ⊆ pairFinset (by_ ∩ HB.verts))
    (hesZ_W : ∀ ez ∈ esZ, ez.2.2.1 ⊆ pairFinset (bz_ ∩ HB.verts))
    (hsum : ∀ ey ∈ esY, ∀ ez ∈ esZ, ey.1 + ez.1 < 2 ^ ws ∧
      (ey.2.1 + ez.2.1) / (cfg.cap + 1) < 2 ^ ws ∧
      ey.2.1 % (cfg.cap + 1) + ez.2.1 % (cfg.cap + 1) < 2 ^ ws)
    (htabY : (flatRow tabs (cfg.tabCap * cfg.Z) y).take (esY.length * cfg.Z) =
      encodeZetaTable (cfg.cap + 1) tw W ell (by_ ∩ HB.verts) esY)
    (htabZ : (flatRow tabs (cfg.tabCap * cfg.Z) z).take (esZ.length * cfg.Z) =
      encodeZetaTable (cfg.cap + 1) tw W ell (bz_ ∩ HB.verts) esZ)
    (hsel : ∃ hlt : selIdx.getD u 0 < esU.length,
      (esU[selIdx.getD u 0]'hlt).2.2.1 ⊆ pairFinset (if parList.getD u cfg.cap = cfg.cap then ∅ else HB.verts ∩ bp) ∧
      ∃ ey ∈ esY, ∃ ez ∈ esZ, ZetaTwoMatch tw W HB
        (if parList.getD u cfg.cap = cfg.cap then ∅ else HB.verts ∩ bp) (by_ ∩ HB.verts) (bz_ ∩ HB.verts)
        ey ez (esU[selIdx.getD u 0]'hlt))
    (hws : cfg.cap * (cfg.tabCap * cfg.Z) + cfg.cap * ((ell + 1) * (ell + 1)) + zetaCfgScrWords cfg + 512 < 2 ^ ws) :
    (⟨cfg, u, y, z, parList, blList, bagFlat, edgesFlat, tabs, lens, selIdx,
      HB, bp, by_, bz_, htw.symm ▸ hW.symm ▸ esU, htw.symm ▸ hW.symm ▸ esY, htw.symm ▸ hW.symm ▸ esZ⟩ : ZetaTraceNodeTwoIn).Pre ws := by
  cases cfg; dsimp only at *; subst htw; subst hW; subst hell
  exact ⟨hdims, hu, hy, hz, huy, huz, hyz, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen, hsellen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, hpar_z, hblz, hbz_B, hbagz,
    hesU_cap, htabU, hlenY, hesY_cap, hlenZ, hesZ_cap, hesY_W, hesZ_W, hsum, htabY, htabZ, hsel, hws⟩

private lemma zetaTrace_dApp_pre_build {ws tw W c ell : ℕ} (cfg : ZetaCfg)
    (htw : cfg.tw = tw) (hW : cfg.W = W) (hc : cfg.c = c) (hell : cfg.ell = ell)
    (u n : ℕ) (parList blList bagFlat depList clStateFlat tabs selIdx lamIdx inX xToV vToX : List ℕ)
    (S bu bp : Finset ℕ) (R : ClosureState) (esU : List (ZetaEntry tw W))
    (hdims : cfg.DimsValid) (hu : u < cfg.cap)
    (hplen : parList.length = cfg.cap) (hbllen : blList.length = cfg.cap)
    (hbaglen : bagFlat.length = cfg.cap * (ell + 1))
    (hdeplen : depList.length = cfg.cap) (hcllen : clStateFlat.length = cfg.cap * cfg.clRowW)
    (htablen : tabs.length = cfg.cap * (cfg.tabCap * cfg.Z))
    (hsellen : selIdx.length = cfg.cap) (hlamlen : lamIdx.length = cfg.cap)
    (hpar_le : parList.getD u cfg.cap ≤ cfg.cap)
    (hpar_data : parList.getD u cfg.cap < cfg.cap →
      parList.getD u cfg.cap ≠ u ∧ blList.getD u 0 = bu.card ∧ bu.card ≤ ell + 1 ∧
      flatRow bagFlat (ell + 1) u = encodeBagRow (ell + 1) bu ∧
      blList.getD (parList.getD u cfg.cap) 0 = bp.card ∧ bp.card ≤ ell + 1 ∧
      flatRow bagFlat (ell + 1) (parList.getD u cfg.cap) = encodeBagRow (ell + 1) bp)
    (hMW : clMaxVerts c ell ≤ W + 1)
    (hcl_rep : clStateRowRep c ell (if parList.getD u cfg.cap = cfg.cap then ∅ else bu ∩ bp) R
      (flatRow clStateFlat cfg.clRowW u))
    (hdep_ws : ∀ p ∈ R, p.1 + depList.getD u 0 *
      (p.2.verts.card - (if parList.getD u cfg.cap = cfg.cap then (∅ : Finset ℕ) else bu ∩ bp).card) < 2 ^ ws)
    (hesU_cap : esU.length ≤ cfg.tabCap)
    (htabU : (flatRow tabs (cfg.tabCap * cfg.Z) u).take (esU.length * cfg.Z) =
      encodeZetaTable (cfg.cap + 1) tw W ell
          (if parList.getD u cfg.cap = cfg.cap then ∅ else bu ∩ bp) esU)
    (hsel : ∃ hlt : selIdx.getD u 0 < esU.length,
      (esU[selIdx.getD u 0]'hlt).2.2.1 ⊆ pairFinset (if parList.getD u cfg.cap = cfg.cap then ∅ else bu ∩ bp) ∧
      ∃ q ∈ R, ZetaAppMatch tw W (depList.getD u 0)
        (if parList.getD u cfg.cap = cfg.cap then ∅ else bu ∩ bp) q (esU[selIdx.getD u 0]'hlt))
    (hmark : MarkSetRep n inX xToV vToX S)
    (hvn_R : ∀ q ∈ R, ∀ v ∈ q.2.verts, v < n)
    (hws : cfg.cap * (cfg.tabCap * cfg.Z) + cfg.cap * cfg.clRowW +
      cfg.cap * ((ell + 1) * (ell + 1)) + zetaCfgScrWords cfg +
      (c + ell + 1) * (c + ell + 1) + n + 512 < 2 ^ ws) :
    (⟨cfg, u, n, parList, blList, bagFlat, depList, clStateFlat, tabs, selIdx, lamIdx,
      inX, xToV, vToX, S, bu, bp, R, htw.symm ▸ hW.symm ▸ esU⟩ : ZetaTraceNodeAppIn).Pre ws := by
  cases cfg; dsimp only at *; subst htw; subst hW; subst hc; subst hell
  exact ⟨hdims, hu, hplen, hbllen, hbaglen, hdeplen, hcllen, htablen, hsellen, hlamlen,
    hpar_le, hpar_data, hMW, hcl_rep, hdep_ws, hesU_cap, htabU, hsel, hmark, hvn_R, hws⟩

theorem zetaTraceStepL_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f oneP twoP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceStepL oneP twoP))
    (hone : Meets ws prog oneP ((zetaTraceNodeOneSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap))
    (htwo : Meets ws prog twoP ((zetaTraceNodeTwoSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap)) :
    Meets ws prog f ((zetaTraceStepLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 40) := by
  sep_enter d with hpScr_ws hV_tc hv_dp hv_napp hl_lt hsellen hsel_v
  unfold ZetaTDCtx.heap
  have hV := hV_tc.1
  obtain ⟨hpar_le_u, hpar_data_u, hX_eq⟩ := zetaTrace_par_helpers hV d.v
  rcases hV with ⟨hdims, htw, hW, hc, hell, hnid_inj, hnid_lt, hplen, hllen, hrlen, hbllen,
    hbaglen, hedgelen, hdeplen, hcllen, hisapplen, hpar_eq, hch_eq, hbag_eq, hdep_eq,
    hcl_app, hisapp_eq, hval_bd, hmaxS_ws, hmaxD_ws, hws⟩
  wr_set u := d.tc.ctx.nid d.v
  wr_set B := d.tc.ctx.ell + 1
  wr_set bp : Finset ℕ := match d.tc.ctx.AT.tree.parent d.v with | none => ∅ | some p => d.tc.ctx.AT.bag p
  have hu : u < d.tc.ctx.cfg.cap := hnid_lt d.v
  have hbu_card : (d.tc.ctx.AT.bag d.v).card ≤ B := d.tc.ctx.hW d.v
  have hBW : d.tc.ctx.cfg.ell + 1 ≤ d.tc.ctx.cfg.W + 1 := by rw [hell, hW]; wr_omega
  have hws_nonapp : d.tc.ctx.cfg.cap * (d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z) +
      d.tc.ctx.cfg.cap * ((d.tc.ctx.cfg.ell + 1) * (d.tc.ctx.cfg.ell + 1)) +
      zetaCfgScrWords d.tc.ctx.cfg + 512 < 2 ^ ws := by
    rw [hell]; dsimp only [B] at hws; wr_omega
  have hheap_pack : Assn.list pCfg (encodeZetaCfg d.tc.ctx.cfg) *
      Assn.list d.tc.ctx.cfg.pPar d.tc.ctx.parList *
      Assn.list d.tc.ctx.cfg.pLeft d.tc.ctx.leftList *
      Assn.list d.tc.ctx.cfg.pRight d.tc.ctx.rightList *
      Assn.list d.tc.ctx.cfg.pBagLen d.tc.ctx.blList *
      Assn.list d.tc.ctx.cfg.pBag d.tc.ctx.bagFlat *
      Assn.list d.tc.ctx.cfg.pEdges d.tc.ctx.edgesFlat *
      Assn.list d.tc.ctx.cfg.pDep d.tc.ctx.depList *
      Assn.list d.tc.ctx.cfg.pClState d.tc.ctx.clStateFlat *
      Assn.list d.tc.ctx.cfg.pIsApp d.tc.ctx.isAppList = d.tc.ctx.heap pCfg := rfl
  have htabs_len : d.tc.tabs.length = d.tc.ctx.cfg.cap * (d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z) := hV_tc.2.1
  have hlens_len : d.tc.lens.length = d.tc.ctx.cfg.cap := hV_tc.2.2.1
  obtain ⟨_, _, _, hch0, hch1, hch2⟩ := hch_eq d.v
  have hch_cases : d.tc.ctx.AT.tree.children d.v = ∅ ∨
      (∃ y, d.tc.ctx.AT.tree.children d.v = {y}) ∨
      (∃ y z, y ≠ z ∧ d.tc.ctx.AT.tree.children d.v = {y, z}) := by
    have hle : (d.tc.ctx.AT.tree.children d.v).card ≤ 2 := d.tc.ctx.hbin d.v
    rcases Nat.lt_or_eq_of_le hle with hlt | h2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      · right; left; exact Finset.card_eq_one.mp h1
    · right; right; exact Finset.card_eq_two.mp h2
  rcases hch_cases with hc0 | ⟨y, hc1⟩ | ⟨y, z, hyz_ne, hc2⟩
  · obtain ⟨hl_cap, _⟩ := hch0 hc0; dsimp only [u] at *; wr_omega
  · rcases hch1 y hc1 with ⟨hl_y, hr_cap⟩ | ⟨hl_cap, _⟩
    · have hr_nc : ¬ d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap < d.tc.ctx.cfg.cap := by rw [hr_cap]; wr_omega
      have hy_ch : y ∈ d.tc.ctx.AT.tree.children d.v := by rw [hc1]; exact Finset.mem_singleton_self y
      have hy_dp := zetaTrace_node_children_dp d.tc.ctx.hpref hv_dp hv_napp hy_ch
      have hpar_y_tree : d.tc.ctx.AT.tree.parent y = some d.v := (d.tc.ctx.AT.tree.mem_children_iff).mp hy_ch
      have hne_vy : d.v ≠ y := fun heq => by
        have hd := d.tc.ctx.AT.tree.depth_eq_succ_of_parent hpar_y_tree; rw [heq] at hd; wr_omega
      have huy : u ≠ d.tc.ctx.nid y := fun h => hne_vy (hnid_inj h)
      have hpar_y_flat : d.tc.ctx.parList.getD (d.tc.ctx.nid y) d.tc.ctx.cfg.cap = u := by
        simpa [hpar_y_tree] using hpar_eq y
      have hY_eq : d.tc.ctx.AT.bag y ∩ d.tc.ctx.AT.bag d.v = d.tc.ctx.AT.adhesion y := by
        unfold RootedTD.adhesion; rw [hpar_y_tree]
      obtain ⟨_, hesU_cap, htabU, _⟩ := hV_tc.2.2.2.1 d.v hv_dp
      obtain ⟨hlenY, hesY_cap, htabY, hrepY⟩ := hV_tc.2.2.2.1 y hy_dp
      obtain ⟨heU_W, hey_ex⟩ := zetaTrace_one_cast_entries hV_tc hv_dp hv_napp hc1 hsel_v
      sep_step -- if r < cap (false)
      let esU' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf d.v
      let esY' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf y
      let dOne : ZetaTraceNodeOneIn :=
        ⟨d.tc.ctx.cfg, u, d.tc.ctx.nid y, d.tc.ctx.parList, d.tc.ctx.blList, d.tc.ctx.bagFlat,
         d.tc.ctx.edgesFlat, d.tc.tabs, d.tc.lens, d.selIdx,
         ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩, bp, d.tc.ctx.AT.bag y, esU', esY'⟩
      have hpre_one : dOne.Pre ws :=
        zetaTrace_dOne_pre_build d.tc.ctx.cfg htw hW hell u (d.tc.ctx.nid y)
          d.tc.ctx.parList d.tc.ctx.blList d.tc.ctx.bagFlat d.tc.ctx.edgesFlat d.tc.tabs d.tc.lens d.selIdx
          ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩ bp (d.tc.ctx.AT.bag y) (d.tc.esOf d.v) (d.tc.esOf y)
          hdims hu (hnid_lt y) huy hplen hbllen hbaglen hedgelen htabs_len hlens_len
          hsellen (hbag_eq d.v).2.2.2 hbu_card (by wr_omega) (hbag_eq d.v).1 (hbag_eq d.v).2.1
          (hbag_eq d.v).2.2.1 hpar_le_u hpar_data_u hpar_y_flat (hbag_eq y).1
          (d.tc.ctx.hW y) (hbag_eq y).2.1 hesU_cap (by rw [hX_eq]; exact htabU) hlenY hesY_cap
          (fun ey hey => by rw [hY_eq]; exact (hrepY.2.1 ey hey).1) (by rw [hY_eq]; exact htabY)
          ⟨hsel_v, by rw [hX_eq]; exact heU_W, by rw [hX_eq, hY_eq]; exact hey_ex⟩
          (by rw [← hell]; exact hws_nonapp)
      sep_step from dOne
      dsimp only [dOne]
      obtain ⟨hp1, hp2, hp3, hp4⟩ := zetaTrace_one_choice_of_post htw hW hv_napp hc1 hnid_inj (hnid_lt y)
        hsellen hsel_v hne_vy hX_eq hY_eq rfl rfl ‹dOne.Post iy›
      clear * - hheap_pack hp1 hp2 hp3 hp4
      sep_apply hheap_pack
      sep_step -- return 0
    · dsimp only [u] at *; wr_omega
  · have hy_ch : y ∈ d.tc.ctx.AT.tree.children d.v := by rw [hc2]; simp
    have hz_ch : z ∈ d.tc.ctx.AT.tree.children d.v := by rw [hc2]; simp
    have hy_dp := zetaTrace_node_children_dp d.tc.ctx.hpref hv_dp hv_napp hy_ch
    have hz_dp := zetaTrace_node_children_dp d.tc.ctx.hpref hv_dp hv_napp hz_ch
    have hpar_y_tree : d.tc.ctx.AT.tree.parent y = some d.v := (d.tc.ctx.AT.tree.mem_children_iff).mp hy_ch
    have hpar_z_tree : d.tc.ctx.AT.tree.parent z = some d.v := (d.tc.ctx.AT.tree.mem_children_iff).mp hz_ch
    have hne_vy : d.v ≠ y := fun heq => by
      have hd := d.tc.ctx.AT.tree.depth_eq_succ_of_parent hpar_y_tree; rw [heq] at hd; wr_omega
    have hne_vz : d.v ≠ z := fun heq => by
      have hd := d.tc.ctx.AT.tree.depth_eq_succ_of_parent hpar_z_tree; rw [heq] at hd; wr_omega
    have huy : u ≠ d.tc.ctx.nid y := fun h => hne_vy (hnid_inj h)
    have huz : u ≠ d.tc.ctx.nid z := fun h => hne_vz (hnid_inj h)
    have hyz_id : d.tc.ctx.nid y ≠ d.tc.ctx.nid z := fun h => hyz_ne (hnid_inj h)
    have hpar_y_flat : d.tc.ctx.parList.getD (d.tc.ctx.nid y) d.tc.ctx.cfg.cap = u := by
      simpa [hpar_y_tree] using hpar_eq y
    have hpar_z_flat : d.tc.ctx.parList.getD (d.tc.ctx.nid z) d.tc.ctx.cfg.cap = u := by
      simpa [hpar_z_tree] using hpar_eq z
    have hY_eq : d.tc.ctx.AT.bag y ∩ d.tc.ctx.AT.bag d.v = d.tc.ctx.AT.adhesion y := by
      unfold RootedTD.adhesion; rw [hpar_y_tree]
    have hZ_eq : d.tc.ctx.AT.bag z ∩ d.tc.ctx.AT.bag d.v = d.tc.ctx.AT.adhesion z := by
      unfold RootedTD.adhesion; rw [hpar_z_tree]
    obtain ⟨_, hesU_cap, htabU, _⟩ := hV_tc.2.2.2.1 d.v hv_dp
    obtain ⟨hlenY, hesY_cap, htabY, hrepY⟩ := hV_tc.2.2.2.1 y hy_dp
    obtain ⟨hlenZ, hesZ_cap, htabZ, hrepZ⟩ := hV_tc.2.2.2.1 z hz_dp
    have hsum_yz := zetaTrace_two_sum_ws hV_tc hy_dp hz_dp
    rcases hch2 y z hyz_ne hc2 with ⟨hl_y, hr_z⟩ | ⟨hl_z, hr_y⟩
    · have hr_lt : d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap < d.tc.ctx.cfg.cap := by rw [hr_z]; exact hnid_lt z
      obtain ⟨heU_W, hey_ex⟩ := zetaTrace_two_cast_entries hV_tc hv_dp hv_napp hyz_ne hc2 hsel_v
      sep_step -- if r < cap (true)
      let esU' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf d.v
      let esY' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf y
      let esZ' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf z
      let dTwo : ZetaTraceNodeTwoIn :=
        ⟨d.tc.ctx.cfg, u, d.tc.ctx.nid y, d.tc.ctx.nid z, d.tc.ctx.parList, d.tc.ctx.blList,
         d.tc.ctx.bagFlat, d.tc.ctx.edgesFlat, d.tc.tabs, d.tc.lens, d.selIdx,
         ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩, bp, d.tc.ctx.AT.bag y, d.tc.ctx.AT.bag z,
         esU', esY', esZ'⟩
      have hpre_two : dTwo.Pre ws :=
        zetaTrace_dTwo_pre_build d.tc.ctx.cfg htw hW hell u (d.tc.ctx.nid y) (d.tc.ctx.nid z)
          d.tc.ctx.parList d.tc.ctx.blList d.tc.ctx.bagFlat d.tc.ctx.edgesFlat d.tc.tabs d.tc.lens d.selIdx
          ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩ bp (d.tc.ctx.AT.bag y) (d.tc.ctx.AT.bag z)
          (d.tc.esOf d.v) (d.tc.esOf y) (d.tc.esOf z)
          hdims hu (hnid_lt y) (hnid_lt z) huy huz hyz_id hplen hbllen hbaglen hedgelen
          htabs_len hlens_len hsellen (hbag_eq d.v).2.2.2 hbu_card (by wr_omega) (hbag_eq d.v).1
          (hbag_eq d.v).2.1 (hbag_eq d.v).2.2.1 hpar_le_u hpar_data_u
          hpar_y_flat (hbag_eq y).1 (d.tc.ctx.hW y) (hbag_eq y).2.1
          hpar_z_flat (hbag_eq z).1 (d.tc.ctx.hW z) (hbag_eq z).2.1
          hesU_cap (by rw [hX_eq]; exact htabU) hlenY hesY_cap hlenZ hesZ_cap
          (fun ey hey => by rw [hY_eq]; exact (hrepY.2.1 ey hey).1)
          (fun ez hez => by rw [hZ_eq]; exact (hrepZ.2.1 ez hez).1)
          hsum_yz (by rw [hY_eq]; exact htabY) (by rw [hZ_eq]; exact htabZ)
          ⟨hsel_v, by rw [hX_eq]; exact heU_W, by rw [hX_eq, hY_eq, hZ_eq]; exact hey_ex⟩
          (by rw [← hell]; exact hws_nonapp)
      sep_step from dTwo
      dsimp only [dTwo]
      obtain ⟨hp1, hp2, hp3, hp4⟩ := zetaTrace_two_choice_of_post htw hW hv_napp hyz_ne hc2 hnid_inj
        (hnid_lt y) (hnid_lt z) hsellen hsel_v hne_vy hne_vz hX_eq hY_eq hZ_eq rfl rfl rfl ‹dTwo.Post iy iz›
      clear * - hheap_pack hp1 hp2 hp3 hp4
      sep_apply hheap_pack
      sep_step -- return 0
    · have hr_lt : d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap < d.tc.ctx.cfg.cap := by rw [hr_y]; exact hnid_lt y
      have hc2_swap : d.tc.ctx.AT.tree.children d.v = {z, y} := by rw [hc2, Finset.pair_comm]
      have hsum_zy : ∀ ez ∈ d.tc.esOf z, ∀ ey ∈ d.tc.esOf y, ez.1 + ey.1 < 2 ^ ws ∧
          (ez.2.1 + ey.2.1) / (d.tc.ctx.cfg.cap + 1) < 2 ^ ws ∧
          ez.2.1 % (d.tc.ctx.cfg.cap + 1) + ey.2.1 % (d.tc.ctx.cfg.cap + 1) < 2 ^ ws :=
        fun ez hez ey hey => by
          obtain ⟨h1, h2, h3⟩ := hsum_yz ey hey ez hez
          exact ⟨by wr_omega, by rwa [Nat.add_comm ez.2.1], by wr_omega⟩
      obtain ⟨heU_W, hey_ex⟩ := zetaTrace_two_cast_entries hV_tc hv_dp hv_napp (Ne.symm hyz_ne) hc2_swap hsel_v
      sep_step -- if r < cap (true)
      let esU' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf d.v
      let esZ' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf z
      let esY' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf y
      let dTwo : ZetaTraceNodeTwoIn :=
        ⟨d.tc.ctx.cfg, u, d.tc.ctx.nid z, d.tc.ctx.nid y, d.tc.ctx.parList, d.tc.ctx.blList,
         d.tc.ctx.bagFlat, d.tc.ctx.edgesFlat, d.tc.tabs, d.tc.lens, d.selIdx,
         ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩, bp, d.tc.ctx.AT.bag z, d.tc.ctx.AT.bag y,
         esU', esZ', esY'⟩
      have hpre_two : dTwo.Pre ws :=
        zetaTrace_dTwo_pre_build d.tc.ctx.cfg htw hW hell u (d.tc.ctx.nid z) (d.tc.ctx.nid y)
          d.tc.ctx.parList d.tc.ctx.blList d.tc.ctx.bagFlat d.tc.ctx.edgesFlat d.tc.tabs d.tc.lens d.selIdx
          ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩ bp (d.tc.ctx.AT.bag z) (d.tc.ctx.AT.bag y)
          (d.tc.esOf d.v) (d.tc.esOf z) (d.tc.esOf y)
          hdims hu (hnid_lt z) (hnid_lt y) huz huy (Ne.symm hyz_id) hplen hbllen hbaglen hedgelen
          htabs_len hlens_len hsellen (hbag_eq d.v).2.2.2 hbu_card (by wr_omega) (hbag_eq d.v).1
          (hbag_eq d.v).2.1 (hbag_eq d.v).2.2.1 hpar_le_u hpar_data_u
          hpar_z_flat (hbag_eq z).1 (d.tc.ctx.hW z) (hbag_eq z).2.1
          hpar_y_flat (hbag_eq y).1 (d.tc.ctx.hW y) (hbag_eq y).2.1
          hesU_cap (by rw [hX_eq]; exact htabU) hlenZ hesZ_cap hlenY hesY_cap
          (fun ez hez => by rw [hZ_eq]; exact (hrepZ.2.1 ez hez).1)
          (fun ey hey => by rw [hY_eq]; exact (hrepY.2.1 ey hey).1)
          hsum_zy (by rw [hZ_eq]; exact htabZ) (by rw [hY_eq]; exact htabY)
          ⟨hsel_v, by rw [hX_eq]; exact heU_W, by rw [hX_eq, hZ_eq, hY_eq]; exact hey_ex⟩
          (by rw [← hell]; exact hws_nonapp)
      sep_step from dTwo
      dsimp only [dTwo]
      obtain ⟨hp1, hp2, hp3, hp4⟩ := zetaTrace_two_choice_of_post htw hW hv_napp (Ne.symm hyz_ne) hc2_swap hnid_inj
        (hnid_lt z) (hnid_lt y) hsellen hsel_v hne_vz hne_vy hX_eq hZ_eq hY_eq rfl rfl rfl ‹dTwo.Post iy iz›
      clear * - hheap_pack hp1 hp2 hp3 hp4
      sep_apply hheap_pack
      sep_step -- return 0

theorem zetaTraceStepNoL_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f oneP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceStepNoL oneP))
    (hone : Meets ws prog oneP ((zetaTraceNodeOneSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap)) :
    Meets ws prog f ((zetaTraceStepNoLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 40) := by
  sep_enter d with hpScr_ws hV_tc hv_dp hv_napp hl_nc hsellen hsel_v
  unfold ZetaTDCtx.heap
  have hV := hV_tc.1
  obtain ⟨hpar_le_u, hpar_data_u, hX_eq⟩ := zetaTrace_par_helpers hV d.v
  rcases hV with ⟨hdims, htw, hW, hc, hell, hnid_inj, hnid_lt, hplen, hllen, hrlen, hbllen,
    hbaglen, hedgelen, hdeplen, hcllen, hisapplen, hpar_eq, hch_eq, hbag_eq, hdep_eq,
    hcl_app, hisapp_eq, hval_bd, hmaxS_ws, hmaxD_ws, hws⟩
  wr_set u := d.tc.ctx.nid d.v
  wr_set B := d.tc.ctx.ell + 1
  wr_set bp : Finset ℕ := match d.tc.ctx.AT.tree.parent d.v with | none => ∅ | some p => d.tc.ctx.AT.bag p
  have hu : u < d.tc.ctx.cfg.cap := hnid_lt d.v
  have hbu_card : (d.tc.ctx.AT.bag d.v).card ≤ B := d.tc.ctx.hW d.v
  have hBW : d.tc.ctx.cfg.ell + 1 ≤ d.tc.ctx.cfg.W + 1 := by rw [hell, hW]; wr_omega
  have hws_nonapp : d.tc.ctx.cfg.cap * (d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z) +
      d.tc.ctx.cfg.cap * ((d.tc.ctx.cfg.ell + 1) * (d.tc.ctx.cfg.ell + 1)) +
      zetaCfgScrWords d.tc.ctx.cfg + 512 < 2 ^ ws := by
    rw [hell]; dsimp only [B] at hws; wr_omega
  have hheap_pack : Assn.list pCfg (encodeZetaCfg d.tc.ctx.cfg) *
      Assn.list d.tc.ctx.cfg.pPar d.tc.ctx.parList *
      Assn.list d.tc.ctx.cfg.pLeft d.tc.ctx.leftList *
      Assn.list d.tc.ctx.cfg.pRight d.tc.ctx.rightList *
      Assn.list d.tc.ctx.cfg.pBagLen d.tc.ctx.blList *
      Assn.list d.tc.ctx.cfg.pBag d.tc.ctx.bagFlat *
      Assn.list d.tc.ctx.cfg.pEdges d.tc.ctx.edgesFlat *
      Assn.list d.tc.ctx.cfg.pDep d.tc.ctx.depList *
      Assn.list d.tc.ctx.cfg.pClState d.tc.ctx.clStateFlat *
      Assn.list d.tc.ctx.cfg.pIsApp d.tc.ctx.isAppList = d.tc.ctx.heap pCfg := rfl
  have htabs_len : d.tc.tabs.length = d.tc.ctx.cfg.cap * (d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z) := hV_tc.2.1
  have hlens_len : d.tc.lens.length = d.tc.ctx.cfg.cap := hV_tc.2.2.1
  obtain ⟨_, _, _, hch0, hch1, hch2⟩ := hch_eq d.v
  have hch_cases : d.tc.ctx.AT.tree.children d.v = ∅ ∨
      (∃ y, d.tc.ctx.AT.tree.children d.v = {y}) ∨
      (∃ y z, y ≠ z ∧ d.tc.ctx.AT.tree.children d.v = {y, z}) := by
    have hle : (d.tc.ctx.AT.tree.children d.v).card ≤ 2 := d.tc.ctx.hbin d.v
    rcases Nat.lt_or_eq_of_le hle with hlt | h2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
      · right; left; exact Finset.card_eq_one.mp h1
    · right; right; exact Finset.card_eq_two.mp h2
  rcases hch_cases with hc0 | ⟨y, hc1⟩ | ⟨y, z, hyz_ne, hc2⟩
  · obtain ⟨_, hr_cap⟩ := hch0 hc0
    have hr_nc : ¬ d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap < d.tc.ctx.cfg.cap := by rw [hr_cap]; wr_omega
    sep_step -- if r < cap (false)
    have hleaf_tr : ∀ lamIdx, TraceChoiceAt d.tc.ctx.AT d.tc.ctx.Tpref d.tc.ctx.repMap
        (decodeSelEntry d.tc d.selIdx) (decodeLamEntry d.tc lamIdx) d.v := fun lamIdx =>
      zetaTrace_leaf_choice hV_tc hv_dp hv_napp hc0 hsel_v
    have hch_vac : ∀ ch ∈ d.tc.ctx.AT.tree.children d.v, SelValidAt d.tc d.selIdx ch := by
      rw [hc0]; intro ch hch; exact absurd hch (Finset.notMem_empty _)
    sep_apply hheap_pack
    sep_step -- return 0
  · rcases hch1 y hc1 with ⟨hl_y, _⟩ | ⟨_, hr_y⟩
    · exact absurd (hl_y ▸ hnid_lt y) hl_nc
    · have hr_lt : d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap < d.tc.ctx.cfg.cap := by rw [hr_y]; exact hnid_lt y
      have hy_ch : y ∈ d.tc.ctx.AT.tree.children d.v := by rw [hc1]; exact Finset.mem_singleton_self y
      have hy_dp := zetaTrace_node_children_dp d.tc.ctx.hpref hv_dp hv_napp hy_ch
      have hpar_y_tree : d.tc.ctx.AT.tree.parent y = some d.v := (d.tc.ctx.AT.tree.mem_children_iff).mp hy_ch
      have hne_vy : d.v ≠ y := fun heq => by
        have hd := d.tc.ctx.AT.tree.depth_eq_succ_of_parent hpar_y_tree; rw [heq] at hd; wr_omega
      have huy : u ≠ d.tc.ctx.nid y := fun h => hne_vy (hnid_inj h)
      have hpar_y_flat : d.tc.ctx.parList.getD (d.tc.ctx.nid y) d.tc.ctx.cfg.cap = u := by
        simpa [hpar_y_tree] using hpar_eq y
      have hY_eq : d.tc.ctx.AT.bag y ∩ d.tc.ctx.AT.bag d.v = d.tc.ctx.AT.adhesion y := by
        unfold RootedTD.adhesion; rw [hpar_y_tree]
      obtain ⟨_, hesU_cap, htabU, _⟩ := hV_tc.2.2.2.1 d.v hv_dp
      obtain ⟨hlenY, hesY_cap, htabY, hrepY⟩ := hV_tc.2.2.2.1 y hy_dp
      obtain ⟨heU_W, hey_ex⟩ := zetaTrace_one_cast_entries hV_tc hv_dp hv_napp hc1 hsel_v
      sep_step -- if r < cap (true)
      let esU' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf d.v
      let esY' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf y
      let dOne : ZetaTraceNodeOneIn :=
        ⟨d.tc.ctx.cfg, u, d.tc.ctx.nid y, d.tc.ctx.parList, d.tc.ctx.blList, d.tc.ctx.bagFlat,
         d.tc.ctx.edgesFlat, d.tc.tabs, d.tc.lens, d.selIdx,
         ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩, bp, d.tc.ctx.AT.bag y, esU', esY'⟩
      have hpre_one : dOne.Pre ws :=
        zetaTrace_dOne_pre_build d.tc.ctx.cfg htw hW hell u (d.tc.ctx.nid y)
          d.tc.ctx.parList d.tc.ctx.blList d.tc.ctx.bagFlat d.tc.ctx.edgesFlat d.tc.tabs d.tc.lens d.selIdx
          ⟨d.tc.ctx.AT.bag d.v, d.tc.ctx.AT.edges d.v⟩ bp (d.tc.ctx.AT.bag y) (d.tc.esOf d.v) (d.tc.esOf y)
          hdims hu (hnid_lt y) huy hplen hbllen hbaglen hedgelen htabs_len hlens_len
          hsellen (hbag_eq d.v).2.2.2 hbu_card (by wr_omega) (hbag_eq d.v).1 (hbag_eq d.v).2.1
          (hbag_eq d.v).2.2.1 hpar_le_u hpar_data_u hpar_y_flat (hbag_eq y).1
          (d.tc.ctx.hW y) (hbag_eq y).2.1 hesU_cap (by rw [hX_eq]; exact htabU) hlenY hesY_cap
          (fun ey hey => by rw [hY_eq]; exact (hrepY.2.1 ey hey).1) (by rw [hY_eq]; exact htabY)
          ⟨hsel_v, by rw [hX_eq]; exact heU_W, by rw [hX_eq, hY_eq]; exact hey_ex⟩
          (by rw [← hell]; exact hws_nonapp)
      sep_step from dOne
      dsimp only [dOne]
      obtain ⟨hp1, hp2, hp3, hp4⟩ := zetaTrace_one_choice_of_post htw hW hv_napp hc1 hnid_inj (hnid_lt y)
        hsellen hsel_v hne_vy hX_eq hY_eq rfl rfl ‹dOne.Post iy›
      clear * - hheap_pack hp1 hp2 hp3 hp4
      sep_apply hheap_pack
      sep_step -- return 0
  · rcases hch2 y z hyz_ne hc2 with ⟨hl_y, _⟩ | ⟨hl_z, _⟩
    · exact absurd (hl_y ▸ hnid_lt y) hl_nc
    · exact absurd (hl_z ▸ hnid_lt z) hl_nc

/-- Input bundle for `zetaTraceStepSpec`. -/
structure ZetaTraceStepIn (V : Type*) [Fintype V] [DecidableEq V] where
  tc : ZetaTraceCtx V
  v : V
  selIdx : List ℕ
  lamIdx : List ℕ
  inX : List ℕ
  xToV : List ℕ
  vToX : List ℕ
  S : Finset ℕ

noncomputable def zetaTraceStepSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaTraceStepIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ)
      (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr,
          d.tc.ctx.nid d.v, d.xToV.length] ∧
        pScr + zetaCfgScrWords d.tc.ctx.cfg < 2 ^ ws ∧
        d.tc.Valid ws ∧
        d.v ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref ∧
        d.selIdx.length = d.tc.ctx.cfg.cap ∧
        d.lamIdx.length = d.tc.ctx.cfg.cap ∧
        SelValidAt d.tc d.selIdx d.v ∧
        MarkSetRep d.tc.n d.inX d.xToV d.vToX d.S⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.list pLamIdx d.lamIdx *
      Assn.list pInX d.inX *
      Assn.list pXToV d.xToV *
      Assn.block (pXToV + d.xToV.length) (d.tc.n - d.xToV.length) *
      Assn.list pVToX d.vToX *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)
  post := fun d args nXOut =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ)
      (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ)
      (selIdx' : List ℕ) (lamIdx' : List ℕ) (inX' : List ℕ) (xToV' : List ℕ) (vToX' : List ℕ),
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr,
          d.tc.ctx.nid d.v, d.xToV.length] ∧
        nXOut = xToV'.length ∧
        selIdx'.length = d.tc.ctx.cfg.cap ∧
        lamIdx'.length = d.tc.ctx.cfg.cap ∧
        (∀ w : V, w ∉ d.tc.ctx.AT.tree.children d.v ∨ d.v ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref →
          selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0) ∧
        (∀ w : V, w ≠ d.v →
          lamIdx'.getD (d.tc.ctx.nid w) 0 = d.lamIdx.getD (d.tc.ctx.nid w) 0) ∧
        TraceStepDoneAt d.tc selIdx' lamIdx' d.v ∧
        MarkSetRep d.tc.n inX' xToV' vToX' (d.S ∪ traceNodeVerts d.tc lamIdx' d.v)⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx selIdx' *
      Assn.list pLamIdx lamIdx' *
      Assn.list pInX inX' *
      Assn.list pXToV xToV' *
      Assn.block (pXToV + xToV'.length) (d.tc.n - xToV'.length) *
      Assn.list pVToX vToX' *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)

private lemma encodeClEntry_inj_tr {c ell : ℕ} {q₁ q₂ : ℕ × FinGraph}
    (hcan₁ : q₁.2.IsCanonical) (hc₁ : q₁.2.verts.card ≤ clMaxVerts c ell)
    (hcan₂ : q₂.2.IsCanonical) (hc₂ : q₂.2.verts.card ≤ clMaxVerts c ell)
    (heq : encodeClEntry c ell q₁ = encodeClEntry c ell q₂) : q₁ = q₂ := by
  wr_set M := clMaxVerts c ell
  unfold encodeClEntry encodeClVerts at heq
  have hs : q₁.1 = q₂.1 := by
    have := congrArg (fun l => l.getD 0 0) heq; simpa using this
  have hcard : q₁.2.verts.card = q₂.2.verts.card := by
    have := congrArg (fun l => l.getD 1 0) heq; simpa using this
  have htail : (q₁.2.verts.sort (· ≤ ·) ++ List.replicate (M - q₁.2.verts.card) 0) ++ encodeClAdj M q₁.2 =
      (q₂.2.verts.sort (· ≤ ·) ++ List.replicate (M - q₂.2.verts.card) 0) ++ encodeClAdj M q₂.2 := by
    have := congrArg (List.drop 2) heq; simpa [M, List.append_assoc] using this
  have hlen1 : (q₁.2.verts.sort (· ≤ ·) ++ List.replicate (M - q₁.2.verts.card) 0).length = M := by
    simp [Finset.length_sort]; wr_omega
  have hlen2 : (q₂.2.verts.sort (· ≤ ·) ++ List.replicate (M - q₂.2.verts.card) 0).length = M := by
    simp [Finset.length_sort]; wr_omega
  have hv_pad : q₁.2.verts.sort (· ≤ ·) ++ List.replicate (M - q₁.2.verts.card) 0 =
      q₂.2.verts.sort (· ≤ ·) ++ List.replicate (M - q₂.2.verts.card) 0 := by
    have := congrArg (List.take M) htail
    rwa [List.take_append_of_le_length (le_of_eq hlen1.symm), List.take_of_length_le (le_of_eq hlen1),
         List.take_append_of_le_length (le_of_eq hlen2.symm), List.take_of_length_le (le_of_eq hlen2)] at this
  have hv_sort : q₁.2.verts.sort (· ≤ ·) = q₂.2.verts.sort (· ≤ ·) := by
    have := congrArg (List.take q₁.2.verts.card) hv_pad
    have hl1 : (q₁.2.verts.sort (· ≤ ·)).length = q₁.2.verts.card := Finset.length_sort _
    have hl2 : (q₂.2.verts.sort (· ≤ ·)).length = q₁.2.verts.card := by rw [Finset.length_sort, hcard]
    rwa [List.take_append_of_le_length (le_of_eq hl1.symm), List.take_of_length_le (le_of_eq hl1),
         List.take_append_of_le_length (le_of_eq hl2.symm), List.take_of_length_le (le_of_eq hl2)] at this
  have hv_eq : q₁.2.verts = q₂.2.verts := by
    ext v; rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), hv_sort]
  have hadj_eq : encodeClAdj M q₁.2 = encodeClAdj M q₂.2 := by
    have := congrArg (List.drop M) htail
    rwa [List.drop_left' hlen1, List.drop_left' hlen2] at this
  have hedge_eq : q₁.2.edges = q₂.2.edges := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      constructor <;> intro he
      · have hne : u ≠ v := fun h => by subst h; exact (hcan₁ s(u, u) he).1 rfl
        have hu1 : u ∈ q₁.2.verts := (hcan₁ s(u, v) he).2 u (Sym2.mem_mk_left u v)
        have hv1 : v ∈ q₁.2.verts := (hcan₁ s(u, v) he).2 v (Sym2.mem_mk_right u v)
        obtain ⟨r, hr, hru⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hu1)
        obtain ⟨s, hs_, hsv⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hv1)
        have hrc : r < q₁.2.verts.card := by rwa [Finset.length_sort] at hr
        have hsc : s < q₁.2.verts.card := by rwa [Finset.length_sort] at hs_
        have hrc2 : r < q₂.2.verts.card := by wr_omega
        have hsc2 : s < q₂.2.verts.card := by wr_omega
        have hr2 : r < (q₂.2.verts.sort (· ≤ ·)).length := by rw [← hv_sort]; exact hr
        have hs2 : s < (q₂.2.verts.sort (· ≤ ·)).length := by rw [← hv_sort]; exact hs_
        have hget : (encodeClAdj M q₁.2).getD (r * M + s) 0 = (encodeClAdj M q₂.2).getD (r * M + s) 0 := by
          rw [hadj_eq]
        rw [encodeClAdj_getD_lt hc₁ hrc hsc, encodeClAdj_getD_lt hc₂ hrc2 hsc2] at hget
        have hru2 : (q₂.2.verts.sort (· ≤ ·))[r]'hr2 = u := by simpa [hv_sort] using hru
        have hsv2 : (q₂.2.verts.sort (· ≤ ·))[s]'hs2 = v := by simpa [hv_sort] using hsv
        have hgu1 : (q₁.2.verts.sort (· ≤ ·)).getD r 0 = u := by rw [List.getD_eq_getElem _ 0 hr]; exact hru
        have hgv1 : (q₁.2.verts.sort (· ≤ ·)).getD s 0 = v := by rw [List.getD_eq_getElem _ 0 hs_]; exact hsv
        have hgu2 : (q₂.2.verts.sort (· ≤ ·)).getD r 0 = u := by rw [List.getD_eq_getElem _ 0 hr2]; exact hru2
        have hgv2 : (q₂.2.verts.sort (· ≤ ·)).getD s 0 = v := by rw [List.getD_eq_getElem _ 0 hs2]; exact hsv2
        simp only [hgu1, hgv1, hgu2, hgv2] at hget
        have hadj1 : q₁.2.toSimpleGraph.Adj u v := by simp [FinGraph.toSimpleGraph, hne, hu1, hv1, he]
        have hadj2 : q₂.2.toSimpleGraph.Adj u v := by
          by_contra hnot; simp [hadj1, hnot] at hget
        exact (by simpa [FinGraph.toSimpleGraph] using hadj2 :
          ¬ u = v ∧ u ∈ q₂.2.verts ∧ v ∈ q₂.2.verts ∧ s(u, v) ∈ q₂.2.edges).2.2.2
      · have hne : u ≠ v := fun h => by subst h; exact (hcan₂ s(u, u) he).1 rfl
        have hu2 : u ∈ q₂.2.verts := (hcan₂ s(u, v) he).2 u (Sym2.mem_mk_left u v)
        have hv2 : v ∈ q₂.2.verts := (hcan₂ s(u, v) he).2 v (Sym2.mem_mk_right u v)
        obtain ⟨r, hr2, hru2⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hu2)
        obtain ⟨s, hs2, hsv2⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hv2)
        have hrc2 : r < q₂.2.verts.card := by rwa [Finset.length_sort] at hr2
        have hsc2 : s < q₂.2.verts.card := by rwa [Finset.length_sort] at hs2
        have hrc : r < q₁.2.verts.card := by wr_omega
        have hsc : s < q₁.2.verts.card := by wr_omega
        have hr1 : r < (q₁.2.verts.sort (· ≤ ·)).length := by rw [hv_sort]; exact hr2
        have hs1 : s < (q₁.2.verts.sort (· ≤ ·)).length := by rw [hv_sort]; exact hs2
        have hget : (encodeClAdj M q₁.2).getD (r * M + s) 0 = (encodeClAdj M q₂.2).getD (r * M + s) 0 := by
          rw [hadj_eq]
        rw [encodeClAdj_getD_lt hc₁ hrc hsc, encodeClAdj_getD_lt hc₂ hrc2 hsc2] at hget
        have hru1 : (q₁.2.verts.sort (· ≤ ·))[r]'hr1 = u := by simpa [← hv_sort] using hru2
        have hsv1 : (q₁.2.verts.sort (· ≤ ·))[s]'hs1 = v := by simpa [← hv_sort] using hsv2
        have hgu1 : (q₁.2.verts.sort (· ≤ ·)).getD r 0 = u := by rw [List.getD_eq_getElem _ 0 hr1]; exact hru1
        have hgv1 : (q₁.2.verts.sort (· ≤ ·)).getD s 0 = v := by rw [List.getD_eq_getElem _ 0 hs1]; exact hsv1
        have hgu2 : (q₂.2.verts.sort (· ≤ ·)).getD r 0 = u := by rw [List.getD_eq_getElem _ 0 hr2]; exact hru2
        have hgv2 : (q₂.2.verts.sort (· ≤ ·)).getD s 0 = v := by rw [List.getD_eq_getElem _ 0 hs2]; exact hsv2
        simp only [hgu1, hgv1, hgu2, hgv2] at hget
        have hadj2 : q₂.2.toSimpleGraph.Adj u v := by simp [FinGraph.toSimpleGraph, hne, hu2, hv2, he]
        have hadj1 : q₁.2.toSimpleGraph.Adj u v := by
          by_contra hnot; simp [hadj2, hnot] at hget
        exact (by simpa [FinGraph.toSimpleGraph] using hadj1 :
          ¬ u = v ∧ u ∈ q₁.2.verts ∧ v ∈ q₁.2.verts ∧ s(u, v) ∈ q₁.2.edges).2.2.2
  rcases q₁ with ⟨s1, ⟨v1, e1⟩⟩
  rcases q₂ with ⟨s2, ⟨v2, e2⟩⟩
  dsimp only at hs hv_eq hedge_eq
  subst hs; subst hv_eq; subst hedge_eq; rfl

private lemma encodeClState_inj_tr {c ell : ℕ} :
    ∀ {qs₁ qs₂ : List (ℕ × FinGraph)},
      qs₁.length = qs₂.length →
      (∀ q ∈ qs₁, q.2.IsCanonical ∧ q.2.verts.card ≤ clMaxVerts c ell) →
      (∀ q ∈ qs₂, q.2.IsCanonical ∧ q.2.verts.card ≤ clMaxVerts c ell) →
      encodeClState c ell qs₁ = encodeClState c ell qs₂ → qs₁ = qs₂
  | [], [], _, _, _, _ => rfl
  | q₁ :: tl₁, q₂ :: tl₂, hlen, h1, h2, heq => by
    simp only [encodeClState, List.flatMap_cons] at heq
    have hl1 : (encodeClEntry c ell q₁).length = clEntryWords c ell :=
      encodeClEntry_length (h1 q₁ (List.mem_cons_self ..)).2
    have hl2 : (encodeClEntry c ell q₂).length = clEntryWords c ell :=
      encodeClEntry_length (h2 q₂ (List.mem_cons_self ..)).2
    have hq_enc : encodeClEntry c ell q₁ = encodeClEntry c ell q₂ := by
      have := congrArg (List.take (clEntryWords c ell)) heq
      rwa [List.take_append_of_le_length (le_of_eq hl1.symm), List.take_of_length_le (le_of_eq hl1),
           List.take_append_of_le_length (le_of_eq hl2.symm), List.take_of_length_le (le_of_eq hl2)] at this
    have htl_enc : encodeClState c ell tl₁ = encodeClState c ell tl₂ := by
      have := congrArg (List.drop (clEntryWords c ell)) heq
      rwa [List.drop_left' hl1, List.drop_left' hl2] at this
    congr 1
    · exact encodeClEntry_inj_tr (h1 _ (List.mem_cons_self ..)).1 (h1 _ (List.mem_cons_self ..)).2
        (h2 _ (List.mem_cons_self ..)).1 (h2 _ (List.mem_cons_self ..)).2 hq_enc
    · exact encodeClState_inj_tr (by simp at hlen; wr_omega)
        (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
        (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) htl_enc

private lemma zetaTrace_app_done_of_post {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {tc : ZetaTraceCtx V} {v : V} {selIdx lamIdx inX' xToV' vToX' : List ℕ}
    {S X : Finset ℕ} {best : ℕ}
    {tw0 W0 c0 ell0 : ℕ}
    (htw : tw0 = 2 * tc.ctx.k + 1) (hW : W0 = tc.ctx.c + tc.ctx.ell)
    (hc : c0 = tc.ctx.c) (hell : ell0 = tc.ctx.ell)
    (hV_tc : tc.Valid ws) (hv_app : v ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref)
    (_hsellen : selIdx.length = tc.ctx.cfg.cap) (hlamlen : lamIdx.length = tc.ctx.cfg.cap)
    (hsel_v : SelValidAt tc selIdx v) (hX : X = tc.ctx.AT.adhesion v)
    (hdep : tc.ctx.depList.getD (tc.ctx.nid v) 0 = tc.ctx.AT.tree.depth v)
    {esU : List (ZetaEntry tw0 W0)} (hesU : esU = htw.symm ▸ hW.symm ▸ tc.esOf v)
    (hpost : ∃ qs : List (ℕ × FinGraph),
      ClStateRep c0 ell0 X qs (tc.ctx.repMap v) ∧
      (flatRow tc.ctx.clStateFlat tc.ctx.cfg.clRowW (tc.ctx.nid v)).getD 0 0 = qs.length ∧
      ((flatRow tc.ctx.clStateFlat tc.ctx.cfg.clRowW (tc.ctx.nid v)).drop 1).take
          (qs.length * tc.ctx.cfg.E) = encodeClState c0 ell0 qs ∧
      ∃ hlt : best < qs.length,
        MarkSetRep tc.n inX' xToV' vToX' (S ∪ (qs[best]'hlt).2.verts) ∧
        ∀ he : selIdx.getD (tc.ctx.nid v) 0 < esU.length,
          ZetaAppMatch tw0 W0 (tc.ctx.depList.getD (tc.ctx.nid v) 0) X
            (qs[best]'hlt) (esU[selIdx.getD (tc.ctx.nid v) 0]'he)) :
    let lamIdx' := lamIdx.set (tc.ctx.nid v) best
    lamIdx'.length = tc.ctx.cfg.cap ∧
    (∀ w : V, w ≠ v → lamIdx'.getD (tc.ctx.nid w) 0 = lamIdx.getD (tc.ctx.nid w) 0) ∧
    TraceStepDoneAt tc selIdx lamIdx' v ∧
    MarkSetRep tc.n inX' xToV' vToX' (S ∪ traceNodeVerts tc lamIdx' v) := by
  subst htw; subst hW; subst hc; subst hell; subst hX; subst hesU
  rcases hpost with ⟨qs, hqs_rep, h0, htake, hbest_lt, hmark', hmatch⟩
  obtain ⟨hqs0_rep, h0_0, htake_0, _⟩ := hV_tc.2.2.2.2.1 v hv_app
  have hlen_eq : qs.length = (tc.qsOf v).length := h0.symm.trans h0_0
  have hXleB : (tc.ctx.AT.adhesion v).card ≤ tc.ctx.ell + 1 :=
    le_trans (Finset.card_le_card (tc.ctx.AT.adhesion_subset_bag v)) (tc.ctx.hW v)
  have henc_eq : encodeClState tc.ctx.c tc.ctx.ell qs = encodeClState tc.ctx.c tc.ctx.ell (tc.qsOf v) := by
    rw [← htake, hlen_eq, htake_0]
  have hqs_eq : qs = tc.qsOf v :=
    encodeClState_inj_tr hlen_eq
      (fun q hq => ⟨(hqs_rep.2.2 q hq).1, clEntryValid_card_le hXleB (hqs_rep.2.2 q hq)⟩)
      (fun q hq => ⟨(hqs0_rep.2.2 q hq).1, clEntryValid_card_le hXleB (hqs0_rep.2.2 q hq)⟩)
      henc_eq
  subst hqs_eq
  have hnid_inj := hV_tc.1.2.2.2.2.2.1
  have hu := hV_tc.1.2.2.2.2.2.2.1 v
  have hlam'_len : (lamIdx.set (tc.ctx.nid v) best).length = tc.ctx.cfg.cap := by rw [List.length_set]; exact hlamlen
  have hget_v : (lamIdx.set (tc.ctx.nid v) best).getD (tc.ctx.nid v) 0 = best := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getElem_set_self]
  have hget_ne : ∀ w : V, w ≠ v →
      (lamIdx.set (tc.ctx.nid v) best).getD (tc.ctx.nid w) 0 = lamIdx.getD (tc.ctx.nid w) 0 := by
    intro w hw
    have hw_lt := hV_tc.1.2.2.2.2.2.2.1 w
    rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega),
        List.getElem_set_ne (fun h => hw (hnid_inj h.symm))]
  have hlam_v_eq : decodeLamEntry tc (lamIdx.set (tc.ctx.nid v) best) v = (tc.qsOf v)[best]'hbest_lt := by
    have hlt' : (lamIdx.set (tc.ctx.nid v) best).getD (tc.ctx.nid v) 0 < (tc.qsOf v).length := by
      rw [hget_v]; exact hbest_lt
    rw [decodeLamEntry_eq hlt']; congr 1
  refine ⟨hlam'_len, hget_ne, ⟨hsel_v, fun _ => by rwa [hget_v], fun hn => absurd hv_app hn, ?_⟩, ?_⟩
  · unfold TraceChoiceAt; simp only [hv_app, ↓reduceIte]
    rw [hlam_v_eq, decodeSelEntry_eq hsel_v]
    refine ⟨(hqs_rep.2.1 _).mp (List.getElem_mem hbest_lt), ?_⟩
    rw [← hdep]; exact hmatch hsel_v
  · unfold traceNodeVerts; simp only [hv_app, ↓reduceIte, hlam_v_eq]; exact hmark'

theorem zetaTraceStep_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f appP markP stepLP stepNoLP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Tmark : ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceStep appP markP stepLP stepNoLP))
    (happ : Meets ws prog appP ((zetaTraceNodeAppSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap))
    (hmark : Meets ws prog markP ((zetaMarkUniqueSpec ws).withCost fun d _ => Tmark d.vs.length))
    (hmark_mono : ∀ a b, a ≤ b → Tmark a ≤ Tmark b)
    (hstepL : Meets ws prog stepLP ((zetaTraceStepLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 40))
    (hstepNoL : Meets ws prog stepNoLP ((zetaTraceStepNoLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 40)) :
    Meets ws prog f ((zetaTraceStepSpec (V := V) ws).withCost fun d _ =>
      Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap +
        Tmark (d.tc.ctx.cfg.ell + 1) + 160) := by
  sep_enter d with hpScr_ws hV_tc hv_dp hsellen hlamlen hsel_v hmark_rep
  unfold ZetaTDCtx.heap
  sep_words
  have hV := hV_tc.1
  obtain ⟨hpar_le_u, hpar_data_u, hX_eq⟩ := zetaTrace_par_helpers hV d.v
  rcases hV with ⟨hdims, htw, hW, hc, hell, hnid_inj, hnid_lt, hplen, hllen, hrlen, hbllen,
    hbaglen, hedgelen, hdeplen, hcllen, hisapplen, hpar_eq, hch_eq, hbag_eq, hdep_eq,
    hcl_app, hisapp_eq, hval_bd, hmaxS_ws, hmaxD_ws, hws⟩
  wr_set u := d.tc.ctx.nid d.v
  wr_set B := d.tc.ctx.ell + 1
  wr_set bp : Finset ℕ := match d.tc.ctx.AT.tree.parent d.v with | none => ∅ | some p => d.tc.ctx.AT.bag p
  have hu : u < d.tc.ctx.cfg.cap := hnid_lt d.v
  have hcap_pos : 1 ≤ d.tc.ctx.cfg.cap := by wr_omega
  have hbu_card : (d.tc.ctx.AT.bag d.v).card ≤ B := d.tc.ctx.hW d.v
  have hcfg_len : (encodeZetaCfg d.tc.ctx.cfg).length = 22 := encodeZetaCfg_length d.tc.ctx.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.tc.ctx.cfg ≠ [] → pCfg + (encodeZetaCfg d.tc.ctx.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpLeft_u : d.tc.ctx.cfg.pLeft + u < 2 ^ ws := by
    have := ‹d.tc.ctx.leftList ≠ [] → d.tc.ctx.cfg.pLeft + d.tc.ctx.leftList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpRight_u : d.tc.ctx.cfg.pRight + u < 2 ^ ws := by
    have := ‹d.tc.ctx.rightList ≠ [] → d.tc.ctx.cfg.pRight + d.tc.ctx.rightList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_u : d.tc.ctx.cfg.pBagLen + u < 2 ^ ws := by
    have := ‹d.tc.ctx.blList ≠ [] → d.tc.ctx.cfg.pBagLen + d.tc.ctx.blList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpIsApp_u : d.tc.ctx.cfg.pIsApp + u < 2 ^ ws := by
    have := ‹d.tc.ctx.isAppList ≠ [] → d.tc.ctx.cfg.pIsApp + d.tc.ctx.isAppList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_u : d.tc.ctx.cfg.pBag + u * B < 2 ^ ws := by
    have hmul : u * B < d.tc.ctx.cfg.cap * B := Nat.mul_lt_mul_of_pos_right hu (by wr_omega)
    have := ‹d.tc.ctx.bagFlat ≠ [] → d.tc.ctx.cfg.pBag + d.tc.ctx.bagFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos (by wr_omega)))
    wr_omega
  have huB_ws : u * B < 2 ^ ws := by
    have h1 : u * B < d.tc.ctx.cfg.cap * B := Nat.mul_lt_mul_of_pos_right hu (by wr_omega)
    have h2 : d.tc.ctx.cfg.cap * B ≤ d.tc.ctx.cfg.cap * (B * B) := Nat.mul_le_mul_left _ (Nat.le_mul_self B)
    wr_omega
  have hheap_pack : Assn.list pCfg (encodeZetaCfg d.tc.ctx.cfg) *
      Assn.list d.tc.ctx.cfg.pPar d.tc.ctx.parList *
      Assn.list d.tc.ctx.cfg.pLeft d.tc.ctx.leftList *
      Assn.list d.tc.ctx.cfg.pRight d.tc.ctx.rightList *
      Assn.list d.tc.ctx.cfg.pBagLen d.tc.ctx.blList *
      Assn.list d.tc.ctx.cfg.pBag d.tc.ctx.bagFlat *
      Assn.list d.tc.ctx.cfg.pEdges d.tc.ctx.edgesFlat *
      Assn.list d.tc.ctx.cfg.pDep d.tc.ctx.depList *
      Assn.list d.tc.ctx.cfg.pClState d.tc.ctx.clStateFlat *
      Assn.list d.tc.ctx.cfg.pIsApp d.tc.ctx.isAppList = d.tc.ctx.heap pCfg := rfl
  sep_step -- ell
  sep_step -- cap
  sep_step -- pLeft
  sep_step -- pRight
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pIsApp
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at hell_1 hcap hpLeft hpRight hpBagLen hpBag hpIsApp
  subst ell; subst cap; subst pLeft; subst pRight; subst pBagLen; subst pBag; subst pIsApp
  sep_step -- ia := mem[pIsApp + u]
  have hia_eq : ia = if d.v ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref then 1 else 0 := by
    rw [hia, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hisapp_eq d.v hv_dp
  sep_step -- if ia == 1
  · have hv_app : d.v ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref := by
      by_contra hnot; simp [hnot] at hia_eq; wr_omega
    obtain ⟨hcl_rep_v, hdep_ws_v⟩ := hcl_app d.v hv_app
    obtain ⟨_, hesU_cap, htabU, hrepU⟩ := hV_tc.2.2.2.1 d.v hv_dp
    obtain ⟨hqs_rep_v, _, _, hvn_R⟩ := hV_tc.2.2.2.2.1 d.v hv_app
    have heU_mem := List.getElem_mem hsel_v
    have heU_W : ((d.tc.esOf d.v)[d.selIdx.getD u 0]'hsel_v).2.2.1 ⊆ pairFinset (d.tc.ctx.AT.adhesion d.v) :=
      (hrepU.2.1 _ heU_mem).1
    have hq_ex : ∃ q ∈ d.tc.ctx.repMap d.v,
        ZetaAppMatch (2 * d.tc.ctx.k + 1) (d.tc.ctx.c + d.tc.ctx.ell) (d.tc.ctx.AT.tree.depth d.v)
          (d.tc.ctx.AT.adhesion d.v) q ((d.tc.esOf d.v)[d.selIdx.getD u 0]'hsel_v) := by
      obtain ⟨q, hq, hm⟩ := zetaTraceApp_exists hv_app hqs_rep_v hrepU heU_mem
      exact ⟨q, (hqs_rep_v.2.1 q).mp hq, hm⟩
    let esU' : List (ZetaEntry d.tc.ctx.cfg.tw d.tc.ctx.cfg.W) := htw.symm ▸ hW.symm ▸ d.tc.esOf d.v
    let dApp : ZetaTraceNodeAppIn :=
      ⟨d.tc.ctx.cfg, u, d.tc.n, d.tc.ctx.parList, d.tc.ctx.blList, d.tc.ctx.bagFlat,
       d.tc.ctx.depList, d.tc.ctx.clStateFlat, d.tc.tabs, d.selIdx, d.lamIdx,
       d.inX, d.xToV, d.vToX, d.S, d.tc.ctx.AT.bag d.v, bp, d.tc.ctx.repMap d.v, esU'⟩
    have hpre_app : dApp.Pre ws :=
      zetaTrace_dApp_pre_build d.tc.ctx.cfg htw hW hc hell u d.tc.n
        d.tc.ctx.parList d.tc.ctx.blList d.tc.ctx.bagFlat d.tc.ctx.depList d.tc.ctx.clStateFlat
        d.tc.tabs d.selIdx d.lamIdx d.inX d.xToV d.vToX d.S (d.tc.ctx.AT.bag d.v) bp (d.tc.ctx.repMap d.v)
        (d.tc.esOf d.v) hdims hu hplen hbllen hbaglen hdeplen hcllen hV_tc.2.1 hsellen hlamlen
        hpar_le_u
        (fun hlt => by obtain ⟨h1, h2, h3, h4⟩ := hpar_data_u hlt; exact ⟨h1, (hbag_eq d.v).1, hbu_card, (hbag_eq d.v).2.1, h2, h3, h4⟩)
        (by unfold clMaxVerts; wr_omega) (by rw [hX_eq]; exact hcl_rep_v)
        (by rw [hX_eq, hdep_eq d.v hv_dp]; exact hdep_ws_v) hesU_cap (by rw [hX_eq]; exact htabU)
        ⟨hsel_v, by rw [hX_eq]; exact heU_W, by rw [hX_eq, hdep_eq d.v hv_dp]; exact hq_ex⟩
        hmark_rep hvn_R hV_tc.2.2.2.2.2.2
    sep_step from dApp
    dsimp only [dApp]
    obtain ⟨hp1, hp2, hp3, hp4⟩ := zetaTrace_app_done_of_post htw hW hc hell hV_tc hv_app hsellen hlamlen hsel_v
      hX_eq (hdep_eq d.v hv_dp) rfl ‹∃ qs, _›
    clear * - hheap_pack hp1 hp2 hp3 hp4 hsellen hv_app
    sep_apply hheap_pack
    sep_step -- return nX1
  · have hv_napp : d.v ∉ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref := by
      intro h; simp [h] at hia_eq; wr_omega
    have hv_pref : d.v ∈ d.tc.ctx.Tpref := (Finset.mem_union.mp hv_dp).resolve_right hv_napp
    have hB_ws : d.tc.ctx.cfg.ell + 1 < 2 ^ ws := by rw [hell]; unfold zetaCfgScrWords at hws; wr_omega
    sep_step -- B := ell + 1
    rw [hell] at hB_1
    subst B_1
    sep_step -- kB := mem[pBagLen + u]
    have hkB_eq : kB = (d.tc.ctx.AT.bag d.v).card := by
      rw [hkB, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact (hbag_eq d.v).1
    subst hkB_eq
    sep_step -- pBagU := pBag + u * B
    subst pBagU
    sep_apply (assn_flat_split_row d.tc.ctx.cfg.pBag hbaglen hu)
    have hbag_split : Assn.list (d.tc.ctx.cfg.pBag + u * B) (flatRow d.tc.ctx.bagFlat B u) =
        Assn.list (d.tc.ctx.cfg.pBag + u * B) ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)) *
        Assn.list (d.tc.ctx.cfg.pBag + u * B + (d.tc.ctx.AT.bag d.v).card)
          (List.replicate (B - (d.tc.ctx.AT.bag d.v).card) 0) := by
      rw [(hbag_eq d.v).2.1]; unfold encodeBagRow; rw [Assn.list_append, Finset.length_sort]
    sep_apply hbag_split
    have hvs_len : ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).length = (d.tc.ctx.AT.bag d.v).card :=
      Finset.length_sort _
    have hvs_lt : ∀ x ∈ (d.tc.ctx.AT.bag d.v).sort (· ≤ ·), x < d.tc.n := fun x hx =>
      hV_tc.2.2.2.2.2.1 d.v hv_pref x ((Finset.mem_sort (· ≤ ·)).mp hx)
    have hws_mark : d.tc.n + ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).length + 32 < 2 ^ ws := by
      have h1 := hV_tc.2.2.2.2.2.2
      have h2 : (d.tc.ctx.ell + 1) ≤ (d.tc.ctx.ell + 1) * (d.tc.ctx.ell + 1) := Nat.le_mul_self _
      have h3 : (d.tc.ctx.ell + 1) * (d.tc.ctx.ell + 1) ≤
          d.tc.ctx.cfg.cap * ((d.tc.ctx.ell + 1) * (d.tc.ctx.ell + 1)) :=
        Nat.le_mul_of_pos_left _ hcap_pos
      rw [hvs_len]; dsimp only [B] at hbu_card; wr_omega
    have hTmark_le : (Tmark ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).length : ℤ) ≤
        Tmark (d.tc.ctx.ell + 1) := by
      rw [hvs_len]; exact Nat.cast_le.mpr (hmark_mono _ _ hbu_card)
    sep_step from (⟨d.tc.n, (d.tc.ctx.AT.bag d.v).sort (· ≤ ·), d.inX, d.xToV, d.vToX, d.S⟩ : ZetaMarkUniqueIn)
    sep_apply hbag_split.symm
    sep_apply (assn_flat_split_row d.tc.ctx.cfg.pBag hbaglen hu).symm
    have htoF : ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).toFinset = d.tc.ctx.AT.bag d.v := by
      ext x; rw [List.mem_toFinset, Finset.mem_sort]
    have hmark_post : MarkSetRep d.tc.n inX' xToV' vToX' (d.S ∪ traceNodeVerts d.tc d.lamIdx d.v) := by
      unfold traceNodeVerts; simp only [hv_napp, ↓reduceIte]
      rwa [htoF] at ‹MarkSetRep d.tc.n inX' xToV' vToX' (d.S ∪ ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).toFinset)›
    sep_step -- l := mem[pLeft + u]
    sep_step -- r := mem[pRight + u]
    have hl_eq : l = d.tc.ctx.leftList.getD u d.tc.ctx.cfg.cap := by
      rw [hl, ← List.getD_eq_getElem _ d.tc.ctx.cfg.cap (by wr_omega)]
    have hr_eq : r = d.tc.ctx.rightList.getD u d.tc.ctx.cfg.cap := by
      rw [hr, ← List.getD_eq_getElem _ d.tc.ctx.cfg.cap (by wr_omega)]
    subst hl_eq; subst hr_eq
    sep_apply hheap_pack
    sep_step -- if l < cap
    · sep_step from (⟨d.tc, d.v, d.selIdx⟩ : ZetaTraceStepChildIn V)
      have hv_not_ch : d.v ∉ d.tc.ctx.AT.tree.children d.v := fun h => by
        have hp := (d.tc.ctx.AT.tree.mem_children_iff).mp h
        have hd := d.tc.ctx.AT.tree.depth_eq_succ_of_parent hp; wr_omega
      have hsel_pres : ∀ w ∉ d.tc.ctx.AT.tree.children d.v,
          selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0 := by assumption
      have hsel_v' : SelValidAt d.tc selIdx' d.v := by
        unfold SelValidAt; rw [hsel_pres d.v hv_not_ch]; exact hsel_v
      have hdone_v : TraceStepDoneAt d.tc selIdx' d.lamIdx d.v :=
        ⟨hsel_v', fun h => absurd h hv_napp, fun _ => ‹∀ ch ∈ _, SelValidAt d.tc selIdx' ch›,
          (‹∀ lamIdx, TraceChoiceAt _ _ _ _ _ d.v›) d.lamIdx⟩
      have hsel_pres_or : ∀ w : V,
          w ∉ d.tc.ctx.AT.tree.children d.v ∨ d.v ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref →
            selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0 :=
        fun w h => hsel_pres w (h.resolve_right hv_napp)
      have hsel'_len : selIdx'.length = d.tc.ctx.cfg.cap := by assumption
      have hTmark_le' : (Tmark ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).length : ℤ) ≤
          Tmark (d.tc.ctx.cfg.ell + 1) := by rw [hell]; exact hTmark_le
      clear * - hsel'_len hlamlen hsel_pres_or hdone_v hmark_post hTmark_le'
      sep_step -- return nX1
    · have hl_nc : ¬ d.tc.ctx.leftList.getD (d.tc.ctx.nid d.v) d.tc.ctx.cfg.cap < d.tc.ctx.cfg.cap := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; dsimp only [u] at *; wr_omega
      sep_step from (⟨d.tc, d.v, d.selIdx⟩ : ZetaTraceStepChildIn V)
      have hv_not_ch : d.v ∉ d.tc.ctx.AT.tree.children d.v := fun h => by
        have hp := (d.tc.ctx.AT.tree.mem_children_iff).mp h
        have hd := d.tc.ctx.AT.tree.depth_eq_succ_of_parent hp; wr_omega
      have hsel_pres : ∀ w ∉ d.tc.ctx.AT.tree.children d.v,
          selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0 := by assumption
      have hsel_v' : SelValidAt d.tc selIdx' d.v := by
        unfold SelValidAt; rw [hsel_pres d.v hv_not_ch]; exact hsel_v
      have hdone_v : TraceStepDoneAt d.tc selIdx' d.lamIdx d.v :=
        ⟨hsel_v', fun h => absurd h hv_napp, fun _ => ‹∀ ch ∈ _, SelValidAt d.tc selIdx' ch›,
          (‹∀ lamIdx, TraceChoiceAt _ _ _ _ _ d.v›) d.lamIdx⟩
      have hsel_pres_or : ∀ w : V,
          w ∉ d.tc.ctx.AT.tree.children d.v ∨ d.v ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref →
            selIdx'.getD (d.tc.ctx.nid w) 0 = d.selIdx.getD (d.tc.ctx.nid w) 0 :=
        fun w h => hsel_pres w (h.resolve_right hv_napp)
      have hsel'_len : selIdx'.length = d.tc.ctx.cfg.cap := by assumption
      have hTmark_le' : (Tmark ((d.tc.ctx.AT.bag d.v).sort (· ≤ ·)).length : ℤ) ≤
          Tmark (d.tc.ctx.cfg.ell + 1) := by rw [hell]; exact hTmark_le
      clear * - hsel'_len hlamlen hsel_pres_or hdone_v hmark_post hTmark_le'
      sep_step -- return nX1

/-! ## Section 2: Full Reverse-Order Traceback Driver (`zetaTraceback`) -/

/-- Input bundle for `zetaTracebackSpec`. -/
structure ZetaTracebackIn (V : Type*) [Fintype V] [DecidableEq V] where
  tc : ZetaTraceCtx V
  ordV : List V
  idxOut : ℕ
  selIdx0 : List ℕ
  lamIdx0 : List ℕ
  inX0 : List ℕ
  vToX0 : List ℕ

/-- Vertices accumulated across a list of visited nodes. -/
noncomputable def traceVertsOfList {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (lamIdx : List ℕ) : List V → Finset ℕ
  | [] => ∅
  | w :: ws => traceNodeVerts tc lamIdx w ∪ traceVertsOfList tc lamIdx ws

private lemma traceVertsOfList_congr {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) {lam1 lam2 : List ℕ} {l : List V}
    (h : ∀ w ∈ l, lam1.getD (tc.ctx.nid w) 0 = lam2.getD (tc.ctx.nid w) 0) :
    traceVertsOfList tc lam1 l = traceVertsOfList tc lam2 l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [traceVertsOfList]
    have ha : traceNodeVerts tc lam1 a = traceNodeVerts tc lam2 a := by
      unfold traceNodeVerts decodeLamEntry
      rw [h a (List.mem_cons_self ..)]
    rw [ha, ih (fun w hw => h w (List.mem_cons_of_mem a hw))]

private lemma traceVertsOfList_eq_lambdaVerts {V : Type*} [Fintype V] [DecidableEq V]
    (tc : ZetaTraceCtx V) (lamIdx : List ℕ) (ordV : List V)
    (hmem : ∀ v : V, v ∈ ordV ↔ v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref) :
    traceVertsOfList tc lamIdx ordV =
      lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx) := by
  have hmem_tr : ∀ x (l : List V), x ∈ traceVertsOfList tc lamIdx l ↔
      ∃ w ∈ l, x ∈ traceNodeVerts tc lamIdx w := by
    intro x l
    induction l with
    | nil => simp [traceVertsOfList]
    | cons a t ih =>
      simp only [traceVertsOfList, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨w, hw, hx⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨w, Or.inr hw, hx⟩
      · rintro ⟨w, rfl | hw, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨w, hw, hx⟩
  ext x
  rw [hmem_tr]
  unfold lambdaVerts RootedTD.bags
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hx⟩
    have hw_dp := (hmem w).mp hw
    unfold traceNodeVerts at hx
    by_cases happ : w ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref
    · simp only [happ, ↓reduceIte] at hx; exact Or.inr ⟨w, happ, hx⟩
    · simp only [happ, ↓reduceIte] at hx
      exact Or.inl ⟨w, (Finset.mem_union.mp hw_dp).resolve_right happ, hx⟩
  · rintro (⟨w, hw_pref, hx⟩ | ⟨a, ha_app, hx⟩)
    · have hw_napp : w ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref := fun h =>
        (tc.ctx.AT.tree.mem_appendices_iff.mp h).1 hw_pref
      refine ⟨w, (hmem w).mpr (Finset.mem_union_left _ hw_pref), ?_⟩
      unfold traceNodeVerts; simp only [hw_napp, ↓reduceIte]; exact hx
    · refine ⟨a, (hmem a).mpr (Finset.mem_union_right _ ha_app), ?_⟩
      unfold traceNodeVerts; simp only [ha_app, ↓reduceIte]; exact hx

/-- Pure loop invariant for reverse-order `zetaTraceback` at step `i ≤ ordV.length`. -/
private irreducible_def ZetaTracebackInv {V : Type*} [Fintype V] [DecidableEq V]
    (d : ZetaTracebackIn V) (i : ℕ) (selIdx lamIdx inX xToV vToX : List ℕ) : Prop :=
  i ≤ d.ordV.length ∧
  selIdx.length = d.tc.ctx.cfg.cap ∧
  lamIdx.length = d.tc.ctx.cfg.cap ∧
  SelValidAt d.tc selIdx d.tc.ctx.AT.tree.root ∧
  selIdx.getD (d.tc.ctx.nid d.tc.ctx.AT.tree.root) 0 = d.idxOut ∧
  (∀ w ∈ d.ordV.drop i, TraceStepDoneAt d.tc selIdx lamIdx w) ∧
  MarkSetRep d.tc.n inX xToV vToX (traceVertsOfList d.tc lamIdx (d.ordV.drop i))

noncomputable def zetaTracebackSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaTracebackIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ)
      (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pOrder, d.ordV.length, d.tc.ctx.nid d.tc.ctx.AT.tree.root, d.idxOut,
          pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr] ∧
        pScr + zetaCfgScrWords d.tc.ctx.cfg < 2 ^ ws ∧
        d.tc.Valid ws ∧
        IsBottomUpDPOrder d.tc.ctx.AT d.tc.ctx.Tpref d.ordV ∧
        d.idxOut < (d.tc.esOf d.tc.ctx.AT.tree.root).length ∧
        d.selIdx0.length = d.tc.ctx.cfg.cap ∧
        d.lamIdx0.length = d.tc.ctx.cfg.cap ∧
        MarkSetRep d.tc.n d.inX0 [] d.vToX0 ∅ ∧
        d.ordV.length + 64 < 2 ^ ws⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pOrder (d.ordV.map d.tc.ctx.nid) *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx d.selIdx0 *
      Assn.list pLamIdx d.lamIdx0 *
      Assn.list pInX d.inX0 *
      Assn.block pXToV d.tc.n *
      Assn.list pVToX d.vToX0 *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)
  post := fun d args nXOut =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ)
      (pSelIdx : ℕ) (pLamIdx : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ)
      (selIdxF : List ℕ) (lamIdxF : List ℕ) (inXF : List ℕ) (xToVF : List ℕ) (vToXF : List ℕ),
      ⌜args = [pCfg, pOrder, d.ordV.length, d.tc.ctx.nid d.tc.ctx.AT.tree.root, d.idxOut,
          pTabs, pLens, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr] ∧
        nXOut = xToVF.length ∧
        selIdxF.length = d.tc.ctx.cfg.cap ∧
        lamIdxF.length = d.tc.ctx.cfg.cap ∧
        selIdxF.getD (d.tc.ctx.nid d.tc.ctx.AT.tree.root) 0 = d.idxOut ∧
        (∀ a ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref,
          lamIdxF.getD (d.tc.ctx.nid a) 0 < (d.tc.qsOf a).length) ∧
        (∀ w ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref,
          TraceChoiceAt d.tc.ctx.AT d.tc.ctx.Tpref d.tc.ctx.repMap
            (decodeSelEntry d.tc selIdxF) (decodeLamEntry d.tc lamIdxF) w) ∧
        MarkSetRep d.tc.n inXF xToVF vToXF
          (lambdaVerts d.tc.ctx.AT d.tc.ctx.Tpref (decodeLamEntry d.tc lamIdxF))⌝ *
      d.tc.ctx.heap pCfg *
      Assn.list pOrder (d.ordV.map d.tc.ctx.nid) *
      Assn.list pTabs d.tc.tabs *
      Assn.list pLens d.tc.lens *
      Assn.list pSelIdx selIdxF *
      Assn.list pLamIdx lamIdxF *
      Assn.list pInX inXF *
      Assn.list pXToV xToVF *
      Assn.block (pXToV + xToVF.length) (d.tc.n - xToVF.length) *
      Assn.list pVToX vToXF *
      Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)

private lemma traceStepDoneAt_preserve {V : Type*} [Fintype V] [DecidableEq V]
    {tc : ZetaTraceCtx V} {w : V} {sel1 sel2 lam1 lam2 : List ℕ}
    (hsel_w : sel2.getD (tc.ctx.nid w) 0 = sel1.getD (tc.ctx.nid w) 0)
    (hsel_ch : ∀ ch ∈ tc.ctx.AT.tree.children w, sel2.getD (tc.ctx.nid ch) 0 = sel1.getD (tc.ctx.nid ch) 0)
    (hlam_w : lam2.getD (tc.ctx.nid w) 0 = lam1.getD (tc.ctx.nid w) 0)
    (hd : TraceStepDoneAt tc sel1 lam1 w) :
    TraceStepDoneAt tc sel2 lam2 w := by
  rcases hd with ⟨hsv, hlam, hch_v, htr⟩
  refine ⟨by unfold SelValidAt; rwa [hsel_w], fun ha => by rw [hlam_w]; exact hlam ha,
    fun hn ch hch => by unfold SelValidAt; rw [hsel_ch ch hch]; exact hch_v hn ch hch, ?_⟩
  unfold TraceChoiceAt at htr ⊢
  have hds_w : decodeSelEntry tc sel2 w = decodeSelEntry tc sel1 w := by
    unfold decodeSelEntry; rw [hsel_w]
  have hdl_w : decodeLamEntry tc lam2 w = decodeLamEntry tc lam1 w := by
    unfold decodeLamEntry; rw [hlam_w]
  split_ifs at htr ⊢ with ha hc0
  · rwa [hdl_w, hds_w]
  · rwa [hds_w]
  · refine ⟨fun y hy => ?_, fun y z hne hyz => ?_⟩
    · have hds_y : decodeSelEntry tc sel2 y = decodeSelEntry tc sel1 y := by
        unfold decodeSelEntry; rw [hsel_ch y (by rw [hy]; exact Finset.mem_singleton_self y)]
      rw [hds_y, hds_w]; exact htr.1 y hy
    · have hds_y : decodeSelEntry tc sel2 y = decodeSelEntry tc sel1 y := by
        unfold decodeSelEntry; rw [hsel_ch y (by rw [hyz]; simp)]
      have hds_z : decodeSelEntry tc sel2 z = decodeSelEntry tc sel1 z := by
        unfold decodeSelEntry; rw [hsel_ch z (by rw [hyz]; simp)]
      rw [hds_y, hds_z, hds_w]; exact htr.2 y z hne hyz

theorem zetaTraceback_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f traceStepP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceback traceStepP))
    (hstep : Meets ws prog traceStepP ((zetaTraceStepSpec (V := V) ws).withCost fun d _ =>
      Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap)) :
    Meets ws prog f ((zetaTracebackSpec (V := V) ws).withCost fun d _ =>
      d.ordV.length * (Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 70) + 100) := by
  sep_enter d with hpScr_ws hV_tc hord hidx_lt hsel0 hlam0 hmark0 hord_ws
  sep_words
  wr_set root := d.tc.ctx.nid d.tc.ctx.AT.tree.root
  generalize hsc : Tstep d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 70 = stepC
  have hroot_lt : root < d.tc.ctx.cfg.cap := hV_tc.1.2.2.2.2.2.2.1 d.tc.ctx.AT.tree.root
  have hws_big := hV_tc.2.2.2.2.2.2
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpSel_r : pSelIdx + root < 2 ^ ws := by
    have := ‹d.selIdx0 ≠ [] → pSelIdx + d.selIdx0.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpO_end : 0 < d.ordV.length → pOrder + d.ordV.length ≤ 2 ^ ws := fun h => by
    have := ‹d.ordV.map d.tc.ctx.nid ≠ [] → pOrder + (d.ordV.map d.tc.ctx.nid).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by simp; exact h))
    simpa using this
  have hidx_ws : d.idxOut < 2 ^ ws := by
    have hroot_dp : d.tc.ctx.AT.tree.root ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref :=
      Finset.mem_union_left _ (d.tc.ctx.AT.tree.root_mem_of_isPrefix_nonempty d.tc.ctx.hpref d.tc.ctx.hne)
    have hcap := (hV_tc.2.2.2.1 d.tc.ctx.AT.tree.root hroot_dp).2.1
    have hZ_pos : 1 ≤ d.tc.ctx.cfg.Z := by rw [hV_tc.1.1.1]; unfold zetaEntryWords; wr_omega
    have h1 : d.tc.ctx.cfg.tabCap ≤ d.tc.ctx.cfg.cap * (d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z) := by
      have ha : d.tc.ctx.cfg.tabCap ≤ d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z := Nat.le_mul_of_pos_right _ hZ_pos
      have hb : d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z ≤ d.tc.ctx.cfg.cap * (d.tc.ctx.cfg.tabCap * d.tc.ctx.cfg.Z) :=
        Nat.le_mul_of_pos_left _ (by wr_omega)
      wr_omega
    wr_omega
  sep_step -- mem[pSelIdx + root] := idxOut
  sep_step -- nX := 0
  sep_step -- i := ordLen
  have hblk0 : Assn.block pXToV d.tc.n =
      Assn.list pXToV ([] : List ℕ) * Assn.block (pXToV + ([] : List ℕ).length) (d.tc.n - ([] : List ℕ).length) := by
    simp [Assn.list]
  sep_apply hblk0
  have hinv0 : ZetaTracebackInv d d.ordV.length (d.selIdx0.set root d.idxOut) d.lamIdx0 d.inX0 [] d.vToX0 := by
    rw [ZetaTracebackInv_def]
    refine ⟨le_rfl, by rw [List.length_set]; exact hsel0, hlam0, ?_, ?_, ?_, ?_⟩
    · unfold SelValidAt
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; wr_omega), List.getElem_set_self]
      exact hidx_lt
    · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; wr_omega), List.getElem_set_self]
    · intro w hw; simp at hw
    · simp only [List.drop_length, traceVertsOfList]; exact hmark0
  sep_while (fun st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[pCfg, pOrder, d.ordV.length, root, d.idxOut, pTabs, pLens,
        pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr,
        st.2.2.2.2.1.length, st.1, st.2.2.2.2.2.2],
      ZetaTracebackInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1,
      st.1 * stepC + 16,
      [d.tc.ctx.heap pCfg, Assn.list pOrder (d.ordV.map d.tc.ctx.nid),
       Assn.list pTabs d.tc.tabs, Assn.list pLens d.tc.lens,
       Assn.list pSelIdx st.2.1, Assn.list pLamIdx st.2.2.1,
       Assn.list pInX st.2.2.2.1, Assn.list pXToV st.2.2.2.2.1,
       Assn.block (pXToV + st.2.2.2.2.1.length) (d.tc.n - st.2.2.2.2.1.length),
       Assn.list pVToX st.2.2.2.2.2.1, Assn.block pScr (zetaCfgScrWords d.tc.ctx.cfg)]⟩ : SInv))
    (fun st => st.1)
    from (d.ordV.length, d.selIdx0.set root d.idxOut, d.lamIdx0, d.inX0, [], d.vToX0, 0)
    with ⟨i, selIdx, lamIdx, inX, xToV, vToX, u0⟩
  · rw [ZetaTracebackInv_def] at hinv
    rcases hinv with ⟨hi_le, hsellen, hlamlen, hroot_sel, hroot_eq, hdone_drop, hmark_i⟩
    have hi_pos : 0 < i := by wr_omega
    have hi1_lt : i - 1 < d.ordV.length := by wr_omega
    have hi1_map : i - 1 < (d.ordV.map d.tc.ctx.nid).length := by simp [hi1_lt]
    wr_set vi := d.ordV[i - 1]'hi1_lt
    have hvi_dp : vi ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref :=
      (hord.2.1 vi).mp (List.getElem_mem hi1_lt)
    have hvi_sel : SelValidAt d.tc selIdx vi := by
      cases hp : d.tc.ctx.AT.tree.parent vi with
      | none =>
        have hr_eq : vi = d.tc.ctx.AT.tree.root := d.tc.ctx.AT.tree.parent_eq_none_iff.mp hp
        rwa [hr_eq]
      | some p =>
        have hp_pref : p ∈ d.tc.ctx.Tpref := by
          rcases Finset.mem_union.mp hvi_dp with hpref | happ
          · exact d.tc.ctx.hpref vi hpref p hp
          · obtain ⟨_, p', hp'_pref, hp'_eq⟩ := (d.tc.ctx.AT.tree.mem_appendices_iff).mp happ
            rw [hp] at hp'_eq; cases hp'_eq; exact hp'_pref
        have hp_napp : p ∉ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref := fun h =>
          (d.tc.ctx.AT.tree.mem_appendices_iff.mp h).1 hp_pref
        have hp_mem : p ∈ d.ordV := (hord.2.1 p).mpr (Finset.mem_union_left _ hp_pref)
        obtain ⟨j, hj_lt, hp_eq⟩ := List.getElem_of_mem hp_mem
        have hvi_ch : vi ∈ d.tc.ctx.AT.tree.children p := (d.tc.ctx.AT.tree.mem_children_iff).mpr hp
        have hvi_in_take : vi ∈ d.ordV.take j :=
          hord.2.2 j hj_lt (hp_eq ▸ hp_napp) vi (hp_eq ▸ hvi_ch)
        obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hvi_in_take
        rw [List.length_take] at hr_lt
        have hr_lt_ord : r < d.ordV.length := by wr_omega
        rw [List.getElem_take] at hr_eq
        have hr_eq_i1 : r = i - 1 := (List.nodup_iff_injective_getElem.mp hord.1)
          (a₁ := ⟨r, hr_lt_ord⟩) (a₂ := ⟨i - 1, hi1_lt⟩) hr_eq |> congrArg Fin.val
        have hi_le_j : i ≤ j := by wr_omega
        have hp_in_drop : p ∈ d.ordV.drop i := by
          rw [← hp_eq]
          have hsub : j - i < (d.ordV.drop i).length := by rw [List.length_drop]; wr_omega
          have hget : (d.ordV.drop i)[j - i]'hsub = d.ordV[j]'hj_lt := by
            rw [List.getElem_drop]; congr 1; wr_omega
          rw [← hget]; exact List.getElem_mem hsub
        exact (hdone_drop p hp_in_drop).2.2.1 hp_napp vi hvi_ch
    have hpO_i1 : pOrder + (i - 1) < 2 ^ ws := by have := hpO_end (by wr_omega); wr_omega
    have hstep_split : (i : ℤ) * (stepC : ℤ) = ((i - 1 : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
      have : i = (i - 1) + 1 := by wr_omega
      conv_lhs => rw [this]
      push_cast; ring
    sep_step -- i := i - 1
    sep_step -- u := mem[pOrder + i]
    have hu_eq : u = d.tc.ctx.nid vi := by simp [hu, vi]
    subst u
    sep_step from (⟨d.tc, vi, selIdx, lamIdx, inX, xToV, vToX,
      traceVertsOfList d.tc lamIdx (d.ordV.drop i)⟩ : ZetaTraceStepIn V)
    have hdrop_eq : d.ordV.drop (i - 1) = vi :: d.ordV.drop i := by
      have : i = (i - 1) + 1 := by wr_omega
      conv_rhs => rw [this]
      exact List.drop_eq_getElem_cons hi1_lt
    have hvi_not_drop : vi ∉ d.ordV.drop i := by
      have hnd := hord.1.sublist (List.drop_sublist (i - 1) d.ordV)
      rw [hdrop_eq, List.nodup_cons] at hnd; exact hnd.1
    have hch_not_drop : ∀ ch ∈ d.tc.ctx.AT.tree.children vi,
        vi ∉ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref → ch ∉ d.ordV.drop i := by
      intro ch hch hvi_napp hmem_d
      have hch_take : ch ∈ d.ordV.take (i - 1) := hord.2.2 (i - 1) hi1_lt hvi_napp ch hch
      obtain ⟨r1, hr1, heq1⟩ := List.getElem_of_mem hch_take
      obtain ⟨r2, hr2, heq2⟩ := List.getElem_of_mem hmem_d
      rw [List.length_take] at hr1; rw [List.length_drop] at hr2
      have hr1_lt : r1 < i - 1 := (Nat.lt_min.mp hr1).1
      rw [List.getElem_take] at heq1; rw [List.getElem_drop] at heq2
      have hne_idx : (⟨r1, by wr_omega⟩ : Fin d.ordV.length) ≠ ⟨i + r2, by wr_omega⟩ := by
        intro h; have hv : r1 = i + r2 := congrArg Fin.val h; wr_omega
      exact hne_idx (List.nodup_iff_injective_getElem.mp hord.1 (heq1.trans heq2.symm))
    have hsel_pres_v : ∀ w : V, w ∉ d.tc.ctx.AT.tree.children vi ∨ vi ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref →
        selIdx'.getD (d.tc.ctx.nid w) 0 = selIdx.getD (d.tc.ctx.nid w) 0 := by assumption
    have hlam_pres_v : ∀ w : V, w ≠ vi →
        lamIdx'.getD (d.tc.ctx.nid w) 0 = lamIdx.getD (d.tc.ctx.nid w) 0 := by assumption
    have hsel_pres_drop : ∀ w ∈ d.ordV.drop i,
        selIdx'.getD (d.tc.ctx.nid w) 0 = selIdx.getD (d.tc.ctx.nid w) 0 := by
      intro w hw
      apply hsel_pres_v w
      by_cases happ : vi ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref
      · exact Or.inr happ
      · exact Or.inl fun hch => hch_not_drop w hch happ hw
    have hroot_not_ch : d.tc.ctx.AT.tree.root ∉ d.tc.ctx.AT.tree.children vi := fun h => by
      have hp := (d.tc.ctx.AT.tree.mem_children_iff).mp h
      rw [d.tc.ctx.AT.tree.parent_root] at hp; cases hp
    have hroot_sel_eq : selIdx'.getD root 0 = selIdx.getD root 0 :=
      hsel_pres_v d.tc.ctx.AT.tree.root (Or.inl hroot_not_ch)
    have hdone_next : ∀ w ∈ d.ordV.drop (i - 1), TraceStepDoneAt d.tc selIdx' lamIdx' w := by
      intro w hw
      rw [hdrop_eq, List.mem_cons] at hw
      rcases hw with rfl | hw_d
      · exact ‹TraceStepDoneAt d.tc selIdx' lamIdx' vi›
      · have hne_wv : w ≠ vi := fun h => hvi_not_drop (h ▸ hw_d)
        refine traceStepDoneAt_preserve (hsel_pres_drop w hw_d) (fun ch hch => ?_)
          (hlam_pres_v w hne_wv) (hdone_drop w hw_d)
        apply hsel_pres_v ch
        left; intro hch_vi
        have hp1 := (d.tc.ctx.AT.tree.mem_children_iff).mp hch
        have hp2 := (d.tc.ctx.AT.tree.mem_children_iff).mp hch_vi
        rw [hp1] at hp2; cases hp2; exact hne_wv rfl
    have hverts_eq : traceVertsOfList d.tc lamIdx (d.ordV.drop i) ∪ traceNodeVerts d.tc lamIdx' vi =
        traceVertsOfList d.tc lamIdx' (d.ordV.drop (i - 1)) := by
      rw [hdrop_eq, traceVertsOfList, Finset.union_comm]
      congr 1
      exact traceVertsOfList_congr d.tc fun w hw =>
        (hlam_pres_v w fun h => hvi_not_drop (h ▸ hw)).symm
    have hinv' : ZetaTracebackInv d (i - 1) selIdx' lamIdx' inX' xToV' vToX' := by
      rw [ZetaTracebackInv_def]
      refine ⟨by wr_omega, ‹selIdx'.length = _›, ‹lamIdx'.length = _›,
        by unfold SelValidAt; rw [hroot_sel_eq]; exact hroot_sel,
        by rw [hroot_sel_eq]; exact hroot_eq, hdone_next,
        by rwa [hverts_eq] at ‹MarkSetRep d.tc.n inX' xToV' vToX' _›⟩
    exact hinv'
  · rw [ZetaTracebackInv_def] at hinv
    rcases hinv with ⟨hi_le, hsellen, hlamlen, hroot_sel, hroot_eq, hdone_all, hmark_all⟩
    have hi_eq : i = 0 := by wr_omega
    subst hi_eq
    rw [List.drop_zero] at hdone_all hmark_all
    have htr_all : ∀ w ∈ dpNodes d.tc.ctx.AT.tree d.tc.ctx.Tpref,
        TraceChoiceAt d.tc.ctx.AT d.tc.ctx.Tpref d.tc.ctx.repMap
          (decodeSelEntry d.tc selIdx) (decodeLamEntry d.tc lamIdx) w :=
      fun w hw => (hdone_all w ((hord.2.1 w).mpr hw)).2.2.2
    have hlam_all : ∀ a ∈ d.tc.ctx.AT.tree.appendices d.tc.ctx.Tpref,
        lamIdx.getD (d.tc.ctx.nid a) 0 < (d.tc.qsOf a).length :=
      fun a ha => (hdone_all a ((hord.2.1 a).mpr (Finset.mem_union_right _ ha))).2.1 ha
    have hmark_final : MarkSetRep d.tc.n inX xToV vToX
        (lambdaVerts d.tc.ctx.AT d.tc.ctx.Tpref (decodeLamEntry d.tc lamIdx)) := by
      rwa [traceVertsOfList_eq_lambdaVerts d.tc lamIdx d.ordV hord.2.1] at hmark_all
    sep_step -- return nX

/-! ## Section 3: Composed Deterministic Module `zetaTraceMod` -/

/-- Parameter-free deterministic module for top-down `zetaDP` traceback (`zetaTraceback`). -/
def zetaTraceMod : Module String :=
  ⟨[
    ("zetaMarkUnique", fun _ => zetaMarkUnique),
    ("zetaCheckWQ", fun i => zetaCheckWQ (i "sliceEqual") (i "zetaFindBKState")),
    ("zetaTraceAppCheck", fun i => zetaTraceAppCheck (i "zetaEvalAppOne") (i "zetaCheckWQ")),
    ("zetaTraceApp", fun i => zetaTraceApp (i "zetaTraceAppCheck")),
    ("zetaTraceOneCheck", fun i => zetaTraceOneCheck (i "zetaEvalOneCand") (i "zetaCheckWQ")),
    ("zetaTraceOne", fun i => zetaTraceOne (i "zetaTraceOneCheck")),
    ("zetaTraceTwoCheck", fun i => zetaTraceTwoCheck (i "zetaEvalTwoCand") (i "zetaCheckWQ")),
    ("zetaTraceTwoInner", fun i => zetaTraceTwoInner (i "zetaTraceTwoCheck")),
    ("zetaTraceTwo", fun i => zetaTraceTwo (i "zetaTraceTwoInner")),
    ("zetaMarkClEntry", fun i => zetaMarkClEntry (i "zetaMarkUnique")),
    ("zetaTraceNodeAppCore", fun i => zetaTraceNodeAppCore (i "zetaTraceApp")),
    ("zetaTraceNodeAppCfg", fun i => zetaTraceNodeAppCfg (i "tdAdhesion") (i "zetaTraceNodeAppCore") (i "zetaMarkClEntry")),
    ("zetaTraceNodeOneCore", fun i => zetaTraceNodeOneCore (i "zetaTraceOne")),
    ("zetaTraceNodeOneCfg", fun i => zetaTraceNodeOneCfg (i "tdAdhesion") (i "zetaTraceNodeOneCore")),
    ("zetaTraceNodeTwoCore", fun i => zetaTraceNodeTwoCore (i "zetaTraceTwo")),
    ("zetaTraceNodeTwoCfg", fun i => zetaTraceNodeTwoCfg (i "tdAdhesion") (i "zetaTraceNodeTwoCore")),
    ("zetaTraceStepL", fun i => zetaTraceStepL (i "zetaTraceNodeOneCfg") (i "zetaTraceNodeTwoCfg")),
    ("zetaTraceStepNoL", fun i => zetaTraceStepNoL (i "zetaTraceNodeOneCfg")),
    ("zetaTraceStep", fun i => zetaTraceStep (i "zetaTraceNodeAppCfg") (i "zetaMarkUnique")
      (i "zetaTraceStepL") (i "zetaTraceStepNoL")),
    ("zetaTraceback", fun i => zetaTraceback (i "zetaTraceStep"))
  ]⟩

theorem zetaTraceMod_noRand : zetaTraceMod.NoRand := by
  unfold zetaTraceMod; wram_no_rand

/-- Uniform per-node cost function for `zetaTraceStep` (`O_{k,c,ℓ}(1)`). -/
def zetaTraceStepCost (tw W c ell capTab : ℕ) : ℕ :=
  let cChk := zetaEvalCost tw W ell + zetaCheckWQCost tw W ell
  (clMaxStates c ell + capTab * capTab + 1) * (cChk + 1) + clMaxVerts c ell + (ell + 1) + 1

lemma zetaTraceStepCost_pos (tw W c ell capTab : ℕ) : 1 ≤ zetaTraceStepCost tw W c ell capTab := by
  unfold zetaTraceStepCost; dsimp only; wr_omega

universe u

/-- The marking step `zetaMarkUnique` and the traceback `zetaTraceback` meet their specifications,
each with one constant independent of word size, program, placement, and vertex type `V`, given the
multiplicative constant `Ka` for `"tdAdhesion"`. -/
theorem zetaTraceMod_meetsO (Ka : ℕ) :
    ∃ Kmark Ktr : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx →
      typSeqMod.Placed prog idx →
      bkCoreMod.Placed prog idx →
      bkChecksMod.Placed prog idx →
      bkProjectMod.Placed prog idx →
      bkSetMod.Placed prog idx →
      bkTransMod.Placed prog idx →
      clCoreMod.Placed prog idx →
      zetaDPMod.Placed prog idx →
      zetaHelpersMod.Placed prog idx →
      zetaEvalMod.Placed prog idx →
      Meets ws prog (idx "tdAdhesion")
        ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Ka * (B + 1)) →
      zetaTraceMod.Placed prog idx →
      Meets ws prog (idx "zetaMarkUnique")
        ((zetaMarkUniqueSpec ws).withCost fun d _ => Kmark * (d.vs.length + 1)) ∧
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "zetaTraceback") ((zetaTracebackSpec (V := V) ws).withCost fun d _ =>
          Ktr * (d.ordV.length * zetaTraceStepCost d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c
            d.tc.ctx.cfg.ell d.tc.ctx.cfg.tabCap + 1))) := by
  obtain ⟨Kse, _, _, _, hbkcM⟩ := bkCoreMod_meets_unif
  obtain ⟨_, _, _, Kfb, hzhM⟩ := zetaHelpersMod_meets_unif
  obtain ⟨Kea, _, Ke1, Ke2, hzeM⟩ := zetaEvalMod_meets_unif
  let Kchk := Kse + Kfb + 80
  let Kemax := max Kea (max Ke1 Ke2)
  let Kstep := 6 * Ka + 2 * Kemax + 2 * Kchk + 1000
  refine ⟨80, Kstep + 400,
    fun {ws prog idx} ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze hKa hzt => ?_⟩
  have ⟨hKse, _, _, _⟩ := hbkcM (ws := ws) ha hbkc
  have ⟨_, _, _, hKfb⟩ := hzhM (ws := ws) ha ht hbkc hbkk hcl hz hzh
  have ⟨hKea, _, hKe1, hKe2⟩ :=
    hzeM (ws := ws) ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze
  have hmark0 := zetaMarkUnique_meets (ws := ws) (prog := prog)
    (hzt "zetaMarkUnique" (fun _ => zetaMarkUnique) (by simp [zetaTraceMod]))
  have hchkWQ0 := zetaCheckWQ_meets (ws := ws) (Kseq := Kse) (Kfind := Kfb)
    (hzt "zetaCheckWQ" (fun i => zetaCheckWQ (i "sliceEqual") (i "zetaFindBKState"))
      (by simp [zetaTraceMod]))
    hKse hKfb
  have hchkWQ : Meets ws prog (idx "zetaCheckWQ") ((zetaCheckWQSpec ws).withCost fun d _ =>
      if d.qsOut.length ≤ bkMaxStates d.tw d.W then Kchk * zetaCheckWQCost d.tw d.W d.ell
      else Kchk * zetaCheckWQCost d.tw d.W d.ell +
        d.qsOut.length * (Kchk * zetaCheckWQCost d.tw d.W d.ell)) :=
    hchkWQ0.withCost_mono fun d _ => by
      wr_set C := zetaCheckWQCost d.tw d.W d.ell
      have hC : 1 ≤ C := by unfold C zetaCheckWQCost; wr_omega
      have h1 : (d.ell + 1) * (d.ell + 1) + 1 ≤ C := by unfold C zetaCheckWQCost; wr_omega
      have h2 : bkMaxStates d.tw d.W * (zetaIsoCost d.tw d.W + 1) + 1 ≤ C := by
        unfold C zetaCheckWQCost; wr_omega
      have hm1 := Nat.mul_le_mul_left Kse h1
      split_ifs with hle
      · have h3 : d.qsOut.length * (zetaIsoCost d.tw d.W + 1) + 1 ≤ C :=
          le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1) h2
        have hm2 := Nat.mul_le_mul_left Kfb h3
        dsimp only [Kchk]; wr_nlinarith
      · have hbi : zetaIsoCost d.tw d.W + 1 ≤ C := by
          have hb1 : 1 ≤ bkMaxStates d.tw d.W := bkMaxStates_pos d.tw d.W
          have := Nat.mul_le_mul_right (zetaIsoCost d.tw d.W + 1) hb1
          wr_omega
        have h3 : d.qsOut.length * (zetaIsoCost d.tw d.W + 1) ≤ d.qsOut.length * C :=
          Nat.mul_le_mul_left _ hbi
        have hm2 := Nat.mul_le_mul_left Kfb h3
        have hKfb_le : Kfb ≤ Kchk := by wr_omega
        have h4 : Kfb * (d.qsOut.length * C) ≤ d.qsOut.length * (Kchk * C) := by
          have : Kfb * (d.qsOut.length * C) = d.qsOut.length * (Kfb * C) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right C hKfb_le)
        have hdist : Kfb * (d.qsOut.length * (zetaIsoCost d.tw d.W + 1) + 1) =
            Kfb * (d.qsOut.length * (zetaIsoCost d.tw d.W + 1)) + Kfb := by ring
        have hKfbC : Kfb ≤ Kfb * C := Nat.le_mul_of_pos_right Kfb hC
        have h80C : 80 ≤ 80 * C := Nat.le_mul_of_pos_right 80 hC
        dsimp only [Kchk] at h4 ⊢; wr_nlinarith
  have hchkApp0 := zetaTraceAppCheck_meets (ws := ws)
    (Teval := fun tw W ell => Kea * zetaEvalCost tw W ell)
    (Tchk := fun tw W ell => Kchk * zetaCheckWQCost tw W ell)
    (hzt "zetaTraceAppCheck" (fun i => zetaTraceAppCheck (i "zetaEvalAppOne") (i "zetaCheckWQ"))
      (by simp [zetaTraceMod]))
    hKea hchkWQ
  have htrApp0 := zetaTraceApp_meets (ws := ws)
    (TchkApp := fun tw W ell => Kea * zetaEvalCost tw W ell + Kchk * zetaCheckWQCost tw W ell + 120)
    (hzt "zetaTraceApp" (fun i => zetaTraceApp (i "zetaTraceAppCheck"))
      (by simp [zetaTraceMod]))
    hchkApp0
  have hchkOne0 := zetaTraceOneCheck_meets (ws := ws)
    (Teval := fun tw W ell => Ke1 * zetaEvalCost tw W ell)
    (Tchk := fun tw W ell => Kchk * zetaCheckWQCost tw W ell)
    (hzt "zetaTraceOneCheck" (fun i => zetaTraceOneCheck (i "zetaEvalOneCand") (i "zetaCheckWQ"))
      (by simp [zetaTraceMod]))
    hKe1 hchkWQ
  have htrOne0 := zetaTraceOne_meets (ws := ws)
    (TchkOne := fun tw W ell => Ke1 * zetaEvalCost tw W ell + Kchk * zetaCheckWQCost tw W ell + 120)
    (hzt "zetaTraceOne" (fun i => zetaTraceOne (i "zetaTraceOneCheck"))
      (by simp [zetaTraceMod]))
    hchkOne0
  have hchkTwo0 := zetaTraceTwoCheck_meets (ws := ws)
    (Teval := fun tw W ell => Ke2 * zetaEvalCost tw W ell)
    (Tchk := fun tw W ell => Kchk * zetaCheckWQCost tw W ell)
    (hzt "zetaTraceTwoCheck" (fun i => zetaTraceTwoCheck (i "zetaEvalTwoCand") (i "zetaCheckWQ"))
      (by simp [zetaTraceMod]))
    hKe2 hchkWQ
  have htrTwoIn0 := zetaTraceTwoInner_meets (ws := ws)
    (TchkTwo := fun tw W ell => Ke2 * zetaEvalCost tw W ell + Kchk * zetaCheckWQCost tw W ell + 120)
    (hzt "zetaTraceTwoInner" (fun i => zetaTraceTwoInner (i "zetaTraceTwoCheck"))
      (by simp [zetaTraceMod]))
    hchkTwo0
  have htrTwo0 := zetaTraceTwo_meets (ws := ws)
    (Tinner := fun tw W ell capTab =>
      capTab * (Ke2 * zetaEvalCost tw W ell + Kchk * zetaCheckWQCost tw W ell + 120 + 80) + 120)
    (hzt "zetaTraceTwo" (fun i => zetaTraceTwo (i "zetaTraceTwoInner"))
      (by simp [zetaTraceMod]))
    htrTwoIn0
  have hmarkCl0 := zetaMarkClEntry_meets (ws := ws)
    (Tmark := fun k => 80 * k + 60)
    (hzt "zetaMarkClEntry" (fun i => zetaMarkClEntry (i "zetaMarkUnique"))
      (by simp [zetaTraceMod]))
    (hmark0.withCost_mono fun d _ => by wr_omega) (fun _ _ h => by wr_omega)
  have hnaCore0 := zetaTraceNodeAppCore_meets (ws := ws)
    (TtrApp := fun tw W c ell => clMaxStates c ell *
      (Kea * zetaEvalCost tw W ell + Kchk * zetaCheckWQCost tw W ell + 120 + 80) + 100)
    (hzt "zetaTraceNodeAppCore" (fun i => zetaTraceNodeAppCore (i "zetaTraceApp"))
      (by simp [zetaTraceMod]))
    htrApp0
  have hna : Meets ws prog (idx "zetaTraceNodeAppCfg")
      ((zetaTraceNodeAppSpec ws).withCost fun d _ =>
      Kstep * zetaTraceStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaTraceNodeAppCfg_meets (Tadh := fun B => Ka * (B + 1))
      (TmarkCl := fun c ell => 80 * clMaxVerts c ell + 60 + 80)
      (hzt "zetaTraceNodeAppCfg" (fun i => zetaTraceNodeAppCfg (i "tdAdhesion")
          (i "zetaTraceNodeAppCore") (i "zetaMarkClEntry"))
        (by simp [zetaTraceMod]))
      hKa hnaCore0 hmarkCl0).withCost_mono fun d _ => by
      wr_set S := zetaTraceStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
      wr_set cChk := zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
        zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell
      have hS_pos : 1 ≤ S := zetaTraceStepCost_pos _ _ _ _ _
      have hB_le : d.cfg.ell + 1 + 1 ≤ 2 * S := by unfold S zetaTraceStepCost; dsimp only; wr_omega
      have hM_le : clMaxVerts d.cfg.c d.cfg.ell ≤ S := by
        unfold S zetaTraceStepCost; dsimp only; wr_omega
      have hcl_le : clMaxStates d.cfg.c d.cfg.ell * (cChk + 1) ≤ S := by
        unfold S zetaTraceStepCost; dsimp only
        have := Nat.mul_le_mul_right (cChk + 1) (show clMaxStates d.cfg.c d.cfg.ell ≤
          clMaxStates d.cfg.c d.cfg.ell + d.cfg.tabCap * d.cfg.tabCap + 1 by wr_omega)
        dsimp only [cChk] at this ⊢; wr_omega
      have hKea_le : Kea ≤ Kemax := le_max_left _ _
      have h1 : Kea * zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
          Kchk * zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell + 120 + 80 ≤
          (Kemax + Kchk + 200) * (cChk + 1) := by
        have ha := Nat.mul_le_mul_right (zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell) hKea_le
        dsimp only [cChk]; wr_nlinarith
      have h2 := Nat.mul_le_mul_left (clMaxStates d.cfg.c d.cfg.ell) h1
      have h3 : clMaxStates d.cfg.c d.cfg.ell * ((Kemax + Kchk + 200) * (cChk + 1)) =
          (Kemax + Kchk + 200) * (clMaxStates d.cfg.c d.cfg.ell * (cChk + 1)) := by ring
      have h4 := Nat.mul_le_mul_left (Kemax + Kchk + 200) hcl_le
      have h5 := Nat.mul_le_mul_left Ka hB_le
      dsimp only [Kstep]; wr_nlinarith
  have hnoCore0 := zetaTraceNodeOneCore_meets (ws := ws)
    (TtrOne := fun tw W ell capTab =>
      capTab * (Ke1 * zetaEvalCost tw W ell + Kchk * zetaCheckWQCost tw W ell + 120 + 80) + 100)
    (hzt "zetaTraceNodeOneCore" (fun i => zetaTraceNodeOneCore (i "zetaTraceOne"))
      (by simp [zetaTraceMod]))
    htrOne0
  have hno : Meets ws prog (idx "zetaTraceNodeOneCfg")
      ((zetaTraceNodeOneSpec ws).withCost fun d _ =>
      Kstep * zetaTraceStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaTraceNodeOneCfg_meets (Tadh := fun B => Ka * (B + 1))
      (hzt "zetaTraceNodeOneCfg"
          (fun i => zetaTraceNodeOneCfg (i "tdAdhesion") (i "zetaTraceNodeOneCore"))
        (by simp [zetaTraceMod]))
      hKa hnoCore0).withCost_mono fun d _ => by
      wr_set S := zetaTraceStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
      wr_set cChk := zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
        zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell
      have hS_pos : 1 ≤ S := zetaTraceStepCost_pos _ _ _ _ _
      have hB_le : d.cfg.ell + 1 + 1 ≤ 2 * S := by unfold S zetaTraceStepCost; dsimp only; wr_omega
      have hcap_le : d.cfg.tabCap ≤ d.cfg.tabCap * d.cfg.tabCap := Nat.le_mul_self _
      have htab_le : d.cfg.tabCap * (cChk + 1) ≤ S := by
        unfold S zetaTraceStepCost; dsimp only
        have := Nat.mul_le_mul_right (cChk + 1) (show d.cfg.tabCap ≤
          clMaxStates d.cfg.c d.cfg.ell + d.cfg.tabCap * d.cfg.tabCap + 1 by wr_omega)
        dsimp only [cChk] at this ⊢; wr_omega
      have hKe1_le : Ke1 ≤ Kemax := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 : Ke1 * zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
          Kchk * zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell + 120 + 80 ≤
          (Kemax + Kchk + 200) * (cChk + 1) := by
        have ha := Nat.mul_le_mul_right (zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell) hKe1_le
        dsimp only [cChk]; wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.cfg.tabCap h1
      have h3 : d.cfg.tabCap * ((Kemax + Kchk + 200) * (cChk + 1)) =
          (Kemax + Kchk + 200) * (d.cfg.tabCap * (cChk + 1)) := by ring
      have h4 := Nat.mul_le_mul_left (Kemax + Kchk + 200) htab_le
      have h5 := Nat.mul_le_mul_left Ka hB_le
      dsimp only [Kstep]; wr_nlinarith
  have hntCore0 := zetaTraceNodeTwoCore_meets (ws := ws)
    (TtrTwo := fun tw W ell capTab => capTab * (capTab * (Ke2 * zetaEvalCost tw W ell +
      Kchk * zetaCheckWQCost tw W ell + 120 + 80) + 120 + 100) + 120)
    (hzt "zetaTraceNodeTwoCore" (fun i => zetaTraceNodeTwoCore (i "zetaTraceTwo"))
      (by simp [zetaTraceMod]))
    htrTwo0
  have hnt : Meets ws prog (idx "zetaTraceNodeTwoCfg")
      ((zetaTraceNodeTwoSpec ws).withCost fun d _ =>
      Kstep * zetaTraceStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaTraceNodeTwoCfg_meets (Tadh := fun B => Ka * (B + 1))
      (hzt "zetaTraceNodeTwoCfg"
          (fun i => zetaTraceNodeTwoCfg (i "tdAdhesion") (i "zetaTraceNodeTwoCore"))
        (by simp [zetaTraceMod]))
      hKa hntCore0).withCost_mono fun d _ => by
      wr_set S := zetaTraceStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
      wr_set cChk := zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
        zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell
      have hS_pos : 1 ≤ S := zetaTraceStepCost_pos _ _ _ _ _
      have hB_le : d.cfg.ell + 1 + 1 ≤ 2 * S := by unfold S zetaTraceStepCost; dsimp only; wr_omega
      have hcap_le : d.cfg.tabCap ≤ d.cfg.tabCap * d.cfg.tabCap := Nat.le_mul_self _
      have htab2_le : (d.cfg.tabCap * d.cfg.tabCap) * (cChk + 1) ≤ S := by
        unfold S zetaTraceStepCost; dsimp only
        have := Nat.mul_le_mul_right (cChk + 1) (show d.cfg.tabCap * d.cfg.tabCap ≤
          clMaxStates d.cfg.c d.cfg.ell + d.cfg.tabCap * d.cfg.tabCap + 1 by wr_omega)
        dsimp only [cChk] at this ⊢; wr_omega
      have hKe2_le : Ke2 ≤ Kemax := le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : Ke2 * zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
          Kchk * zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell + 120 + 80 ≤
          (Kemax + Kchk + 200) * (cChk + 1) := by
        have ha := Nat.mul_le_mul_right (zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell) hKe2_le
        dsimp only [cChk]; wr_nlinarith
      have h2 := Nat.mul_le_mul_left d.cfg.tabCap h1
      have h3 : d.cfg.tabCap * (d.cfg.tabCap * ((Kemax + Kchk + 200) * (cChk + 1)) + 220) ≤
          (Kemax + Kchk + 420) * ((d.cfg.tabCap * d.cfg.tabCap) * (cChk + 1)) := by
        have h220 : d.cfg.tabCap * 220 ≤ 220 * ((d.cfg.tabCap * d.cfg.tabCap) * (cChk + 1)) := by
          have : d.cfg.tabCap ≤ (d.cfg.tabCap * d.cfg.tabCap) * (cChk + 1) :=
            le_trans hcap_le (Nat.le_mul_of_pos_right _ (by wr_omega))
          wr_omega
        have heq : d.cfg.tabCap * (d.cfg.tabCap * ((Kemax + Kchk + 200) * (cChk + 1))) =
            (Kemax + Kchk + 200) * ((d.cfg.tabCap * d.cfg.tabCap) * (cChk + 1)) := by ring
        wr_nlinarith
      have h4 := Nat.mul_le_mul_left (Kemax + Kchk + 420) htab2_le
      have h5 := Nat.mul_le_mul_left Ka hB_le
      have h2' := Nat.mul_le_mul_left d.cfg.tabCap
        (Nat.add_le_add_right (Nat.add_le_add_right h2 120) 100)
      have h3' : d.cfg.tabCap * (d.cfg.tabCap * ((Kemax + Kchk + 200) * (cChk + 1)) + 120 + 100) ≤
          (Kemax + Kchk + 420) * ((d.cfg.tabCap * d.cfg.tabCap) * (cChk + 1)) := by
        simpa [Nat.add_assoc] using h3
      have h4' : d.cfg.tabCap * (d.cfg.tabCap * (Ke2 * zetaEvalCost d.cfg.tw d.cfg.W d.cfg.ell +
          Kchk * zetaCheckWQCost d.cfg.tw d.cfg.W d.cfg.ell + 120 + 80) + 120 + 100) ≤
          (Kemax + Kchk + 420) * S := le_trans (le_trans h2' h3') h4
      dsimp only [Kstep]; wr_nlinarith
  -- The constant is now fixed. The rest holds for every `V`.
  refine ⟨hmark0.withCost_mono fun d _ => by wr_omega, fun V _ _ => ?_⟩
  have htsL := zetaTraceStepL_meets (V := V)
    (Tstep := fun tw W c ell capTab => Kstep * zetaTraceStepCost tw W c ell capTab)
    (hzt "zetaTraceStepL"
      (fun i => zetaTraceStepL (i "zetaTraceNodeOneCfg") (i "zetaTraceNodeTwoCfg"))
      (by simp [zetaTraceMod]))
    hno hnt
  have htsNoL := zetaTraceStepNoL_meets (V := V)
    (Tstep := fun tw W c ell capTab => Kstep * zetaTraceStepCost tw W c ell capTab)
    (hzt "zetaTraceStepNoL" (fun i => zetaTraceStepNoL (i "zetaTraceNodeOneCfg"))
      (by simp [zetaTraceMod]))
    hno
  have hts := zetaTraceStep_meets (V := V)
    (Tstep := fun tw W c ell capTab => Kstep * zetaTraceStepCost tw W c ell capTab)
    (Tmark := fun k => 80 * k + 60)
    (hzt "zetaTraceStep" (fun i => zetaTraceStep (i "zetaTraceNodeAppCfg") (i "zetaMarkUnique")
      (i "zetaTraceStepL") (i "zetaTraceStepNoL"))
      (by simp [zetaTraceMod]))
    hna (hmark0.withCost_mono fun d _ => by wr_omega) (fun _ _ h => by wr_omega) htsL htsNoL
  have htb := zetaTraceback_meets (V := V)
    (Tstep := fun tw W c ell capTab =>
      Kstep * zetaTraceStepCost tw W c ell capTab + (80 * (ell + 1) + 60) + 160)
    (hzt "zetaTraceback" (fun i => zetaTraceback (i "zetaTraceStep"))
      (by simp [zetaTraceMod]))
    (hts.withCost_mono fun d _ => by wr_omega)
  refine htb.withCost_mono fun d _ => ?_
  wr_set S := zetaTraceStepCost d.tc.ctx.cfg.tw d.tc.ctx.cfg.W d.tc.ctx.cfg.c d.tc.ctx.cfg.ell
    d.tc.ctx.cfg.tabCap
  have hS : 1 ≤ S := zetaTraceStepCost_pos _ _ _ _ _
  have hB_le : d.tc.ctx.cfg.ell + 1 ≤ S := by unfold S zetaTraceStepCost; dsimp only; wr_omega
  have h1 : Kstep * S + (80 * (d.tc.ctx.cfg.ell + 1) + 60) + 160 + 70 ≤ (Kstep + 370) * S := by
    wr_nlinarith
  have h2 := Nat.mul_le_mul_left d.ordV.length h1
  have h3 : d.ordV.length * ((Kstep + 370) * S) = (Kstep + 370) * (d.ordV.length * S) := by ring
  wr_nlinarith

end ZetaTraceDriver

end MinorDecomp.Dyn
