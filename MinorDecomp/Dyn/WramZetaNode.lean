module

public import MinorDecomp.Dyn.WramZetaNode1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Dyn.WramDynOpsUnifZeta
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete Per-Node `zetaDP` Dispatcher and Full Tree-DP Driver (`WramZetaNode`)

Implements and verifies `zetaNodeStep`, `zetaDPOnTD`, and the composed deterministic module
`zetaNodeMod` (`[Dyn2023, Lemma 4.23, Step 1]`):

* Reads TD arrays (`pPar`, `pLeft`, `pRight`, `pBagLen`, `pBag`, `pEdges`, `pDep`, `pClState`,
  `pIsApp`) **in place** via the 22-word parameter block `pCfg` so running time is
  `O_{k,c,ℓ}(|T_pref| + 1)`, independent of total TD capacity `cap`.
* Populates `pTabs[u]` and `pLens[u]` for every `u ∈ dpNodes AT.tree Tpref` with exact
  `ZetaTableRep` of `zetaDPIso c k ℓ AT hbin Tpref repMap v`.
* Runs `zetaFindRoot` on `root` and bridges the returned index directly to `zetaDP_root_spec`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ZetaNodeDriver

/-- Handles the `l < cap` branch of `zetaNodeStep` (`twoP` if `r < cap`, else `oneP`). -/
wram_def zetaNodeStepL (oneP twoP : ℕ) (pCfg, pTabs, pLens, pScr, u, l, r, cap) {
  if r < cap {
    _r := twoP(pCfg, pTabs, pLens, pScr, u, l, r)
    return 0
  } else {
    _r := oneP(pCfg, pTabs, pLens, pScr, u, l)
    return 0
  }
}

/-- Handles the `¬ l < cap` branch of `zetaNodeStep` (`oneP` if `r < cap`, else `leafP`). -/
wram_def zetaNodeStepNoL (leafP oneP : ℕ) (pCfg, pTabs, pLens, pScr, u, r, cap) {
  if r < cap {
    _r := oneP(pCfg, pTabs, pLens, pScr, u, r)
    return 0
  } else {
    _r := leafP(pCfg, pTabs, pLens, pScr, u)
    return 0
  }
}

/-- Dispatches one node `u ∈ dpNodes AT.tree Tpref` to `zetaNodeAppCfg`, `zetaNodeLeafCfg`,
`zetaNodeOneCfg`, or `zetaNodeTwoCfg` based on `isApp[u]`, `left[u]`, and `right[u]`. -/
wram_def zetaNodeStep (appP stepLP stepNoLP : ℕ) (pCfg, pTabs, pLens, pScr, u) {
  cap := mem[pCfg + 4]
  pLeft := mem[pCfg + 14]
  pRight := mem[pCfg + 15]
  pIsApp := mem[pCfg + 21]
  ia := mem[pIsApp + u]
  if ia == 1 {
    _r := appP(pCfg, pTabs, pLens, pScr, u)
    return 0
  } else {
    l := mem[pLeft + u]
    r := mem[pRight + u]
    if l < cap {
      _r := stepLP(pCfg, pTabs, pLens, pScr, u, l, r, cap)
      return 0
    } else {
      _r := stepNoLP(pCfg, pTabs, pLens, pScr, u, r, cap)
      return 0
    }
  }
}

/-- Bottom-up `zetaDP` driver over `pOrder[0..k)` in-place on `FlatTD`, followed by
`zetaFindRoot` on `root`'s table (`O_{k,c,ℓ}(|T_pref| + 1)`). -/
wram_def zetaDPOnTD (nodeStepP findRootP : ℕ) (pCfg, pOrder, ordLen, root, pTabs, pLens, pScr) {
  i := 0
  while i < ordLen {
    u := mem[pOrder + i]
    _r := nodeStepP(pCfg, pTabs, pLens, pScr, u)
    i := i + 1
  }
  tabCap := mem[pCfg + 5]
  Z := mem[pCfg + 6]
  qOff := mem[pCfg + 7]
  rLen := mem[pLens + root]
  pRootTab := pTabs + root * (tabCap * Z)
  idx := findRootP(pRootTab, rLen, Z, qOff)
  return idx
}

/-- Read-only flat TD context shared across all nodes during a single `zetaDPOnTD` run
(and reused by `zetaTraceback`). -/
structure ZetaTDCtx (V : Type*) [Fintype V] [DecidableEq V] where
  c : ℕ
  k : ℕ
  ell : ℕ
  G : SimpleGraph ℕ
  VG : Finset ℕ
  AT : AnnotatedTD V
  hAT : AT.IsAnnotatedTD G VG
  hbin : AT.tree.IsBinary
  hW : AT.WidthAtMost ell
  Tpref : Finset V
  hpref : AT.tree.IsPrefix Tpref
  hne : Tpref.Nonempty
  repMap : V → ClosureState
  nid : V → ℕ
  cfg : ZetaCfg
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  depList : List ℕ
  clStateFlat : List ℕ
  isAppList : List ℕ
  maxS : ℕ
  maxD : ℕ

/-- In-place representation predicate for a read-only `ZetaTDCtx` on `dpNodes AT.tree Tpref`. -/
def ZetaTDCtx.Valid {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) (ctx : ZetaTDCtx V) : Prop :=
  let B := ctx.ell + 1
  ctx.cfg.DimsValid ∧
  ctx.cfg.tw = 2 * ctx.k + 1 ∧
  ctx.cfg.W = ctx.c + ctx.ell ∧
  ctx.cfg.c = ctx.c ∧
  ctx.cfg.ell = ctx.ell ∧
  Function.Injective ctx.nid ∧
  (∀ v : V, ctx.nid v < ctx.cfg.cap) ∧
  ctx.parList.length = ctx.cfg.cap ∧
  ctx.leftList.length = ctx.cfg.cap ∧
  ctx.rightList.length = ctx.cfg.cap ∧
  ctx.blList.length = ctx.cfg.cap ∧
  ctx.bagFlat.length = ctx.cfg.cap * B ∧
  ctx.edgesFlat.length = ctx.cfg.cap * (B * B) ∧
  ctx.depList.length = ctx.cfg.cap ∧
  ctx.clStateFlat.length = ctx.cfg.cap * ctx.cfg.clRowW ∧
  ctx.isAppList.length = ctx.cfg.cap ∧
  (∀ v : V, ctx.parList.getD (ctx.nid v) ctx.cfg.cap =
    match ctx.AT.tree.parent v with | none => ctx.cfg.cap | some p => ctx.nid p) ∧
  (∀ v : V,
    let l := ctx.leftList.getD (ctx.nid v) ctx.cfg.cap
    let r := ctx.rightList.getD (ctx.nid v) ctx.cfg.cap
    l ≤ ctx.cfg.cap ∧ r ≤ ctx.cfg.cap ∧
    (l < ctx.cfg.cap → r < ctx.cfg.cap → l ≠ r) ∧
    (ctx.AT.tree.children v = ∅ → l = ctx.cfg.cap ∧ r = ctx.cfg.cap) ∧
    (∀ y : V, ctx.AT.tree.children v = {y} →
      (l = ctx.nid y ∧ r = ctx.cfg.cap) ∨ (l = ctx.cfg.cap ∧ r = ctx.nid y)) ∧
    (∀ y z : V, y ≠ z → ctx.AT.tree.children v = {y, z} →
      (l = ctx.nid y ∧ r = ctx.nid z) ∨ (l = ctx.nid z ∧ r = ctx.nid y))) ∧
  (∀ v : V, ctx.blList.getD (ctx.nid v) 0 = (ctx.AT.bag v).card ∧
    flatRow ctx.bagFlat B (ctx.nid v) = encodeBagRow B (ctx.AT.bag v) ∧
    flatRow ctx.edgesFlat (B * B) (ctx.nid v) = encodeClAdj B ⟨ctx.AT.bag v, ctx.AT.edges v⟩ ∧
    (⟨ctx.AT.bag v, ctx.AT.edges v⟩ : FinGraph).IsCanonical) ∧
  (∀ v ∈ dpNodes ctx.AT.tree ctx.Tpref, ctx.depList.getD (ctx.nid v) 0 = ctx.AT.tree.depth v) ∧
  (∀ a ∈ ctx.AT.tree.appendices ctx.Tpref,
    clStateRowRep ctx.c ctx.ell (ctx.AT.adhesion a) (ctx.repMap a)
      (flatRow ctx.clStateFlat ctx.cfg.clRowW (ctx.nid a)) ∧
    ∀ p ∈ ctx.repMap a, p.1 + ctx.AT.tree.depth a * (p.2.verts.card - (ctx.AT.adhesion a).card) < 2 ^ ws) ∧
  (∀ v ∈ dpNodes ctx.AT.tree ctx.Tpref,
    ctx.isAppList.getD (ctx.nid v) 0 = if v ∈ ctx.AT.tree.appendices ctx.Tpref then 1 else 0) ∧
  (∀ v ∈ dpNodes ctx.AT.tree ctx.Tpref, ∀ q W' s d',
    zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap v q W' = dpVal s d' →
      s ≤ ctx.maxS ∧ d' ≤ ctx.maxD) ∧
  2 * ctx.maxS < 2 ^ ws ∧ 2 * ctx.maxD / (ctx.cfg.cap + 1) < 2 ^ ws ∧
  ctx.cfg.cap * (ctx.cfg.tabCap * ctx.cfg.Z) + ctx.cfg.cap * ctx.cfg.clRowW + ctx.cfg.cap * (B * B) +
    zetaCfgScrWords ctx.cfg + (ctx.c + ctx.ell + 1) * (ctx.c + ctx.ell + 1) + 512 < 2 ^ ws

/-- Separation-logic heap of the 9 read-only TD arrays + 22-word `pCfg`. -/
def ZetaTDCtx.heap {V : Type*} [Fintype V] [DecidableEq V] (pCfg : ℕ) (ctx : ZetaTDCtx V) : Assn :=
  Assn.list pCfg (encodeZetaCfg ctx.cfg) *
  Assn.list ctx.cfg.pPar ctx.parList *
  Assn.list ctx.cfg.pLeft ctx.leftList *
  Assn.list ctx.cfg.pRight ctx.rightList *
  Assn.list ctx.cfg.pBagLen ctx.blList *
  Assn.list ctx.cfg.pBag ctx.bagFlat *
  Assn.list ctx.cfg.pEdges ctx.edgesFlat *
  Assn.list ctx.cfg.pDep ctx.depList *
  Assn.list ctx.cfg.pClState ctx.clStateFlat *
  Assn.list ctx.cfg.pIsApp ctx.isAppList

/-- Node `v`'s flat DP table in `(tabs, lens)` faithfully represents `zetaDPIso ... v`. -/
def ZetaNodeDone {V : Type*} [Fintype V] [DecidableEq V]
    (ctx : ZetaTDCtx V) (tabs lens : List ℕ) (v : V) : Prop :=
  ∃ es : List (ZetaEntry (2 * ctx.k + 1) (ctx.c + ctx.ell)),
    let Z := zetaEntryWords (2 * ctx.k + 1) (ctx.c + ctx.ell) ctx.ell
    lens.getD (ctx.nid v) 0 = es.length ∧
    es.length ≤ ctx.cfg.tabCap ∧
    (flatRow tabs (ctx.cfg.tabCap * Z) (ctx.nid v)).take (es.length * Z) =
      encodeZetaTable (ctx.cfg.cap + 1) (2 * ctx.k + 1) (ctx.c + ctx.ell) ctx.ell
          (ctx.AT.adhesion v) es ∧
    ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion v) es
      (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap v)

/-- Input bundle for `zetaNodeStepConcreteSpec`. -/
structure ZetaNodeStepConcreteIn (V : Type*) [Fintype V] [DecidableEq V] where
  ctx : ZetaTDCtx V
  v : V
  tabsFlat : List ℕ
  lens : List ℕ

noncomputable def zetaNodeStepConcreteSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaNodeStepConcreteIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.ctx.nid d.v] ∧
        d.ctx.Valid ws ∧
        d.v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref ∧
        d.tabsFlat.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        d.lens.length = d.ctx.cfg.cap ∧
        (d.v ∉ d.ctx.AT.tree.appendices d.ctx.Tpref →
          ∀ ch ∈ d.ctx.AT.tree.children d.v, ZetaNodeDone d.ctx d.tabsFlat d.lens ch)⌝ *
      d.ctx.heap pCfg *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ) (tabs' : List ℕ) (lens' : List ℕ),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.ctx.nid d.v] ∧
        tabs'.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        lens'.length = d.ctx.cfg.cap ∧
        ZetaNodeDone d.ctx tabs' lens' d.v ∧
        (∀ w : V, w ≠ d.v →
          flatRow tabs' (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid w) ∧
          lens'.getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0)⌝ *
      d.ctx.heap pCfg *
      Assn.list pTabs tabs' *
      Assn.list pLens lens' *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)

private lemma isBinary_children_cases {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} (hbin : T.IsBinary) (v : V) :
    T.children v = ∅ ∨ (∃ y : V, T.children v = {y}) ∨
      (∃ y z : V, y ≠ z ∧ T.children v = {y, z}) := by
  have hle : (T.children v).card ≤ 2 := hbin v
  rcases Nat.lt_or_eq_of_le hle with hlt | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
    · right; left; exact Finset.card_eq_one.mp h1
  · right; right; exact Finset.card_eq_two.mp h2

private lemma zetaNodeDone_preserve {V : Type*} [Fintype V] [DecidableEq V]
    {ctx : ZetaTDCtx V} {tabs tabs' lens lens' : List ℕ} {w : V}
    (hZeq : ctx.cfg.Z = zetaEntryWords ctx.cfg.tw ctx.cfg.W ctx.cfg.ell)
    (htw : ctx.cfg.tw = 2 * ctx.k + 1) (hW : ctx.cfg.W = ctx.c + ctx.ell) (hell : ctx.cfg.ell = ctx.ell)
    (hrow : flatRow tabs' (ctx.cfg.tabCap * ctx.cfg.Z) (ctx.nid w) =
      flatRow tabs (ctx.cfg.tabCap * ctx.cfg.Z) (ctx.nid w))
    (hlen : lens'.getD (ctx.nid w) 0 = lens.getD (ctx.nid w) 0)
    (hd : ZetaNodeDone ctx tabs lens w) :
    ZetaNodeDone ctx tabs' lens' w := by
  rcases hd with ⟨es, h1, h2, h3, h4⟩
  refine ⟨es, by rwa [hlen], h2, ?_, h4⟩
  rw [hZeq, htw, hW, hell] at hrow
  rwa [hrow]

private lemma zetaNodeDone_of_app_post {V : Type*} [Fintype V] [DecidableEq V]
    {ctx : ZetaTDCtx V} {v : V} {tabsFlat lens rowU : List ℕ}
    {tw0 W0 c0 ell0 Z0 : ℕ}
    (htw : tw0 = 2 * ctx.k + 1) (hW : W0 = ctx.c + ctx.ell) (hc : c0 = ctx.c) (hell : ell0 = ctx.ell)
    (hZeq : Z0 = zetaEntryWords tw0 W0 ell0)
    {es : List (ZetaEntry tw0 W0)} {qs : List (ℕ × FinGraph)} {X : Finset ℕ}
    (hu : ctx.nid v < ctx.cfg.cap) (htablen : tabsFlat.length = ctx.cfg.cap * (ctx.cfg.tabCap * Z0))
    (hlenslen : lens.length = ctx.cfg.cap)
    (hrowU_len : rowU.length = ctx.cfg.tabCap * Z0) (hes_cap : es.length ≤ ctx.cfg.tabCap)
    (hrowU_take : rowU.take (es.length * Z0) = encodeZetaTable (ctx.cfg.cap + 1) tw0 W0 ell0 X es)
    (hqs_rep : ClStateRep c0 ell0 X qs (ctx.repMap v))
    (hrep_es : ZetaTableRep tw0 W0 X es (zetaStepAppFn tw0 W0 (ctx.depList.getD (ctx.nid v) 0) X qs qs.length))
    (hX_eq : X = ctx.AT.adhesion v) (hdep_eq : ctx.depList.getD (ctx.nid v) 0 = ctx.AT.tree.depth v)
    (hv_app : v ∈ ctx.AT.tree.appendices ctx.Tpref) :
    ZetaNodeDone ctx (flatSetRow tabsFlat (ctx.cfg.tabCap * Z0) (ctx.nid v) rowU)
      (lens.set (ctx.nid v) es.length) v := by
  subst htw; subst hW; subst hc; subst hell; subst hZeq; subst hX_eq
  refine ⟨es, ?_, hes_cap, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; wr_omega), List.getElem_set_self]
  · rw [flatRow_flatSetRow_self htablen hrowU_len hu]; exact hrowU_take
  · rw [hdep_eq] at hrep_es
    rwa [zetaStepAppFn_eq_zetaDPIso hv_app hqs_rep] at hrep_es

private lemma zetaNodeDone_of_leaf_post {V : Type*} [Fintype V] [DecidableEq V]
    {ctx : ZetaTDCtx V} {v : V} {tabsFlat lens rowU : List ℕ}
    {tw0 W0 ell0 Z0 : ℕ}
    (htw : tw0 = 2 * ctx.k + 1) (hW : W0 = ctx.c + ctx.ell) (hell : ell0 = ctx.ell)
    (hZeq : Z0 = zetaEntryWords tw0 W0 ell0)
    {es : List (ZetaEntry tw0 W0)} {X : Finset ℕ}
    (hu : ctx.nid v < ctx.cfg.cap) (htablen : tabsFlat.length = ctx.cfg.cap * (ctx.cfg.tabCap * Z0))
    (hlenslen : lens.length = ctx.cfg.cap)
    (hrowU_len : rowU.length = ctx.cfg.tabCap * Z0) (hes_cap : es.length ≤ ctx.cfg.tabCap)
    (hrowU_take : rowU.take (es.length * Z0) = encodeZetaTable (ctx.cfg.cap + 1) tw0 W0 ell0 X es)
    (hrep_leaf : ∀ hX : X ⊆ ctx.AT.bag v,
      ZetaTableRep tw0 W0 X es (zetaStepLeafFn tw0 W0 ⟨ctx.AT.bag v, ctx.AT.edges v⟩ X hX))
    (hX_eq : X = ctx.AT.adhesion v)
    (hv_napp : v ∉ ctx.AT.tree.appendices ctx.Tpref) (hc0 : ctx.AT.tree.children v = ∅) :
    ZetaNodeDone ctx (flatSetRow tabsFlat (ctx.cfg.tabCap * Z0) (ctx.nid v) rowU)
      (lens.set (ctx.nid v) es.length) v := by
  subst htw; subst hW; subst hell; subst hZeq; subst hX_eq
  have hXsub : ctx.AT.adhesion v ⊆ ctx.AT.bag v := ctx.AT.adhesion_subset_bag v
  refine ⟨es, ?_, hes_cap, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; wr_omega), List.getElem_set_self]
  · rw [flatRow_flatSetRow_self htablen hrowU_len hu]; exact hrowU_take
  · have hrep_es := hrep_leaf hXsub
    rwa [zetaStepLeafFn_eq_zetaDPIso ctx.hAT hv_napp hc0] at hrep_es

private lemma zetaNodeDone_to_cfg_entries {V : Type*} [Fintype V] [DecidableEq V]
    {ctx : ZetaTDCtx V} {tabs lens : List ℕ} {y : V} {tw0 W0 ell0 Z0 : ℕ}
    (htw : tw0 = 2 * ctx.k + 1) (hW : W0 = ctx.c + ctx.ell) (hell : ell0 = ctx.ell)
    (hZeq : Z0 = zetaEntryWords tw0 W0 ell0)
    (hd : ZetaNodeDone ctx tabs lens y) :
    ∃ esY : List (ZetaEntry tw0 W0),
      lens.getD (ctx.nid y) 0 = esY.length ∧
      esY.length ≤ zetaMaxEntries tw0 W0 ell0 ∧
      (∀ ey ∈ esY, ey.2.2.1 ⊆ pairFinset (ctx.AT.adhesion y)) ∧
      (flatRow tabs (ctx.cfg.tabCap * Z0) (ctx.nid y)).take (esY.length * Z0) =
        encodeZetaTable (ctx.cfg.cap + 1) tw0 W0 ell0 (ctx.AT.adhesion y) esY ∧
      ∀ (h1 : tw0 = 2 * ctx.k + 1) (h2 : W0 = ctx.c + ctx.ell),
        ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion y) (h1 ▸ h2 ▸ esY)
          (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap y) := by
  subst htw; subst hW; subst hell; subst hZeq
  rcases hd with ⟨esY, hlenY, _, htabY, hrepY⟩
  have hmax : esY.length ≤ zetaMaxEntries (2 * ctx.k + 1) (ctx.c + ctx.ell) ctx.ell :=
    zetaTableRep_length_le (le_trans (Finset.card_le_card (ctx.AT.adhesion_subset_bag y)) (ctx.hW y)) hrepY
  exact ⟨esY, hlenY, hmax, fun ey hey => (hrepY.2.1 ey hey).1, htabY, fun _ _ => hrepY⟩

private lemma zetaNodeDone_of_one_post {V : Type*} [Fintype V] [DecidableEq V]
    {ctx : ZetaTDCtx V} {v y : V} {tabsFlat lens rowU : List ℕ}
    {tw0 W0 ell0 Z0 : ℕ}
    (htw : tw0 = 2 * ctx.k + 1) (hW : W0 = ctx.c + ctx.ell) (hell : ell0 = ctx.ell)
    (hZeq : Z0 = zetaEntryWords tw0 W0 ell0)
    {es esY : List (ZetaEntry tw0 W0)} {X Y : Finset ℕ}
    (hu : ctx.nid v < ctx.cfg.cap) (htablen : tabsFlat.length = ctx.cfg.cap * (ctx.cfg.tabCap * Z0))
    (hlenslen : lens.length = ctx.cfg.cap)
    (hrowU_len : rowU.length = ctx.cfg.tabCap * Z0) (hes_cap : es.length ≤ ctx.cfg.tabCap)
    (hrowU_take : rowU.take (es.length * Z0) = encodeZetaTable (ctx.cfg.cap + 1) tw0 W0 ell0 X es)
    (hrep_es : ZetaTableRep tw0 W0 X es
      (zetaStepOneFn tw0 W0 ⟨ctx.AT.bag v, ctx.AT.edges v⟩ X Y esY esY.length))
    (hrepY : ∀ (h1 : tw0 = 2 * ctx.k + 1) (h2 : W0 = ctx.c + ctx.ell),
      ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion y) (h1 ▸ h2 ▸ esY)
        (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap y))
    (hX_eq : X = ctx.AT.adhesion v) (hY_eq : Y = ctx.AT.adhesion y)
    (hv_napp : v ∉ ctx.AT.tree.appendices ctx.Tpref) (hc1 : ctx.AT.tree.children v = {y}) :
    ZetaNodeDone ctx (flatSetRow tabsFlat (ctx.cfg.tabCap * Z0) (ctx.nid v) rowU)
      (lens.set (ctx.nid v) es.length) v := by
  subst htw; subst hW; subst hell; subst hZeq; subst hX_eq; subst hY_eq
  refine ⟨es, ?_, hes_cap, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; wr_omega), List.getElem_set_self]
  · rw [flatRow_flatSetRow_self htablen hrowU_len hu]; exact hrowU_take
  · rwa [zetaStepOneFn_eq_zetaDPIso hv_napp hc1 (hrepY rfl rfl)] at hrep_es

private lemma zetaNodeDone_of_two_post {V : Type*} [Fintype V] [DecidableEq V]
    {ctx : ZetaTDCtx V} {v y z : V} {tabsFlat lens rowU : List ℕ}
    {tw0 W0 ell0 Z0 : ℕ}
    (htw : tw0 = 2 * ctx.k + 1) (hW : W0 = ctx.c + ctx.ell) (hell : ell0 = ctx.ell)
    (hZeq : Z0 = zetaEntryWords tw0 W0 ell0)
    {es esY esZ : List (ZetaEntry tw0 W0)} {X Y Zs : Finset ℕ}
    (hu : ctx.nid v < ctx.cfg.cap) (htablen : tabsFlat.length = ctx.cfg.cap * (ctx.cfg.tabCap * Z0))
    (hlenslen : lens.length = ctx.cfg.cap)
    (hrowU_len : rowU.length = ctx.cfg.tabCap * Z0) (hes_cap : es.length ≤ ctx.cfg.tabCap)
    (hrowU_take : rowU.take (es.length * Z0) = encodeZetaTable (ctx.cfg.cap + 1) tw0 W0 ell0 X es)
    (hrep_es : ZetaTableRep tw0 W0 X es
      (zetaStepTwoFn tw0 W0 ⟨ctx.AT.bag v, ctx.AT.edges v⟩ X Y Zs esY esZ esY.length))
    (hrepY : ∀ (h1 : tw0 = 2 * ctx.k + 1) (h2 : W0 = ctx.c + ctx.ell),
      ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion y) (h1 ▸ h2 ▸ esY)
        (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap y))
    (hrepZ : ∀ (h1 : tw0 = 2 * ctx.k + 1) (h2 : W0 = ctx.c + ctx.ell),
      ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion z) (h1 ▸ h2 ▸ esZ)
        (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap z))
    (hX_eq : X = ctx.AT.adhesion v) (hY_eq : Y = ctx.AT.adhesion y) (hZ_eq : Zs = ctx.AT.adhesion z)
    (hv_napp : v ∉ ctx.AT.tree.appendices ctx.Tpref) (hyz_ne : y ≠ z)
    (hc2 : ctx.AT.tree.children v = {y, z}) :
    ZetaNodeDone ctx (flatSetRow tabsFlat (ctx.cfg.tabCap * Z0) (ctx.nid v) rowU)
      (lens.set (ctx.nid v) es.length) v := by
  subst htw; subst hW; subst hell; subst hZeq; subst hX_eq; subst hY_eq; subst hZ_eq
  refine ⟨es, ?_, hes_cap, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; wr_omega), List.getElem_set_self]
  · rw [flatRow_flatSetRow_self htablen hrowU_len hu]; exact hrowU_take
  · rwa [zetaStepTwoFn_eq_zetaDPIso hv_napp hyz_ne hc2 (hrepY rfl rfl) (hrepZ rfl rfl)] at hrep_es

private lemma zetaTwo_sum_ws {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {ctx : ZetaTDCtx V} {y z : V} {tw0 W0 : ℕ}
    (htw : tw0 = 2 * ctx.k + 1) (hW : W0 = ctx.c + ctx.ell)
    {esY esZ : List (ZetaEntry tw0 W0)}
    (hrepY : ∀ (h1 : tw0 = 2 * ctx.k + 1) (h2 : W0 = ctx.c + ctx.ell),
      ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion y) (h1 ▸ h2 ▸ esY)
        (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap y))
    (hrepZ : ∀ (h1 : tw0 = 2 * ctx.k + 1) (h2 : W0 = ctx.c + ctx.ell),
      ZetaTableRep (2 * ctx.k + 1) (ctx.c + ctx.ell) (ctx.AT.adhesion z) (h1 ▸ h2 ▸ esZ)
        (zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap z))
    (hval_bd : ∀ v ∈ dpNodes ctx.AT.tree ctx.Tpref, ∀ q W' s d',
      zetaDPIso ctx.c ctx.k ctx.ell ctx.AT ctx.hbin ctx.Tpref ctx.repMap v q W' = dpVal s d' →
        s ≤ ctx.maxS ∧ d' ≤ ctx.maxD)
    (hy_dp : y ∈ dpNodes ctx.AT.tree ctx.Tpref) (hz_dp : z ∈ dpNodes ctx.AT.tree ctx.Tpref)
    (hmaxS_ws : 2 * ctx.maxS < 2 ^ ws) (hmaxD_ws : 2 * ctx.maxD / (ctx.cfg.cap + 1) < 2 ^ ws)
    (hL_ws : 2 * (ctx.cfg.cap + 1) < 2 ^ ws) :
    ∀ ey ∈ esY, ∀ ez ∈ esZ, ey.1 + ez.1 < 2 ^ ws ∧
      (ey.2.1 + ez.2.1) / (ctx.cfg.cap + 1) < 2 ^ ws ∧
      ey.2.1 % (ctx.cfg.cap + 1) + ez.2.1 % (ctx.cfg.cap + 1) < 2 ^ ws := by
  subst htw; subst hW
  intro ey hey ez hez
  have hby := hval_bd y hy_dp ey.2.2.2 ey.2.2.1 ey.1 ey.2.1 ((hrepY rfl rfl).2.1 ey hey).2
  have hbz := hval_bd z hz_dp ez.2.2.2 ez.2.2.1 ez.1 ez.2.1 ((hrepZ rfl rfl).2.1 ez hez).2
  have hdiv : (ey.2.1 + ez.2.1) / (ctx.cfg.cap + 1) ≤ 2 * ctx.maxD / (ctx.cfg.cap + 1) :=
    Nat.div_le_div_right (by wr_omega)
  have hmy := Nat.mod_lt ey.2.1 (by wr_omega : 0 < ctx.cfg.cap + 1)
  have hmz := Nat.mod_lt ez.2.1 (by wr_omega : 0 < ctx.cfg.cap + 1)
  exact ⟨by wr_omega, by wr_omega, by wr_omega⟩

/-- The base `ctx.cfg.cap + 1` of the two digits fits twice in a word: the word bound of
`ZetaTDCtx.Valid` counts `ctx.cfg.cap * ctx.cfg.clRowW`, and a row has at least two words. -/
lemma ZetaTDCtx.Valid.cap_ws {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {ctx : ZetaTDCtx V} (hV : ctx.Valid ws) : 2 * (ctx.cfg.cap + 1) < 2 ^ ws := by
  rcases hV with ⟨hdims, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hws⟩
  have h2 : 2 * ctx.cfg.cap ≤ ctx.cfg.cap * ctx.cfg.clRowW := by
    rw [hdims.2.2.2.1, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (clStateRowWords_ge_two _ _)
  wr_omega

noncomputable def zetaNodeStepLSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaNodeStepConcreteIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      let u := d.ctx.nid d.v
      let l := d.ctx.leftList.getD u d.ctx.cfg.cap
      let r := d.ctx.rightList.getD u d.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pScr, u, l, r, d.ctx.cfg.cap] ∧
        d.ctx.Valid ws ∧
        d.v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref ∧
        d.v ∉ d.ctx.AT.tree.appendices d.ctx.Tpref ∧
        l < d.ctx.cfg.cap ∧
        d.tabsFlat.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        d.lens.length = d.ctx.cfg.cap ∧
        (∀ ch ∈ d.ctx.AT.tree.children d.v, ZetaNodeDone d.ctx d.tabsFlat d.lens ch)⌝ *
      d.ctx.heap pCfg *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ) (tabs' : List ℕ) (lens' : List ℕ),
      let u := d.ctx.nid d.v
      let l := d.ctx.leftList.getD u d.ctx.cfg.cap
      let r := d.ctx.rightList.getD u d.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pScr, u, l, r, d.ctx.cfg.cap] ∧
        tabs'.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        lens'.length = d.ctx.cfg.cap ∧
        ZetaNodeDone d.ctx tabs' lens' d.v ∧
        (∀ w : V, w ≠ d.v →
          flatRow tabs' (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid w) ∧
          lens'.getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0)⌝ *
      d.ctx.heap pCfg *
      Assn.list pTabs tabs' *
      Assn.list pLens lens' *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)

noncomputable def zetaNodeStepNoLSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaNodeStepConcreteIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      let u := d.ctx.nid d.v
      let l := d.ctx.leftList.getD u d.ctx.cfg.cap
      let r := d.ctx.rightList.getD u d.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pScr, u, r, d.ctx.cfg.cap] ∧
        d.ctx.Valid ws ∧
        d.v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref ∧
        d.v ∉ d.ctx.AT.tree.appendices d.ctx.Tpref ∧
        ¬ l < d.ctx.cfg.cap ∧
        d.tabsFlat.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        d.lens.length = d.ctx.cfg.cap ∧
        (∀ ch ∈ d.ctx.AT.tree.children d.v, ZetaNodeDone d.ctx d.tabsFlat d.lens ch)⌝ *
      d.ctx.heap pCfg *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ) (tabs' : List ℕ) (lens' : List ℕ),
      let u := d.ctx.nid d.v
      let r := d.ctx.rightList.getD u d.ctx.cfg.cap
      ⌜args = [pCfg, pTabs, pLens, pScr, u, r, d.ctx.cfg.cap] ∧
        tabs'.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        lens'.length = d.ctx.cfg.cap ∧
        ZetaNodeDone d.ctx tabs' lens' d.v ∧
        (∀ w : V, w ≠ d.v →
          flatRow tabs' (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid w) ∧
          lens'.getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0)⌝ *
      d.ctx.heap pCfg *
      Assn.list pTabs tabs' *
      Assn.list pLens lens' *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)

private lemma zetaNodeStep_par_helpers {V : Type*} [Fintype V] [DecidableEq V]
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
      have hlt : ctx.nid p < ctx.cfg.cap := hnid_lt p
      have hne : ctx.parList.getD u ctx.cfg.cap ≠ ctx.cfg.cap := by rw [hpu]; wr_omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]; simp [bp, hp]

theorem zetaNodeStepL_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f oneP twoP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeStepL oneP twoP))
    (hone : Meets ws prog oneP ((zetaNodeOneSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap))
    (htwo : Meets ws prog twoP ((zetaNodeTwoSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap)) :
    Meets ws prog f ((zetaNodeStepLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 40) := by
  sep_enter d with hV hv_dp hv_napp hl_lt htablen hlenslen hch_done
  unfold ZetaTDCtx.heap
  obtain ⟨hpar_le_u, hpar_data_u, hX_eq⟩ := zetaNodeStep_par_helpers hV d.v
  have hL_ws := hV.cap_ws
  rcases hV with ⟨hdims, htw, hW, hc, hell, hnid_inj, hnid_lt, hplen, hllen, hrlen, hbllen,
    hbaglen, hedgelen, hdeplen, hcllen, hisapplen, hpar_eq, hch_eq, hbag_eq, hdep_eq,
    hcl_app, hisapp_eq, hval_bd, hmaxS_ws, hmaxD_ws, hws⟩
  wr_set u := d.ctx.nid d.v
  wr_set B := d.ctx.ell + 1
  wr_set Z := d.ctx.cfg.Z
  wr_set bp : Finset ℕ := match d.ctx.AT.tree.parent d.v with | none => ∅ | some p => d.ctx.AT.bag p
  have hu : u < d.ctx.cfg.cap := hnid_lt d.v
  have hbu_card : (d.ctx.AT.bag d.v).card ≤ B := d.ctx.hW d.v
  have hBW : d.ctx.cfg.ell + 1 ≤ d.ctx.cfg.W + 1 := by rw [hell, hW]; wr_omega
  have hws_nonapp : d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) +
      d.ctx.cfg.cap * ((d.ctx.cfg.ell + 1) * (d.ctx.cfg.ell + 1)) +
      zetaCfgScrWords d.ctx.cfg + 512 < 2 ^ ws := by
    rw [hell]; dsimp only [B, Z] at hws; wr_omega
  have hheap_pack : Assn.list pCfg (encodeZetaCfg d.ctx.cfg) *
      Assn.list d.ctx.cfg.pPar d.ctx.parList *
      Assn.list d.ctx.cfg.pLeft d.ctx.leftList *
      Assn.list d.ctx.cfg.pRight d.ctx.rightList *
      Assn.list d.ctx.cfg.pBagLen d.ctx.blList *
      Assn.list d.ctx.cfg.pBag d.ctx.bagFlat *
      Assn.list d.ctx.cfg.pEdges d.ctx.edgesFlat *
      Assn.list d.ctx.cfg.pDep d.ctx.depList *
      Assn.list d.ctx.cfg.pClState d.ctx.clStateFlat *
      Assn.list d.ctx.cfg.pIsApp d.ctx.isAppList = d.ctx.heap pCfg := rfl
  obtain ⟨_, _, _, hch0, hch1, hch2⟩ := hch_eq d.v
  rcases isBinary_children_cases d.ctx.hbin d.v with hc0 | ⟨y, hc1⟩ | ⟨y, z, hyz_ne, hc2⟩
  · obtain ⟨hl_cap, _⟩ := hch0 hc0; dsimp only [u] at *; wr_omega
  · rcases hch1 y hc1 with ⟨hl_y, hr_cap⟩ | ⟨hl_cap, _⟩
    · have hr_nc : ¬ d.ctx.rightList.getD u d.ctx.cfg.cap < d.ctx.cfg.cap := by rw [hr_cap]; wr_omega
      have hy_mem : y ∈ d.ctx.AT.tree.children d.v := by rw [hc1]; exact Finset.mem_singleton_self y
      have hpar_y_tree : d.ctx.AT.tree.parent y = some d.v := (d.ctx.AT.tree.mem_children_iff).mp hy_mem
      have hne_vy : d.v ≠ y := fun heq => by
        have hd := d.ctx.AT.tree.depth_eq_succ_of_parent hpar_y_tree; rw [heq] at hd; wr_omega
      have huy : u ≠ d.ctx.nid y := fun h => hne_vy (hnid_inj h)
      have hpar_y_flat : d.ctx.parList.getD (d.ctx.nid y) d.ctx.cfg.cap = u := by
        simpa [hpar_y_tree] using hpar_eq y
      have hY_eq : d.ctx.AT.bag y ∩ d.ctx.AT.bag d.v = d.ctx.AT.adhesion y := by
        unfold RootedTD.adhesion; rw [hpar_y_tree]
      obtain ⟨esY, hlenY, hesY_max, hesY_W0, htabY, hrepY⟩ :=
        zetaNodeDone_to_cfg_entries htw hW hell hdims.1 (hch_done y hy_mem)
      have hesY_W : ∀ ey ∈ esY, ey.2.2.1 ⊆ pairFinset (d.ctx.AT.bag y ∩ d.ctx.AT.bag d.v) := by
        rw [hY_eq]; exact hesY_W0
      sep_step -- if r < cap (false)
      let dOne : ZetaNodeOneIn :=
        ⟨d.ctx.cfg, u, d.ctx.nid y, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.edgesFlat,
         d.tabsFlat, d.lens, ⟨d.ctx.AT.bag d.v, d.ctx.AT.edges d.v⟩, bp, d.ctx.AT.bag y, esY⟩
      have hpre_one : dOne.Pre ws :=
        ⟨hdims, hu, hnid_lt y, huy, hplen, hbllen, by rw [hell]; exact hbaglen,
         by rw [hell]; exact hedgelen, htablen, hlenslen,
         (hbag_eq d.v).2.2.2, by rw [hell]; exact hbu_card, hBW, (hbag_eq d.v).1,
         by rw [hell]; exact (hbag_eq d.v).2.1, by rw [hell]; exact (hbag_eq d.v).2.2.1,
         hpar_le_u, fun hlt => by rw [hell]; exact hpar_data_u hlt, hpar_y_flat, (hbag_eq y).1,
         by rw [hell]; exact d.ctx.hW y, by rw [hell]; exact (hbag_eq y).2.1,
         hlenY, hesY_max, hesY_W, by rw [hY_eq]; exact htabY, hws_nonapp⟩
      sep_step from dOne
      rcases ‹ZetaNodeOneIn.Post dOne rowU es› with ⟨hrowU_len, hes_cap, hrowU_take, hrep_es⟩
      have hdone_v : ZetaNodeDone d.ctx (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU)
          (d.lens.set u es.length) d.v :=
        zetaNodeDone_of_one_post htw hW hell hdims.1 hu htablen hlenslen hrowU_len hes_cap
          hrowU_take hrep_es hrepY hX_eq hY_eq hv_napp hc1
      have hpres : ∀ w : V, w ≠ d.v →
          flatRow (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU) (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) ∧
          (d.lens.set u es.length).getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0 := by
        intro w hne
        have hne_id : d.ctx.nid w ≠ u := fun h => hne (hnid_inj h)
        refine ⟨flatRow_flatSetRow_ne htablen hrowU_len hu (hnid_lt w) hne_id, ?_⟩
        rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; rw [hlenslen]; exact hnid_lt w),
            List.getD_eq_getElem _ 0 (by rw [hlenslen]; exact hnid_lt w),
            List.getElem_set_ne (Ne.symm hne_id)]
      have htabs'_len : (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU).length =
          d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) := flatSetRow_length htablen hrowU_len hu
      have hlens'_len : (d.lens.set u es.length).length = d.ctx.cfg.cap := by rw [List.length_set]; exact hlenslen
      sep_apply hheap_pack
      sep_step -- return 0
      dsimp only [dOne]; wr_omega
    · dsimp only [u] at *; wr_omega
  · have hsub_ch : ∀ w ∈ d.ctx.AT.tree.children d.v, w ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref := by
      intro w hw
      have hpw : d.ctx.AT.tree.parent w = some d.v := (d.ctx.AT.tree.mem_children_iff).mp hw
      have hv_pref : d.v ∈ d.ctx.Tpref := by
        rcases Finset.mem_union.mp hv_dp with h | h
        · exact h
        · exact absurd h hv_napp
      by_cases hwp : w ∈ d.ctx.Tpref
      · exact Finset.mem_union_left _ hwp
      · exact Finset.mem_union_right _ ((d.ctx.AT.tree.mem_appendices_iff).mpr ⟨hwp, d.v, hv_pref, hpw⟩)
    have hy_mem : y ∈ d.ctx.AT.tree.children d.v := by rw [hc2]; simp
    have hz_mem : z ∈ d.ctx.AT.tree.children d.v := by rw [hc2]; simp
    have hpar_y_tree : d.ctx.AT.tree.parent y = some d.v := (d.ctx.AT.tree.mem_children_iff).mp hy_mem
    have hpar_z_tree : d.ctx.AT.tree.parent z = some d.v := (d.ctx.AT.tree.mem_children_iff).mp hz_mem
    have hne_vy : d.v ≠ y := fun heq => by
      have hd := d.ctx.AT.tree.depth_eq_succ_of_parent hpar_y_tree; rw [heq] at hd; wr_omega
    have hne_vz : d.v ≠ z := fun heq => by
      have hd := d.ctx.AT.tree.depth_eq_succ_of_parent hpar_z_tree; rw [heq] at hd; wr_omega
    have huy : u ≠ d.ctx.nid y := fun h => hne_vy (hnid_inj h)
    have huz : u ≠ d.ctx.nid z := fun h => hne_vz (hnid_inj h)
    have hyz_id : d.ctx.nid y ≠ d.ctx.nid z := fun h => hyz_ne (hnid_inj h)
    have hpar_y_flat : d.ctx.parList.getD (d.ctx.nid y) d.ctx.cfg.cap = u := by
      simpa [hpar_y_tree] using hpar_eq y
    have hpar_z_flat : d.ctx.parList.getD (d.ctx.nid z) d.ctx.cfg.cap = u := by
      simpa [hpar_z_tree] using hpar_eq z
    have hY_eq : d.ctx.AT.bag y ∩ d.ctx.AT.bag d.v = d.ctx.AT.adhesion y := by
      unfold RootedTD.adhesion; rw [hpar_y_tree]
    have hZ_eq : d.ctx.AT.bag z ∩ d.ctx.AT.bag d.v = d.ctx.AT.adhesion z := by
      unfold RootedTD.adhesion; rw [hpar_z_tree]
    obtain ⟨esY, hlenY, hesY_max, hesY_W0, htabY, hrepY⟩ :=
      zetaNodeDone_to_cfg_entries htw hW hell hdims.1 (hch_done y hy_mem)
    obtain ⟨esZ, hlenZ, hesZ_max, hesZ_W0, htabZ, hrepZ⟩ :=
      zetaNodeDone_to_cfg_entries htw hW hell hdims.1 (hch_done z hz_mem)
    have hesY_W : ∀ ey ∈ esY, ey.2.2.1 ⊆ pairFinset (d.ctx.AT.bag y ∩ d.ctx.AT.bag d.v) := by
      rw [hY_eq]; exact hesY_W0
    have hesZ_W : ∀ ez ∈ esZ, ez.2.2.1 ⊆ pairFinset (d.ctx.AT.bag z ∩ d.ctx.AT.bag d.v) := by
      rw [hZ_eq]; exact hesZ_W0
    have hsum_yz : ∀ ey ∈ esY, ∀ ez ∈ esZ, ey.1 + ez.1 < 2 ^ ws ∧
        (ey.2.1 + ez.2.1) / (d.ctx.cfg.cap + 1) < 2 ^ ws ∧
        ey.2.1 % (d.ctx.cfg.cap + 1) + ez.2.1 % (d.ctx.cfg.cap + 1) < 2 ^ ws :=
      zetaTwo_sum_ws htw hW hrepY hrepZ hval_bd (hsub_ch y hy_mem) (hsub_ch z hz_mem) hmaxS_ws
        hmaxD_ws hL_ws
    rcases hch2 y z hyz_ne hc2 with ⟨hl_y, hr_z⟩ | ⟨hl_z, hr_y⟩
    · have hr_lt : d.ctx.rightList.getD u d.ctx.cfg.cap < d.ctx.cfg.cap := by rw [hr_z]; exact hnid_lt z
      sep_step -- if r < cap (true)
      let dTwo : ZetaNodeTwoIn :=
        ⟨d.ctx.cfg, u, d.ctx.nid y, d.ctx.nid z, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.edgesFlat,
         d.tabsFlat, d.lens, ⟨d.ctx.AT.bag d.v, d.ctx.AT.edges d.v⟩, bp, d.ctx.AT.bag y, d.ctx.AT.bag z,
         esY, esZ⟩
      have hpre_two : dTwo.Pre ws :=
        ⟨hdims, hu, hnid_lt y, hnid_lt z, huy, huz, hyz_id, hplen, hbllen,
         by rw [hell]; exact hbaglen, by rw [hell]; exact hedgelen, htablen, hlenslen,
         (hbag_eq d.v).2.2.2, by rw [hell]; exact hbu_card, hBW, (hbag_eq d.v).1,
         by rw [hell]; exact (hbag_eq d.v).2.1, by rw [hell]; exact (hbag_eq d.v).2.2.1,
         hpar_le_u, fun hlt => by rw [hell]; exact hpar_data_u hlt,
         hpar_y_flat, (hbag_eq y).1, by rw [hell]; exact d.ctx.hW y, by rw [hell]; exact (hbag_eq y).2.1,
         hpar_z_flat, (hbag_eq z).1, by rw [hell]; exact d.ctx.hW z, by rw [hell]; exact (hbag_eq z).2.1,
         hlenY, hesY_max, hlenZ, hesZ_max, hesY_W, hesZ_W, hsum_yz,
         by rw [hY_eq]; exact htabY, by rw [hZ_eq]; exact htabZ, hws_nonapp⟩
      sep_step from dTwo
      rcases ‹ZetaNodeTwoIn.Post dTwo rowU es› with ⟨hrowU_len, hes_cap, hrowU_take, hrep_es⟩
      have hdone_v : ZetaNodeDone d.ctx (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU)
          (d.lens.set u es.length) d.v :=
        zetaNodeDone_of_two_post htw hW hell hdims.1 hu htablen hlenslen hrowU_len hes_cap
          hrowU_take hrep_es hrepY hrepZ hX_eq hY_eq hZ_eq hv_napp hyz_ne hc2
      have hpres : ∀ w : V, w ≠ d.v →
          flatRow (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU) (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) ∧
          (d.lens.set u es.length).getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0 := by
        intro w hne
        have hne_id : d.ctx.nid w ≠ u := fun h => hne (hnid_inj h)
        refine ⟨flatRow_flatSetRow_ne htablen hrowU_len hu (hnid_lt w) hne_id, ?_⟩
        rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; rw [hlenslen]; exact hnid_lt w),
            List.getD_eq_getElem _ 0 (by rw [hlenslen]; exact hnid_lt w),
            List.getElem_set_ne (Ne.symm hne_id)]
      have htabs'_len : (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU).length =
          d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) := flatSetRow_length htablen hrowU_len hu
      have hlens'_len : (d.lens.set u es.length).length = d.ctx.cfg.cap := by rw [List.length_set]; exact hlenslen
      sep_apply hheap_pack
      sep_step -- return 0
      dsimp only [dTwo]; wr_omega
    · have hr_lt : d.ctx.rightList.getD u d.ctx.cfg.cap < d.ctx.cfg.cap := by rw [hr_y]; exact hnid_lt y
      have hc2_swap : d.ctx.AT.tree.children d.v = {z, y} := by rw [hc2, Finset.pair_comm]
      have hsum_zy : ∀ ez ∈ esZ, ∀ ey ∈ esY, ez.1 + ey.1 < 2 ^ ws ∧
          (ez.2.1 + ey.2.1) / (d.ctx.cfg.cap + 1) < 2 ^ ws ∧
          ez.2.1 % (d.ctx.cfg.cap + 1) + ey.2.1 % (d.ctx.cfg.cap + 1) < 2 ^ ws :=
        fun ez hez ey hey => by
          obtain ⟨h1, h2, h3⟩ := hsum_yz ey hey ez hez
          exact ⟨by wr_omega, by rwa [Nat.add_comm ez.2.1], by wr_omega⟩
      sep_step -- if r < cap (true)
      let dTwo : ZetaNodeTwoIn :=
        ⟨d.ctx.cfg, u, d.ctx.nid z, d.ctx.nid y, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.edgesFlat,
         d.tabsFlat, d.lens, ⟨d.ctx.AT.bag d.v, d.ctx.AT.edges d.v⟩, bp, d.ctx.AT.bag z, d.ctx.AT.bag y,
         esZ, esY⟩
      have hpre_two : dTwo.Pre ws :=
        ⟨hdims, hu, hnid_lt z, hnid_lt y, huz, huy, Ne.symm hyz_id, hplen, hbllen,
         by rw [hell]; exact hbaglen, by rw [hell]; exact hedgelen, htablen, hlenslen,
         (hbag_eq d.v).2.2.2, by rw [hell]; exact hbu_card, hBW, (hbag_eq d.v).1,
         by rw [hell]; exact (hbag_eq d.v).2.1, by rw [hell]; exact (hbag_eq d.v).2.2.1,
         hpar_le_u, fun hlt => by rw [hell]; exact hpar_data_u hlt,
         hpar_z_flat, (hbag_eq z).1, by rw [hell]; exact d.ctx.hW z, by rw [hell]; exact (hbag_eq z).2.1,
         hpar_y_flat, (hbag_eq y).1, by rw [hell]; exact d.ctx.hW y, by rw [hell]; exact (hbag_eq y).2.1,
         hlenZ, hesZ_max, hlenY, hesY_max, hesZ_W, hesY_W, hsum_zy,
         by rw [hZ_eq]; exact htabZ, by rw [hY_eq]; exact htabY, hws_nonapp⟩
      sep_step from dTwo
      rcases ‹ZetaNodeTwoIn.Post dTwo rowU es› with ⟨hrowU_len, hes_cap, hrowU_take, hrep_es⟩
      have hdone_v : ZetaNodeDone d.ctx (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU)
          (d.lens.set u es.length) d.v :=
        zetaNodeDone_of_two_post htw hW hell hdims.1 hu htablen hlenslen hrowU_len hes_cap
          hrowU_take hrep_es hrepZ hrepY hX_eq hZ_eq hY_eq hv_napp (Ne.symm hyz_ne) hc2_swap
      have hpres : ∀ w : V, w ≠ d.v →
          flatRow (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU) (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) ∧
          (d.lens.set u es.length).getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0 := by
        intro w hne
        have hne_id : d.ctx.nid w ≠ u := fun h => hne (hnid_inj h)
        refine ⟨flatRow_flatSetRow_ne htablen hrowU_len hu (hnid_lt w) hne_id, ?_⟩
        rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; rw [hlenslen]; exact hnid_lt w),
            List.getD_eq_getElem _ 0 (by rw [hlenslen]; exact hnid_lt w),
            List.getElem_set_ne (Ne.symm hne_id)]
      have htabs'_len : (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU).length =
          d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) := flatSetRow_length htablen hrowU_len hu
      have hlens'_len : (d.lens.set u es.length).length = d.ctx.cfg.cap := by rw [List.length_set]; exact hlenslen
      sep_apply hheap_pack
      sep_step -- return 0
      dsimp only [dTwo]; wr_omega

theorem zetaNodeStepNoL_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f leafP oneP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeStepNoL leafP oneP))
    (hleaf : Meets ws prog leafP ((zetaNodeLeafSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap))
    (hone : Meets ws prog oneP ((zetaNodeOneSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap)) :
    Meets ws prog f ((zetaNodeStepNoLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 40) := by
  sep_enter d with hV hv_dp hv_napp hl_nc htablen hlenslen hch_done
  unfold ZetaTDCtx.heap
  obtain ⟨hpar_le_u, hpar_data_u, hX_eq⟩ := zetaNodeStep_par_helpers hV d.v
  rcases hV with ⟨hdims, htw, hW, hc, hell, hnid_inj, hnid_lt, hplen, hllen, hrlen, hbllen,
    hbaglen, hedgelen, hdeplen, hcllen, hisapplen, hpar_eq, hch_eq, hbag_eq, hdep_eq,
    hcl_app, hisapp_eq, hval_bd, hmaxS_ws, hmaxD_ws, hws⟩
  wr_set u := d.ctx.nid d.v
  wr_set B := d.ctx.ell + 1
  wr_set Z := d.ctx.cfg.Z
  wr_set bp : Finset ℕ := match d.ctx.AT.tree.parent d.v with | none => ∅ | some p => d.ctx.AT.bag p
  have hu : u < d.ctx.cfg.cap := hnid_lt d.v
  have hbu_card : (d.ctx.AT.bag d.v).card ≤ B := d.ctx.hW d.v
  have hBW : d.ctx.cfg.ell + 1 ≤ d.ctx.cfg.W + 1 := by rw [hell, hW]; wr_omega
  have hws_nonapp : d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) +
      d.ctx.cfg.cap * ((d.ctx.cfg.ell + 1) * (d.ctx.cfg.ell + 1)) +
      zetaCfgScrWords d.ctx.cfg + 512 < 2 ^ ws := by
    rw [hell]; dsimp only [B, Z] at hws; wr_omega
  have hheap_pack : Assn.list pCfg (encodeZetaCfg d.ctx.cfg) *
      Assn.list d.ctx.cfg.pPar d.ctx.parList *
      Assn.list d.ctx.cfg.pLeft d.ctx.leftList *
      Assn.list d.ctx.cfg.pRight d.ctx.rightList *
      Assn.list d.ctx.cfg.pBagLen d.ctx.blList *
      Assn.list d.ctx.cfg.pBag d.ctx.bagFlat *
      Assn.list d.ctx.cfg.pEdges d.ctx.edgesFlat *
      Assn.list d.ctx.cfg.pDep d.ctx.depList *
      Assn.list d.ctx.cfg.pClState d.ctx.clStateFlat *
      Assn.list d.ctx.cfg.pIsApp d.ctx.isAppList = d.ctx.heap pCfg := rfl
  obtain ⟨_, _, _, hch0, hch1, hch2⟩ := hch_eq d.v
  rcases isBinary_children_cases d.ctx.hbin d.v with hc0 | ⟨y, hc1⟩ | ⟨y, z, hyz_ne, hc2⟩
  · obtain ⟨_, hr_cap⟩ := hch0 hc0
    have hr_nc : ¬ d.ctx.rightList.getD u d.ctx.cfg.cap < d.ctx.cfg.cap := by rw [hr_cap]; wr_omega
    sep_step -- if r < cap (false)
    have hpre_leaf : (⟨d.ctx.cfg, u, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.edgesFlat,
        d.tabsFlat, d.lens, ⟨d.ctx.AT.bag d.v, d.ctx.AT.edges d.v⟩, bp⟩ : ZetaNodeLeafIn).Pre ws := by
      refine ⟨hdims, hu, hplen, hbllen, by rw [hell]; exact hbaglen, by rw [hell]; exact hedgelen,
        htablen, hlenslen, (hbag_eq d.v).2.2.2, by rw [hell]; exact hbu_card, hBW,
        (hbag_eq d.v).1, by rw [hell]; exact (hbag_eq d.v).2.1,
        by rw [hell]; exact (hbag_eq d.v).2.2.1, hpar_le_u,
        fun hlt => by rw [hell]; exact hpar_data_u hlt, hws_nonapp⟩
    sep_step from (⟨d.ctx.cfg, u, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.edgesFlat,
      d.tabsFlat, d.lens, ⟨d.ctx.AT.bag d.v, d.ctx.AT.edges d.v⟩, bp⟩ : ZetaNodeLeafIn)
    rcases ‹ZetaNodeLeafIn.Post _ rowU es› with ⟨hrowU_len, hes_cap, hrowU_take, hrep_leaf⟩
    have hdone_v : ZetaNodeDone d.ctx (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU)
        (d.lens.set u es.length) d.v :=
      zetaNodeDone_of_leaf_post htw hW hell hdims.1 hu htablen hlenslen hrowU_len hes_cap
        hrowU_take hrep_leaf hX_eq hv_napp hc0
    have hpres : ∀ w : V, w ≠ d.v →
        flatRow (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU) (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) =
          flatRow d.tabsFlat (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) ∧
        (d.lens.set u es.length).getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0 := by
      intro w hne
      have hne_id : d.ctx.nid w ≠ u := fun h => hne (hnid_inj h)
      refine ⟨flatRow_flatSetRow_ne htablen hrowU_len hu (hnid_lt w) hne_id, ?_⟩
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; rw [hlenslen]; exact hnid_lt w),
          List.getD_eq_getElem _ 0 (by rw [hlenslen]; exact hnid_lt w),
          List.getElem_set_ne (Ne.symm hne_id)]
    have htabs'_len : (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU).length =
        d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) := flatSetRow_length htablen hrowU_len hu
    have hlens'_len : (d.lens.set u es.length).length = d.ctx.cfg.cap := by rw [List.length_set]; exact hlenslen
    sep_apply hheap_pack
    sep_step -- return 0
  · rcases hch1 y hc1 with ⟨hl_y, _⟩ | ⟨_, hr_y⟩
    · exact absurd (hl_y ▸ hnid_lt y) hl_nc
    · have hr_lt : d.ctx.rightList.getD u d.ctx.cfg.cap < d.ctx.cfg.cap := by rw [hr_y]; exact hnid_lt y
      have hy_mem : y ∈ d.ctx.AT.tree.children d.v := by rw [hc1]; exact Finset.mem_singleton_self y
      have hpar_y_tree : d.ctx.AT.tree.parent y = some d.v := (d.ctx.AT.tree.mem_children_iff).mp hy_mem
      have hne_vy : d.v ≠ y := fun heq => by
        have hd := d.ctx.AT.tree.depth_eq_succ_of_parent hpar_y_tree; rw [heq] at hd; wr_omega
      have huy : u ≠ d.ctx.nid y := fun h => hne_vy (hnid_inj h)
      have hpar_y_flat : d.ctx.parList.getD (d.ctx.nid y) d.ctx.cfg.cap = u := by
        simpa [hpar_y_tree] using hpar_eq y
      have hY_eq : d.ctx.AT.bag y ∩ d.ctx.AT.bag d.v = d.ctx.AT.adhesion y := by
        unfold RootedTD.adhesion; rw [hpar_y_tree]
      obtain ⟨esY, hlenY, hesY_max, hesY_W0, htabY, hrepY⟩ :=
        zetaNodeDone_to_cfg_entries htw hW hell hdims.1 (hch_done y hy_mem)
      have hesY_W : ∀ ey ∈ esY, ey.2.2.1 ⊆ pairFinset (d.ctx.AT.bag y ∩ d.ctx.AT.bag d.v) := by
        rw [hY_eq]; exact hesY_W0
      sep_step -- if r < cap (true)
      let dOne : ZetaNodeOneIn :=
        ⟨d.ctx.cfg, u, d.ctx.nid y, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.edgesFlat,
         d.tabsFlat, d.lens, ⟨d.ctx.AT.bag d.v, d.ctx.AT.edges d.v⟩, bp, d.ctx.AT.bag y, esY⟩
      have hpre_one : dOne.Pre ws :=
        ⟨hdims, hu, hnid_lt y, huy, hplen, hbllen, by rw [hell]; exact hbaglen,
         by rw [hell]; exact hedgelen, htablen, hlenslen,
         (hbag_eq d.v).2.2.2, by rw [hell]; exact hbu_card, hBW, (hbag_eq d.v).1,
         by rw [hell]; exact (hbag_eq d.v).2.1, by rw [hell]; exact (hbag_eq d.v).2.2.1,
         hpar_le_u, fun hlt => by rw [hell]; exact hpar_data_u hlt, hpar_y_flat, (hbag_eq y).1,
         by rw [hell]; exact d.ctx.hW y, by rw [hell]; exact (hbag_eq y).2.1,
         hlenY, hesY_max, hesY_W, by rw [hY_eq]; exact htabY, hws_nonapp⟩
      sep_step from dOne
      rcases ‹ZetaNodeOneIn.Post dOne rowU es› with ⟨hrowU_len, hes_cap, hrowU_take, hrep_es⟩
      have hdone_v : ZetaNodeDone d.ctx (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU)
          (d.lens.set u es.length) d.v :=
        zetaNodeDone_of_one_post htw hW hell hdims.1 hu htablen hlenslen hrowU_len hes_cap
          hrowU_take hrep_es hrepY hX_eq hY_eq hv_napp hc1
      have hpres : ∀ w : V, w ≠ d.v →
          flatRow (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU) (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) =
            flatRow d.tabsFlat (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) ∧
          (d.lens.set u es.length).getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0 := by
        intro w hne
        have hne_id : d.ctx.nid w ≠ u := fun h => hne (hnid_inj h)
        refine ⟨flatRow_flatSetRow_ne htablen hrowU_len hu (hnid_lt w) hne_id, ?_⟩
        rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; rw [hlenslen]; exact hnid_lt w),
            List.getD_eq_getElem _ 0 (by rw [hlenslen]; exact hnid_lt w),
            List.getElem_set_ne (Ne.symm hne_id)]
      have htabs'_len : (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU).length =
          d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) := flatSetRow_length htablen hrowU_len hu
      have hlens'_len : (d.lens.set u es.length).length = d.ctx.cfg.cap := by rw [List.length_set]; exact hlenslen
      sep_apply hheap_pack
      sep_step -- return 0
      dsimp only [dOne]; wr_omega
  · rcases hch2 y z hyz_ne hc2 with ⟨hl_y, _⟩ | ⟨hl_z, _⟩
    · exact absurd (hl_y ▸ hnid_lt y) hl_nc
    · exact absurd (hl_z ▸ hnid_lt z) hl_nc

theorem zetaNodeStep_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f appP stepLP stepNoLP : ℕ}
    {Tstep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeStep appP stepLP stepNoLP))
    (happ : Meets ws prog appP ((zetaNodeAppSpec ws).withCost fun d _ =>
      Tstep d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap))
    (hstepL : Meets ws prog stepLP ((zetaNodeStepLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 40))
    (hstepNoL : Meets ws prog stepNoLP ((zetaNodeStepNoLSpec (V := V) ws).withCost fun d _ =>
      Tstep d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 40)) :
    Meets ws prog f ((zetaNodeStepConcreteSpec (V := V) ws).withCost fun d _ =>
      Tstep d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 120) := by
  sep_enter d with hV hv_dp htablen hlenslen hch_done
  unfold ZetaTDCtx.heap
  sep_words
  have hV_save := hV
  obtain ⟨hpar_le_u, hpar_data_u, hX_eq⟩ := zetaNodeStep_par_helpers hV d.v
  rcases hV with ⟨hdims, htw, hW, hc, hell, hnid_inj, hnid_lt, hplen, hllen, hrlen, hbllen,
    hbaglen, hedgelen, hdeplen, hcllen, hisapplen, hpar_eq, hch_eq, hbag_eq, hdep_eq,
    hcl_app, hisapp_eq, hval_bd, hmaxS_ws, hmaxD_ws, hws⟩
  wr_set u := d.ctx.nid d.v
  wr_set B := d.ctx.ell + 1
  wr_set Z := d.ctx.cfg.Z
  wr_set bp : Finset ℕ := match d.ctx.AT.tree.parent d.v with | none => ∅ | some p => d.ctx.AT.bag p
  have hu : u < d.ctx.cfg.cap := hnid_lt d.v
  have hcfg_len : (encodeZetaCfg d.ctx.cfg).length = 22 := encodeZetaCfg_length d.ctx.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.ctx.cfg ≠ [] → pCfg + (encodeZetaCfg d.ctx.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpLeft_u : d.ctx.cfg.pLeft + u < 2 ^ ws := by
    have := ‹d.ctx.leftList ≠ [] → d.ctx.cfg.pLeft + d.ctx.leftList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpRight_u : d.ctx.cfg.pRight + u < 2 ^ ws := by
    have := ‹d.ctx.rightList ≠ [] → d.ctx.cfg.pRight + d.ctx.rightList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpIsApp_u : d.ctx.cfg.pIsApp + u < 2 ^ ws := by
    have := ‹d.ctx.isAppList ≠ [] → d.ctx.cfg.pIsApp + d.ctx.isAppList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hbu_card : (d.ctx.AT.bag d.v).card ≤ B := d.ctx.hW d.v
  have hheap_pack : Assn.list pCfg (encodeZetaCfg d.ctx.cfg) *
      Assn.list d.ctx.cfg.pPar d.ctx.parList *
      Assn.list d.ctx.cfg.pLeft d.ctx.leftList *
      Assn.list d.ctx.cfg.pRight d.ctx.rightList *
      Assn.list d.ctx.cfg.pBagLen d.ctx.blList *
      Assn.list d.ctx.cfg.pBag d.ctx.bagFlat *
      Assn.list d.ctx.cfg.pEdges d.ctx.edgesFlat *
      Assn.list d.ctx.cfg.pDep d.ctx.depList *
      Assn.list d.ctx.cfg.pClState d.ctx.clStateFlat *
      Assn.list d.ctx.cfg.pIsApp d.ctx.isAppList = d.ctx.heap pCfg := rfl
  sep_step -- cap := mem[pCfg + 4]
  sep_step -- pLeft := mem[pCfg + 14]
  sep_step -- pRight := mem[pCfg + 15]
  sep_step -- pIsApp := mem[pCfg + 21]
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at hcap hpLeft hpRight hpIsApp
  subst cap; subst pLeft; subst pRight; subst pIsApp
  sep_step -- ia := mem[pIsApp + u]
  have hia_eq : ia = if d.v ∈ d.ctx.AT.tree.appendices d.ctx.Tpref then 1 else 0 := by
    rw [hia, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hisapp_eq d.v hv_dp
  sep_step -- if ia == 1
  · have hv_app : d.v ∈ d.ctx.AT.tree.appendices d.ctx.Tpref := by
      by_contra hnot; simp [hnot] at hia_eq; wr_omega
    obtain ⟨hcl_rep_v, hdep_ws_v⟩ := hcl_app d.v hv_app
    have hpre_app : (⟨d.ctx.cfg, u, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.depList,
        d.ctx.clStateFlat, d.tabsFlat, d.lens, d.ctx.AT.bag d.v, bp, d.ctx.repMap d.v⟩ : ZetaNodeAppIn).Pre ws := by
      refine ⟨hdims, hu, hplen, hbllen, by rw [hell]; exact hbaglen, hdeplen,
        hcllen, htablen, hlenslen, hpar_le_u, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt
        obtain ⟨h1, h2, h3, h4⟩ := hpar_data_u hlt
        rw [hell]; exact ⟨h1, (hbag_eq d.v).1, hbu_card, (hbag_eq d.v).2.1, h2, h3, h4⟩
      · rw [hc, hell, hW]; unfold clMaxVerts; wr_omega
      · rw [hc, hell, hX_eq]; exact hcl_rep_v
      · rw [hX_eq, hdep_eq d.v hv_dp]; exact hdep_ws_v
      · rw [hc, hell]; dsimp only [B, Z] at hws; exact hws
    sep_step from (⟨d.ctx.cfg, u, d.ctx.parList, d.ctx.blList, d.ctx.bagFlat, d.ctx.depList,
      d.ctx.clStateFlat, d.tabsFlat, d.lens, d.ctx.AT.bag d.v, bp, d.ctx.repMap d.v⟩ : ZetaNodeAppIn)
    rcases ‹ZetaNodeAppIn.Post _ rowU es› with ⟨hrowU_len, hes_cap, hrowU_take, qs, hqs_rep, hrep_es⟩
    have hdone_v : ZetaNodeDone d.ctx (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU)
        (d.lens.set u es.length) d.v :=
      zetaNodeDone_of_app_post htw hW hc hell hdims.1 hu htablen hlenslen hrowU_len hes_cap
        hrowU_take hqs_rep hrep_es hX_eq (hdep_eq d.v hv_dp) hv_app
    have hpres : ∀ w : V, w ≠ d.v →
        flatRow (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU) (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) =
          flatRow d.tabsFlat (d.ctx.cfg.tabCap * Z) (d.ctx.nid w) ∧
        (d.lens.set u es.length).getD (d.ctx.nid w) 0 = d.lens.getD (d.ctx.nid w) 0 := by
      intro w hne
      have hne_id : d.ctx.nid w ≠ u := fun h => hne (hnid_inj h)
      refine ⟨flatRow_flatSetRow_ne htablen hrowU_len hu (hnid_lt w) hne_id, ?_⟩
      rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; rw [hlenslen]; exact hnid_lt w),
          List.getD_eq_getElem _ 0 (by rw [hlenslen]; exact hnid_lt w),
          List.getElem_set_ne (Ne.symm hne_id)]
    have htabs'_len : (flatSetRow d.tabsFlat (d.ctx.cfg.tabCap * Z) u rowU).length =
        d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) := flatSetRow_length htablen hrowU_len hu
    have hlens'_len : (d.lens.set u es.length).length = d.ctx.cfg.cap := by rw [List.length_set]; exact hlenslen
    sep_apply hheap_pack
    sep_step -- return 0
  · have hv_napp : d.v ∉ d.ctx.AT.tree.appendices d.ctx.Tpref := by
      intro h; simp [h] at hia_eq; wr_omega
    sep_step -- l := mem[pLeft + u]
    sep_step -- r := mem[pRight + u]
    have hl_eq : l = d.ctx.leftList.getD u d.ctx.cfg.cap := by
      rw [hl, ← List.getD_eq_getElem _ d.ctx.cfg.cap (by wr_omega)]
    have hr_eq : r = d.ctx.rightList.getD u d.ctx.cfg.cap := by
      rw [hr, ← List.getD_eq_getElem _ d.ctx.cfg.cap (by wr_omega)]
    subst hl_eq; subst hr_eq
    sep_apply hheap_pack
    sep_step -- if l < cap
    · sep_step from d
      sep_step -- return 0
    · have hl_nc : ¬ d.ctx.leftList.getD (d.ctx.nid d.v) d.ctx.cfg.cap < d.ctx.cfg.cap := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; dsimp only [u] at *; wr_omega
      sep_step from d
      sep_step -- return 0

/-! ### 2. Full Bottom-Up Driver `zetaDPOnTD` -/

/-- Input bundle for `zetaDPOnTDSpec`: a valid `ZetaTDCtx V` and a bottom-up ordering
`ordV : List V` of `dpNodes AT.tree Tpref`. -/
structure ZetaDPOnTDIn (V : Type*) [Fintype V] [DecidableEq V] where
  ctx : ZetaTDCtx V
  ordV : List V
  tabs0 : List ℕ
  lens0 : List ℕ

/-- `ordV` is a valid bottom-up topological ordering of `dpNodes AT.tree Tpref`. -/
def IsBottomUpDPOrder {V : Type*} [Fintype V] [DecidableEq V]
    (AT : AnnotatedTD V) (Tpref : Finset V) (ordV : List V) : Prop :=
  ordV.Nodup ∧
  (∀ v : V, v ∈ ordV ↔ v ∈ dpNodes AT.tree Tpref) ∧
  (∀ i (hi : i < ordV.length), ordV[i]'hi ∉ AT.tree.appendices Tpref →
    ∀ ch ∈ AT.tree.children (ordV[i]'hi), ch ∈ ordV.take i)

noncomputable def zetaDPOnTDSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (ZetaDPOnTDIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pOrder, d.ordV.length, d.ctx.nid d.ctx.AT.tree.root, pTabs, pLens, pScr] ∧
        d.ctx.Valid ws ∧
        IsBottomUpDPOrder d.ctx.AT d.ctx.Tpref d.ordV ∧
        d.tabs0.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        d.lens0.length = d.ctx.cfg.cap ∧
        d.ordV.length + 64 < 2 ^ ws⌝ *
      d.ctx.heap pCfg *
      Assn.list pOrder (d.ordV.map d.ctx.nid) *
      Assn.list pTabs d.tabs0 *
      Assn.list pLens d.lens0 *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)
  post := fun d args idxOut =>
    ⨆ (pCfg : ℕ) (pOrder : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ)
      (tabsF : List ℕ) (lensF : List ℕ)
      (esRoot : List (ZetaEntry (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell))),
      ⌜args = [pCfg, pOrder, d.ordV.length, d.ctx.nid d.ctx.AT.tree.root, pTabs, pLens, pScr] ∧
        tabsF.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        lensF.length = d.ctx.cfg.cap ∧
        (∀ v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref, ZetaNodeDone d.ctx tabsF lensF v) ∧
        lensF.getD (d.ctx.nid d.ctx.AT.tree.root) 0 = esRoot.length ∧
        esRoot.length ≤ d.ctx.cfg.tabCap ∧
        (flatRow tabsF (d.ctx.cfg.tabCap * d.ctx.cfg.Z) (d.ctx.nid d.ctx.AT.tree.root)).take
            (esRoot.length * d.ctx.cfg.Z) =
          encodeZetaTable (d.ctx.cfg.cap + 1) (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell
            (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot ∧
        ZetaTableRep (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot
          (zetaDPIso d.ctx.c d.ctx.k d.ctx.ell d.ctx.AT d.ctx.hbin d.ctx.Tpref d.ctx.repMap
            d.ctx.AT.tree.root) ∧
        idxOut ≤ esRoot.length ∧
        (∀ j (hj : j < esRoot.length), j < idxOut →
          ¬ BKCharIso (esRoot[j]'hj).2.2.2 (emptyBKState (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell))) ∧
        (∀ hlt : idxOut < esRoot.length,
          BKCharIso (esRoot[idxOut]'hlt).2.2.2 (emptyBKState (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell)))⌝ *
      d.ctx.heap pCfg *
      Assn.list pOrder (d.ordV.map d.ctx.nid) *
      Assn.list pTabs tabsF *
      Assn.list pLens lensF *
      Assn.block pScr (zetaCfgScrWords d.ctx.cfg)

private irreducible_def ZetaDPOnTDInv {V : Type*} [Fintype V] [DecidableEq V]
    (d : ZetaDPOnTDIn V) (i : ℕ) (tabs lens : List ℕ) : Prop :=
  i ≤ d.ordV.length ∧
  tabs.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
  lens.length = d.ctx.cfg.cap ∧
  ∀ w ∈ d.ordV.take i, ZetaNodeDone d.ctx tabs lens w

theorem zetaDPOnTD_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f nodeStepP findRootP : ℕ}
    {Tnode : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Troot : ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaDPOnTD nodeStepP findRootP))
    (hnode : Meets ws prog nodeStepP ((zetaNodeStepConcreteSpec (V := V) ws).withCost fun d _ =>
      Tnode d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap))
    (hroot : Meets ws prog findRootP ((zetaFindRootSpec ws).withCost fun ⟨_, _, _, _, _, es⟩ _ =>
      Troot es.length))
    (hroot_mono : ∀ a b, a ≤ b → Troot a ≤ Troot b) :
    Meets ws prog f ((zetaDPOnTDSpec (V := V) ws).withCost fun d _ =>
      d.ordV.length * (Tnode d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 60) +
        Troot d.ctx.cfg.tabCap + 120) := by
  sep_enter d with hV hord htabs0 hlens0 hord_ws
  sep_words
  wr_set Z := d.ctx.cfg.Z
  wr_set qOff := 3 + (d.ctx.cfg.ell + 1) * (d.ctx.cfg.ell + 1)
  wr_set root := d.ctx.nid d.ctx.AT.tree.root
  generalize hsc : Tnode d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap + 60 = stepC
  have hdims : d.ctx.cfg.DimsValid := hV.1
  have hhtw : d.ctx.cfg.tw = 2 * d.ctx.k + 1 := hV.2.1
  have hhW : d.ctx.cfg.W = d.ctx.c + d.ctx.ell := hV.2.2.1
  have hhell : d.ctx.cfg.ell = d.ctx.ell := hV.2.2.2.2.1
  have hroot_lt : root < d.ctx.cfg.cap := hV.2.2.2.2.2.2.1 d.ctx.AT.tree.root
  have hws_big : d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) +
      d.ctx.cfg.cap * d.ctx.cfg.clRowW +
      d.ctx.cfg.cap * ((d.ctx.ell + 1) * (d.ctx.ell + 1)) +
      zetaCfgScrWords d.ctx.cfg +
      (d.ctx.c + d.ctx.ell + 1) * (d.ctx.c + d.ctx.ell + 1) + 512 < 2 ^ ws :=
    hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpO_end : 0 < d.ordV.length → pOrder + d.ordV.length ≤ 2 ^ ws := fun h => by
    have := ‹d.ordV.map d.ctx.nid ≠ [] → pOrder + (d.ordV.map d.ctx.nid).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by simp; exact h))
    simpa using this
  have hZ_pos : 0 < Z := by dsimp only [Z]; rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hcapTab_pos : 1 ≤ d.ctx.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pCfg, pOrder, d.ordV.length, root, pTabs, pLens, pScr,
        st.1, st.2.2.2.1, st.2.2.2.2, 0, 0, 0, 0, 0, 0],
      ZetaDPOnTDInv d st.1 st.2.1 st.2.2.1,
      (d.ordV.length - st.1) * stepC + Troot d.ctx.cfg.tabCap + 85,
      [d.ctx.heap pCfg, Assn.list pOrder (d.ordV.map d.ctx.nid),
       Assn.list pTabs st.2.1, Assn.list pLens st.2.2.1,
       Assn.block pScr (zetaCfgScrWords d.ctx.cfg)]⟩ : SInv))
    (fun st => d.ordV.length - st.1)
    from (0, d.tabs0, d.lens0, 0, 0)
    with ⟨i, tabs, lens, u0, r0⟩
  · rw [ZetaDPOnTDInv_def] at hinv
    rcases hinv with ⟨hi_le, htl, hll, hdone_i⟩
    have hi_lt : i < d.ordV.length := by wr_omega
    have hi_map : i < (d.ordV.map d.ctx.nid).length := by simp [hi_lt]
    wr_set vi := d.ordV[i]'hi_lt
    have hvi_dp : vi ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref :=
      (hord.2.1 vi).mp (List.getElem_mem hi_lt)
    have hch_done : vi ∉ d.ctx.AT.tree.appendices d.ctx.Tpref →
        ∀ ch ∈ d.ctx.AT.tree.children vi, ZetaNodeDone d.ctx tabs lens ch :=
      fun hn ch hch => hdone_i ch (hord.2.2 i hi_lt hn ch hch)
    have hpO_i : pOrder + i < 2 ^ ws := by have := hpO_end (by wr_omega); wr_omega
    have hstep_split : ((d.ordV.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.ordV.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- u := mem[pOrder + i]
    have hu_eq : u = d.ctx.nid vi := by simp [hu, vi]
    subst u
    sep_step from (⟨d.ctx, vi, tabs, lens⟩ : ZetaNodeStepConcreteIn V)
    have hdone_next : ∀ w ∈ d.ordV.take (i + 1), ZetaNodeDone d.ctx tabs' lens' w := by
      intro w hw
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with hw_prev | rfl
      · by_cases hweq : w = vi
        · subst hweq; exact ‹ZetaNodeDone d.ctx tabs' lens' vi›
        · obtain ⟨hrow, hlen⟩ := ‹∀ w : V, w ≠ vi → _› w hweq
          exact zetaNodeDone_preserve hdims.1 hhtw hhW hhell hrow hlen (hdone_i w hw_prev)
      · exact ‹ZetaNodeDone d.ctx tabs' lens' vi›
    have hinv' : ZetaDPOnTDInv d (i + 1) tabs' lens' := by
      rw [ZetaDPOnTDInv_def]; exact ⟨by wr_omega, ‹tabs'.length = _›, ‹lens'.length = _›, hdone_next⟩
    sep_step -- i := i + 1
  · rw [ZetaDPOnTDInv_def] at hinv
    rcases hinv with ⟨hi_le, htl, hll, hdone_all⟩
    have hi_eq : i = d.ordV.length := by wr_omega
    subst hi_eq
    rw [List.take_length] at hdone_all
    have hdone_dp : ∀ v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref, ZetaNodeDone d.ctx tabs lens v :=
      fun v hv => hdone_all v ((hord.2.1 v).mpr hv)
    have hr_dp : d.ctx.AT.tree.root ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref :=
      Finset.mem_union_left _ (d.ctx.AT.tree.root_mem_of_isPrefix_nonempty d.ctx.hpref d.ctx.hne)
    obtain ⟨esRoot, hrlen, hes_cap, hrow_r, hrep_r⟩ := hdone_dp d.ctx.AT.tree.root hr_dp
    unfold ZetaTDCtx.heap
    sep_words
    have hcfg_len : (encodeZetaCfg d.ctx.cfg).length = 22 := encodeZetaCfg_length d.ctx.cfg
    have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
      have := ‹encodeZetaCfg d.ctx.cfg ≠ [] → pCfg + (encodeZetaCfg d.ctx.cfg).length ≤ 2 ^ ws›
        (by simp [encodeZetaCfg])
      simpa [hcfg_len] using this
    have hpLens_r : pLens + root < 2 ^ ws := by
      have := ‹lens ≠ [] → pLens + lens.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hstr_ws : d.ctx.cfg.tabCap * Z < 2 ^ ws := by
      have : 1 * (d.ctx.cfg.tabCap * Z) ≤ d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    have hrstr_lt : root * (d.ctx.cfg.tabCap * Z) < d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) :=
      Nat.mul_lt_mul_of_pos_right hroot_lt (Nat.mul_pos hcapTab_pos hZ_pos)
    have hrstr_ws : root * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) < 2 ^ ws := by
      dsimp only [Z] at hrstr_lt hws_big; wr_omega
    have hpTab_r : pTabs + root * (d.ctx.cfg.tabCap * Z) < 2 ^ ws := by
      have h1 := ‹tabs ≠ [] → pTabs + tabs.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by rw [htl]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hcapTab_pos hZ_pos)))
      rw [htl] at h1; dsimp only [Z] at hrstr_lt ⊢; wr_omega
    have hZ_eq : zetaEntryWords (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell = Z := by
      dsimp only [Z]; rw [hdims.1, hhtw, hhW, hhell]
    sep_step -- tabCap := mem[pCfg + 5]
    sep_step -- Z := mem[pCfg + 6]
    sep_step -- qOff := mem[pCfg + 7]
    simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at htabCap hZ_1 hqOff_1
    subst tabCap; subst Z_1; subst qOff_1
    have hrlen_get : lens[root]'(by wr_omega) = esRoot.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hrlen
    sep_step -- rLen := mem[pLens + root]
    sep_step -- pRootTab := pTabs + root * (tabCap * Z)
    subst pRootTab
    sep_apply (assn_flat_split_row pTabs htl hroot_lt)
    have hrowR_take : (flatRow tabs (d.ctx.cfg.tabCap * Z) root).take (esRoot.length * Z) =
        encodeZetaTable (d.ctx.cfg.cap + 1) (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell
          (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot := by
      rw [← hZ_eq]; exact hrow_r
    have hR_split : Assn.list (pTabs + root * (d.ctx.cfg.tabCap * Z))
          (flatRow tabs (d.ctx.cfg.tabCap * Z) root) =
        Assn.list (pTabs + root * (d.ctx.cfg.tabCap * Z))
          (encodeZetaTable (d.ctx.cfg.cap + 1) (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell
            (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot) *
        Assn.list (pTabs + root * (d.ctx.cfg.tabCap * Z) + esRoot.length * Z)
          ((flatRow tabs (d.ctx.cfg.tabCap * Z) root).drop (esRoot.length * Z)) := by
      conv_lhs => rw [← List.take_append_drop (esRoot.length * Z) (flatRow tabs (d.ctx.cfg.tabCap * Z) root)]
      rw [hrowR_take, Assn.list_append, encodeZetaTable_length, hZ_eq]
    sep_apply hR_split
    have hTroot_le : (Troot esRoot.length : ℤ) ≤ Troot d.ctx.cfg.tabCap :=
      Nat.cast_le.mpr (hroot_mono _ _ hes_cap)
    have hes_ws : esRoot.length * zetaEntryWords (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell +
        zetaEntryWords (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell + 32 < 2 ^ ws := by
      rw [hZ_eq]
      have : esRoot.length * Z ≤ d.ctx.cfg.tabCap * Z := Nat.mul_le_mul_right Z hes_cap
      have : 1 * (d.ctx.cfg.tabCap * Z) ≤ d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have : Z ≤ zetaCfgScrWords d.ctx.cfg := by
        unfold zetaCfgScrWords; dsimp only [Z]; wr_omega
      wr_omega
    have hqOff_eq : 3 + (d.ctx.ell + 1) * (d.ctx.ell + 1) = qOff := by rw [← hhell]
    sep_step from (⟨2 * d.ctx.k + 1, d.ctx.c + d.ctx.ell, d.ctx.ell, d.ctx.cfg.cap + 1,
      d.ctx.AT.adhesion d.ctx.AT.tree.root, esRoot⟩ :
      Σ tw W : ℕ, ℕ × ℕ × Finset ℕ × List (ZetaEntry tw W))
    sep_apply hR_split.symm
    sep_apply (assn_flat_split_row pTabs htl hroot_lt).symm
    have hheap_pack : Assn.list pCfg (encodeZetaCfg d.ctx.cfg) *
        Assn.list d.ctx.cfg.pPar d.ctx.parList *
        Assn.list d.ctx.cfg.pLeft d.ctx.leftList *
        Assn.list d.ctx.cfg.pRight d.ctx.rightList *
        Assn.list d.ctx.cfg.pBagLen d.ctx.blList *
        Assn.list d.ctx.cfg.pBag d.ctx.bagFlat *
        Assn.list d.ctx.cfg.pEdges d.ctx.edgesFlat *
        Assn.list d.ctx.cfg.pDep d.ctx.depList *
        Assn.list d.ctx.cfg.pClState d.ctx.clStateFlat *
        Assn.list d.ctx.cfg.pIsApp d.ctx.isAppList = d.ctx.heap pCfg := rfl
    sep_apply hheap_pack
    sep_step -- return idx
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le pCfg (le_iSup_of_le pOrder (le_iSup_of_le pTabs (le_iSup_of_le pLens
        (le_iSup_of_le pScr (le_iSup_of_le tabs (le_iSup_of_le lens (le_iSup_of_le esRoot le_rfl)))))))) le_rfl)
    have hpost_pure : [pCfg, pOrder, d.ordV.length, root, pTabs, pLens, pScr] =
          [pCfg, pOrder, d.ordV.length, root, pTabs, pLens, pScr] ∧
        tabs.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * d.ctx.cfg.Z) ∧
        lens.length = d.ctx.cfg.cap ∧
        (∀ v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref, ZetaNodeDone d.ctx tabs lens v) ∧
        lens.getD root 0 = esRoot.length ∧
        esRoot.length ≤ d.ctx.cfg.tabCap ∧
        (flatRow tabs (d.ctx.cfg.tabCap * d.ctx.cfg.Z) root).take (esRoot.length * d.ctx.cfg.Z) =
          encodeZetaTable (d.ctx.cfg.cap + 1) (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell
            (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot ∧
        ZetaTableRep (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot
          (zetaDPIso d.ctx.c d.ctx.k d.ctx.ell d.ctx.AT d.ctx.hbin d.ctx.Tpref d.ctx.repMap d.ctx.AT.tree.root) ∧
        idx ≤ esRoot.length ∧
        (∀ j (hj : j < esRoot.length), j < idx →
          ¬ BKCharIso (esRoot[j]'hj).2.2.2 (emptyBKState (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell))) ∧
        (∀ hlt : idx < esRoot.length,
          BKCharIso (esRoot[idx]'hlt).2.2.2 (emptyBKState (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell))) :=
      ⟨rfl, htl, hll, hdone_dp, hrlen, hes_cap, hrowR_take, hrep_r, ‹idx ≤ esRoot.length›,
       ‹∀ j (hj : j < esRoot.length), j < idx → _›, ‹∀ hlt : idx < esRoot.length, _›⟩
    have hcr : (0 : ℤ) ≤ ((d.ordV.length : ℤ) - (d.ordV.length : ℤ)) * (stepC : ℤ) +
        (Troot d.ctx.cfg.tabCap : ℤ) + 85 - 37 - (Troot esRoot.length : ℤ) - 8 := by wr_omega
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc hcr) le_rfl) ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have hrew : (⌜True ∧
        tabs.length = d.ctx.cfg.cap * (d.ctx.cfg.tabCap * Z) ∧
        lens.length = d.ctx.cfg.cap ∧
        (∀ v ∈ dpNodes d.ctx.AT.tree d.ctx.Tpref, ZetaNodeDone d.ctx tabs lens v) ∧
        lens.getD root 0 = esRoot.length ∧
        esRoot.length ≤ d.ctx.cfg.tabCap ∧
        (flatRow tabs (d.ctx.cfg.tabCap * Z) root).take (esRoot.length * Z) =
          encodeZetaTable (d.ctx.cfg.cap + 1) (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) d.ctx.ell
            (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot ∧
        ZetaTableRep (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell) (d.ctx.AT.adhesion d.ctx.AT.tree.root) esRoot
          (zetaDPIso d.ctx.c d.ctx.k d.ctx.ell d.ctx.AT d.ctx.hbin d.ctx.Tpref d.ctx.repMap d.ctx.AT.tree.root) ∧
        idx ≤ esRoot.length ∧
        (∀ j (hj : j < esRoot.length), j < idx →
          ¬ BKCharIso (esRoot[j]'hj).2.2.2 (emptyBKState (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell))) ∧
        (∀ hlt : idx < esRoot.length,
          BKCharIso (esRoot[idx]'hlt).2.2.2 (emptyBKState (2 * d.ctx.k + 1) (d.ctx.c + d.ctx.ell)))⌝ : Assn) = 1 := by
      rw [← Assn.pure_true]; congr 1
      exact propext ⟨fun _ => trivial, fun _ => ⟨trivial, hpost_pure.2⟩⟩
    rw [hrew, one_mul]; exact le_of_eq (by unfold ZetaTDCtx.heap; ac_rfl)
  · rw [ZetaDPOnTDInv_def]; exact ⟨Nat.zero_le _, htabs0, hlens0, fun _ h => by simp at h⟩

/-! ### 3. Composed Deterministic Module `zetaNodeMod` -/

/-- Parameter-free deterministic module for concrete per-node `zetaDP` execution and the full
bottom-up `zetaDPOnTD` driver. -/
def zetaNodeMod : Module String :=
  ⟨[
    ("zetaNodeApp", fun i => zetaNodeApp (i "tdAdhesion") (i "zetaStepApp")),
    ("zetaNodeAppCfg", fun i => zetaNodeAppCfg (i "zetaNodeApp")),
    ("zetaNodeLeaf", fun i => zetaNodeLeaf (i "tdAdhesion") (i "zetaStepLeaf")),
    ("zetaNodeLeafCfg", fun i => zetaNodeLeafCfg (i "zetaNodeLeaf")),
    ("zetaNodeOne", fun i => zetaNodeOne (i "zetaStepOne")),
    ("zetaNodeOneCfg", fun i => zetaNodeOneCfg (i "tdAdhesion") (i "zetaNodeOne")),
    ("zetaNodeTwo", fun i => zetaNodeTwo (i "zetaStepTwo")),
    ("zetaNodeTwoCfg", fun i => zetaNodeTwoCfg (i "tdAdhesion") (i "zetaNodeTwo")),
    ("zetaNodeStepL", fun i => zetaNodeStepL (i "zetaNodeOneCfg") (i "zetaNodeTwoCfg")),
    ("zetaNodeStepNoL", fun i => zetaNodeStepNoL (i "zetaNodeLeafCfg") (i "zetaNodeOneCfg")),
    ("zetaNodeStep", fun i => zetaNodeStep (i "zetaNodeAppCfg") (i "zetaNodeStepL") (i "zetaNodeStepNoL")),
    ("zetaDPOnTD", fun i => zetaDPOnTD (i "zetaNodeStep") (i "zetaFindRoot"))
  ]⟩

theorem zetaNodeMod_noRand : zetaNodeMod.NoRand := by
  unfold zetaNodeMod; wram_no_rand

private lemma node_cost_app (Ka K : ℕ) (tw W c ell capTab : ℕ) :
    Ka * (ell + 1 + 1) + K * (clMaxStates c ell * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab) + 1) + 300 ≤
      (3 * Ka + K + 450) * zetaNodeStepCost tw W c ell capTab := by
  wr_set cStep := zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab
  have h1 : ell + 1 + 1 ≤ 2 * zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only; wr_omega
  have h2 : clMaxStates c ell * cStep + 1 ≤ zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only
    have hmul : clMaxStates c ell * cStep ≤ (clMaxStates c ell + capTab * capTab + 1) * (cStep + 1) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    dsimp only [cStep] at hmul ⊢; wr_omega
  have h3 : 1 ≤ zetaNodeStepCost tw W c ell capTab := zetaNodeStepCost_pos _ _ _ _ _
  have hm1 := Nat.mul_le_mul_left Ka h1
  have hm2 := Nat.mul_le_mul_left K h2
  wr_nlinarith

private lemma node_cost_leaf (Ka K : ℕ) (tw W c ell capTab : ℕ) :
    Ka * (ell + 1 + 1) + K * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab + 1) + 320 ≤
      (3 * Ka + K + 450) * zetaNodeStepCost tw W c ell capTab := by
  wr_set cStep := zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab
  have h1 : ell + 1 + 1 ≤ 2 * zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only; wr_omega
  have h2 : cStep + 1 ≤ zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only
    have hmul : 1 * (cStep + 1) ≤ (clMaxStates c ell + capTab * capTab + 1) * (cStep + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    dsimp only [cStep] at hmul ⊢; wr_omega
  have h3 : 1 ≤ zetaNodeStepCost tw W c ell capTab := zetaNodeStepCost_pos _ _ _ _ _
  have hm1 := Nat.mul_le_mul_left Ka h1
  have hm2 := Nat.mul_le_mul_left K h2
  wr_nlinarith

private lemma node_cost_one (Ka K : ℕ) (tw W c ell capTab ly : ℕ) (hly : ly ≤ capTab) :
    2 * (Ka * (ell + 1 + 1)) + K * (ly * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab) + 1) + 360 ≤
      (4 * Ka + K + 450) * zetaNodeStepCost tw W c ell capTab := by
  wr_set cStep := zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab
  have h1 : ell + 1 + 1 ≤ 2 * zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only; wr_omega
  have hly_sq : ly ≤ capTab * capTab := le_trans hly (Nat.le_mul_self capTab)
  have h2 : ly * cStep + 1 ≤ zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only
    have hmul : ly * cStep ≤ (clMaxStates c ell + capTab * capTab + 1) * (cStep + 1) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    dsimp only [cStep] at hmul ⊢; wr_omega
  have h3 : 1 ≤ zetaNodeStepCost tw W c ell capTab := zetaNodeStepCost_pos _ _ _ _ _
  have hm1 := Nat.mul_le_mul_left Ka h1
  have hm2 := Nat.mul_le_mul_left K h2
  wr_nlinarith

private lemma node_cost_two (Ka K : ℕ) (tw W c ell capTab : ℕ) :
    3 * (Ka * (ell + 1 + 1)) + K * (capTab * (capTab * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab) + 1) + 1) + 400 ≤
      (6 * Ka + 2 * K + 450) * zetaNodeStepCost tw W c ell capTab := by
  wr_set cStep := zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab
  have h1 : ell + 1 + 1 ≤ 2 * zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only; wr_omega
  have h2 : capTab * (capTab * cStep + 1) + 1 ≤ 2 * zetaNodeStepCost tw W c ell capTab := by
    unfold zetaNodeStepCost; dsimp only
    have heq : capTab * (capTab * cStep + 1) = (capTab * capTab) * cStep + capTab := by ring
    have hcap_le : capTab ≤ capTab * capTab := Nat.le_mul_self capTab
    have hmul : (capTab * capTab) * (cStep + 1) ≤ (clMaxStates c ell + capTab * capTab + 1) * (cStep + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have hmul' : (capTab * capTab) * cStep + capTab * capTab = (capTab * capTab) * (cStep + 1) := by ring
    dsimp only [cStep] at heq hmul hmul' ⊢; wr_omega
  have h3 : 1 ≤ zetaNodeStepCost tw W c ell capTab := zetaNodeStepCost_pos _ _ _ _ _
  have hm1 := Nat.mul_le_mul_left Ka h1
  have hm2 := Nat.mul_le_mul_left K h2
  wr_nlinarith

universe u

/-- The node step `zetaNodeStep` and the closure DP `zetaDPOnTD` meet their specifications, each
with one constant independent of word size, program, placement, and vertex type `V`, given the
multiplicative constant `Ka` for `"tdAdhesion"`. -/
theorem zetaNodeMod_meetsO (Ka : ℕ) :
    ∃ Kstep Kdp : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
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
      zetaStepMod.Placed prog idx →
      Meets ws prog (idx "tdAdhesion")
        ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Ka * (B + 1)) →
      zetaNodeMod.Placed prog idx →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "zetaNodeStep") ((zetaNodeStepConcreteSpec (V := V) ws).withCost
          fun d _ => Kstep * zetaNodeStepCost d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell
            d.ctx.cfg.tabCap)) ∧
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog (idx "zetaDPOnTD") ((zetaDPOnTDSpec (V := V) ws).withCost fun d _ =>
          Kdp * (d.ordV.length *
            zetaNodeStepCost d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap +
            d.ctx.cfg.tabCap + 1))) := by
  obtain ⟨Kapp, Kleaf, Kone, Ktwo, hzsM⟩ := zetaStepMod_meets_unif
  obtain ⟨_, Kfr, _, hdpM⟩ := zetaDPMod_meets_unif
  let Kmax := max (max Kapp Kleaf) (max Kone Ktwo)
  let Kstep := 6 * Ka + 2 * Kmax + 500
  refine ⟨Kstep + 120, Kstep + Kfr + 300,
    fun {ws prog idx} ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze hzs hKa hzn => ?_⟩
  have ⟨hApp, hLeaf, hOne, hTwo⟩ :=
    hzsM (ws := ws) ha ht hbkc hbkk hbkp hbks hbkt hcl hz hzh hze hzs
  have ⟨_, hKfr, _⟩ := hdpM (ws := ws) ha ht hbkc hbkk hz
  have hna0 := zetaNodeApp_meets (Tadh := fun B => Ka * (B + 1))
    (Tapp := fun tw W c ell capTab =>
      Kapp * (clMaxStates c ell * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab) +
        1))
    (hzn "zetaNodeApp" (fun i => zetaNodeApp (i "tdAdhesion") (i "zetaStepApp"))
      (by first | mem_step | simp [zetaNodeMod]))
    hKa hApp
  have hna : Meets ws prog (idx "zetaNodeAppCfg") ((zetaNodeAppSpec ws).withCost fun d _ =>
      Kstep * zetaNodeStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaNodeAppCfg_meets
      (hzn "zetaNodeAppCfg" (fun i => zetaNodeAppCfg (i "zetaNodeApp"))
        (by first | mem_step | simp [zetaNodeMod])) hna0).withCost_mono fun d _ => by
      have hle : Kapp ≤ Kmax := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 := node_cost_app Ka Kapp d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
      have h2 : (3 * Ka + Kapp + 450) ≤ Kstep := by wr_omega
      exact le_trans (by wr_omega) (le_trans h1 (Nat.mul_le_mul_right _ h2))
  have hnl0 := zetaNodeLeaf_meets (Tadh := fun B => Ka * (B + 1))
    (Tleaf := fun tw W ell capTab =>
      Kleaf * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab + 1))
    (hzn "zetaNodeLeaf" (fun i => zetaNodeLeaf (i "tdAdhesion") (i "zetaStepLeaf"))
      (by first | mem_step | simp [zetaNodeMod]))
    hKa hLeaf
  have hnl : Meets ws prog (idx "zetaNodeLeafCfg") ((zetaNodeLeafSpec ws).withCost fun d _ =>
      Kstep * zetaNodeStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaNodeLeafCfg_meets
      (hzn "zetaNodeLeafCfg" (fun i => zetaNodeLeafCfg (i "zetaNodeLeaf"))
        (by first | mem_step | simp [zetaNodeMod])) hnl0).withCost_mono fun d _ => by
      have hle : Kleaf ≤ Kmax := le_trans (le_max_right _ _) (le_max_left _ _)
      have h1 := node_cost_leaf Ka Kleaf d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
      have h2 : (3 * Ka + Kleaf + 450) ≤ Kstep := by wr_omega
      exact le_trans (by wr_omega) (le_trans h1 (Nat.mul_le_mul_right _ h2))
  have hno0 := zetaNodeOne_meets
    (Tone := fun tw W ell capTab ly =>
      Kone * (ly * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab) + 1))
    (hzn "zetaNodeOne" (fun i => zetaNodeOne (i "zetaStepOne"))
      (by first | mem_step | simp [zetaNodeMod]))
    hOne fun _ _ _ _ _ _ hle =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 1)
  have hno : Meets ws prog (idx "zetaNodeOneCfg") ((zetaNodeOneSpec ws).withCost fun d _ =>
      Kstep * zetaNodeStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaNodeOneCfg_meets (Tadh := fun B => Ka * (B + 1))
      (hzn "zetaNodeOneCfg" (fun i => zetaNodeOneCfg (i "tdAdhesion") (i "zetaNodeOne"))
        (by first | mem_step | simp [zetaNodeMod]))
      hKa hno0).withCost_mono fun d _ => by
      have hle : Kone ≤ Kmax := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 := node_cost_one Ka Kone d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
        d.cfg.tabCap le_rfl
      have h2 : (4 * Ka + Kone + 450) ≤ Kstep := by wr_omega
      exact le_trans (by wr_omega) (le_trans h1 (Nat.mul_le_mul_right _ h2))
  have hnt0 := zetaNodeTwo_meets
    (Ttwo := fun tw W ell capTab ly lz =>
      Ktwo * (ly * (lz * (zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab) + 1) + 1))
    (hzn "zetaNodeTwo" (fun i => zetaNodeTwo (i "zetaStepTwo"))
      (by first | mem_step | simp [zetaNodeMod]))
    hTwo fun _ _ _ _ _ _ _ _ hly hlz =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul hly (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlz) 1)) 1)
  have hnt : Meets ws prog (idx "zetaNodeTwoCfg") ((zetaNodeTwoSpec ws).withCost fun d _ =>
      Kstep * zetaNodeStepCost d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap) :=
    (zetaNodeTwoCfg_meets (Tadh := fun B => Ka * (B + 1))
      (hzn "zetaNodeTwoCfg" (fun i => zetaNodeTwoCfg (i "tdAdhesion") (i "zetaNodeTwo"))
        (by first | mem_step | simp [zetaNodeMod]))
      hKa hnt0).withCost_mono fun d _ => by
      have hle : Ktwo ≤ Kmax := le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 := node_cost_two Ka Ktwo d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap
      have h2 : (6 * Ka + 2 * Ktwo + 450) ≤ Kstep := by wr_omega
      exact le_trans (by wr_omega) (le_trans h1 (Nat.mul_le_mul_right _ h2))
  -- The constants are now fixed. The rest holds for every `V`.
  have hns := fun (V : Type u) [Fintype V] [DecidableEq V] => zetaNodeStep_meets (V := V)
    (Tstep := fun tw W c ell capTab => Kstep * zetaNodeStepCost tw W c ell capTab)
    (hzn "zetaNodeStep"
      (fun i => zetaNodeStep (i "zetaNodeAppCfg") (i "zetaNodeStepL") (i "zetaNodeStepNoL"))
      (by first | mem_step | simp [zetaNodeMod]))
    hna
    (zetaNodeStepL_meets (V := V)
      (Tstep := fun tw W c ell capTab => Kstep * zetaNodeStepCost tw W c ell capTab)
      (hzn "zetaNodeStepL" (fun i => zetaNodeStepL (i "zetaNodeOneCfg") (i "zetaNodeTwoCfg"))
        (by first | mem_step | simp [zetaNodeMod]))
      hno hnt)
    (zetaNodeStepNoL_meets (V := V)
      (Tstep := fun tw W c ell capTab => Kstep * zetaNodeStepCost tw W c ell capTab)
      (hzn "zetaNodeStepNoL"
        (fun i => zetaNodeStepNoL (i "zetaNodeLeafCfg") (i "zetaNodeOneCfg"))
        (by first | mem_step | simp [zetaNodeMod]))
      hnl hno)
  refine ⟨fun V _ _ => (hns V).withCost_mono fun d _ => ?_, fun V _ _ => ?_⟩
  · have h1 := zetaNodeStepCost_pos d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell
      d.ctx.cfg.tabCap
    wr_nlinarith
  have hdp := zetaDPOnTD_meets (V := V)
    (Tnode := fun tw W c ell capTab => Kstep * zetaNodeStepCost tw W c ell capTab + 120)
    (Troot := fun len => Kfr * (len + 1))
    (hzn "zetaDPOnTD" (fun i => zetaDPOnTD (i "zetaNodeStep") (i "zetaFindRoot"))
      (by first | mem_step | simp [zetaNodeMod]))
    (hns V) hKfr fun _ _ hle => Nat.mul_le_mul_left _ (by wr_omega)
  refine hdp.withCost_mono fun d _ => ?_
  wr_set S := zetaNodeStepCost d.ctx.cfg.tw d.ctx.cfg.W d.ctx.cfg.c d.ctx.cfg.ell d.ctx.cfg.tabCap
  wr_set L := d.ordV.length
  wr_set T := d.ctx.cfg.tabCap
  have hS : 1 ≤ S := zetaNodeStepCost_pos _ _ _ _ _
  have h1 : Kstep * S + 120 + 60 ≤ (Kstep + 180) * S := by wr_nlinarith
  have h2 := Nat.mul_le_mul_left L h1
  have h3 : L * ((Kstep + 180) * S) = (Kstep + 180) * (L * S) := by ring
  have h4 : Kfr * (T + 1) ≤ (Kfr + 120) * (T + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have h5 : (Kstep + Kfr + 300) * (L * S + T + 1) =
      (Kstep + Kfr + 300) * (L * S) + (Kstep + Kfr + 300) * (T + 1) := by ring
  have h6 : (Kstep + 180) * (L * S) ≤ (Kstep + Kfr + 300) * (L * S) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h7 : Kfr * (T + 1) + 120 ≤ (Kstep + Kfr + 300) * (T + 1) := by wr_nlinarith
  wr_omega


end ZetaNodeDriver

end MinorDecomp.Dyn
