module

public import MinorDecomp.Dyn.WramZetaDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# `zetaDP` Node Scratch Layout, Config Block, and Appendix / Leaf Wrappers (`WramZetaNode0`)

Provides the shared math, scratch layout, 22-word `ZetaCfg` read-only descriptor, and verified
appendix/leaf node wrappers for `zetaNodeStep` (`[Dyn2023, Lemma 4.23, Step 1]`):

* `ZetaCfg` stores the precomputed dimensions (`Z`, `qW`, `E`, `clRowW`, `capOut`, `evalScrW`,
  `insScrW`) as plain `ℕ` fields (constrained by `ZetaCfg.DimsValid`).
* `zetaNodeAppCfg` / `zetaNodeLeafCfg` unpack `pCfg` and split `pScr` into the 8 scratch buffers,
  delegating the 6-statement core transition to `zetaNodeApp` / `zetaNodeLeaf`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Config Block, Scratch Layout, and Root-Optimality Bridge -/

section ZetaNodeMath

/-- Read-only 22-word configuration block passed to `zetaNodeStep`, `zetaDPOnTD`, and
`zetaTraceback`, storing precomputed dimensions and in-place base addresses of the TD arrays. -/
structure ZetaCfg where
  tw : ℕ
  W : ℕ
  c : ℕ
  ell : ℕ
  cap : ℕ
  tabCap : ℕ
  Z : ℕ
  qW : ℕ
  E : ℕ
  clRowW : ℕ
  capOut : ℕ
  evalScrW : ℕ
  insScrW : ℕ
  pPar : ℕ
  pLeft : ℕ
  pRight : ℕ
  pBagLen : ℕ
  pBag : ℕ
  pEdges : ℕ
  pDep : ℕ
  pClState : ℕ
  pIsApp : ℕ

/-- Dimension consistency predicate for `ZetaCfg`. -/
def ZetaCfg.DimsValid (cfg : ZetaCfg) : Prop :=
  cfg.Z = zetaEntryWords cfg.tw cfg.W cfg.ell ∧
  cfg.qW = bkStateWords cfg.tw cfg.W ∧
  cfg.E = clEntryWords cfg.c cfg.ell ∧
  cfg.clRowW = clStateRowWords cfg.c cfg.ell ∧
  bkMaxStates cfg.tw cfg.W ≤ cfg.capOut ∧
  cfg.evalScrW = zetaEvalScrWords cfg.tw cfg.W ∧
  cfg.insScrW = zetaInsScrWords cfg.tw cfg.W ∧
  zetaMaxEntries cfg.tw cfg.W cfg.ell ≤ cfg.tabCap

/-- Total scratch words required by `zetaNodeStep` and `zetaDPOnTD`. -/
def zetaCfgScrWords (cfg : ZetaCfg) : ℕ :=
  3 * (cfg.ell + 1) + (cfg.ell + 1) * (cfg.ell + 1) +
    cfg.capOut * cfg.qW + cfg.Z + cfg.evalScrW + cfg.insScrW

/-- Flat 22-word encoding of a `ZetaCfg`. -/
def encodeZetaCfg (cfg : ZetaCfg) : List ℕ :=
  [ cfg.tw, cfg.W, cfg.c, cfg.ell, cfg.cap, cfg.tabCap,
    cfg.Z, 3 + (cfg.ell + 1) * (cfg.ell + 1), cfg.qW, cfg.E, cfg.clRowW,
    cfg.capOut * cfg.qW, cfg.evalScrW,
    cfg.pPar, cfg.pLeft, cfg.pRight, cfg.pBagLen, cfg.pBag, cfg.pEdges,
    cfg.pDep, cfg.pClState, cfg.pIsApp ]

lemma encodeZetaCfg_length (cfg : ZetaCfg) : (encodeZetaCfg cfg).length = 22 := rfl

lemma assn_zetaCfgScr_split (pScr : ℕ) (cfg : ZetaCfg) :
    let B := cfg.ell + 1
    let capOutQ := cfg.capOut * cfg.qW
    Assn.block pScr (zetaCfgScrWords cfg) =
      Assn.block pScr B *
      Assn.block (pScr + B) B *
      Assn.block (pScr + B + B) B *
      Assn.block (pScr + 3 * B) (B * B) *
      Assn.block (pScr + 3 * B + B * B) capOutQ *
      Assn.block (pScr + 3 * B + B * B + capOutQ) cfg.Z *
      Assn.block (pScr + 3 * B + B * B + capOutQ + cfg.Z) cfg.evalScrW *
      Assn.block (pScr + 3 * B + B * B + capOutQ + cfg.Z + cfg.evalScrW) cfg.insScrW := by
  intro B capOutQ
  unfold zetaCfgScrWords
  have h3B : 3 * B = B + B + B := by wr_omega
  change Assn.block pScr (((((3 * B + B * B) + capOutQ) + cfg.Z) + cfg.evalScrW) + cfg.insScrW) = _
  simp only [Assn.block_add]
  have hsplit3 : Assn.block pScr (3 * B) =
      Assn.block pScr B * Assn.block (pScr + B) B * Assn.block (pScr + B + B) B := by
    rw [h3B, Assn.block_add, Assn.block_add]
    simp only [Nat.add_assoc]
  rw [hsplit3]
  have h1 : pScr + (3 * B + B * B) = pScr + 3 * B + B * B := by wr_omega
  have h2 : pScr + (3 * B + B * B + capOutQ) = pScr + 3 * B + B * B + capOutQ := by wr_omega
  have h3 : pScr + (3 * B + B * B + capOutQ + cfg.Z) = pScr + 3 * B + B * B + capOutQ + cfg.Z := by wr_omega
  have h4 : pScr + (3 * B + B * B + capOutQ + cfg.Z + cfg.evalScrW) =
      pScr + 3 * B + B * B + capOutQ + cfg.Z + cfg.evalScrW := by wr_omega
  rw [h1, h2, h3, h4]

lemma repack_adh_block (pOut B : ℕ) {S : Finset ℕ} (hcard : S.card ≤ B) :
    Assn.list pOut (S.sort (· ≤ ·)) * Assn.block (pOut + S.card) (B - S.card) ≤
      Assn.block pOut B := by
  have h1 := Assn.list_le_block (a := pOut) (Finset.length_sort (s := S) (r := (· ≤ ·)))
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (pOut + S.card) (B - S.card)))
  rw [← Assn.block_add, Nat.add_sub_of_le hcard] at h2
  exact h2

lemma zeta_tab_row_to_block (pRow n : ℕ) (row : List ℕ) (hlen : row.length = n) :
    Assn.list pRow row ≤ Assn.block pRow n :=
  Assn.list_le_block hlen

/-- Split a populated `pTabs` row `row` into its active prefix `encodeZetaTable ... es` and
trailing padding. -/
lemma assn_zeta_row_split {L tw W ell : ℕ} (pRow : ℕ) (adh : Finset ℕ)
    (es : List (ZetaEntry tw W)) (row : List ℕ)
    (htake : row.take (es.length * zetaEntryWords tw W ell) = encodeZetaTable L tw W ell adh es) :
    Assn.list pRow row =
      Assn.list pRow (encodeZetaTable L tw W ell adh es) *
      Assn.list (pRow + es.length * zetaEntryWords tw W ell)
        (row.drop (es.length * zetaEntryWords tw W ell)) := by
  conv_lhs => rw [← List.take_append_drop (es.length * zetaEntryWords tw W ell) row]
  rw [htake, Assn.list_append, encodeZetaTable_length]

/-- Uniform per-node cost function for `zetaNodeStep` (`O_{k,c,ℓ}(1)`). -/
def zetaNodeStepCost (tw W c ell capTab : ℕ) : ℕ :=
  let cStep := zetaEvalCost tw W ell + zetaInsBatCostCap tw W ell capTab
  (clMaxStates c ell + capTab * capTab + 1) * (cStep + 1) + (ell + 1) + 1

lemma zetaNodeStepCost_pos (tw W c ell capTab : ℕ) : 1 ≤ zetaNodeStepCost tw W c ell capTab := by
  unfold zetaNodeStepCost; dsimp only; wr_omega

end ZetaNodeMath

/-! ## Section 2: Appendix and Leaf Node Wrappers -/

section ZetaNodeAppLeaf

/-! ### 2.1 `zetaNodeApp` & `zetaNodeAppCfg` -/

/-- Core 6-statement appendix node transition taking pre-split scratch pointers directly. -/
wram_def zetaNodeApp (adhP stepAppP : ℕ)
    (tw, W, c, ell, cap, tabCap, Z, qW, E, S_cl,
     pPar, pBagLen, pBag, pDep, pClState, pTabs, pLens,
     pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, u) {
  kX := adhP(pPar, pBagLen, pBag, cap, ell + 1, u, pAdhX)
  depU := mem[pDep + u]
  pClRow := pClState + u * S_cl
  pTabU := pTabs + u * (tabCap * Z)
  lenOut := stepAppP(tw, W, c, ell, E, qW, pTabU, pClRow, pAdhX, kX, depU, cap + 1,
    pWOut, pQOut, pCand, pEvalScr, pInsScr)
  mem[pLens + u] := lenOut
  return 0
}

/-- Config-unpacking and scratch-splitting wrapper for `zetaNodeApp`. -/
wram_def zetaNodeAppCfg (appCoreP : ℕ) (pCfg, pTabs, pLens, pScr, u) {
  tw := mem[pCfg]
  W := mem[pCfg + 1]
  c := mem[pCfg + 2]
  ell := mem[pCfg + 3]
  cap := mem[pCfg + 4]
  tabCap := mem[pCfg + 5]
  Z := mem[pCfg + 6]
  qW := mem[pCfg + 8]
  E := mem[pCfg + 9]
  S_cl := mem[pCfg + 10]
  capOutQ := mem[pCfg + 11]
  evalScrW := mem[pCfg + 12]
  pPar := mem[pCfg + 13]
  pBagLen := mem[pCfg + 16]
  pBag := mem[pCfg + 17]
  pDep := mem[pCfg + 19]
  pClState := mem[pCfg + 20]
  B := ell + 1
  pAdhX := pScr
  pWOut := pScr + 3 * B
  pQOut := pWOut + B * B
  pCand := pQOut + capOutQ
  pEvalScr := pCand + Z
  pInsScr := pEvalScr + evalScrW
  _r := appCoreP(tw, W, c, ell, cap, tabCap, Z, qW, E, S_cl,
    pPar, pBagLen, pBag, pDep, pClState, pTabs, pLens,
    pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, u)
  return 0
}

structure ZetaNodeAppIn where
  cfg : ZetaCfg
  u : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  depList : List ℕ
  clStateFlat : List ℕ
  tabsFlat : List ℕ
  lens : List ℕ
  bu : Finset ℕ
  bp : Finset ℕ
  R : ClosureState

def ZetaNodeAppIn.Pre (ws : ℕ) (d : ZetaNodeAppIn) : Prop :=
  let B := d.cfg.ell + 1
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧
  d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧
  d.bagFlat.length = d.cfg.cap * B ∧ d.depList.length = d.cfg.cap ∧
  d.clStateFlat.length = d.cfg.cap * d.cfg.clRowW ∧
  d.tabsFlat.length = d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ∧ d.lens.length = d.cfg.cap ∧
  d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap ∧
  (d.parList.getD d.u d.cfg.cap < d.cfg.cap →
    d.parList.getD d.u d.cfg.cap ≠ d.u ∧
    d.blList.getD d.u 0 = d.bu.card ∧ d.bu.card ≤ B ∧
    flatRow d.bagFlat B d.u = encodeBagRow B d.bu ∧
    d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
    flatRow d.bagFlat B (d.parList.getD d.u d.cfg.cap) = encodeBagRow B d.bp) ∧
  clMaxVerts d.cfg.c d.cfg.ell ≤ d.cfg.W + 1 ∧
  clStateRowRep d.cfg.c d.cfg.ell X d.R (flatRow d.clStateFlat d.cfg.clRowW d.u) ∧
  (∀ p ∈ d.R, p.1 + d.depList.getD d.u 0 * (p.2.verts.card - X.card) < 2 ^ ws) ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * d.cfg.clRowW + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + (d.cfg.c + d.cfg.ell + 1) * (d.cfg.c + d.cfg.ell + 1) + 512 < 2 ^ ws

def ZetaNodeAppIn.Post (d : ZetaNodeAppIn) (rowU : List ℕ)
    (es : List (ZetaEntry d.cfg.tw d.cfg.W)) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
  rowU.length = d.cfg.tabCap * d.cfg.Z ∧
  es.length ≤ d.cfg.tabCap ∧
  rowU.take (es.length * d.cfg.Z) =
      encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ∧
  ∃ qs : List (ℕ × FinGraph),
    ClStateRep d.cfg.c d.cfg.ell X qs d.R ∧
    ZetaTableRep d.cfg.tw d.cfg.W X es
      (zetaStepAppFn d.cfg.tw d.cfg.W (d.depList.getD d.u 0) X qs qs.length)

noncomputable def zetaNodeAppCoreSpec (ws : ℕ) : Spec ZetaNodeAppIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.c, d.cfg.ell, d.cfg.cap, d.cfg.tabCap, d.cfg.Z, d.cfg.qW,
          d.cfg.E, d.cfg.clRowW, d.cfg.pPar, d.cfg.pBagLen, d.cfg.pBag, d.cfg.pDep, d.cfg.pClState,
          pTabs, pLens, pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u] ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pAdhX B *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args _ =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (rowU : List ℕ) (es : List (ZetaEntry d.cfg.tw d.cfg.W)),
      let B := d.cfg.ell + 1
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.c, d.cfg.ell, d.cfg.cap, d.cfg.tabCap, d.cfg.Z, d.cfg.qW,
          d.cfg.E, d.cfg.clRowW, d.cfg.pPar, d.cfg.pBagLen, d.cfg.pBag, d.cfg.pDep, d.cfg.pClState,
          pTabs, pLens, pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u] ∧ d.Post rowU es⌝ *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.block pAdhX B *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaNodeAppSpec (ws : ℕ) : Spec ZetaNodeAppIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u] ∧ d.Pre ws⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pScr (zetaCfgScrWords d.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ)
      (rowU : List ℕ) (es : List (ZetaEntry d.cfg.tw d.cfg.W)),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u] ∧ d.Post rowU es⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.block pScr (zetaCfgScrWords d.cfg)

theorem zetaNodeApp_meets {ws : ℕ} {prog : Program} {f adhP stepAppP : ℕ}
    {Tadh : ℕ → ℕ} {Tapp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeApp adhP stepAppP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (happ : Meets ws prog stepAppP ((zetaStepAppSpec ws).withCost fun d _ =>
      Tapp d.tw d.W d.c d.ell d.capTab)) :
    Meets ws prog f ((zetaNodeAppCoreSpec ws).withCost fun d _ =>
      Tadh (d.cfg.ell + 1) + Tapp d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell d.cfg.tabCap + 100) := by
  sep_enter d with hpre
  rcases hpre with ⟨hdims, hu, hplen, hbllen, hbaglen, hdeplen, hcllen, htablen, hlenslen,
    hpar_le, hpar_data, hMW, hclRow, hdep_ws, hws⟩
  sep_words
  wr_set B := d.cfg.ell + 1
  wr_set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cfg.cap * B ≤ d.cfg.cap * (B * B) := Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hScl_le : d.cfg.clRowW ≤ d.cfg.cap * d.cfg.clRowW := by
    simpa using Nat.mul_le_mul_right d.cfg.clRowW hcap_pos
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hScl_pos : 0 < d.cfg.clRowW := by rw [hdims.2.2.2.1]; have := clStateRowWords_ge_two d.cfg.c d.cfg.ell; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hpDep_u : d.cfg.pDep + d.u < 2 ^ ws := by
    have := ‹d.depList ≠ [] → d.cfg.pDep + d.depList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLens_u : pLens + d.u < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have huScl_lt : d.u * d.cfg.clRowW < d.cfg.cap * d.cfg.clRowW := Nat.mul_lt_mul_of_pos_right hu hScl_pos
  have hpCl_u : d.cfg.pClState + d.u * d.cfg.clRowW < 2 ^ ws := by
    have := ‹d.clStateFlat ≠ [] → d.cfg.pClState + d.clStateFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hcllen]; exact Nat.mul_pos hcap_pos hScl_pos)); wr_omega
  have huTab_lt : d.u * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hcapTab_pos hZ_pos)
  have hpTab_u : pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos))); wr_omega
  have hXleB : X.card ≤ B := by
    dsimp only [X]; split_ifs with h
    · simp
    · have hlt : d.parList.getD d.u d.cfg.cap < d.cfg.cap := by wr_omega
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hpar_data hlt).2.2.1
  have hws_adh : d.cfg.cap * (d.cfg.ell + 1) + 2 * (d.cfg.ell + 1) + 32 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; dsimp only [B] at hcapB_le hws; wr_omega
  have hws_app_plain : d.cfg.tabCap * d.cfg.Z + d.cfg.capOut * d.cfg.qW +
      d.cfg.evalScrW + d.cfg.insScrW + d.cfg.Z +
      (d.cfg.c + d.cfg.ell + 1) * (d.cfg.c + d.cfg.ell + 1) +
      (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.clRowW + 256 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; dsimp only [B] at hws htab_le hScl_le; wr_omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws; wr_omega
  have huScl_ws : d.u * d.cfg.clRowW < 2 ^ ws := by wr_omega
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by wr_omega
  have huTab_ws : d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by wr_omega
  have hL_ws : d.cfg.cap + 1 < 2 ^ ws := by
    have := Nat.le_mul_of_pos_right d.cfg.cap (by wr_omega : 0 < d.cfg.ell + 1); wr_omega
  clear hws htab_le hScl_le hcapB_le hB_le_BB
  sep_step from (d.cfg.cap, B, d.u, d.parList, d.blList, d.bagFlat, d.bu, d.bp)
  sep_step -- depU := mem[pDep + u]
  have hdepU_eq : depU = d.depList.getD d.u 0 := by
    rw [hdepU, List.getD_eq_getElem _ 0 (by wr_omega)]
  subst depU
  sep_step -- pClRow := pClState + u * S_cl
  subst pClRow
  sep_step -- pTabU := pTabs + u * (tabCap * Z)
  subst pTabU
  sep_apply (assn_flat_split_row d.cfg.pClState hcllen hu)
  sep_apply (assn_flat_split_row pTabs htablen hu)
  have hrowU_len : (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).length = d.cfg.tabCap * d.cfg.Z :=
    flatRow_length htablen hu
  sep_apply (zeta_tab_row_to_block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (d.cfg.tabCap * d.cfg.Z) _ hrowU_len)
  rcases hdims with ⟨hZeq, hqWeq, hEeq, hScleq, hcapOut_le, hEvWeq, hInsWeq, hcapTab_le⟩
  have hws_app : d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      clMaxVerts d.cfg.c d.cfg.ell * clMaxVerts d.cfg.c d.cfg.ell +
      (d.cfg.ell + 1) * (d.cfg.ell + 1) + clStateRowWords d.cfg.c d.cfg.ell + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq, ← hScleq]; exact hws_app_plain
  sep_apply (show Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (d.cfg.tabCap * d.cfg.Z) =
    Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) from by rw [hZeq])
  sep_apply (show Assn.block pQOut (d.cfg.capOut * d.cfg.qW) =
    Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) from by rw [hqWeq])
  sep_apply (show Assn.block pCand d.cfg.Z =
    Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) from by rw [hZeq])
  sep_apply (show Assn.block pEvalScr d.cfg.evalScrW =
    Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr d.cfg.insScrW =
    Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by rw [hInsWeq])
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.c, d.cfg.ell, X, d.depList.getD d.u 0, d.R,
    flatRow d.clStateFlat d.cfg.clRowW d.u, d.cfg.tabCap, d.cfg.capOut, d.cfg.cap + 1⟩ :
    ZetaStepAppIn)
  subst lenOut
  sep_apply (show Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) =
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) from by rw [hqWeq])
  sep_apply (show Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) =
    Assn.block pCand d.cfg.Z from by rw [hZeq])
  sep_apply (show Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) =
    Assn.block pEvalScr d.cfg.evalScrW from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.block pInsScr d.cfg.insScrW from by rw [hInsWeq])
  sep_step -- mem[pLens + u] := lenOut
  sep_apply (show Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
      ((d.cfg.tabCap - es.length) * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) =
    ⨆ pad : List ℕ, ⌜pad.length = (d.cfg.tabCap - es.length) * d.cfg.Z⌝ *
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad from by rw [hZeq]; rfl)
  sep_words
  wr_set rowU' := encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ++ pad
  have hrowU'_len : rowU'.length = d.cfg.tabCap * d.cfg.Z := by
    dsimp only [rowU']
    rw [List.length_append, encodeZetaTable_length, ← hZeq, ‹pad.length = (d.cfg.tabCap - es.length) * d.cfg.Z›,
      ← Nat.add_mul, Nat.add_sub_of_le ‹es.length ≤ d.cfg.tabCap›]
  have hrowU'_take : rowU'.take (es.length * d.cfg.Z) =
      encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es := by
    dsimp only [rowU']
    rw [List.take_append_of_le_length (by rw [encodeZetaTable_length, ← hZeq]),
      hZeq, ← encodeZetaTable_length (L := d.cfg.cap + 1) (tw := d.cfg.tw) (W := d.cfg.W)
          (ell := d.cfg.ell) (adh := X) (es := es),
      List.take_length]
  have hpost : d.Post rowU' es := ⟨hrowU'_len, ‹es.length ≤ d.cfg.tabCap›, hrowU'_take, ‹∃ qs, _›⟩
  sep_apply (show Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z))
      (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es) *
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad =
    Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) rowU' from by
    dsimp only [rowU']; rw [Assn.list_append, encodeZetaTable_length, ← hZeq])
  sep_apply (assn_flat_set_row pTabs htablen hrowU'_len hu).symm
  sep_apply (assn_flat_split_row d.cfg.pClState hcllen hu).symm
  sep_apply (repack_adh_block pAdhX B hXleB)
  sep_step -- return 0

theorem zetaNodeAppCfg_meets {ws : ℕ} {prog : Program} {f appCoreP : ℕ}
    {Tcore : ZetaNodeAppIn → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeAppCfg appCoreP))
    (hcore : Meets ws prog appCoreP ((zetaNodeAppCoreSpec ws).withCost fun d _ => Tcore d)) :
    Meets ws prog f ((zetaNodeAppSpec ws).withCost fun d _ => Tcore d + 200) := by
  sep_enter d with hpre
  sep_apply (show Assn.block pScr (zetaCfgScrWords d.cfg) =
    ⨆ initScr : List ℕ, ⌜initScr.length = zetaCfgScrWords d.cfg⌝ *
      Assn.list pScr initScr from rfl)
  sep_words
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have hscr_pos : 0 < zetaCfgScrWords d.cfg := by unfold zetaCfgScrWords; wr_omega
  have hscr_end : pScr + zetaCfgScrWords d.cfg ≤ 2 ^ ws := by
    have := ‹initScr ≠ [] → pScr + initScr.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hws_pre := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hins_pos : 1 ≤ d.cfg.insScrW := by rw [hpre.1.2.2.2.2.2.2.1]; unfold zetaInsScrWords bkMaxNodes; wr_omega
  have hscr_sum : pScr + (3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW) ≤ 2 ^ ws := hscr_end
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have h3B_ws : 3 * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have hBB_ws : (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have hpWOut_ws : pScr + 3 * (d.cfg.ell + 1) < 2 ^ ws := by wr_omega
  have hpQOut_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by wr_omega
  have hpCand_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW < 2 ^ ws := by wr_omega
  have hpEval_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws := by wr_omega
  have hpIns_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws := by wr_omega
  sep_apply (Assn.list_le_block (a := pScr) ‹initScr.length = zetaCfgScrWords d.cfg›)
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  clear hws_pre hscr_sum hscr_end hscr_pos hins_pos
  sep_step -- tw
  sep_step -- W
  sep_step -- c
  sep_step -- ell
  sep_step -- cap
  sep_step -- tabCap
  sep_step -- Z
  sep_step -- qW
  sep_step -- E
  sep_step -- S_cl
  sep_step -- capOutQ
  sep_step -- evalScrW
  sep_step -- pPar
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pDep
  sep_step -- pClState
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at htw hW hc hell hcap htabCap hZ hqW hE hS_cl hcapOutQ hevalScrW hpPar hpBagLen hpBag hpDep hpClState
  subst tw; subst W; subst c; subst ell; subst cap; subst tabCap
  subst Z; subst qW; subst E; subst S_cl; subst capOutQ; subst evalScrW
  subst pPar; subst pBagLen; subst pBag; subst pDep; subst pClState
  sep_step -- B := ell + 1
  subst B
  sep_step -- pAdhX := pScr
  sep_step -- pWOut := pScr + 3 * B
  subst pWOut
  sep_step -- pQOut := pWOut + B * B
  subst pQOut
  sep_step -- pCand := pQOut + capOutQ
  subst pCand
  sep_step -- pEvalScr := pCand + Z
  subst pEvalScr
  sep_step -- pInsScr := pEvalScr + evalScrW
  subst pInsScr
  sep_step from d
  sep_apply (assn_zetaCfgScr_split pScr d.cfg).symm
  sep_step -- return 0

/-! ### 2.2 `zetaNodeLeaf` & `zetaNodeLeafCfg` -/

/-- Core 8-statement prefix leaf node transition taking pre-split scratch pointers directly. -/
wram_def zetaNodeLeaf (adhP stepLeafP : ℕ)
    (tw, W, ell, cap, tabCap, Z, qW,
     pPar, pBagLen, pBag, pEdges, pTabs, pLens,
     pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, u) {
  B := ell + 1
  kX := adhP(pPar, pBagLen, pBag, cap, B, u, pAdhX)
  kB := mem[pBagLen + u]
  pBagU := pBag + u * B
  pEdgesU := pEdges + u * (B * B)
  pTabU := pTabs + u * (tabCap * Z)
  lenOut := stepLeafP(tw, W, ell, qW, pTabU, pBagU, kB, pEdgesU, pAdhX, kX,
    pWOut, pQOut, pCand, pEvalScr, pInsScr)
  mem[pLens + u] := lenOut
  return 0
}

/-- Config-unpacking and scratch-splitting wrapper for `zetaNodeLeaf`. -/
wram_def zetaNodeLeafCfg (leafCoreP : ℕ) (pCfg, pTabs, pLens, pScr, u) {
  tw := mem[pCfg]
  W := mem[pCfg + 1]
  ell := mem[pCfg + 3]
  cap := mem[pCfg + 4]
  tabCap := mem[pCfg + 5]
  Z := mem[pCfg + 6]
  qW := mem[pCfg + 8]
  capOutQ := mem[pCfg + 11]
  evalScrW := mem[pCfg + 12]
  pPar := mem[pCfg + 13]
  pBagLen := mem[pCfg + 16]
  pBag := mem[pCfg + 17]
  pEdges := mem[pCfg + 18]
  B := ell + 1
  pAdhX := pScr
  pWOut := pScr + 3 * B
  pQOut := pWOut + B * B
  pCand := pQOut + capOutQ
  pEvalScr := pCand + Z
  pInsScr := pEvalScr + evalScrW
  _r := leafCoreP(tw, W, ell, cap, tabCap, Z, qW,
    pPar, pBagLen, pBag, pEdges, pTabs, pLens,
    pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, u)
  return 0
}

structure ZetaNodeLeafIn where
  cfg : ZetaCfg
  u : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  tabsFlat : List ℕ
  lens : List ℕ
  HB : FinGraph
  bp : Finset ℕ

def ZetaNodeLeafIn.Pre (ws : ℕ) (d : ZetaNodeLeafIn) : Prop :=
  let B := d.cfg.ell + 1
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧
  d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧
  d.bagFlat.length = d.cfg.cap * B ∧ d.edgesFlat.length = d.cfg.cap * (B * B) ∧
  d.tabsFlat.length = d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ∧ d.lens.length = d.cfg.cap ∧
  d.HB.IsCanonical ∧ d.HB.verts.card ≤ B ∧ B ≤ d.cfg.W + 1 ∧
  d.blList.getD d.u 0 = d.HB.verts.card ∧
  flatRow d.bagFlat B d.u = encodeBagRow B d.HB.verts ∧
  flatRow d.edgesFlat (B * B) d.u = encodeClAdj B d.HB ∧
  d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap ∧
  (d.parList.getD d.u d.cfg.cap < d.cfg.cap →
    d.parList.getD d.u d.cfg.cap ≠ d.u ∧
    d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
    flatRow d.bagFlat B (d.parList.getD d.u d.cfg.cap) = encodeBagRow B d.bp) ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + 512 < 2 ^ ws

def ZetaNodeLeafIn.Post (d : ZetaNodeLeafIn) (rowU : List ℕ)
    (es : List (ZetaEntry d.cfg.tw d.cfg.W)) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  rowU.length = d.cfg.tabCap * d.cfg.Z ∧
  es.length ≤ d.cfg.tabCap ∧
  rowU.take (es.length * d.cfg.Z) =
      encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ∧
  ∀ hX : X ⊆ d.HB.verts,
    ZetaTableRep d.cfg.tw d.cfg.W X es (zetaStepLeafFn d.cfg.tw d.cfg.W d.HB X hX)

noncomputable def zetaNodeLeafCoreSpec (ws : ℕ) : Spec ZetaNodeLeafIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.cap, d.cfg.tabCap, d.cfg.Z, d.cfg.qW,
          d.cfg.pPar, d.cfg.pBagLen, d.cfg.pBag, d.cfg.pEdges, pTabs, pLens,
          pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u] ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pAdhX B *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args _ =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (rowU : List ℕ) (es : List (ZetaEntry d.cfg.tw d.cfg.W)),
      let B := d.cfg.ell + 1
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.cap, d.cfg.tabCap, d.cfg.Z, d.cfg.qW,
          d.cfg.pPar, d.cfg.pBagLen, d.cfg.pBag, d.cfg.pEdges, pTabs, pLens,
          pAdhX, pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u] ∧ d.Post rowU es⌝ *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.block pAdhX B *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaNodeLeafSpec (ws : ℕ) : Spec ZetaNodeLeafIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u] ∧ d.Pre ws⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.block pScr (zetaCfgScrWords d.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ)
      (rowU : List ℕ) (es : List (ZetaEntry d.cfg.tw d.cfg.W)),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u] ∧ d.Post rowU es⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.block pScr (zetaCfgScrWords d.cfg)

theorem zetaNodeLeaf_meets {ws : ℕ} {prog : Program} {f adhP stepLeafP : ℕ}
    {Tadh : ℕ → ℕ} {Tleaf : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeLeaf adhP stepLeafP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hleaf : Meets ws prog stepLeafP ((zetaStepLeafSpec ws).withCost fun d _ =>
      Tleaf d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaNodeLeafCoreSpec ws).withCost fun d _ =>
      Tadh (d.cfg.ell + 1) + Tleaf d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap + 120) := by
  sep_enter d with hpre
  rcases hpre with ⟨hdims, hu, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data, hws⟩
  sep_words
  wr_set B := d.cfg.ell + 1
  wr_set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  have hB_pos : 0 < B := Nat.succ_pos _
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cfg.cap * B ≤ d.cfg.cap * (B * B) := Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hpBL_u : d.cfg.pBagLen + d.u < 2 ^ ws := by
    have := ‹d.blList ≠ [] → d.cfg.pBagLen + d.blList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLens_u : pLens + d.u < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have huB_lt : d.u * B < d.cfg.cap * B := Nat.mul_lt_mul_of_pos_right hu hB_pos
  have hpBag_u : d.cfg.pBag + d.u * B < 2 ^ ws := by
    have := ‹d.bagFlat ≠ [] → d.cfg.pBag + d.bagFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos hB_pos)); wr_omega
  have huBB_lt : d.u * (B * B) < d.cfg.cap * (B * B) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hB_pos hB_pos)
  have hpEdg_u : d.cfg.pEdges + d.u * (B * B) < 2 ^ ws := by
    have := ‹d.edgesFlat ≠ [] → d.cfg.pEdges + d.edgesFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hB_pos hB_pos))); wr_omega
  have huTab_lt : d.u * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hcapTab_pos hZ_pos)
  have hpTab_u : pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos))); wr_omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hXleB : X.card ≤ B := le_trans (Finset.card_le_card hXB) hHBcard
  have hws_adh : d.cfg.cap * (d.cfg.ell + 1) + 2 * (d.cfg.ell + 1) + 32 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; dsimp only [B] at hcapB_le hws; wr_omega
  have hws_leaf_plain : d.cfg.tabCap * d.cfg.Z + d.cfg.capOut * d.cfg.qW +
      d.cfg.evalScrW + d.cfg.insScrW + d.cfg.Z + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; dsimp only [B] at hws htab_le; wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws; wr_omega
  have hBB_ws : (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws; wr_omega
  have huB_ws : d.u * (d.cfg.ell + 1) < 2 ^ ws := by dsimp only [B] at huB_lt hcapB_le hws; wr_omega
  have huBB_ws : d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < 2 ^ ws := by dsimp only [B] at huBB_lt hws; wr_omega
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by wr_omega
  have huTab_ws : d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by wr_omega
  clear hws htab_le hcapB_le hB_le_BB
  sep_step -- B := ell + 1
  subst B_1
  have hpar_data' : d.parList.getD d.u d.cfg.cap < d.cfg.cap →
      d.parList.getD d.u d.cfg.cap ≠ d.u ∧
      d.blList.getD d.u 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B d.u = encodeBagRow B d.HB.verts ∧
      d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.u d.cfg.cap) = encodeBagRow B d.bp := fun h =>
    let ⟨h1, h2, h3, h4⟩ := hpar_data h
    ⟨h1, hblu, hHBcard, hbagu, h2, h3, h4⟩
  sep_step from (d.cfg.cap, B, d.u, d.parList, d.blList, d.bagFlat, d.HB.verts, d.bp)
  sep_step -- kB := mem[pBagLen + u]
  have hkB_eq : kB = d.HB.verts.card := by
    rw [hkB, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblu
  subst kB
  sep_step -- pBagU := pBag + u * B
  subst pBagU
  sep_step -- pEdgesU := pEdges + u * (B * B)
  subst pEdgesU
  sep_step -- pTabU := pTabs + u * (tabCap * Z)
  subst pTabU
  have hbag_split : Assn.list d.cfg.pBag d.bagFlat =
      Assn.list d.cfg.pBag (d.bagFlat.take (d.u * B)) *
      (Assn.list (d.cfg.pBag + d.u * B) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * B + d.HB.verts.card) (List.replicate (B - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * B) (d.bagFlat.drop ((d.u + 1) * B)) := by
    rw [assn_flat_split_row d.cfg.pBag hbaglen hu, hbagu, assn_encodeBagRow_split]
  have hedge_split : Assn.list d.cfg.pEdges d.edgesFlat =
      Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * (B * B))) *
      Assn.list (d.cfg.pEdges + d.u * (B * B)) (encodeClAdj B d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * (B * B)) (d.edgesFlat.drop ((d.u + 1) * (B * B))) := by
    rw [assn_flat_split_row d.cfg.pEdges hedgelen hu, hedgeu]
  sep_apply hbag_split
  sep_apply hedge_split
  sep_apply (assn_flat_split_row pTabs htablen hu)
  have hrowU_len : (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).length = d.cfg.tabCap * d.cfg.Z :=
    flatRow_length htablen hu
  rcases hdims with ⟨hZeq, hqWeq, _, _, hcapOut_le, hEvWeq, hInsWeq, hcapTab_le⟩
  have hws_leaf : d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]; exact hws_leaf_plain
  sep_apply (show Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW ≤
    Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) *
      Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) *
      Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (zeta_tab_row_to_block _ _ _ hrowU_len) le_rfl) le_rfl) le_rfl) le_rfl)
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.ell, d.HB, X, d.cfg.tabCap, d.cfg.capOut,
      d.cfg.cap + 1⟩ :
    ZetaStepLeafIn)
  subst lenOut
  sep_apply (show Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) *
      Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) *
      Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW from by rw [hZeq, hqWeq, hEvWeq, hInsWeq])
  sep_step -- mem[pLens + u] := lenOut
  sep_apply (show Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
      ((d.cfg.tabCap - es.length) * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) =
    ⨆ pad : List ℕ, ⌜pad.length = (d.cfg.tabCap - es.length) * d.cfg.Z⌝ *
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad from by rw [hZeq]; rfl)
  sep_words
  wr_set rowU' := encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ++ pad
  have hrowU'_len : rowU'.length = d.cfg.tabCap * d.cfg.Z := by
    dsimp only [rowU']
    rw [List.length_append, encodeZetaTable_length, ← hZeq, ‹pad.length = (d.cfg.tabCap - es.length) * d.cfg.Z›,
      ← Nat.add_mul, Nat.add_sub_of_le ‹es.length ≤ d.cfg.tabCap›]
  have hrowU'_take : rowU'.take (es.length * d.cfg.Z) =
      encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es := by
    dsimp only [rowU']
    rw [List.take_append_of_le_length (by rw [encodeZetaTable_length, ← hZeq]),
      hZeq, ← encodeZetaTable_length (L := d.cfg.cap + 1) (tw := d.cfg.tw) (W := d.cfg.W)
          (ell := d.cfg.ell) (adh := X) (es := es),
      List.take_length]
  have hpost : d.Post rowU' es := ⟨hrowU'_len, ‹es.length ≤ d.cfg.tabCap›, hrowU'_take, ‹∀ hX, _›⟩
  sep_apply (show Assn.list pTabs (d.tabsFlat.take (d.u * (d.cfg.tabCap * d.cfg.Z))) *
      (Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es) *
        Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad) *
      Assn.list (pTabs + (d.u + 1) * (d.cfg.tabCap * d.cfg.Z)) (d.tabsFlat.drop ((d.u + 1) * (d.cfg.tabCap * d.cfg.Z))) =
    Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU') from by
    rw [assn_flat_set_row pTabs htablen hrowU'_len hu]
    dsimp only [rowU']; rw [Assn.list_append, encodeZetaTable_length, ← hZeq])
  sep_apply hedge_split.symm
  sep_apply hbag_split.symm
  sep_apply (repack_adh_block pAdhX B hXleB)
  sep_step -- return 0

theorem zetaNodeLeafCfg_meets {ws : ℕ} {prog : Program} {f leafCoreP : ℕ}
    {Tcore : ZetaNodeLeafIn → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeLeafCfg leafCoreP))
    (hcore : Meets ws prog leafCoreP ((zetaNodeLeafCoreSpec ws).withCost fun d _ => Tcore d)) :
    Meets ws prog f ((zetaNodeLeafSpec ws).withCost fun d _ => Tcore d + 200) := by
  sep_enter d with hpre
  sep_apply (show Assn.block pScr (zetaCfgScrWords d.cfg) =
    ⨆ initScr : List ℕ, ⌜initScr.length = zetaCfgScrWords d.cfg⌝ *
      Assn.list pScr initScr from rfl)
  sep_words
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have hscr_pos : 0 < zetaCfgScrWords d.cfg := by unfold zetaCfgScrWords; wr_omega
  have hscr_end : pScr + zetaCfgScrWords d.cfg ≤ 2 ^ ws := by
    have := ‹initScr ≠ [] → pScr + initScr.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hws_pre := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hins_pos : 1 ≤ d.cfg.insScrW := by rw [hpre.1.2.2.2.2.2.2.1]; unfold zetaInsScrWords bkMaxNodes; wr_omega
  have hscr_sum : pScr + (3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW) ≤ 2 ^ ws := hscr_end
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have h3B_ws : 3 * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have hBB_ws : (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have hpWOut_ws : pScr + 3 * (d.cfg.ell + 1) < 2 ^ ws := by wr_omega
  have hpQOut_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by wr_omega
  have hpCand_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW < 2 ^ ws := by wr_omega
  have hpEval_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws := by wr_omega
  have hpIns_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws := by wr_omega
  sep_apply (Assn.list_le_block (a := pScr) ‹initScr.length = zetaCfgScrWords d.cfg›)
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  clear hws_pre hscr_sum hscr_end hscr_pos hins_pos
  sep_step -- tw
  sep_step -- W
  sep_step -- ell
  sep_step -- cap
  sep_step -- tabCap
  sep_step -- Z
  sep_step -- qW
  sep_step -- capOutQ
  sep_step -- evalScrW
  sep_step -- pPar
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pEdges
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at htw hW hell hcap htabCap hZ hqW hcapOutQ hevalScrW hpPar hpBagLen hpBag hpEdges
  subst tw; subst W; subst ell; subst cap; subst tabCap
  subst Z; subst qW; subst capOutQ; subst evalScrW
  subst pPar; subst pBagLen; subst pBag; subst pEdges
  sep_step -- B := ell + 1
  subst B
  sep_step -- pAdhX := pScr
  sep_step -- pWOut := pScr + 3 * B
  subst pWOut
  sep_step -- pQOut := pWOut + B * B
  subst pQOut
  sep_step -- pCand := pQOut + capOutQ
  subst pCand
  sep_step -- pEvalScr := pCand + Z
  subst pEvalScr
  sep_step -- pInsScr := pEvalScr + evalScrW
  subst pInsScr
  sep_step from d
  sep_apply (assn_zetaCfgScr_split pScr d.cfg).symm
  sep_step -- return 0

end ZetaNodeAppLeaf

end MinorDecomp.Dyn
