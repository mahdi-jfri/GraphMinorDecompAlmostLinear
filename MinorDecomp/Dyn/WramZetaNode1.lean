module

public import MinorDecomp.Dyn.WramZetaNode0

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Unary and Binary Per-Node `zetaDP` Wrappers (`WramZetaNode1`)

Provides the verified 1-child and 2-child node transition wrappers for `zetaNodeStep`
(`[Dyn2023, Lemma 4.23, Step 1]`):

* `zetaNodeOneCfg` / `zetaNodeTwoCfg` unpack `pCfg`, split `pScr`, compute adhesions via
  `tdAdhesion`, compute row pointers (`pBagU`, `pEdgesU`, `pTabU`, `pTabY`, `pTabZ`), and delegate
  the 4–5 statement DP step to `zetaNodeOne` / `zetaNodeTwo`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section ZetaNodeOneTwo

/-! ### 1. `zetaNodeOne` & `zetaNodeOneCfg` -/

/-- Core 5-statement 1-child prefix node transition taking precomputed adhesions and row pointers. -/
wram_def zetaNodeOne (stepOneP : ℕ)
    (tw, W, ell, Z, qOff, qW,
     pBagLen, pLens, pBagU, pEdgesU, pTabU, pTabY,
     pAdhX, kX, pAdhY, kY, pWOut, pQOut, pCand, pEvalScr, pInsScr, u, y) {
  kB := mem[pBagLen + u]
  lenY := mem[pLens + y]
  lenOut := stepOneP(tw, W, ell, Z, qOff, qW, pTabU, pBagU, kB, pEdgesU,
    pAdhX, kX, pAdhY, kY, pTabY, lenY, pWOut, pQOut, pCand, pEvalScr, pInsScr)
  mem[pLens + u] := lenOut
  return 0
}

/-- Config-unpacking, scratch-splitting, and adhesion-computing wrapper for `zetaNodeOne`. -/
wram_def zetaNodeOneCfg (adhP oneCoreP : ℕ) (pCfg, pTabs, pLens, pScr, u, y) {
  tw := mem[pCfg]
  W := mem[pCfg + 1]
  ell := mem[pCfg + 3]
  cap := mem[pCfg + 4]
  tabCap := mem[pCfg + 5]
  Z := mem[pCfg + 6]
  qOff := mem[pCfg + 7]
  qW := mem[pCfg + 8]
  capOutQ := mem[pCfg + 11]
  evalScrW := mem[pCfg + 12]
  pPar := mem[pCfg + 13]
  pBagLen := mem[pCfg + 16]
  pBag := mem[pCfg + 17]
  pEdges := mem[pCfg + 18]
  B := ell + 1
  pAdhX := pScr
  pAdhY := pScr + B
  pWOut := pScr + 3 * B
  pQOut := pWOut + B * B
  pCand := pQOut + capOutQ
  pEvalScr := pCand + Z
  pInsScr := pEvalScr + evalScrW
  kX := adhP(pPar, pBagLen, pBag, cap, B, u, pAdhX)
  kY := adhP(pPar, pBagLen, pBag, cap, B, y, pAdhY)
  pBagU := pBag + u * B
  pEdgesU := pEdges + u * (B * B)
  stride := tabCap * Z
  pTabU := pTabs + u * stride
  pTabY := pTabs + y * stride
  _r := oneCoreP(tw, W, ell, Z, qOff, qW,
    pBagLen, pLens, pBagU, pEdgesU, pTabU, pTabY,
    pAdhX, kX, pAdhY, kY, pWOut, pQOut, pCand, pEvalScr, pInsScr, u, y)
  return 0
}

structure ZetaNodeOneIn where
  cfg : ZetaCfg
  u : ℕ
  y : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  tabsFlat : List ℕ
  lens : List ℕ
  HB : FinGraph
  bp : Finset ℕ
  by_ : Finset ℕ
  esY : List (ZetaEntry cfg.tw cfg.W)

def ZetaNodeOneIn.Pre (ws : ℕ) (d : ZetaNodeOneIn) : Prop :=
  let B := d.cfg.ell + 1
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧ d.y < d.cfg.cap ∧ d.u ≠ d.y ∧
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
  d.parList.getD d.y d.cfg.cap = d.u ∧
  d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
  flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
  d.lens.getD d.y 0 = d.esY.length ∧ d.esY.length ≤ zetaMaxEntries d.cfg.tw d.cfg.W d.cfg.ell ∧
  (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset Y) ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).take (d.esY.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + 512 < 2 ^ ws

def ZetaNodeOneIn.Post (d : ZetaNodeOneIn) (rowU : List ℕ)
    (es : List (ZetaEntry d.cfg.tw d.cfg.W)) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  rowU.length = d.cfg.tabCap * d.cfg.Z ∧
  es.length ≤ d.cfg.tabCap ∧
  rowU.take (es.length * d.cfg.Z) =
      encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ∧
  ZetaTableRep d.cfg.tw d.cfg.W X es
    (zetaStepOneFn d.cfg.tw d.cfg.W d.HB X Y d.esY d.esY.length)

noncomputable def zetaNodeOneCoreSpec (ws : ℕ) : Spec ZetaNodeOneIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      let qOff := 3 + B * B
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, qOff, d.cfg.qW,
          d.cfg.pBagLen, pLens,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u, d.y] ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args _ =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (rowU : List ℕ) (es : List (ZetaEntry d.cfg.tw d.cfg.W)),
      let B := d.cfg.ell + 1
      let qOff := 3 + B * B
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, qOff, d.cfg.qW,
          d.cfg.pBagLen, pLens,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u, d.y] ∧ d.Post rowU es⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaNodeOneSpec (ws : ℕ) : Spec ZetaNodeOneIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u, d.y] ∧ d.Pre ws⌝ *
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
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u, d.y] ∧ d.Post rowU es⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.block pScr (zetaCfgScrWords d.cfg)

theorem zetaNodeOne_meets {ws : ℕ} {prog : Program} {f stepOneP : ℕ}
    {Tone : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeOne stepOneP))
    (hone : Meets ws prog stepOneP ((zetaStepOneSpec ws).withCost fun d _ =>
      Tone d.tw d.W d.ell d.capTab d.esY.length))
    (hone_mono : ∀ tw W ell capTab l1 l2, l1 ≤ l2 →
      Tone tw W ell capTab l1 ≤ Tone tw W ell capTab l2) :
    Meets ws prog f ((zetaNodeOneCoreSpec ws).withCost fun d _ =>
      Tone d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap d.cfg.tabCap + 80) := by
  sep_enter d with hpre
  rcases hpre with ⟨hdims, hu, hy, huy, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, hleny, hesY_max, hesY_W, htabY, hws⟩
  sep_words
  set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  set Y : Finset ℕ := d.by_ ∩ d.HB.verts
  have hcap_pos : 1 ≤ d.cfg.cap := by omega
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hpBL_u : d.cfg.pBagLen + d.u < 2 ^ ws := by
    have := ‹d.blList ≠ [] → d.cfg.pBagLen + d.blList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hpLens_u : pLens + d.u < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hpLens_y : pLens + d.y < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hYB : Y ⊆ d.HB.verts := Finset.inter_subset_right
  have hws_one_plain : d.cfg.tabCap * d.cfg.Z + d.cfg.capOut * d.cfg.qW +
      d.cfg.evalScrW + d.cfg.insScrW + d.cfg.Z + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; omega
  sep_step -- kB := mem[pBagLen + u]
  have hkB_eq : kB = d.HB.verts.card := by
    rw [hkB, ← List.getD_eq_getElem _ 0 (by omega)]; exact hblu
  subst hkB_eq
  sep_step -- lenY := mem[pLens + y]
  have hlenY_eq : lenY = d.esY.length := by
    rw [hlenY, ← List.getD_eq_getElem _ 0 (by omega)]; exact hleny
  subst hlenY_eq
  have hbag_split : Assn.list d.cfg.pBag d.bagFlat =
      Assn.list d.cfg.pBag (d.bagFlat.take (d.u * (d.cfg.ell + 1))) *
      (Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1)) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1) + d.HB.verts.card)
          (List.replicate (d.cfg.ell + 1 - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * (d.cfg.ell + 1)) (d.bagFlat.drop ((d.u + 1) * (d.cfg.ell + 1))) := by
    rw [assn_flat_split_row d.cfg.pBag hbaglen hu, hbagu, assn_encodeBagRow_split]
  have hedge_split : Assn.list d.cfg.pEdges d.edgesFlat =
      Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) *
      Assn.list (d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1))) (encodeClAdj (d.cfg.ell + 1) d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))
        (d.edgesFlat.drop ((d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) := by
    rw [assn_flat_split_row d.cfg.pEdges hedgelen hu, hedgeu]
  obtain ⟨Ftabs, hFtabs_get, hFtabs_set⟩ := exists_frame_flat_two_rows_rw pTabs htablen hu hy huy
  have hrowU_len : (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).length = d.cfg.tabCap * d.cfg.Z :=
    flatRow_length htablen hu
  rcases hdims with ⟨hZeq, hqWeq, _, _, hcapOut_le, hEvWeq, hInsWeq, hcapTab_le⟩
  have hY_split := assn_zeta_row_split (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z)) Y d.esY
    (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y) (by rw [← hZeq]; exact htabY)
  have hws_one : d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]; exact hws_one_plain
  have hTone_le : Tone d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap d.esY.length ≤
      Tone d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap d.cfg.tabCap :=
    hone_mono _ _ _ _ _ _ (le_trans hesY_max hcapTab_le)
  clear hpar_data hpar_le hblu hbly hby_B hbagy hws htab_le hws_one_plain
    hpBL_u hpLens_y hcap_pos hleny htabY hbagu hedgeu
  sep_apply (show Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW ≤
    (Assn.list d.cfg.pBag (d.bagFlat.take (d.u * (d.cfg.ell + 1))) *
      (Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1)) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1) + d.HB.verts.card)
          (List.replicate (d.cfg.ell + 1 - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * (d.cfg.ell + 1)) (d.bagFlat.drop ((d.u + 1) * (d.cfg.ell + 1)))) *
    (Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) *
      Assn.list (d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1))) (encodeClAdj (d.cfg.ell + 1) d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))
        (d.edgesFlat.drop ((d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1))))) *
    (flatFrameAtom Ftabs *
      Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      (Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY) *
        Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) + d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
          ((flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).drop (d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)))) *
      Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) *
      Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) *
      Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by
    rw [← hbag_split, ← hedge_split, hFtabs_get, ← hY_split, ← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le le_rfl ?_) le_rfl) le_rfl) le_rfl) le_rfl
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (zeta_tab_row_to_block _ _ _ hrowU_len)) le_rfl)
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.ell, d.HB, X, Y, d.esY, d.cfg.tabCap, d.cfg.capOut,
    d.cfg.cap + 1⟩ : ZetaStepOneIn)
  subst lenOut
  sep_step -- mem[pLens + u] := lenOut
  sep_apply (show Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
      ((d.cfg.tabCap - es.length) * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) =
    ⨆ pad : List ℕ, ⌜pad.length = (d.cfg.tabCap - es.length) * d.cfg.Z⌝ *
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad from by rw [hZeq]; rfl)
  sep_words
  set rowU' := encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ++ pad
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
  have hpost : d.Post rowU' es := ⟨hrowU'_len, ‹es.length ≤ d.cfg.tabCap›, hrowU'_take, ‹ZetaTableRep _ _ _ es _›⟩
  sep_apply (show
    (Assn.list d.cfg.pBag (d.bagFlat.take (d.u * (d.cfg.ell + 1))) *
      (Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1)) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1) + d.HB.verts.card)
          (List.replicate (d.cfg.ell + 1 - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * (d.cfg.ell + 1)) (d.bagFlat.drop ((d.u + 1) * (d.cfg.ell + 1)))) *
    (Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) *
      Assn.list (d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1))) (encodeClAdj (d.cfg.ell + 1) d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))
        (d.edgesFlat.drop ((d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1))))) *
    (flatFrameAtom Ftabs *
      (Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es) *
        Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad) *
      (Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY) *
        Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) + d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
          ((flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).drop (d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)))) *
    Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) *
    Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
    Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) *
    Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.list d.cfg.pBag d.bagFlat *
    Assn.list d.cfg.pEdges d.edgesFlat *
    Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU') *
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
    Assn.block pCand d.cfg.Z *
    Assn.block pEvalScr d.cfg.evalScrW *
    Assn.block pInsScr d.cfg.insScrW from by
    rw [← hbag_split, ← hedge_split, ← hY_split, hFtabs_set rowU' hrowU'_len, ← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]
    have hrow : Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z))
        (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es) *
        Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad =
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) rowU' := by
      dsimp only [rowU']; rw [Assn.list_append, encodeZetaTable_length, ← hZeq]
    rw [hrow])
  sep_step -- return 0

theorem zetaNodeOneCfg_meets {ws : ℕ} {prog : Program} {f adhP oneCoreP : ℕ}
    {Tadh : ℕ → ℕ} {Tcore : ZetaNodeOneIn → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeOneCfg adhP oneCoreP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hcore : Meets ws prog oneCoreP ((zetaNodeOneCoreSpec ws).withCost fun d _ => Tcore d)) :
    Meets ws prog f ((zetaNodeOneSpec ws).withCost fun d _ =>
      2 * Tadh (d.cfg.ell + 1) + Tcore d + 240) := by
  sep_enter d with hpre
  sep_apply (show Assn.block pScr (zetaCfgScrWords d.cfg) =
    ⨆ initScr : List ℕ, ⌜initScr.length = zetaCfgScrWords d.cfg⌝ *
      Assn.list pScr initScr from rfl)
  sep_words
  have hpre' := hpre
  rcases hpre' with ⟨hdims, hu, hy, huy, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, _, _, _, _, hws_pre⟩
  set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  set Y : Finset ℕ := d.by_ ∩ d.HB.verts
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have hscr_pos : 0 < zetaCfgScrWords d.cfg := by unfold zetaCfgScrWords; omega
  have hscr_end : pScr + zetaCfgScrWords d.cfg ≤ 2 ^ ws := by
    have := ‹initScr ≠ [] → pScr + initScr.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hins_pos : 1 ≤ d.cfg.insScrW := by rw [hdims.2.2.2.2.2.2.1]; unfold zetaInsScrWords bkMaxNodes; omega
  have hB_pos : 0 < d.cfg.ell + 1 := Nat.succ_pos _
  have hcap_pos : 1 ≤ d.cfg.cap := by omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hB_le_BB : d.cfg.ell + 1 ≤ (d.cfg.ell + 1) * (d.cfg.ell + 1) := Nat.le_mul_self _
  have hcapB_le : d.cfg.cap * (d.cfg.ell + 1) ≤ d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) :=
    Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have huB_lt : d.u * (d.cfg.ell + 1) < d.cfg.cap * (d.cfg.ell + 1) := Nat.mul_lt_mul_of_pos_right hu hB_pos
  have huBB_lt : d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hB_pos hB_pos)
  have huTab_lt : d.u * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hcapTab_pos hZ_pos)
  have hyTab_lt : d.y * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hy (Nat.mul_pos hcapTab_pos hZ_pos)
  have hpBag_u : d.cfg.pBag + d.u * (d.cfg.ell + 1) < 2 ^ ws := by
    have := ‹d.bagFlat ≠ [] → d.cfg.pBag + d.bagFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos hB_pos)); omega
  have hpEdg_u : d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < 2 ^ ws := by
    have := ‹d.edgesFlat ≠ [] → d.cfg.pEdges + d.edgesFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hB_pos hB_pos))); omega
  have hpTab_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos))); omega
  have hscr_sum : pScr + (3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW) ≤ 2 ^ ws := hscr_end
  have h1_ws : 1 < 2 ^ ws := by omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; omega
  have h3B_ws : 3 * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; omega
  have hBB_ws : (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; omega
  have huB_ws : d.u * (d.cfg.ell + 1) < 2 ^ ws := by omega
  have huBB_ws : d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < 2 ^ ws := by omega
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by omega
  have huTab_ws : d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hyTab_ws : d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpTab_u : pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpTab_y : pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpAdhY_ws : pScr + (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpWOut_ws : pScr + 3 * (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpQOut_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpCand_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW < 2 ^ ws := by omega
  have hpEval_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws := by omega
  have hpIns_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws := by omega
  have hws_adh : d.cfg.cap * (d.cfg.ell + 1) + 2 * (d.cfg.ell + 1) + 32 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws_pre; omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hXleB : X.card ≤ d.cfg.ell + 1 := le_trans (Finset.card_le_card hXB) hHBcard
  have hYleB : Y.card ≤ d.cfg.ell + 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) hHBcard
  have hpar_y_ne : d.parList.getD d.y d.cfg.cap ≠ d.cfg.cap := by rw [hpar_y]; omega
  have hY_if : (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts) = Y :=
    ite_eq_right_iff.mpr fun h => absurd h hpar_y_ne
  have hpar_data_u : d.parList.getD d.u d.cfg.cap < d.cfg.cap →
      d.parList.getD d.u d.cfg.cap ≠ d.u ∧
      d.blList.getD d.u 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) d.u = encodeBagRow (d.cfg.ell + 1) d.HB.verts ∧
      d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) (d.parList.getD d.u d.cfg.cap) = encodeBagRow (d.cfg.ell + 1) d.bp := fun h =>
    let ⟨h1, h2, h3, h4⟩ := hpar_data h
    ⟨h1, hblu, hHBcard, hbagu, h2, h3, h4⟩
  have hpar_data_y : d.parList.getD d.y d.cfg.cap < d.cfg.cap →
      d.parList.getD d.y d.cfg.cap ≠ d.y ∧
      d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) d.y = encodeBagRow (d.cfg.ell + 1) d.by_ ∧
      d.blList.getD (d.parList.getD d.y d.cfg.cap) 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) (d.parList.getD d.y d.cfg.cap) = encodeBagRow (d.cfg.ell + 1) d.HB.verts := fun _ =>
    ⟨by rw [hpar_y]; exact huy, hbly, hby_B, hbagy, by rw [hpar_y]; exact hblu, hHBcard, by rw [hpar_y]; exact hbagu⟩
  sep_apply (Assn.list_le_block (a := pScr) ‹initScr.length = zetaCfgScrWords d.cfg›)
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  clear hws_pre hscr_sum hscr_end hscr_pos hins_pos hB_le_BB hcapB_le htab_le hpTab_end
    huB_lt huBB_lt huTab_lt hyTab_lt hB_pos hcap_pos hZ_pos hcapTab_pos hdims
  sep_step -- tw
  sep_step -- W
  sep_step -- ell
  sep_step -- cap
  sep_step -- tabCap
  sep_step -- Z
  sep_step -- qOff
  sep_step -- qW
  sep_step -- capOutQ
  sep_step -- evalScrW
  sep_step -- pPar
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pEdges
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at htw hW hell hcap htabCap hZ hqOff hqW hcapOutQ hevalScrW hpPar hpBagLen hpBag hpEdges
  subst tw; subst W; subst ell; subst cap; subst tabCap
  subst Z; subst qOff; subst qW; subst capOutQ; subst evalScrW
  subst pPar; subst pBagLen; subst pBag; subst pEdges
  sep_step -- B := ell + 1
  subst B
  sep_step -- pAdhX := pScr
  sep_step -- pAdhY := pScr + B
  subst pAdhY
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
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.u, d.parList, d.blList, d.bagFlat, d.HB.verts, d.bp)
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.y, d.parList, d.blList, d.bagFlat, d.by_, d.HB.verts)
  rw [hY_if] at hkY
  sep_apply (show Assn.list (pScr + (d.cfg.ell + 1))
        ((if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) +
        (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card)
        (d.cfg.ell + 1 - (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card) =
    Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card) from by rw [hY_if])
  sep_step -- pBagU := pBag + u * B
  subst pBagU
  sep_step -- pEdgesU := pEdges + u * (B * B)
  subst pEdgesU
  sep_step -- stride := tabCap * Z
  subst stride
  sep_step -- pTabU := pTabs + u * stride
  subst pTabU
  sep_step -- pTabY := pTabs + y * stride
  subst pTabY
  sep_step from d
  sep_apply (show Assn.list pScr (X.sort (· ≤ ·)) * Assn.block (pScr + X.card) (d.cfg.ell + 1 - X.card) *
      (Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
        Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card)) *
      Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (d.cfg.ell + 1) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1)) ((d.cfg.ell + 1) * (d.cfg.ell + 1)) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1)) (d.cfg.capOut * d.cfg.qW) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW) d.cfg.Z *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + d.cfg.Z) d.cfg.evalScrW *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW) d.cfg.insScrW ≤
    Assn.block pScr (zetaCfgScrWords d.cfg) from by
    rw [assn_zetaCfgScr_split pScr d.cfg]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (repack_adh_block pScr (d.cfg.ell + 1) hXleB)
        (repack_adh_block (pScr + (d.cfg.ell + 1)) (d.cfg.ell + 1) hYleB))
        le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  sep_step -- return 0

/-! ### 2. `zetaNodeTwo` & `zetaNodeTwoCfg` -/

/-- Core 6-statement 2-child prefix node transition taking precomputed adhesions and row pointers. -/
wram_def zetaNodeTwo (stepTwoP : ℕ)
    (tw, W, ell, Z, qOff, qW, L,
     pBagLen, pLens, pBagU, pEdgesU, pTabU, pTabY, pTabZ,
     pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWOut, pQOut, pCand, pEvalScr, pInsScr, u, y, z) {
  kB := mem[pBagLen + u]
  lenY := mem[pLens + y]
  lenZ := mem[pLens + z]
  lenOut := stepTwoP(tw, W, ell, Z, qOff, qW, L, pTabU, pBagU, kB, pEdgesU,
    pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pTabY, lenY, pTabZ, lenZ,
    pWOut, pQOut, pCand, pEvalScr, pInsScr)
  mem[pLens + u] := lenOut
  return 0
}

/-- Config-unpacking, scratch-splitting, and adhesion-computing wrapper for `zetaNodeTwo`. -/
wram_def zetaNodeTwoCfg (adhP twoCoreP : ℕ) (pCfg, pTabs, pLens, pScr, u, y, z) {
  tw := mem[pCfg]
  W := mem[pCfg + 1]
  ell := mem[pCfg + 3]
  cap := mem[pCfg + 4]
  tabCap := mem[pCfg + 5]
  Z := mem[pCfg + 6]
  qOff := mem[pCfg + 7]
  qW := mem[pCfg + 8]
  capOutQ := mem[pCfg + 11]
  evalScrW := mem[pCfg + 12]
  pPar := mem[pCfg + 13]
  pBagLen := mem[pCfg + 16]
  pBag := mem[pCfg + 17]
  pEdges := mem[pCfg + 18]
  B := ell + 1
  pAdhX := pScr
  pAdhY := pScr + B
  pAdhZ := pAdhY + B
  pWOut := pScr + 3 * B
  pQOut := pWOut + B * B
  pCand := pQOut + capOutQ
  pEvalScr := pCand + Z
  pInsScr := pEvalScr + evalScrW
  kX := adhP(pPar, pBagLen, pBag, cap, B, u, pAdhX)
  kY := adhP(pPar, pBagLen, pBag, cap, B, y, pAdhY)
  kZ := adhP(pPar, pBagLen, pBag, cap, B, z, pAdhZ)
  pBagU := pBag + u * B
  pEdgesU := pEdges + u * (B * B)
  stride := tabCap * Z
  pTabU := pTabs + u * stride
  pTabY := pTabs + y * stride
  pTabZ := pTabs + z * stride
  _r := twoCoreP(tw, W, ell, Z, qOff, qW, cap + 1,
    pBagLen, pLens, pBagU, pEdgesU, pTabU, pTabY, pTabZ,
    pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pWOut, pQOut, pCand, pEvalScr, pInsScr, u, y, z)
  return 0
}

structure ZetaNodeTwoIn where
  cfg : ZetaCfg
  u : ℕ
  y : ℕ
  z : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  tabsFlat : List ℕ
  lens : List ℕ
  HB : FinGraph
  bp : Finset ℕ
  by_ : Finset ℕ
  bz_ : Finset ℕ
  esY : List (ZetaEntry cfg.tw cfg.W)
  esZ : List (ZetaEntry cfg.tw cfg.W)

def ZetaNodeTwoIn.Pre (ws : ℕ) (d : ZetaNodeTwoIn) : Prop :=
  let B := d.cfg.ell + 1
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧ d.y < d.cfg.cap ∧ d.z < d.cfg.cap ∧
  d.u ≠ d.y ∧ d.u ≠ d.z ∧ d.y ≠ d.z ∧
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
  d.parList.getD d.y d.cfg.cap = d.u ∧
  d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧
  flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
  d.parList.getD d.z d.cfg.cap = d.u ∧
  d.blList.getD d.z 0 = d.bz_.card ∧ d.bz_.card ≤ B ∧
  flatRow d.bagFlat B d.z = encodeBagRow B d.bz_ ∧
  d.lens.getD d.y 0 = d.esY.length ∧ d.esY.length ≤ zetaMaxEntries d.cfg.tw d.cfg.W d.cfg.ell ∧
  d.lens.getD d.z 0 = d.esZ.length ∧ d.esZ.length ≤ zetaMaxEntries d.cfg.tw d.cfg.W d.cfg.ell ∧
  (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset Y) ∧
  (∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset Zs) ∧
  (∀ ey ∈ d.esY, ∀ ez ∈ d.esZ, ey.1 + ez.1 < 2 ^ ws ∧
    (ey.2.1 + ez.2.1) / (d.cfg.cap + 1) < 2 ^ ws ∧
    ey.2.1 % (d.cfg.cap + 1) + ez.2.1 % (d.cfg.cap + 1) < 2 ^ ws) ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).take (d.esY.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.z).take (d.esZ.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Zs d.esZ ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + 512 < 2 ^ ws

def ZetaNodeTwoIn.Post (d : ZetaNodeTwoIn) (rowU : List ℕ)
    (es : List (ZetaEntry d.cfg.tw d.cfg.W)) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  rowU.length = d.cfg.tabCap * d.cfg.Z ∧
  es.length ≤ d.cfg.tabCap ∧
  rowU.take (es.length * d.cfg.Z) =
      encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ∧
  ZetaTableRep d.cfg.tw d.cfg.W X es
    (zetaStepTwoFn d.cfg.tw d.cfg.W d.HB X Y Zs d.esY d.esZ d.esY.length)

noncomputable def zetaNodeTwoCoreSpec (ws : ℕ) : Spec ZetaNodeTwoIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      let qOff := 3 + B * B
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, qOff, d.cfg.qW, d.cfg.cap + 1,
          d.cfg.pBagLen, pLens,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pTabs + d.z * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pAdhZ, Zs.card,
          pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u, d.y, d.z] ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (Zs.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args _ =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pCand : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (rowU : List ℕ) (es : List (ZetaEntry d.cfg.tw d.cfg.W)),
      let B := d.cfg.ell + 1
      let qOff := 3 + B * B
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, qOff, d.cfg.qW, d.cfg.cap + 1,
          d.cfg.pBagLen, pLens,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pTabs + d.z * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pAdhZ, Zs.card,
          pWOut, pQOut, pCand, pEvalScr, pInsScr, d.u, d.y, d.z] ∧ d.Post rowU es⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (Zs.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaNodeTwoSpec (ws : ℕ) : Spec ZetaNodeTwoIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u, d.y, d.z] ∧ d.Pre ws⌝ *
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
      ⌜args = [pCfg, pTabs, pLens, pScr, d.u, d.y, d.z] ∧ d.Post rowU es⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU) *
      Assn.list pLens (d.lens.set d.u es.length) *
      Assn.block pScr (zetaCfgScrWords d.cfg)

theorem zetaNodeTwo_meets {ws : ℕ} {prog : Program} {f stepTwoP : ℕ}
    {Ttwo : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeTwo stepTwoP))
    (htwo : Meets ws prog stepTwoP ((zetaStepTwoSpec ws).withCost fun d _ =>
      Ttwo d.tw d.W d.ell d.capTab d.esY.length d.esZ.length))
    (htwo_mono : ∀ tw W ell capTab ly1 ly2 lz1 lz2, ly1 ≤ ly2 → lz1 ≤ lz2 →
      Ttwo tw W ell capTab ly1 lz1 ≤ Ttwo tw W ell capTab ly2 lz2) :
    Meets ws prog f ((zetaNodeTwoCoreSpec ws).withCost fun d _ =>
      Ttwo d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap d.cfg.tabCap d.cfg.tabCap + 100) := by
  sep_enter d with hpre
  rcases hpre with ⟨hdims, hu, hy, hz, huy, huz, hyz, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, hpar_z, hblz, hbz_B, hbagz,
    hleny, hesY_max, hlenz, hesZ_max, hesY_W, hesZ_W, hsum_yz, htabY, htabZ, hws⟩
  sep_words
  set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  set Y : Finset ℕ := d.by_ ∩ d.HB.verts
  set Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  have hcap_pos : 1 ≤ d.cfg.cap := by omega
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hpBL_u : d.cfg.pBagLen + d.u < 2 ^ ws := by
    have := ‹d.blList ≠ [] → d.cfg.pBagLen + d.blList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hpLens_end : pLens + d.cfg.cap ≤ 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hpLens_u : pLens + d.u < 2 ^ ws := by omega
  have hpLens_y : pLens + d.y < 2 ^ ws := by omega
  have hpLens_z : pLens + d.z < 2 ^ ws := by omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hYB : Y ⊆ d.HB.verts := Finset.inter_subset_right
  have hZB : Zs ⊆ d.HB.verts := Finset.inter_subset_right
  have hws_two_plain : d.cfg.tabCap * d.cfg.Z + d.cfg.capOut * d.cfg.qW +
      d.cfg.evalScrW + d.cfg.insScrW + d.cfg.Z + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; omega
  sep_step -- kB := mem[pBagLen + u]
  have hkB_eq : kB = d.HB.verts.card := by
    rw [hkB, ← List.getD_eq_getElem _ 0 (by omega)]; exact hblu
  subst hkB_eq
  sep_step -- lenY := mem[pLens + y]
  have hlenY_eq : lenY = d.esY.length := by
    rw [hlenY, ← List.getD_eq_getElem _ 0 (by omega)]; exact hleny
  subst hlenY_eq
  sep_step -- lenZ := mem[pLens + z]
  have hlenZ_eq : lenZ = d.esZ.length := by
    rw [hlenZ, ← List.getD_eq_getElem _ 0 (by omega)]; exact hlenz
  subst hlenZ_eq
  have hbag_split : Assn.list d.cfg.pBag d.bagFlat =
      Assn.list d.cfg.pBag (d.bagFlat.take (d.u * (d.cfg.ell + 1))) *
      (Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1)) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1) + d.HB.verts.card)
          (List.replicate (d.cfg.ell + 1 - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * (d.cfg.ell + 1)) (d.bagFlat.drop ((d.u + 1) * (d.cfg.ell + 1))) := by
    rw [assn_flat_split_row d.cfg.pBag hbaglen hu, hbagu, assn_encodeBagRow_split]
  have hedge_split : Assn.list d.cfg.pEdges d.edgesFlat =
      Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) *
      Assn.list (d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1))) (encodeClAdj (d.cfg.ell + 1) d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))
        (d.edgesFlat.drop ((d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) := by
    rw [assn_flat_split_row d.cfg.pEdges hedgelen hu, hedgeu]
  obtain ⟨Ftabs, hFtabs_get, hFtabs_set⟩ :=
    exists_frame_flat_three_rows pTabs htablen hu hy hz huy huz hyz
  have hrowU_len : (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).length = d.cfg.tabCap * d.cfg.Z :=
    flatRow_length htablen hu
  rcases hdims with ⟨hZeq, hqWeq, _, _, hcapOut_le, hEvWeq, hInsWeq, hcapTab_le⟩
  have hY_split := assn_zeta_row_split (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z)) Y d.esY
    (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y) (by rw [← hZeq]; exact htabY)
  have hZ_split := assn_zeta_row_split (pTabs + d.z * (d.cfg.tabCap * d.cfg.Z)) Zs d.esZ
    (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.z) (by rw [← hZeq]; exact htabZ)
  have hws_two : d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]; exact hws_two_plain
  have hTtwo_le : Ttwo d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap d.esY.length d.esZ.length ≤
      Ttwo d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap d.cfg.tabCap d.cfg.tabCap :=
    htwo_mono _ _ _ _ _ _ _ _ (le_trans hesY_max hcapTab_le) (le_trans hesZ_max hcapTab_le)
  clear hpar_data hpar_le hblu hbly hblz hby_B hbz_B hbagy hbagz
    hws htab_le hws_two_plain hpBL_u hpLens_end hpLens_y hpLens_z hcap_pos
    hleny hlenz htabY htabZ hbagu hedgeu
  sep_apply (show Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pCand d.cfg.Z *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW ≤
    (Assn.list d.cfg.pBag (d.bagFlat.take (d.u * (d.cfg.ell + 1))) *
      (Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1)) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1) + d.HB.verts.card)
          (List.replicate (d.cfg.ell + 1 - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * (d.cfg.ell + 1)) (d.bagFlat.drop ((d.u + 1) * (d.cfg.ell + 1)))) *
    (Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) *
      Assn.list (d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1))) (encodeClAdj (d.cfg.ell + 1) d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))
        (d.edgesFlat.drop ((d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1))))) *
    (flatFrameAtom Ftabs *
      Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) (d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      (Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY) *
        Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) + d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
          ((flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).drop (d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell))) *
      (Assn.list (pTabs + d.z * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Zs d.esZ) *
        Assn.list (pTabs + d.z * (d.cfg.tabCap * d.cfg.Z) + d.esZ.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
          ((flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.z).drop (d.esZ.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)))) *
      Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) *
      Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
      Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) *
      Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by
    rw [← hbag_split, ← hedge_split, hFtabs_get, ← hY_split, ← hZ_split, ← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le le_rfl ?_) le_rfl) le_rfl) le_rfl) le_rfl
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
      (zeta_tab_row_to_block _ _ _ hrowU_len)) le_rfl) le_rfl)
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.ell, d.HB, X, Y, Zs, d.esY, d.esZ, d.cfg.tabCap,
    d.cfg.capOut, d.cfg.cap + 1⟩ : ZetaStepTwoIn)
  subst lenOut
  sep_step -- mem[pLens + u] := lenOut
  sep_apply (show Assn.block (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
      ((d.cfg.tabCap - es.length) * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) =
    ⨆ pad : List ℕ, ⌜pad.length = (d.cfg.tabCap - es.length) * d.cfg.Z⌝ *
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad from by rw [hZeq]; rfl)
  sep_words
  set rowU' := encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es ++ pad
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
  have hpost : d.Post rowU' es := ⟨hrowU'_len, ‹es.length ≤ d.cfg.tabCap›, hrowU'_take, ‹ZetaTableRep _ _ _ es _›⟩
  sep_apply (show
    (Assn.list d.cfg.pBag (d.bagFlat.take (d.u * (d.cfg.ell + 1))) *
      (Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1)) (d.HB.verts.sort (· ≤ ·)) *
        Assn.list (d.cfg.pBag + d.u * (d.cfg.ell + 1) + d.HB.verts.card)
          (List.replicate (d.cfg.ell + 1 - d.HB.verts.card) 0)) *
      Assn.list (d.cfg.pBag + (d.u + 1) * (d.cfg.ell + 1)) (d.bagFlat.drop ((d.u + 1) * (d.cfg.ell + 1)))) *
    (Assn.list d.cfg.pEdges (d.edgesFlat.take (d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))) *
      Assn.list (d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1))) (encodeClAdj (d.cfg.ell + 1) d.HB) *
      Assn.list (d.cfg.pEdges + (d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1)))
        (d.edgesFlat.drop ((d.u + 1) * ((d.cfg.ell + 1) * (d.cfg.ell + 1))))) *
    (flatFrameAtom Ftabs *
      (Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es) *
        Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad) *
      (Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY) *
        Assn.list (pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) + d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
          ((flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).drop (d.esY.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell))) *
      (Assn.list (pTabs + d.z * (d.cfg.tabCap * d.cfg.Z))
          (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Zs d.esZ) *
        Assn.list (pTabs + d.z * (d.cfg.tabCap * d.cfg.Z) + d.esZ.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)
          ((flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.z).drop (d.esZ.length * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell)))) *
    Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) *
    Assn.block pCand (zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell) *
    Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) *
    Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.list d.cfg.pBag d.bagFlat *
    Assn.list d.cfg.pEdges d.edgesFlat *
    Assn.list pTabs (flatSetRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u rowU') *
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
    Assn.block pCand d.cfg.Z *
    Assn.block pEvalScr d.cfg.evalScrW *
    Assn.block pInsScr d.cfg.insScrW from by
    rw [← hbag_split, ← hedge_split, ← hY_split, ← hZ_split, hFtabs_set rowU' hrowU'_len,
      ← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]
    have hrow : Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z))
        (encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X es) *
        Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + es.length * d.cfg.Z) pad =
      Assn.list (pTabs + d.u * (d.cfg.tabCap * d.cfg.Z)) rowU' := by
      dsimp only [rowU']; rw [Assn.list_append, encodeZetaTable_length, ← hZeq]
    rw [hrow])
  sep_step -- return 0

theorem zetaNodeTwoCfg_meets {ws : ℕ} {prog : Program} {f adhP twoCoreP : ℕ}
    {Tadh : ℕ → ℕ} {Tcore : ZetaNodeTwoIn → ℕ}
    (hf : prog.procs[f]? = some (zetaNodeTwoCfg adhP twoCoreP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hcore : Meets ws prog twoCoreP ((zetaNodeTwoCoreSpec ws).withCost fun d _ => Tcore d)) :
    Meets ws prog f ((zetaNodeTwoSpec ws).withCost fun d _ =>
      3 * Tadh (d.cfg.ell + 1) + Tcore d + 260) := by
  sep_enter d with hpre
  sep_apply (show Assn.block pScr (zetaCfgScrWords d.cfg) =
    ⨆ initScr : List ℕ, ⌜initScr.length = zetaCfgScrWords d.cfg⌝ *
      Assn.list pScr initScr from rfl)
  sep_words
  have hpre' := hpre
  rcases hpre' with ⟨hdims, hu, hy, hz, huy, huz, hyz, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, hpar_z, hblz, hbz_B, hbagz,
    _, _, _, _, _, _, _, _, _, hws_pre⟩
  set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  set Y : Finset ℕ := d.by_ ∩ d.HB.verts
  set Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have hscr_pos : 0 < zetaCfgScrWords d.cfg := by unfold zetaCfgScrWords; omega
  have hscr_end : pScr + zetaCfgScrWords d.cfg ≤ 2 ^ ws := by
    have := ‹initScr ≠ [] → pScr + initScr.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by omega)); omega
  have hins_pos : 1 ≤ d.cfg.insScrW := by rw [hdims.2.2.2.2.2.2.1]; unfold zetaInsScrWords bkMaxNodes; omega
  have hB_pos : 0 < d.cfg.ell + 1 := Nat.succ_pos _
  have hcap_pos : 1 ≤ d.cfg.cap := by omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hB_le_BB : d.cfg.ell + 1 ≤ (d.cfg.ell + 1) * (d.cfg.ell + 1) := Nat.le_mul_self _
  have hcapB_le : d.cfg.cap * (d.cfg.ell + 1) ≤ d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) :=
    Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have huB_lt : d.u * (d.cfg.ell + 1) < d.cfg.cap * (d.cfg.ell + 1) := Nat.mul_lt_mul_of_pos_right hu hB_pos
  have huBB_lt : d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hB_pos hB_pos)
  have huTab_lt : d.u * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hcapTab_pos hZ_pos)
  have hyTab_lt : d.y * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hy (Nat.mul_pos hcapTab_pos hZ_pos)
  have hzTab_lt : d.z * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hz (Nat.mul_pos hcapTab_pos hZ_pos)
  have hpBag_u : d.cfg.pBag + d.u * (d.cfg.ell + 1) < 2 ^ ws := by
    have := ‹d.bagFlat ≠ [] → d.cfg.pBag + d.bagFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos hB_pos)); omega
  have hpEdg_u : d.cfg.pEdges + d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < 2 ^ ws := by
    have := ‹d.edgesFlat ≠ [] → d.cfg.pEdges + d.edgesFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hB_pos hB_pos))); omega
  have hpTab_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos))); omega
  have hscr_sum : pScr + (3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW) ≤ 2 ^ ws := hscr_end
  have h1_ws : 1 < 2 ^ ws := by omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; omega
  have h3B_ws : 3 * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; omega
  have hBB_ws : (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; omega
  have huB_ws : d.u * (d.cfg.ell + 1) < 2 ^ ws := by omega
  have huBB_ws : d.u * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) < 2 ^ ws := by omega
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by omega
  have huTab_ws : d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hyTab_ws : d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hzTab_ws : d.z * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpTab_u : pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpTab_y : pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpTab_z : pTabs + d.z * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws := by omega
  have hpAdhY_ws : pScr + (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpAdhZ_ws : pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpWOut_ws : pScr + 3 * (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpQOut_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by omega
  have hpCand_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW < 2 ^ ws := by omega
  have hpEval_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws := by omega
  have hpIns_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws := by omega
  have hws_adh : d.cfg.cap * (d.cfg.ell + 1) + 2 * (d.cfg.ell + 1) + 32 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws_pre; omega
  have hL_ws : d.cfg.cap + 1 < 2 ^ ws := by
    have := Nat.le_mul_of_pos_right d.cfg.cap (by omega : 0 < d.cfg.ell + 1); omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hXleB : X.card ≤ d.cfg.ell + 1 := le_trans (Finset.card_le_card hXB) hHBcard
  have hYleB : Y.card ≤ d.cfg.ell + 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) hHBcard
  have hZleB : Zs.card ≤ d.cfg.ell + 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) hHBcard
  have hpar_y_ne : d.parList.getD d.y d.cfg.cap ≠ d.cfg.cap := by rw [hpar_y]; omega
  have hpar_z_ne : d.parList.getD d.z d.cfg.cap ≠ d.cfg.cap := by rw [hpar_z]; omega
  have hY_if : (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts) = Y :=
    ite_eq_right_iff.mpr fun h => absurd h hpar_y_ne
  have hZ_if : (if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts) = Zs :=
    ite_eq_right_iff.mpr fun h => absurd h hpar_z_ne
  have hpar_data_u : d.parList.getD d.u d.cfg.cap < d.cfg.cap →
      d.parList.getD d.u d.cfg.cap ≠ d.u ∧
      d.blList.getD d.u 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) d.u = encodeBagRow (d.cfg.ell + 1) d.HB.verts ∧
      d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) (d.parList.getD d.u d.cfg.cap) = encodeBagRow (d.cfg.ell + 1) d.bp := fun h =>
    let ⟨h1, h2, h3, h4⟩ := hpar_data h
    ⟨h1, hblu, hHBcard, hbagu, h2, h3, h4⟩
  have hpar_data_y : d.parList.getD d.y d.cfg.cap < d.cfg.cap →
      d.parList.getD d.y d.cfg.cap ≠ d.y ∧
      d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) d.y = encodeBagRow (d.cfg.ell + 1) d.by_ ∧
      d.blList.getD (d.parList.getD d.y d.cfg.cap) 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) (d.parList.getD d.y d.cfg.cap) = encodeBagRow (d.cfg.ell + 1) d.HB.verts := fun _ =>
    ⟨by rw [hpar_y]; exact huy, hbly, hby_B, hbagy, by rw [hpar_y]; exact hblu, hHBcard, by rw [hpar_y]; exact hbagu⟩
  have hpar_data_z : d.parList.getD d.z d.cfg.cap < d.cfg.cap →
      d.parList.getD d.z d.cfg.cap ≠ d.z ∧
      d.blList.getD d.z 0 = d.bz_.card ∧ d.bz_.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) d.z = encodeBagRow (d.cfg.ell + 1) d.bz_ ∧
      d.blList.getD (d.parList.getD d.z d.cfg.cap) 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) (d.parList.getD d.z d.cfg.cap) = encodeBagRow (d.cfg.ell + 1) d.HB.verts := fun _ =>
    ⟨by rw [hpar_z]; exact huz, hblz, hbz_B, hbagz, by rw [hpar_z]; exact hblu, hHBcard, by rw [hpar_z]; exact hbagu⟩
  sep_apply (Assn.list_le_block (a := pScr) ‹initScr.length = zetaCfgScrWords d.cfg›)
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  clear hws_pre hscr_sum hscr_end hscr_pos hins_pos hB_le_BB hcapB_le htab_le hpTab_end
    huB_lt huBB_lt huTab_lt hyTab_lt hzTab_lt hB_pos hcap_pos hZ_pos hcapTab_pos hdims
    hHBcan hHBcard hBW hblu hbagu hedgeu hpar_data hbly hby_B hbagy hblz hbz_B hbagz
    hXB hpar_y_ne hpar_z_ne hedgelen htablen hlenslen huy huz hyz
  sep_step -- tw
  sep_step -- W
  sep_step -- ell
  sep_step -- cap
  sep_step -- tabCap
  sep_step -- Z
  sep_step -- qOff
  sep_step -- qW
  sep_step -- capOutQ
  sep_step -- evalScrW
  sep_step -- pPar
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pEdges
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at htw hW hell hcap htabCap hZ hqOff hqW hcapOutQ hevalScrW hpPar hpBagLen hpBag hpEdges
  subst tw; subst W; subst ell; subst cap; subst tabCap
  subst Z; subst qOff; subst qW; subst capOutQ; subst evalScrW
  subst pPar; subst pBagLen; subst pBag; subst pEdges
  clear hcfg_end hcfg_len
  sep_step -- B := ell + 1
  subst B
  sep_step -- pAdhX := pScr
  sep_step -- pAdhY := pScr + B
  subst pAdhY
  sep_step -- pAdhZ := pAdhY + B
  subst pAdhZ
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
  clear hpAdhY_ws hpAdhZ_ws hpWOut_ws hpQOut_ws hpCand_ws hpEval_ws hpIns_ws h3B_ws h1_ws hB_ws
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.u, d.parList, d.blList, d.bagFlat, d.HB.verts, d.bp)
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.y, d.parList, d.blList, d.bagFlat, d.by_, d.HB.verts)
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.z, d.parList, d.blList, d.bagFlat, d.bz_, d.HB.verts)
  clear hpar_data_u hpar_data_y hpar_data_z hws_adh hplen hbllen hbaglen hpar_le hu hy hz
  rw [hY_if] at hkY
  rw [hZ_if] at hkZ
  sep_apply (show Assn.list (pScr + (d.cfg.ell + 1))
        ((if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) +
        (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card)
        (d.cfg.ell + 1 - (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card) *
      Assn.list (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1))
        ((if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts).sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) +
        (if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts).card)
        (d.cfg.ell + 1 - (if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts).card) =
    Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card) *
      Assn.list (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (Zs.sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) + Zs.card) (d.cfg.ell + 1 - Zs.card) from by
    rw [hY_if, hZ_if])
  clear hY_if hZ_if
  sep_step -- pBagU := pBag + u * B
  subst pBagU
  sep_step -- pEdgesU := pEdges + u * (B * B)
  subst pEdgesU
  sep_step -- stride := tabCap * Z
  subst stride
  sep_step -- pTabU := pTabs + u * stride
  subst pTabU
  sep_step -- pTabY := pTabs + y * stride
  subst pTabY
  sep_step -- pTabZ := pTabs + z * stride
  subst pTabZ
  clear hBB_ws huB_ws huBB_ws htabZ_ws huTab_ws hyTab_ws hzTab_ws hpBag_u hpEdg_u hpTab_u hpTab_y hpTab_z
  sep_step from d
  sep_apply (show Assn.list pScr (X.sort (· ≤ ·)) * Assn.block (pScr + X.card) (d.cfg.ell + 1 - X.card) *
      (Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
        Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card)) *
      (Assn.list (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (Zs.sort (· ≤ ·)) *
        Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) + Zs.card) (d.cfg.ell + 1 - Zs.card)) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1)) ((d.cfg.ell + 1) * (d.cfg.ell + 1)) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1)) (d.cfg.capOut * d.cfg.qW) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW) d.cfg.Z *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + d.cfg.Z) d.cfg.evalScrW *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW) d.cfg.insScrW ≤
    Assn.block pScr (zetaCfgScrWords d.cfg) from by
    rw [assn_zetaCfgScr_split pScr d.cfg]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (repack_adh_block pScr (d.cfg.ell + 1) hXleB)
        (repack_adh_block (pScr + (d.cfg.ell + 1)) (d.cfg.ell + 1) hYleB))
        (repack_adh_block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (d.cfg.ell + 1) hZleB))
        le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  sep_step -- return 0

end ZetaNodeOneTwo

end MinorDecomp.Dyn
