module

public import MinorDecomp.Dyn.WramZetaTrace2

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Unary and Binary Per-Node `zetaDP` Traceback Wrappers (`WramZetaTrace3`)

Implements and verifies the 1-child and 2-child `ZetaCfg`-unpacking traceback wrappers used by
`zetaTraceStep` and `zetaTraceback` (`[Dyn2023, Lemma 4.23, App. A.3]`):

* `zetaTraceNodeOneCore` & `zetaTraceNodeOneCfg`: resolves a 1-child prefix node `u` via
  `tdAdhesion` and `zetaTraceOne`, writing `pSelIdx[y] := iy`.
* `zetaTraceNodeTwoCore` & `zetaTraceNodeTwoCfg`: resolves a 2-child prefix node `u` via
  `tdAdhesion` and `zetaTraceTwo` (using `pCand` as the 2-word output buffer), writing
  `pSelIdx[y] := iy` and `pSelIdx[z] := iz`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: 1-Child Traceback Wrapper (`zetaTraceNodeOneCore` & `zetaTraceNodeOneCfg`) -/

section ZetaTraceOneTwoWrap

/-- Core 1-child prefix traceback step: reads `eIdx = pSelIdx[u]`, calls `zetaTraceOne`,
and writes `pSelIdx[y] := iy`. -/
wram_def zetaTraceNodeOneCore (traceOneP : ℕ)
    (tw, W, ell, Z, qW,
     pBagLen, pLens, pSelIdx, pBagU, pEdgesU, pTabU, pTabY,
     pAdhX, kX, pAdhY, kY, pWOut, pQOut, pEvalScr, pInsScr, u, y) {
  kB := mem[pBagLen + u]
  lenY := mem[pLens + y]
  eIdx := mem[pSelIdx + u]
  pTarget := pTabU + eIdx * Z
  iy := traceOneP(tw, W, ell, Z, qW, pBagU, kB, pEdgesU, pAdhX, kX, pAdhY, kY,
    pTabY, lenY, pTarget, pWOut, pQOut, pEvalScr, pInsScr)
  mem[pSelIdx + y] := iy
  return 0
}

/-- Config-unpacking, scratch-splitting, and adhesion-computing wrapper for `zetaTraceNodeOneCore`. -/
wram_def zetaTraceNodeOneCfg (adhP oneCoreP : ℕ) (pCfg, pTabs, pLens, pSelIdx, pScr, u, y) {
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
  pAdhY := pScr + B
  pWOut := pScr + 3 * B
  pQOut := pWOut + B * B
  pEvalScr := pQOut + capOutQ + Z
  pInsScr := pEvalScr + evalScrW
  kX := adhP(pPar, pBagLen, pBag, cap, B, u, pAdhX)
  kY := adhP(pPar, pBagLen, pBag, cap, B, y, pAdhY)
  pBagU := pBag + u * B
  pEdgesU := pEdges + u * (B * B)
  stride := tabCap * Z
  pTabU := pTabs + u * stride
  pTabY := pTabs + y * stride
  _r := oneCoreP(tw, W, ell, Z, qW,
    pBagLen, pLens, pSelIdx, pBagU, pEdgesU, pTabU, pTabY,
    pAdhX, kX, pAdhY, kY, pWOut, pQOut, pEvalScr, pInsScr, u, y)
  return 0
}

structure ZetaTraceNodeOneIn where
  cfg : ZetaCfg
  u : ℕ
  y : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  tabsFlat : List ℕ
  lens : List ℕ
  selIdx : List ℕ
  HB : FinGraph
  bp : Finset ℕ
  by_ : Finset ℕ
  esU : List (ZetaEntry cfg.tw cfg.W)
  esY : List (ZetaEntry cfg.tw cfg.W)

def ZetaTraceNodeOneIn.Pre (ws : ℕ) (d : ZetaTraceNodeOneIn) : Prop :=
  let B := d.cfg.ell + 1
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let eIdx := d.selIdx.getD d.u 0
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧ d.y < d.cfg.cap ∧ d.u ≠ d.y ∧
  d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧
  d.bagFlat.length = d.cfg.cap * B ∧ d.edgesFlat.length = d.cfg.cap * (B * B) ∧
  d.tabsFlat.length = d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ∧
  d.lens.length = d.cfg.cap ∧ d.selIdx.length = d.cfg.cap ∧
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
  d.esU.length ≤ d.cfg.tabCap ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).take (d.esU.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X d.esU ∧
  d.lens.getD d.y 0 = d.esY.length ∧ d.esY.length ≤ d.cfg.tabCap ∧
  (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset Y) ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).take (d.esY.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY ∧
  (∃ he : eIdx < d.esU.length,
    (d.esU[eIdx]'he).2.2.1 ⊆ pairFinset X ∧
    ∃ ey ∈ d.esY, ZetaOneMatch d.cfg.tw d.cfg.W d.HB X Y ey (d.esU[eIdx]'he)) ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + 512 < 2 ^ ws

def ZetaTraceNodeOneIn.Post (d : ZetaTraceNodeOneIn) (iy : ℕ) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let eIdx := d.selIdx.getD d.u 0
  ∃ hy : iy < d.esY.length,
    ∀ he : eIdx < d.esU.length,
      ZetaOneMatch d.cfg.tw d.cfg.W d.HB X Y (d.esY[iy]'hy) (d.esU[eIdx]'he)

noncomputable def zetaTraceNodeOneCoreSpec (ws : ℕ) : Spec ZetaTraceNodeOneIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pAdhX : ℕ) (pAdhY : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, d.cfg.qW,
          d.cfg.pBagLen, pLens, pSelIdx,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pWOut, pQOut, pEvalScr, pInsScr, d.u, d.y] ∧
        pInsScr + d.cfg.insScrW < 2 ^ ws ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args _ =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pAdhX : ℕ) (pAdhY : ℕ)
      (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ) (iy : ℕ),
      let B := d.cfg.ell + 1
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, d.cfg.qW,
          d.cfg.pBagLen, pLens, pSelIdx,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pWOut, pQOut, pEvalScr, pInsScr, d.u, d.y] ∧ d.Post iy⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx (d.selIdx.set d.y iy) *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaTraceNodeOneSpec (ws : ℕ) : Spec ZetaTraceNodeOneIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, d.u, d.y] ∧
        pScr + zetaCfgScrWords d.cfg < 2 ^ ws ∧ d.Pre ws⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.block pScr (zetaCfgScrWords d.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ) (iy : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, d.u, d.y] ∧ d.Post iy⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx (d.selIdx.set d.y iy) *
      Assn.block pScr (zetaCfgScrWords d.cfg)

private lemma bag_focus_verts {cap B u : ℕ} {bagFlat : List ℕ} {V : Finset ℕ} (pBag : ℕ)
    (hbaglen : bagFlat.length = cap * B) (hu : u < cap)
    (hrow : flatRow bagFlat B u = encodeBagRow B V) :
    ∃ F : Assn, Assn.list pBag bagFlat = flatFrameAtom F * Assn.list (pBag + u * B) (V.sort (· ≤ ·)) := by
  have h := assn_flat_split_row pBag hbaglen hu
  rw [hrow] at h
  unfold encodeBagRow at h
  rw [Assn.list_append, Finset.length_sort] at h
  refine ⟨Assn.list pBag (bagFlat.take (u * B)) *
      Assn.list (pBag + u * B + V.card) (List.replicate (B - V.card) 0) *
      Assn.list (pBag + (u + 1) * B) (bagFlat.drop ((u + 1) * B)), ?_⟩
  rw [flatFrameAtom_def, h]; ac_rfl

private lemma tabs_focus_one_child {L tw W ell cap tabCap Z u y eIdx : ℕ} {X Y : Finset ℕ}
    {tabsFlat : List ℕ} {esU esY : List (ZetaEntry tw W)} (pTabs : ℕ)
    (hZeq : Z = zetaEntryWords tw W ell) (htablen : tabsFlat.length = cap * (tabCap * Z))
    (hu : u < cap) (hy : y < cap) (huy : u ≠ y)
    (htakeU : (flatRow tabsFlat (tabCap * Z) u).take (esU.length * Z) =
        encodeZetaTable L tw W ell X esU)
    (htakeY : (flatRow tabsFlat (tabCap * Z) y).take (esY.length * Z) =
        encodeZetaTable L tw W ell Y esY)
    (heIdx : eIdx < esU.length) :
    ∃ F : Assn,
      Assn.list pTabs tabsFlat =
        flatFrameAtom F *
            Assn.list (pTabs + u * (tabCap * Z) + eIdx * Z)
                (encodeZetaEntry L tw W ell X (esU[eIdx]'heIdx)) *
          Assn.list (pTabs + y * (tabCap * Z)) (encodeZetaTable L tw W ell Y esY) := by
  subst hZeq
  obtain ⟨F0, h⟩ := exists_frame_flat_two_rows pTabs htablen hu hy huy
  rw [assn_zeta_row_split (pTabs + u * (tabCap * zetaEntryWords tw W ell)) X esU _ htakeU,
      assn_encodeZetaTable_split_at (pTabs + u * (tabCap * zetaEntryWords tw W ell)) heIdx,
      assn_zeta_row_split (pTabs + y * (tabCap * zetaEntryWords tw W ell)) Y esY _ htakeY] at h
  refine ⟨flatFrameAtom F0 *
      Assn.list (pTabs + u * (tabCap * zetaEntryWords tw W ell))
          (encodeZetaTable L tw W ell X (esU.take eIdx)) *
      Assn.list
          (pTabs + u * (tabCap * zetaEntryWords tw W ell) + (eIdx + 1) * zetaEntryWords tw W ell)
              (encodeZetaTable L tw W ell X (esU.drop (eIdx + 1))) *
      Assn.list (pTabs + u * (tabCap * zetaEntryWords tw W ell) + esU.length * zetaEntryWords tw W ell) ((flatRow tabsFlat (tabCap * zetaEntryWords tw W ell) u).drop (esU.length * zetaEntryWords tw W ell)) *
      Assn.list (pTabs + y * (tabCap * zetaEntryWords tw W ell) + esY.length * zetaEntryWords tw W ell) ((flatRow tabsFlat (tabCap * zetaEntryWords tw W ell) y).drop (esY.length * zetaEntryWords tw W ell)), ?_⟩
  rw [flatFrameAtom_def, h]; ac_rfl

theorem zetaTraceNodeOneCore_meets {ws : ℕ} {prog : Program} {f traceOneP : ℕ}
    {TtrOne : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceNodeOneCore traceOneP))
    (htr : Meets ws prog traceOneP ((zetaTraceOneSpec ws).withCost fun d _ =>
      TtrOne d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaTraceNodeOneCoreSpec ws).withCost fun d _ =>
      TtrOne d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap + 100) := by
  sep_enter d with hpIns_ws hpre
  rcases hpre with ⟨hdims, hu, hy, huy, hplen, hbllen, hbaglen, hedgelen, htablen, hlenslen, hsellen,
    hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data, hpar_y, hbly, hby_B, hbagy,
    hesU_cap, htabU_take, hleny, hesY_cap, hesY_W, htabY_take, ⟨heIdx_lt, htW, hey_ex⟩, hws⟩
  sep_words
  wr_set B := d.cfg.ell + 1
  wr_set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  wr_set Y : Finset ℕ := d.by_ ∩ d.HB.verts
  wr_set eIdx := d.selIdx.getD d.u 0
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.two_pow_pos _) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hpBL_u : d.cfg.pBagLen + d.u < 2 ^ ws := by
    have := ‹d.blList ≠ [] → d.cfg.pBagLen + d.blList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLens_y : pLens + d.y < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpSel_u : pSelIdx + d.u < 2 ^ ws := by
    have := ‹d.selIdx ≠ [] → pSelIdx + d.selIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpSel_y : pSelIdx + d.y < 2 ^ ws := by
    have := ‹d.selIdx ≠ [] → pSelIdx + d.selIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpTabs_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos)))
    rwa [htablen] at this
  have huTab_end : (d.u + 1) * (d.cfg.tabCap * d.cfg.Z) ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_le_mul_right _ hu
  have heIdx_Z_lt : eIdx * d.cfg.Z < d.cfg.tabCap * d.cfg.Z :=
    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le heIdx_lt hesU_cap) hZ_pos
  have hpTarget_ws : pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + eIdx * d.cfg.Z < 2 ^ ws := by
    have h1 : d.u * (d.cfg.tabCap * d.cfg.Z) + d.cfg.tabCap * d.cfg.Z =
        (d.u + 1) * (d.cfg.tabCap * d.cfg.Z) := by ring
    wr_omega
  have heZ_ws : eIdx * d.cfg.Z < 2 ^ ws := by wr_omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hYB : Y ⊆ d.HB.verts := Finset.inter_subset_right
  have hws_tr_plain : d.cfg.tabCap * d.cfg.Z + d.cfg.capOut * d.cfg.qW +
      d.cfg.evalScrW + d.cfg.insScrW + d.cfg.Z + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; dsimp only [B] at hws htab_le; wr_omega
  sep_step -- kB := mem[pBagLen + u]
  have hkB_eq : kB = d.HB.verts.card := by rw [hkB, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblu
  subst hkB_eq
  sep_step -- lenY := mem[pLens + y]
  have hlenY_eq : lenY = d.esY.length := by rw [hlenY, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hleny
  subst hlenY_eq
  sep_step -- eIdx := mem[pSelIdx + u]
  have heIdx_eq : eIdx_1 = eIdx := by rw [heIdx_1, ← List.getD_eq_getElem _ 0 (by wr_omega)]
  subst heIdx_eq
  sep_step -- pTarget := pTabU + eIdx * Z
  subst pTarget
  rcases hdims with ⟨hZeq, hqWeq, _, _, hcapOut_le, hEvWeq, hInsWeq, _⟩
  obtain ⟨Fbag, hFbag⟩ := bag_focus_verts d.cfg.pBag hbaglen hu hbagu
  obtain ⟨Fedg, hFedg⟩ := flat_focus_row d.cfg.pEdges hedgelen hu
  obtain ⟨Ftab, hFtab⟩ := tabs_focus_one_child pTabs hZeq htablen hu hy huy htabU_take htabY_take heIdx_lt
  sep_apply hFbag
  sep_apply hFedg
  rw [hedgeu]
  sep_apply hFtab
  have hpIns_ws' : pInsScr + zetaInsScrWords d.cfg.tw d.cfg.W < 2 ^ ws := by
    rw [← hInsWeq]; exact hpIns_ws
  have hws_tr : d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]; exact hws_tr_plain
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by wr_omega
  have hAfter : Unit → _ := fun _ =>
    And.intro hqWeq (And.intro hEvWeq (And.intro hInsWeq (And.intro hFbag
      (And.intro hFedg (And.intro hFtab (And.intro hedgeu (And.intro hey_ex
        (And.intro hZ_pos (And.intro hsellen (And.intro hy (And.intro heIdx_lt htabZ_ws)))))))))))
  sep_apply (show Assn.block pQOut (d.cfg.capOut * d.cfg.qW) =
    Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) from by rw [hqWeq])
  sep_apply (show Assn.block pEvalScr d.cfg.evalScrW =
    Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr d.cfg.insScrW =
    Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by rw [hInsWeq])
  clear * - htr hAfter hBW hHBcan hHBcard hXB hYB hesY_cap hesY_W htW hcapOut_le hZeq hqWeq hpIns_ws' hws_tr heIdx_lt
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.ell, d.HB, X, Y, d.esY,
    d.esU[eIdx]'heIdx_lt, d.cfg.tabCap, d.cfg.capOut, d.cfg.cap + 1⟩ : ZetaTraceOneIn)
  obtain ⟨hqWeq, hEvWeq, hInsWeq, hFbag, hFedg, hFtab, hedgeu, hey_ex, hZ_pos, hsellen, hy, heIdx_lt, htabZ_ws⟩ := hAfter ()
  sep_apply (show Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) =
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) from by rw [hqWeq])
  sep_apply (show Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) =
    Assn.block pEvalScr d.cfg.evalScrW from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.block pInsScr d.cfg.insScrW from by rw [hInsWeq])
  sep_apply hFtab.symm
  rw [← hedgeu]
  sep_apply hFedg.symm
  sep_apply hFbag.symm
  obtain ⟨hy_lt, hmatch⟩ := (‹(∃ ey ∈ d.esY, _) → _›) hey_ex
  have hiy_ws : iy < 2 ^ ws := by
    have : d.cfg.tabCap ≤ d.cfg.tabCap * d.cfg.Z := Nat.le_mul_of_pos_right _ hZ_pos
    wr_omega
  have hpost : d.Post iy := ⟨hy_lt, fun _ => hmatch⟩
  clear hFbag hFedg hFtab hws_tr hpIns_ws'
  sep_step -- mem[pSelIdx + y] := iy
  sep_step -- return 0

private lemma zetaTraceNodeOneCfg_prep {ws : ℕ} (d : ZetaTraceNodeOneIn) (pTabs pScr : ℕ)
    (hpre : d.Pre ws) (hpScr_ws : pScr + zetaCfgScrWords d.cfg < 2 ^ ws)
    (hpBag_end : d.bagFlat ≠ [] → d.cfg.pBag + d.bagFlat.length ≤ 2 ^ ws)
    (hpEdg_end : d.edgesFlat ≠ [] → d.cfg.pEdges + d.edgesFlat.length ≤ 2 ^ ws)
    (hpTab_end : d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws) :
    let B := d.cfg.ell + 1
    let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
    let Y : Finset ℕ := d.by_ ∩ d.HB.verts
    d.u < d.cfg.cap ∧ d.y < d.cfg.cap ∧
    d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧ d.bagFlat.length = d.cfg.cap * B ∧
    1 < 2 ^ ws ∧ d.cfg.cap * B + 2 * B + 32 < 2 ^ ws ∧
    X.card ≤ B ∧ Y.card ≤ B ∧
    (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts) = Y ∧
    d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap ∧ d.parList.getD d.y d.cfg.cap ≤ d.cfg.cap ∧
    (d.parList.getD d.u d.cfg.cap < d.cfg.cap →
      d.parList.getD d.u d.cfg.cap ≠ d.u ∧
      d.blList.getD d.u 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ B ∧ flatRow d.bagFlat B d.u = encodeBagRow B d.HB.verts ∧
      d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.u d.cfg.cap) = encodeBagRow B d.bp) ∧
    (d.parList.getD d.y d.cfg.cap < d.cfg.cap →
      d.parList.getD d.y d.cfg.cap ≠ d.y ∧
      d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧ flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
      d.blList.getD (d.parList.getD d.y d.cfg.cap) 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.y d.cfg.cap) = encodeBagRow B d.HB.verts) ∧
    d.cfg.pBag + d.u * B < 2 ^ ws ∧ d.cfg.pEdges + d.u * (B * B) < 2 ^ ws ∧
    pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    d.cfg.tabCap * d.cfg.Z < 2 ^ ws ∧
    d.u * B < 2 ^ ws ∧ d.u * (B * B) < 2 ^ ws ∧
    d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧ d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    B < 2 ^ ws ∧ 3 * B < 2 ^ ws ∧ B * B < 2 ^ ws ∧
    pScr + B < 2 ^ ws ∧ pScr + 3 * B < 2 ^ ws ∧
    pScr + 3 * B + B * B < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW < 2 ^ ws := by
  rcases hpre with ⟨hdims, hu, hy, huy, hplen, hbllen, hbaglen, hedgelen, htablen, _, _,
    _, hHBcard, _, hblu, hbagu, _, hpar_le, hpar_data, hpar_y, hbly, hby_B, hbagy,
    _, _, _, _, _, _, _, hws⟩
  wr_set B := d.cfg.ell + 1
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.two_pow_pos _) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cfg.cap * B ≤ d.cfg.cap * (B * B) := Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have hpTabs_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := hpTab_end (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos)))
    rwa [htablen] at this
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by
    have : 1 * (d.cfg.tabCap * d.cfg.Z) ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := Nat.mul_le_mul_right _ hcap_pos
    unfold zetaCfgScrWords at hws; wr_omega
  have huB : d.u * B < d.cfg.cap * B := Nat.mul_lt_mul_of_pos_right hu (by wr_omega)
  have huBB : d.u * (B * B) < d.cfg.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos (by wr_omega) (by wr_omega))
  have huTab : d.u * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hcapTab_pos hZ_pos)
  have hyTab : d.y * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hy (Nat.mul_pos hcapTab_pos hZ_pos)
  have hpBag_u : d.cfg.pBag + d.u * B < 2 ^ ws := by
    have := hpBag_end (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos (by wr_omega))); wr_omega
  have hpEdges_u : d.cfg.pEdges + d.u * (B * B) < 2 ^ ws := by
    have := hpEdg_end (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos (by wr_omega) (by wr_omega)))); wr_omega
  unfold zetaCfgScrWords at hws hpScr_ws
  dsimp only [B] at hcapB_le hws hpScr_ws huB huBB hpBag_u hpEdges_u ⊢
  refine ⟨hu, hy, hplen, hbllen, hbaglen, by wr_omega, by wr_omega,
    by split_ifs <;> [exact Nat.zero_le _; exact le_trans (Finset.card_le_card Finset.inter_subset_left) hHBcard],
    le_trans (Finset.card_le_card Finset.inter_subset_left) hby_B,
    by rw [hpar_y]; exact ite_eq_right_iff.mpr (fun h => by wr_omega),
    hpar_le, by rw [hpar_y]; wr_omega,
    fun hlt => by obtain ⟨h1, h2, h3, h4⟩ := hpar_data hlt; exact ⟨h1, hblu, hHBcard, hbagu, h2, h3, h4⟩,
    fun _ => by rw [hpar_y]; exact ⟨huy, hbly, hby_B, hbagy, hblu, hHBcard, hbagu⟩,
    hpBag_u, hpEdges_u, by wr_omega, by wr_omega, htabZ_ws,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

theorem zetaTraceNodeOneCfg_meets {ws : ℕ} {prog : Program} {f adhP oneCoreP : ℕ}
    {Tadh : ℕ → ℕ} {Tcore : ZetaTraceNodeOneIn → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceNodeOneCfg adhP oneCoreP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hcore : Meets ws prog oneCoreP ((zetaTraceNodeOneCoreSpec ws).withCost fun d _ => Tcore d)) :
    Meets ws prog f ((zetaTraceNodeOneSpec ws).withCost fun d _ =>
      2 * Tadh (d.cfg.ell + 1) + Tcore d + 260) := by
  sep_enter d with hpScr_ws hpre
  sep_words
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  obtain ⟨hu, hy, hplen, hbllen, hbaglen, h1_ws, hws_adh, hXleB, hYleB, hY_ite,
    hpar_le, hpar_y_le, hpar_u_data, hpar_y_data, hpBag_u, hpEdges_u, hpTab_u, hpTab_y,
    htabZ_ws, huB_ws, huBB_ws, huTab_ws, hyTab_ws, hB_ws, h3B_ws, hBB_ws,
    hpAdhY_ws, hpWOut_ws, hpQOut_ws, hpCand_ws, hpEval_ws, hpIns0_ws, hpIns_ws⟩ :=
    zetaTraceNodeOneCfg_prep d pTabs pScr hpre hpScr_ws ‹_› ‹_› ‹_›
  have hpre_save : Unit → d.Pre ws := fun _ => hpre
  have hAfterCfg : Unit → _ := fun _ =>
    And.intro hcore (And.intro hpre_save (And.intro hXleB (And.intro hYleB
      (And.intro hpBag_u (And.intro hpEdges_u (And.intro hpTab_u (And.intro hpTab_y
        (And.intro htabZ_ws (And.intro huB_ws (And.intro huBB_ws
          (And.intro huTab_ws (And.intro hyTab_ws hpIns_ws))))))))))))
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  clear * - hadh hAfterCfg hcfg_len hcfg_end hu hy hplen hbllen hbaglen h1_ws hws_adh
    hY_ite hpar_le hpar_y_le hpar_u_data hpar_y_data hB_ws h3B_ws hBB_ws
    hpAdhY_ws hpWOut_ws hpQOut_ws hpCand_ws hpEval_ws hpIns0_ws X Y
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
  subst tw; subst W; subst ell; subst cap; subst tabCap; subst Z; subst qW
  subst capOutQ; subst evalScrW; subst pPar; subst pBagLen; subst pBag; subst pEdges
  sep_step -- B := ell + 1
  subst B
  sep_step -- pAdhX := pScr
  sep_step -- pAdhY := pScr + B
  subst pAdhY
  sep_step -- pWOut := pScr + 3 * B
  subst pWOut
  sep_step -- pQOut := pWOut + B * B
  subst pQOut
  sep_step -- pEvalScr := pQOut + capOutQ + Z
  subst pEvalScr
  sep_step -- pInsScr := pEvalScr + evalScrW
  subst pInsScr
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.u, d.parList, d.blList, d.bagFlat, d.HB.verts, d.bp)
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.y, d.parList, d.blList, d.bagFlat, d.by_, d.HB.verts)
  rw [hY_ite] at hkY
  sep_apply (show Assn.list (pScr + (d.cfg.ell + 1))
        ((if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) +
        (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card)
        (d.cfg.ell + 1 - (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card) =
    Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card) from by rw [hY_ite])
  obtain ⟨hcore, hpre_save, hXleB, hYleB, hpBag_u, hpEdges_u, hpTab_u, hpTab_y,
    htabZ_ws, huB_ws, huBB_ws, huTab_ws, hyTab_ws, hpIns_ws⟩ := hAfterCfg ()
  clear * - hcore hpre_save hXleB hYleB hpBag_u hpEdges_u hpTab_u hpTab_y
    htabZ_ws huB_ws huBB_ws huTab_ws hyTab_ws hpIns_ws X Y hkX hkY
  sep_step -- pBagU
  subst pBagU
  sep_step -- pEdgesU
  subst pEdgesU
  sep_step -- stride
  subst stride
  sep_step -- pTabU
  subst pTabU
  sep_step -- pTabY
  subst pTabY
  have hpre_unpacked : d.Pre ws := hpre_save ()
  clear * - hcore hpre_unpacked hpIns_ws hXleB hYleB X Y hkX hkY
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

/-! ## Section 2: 2-Child Traceback Wrapper (`zetaTraceNodeTwoCore` & `zetaTraceNodeTwoCfg`) -/

/-- Core 2-child prefix traceback step: reads `eIdx = pSelIdx[u]`, calls `zetaTraceTwo` writing
`(iy, iz)` to `pOut2[0..2)`, and updates `pSelIdx[y] := iy`, `pSelIdx[z] := iz`. -/
wram_def zetaTraceNodeTwoCore (traceTwoP : ℕ)
    (tw, W, ell, Z, qOff, qW, L,
     pBagLen, pLens, pSelIdx, pBagU, pEdgesU, pTabU, pTabY, pTabZ,
     pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pOut2, pWOut, pQOut, pEvalScr, pInsScr, u, y, z) {
  kB := mem[pBagLen + u]
  lenY := mem[pLens + y]
  lenZ := mem[pLens + z]
  eIdx := mem[pSelIdx + u]
  pTarget := pTabU + eIdx * Z
  _r := traceTwoP(tw, W, ell, Z, qOff, qW, L, pBagU, kB, pEdgesU,
    pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pTabY, lenY, pTabZ, lenZ, pTarget,
    pOut2, pWOut, pQOut, pEvalScr, pInsScr)
  iy := mem[pOut2]
  iz := mem[pOut2 + 1]
  mem[pSelIdx + y] := iy
  mem[pSelIdx + z] := iz
  return 0
}

/-- Config-unpacking, scratch-splitting, and adhesion-computing wrapper for `zetaTraceNodeTwoCore`,
reusing the first 2 words of `pCand` as `pOut2` (since `Z ≥ 3`). -/
wram_def zetaTraceNodeTwoCfg (adhP twoCoreP : ℕ) (pCfg, pTabs, pLens, pSelIdx, pScr, u, y, z) {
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
  pOut2 := pQOut + capOutQ
  pEvalScr := pOut2 + Z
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
    pBagLen, pLens, pSelIdx, pBagU, pEdgesU, pTabU, pTabY, pTabZ,
    pAdhX, kX, pAdhY, kY, pAdhZ, kZ, pOut2, pWOut, pQOut, pEvalScr, pInsScr, u, y, z)
  return 0
}

structure ZetaTraceNodeTwoIn where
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
  selIdx : List ℕ
  HB : FinGraph
  bp : Finset ℕ
  by_ : Finset ℕ
  bz_ : Finset ℕ
  esU : List (ZetaEntry cfg.tw cfg.W)
  esY : List (ZetaEntry cfg.tw cfg.W)
  esZ : List (ZetaEntry cfg.tw cfg.W)

def ZetaTraceNodeTwoIn.Pre (ws : ℕ) (d : ZetaTraceNodeTwoIn) : Prop :=
  let B := d.cfg.ell + 1
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  let eIdx := d.selIdx.getD d.u 0
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧ d.y < d.cfg.cap ∧ d.z < d.cfg.cap ∧
  d.u ≠ d.y ∧ d.u ≠ d.z ∧ d.y ≠ d.z ∧
  d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧
  d.bagFlat.length = d.cfg.cap * B ∧ d.edgesFlat.length = d.cfg.cap * (B * B) ∧
  d.tabsFlat.length = d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ∧
  d.lens.length = d.cfg.cap ∧ d.selIdx.length = d.cfg.cap ∧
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
  d.esU.length ≤ d.cfg.tabCap ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).take (d.esU.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X d.esU ∧
  d.lens.getD d.y 0 = d.esY.length ∧ d.esY.length ≤ d.cfg.tabCap ∧
  d.lens.getD d.z 0 = d.esZ.length ∧ d.esZ.length ≤ d.cfg.tabCap ∧
  (∀ ey ∈ d.esY, ey.2.2.1 ⊆ pairFinset Y) ∧
  (∀ ez ∈ d.esZ, ez.2.2.1 ⊆ pairFinset Zs) ∧
  (∀ ey ∈ d.esY, ∀ ez ∈ d.esZ, ey.1 + ez.1 < 2 ^ ws ∧
    (ey.2.1 + ez.2.1) / (d.cfg.cap + 1) < 2 ^ ws ∧
    ey.2.1 % (d.cfg.cap + 1) + ez.2.1 % (d.cfg.cap + 1) < 2 ^ ws) ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.y).take (d.esY.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Y d.esY ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.z).take (d.esZ.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell Zs d.esZ ∧
  (∃ he : eIdx < d.esU.length,
    (d.esU[eIdx]'he).2.2.1 ⊆ pairFinset X ∧
    ∃ ey ∈ d.esY, ∃ ez ∈ d.esZ, ZetaTwoMatch d.cfg.tw d.cfg.W d.HB X Y Zs ey ez (d.esU[eIdx]'he)) ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + 512 < 2 ^ ws

def ZetaTraceNodeTwoIn.Post (d : ZetaTraceNodeTwoIn) (iy iz : ℕ) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  let eIdx := d.selIdx.getD d.u 0
  ∃ (hy : iy < d.esY.length) (hz : iz < d.esZ.length),
    ∀ he : eIdx < d.esU.length,
      ZetaTwoMatch d.cfg.tw d.cfg.W d.HB X Y Zs (d.esY[iy]'hy) (d.esZ[iz]'hz) (d.esU[eIdx]'he)

noncomputable def zetaTraceNodeTwoCoreSpec (ws : ℕ) : Spec ZetaTraceNodeTwoIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pOut2 : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      let qOff := 3 + B * B
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, qOff, d.cfg.qW, d.cfg.cap + 1,
          d.cfg.pBagLen, pLens, pSelIdx,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pTabs + d.z * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pAdhZ, Zs.card,
          pOut2, pWOut, pQOut, pEvalScr, pInsScr, d.u, d.y, d.z] ∧
        pInsScr + d.cfg.insScrW < 2 ^ ws ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (Zs.sort (· ≤ ·)) *
      Assn.block pOut2 2 *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args _ =>
    ⨆ (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pOut2 : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ) (iy : ℕ) (iz : ℕ),
      let B := d.cfg.ell + 1
      let qOff := 3 + B * B
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
      let Y : Finset ℕ := d.by_ ∩ d.HB.verts
      let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.ell, d.cfg.Z, qOff, d.cfg.qW, d.cfg.cap + 1,
          d.cfg.pBagLen, pLens, pSelIdx,
          d.cfg.pBag + d.u * B, d.cfg.pEdges + d.u * (B * B),
          pTabs + d.u * (d.cfg.tabCap * d.cfg.Z), pTabs + d.y * (d.cfg.tabCap * d.cfg.Z),
          pTabs + d.z * (d.cfg.tabCap * d.cfg.Z),
          pAdhX, X.card, pAdhY, Y.card, pAdhZ, Zs.card,
          pOut2, pWOut, pQOut, pEvalScr, pInsScr, d.u, d.y, d.z] ∧ d.Post iy iz⌝ *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx ((d.selIdx.set d.y iy).set d.z iz) *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.list pAdhY (Y.sort (· ≤ ·)) *
      Assn.list pAdhZ (Zs.sort (· ≤ ·)) *
      Assn.block pOut2 2 *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaTraceNodeTwoSpec (ws : ℕ) : Spec ZetaTraceNodeTwoIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, d.u, d.y, d.z] ∧
        pScr + zetaCfgScrWords d.cfg < 2 ^ ws ∧ d.Pre ws⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx d.selIdx *
      Assn.block pScr (zetaCfgScrWords d.cfg)
  post := fun d args _ =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pLens : ℕ) (pSelIdx : ℕ) (pScr : ℕ) (iy : ℕ) (iz : ℕ),
      ⌜args = [pCfg, pTabs, pLens, pSelIdx, pScr, d.u, d.y, d.z] ∧ d.Post iy iz⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pEdges d.edgesFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pLens d.lens *
      Assn.list pSelIdx ((d.selIdx.set d.y iy).set d.z iz) *
      Assn.block pScr (zetaCfgScrWords d.cfg)

private lemma tabs_focus_two_children {L tw W ell cap tabCap Z u y z eIdx : ℕ} {X Y Zs : Finset ℕ}
    {tabsFlat : List ℕ} {esU esY esZ : List (ZetaEntry tw W)} (pTabs : ℕ)
    (hZeq : Z = zetaEntryWords tw W ell) (htablen : tabsFlat.length = cap * (tabCap * Z))
    (hu : u < cap) (hy : y < cap) (hz : z < cap) (huy : u ≠ y) (huz : u ≠ z) (hyz : y ≠ z)
    (htakeU : (flatRow tabsFlat (tabCap * Z) u).take (esU.length * Z) =
        encodeZetaTable L tw W ell X esU)
    (htakeY : (flatRow tabsFlat (tabCap * Z) y).take (esY.length * Z) =
        encodeZetaTable L tw W ell Y esY)
    (htakeZ : (flatRow tabsFlat (tabCap * Z) z).take (esZ.length * Z) =
        encodeZetaTable L tw W ell Zs esZ)
    (heIdx : eIdx < esU.length) :
    ∃ F : Assn,
      Assn.list pTabs tabsFlat =
        flatFrameAtom F *
            Assn.list (pTabs + u * (tabCap * Z) + eIdx * Z)
                (encodeZetaEntry L tw W ell X (esU[eIdx]'heIdx)) *
          Assn.list (pTabs + y * (tabCap * Z)) (encodeZetaTable L tw W ell Y esY) *
          Assn.list (pTabs + z * (tabCap * Z)) (encodeZetaTable L tw W ell Zs esZ) := by
  subst hZeq
  obtain ⟨F0, h0, _⟩ := exists_frame_flat_three_rows pTabs htablen hu hy hz huy huz hyz
  rw [assn_zeta_row_split (pTabs + u * (tabCap * zetaEntryWords tw W ell)) X esU _ htakeU,
      assn_encodeZetaTable_split_at (pTabs + u * (tabCap * zetaEntryWords tw W ell)) heIdx,
      assn_zeta_row_split (pTabs + y * (tabCap * zetaEntryWords tw W ell)) Y esY _ htakeY,
      assn_zeta_row_split (pTabs + z * (tabCap * zetaEntryWords tw W ell)) Zs esZ _ htakeZ] at h0
  refine ⟨flatFrameAtom F0 *
      Assn.list (pTabs + u * (tabCap * zetaEntryWords tw W ell))
          (encodeZetaTable L tw W ell X (esU.take eIdx)) *
      Assn.list
          (pTabs + u * (tabCap * zetaEntryWords tw W ell) + (eIdx + 1) * zetaEntryWords tw W ell)
              (encodeZetaTable L tw W ell X (esU.drop (eIdx + 1))) *
      Assn.list (pTabs + u * (tabCap * zetaEntryWords tw W ell) + esU.length * zetaEntryWords tw W ell) ((flatRow tabsFlat (tabCap * zetaEntryWords tw W ell) u).drop (esU.length * zetaEntryWords tw W ell)) *
      Assn.list (pTabs + y * (tabCap * zetaEntryWords tw W ell) + esY.length * zetaEntryWords tw W ell) ((flatRow tabsFlat (tabCap * zetaEntryWords tw W ell) y).drop (esY.length * zetaEntryWords tw W ell)) *
      Assn.list (pTabs + z * (tabCap * zetaEntryWords tw W ell) + esZ.length * zetaEntryWords tw W ell) ((flatRow tabsFlat (tabCap * zetaEntryWords tw W ell) z).drop (esZ.length * zetaEntryWords tw W ell)), ?_⟩
  rw [flatFrameAtom_def, h0]; ac_rfl

theorem zetaTraceNodeTwoCore_meets {ws : ℕ} {prog : Program} {f traceTwoP : ℕ}
    {TtrTwo : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceNodeTwoCore traceTwoP))
    (htr : Meets ws prog traceTwoP ((zetaTraceTwoSpec ws).withCost fun d _ =>
      TtrTwo d.tw d.W d.ell d.capTab)) :
    Meets ws prog f ((zetaTraceNodeTwoCoreSpec ws).withCost fun d _ =>
      TtrTwo d.cfg.tw d.cfg.W d.cfg.ell d.cfg.tabCap + 140) := by
  sep_enter d with hpIns_ws hpre
  rcases hpre with ⟨hdims, hu, hy, hz, huy, huz, hyz, hplen, hbllen, hbaglen, hedgelen, htablen,
    hlenslen, hsellen, hHBcan, hHBcard, hBW, hblu, hbagu, hedgeu, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, hpar_z, hblz, hbz_B, hbagz,
    hesU_cap, htabU_take, hleny, hesY_cap, hlenz, hesZ_cap, hesY_W, hesZ_W, hsum_ws,
    htabY_take, htabZ_take, ⟨heIdx_lt, htW, hey_ex⟩, hws⟩
  sep_words
  wr_set B := d.cfg.ell + 1
  wr_set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  wr_set Y : Finset ℕ := d.by_ ∩ d.HB.verts
  wr_set Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  wr_set eIdx := d.selIdx.getD d.u 0
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.two_pow_pos _) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hpBL_u : d.cfg.pBagLen + d.u < 2 ^ ws := by
    have := ‹d.blList ≠ [] → d.cfg.pBagLen + d.blList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLens_y : pLens + d.y < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLens_z : pLens + d.z < 2 ^ ws := by
    have := ‹d.lens ≠ [] → pLens + d.lens.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpSel_u : pSelIdx + d.u < 2 ^ ws := by
    have := ‹d.selIdx ≠ [] → pSelIdx + d.selIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpSel_y : pSelIdx + d.y < 2 ^ ws := by
    have := ‹d.selIdx ≠ [] → pSelIdx + d.selIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpSel_z : pSelIdx + d.z < 2 ^ ws := by
    have := ‹d.selIdx ≠ [] → pSelIdx + d.selIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpTabs_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos)))
    rwa [htablen] at this
  have huTab_end : (d.u + 1) * (d.cfg.tabCap * d.cfg.Z) ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_le_mul_right _ hu
  have heIdx_Z_lt : eIdx * d.cfg.Z < d.cfg.tabCap * d.cfg.Z :=
    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le heIdx_lt hesU_cap) hZ_pos
  have hpTarget_ws : pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + eIdx * d.cfg.Z < 2 ^ ws := by
    have h1 : d.u * (d.cfg.tabCap * d.cfg.Z) + d.cfg.tabCap * d.cfg.Z =
        (d.u + 1) * (d.cfg.tabCap * d.cfg.Z) := by ring
    wr_omega
  have heZ_ws : eIdx * d.cfg.Z < 2 ^ ws := by wr_omega
  have hXB : X ⊆ d.HB.verts := by
    dsimp only [X]; split_ifs
    · exact Finset.empty_subset _
    · exact Finset.inter_subset_left
  have hYB : Y ⊆ d.HB.verts := Finset.inter_subset_right
  have hZB : Zs ⊆ d.HB.verts := Finset.inter_subset_right
  have hws_tr_plain : d.cfg.tabCap * d.cfg.Z + d.cfg.capOut * d.cfg.qW +
      d.cfg.evalScrW + d.cfg.insScrW + d.cfg.Z + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    unfold zetaCfgScrWords at hws; dsimp only [B] at hws htab_le; wr_omega
  sep_step -- kB := mem[pBagLen + u]
  have hkB_eq : kB = d.HB.verts.card := by rw [hkB, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblu
  subst hkB_eq
  sep_step -- lenY := mem[pLens + y]
  have hlenY_eq : lenY = d.esY.length := by rw [hlenY, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hleny
  subst hlenY_eq
  sep_step -- lenZ := mem[pLens + z]
  have hlenZ_eq : lenZ = d.esZ.length := by rw [hlenZ, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hlenz
  subst hlenZ_eq
  sep_step -- eIdx := mem[pSelIdx + u]
  have heIdx_eq : eIdx_1 = eIdx := by rw [heIdx_1, ← List.getD_eq_getElem _ 0 (by wr_omega)]
  subst heIdx_eq
  sep_step -- pTarget := pTabU + eIdx * Z
  subst pTarget
  rcases hdims with ⟨hZeq, hqWeq, _, _, hcapOut_le, hEvWeq, hInsWeq, _⟩
  obtain ⟨Fbag, hFbag⟩ := bag_focus_verts d.cfg.pBag hbaglen hu hbagu
  obtain ⟨Fedg, hFedg⟩ := flat_focus_row d.cfg.pEdges hedgelen hu
  obtain ⟨Ftab, hFtab⟩ := tabs_focus_two_children pTabs hZeq htablen hu hy hz huy huz hyz
    htabU_take htabY_take htabZ_take heIdx_lt
  sep_apply hFbag
  sep_apply hFedg
  rw [hedgeu]
  sep_apply hFtab
  have hpIns_ws' : pInsScr + zetaInsScrWords d.cfg.tw d.cfg.W < 2 ^ ws := by
    rw [← hInsWeq]; exact hpIns_ws
  have hws_tr : d.cfg.tabCap * zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell +
      d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq]; exact hws_tr_plain
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by wr_omega
  have hAfter : Unit → _ := fun _ =>
    And.intro hqWeq (And.intro hEvWeq (And.intro hInsWeq (And.intro hFbag
      (And.intro hFedg (And.intro hFtab (And.intro hedgeu (And.intro hey_ex
        (And.intro hZ_pos (And.intro hsellen (And.intro hy (And.intro hz
          (And.intro huy (And.intro huz (And.intro hyz (And.intro heIdx_lt htabZ_ws)))))))))))))))
  sep_apply (show Assn.block pQOut (d.cfg.capOut * d.cfg.qW) =
    Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) from by rw [hqWeq])
  sep_apply (show Assn.block pEvalScr d.cfg.evalScrW =
    Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr d.cfg.insScrW =
    Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by rw [hInsWeq])
  clear * - htr hAfter hBW hHBcan hHBcard hXB hYB hZB hesY_cap hesZ_cap hesY_W hesZ_W hsum_ws htW hcapOut_le
    hZeq hqWeq hpIns_ws' hws_tr heIdx_lt
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.ell, d.HB, X, Y, Zs, d.esY, d.esZ,
    d.esU[eIdx]'heIdx_lt, d.cfg.tabCap, d.cfg.capOut, d.cfg.cap + 1⟩ : ZetaTraceTwoIn)
  obtain ⟨hqWeq, hEvWeq, hInsWeq, hFbag, hFedg, hFtab, hedgeu, hey_ex, hZ_pos, hsellen, hy, hz,
    huy, huz, hyz, heIdx_lt, htabZ_ws⟩ := hAfter ()
  sep_words
  have hpOut2_end : pOut2 + 2 ≤ 2 ^ ws := by
    have := ‹[iy, iz] ≠ [] → pOut2 + [iy, iz].length ≤ 2 ^ ws› (by simp)
    simpa using this
  sep_apply (show Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) =
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) from by rw [hqWeq])
  sep_apply (show Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) =
    Assn.block pEvalScr d.cfg.evalScrW from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.block pInsScr d.cfg.insScrW from by rw [hInsWeq])
  sep_apply hFtab.symm
  rw [← hedgeu]
  sep_apply hFedg.symm
  sep_apply hFbag.symm
  have hpOut2_1 : pOut2 + 1 < 2 ^ ws := by wr_omega
  sep_step -- iy := mem[pOut2]
  sep_step -- iz := mem[pOut2 + 1]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiy_1 hiz_1
  subst iy_1; subst iz_1
  sep_apply (Assn.list_le_block (a := pOut2) (l := [iy, iz]) (n := 2) rfl)
  obtain ⟨hy_lt, hz_lt, hmatch⟩ := (‹(∃ ey ∈ d.esY, ∃ ez ∈ d.esZ, _) → _›) hey_ex
  have hiy_ws : iy < 2 ^ ws := by
    have : d.cfg.tabCap ≤ d.cfg.tabCap * d.cfg.Z := Nat.le_mul_of_pos_right _ hZ_pos; wr_omega
  have hiz_ws : iz < 2 ^ ws := by
    have : d.cfg.tabCap ≤ d.cfg.tabCap * d.cfg.Z := Nat.le_mul_of_pos_right _ hZ_pos; wr_omega
  have hpost : d.Post iy iz := ⟨hy_lt, hz_lt, fun _ => hmatch⟩
  clear hFbag hFedg hFtab hws_tr hpIns_ws'
  sep_step -- mem[pSelIdx + y] := iy
  sep_step -- mem[pSelIdx + z] := iz
  sep_step -- return 0

private lemma zetaTraceNodeTwoCfg_prep {ws : ℕ} (d : ZetaTraceNodeTwoIn) (pTabs pScr : ℕ)
    (hpre : d.Pre ws) (hpScr_ws : pScr + zetaCfgScrWords d.cfg < 2 ^ ws)
    (hpBag_end : d.bagFlat ≠ [] → d.cfg.pBag + d.bagFlat.length ≤ 2 ^ ws)
    (hpEdg_end : d.edgesFlat ≠ [] → d.cfg.pEdges + d.edgesFlat.length ≤ 2 ^ ws)
    (hpTab_end : d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws) :
    let B := d.cfg.ell + 1
    let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
    let Y : Finset ℕ := d.by_ ∩ d.HB.verts
    let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
    d.u < d.cfg.cap ∧ d.y < d.cfg.cap ∧ d.z < d.cfg.cap ∧
    d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧ d.bagFlat.length = d.cfg.cap * B ∧
    1 < 2 ^ ws ∧ 2 ≤ d.cfg.Z ∧ d.cfg.cap * B + 2 * B + 32 < 2 ^ ws ∧
    X.card ≤ B ∧ Y.card ≤ B ∧ Zs.card ≤ B ∧
    (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts) = Y ∧
    (if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts) = Zs ∧
    d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap ∧ d.parList.getD d.y d.cfg.cap ≤ d.cfg.cap ∧
    d.parList.getD d.z d.cfg.cap ≤ d.cfg.cap ∧
    (d.parList.getD d.u d.cfg.cap < d.cfg.cap →
      d.parList.getD d.u d.cfg.cap ≠ d.u ∧
      d.blList.getD d.u 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ B ∧ flatRow d.bagFlat B d.u = encodeBagRow B d.HB.verts ∧
      d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.u d.cfg.cap) = encodeBagRow B d.bp) ∧
    (d.parList.getD d.y d.cfg.cap < d.cfg.cap →
      d.parList.getD d.y d.cfg.cap ≠ d.y ∧
      d.blList.getD d.y 0 = d.by_.card ∧ d.by_.card ≤ B ∧ flatRow d.bagFlat B d.y = encodeBagRow B d.by_ ∧
      d.blList.getD (d.parList.getD d.y d.cfg.cap) 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.y d.cfg.cap) = encodeBagRow B d.HB.verts) ∧
    (d.parList.getD d.z d.cfg.cap < d.cfg.cap →
      d.parList.getD d.z d.cfg.cap ≠ d.z ∧
      d.blList.getD d.z 0 = d.bz_.card ∧ d.bz_.card ≤ B ∧ flatRow d.bagFlat B d.z = encodeBagRow B d.bz_ ∧
      d.blList.getD (d.parList.getD d.z d.cfg.cap) 0 = d.HB.verts.card ∧ d.HB.verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD d.z d.cfg.cap) = encodeBagRow B d.HB.verts) ∧
    d.cfg.pBag + d.u * B < 2 ^ ws ∧ d.cfg.pEdges + d.u * (B * B) < 2 ^ ws ∧
    pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    pTabs + d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    pTabs + d.z * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    d.cfg.tabCap * d.cfg.Z < 2 ^ ws ∧
    d.u * B < 2 ^ ws ∧ d.u * (B * B) < 2 ^ ws ∧
    d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    d.y * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    d.z * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    B < 2 ^ ws ∧ 3 * B < 2 ^ ws ∧ B * B < 2 ^ ws ∧
    pScr + B < 2 ^ ws ∧ pScr + B + B < 2 ^ ws ∧ pScr + 3 * B < 2 ^ ws ∧
    pScr + 3 * B + B * B < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws ∧
    pScr + 3 * B + B * B + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW < 2 ^ ws := by
  rcases hpre with ⟨hdims, hu, hy, hz, huy, huz, _, hplen, hbllen, hbaglen, hedgelen, htablen,
    _, _, _, hHBcard, _, hblu, hbagu, _, hpar_le, hpar_data,
    hpar_y, hbly, hby_B, hbagy, hpar_z, hblz, hbz_B, hbagz,
    _, _, _, _, _, _, _, _, _, _, _, _, hws⟩
  wr_set B := d.cfg.ell + 1
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hZ_ge2 : 2 ≤ d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hZ_pos : 0 < d.cfg.Z := by wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.two_pow_pos _) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cfg.cap * B ≤ d.cfg.cap * (B * B) := Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have hpTabs_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := hpTab_end (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos)))
    rwa [htablen] at this
  have htabZ_ws : d.cfg.tabCap * d.cfg.Z < 2 ^ ws := by
    have : 1 * (d.cfg.tabCap * d.cfg.Z) ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := Nat.mul_le_mul_right _ hcap_pos
    unfold zetaCfgScrWords at hws; wr_omega
  have huB : d.u * B < d.cfg.cap * B := Nat.mul_lt_mul_of_pos_right hu (by wr_omega)
  have huBB : d.u * (B * B) < d.cfg.cap * (B * B) := Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos (by wr_omega) (by wr_omega))
  have huTab : d.u * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos hcapTab_pos hZ_pos)
  have hyTab : d.y * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hy (Nat.mul_pos hcapTab_pos hZ_pos)
  have hzTab : d.z * (d.cfg.tabCap * d.cfg.Z) < d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_lt_mul_of_pos_right hz (Nat.mul_pos hcapTab_pos hZ_pos)
  have hpBag_u : d.cfg.pBag + d.u * B < 2 ^ ws := by
    have := hpBag_end (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos (by wr_omega))); wr_omega
  have hpEdges_u : d.cfg.pEdges + d.u * (B * B) < 2 ^ ws := by
    have := hpEdg_end (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos (by wr_omega) (by wr_omega)))); wr_omega
  unfold zetaCfgScrWords at hws hpScr_ws
  dsimp only [B] at hcapB_le hws hpScr_ws huB huBB hpBag_u hpEdges_u ⊢
  refine ⟨hu, hy, hz, hplen, hbllen, hbaglen, by wr_omega, hZ_ge2, by wr_omega,
    by split_ifs <;> [exact Nat.zero_le _; exact le_trans (Finset.card_le_card Finset.inter_subset_left) hHBcard],
    le_trans (Finset.card_le_card Finset.inter_subset_left) hby_B,
    le_trans (Finset.card_le_card Finset.inter_subset_left) hbz_B,
    by rw [hpar_y]; exact ite_eq_right_iff.mpr (fun h => by wr_omega),
    by rw [hpar_z]; exact ite_eq_right_iff.mpr (fun h => by wr_omega),
    hpar_le, by rw [hpar_y]; wr_omega, by rw [hpar_z]; wr_omega,
    fun hlt => by obtain ⟨h1, h2, h3, h4⟩ := hpar_data hlt; exact ⟨h1, hblu, hHBcard, hbagu, h2, h3, h4⟩,
    fun _ => by rw [hpar_y]; exact ⟨huy, hbly, hby_B, hbagy, hblu, hHBcard, hbagu⟩,
    fun _ => by rw [hpar_z]; exact ⟨huz, hblz, hbz_B, hbagz, hblu, hHBcard, hbagu⟩,
    hpBag_u, hpEdges_u, by wr_omega, by wr_omega, by wr_omega, htabZ_ws,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

theorem zetaTraceNodeTwoCfg_meets {ws : ℕ} {prog : Program} {f adhP twoCoreP : ℕ}
    {Tadh : ℕ → ℕ} {Tcore : ZetaTraceNodeTwoIn → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceNodeTwoCfg adhP twoCoreP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hcore : Meets ws prog twoCoreP ((zetaTraceNodeTwoCoreSpec ws).withCost fun d _ => Tcore d)) :
    Meets ws prog f ((zetaTraceNodeTwoSpec ws).withCost fun d _ =>
      3 * Tadh (d.cfg.ell + 1) + Tcore d + 300) := by
  sep_enter d with hpScr_ws hpre
  sep_words
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.HB.verts ∩ d.bp
  let Y : Finset ℕ := d.by_ ∩ d.HB.verts
  let Zs : Finset ℕ := d.bz_ ∩ d.HB.verts
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  obtain ⟨hu, hy, hz, hplen, hbllen, hbaglen, h1_ws, hZ_ge2, hws_adh, hXleB, hYleB, hZleB,
    hY_ite, hZ_ite, hpar_le, hpar_y_le, hpar_z_le, hpar_u_data, hpar_y_data, hpar_z_data,
    hpBag_u, hpEdges_u, hpTab_u, hpTab_y, hpTab_z, htabZ_ws, huB_ws, huBB_ws,
    huTab_ws, hyTab_ws, hzTab_ws, hB_ws, h3B_ws, hBB_ws,
    hpAdhY_ws, hpAdhZ_ws, hpWOut_ws, hpQOut_ws, hpOut2_ws, hpEval_ws, hpIns0_ws, hpIns_ws⟩ :=
    zetaTraceNodeTwoCfg_prep d pTabs pScr hpre hpScr_ws ‹_› ‹_› ‹_›
  have hL_ws : d.cfg.cap + 1 < 2 ^ ws := by
    have := Nat.le_mul_of_pos_right d.cfg.cap (by wr_omega : 0 < d.cfg.ell + 1); wr_omega
  have hpre_save : Unit → d.Pre ws := fun _ => hpre
  have hcand_split : Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW) d.cfg.Z =
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW) 2 *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + 2) (d.cfg.Z - 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hZ_ge2]
    exact Assn.block_add _ 2 (d.cfg.Z - 2)
  have hAfterCfg : Unit → _ := fun _ =>
    And.intro hcore (And.intro hpre_save (And.intro hcand_split (And.intro hXleB
      (And.intro hYleB (And.intro hZleB (And.intro hpBag_u (And.intro hpEdges_u
        (And.intro hpTab_u (And.intro hpTab_y (And.intro hpTab_z (And.intro htabZ_ws
          (And.intro huB_ws (And.intro huBB_ws (And.intro huTab_ws
            (And.intro hyTab_ws (And.intro hzTab_ws hpIns_ws))))))))))))))))
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  sep_apply hcand_split
  clear * - hadh hAfterCfg hcfg_len hcfg_end hu hy hz hplen hbllen hbaglen h1_ws hL_ws
    hws_adh hY_ite hZ_ite hpar_le hpar_y_le hpar_z_le hpar_u_data hpar_y_data hpar_z_data
    hB_ws h3B_ws hBB_ws hpAdhY_ws hpAdhZ_ws hpWOut_ws hpQOut_ws hpOut2_ws hpEval_ws hpIns0_ws X Y Zs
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
  subst tw; subst W; subst ell; subst cap; subst tabCap; subst Z; subst qOff; subst qW
  subst capOutQ; subst evalScrW; subst pPar; subst pBagLen; subst pBag; subst pEdges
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
  sep_step -- pOut2 := pQOut + capOutQ
  subst pOut2
  sep_step -- pEvalScr := pOut2 + Z
  subst pEvalScr
  sep_step -- pInsScr := pEvalScr + evalScrW
  subst pInsScr
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.u, d.parList, d.blList, d.bagFlat, d.HB.verts, d.bp)
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.y, d.parList, d.blList, d.bagFlat, d.by_, d.HB.verts)
  rw [hY_ite] at hkY
  sep_apply (show Assn.list (pScr + (d.cfg.ell + 1))
        ((if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) +
        (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card)
        (d.cfg.ell + 1 - (if d.parList.getD d.y d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.by_ ∩ d.HB.verts).card) =
    Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card) from by rw [hY_ite])
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.z, d.parList, d.blList, d.bagFlat, d.bz_, d.HB.verts)
  rw [hZ_ite] at hkZ
  sep_apply (show Assn.list (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1))
        ((if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts).sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) +
        (if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts).card)
        (d.cfg.ell + 1 - (if d.parList.getD d.z d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bz_ ∩ d.HB.verts).card) =
    Assn.list (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (Zs.sort (· ≤ ·)) *
      Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) + Zs.card) (d.cfg.ell + 1 - Zs.card) from by rw [hZ_ite])
  obtain ⟨hcore, hpre_save, hcand_split, hXleB, hYleB, hZleB, hpBag_u, hpEdges_u,
    hpTab_u, hpTab_y, hpTab_z, htabZ_ws, huB_ws, huBB_ws, huTab_ws, hyTab_ws, hzTab_ws, hpIns_ws⟩ := hAfterCfg ()
  clear * - hcore hpre_save hcand_split hXleB hYleB hZleB hpBag_u hpEdges_u hL_ws
    hpTab_u hpTab_y hpTab_z htabZ_ws huB_ws huBB_ws huTab_ws hyTab_ws hzTab_ws hpIns_ws X Y Zs hkX hkY hkZ
  sep_step -- pBagU
  subst pBagU
  sep_step -- pEdgesU
  subst pEdgesU
  sep_step -- stride
  subst stride
  sep_step -- pTabU
  subst pTabU
  sep_step -- pTabY
  subst pTabY
  sep_step -- pTabZ
  subst pTabZ
  have hpre_unpacked : d.Pre ws := hpre_save ()
  clear * - hcore hpre_unpacked hpIns_ws hcand_split hXleB hYleB hZleB X Y Zs hkX hkY hkZ hL_ws
  sep_step from d
  sep_apply (show Assn.list pScr (X.sort (· ≤ ·)) * Assn.block (pScr + X.card) (d.cfg.ell + 1 - X.card) *
      (Assn.list (pScr + (d.cfg.ell + 1)) (Y.sort (· ≤ ·)) *
        Assn.block (pScr + (d.cfg.ell + 1) + Y.card) (d.cfg.ell + 1 - Y.card)) *
      (Assn.list (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (Zs.sort (· ≤ ·)) *
        Assn.block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1) + Zs.card) (d.cfg.ell + 1 - Zs.card)) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1)) ((d.cfg.ell + 1) * (d.cfg.ell + 1)) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1)) (d.cfg.capOut * d.cfg.qW) *
      (Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW) 2 *
        Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + 2) (d.cfg.Z - 2)) *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + d.cfg.Z) d.cfg.evalScrW *
      Assn.block (pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) + d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW) d.cfg.insScrW ≤
    Assn.block pScr (zetaCfgScrWords d.cfg) from by
    rw [← hcand_split, assn_zetaCfgScr_split pScr d.cfg]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (repack_adh_block pScr (d.cfg.ell + 1) hXleB)
        (repack_adh_block (pScr + (d.cfg.ell + 1)) (d.cfg.ell + 1) hYleB))
        (repack_adh_block (pScr + (d.cfg.ell + 1) + (d.cfg.ell + 1)) (d.cfg.ell + 1) hZleB))
        le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)
  sep_step -- return 0

end ZetaTraceOneTwoWrap

end MinorDecomp.Dyn
