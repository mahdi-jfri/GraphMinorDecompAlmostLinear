module

public import MinorDecomp.Dyn.WramStrengthenRebP
public import MinorDecomp.Dyn.WramStrengthenSpec

import MinorDecomp.Dyn.WramStrengthenDriverPre
import MinorDecomp.Dyn.WramDynOpsUnifCl2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Edge-Insertion Strengthening Driver Verification & Module (`WramStrengthenDriver`, `[Dyn2023, §7.1]`)

Verifies `dynStrengthen` against `dynStrengthenSpec` (`WramStrengthenSpec`) on top of the verified
geometry stage (`WramStrengthenGeomP`), the bottom-up automaton rebuild stage
(`WramStrengthenRebP`), and any implementation of `refRefineSpec` (`WramRefineDriverSpec`), and
exports the linkable deterministic module `strengthenDriverMod`:

* `dynStrengthen_meets`: separation-logic verification of `dynStrengthen` in the `refRefineSpec`
  credits form for every `K ≥ max Kref (Kins + Krel + Kpl + Kcl + Kwit + 960)`.
* `strengthenDriverMod`, `strengthenDriverMod_noRand`,
  `strengthenDriverMod_meets`: complete linkable deterministic module and end-to-end linking
  theorem.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenDriverHide

/-- Irreducible wrapper for `m < leanShrinkThreshLin` and `height < leanHeightLimitLin` so
`sep_step`'s `rfl`/`assumption` checks never unfold `leanShrinkThreshLin` (`gFun` power tower). -/
@[irreducible] private def StThreshOk {m : ℕ} (M k n : ℕ) (D : AnnotatedTD (Fin m)) : Prop :=
  m < leanShrinkThreshLin M k n ∧ D.tree.height D.tree.root < leanHeightLimitLin M k n

private lemma stThreshOk_mk {m M k n : ℕ} {D : AnnotatedTD (Fin m)}
    (hm : m < leanShrinkThreshLin M k n) (hh : D.tree.height D.tree.root < leanHeightLimitLin M k n) :
    StThreshOk M k n D := by
  unfold StThreshOk; exact ⟨hm, hh⟩

private lemma stThreshOk_m {m M k n : ℕ} {D : AnnotatedTD (Fin m)} (h : StThreshOk M k n D) :
    m < leanShrinkThreshLin M k n := by
  unfold StThreshOk at h; exact h.1

private lemma stThreshOk_h {m M k n : ℕ} {D : AnnotatedTD (Fin m)} (h : StThreshOk M k n D) :
    D.tree.height D.tree.root < leanHeightLimitLin M k n := by
  unfold StThreshOk at h; exact h.2

/-- Irreducible wrapper for `m < leanShrinkThreshLin` used across `refRefine`. -/
@[irreducible] private def StRefMOk (M k n m : ℕ) : Prop :=
  m < leanShrinkThreshLin M k n

private lemma stRefMOk_mk {M k n m : ℕ} (hm : m < leanShrinkThreshLin M k n) : StRefMOk M k n m := by
  unfold StRefMOk; exact hm

private lemma stRefMOk_elim {M k n m : ℕ} (h : StRefMOk M k n m) : m < leanShrinkThreshLin M k n := by
  unfold StRefMOk at h; exact h

private lemma pure_mul_le_of_imp {P Q : Prop} {H : Assn} (h : P → Q) :
    ⌜P⌝ * H ≤ ⌜Q⌝ * H := by
  rw [Assn.pure_mul_le]; intro hP
  rw [show (⌜Q⌝ : Assn) = 1 by simp [h hP], one_mul]

private noncomputable def dynStrengthenGeomSpecH (ws : ℕ) : Spec DynStrengthenGeomIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pMark : ℕ) (pW : ℕ) (pTmp : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      ⌜args = [b, d.u, d.v, pMark, pW, pTmp, pTmpBag, pTmpMat] ∧
        DynTDCoreValid d.M d.k d.φ d.hdr d.a d.s d.D d.nid ∧
        StThreshOk d.M d.k d.s.n d.D ∧
        d.hdr.cap * (dynBagCap d.k * dynBagCap d.k) + dynBagCap d.k * dynBagCap d.k +
          4 * d.hdr.cap + d.s.n + 64 < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList * Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pBagLen d.a.bagLen * Assn.list d.hdr.pBag d.a.bag *
      Assn.list d.hdr.pEdges d.a.edges * Assn.list d.hdr.pHeight d.a.height *
      Assn.list d.hdr.pTop d.a.top * Assn.list pMark (List.replicate d.hdr.cap 0) *
      Assn.block pW d.hdr.cap * Assn.block pTmp d.hdr.cap *
      Assn.block pTmpBag (dynBagCap d.k) * Assn.block pTmpMat (dynBagCap d.k * dynBagCap d.k)
  post := (dynStrengthenGeomSpec ws).post

private lemma geom_hide_thresh {ws : ℕ} {prog : Program} {f : ℕ}
    {T : DynStrengthenGeomIn → List ℕ → ℕ}
    (h : Meets ws prog f ((dynStrengthenGeomSpec ws).withCost T)) :
    Meets ws prog f ((dynStrengthenGeomSpecH ws).withCost T) := by
  obtain ⟨body, hp, ht⟩ := h
  refine ⟨body, hp, fun d args => (ht d args).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)⟩
  simp only [Spec.withCost, dynStrengthenGeomSpec, dynStrengthenGeomSpecH, Assn.iSup_mul]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (iSup_mono fun b => iSup_mono fun pMark =>
    iSup_mono fun pW => iSup_mono fun pTmp => iSup_mono fun pTmpBag => iSup_mono fun pTmpMat => ?_))
    (Assn.le_mul_gc _)
  simp only [mul_assoc]
  exact pure_mul_le_of_imp fun ⟨h1, h2, hth, h4⟩ => ⟨h1, h2, stThreshOk_m hth, stThreshOk_h hth, h4⟩

private noncomputable def dynStrengthenRebuildSpecH (ws : ℕ) : Spec DynStrengthenRebIn where
  pre := fun r args =>
    ⨆ (b : ℕ) (pW : ℕ) (pAutScr : ℕ),
      let d := r.g
      let A := witnessDTA (dynEllAut d.k) d.numColors d.φ
      let autScr := 3 * dynBagCap d.k +
        max (clAutWrapScrWords (leanSmallClosureC d.k) (dynEllAut d.k)) (witEvalScrWords (dynEllAut d.k))
      ⌜args = [b, pW, r.kW, pAutScr] ∧
        DynStrengthenGeomPost d r.kW r.blList r.bagFlat r.edgesFlat r.top1 ∧
        DynStrengthenGeomWOk d r.kW r.W_ids ∧
        StThreshOk d.M d.k d.s.n d.D ∧
        dynStrengthenWordBound d.M d.k d.numColors A.numStates d.s.n < 2 ^ ws⌝ *
      Assn.list b d.hdr.toList * Assn.list d.hdr.pPar d.a.par *
      Assn.list d.hdr.pLeft d.a.left * Assn.list d.hdr.pRight d.a.right *
      Assn.list d.hdr.pBagLen r.blList * Assn.list d.hdr.pBag r.bagFlat *
      Assn.list d.hdr.pEdges r.edgesFlat * Assn.list d.hdr.pHeight d.a.height *
      Assn.list d.hdr.pSize d.a.size * Assn.list d.hdr.pCmp d.a.cmp *
      Assn.list d.hdr.pClState d.a.clState * Assn.list d.hdr.pWitState d.a.witState *
      Assn.list d.hdr.pClCtx [leanSmallClosureC d.k, dynEllAut d.k] *
      Assn.list d.hdr.pWitCtx (witCtxList (dynEllAut d.k) d.s.n d.numColors d.s.colorMask A) *
      Assn.list pW r.W_ids * Assn.block pAutScr autScr
  post := (dynStrengthenRebuildSpec ws).post

private lemma reb_hide_thresh {ws : ℕ} {prog : Program} {f : ℕ}
    {T : DynStrengthenRebIn → List ℕ → ℕ}
    (h : Meets ws prog f ((dynStrengthenRebuildSpec ws).withCost T)) :
    Meets ws prog f ((dynStrengthenRebuildSpecH ws).withCost T) := by
  obtain ⟨body, hp, ht⟩ := h
  refine ⟨body, hp, fun r args => (ht r args).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)⟩
  simp only [Spec.withCost, dynStrengthenRebuildSpec, dynStrengthenRebuildSpecH, Assn.iSup_mul]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (iSup_mono fun b => iSup_mono fun pW =>
    iSup_mono fun pAutScr => ?_)) (Assn.le_mul_gc _)
  simp only [mul_assoc]
  exact pure_mul_le_of_imp fun ⟨h1, h2, h3, hth, h5⟩ =>
    ⟨h1, h2, h3, stThreshOk_m hth, stThreshOk_h hth, h5⟩

private noncomputable def refRefineSpecH (ws : ℕ) (C : ℕ → ℕ) (C' K : ℕ) : Spec RefRefineIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pW : ℕ) (pScr : ℕ) (a : DynTDArrays) (nid : Fin d.m → ℕ),
      ⌜args = [b, pW, d.W.length, pScr] ∧
        RefDynValid d.M d.k d.φ d.hdr a d.s d.D nid d.W.toFinset ∧
        RefPrefixOk d.D d.W ∧
        StRefMOk d.M d.k d.s.n d.m ∧
        TreewidthAtMost d.s.adj (Finset.range d.s.n) d.k ∧
        C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M ∧
        pScr + dynScrZeroWords d.hdr + refRefineWordBound d.M d.k d.s.n < 2 ^ ws⌝ *
      DynTDCoreHeap b d.hdr a d.s d.φ *
      Assn.list pW (d.W.map nid) *
      Assn.list pScr (List.replicate (dynScrZeroWords d.hdr) 0) *
      Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n)
  post := (refRefineSpec ws C C' K).post

private lemma ref_hide_thresh {ws : ℕ} {prog : Program} {f : ℕ} {C : ℕ → ℕ} {C' K : ℕ}
    (h : Meets ws prog f ((refRefineSpec ws C C' K).withCost fun d _ => K * d.credits)) :
    Meets ws prog f ((refRefineSpecH ws C C' K).withCost fun d _ => K * d.credits) := by
  obtain ⟨body, hp, ht⟩ := h
  refine ⟨body, hp, fun d args => (ht d args).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)⟩
  simp only [Spec.withCost, refRefineSpec, refRefineSpecH, Assn.iSup_mul]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (iSup_mono fun b => iSup_mono fun pW =>
    iSup_mono fun pScr => iSup_mono fun a => iSup_mono fun nid => ?_)) (Assn.le_mul_gc _)
  simp only [mul_assoc]
  exact pure_mul_le_of_imp fun ⟨h1, h2, h3, hm, h5, h6, h7⟩ =>
    ⟨h1, h2, h3, stRefMOk_elim hm, h5, h6, h7⟩

end StrengthenDriverHide

section StrengthenDriverMain

/-- Verification of `dynStrengthen` in the `refRefineSpec` credits form: given verified `geomP`,
`rebP`, and `refineP` (at cost constant `Kref`), `dynStrengthen` meets `dynStrengthenSpec ws C C' K`
with cost `K * d.credits` for every `K ≥ max Kref (Kins + Krel + Kpl + Kcl + Kwit + 960)`. -/
theorem dynStrengthen_meets {ws : ℕ} {prog : Program}
    {f geomP rebP refineP : ℕ} {C : ℕ → ℕ} {C' Kins Krel Kpl Kcl Kwit Kref K : ℕ}
    (hf : prog.procs[f]? = some (dynStrengthen geomP rebP refineP))
    (hgeom : Meets ws prog geomP ((dynStrengthenGeomSpec ws).withCost fun d _ =>
      let H := leanHeightLimitLin d.M d.k d.s.n
      let B := dynBagCap d.k
      (Kins + Krel + Kpl + 560) * ((2 * H + 1) * (B * B + 1))))
    (hreb : Meets ws prog rebP ((dynStrengthenRebuildSpec ws).withCost fun r _ =>
      let H := leanHeightLimitLin r.g.M r.g.k r.g.s.n
      let ell := dynEllAut r.g.k
      let cCl := leanSmallClosureC r.g.k
      let Q := (witnessDTA ell r.g.numColors r.g.φ).numStates
      (Kcl + Kwit + 280) * ((2 * H + 1) * (clEvalCost cCl ell + witEvalCost ell Q + ell + 3))))
    (href : Meets ws prog refineP ((refRefineSpec ws C C' Kref).withCost fun d _ => Kref * d.credits))
    (hK : max Kref (Kins + Krel + Kpl + Kcl + Kwit + 960) ≤ K) :
    Meets ws prog f ((dynStrengthenSpec ws C C' K).withCost fun d _ => K * d.credits) := by
  have hgeomH := geom_hide_thresh hgeom
  have hrebH := reb_hide_thresh hreb
  have hrefH := ref_hide_thresh (refRefineSpec_mono href (le_trans (le_max_left _ _) hK))
  clear hgeom hreb href
  sep_enter d with hv hm hh htw hCM hscr hpScr_end href_ws hwb
  -- 1. Extract parameters and hide large bounds before `sep_words`
  have hp := hv.params
  have hn_eq : d.hdr.n = d.s.n := hp.1
  have hk_eq : d.hdr.k = d.k := hp.2.1
  have hell_eq : d.hdr.ell_aut = dynEllAut d.k := hp.2.2.2.1
  have hB_eq : d.hdr.B = dynBagCap d.k := hp.2.2.2.2.1
  have hcCl_eq : d.hdr.cCl = leanSmallClosureC d.k := hp.2.2.2.2.2.1
  have hcap_eq : d.hdr.cap = dynCap d.M d.k d.s.n := hp.2.2.2.2.2.2.1
  have hz_eq : dynScrZeroWords d.hdr = 2 * (d.s.n + dynCap d.M d.k d.s.n) := by
    unfold dynScrZeroWords; rw [hn_eq, hcap_eq]
  have hscr_z : 2 * (d.s.n + dynCap d.M d.k d.s.n) + dynStrengthenScrWords d.M d.k d.s.n ≤
      d.hdr.scrSize := hz_eq ▸ hscr
  obtain ⟨hgeom_ws, hz_cb_le, hcap_le_scr, hpTmpMat_ws⟩ :=
    strengthen_driver_ws_bounds hscr_z hpScr_end hwb
  rw [← hcap_eq] at hgeom_ws hz_cb_le hcap_le_scr hpTmpMat_ws
  have hscr_le3 : dynScrZeroWords d.hdr + refRefineScrWords d.M d.k d.s.n + dynCap d.M d.k d.s.n ≤
      d.hdr.scrSize := by unfold dynStrengthenScrWords at hscr; wr_omega
  have hth : StThreshOk d.M d.k d.s.n d.D := stThreshOk_mk hm hh
  have hrm : StRefMOk d.M d.k (d.s.addEdge d.hu d.hv d.huv).n d.m := stRefMOk_mk hm
  have hz_hdr : dynScrZeroWords d.hdr = 2 * (d.s.n + d.hdr.cap) := by
    unfold dynScrZeroWords; rw [hn_eq]
  have hkeep : Unit → _ := fun () => And.intro hscr_le3 (And.intro href_ws (And.intro hwb
    (And.intro htw (And.intro hCM (And.intro hm (And.intro hh (And.intro hcap_eq hz_eq)))))))
  clear hscr hscr_z hscr_le3 href_ws hwb htw hCM hm hh hcap_eq hz_eq
  have hhdr_len : d.hdr.toList.length = 36 := d.hdr.toList_length
  sep_apply (stDrv_fold_body d b pScr a)
  sep_words
  have hpHdr_end : b + 36 ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  -- 2. Read 4 header fields and compute scratch pointers
  sep_step; change n = d.hdr.n at hn; rw [hn_eq] at hn; subst n
  sep_step; change B = d.hdr.B at hB; rw [hB_eq] at hB; subst B
  sep_step; change cap = d.hdr.cap at hcap; subst cap
  sep_step; change scrSize = d.hdr.scrSize at hscrSize; subst scrSize
  sep_step -- twoN := 2 * n
  sep_step -- pMark := pScr + twoN
  sep_step -- z := twoN + 2 * cap
  sep_step -- pAutScr := pScr + z
  sep_step -- pTmp := pAutScr
  sep_step -- pTmpBag := pTmp + cap
  sep_step -- pTmpMat := pTmpBag + B
  sep_step -- wOff := scrSize - cap
  sep_step -- pW := pScr + wOff
  -- 3. Unpack `stDrvBody` and call `geomP`
  sep_apply (stDrv_body_to_geom (d := d) (a := a) (pScr := pScr)
    (pMark := pScr + twoN) (pW := pScr + wOff) (pTmp := pScr + z)
    (pTmpBag := pTmpBag) (pTmpMat := pTmpMat)
    (hkeep ()).2.2.2.2.2.2.2.1 (hkeep ()).2.2.2.2.2.2.2.2 (hkeep ()).1
    (by wr_omega) (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega)
    (by wr_omega) (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega)
    (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega))
  sep_step from (⟨d.numColors, d.φ, d.s, d.M, d.k, d.m, d.D, d.hdr, a, nid,
    d.u, d.v, d.hu, d.hv, d.huv⟩ : DynStrengthenGeomIn) with hgp hWok
  -- 4. Transition scratch from `geomP` to `rebP` and call `rebP`
  sep_apply (stDrv_geom_to_reb (d := d) (a := a)
    (blList := blList) (bagFlat := bagFlat) (edgesFlat := edgesFlat) (top1 := top1)
    (pScr := pScr) (pMark := pScr + twoN) (pW := pScr + wOff) (pAutScr := pScr + z)
    (pTmpBag := pTmpBag) (pTmpMat := pTmpMat) (kW := kW)
    hk_eq hell_eq hcCl_eq (hkeep ()).2.2.2.2.2.2.2.1 (hkeep ()).2.2.2.2.2.2.2.2
    (by wr_omega) (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega)
    (by wr_omega) (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega)
    (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega))
  have hkW_ws : kW < 2 ^ ws := by
    rcases hgp with ⟨_, hkW_eq, hW_le_cap, _⟩
    dsimp only at hkW_eq hW_le_cap; wr_omega
  have hreb_ws : dynStrengthenWordBound d.M d.k d.numColors
      (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.s.n < 2 ^ ws :=
    (hkeep ()).2.2.1
  sep_step from (⟨⟨d.numColors, d.φ, d.s, d.M, d.k, d.m, d.D, d.hdr, a, nid,
    d.u, d.v, d.hu, d.hv, d.huv⟩, kW, blList, bagFlat, edgesFlat, top1, W_ids⟩ : DynStrengthenRebIn)
    with hrebP
  -- 5. Transition from `rebP` to `refineP` and call `refineP`
  clear hreb_ws
  rcases hrebP with ⟨hv', hrefValid⟩
  rcases hgp with ⟨hv'', hkW_eq, hW_le_cap, _⟩
  dsimp only at hkW_eq hW_le_cap
  have hW_eq : W_ids = (treePathPrefixBU d.D.tree
      (d.D.toRootedTD.topNode hv'.isAnn.1 (Finset.mem_range.mpr d.hu))
      (d.D.toRootedTD.topNode hv'.isAnn.1 (Finset.mem_range.mpr d.hv))).map nid := hWok.2 hv'
  wr_set tu := d.D.toRootedTD.topNode hv'.isAnn.1 (Finset.mem_range.mpr d.hu)
  wr_set tv := d.D.toRootedTD.topNode hv'.isAnn.1 (Finset.mem_range.mpr d.hv)
  wr_set W_fin := treePathPrefixBU d.D.tree tu tv
  wr_set D₁ := strengthenAnnTD d.D hv'.isAnn d.hu d.hv
  have hkW_ref : kW = W_fin.length := by
    have h1 := congrArg List.length hW_eq
    rw [hWok.1, List.length_map] at h1; exact h1
  have hRefPref : RefPrefixOk D₁ W_fin := treePathPrefixBU_refPrefixOk D₁ tu tv
  have htw_ref : TreewidthAtMost (d.s.addEdge d.hu d.hv d.huv).adj
      (Finset.range (d.s.addEdge d.hu d.hv d.huv).n) d.k := (hkeep ()).2.2.2.1
  have hCM_ref : C (2 * d.k + 3) + C' * (2 * d.k + 2) ≤ d.M := (hkeep ()).2.2.2.2.1
  have href_ws' : pScr + dynScrZeroWords d.hdr +
      refRefineWordBound d.M d.k (d.s.addEdge d.hu d.hv d.huv).n < 2 ^ ws := (hkeep ()).2.1
  sep_apply (stDrv_reb_to_ref (d := d) (a := a)
    (blList := blList) (bagFlat := bagFlat) (edgesFlat := edgesFlat) (top1 := top1)
    (hL := hL) (sL := sL) (cL := cL) (stCl := stCl) (stWit := stWit) (W_ids := W_ids)
    (b := b) (pScr := pScr) (pW := pScr + wOff) (pAutScr := pScr + z) (kW := kW)
    hk_eq hell_eq hcCl_eq (by wr_omega))
  sep_apply (show Assn.list (pScr + wOff) W_ids = Assn.list (pScr + wOff) (W_fin.map nid) from by
    rw [hW_eq])
  sep_apply (show Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n) =
      Assn.block (pScr + dynScrZeroWords d.hdr)
        (refRefineScrWords d.M d.k (d.s.addEdge d.hu d.hv d.huv).n) from rfl)
  sep_step from (⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁, W_fin,
    d.hdr⟩ : RefRefineIn) with _hkW hfix hvOut hdrop_ex
  -- 6. Reassemble scratch arena, establish credit & potential bounds, and return 0
  clear htw_ref hCM_ref href_ws' hRefPref
  rcases hdrop_ex with ⟨hD₁_rt, hdrop⟩
  have hz_h' : dynScrZeroWords h' = dynScrZeroWords d.hdr := by
    unfold dynScrZeroWords; rw [hfix.1, hfix.2.2.2.2.2.2.1]
  have hscr_h' : h'.scrSize = d.hdr.scrSize :=
    hfix.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hW_len_le : kW ≤ dynCap d.M d.k d.s.n := by
    rw [← (hkeep ()).2.2.2.2.2.2.2.1, hkW_eq]; exact hW_le_cap
  have hblk_eq : Assn.block (pScr + dynScrZeroWords d.hdr)
        (refRefineScrWords d.M d.k (d.s.addEdge d.hu d.hv d.huv).n) =
      Assn.block (pScr + dynScrZeroWords d.hdr) (refRefineScrWords d.M d.k d.s.n) := rfl
  sep_apply hblk_eq
  have hpost_heap := stDrv_ref_to_post (d := d) (h' := h') (W_ids := W_fin.map nid_1)
    (pScr := pScr) (pW := pScr + wOff) (kW := kW)
    hz_h' hscr_h' (hkeep ()).1 (by have := (hkeep ()).2.2.2.2.2.2.2.1; wr_omega)
    (by rw [List.length_map, ← hkW_ref]) hW_len_le
  sep_apply hpost_heap
  have hunit_eq : (⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁, W_fin,
      d.hdr⟩ : RefRefineIn).unit = d.unit := by unfold RefRefineIn.unit DynStrengthenIn.unit; rfl
  have hunit_pos : 1 ≤ d.unit := by
    unfold DynStrengthenIn.unit; exact strengthen_refRefineUnit_pos _ _ _
  have hW_finset : W_fin.toFinset = pathToRoot d.D.tree tu ∪ pathToRoot d.D.tree tv :=
    treePathPrefixBU_toFinset d.D.tree tu tv
  have hD₁_rt_eq : D₁.toRootedTD =
      addVertexOnPrefix d.D.toRootedTD (pathToRoot d.D.tree tu ∪ pathToRoot d.D.tree tv) d.u := rfl
  have hpot_le : tdPotential (leanDynWidth d.k) D'.toRootedTD ≤
      tdPotential (leanDynWidth d.k) d.D.toRootedTD +
        dynStrengthenWork d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.s.n := by
    obtain ⟨X, -, hexp⟩ := hdrop.explored_le
    have hadd := addVertexOnPrefix_credits_and_prep_le
      (Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates) (u := d.u)
      hv'.isBin hv'.width_le (hkeep ()).2.2.2.2.2.1 (hkeep ()).2.2.2.2.2.2.1 tu tv
    dsimp only at hadd; unfold refRefineWork at hadd; rw [hW_finset, hD₁_rt_eq] at hexp; wr_omega
  have hcost_nat := strengthen_driver_credits_le
    (Q := (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates) (u := d.u)
    hv'.isBin hv'.width_le (hkeep ()).2.2.2.2.2.1 (hkeep ()).2.2.2.2.2.2.1 tu tv
    (Kins := Kins) (Krel := Krel) (Kpl := Kpl) (Kcl := Kcl) (Kwit := Kwit) (K := K)
    hunit_pos (le_trans (le_max_right _ _) hK)
  dsimp only at hcost_nat
  have hdRef_cred_eq : (⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁, W_fin,
      d.hdr⟩ : RefRefineIn).credits = d.unit * (tdPotential (leanDynWidth d.k)
      (addVertexOnPrefix d.D.toRootedTD (pathToRoot d.D.tree tu ∪ pathToRoot d.D.tree tv) d.u) +
      refRefineWork d.M d.k
        (addVertexOnPrefix d.D.toRootedTD (pathToRoot d.D.tree tu ∪ pathToRoot d.D.tree tv) d.u)
        (pathToRoot d.D.tree tu ∪ pathToRoot d.D.tree tv)) := by
    unfold RefRefineIn.credits; rw [hunit_eq]; dsimp only; rw [hW_finset, hD₁_rt_eq]
  have hd_cred_eq : d.credits = d.unit * (tdPotential (leanDynWidth d.k) d.D.toRootedTD +
      dynStrengthenWork d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.s.n) := rfl
  rw [← hdRef_cred_eq, ← hd_cred_eq] at hcost_nat
  have hret_cred : K * ((⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁,
        W_fin, d.hdr⟩ : RefRefineIn).unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) =
      K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) := by
    rw [hunit_eq]
  sep_step -- return 0
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (le_iSup_of_le b (le_iSup_of_le pScr (le_iSup_of_le h' (le_iSup_of_le a'
      (le_iSup_of_le m' (le_iSup_of_le D' (le_iSup_of_le nid' le_rfl))))))) le_rfl)
  have hpure : [b, d.u, d.v, pScr] = [b, d.u, d.v, pScr] ∧ 0 = 0 ∧ h'.FixedEq d.hdr ∧
      DynTDCoreValid d.M d.k d.φ h' a' (d.s.addEdge d.hu d.hv d.huv) D' nid' ∧
      tdPotential (leanDynWidth d.k) D'.toRootedTD ≤
        tdPotential (leanDynWidth d.k) d.D.toRootedTD +
          dynStrengthenWork d.M d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.s.n :=
    ⟨rfl, rfl, hfix, hvOut, hpot_le⟩
  simp only [hpure, and_self, Assn.pure_true, one_mul, List.prod_cons, List.prod_nil, mul_one]
  wr_set cRet : ℤ := ((K * (d.unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ)
  wr_set cRem : ℤ :=
    ((K * d.credits : ℕ) : ℤ) - 67 -
      (((Kins + Krel + Kpl + 560) *
        ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) * (dynBagCap d.k * dynBagCap d.k + 1)) : ℕ) : ℤ) -
      10 -
      (((Kcl + Kwit + 280) *
        ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) *
          (clEvalCost (leanSmallClosureC d.k) (dynEllAut d.k) +
            witEvalCost (dynEllAut d.k) (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates +
            dynEllAut d.k + 3)) : ℕ) : ℤ) -
      6 -
      ((K * (⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁,
        W_fin, d.hdr⟩ : RefRefineIn).credits : ℕ) : ℤ) - 8
  have hcRem_nn : 0 ≤ cRem := by dsimp only [cRem]; wr_omega
  have hsplit :
      ((K * d.credits : ℕ) : ℤ) - 67 -
        (((Kins + Krel + Kpl + 560) *
          ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) * (dynBagCap d.k * dynBagCap d.k + 1)) : ℕ) : ℤ) -
        10 -
        (((Kcl + Kwit + 280) *
          ((2 * leanHeightLimitLin d.M d.k d.s.n + 1) *
            (clEvalCost (leanSmallClosureC d.k) (dynEllAut d.k) +
              witEvalCost (dynEllAut d.k) (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates +
              dynEllAut d.k + 3)) : ℕ) : ℤ) -
        6 -
        ((K * (⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁,
          W_fin, d.hdr⟩ : RefRefineIn).credits : ℕ) : ℤ) +
        ((K * ((⟨d.numColors, d.φ, d.s.addEdge d.hu d.hv d.huv, d.M, d.k, d.m, D₁,
          W_fin, d.hdr⟩ : RefRefineIn).unit * tdPotential (leanDynWidth d.k) D'.toRootedTD) : ℕ) : ℤ) -
        8 = cRet + cRem := by
    dsimp only [cRet, cRem]; wr_omega
  rw [hsplit, Assn.credits_add]
  generalize Assn.list pScr (List.replicate (dynScrZeroWords h') 0) = H0
  generalize Assn.block (pScr + dynScrZeroWords h') (h'.scrSize - dynScrZeroWords h') = H1
  generalize DynTDCoreHeap b h' a' (d.s.addEdge d.hu d.hv d.huv) d.φ = H2
  calc ($ cRet * $ cRem) * (H0 * (H1 * H2))
      = (H2 * H0 * H1 * $ cRet) * $ cRem := by ac_rfl
    _ ≤ (H2 * H0 * H1 * $ cRet) * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hcRem_nn)

/-- Deterministic Word-RAM module exporting `dynStrengthen` and all strengthening helpers. -/
def strengthenDriverMod (refineName : String) : Module String :=
  ⟨[
    ("tdPlaceEdgeH", fun i => tdPlaceEdgeH (i "clIdxOf")),
    ("stMarkList", fun _ => stMarkList),
    ("stCollectUntilMark", fun _ => stCollectUntilMark),
    ("stAppendAndClear", fun _ => stAppendAndClear),
    ("stBuildPathPrefixBU", fun i => stBuildPathPrefixBU (i "tdPathToRoot") (i "stMarkList")
      (i "stCollectUntilMark") (i "stAppendAndClear")),
    ("stFindInsertPos", fun _ => stFindInsertPos),
    ("stInsertBagRow", fun i => stInsertBagRow (i "copy")),
    ("stReadShiftedCell", fun _ => stReadShiftedCell),
    ("stInsertZeroRow", fun i => stInsertZeroRow (i "stReadShiftedCell")),
    ("stInsertZeroRowCol", fun i => stInsertZeroRowCol (i "stInsertZeroRow") (i "copy")),
    ("stInsertVertBag", fun i => stInsertVertBag (i "stFindInsertPos")
      (i "stInsertBagRow") (i "stInsertZeroRowCol")),
    ("stInsertVertOnPrefix", fun i => stInsertVertOnPrefix (i "stInsertVertBag")),
    ("stRelocateOne", fun i => stRelocateOne (i "tdPlaceEdgeH")),
    ("stRelocateUEdges", fun i => stRelocateUEdges (i "clIdxOf") (i "stRelocateOne")),
    ("dynStrengthenBuild", fun i => dynStrengthenBuildP (i "stBuildPathPrefixBU")),
    ("dynStrengthenIns", fun i => dynStrengthenInsP (i "stInsertVertOnPrefix")),
    ("dynStrengthenReloc", fun i => dynStrengthenRelocP (i "stRelocateUEdges")),
    ("dynStrengthenPlace", fun i => dynStrengthenPlaceP (i "tdPlaceEdgeH")),
    ("dynStrengthenGeom", fun i => dynStrengthenGeomP (i "dynStrengthenBuild")
      (i "dynStrengthenIns") (i "dynStrengthenReloc") (i "dynStrengthenPlace")),
    ("dynStrengthenRebCl", fun i => dynStrengthenRebClP (i "tdRebuildBottomUp")),
    ("dynStrengthenRebWit", fun i => dynStrengthenRebWitP (i "witTdRebuildBottomUp")),
    ("dynStrengthenRebuild", fun i => dynStrengthenRebuildP (i "dynStrengthenRebCl")
      (i "dynStrengthenRebWit")),
    ("dynStrengthen", fun i => dynStrengthen (i "dynStrengthenGeom")
      (i "dynStrengthenRebuild") (i refineName))
  ]⟩

theorem strengthenDriverMod_noRand (refineName : String) :
    (strengthenDriverMod refineName).NoRand := by
  unfold strengthenDriverMod; wram_no_rand

/-- End-to-end linking theorem for `strengthenDriverMod` with program-independent constant `K₀`
(depending only on `Kref`): in every program placing all dependency modules and a `refRefineSpec`
implementation at `refineName` with cost constant `Kref`, for every `K ≥ K₀`, `"dynStrengthen"`
meets `dynStrengthenSpec ws C C' K` with cost `K * d.credits`. -/
theorem strengthenDriverMod_meets (Kref : ℕ) :
    ∃ K₀ : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ}
      {refineName : String} {C : ℕ → ℕ} {C' : ℕ},
      arrayMod.Placed prog idx →
      typSeqMod.Placed prog idx →
      clCoreMod.Placed prog idx →
      clTorsoMod.Placed prog idx →
      clAutMod.Placed prog idx →
      clAutWrapMod.Placed prog idx →
      (prefixDataMod "clAutEvalWrap").Placed prog idx →
      (prefixDriverMod "tdRecomputeNode").Placed prog idx →
      dynTDMod.Placed prog idx →
      witnessAutMod.Placed prog idx →
      witnessEvalMod.Placed prog idx →
      witPrefixMod.Placed prog idx →
      (strengthenDriverMod refineName).Placed prog idx →
      Meets ws prog (idx refineName)
        ((refRefineSpec ws C C' Kref).withCost fun d _ => Kref * d.credits) →
      ∀ K : ℕ, K₀ ≤ K →
        Meets ws prog (idx "dynStrengthen")
          ((dynStrengthenSpec ws C C' K).withCost fun d _ => K * d.credits) := by
  obtain ⟨Krel, hrelUnif⟩ := stRelocateUEdges_meetsO kClIdxOf (2 * kClIdxOf + 120)
  refine ⟨max Kref ((2 * kUnifCopy + 140 + (kUnifCopy + 190) + 200) + Krel +
      (2 * kClIdxOf + 120) + kClRebuild + kWitRebuild + 960), ?_⟩
  intro ws prog idx refineName C C' ha ht hclC hclT hclA hclW hpd hpr hd hwa hwe hwp hst href K hK
  have hcpM := copy_meets_unif (ws := ws) ha
  have hidxM := (clCoreMod_meets_unif (ws := ws) ha ht hclC).1
  have hplM : Meets ws prog (idx "tdPlaceEdgeH")
      ((tdPlaceEdgeHSpec ws).withCost fun d _ => (2 * kClIdxOf + 120) * (d.B + 1)) :=
    (tdPlaceEdgeH_meets (Tidx := fun n => kClIdxOf * (n + 1))
      (hst "tdPlaceEdgeH" (fun i => tdPlaceEdgeH (i "clIdxOf")) (by simp [strengthenDriverMod]))
      hidxM (fun _ _ hab => Nat.mul_le_mul_left kClIdxOf (by wr_omega))).withCost_mono fun d _ => by
        dsimp only [kClIdxOf]; wr_omega
  have hrelM := hrelUnif
    (hst "stRelocateUEdges" (fun i => stRelocateUEdges (i "clIdxOf") (i "stRelocateOne"))
      (by simp [strengthenDriverMod]))
    (hst "stRelocateOne" (fun i => stRelocateOne (i "tdPlaceEdgeH")) (by simp [strengthenDriverMod]))
    hidxM hplM
  have hpathM := tdPathToRoot_meets (ws := ws)
    (hd "tdPathToRoot" (fun _ => tdPathToRoot) (by simp [dynTDMod]))
  have hmarkM := stMarkList_meets (ws := ws)
    (hst "stMarkList" (fun _ => stMarkList) (by simp [strengthenDriverMod]))
  have hcollM := stCollectUntilMark_meets (ws := ws)
    (hst "stCollectUntilMark" (fun _ => stCollectUntilMark) (by simp [strengthenDriverMod]))
  have happM := stAppendAndClear_meets (ws := ws)
    (hst "stAppendAndClear" (fun _ => stAppendAndClear) (by simp [strengthenDriverMod]))
  have hbuM := stBuildPathPrefixBU_meets
    (hst "stBuildPathPrefixBU" (fun i => stBuildPathPrefixBU (i "tdPathToRoot") (i "stMarkList")
      (i "stCollectUntilMark") (i "stAppendAndClear")) (by simp [strengthenDriverMod]))
    hpathM hmarkM hcollM happM
  have hfindM := stFindInsertPos_meets (ws := ws)
    (hst "stFindInsertPos" (fun _ => stFindInsertPos) (by simp [strengthenDriverMod]))
  have hbagM : Meets ws prog (idx "stInsertBagRow") ((stInsertBagRowSpec ws).withCost
      fun (xs, _, _) _ => (2 * kUnifCopy + 140) * (xs.length + 1)) :=
    (stInsertBagRow_meets
      (hst "stInsertBagRow" (fun i => stInsertBagRow (i "copy")) (by simp [strengthenDriverMod]))
      hcpM).withCost_mono fun (xs, _, _) _ => by
        dsimp only
        have : 70 ≤ 70 * (xs.length + 1) := by wr_omega
        wr_nlinarith
  have hreadM := stReadShiftedCell_meets (ws := ws)
    (hst "stReadShiftedCell" (fun _ => stReadShiftedCell) (by simp [strengthenDriverMod]))
  have hrowM := stInsertZeroRow_meets
    (hst "stInsertZeroRow" (fun i => stInsertZeroRow (i "stReadShiftedCell"))
      (by simp [strengthenDriverMod]))
    hreadM
  have hmatM := stInsertZeroRowCol_meets
    (hst "stInsertZeroRowCol" (fun i => stInsertZeroRowCol (i "stInsertZeroRow") (i "copy"))
      (by simp [strengthenDriverMod]))
    hrowM hcpM
  have hvbagM := stInsertVertBag_meets
    (hst "stInsertVertBag" (fun i => stInsertVertBag (i "stFindInsertPos")
      (i "stInsertBagRow") (i "stInsertZeroRowCol")) (by simp [strengthenDriverMod]))
    hfindM hbagM hmatM
  have hinspM := stInsertVertOnPrefix_meets
    (hst "stInsertVertOnPrefix" (fun i => stInsertVertOnPrefix (i "stInsertVertBag"))
      (by simp [strengthenDriverMod]))
    hvbagM
  have hbwM := dynStrengthenBuildP_meets
    (hst "dynStrengthenBuild" (fun i => dynStrengthenBuildP (i "stBuildPathPrefixBU"))
      (by simp [strengthenDriverMod]))
    hbuM
  have hiwM := dynStrengthenInsP_meets
    (hst "dynStrengthenIns" (fun i => dynStrengthenInsP (i "stInsertVertOnPrefix"))
      (by simp [strengthenDriverMod]))
    hinspM
  have hrelwM := dynStrengthenRelocP_meets
    (hst "dynStrengthenReloc" (fun i => dynStrengthenRelocP (i "stRelocateUEdges"))
      (by simp [strengthenDriverMod]))
    hrelM
  have hplwM := dynStrengthenPlaceP_meets
    (hst "dynStrengthenPlace" (fun i => dynStrengthenPlaceP (i "tdPlaceEdgeH"))
      (by simp [strengthenDriverMod]))
    hplM
  have hgeomM := dynStrengthenGeomP_meets
    (hst "dynStrengthenGeom" (fun i => dynStrengthenGeomP (i "dynStrengthenBuild")
      (i "dynStrengthenIns") (i "dynStrengthenReloc") (i "dynStrengthenPlace"))
      (by simp [strengthenDriverMod]))
    hbwM hiwM hrelwM hplwM
  have hclRebM := clRebuildBottomUp_meets_unif (ws := ws) ha ht hclC hclT hclA hclW hpd hpr
  have hwitRebM := witRebuildBottomUp_meets_unif (ws := ws) hpd hwa hwe hwp
  have hclwM := dynStrengthenRebClP_meets
    (hst "dynStrengthenRebCl" (fun i => dynStrengthenRebClP (i "tdRebuildBottomUp"))
      (by simp [strengthenDriverMod]))
    hclRebM
  have hwitwM := dynStrengthenRebWitP_meets
    (hst "dynStrengthenRebWit" (fun i => dynStrengthenRebWitP (i "witTdRebuildBottomUp"))
      (by simp [strengthenDriverMod]))
    hwitRebM
  have hrebM := dynStrengthenRebuildP_meets
    (hst "dynStrengthenRebuild" (fun i => dynStrengthenRebuildP (i "dynStrengthenRebCl")
      (i "dynStrengthenRebWit")) (by simp [strengthenDriverMod]))
    hclwM hwitwM
  exact dynStrengthen_meets
    (hst "dynStrengthen" (fun i => dynStrengthen (i "dynStrengthenGeom")
      (i "dynStrengthenRebuild") (i refineName)) (by simp [strengthenDriverMod]))
    hgeomM hrebM href hK

end StrengthenDriverMain

end MinorDecomp.Dyn
