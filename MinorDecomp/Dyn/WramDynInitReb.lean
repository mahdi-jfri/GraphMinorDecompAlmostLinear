module

public import MinorDecomp.Dyn.WramDynInitRebPre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of `dynInitRunRebuilds`

Proves `dynInitRunRebuilds_meets`: running `dynInitRevOrder`, closure bottom-up rebuild, and
witness bottom-up rebuild on `emptyHeapAT n` meets `dynInitRunRebuildsSpec`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section InitRunRebuilds

private def initRebBundle {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) : Assn :=
  let m := max n 1
  let B := dynBagCap k
  Assn.list h.pPar (initParListFull cap n) * Assn.list h.pLeft (initLeftList cap n) *
    Assn.list h.pRight (initRightList cap n) * Assn.list h.pBagLen (initBLList cap n) *
    Assn.list h.pBag (initBagFlat cap B n) * Assn.list h.pEdges (List.replicate (cap * (B * B)) 0) *
    Assn.list h.pHeight (initStepHeight cap m 0) * Assn.list h.pSize (initStepSize cap m 0) *
    Assn.list h.pCmp (initStepCmp cap n m 0) * Assn.list h.pClState (List.replicate (cap * h.Scl) 0) *
    Assn.list h.pWitState (List.replicate (cap * h.Swit) 0) * Assn.list h.pClCtx [h.cCl, h.ell_aut] *
    Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask A)

private theorem initRebBundle_eq {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) :
    Assn.list h.pPar (initParListFull cap n) * Assn.list h.pLeft (initLeftList cap n) *
      Assn.list h.pRight (initRightList cap n) * Assn.list h.pBagLen (initBLList cap n) *
      Assn.list h.pBag (initBagFlat cap (dynBagCap k) n) *
      Assn.list h.pEdges (List.replicate (cap * (dynBagCap k * dynBagCap k)) 0) *
      Assn.list h.pHeight (initStepHeight cap (max n 1) 0) *
      Assn.list h.pSize (initStepSize cap (max n 1) 0) *
      Assn.list h.pCmp (initStepCmp cap n (max n 1) 0) *
      Assn.list h.pClState (List.replicate (cap * h.Scl) 0) *
      Assn.list h.pWitState (List.replicate (cap * h.Swit) 0) *
      Assn.list h.pClCtx [h.cCl, h.ell_aut] *
      Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask A) =
    initRebBundle cap k n A h := rfl

private theorem reassoc_cl (p10 w1 c1 w2 ord : Assn) :
    p10 * w1 * c1 * w2 * ord = p10 * ord * c1 * w1 * w2 := by ac_rfl

private theorem reassoc_wit (p9 clSt ord clCtx wSt wCtx : Assn) :
    p9 * clSt * ord * clCtx * wSt * wCtx = p9 * wSt * ord * wCtx * clSt * clCtx := by ac_rfl

private theorem bundle_to_cl_pre {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) (pOrder : ℕ)
    (hcCl : h.cCl = leanSmallClosureC k) (hell : h.ell_aut = dynEllAut k) (hScl : h.Scl = dynScl k) :
    let d := initClRebuildIn cap k n
    initRebBundle cap k n A h * Assn.list pOrder (initRevOrder (max n 1)) =
    Assn.list h.pPar d.parList * Assn.list h.pLeft d.leftList *
      Assn.list h.pRight d.rightList * Assn.list h.pBagLen d.blList *
      Assn.list h.pBag d.bagFlat * Assn.list h.pEdges d.edgesFlat *
      Assn.list h.pHeight d.dyn0.hList * Assn.list h.pSize d.dyn0.sList *
      Assn.list h.pCmp d.dyn0.cList * Assn.list h.pClState d.dyn0.stateFlat *
      Assn.list pOrder d.order * Assn.list h.pClCtx d.ctx *
      Assn.list h.pWitState (List.replicate (cap * h.Swit) 0) *
      Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask A) := by
  dsimp only [initRebBundle, initClRebuildIn]
  rw [hcCl, hell, hScl]
  exact reassoc_cl _ _ _ _ _

private def midRebBundle {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) (pOrder : ℕ) (hL' sL' cL' stF' : List ℕ) : Assn :=
  let dCl := initClRebuildIn cap k n
  Assn.list h.pPar dCl.parList * Assn.list h.pLeft dCl.leftList *
    Assn.list h.pRight dCl.rightList * Assn.list h.pBagLen dCl.blList *
    Assn.list h.pBag dCl.bagFlat * Assn.list h.pEdges dCl.edgesFlat *
    Assn.list h.pHeight hL' * Assn.list h.pSize sL' * Assn.list h.pCmp cL' *
    Assn.list h.pClState stF' * Assn.list pOrder dCl.order * Assn.list h.pClCtx dCl.ctx *
    Assn.list h.pWitState (List.replicate (cap * h.Swit) 0) *
    Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask A)

private theorem midRebBundle_eq {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) (pOrder : ℕ) (hL' sL' cL' stF' : List ℕ) :
    let dCl := initClRebuildIn cap k n
    Assn.list h.pPar dCl.parList * Assn.list h.pLeft dCl.leftList *
      Assn.list h.pRight dCl.rightList * Assn.list h.pBagLen dCl.blList *
      Assn.list h.pBag dCl.bagFlat * Assn.list h.pEdges dCl.edgesFlat *
      Assn.list h.pHeight hL' * Assn.list h.pSize sL' * Assn.list h.pCmp cL' *
      Assn.list h.pClState stF' * Assn.list pOrder dCl.order * Assn.list h.pClCtx dCl.ctx *
      Assn.list h.pWitState (List.replicate (cap * h.Swit) 0) *
      Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask A) =
    midRebBundle cap k n A h pOrder hL' sL' cL' stF' := rfl

private theorem mid_to_wit_pre {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) (pOrder : ℕ) (hL' sL' cL' stF' : List ℕ)
    (hSwit : h.Swit = dynSwit k A.numStates) :
    let dCl := initClRebuildIn cap k n
    let dW := initWitRebuildIn cap k n A hL' sL' cL'
    midRebBundle cap k n A h pOrder hL' sL' cL' stF' =
    Assn.list h.pPar dW.parList * Assn.list h.pLeft dW.leftList *
      Assn.list h.pRight dW.rightList * Assn.list h.pBagLen dW.blList *
      Assn.list h.pBag dW.bagFlat * Assn.list h.pEdges dW.edgesFlat *
      Assn.list h.pHeight dW.dyn0.hList * Assn.list h.pSize dW.dyn0.sList *
      Assn.list h.pCmp dW.dyn0.cList * Assn.list h.pWitState dW.dyn0.stateFlat *
      Assn.list pOrder dW.order * Assn.list h.pWitCtx dW.ctx *
      Assn.list h.pClState stF' * Assn.list h.pClCtx dCl.ctx := by
  dsimp only [midRebBundle, initClRebuildIn, initWitRebuildIn]
  rw [hSwit]
  exact reassoc_wit _ _ _ _ _ _

private theorem wit_post_atoms_eq {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (h : DynHdr) (pOrder : ℕ) (hL' sL' cL' : List ℕ)
    (hcCl : h.cCl = leanSmallClosureC k) (hell : h.ell_aut = dynEllAut k) :
    let dCl := initClRebuildIn cap k n
    let dW := initWitRebuildIn cap k n A hL' sL' cL'
    let m := max n 1
    let B := dynBagCap k
    Assn.list h.pPar dW.parList * Assn.list h.pLeft dW.leftList *
      Assn.list h.pRight dW.rightList * Assn.list h.pBagLen dW.blList *
      Assn.list h.pBag dW.bagFlat * Assn.list h.pEdges dW.edgesFlat *
      Assn.list pOrder dW.order * Assn.list h.pClCtx dCl.ctx * Assn.list h.pWitCtx dW.ctx =
    Assn.list h.pPar (initParListFull cap n) * Assn.list h.pLeft (initLeftList cap n) *
      Assn.list h.pRight (initRightList cap n) * Assn.list h.pBagLen (initBLList cap n) *
      Assn.list h.pBag (initBagFlat cap B n) * Assn.list h.pEdges (List.replicate (cap * (B * B)) 0) *
      Assn.list pOrder (initRevOrder m) * Assn.list h.pClCtx [h.cCl, h.ell_aut] *
      Assn.list h.pWitCtx (witCtxList (dynEllAut k) n numColors (ColoredGraph.empty numColors n).colorMask A) := by
  dsimp only [initClRebuildIn, initWitRebuildIn]
  rw [hcCl, hell]
  rfl

private theorem initCl_fields (cap k n : ℕ) :
    (initClRebuildIn cap k n).order.length = max n 1 ∧
    (initClRebuildIn cap k n).cap = cap ∧
    (initClRebuildIn cap k n).ell = dynEllAut k ∧
    (initClRebuildIn cap k n).S = dynScl k ∧
    (initClRebuildIn cap k n).scrWords = clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) :=
  ⟨initRevOrder_len (max n 1), rfl, rfl, rfl, rfl⟩

private theorem initWit_fields {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (hL' sL' cL' : List ℕ) :
    (initWitRebuildIn cap k n A hL' sL' cL').order.length = max n 1 ∧
    (initWitRebuildIn cap k n A hL' sL' cL').cap = cap ∧
    (initWitRebuildIn cap k n A hL' sL' cL').ell = dynEllAut k ∧
    (initWitRebuildIn cap k n A hL' sL' cL').S = dynSwit k A.numStates ∧
    (initWitRebuildIn cap k n A hL' sL' cL').scrWords = witEvalScrWords (dynEllAut k) :=
  ⟨initRevOrder_len (max n 1), rfl, rfl, rfl, rfl⟩

private theorem block_split_eq {a total need : ℕ} (h : need ≤ total) :
    Assn.block a total = Assn.block a need * Assn.block (a + need) (total - need) := by
  rw [← Assn.block_add]
  exact congrArg (Assn.block a) (by wr_omega)

set_option maxHeartbeats 600000 in
theorem dynInitRunRebuilds_meets {ws : ℕ} {prog : Program}
    {f initRevP clRebP witRebP : ℕ} {Kcl Kwit : ℕ}
    (hp : prog.procs[f]? = some (dynInitRunRebuilds initRevP clRebP witRebP))
    (hrev : Meets ws prog initRevP ((dynInitRevOrderSpec ws).withCost fun m0 _ => 45 * m0 + 30))
    (hcl : ∀ c, Meets ws prog clRebP
      ((tdRebuildBottomUpSpec ws (fun ell => closureAutomaton c ell)
        (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
        Kcl * (d.order.length * (clEvalCost c d.ell + d.ell + 2) + 1)))
    (hwit : ∀ ℓ₀ numColors n (vcol : ℕ → Fin (2 ^ numColors))
      (A : Mso.DTA (Fin (treeAlphabetSize ℓ₀ (2 ^ numColors) 1) × (Fin 1 → Bool))),
      Meets ws prog witRebP
        ((tdRebuildBottomUpSpec ws (witAutFamily ℓ₀ numColors vcol A)
          (witStateRepFamily ℓ₀ n A.numStates) (witCtxOk ℓ₀ n numColors vcol A)
          (witExtraPre ℓ₀ n numColors A ws)).withCost fun d _ =>
          Kwit * (d.order.length * (witEvalCost ℓ₀ A.numStates + d.ell + 2) + 1))) :
    Meets ws prog f ((dynInitRunRebuildsSpec ws).withCost fun d _ =>
      let ell := dynEllAut d.k
      let cCl := leanSmallClosureC d.k
      let Q := (witnessDTA ell d.numColors d.φ).numStates
      let m := max d.n 1
      45 * m + Kcl * (m * (clEvalCost cCl ell + ell + 2) + 1) +
        Kwit * (m * (witEvalCost ell Q + ell + 2) + 1) + 250) := by
  sep_enter d with hM hpm hmLive hscr_le hws
  sep_words
  rcases d with ⟨numColors, M, k, n, φ, h⟩
  dsimp only [DynInitRebuildsOut] at hM hpm hmLive hscr_le hws hwords ⊢
  have hto_len : h.toList.length = 36 := DynHdr.toList_length h
  have hb_ws : b + 36 ≤ 2 ^ ws := by
    have hne : h.toList ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have := hwords hne; rw [hto_len] at this; exact this
  clear hwords hwords_1 hwords_2 hwords_3 hwords_4 hwords_5 hwords_6 hwords_7 hwords_8 hwords_9 hwords_10 hwords_11 hwords_12 hwords_13 hwords_14 hwords_15 hwords_16
    hwords_2_1 hwords_3_1 hwords_4_1 hwords_5_1 hwords_6_1 hwords_7_1 hwords_8_1 hwords_9_1 hwords_10_1 hwords_11_1 hwords_12_1 hwords_13_1 hwords_14_1
  unfold dynOpsWsBound at hws
  dsimp only at hws
  revert hpm hws
  generalize witnessDTA (dynEllAut k) numColors φ = A
  intro hpm hws
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let Q := A.numStates
  have hwit_inst := hwit ell numColors n (ColoredGraph.empty numColors n).colorMask A
  have hcl_inst := hcl cCl
  clear hwit hcl
  let cap := h.cap
  let m := max n 1
  have hpm' := hpm
  obtain ⟨hn_eq, -, -, hell_eq, -, hcCl_eq, hcap_eq, -, -, -, hScl_eq, hSwit_eq, -, -⟩ := hpm'
  have hm_cap : m ≤ cap := by
    have h1 := emptyHeapAT_m_lt_shrinkT hM k n
    have h2 := dynShrinkThreshLin_le_dynCap M k n
    change max n 1 ≤ h.cap; rw [hcap_eq]; wr_omega
  have hzero_eq : dynScrZeroWords h = 2 * (n + cap) := by simp [dynScrZeroWords, hn_eq, cap]
  have hscr_ge_cl : cap + (3 * B + clAutWrapScrWords cCl ell) ≤ h.scrSize - dynScrZeroWords h := by
    have h1 := dynShrinkScrWords_ge_clRebuild M k n
    change h.cap + _ ≤ _; rw [hcap_eq]; exact le_trans h1 hscr_le
  have hscr_ge_wit : cap + (3 * B + witEvalScrWords ell) ≤ h.scrSize - dynScrZeroWords h := by
    have h1 := dynShrinkScrWords_ge_witRebuild M k n
    change h.cap + _ ≤ _; rw [hcap_eq]; exact le_trans h1 hscr_le
  have hneed_cl : 3 * ((initClRebuildIn cap k n).ell + 1) + (initClRebuildIn cap k n).scrWords ≤
      h.scrSize - dynScrZeroWords h - cap := by
    obtain ⟨_, _, hcl_ell, _, hcl_scr⟩ := initCl_fields cap k n
    rw [hcl_ell, hcl_scr]
    have : cap + (3 * (dynEllAut k + 1) + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)) ≤
        h.scrSize - dynScrZeroWords h := hscr_ge_cl
    exact Nat.le_sub_of_add_le' this
  have hneed_wit : 3 * (ell + 1) + witEvalScrWords ell ≤ h.scrSize - dynScrZeroWords h - cap :=
    Nat.le_sub_of_add_le' hscr_ge_wit
  have hcap_le_rem : cap ≤ h.scrSize - dynScrZeroWords h :=
    le_trans (Nat.le_add_right cap _) hscr_ge_wit
  clear hscr_ge_cl hscr_ge_wit
  have hW : InitRebWs ws cap k numColors Q n :=
    initRebWs_of_ops hM hcap_eq (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hws)
  have hws_scr : h.pScr + h.scrSize + 64 < 2 ^ ws := by
    have h1 : h.pScr + h.scrSize + 256 < 2 ^ ws :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 256 _) _) hws
    wr_omega
  have hkeep : InitRebKeep ws cap k numColors Q n := ⟨hW, hm_cap⟩
  wr_set pOrder := h.pScr + 2 * (n + cap)
  wr_set pRebScr := pOrder + cap
  have hzero_lt_scr : 2 * (n + cap) + cap ≤ h.scrSize := by wr_omega
  have hscr_split :
      Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) =
      Assn.block pOrder m *
      Assn.block (pOrder + m) (cap - m) *
      Assn.block pRebScr (h.scrSize - dynScrZeroWords h - cap) := by
    have hsum : h.scrSize - dynScrZeroWords h = m + (cap - m) + (h.scrSize - dynScrZeroWords h - cap) := by wr_omega
    conv_lhs => rw [hsum, Assn.block_add, Assn.block_add]
    have hp1 : h.pScr + dynScrZeroWords h = pOrder := by rw [hzero_eq]
    have hp2 : pOrder + (m + (cap - m)) = pRebScr := by wr_omega
    rw [hp1, hp2]
  have hscr_ws_ord : pOrder + m + 16 < 2 ^ ws := by wr_omega
  have hscr_ws_reb : pRebScr + 16 < 2 ^ ws := by wr_omega
  obtain ⟨hcl_ord, hcl_cap, hcl_ell, hcl_S, hcl_scr⟩ := initCl_fields cap k n
  have hcl_scr_split := block_split_eq (a := pRebScr) hneed_cl
  clear hws hW hpm hscr_le hcap_eq hneed_cl hcap_le_rem
  sep_apply (initRebBundle_eq cap k n A h)
  sep_apply hscr_split
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ, hn_eq, hell_eq, hmLive] at hvN hvEll hvCap hvM0 hvPPar hvPLeft hvPRight hvPBagLen hvPBag hvPEdges hvPHeight hvPSize hvPCmp hvPScr
  subst vN vEll vCap vM0 vPPar vPLeft vPRight vPBagLen vPBag vPEdges vPHeight vPSize vPCmp vPScr
  sep_step; subst vPOrder
  sep_step; subst vPRebScr
  sep_step from m -- initRevP
  -- Closure rebuild
  sep_step; sep_step; sep_step
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hvS hvPSt hvPCtx
  subst vS vPSt vPCtx
  have hdCl_pre := initClRebuildIn_pre (ws := ws) (cap := cap) (k := k) (n := n)
    hkeep.hm_cap hkeep.hW.hcl1 hkeep.hW.hcl2
  sep_apply (bundle_to_cl_pre cap k n A h pOrder hcCl_eq hell_eq hScl_eq)
  sep_apply hcl_scr_split
  have hcl_ord' : m = (initClRebuildIn cap k n).order.length := hcl_ord.symm
  have hcl_cap' : cap = (initClRebuildIn cap k n).cap := hcl_cap.symm
  have hcl_ell' : ell = (initClRebuildIn cap k n).ell := hcl_ell.symm
  have hcl_S' : h.Scl = (initClRebuildIn cap k n).S := hScl_eq.trans hcl_S.symm
  sep_step from (initClRebuildIn cap k n) with _ _ _ _ hpost
  clear hcl_inst hcl_cap' hcl_S'
  sep_apply hcl_scr_split.symm
  sep_apply (midRebBundle_eq cap k n A h pOrder hL' sL' cL' stF')
  obtain ⟨hH1_len, hS1_len, hC1_len, hCl_len, hCl_all⟩ :=
    initCl_post_extract hkeep.hm_cap hpost
  -- Witness rebuild
  sep_step; sep_step; sep_step
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hvS hvPSt hvPCtx
  subst vS vPSt vPCtx
  have hdWit_pre := initWitRebuildIn_pre (ws := ws) (cap := cap) (k := k) (numColors := numColors)
    (n := n) A hkeep.hm_cap hkeep.hW.hwit1 hkeep.hW.hwit2 hH1_len hS1_len hC1_len
  obtain ⟨hwit_ord, hwit_cap, hwit_ell, hwit_S, hwit_scr⟩ := initWit_fields cap k n A hL' sL' cL'
  have hneed_wit' : 3 * ((initWitRebuildIn cap k n A hL' sL' cL').ell + 1) +
      (initWitRebuildIn cap k n A hL' sL' cL').scrWords ≤ h.scrSize - dynScrZeroWords h - cap := by
    rw [hwit_ell, hwit_scr]; exact hneed_wit
  have hwit_scr_split := block_split_eq (a := pRebScr) hneed_wit'
  sep_apply (mid_to_wit_pre cap k n A h pOrder hL' sL' cL' stF' hSwit_eq)
  sep_apply hwit_scr_split
  have hwit_ord' : m = (initWitRebuildIn cap k n A hL' sL' cL').order.length := hwit_ord.symm
  have hwit_cap' : cap = (initWitRebuildIn cap k n A hL' sL' cL').cap := hwit_cap.symm
  have hwit_ell' : ell = (initWitRebuildIn cap k n A hL' sL' cL').ell := hwit_ell.symm
  have hwit_S' : h.Swit = (initWitRebuildIn cap k n A hL' sL' cL').S := hSwit_eq.trans hwit_S.symm
  sep_step from (initWitRebuildIn cap k n A hL' sL' cL') with _ _ _ _ hpost_1
  clear hwit_inst hwit_cap' hwit_S'
  obtain ⟨hH2_len, hS2_len, hC2_len, hWit_len, hWit_all⟩ :=
    initWit_post_extract A hkeep.hm_cap hpost_1
  sep_apply hwit_scr_split.symm
  sep_apply (wit_post_atoms_eq cap k n A h pOrder hL' sL' cL' hcCl_eq hell_eq)
  sep_apply (Assn.list_le_block (a := pOrder) (initRevOrder_len m))
  sep_apply hscr_split.symm
  have hout : DynInitRebuildsOutA k n A cap hL'_1 sL'_1 cL'_1 stF' stF'_1 :=
    ⟨hH2_len, hS2_len, hC2_len, hCl_len, hWit_len,
     fun v => ⟨(hWit_all v).1, (hWit_all v).2.1, (hWit_all v).2.2.1⟩,
     fun v => (hCl_all v).2.2.2,
     fun v => (hWit_all v).2.2.2⟩
  sep_step
  rw [hcl_ord, hcl_ell, hwit_ord, hwit_ell]
  dsimp only [m, cCl, ell]
  push_cast; wr_linarith only []

end InitRunRebuilds

end MinorDecomp.Dyn
