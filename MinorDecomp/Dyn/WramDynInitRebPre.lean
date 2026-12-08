module

public import MinorDecomp.Dyn.WramDynInitSetup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Initial Bottom-Up Automaton Rebuilds for `dynInit`

Provides `dynInitRunRebuilds`, which populates `initRevOrder (max n 1)` past the zero scratch
prefix `pScr + 2 * (n + cap)`, runs the closure and witness bottom-up rebuilds on `emptyHeapAT n`, and
returns exact automaton states and tree statistics for `emptyHeapAT_coreValid_of_rebuilds`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 3: Initial Closure and Witness Rebuilds (`dynInitRunRebuilds`) -/

section InitRunRebuilds

/-- Runs `dynInitRevOrder` at `pScr + 2 * (n + cap)` (strictly past the zero scratch prefix),
followed by `clRebP` and `witRebP` using scratch `pScr + 2 * (n + cap) + cap`. -/
wram_def dynInitRunRebuilds (initRevP clRebP witRebP : ℕ) (b) {
  vN := mem[b]
  vEll := mem[b + 3]
  vCap := mem[b + 6]
  vM0 := mem[b + 7]
  vPPar := mem[b + 15]
  vPLeft := mem[b + 16]
  vPRight := mem[b + 17]
  vPBagLen := mem[b + 18]
  vPBag := mem[b + 19]
  vPEdges := mem[b + 20]
  vPHeight := mem[b + 22]
  vPSize := mem[b + 23]
  vPCmp := mem[b + 24]
  vPScr := mem[b + 33]
  vPOrder := vPScr + 2 * (vN + vCap)
  vPRebScr := vPOrder + vCap
  vTmp := initRevP(vPOrder, vM0)
  vS := mem[b + 12]
  vPSt := mem[b + 26]
  vPCtx := mem[b + 28]
  vTmp := clRebP(vPPar, vPLeft, vPRight, vPBagLen, vPBag, vPEdges, vPHeight, vPSize, vPCmp,
    vPSt, vPOrder, vM0, vCap, vEll, vS, vPCtx, vPRebScr)
  vS := mem[b + 13]
  vPSt := mem[b + 27]
  vPCtx := mem[b + 29]
  vTmp := witRebP(vPPar, vPLeft, vPRight, vPBagLen, vPBag, vPEdges, vPHeight, vPSize, vPCmp,
    vPSt, vPOrder, vM0, vCap, vEll, vS, vPCtx, vPRebScr)
  return 0
}

/-- Input bundle for `dynInitRunRebuilds`. -/
structure DynInitRebuildsIn where
  numColors : ℕ
  M : ℕ
  k : ℕ
  n : ℕ
  φ : MSO2Formula numColors
  h : DynHdr

/-- Pure post-state bundle returned by `dynInitRunRebuilds` for `emptyHeapAT n`. -/
structure DynInitRebuildsOutA {numColors : ℕ} (k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (cap : ℕ) (hL sL cL clSt witSt : List ℕ) : Prop where
  h_len : hL.length = cap
  s_len : sL.length = cap
  c_len : cL.length = cap
  cl_len : clSt.length = cap * dynScl k
  wit_len : witSt.length = cap * dynSwit k A.numStates
  stats : ∀ v : Fin (max n 1),
    hL.getD v.1 0 = (emptyHeapAT n).tree.height v ∧
    sL.getD v.1 0 = (emptyHeapAT n).tree.size v ∧
    cL.getD v.1 0 = ((emptyHeapAT n).component v).card
  cl_ok : ∀ v : Fin (max n 1),
    clStateRowRep (leanSmallClosureC k) (dynEllAut k) ((emptyHeapAT n).adhesion v)
      ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
        (closureAutomaton_isSymmetric (leanSmallClosureC k) (dynEllAut k))
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩
        (emptyHeapTree_isBinary n) v)
      (flatRow clSt (dynScl k) v.1)
  wit_ok : ∀ v : Fin (max n 1),
    let ell := dynEllAut k
    witStateRepFamily ell n A.numStates ell ((emptyHeapAT n).adhesion v)
      ((witAutFamily ell numColors (ColoredGraph.empty numColors n).colorMask A ell).run
        (hornerWitnessAutomatonOf_isSymmetric ell numColors _ A)
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩
        (emptyHeapTree_isBinary n) v)
      (flatRow witSt (dynSwit k A.numStates) v.1)

abbrev DynInitRebuildsOut {numColors : ℕ} (k n : ℕ) (φ : MSO2Formula numColors)
    (cap : ℕ) (hL sL cL clSt witSt : List ℕ) : Prop :=
  DynInitRebuildsOutA k n (witnessDTA (dynEllAut k) numColors φ) cap hL sL cL clSt witSt

def dynInitRunRebuildsSpec (ws : ℕ) : Spec DynInitRebuildsIn where
  pre := fun d args =>
    ⨆ b : ℕ,
      ⌜args = [b] ∧
        1 ≤ d.M ∧ d.h.ParamsMatch d.M d.k d.numColors (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates d.n ∧
        d.h.mLive = max d.n 1 ∧
        dynShrinkScrWords d.M d.k d.n ≤ d.h.scrSize - dynScrZeroWords d.h ∧
        d.h.pScr + d.h.scrSize + dynOpsWsBound d.M d.k d.numColors d.φ d.n < 2 ^ ws⌝ *
      Assn.list b d.h.toList *
      Assn.list d.h.pPar (initParListFull d.h.cap d.n) *
      Assn.list d.h.pLeft (initLeftList d.h.cap d.n) *
      Assn.list d.h.pRight (initRightList d.h.cap d.n) *
      Assn.list d.h.pBagLen (initBLList d.h.cap d.n) *
      Assn.list d.h.pBag (initBagFlat d.h.cap (dynBagCap d.k) d.n) *
      Assn.list d.h.pEdges (List.replicate (d.h.cap * (dynBagCap d.k * dynBagCap d.k)) 0) *
      Assn.list d.h.pHeight (initStepHeight d.h.cap (max d.n 1) 0) *
      Assn.list d.h.pSize (initStepSize d.h.cap (max d.n 1) 0) *
      Assn.list d.h.pCmp (initStepCmp d.h.cap d.n (max d.n 1) 0) *
      Assn.list d.h.pClState (List.replicate (d.h.cap * d.h.Scl) 0) *
      Assn.list d.h.pWitState (List.replicate (d.h.cap * d.h.Swit) 0) *
      Assn.list d.h.pClCtx [d.h.cCl, d.h.ell_aut] *
      Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.k) d.n d.numColors
        (ColoredGraph.empty d.numColors d.n).colorMask (witnessDTA (dynEllAut d.k) d.numColors d.φ)) *
      Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)
  post := fun d args o =>
    ⨆ (b : ℕ) (hL : List ℕ) (sL : List ℕ) (cL : List ℕ) (clSt : List ℕ) (witSt : List ℕ),
      ⌜args = [b] ∧ o = 0 ∧
        DynInitRebuildsOut d.k d.n d.φ d.h.cap hL sL cL clSt witSt⌝ *
      Assn.list b d.h.toList *
      Assn.list d.h.pPar (initParListFull d.h.cap d.n) *
      Assn.list d.h.pLeft (initLeftList d.h.cap d.n) *
      Assn.list d.h.pRight (initRightList d.h.cap d.n) *
      Assn.list d.h.pBagLen (initBLList d.h.cap d.n) *
      Assn.list d.h.pBag (initBagFlat d.h.cap (dynBagCap d.k) d.n) *
      Assn.list d.h.pEdges (List.replicate (d.h.cap * (dynBagCap d.k * dynBagCap d.k)) 0) *
      Assn.list d.h.pHeight hL *
      Assn.list d.h.pSize sL *
      Assn.list d.h.pCmp cL *
      Assn.list d.h.pClState clSt *
      Assn.list d.h.pWitState witSt *
      Assn.list d.h.pClCtx [d.h.cCl, d.h.ell_aut] *
      Assn.list d.h.pWitCtx (witCtxList (dynEllAut d.k) d.n d.numColors
        (ColoredGraph.empty d.numColors d.n).colorMask (witnessDTA (dynEllAut d.k) d.numColors d.φ)) *
      Assn.block (d.h.pScr + dynScrZeroWords d.h) (d.h.scrSize - dynScrZeroWords d.h)

/-- Pure `TdRebuildIn` for the initial closure rebuild on `emptyHeapAT n` with capacity `cap`. -/
noncomputable def initClRebuildIn (cap k n : ℕ) : TdRebuildIn ClosureState :=
  let ell := dynEllAut k
  let cCl := leanSmallClosureC k
  let Scl := dynScl k
  let m := max n 1
  { cap := cap, ell := ell, S := Scl, scrWords := clAutWrapScrWords cCl ell,
    order := initRevOrder m,
    parList := initParListFull cap n,
    leftList := initLeftList cap n,
    rightList := initRightList cap n,
    blList := initBLList cap n,
    bagFlat := initBagFlat cap (ell + 1) n,
    edgesFlat := List.replicate (cap * ((ell + 1) * (ell + 1))) 0,
    dyn0 := ⟨initStepHeight cap m 0, initStepSize cap m 0, initStepCmp cap n m 0,
      List.replicate (cap * Scl) 0⟩,
    hbOf := fun x => if hx : x < m then bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅ else ⟨∅, ∅⟩,
    qOf := fun x => if hx : x < m then
      (closureAutomaton cCl ell).run (closureAutomaton_isSymmetric cCl ell)
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) ⟨x, hx⟩
      else (closureAutomaton cCl ell).init ⟨⊥, ∅, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩,
    ctx := [cCl, ell] }

private lemma emptyHeapAT_clExtraPre {ws cap k n : ℕ}
    (hm_cap : max n 1 ≤ cap)
    (hws_cl : 2 * leanSmallClosureC k * (cap + 1) < 2 ^ ws ∧
      dynScl k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + 64 < 2 ^ ws)
    {dyn : TdDynArrays} (i : Fin (max n 1)) :
    clAutExtraPre (leanSmallClosureC k) ws (((initClRebuildIn cap k n).nodeAt dyn i.1).toEvalIn) := by
  let ell := dynEllAut k
  let cCl := leanSmallClosureC k
  let m := max n 1
  let d := initClRebuildIn cap k n
  change clAutExtraPre cCl ws ((d.nodeAt dyn i.1).toEvalIn)
  have hx_lt : i.1 < m := i.2
  have hpar_x : d.parList.getD i.1 cap = if i.1 = 0 then cap else (i.1 - 1) / 2 := by
    rw [List.getD_eq_getElem _ _ (by simp [d, initClRebuildIn, initParListFull]; wr_omega)]
    simp only [d, initClRebuildIn, initParListFull, List.getElem_map, List.getElem_range]
    simp only [show i.1 < max n 1 from hx_lt, ↓reduceIte]
  have hleft_x : d.leftList.getD i.1 cap = if 2 * i.1 + 1 < m then 2 * i.1 + 1 else cap := by
    rw [List.getD_eq_getElem _ _ (by simp [d, initClRebuildIn, initLeftList]; wr_omega)]
    simp only [d, initClRebuildIn, initLeftList, List.getElem_map, List.getElem_range]
    simp only [show i.1 < max n 1 from hx_lt, ↓reduceIte]; rfl
  have hright_x : d.rightList.getD i.1 cap = if 2 * i.1 + 2 < m then 2 * i.1 + 2 else cap := by
    rw [List.getD_eq_getElem _ _ (by simp [d, initClRebuildIn, initRightList]; wr_omega)]
    simp only [d, initClRebuildIn, initRightList, List.getElem_map, List.getElem_range]
    simp only [show i.1 < max n 1 from hx_lt, ↓reduceIte]; rfl
  have hch_x := emptyHeapTree_children n i
  have hcap_d : d.cap = cap := rfl
  have hhb_of : ∀ (j : ℕ) (hj : j < m), d.hbOf j = bagFinGraph ((emptyHeapAT n).bag ⟨j, hj⟩) ∅ := by
    intro j hj; dsimp only [d, initClRebuildIn]; split_ifs <;> rfl
  have hq_of : ∀ (j : ℕ) (hj : j < m), d.qOf j =
      (closureAutomaton cCl ell).run (closureAutomaton_isSymmetric cCl ell)
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) ⟨j, hj⟩ := by
    intro j hj; dsimp only [d, initClRebuildIn]; split_ifs <;> rfl
  have hHB_eq : (d.nodeAt dyn i.1).toEvalIn.HB =
      bagFinGraph ((emptyHeapAT n).bag i) ((emptyHeapAT n).edges i) := by
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
    rw [hhb_of i.1 hx_lt]; rfl
  have hX_eq : (d.nodeAt dyn i.1).toEvalIn.X = (emptyHeapAT n).adhesion i := by
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
    rw [hcap_d, hpar_x, emptyHeapAT_adhesion]
    by_cases hx0 : i.1 = 0
    · simp [hx0]
    · have hlt_par : ¬ (i.1 - 1) / 2 = cap := by wr_omega
      simp only [hx0, hlt_par, ↓reduceIte]
      have hp_lt : (i.1 - 1) / 2 < m := by wr_omega
      rw [hhb_of i.1 hx_lt, hhb_of ((i.1 - 1) / 2) hp_lt]
      simp only [bagFinGraph, emptyHeapAT]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        wr_omega
  have hws_c : 2 * cCl * ((emptyHeapAT n).tree.height i + 1) < 2 ^ ws := by
    have hh_le : (emptyHeapAT n).tree.height i ≤ m := by
      have h1 := (emptyHeapAT n).tree.height_le_size i
      have h2 : (emptyHeapAT n).tree.size i ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      rw [Fintype.card_fin] at h2; wr_omega
    have hle : 2 * cCl * ((emptyHeapAT n).tree.height i + 1) ≤ 2 * cCl * (cap + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    exact lt_of_le_of_lt hle hws_cl.1
  have hord_eval : (d.nodeAt dyn i.1).toEvalIn.arity =
      (tdChildOrder cap (if 2 * i.1 + 1 < m then 2 * i.1 + 1 else cap)
        (if 2 * i.1 + 2 < m then 2 * i.1 + 2 else cap)).1 := by
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
    rw [hcap_d, hleft_x, hright_x]
  apply clAutExtraPre_of_annotatedTD (c := cCl) (ell := ell) (ws := ws)
    (AT := emptyHeapAT n) (G := (ColoredGraph.empty 0 n).adj) (n := n)
    (emptyHeapAT_isAnnotatedTD n) (emptyHeapTree_isBinary n) i ((d.nodeAt dyn i.1).toEvalIn)
    rfl rfl rfl hHB_eq hX_eq hws_c hws_cl.2
  · intro har0
    rw [hord_eval] at har0
    have hl : ¬ 2 * i.1 + 1 < m := by
      intro h1
      have : (tdChildOrder cap (if 2 * i.1 + 1 < m then 2 * i.1 + 1 else cap)
        (if 2 * i.1 + 2 < m then 2 * i.1 + 2 else cap)).1 ≥ 1 := by
        simp only [h1, ↓reduceIte, tdChildOrder]; split_ifs <;> wr_omega
      wr_omega
    have hr : ¬ 2 * i.1 + 2 < m := by wr_omega
    change (emptyHeapTree n).children i = ∅
    rw [hch_x]
    simp only [show ¬ 2 * i.1 + 1 < max n 1 from hl, show ¬ 2 * i.1 + 2 < max n 1 from hr,
      ↓reduceDIte, Finset.union_empty]
  · intro har1
    rw [hord_eval] at har1
    have hl : 2 * i.1 + 1 < m := by
      by_contra h1
      have h2 : ¬ 2 * i.1 + 2 < m := by wr_omega
      simp only [h1, h2, ↓reduceIte, tdChildOrder, lt_irrefl] at har1; wr_omega
    have hr : ¬ 2 * i.1 + 2 < m := by
      intro h2
      simp only [hl, h2, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega,
        show 2 * i.1 + 2 < cap by wr_omega] at har1; wr_omega
    refine ⟨⟨2 * i.1 + 1, hl⟩, ?_, ?_, ?_⟩
    · change ⟨2 * i.1 + 1, hl⟩ ∈ (emptyHeapTree n).children i
      rw [hch_x]; simp only [Finset.mem_union, show 2 * i.1 + 1 < max n 1 from hl, ↓reduceDIte,
        Finset.mem_singleton, true_or]
    · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
      rw [hcap_d, hleft_x, hright_x]
      simp only [hl, hr, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega, lt_irrefl,
        show (1 : ℕ) ≥ 1 by wr_omega]
      rw [hhb_of (2 * i.1 + 1) hl, hhb_of i.1 hx_lt, emptyHeapAT_adhesion]
      simp only [bagFinGraph, emptyHeapAT]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        wr_omega
    · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
      rw [hcap_d, hleft_x, hright_x]
      simp only [hl, hr, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega, lt_irrefl]
      exact hq_of (2 * i.1 + 1) hl
  · intro har2
    rw [hord_eval] at har2
    have hl : 2 * i.1 + 1 < m := by
      by_contra h1
      have h2 : ¬ 2 * i.1 + 2 < m := by wr_omega
      simp only [h1, h2, ↓reduceIte, tdChildOrder, lt_irrefl] at har2; wr_omega
    have hr : 2 * i.1 + 2 < m := by
      by_contra h2
      simp only [hl, h2, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega, lt_irrefl] at har2; wr_omega
    refine ⟨⟨2 * i.1 + 1, hl⟩, ⟨2 * i.1 + 2, hr⟩, by simp [Fin.ext_iff], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ⟨2 * i.1 + 1, hl⟩ ∈ (emptyHeapTree n).children i
      rw [hch_x]; simp only [Finset.mem_union, show 2 * i.1 + 1 < max n 1 from hl, ↓reduceDIte,
        Finset.mem_singleton, true_or]
    · change ⟨2 * i.1 + 2, hr⟩ ∈ (emptyHeapTree n).children i
      rw [hch_x]; simp only [Finset.mem_union, show 2 * i.1 + 2 < max n 1 from hr, ↓reduceDIte,
        Finset.mem_singleton, or_true]
    · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
      rw [hcap_d, hleft_x, hright_x]
      simp only [hl, hr, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega,
        show 2 * i.1 + 2 < cap by wr_omega, show (2 : ℕ) ≥ 1 by wr_omega]
      rw [hhb_of (2 * i.1 + 1) hl, hhb_of i.1 hx_lt, emptyHeapAT_adhesion]
      simp only [bagFinGraph, emptyHeapAT]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        wr_omega
    · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
      rw [hcap_d, hleft_x, hright_x]
      simp only [hl, hr, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega,
        show 2 * i.1 + 2 < cap by wr_omega]
      rw [hhb_of (2 * i.1 + 2) hr, hhb_of i.1 hx_lt, emptyHeapAT_adhesion]
      simp only [bagFinGraph, emptyHeapAT]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        wr_omega
    · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
      rw [hcap_d, hleft_x, hright_x]
      simp only [hl, hr, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega,
        show 2 * i.1 + 2 < cap by wr_omega]
      exact hq_of (2 * i.1 + 1) hl
    · dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn]
      rw [hcap_d, hleft_x, hright_x]
      simp only [hl, hr, ↓reduceIte, tdChildOrder, show 2 * i.1 + 1 < cap by wr_omega,
        show 2 * i.1 + 2 < cap by wr_omega]
      exact hq_of (2 * i.1 + 2) hr
  · rw [hord_eval]; unfold tdChildOrder; split_ifs <;> wr_omega

lemma initClRebuildIn_pre {ws cap k n : ℕ}
    (hm_cap : max n 1 ≤ cap)
    (hws_cl : cap + cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) +
      cap * dynScl k + 3 * (dynEllAut k + 1) +
      clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + max n 1 + 64 < 2 ^ ws)
    (hws_cl2 : 2 * leanSmallClosureC k * (cap + 1) < 2 ^ ws ∧
      dynScl k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + 64 < 2 ^ ws) :
    TdRebuildPre ws (fun ell' => closureAutomaton (leanSmallClosureC k) ell')
      (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
      (clAutExtraPre (leanSmallClosureC k) ws) (initClRebuildIn cap k n) := by
  have hscr_pos : 0 < clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) := by
    unfold clAutWrapScrWords clMaxVerts
    have h1 : 1 ≤ leanSmallClosureC k + dynEllAut k + 1 := by wr_omega
    have h2 := Nat.mul_pos h1 h1
    wr_omega
  apply emptyHeapAT_rebuildPre (closureAutomaton_isSymmetric (leanSmallClosureC k) (dynEllAut k))
    hm_cap (by wr_omega) rfl hscr_pos
    (by simp [initStepHeight]) (by simp [initStepSize]) (by simp [initStepCmp])
    List.length_replicate hws_cl
  intro i dyn
  exact emptyHeapAT_clExtraPre (ws := ws) (cap := cap) (k := k) (n := n) hm_cap hws_cl2 (dyn := dyn) i

/-- Pure `TdRebuildIn` for the initial witness rebuild on `emptyHeapAT n` with capacity `cap`. -/
noncomputable def initWitRebuildIn {numColors : ℕ} (cap k n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (hL sL cL : List ℕ) : TdRebuildIn (WitnessStateOf (dynEllAut k) A.numStates) :=
  let ell := dynEllAut k
  let Swit := dynSwit k A.numStates
  let m := max n 1
  { cap := cap, ell := ell, S := Swit, scrWords := witEvalScrWords ell,
    order := initRevOrder m,
    parList := initParListFull cap n,
    leftList := initLeftList cap n,
    rightList := initRightList cap n,
    blList := initBLList cap n,
    bagFlat := initBagFlat cap (ell + 1) n,
    edgesFlat := List.replicate (cap * ((ell + 1) * (ell + 1))) 0,
    dyn0 := ⟨hL, sL, cL, List.replicate (cap * Swit) 0⟩,
    hbOf := fun x => if hx : x < m then bagFinGraph ((emptyHeapAT n).bag ⟨x, hx⟩) ∅ else ⟨∅, ∅⟩,
    qOf := fun x => if hx : x < m then
      (witAutFamily ell numColors (ColoredGraph.empty numColors n).colorMask A ell).run
        (hornerWitnessAutomatonOf_isSymmetric ell numColors _ A)
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩ (emptyHeapTree_isBinary n) ⟨x, hx⟩
      else (witAutFamily ell numColors (ColoredGraph.empty numColors n).colorMask A ell).init
        ⟨⊥, ∅, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩,
    ctx := witCtxList ell n numColors (ColoredGraph.empty numColors n).colorMask A }

private lemma emptyHeapAT_witExtraPre {ws cap k numColors n : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (hL sL cL : List ℕ)
    (hws_wit : n + dynSwit k A.numStates +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 * A.numStates * A.numStates +
      witEvalScrWords (dynEllAut k) + 64 < 2 ^ ws)
    {dyn : TdDynArrays} (i : Fin (max n 1)) :
    witExtraPre (dynEllAut k) n numColors A ws
      (((initWitRebuildIn cap k n A hL sL cL).nodeAt dyn i.1).toEvalIn) := by
  refine ⟨rfl, rfl, ?_, hws_wit⟩
  intro v hv
  have hHB : (((initWitRebuildIn cap k n A hL sL cL).nodeAt dyn i.1).toEvalIn).HB =
      bagFinGraph ((emptyHeapAT n).bag i) ∅ := by
    dsimp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, initWitRebuildIn]
    split_ifs <;> first | rfl | exact absurd i.2 ‹_›
  rw [hHB] at hv
  simp only [bagFinGraph, emptyHeapAT] at hv
  by_cases hn : n = 0
  · simp [hn] at hv
  · simp only [hn, ↓reduceIte, Finset.mem_singleton] at hv
    have : i.1 < n := by have := i.2; wr_omega
    wr_omega

lemma initWitRebuildIn_pre {ws cap k numColors n : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {hL sL cL : List ℕ}
    (hm_cap : max n 1 ≤ cap)
    (hws_wit : cap + cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) +
      cap * dynSwit k A.numStates + 3 * (dynEllAut k + 1) +
      witEvalScrWords (dynEllAut k) + max n 1 + 64 < 2 ^ ws)
    (hws_wit2 : n + dynSwit k A.numStates +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 * A.numStates * A.numStates +
      witEvalScrWords (dynEllAut k) + 64 < 2 ^ ws)
    (hh : hL.length = cap) (hs : sL.length = cap) (hc : cL.length = cap) :
    let ell := dynEllAut k
    TdRebuildPre ws (witAutFamily ell numColors (ColoredGraph.empty numColors n).colorMask A)
      (witStateRepFamily ell n A.numStates)
      (witCtxOk ell n numColors (ColoredGraph.empty numColors n).colorMask A)
      (witExtraPre ell n numColors A ws) (initWitRebuildIn cap k n A hL sL cL) := by
  apply emptyHeapAT_rebuildPre (hornerWitnessAutomatonOf_isSymmetric (dynEllAut k) numColors _ _)
    hm_cap (by wr_omega) ⟨rfl, rfl⟩ (witEvalScrWords_pos _)
    hh hs hc List.length_replicate hws_wit
  intro i dyn
  exact emptyHeapAT_witExtraPre (ws := ws) (cap := cap) (k := k) (numColors := numColors) (n := n)
    A hL sL cL hws_wit2 (dyn := dyn) i

structure InitRebWs (ws cap k numColors Q n : ℕ) : Prop where
  hcl1 : cap + cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) +
    cap * dynScl k + 3 * (dynEllAut k + 1) +
    clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + max n 1 + 64 < 2 ^ ws
  hcl2 : 2 * leanSmallClosureC k * (cap + 1) < 2 ^ ws ∧
    dynScl k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + 64 < 2 ^ ws
  hwit1 : cap + cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) +
    cap * dynSwit k Q + 3 * (dynEllAut k + 1) +
    witEvalScrWords (dynEllAut k) + max n 1 + 64 < 2 ^ ws
  hwit2 : n + dynSwit k Q +
    treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 * Q * Q +
    witEvalScrWords (dynEllAut k) + 64 < 2 ^ ws

lemma initRebWs_of_ops {ws M k numColors Q n cap : ℕ} (hM : 1 ≤ M)
    (hcap_eq : cap = dynCap M k n)
    (hws : dynCap M k n + dynCap M k n * (dynBagCap k * dynBagCap k) +
      dynCap M k n * dynScl k + dynCap M k n * dynSwit k Q +
      3 * dynBagCap k + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
      witEvalScrWords (dynEllAut k) + leanHeightLimitLin M k n +
      2 * leanSmallClosureC k * (dynCap M k n + 1) + n +
      2 ^ numColors + 3 ^ dynBagCap k +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 * Q * Q + Q + 256 < 2 ^ ws) :
    InitRebWs ws cap k numColors Q n := by
  have hm_cap : max n 1 ≤ cap := by
    have h1 := emptyHeapAT_m_lt_shrinkT hM k n
    have h2 := dynShrinkThreshLin_le_dynCap M k n
    wr_omega
  rw [← hcap_eq] at hws
  have hcap_pos : 1 ≤ cap := by wr_omega
  have hScl_le : dynScl k ≤ cap * dynScl k := Nat.le_mul_of_pos_left _ hcap_pos
  have hSwit_le : dynSwit k Q ≤ cap * dynSwit k Q := Nat.le_mul_of_pos_left _ hcap_pos
  have ho : 0 ≤ 2 ^ numColors := Nat.zero_le _
  have hp : 0 ≤ 3 ^ dynBagCap k := Nat.zero_le _
  have ho' : 0 ≤ 3 ^ dynEllAut k := Nat.zero_le _
  have hB : dynBagCap k = dynEllAut k + 1 := rfl
  rw [hB] at hws
  exact ⟨by wr_omega, ⟨by wr_omega, by wr_omega⟩, by wr_omega, by wr_omega⟩

lemma initCl_post_extract {cap k n : ℕ} {hL' sL' cL' stF' : List ℕ}
    (hm_cap : max n 1 ≤ cap)
    (hpost : TdRebuildInv (fun ell => closureAutomaton (leanSmallClosureC k) ell)
      (clStateRowRep (leanSmallClosureC k)) (initClRebuildIn cap k n).cap
      (initClRebuildIn cap k n).ell (initClRebuildIn cap k n).S (initClRebuildIn cap k n).parList
      (initClRebuildIn cap k n).leftList (initClRebuildIn cap k n).rightList
      (initClRebuildIn cap k n).hbOf (initClRebuildIn cap k n).qOf (initClRebuildIn cap k n).dyn0
      (initClRebuildIn cap k n).order (initClRebuildIn cap k n).order.length
      ⟨hL', sL', cL', stF'⟩) :
    hL'.length = cap ∧ sL'.length = cap ∧ cL'.length = cap ∧
    stF'.length = cap * dynScl k ∧
    ∀ v : Fin (max n 1),
      hL'.getD v.1 0 = (emptyHeapAT n).tree.height v ∧
      sL'.getD v.1 0 = (emptyHeapAT n).tree.size v ∧
      cL'.getD v.1 0 = ((emptyHeapAT n).component v).card ∧
      clStateRowRep (leanSmallClosureC k) (dynEllAut k) ((emptyHeapAT n).adhesion v)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
          (closureAutomaton_isSymmetric (leanSmallClosureC k) (dynEllAut k))
          (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
          (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩
          (emptyHeapTree_isBinary n) v)
        (flatRow stF' (dynScl k) v.1) := by
  dsimp only [initClRebuildIn] at hpost
  rw [initRevOrder_len (max n 1)] at hpost
  have h1 := emptyHeapAT_rebuildInv_full hm_cap hpost
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun v => ?_⟩
  have hv := h1.2.2.2.2 v
  refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
  have hq : (initClRebuildIn cap k n).qOf v.1 =
      (closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
        (closureAutomaton_isSymmetric (leanSmallClosureC k) (dynEllAut k))
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩
        (emptyHeapTree_isBinary n) v := by
    dsimp only [initClRebuildIn]; split_ifs <;> first | rfl | exact absurd v.2 ‹_›
  rw [← hq]; exact hv.2.2.2

lemma initWit_post_extract {cap k numColors n : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {hL sL cL hL' sL' cL' stF' : List ℕ}
    (hm_cap : max n 1 ≤ cap)
    (hpost : TdRebuildInv (witAutFamily (dynEllAut k) numColors (ColoredGraph.empty numColors n).colorMask A)
      (witStateRepFamily (dynEllAut k) n A.numStates) (initWitRebuildIn cap k n A hL sL cL).cap
      (initWitRebuildIn cap k n A hL sL cL).ell (initWitRebuildIn cap k n A hL sL cL).S
      (initWitRebuildIn cap k n A hL sL cL).parList (initWitRebuildIn cap k n A hL sL cL).leftList
      (initWitRebuildIn cap k n A hL sL cL).rightList (initWitRebuildIn cap k n A hL sL cL).hbOf
      (initWitRebuildIn cap k n A hL sL cL).qOf (initWitRebuildIn cap k n A hL sL cL).dyn0
      (initWitRebuildIn cap k n A hL sL cL).order (initWitRebuildIn cap k n A hL sL cL).order.length
      ⟨hL', sL', cL', stF'⟩) :
    hL'.length = cap ∧ sL'.length = cap ∧ cL'.length = cap ∧
    stF'.length = cap * dynSwit k A.numStates ∧
    ∀ v : Fin (max n 1),
      hL'.getD v.1 0 = (emptyHeapAT n).tree.height v ∧
      sL'.getD v.1 0 = (emptyHeapAT n).tree.size v ∧
      cL'.getD v.1 0 = ((emptyHeapAT n).component v).card ∧
      witStateRepFamily (dynEllAut k) n A.numStates (dynEllAut k) ((emptyHeapAT n).adhesion v)
        ((witAutFamily (dynEllAut k) numColors (ColoredGraph.empty numColors n).colorMask A (dynEllAut k)).run
          (hornerWitnessAutomatonOf_isSymmetric (dynEllAut k) numColors _ A)
          (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
          (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩
          (emptyHeapTree_isBinary n) v)
        (flatRow stF' (dynSwit k A.numStates) v.1) := by
  dsimp only [initWitRebuildIn] at hpost
  rw [initRevOrder_len (max n 1)] at hpost
  have h1 := emptyHeapAT_rebuildInv_full hm_cap hpost
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun v => ?_⟩
  have hv := h1.2.2.2.2 v
  refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
  have hq : (initWitRebuildIn cap k n A hL sL cL).qOf v.1 =
      (witAutFamily (dynEllAut k) numColors (ColoredGraph.empty numColors n).colorMask A (dynEllAut k)).run
        (hornerWitnessAutomatonOf_isSymmetric (dynEllAut k) numColors _ A)
        (BoundariedTD.ofAnnotatedTD (emptyHeapAT n))
        (BG := ⟨(ColoredGraph.empty 0 n).adj, Finset.range n, ∅, Finset.empty_subset _,
          fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨emptyHeapAT_isAnnotatedTD n, Finset.empty_subset _, rfl⟩
        (emptyHeapTree_isBinary n) v := by
    dsimp only [initWitRebuildIn]; split_ifs <;> first | rfl | exact absurd v.2 ‹_›
  rw [← hq]; exact hv.2.2.2

structure InitRebKeep (ws cap k numColors Q n : ℕ) : Prop where
  hW : InitRebWs ws cap k numColors Q n
  hm_cap : max n 1 ≤ cap


end InitRunRebuilds

end MinorDecomp.Dyn
