module

public import MinorDecomp.Lean.TangleUnbrAlgoPostLayout
import MinorDecomp.Lean.TangleUnbrAlgoStarValid
import MinorDecomp.Wram.FastArithHook

/-!
# Post-star setup, loop-and-clamp run, and `connChipRunFromStar` for Korhonen, Lemma 11.4

This file completes the post-star stage of Korhonen's Lemma 11.4 as three small procedures:

1. **`connChipPostSetup`**: reads `nodeQ`, `edgeQ`, `descTableP`, `fwdTableP`, `reverseP` from
   `cfgP`, initializes the identity edge-label maps `(fwd0P, reverseP)` via `connChipInitLabels`,
   records the initial center `(dstH, fwd0P)` at index `0` of `(descTableP, fwdTableP)`, and
   enqueues all `m` initial edges `(0, 0), …, (0, m - 1)` via `connChipEnqueueEdges`.
2. **`connChipPostRun`**: runs `connChipLoop(cfgP, stateP)`, garbage-collects all loop scratch
   buffers except `sbdAssn starL st'.S`, recovers capacity bounds via
   `sbdAssn_mkSBDLayoutG_caps_le`, and clamps unused `vGlob` entries via
   `connChipClampVGlob(starH, srcVNext)`.
3. **`connChipRunFromStar`**: chains `connChipPostLayout`, `connChipPostSetup`, and
   `connChipPostRun`, returning `nextWorkP`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Stage 2: `connChipPostSetup` -/

/-- Initialize the identity label tables, center table entries, and initial work queue. -/
wram_def connChipPostSetup (initLabP enqEdgesP : ℕ) (dstH, cfgP, m, capE) {
  nodeQ := mem[cfgP + 1]
  edgeQ := mem[cfgP + 2]
  descTableP := mem[cfgP + 4]
  fwdTableP := mem[cfgP + 5]
  reverseP := mem[cfgP + 6]
  fwd0P := reverseP + capE
  z := initLabP(fwd0P, reverseP, m)
  mem[descTableP] := dstH
  mem[fwdTableP] := fwd0P
  z := enqEdgesP(nodeQ, edgeQ, 0, fwd0P, m)
  return 0
}

/-- Input bundle for `connChipPostSetupSpec`. -/
structure ConnChipPostSetupIn where
  G0 : HGraph ℕ ℕ
  L : SBDLayout
  A : ConnChipPostStarAddrs
  kB : ℕ
  dstH : ℕ
  rem : ℕ

/-- Post-setup heap state (excluding `sbdAssn`, `hgAssn copy`, `stateP`, and the remaining tank). -/
def postStarSetupOutBox (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ) (L : SBDLayout)
    (kB dstH : ℕ) : Assn :=
  let C := A.toCfg G0 L kB
  let Q0 := (List.range A.m).map fun e => (0, e)
  let F0 := affList (List.replicate (2 * (A.m + 1)) 0) 1 0 1 0 A.m
  let R0 := affList (List.replicate A.capE 0) 1 0 1 0 A.m
  Assn.list C.cfgP C.cfgList *
  Assn.queue C.nodeQ C.qCap 0 (Q0.map Prod.fst) *
  Assn.queue C.edgeQ C.qCap 0 (Q0.map Prod.snd) *
  (C.outPairP ↦ 0) * (C.outPairP + 1 ↦ 0) *
  Assn.list C.descTableP ((List.replicate A.capN 0).set 0 dstH) *
  Assn.list C.fwdTableP ((List.replicate A.capN 0).set 0 A.fwd0P) *
  Assn.list C.reverseP R0 *
  Assn.list A.fwd0P F0 *
  postStarTailAssn C A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize

def connChipPostSetupSpec (w : ℕ) : Spec ConnChipPostSetupIn where
  pre := fun I args =>
    let A := I.A
    let C := A.toCfg I.G0 I.L I.kB
    ⌜args = [I.dstH, A.cfgP, A.m, A.capE] ∧
      A.WordBounds w ∧ 1 ≤ A.m ∧ 0 < A.capN ∧ A.m ≤ A.capE ∧ A.m ≤ A.qCap ∧ 1 < 2 ^ w⌝ *
    Assn.list C.cfgP C.cfgList *
    Assn.queue C.nodeQ C.qCap 0 [] *
    Assn.queue C.edgeQ C.qCap 0 [] *
    postStarRestBox A I.G0 I.L I.kB I.rem
  post := fun I args res =>
    let A := I.A
    ⌜args = [I.dstH, A.cfgP, A.m, A.capE] ∧ res = 0⌝ *
    postStarSetupOutBox A I.G0 I.L I.kB I.dstH *
    Assn.tank A.nextWorkP I.rem

private lemma postStarRestBox_unfold (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ)
    (L : SBDLayout) (kB rem : ℕ) :
    postStarRestBox A G0 L kB rem =
      (A.outPairP ↦ 0) * (A.outPairP + 1 ↦ 0) *
      Assn.list A.descTableP (List.replicate A.capN 0) *
      Assn.list A.fwdTableP (List.replicate A.capN 0) *
      Assn.list A.reverseP (List.replicate A.capE 0) *
      Assn.list A.fwd0P (List.replicate (2 * (A.m + 1)) 0) *
      postStarTailAssn (A.toCfg G0 L kB) A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize *
      Assn.tank A.nextWorkP rem := rfl

private lemma postStarSetupOutBox_fold (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ)
    (L : SBDLayout) (kB dstH : ℕ) :
    let C := A.toCfg G0 L kB
    let Q0 := (List.range A.m).map fun e => (0, e)
    let F0 := affList (List.replicate (2 * (A.m + 1)) 0) 1 0 1 0 A.m
    let R0 := affList (List.replicate A.capE 0) 1 0 1 0 A.m
    Assn.list A.cfgP C.cfgList *
    Assn.queue A.nodeQ A.qCap 0 (Q0.map Prod.fst) *
    Assn.queue A.edgeQ A.qCap 0 (Q0.map Prod.snd) *
    (A.outPairP ↦ 0) * (A.outPairP + 1 ↦ 0) *
    Assn.list A.descTableP ((List.replicate A.capN 0).set 0 dstH) *
    Assn.list A.fwdTableP ((List.replicate A.capN 0).set 0 A.fwd0P) *
    Assn.list A.reverseP R0 *
    Assn.list A.fwd0P F0 *
    postStarTailAssn C A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize =
    postStarSetupOutBox A G0 L kB dstH := rfl

theorem connChipPostSetup_meets {w : ℕ} {prog : Program} {f initLabP enqEdgesP : ℕ}
    (hp : prog.procs[f]? = some (connChipPostSetup initLabP enqEdgesP))
    (hinitLab : Meets w prog initLabP ((connChipInitLabelsSpec w).withCost fun x _ => 70 * x.2.2 + 100))
    (henq : Meets w prog enqEdgesP ((connChipEnqueueEdgesSpec w).withCost fun x _ =>
      110 * x.2.2.2.2.length + 30)) :
    Meets w prog f ((connChipPostSetupSpec w).withCost fun I _ => 180 * I.A.m + 220) := by
  sep_enter ⟨G0, L, A, kB, dstH, rem⟩ with hWB hm hCapN hCapE hQCap hw1
  let C := A.toCfg G0 L kB
  have hCfgLen : C.cfgList.length = 25 := rfl
  have hCfgW : A.cfgP + C.cfgList.length < 2 ^ w := hWB.hState
  have hFwd0W : A.reverseP + A.capE < 2 ^ w := hWB.hFwd0
  have hFwd0LenW : A.fwd0P + (List.replicate (2 * (A.m + 1)) 0).length < 2 ^ w := by
    rw [List.length_replicate]; exact hWB.hEm
  have hRevLenW : A.reverseP + (List.replicate A.capE 0).length < 2 ^ w := by
    rw [List.length_replicate]; exact hWB.hFwd0
  have hDescW : A.descTableP + A.capN < 2 ^ w := hWB.hFwdT
  have hFwdTW : A.fwdTableP + A.capN < 2 ^ w := hWB.hRev
  have hQCapW : A.qCap + 2 < 2 ^ w := hWB.hQCap
  have hNodeQW : A.nodeQ + (A.qCap + 2) < 2 ^ w := hWB.hEdgeQ
  have hEdgeQW : A.edgeQ + (A.qCap + 2) < 2 ^ w := hWB.hOutPair
  have hFwd0mW : A.fwd0P + (List.range A.m).length < 2 ^ w := by
    rw [List.length_range]; have := hWB.hEm; unfold ConnChipPostStarAddrs.emP at this; wr_omega
  clear hWB
  sep_apply (show Assn.list (A.toCfg G0 L kB).cfgP (A.toCfg G0 L kB).cfgList = Assn.list A.cfgP C.cfgList from rfl)
  sep_apply postStarRestBox_unfold A G0 L kB rem
  -- Read `nodeQ`, `edgeQ`, `descTableP`, `fwdTableP`, `reverseP` from `cfgP` and compute `fwd0P`.
  sep_step; change nodeQ = A.nodeQ at hnodeQ; rcases hnodeQ with rfl
  sep_step; change edgeQ = A.edgeQ at hedgeQ; rcases hedgeQ with rfl
  sep_step; change descTableP = A.descTableP at hdescTableP; rcases hdescTableP with rfl
  sep_step; change fwdTableP = A.fwdTableP at hfwdTableP; rcases hfwdTableP with rfl
  sep_step; change reverseP = A.reverseP at hreverseP; rcases hreverseP with rfl
  sep_step; change fwd0P = A.fwd0P at hfwd0P; rcases hfwd0P with rfl
  -- Call `initLabP(fwd0P, reverseP, m)` + write `descTable[0]`, `fwdTable[0]`.
  sep_step from (List.replicate (2 * (A.m + 1)) 0, List.replicate A.capE 0, A.m)
  sep_step -- mem[descTableP] := dstH
  sep_step -- mem[fwdTableP] := fwd0P
  -- Split `F0` into its `m`-prefix (`List.range m`) and suffix for `enqEdgesP`.
  let F0 := affList (List.replicate (2 * (A.m + 1)) 0) 1 0 1 0 A.m
  have hF0_take : F0.take A.m = List.range A.m := affList_identity_take A.m (2 * (A.m + 1)) (by wr_omega)
  have hF0_split : Assn.list A.fwd0P F0 =
      Assn.list A.fwd0P (List.range A.m) * Assn.list (A.fwd0P + A.m) (F0.drop A.m) := by
    conv_lhs => rw [← List.take_append_drop A.m F0, hF0_take]
    rw [Assn.list_append, List.length_range]
  sep_apply hF0_split
  sep_apply (show Assn.queue (A.toCfg G0 L kB).nodeQ (A.toCfg G0 L kB).qCap 0 [] =
      Assn.queue A.nodeQ A.qCap 0 (([] : List (ℕ × ℕ)).map Prod.fst) from rfl)
  sep_apply (show Assn.queue (A.toCfg G0 L kB).edgeQ (A.toCfg G0 L kB).qCap 0 [] =
      Assn.queue A.edgeQ A.qCap 0 (([] : List (ℕ × ℕ)).map Prod.snd) from rfl)
  sep_step from (A.qCap, 0, ([] : List (ℕ × ℕ)), 0, List.range A.m)
  sep_apply hF0_split.symm
  sep_apply postStarSetupOutBox_fold A G0 L kB dstH
  sep_run

/-! ## Stage 3: `connChipPostRun` -/

/-- Run `connChipLoop(cfgP, stateP)` and then `connChipClampVGlob(starH, srcVNext)`. -/
wram_def connChipPostRun (loopP clampP : ℕ) (starH, cfgP, stateP, srcVNext) {
  z := loopP(cfgP, stateP)
  z := clampP(starH, srcVNext)
  return 0
}

/-- Input bundle for `connChipPostRunSpec`. -/
structure ConnChipPostRunIn where
  G : HGraph ℕ ℕ
  S_src : SBDState
  t : ℕ
  C : ConnChipCfg
  st0 : ConnChipLoopState
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  gmP : ℕ

def connChipPostRunCost (I : ConnChipPostRunIn) : ℕ :=
  connChipLoopCost I.C I.st0 + 45 * I.capV + 120

def connChipPostRunSpec (w : ℕ) : Spec ConnChipPostRunIn where
  pre := fun I args =>
    let starL := mkSBDLayoutG I.C.L.descP I.capN I.capTE I.capA I.capV I.capE I.capI I.gmP
    ⌜args = [I.C.L.descP, I.C.cfgP, I.C.stateP, I.S_src.vNext] ∧
      I.C.L = starL ∧
      I.C.G0 = I.S_src.torsoHGraph I.t ∧
      I.S_src.ValidAdh I.G ∧
      (∃ (ht_cap : I.t < I.S_src.capN) (ht_act : I.S_src.nActive.getD I.t 0 = 1),
        2 ≤ I.S_src.activeTree.degree ⟨I.t, ht_cap, ht_act⟩) ∧
      (I.S_src.torsoHGraph I.t).rank ≤ I.C.r ∧
      I.C.StaticOk w ∧ I.C.Inv w I.st0⌝ *
    I.C.stateAssn I.st0
  post := fun I args res => ⨆ (S' : SBDState),
    let starL := mkSBDLayoutG I.C.L.descP I.capN I.capTE I.capA I.capV I.capE I.capI I.gmP
    ⌜args = [I.C.L.descP, I.C.cfgP, I.C.stateP, I.S_src.vNext] ∧ res = 0 ∧
      (∃ (hVA' : S'.ValidAdh (I.S_src.torsoHGraph I.t)),
        (∀ u : S'.ActiveNode, 2 ≤ S'.activeTree.degree u →
          (hVA'.1.toSBD.torso u).IsTangleUnbreakable (I.C.kB + 1)) ∧
        S'.AllIntSepDWL (I.S_src.torsoHGraph I.t) hVA'.1 (max I.C.kB I.C.r) ∧
        hVA'.1.toSBD.adhSize ≤ max I.C.kB I.C.r) ∧
      (∀ i < S'.vNext, S'.vGlob.getD i 0 < I.S_src.vNext) ∧
      S'.nodeNext ≤ 2 * I.C.m + 1 ∧
      S'.teNext ≤ 2 * I.C.m + 1 ∧
      S'.vNext ≤ I.capV ∧
      S'.adhNext ≤ I.capA ∧
      S'.hg.edgeNext ≤ I.capE ∧
      S'.hg.incNext ≤ I.capI ∧
      starL.AddrsOk S' w ∧
      S'.capVG = I.C.capVG0⌝ *
    sbdAssn starL S'

private lemma postRun_pure_eq_one {p : Prop} (h : p) : (⌜p⌝ : Assn) = 1 := by
  rw [eq_true h, Assn.pure_true]

theorem connChipPostRun_meets {w : ℕ} {prog : Program} {f loopP clampP : ℕ}
    (hp : prog.procs[f]? = some (connChipPostRun loopP clampP))
    (hloop : Meets w prog loopP ((connChipLoopSpec w).withCost fun x _ => connChipLoopCost x.1 x.2))
    (hclamp : Meets w prog clampP ((connChipClampVGlobSpec w).withCost fun x _ => 45 * x.2.1.vNext + 80)) :
    Meets w prog f ((connChipPostRunSpec w).withCost fun I _ => connChipPostRunCost I) := by
  sep_enter I with hL_eq hG0_eq hVA_src ht_ex hG0_rank hStatic hInv0
  obtain ⟨ht_cap, ht_act, ht_deg⟩ := ht_ex
  have hw1 : 1 < 2 ^ w := by have := hStatic.h17; wr_omega
  -- Step 1: Call `loopP(cfgP, stateP)` and garbage-collect all non-SBD loop state.
  sep_step from (I.C, I.st0) with hInv' hQempty
  sep_apply stateAssn_gc_to_sbd I.C st'
  -- Step 2: Recover capacity bounds from `sbdAssn starL st'.S` and call `clampP(starH, srcVNext)`.
  let starL := mkSBDLayoutG I.C.L.descP I.capN I.capTE I.capA I.capV I.capE I.capI I.gmP
  have hSV' : st'.S.StructValid := hInv'.hVA.1.toStructValid
  have hAd' : starL.AddrsOk st'.S w := by
    dsimp only [starL]; rw [← hL_eq]; exact hInv'.hAddrsS
  sep_apply (congrArg (fun L => sbdAssn L st'.S) hL_eq)
  sep_apply sbdAssn_mkSBDLayoutG_caps_le hSV'
  sep_step from (starL, st'.S, I.S_src.vNext)
  -- Step 3: Derive all Lemma 11.4 postconditions + size bounds.
  have hVertsLt : ∀ v ∈ (I.S_src.torsoHGraph I.t).verts, v < I.S_src.vNext := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    have heT : e ∈ I.S_src.torsoEdgeSet I.t := he
    rw [SBDState.torsoHGraph_inc_of_mem heT] at hve
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heT)
    have hE := (hVA_src.1.arena_edge_of_half ⟨I.t, ht_cap, ht_act⟩ ht_deg h hh).1
    exact (hVA_src.1.arena_verts_lt _ hE v hve).1
  have hLoopPost := connChipLoop_post_lemma_11_4 hInv' hQempty (hG0_eq ▸ hG0_rank)
  have hVA_t : st'.S.ValidAdh (I.S_src.torsoHGraph I.t) := hG0_eq ▸ hInv'.hVA
  have hClamp := sbdClampVGlobState_props hVA_t hAd' hVertsLt
  let Sfin := sbdClampVGlobState st'.S I.S_src.vNext
  have hPostAll := hClamp.2.2.2.2 hClamp.1
  have hLoopPost' :
      (∀ x : st'.S.ActiveNode, 2 ≤ st'.S.activeTree.degree x →
        (hVA_t.1.toSBD.torso x).IsTangleUnbreakable (I.C.kB + 1)) ∧
      st'.S.AllIntSepDWL (I.S_src.torsoHGraph I.t) hVA_t.1 (max I.C.kB I.C.r) ∧
      hVA_t.1.toSBD.adhSize ≤ max I.C.kB I.C.r := by
    have key : ∀ {G1 G2 : HGraph ℕ ℕ} (hEq : G1 = G2) (h1 : st'.S.ValidAdh G1) (h2 : st'.S.ValidAdh G2),
        ((∀ x : st'.S.ActiveNode, 2 ≤ st'.S.activeTree.degree x →
            (h1.1.toSBD.torso x).IsTangleUnbreakable (I.C.kB + 1)) ∧
          st'.S.AllIntSepDWL G1 h1.1 (max I.C.kB I.C.r) ∧
          h1.1.toSBD.adhSize ≤ max I.C.kB I.C.r) →
        ((∀ x : st'.S.ActiveNode, 2 ≤ st'.S.activeTree.degree x →
            (h2.1.toSBD.torso x).IsTangleUnbreakable (I.C.kB + 1)) ∧
          st'.S.AllIntSepDWL G2 h2.1 (max I.C.kB I.C.r) ∧
          h2.1.toSBD.adhSize ≤ max I.C.kB I.C.r) := by
      intro G1 G2 hEq h1 h2 h; subst hEq; exact h
    exact key hG0_eq hInv'.hVA hVA_t hLoopPost
  have hFinStruct :
      (∃ (hVA' : Sfin.ValidAdh (I.S_src.torsoHGraph I.t)),
        (∀ u : Sfin.ActiveNode, 2 ≤ Sfin.activeTree.degree u →
          (hVA'.1.toSBD.torso u).IsTangleUnbreakable (I.C.kB + 1)) ∧
        Sfin.AllIntSepDWL (I.S_src.torsoHGraph I.t) hVA'.1 (max I.C.kB I.C.r) ∧
        hVA'.1.toSBD.adhSize ≤ max I.C.kB I.C.r) :=
    ⟨hClamp.1, hPostAll.2.2 (I.C.kB + 1) hLoopPost'.1, hPostAll.1 (max I.C.kB I.C.r) hLoopPost'.2.1,
      hPostAll.2.1.trans_le hLoopPost'.2.2⟩
  have hNodeFin : Sfin.nodeNext ≤ 2 * I.C.m + 1 := by
    have h1 : Sfin.nodeNext = st'.S.nodeNext := by unfold Sfin sbdClampVGlobState; split_ifs <;> rfl
    rw [h1, hInv'.hSplits_eq]; have := hInv'.hSplits_le; wr_omega
  have hTeFin : Sfin.teNext ≤ 2 * I.C.m + 1 := by
    have h1 : Sfin.teNext = st'.S.teNext := by unfold Sfin sbdClampVGlobState; split_ifs <;> rfl
    rw [h1, hInv'.hTe_eq]; have := hInv'.hSplits_le; wr_omega
  have hVNextFin : Sfin.vNext ≤ I.capV := by
    have h1 : Sfin.vNext ≤ st'.S.vNext := hClamp.2.2.2.1
    have h2 := hSV'.vNext_le; wr_omega
  have hAdhFin : Sfin.adhNext ≤ I.capA := by
    have h1 : Sfin.adhNext = st'.S.adhNext := by unfold Sfin sbdClampVGlobState; split_ifs <;> rfl
    have h2 := hSV'.adhNext_le; wr_omega
  have hEdgeFin : Sfin.hg.edgeNext ≤ I.capE := by
    have h1 : Sfin.hg.edgeNext = st'.S.hg.edgeNext := by unfold Sfin sbdClampVGlobState; split_ifs <;> rfl
    have h2 := hSV'.hg_valid.edgeNext_le; wr_omega
  have hIncFin : Sfin.hg.incNext ≤ I.capI := by
    have h1 : Sfin.hg.incNext = st'.S.hg.incNext := by unfold Sfin sbdClampVGlobState; split_ifs <;> rfl
    have h2 := hSV'.hg_valid.incNext_le; wr_omega
  have hSt'_vNext_le : st'.S.vNext ≤ I.capV := by have := hSV'.vNext_le; wr_omega
  have hCapVGFin : Sfin.capVG = I.C.capVG0 := by
    have h1 : Sfin.capVG = st'.S.capVG := by unfold Sfin sbdClampVGlobState; split_ifs <;> rfl
    rw [h1, hInv'.hCapVG]
  refine SE.ret (EvalsTo.const (show 0 < 2 ^ w by wr_omega)) rfl rfl ?_
  dsimp only [Spec.withCost, connChipPostRunSpec, Expr.size, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of Sfin le_rfl) le_rfl)
  rw [postRun_pure_eq_one ⟨rfl, rfl, hFinStruct, hClamp.2.2.1,
    hNodeFin, hTeFin, hVNextFin, hAdhFin, hEdgeFin, hIncFin, hClamp.2.1, hCapVGFin⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  have hCred : ($ ((connChipPostRunCost I : ℤ) - ↑(connChipLoopCost I.C I.st0) - 4 -
      ↑(45 * st'.S.vNext + 80) - 4 - ↑(1 + 1))) ≤ Assn.gc := by
    apply Assn.credits_le_gc
    unfold connChipPostRunCost; push_cast; wr_omega
  calc ($ _) * sbdAssn starL Sfin
      = sbdAssn starL Sfin * ($ _) := mul_comm _ _
    _ ≤ sbdAssn starL Sfin * Assn.gc := Assn.mul_le_mul_of_le le_rfl hCred

/-! ## Combined post-star runner: `connChipRunFromStar` -/

/-- Run layout, setup, and loop-plus-clamp starting from the copied torso and initial star,
returning `nextWorkP`. -/
wram_def connChipRunFromStar (layoutP setupP runP : ℕ)
    (dstH, starH, curP, geomP, m, s, kB, r, capN, capE, srcVNext) {
  nextWorkP := layoutP(starH, curP, geomP, m, s, kB, r, capN, capE)
  z := setupP(dstH, curP, m, capE)
  z := runP(starH, curP, curP + 25, srcVNext)
  return nextWorkP
}

/-- Input bundle for `connChipRunFromStarSpec`. -/
structure ConnChipRunFromStarIn where
  G : HGraph ℕ ℕ
  S_src : SBDState
  t : ℕ
  x : ConnChipPrepareStarIn
  copy : HGState
  vs : List ℕ
  bd : List ℕ
  n : ℕ
  dstH : ℕ
  starH : ℕ
  q : ConnChipStarLoopState
  s : ℕ
  kB : ℕ
  r : ℕ
  rem : ℕ

/-- Bundled precondition for `connChipRunFromStarSpec`. -/
structure ConnChipRunFromStarOk (w : ℕ) (I : ConnChipRunFromStarIn) (curP geomP : ℕ) : Prop where
  hVA_src : I.S_src.ValidAdh I.G
  ht_cap : I.t < I.S_src.capN
  ht_act : I.S_src.nActive.getD I.t 0 = 1
  ht_deg : 2 ≤ I.S_src.activeTree.degree ⟨I.t, ht_cap, ht_act⟩
  hks : I.kB + 1 ≤ I.s
  hkB_le_r : I.kB ≤ I.r
  hm3 : 3 ≤ I.x.prep.init.C.length
  hG0_edges : (I.S_src.torsoHGraph I.t).edges.card = I.x.prep.init.C.length
  hG0_rank : (I.S_src.torsoHGraph I.t).rank ≤ I.r
  hVA0 : ((I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q).ValidAdh (I.S_src.torsoHGraph I.t)
  hStarData : connChipStarSemanticData (I.S_src.torsoHGraph I.t)
    (I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH)
  hLoopInv : ConnChipStarLoopInv (I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).prepared I.q
  hqi : I.q.i = I.x.prep.init.C.length
  hCopyV : I.copy.Valid
  hCopyUnbr : I.copy.toHGraph.IsUnbreakable I.s (I.kB + 1)
  hCopyRank : I.copy.toHGraph.rank ≤ I.r
  hCopyCapV : I.copy.capV = I.n
  hCopyCapE : I.copy.capE = 2 * (I.x.prep.init.C.length + 1)
  hCopyCapI : I.copy.capI = 1 + 2 * I.r * (I.x.prep.init.C.length + 1)
  hCopyEdgeNext : I.copy.edgeNext = I.x.prep.init.C.length + 1
  hCopyIncNext : I.copy.incNext ≤ 1 + I.r * (I.x.prep.init.C.length + 1)
  hCopyAddrs : (mkHGLayout I.dstH I.copy.capV I.copy.capE I.copy.capI).FullAddrs w I.copy
  hStarAddrs : (mkSBDLayoutG I.starH I.x.capN I.x.capTE I.x.capA I.x.capV I.x.capE I.x.capI I.x.gmP).AddrsOk
    ((I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q) w
  hCaps :
    let m := I.x.prep.init.C.length
    let T := 3 * (I.s + 1) ^ I.r
    I.x.capN = 2 * m + 1 ∧
    I.x.capTE = 2 * m + 2 ∧
    1 + I.copy.toHGraph.size + m * (T * I.r) ≤ I.x.capA ∧
    I.n + m * (2 * T * I.r) ≤ I.x.capV ∧
    m + 1 + m * (T + 2) ≤ I.x.capE ∧
    1 + I.copy.toHGraph.size + m * (3 * T * I.r) ≤ I.x.capI
  hFits :
    let m := I.x.prep.init.C.length
    let T := 3 * (I.s + 1) ^ I.r
    I.x.capN + 2 < 2 ^ w ∧ 2 * (I.x.capTE + 1) < 2 ^ w ∧
    I.x.capA + 2 < 2 ^ w ∧ I.x.capV + 2 < 2 ^ w ∧
    I.copy.toHGraph.size + m * (3 * T * I.r) + 2 < 2 ^ w ∧
    (I.r + 1) * (m + 1) + T * I.r + 2 < 2 ^ w ∧
    1 + 2 * I.r * (T + 1) + 2 < 2 ^ w ∧
    T + 2 * (T * I.r) + 2 < 2 ^ w ∧
    17 < 2 ^ w
  hGeomAddr : geomP + 5 < 2 ^ w
  hTankAddr : curP + connChipPostStarSpace I.s I.kB I.r I.x.prep.init.C.length I.x.capN I.x.capE + 2 < 2 ^ w

/-- Upper bound on the step cost of `connChipRunFromStar`. -/
def connChipRunFromStarCost (s kB r m capV : ℕ) : ℕ :=
  let T := 3 * (s + 1) ^ r
  ((T + 4) * m + 1) *
    (connChipSeedCostBound s kB r + 4000 * (T * (r + 1) + 1) + 7000 + 1200 + 25) +
  200 * m + 45 * capV + 950

def connChipRunFromStarSpec (w : ℕ) : Spec ConnChipRunFromStarIn where
  pre := fun I args => ⨆ (curP : ℕ) (geomP : ℕ),
    let m := I.x.prep.init.C.length
    let copyL := mkHGLayout I.dstH I.copy.capV I.copy.capE I.copy.capI
    let starL := mkSBDLayoutG I.starH I.x.capN I.x.capTE I.x.capA I.x.capV I.x.capE I.x.capI I.x.gmP
    let S0 := (I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q
    let postSp := connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE
    ⌜args = [I.dstH, I.starH, curP, geomP, m, I.s, I.kB, I.r, I.x.capN, I.x.capE, I.S_src.vNext] ∧
      ConnChipRunFromStarOk w I curP geomP⌝ *
    hgAssn copyL I.copy *
    sbdAssn starL S0 *
    (geomP ↦ 3 * (I.s + 1) ^ I.r) *
    (geomP + 1 ↦ connChipSeedSlotWidth I.s I.kB I.r) *
    (geomP + 2 ↦ connChipSeedOutLen I.s I.kB I.r) *
    (geomP + 3 ↦ connChipSeedWorkW I.s I.kB I.r) *
    (geomP + 4 ↦ connChipSeedStride I.s I.kB I.r) *
    Assn.tank curP (postSp + I.rem)
  post := fun I args res => ⨆ (curP : ℕ) (geomP : ℕ) (S' : SBDState),
    let m := I.x.prep.init.C.length
    let starL := mkSBDLayoutG I.starH I.x.capN I.x.capTE I.x.capA I.x.capV I.x.capE I.x.capI I.x.gmP
    let postSp := connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE
    ⌜args = [I.dstH, I.starH, curP, geomP, m, I.s, I.kB, I.r, I.x.capN, I.x.capE, I.S_src.vNext] ∧
      res = curP + postSp ∧
      (∃ (hVA' : S'.ValidAdh (I.S_src.torsoHGraph I.t)),
        (∀ u : S'.ActiveNode, 2 ≤ S'.activeTree.degree u →
          (hVA'.1.toSBD.torso u).IsTangleUnbreakable (I.kB + 1)) ∧
        S'.AllIntSepDWL (I.S_src.torsoHGraph I.t) hVA'.1 (max I.kB I.r) ∧
        hVA'.1.toSBD.adhSize ≤ max I.kB I.r) ∧
      (∀ i < S'.vNext, S'.vGlob.getD i 0 < I.S_src.vNext) ∧
      S'.nodeNext ≤ 2 * m + 1 ∧
      S'.teNext ≤ 2 * m + 1 ∧
      S'.vNext ≤ I.x.capV ∧
      S'.adhNext ≤ I.x.capA ∧
      S'.hg.edgeNext ≤ I.x.capE ∧
      S'.hg.incNext ≤ I.x.capI ∧
      starL.AddrsOk S' w ∧
      S'.capVG = I.x.capVG⌝ *
    sbdAssn starL S' *
    Assn.tank (curP + postSp) I.rem

/-- Construct the initial loop state `st0` from `I` and `A`. -/
def ConnChipRunFromStarIn.initState (I : ConnChipRunFromStarIn) (A : ConnChipPostStarAddrs) :
    ConnChipLoopState :=
  let m := I.x.prep.init.C.length
  let copyL := mkHGLayout I.dstH I.copy.capV I.copy.capE I.copy.capI
  let S0 := (I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q
  let F0 := affList (List.replicate (2 * (m + 1)) 0) 1 0 1 0 m
  let R0 := affList (List.replicate I.x.capE 0) 1 0 1 0 m
  let E0 : ConnChipLocalEntry :=
    { L := copyL, S := I.copy, fwdP := A.fwd0P, F := F0,
      vm := fun v => S0.vGlob.getD v 0, allocated := m + 1, done := 0 }
  { S := S0, qHd := 0, Q := (List.range m).map fun e => (0, e), splitsDone := 0,
    descTable := (List.replicate I.x.capN 0).set 0 I.dstH,
    fwdTable := (List.replicate I.x.capN 0).set 0 A.fwd0P,
    reverse := R0, locals := fun _ => E0,
    seedPtr := A.seedPtr, seedRem := A.seedSize,
    localPtr := A.localPtr, localRem := A.localSize,
    fwdPtr := A.fwdPtr, fwdRem := A.fwdSize,
    outPair0 := 0, outPair1 := 0, seedOut0 := 0, seedOut1 := 0,
    cArBuf := List.replicate (3 * (I.s + 1) ^ I.r) 0,
    vOut := List.replicate (3 * (I.s + 1) ^ I.r * I.r) 0,
    bdOut := List.replicate (3 * (I.s + 1) ^ I.r * I.r) 0,
    gBdOut := List.replicate (3 * (I.s + 1) ^ I.r * I.r) 0,
    touched := List.replicate (2 * (3 * (I.s + 1) ^ I.r) * I.r) 0,
    mapOut := List.replicate (3 * (I.s + 1) ^ I.r) 0,
    sh0 := 0, sh1 := 0, sh2 := 0, sh3 := 0, sh4 := 0, sh5 := 0 }

/-- Assemble `C.stateAssn st0` from `postStarSetupOutBox` and the initial star/copy stores. -/
private lemma assemble_setup_stateAssn (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ)
    (L : SBDLayout) (kB dstH : ℕ) (copyL : HGLayout) (copy : HGState) (st0 : ConnChipLoopState)
    (hReg : hgAssn copyL copy *
        Assn.list A.fwd0P (affList (List.replicate (2 * (A.m + 1)) 0) 1 0 1 0 A.m) =
      connChipRegistryAssn st0.S st0.locals st0.S.nodeNext)
    (hQ : st0.Q = (List.range A.m).map fun e => (0, e))
    (hHd : st0.qHd = 0)
    (hDT : st0.descTable = (List.replicate A.capN 0).set 0 dstH)
    (hFT : st0.fwdTable = (List.replicate A.capN 0).set 0 A.fwd0P)
    (hRev : st0.reverse = affList (List.replicate A.capE 0) 1 0 1 0 A.m)
    (hS : st0.seedPtr = A.seedPtr ∧ st0.seedRem = A.seedSize ∧
      st0.localPtr = A.localPtr ∧ st0.localRem = A.localSize ∧
      st0.fwdPtr = A.fwdPtr ∧ st0.fwdRem = A.fwdSize)
    (hZ : st0.outPair0 = 0 ∧ st0.outPair1 = 0 ∧ st0.seedOut0 = 0 ∧ st0.seedOut1 = 0 ∧
      st0.sh0 = 0 ∧ st0.sh1 = 0 ∧ st0.sh2 = 0 ∧ st0.sh3 = 0 ∧ st0.sh4 = 0 ∧ st0.sh5 = 0)
    (hBufs : let C := A.toCfg G0 L kB
      st0.cArBuf = List.replicate C.T 0 ∧ st0.vOut = List.replicate (C.T * C.r) 0 ∧
      st0.bdOut = List.replicate (C.T * C.r) 0 ∧ st0.gBdOut = List.replicate (C.T * C.r) 0 ∧
      st0.touched = List.replicate (2 * C.T * C.r) 0 ∧ st0.mapOut = List.replicate C.T 0) :
    let C := A.toCfg G0 L kB
    hgAssn copyL copy * sbdAssn L st0.S *
      Assn.list C.stateP [A.seedPtr, A.localPtr, A.fwdPtr] *
      postStarSetupOutBox A G0 L kB dstH =
    C.stateAssn st0 := by
  intro C
  rcases hS with ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩
  rcases hZ with ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10⟩
  rcases hBufs with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
  let pCfg := Assn.list C.cfgP C.cfgList
  let pSt := Assn.list C.stateP [A.seedPtr, A.localPtr, A.fwdPtr]
  let pQ := Assn.queue C.nodeQ C.qCap 0 (((List.range A.m).map fun e => (0, e)).map Prod.fst) *
    Assn.queue C.edgeQ C.qCap 0 (((List.range A.m).map fun e => (0, e)).map Prod.snd) *
    (C.outPairP ↦ 0) * (C.outPairP + 1 ↦ 0) *
    Assn.list C.descTableP ((List.replicate A.capN 0).set 0 dstH) *
    Assn.list C.fwdTableP ((List.replicate A.capN 0).set 0 A.fwd0P) *
    Assn.list C.reverseP (affList (List.replicate A.capE 0) 1 0 1 0 A.m)
  let pTail := postStarTailAssn C A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize
  have hL : hgAssn copyL copy * sbdAssn L st0.S * pSt * postStarSetupOutBox A G0 L kB dstH =
      pCfg * pSt * sbdAssn L st0.S * pQ *
        (hgAssn copyL copy * Assn.list A.fwd0P (affList (List.replicate (2 * (A.m + 1)) 0) 1 0 1 0 A.m)) *
        pTail := by
    unfold postStarSetupOutBox
    dsimp only [pCfg, pSt, pQ, pTail]
    ac_rfl
  have hR : C.stateAssn st0 =
      pCfg * pSt * sbdAssn L st0.S * pQ *
        connChipRegistryAssn st0.S st0.locals st0.S.nodeNext * pTail := by
    unfold ConnChipCfg.stateAssn
    rw [hQ, hHd, hDT, hFT, hRev, hs1, hs2, hs3, hs4, hs5, hs6,
      hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hb1, hb2, hb3, hb4, hb5, hb6]
    change _ = pCfg * pSt * sbdAssn C.L st0.S * pQ *
      connChipRegistryAssn st0.S st0.locals st0.S.nodeNext * pTail
    unfold pCfg pSt pQ pTail postStarTailAssn
    simp only [mul_assoc]
    rfl
  rw [hL, hR, hReg]

/-- Pure helper (part 1): verify `A.WordBounds`, `C.StaticOk`, `C.Inv w st0`, and `connChipLoopCost`
outside `sep_*`. -/
private lemma initState_inv_ready {w : ℕ} {I : ConnChipRunFromStarIn} {curP geomP : ℕ}
    (hOk : ConnChipRunFromStarOk w I curP geomP) :
    let m := I.x.prep.init.C.length
    let A := ConnChipPostStarAddrs.mkStd curP m I.s I.kB I.r I.x.capN I.x.capE I.x.capVG
    let starL := mkSBDLayoutG I.starH I.x.capN I.x.capTE I.x.capA I.x.capV I.x.capE I.x.capI I.x.gmP
    let C := A.toCfg (I.S_src.torsoHGraph I.t) starL I.kB
    let st0 := I.initState A
    A.WordBounds w ∧
    C.StaticOk w ∧
    C.Inv w st0 ∧
    connChipLoopCost C st0 ≤
      ((A.T + 4) * m + 1) *
        (connChipSeedCostBound I.s I.kB I.r + 4000 * (A.T * (I.r + 1) + 1) + 7000 + 1200 + 25) + 25 := by
  intro m A starL C st0
  have hm3 : 3 ≤ m := hOk.hm3
  have hT_pos : 3 ≤ A.T := by
    change 3 ≤ 3 * (I.s + 1) ^ I.r
    have := Nat.one_le_pow I.r (I.s + 1) (by wr_omega); wr_omega
  have hNextEq : A.nextWorkP = curP + connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE :=
    A.nextWorkP_eq I.kB rfl rfl
  have hWB : A.WordBounds w :=
    A.wordBounds_of_nextWorkP (show 1 ≤ A.m by change 1 ≤ m; wr_omega)
      (ConnChipPostStarAddrs.stride_pos I.s I.kB I.r)
      (by rw [hNextEq]; exact hOk.hTankAddr)
  have hStatic : C.StaticOk w :=
    A.staticOk_of_wordBounds (I.S_src.torsoHGraph I.t) starL I.kB w rfl rfl hWB hm3
      hOk.hG0_edges hOk.hks hOk.hkB_le_r hOk.hFits.2.2.2.2.2.2.1
      hOk.hFits.2.2.2.2.2.2.2.1 hOk.hFits.2.2.2.2.2.1 hOk.hFits.2.2.2.2.2.2.2.2
  have hInv0 : C.Inv w st0 := by
    refine connChipInitState_inv (G := I.G) (S_src := I.S_src)
      hOk.hVA_src (tN := ⟨I.t, hOk.ht_cap, hOk.ht_act⟩) hOk.ht_deg
      (C := C) (x := I.x) (copy := I.copy) (vs := I.vs) (bd := I.bd) (n := I.n)
      (dstH := I.dstH) (starH := I.starH) (q := I.q) (st0 := st0)
      rfl rfl rfl hOk.hVA0 hOk.hStarData hOk.hLoopInv hOk.hqi
      hOk.hCopyV hOk.hCopyUnbr hOk.hCopyRank hOk.hCopyCapE hOk.hCopyCapI
      hOk.hCopyEdgeNext hOk.hCopyIncNext hOk.hCopyAddrs
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hWB.hEm hOk.hCaps
      ⟨hOk.hFits.1, hOk.hFits.2.1, hOk.hFits.2.2.1, hOk.hFits.2.2.2.1,
        by change m + 2 * m + 4 < 2 ^ w
           have h1 : m + 2 * m + 4 ≤ A.qCap + 2 := by
             change m + 2 * m + 4 ≤ m + (A.T + 2) * m + 2; wr_nlinarith only [hm3, hT_pos]
           have h2 := hWB.hQCap; wr_omega,
        hOk.hFits.2.2.2.2.1,
        by have h1 := hOk.hCaps.2.2.2.2.1
           have h2 : A.capE + 2 * (m + 1) ≤ A.emP :=
             Nat.add_le_add_right (Nat.le_add_left _ _) _
           have h3 := hWB.hEm
           change m + m * (A.T + 2) + 4 < 2 ^ w
           dsimp only [A, ConnChipPostStarAddrs.mkStd, m] at h2 hm3 h3 ⊢; wr_linarith only [h1, h2, h3, hm3],
        by have h1 := hOk.hFits.2.2.2.2.1
           have h2 : I.r ≤ m * (3 * A.T * I.r) := by
             rw [← Nat.mul_assoc]
             exact Nat.le_mul_of_pos_left I.r (Nat.mul_pos (by wr_omega) (by wr_omega))
           change I.copy.toHGraph.size + I.r + 1 < 2 ^ w
           dsimp only [A, ConnChipPostStarAddrs.mkStd, m] at h2; wr_linarith only [h1, h2]⟩
      ⟨hOk.hStarAddrs, hWB.hFwdT, hWB.hRev, hWB.hFwd0⟩
      ⟨Nat.mul_le_mul_right _ (connChipQueueBudget_initial (m := m) (remaining := m) (T := A.T) le_rfl),
        hWB.hLocalP, le_rfl, hWB.hFwdP, le_rfl, hWB.hNextW⟩
      ⟨List.length_replicate, List.length_replicate, List.length_replicate,
        List.length_replicate, List.length_replicate, List.length_replicate⟩ rfl
  have hBud0_le : C.budget st0 ≤ (A.T + 4) * m := by
    change connChipQueueBudget ((List.range m).map fun e => (0, e)).length (m - 0) A.T ≤ (A.T + 4) * m
    rw [List.length_map, List.length_range, Nat.sub_zero]
    exact connChipQueueBudget_initial le_rfl
  have hLoopCost_le : connChipLoopCost C st0 ≤
      ((A.T + 4) * m + 1) *
        (connChipSeedCostBound I.s I.kB I.r + 4000 * (A.T * (I.r + 1) + 1) + 7000 + 1200 + 25) + 25 := by
    unfold connChipLoopCost connChipLoopStepCost connChipDoSplitCost
    have h1 := Nat.mul_le_mul_right (connChipSeedCostBound I.s I.kB I.r +
        (4000 * (A.T * (I.r + 1) + 1) + 7000) + 1200 + 25) (Nat.add_le_add_right hBud0_le 1)
    have hEq : connChipSeedCostBound I.s I.kB I.r + (4000 * (A.T * (I.r + 1) + 1) + 7000) + 1200 + 25 =
        connChipSeedCostBound I.s I.kB I.r + 4000 * (A.T * (I.r + 1) + 1) + 7000 + 1200 + 25 :=
      congrArg (· + 25) (congrArg (· + 1200) (Nat.add_assoc _ _ _).symm)
    exact Nat.add_le_add_right (le_trans h1 (le_of_eq (congrArg (((A.T + 4) * m + 1) * ·) hEq))) 25
  exact ⟨hWB, hStatic, hInv0, hLoopCost_le⟩

/-- Pure helper (part 2): assemble `C.stateAssn st0` from `postStarSetupOutBox`. -/
private lemma initState_assn_ready {w : ℕ} {I : ConnChipRunFromStarIn} {curP geomP : ℕ}
    (A : ConnChipPostStarAddrs)
    (hM : A.m = I.x.prep.init.C.length) (hS : A.s = I.s) (hR : A.r = I.r)
    (hCapN : A.capN = I.x.capN) (hCapE : A.capE = I.x.capE)
    (hOk : ConnChipRunFromStarOk w I curP geomP)
    (hSplits : (I.initState A).S.nodeNext = I.x.prep.init.C.length + 1) :
    let starL := mkSBDLayoutG I.starH I.x.capN I.x.capTE I.x.capA I.x.capV I.x.capE I.x.capI I.x.gmP
    let copyL := mkHGLayout I.dstH I.copy.capV I.copy.capE I.copy.capI
    let S0 := (I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q
    let C := A.toCfg (I.S_src.torsoHGraph I.t) starL I.kB
    let st0 := I.initState A
    hgAssn copyL I.copy * sbdAssn starL S0 *
      Assn.list C.stateP [A.seedPtr, A.localPtr, A.fwdPtr] *
      postStarSetupOutBox A (I.S_src.torsoHGraph I.t) starL I.kB I.dstH =
      C.stateAssn st0 := by
  intro starL copyL S0 C st0
  let m := I.x.prep.init.C.length
  have hm3 : 3 ≤ m := hOk.hm3
  have hSplits' : st0.S.nodeNext = m + 1 := hSplits
  have hReg0 : hgAssn copyL I.copy *
      Assn.list A.fwd0P (affList (List.replicate (2 * (A.m + 1)) 0) 1 0 1 0 A.m) =
      connChipRegistryAssn st0.S st0.locals st0.S.nodeNext := by
    rw [hM]
    have hNpos : 0 < st0.S.nodeNext := by wr_omega
    have hRes := (I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result_eq hOk.hLoopInv
    have h0act : st0.S.nActive.getD 0 0 = 1 := by
      change ((I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q).nActive.getD 0 0 = 1
      rw [hRes]; change (affList I.x.fresh.nActive 1 0 0 1 (m + 1)).getD 0 0 = 1
      have hlen : I.x.fresh.nActive.length = I.x.capN := hOk.hStarData.1.len_nActive
      have := getD_affList_hit (xs := I.x.fresh.nActive) (s := 1) (o := 0) (c := 0) (d := 1)
        (n := m + 1) (i := 0) (p := 0) (by wr_omega) (by wr_omega) (by wr_omega) (by have := hOk.hCaps.1; wr_omega)
      simpa only [Nat.zero_mul, Nat.zero_add] using this
    have h0leaf : st0.S.nIsLeaf.getD 0 0 = 0 := by
      change ((I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q).nIsLeaf.getD 0 0 = 0
      rw [hRes]; change (affList I.x.fresh.nIsLeaf 1 1 0 1 m).getD 0 0 = 0
      rw [getD_affList_miss (xs := I.x.fresh.nIsLeaf) (s := 1) (o := 1) (c := 0) (d := 1) (n := m) (p := 0)
        (fun j _ => by wr_omega)]
      exact hOk.hStarData.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hRest : ∀ u, 0 < u → u < st0.S.nodeNext → ¬ (st0.S.nActive.getD u 0 = 1 ∧ st0.S.nIsLeaf.getD u 0 = 0) := by
      intro u hu0 huN ⟨_, hnl⟩
      have huM : u < m + 1 := by wr_omega
      have h1 : st0.S.nIsLeaf.getD u 0 = 1 := by
        change ((I.x.starInput I.copy I.vs I.bd I.n I.dstH I.starH).result I.q).nIsLeaf.getD u 0 = 1
        rw [hRes]; change (affList I.x.fresh.nIsLeaf 1 1 0 1 m).getD u 0 = 1
        have hlen : I.x.fresh.nIsLeaf.length = I.x.capN := hOk.hStarData.1.len_nIsLeaf
        have := getD_affList_hit (xs := I.x.fresh.nIsLeaf) (s := 1) (o := 1) (c := 0) (d := 1)
          (n := m) (i := u - 1) (p := u) (by wr_omega) (by wr_omega) (by wr_omega) (by have := hOk.hCaps.1; wr_omega)
        simpa only [Nat.zero_mul, Nat.zero_add] using this
      wr_omega
    exact connChipRegistryAssn_initial_star (E0 := st0.locals 0) hNpos ⟨h0act, h0leaf⟩ hRest
  exact assemble_setup_stateAssn A (I.S_src.torsoHGraph I.t) starL I.kB I.dstH copyL I.copy st0
    hReg0 (by dsimp only [st0, ConnChipRunFromStarIn.initState]; rw [hM]) rfl
    (by dsimp only [st0, ConnChipRunFromStarIn.initState]; rw [hCapN])
    (by dsimp only [st0, ConnChipRunFromStarIn.initState]; rw [hCapN])
    (by dsimp only [st0, ConnChipRunFromStarIn.initState]; rw [hCapE, hM])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨by dsimp only [st0, ConnChipRunFromStarIn.initState, ConnChipPostStarAddrs.toCfg, ConnChipCfg.T]; rw [hS, hR],
     by dsimp only [st0, ConnChipRunFromStarIn.initState, ConnChipPostStarAddrs.toCfg, ConnChipCfg.T]; rw [hS, hR],
     by dsimp only [st0, ConnChipRunFromStarIn.initState, ConnChipPostStarAddrs.toCfg, ConnChipCfg.T]; rw [hS, hR],
     by dsimp only [st0, ConnChipRunFromStarIn.initState, ConnChipPostStarAddrs.toCfg, ConnChipCfg.T]; rw [hS, hR],
     by dsimp only [st0, ConnChipRunFromStarIn.initState, ConnChipPostStarAddrs.toCfg, ConnChipCfg.T]; rw [hS, hR],
     by dsimp only [st0, ConnChipRunFromStarIn.initState, ConnChipPostStarAddrs.toCfg, ConnChipCfg.T]; rw [hS, hR]⟩

theorem connChipRunFromStar_meets {w : ℕ} {prog : Program} {f layoutP setupP runP : ℕ}
    (hp : prog.procs[f]? = some (connChipRunFromStar layoutP setupP runP))
    (hlayout : Meets w prog layoutP ((connChipPostLayoutSpec w).withCost fun _ _ => 500))
    (hsetup : Meets w prog setupP ((connChipPostSetupSpec w).withCost fun I _ => 180 * I.A.m + 220))
    (hrun : Meets w prog runP ((connChipPostRunSpec w).withCost fun I _ => connChipPostRunCost I)) :
    Meets w prog f ((connChipRunFromStarSpec w).withCost fun I _ =>
      connChipRunFromStarCost I.s I.kB I.r I.x.prep.init.C.length I.x.capV) := by
  sep_enter I with hOk
  let m := I.x.prep.init.C.length
  let A := ConnChipPostStarAddrs.mkStd curP m I.s I.kB I.r I.x.capN I.x.capE I.x.capVG
  let starL := mkSBDLayoutG I.starH I.x.capN I.x.capTE I.x.capA I.x.capV I.x.capE I.x.capI I.x.gmP
  let C := A.toCfg (I.S_src.torsoHGraph I.t) starL I.kB
  let st0 := I.initState A
  obtain ⟨hWB, hStatic, hInv0, hLoopCost_le⟩ := initState_inv_ready hOk
  have hAssn := initState_assn_ready A rfl rfl rfl rfl rfl hOk (by have h := hInv0.hSplits_eq; exact h)
  have hNextEq : A.nextWorkP = curP + connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE :=
    A.nextWorkP_eq I.kB rfl rfl
  have hm1 : 1 ≤ A.m := by change 1 ≤ m; have := hOk.hm3; wr_omega
  have hks : I.kB + 1 ≤ A.s := hOk.hks
  have hGeomW : geomP + 5 < 2 ^ w := hOk.hGeomAddr
  have hTankW : A.curP + connChipPostStarSpace A.s I.kB A.r A.m A.capN A.capE + 2 < 2 ^ w := hOk.hTankAddr
  have hCapN_pos : 0 < I.x.capN := by have := hOk.hCaps.1; wr_omega
  have hm_capE : m ≤ I.x.capE := by have := hOk.hCaps.2.2.2.2.1; wr_omega
  have hm_qCap : m ≤ A.qCap := Nat.le_add_right _ _
  have hw1 : 1 < 2 ^ w := by have := hOk.hFits.2.2.2.2.2.2.2.2; wr_omega
  have hStateW : curP + 25 < 2 ^ w := hWB.hState
  -- Step 1: Call `layoutP`.
  sep_apply (show (geomP ↦ 3 * (I.s + 1) ^ I.r) = (geomP ↦ A.T) from rfl)
  sep_apply (show (geomP + 1 ↦ connChipSeedSlotWidth I.s I.kB I.r) = (geomP + 1 ↦ connChipSeedSlotWidth A.s I.kB A.r) from rfl)
  sep_apply (show (geomP + 2 ↦ connChipSeedOutLen I.s I.kB I.r) = (geomP + 2 ↦ connChipSeedOutLen A.s I.kB A.r) from rfl)
  sep_apply (show (geomP + 3 ↦ connChipSeedWorkW I.s I.kB I.r) = (geomP + 3 ↦ connChipSeedWorkW A.s I.kB A.r) from rfl)
  sep_apply (show (geomP + 4 ↦ connChipSeedStride I.s I.kB I.r) = (geomP + 4 ↦ A.stride) from rfl)
  sep_apply (show Assn.tank curP (connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE + I.rem) =
      Assn.tank A.curP (connChipPostStarSpace A.s I.kB A.r A.m A.capN A.capE + I.rem) from rfl)
  sep_step from (ConnChipPostLayoutIn.mk (I.S_src.torsoHGraph I.t) starL A I.kB I.rem)
  -- Step 2: Call `setupP`.
  sep_step from (ConnChipPostSetupIn.mk (I.S_src.torsoHGraph I.t) starL A I.kB I.dstH I.rem)
  -- Step 3: Assemble `C.stateAssn st0` and call `runP`.
  sep_apply hAssn
  let Irun : ConnChipPostRunIn :=
    ⟨I.G, I.S_src, I.t, C, st0, I.x.capN, I.x.capTE, I.x.capA, I.x.capV, I.x.capE, I.x.capI, I.x.gmP⟩
  have hVA_src : Irun.S_src.ValidAdh Irun.G := hOk.hVA_src
  have hG0_rank : (Irun.S_src.torsoHGraph Irun.t).rank ≤ Irun.C.r := hOk.hG0_rank
  have hTex : ∃ (ht_cap : I.t < I.S_src.capN) (ht_act : I.S_src.nActive.getD I.t 0 = 1),
      2 ≤ I.S_src.activeTree.degree ⟨I.t, ht_cap, ht_act⟩ :=
    ⟨hOk.ht_cap, hOk.ht_act, hOk.ht_deg⟩
  sep_step from Irun with _ _ _ hFinStruct hVGlob hNodeFin hTeFin hVNextFin hAdhFin hEdgeFin hIncFin hAdFin hCapVGFin
  -- Step 4: Return `nextWorkP`.
  have hTankEq : Assn.tank A.nextWorkP I.rem =
      Assn.tank (curP + connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE) I.rem := by
    rw [hNextEq]
  sep_apply hTankEq
  refine SE.ret (EvalsTo.reg 11) rfl rfl ?_
  dsimp only [Spec.withCost, connChipRunFromStarSpec, Expr.size, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of curP (Assn.le_iSup_of geomP (Assn.le_iSup_of S' le_rfl))) le_rfl)
  rw [postRun_pure_eq_one ⟨rfl, hNextEq, hFinStruct, hVGlob,
    hNodeFin, hTeFin, hVNextFin, hAdhFin, hEdgeFin, hIncFin, hAdFin, hCapVGFin⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  have hRemCred : (0 : ℤ) ≤ (connChipRunFromStarCost I.s I.kB I.r m I.x.capV : ℤ) -
      ↑500 - 11 - ↑(180 * m + 220) - 6 - ↑(connChipPostRunCost Irun) - 8 - ↑(1 + 1) := by
    have hL : (connChipLoopCost C st0 : ℤ) ≤
        ((((A.T + 4) * m + 1) *
          (connChipSeedCostBound I.s I.kB I.r + 4000 * (A.T * (I.r + 1) + 1) + 7000 + 1200 + 25) : ℕ) : ℤ) + 25 := by
      exact_mod_cast hLoopCost_le
    have hRunDef : (connChipPostRunCost Irun : ℤ) = (connChipLoopCost C st0 : ℤ) + 45 * (I.x.capV : ℤ) + 120 := by
      unfold connChipPostRunCost; dsimp only [Irun]; push_cast; ring
    have hDef : (connChipRunFromStarCost I.s I.kB I.r m I.x.capV : ℤ) =
        ((((A.T + 4) * m + 1) *
          (connChipSeedCostBound I.s I.kB I.r + 4000 * (A.T * (I.r + 1) + 1) + 7000 + 1200 + 25) : ℕ) : ℤ) +
        200 * (m : ℤ) + 45 * (I.x.capV : ℤ) + 950 := by
      unfold connChipRunFromStarCost; dsimp only [A, ConnChipPostStarAddrs.mkStd]; push_cast; ring
    push_cast
    wr_linarith only [hL, hRunDef, hDef]
  have hCredLe : ($ ((connChipRunFromStarCost I.s I.kB I.r m I.x.capV : ℤ) -
      ↑500 - 11 - ↑(180 * m + 220) - 6 - ↑(connChipPostRunCost Irun) - 8 - ↑(1 + 1))) ≤ Assn.gc :=
    Assn.credits_le_gc hRemCred
  calc ($ _) * (Assn.tank (curP + connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE) I.rem * sbdAssn starL S')
      = sbdAssn starL S' * Assn.tank (curP + connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE) I.rem * ($ _) := by
        rw [mul_comm (Assn.tank _ _) (sbdAssn _ _), mul_comm ($ _)]
        congr 2
    _ ≤ sbdAssn starL S' * Assn.tank (curP + connChipPostStarSpace I.s I.kB I.r m I.x.capN I.x.capE) I.rem * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl hCredLe

end MinorDecomp
