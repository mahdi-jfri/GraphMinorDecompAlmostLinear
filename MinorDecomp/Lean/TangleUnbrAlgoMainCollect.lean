module

public import MinorDecomp.Lean.TangleUnbrAlgoDecompRun
public import MinorDecomp.Lean.SBDRefine
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 of Korhonen, Main Lemma 4.5: collecting per-torso decompositions (`tangleUnbrCollectRun`)

Given a stored superbranch decomposition `S0` of `G` with `adhsize(S0) ≤ 2k` whose internal
torsos are `(s, k)`-unbreakable, `tangleUnbrCollectRun` scans `t = 0, …, S0.nodeNext - 1`,
runs Lemma 11.4 (`connChipDecomp`) on every active internal node `t` with parameters
`(s, k - 1, 2k)`, and records the resulting target indices and refinement descriptors
in `targetsP` and `refsP`. All the new stores share one `gMark` array of `capVG` zero words at
`gmP` (`mkSBDLayoutG`), so the list of new stores is kept without their `gMark` arrays
(`sbdListAssnNoG`), together with the shared array.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure helpers for `tangleUnbrCollectRun` -/

/-- Collapse a proved pure assertion `⌜P⌝` to `1`. -/
private lemma collect_pure_eq_one {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  ext h' c'; constructor
  · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨h, rfl, rfl⟩

/-- Every active internal torso of `S0` has rank at most `adhSize(S0)`. -/
lemma torsoHGraph_rank_le_adhSize {G : HGraph ℕ ℕ} {S : SBDState}
    (hVA : S.ValidAdh G) {t : ℕ} (ht_cap : t < S.capN) (ht_act : S.nActive.getD t 0 = 1)
    (ht_deg : 2 ≤ S.activeTree.degree ⟨t, ht_cap, ht_act⟩) :
    (S.torsoHGraph t).rank ≤ hVA.1.toSBD.adhSize := by
  classical
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, ht_cap, ht_act⟩
  unfold HGraph.rank
  refine Finset.sup_le fun e he => ?_
  have heT : e ∈ S.torsoEdgeSet t := by simpa [SBDState.torsoHGraph] using he
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heT)
  rw [SBDState.torsoHGraph_inc_of_mem heT]
  have ha := hV.arena_edge_of_half tN ht_deg h hh
  have hinj : Set.InjOn (fun lv => S.vGlob.getD lv 0) (S.hg.toHGraph.inc (S.hTorsoE.getD h 0)) := by
    intro x hx y hy hxy
    exact hV.arena_vGlob_inj tN ht_deg x
      (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩), hx⟩)
      y (HGraph.mem_edgeVerts.mpr ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩), hy⟩) hxy
  have hte := (((hV.node_dll t ht_cap ht_act).2.2.1 h).mp hh).1.1
  have hv := hV.te_valid _ hte
  rw [← Finset.card_image_of_injOn hinj, ha.2.2, hVA.adh_eq _ hte]
  let u : S.ActiveNode := ⟨S.hNode.getD (2 * S.hEdge.getD h 0) 0, lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩
  let v : S.ActiveNode := ⟨S.hNode.getD (2 * S.hEdge.getD h 0 + 1) 0, lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩
  have hadj : S.activeTree.Adj u v :=
    ⟨fun heq => hv.2.2.2.2.1 (congrArg Subtype.val heq), _, hte, Or.inl ⟨rfl, rfl⟩⟩
  exact hV.toSBD.card_adh_le_adhSize hadj

/-- Split `sbdAssn` to expose `descP` and `hdrP`. -/
private def sbdHdrFrameBox (L : SBDLayout) (S : SBDState) : Assn :=
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S

private lemma sbdAssn_split_hdr (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdHdrFrameBox L S := by
  unfold sbdAssn sbdHdrFrameBox; ac_rfl

/-- Split `sbdAssn` to expose `nActiveP` and `nIsLeafP`. -/
private def sbdActLeafFrameBox (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  (Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg *
   Assn.list L.nSizeP S.nSize * Assn.list L.nParEdgeP S.nParEdge *
   Assn.list L.nEdgeHeadP S.nEdgeHead) *
  sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S

private lemma sbdAssn_split_actLeaf (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
      sbdActLeafFrameBox L S := by
  let rest := Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg *
    Assn.list L.nSizeP S.nSize * Assn.list L.nParEdgeP S.nParEdge *
    Assn.list L.nEdgeHeadP S.nEdgeHead
  have hNode : sbdNodeAssn L S =
      Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf * rest := by
    unfold sbdNodeAssn; dsimp only [rest]; ac_rfl
  unfold sbdAssn sbdActLeafFrameBox
  rw [hNode]
  change _ = _ * (_ * _ * rest * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S)
  ac_rfl

private lemma list_take_set_append {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (v : α) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact ih (by simpa using hi)

private lemma list_split_take_drop_gc (p : ℕ) (l : List ℕ) (k : ℕ) :
    Assn.list p l ≤ Assn.list p (l.take k) * Assn.gc := by
  have h : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  conv_lhs => rw [h, Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc

/-! ## Per-node workspace and step-cost sums -/

/-- Workspace consumed by `connChipDecomp` on node `t` if `t` is an active internal node. -/
def collectItemSpace (S0 : SBDState) (s k t : ℕ) : ℕ :=
  if S0.nActive.getD t 0 = 1 ∧ S0.nIsLeaf.getD t 0 = 0 then
    connChipDecompMaxSpace s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0)
  else 0

/-- Remaining Phase-1 workspace over nodes `t ≤ j < S0.nodeNext`. -/
def collectRemSpace (S0 : SBDState) (s k t : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico t S0.nodeNext, collectItemSpace S0 s k j

lemma collectRemSpace_step (S0 : SBDState) (s k : ℕ) {t : ℕ} (ht : t < S0.nodeNext) :
    collectRemSpace S0 s k t =
      collectItemSpace S0 s k t + collectRemSpace S0 s k (t + 1) := by
  unfold collectRemSpace
  rw [← Finset.sum_eq_sum_Ico_succ_bot ht]

/-- Step cost of `tangleUnbrCollectRun` for node `t`. -/
def collectItemWork (S0 : SBDState) (s k t : ℕ) : ℕ :=
  if S0.nActive.getD t 0 = 1 ∧ S0.nIsLeaf.getD t 0 = 0 then
    connChipDecompCost s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) + 100
  else 100

/-- Remaining Phase-1 step cost over nodes `t ≤ j < S0.nodeNext`. -/
def collectRemWork (S0 : SBDState) (s k t : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico t S0.nodeNext, collectItemWork S0 s k j

lemma collectRemWork_step (S0 : SBDState) (s k : ℕ) {t : ℕ} (ht : t < S0.nodeNext) :
    collectRemWork S0 s k t =
      collectItemWork S0 s k t + collectRemWork S0 s k (t + 1) := by
  unfold collectRemWork
  rw [← Finset.sum_eq_sum_Ico_succ_bot ht]

/-! ## Phase 1 program: `tangleUnbrCollectRun` -/

/-- Scan `t = 0, …, nodeNext - 1`, call `decompP` (Lemma 11.4) on every active internal node `t`,
and write the target indices to `targetsP[0..count-1]` and refinement descriptors to
`refsP[0..count-1]`. Returns `count`. The new stores share the `gMark` array at `gmP`. -/
wram_def tangleUnbrCollectRun (decompP : ℕ)
    (sbdDescP, gmP, s, k, workP, targetsP, refsP, outResP) {
  hdrP := mem[sbdDescP]
  nActP := mem[sbdDescP + 2]
  nLeafP := mem[sbdDescP + 3]
  nodeNext := mem[hdrP]
  kB := k - 1
  r := 2 * k
  curWorkP := workP
  count := 0
  t := 0
  while t < nodeNext {
    act := mem[nActP + t]
    if act == 1 {
      isL := mem[nLeafP + t]
      if isL == 0 {
        mem[targetsP + count] := t
        z := decompP(sbdDescP, t, s, kB, r, gmP, curWorkP, outResP)
        starH := mem[outResP]
        curWorkP := mem[outResP + 1]
        mem[refsP + count] := starH
        count := count + 1
      } else {
        skip
      }
    } else {
      skip
    }
    t := t + 1
  }
  return count
}

/-! ## Specification and loop invariant for `tangleUnbrCollectRun` -/

/-- Input bundle for `tangleUnbrCollectRunSpec`. -/
structure TangleUnbrCollectIn where
  L : SBDLayout
  G : HGraph ℕ ℕ
  S0 : SBDState
  s : ℕ
  k : ℕ
  capVG : ℕ
  gmP : ℕ
  totalTank : ℕ
  tBuf0 : List ℕ
  rBuf0 : List ℕ

/-- Bundled precondition for `tangleUnbrCollectRunSpec`. -/
structure TangleUnbrCollectOk (w : ℕ) (I : TangleUnbrCollectIn)
    (workP targetsP refsP outResP : ℕ) : Prop where
  hVA0 : I.S0.ValidAdh I.G
  hk1 : 1 ≤ I.k
  hks : I.k ≤ I.s
  hAdh0 : hVA0.1.toSBD.adhSize ≤ 2 * I.k
  hUnbr : ∀ u : I.S0.ActiveNode, 2 ≤ I.S0.activeTree.degree u →
    (I.S0.torsoHGraph u.1).IsUnbreakable I.s I.k
  hCapVG : I.S0.hg.capV ≤ I.capVG
  hAddrs0 : I.L.AddrsOk I.S0 w
  htBufLen : I.tBuf0.length = I.S0.nodeNext
  hrBufLen : I.rBuf0.length = I.S0.nodeNext
  hTankLen : collectRemSpace I.S0 I.s I.k 0 ≤ I.totalTank
  hWorkAddr : workP + I.totalTank + 2 < 2 ^ w
  hTargAddr : targetsP + I.S0.nodeNext < 2 ^ w
  hRefAddr : refsP + I.S0.nodeNext < 2 ^ w
  hOutAddr : outResP + 2 < 2 ^ w
  hGeomFit : (I.s + (I.k - 1) + 4) * connChipSeedStride I.s (I.k - 1) (2 * I.k) + 2 < 2 ^ w
  h2kW : 2 * I.k < 2 ^ w
  h28 : 28 < 2 ^ w
  hGmW : I.gmP + I.capVG < 2 ^ w

/-- Per-entry postcondition of Lemma 11.4 recorded for each collected `(t, (Lt, St))` pair. -/
def CollectEntryOk (w : ℕ) (I : TangleUnbrCollectIn) (t : ℕ) (Lt : SBDLayout) (St : SBDState) : Prop :=
  let m := I.S0.nDeg.getD t 0
  let size0 := I.S0.nSize.getD t 0
  (∃ (ht_cap : t < I.S0.capN) (ht_act : I.S0.nActive.getD t 0 = 1),
    2 ≤ I.S0.activeTree.degree ⟨t, ht_cap, ht_act⟩) ∧
  (∃ (hVAt : St.ValidAdh (I.S0.torsoHGraph t)),
    St.AllIntSepDWL (I.S0.torsoHGraph t) hVAt.1 (2 * I.k) ∧
    (∀ x : St.ActiveNode, 2 ≤ St.activeTree.degree x →
      (hVAt.1.toSBD.torso x).IsTangleUnbreakable I.k) ∧
    hVAt.1.toSBD.adhSize ≤ 2 * I.k ∧
    St.nodeNext ≤ 2 * (I.S0.torsoHGraph t).edges.card + 1 ∧
    St.teNext ≤ 2 * (I.S0.torsoHGraph t).edges.card + 1) ∧
  (∀ v < St.vNext, St.vGlob.getD v 0 < I.S0.vNext) ∧
  St.vNext ≤ connChipDecompCapV I.s (2 * I.k) m size0 ∧
  St.adhNext ≤ connChipDecompCapA I.s (2 * I.k) m size0 ∧
  St.hg.edgeNext ≤ connChipDecompCapE I.s (2 * I.k) m ∧
  St.hg.incNext ≤ connChipDecompCapI I.s (2 * I.k) m size0 ∧
  Lt.AddrsOk St w ∧
  Lt.gMarkP = I.gmP ∧ St.capVG = I.capVG

/-- Specification of `tangleUnbrCollectRun`. -/
def tangleUnbrCollectRunSpec (w : ℕ) : Spec TangleUnbrCollectIn where
  pre := fun I args => ⨆ (workP : ℕ) (targetsP : ℕ) (refsP : ℕ) (outResP : ℕ) (o0 : ℕ) (o1 : ℕ),
    ⌜args = [I.L.descP, I.gmP, I.s, I.k, workP, targetsP, refsP, outResP] ∧
      TangleUnbrCollectOk w I workP targetsP refsP outResP⌝ *
    sbdAssn I.L I.S0 *
    Assn.tank workP I.totalTank *
    Assn.list targetsP I.tBuf0 *
    Assn.list refsP I.rBuf0 *
    (outResP ↦ o0) * (outResP + 1 ↦ o1) *
    Assn.list I.gmP (List.replicate I.capVG 0)
  post := fun I args res => ⨆ (workP : ℕ) (targetsP : ℕ) (refsP : ℕ) (outResP : ℕ)
      (targets : List ℕ) (refs : List (SBDLayout × SBDState)),
    ⌜args = [I.L.descP, I.gmP, I.s, I.k, workP, targetsP, refsP, outResP] ∧
      res = targets.length ∧
      refs.length = targets.length ∧
      targets.Nodup ∧
      (∀ u : I.S0.ActiveNode, 2 ≤ I.S0.activeTree.degree u → u.1 ∈ targets) ∧
      (∀ (j : ℕ) (hj : j < targets.length) (hjr : j < refs.length),
        CollectEntryOk w I (targets[j]'hj) (refs[j]'hjr).1 (refs[j]'hjr).2)⌝ *
    sbdAssn I.L I.S0 *
    sbdListAssnNoG refs *
    Assn.list targetsP targets *
    Assn.list refsP (refs.map fun p => p.1.descP) *
    Assn.list I.gmP (List.replicate I.capVG 0)

/-- Loop invariant for `tangleUnbrCollectRun` after scanning `0, …, t - 1`. -/
private structure CollectLoopInv (w : ℕ) (I : TangleUnbrCollectIn)
    (workP t curWorkP remTank : ℕ)
    (targets tBuf rBuf : List ℕ) (refs : List (SBDLayout × SBDState)) : Prop where
  ht_le : t ≤ I.S0.nodeNext
  hLen : refs.length = targets.length
  hCntLe : targets.length ≤ t
  hLtT : ∀ x ∈ targets, x < t
  hNodup : targets.Nodup
  htBufLen : tBuf.length = I.S0.nodeNext
  hrBufLen : rBuf.length = I.S0.nodeNext
  htBufPre : tBuf.take targets.length = targets
  hrBufPre : rBuf.take targets.length = refs.map fun p => p.1.descP
  hTankSum : curWorkP + remTank = workP + I.totalTank
  hRemSp : collectRemSpace I.S0 I.s I.k t ≤ remTank
  hCov : ∀ u : I.S0.ActiveNode, u.1 < t → 2 ≤ I.S0.activeTree.degree u → u.1 ∈ targets
  hEnt : ∀ (j : ℕ) (hj : j < targets.length) (hjr : j < refs.length),
    CollectEntryOk w I (targets[j]'hj) (refs[j]'hjr).1 (refs[j]'hjr).2

/-- Pure step lemma advancing `CollectLoopInv` when `t` is skipped (not active internal). -/
private lemma collectLoopInv_skip {w : ℕ} {I : TangleUnbrCollectIn}
    {workP t curWorkP remTank : ℕ} {targets tBuf rBuf : List ℕ}
    {refs : List (SBDLayout × SBDState)}
    (hVA0 : I.S0.ValidAdh I.G) (ht : t < I.S0.nodeNext)
    (hnot : ¬ (I.S0.nActive.getD t 0 = 1 ∧ I.S0.nIsLeaf.getD t 0 = 0))
    (hinv : CollectLoopInv w I workP t curWorkP remTank targets tBuf rBuf refs) :
    CollectLoopInv w I workP (t + 1) curWorkP remTank targets tBuf rBuf refs := by
  have hsp := collectRemSpace_step I.S0 I.s I.k ht
  have h0 : collectItemSpace I.S0 I.s I.k t = 0 := by
    unfold collectItemSpace; rw [ite_eq_right hnot]
  refine ⟨by wr_omega, hinv.hLen, by have := hinv.hCntLe; wr_omega, fun x hx => Nat.lt_succ_of_lt (hinv.hLtT x hx),
    hinv.hNodup, hinv.htBufLen, hinv.hrBufLen, hinv.htBufPre, hinv.hrBufPre,
    hinv.hTankSum, by have := hinv.hRemSp; wr_omega, ?_, hinv.hEnt⟩
  intro u hu hdeg
  by_cases hut : u.1 = t
  · exfalso
    have hact : I.S0.nActive.getD t 0 = 1 := hut ▸ u.2.2
    have hlf := hVA0.1.leaf_flag u
    have hnl : I.S0.nIsLeaf.getD t 0 = 0 := by
      rcases hlf.2 with h0' | h1'
      · exact hut ▸ h0'
      · exfalso; have := hlf.1.mp h1'; wr_omega
    exact hnot ⟨hact, hnl⟩
  · exact hinv.hCov u (by wr_omega) hdeg

/-- Pure step lemma advancing `CollectLoopInv` after `connChipDecomp` succeeds on active
internal node `t`. -/
private lemma collectLoopInv_add {w : ℕ} {I : TangleUnbrCollectIn}
    {workP t curWorkP remTank nextWorkP rem' : ℕ}
    {targets tBuf rBuf : List ℕ} {refs : List (SBDLayout × SBDState)}
    {Lt : SBDLayout} {St : SBDState}
    (ht : t < I.S0.nodeNext)
    (hact : I.S0.nActive.getD t 0 = 1) (hnl : I.S0.nIsLeaf.getD t 0 = 0)
    (hinv : CollectLoopInv w I workP t curWorkP remTank targets tBuf rBuf refs)
    (hNextSum : nextWorkP + rem' = curWorkP + remTank)
    (hNextLe : nextWorkP ≤ curWorkP + connChipDecompMaxSpace I.s (I.k - 1) (2 * I.k)
      (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0))
    (hEntT : CollectEntryOk w I t Lt St) :
    CollectLoopInv w I workP (t + 1) nextWorkP rem'
      (targets ++ [t]) (tBuf.set targets.length t) (rBuf.set targets.length Lt.descP)
      (refs ++ [(Lt, St)]) := by
  have hsp := collectRemSpace_step I.S0 I.s I.k ht
  have hIt : collectItemSpace I.S0 I.s I.k t =
      connChipDecompMaxSpace I.s (I.k - 1) (2 * I.k)
        (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0) := by
    unfold collectItemSpace; rw [ite_eq_left ⟨hact, hnl⟩]
  have hCntLt : targets.length < I.S0.nodeNext := by have := hinv.hCntLe; wr_omega
  have htNotMem : t ∉ targets := fun hmem => by have := hinv.hLtT t hmem; wr_omega
  refine ⟨by wr_omega, by simp [hinv.hLen], by simp; have := hinv.hCntLe; wr_omega,
    fun x hx => by
      rcases List.mem_append.mp hx with hx' | hx'
      · exact Nat.lt_succ_of_lt (hinv.hLtT x hx')
      · rw [List.mem_singleton.mp hx']; wr_omega,
    List.nodup_append.mpr ⟨hinv.hNodup, List.nodup_singleton t,
      fun x hx y hy => by rw [List.mem_singleton.mp hy]; intro hxy; subst hxy; exact htNotMem hx⟩,
    by simp [hinv.htBufLen], by simp [hinv.hrBufLen],
    by rw [List.length_append, List.length_singleton,
         list_take_set_append tBuf (by rw [hinv.htBufLen]; exact hCntLt) t, hinv.htBufPre],
    by rw [List.length_append, List.length_singleton,
         list_take_set_append rBuf (by rw [hinv.hrBufLen]; exact hCntLt) Lt.descP,
         hinv.hrBufPre, List.map_append, List.map_singleton],
    by have := hinv.hTankSum; wr_omega,
    by have := hinv.hRemSp; wr_omega,
    fun u hu hdeg => by
      by_cases hut : u.1 = t
      · exact List.mem_append_right _ (by simp [hut])
      · exact List.mem_append_left _ (hinv.hCov u (by wr_omega) hdeg),
    fun j hj hjr => ?_⟩
  by_cases hjlt : j < targets.length
  · have hjr' : j < refs.length := hinv.hLen.symm ▸ hjlt
    have h1 : (targets ++ [t])[j]'hj = targets[j]'hjlt := List.getElem_append_left hjlt
    have h2 : (refs ++ [(Lt, St)])[j]'hjr = refs[j]'hjr' := List.getElem_append_left hjr'
    rw [h1, h2]
    exact hinv.hEnt j hjlt hjr'
  · have hjeq : j = targets.length := by simp at hj; wr_omega
    subst hjeq
    have h1 : (targets ++ [t])[targets.length]'hj = t := by simp
    have h2 : (refs ++ [(Lt, St)])[targets.length]'hjr = (Lt, St) := by
      have : targets.length = refs.length := hinv.hLen.symm
      simp [this]
    rw [h1, h2]
    exact hEntT

/-- Verification of `tangleUnbrCollectRun` (Phase 1 of Korhonen, Main Lemma 4.5). -/
theorem tangleUnbrCollectRun_meets {w : ℕ} {prog : Program} {f decompP : ℕ}
    (hp : prog.procs[f]? = some (tangleUnbrCollectRun decompP))
    (hdecomp : Meets w prog decompP ((connChipDecompSpec w).withCost fun I _ =>
      connChipDecompCost I.s I.kB I.r (I.S_src.nDeg.getD I.t 0) (I.S_src.nSize.getD I.t 0))) :
    Meets w prog f ((tangleUnbrCollectRunSpec w).withCost fun I _ =>
      collectRemWork I.S0 I.s I.k 0 + 80) := by
  sep_enter I with hOk
  have hSV := hOk.hVA0.1.toStructValid
  have hAd := hOk.hAddrs0
  have hDescLen : I.L.descList.length = 23 := rfl
  have hDescW : I.L.descP + I.L.descList.length < 2 ^ w := hAd.descP
  have hHdrLen : [I.S0.nodeNext, I.S0.teNext, I.S0.adhNext, I.S0.vNext, I.S0.root].length = 5 := rfl
  have hHdrW : I.L.hdrP + 5 < 2 ^ w := hAd.hdrP
  have hActLen : I.S0.nActive.length = I.S0.capN := hSV.len_nActive
  have hLeafLen : I.S0.nIsLeaf.length = I.S0.capN := hSV.len_nIsLeaf
  have hActW : I.L.nActiveP + I.S0.nActive.length < 2 ^ w := by rw [hActLen]; exact hAd.nActiveP
  have hLeafW : I.L.nIsLeafP + I.S0.nIsLeaf.length < 2 ^ w := by rw [hLeafLen]; exact hAd.nIsLeafP
  have hNodeLeCap : I.S0.nodeNext ≤ I.S0.capN := hOk.hVA0.1.nodeNext_le
  have hNodeW : I.S0.nodeNext < 2 ^ w := by have := hOk.hTargAddr; wr_omega
  have hk1 := hOk.hk1
  have h2kW := hOk.h2kW
  have h28 := hOk.h28
  have hTargW := hOk.hTargAddr
  have hRefW := hOk.hRefAddr
  have hOutW := hOk.hOutAddr
  have hWorkW := hOk.hWorkAddr
  -- Load `hdrP`, `nActP`, `nLeafP`, `nodeNext`, then re-pack `sbdAssn`.
  sep_apply sbdAssn_split_hdr I.L I.S0
  sep_step; sep_step; sep_step
  change hdrP = I.L.hdrP at hhdrP; rcases hhdrP with rfl
  change nActP = I.L.nActiveP at hnActP; rcases hnActP with rfl
  change nLeafP = I.L.nIsLeafP at hnLeafP; rcases hnLeafP with rfl
  sep_step
  change nodeNext = I.S0.nodeNext at hnodeNext; rcases hnodeNext with rfl
  sep_apply (sbdAssn_split_hdr I.L I.S0).symm
  clear hDescLen hDescW hHdrLen hHdrW
  -- Compute `kB := k - 1`, `r := 2 * k`, `curWorkP := workP`, `count := 0`, `t := 0`.
  sep_step; sep_step; sep_step; sep_step; sep_step
  change kB = I.k - 1 at hkB; rcases hkB with rfl
  change r = 2 * I.k at hr; rcases hr with rfl
  -- Main loop over `t = 0 .. I.S0.nodeNext - 1`.
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List (SBDLayout × SBDState)) =>
    (⟨[I.L.descP, I.gmP, I.s, I.k, workP, targetsP, refsP, outResP,
       I.L.hdrP, I.L.nActiveP, I.L.nIsLeafP, I.S0.nodeNext, I.k - 1, 2 * I.k,
       q.2.1, q.2.2.2.2.2.2.2.2.2.1.length, q.1, q.2.2.2.1, q.2.2.2.2.1,
       q.2.2.2.2.2.1, q.2.2.2.2.2.2.1],
      CollectLoopInv w I workP q.1 q.2.1 q.2.2.1
        q.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.2.2.2.2,
      collectRemWork I.S0 I.s I.k q.1 + 20,
      [sbdAssn I.L I.S0,
       sbdListAssnNoG q.2.2.2.2.2.2.2.2.2.2.2.2,
       Assn.list I.gmP (List.replicate I.capVG 0),
       Assn.tank q.2.1 q.2.2.1,
       Assn.list targetsP q.2.2.2.2.2.2.2.2.2.2.1,
       Assn.list refsP q.2.2.2.2.2.2.2.2.2.2.2.1,
       (outResP ↦ q.2.2.2.2.2.2.2.1),
       (outResP + 1 ↦ q.2.2.2.2.2.2.2.2.1)]⟩ : SInv))
    (fun q => I.S0.nodeNext - q.1)
    from (0, workP, I.totalTank, 0, 0, 0, 0, o0, o1, [], I.tBuf0, I.rBuf0, [])
    with ⟨t, curWorkP, remTank, act_r, isL_r, z_r, starH_r, o0_r, o1_r, targets, tBuf, rBuf, refs⟩
  · have ht_cap : t < I.S0.capN := lt_of_lt_of_le hcond hNodeLeCap
    have ht_actL : t < I.S0.nActive.length := by rw [hActLen]; exact ht_cap
    have ht_leafL : t < I.S0.nIsLeaf.length := by rw [hLeafLen]; exact ht_cap
    have hWStep := collectRemWork_step I.S0 I.s I.k hcond
    -- Open `nActive` and `nIsLeaf`, load `act`.
    sep_apply sbdAssn_split_actLeaf I.L I.S0
    sep_step -- act := mem[nActP + t]
    have hact_eq : act = I.S0.nActive.getD t 0 := by
      rw [hact, List.getD_eq_getElem I.S0.nActive 0 ht_actL]
    sep_step -- reassociate `(if act == 1 ...) ;; t := t + 1`
    sep_step -- split `if act == 1`
    · -- `act = 1`: load `isL`, then re-pack `sbdAssn`.
      sep_step -- isL := mem[nLeafP + t]
      have hisL_eq : isL = I.S0.nIsLeaf.getD t 0 := by
        rw [hisL, List.getD_eq_getElem I.S0.nIsLeaf 0 ht_leafL]
      sep_apply (sbdAssn_split_actLeaf I.L I.S0).symm
      sep_step -- reassociate `(if isL == 0 ...) ;; t := t + 1`
      sep_step -- split `if isL == 0`
      · -- Active internal node `t`: run `decompP`.
        have hact1 : I.S0.nActive.getD t 0 = 1 := hact_eq.symm.trans hcond_1
        have hnl0 : I.S0.nIsLeaf.getD t 0 = 0 := hisL_eq.symm.trans hcond_2
        have hdeg : 2 ≤ I.S0.activeTree.degree ⟨t, ht_cap, hact1⟩ :=
          hOk.hVA0.1.deg_ge2_of_isLeaf_zero ⟨t, ht_cap, hact1⟩ hnl0
        have hCntLt : targets.length < I.S0.nodeNext := by have := hinv.hCntLe; wr_omega
        have hCntLtT : targets.length < tBuf.length := by rw [hinv.htBufLen]; exact hCntLt
        have hCntLtR : targets.length < rBuf.length := by rw [hinv.hrBufLen]; exact hCntLt
        have hTargW' : targetsP + tBuf.length < 2 ^ w := by rw [hinv.htBufLen]; exact hTargW
        have hRefW' : refsP + rBuf.length < 2 ^ w := by rw [hinv.hrBufLen]; exact hRefW
        sep_step -- mem[targetsP + count] := t
        -- Build `ConnChipDecompOk` for node `t`.
        let Idecomp : ConnChipDecompIn :=
          ⟨I.G, I.L, I.S0, t, I.s, I.k - 1, 2 * I.k, I.capVG, I.gmP, remTank⟩
        have hDecompOk : ConnChipDecompOk w Idecomp curWorkP outResP := by
          have hsp := collectRemSpace_step I.S0 I.s I.k hcond
          have hIt : collectItemSpace I.S0 I.s I.k t =
              connChipDecompMaxSpace I.s (I.k - 1) (2 * I.k)
                (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0) := by
            unfold collectItemSpace; rw [ite_eq_left ⟨hact1, hnl0⟩]
          have hRankT : (I.S0.torsoHGraph t).rank ≤ 2 * I.k :=
            (torsoHGraph_rank_le_adhSize hOk.hVA0 ht_cap hact1 hdeg).trans hOk.hAdh0
          have hUnbrT : (I.S0.torsoHGraph t).IsUnbreakable I.s ((I.k - 1) + 1) := by
            have hkEq : I.k - 1 + 1 = I.k := by wr_omega
            rw [hkEq]; exact hOk.hUnbr ⟨t, ht_cap, hact1⟩ hdeg
          exact
            { hVA_src := hOk.hVA0
              ht_cap := ht_cap
              ht_act := hact1
              ht_deg := hdeg
              hks := by have := hOk.hk1; have := hOk.hks; dsimp only [Idecomp]; wr_omega
              hkB_le_r := by have := hOk.hk1; dsimp only [Idecomp]; wr_omega
              hUnbr := hUnbrT
              hRank := hRankT
              hCapVG := hOk.hCapVG
              hAddrs_src := hOk.hAddrs0
              hTankLen := by have := hinv.hRemSp; dsimp only [Idecomp]; wr_omega
              hWorkAddr := by have := hinv.hTankSum; dsimp only [Idecomp]; wr_omega
              hOutAddr := hOutW
              hGeomFit := hOk.hGeomFit
              h28 := h28
              hGmW := hOk.hGmW }
        sep_step -- reassociate `(call ;; ...) ;; t := t + 1`
        sep_step from Idecomp with hNextSum hNextLe hFinStruct hVGlob hNodeFin hTeFin
          hVNextFin hAdhFin hEdgeFin hIncFin hAdFin hCapVGFin
        sep_step -- starH := mem[outResP]
        sep_step -- curWorkP := mem[outResP + 1]
        sep_step -- mem[refsP + count] := starH
        sep_step -- count := count + 1
        let m := I.S0.nDeg.getD t 0
        let size0 := I.S0.nSize.getD t 0
        let starL := mkSBDLayoutG starH (connChipDecompCapN m) (connChipDecompCapTE m)
          (connChipDecompCapA I.s (2 * I.k) m size0) (connChipDecompCapV I.s (2 * I.k) m size0)
          (connChipDecompCapE I.s (2 * I.k) m) (connChipDecompCapI I.s (2 * I.k) m size0) I.gmP
        have hEntT : CollectEntryOk w I t starL S' := by
          obtain ⟨hVAt, hTU, hDWL, hAdhLe⟩ := hFinStruct
          have hMaxEq : max (I.k - 1) (2 * I.k) = 2 * I.k := by wr_omega
          have hkEq : I.k - 1 + 1 = I.k := by wr_omega
          have hCardEq : (I.S0.torsoHGraph t).edges.card = m :=
            (decomp_basic_facts hDecompOk).2.2.2.2.2.2.2.1
          rw [hMaxEq] at hDWL hAdhLe
          rw [hkEq] at hTU
          exact ⟨⟨ht_cap, hact1, hdeg⟩,
            ⟨hVAt, hDWL, hTU, hAdhLe, hCardEq.symm ▸ hNodeFin, hCardEq.symm ▸ hTeFin⟩,
            hVGlob, hVNextFin, hAdhFin, hEdgeFin, hIncFin, hAdFin, rfl, hCapVGFin⟩
        have hinv' := collectLoopInv_add hcond hact1 hnl0 hinv hNextSum hNextLe hEntT
        have hItemW : collectItemWork I.S0 I.s I.k t =
            connChipDecompCost I.s (I.k - 1) (2 * I.k) (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0) + 100 := by
          unfold collectItemWork; rw [ite_eq_left ⟨hact1, hnl0⟩]
        have hSplitG : sbdAssn starL S' =
            sbdAssnNoG starL S' * Assn.list I.gmP (List.replicate I.capVG 0) :=
          sbdAssn_eq_noG_shared rfl hFinStruct.1.1.gMark_zero hCapVGFin
        sep_apply hSplitG
        have hListApp : sbdListAssnNoG refs * sbdAssnNoG starL S' =
            sbdListAssnNoG (refs ++ [(starL, S')]) := by
          rw [sbdListAssnNoG_append, sbdListAssnNoG, sbdListAssnNoG, mul_one]
        sep_apply hListApp
        have hStarW : starH < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hAdFin.descP
        sep_step -- mem[refsP + count] := starH (step 1)
        sep_step -- mem[refsP + count] := starH (step 2)
        sep_step -- count := count + 1
        sep_step -- t := t + 1
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of
          (t + 1, nextWorkP, rem', act, isL, 0, starH, starH, nextWorkP,
            targets ++ [t], tBuf.set targets.length t, rBuf.set targets.length starL.descP,
            refs ++ [(starL, S')]) le_rfl) le_rfl)
        rw [collect_pure_eq_one (by wr_omega), one_mul,
          collect_pure_eq_one ⟨by simp [hcount], hinv'⟩, one_mul]
        dsimp only [Idecomp]
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have hStarDesc : starL.descP = starH := rfl
        rw [hStarDesc]
        have hdiff : (↑(collectRemWork I.S0 I.s I.k t) + 20 - 33 -
            ↑(connChipDecompCost I.s (I.k - 1) (2 * I.k) (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0)) - 38 : ℤ) =
            (↑(collectRemWork I.S0 I.s I.k (t + 1)) + 20) +
            ((↑(collectRemWork I.S0 I.s I.k t) + 20 - 33 -
              ↑(connChipDecompCost I.s (I.k - 1) (2 * I.k) (I.S0.nDeg.getD t 0) (I.S0.nSize.getD t 0)) - 38) -
             (↑(collectRemWork I.S0 I.s I.k (t + 1)) + 20)) := by wr_omega
        let F : Assn := sbdAssn I.L I.S0 *
          (sbdListAssnNoG (refs ++ [(starL, S')]) *
            (Assn.list I.gmP (List.replicate I.capVG 0) *
              (Assn.tank nextWorkP rem' *
                (Assn.list targetsP (tBuf.set targets.length t) *
                  (Assn.list refsP (rBuf.set targets.length starH) *
                    ((outResP ↦ starH) * (outResP + 1 ↦ nextWorkP)))))))
        calc _ = F * $ (↑(collectRemWork I.S0 I.s I.k t) + 20 - 33 -
                ↑(connChipDecompCost I.s (I.k - 1) (2 * I.k) (I.S0.nDeg.getD t 0)
                  (I.S0.nSize.getD t 0)) - 38) := by dsimp only [F]; ac_rfl
          _ ≤ F * ($ (↑(collectRemWork I.S0 I.s I.k (t + 1)) + 20) * Assn.gc) := by
              refine Assn.mul_le_mul_of_le le_rfl ?_
              rw [hdiff, Assn.credits_add]
              exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
          _ = _ := by dsimp only [F]; ac_rfl
      · -- `act = 1`, `isL ≠ 0`: skip.
        sep_step -- skip
        have hnot : ¬ (I.S0.nActive.getD t 0 = 1 ∧ I.S0.nIsLeaf.getD t 0 = 0) := fun h => hcond_2 (hisL_eq.trans h.2)
        have hinv' := collectLoopInv_skip hOk.hVA0 hcond hnot hinv
        have hItemW : collectItemWork I.S0 I.s I.k t = 100 := by
          unfold collectItemWork; rw [ite_eq_right hnot]
        sep_step -- t := t + 1
    · -- `act ≠ 1`: re-pack `sbdAssn`, skip.
      sep_apply (sbdAssn_split_actLeaf I.L I.S0).symm
      sep_step -- skip
      have hnot : ¬ (I.S0.nActive.getD t 0 = 1 ∧ I.S0.nIsLeaf.getD t 0 = 0) := fun h => hcond_1 (hact_eq.trans h.1)
      have hinv' := collectLoopInv_skip hOk.hVA0 hcond hnot hinv
      have hItemW : collectItemWork I.S0 I.s I.k t = 100 := by
        unfold collectItemWork; rw [ite_eq_right hnot]
      sep_step -- t := t + 1
  · -- Post-loop: return `count = targets.length`.
    have htEq : t = I.S0.nodeNext := by have := hinv.ht_le; wr_omega
    have hAllCov : ∀ u : I.S0.ActiveNode, 2 ≤ I.S0.activeTree.degree u → u.1 ∈ targets := by
      intro u hdeg
      exact hinv.hCov u (htEq ▸ hOk.hVA0.1.active_lt u.1 u.2.1 u.2.2) hdeg
    have hTargSplit : Assn.list targetsP tBuf ≤ Assn.list targetsP targets * Assn.gc := by
      simpa [hinv.htBufPre] using list_split_take_drop_gc targetsP tBuf targets.length
    have hRefSplit : Assn.list refsP rBuf ≤ Assn.list refsP (refs.map fun p => p.1.descP) * Assn.gc := by
      simpa [hinv.hrBufPre] using list_split_take_drop_gc refsP rBuf targets.length
    sep_apply hTargSplit
    sep_apply hRefSplit
    sep_apply (Assn.noDebt_tank curWorkP remTank).le_gc
    sep_apply (Assn.noDebt_pointsTo outResP o0_r).le_gc
    sep_apply (Assn.noDebt_pointsTo (outResP + 1) o1_r).le_gc
    refine SE.ret (EvalsTo.reg 15) rfl rfl ?_
    dsimp only [Spec.withCost, tangleUnbrCollectRunSpec, Expr.size, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of workP (Assn.le_iSup_of targetsP (Assn.le_iSup_of refsP
      (Assn.le_iSup_of outResP (Assn.le_iSup_of targets (Assn.le_iSup_of refs le_rfl)))))) le_rfl)
    rw [collect_pure_eq_one ⟨rfl, rfl, hinv.hLen, hinv.hNodup, hAllCov, hinv.hEnt⟩, one_mul]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [mul_comm ($ _)]
    refine Assn.mul_le_mul_of_le (le_of_eq ?_) (Assn.credits_le_gc (by wr_omega))
    ac_rfl
  · -- Base case heap/credits for `sep_while`: `sbdListAssnNoG [] = 1`.
    rw [sbdListAssnNoG, one_mul]
    exact Assn.credits_le_gc (by wr_omega)
  · -- Base case invariant for `sep_while` at `t = 0`.
    refine ⟨Nat.zero_le _, rfl, le_rfl, fun _ h => absurd h (List.not_mem_nil),
      List.nodup_nil, hOk.htBufLen, hOk.hrBufLen, rfl, rfl, rfl, hOk.hTankLen,
      fun _ hu => absurd hu (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

end MinorDecomp
