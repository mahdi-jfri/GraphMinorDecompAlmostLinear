module

public import MinorDecomp.Lean.TangleUnbrAlgoStepDefs
public import MinorDecomp.Lean.TangleUnbrAlgoStepWraps
import MinorDecomp.Lean.TangleUnbrAlgoStepMath
import MinorDecomp.Lean.TangleUnbrAlgoCopyRoom
import MinorDecomp.Lean.TangleUnbrAlgoMapEdges
import MinorDecomp.Lean.TangleUnbrAlgoChild
import MinorDecomp.Lean.TangleUnbrAlgoContractLocal
import MinorDecomp.Lean.TangleUnbrAlgoSplitStep
import MinorDecomp.Lean.TangleUnbrAlgoPairQueue
import MinorDecomp.Lean.TangleUnbrAlgoEnqueueEdges
import MinorDecomp.Lean.TangleUnbrAlgoCopyBudget
import MinorDecomp.Wram.FastArithHook

/-!
# Verified chipping-split step (`connChipCopyList` and `connChipDoSplit`) for Korhonen's Lemma 11.4

* `connChipCopyList_meets`: copies `n` words from `src` to `dst` in `25 * n + 20` steps without
  requiring `src + n < 2 ^ w` (only `src + n ≤ 2 ^ w` from `Assn.list src A`).
* `connChipDoSplit_meets`: executes one chipping split in `O(T * (r + 1) + 1)` time, updating
  the child and parent local stores, the stored SBD, all forward/reverse label tables, bump
  allocators, and the work queue while preserving `ConnChipCfg.Inv` and strictly decreasing
  `ConnChipCfg.budget`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Helper: `connChipCopyList` (`25 * n + 20` steps) -/

/-- Specification for `connChipCopyList`: copies `A` into `dst` (which holds a buffer `D` of the
same length). Only `dst + A.length < 2 ^ w` is required, not `src + A.length < 2 ^ w`. -/
def connChipCopyListSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (A, D) args =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, dst, A.length] ∧ D.length = A.length ∧
        dst + A.length < 2 ^ w ∧ A.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src A * Assn.list dst D
  post := fun (A, _D) args r =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, dst, A.length] ∧ r = 0⌝ *
      Assn.list src A * Assn.list dst A

private structure CopyListInv (A cur : List ℕ) (i : ℕ) : Prop where
  hi : i ≤ A.length
  hlen : cur.length = A.length
  hpref : cur.take i = A.take i

theorem connChipCopyList_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipCopyList) :
    Meets w prog f ((connChipCopyListSpec w).withCost fun x _ => 25 * x.1.length + 20) := by
  sep_enter ⟨A, D⟩ with hD hdst hn hw
  sep_step -- i := 0
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[src, dst, A.length, q.1, q.2.2],
      CopyListInv A q.2.1 q.1,
      25 * (A.length - q.1) + 10,
      [Assn.list src A, Assn.list dst q.2.1]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, D, 0)
    with ⟨i, cur, v⟩
  · have hi := hinv.hi
    have hlen := hinv.hlen
    have hpref := hinv.hpref
    have hdi : dst + i < 2 ^ w := by wr_omega
    have hcur_next : (cur.set i (A[i]'hcond)).take (i + 1) = A.take (i + 1) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 hj2
        simp only [List.getElem_take]
        by_cases hji : j = i
        · subst hji; rw [List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hji)]
          rw [List.length_take] at hj2
          have hj_lt : j < i := by wr_omega
          have h1 := congrArg (fun L => L[j]?) hpref
          simp only [List.getElem?_take_of_lt hj_lt,
            List.getElem?_eq_getElem (show j < cur.length by wr_omega),
            List.getElem?_eq_getElem (show j < A.length by wr_omega), Option.some.injEq] at h1
          exact h1
    sep_step -- v := mem[src + i]
    sep_step -- mem[dst + i] := v
    sep_step -- i := i + 1
    exact ⟨by wr_omega, by simp [hlen], hcur_next⟩
  · have hi := hinv.hi
    have hlen := hinv.hlen
    have hpref := hinv.hpref
    have hieq : i = A.length := by wr_omega
    subst hieq
    rw [List.take_of_length_le (by wr_omega), List.take_length] at hpref
    subst cur
    sep_run
  · exact ⟨Nat.zero_le _, hD, by simp⟩

/-! ## Shared registry-box helper and heap-opening lemmas -/

/-- Opaque wrapper around an extracted registry context `Assn` so `sep_apply` matches its head
constant `connChipRegBox` syntactically. -/
def connChipRegBox (A : Assn) : Assn := A

lemma connChipRegistry_extract_box (St : SBDState) (locals : ℕ → ConnChipLocalEntry)
    (n t : ℕ) (ht : t < n) (ha : St.nActive.getD t 0 = 1) (hl : St.nIsLeaf.getD t 0 = 0) :
    ∃ ctx : Assn,
      connChipRegistryAssn St locals n =
        connChipRegBox ctx * hgAssn (locals t).L (locals t).S * Assn.list (locals t).fwdP (locals t).F ∧
      ∀ E' : ConnChipLocalEntry,
        connChipRegBox ctx * hgAssn E'.L E'.S * Assn.list E'.fwdP E'.F =
          connChipRegistryAssn St (Function.update locals t E') n := by
  obtain ⟨ctx, h1, h2⟩ := connChipRegistryAssn_extract St locals n t ht ha hl
  refine ⟨ctx, ?_, fun E' => ?_⟩
  · unfold connChipRegBox; rw [h1, ← mul_assoc]
  · unfold connChipRegBox; rw [mul_assoc, ← h2 E']

private lemma list_split_take_drop (p : ℕ) (L : List ℕ) {n : ℕ} (hn : n ≤ L.length) :
    Assn.list p L = Assn.list p (L.take n) * Assn.list (p + n) (L.drop n) := by
  have h1 : L = L.take n ++ L.drop n := (List.take_append_drop n L).symm
  have hlen : (L.take n).length = n := by rw [List.length_take, Nat.min_eq_left hn]
  conv_lhs => rw [h1, Assn.list_append, hlen]

private lemma sbdAssn_open_split_meta (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      (L.descP ↦ L.hdrP) *
      Assn.list (L.descP + 1) [L.hgL.descP, L.nActiveP, L.nIsLeafP, L.nLeafEdgeP, L.nDegP,
        L.nSizeP, L.nParEdgeP, L.nEdgeHeadP, L.teActiveP, L.teAdhHeadP, L.teAdhLenP,
        L.hNodeP, L.hOppP, L.hEdgeP, L.hPrevP, L.hNextP] *
      (L.descP + 17 ↦ L.hTorsoEP) *
      Assn.list (L.descP + 18) [L.aVertP, L.aNextP, L.vGlobP, L.eToHP, L.gMarkP] *
      (L.hdrP ↦ S.nodeNext) * (L.hdrP + 1 ↦ S.teNext) *
      Assn.list (L.hdrP + 2) [S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S := by
  unfold sbdAssn SBDLayout.descList
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma sbdAssn_open_hTorsoE (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
      sbdNodeAssn L S *
      Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
      Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hNodeP S.hNode *
      Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
      Assn.list L.hPrevP S.hPrev * Assn.list L.hNextP S.hNext *
      Assn.list L.hTorsoEP S.hTorsoE *
      sbdAdhAssn L S * sbdArenaAssn L S := by
  unfold sbdAssn sbdEdgeAssn
  simp only [mul_assoc]

private def cfgRest7_16 (C : ConnChipCfg) : Assn :=
  Assn.list (C.cfgP + 7)
    [C.emP, C.emAP, C.cntP, C.seedOutP,
     connChipSeedSlotWidth C.s C.kB C.r, connChipSeedOutLen C.s C.kB C.r,
     connChipSeedWorkW C.s C.kB C.r, connChipSeedStride C.s C.kB C.r, C.s, C.kB]

private lemma cfgList_open_split (C : ConnChipCfg) :
    Assn.list C.cfgP C.cfgList =
      (C.cfgP ↦ C.L.descP) * (C.cfgP + 1 ↦ C.nodeQ) * (C.cfgP + 2 ↦ C.edgeQ) *
      (C.cfgP + 3 ↦ C.outPairP) * (C.cfgP + 4 ↦ C.descTableP) *
      (C.cfgP + 5 ↦ C.fwdTableP) * (C.cfgP + 6 ↦ C.reverseP) *
      cfgRest7_16 C *
      (C.cfgP + 17 ↦ C.r) * (C.cfgP + 18 ↦ C.cArBufP) *
      (C.cfgP + 19 ↦ C.vOutP) * (C.cfgP + 20 ↦ C.bdOutP) *
      (C.cfgP + 21 ↦ C.gBdOutP) * (C.cfgP + 22 ↦ C.touchedP) *
      (C.cfgP + 23 ↦ C.mapOutP) * (C.cfgP + 24 ↦ C.scratchHdrP) := by
  unfold ConnChipCfg.cfgList cfgRest7_16
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

/-! ## `connChipDoSplit` (`O(T * (r + 1) + 1)` steps) -/

/-- Input bundle for `connChipDoSplit`. -/
structure ConnChipDoSplitIn where
  C : ConnChipCfg
  st : ConnChipLoopState
  seedRem' : ℕ
  t : ℕ
  C_loc : List ℕ
  op0 : ℕ
  op1 : ℕ

/-- Cost bound for `connChipDoSplit`: strictly linear in `C.T * (C.r + 1)`. -/
def connChipDoSplitCost (C : ConnChipCfg) : ℕ :=
  4000 * (C.T * (C.r + 1) + 1) + 7000

/-- Specification for `connChipDoSplit`: takes the state right after `connChipSeedWrap` returned
`tag = 1` and `mem[stateP]` was bumped by one stride, executes the full local + SBD split and
queue updates, discards the consumed chip slice into `Assn.gc`, and yields a new `st'` satisfying
`C.Inv w st'` with strictly smaller `C.budget`. -/
def connChipDoSplitSpec (w : ℕ) : Spec ConnChipDoSplitIn where
  pre := fun x args =>
    let C := x.C
    let st := x.st
    let stride := connChipSeedStride C.s C.kB C.r
    ⨆ (cPtr : ℕ),
      let stMid : ConnChipLoopState :=
        { st with
          seedPtr := st.seedPtr + stride, seedRem := x.seedRem',
          outPair0 := x.op0, outPair1 := x.op1,
          seedOut0 := cPtr, seedOut1 := x.C_loc.length }
      ⌜args = [C.cfgP, C.stateP, x.t, cPtr, x.C_loc.length] ∧
        C.StaticOk w ∧ C.Inv w st ∧
        x.seedRem' + stride = st.seedRem ∧
        x.t < st.S.nodeNext ∧ st.S.nActive.getD x.t 0 = 1 ∧ st.S.nIsLeaf.getD x.t 0 = 0 ∧
        x.C_loc.Nodup ∧ x.C_loc.length ≤ C.T ∧
        x.C_loc.toFinset ⊆ (st.locals x.t).S.toHGraph.edges ∧
        2 ≤ x.C_loc.length ∧
        2 ≤ ((st.locals x.t).S.toHGraph.compl x.C_loc.toFinset).card ∧
        (st.locals x.t).S.toHGraph.IsDoublyWellLinked x.C_loc.toFinset ∧
        (st.locals x.t).S.toHGraph.lam x.C_loc.toFinset ≤ max C.kB C.r⌝ *
      C.stateAssn stMid * Assn.list cPtr x.C_loc
  post := fun x args result =>
    let C := x.C
    ⨆ (cPtr : ℕ) (st' : ConnChipLoopState),
      ⌜args = [C.cfgP, C.stateP, x.t, cPtr, x.C_loc.length] ∧
        result = 0 ∧ C.Inv w st' ∧ C.budget st' < C.budget x.st⌝ *
      C.stateAssn st'

private def stateFixedRest (C : ConnChipCfg) (st : ConnChipLoopState) : Assn :=
  (C.outPairP ↦ st.outPair0) * (C.outPairP + 1 ↦ st.outPair1) *
  Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.cntP (List.replicate (C.s + 2) 0) *
  (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
  Assn.tank st.seedPtr st.seedRem

private lemma stateAssn_open_split (C : ConnChipCfg) (st : ConnChipLoopState) :
    C.stateAssn st =
      Assn.list C.cfgP C.cfgList *
      (C.stateP ↦ st.seedPtr) * (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr) *
      sbdAssn C.L st.S *
      Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
      Assn.list C.descTableP st.descTable *
      Assn.list C.fwdTableP st.fwdTable *
      Assn.list C.reverseP st.reverse *
      connChipRegistryAssn st.S st.locals st.S.nodeNext *
      Assn.tank st.localPtr st.localRem *
      Assn.tank st.fwdPtr st.fwdRem *
      Assn.list C.cArBufP st.cArBuf *
      Assn.list C.vOutP st.vOut *
      Assn.list C.bdOutP st.bdOut *
      Assn.list C.gBdOutP st.gBdOut *
      Assn.list C.touchedP st.touched *
      Assn.list C.mapOutP st.mapOut *
      (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
      (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
      (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5) *
      stateFixedRest C st := by
  unfold ConnChipCfg.stateAssn stateFixedRest
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]
  ac_rfl

private def splitWorkRest (C : ConnChipCfg) (st : ConnChipLoopState) : Assn :=
  sbdAssn C.L st.S *
  Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
  Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
  Assn.list C.reverseP st.reverse *
  Assn.tank st.localPtr st.localRem *
  Assn.tank st.fwdPtr st.fwdRem *
  Assn.list C.cArBufP st.cArBuf *
  Assn.list C.vOutP st.vOut *
  Assn.list C.bdOutP st.bdOut *
  Assn.list C.gBdOutP st.gBdOut *
  Assn.list C.touchedP st.touched *
  Assn.list C.mapOutP st.mapOut *
  (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
  (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
  (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5) *
  stateFixedRest C st

private lemma stateAssn_open_split_head (C : ConnChipCfg) (st : ConnChipLoopState) :
    C.stateAssn st =
      Assn.list C.cfgP C.cfgList *
      (C.stateP ↦ st.seedPtr) * (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr) *
      Assn.list C.descTableP st.descTable *
      Assn.list C.fwdTableP st.fwdTable *
      connChipRegistryAssn st.S st.locals st.S.nodeNext *
      splitWorkRest C st := by
  rw [stateAssn_open_split]
  unfold splitWorkRest
  ac_rfl

private def splitPostQueueRest (C : ConnChipCfg) (st : ConnChipLoopState) : Assn :=
  Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
  Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
  Assn.list C.reverseP st.reverse *
  Assn.tank st.fwdPtr st.fwdRem *
  Assn.list C.gBdOutP st.gBdOut *
  Assn.list C.touchedP st.touched *
  (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
  (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5) *
  stateFixedRest C st

private lemma splitWorkRest_open_local (C : ConnChipCfg) (st : ConnChipLoopState) :
    splitWorkRest C st =
      sbdAssn C.L st.S *
      Assn.tank st.localPtr st.localRem *
      Assn.list C.cArBufP st.cArBuf *
      Assn.list C.vOutP st.vOut *
      Assn.list C.bdOutP st.bdOut *
      Assn.list C.mapOutP st.mapOut *
      (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
      splitPostQueueRest C st := by
  unfold splitWorkRest splitPostQueueRest
  ac_rfl

/-- Pure arithmetic bounds needed to invoke `connChipSplitStep` from `ConnChipCfg.StaticOk` +
`ConnChipCfg.Inv`. Proved outside the `SE` proof context so `omega` runs instantaneously. -/
private structure DoSplitStepBounds (C : ConnChipCfg) (w t eNew : ℕ)
    (st : ConnChipLoopState) (C_loc C_ar vOut2 bdOut2 mapOutPre : List ℕ) : Prop where
  hCar_len : C_ar.length = C_loc.length
  hCar_nd : C_ar.Nodup
  hCar_sub : ∀ e ∈ C_ar, e ∈ st.S.torsoEdgeSet t
  hCar_ge2 : 2 ≤ C_ar.length
  hCar_deg_le : C_ar.length + 2 ≤ st.S.nDeg.getD t 0
  hSpCapN : st.S.nodeNext + 1 ≤ st.S.capN
  hSpCapTE : st.S.teNext + 1 ≤ st.S.capTE
  hSpCapA : st.S.adhNext + (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ st.S.capA
  hSpCapV : st.S.vNext + 2 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ st.S.hg.capV
  hSpCapE : st.S.hg.edgeNext + C_ar.length + 2 ≤ st.S.hg.capE
  hSpCapI : st.S.hg.incNext + 3 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ st.S.hg.capI
  hSpTotI : st.S.hg.totalInc + 3 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum < 2 ^ w
  hSpVDeg : ∀ lv < st.S.hg.capV, st.S.hg.vDeg.getD lv 0 + C_ar.length + 3 < 2 ^ w
  hSpNSize : st.S.nSize.getD t 0 + (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
  hSpVOut_le : (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ vOut2.length
  hSpBdOut_le : (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ bdOut2.length
  hSpGBd_le : (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ st.gBdOut.length
  hSpTouched : 2 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ st.touched.length
  hSpMap_le : C_ar.length ≤ mapOutPre.length
  hSpSumFit : C_ar.length + 2 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
  hSpW1 : st.S.nodeNext + 1 < 2 ^ w
  hSpW2 : 2 * (st.S.teNext + 1) < 2 ^ w
  hSpW3 : st.S.adhNext + (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum < 2 ^ w
  hSpW4 : st.S.vNext + 2 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
  hSpW5 : 2 * (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
  hSpW6 : st.S.hg.numEdges + 4 < 2 ^ w
  hSpW_car : C.cArBufP + C_ar.length < 2 ^ w
  hSpW_vOut : C.vOutP + vOut2.length < 2 ^ w
  hSpW_bdOut : C.bdOutP + bdOut2.length < 2 ^ w
  hSpW_gBd : C.gBdOutP + st.gBdOut.length < 2 ^ w
  hSpW_tc : C.touchedP + st.touched.length < 2 ^ w
  hSpW_mo : C.mapOutP + mapOutPre.length < 2 ^ w
  hSpW_o2 : C.scratchHdrP + 2 + 2 < 2 ^ w
  hSpW_om2 : C.scratchHdrP + 4 + 2 < 2 ^ w
  hSp_parIdx : eNew < (st.locals t).F.length
  hSp_chIdx : C_ar.length < (List.replicate (2 * (C_loc.length + 1)) 0).length
  hSp_revCap : st.S.hg.capE ≤ st.reverse.length
  hSp_chW : st.fwdPtr + (List.replicate (2 * (C_loc.length + 1)) 0).length < 2 ^ w
  hSp_revW : C.reverseP + st.reverse.length < 2 ^ w

private lemma mkDoSplitStepBounds {C : ConnChipCfg} {w t eNew : ℕ}
    {st : ConnChipLoopState} {C_loc vOut2 bdOut2 mapOutPre : List ℕ}
    (hS : C.StaticOk w) (hI : C.Inv w st)
    (ht_lt : t < st.S.nodeNext) (ht_act : st.S.nActive.getD t 0 = 1) (ht_int : st.S.nIsLeaf.getD t 0 = 0)
    (hC_nd : C_loc.Nodup) (hC_len : C_loc.length ≤ C.T)
    (hC_sub : C_loc.toFinset ⊆ (st.locals t).S.toHGraph.edges)
    (hC_ge2 : 2 ≤ C_loc.length)
    (hC_compl : 2 ≤ ((st.locals t).S.toHGraph.compl C_loc.toFinset).card)
    (hSp_eNew : eNew = (st.locals t).S.edgeNext)
    (hvOut2_len : vOut2.length = C.T * C.r) (hbdOut2_len : bdOut2.length = C.T * C.r)
    (hmapOutPre_len : mapOutPre.length = C.T) :
    DoSplitStepBounds C w t eNew st C_loc (C_loc.map fun e => (st.locals t).F.getD e 0)
      vOut2 bdOut2 mapOutPre := by
  wr_set E_t := st.locals t
  wr_set C_ar := C_loc.map fun e => E_t.F.getD e 0
  have hV := hI.hVA.1
  have ht_cap : t < st.S.capN := lt_of_lt_of_le ht_lt hV.nodeNext_le
  have hOk_t := hI.hLocals t ht_lt ht_act ht_int
  have hSplits_lt : st.splitsDone < C.m := hI.splitsDone_lt hS
  have hC_sub_list : ∀ e ∈ C_loc, e ∈ E_t.S.toHGraph.edges := fun e he => hC_sub (List.mem_toFinset.mpr he)
  have hWork := connChipLocal_map_work hV ht_cap ht_act ht_int hOk_t hC_sub_list
  have hSumAr_le : (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ C.T * C.r := by
    rw [hWork.1]; exact hWork.2.1.trans (Nat.mul_le_mul_right C.r hC_len)
  have hCar_len : C_ar.length = C_loc.length := List.length_map _
  have hsd : (E_t.S.toHGraph.edges \ C_loc.toFinset).card + C_loc.length = E_t.S.numEdges := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
    rw [List.toFinset_card_of_nodup hC_nd, ← hOk_t.hV.numEdges_eq] at h1
    exact h1
  have hC_compl' : 2 ≤ (E_t.S.toHGraph.edges \ C_loc.toFinset).card := hC_compl
  have hDone_lt : E_t.done < E_t.allocated :=
    connChipLocal_done_lt_allocated hOk_t.hBudget (by
      have hsd' : (E_t.S.toHGraph.edges \ C_loc.toFinset).card + C_loc.length = (st.locals t).S.numEdges := hsd
      wr_omega)
  have ht_deg_eq : st.S.nDeg.getD t 0 = E_t.S.numEdges := by
    let tN : st.S.ActiveNode := ⟨t, ht_cap, ht_act⟩
    have ht_deg : 2 ≤ st.S.activeTree.degree tN := by
      by_contra hlt
      have := (hV.leaf_flag tN).1.mpr (by wr_omega)
      change st.S.nIsLeaf.getD t 0 = 1 at this; wr_omega
    have hnd_h : (st.S.nodeHalfEdges t).Nodup := (hV.node_dll t ht_cap ht_act).1.nodup
    have hnd_e : ((st.S.nodeHalfEdges t).map fun h => st.S.hTorsoE.getD h 0).Nodup :=
      List.Nodup.map_on (fun h₁ hh₁ h₂ hh₂ heq => by
        have h1' := (hV.arena_edge_of_half tN ht_deg h₁ hh₁).2.1
        have h2' := (hV.arena_edge_of_half tN ht_deg h₂ hh₂).2.1
        rw [heq] at h1'; exact h1'.symm.trans h2') hnd_h
    have hcard : (st.S.torsoEdgeSet t).card = (st.S.nodeHalfEdges t).length := by
      unfold SBDState.torsoEdgeSet
      rw [List.toFinset_card_of_nodup hnd_e, List.length_map]
    have hlen : (st.S.nodeHalfEdges t).length = st.S.nDeg.getD t 0 := (hV.node_dll t ht_cap ht_act).2.1
    have h1 : (st.S.torsoEdgeSet t).card = E_t.S.numEdges := by
      rw [← hOk_t.hEdges, Finset.card_image_of_injOn hOk_t.hEdgeInj, ← hOk_t.hV.numEdges_eq]
    wr_omega
  have hRem1 : 1 ≤ C.m - st.splitsDone := by wr_omega
  have h2Tr : 2 * C.T * C.r = 2 * (C.T * C.r) := by ring
  have h3Tr : 3 * C.T * C.r = 3 * (C.T * C.r) := by ring
  have hCapFit := hI.hCapFit
  refine {
    hCar_len := hCar_len
    hCar_nd := List.Nodup.map_on (fun a ha b hb heq =>
      hOk_t.hEdgeInj (hC_sub_list a ha) (hC_sub_list b hb) heq) hC_nd
    hCar_sub := fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [← hOk_t.hEdges]; exact Finset.mem_image_of_mem _ (hC_sub_list e₀ he₀)
    hCar_ge2 := by wr_omega
    hCar_deg_le := by wr_omega
    hSpCapN := by have := hI.hRemCapN; wr_omega
    hSpCapTE := by have := hI.hRemCapTE; wr_omega
    hSpCapA := by
      have h1 := hI.hRemCapA
      have h2 : C.T * C.r ≤ (C.m - st.splitsDone) * (C.T * C.r) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpCapV := by
      have h1 := hI.hRemCapV
      have h2 : 2 * C.T * C.r ≤ (C.m - st.splitsDone) * (2 * C.T * C.r) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpCapE := by
      have h1 := hI.hRemCapE
      have h2 : C.T + 2 ≤ (C.m - st.splitsDone) * (C.T + 2) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpCapI := by
      have h1 := hI.hRemCapI
      have h2 : 3 * C.T * C.r ≤ (C.m - st.splitsDone) * (3 * C.T * C.r) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpTotI := by
      have h1 := hI.hRemTotI
      have h2 : 3 * C.T * C.r ≤ (C.m - st.splitsDone) * (3 * C.T * C.r) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpVDeg := fun lv hlv => by
      have h1 := hI.hRemDeg lv hlv
      have h2 : C.T + 2 ≤ (C.m - st.splitsDone) * (C.T + 2) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpNSize := by
      have h1 := connChipLocal_nSize_le hI.hVA ht_cap ht_act ht_int hOk_t
      have h2 := hS.hSize_fit; wr_omega
    hSpVOut_le := by wr_omega
    hSpBdOut_le := by wr_omega
    hSpGBd_le := by have := hI.hgBdOutLen; wr_omega
    hSpTouched := by have := hI.htouchedLen; wr_omega
    hSpMap_le := by wr_omega
    hSpSumFit := by have := hS.hT_sum_fit; wr_omega
    hSpW1 := by have := hI.hRemCapN; wr_omega
    hSpW2 := by have := hI.hRemCapTE; wr_omega
    hSpW3 := by
      have h1 := hI.hRemCapA
      have h2 : C.T * C.r ≤ (C.m - st.splitsDone) * (C.T * C.r) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpW4 := by
      have h1 := hI.hRemCapV
      have h2 : 2 * C.T * C.r ≤ (C.m - st.splitsDone) * (2 * C.T * C.r) := Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSpW5 := by have := hS.hT_sum_fit; wr_omega
    hSpW6 := by have := hI.hRemNumE; wr_omega
    hSpW_car := by have := hS.hcArAddr; wr_omega
    hSpW_vOut := by rw [hvOut2_len]; exact hS.hvOutAddr
    hSpW_bdOut := by rw [hbdOut2_len]; exact hS.hbdOutAddr
    hSpW_gBd := by rw [hI.hgBdOutLen]; exact hS.hgBdOutAddr
    hSpW_tc := by rw [hI.htouchedLen]; exact hS.htouchedAddr
    hSpW_mo := by rw [hmapOutPre_len]; exact hS.hmapOutAddr
    hSpW_o2 := by have := hS.hscratchHdrAddr; wr_omega
    hSpW_om2 := by have := hS.hscratchHdrAddr; wr_omega
    hSp_parIdx := by
      rw [hSp_eNew, hOk_t.hF_len, hOk_t.hCapE, hOk_t.hEdgeNext]
      exact connChipLocal_edge_room hDone_lt
    hSp_chIdx := by rw [List.length_replicate]; wr_omega
    hSp_revCap := by rw [hI.hRevLen]
    hSp_chW := by
      rw [List.length_replicate]
      have h1 := hI.hFwdTank; have h2 := hI.hFwdAddr
      have h3 : 2 * (C.T + 1) ≤ (C.m - st.splitsDone) * (2 * (C.T + 1)) :=
        Nat.le_mul_of_pos_left _ hRem1
      wr_omega
    hSp_revW := by rw [hI.hRevLen]; exact hI.hRevAddr
  }

private def doSplitBox (C : ConnChipCfg) (st : ConnChipLoopState) (seedPtr' : ℕ)
    (restReg : Assn) (E_t : ConnChipLocalEntry) (S_par S_child : HGState)
    (childL : HGLayout) (childSpace : ℕ) (C_loc : List ℕ) (fixed : Assn) : Assn :=
  Assn.list C.cfgP C.cfgList *
  (C.stateP ↦ seedPtr') * (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr) *
  Assn.list C.descTableP st.descTable *
  Assn.list C.fwdTableP st.fwdTable *
  connChipRegBox restReg *
  hgAssn E_t.L S_par *
  hgAssn childL S_child *
  Assn.tank (st.localPtr + childSpace) (st.localRem - childSpace) *
  Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) *
  Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
  Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
  Assn.tank (st.fwdPtr + 2 * (C_loc.length + 1)) (st.fwdRem - 2 * (C_loc.length + 1)) *
  fixed

private lemma doSplitBox_eq (C : ConnChipCfg) (st : ConnChipLoopState) (seedPtr' : ℕ)
    (restReg : Assn) (E_t : ConnChipLocalEntry) (S_par S_child : HGState)
    (childL : HGLayout) (childSpace : ℕ) (C_loc : List ℕ) (fixed : Assn) :
    Assn.list C.cfgP C.cfgList *
    (C.stateP ↦ seedPtr') * (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr) *
    Assn.list C.descTableP st.descTable *
    Assn.list C.fwdTableP st.fwdTable *
    connChipRegBox restReg *
    hgAssn E_t.L S_par *
    hgAssn childL S_child *
    Assn.tank (st.localPtr + childSpace) (st.localRem - childSpace) *
    Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) *
    Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
    Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
    Assn.tank (st.fwdPtr + 2 * (C_loc.length + 1)) (st.fwdRem - 2 * (C_loc.length + 1)) *
    fixed =
    doSplitBox C st seedPtr' restReg E_t S_par S_child childL childSpace C_loc fixed := rfl

private def doSplitKeepBox (C : ConnChipCfg) (st : ConnChipLoopState) (seedPtr' : ℕ)
    (restReg : Assn) (E_t : ConnChipLocalEntry) (S_par S_child : HGState)
    (childL : HGLayout) (childSpace : ℕ) (C_loc : List ℕ) (fixed : Assn) : Assn :=
  Assn.list C.cfgP C.cfgList *
  (C.stateP ↦ seedPtr') *
  connChipRegBox restReg *
  hgAssn E_t.L S_par *
  hgAssn childL S_child *
  Assn.tank (st.localPtr + childSpace) (st.localRem - childSpace) *
  Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) *
  Assn.tank (st.fwdPtr + 2 * (C_loc.length + 1)) (st.fwdRem - 2 * (C_loc.length + 1)) *
  fixed

private lemma doSplitBox_to_keep (C : ConnChipCfg) (st : ConnChipLoopState) (seedPtr' : ℕ)
    (restReg : Assn) (E_t : ConnChipLocalEntry) (S_par S_child : HGState)
    (childL : HGLayout) (childSpace : ℕ) (C_loc : List ℕ) (fixed : Assn) :
    doSplitBox C st seedPtr' restReg E_t S_par S_child childL childSpace C_loc fixed =
      doSplitKeepBox C st seedPtr' restReg E_t S_par S_child childL childSpace C_loc fixed *
      (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr) *
      Assn.list C.descTableP st.descTable *
      Assn.list C.fwdTableP st.fwdTable *
      Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) := by
  unfold doSplitBox doSplitKeepBox
  ac_rfl

private def doSplitFinBox (C : ConnChipCfg) (vOut bdOut gBdOut touched : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) (parentP : ℕ) (parentF : List ℕ)
    (childP : ℕ) (childF : List ℕ) (reverse : List ℕ) : Assn :=
  Assn.list C.vOutP vOut * Assn.list C.bdOutP bdOut * Assn.list C.gBdOutP gBdOut *
  Assn.list C.touchedP touched *
  (C.scratchHdrP ↦ a0) * (C.scratchHdrP + 1 ↦ a1) *
  (C.scratchHdrP + 2 ↦ b0) * (C.scratchHdrP + 3 ↦ b1) *
  (C.scratchHdrP + 4 ↦ c0) * (C.scratchHdrP + 5 ↦ c1) *
  Assn.list parentP parentF * Assn.list childP childF * Assn.list C.reverseP reverse

private lemma doSplitFinBox_eq (C : ConnChipCfg) (vOut bdOut gBdOut touched : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ) (parentP : ℕ) (parentF : List ℕ)
    (childP : ℕ) (childF : List ℕ) (reverse : List ℕ) :
    Assn.list C.vOutP vOut * Assn.list C.bdOutP bdOut * Assn.list C.gBdOutP gBdOut *
    Assn.list C.touchedP touched *
    (C.scratchHdrP ↦ a0) * (C.scratchHdrP + 1 ↦ a1) *
    (C.scratchHdrP + 2 ↦ b0) * (C.scratchHdrP + 3 ↦ b1) *
    (C.scratchHdrP + 4 ↦ c0) * (C.scratchHdrP + 5 ↦ c1) *
    Assn.list parentP parentF * Assn.list childP childF * Assn.list C.reverseP reverse =
    doSplitFinBox C vOut bdOut gBdOut touched a0 a1 b0 b1 c0 c1 parentP parentF childP childF reverse := rfl

private lemma doSplit_reassemble_state (C : ConnChipCfg) (st st' : ConnChipLoopState)
    (restReg : Assn) (E_t : ConnChipLocalEntry) (S_par S_child : HGState)
    (childL childL' : HGLayout) (childSpace childSpace' : ℕ) (C_loc C_ar : List ℕ)
    (fixed : Assn)
    (S2 : SBDState) (vOut bdOut gBdOut touched mapOut descTab fwdTab : List ℕ)
    (a0 a1 b0 b1 c0 c1 : ℕ)
    (parentF' childF' childF_raw reverse_raw : List ℕ)
    (hQ : List (ℕ × ℕ)) (hlocVal : ℕ)
    (hS2 : S2 = st'.S) (hvO : vOut = st'.vOut) (hbdO : bdOut = st'.bdOut)
    (hgBd : gBdOut = st'.gBdOut) (htc : touched = st'.touched) (hmo : mapOut = st'.mapOut)
    (hdt : descTab = st'.descTable) (hft : fwdTab = st'.fwdTable)
    (ha0 : a0 = st'.sh0) (ha1 : a1 = st'.sh1) (hb0 : b0 = st'.sh2)
    (hb1 : b1 = st'.sh3) (hc0 : c0 = st'.sh4) (hc1 : c1 = st'.sh5)
    (hseedP : st'.seedPtr = st.seedPtr + connChipSeedStride C.s C.kB C.r)
    (hlocP : st'.localPtr = st.localPtr + childSpace')
    (hlocR : st'.localRem = st.localRem - childSpace')
    (hfwdP : st'.fwdPtr = st.fwdPtr + 2 * (C_loc.length + 1))
    (hfwdR : st'.fwdRem = st.fwdRem - 2 * (C_loc.length + 1))
    (hqHd : st'.qHd = st.qHd)
    (hchildL : childL = childL')
    (hchildSp : childSpace = childSpace')
    (hchildF : childF_raw = childF')
    (hrev : reverse_raw = st'.reverse)
    (hfixed : fixed = stateFixedRest C st')
    (hcAr : Assn.list C.cArBufP C_ar * Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) =
      Assn.list C.cArBufP st'.cArBuf)
    (hreg : connChipRegBox restReg * hgAssn E_t.L S_par * Assn.list E_t.fwdP parentF' *
      hgAssn childL' S_child * Assn.list st.fwdPtr childF' =
      connChipRegistryAssn st'.S st'.locals st'.S.nodeNext)
    (hQ_eq : hQ = st'.Q)
    (hlocVal_eq : hlocVal = st'.localPtr) :
    connChipRegBox (doSplitKeepBox C st (st.seedPtr + connChipSeedStride C.s C.kB C.r) restReg E_t S_par S_child
      childL childSpace C_loc fixed) *
    connChipRegBox (doSplitFinBox C vOut bdOut gBdOut touched a0 a1 b0 b1 c0 c1
      E_t.fwdP parentF' st.fwdPtr childF_raw reverse_raw) *
    sbdAssn C.L S2 *
    Assn.list C.cArBufP C_ar *
    Assn.list C.mapOutP mapOut *
    Assn.list C.descTableP descTab *
    Assn.list C.fwdTableP fwdTab *
    (C.stateP + 1 ↦ hlocVal) *
    (C.stateP + 2 ↦ st.fwdPtr + 2 * (C_loc.length + 1)) *
    Assn.queue C.nodeQ C.qCap st.qHd (hQ.map Prod.fst) *
    Assn.queue C.edgeQ C.qCap st.qHd (hQ.map Prod.snd) =
    C.stateAssn st' := by
  subst hS2 hvO hbdO hgBd htc hmo hdt hft ha0 ha1 hb0 hb1 hc0 hc1 hchildL hchildSp hchildF hrev hfixed hQ_eq hlocVal_eq
  rw [stateAssn_open_split C st']
  unfold connChipRegBox doSplitKeepBox doSplitFinBox
  rw [← hseedP, ← hlocP, ← hlocR, ← hfwdP, ← hfwdR, ← hqHd]
  wr_set A1 := Assn.list C.cfgP C.cfgList * (C.stateP ↦ st'.seedPtr) *
    (C.stateP + 1 ↦ st'.localPtr) * (C.stateP + 2 ↦ st'.fwdPtr)
  wr_set A2 := sbdAssn C.L st'.S *
    Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
    Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
    Assn.list C.descTableP st'.descTable * Assn.list C.fwdTableP st'.fwdTable *
    Assn.list C.reverseP st'.reverse
  wr_set A3 := Assn.tank st'.localPtr st'.localRem * Assn.tank st'.fwdPtr st'.fwdRem
  wr_set A4 := Assn.list C.vOutP st'.vOut * Assn.list C.bdOutP st'.bdOut *
    Assn.list C.gBdOutP st'.gBdOut * Assn.list C.touchedP st'.touched *
    Assn.list C.mapOutP st'.mapOut
  wr_set A5 := (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
    (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
    (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5) *
    stateFixedRest C st'
  wr_set R1 := connChipRegBox restReg * hgAssn E_t.L S_par * hgAssn childL S_child
  wr_set R2 := Assn.list E_t.fwdP parentF' * Assn.list st.fwdPtr childF_raw
  have hkeep :
      Assn.list C.cfgP C.cfgList * (C.stateP ↦ st'.seedPtr) * connChipRegBox restReg *
        hgAssn E_t.L S_par * hgAssn childL S_child * Assn.tank st'.localPtr st'.localRem *
        Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) *
        Assn.tank st'.fwdPtr st'.fwdRem * stateFixedRest C st' =
      Assn.list C.cfgP C.cfgList * (C.stateP ↦ st'.seedPtr) * R1 * A3 *
        Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) * stateFixedRest C st' := by
    dsimp only [R1, A3]; ac_rfl
  have hfin :
      Assn.list C.vOutP st'.vOut * Assn.list C.bdOutP st'.bdOut * Assn.list C.gBdOutP st'.gBdOut *
        Assn.list C.touchedP st'.touched *
        (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
        (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
        (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5) *
        Assn.list E_t.fwdP parentF' * Assn.list st.fwdPtr childF_raw * Assn.list C.reverseP st'.reverse =
      (Assn.list C.vOutP st'.vOut * Assn.list C.bdOutP st'.bdOut *
        Assn.list C.gBdOutP st'.gBdOut * Assn.list C.touchedP st'.touched) *
      ((C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
        (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
        (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5)) *
      R2 * Assn.list C.reverseP st'.reverse := by
    dsimp only [R2]; ac_rfl
  have hrhs :
      Assn.list C.cfgP C.cfgList *
        (C.stateP ↦ st'.seedPtr) * (C.stateP + 1 ↦ st'.localPtr) * (C.stateP + 2 ↦ st'.fwdPtr) *
        sbdAssn C.L st'.S *
        Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
        Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) *
        Assn.list C.descTableP st'.descTable * Assn.list C.fwdTableP st'.fwdTable *
        Assn.list C.reverseP st'.reverse *
        connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
        Assn.tank st'.localPtr st'.localRem * Assn.tank st'.fwdPtr st'.fwdRem *
        Assn.list C.cArBufP st'.cArBuf *
        Assn.list C.vOutP st'.vOut * Assn.list C.bdOutP st'.bdOut *
        Assn.list C.gBdOutP st'.gBdOut * Assn.list C.touchedP st'.touched *
        Assn.list C.mapOutP st'.mapOut *
        (C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
        (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
        (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5) *
        stateFixedRest C st' =
      A1 * A2 * connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
        A3 * Assn.list C.cArBufP st'.cArBuf * A4 * A5 := by
    dsimp only [A1, A2, A3, A4, A5]; simp only [mul_assoc]
  rw [hkeep, hfin, hrhs]
  have hreg' : R1 * R2 = connChipRegistryAssn st'.S st'.locals st'.S.nodeNext := by
    rw [← hreg]; dsimp only [R1, R2]; ac_rfl
  have hstep :
      (Assn.list C.cfgP C.cfgList * (C.stateP ↦ st'.seedPtr) * R1 * A3 *
        Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) * stateFixedRest C st') *
      ((Assn.list C.vOutP st'.vOut * Assn.list C.bdOutP st'.bdOut *
        Assn.list C.gBdOutP st'.gBdOut * Assn.list C.touchedP st'.touched) *
       ((C.scratchHdrP ↦ st'.sh0) * (C.scratchHdrP + 1 ↦ st'.sh1) *
        (C.scratchHdrP + 2 ↦ st'.sh2) * (C.scratchHdrP + 3 ↦ st'.sh3) *
        (C.scratchHdrP + 4 ↦ st'.sh4) * (C.scratchHdrP + 5 ↦ st'.sh5)) *
       R2 * Assn.list C.reverseP st'.reverse) *
      sbdAssn C.L st'.S * Assn.list C.cArBufP C_ar * Assn.list C.mapOutP st'.mapOut *
      Assn.list C.descTableP st'.descTable * Assn.list C.fwdTableP st'.fwdTable *
      (C.stateP + 1 ↦ st'.localPtr) * (C.stateP + 2 ↦ st'.fwdPtr) *
      Assn.queue C.nodeQ C.qCap st'.qHd (st'.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st'.qHd (st'.Q.map Prod.snd) =
      A1 * A2 * (R1 * R2) * A3 *
      (Assn.list C.cArBufP C_ar * Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length)) *
      A4 * A5 := by
    dsimp only [A1, A2, A4, A5]; ac_rfl
  rw [hstep, hreg', hcAr]

/-- Single bundled precondition for `connChipSplitStep` so `sep_step` discharges all 40 side
conditions in one `assumption` check without unfolding `sbdSplitSpec`. -/
private structure SplitFlatOk (w : ℕ) (x : ConnChipSplitStepIn)
    (cP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P parentP childP reverseP : ℕ) : Prop where
  hparIdx : x.parentLocal < x.parent.length
  hchIdx : x.C.length < x.child.length
  hrevCap : x.S.hg.capE ≤ x.reverse.length
  hparW : parentP + x.parent.length < 2 ^ w
  hchW : childP + x.child.length < 2 ^ w
  hrevW : reverseP + x.reverse.length < 2 ^ w
  hVA : x.S.ValidAdh x.G
  ht_cap : x.t < x.S.capN
  ht_act : x.S.nActive.getD x.t 0 = 1
  ht_int : x.S.nIsLeaf.getD x.t 0 = 0
  hC_nd : x.C.Nodup
  hC_sub : ∀ e ∈ x.C, e ∈ x.S.torsoEdgeSet x.t
  hC_ge2 : 2 ≤ x.C.length
  hC_deg : x.C.length + 2 ≤ x.S.nDeg.getD x.t 0
  hCapN : x.S.nodeNext + 1 ≤ x.S.capN
  hCapTE : x.S.teNext + 1 ≤ x.S.capTE
  hCapA : x.S.adhNext + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.capA
  hCapV : x.S.vNext + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.hg.capV
  hCapE : x.S.hg.edgeNext + x.C.length + 2 ≤ x.S.hg.capE
  hCapI : x.S.hg.incNext + 3 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.hg.capI
  hvOut_le : (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.vOut.length
  hbdOut_le : (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.bdOut.length
  hgBd_le : (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.gBdOut.length
  htc_le : 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.touched.length
  hmo_le : x.C.length ≤ x.mapOut.length
  hW1 : x.S.nodeNext + 1 < 2 ^ w
  hW2 : 2 * (x.S.teNext + 1) < 2 ^ w
  hW3 : x.S.adhNext + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum < 2 ^ w
  hW4 : x.S.vNext + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
  hW5 : 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w
  hW6 : x.S.hg.numEdges + 4 < 2 ^ w
  hTotI : x.S.hg.totalInc + 3 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum < 2 ^ w
  hVDeg : ∀ lv < x.S.hg.capV, x.S.hg.vDeg.getD lv 0 + x.C.length + 3 < 2 ^ w
  hNSize : x.S.nSize.getD x.t 0 + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
  hSumFit : x.C.length + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w
  hAddrs : x.L.AddrsOk x.S w
  hcW : cP + x.C.length < 2 ^ w
  hvW : vOutP + x.vOut.length < 2 ^ w
  hbdW : bdOutP + x.bdOut.length < 2 ^ w
  hgW : gBdOutP + x.gBdOut.length < 2 ^ w
  htcW : tcP + x.touched.length < 2 ^ w
  hmoW : moP + x.mapOut.length < 2 ^ w
  hohW : ohP + 2 < 2 ^ w
  ho2W : o2P + 2 < 2 ^ w
  hom2W : om2P + 2 < 2 ^ w

private def connChipSplitFlatSpec (w : ℕ) : Spec ConnChipSplitStepIn where
  pre x args := ⨆ (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (parentP : ℕ) (childP : ℕ) (reverseP : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [x.L.descP, x.t, cP, x.C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
        parentP, childP, reverseP, x.parentLocal] ∧
      SplitFlatOk w x cP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P parentP childP reverseP⌝ *
    sbdAssn x.L x.S * Assn.list cP x.C * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
    Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
    (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1) *
    Assn.list parentP x.parent * Assn.list childP x.child * Assn.list reverseP x.reverse
  post := (connChipSplitStepSpec w).post

private lemma pure_eq_one_of {p : Prop} (h : p) : (⌜p⌝ : Assn) = 1 := by
  rw [eq_true h, Assn.pure_true]

private lemma connChipSplitStep_to_flat {w : ℕ} {prog : Program} {splitP : ℕ}
    (hsplit : Meets w prog splitP ((connChipSplitStepSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.S.hg.toHGraph x.C + 100 * x.C.length + 3200)) :
    Meets w prog splitP ((connChipSplitFlatSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.S.hg.toHGraph x.C + 100 * x.C.length + 3200) := by
  refine hsplit.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, connChipSplitFlatSpec, connChipSplitStepSpec, sbdSplitSpec,
    ConnChipSplitStepIn.splitInput]
  refine le_trans (Assn.mul_le_mul_of_le ?_ le_rfl) (Assn.le_mul_gc _)
  intro h c hpre
  simp only [Assn.iSup_apply] at hpre ⊢
  rcases hpre with ⟨cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
    parentP, childP, reverseP, a0, a1, b0, b1, c0, c1', hpre⟩
  simp only [mul_assoc] at hpre
  rw [Assn.pure_mul_apply] at hpre
  rcases hpre with ⟨⟨hargs, hOk⟩, hmem⟩
  refine ⟨cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, parentP, childP, reverseP, ?_⟩
  suffices hle :
      sbdAssn x.L x.S * Assn.list cP x.C * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1') *
      Assn.list parentP x.parent * Assn.list childP x.child * Assn.list reverseP x.reverse ≤
      (⌜args = [x.L.descP, x.t, cP, x.C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
          parentP, childP, reverseP, x.parentLocal] ∧
        x.parentLocal < x.parent.length ∧ x.C.length < x.child.length ∧
        x.S.hg.capE ≤ x.reverse.length ∧
        parentP + x.parent.length < 2 ^ w ∧ childP + x.child.length < 2 ^ w ∧
        reverseP + x.reverse.length < 2 ^ w⌝ *
      (⨆ (cP_1 : ℕ) (vOutP_1 : ℕ) (bdOutP_1 : ℕ) (gBdOutP_1 : ℕ) (tcP_1 : ℕ) (moP_1 : ℕ)
         (ohP_1 : ℕ) (o2P_1 : ℕ) (om2P_1 : ℕ)
         (a0_1 : ℕ) (a1_1 : ℕ) (b0_1 : ℕ) (b1_1 : ℕ) (c0_1 : ℕ) (c1_1 : ℕ),
        ⌜[x.L.descP, x.t, cP, x.C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] =
            [x.L.descP, x.t, cP_1, x.C.length, vOutP_1, bdOutP_1, gBdOutP_1, tcP_1, moP_1, ohP_1, o2P_1, om2P_1] ∧
          x.S.ValidAdh x.G ∧ x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧ x.S.nIsLeaf.getD x.t 0 = 0 ∧
          x.C.Nodup ∧ (∀ e ∈ x.C, e ∈ x.S.torsoEdgeSet x.t) ∧
          2 ≤ x.C.length ∧ x.C.length + 2 ≤ x.S.nDeg.getD x.t 0 ∧
          x.S.nodeNext + 1 ≤ x.S.capN ∧ x.S.teNext + 1 ≤ x.S.capTE ∧
          x.S.adhNext + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.capA ∧
          x.S.vNext + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.hg.capV ∧
          x.S.hg.edgeNext + x.C.length + 2 ≤ x.S.hg.capE ∧
          x.S.hg.incNext + 3 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.hg.capI ∧
          (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.vOut.length ∧
          (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.bdOut.length ∧
          (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.gBdOut.length ∧
          2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.touched.length ∧
          x.C.length ≤ x.mapOut.length ∧
          x.S.nodeNext + 1 < 2 ^ w ∧ 2 * (x.S.teNext + 1) < 2 ^ w ∧
          x.S.adhNext + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum < 2 ^ w ∧
          x.S.vNext + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w ∧
          2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w ∧
          x.S.hg.numEdges + 4 < 2 ^ w ∧
          x.S.hg.totalInc + 3 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum < 2 ^ w ∧
          (∀ lv < x.S.hg.capV, x.S.hg.vDeg.getD lv 0 + x.C.length + 3 < 2 ^ w) ∧
          x.S.nSize.getD x.t 0 + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w ∧
          x.C.length + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w ∧
          x.L.AddrsOk x.S w ∧
          cP_1 + x.C.length < 2 ^ w ∧ vOutP_1 + x.vOut.length < 2 ^ w ∧
          bdOutP_1 + x.bdOut.length < 2 ^ w ∧ gBdOutP_1 + x.gBdOut.length < 2 ^ w ∧
          tcP_1 + x.touched.length < 2 ^ w ∧ moP_1 + x.mapOut.length < 2 ^ w ∧
          ohP_1 + 2 < 2 ^ w ∧ o2P_1 + 2 < 2 ^ w ∧ om2P_1 + 2 < 2 ^ w⌝ *
        sbdAssn x.L x.S * Assn.list cP_1 x.C * Assn.list vOutP_1 x.vOut * Assn.list bdOutP_1 x.bdOut *
        Assn.list gBdOutP_1 x.gBdOut * Assn.list tcP_1 x.touched * Assn.list moP_1 x.mapOut *
        (ohP_1 ↦ a0_1) * (ohP_1 + 1 ↦ a1_1) * (o2P_1 ↦ b0_1) * (o2P_1 + 1 ↦ b1_1) *
        (om2P_1 ↦ c0_1) * (om2P_1 + 1 ↦ c1_1)) *
      Assn.list parentP x.parent * Assn.list childP x.child * Assn.list reverseP x.reverse) by
    have hmem' : (sbdAssn x.L x.S * Assn.list cP x.C * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1') *
      Assn.list parentP x.parent * Assn.list childP x.child * Assn.list reverseP x.reverse) h c := by
      simpa only [mul_assoc] using hmem
    exact hle h c hmem'
  have h1_p : ⌜args = [x.L.descP, x.t, cP, x.C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
      parentP, childP, reverseP, x.parentLocal] ∧
    x.parentLocal < x.parent.length ∧ x.C.length < x.child.length ∧
    x.S.hg.capE ≤ x.reverse.length ∧
    parentP + x.parent.length < 2 ^ w ∧ childP + x.child.length < 2 ^ w ∧
    reverseP + x.reverse.length < 2 ^ w⌝ = 1 :=
    pure_eq_one_of ⟨hargs, hOk.hparIdx, hOk.hchIdx, hOk.hrevCap, hOk.hparW, hOk.hchW, hOk.hrevW⟩
  have h2_p : ⌜[x.L.descP, x.t, cP, x.C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] =
        [x.L.descP, x.t, cP, x.C.length, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
      x.S.ValidAdh x.G ∧ x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧ x.S.nIsLeaf.getD x.t 0 = 0 ∧
      x.C.Nodup ∧ (∀ e ∈ x.C, e ∈ x.S.torsoEdgeSet x.t) ∧
      2 ≤ x.C.length ∧ x.C.length + 2 ≤ x.S.nDeg.getD x.t 0 ∧
      x.S.nodeNext + 1 ≤ x.S.capN ∧ x.S.teNext + 1 ≤ x.S.capTE ∧
      x.S.adhNext + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.capA ∧
      x.S.vNext + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.hg.capV ∧
      x.S.hg.edgeNext + x.C.length + 2 ≤ x.S.hg.capE ∧
      x.S.hg.incNext + 3 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.S.hg.capI ∧
      (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.vOut.length ∧
      (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.bdOut.length ∧
      (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.gBdOut.length ∧
      2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum ≤ x.touched.length ∧
      x.C.length ≤ x.mapOut.length ∧
      x.S.nodeNext + 1 < 2 ^ w ∧ 2 * (x.S.teNext + 1) < 2 ^ w ∧
      x.S.adhNext + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum < 2 ^ w ∧
      x.S.vNext + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w ∧
      2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w ∧
      x.S.hg.numEdges + 4 < 2 ^ w ∧
      x.S.hg.totalInc + 3 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum < 2 ^ w ∧
      (∀ lv < x.S.hg.capV, x.S.hg.vDeg.getD lv 0 + x.C.length + 3 < 2 ^ w) ∧
      x.S.nSize.getD x.t 0 + (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w ∧
      x.C.length + 2 * (x.C.map fun e => (x.S.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w ∧
      x.L.AddrsOk x.S w ∧
      cP + x.C.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
      tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ = 1 :=
    pure_eq_one_of ⟨rfl, hOk.hVA, hOk.ht_cap, hOk.ht_act, hOk.ht_int, hOk.hC_nd, hOk.hC_sub,
      hOk.hC_ge2, hOk.hC_deg, hOk.hCapN, hOk.hCapTE, hOk.hCapA, hOk.hCapV, hOk.hCapE, hOk.hCapI,
      hOk.hvOut_le, hOk.hbdOut_le, hOk.hgBd_le, hOk.htc_le, hOk.hmo_le, hOk.hW1, hOk.hW2,
      hOk.hW3, hOk.hW4, hOk.hW5, hOk.hW6, hOk.hTotI, hOk.hVDeg, hOk.hNSize, hOk.hSumFit,
      hOk.hAddrs, hOk.hcW, hOk.hvW, hOk.hbdW, hOk.hgW, hOk.htcW, hOk.hmoW, hOk.hohW, hOk.ho2W,
      hOk.hom2W⟩
  rw [h1_p, one_mul]
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl) le_rfl
  refine Assn.le_iSup_of cP (Assn.le_iSup_of vOutP (Assn.le_iSup_of bdOutP
    (Assn.le_iSup_of gBdOutP (Assn.le_iSup_of tcP (Assn.le_iSup_of moP
    (Assn.le_iSup_of ohP (Assn.le_iSup_of o2P (Assn.le_iSup_of om2P
    (Assn.le_iSup_of a0 (Assn.le_iSup_of a1 (Assn.le_iSup_of b0
    (Assn.le_iSup_of b1 (Assn.le_iSup_of c0 (Assn.le_iSup_of c1' ?_))))))))))))))
  rw [h2_p, one_mul]

private lemma mkDoSplitTailBounds {C : ConnChipCfg} {w : ℕ} {st : ConnChipLoopState}
    {S'_2 : SBDState} {C_loc mapOut' : List ℕ}
    (hS : C.StaticOk w) (hI : C.Inv w st)
    (hC_len : C_loc.length ≤ C.T)
    (hLenH : S'_2.hTorsoE.length = 2 * st.S.capTE)
    (hAddrsS' : C.L.AddrsOk S'_2 w)
    (hCapTE_eq : S'_2.capTE = st.S.capTE)
    (hMap3_len_T : mapOut'.length = C.T) :
    st.S.nodeNext < st.descTable.length ∧
    st.S.nodeNext < st.fwdTable.length ∧
    C.descTableP + st.S.nodeNext < 2 ^ w ∧
    C.fwdTableP + st.S.nodeNext < 2 ^ w ∧
    C.stateP + 1 < 2 ^ w ∧
    C.stateP + 2 < 2 ^ w ∧
    st.fwdPtr + 2 * (C_loc.length + 1) < 2 ^ w ∧
    C_loc.length + 1 < 2 ^ w ∧
    2 * (C_loc.length + 1) < 2 ^ w ∧
    st.S.teNext + st.S.teNext < S'_2.hTorsoE.length ∧
    st.S.teNext + st.S.teNext + 1 < S'_2.hTorsoE.length ∧
    C.L.hTorsoEP + st.S.teNext < 2 ^ w ∧
    C.L.hTorsoEP + st.S.teNext + st.S.teNext < 2 ^ w ∧
    C.L.hTorsoEP + st.S.teNext + st.S.teNext + 1 < 2 ^ w ∧
    C_loc.length ≤ mapOut'.length ∧
    st.qHd + st.Q.length + C_loc.length + 2 ≤ C.qCap := by
  have hSplits_lt : st.splitsDone < C.m := hI.splitsDone_lt hS
  have htC_cap : st.S.nodeNext < st.S.capN := by
    have := hI.hRemCapN; wr_omega
  have hte_lt : st.S.teNext < st.S.capTE := by
    have := hI.hRemCapTE; wr_omega
  have hht := hAddrsS'.hTorsoEP
  rw [hCapTE_eq] at hht
  have hq3 : (C.T + 2) * st.splitsDone + (C.T + 2) ≤ (C.T + 2) * C.m := by
    have : (C.T + 2) * (st.splitsDone + 1) ≤ (C.T + 2) * C.m :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have hring : (C.T + 2) * (st.splitsDone + 1) = (C.T + 2) * st.splitsDone + (C.T + 2) := by ring
    wr_omega
  have h1 := hI.hDescLen; have h2 := hI.hFwdLen; have h3 := hI.hDescAddr
  have h4 := hI.hFwdTabAddr; have h5 := hS.hstateAddr; have h6 := hI.hFwdAddr
  have h7 := hS.hT_fit; have h8 := hI.hQUsed; have h9 := hS.hqCap
  have h10 := hI.hFwdTank
  have h11 : 2 * (C.T + 1) ≤ (C.m - st.splitsDone) * (2 * (C.T + 1)) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma doSplit_remCred_ok {C : ConnChipCfg} {cLen cArLen wLoc wAr : ℕ}
    (hC_len : cLen ≤ C.T) (hEq : cArLen = cLen)
    (hwLoc : wLoc ≤ C.T * (C.r + 1) + 1)
    (hwAr : wAr ≤ C.T * (C.r + 1) + 1) :
    (70 + (110 * cLen + 30) + 70 + 150 : ℤ) ≤
      (connChipDoSplitCost C : ℤ) - 106 - (25 * cLen + 20 : ℕ) - 5 - (65 * cLen + 50 : ℕ) - 6 -
        (20 : ℕ) - 4 - (1100 * wLoc + 1000 : ℕ) - 10 - (700 * wLoc + 500 : ℕ) - 34 -
        (1700 * wAr + 100 * cArLen + 3200 : ℕ) - 18 := by
  subst hEq
  unfold connChipDoSplitCost
  have hcl : cArLen ≤ C.T * (C.r + 1) := hC_len.trans (Nat.le_mul_of_pos_right _ (by wr_omega))
  wr_omega

private theorem connChipDoSplit_tail {w : ℕ} {prog : Program} {enqP enqEdgesP : ℕ}
    (henq : Meets w prog enqP (connChipEnqueueSpec.withCost fun _ _ => 70))
    (henqE : Meets w prog enqEdgesP
      ((connChipEnqueueEdgesSpec w).withCost fun x _ => 110 * x.2.2.2.2.length + 30))
    {x : ConnChipDoSplitIn} {cPtr : ℕ} {st' : ConnChipLoopState}
    {C_ar mapOut' : List ℕ} {S'_2 : SBDState} {keepBox finBox : Assn}
    {sbdDescP dstCapI nextLocalPtr eNew sbdHdrP teOld hTorsoEP out2P outM2P : ℕ}
    {remCred : ℤ}
    (h17 : 17 < 2 ^ w)
    (htC_desc : x.st.S.nodeNext < x.st.descTable.length)
    (htC_fwd : x.st.S.nodeNext < x.st.fwdTable.length)
    (_hdt_tC : x.C.descTableP + x.st.S.nodeNext < 2 ^ w)
    (_hft_tC : x.C.fwdTableP + x.st.S.nodeNext < 2 ^ w)
    (_hst1 : x.C.stateP + 1 < 2 ^ w)
    (_hst2 : x.C.stateP + 2 < 2 ^ w)
    (hfwd_child_fit : x.st.fwdPtr + 2 * (x.C_loc.length + 1) < 2 ^ w)
    (hC_len_fit : x.C_loc.length + 1 < 2 ^ w)
    (h2cLen_fit : 2 * (x.C_loc.length + 1) < 2 ^ w)
    (hteOld : teOld = x.st.S.teNext)
    (hhTorsoEP : hTorsoEP = x.C.L.hTorsoEP)
    (hte_idx0 : x.st.S.teNext + x.st.S.teNext < S'_2.hTorsoE.length)
    (hte_idx1 : x.st.S.teNext + x.st.S.teNext + 1 < S'_2.hTorsoE.length)
    (hht_w0 : x.C.L.hTorsoEP + x.st.S.teNext < 2 ^ w)
    (hht_w1 : x.C.L.hTorsoEP + x.st.S.teNext + x.st.S.teNext < 2 ^ w)
    (_hht_w2 : x.C.L.hTorsoEP + x.st.S.teNext + x.st.S.teNext + 1 < 2 ^ w)
    (hC_len_map : x.C_loc.length ≤ mapOut'.length)
    (hqRoom : x.st.qHd + x.st.Q.length + x.C_loc.length + 2 ≤ x.C.qCap)
    (hInv_fin : x.C.Inv w st')
    (hBud_fin : x.C.budget st' < x.C.budget x.st)
    (hcred : (70 + (110 * x.C_loc.length + 30) + 70 + 150 : ℤ) ≤ remCred)
    (hreassemble :
      connChipRegBox keepBox * connChipRegBox finBox *
      sbdAssn x.C.L S'_2 * Assn.list x.C.cArBufP C_ar * Assn.list x.C.mapOutP mapOut' *
      Assn.list x.C.descTableP (x.st.descTable.set x.st.S.nodeNext x.st.localPtr) *
      Assn.list x.C.fwdTableP (x.st.fwdTable.set x.st.S.nodeNext x.st.fwdPtr) *
      (x.C.stateP + 1 ↦ nextLocalPtr) *
      (x.C.stateP + 2 ↦ x.st.fwdPtr + 2 * (x.C_loc.length + 1)) *
      Assn.queue x.C.nodeQ x.C.qCap x.st.qHd
        ((x.st.Q ++ [(x.t, S'_2.hTorsoE.getD (2 * x.st.S.teNext) 0)] ++
          (mapOut'.take x.C_loc.length).map (fun e => (x.st.S.nodeNext, e)) ++
          [(x.st.S.nodeNext, S'_2.hTorsoE.getD (2 * x.st.S.teNext + 1) 0)]).map Prod.fst) *
      Assn.queue x.C.edgeQ x.C.qCap x.st.qHd
        ((x.st.Q ++ [(x.t, S'_2.hTorsoE.getD (2 * x.st.S.teNext) 0)] ++
          (mapOut'.take x.C_loc.length).map (fun e => (x.st.S.nodeNext, e)) ++
          [(x.st.S.nodeNext, S'_2.hTorsoE.getD (2 * x.st.S.teNext + 1) 0)]).map Prod.snd) =
      x.C.stateAssn st') :
    SE w prog
      ["cfgP", "stateP", "t", "cPtr", "cLen", "sbdDescP", "nodeQ", "edgeQ", "descTableP",
       "fwdTableP", "reverseP", "r", "cArBufP", "vOutP", "bdOutP", "gBdOutP", "touchedP",
       "mapOutP", "scratchHdrP", "descP", "fwdP", "localPtr", "fwdPtr", "z", "dstCapI",
       "nextLocalPtr", "eNew", "sbdHdrP", "teOld", "hTorsoEP", "out2P", "outM2P", "tC",
       "pArena", "cArena"]
      [x.C.cfgP, x.C.stateP, x.t, cPtr, x.C_loc.length, sbdDescP, x.C.nodeQ, x.C.edgeQ,
       x.C.descTableP, x.C.fwdTableP, x.C.reverseP, x.C.r, x.C.cArBufP, x.C.vOutP, x.C.bdOutP,
       x.C.gBdOutP, x.C.touchedP, x.C.mapOutP, x.C.scratchHdrP, (x.st.locals x.t).L.descP,
       (x.st.locals x.t).fwdP, x.st.localPtr, x.st.fwdPtr, 0, dstCapI, nextLocalPtr, eNew,
       sbdHdrP, teOld, hTorsoEP, out2P, outM2P, x.st.S.nodeNext, 0, 0]
      remCred
      [connChipRegBox keepBox,
       x.C.stateP + 1 ↦ x.st.localPtr,
       x.C.stateP + 2 ↦ x.st.fwdPtr,
       Assn.list x.C.descTableP x.st.descTable,
       Assn.list x.C.fwdTableP x.st.fwdTable,
       Assn.queue x.C.nodeQ x.C.qCap x.st.qHd (x.st.Q.map Prod.fst),
       Assn.queue x.C.edgeQ x.C.qCap x.st.qHd (x.st.Q.map Prod.snd),
       sbdAssn x.C.L S'_2,
       Assn.list x.C.cArBufP C_ar,
       connChipRegBox finBox,
       Assn.list x.C.mapOutP mapOut']
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 8) (Expr.reg 32)) (Expr.reg 21) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 32)) (Expr.reg 22) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 1)) (Expr.reg 25) ;;
        Stmt.store (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 2))
          (Expr.bin BinOp.add (Expr.reg 22)
            (Expr.bin BinOp.mul (Expr.const 2) (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)))) ;;
        Stmt.assign 33 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 29) (Expr.reg 28)) (Expr.reg 28)).load ;;
        Stmt.assign 34
          (Expr.bin BinOp.add
            (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 29) (Expr.reg 28)) (Expr.reg 28))
            (Expr.const 1)).load ;;
        Stmt.call 23 enqP [Expr.reg 6, Expr.reg 7, Expr.reg 2, Expr.reg 33] ;;
        Stmt.call 23 enqEdgesP [Expr.reg 6, Expr.reg 7, Expr.reg 32, Expr.reg 17, Expr.reg 4] ;;
        Stmt.call 23 enqP [Expr.reg 6, Expr.reg 7, Expr.reg 32, Expr.reg 34] ;;
        Stmt.ret (Expr.const 0))
      (fun o _ => ((connChipDoSplitSpec w).withCost fun x _ => connChipDoSplitCost x.C).post x
        [x.C.cfgP, x.C.stateP, x.t, cPtr, x.C_loc.length] o.value) := by
  subst hteOld hhTorsoEP
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- mem[descTableP + tC] := localPtr
  sep_step -- mem[fwdTableP + tC] := fwdPtr
  sep_step -- mem[stateP + 1] := nextLocalPtr
  sep_step -- mem[stateP + 2] := fwdPtr + 2 * (cLen + 1)
  sep_apply sbdAssn_open_hTorsoE x.C.L S'_2
  sep_step -- pArena := mem[hTorsoEP + teOld + teOld]
  sep_step -- cArena := mem[hTorsoEP + teOld + teOld + 1]
  sep_apply (sbdAssn_open_hTorsoE x.C.L S'_2).symm
  have hpArena_eq : pArena = S'_2.hTorsoE.getD (2 * x.st.S.teNext) 0 := by
    rw [hpArena, Nat.two_mul, List.getD_eq_getElem _ _ hte_idx0]
  have hcArena_eq : cArena = S'_2.hTorsoE.getD (2 * x.st.S.teNext + 1) 0 := by
    rw [hcArena, Nat.two_mul, List.getD_eq_getElem _ _ hte_idx1]
  have hqRoom1 : x.st.qHd + x.st.Q.length < x.C.qCap := by wr_omega
  sep_step from (x.C.qCap, x.st.qHd, x.st.Q)
  sep_apply list_split_take_drop x.C.mapOutP mapOut' hC_len_map
  have htake_len : (mapOut'.take x.C_loc.length).length = x.C_loc.length := by
    rw [List.length_take, Nat.min_eq_left hC_len_map]
  have hqRoom2 : x.st.qHd + (x.st.Q ++ [(x.t, pArena)]).length +
      (mapOut'.take x.C_loc.length).length ≤ x.C.qCap := by
    simp only [List.length_append, List.length_singleton, htake_len]; wr_omega
  sep_step from (x.C.qCap, x.st.qHd, x.st.Q ++ [(x.t, pArena)], x.st.S.nodeNext,
    mapOut'.take x.C_loc.length)
  sep_apply (list_split_take_drop x.C.mapOutP mapOut' hC_len_map).symm
  have hqRoom3 : x.st.qHd + (x.st.Q ++ [(x.t, pArena)] ++
      (mapOut'.take x.C_loc.length).map (fun e => (x.st.S.nodeNext, e))).length < x.C.qCap := by
    simp only [List.length_append, List.length_singleton, List.length_map, htake_len]; wr_omega
  sep_step from (x.C.qCap, x.st.qHd, x.st.Q ++ [(x.t, pArena)] ++
    (mapOut'.take x.C_loc.length).map (fun e => (x.st.S.nodeNext, e)))
  have hQ_eq : x.st.Q ++ [(x.t, pArena)] ++
      (mapOut'.take x.C_loc.length).map (fun e => (x.st.S.nodeNext, e)) ++
      [(x.st.S.nodeNext, cArena)] =
      x.st.Q ++ [(x.t, S'_2.hTorsoE.getD (2 * x.st.S.teNext) 0)] ++
      (mapOut'.take x.C_loc.length).map (fun e => (x.st.S.nodeNext, e)) ++
      [(x.st.S.nodeNext, S'_2.hTorsoE.getD (2 * x.st.S.teNext + 1) 0)] := by
    rw [hpArena_eq, hcArena_eq]
  sep_apply (congrArg (fun L => Assn.queue x.C.nodeQ x.C.qCap x.st.qHd (L.map Prod.fst)) hQ_eq)
  sep_apply (congrArg (fun L => Assn.queue x.C.edgeQ x.C.qCap x.st.qHd (L.map Prod.snd)) hQ_eq)
  sep_apply hreassemble
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  dsimp only [Spec.withCost, connChipDoSplitSpec, Expr.size]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of cPtr (Assn.le_iSup_of st' le_rfl)) le_rfl)
  rw [pure_eq_one_of ⟨rfl, rfl, hInv_fin, hBud_fin⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

set_option maxHeartbeats 900000 in
theorem connChipDoSplit_meets {w : ℕ} {prog : Program}
    {f copyListP capP mapP childP contractP splitP enqP enqEdgesP : ℕ}
    (hp : prog.procs[f]? = some
      (connChipDoSplit copyListP capP mapP childP contractP splitP enqP enqEdgesP))
    (hcopy : Meets w prog copyListP ((connChipCopyListSpec w).withCost fun x _ => 25 * x.1.length + 20))
    (hcap : Meets w prog capP ((connChipCopyIncCapacitySpec w).withCost fun _ _ => 20))
    (hmap : Meets w prog mapP ((connChipMapEdgesSpec w).withCost fun x _ => 65 * x.2.1.length + 50))
    (hchild : Meets w prog childP ((connChipChildSpec w).withCost fun x _ =>
      1100 * edgeSetWork x.S.toHGraph x.C + 1000))
    (hcontract : Meets w prog contractP ((connChipContractLocalSpec w).withCost fun x _ =>
      700 * edgeSetWork x.S.toHGraph x.C + 500))
    (hsplit : Meets w prog splitP ((connChipSplitStepSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.S.hg.toHGraph x.C + 100 * x.C.length + 3200))
    (henq : Meets w prog enqP (connChipEnqueueSpec.withCost fun _ _ => 70))
    (henqE : Meets w prog enqEdgesP
      ((connChipEnqueueEdgesSpec w).withCost fun x _ => 110 * x.2.2.2.2.length + 30)) :
    Meets w prog f ((connChipDoSplitSpec w).withCost fun x _ => connChipDoSplitCost x.C) := by
  sep_enter x with hS hI hSeedRem' ht_lt ht_act ht_int hC_nd hC_len hC_sub hC_ge2 hC_compl hC_dwl hC_lam_max
  wr_set C := x.C
  wr_set st := x.st
  wr_set t := x.t
  wr_set C_loc := x.C_loc
  wr_set E_t := st.locals t
  wr_set C_ar := C_loc.map fun e => E_t.F.getD e 0
  wr_set stride := connChipSeedStride C.s C.kB C.r
  wr_set stMid : ConnChipLoopState :=
    { st with
      seedPtr := st.seedPtr + stride, seedRem := x.seedRem',
      outPair0 := x.op0, outPair1 := x.op1,
      seedOut0 := cPtr, seedOut1 := C_loc.length }
  have hVA_st : st.S.ValidAdh C.G0 := hI.hVA
  have hAddrs_st : C.L.AddrsOk st.S w := hI.hAddrsS
  have hV := hI.hVA.1
  have ht_cap : t < st.S.capN := lt_of_lt_of_le ht_lt hV.nodeNext_le
  have hOk_t := hI.hLocals t ht_lt ht_act ht_int
  have hSplits_lt : st.splitsDone < C.m := hI.splitsDone_lt hS
  have hC_lam : E_t.S.toHGraph.lam C_loc.toFinset ≤ C.r := by
    have := hS.hkB_le_r
    exact hC_lam_max.trans (by wr_omega)
  have hC_sub_list : ∀ e ∈ C_loc, e ∈ E_t.S.toHGraph.edges := fun e he =>
    hC_sub (List.mem_toFinset.mpr he)
  have hWork := connChipLocal_map_work hV ht_cap ht_act ht_int hOk_t hC_sub_list
  have hSumLoc_le : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum ≤ C.T * C.r :=
    hWork.2.1.trans (Nat.mul_le_mul_right C.r hC_len)
  have hSumAr_le : (C_ar.map fun e => (st.S.hg.toHGraph.inc e).card).sum ≤ C.T * C.r := by
    rw [hWork.1]; exact hSumLoc_le
  have hWorkLoc_le : edgeSetWork E_t.S.toHGraph C_loc ≤ C.T * (C.r + 1) + 1 :=
    hWork.2.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hC_len) 1)
  have hWorkAr_le : edgeSetWork st.S.hg.toHGraph C_ar ≤ C.T * (C.r + 1) + 1 := by
    rw [hWork.2.2.1]; exact hWorkLoc_le
  -- Open `stateAssn` minimally for the 18 initial loads, then immediately fold `cfgList` back!
  sep_apply stateAssn_open_split_head C stMid
  dsimp only [stMid]
  sep_apply cfgList_open_split C
  have hcfg1 : C.cfgP + 1 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg2 : C.cfgP + 2 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg4 : C.cfgP + 4 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg5 : C.cfgP + 5 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg6 : C.cfgP + 6 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg17 : C.cfgP + 17 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg18 : C.cfgP + 18 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg19 : C.cfgP + 19 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg20 : C.cfgP + 20 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg21 : C.cfgP + 21 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg22 : C.cfgP + 22 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg23 : C.cfgP + 23 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg24 : C.cfgP + 24 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hdt_t : t < st.descTable.length := by rw [hI.hDescLen]; exact ht_cap
  have hft_t : t < st.fwdTable.length := by rw [hI.hFwdLen]; exact ht_cap
  have hdt_w : C.descTableP + t < 2 ^ w := by have := hI.hDescAddr; wr_omega
  have hft_w : C.fwdTableP + t < 2 ^ w := by have := hI.hFwdTabAddr; wr_omega
  have hst1 : C.stateP + 1 < 2 ^ w := by have := hS.hstateAddr; wr_omega
  have hst2 : C.stateP + 2 < 2 ^ w := by have := hS.hstateAddr; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (cfgList_open_split C).symm
  clear hcfg1 hcfg2 hcfg4 hcfg5 hcfg6 hcfg17 hcfg18 hcfg19 hcfg20 hcfg21 hcfg22 hcfg23 hcfg24
  sep_step; sep_step; sep_step; sep_step
  clear hdt_w hft_w hst1 hst2
  have hdesc_eq : descP = E_t.L.descP := by
    rw [hdescP, ← List.getD_eq_getElem st.descTable 0 hdt_t]; exact hOk_t.hDescTab
  have hfwd_eq : fwdP = E_t.fwdP := by
    rw [hfwdP, ← List.getD_eq_getElem st.fwdTable 0 hft_t]; exact hOk_t.hFwdTab
  subst hdesc_eq hfwd_eq
  obtain ⟨restReg, hExt, hUpd⟩ := connChipRegistry_extract_box st.S st.locals st.S.nodeNext t ht_lt ht_act ht_int
  sep_apply hExt
  sep_apply splitWorkRest_open_local C stMid
  dsimp only [stMid]
  -- Step A: copy `cPtr[0..cLen)` into `mapOutP[0..cLen)` and discard `cPtr`.
  sep_apply list_split_take_drop C.mapOutP st.mapOut (show C_loc.length ≤ st.mapOut.length by rw [hI.hmapOutLen]; exact hC_len)
  have hmapOut_fit : C.mapOutP + C_loc.length < 2 ^ w := by have := hS.hmapOutAddr; wr_omega
  have hclen_fit : C_loc.length + 1 < 2 ^ w := by have := hS.hT_fit; wr_omega
  have hw1 : 1 < 2 ^ w := by have := hS.h17; wr_omega
  have htake_mo_len : (st.mapOut.take C_loc.length).length = C_loc.length := by
    rw [List.length_take, hI.hmapOutLen, Nat.min_eq_left hC_len]
  sep_step from (C_loc, st.mapOut.take C_loc.length)
  sep_apply (Assn.noDebt_list cPtr C_loc).le_gc
  -- Step B: map local chip `mapOutP` through `E_t.F` into `cArBufP[0..cLen)`.
  sep_apply list_split_take_drop C.cArBufP st.cArBuf (show C_loc.length ≤ st.cArBuf.length by rw [hI.hcArLen]; exact hC_len)
  have htake_car_len : (st.cArBuf.take C_loc.length).length = C_loc.length := by
    rw [List.length_take, hI.hcArLen, Nat.min_eq_left hC_len]
  have hC_lt_F : ∀ e ∈ C_loc, e < E_t.F.length := fun e he => by
    have h1 : e < E_t.S.edgeNext := Finset.mem_range.mp (Finset.mem_filter.mp (hC_sub_list e he)).1
    have h2 : E_t.S.edgeNext ≤ E_t.S.capE := hOk_t.hV.edgeNext_le
    have h3 : E_t.F.length = E_t.S.capE := hOk_t.hF_len
    wr_omega
  have hcAr_fit : C.cArBufP + C_loc.length < 2 ^ w := by have := hS.hcArAddr; wr_omega
  have hEt_fwd_fit : E_t.fwdP + E_t.F.length < 2 ^ w := hOk_t.hFwdAddr
  sep_step from (E_t.F, C_loc, st.cArBuf.take C_loc.length)
  -- Step C: compute child incidence capacity `dstCapI = 1 + 2 * C.r * (C_loc.length + 1)`.
  have hTr_fit_c : 1 + 2 * C.r * (C_loc.length + 1) < 2 ^ w := by
    have h1 := hS.hTr_fit
    have h2 : 2 * C.r * (C_loc.length + 1) ≤ 2 * C.r * (C.T + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  sep_step from (C.r, C_loc.length)
  -- Step D: copy child local store into `st.localPtr` (explicit `have`s for zero `whnf` overhead!).
  wr_set capV_c := (E_t.S.toHGraph.edgeVerts C_loc.toFinset).card
  wr_set childSpace := hgSpace capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))
  have hchildSpace_le : childSpace ≤ st.localRem := by
    have hv_le : capV_c ≤ C.r * C_loc.length := by
      have hbi : E_t.S.toHGraph.edgeVerts C_loc.toFinset =
          C_loc.toFinset.biUnion (fun e => E_t.S.toHGraph.inc e) := rfl
      have h1 : capV_c ≤ (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum := by
        dsimp only [capV_c]; rw [hbi]
        calc (C_loc.toFinset.biUnion fun e => E_t.S.toHGraph.inc e).card
            ≤ ∑ e ∈ C_loc.toFinset, (E_t.S.toHGraph.inc e).card := Finset.card_biUnion_le
          _ = (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum := List.sum_toFinset _ hC_nd
      have h2 := hWork.2.1; rw [Nat.mul_comm] at h2; exact h1.trans h2
    have hsp := connChipCopy_space_le hv_le
    have hmon : 50 * (C.r + 1) * (C_loc.length + 1) ≤ C.childMaxSpace :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have hrem : C.childMaxSpace ≤ (C.m - st.splitsDone) * C.childMaxSpace :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    have := hI.hLocalTank; wr_omega
  have hlocal_tank_eq : Assn.tank st.localPtr st.localRem =
      Assn.tank st.localPtr (childSpace + 0) * Assn.tank (st.localPtr + childSpace) (st.localRem - childSpace) := by
    rw [Nat.add_zero, ← tank_split_add, Nat.add_sub_cancel' hchildSpace_le]
  sep_apply hlocal_tank_eq
  have hEt_V : E_t.S.Valid := hOk_t.hV
  have hEt_unbr : E_t.S.toHGraph.IsUnbreakable C.s (C.kB + 1) := hOk_t.hUnbr
  have hEt_rank : E_t.S.toHGraph.rank ≤ C.r := hOk_t.hRank
  have hEt_A := hOk_t.hAddrs
  have hEt_a1 : E_t.L.descP + 13 < 2 ^ w := hEt_A.1
  have hEt_a2 : E_t.L.hdrP + 4 < 2 ^ w := hEt_A.2.1
  have hEt_a3 : E_t.L.vDegP + E_t.S.capV < 2 ^ w := hEt_A.2.2.1
  have hEt_a4 : E_t.L.vIncHeadP + E_t.S.capV < 2 ^ w := hEt_A.2.2.2.1
  have hEt_a5 : E_t.L.vMarkP + E_t.S.capV < 2 ^ w := hEt_A.2.2.2.2.1
  have hEt_a6 : E_t.L.eActiveP + E_t.S.capE < 2 ^ w := hEt_A.2.2.2.2.2.1
  have hEt_a7 : E_t.L.eSizeP + E_t.S.capE < 2 ^ w := hEt_A.2.2.2.2.2.2.1
  have hEt_a8 : E_t.L.eIncHeadP + E_t.S.capE < 2 ^ w := hEt_A.2.2.2.2.2.2.2.1
  have hEt_a9 : E_t.L.incVP + E_t.S.capI < 2 ^ w := hEt_A.2.2.2.2.2.2.2.2.1
  have hEt_a10 : E_t.L.incEP + E_t.S.capI < 2 ^ w := hEt_A.2.2.2.2.2.2.2.2.2.1
  have hEt_a11 : E_t.L.viPrevP + E_t.S.capI < 2 ^ w := hEt_A.2.2.2.2.2.2.2.2.2.2.1
  have hEt_a12 : E_t.L.viNextP + E_t.S.capI < 2 ^ w := hEt_A.2.2.2.2.2.2.2.2.2.2.2.1
  have hEt_a13 : E_t.L.eiNextP + E_t.S.capI < 2 ^ w := hEt_A.2.2.2.2.2.2.2.2.2.2.2.2
  have hdstCapI_ok : 1 + (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum +
      E_t.S.toHGraph.lam C_loc.toFinset ≤ 1 + 2 * C.r * (C_loc.length + 1) := by
    have h1 : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum ≤ C_loc.length * C.r := hWork.2.1
    have h2 : C_loc.length * C.r + C.r = C.r * (C_loc.length + 1) := by ring
    have h3 : 2 * C.r * (C_loc.length + 1) = C.r * (C_loc.length + 1) + C.r * (C_loc.length + 1) := by ring
    wr_omega
  have hchild_fit1 : 2 * (C_loc.length + 1) + 2 < 2 ^ w := by have := hS.hT_fit; wr_omega
  have hchild_fit2 : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum +
      E_t.S.toHGraph.lam C_loc.toFinset + 2 < 2 ^ w := by
    have h1 := hS.hTr_fit
    have h2 : 2 * C.r * (C_loc.length + 1) ≤ 2 * C.r * (C.T + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hlocal_fit : st.localPtr + childSpace < 2 ^ w := by have := hI.hLocalAddr; wr_omega
  have hsh_fit : C.scratchHdrP + 2 < 2 ^ w := by have := hS.hscratchHdrAddr; wr_omega
  have hvOut_le0 : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum ≤ st.vOut.length := by
    rw [hI.hvOutLen]; exact hSumLoc_le
  have hbdOut_le0 : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum ≤ st.bdOut.length := by
    rw [hI.hbdOutLen]; exact hSumLoc_le
  have hvOut_w0 : C.vOutP + st.vOut.length < 2 ^ w := by rw [hI.hvOutLen]; exact hS.hvOutAddr
  have hbdOut_w0 : C.bdOutP + st.bdOut.length < 2 ^ w := by rw [hI.hbdOutLen]; exact hS.hbdOutAddr
  have h17_w : 17 < 2 ^ w := hS.h17
  sep_step from (ConnChipChildIn.mk E_t.L E_t.S C_loc st.vOut st.bdOut
    (1 + 2 * C.r * (C_loc.length + 1)) C.s (C.kB + 1) C.r)
  sep_apply (Assn.noDebt_tank (st.localPtr + childSpace) remTank).le_gc
  have hSc_valid : S'.Valid := h_1
  have hSc_capV : S'.capV = capV_c := h_2
  have hSc_capE : S'.capE = 2 * (C_loc.length + 1) := h_3
  have hSc_capI : S'.capI = 1 + 2 * C.r * (C_loc.length + 1) := h_4
  have hSc_eNext : S'.edgeNext = C_loc.length + 1 := h_5
  have hSc_vLen : vLen = capV_c := h_6
  have hvOut1_len : vOut'.length = st.vOut.length := h_9
  have hbdOut1_len : bdOut'.length = st.bdOut.length := h_10
  have hSc_vNd : (vOut'.take vLen).Nodup := h_11
  have hSc_vSet : (vOut'.take vLen).toFinset = E_t.S.toHGraph.edgeVerts C_loc.toFinset := h_12
  have hSc_edges : S'.toHGraph.edges = Finset.range (C_loc.length + 1) := h_13
  have hSc_inc_old : ∀ i (hi : i < C_loc.length),
      (S'.toHGraph.inc i).image (fun j => vOut'.getD j 0) = E_t.S.toHGraph.inc (C_loc[i]'hi) := h_14
  have hSc_inc_bd : (S'.toHGraph.inc C_loc.length).image (fun j => vOut'.getD j 0) =
      E_t.S.toHGraph.bd C_loc.toFinset := h_15
  have hSc_verts_lt : ∀ e' ∈ S'.toHGraph.edges, ∀ j ∈ S'.toHGraph.inc e', j < vLen := h_16
  have hSc_vLen_le : vLen ≤ vOut'.length := h_17
  have hSc_unbr : S'.toHGraph.IsUnbreakable C.s (C.kB + 1) := h_18
  have hSc_rank : S'.toHGraph.rank ≤ C.r := h_19
  have hSc_incNext : S'.incNext = 1 + (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum +
      E_t.S.toHGraph.lam C_loc.toFinset := h_20
  clear h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15 h_16 h_17 h_18 h_19 h_20
  -- Step E: contract `C_loc` in-place in `E_t.S`.
  have hDone_lt : E_t.done < E_t.allocated := by
    have hcompl_eq : (E_t.S.toHGraph.edges \ C_loc.toFinset).card =
        (E_t.S.toHGraph.compl C_loc.toFinset).card := rfl
    have hsd := Finset.card_sdiff_add_card_eq_card hC_sub
    rw [List.toFinset_card_of_nodup hC_nd, ← hOk_t.hV.numEdges_eq] at hsd
    exact connChipLocal_done_lt_allocated hOk_t.hBudget (by wr_omega)
  have hEdgeRoom : E_t.S.edgeNext < E_t.S.capE := by
    rw [hOk_t.hCapE, hOk_t.hEdgeNext]; exact connChipLocal_edge_room hDone_lt
  have hIncRoom : E_t.S.incNext + E_t.S.toHGraph.lam C_loc.toFinset ≤ E_t.S.capI := by
    have hcapI : E_t.S.capI = 1 + 2 * C.r * E_t.allocated := hOk_t.hCapI
    have hroom : E_t.S.incNext + C.r ≤ 1 + 2 * C.r * E_t.allocated :=
      connChipLocal_inc_room hOk_t.hIncNext hDone_lt
    wr_omega
  have hFitNum_c : E_t.S.numEdges + 1 < 2 ^ w := hOk_t.hFitNum
  have hFitInc_c : E_t.S.totalInc + E_t.S.toHGraph.lam C_loc.toFinset < 2 ^ w := by
    have h1 : E_t.S.totalInc + C.r + 1 < 2 ^ w := hOk_t.hFitInc; wr_omega
  have hFitDeg_c : ∀ v < E_t.S.capV, E_t.S.vDeg.getD v 0 + 1 < 2 ^ w := fun v hv => by
    have h1 : E_t.S.vDeg.getD v 0 + 2 < 2 ^ w := hOk_t.hFitDeg v hv; wr_omega
  have hSumLoc_fit : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum + 1 < 2 ^ w := by wr_omega
  have hvOut_le1 : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum ≤ vOut'.length := by wr_omega
  have hbdOut_le1 : (C_loc.map fun e => (E_t.S.toHGraph.inc e).card).sum ≤ bdOut'.length := by wr_omega
  have hvOut_w1 : C.vOutP + vOut'.length < 2 ^ w := by wr_omega
  have hbdOut_w1 : C.bdOutP + bdOut'.length < 2 ^ w := by wr_omega
  sep_step from (ConnChipContractLocalIn.mk E_t.L E_t.S C_loc vOut' bdOut' C.s (C.kB + 1) C.r)
  have hSp_valid : S'_1.Valid := h
  have hSp_eNew : eNew = E_t.S.edgeNext := heNew
  have hSp_notMem : eNew ∉ E_t.S.toHGraph.edges := heNew ▸ h_2
  have hSp_edges : S'_1.toHGraph.edges = insert eNew (E_t.S.toHGraph.edges \ C_loc.toFinset) :=
    heNew ▸ h_3
  have hSp_inc_new : S'_1.toHGraph.inc eNew = E_t.S.toHGraph.bd C_loc.toFinset := heNew ▸ h_4
  have hSp_inc_old : ∀ e ∈ E_t.S.toHGraph.edges \ C_loc.toFinset,
      S'_1.toHGraph.inc e = E_t.S.toHGraph.inc e := h_5
  have hvOut2_len : vOut'_1.length = vOut'.length := h_6
  have hbdOut2_len : bdOut'_1.length = bdOut'.length := h_7
  have hSp_capV : S'_1.capV = E_t.S.capV := h_8
  have hSp_capE : S'_1.capE = E_t.S.capE := h_9
  have hSp_capI : S'_1.capI = E_t.S.capI := h_10
  have hSp_eNext : S'_1.edgeNext = E_t.S.edgeNext + 1 := h_11
  have hSp_incNext : S'_1.incNext = E_t.S.incNext + E_t.S.toHGraph.lam C_loc.toFinset := h_12
  have hSp_unbr : S'_1.toHGraph.IsUnbreakable C.s (C.kB + 1) := h_13
  have hSp_rank : S'_1.toHGraph.rank ≤ C.r := h_14
  have hSp_numEdges : S'_1.numEdges + C_loc.length = E_t.S.numEdges + 1 := h_15
  clear h h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14 h_15
  clear hEt_V hEt_unbr hEt_rank hEt_A hEt_a1 hEt_a2 hEt_a3 hEt_a4 hEt_a5 hEt_a6 hEt_a7 hEt_a8
    hEt_a9 hEt_a10 hEt_a11 hEt_a12 hEt_a13 hdstCapI_ok hchild_fit1 hchild_fit2 hlocal_fit
    hvOut_le0 hbdOut_le0 hvOut_w0 hbdOut_w0 h17_w hDone_lt hEdgeRoom hIncRoom
    hFitNum_c hFitInc_c hFitDeg_c hSumLoc_fit hvOut_le1 hbdOut_le1 hvOut_w1 hbdOut_w1
    hC_lt_F hcAr_fit hTr_fit_c htake_mo_len htake_car_len hmapOut_fit hclen_fit
  -- Step F: read `sbdHdrP`, `teOld`, `hTorsoEP` from `sbdAssn C.L st.S`, then open `splitPostQueueRest`.
  sep_apply sbdAssn_open_split_meta C.L st.S
  have hsbd_hdr1 : C.L.hdrP + 1 < 2 ^ w := by have := hI.hAddrsS.hdrP; wr_omega
  have hsbd_desc17 : C.L.descP + 17 < 2 ^ w := by have := hI.hAddrsS.descP; wr_omega
  sep_step -- sbdHdrP := mem[sbdDescP]
  sep_step -- teOld := mem[sbdHdrP + 1]
  sep_step -- hTorsoEP := mem[sbdDescP + 17]
  sep_apply (sbdAssn_open_split_meta C.L st.S).symm
  clear hsbd_hdr1 hsbd_desc17
  have hsh2_fit : C.scratchHdrP + 2 < 2 ^ w := by have := hS.hscratchHdrAddr; wr_omega
  have hsh4_fit : C.scratchHdrP + 4 < 2 ^ w := by have := hS.hscratchHdrAddr; wr_omega
  sep_step -- out2P := scratchHdrP + 2
  sep_step -- outM2P := scratchHdrP + 4
  clear hsh2_fit hsh4_fit
  sep_apply (show splitPostQueueRest C stMid =
      Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
      Assn.list C.reverseP st.reverse *
      Assn.tank st.fwdPtr st.fwdRem *
      Assn.list C.gBdOutP st.gBdOut *
      Assn.list C.touchedP st.touched *
      (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
      (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5) *
      stateFixedRest C stMid from rfl)
  -- Rejoin `mapOutP` (`C_loc ++ st.mapOut.drop cLen`, length `C.T`), and carve `2 * (cLen + 1)` from `fwdTank`.
  wr_set mapOutPre := C_loc ++ st.mapOut.drop C_loc.length
  have hmapOutPre_eq : Assn.list C.mapOutP C_loc *
      Assn.list (C.mapOutP + C_loc.length) (st.mapOut.drop C_loc.length) =
      Assn.list C.mapOutP mapOutPre := by
    rw [Assn.list_append]
  have hmapOutPre_len : mapOutPre.length = C.T := by
    simp only [mapOutPre, List.length_append, List.length_drop, hI.hmapOutLen]; wr_omega
  sep_apply hmapOutPre_eq
  have hfwd_take_le : 2 * (C_loc.length + 1) ≤ st.fwdRem := by
    have h1 := hI.hFwdTank
    have h2 : 2 * (C.T + 1) ≤ (C.m - st.splitsDone) * (2 * (C.T + 1)) :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hfwd_tank_eq : Assn.tank st.fwdPtr st.fwdRem =
      Assn.tank st.fwdPtr (2 * (C_loc.length + 1) + (st.fwdRem - 2 * (C_loc.length + 1))) := by
    rw [Nat.add_sub_cancel' hfwd_take_le]
  sep_apply hfwd_tank_eq
  sep_apply Assn.tank_take st.fwdPtr (2 * (C_loc.length + 1)) (st.fwdRem - 2 * (C_loc.length + 1))
  -- Step G: call `connChipSplitStep` via the flat single-`Prop` spec (0.3s instead of 40 side goals!).
  have hsplitFlat := connChipSplitStep_to_flat hsplit
  clear hsplit
  have hBnd := mkDoSplitStepBounds hS hI ht_lt ht_act ht_int hC_nd hC_len hC_sub hC_ge2 hC_compl
    hSp_eNew (hvOut2_len.trans (hvOut1_len.trans hI.hvOutLen))
    (hbdOut2_len.trans (hbdOut1_len.trans hI.hbdOutLen)) hmapOutPre_len
  have hCar_len : C_ar.length = C_loc.length := hBnd.hCar_len
  have hFlatOk : SplitFlatOk w
      (ConnChipSplitStepIn.mk C.G0 C.L st.S t C_ar vOut'_1 bdOut'_1 st.gBdOut st.touched
        mapOutPre E_t.F (List.replicate (2 * (C_loc.length + 1)) 0) st.reverse eNew)
      C.cArBufP C.vOutP C.bdOutP C.gBdOutP C.touchedP C.mapOutP C.scratchHdrP out2P outM2P
      E_t.fwdP st.fwdPtr C.reverseP :=
    ⟨hBnd.hSp_parIdx, hBnd.hSp_chIdx, hBnd.hSp_revCap, hEt_fwd_fit, hBnd.hSp_chW, hBnd.hSp_revW,
     hVA_st, ht_cap, ht_act, ht_int, hBnd.hCar_nd, hBnd.hCar_sub, hBnd.hCar_ge2, hBnd.hCar_deg_le,
     hBnd.hSpCapN, hBnd.hSpCapTE, hBnd.hSpCapA, hBnd.hSpCapV, hBnd.hSpCapE, hBnd.hSpCapI,
     hBnd.hSpVOut_le, hBnd.hSpBdOut_le, hBnd.hSpGBd_le, hBnd.hSpTouched, hBnd.hSpMap_le,
     hBnd.hSpW1, hBnd.hSpW2, hBnd.hSpW3, hBnd.hSpW4, hBnd.hSpW5, hBnd.hSpW6,
     hBnd.hSpTotI, hBnd.hSpVDeg, hBnd.hSpNSize, hBnd.hSpSumFit, hAddrs_st,
     hBnd.hSpW_car, hBnd.hSpW_vOut, hBnd.hSpW_bdOut, hBnd.hSpW_gBd, hBnd.hSpW_tc, hBnd.hSpW_mo,
     hsh_fit, hout2P.symm ▸ hBnd.hSpW_o2, houtM2P.symm ▸ hBnd.hSpW_om2⟩
  clear hBnd hVA_st hAddrs_st hsh_fit hEt_fwd_fit
  sep_apply (congrArg (fun p => p ↦ st.sh2) hout2P.symm)
  sep_apply (congrArg (fun p => p ↦ st.sh3) (show out2P + 1 = C.scratchHdrP + 3 by wr_omega).symm)
  sep_apply (congrArg (fun p => p ↦ st.sh4) houtM2P.symm)
  sep_apply (congrArg (fun p => p ↦ st.sh5) (show outM2P + 1 = C.scratchHdrP + 5 by wr_omega).symm)
  sep_apply doSplitBox_eq C st (st.seedPtr + stride) restReg E_t S'_1 S'
    (mkHGLayout st.localPtr capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)))
    childSpace C_loc (stateFixedRest C stMid)
  sep_step from (ConnChipSplitStepIn.mk C.G0 C.L st.S t C_ar vOut'_1 bdOut'_1 st.gBdOut st.touched
    mapOutPre E_t.F (List.replicate (2 * (C_loc.length + 1)) 0) st.reverse eNew)
    with _ _ hSplit hVA' hCapV' hCapE' hCapI' hNodeNext' hTeNext' hAdhNext' hVNext'
         hEdgeNext' hIncNext' hNumEdges' hTotInc' hVDeg' hvOut3_len hbdOut3_len hgBd3_len
         htouched3_len hMap3_len hAddrsS' hMap3_nd htC
  subst htC
  clear hFlatOk hmapOutPre_eq hfwd_take_le hfwd_tank_eq hC_sub_list hWork hSumLoc_le hSumAr_le
    hlocal_tank_eq hchildSpace_le
  sep_apply (congrArg (fun p => p ↦ b0') hout2P)
  sep_apply (congrArg (fun p => p ↦ b1') (show out2P + 1 = C.scratchHdrP + 3 by wr_omega))
  sep_apply (congrArg (fun p => p ↦ c0') houtM2P)
  sep_apply (congrArg (fun p => p ↦ c1') (show outM2P + 1 = C.scratchHdrP + 5 by wr_omega))
  -- Box the 13 finished scratch/label atoms and unpack ONLY the 6 atoms needed for Steps H–J!
  let parentF_raw : List ℕ := E_t.F.set eNew (S'_2.hTorsoE.getD (2 * st.S.teNext) 0)
  let childF_raw : List ℕ :=
    (mapOut'.take C_ar.length ++ (List.replicate (2 * (C_loc.length + 1)) 0).drop C_ar.length).set
      C_ar.length (S'_2.hTorsoE.getD (2 * st.S.teNext + 1) 0)
  let rev_raw : List ℕ :=
    ((connChipSplitInversePrefix st.reverse mapOut' C_ar.length).set
      (S'_2.hTorsoE.getD (2 * st.S.teNext) 0) eNew).set
      (S'_2.hTorsoE.getD (2 * st.S.teNext + 1) 0) C_ar.length
  sep_apply doSplitFinBox_eq C vOut'_2 bdOut'_2 gBdOut' touched' a0' a1' b0' b1' c0' c1'
    E_t.fwdP parentF_raw st.fwdPtr childF_raw rev_raw
  sep_apply doSplitBox_to_keep C st (st.seedPtr + stride) restReg E_t S'_1 S'
    (mkHGLayout st.localPtr capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)))
    childSpace C_loc (stateFixedRest C stMid)
  -- Wrap the two opaque boxes in `connChipRegBox` and finish via `connChipDoSplit_tail`!
  let keepB := doSplitKeepBox C st (st.seedPtr + stride) restReg E_t S'_1 S'
    (mkHGLayout st.localPtr capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)))
    childSpace C_loc (stateFixedRest C stMid)
  let finB := doSplitFinBox C vOut'_2 bdOut'_2 gBdOut' touched' a0' a1' b0' b1' c0' c1'
    E_t.fwdP parentF_raw st.fwdPtr childF_raw rev_raw
  sep_apply (show doSplitKeepBox C st (st.seedPtr + stride) restReg E_t S'_1 S'
      (mkHGLayout st.localPtr capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)))
      childSpace C_loc (stateFixedRest C stMid) = connChipRegBox keepB from rfl)
  sep_apply (show doSplitFinBox C vOut'_2 bdOut'_2 gBdOut' touched' a0' a1' b0' b1' c0' c1'
      E_t.fwdP parentF_raw st.fwdPtr childF_raw rev_raw = connChipRegBox finB from rfl)
  -- Pure math post-split state construction + reassembly lemma.
  have hMap3_len_T : mapOut'.length = C.T := hMap3_len.trans hmapOutPre_len
  obtain ⟨htC_desc, htC_fwd, hdt_tC, hft_tC, hst1', hst2', hfwd_child_fit, hC_len_fit, h2cLen_fit,
    hte_idx0, hte_idx1, hht_w0, hht_w1, hht_w2, hC_len_map, hqRoom⟩ :=
    mkDoSplitTailBounds hS hI hC_len
      (by rw [hSplit.struct'.len_hTorsoE, hSplit.capTE_eq]) hAddrsS' hSplit.capTE_eq hMap3_len_T
  wr_set cArBuf' := C_ar ++ st.cArBuf.drop C_loc.length
  have hcArBuf'_eq : Assn.list C.cArBufP C_ar *
      Assn.list (C.cArBufP + C_loc.length) (st.cArBuf.drop C_loc.length) =
      Assn.list C.cArBufP cArBuf' := by
    dsimp only [cArBuf']
    rw [Assn.list_append, hCar_len]
  have hcArBuf'_len : cArBuf'.length = C.T := by
    simp only [cArBuf', C_ar, List.length_append, List.length_map, List.length_drop, hI.hcArLen]; wr_omega
  wr_set childL := mkHGLayout st.localPtr S'.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))
  wr_set childF0 := List.replicate (2 * (C_loc.length + 1)) 0
  wr_set childF' := (mapOut'.take C_loc.length ++ childF0.drop C_loc.length).set C_loc.length (S'_2.hTorsoE.getD (2 * st.S.teNext + 1) 0)
  wr_set parentF' := E_t.F.set eNew (S'_2.hTorsoE.getD (2 * st.S.teNext) 0)
  wr_set reverse' := ((connChipSplitInversePrefix st.reverse mapOut' C_loc.length).set
    (S'_2.hTorsoE.getD (2 * st.S.teNext) 0) eNew).set (S'_2.hTorsoE.getD (2 * st.S.teNext + 1) 0) C_loc.length
  wr_set E_par' : ConnChipLocalEntry := ⟨E_t.L, S'_1, E_t.fwdP, parentF', E_t.vm, E_t.allocated, E_t.done + 1⟩
  wr_set E_child' : ConnChipLocalEntry := ⟨childL, S', st.fwdPtr, childF', fun j => E_t.vm (vOut'.getD j 0), C_loc.length + 1, 0⟩
  wr_set locals' := Function.update (Function.update st.locals t E_par') st.S.nodeNext E_child'
  have hchildL_eq : mkHGLayout st.localPtr capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)) = childL := by
    dsimp only [childL]; rw [hSc_capV]
  have hchildSpace_eq : childSpace = hgSpace S'.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)) := by
    dsimp only [childSpace]; rw [hSc_capV]
  have hreg_all : connChipRegBox restReg * hgAssn E_t.L S'_1 * Assn.list E_t.fwdP parentF' *
      hgAssn childL S' * Assn.list st.fwdPtr childF' =
      connChipRegistryAssn S'_2 locals' S'_2.nodeNext := by
    rw [hUpd E_par', hNodeNext', mul_assoc (connChipRegistryAssn st.S _ _)]
    exact connChipRegistryAssn_append_child (St := st.S) (St' := S'_2)
      (locals := Function.update st.locals t E_par') (E_child := E_child') (n := st.S.nodeNext)
      (fun u hu => by
        have hne : u ≠ st.S.nodeNext := Nat.ne_of_lt hu
        rw [hSplit.nActive_other u hne, hSplit.nIsLeaf_other u hne])
      hSplit.nActive_tC hSplit.nIsLeaf_tC
  have hInvStep := connChipDoSplit_inv_step hS hI ht_lt ht_act ht_int
    hC_nd hC_len hC_sub hC_ge2 hC_compl hC_dwl hC_lam
    hSc_valid hSc_capV hSc_capE hSc_capI hSc_eNext hSc_incNext (hSc_vLen.trans hSc_capV.symm) hSc_vLen_le
    hSc_vNd hSc_vSet hSc_edges hSc_inc_old hSc_inc_bd hSc_verts_lt hSc_unbr hSc_rank
    hSp_valid hSp_eNew hSp_notMem hSp_edges hSp_inc_new hSp_inc_old
    hSp_capV hSp_capE hSp_capI hSp_eNext hSp_incNext hSp_unbr hSp_rank hSp_numEdges
    hSplit hVA' hCapV' hCapE' hCapI' hNodeNext' hTeNext' hAdhNext' hVNext'
    (by rwa [hCar_len] at hEdgeNext')
    hIncNext' hNumEdges' hTotInc' (fun lv hlv => by simpa only [hCar_len] using hVDeg' lv hlv)
    hMap3_len_T hAddrsS' hSeedRem'
    hcArBuf'_len (hvOut3_len.trans (hvOut2_len.trans (hvOut1_len.trans hI.hvOutLen)))
    (hbdOut3_len.trans (hbdOut2_len.trans (hbdOut1_len.trans hI.hbdOutLen)))
    (hgBd3_len.trans hI.hgBdOutLen) (htouched3_len.trans hI.htouchedLen)
    (op0 := x.op0) (op1 := x.op1) (so0 := cPtr) (so1 := C_loc.length)
    (sh0' := a0') (sh1' := a1') (sh2' := b0') (sh3' := b1') (sh4' := c0') (sh5' := c1')
  dsimp only at hInvStep
  wr_set st' : ConnChipLoopState :=
    { S := S'_2, qHd := st.qHd,
      Q := st.Q ++ [(t, S'_2.hTorsoE.getD (2 * st.S.teNext) 0)] ++
        (mapOut'.take C_loc.length).map (fun e => (st.S.nodeNext, e)) ++
        [(st.S.nodeNext, S'_2.hTorsoE.getD (2 * st.S.teNext + 1) 0)],
      splitsDone := st.splitsDone + 1,
      descTable := st.descTable.set st.S.nodeNext st.localPtr,
      fwdTable := st.fwdTable.set st.S.nodeNext st.fwdPtr,
      reverse := reverse', locals := locals',
      seedPtr := st.seedPtr + stride, seedRem := x.seedRem',
      localPtr := st.localPtr + hgSpace S'.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)),
      localRem := st.localRem - hgSpace S'.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)),
      fwdPtr := st.fwdPtr + 2 * (C_loc.length + 1), fwdRem := st.fwdRem - 2 * (C_loc.length + 1),
      outPair0 := x.op0, outPair1 := x.op1, seedOut0 := cPtr, seedOut1 := C_loc.length,
      cArBuf := cArBuf', vOut := vOut'_2, bdOut := bdOut'_2, gBdOut := gBdOut',
      touched := touched', mapOut := mapOut',
      sh0 := a0', sh1 := a1', sh2 := b0', sh3 := b1', sh4 := c0', sh5 := c1' }
  have hreassemble := doSplit_reassemble_state C st st' restReg E_t S'_1 S'
    (mkHGLayout st.localPtr capV_c (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1))) childL
    childSpace (hgSpace S'.capV (2 * (C_loc.length + 1)) (1 + 2 * C.r * (C_loc.length + 1)))
    C_loc C_ar (stateFixedRest C stMid)
    S'_2 vOut'_2 bdOut'_2 gBdOut' touched' mapOut'
    (st.descTable.set st.S.nodeNext st.localPtr) (st.fwdTable.set st.S.nodeNext st.fwdPtr)
    a0' a1' b0' b1' c0' c1'
    parentF_raw childF' childF_raw rev_raw
    st'.Q nextLocalPtr
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl hchildL_eq hchildSpace_eq
    (by simp only [childF_raw, childF', childF0, hCar_len]) (by simp only [rev_raw, st', reverse', hCar_len])
    rfl hcArBuf'_eq hreg_all rfl
    (hnextLocalPtr.trans (congrArg (st.localPtr + ·) hchildSpace_eq))
  have hremCred := doSplit_remCred_ok hC_len hCar_len hWorkLoc_le hWorkAr_le
  exact connChipDoSplit_tail (keepBox := keepB) (finBox := finB) henq henqE hS.h17 htC_desc htC_fwd
    hdt_tC hft_tC hst1' hst2' hfwd_child_fit hC_len_fit h2cLen_fit hteOld hhTorsoEP
    hte_idx0 hte_idx1 hht_w0 hht_w1 hht_w2 hC_len_map hqRoom hInvStep.1 hInvStep.2 hremCred hreassemble

end MinorDecomp
