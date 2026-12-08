module

public import MinorDecomp.Lean.TangleUnbrAlgoDoSplit
import MinorDecomp.Lean.TangleUnbrAlgoPairQueue
import MinorDecomp.Wram.FastArithHook

/-!
# Verified loop step (`connChipLoopStep`) for Korhonen's Lemma 11.4

Proves `connChipLoopStep_meets`: executes one iteration of the chipping loop in uniform time
`connChipLoopStepCost C = s^{O(k + r)}`, returning `0` on an empty queue (leaving the state
unchanged) and `1` otherwise while preserving `ConnChipCfg.Inv` and strictly decreasing
`ConnChipCfg.budget`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- Uniform seed-search cost bound (independent of the particular seed edge or local store):
equals `connChipSeedCost x.toSeedIn` identically! -/
def connChipSeedCostBound (s kB r : ℕ) : ℕ :=
  30000 * lcChipBound 1 0 s kB r 3 +
  2003000 * s ^ (14 * (kB + 1 + r)) *
    (chipTreeMaxNodes (s + 1) (kB + 1) * (3 * (s + 1) ^ r + 1) + 1) + 1000

lemma connChipSeedCost_toSeedIn_eq (x : ConnChipSeedWrapIn) :
    connChipSeedCost x.toSeedIn = connChipSeedCostBound x.s x.kB x.r := rfl

/-- Uniform per-iteration cost bound for `connChipLoopStep`. -/
def connChipLoopStepCost (C : ConnChipCfg) : ℕ :=
  connChipSeedCostBound C.s C.kB C.r + connChipDoSplitCost C + 1200

/-- Specification for `connChipLoopStep`: returns `0` iff `st.Q = []` (leaving the state
unchanged), and otherwise returns `1` with a new `st'` satisfying `C.Inv w st'` and strictly
smaller `C.budget`. -/
def connChipLoopStepSpec (w : ℕ) : Spec (ConnChipCfg × ConnChipLoopState) where
  pre := fun (C, st) args =>
    ⌜args = [C.cfgP, C.stateP] ∧ C.StaticOk w ∧ C.Inv w st⌝ *
    C.stateAssn st
  post := fun (C, st) args result =>
    ⨆ (st' : ConnChipLoopState),
      ⌜args = [C.cfgP, C.stateP] ∧
        (result = 0 ∨ result = 1) ∧
        C.Inv w st' ∧
        (result = 0 → st'.Q = [] ∧ st' = st) ∧
        (result = 1 → C.budget st' < C.budget st)⌝ *
      C.stateAssn st'

private def cfgMid4_10 (C : ConnChipCfg) : Assn :=
  Assn.list (C.cfgP + 4) [C.descTableP, C.fwdTableP, C.reverseP, C.emP, C.emAP, C.cntP, C.seedOutP]

private def cfgSeed11_17 (C : ConnChipCfg) : Assn :=
  Assn.list (C.cfgP + 11)
    [connChipSeedSlotWidth C.s C.kB C.r, connChipSeedOutLen C.s C.kB C.r,
     connChipSeedWorkW C.s C.kB C.r, connChipSeedStride C.s C.kB C.r, C.s, C.kB, C.r]

private def cfgRest18_24 (C : ConnChipCfg) : Assn :=
  Assn.list (C.cfgP + 18)
    [C.cArBufP, C.vOutP, C.bdOutP, C.gBdOutP, C.touchedP, C.mapOutP, C.scratchHdrP]

private lemma cfgList_open_head (C : ConnChipCfg) :
    Assn.list C.cfgP C.cfgList =
      (C.cfgP ↦ C.L.descP) * (C.cfgP + 1 ↦ C.nodeQ) * (C.cfgP + 2 ↦ C.edgeQ) *
      (C.cfgP + 3 ↦ C.outPairP) * cfgMid4_10 C * cfgSeed11_17 C * cfgRest18_24 C := by
  unfold ConnChipCfg.cfgList cfgMid4_10 cfgSeed11_17 cfgRest18_24
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma cfgMid4_10_open (C : ConnChipCfg) :
    cfgMid4_10 C =
      (C.cfgP + 4 ↦ C.descTableP) * (C.cfgP + 5 ↦ C.fwdTableP) *
      (C.cfgP + 6 ↦ C.reverseP) * (C.cfgP + 7 ↦ C.emP) *
      (C.cfgP + 8 ↦ C.emAP) * (C.cfgP + 9 ↦ C.cntP) * (C.cfgP + 10 ↦ C.seedOutP) := by
  unfold cfgMid4_10
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma cfgSeed11_17_open (C : ConnChipCfg) :
    cfgSeed11_17 C =
      (C.cfgP + 11 ↦ connChipSeedSlotWidth C.s C.kB C.r) *
      (C.cfgP + 12 ↦ connChipSeedOutLen C.s C.kB C.r) *
      (C.cfgP + 13 ↦ connChipSeedWorkW C.s C.kB C.r) *
      (C.cfgP + 14 ↦ connChipSeedStride C.s C.kB C.r) *
      (C.cfgP + 15 ↦ C.s) * (C.cfgP + 16 ↦ C.kB) * (C.cfgP + 17 ↦ C.r) := by
  unfold cfgSeed11_17
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private def stateStepRest (C : ConnChipCfg) (st : ConnChipLoopState) : Assn :=
  (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr) *
  Assn.list C.fwdTableP st.fwdTable *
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
  (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5)

private def stepTailBox (C : ConnChipCfg) (st : ConnChipLoopState) : Assn :=
  (C.stateP ↦ st.seedPtr) *
  Assn.list C.descTableP st.descTable *
  Assn.list C.reverseP st.reverse *
  connChipRegistryAssn st.S st.locals st.S.nodeNext *
  Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.cntP (List.replicate (C.s + 2) 0) *
  (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
  Assn.tank st.seedPtr st.seedRem *
  stateStepRest C st

private lemma stateAssn_open_step1 (C : ConnChipCfg) (st : ConnChipLoopState) :
    C.stateAssn st =
      Assn.list C.cfgP C.cfgList *
      sbdAssn C.L st.S *
      Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
      (C.outPairP ↦ st.outPair0) * (C.outPairP + 1 ↦ st.outPair1) *
      stepTailBox C st := by
  unfold ConnChipCfg.stateAssn stepTailBox stateStepRest
  simp only [Assn.list, mul_one, Nat.add_assoc]
  wr_set c0 := Assn.list C.cfgP C.cfgList
  wr_set sp0 := C.stateP ↦ st.seedPtr
  wr_set sp12 := (C.stateP + 1 ↦ st.localPtr) * (C.stateP + 2 ↦ st.fwdPtr)
  wr_set qs := sbdAssn C.L st.S *
    Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
    Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
    (C.outPairP ↦ st.outPair0) * (C.outPairP + 1 ↦ st.outPair1)
  wr_set dt := Assn.list C.descTableP st.descTable
  wr_set ft := Assn.list C.fwdTableP st.fwdTable
  wr_set rr := Assn.list C.reverseP st.reverse * connChipRegistryAssn st.S st.locals st.S.nodeNext
  wr_set em := Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.cntP (List.replicate (C.s + 2) 0) *
    (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
    Assn.tank st.seedPtr st.seedRem
  wr_set rest := Assn.tank st.localPtr st.localRem * Assn.tank st.fwdPtr st.fwdRem *
    Assn.list C.cArBufP st.cArBuf * Assn.list C.vOutP st.vOut * Assn.list C.bdOutP st.bdOut *
    Assn.list C.gBdOutP st.gBdOut * Assn.list C.touchedP st.touched * Assn.list C.mapOutP st.mapOut *
    (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
    (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
    (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5)
  have hL :
      c0 * (sp0 * sp12) * sbdAssn C.L st.S *
      Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
      (C.outPairP ↦ st.outPair0) * (C.outPairP + 1 ↦ st.outPair1) *
      dt * ft * Assn.list C.reverseP st.reverse *
      connChipRegistryAssn st.S st.locals st.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
      Assn.tank st.seedPtr st.seedRem *
      Assn.tank st.localPtr st.localRem * Assn.tank st.fwdPtr st.fwdRem *
      Assn.list C.cArBufP st.cArBuf * Assn.list C.vOutP st.vOut * Assn.list C.bdOutP st.bdOut *
      Assn.list C.gBdOutP st.gBdOut * Assn.list C.touchedP st.touched * Assn.list C.mapOutP st.mapOut *
      (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
      (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
      (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5) =
      c0 * sp0 * sp12 * qs * dt * ft * rr * em * rest := by
    dsimp only [qs, rr, em, rest]; simp only [mul_assoc]
  have hR :
      c0 * sbdAssn C.L st.S *
      Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
      Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
      (C.outPairP ↦ st.outPair0) * (C.outPairP + 1 ↦ st.outPair1) *
      (sp0 * dt * Assn.list C.reverseP st.reverse *
      connChipRegistryAssn st.S st.locals st.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
      Assn.tank st.seedPtr st.seedRem *
      (sp12 * ft * Assn.tank st.localPtr st.localRem * Assn.tank st.fwdPtr st.fwdRem *
      Assn.list C.cArBufP st.cArBuf * Assn.list C.vOutP st.vOut * Assn.list C.bdOutP st.bdOut *
      Assn.list C.gBdOutP st.gBdOut * Assn.list C.touchedP st.touched * Assn.list C.mapOutP st.mapOut *
      (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
      (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
      (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5))) =
      c0 * qs * (sp0 * dt * rr * em * (sp12 * ft * rest)) := by
    dsimp only [qs, rr, em, rest]; simp only [mul_assoc]
  rw [hL, hR]
  ac_rfl

private lemma stepTailBox_open (C : ConnChipCfg) (st : ConnChipLoopState) :
    stepTailBox C st =
      (C.stateP ↦ st.seedPtr) *
      Assn.list C.descTableP st.descTable *
      Assn.list C.reverseP st.reverse *
      connChipRegistryAssn st.S st.locals st.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
      Assn.tank st.seedPtr st.seedRem *
      stateStepRest C st := rfl

private lemma step_remCred_rej {C : ConnChipCfg} {x : ConnChipSeedWrapIn}
    (hs : x.s = C.s) (hk : x.kB = C.kB) (hr : x.r = C.r) :
    0 ≤ (connChipLoopStepCost C : ℤ) - 6 - (8 : ℕ) - 25 - (360 : ℕ) - 116 -
      (connChipSeedCost x.toSeedIn + 200 : ℕ) - 26 - (70 : ℕ) - 5 - ((1 + 2 : ℕ) : ℤ) := by
  rw [connChipSeedCost_toSeedIn_eq, hs, hk, hr]
  unfold connChipLoopStepCost; wr_omega

private lemma step_pure_eq_one {p : Prop} (h : p) : (⌜p⌝ : Assn) = 1 := by
  rw [eq_true h, Assn.pure_true]

private def stepMarksBox (C : ConnChipCfg) (seedPtr seedRem : ℕ) : Assn :=
  Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.cntP (List.replicate (C.s + 2) 0) *
  Assn.tank seedPtr seedRem

private lemma stepMarksBox_eq (C : ConnChipCfg) (seedPtr seedRem : ℕ) :
    Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.cntP (List.replicate (C.s + 2) 0) *
    Assn.tank seedPtr seedRem = stepMarksBox C seedPtr seedRem := rfl

private def stepCoreBox (C : ConnChipCfg) (st : ConnChipLoopState) (seedPtr : ℕ) : Assn :=
  (C.stateP ↦ seedPtr) *
  Assn.list C.descTableP st.descTable *
  Assn.list C.reverseP st.reverse *
  connChipRegistryAssn st.S st.locals st.S.nodeNext *
  stateStepRest C st

private lemma stepCoreBox_eq (C : ConnChipCfg) (st : ConnChipLoopState) (seedPtr : ℕ) :
    (C.stateP ↦ seedPtr) *
    Assn.list C.descTableP st.descTable *
    Assn.list C.reverseP st.reverse *
    connChipRegistryAssn st.S st.locals st.S.nodeNext *
    stateStepRest C st = stepCoreBox C st seedPtr := rfl

private lemma stepTailBox_from_boxes (C : ConnChipCfg) (st st' : ConnChipLoopState)
    (seedPtr seedRem so0 so1 : ℕ)
    (hS : st.S = st'.S) (hdt : st.descTable = st'.descTable) (hrev : st.reverse = st'.reverse)
    (hloc : st.locals = st'.locals) (hrest : stateStepRest C st = stateStepRest C st')
    (hsp : seedPtr = st'.seedPtr) (hsr : seedRem = st'.seedRem)
    (hso0 : so0 = st'.seedOut0) (hso1 : so1 = st'.seedOut1) :
    stepCoreBox C st seedPtr * stepMarksBox C seedPtr seedRem *
    (C.seedOutP ↦ so0) * (C.seedOutP + 1 ↦ so1) =
    stepTailBox C st' := by
  unfold stepCoreBox stepMarksBox stepTailBox
  rw [hS, hdt, hrev, hloc, hrest, hsp, hsr, hso0, hso1]
  wr_set p1 := (C.stateP ↦ st'.seedPtr) * Assn.list C.descTableP st'.descTable *
    Assn.list C.reverseP st'.reverse * connChipRegistryAssn st'.S st'.locals st'.S.nodeNext
  wr_set p2 := Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.cntP (List.replicate (C.s + 2) 0)
  wr_set p3 := (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1)
  have h1 : (p1 * stateStepRest C st') * (p2 * Assn.tank st'.seedPtr st'.seedRem) *
      (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) =
      p1 * p2 * p3 * Assn.tank st'.seedPtr st'.seedRem * stateStepRest C st' := by
    dsimp only [p3]; ac_rfl
  have h2 : p1 * p2 * p3 * Assn.tank st'.seedPtr st'.seedRem * stateStepRest C st' =
      (C.stateP ↦ st'.seedPtr) * Assn.list C.descTableP st'.descTable *
      Assn.list C.reverseP st'.reverse * connChipRegistryAssn st'.S st'.locals st'.S.nodeNext *
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ st'.seedOut0) * (C.seedOutP + 1 ↦ st'.seedOut1) *
      Assn.tank st'.seedPtr st'.seedRem * stateStepRest C st' := by
    dsimp only [p1, p2, p3]; simp only [mul_assoc]
  exact h1.trans h2

private lemma stateAssn_close_step1 (C : ConnChipCfg) (st st' : ConnChipLoopState)
    (qHd : ℕ) (Q : List (ℕ × ℕ)) (op0 op1 : ℕ) (tail : Assn)
    (hS : st.S = st'.S) (hqHd : qHd = st'.qHd) (hQ : Q = st'.Q)
    (hop0 : op0 = st'.outPair0) (hop1 : op1 = st'.outPair1) (htail : tail = stepTailBox C st') :
    Assn.list C.cfgP C.cfgList *
    sbdAssn C.L st.S *
    Assn.queue C.nodeQ C.qCap qHd (Q.map Prod.fst) *
    Assn.queue C.edgeQ C.qCap qHd (Q.map Prod.snd) *
    (C.outPairP ↦ op0) * (C.outPairP + 1 ↦ op1) *
    tail =
    C.stateAssn st' := by
  rw [hS, hqHd, hQ, hop0, hop1, htail]
  exact (stateAssn_open_step1 C st').symm

/-- Helper: popping a stale head pair preserves `C.Inv` and strictly decreases `C.budget`. -/
private lemma inv_drop_stale {C : ConnChipCfg} {w : ℕ} {st : ConnChipLoopState}
    {pair : ℕ × ℕ} {Q_tail : List (ℕ × ℕ)} (hQeq : st.Q = pair :: Q_tail)
    (hI : C.Inv w st) (hstale : ¬ st.S.IsCurrentPair pair) :
    let st' : ConnChipLoopState :=
      { st with qHd := st.qHd + 1, Q := Q_tail, outPair0 := pair.1, outPair1 := pair.2 }
    C.Inv w st' ∧ C.budget st' < C.budget st := by
  dsimp only
  have hQ' : st.S.ConnChipQueueCovered C.s (C.kB + 1) Q_tail := by
    intro u hu ha hi D hD
    obtain ⟨e, heD, hmem⟩ := hI.hQ u hu ha hi D hD
    rw [hQeq, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · exfalso; apply hstale
      rw [← heq]
      exact ⟨hu, ha, hi, hD.1 heD⟩
    · exact ⟨e, heD, htail⟩
  have hBud : connChipQueueBudget Q_tail.length (C.m - st.splitsDone) C.T <
      connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T := by
    rw [hQeq, List.length_cons]
    simpa only [Nat.add_sub_cancel] using
      connChipQueueBudget_pop (queued := Q_tail.length + 1) (remaining := C.m - st.splitsDone) (T := C.T) (by wr_omega)
  refine ⟨{ hI with
    hQ := hQ'
    hQUsed := by dsimp only; have := hI.hQUsed; rw [hQeq, List.length_cons] at this; wr_omega
    hSeedTank := by dsimp only; exact le_trans (Nat.mul_le_mul_right _ (le_of_lt hBud)) hI.hSeedTank }, hBud⟩

/-- Helper: popping a current head pair rejected by `connChipSeedWrap` (and consuming one stride
of `seedTank`) preserves `C.Inv` and strictly decreases `C.budget`. -/
private lemma inv_drop_rejected {C : ConnChipCfg} {w : ℕ} {st : ConnChipLoopState}
    {pair : ℕ × ℕ} {Q_tail : List (ℕ × ℕ)} {seedRem' so0 so1 : ℕ}
    (hQeq : st.Q = pair :: Q_tail)
    (hI : C.Inv w st)
    (hcur : st.S.IsCurrentPair pair)
    (hSeedRem' : seedRem' + connChipSeedStride C.s C.kB C.r = st.seedRem)
    (hno : ∀ D, st.reverse.getD pair.2 0 ∈ D →
      ¬ (st.locals pair.1).S.toHGraph.IsConnChip C.s (C.kB + 1) D) :
    C.Inv w { st with
      qHd := st.qHd + 1, Q := Q_tail,
      seedPtr := st.seedPtr + connChipSeedStride C.s C.kB C.r, seedRem := seedRem',
      outPair0 := pair.1, outPair1 := pair.2, seedOut0 := so0, seedOut1 := so1 } ∧
    C.budget { st with
      qHd := st.qHd + 1, Q := Q_tail,
      seedPtr := st.seedPtr + connChipSeedStride C.s C.kB C.r, seedRem := seedRem',
      outPair0 := pair.1, outPair1 := pair.2, seedOut0 := so0, seedOut1 := so1 } < C.budget st := by
  have hV := hI.hVA.1
  have ht_cap : pair.1 < st.S.capN := lt_of_lt_of_le hcur.1 hV.nodeNext_le
  have hOk := hI.hLocals pair.1 hcur.1 hcur.2.1 hcur.2.2.1
  have hQ' : st.S.ConnChipQueueCovered C.s (C.kB + 1) Q_tail := by
    intro u hu ha hi D hD
    obtain ⟨e, heD, hmem⟩ := hI.hQ u hu ha hi D hD
    rw [hQeq, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · exfalso
      have hup : u = pair.1 := congrArg Prod.fst heq
      have hep : e = pair.2 := congrArg Prod.snd heq
      subst hup hep
      have hBridge := connChipLocal_torsoHGraph_bridge (s := C.s) (k := C.kB + 1) hV ht_cap
        hcur.2.1 hcur.2.2.1 hOk.hEdges hOk.hEdgeInj hOk.hVM hOk.hInc
      wr_set D_loc := D.image fun a => st.reverse.getD a 0
      have hD_sub : D ⊆ st.S.torsoEdgeSet pair.1 := hD.1
      have hD_loc_sub : D_loc ⊆ (st.locals pair.1).S.toHGraph.edges := fun e₀ he₀ => by
        obtain ⟨a, haD, rfl⟩ := Finset.mem_image.mp he₀
        have haT : a ∈ (st.locals pair.1).S.toHGraph.edges.image (fun x => (st.locals pair.1).F.getD x 0) :=
          hOk.hEdges.symm ▸ hD_sub haD
        obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp haT
        rwa [hOk.hRev x hxE]
      have hD_img : D_loc.image (fun x => (st.locals pair.1).F.getD x 0) = D := by
        ext a
        constructor
        · intro ha
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp he₀
          have hbT : b ∈ (st.locals pair.1).S.toHGraph.edges.image (fun x => (st.locals pair.1).F.getD x 0) :=
            hOk.hEdges.symm ▸ hD_sub hbD
          obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hbT
          rwa [hOk.hRev x hxE]
        · intro haD
          have haT : a ∈ (st.locals pair.1).S.toHGraph.edges.image (fun x => (st.locals pair.1).F.getD x 0) :=
            hOk.hEdges.symm ▸ hD_sub haD
          obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp haT
          refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
          rw [← hOk.hRev x hxE]
          exact Finset.mem_image_of_mem _ haD
      have hD_loc_chip : (st.locals pair.1).S.toHGraph.IsConnChip C.s (C.kB + 1) D_loc := by
        rw [hBridge.1 D_loc hD_loc_sub, hD_img, ← hBridge.2.1 D hD_sub]
        exact hD
      exact hno D_loc (Finset.mem_image_of_mem _ heD) hD_loc_chip
    · exact ⟨e, heD, htail⟩
  have hBud : connChipQueueBudget Q_tail.length (C.m - st.splitsDone) C.T <
      connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T := by
    rw [hQeq, List.length_cons]
    simpa only [Nat.add_sub_cancel] using
      connChipQueueBudget_pop (queued := Q_tail.length + 1) (remaining := C.m - st.splitsDone) (T := C.T) (by wr_omega)
  have hSeedTank' : connChipQueueBudget Q_tail.length (C.m - st.splitsDone) C.T *
      connChipSeedStride C.s C.kB C.r ≤ seedRem' := by
    have h1 := hI.hSeedTank
    have hmul : (connChipQueueBudget Q_tail.length (C.m - st.splitsDone) C.T + 1) *
        connChipSeedStride C.s C.kB C.r ≤
        connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T *
        connChipSeedStride C.s C.kB C.r :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hBud)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    wr_omega
  refine ⟨{ hI with
    hQ := hQ'
    hQUsed := by dsimp only; have := hI.hQUsed; rw [hQeq, List.length_cons] at this; wr_omega
    hSeedTank := hSeedTank'
    hSeedAddr := by dsimp only; have := hI.hSeedAddr; wr_omega }, hBud⟩

private structure DoSplitCallOk (w : ℕ) (x : ConnChipDoSplitIn) : Prop where
  hS : x.C.StaticOk w
  hI : x.C.Inv w x.st
  hSeed : x.seedRem' + connChipSeedStride x.C.s x.C.kB x.C.r = x.st.seedRem
  ht_lt : x.t < x.st.S.nodeNext
  ht_act : x.st.S.nActive.getD x.t 0 = 1
  ht_int : x.st.S.nIsLeaf.getD x.t 0 = 0
  hnd : x.C_loc.Nodup
  hlen : x.C_loc.length ≤ x.C.T
  hsub : x.C_loc.toFinset ⊆ (x.st.locals x.t).S.toHGraph.edges
  hge2 : 2 ≤ x.C_loc.length
  hcompl : 2 ≤ ((x.st.locals x.t).S.toHGraph.compl x.C_loc.toFinset).card
  hdwl : (x.st.locals x.t).S.toHGraph.IsDoublyWellLinked x.C_loc.toFinset
  hlam : (x.st.locals x.t).S.toHGraph.lam x.C_loc.toFinset ≤ max x.C.kB x.C.r

private def connChipDoSplitSwapSpec (w : ℕ) : Spec ConnChipDoSplitIn where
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
      ⌜args = [C.cfgP, C.stateP, x.t, cPtr, x.C_loc.length] ∧ DoSplitCallOk w x⌝ *
      Assn.list cPtr x.C_loc * C.stateAssn stMid
  post := (connChipDoSplitSpec w).post

private lemma connChipDoSplit_swap {w : ℕ} {prog : Program} {doSplitP : ℕ}
    (h : Meets w prog doSplitP
      ((connChipDoSplitSpec w).withCost fun x _ => connChipDoSplitCost x.C)) :
    Meets w prog doSplitP
      ((connChipDoSplitSwapSpec w).withCost fun x _ => connChipDoSplitCost x.C) := by
  refine h.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, connChipDoSplitSwapSpec, connChipDoSplitSpec]
  refine le_trans (Assn.mul_le_mul_of_le (iSup_mono fun cPtr => ?_) le_rfl) (Assn.le_mul_gc _)
  intro h0 c0 hmem
  rw [mul_assoc, Assn.pure_mul_apply] at hmem
  rcases hmem with ⟨⟨hargs, hOk⟩, hrest⟩
  rw [mul_assoc, Assn.pure_mul_apply]
  refine ⟨⟨hargs, hOk.hS, hOk.hI, hOk.hSeed, hOk.ht_lt, hOk.ht_act, hOk.ht_int,
    hOk.hnd, hOk.hlen, hOk.hsub, hOk.hge2, hOk.hcompl, hOk.hdwl, hOk.hlam⟩, ?_⟩
  rwa [mul_comm] at hrest

set_option maxHeartbeats 600000 in
theorem connChipLoopStep_meets {w : ℕ} {prog : Program}
    {f sizeP frontWrapP deqP seedWrapP doSplitP : ℕ}
    (hp : prog.procs[f]? = some (connChipLoopStep sizeP frontWrapP deqP seedWrapP doSplitP))
    (hsize : Meets w prog sizeP (queueSizeSpec.withCost fun _ _ => 8))
    (hfront : Meets w prog frontWrapP ((connChipFrontWrapSpec w).withCost fun _ _ => 360))
    (hdeq : Meets w prog deqP (connChipDequeueSpec.withCost fun _ _ => 70))
    (hseed : Meets w prog seedWrapP ((connChipSeedWrapSpec w).withCost fun x _ =>
      connChipSeedCost x.toSeedIn + 200))
    (hdoSplit : Meets w prog doSplitP
      ((connChipDoSplitSpec w).withCost fun x _ => connChipDoSplitCost x.C)) :
    Meets w prog f ((connChipLoopStepSpec w).withCost fun x _ => connChipLoopStepCost x.1) := by
  sep_enter ⟨C, st⟩ with hS hI
  sep_apply stateAssn_open_step1 C st
  sep_apply cfgList_open_head C
  have hcfg1 : C.cfgP + 1 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  sep_step -- nodeQ := mem[cfgP + 1]
  sep_step from (C.qCap, st.qHd, st.Q.map Prod.fst) -- n := sizeP(nodeQ)
  -- Case 1: queue is empty (`n == 0`).
  sep_step
  · have hQ_nil : st.Q = [] := by
      rw [hn, List.length_map] at hcond
      exact List.eq_nil_of_length_eq_zero hcond
    sep_apply (cfgList_open_head C).symm
    sep_apply (stateAssn_open_step1 C st).symm
    refine SE.ret_seq (EvalsTo.const (show 0 < 2 ^ w by have := hS.h17; wr_omega)) rfl rfl ?_
    dsimp only [Spec.withCost, connChipLoopStepSpec, Expr.size, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of st le_rfl) le_rfl)
    rw [step_pure_eq_one ⟨rfl, Or.inl rfl, hI, fun _ => ⟨hQ_nil, rfl⟩, fun h => by wr_omega⟩, one_mul]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by unfold connChipLoopStepCost; wr_omega))
  -- Case 2: queue is nonempty (`st.Q = pair :: Q_tail`).
  rcases hQ_cons : st.Q with _ | ⟨pair, Q_tail⟩
  · rw [hn, hQ_cons] at hcond; simp at hcond
  have hcfg2 : C.cfgP + 2 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg3 : C.cfgP + 3 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  sep_step; sep_step; sep_step; sep_step -- nop; sbdDescP, edgeQ, outPairP
  have hw1 : 1 < 2 ^ w := by have := hS.h17; wr_omega
  have hVs := hI.hVA.1
  have hAds := hI.hAddrsS
  sep_apply (congrArg (fun L => Assn.queue C.nodeQ C.qCap st.qHd (L.map Prod.fst)) hQ_cons)
  sep_apply (congrArg (fun L => Assn.queue C.edgeQ C.qCap st.qHd (L.map Prod.snd)) hQ_cons)
  sep_step from (C.G0, C.L, st.S, C.qCap, st.qHd, pair, Q_tail) with _ hcur_bit hcur_iff
  -- Subcase 2a: front pair is stale (`cur == 0`).
  sep_step
  · have hstale : ¬ st.S.IsCurrentPair pair := fun h => by
      have := hcur_iff.mpr h; wr_omega
    sep_step -- flatten `(deq ;; ret) ;; rest`
    sep_step from (C.qCap, st.qHd, pair, Q_tail)
    have hDrop := inv_drop_stale hQ_cons hI hstale
    dsimp only at hDrop
    wr_set st' : ConnChipLoopState :=
      { st with qHd := st.qHd + 1, Q := Q_tail, outPair0 := pair.1, outPair1 := pair.2 }
    sep_apply (cfgList_open_head C).symm
    sep_apply stateAssn_close_step1 C st st' (st.qHd + 1) Q_tail pair.1 pair.2 (stepTailBox C st)
      rfl rfl rfl rfl rfl rfl
    refine SE.ret_seq (EvalsTo.const (show 1 < 2 ^ w by have := hS.h17; wr_omega)) rfl rfl ?_
    dsimp only [Spec.withCost, connChipLoopStepSpec, Expr.size, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of st' le_rfl) le_rfl)
    rw [step_pure_eq_one ⟨rfl, Or.inr rfl, hDrop.1, fun h => by wr_omega, fun _ => hDrop.2⟩, one_mul]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by unfold connChipLoopStepCost; wr_omega))
  -- Subcase 2b: front pair is current (`cur == 1`).
  sep_step -- nop after `if cur == 0`
  sep_apply cfgMid4_10_open C
  sep_apply cfgSeed11_17_open C
  sep_apply stepTailBox_open C st
  have hcur : st.S.IsCurrentPair pair := hcur_iff.mp (by wr_omega)
  have hV := hI.hVA.1
  have ht_cap : pair.1 < st.S.capN := lt_of_lt_of_le hcur.1 hV.nodeNext_le
  have hOk := hI.hLocals pair.1 hcur.1 hcur.2.1 hcur.2.2.1
  have hop1 : C.outPairP + 1 < 2 ^ w := by have := hS.houtPairAddr; wr_omega
  have hcfg4 : C.cfgP + 4 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg6 : C.cfgP + 6 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg7 : C.cfgP + 7 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg8 : C.cfgP + 8 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg9 : C.cfgP + 9 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg10 : C.cfgP + 10 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg11 : C.cfgP + 11 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg12 : C.cfgP + 12 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg13 : C.cfgP + 13 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg14 : C.cfgP + 14 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg15 : C.cfgP + 15 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg16 : C.cfgP + 16 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hcfg17 : C.cfgP + 17 < 2 ^ w := by have := hS.hcfgAddr; wr_omega
  have hdt_lt : pair.1 < st.descTable.length := by rw [hI.hDescLen]; exact ht_cap
  have hdt_w : C.descTableP + pair.1 < 2 ^ w := by have := hI.hDescAddr; wr_omega
  have heAr_mem_E : pair.2 ∈ (st.locals pair.1).S.toHGraph.edges.image
      (fun e => (st.locals pair.1).F.getD e 0) := hOk.hEdges.symm ▸ hcur.2.2.2
  have heAr_lt_rev : pair.2 < st.reverse.length := by
    have he_hg : pair.2 ∈ st.S.hg.toHGraph.edges := by
      have ht_deg : 2 ≤ st.S.activeTree.degree ⟨pair.1, ht_cap, hcur.2.1⟩ := by
        by_contra hlt
        have hl := (hV.leaf_flag ⟨pair.1, ht_cap, hcur.2.1⟩).1.mpr (by wr_omega)
        have h0 := hcur.2.2.1
        change st.S.nIsLeaf.getD pair.1 0 = 1 at hl; wr_omega
      obtain ⟨h, hh, hheq⟩ := List.mem_map.mp (List.mem_toFinset.mp hcur.2.2.2)
      rw [← hheq]
      exact (hV.arena_edge_of_half ⟨pair.1, ht_cap, hcur.2.1⟩ ht_deg h hh).1
    have h1 : pair.2 < st.S.hg.edgeNext := Finset.mem_range.mp (Finset.mem_filter.mp he_hg).1
    have h2 := hV.hg_valid.edgeNext_le
    rw [hI.hRevLen]; wr_omega
  have hrev_w : C.reverseP + pair.2 < 2 ^ w := by
    have := hI.hRevAddr; rw [← hI.hRevLen] at this; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (cfgMid4_10_open C).symm
  sep_apply (cfgSeed11_17_open C).symm
  sep_apply (cfgList_open_head C).symm
  clear hcfg1 hcfg2 hcfg3 hcfg4 hcfg6 hcfg7 hcfg8 hcfg9 hcfg10 hcfg11 hcfg12 hcfg13 hcfg14 hcfg15 hcfg16 hcfg17
  have hdesc_eq : descP = (st.locals pair.1).L.descP := by
    rw [hdescP, ← List.getD_eq_getElem st.descTable 0 hdt_lt]; exact hOk.hDescTab
  have heLoc_eq : eLoc = st.reverse.getD pair.2 0 := by
    rw [heLoc, ← List.getD_eq_getElem st.reverse 0 heAr_lt_rev]
  have heLoc_mem : eLoc ∈ (st.locals pair.1).S.toHGraph.edges := by
    rw [heLoc_eq]
    obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp heAr_mem_E
    rw [← heq, hOk.hRev e₀ he₀]; exact he₀
  subst hdesc_eq
  -- Extract `(st.locals pair.1)` and carve one stride from `st.seedRem`.
  obtain ⟨restReg, hExt, hUpd⟩ := connChipRegistry_extract_box st.S st.locals st.S.nodeNext pair.1 hcur.1 hcur.2.1 hcur.2.2.1
  sep_apply hExt
  wr_set strideVal := connChipSeedStride C.s C.kB C.r
  have hBud_pos : 1 ≤ connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T := by
    rw [hQ_cons, List.length_cons]
    unfold connChipQueueBudget; wr_omega
  have hStride_le : strideVal ≤ st.seedRem := by
    have h1 : connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T * strideVal ≤ st.seedRem := hI.hSeedTank
    have h2 : strideVal ≤ connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T * strideVal :=
      Nat.le_mul_of_pos_left _ hBud_pos
    wr_omega
  wr_set seedRem' := st.seedRem - strideVal
  have hSeedRem' : seedRem' + strideVal = st.seedRem := Nat.sub_add_cancel hStride_le
  have hseedTank_eq : Assn.tank st.seedPtr st.seedRem = Assn.tank st.seedPtr (strideVal + seedRem') := by
    rw [Nat.add_comm, hSeedRem']
  sep_apply hseedTank_eq
  -- Explicit `have`s for every side condition of `connChipSeedWrapSpec`!
  have hLocV : (st.locals pair.1).S.Valid := hOk.hV
  have hLocRank : (st.locals pair.1).S.toHGraph.rank ≤ C.r := hOk.hRank
  have hks_s : C.kB + 1 ≤ C.s := hS.hks
  have hLocUnbr : (st.locals pair.1).S.toHGraph.IsUnbreakable C.s (C.kB + 1) := hOk.hUnbr
  have hEmLe : (st.locals pair.1).S.capE ≤ 2 * (C.m + 1) := by
    have := hOk.hCapE; have := hOk.hAlloc_le; wr_omega
  have hLocAddrs : (st.locals pair.1).L.FullAddrs w (st.locals pair.1).S := hOk.hAddrs
  have hBaseW : st.seedPtr + strideVal + 2 < 2 ^ w := by have := hI.hSeedAddr; wr_omega
  have hCntW : C.cntP + (C.s + 2) < 2 ^ w := hS.hcntAddr
  have hOutW : C.seedOutP + 2 < 2 ^ w := hS.hseedOutAddr
  have hStrW : strideVal + 2 < 2 ^ w := hS.hW_fit
  subst hslotW houtLen hW hstride
  sep_step from (ConnChipSeedWrapIn.mk (st.locals pair.1).L (st.locals pair.1).S
    eLoc C.s C.kB C.r (2 * (C.m + 1)) seedRem') with htag_bit hno hyes
  sep_step -- mem[stateP] := seedPtr + stride
  clear hLocV hLocRank hks_s hLocUnbr hEmLe hLocAddrs hBaseW hCntW hOutW hStrW
  -- Restore `(st.locals pair.1)` into `connChipRegistryAssn`.
  have hreg_restore : connChipRegBox restReg * hgAssn (st.locals pair.1).L (st.locals pair.1).S *
      Assn.list (st.locals pair.1).fwdP (st.locals pair.1).F =
      connChipRegistryAssn st.S st.locals st.S.nodeNext := by
    have h1 := hUpd (st.locals pair.1)
    rwa [Function.update_eq_self] at h1
  sep_apply hreg_restore
  sep_apply stepMarksBox_eq C (st.seedPtr + strideVal) seedRem'
  sep_apply stepCoreBox_eq C st (st.seedPtr + strideVal)
  -- Subcase 2b(i): no chip found (`tag == 0`).
  sep_step
  · have hno' : ∀ D, st.reverse.getD pair.2 0 ∈ D →
        ¬ (st.locals pair.1).S.toHGraph.IsConnChip C.s (C.kB + 1) D := by
      rw [← heLoc_eq]; exact hno hcond_2
    sep_apply (Assn.noDebt_list ptr C_1).le_gc
    sep_step -- flatten `(deq ;; ret) ;; rest`
    sep_step from (C.qCap, st.qHd, pair, Q_tail)
    let st' : ConnChipLoopState :=
      { st with
        qHd := st.qHd + 1, Q := Q_tail,
        seedPtr := st.seedPtr + strideVal, seedRem := seedRem',
        outPair0 := pair.1, outPair1 := pair.2, seedOut0 := ptr, seedOut1 := C_1.length }
    have hDrop : C.Inv w st' ∧ C.budget st' < C.budget st :=
      inv_drop_rejected (so0 := ptr) (so1 := C_1.length) hQ_cons hI hcur hSeedRem' hno'
    sep_apply stepTailBox_from_boxes C st st' (st.seedPtr + strideVal) seedRem' ptr C_1.length
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    sep_apply stateAssn_close_step1 C st st' (st.qHd + 1) Q_tail pair.1 pair.2 (stepTailBox C st')
      rfl rfl rfl rfl rfl rfl
    refine SE.ret_seq (EvalsTo.const (show 1 < 2 ^ w by have := hS.h17; wr_omega)) rfl rfl ?_
    dsimp only [Spec.withCost, connChipLoopStepSpec, Expr.size, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of st' le_rfl) le_rfl)
    rw [step_pure_eq_one ⟨rfl, Or.inr rfl, hDrop.1, fun h => by wr_omega, fun _ => hDrop.2⟩, one_mul]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
      have hcr := step_remCred_rej (C := C) (x := ⟨(st.locals pair.1).L, (st.locals pair.1).S,
        eLoc, C.s, C.kB, C.r, 2 * (C.m + 1), seedRem'⟩) rfl rfl rfl
      wr_linarith only [hcr]))
  -- Subcase 2b(ii): chip found (`tag == 1`)!
  sep_step -- nop after `if tag == 0`
  have hyes' := hyes (by wr_omega)
  have hso1 : C.seedOutP + 1 < 2 ^ w := by have := hS.hseedOutAddr; wr_omega
  sep_step -- cPtr := mem[seedOutP]
  sep_step -- cLen := mem[seedOutP + 1]
  -- Reassemble `C.stateAssn stMid` and call `connChipDoSplit`.
  let stMid : ConnChipLoopState :=
    { st with
      seedPtr := st.seedPtr + strideVal, seedRem := seedRem',
      outPair0 := pair.1, outPair1 := pair.2,
      seedOut0 := ptr, seedOut1 := C_1.length }
  sep_apply stepTailBox_from_boxes C st stMid (st.seedPtr + strideVal) seedRem' ptr C_1.length
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  sep_apply stateAssn_close_step1 C st stMid st.qHd (pair :: Q_tail) pair.1 pair.2 (stepTailBox C stMid)
    rfl rfl hQ_cons.symm rfl rfl rfl
  -- Single bundled precondition for `connChipDoSplitSwapSpec` (zero `whnf` overhead!).
  have hCallOk : DoSplitCallOk w (ConnChipDoSplitIn.mk C st seedRem' pair.1 C_1 pair.1 pair.2) :=
    ⟨hS, hI, hSeedRem', hcur.1, hcur.2.1, hcur.2.2.1, hyes'.1, hyes'.2.1, hyes'.2.2.1,
      hyes'.2.2.2.1, hyes'.2.2.2.2.1, hyes'.2.2.2.2.2.1, hyes'.2.2.2.2.2.2⟩
  have hdoSplit' := connChipDoSplit_swap hdoSplit
  clear hdoSplit hno hyes hyes' hOk hV hVs hAds hcur hExt hUpd hreg_restore
  sep_step from (ConnChipDoSplitIn.mk C st seedRem' pair.1 C_1 pair.1 pair.2)
    with hInv' hBud'
  refine SE.ret (EvalsTo.const (show 1 < 2 ^ w by have := hS.h17; wr_omega)) rfl rfl ?_
  dsimp only [Spec.withCost, connChipLoopStepSpec, Expr.size, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of st' le_rfl) le_rfl)
  rw [step_pure_eq_one ⟨rfl, Or.inr rfl, hInv', fun h => by wr_omega, fun _ => hBud'⟩, one_mul]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
    rw [connChipSeedCost_toSeedIn_eq]; dsimp only; unfold connChipLoopStepCost; wr_omega))

end MinorDecomp
