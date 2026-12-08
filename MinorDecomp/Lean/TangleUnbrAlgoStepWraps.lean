module

public import MinorDecomp.Lean.TangleUnbrAlgoStepDefs
import MinorDecomp.Lean.TangleUnbrAlgoSeedCost
import MinorDecomp.Wram.FastArithHook

/-!
# Verified wrappers for front-checking and seed-searching in Lemma 11.4

* `connChipFrontWrap_meets`: reads SBD array pointers from `sbdDescP` and calls
  `connChipFrontCurrent` in `O(1)` (`360`) steps.
* `connChipSeedWrap_meets`: slices one stride of `seedTank`, splits the global zeroed edge-mark
  arrays to `S.capE`, writes the seed edge, and calls `connChipSeed` in `connChipSeedCost + 180`
  steps, returning the remaining tank and restored global mark arrays.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Wrapper 1: `connChipFrontWrap` (`O(1)` steps) -/

/-- Specification for `connChipFrontWrap`: checks whether the front pair of a nonempty queue is
current in the stored SBD `S` at `L.descP`, preserving `sbdAssn L S` and both queues. -/
def connChipFrontWrapSpec (w : ℕ) :
    Spec (HGraph ℕ ℕ × SBDLayout × SBDState × ℕ × ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (G, L, S, cap, hd, pair, Q) args =>
    ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (outPairP : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [L.descP, nodeQ, edgeQ, outPairP] ∧
        S.Valid G ∧ L.AddrsOk S w ∧ 1 < 2 ^ w⌝ *
      sbdAssn L S *
      Assn.queue nodeQ cap hd ((pair :: Q).map Prod.fst) *
      Assn.queue edgeQ cap hd ((pair :: Q).map Prod.snd) *
      (outPairP ↦ a0) * (outPairP + 1 ↦ a1)
  post := fun (_G, L, S, cap, hd, pair, Q) args result =>
    ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (outPairP : ℕ),
      ⌜args = [L.descP, nodeQ, edgeQ, outPairP] ∧
        (result = 0 ∨ result = 1) ∧
        (result = 1 ↔ S.IsCurrentPair pair)⌝ *
      sbdAssn L S *
      Assn.queue nodeQ cap hd ((pair :: Q).map Prod.fst) *
      Assn.queue edgeQ cap hd ((pair :: Q).map Prod.snd) *
      (outPairP ↦ pair.1) * (outPairP + 1 ↦ pair.2)

private def sbdDescRest4_11 (L : SBDLayout) : Assn :=
  Assn.list (L.descP + 4) [L.nLeafEdgeP, L.nDegP, L.nSizeP, L.nParEdgeP,
    L.nEdgeHeadP, L.teActiveP, L.teAdhHeadP, L.teAdhLenP]

private def sbdDescRest13_20 (L : SBDLayout) : Assn :=
  Assn.list (L.descP + 13) [L.hOppP, L.hEdgeP, L.hPrevP, L.hNextP,
    L.hTorsoEP, L.aVertP, L.aNextP, L.vGlobP]

private lemma sbd_desc_front (L : SBDLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.hgL.descP) *
      (L.descP + 2 ↦ L.nActiveP) * (L.descP + 3 ↦ L.nIsLeafP) *
      sbdDescRest4_11 L * (L.descP + 12 ↦ L.hNodeP) *
      sbdDescRest13_20 L * (L.descP + 21 ↦ L.eToHP) *
      (L.descP + 22 ↦ L.gMarkP) := by
  unfold SBDLayout.descList sbdDescRest4_11 sbdDescRest13_20
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private def hgDescRest1_3 (L : HGLayout) : Assn :=
  Assn.list (L.descP + 1) [L.vDegP, L.vIncHeadP, L.vMarkP]

private def hgDescRest5_12 (L : HGLayout) : Assn :=
  Assn.list (L.descP + 5) [L.eSizeP, L.eIncHeadP, L.eMarkP, L.incVP, L.incEP,
    L.viPrevP, L.viNextP, L.eiNextP]

private lemma hg_desc_front (L : HGLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * hgDescRest1_3 L * (L.descP + 4 ↦ L.eActiveP) * hgDescRest5_12 L := by
  unfold HGLayout.descList hgDescRest1_3 hgDescRest5_12
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private def sbdNodeRest (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg *
  Assn.list L.nSizeP S.nSize * Assn.list L.nParEdgeP S.nParEdge *
  Assn.list L.nEdgeHeadP S.nEdgeHead

private def sbdEdgeRest1 (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen

private def sbdEdgeRest2 (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge *
  Assn.list L.hPrevP S.hPrev * Assn.list L.hNextP S.hNext *
  Assn.list L.hTorsoEP S.hTorsoE

private def hgRest1 (L : HGLayout) (S : HGState) : Assn :=
  Assn.list (L.hdrP + 1) [S.incNext, S.numEdges, S.totalInc] *
  Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark

private def hgRest2 (L : HGLayout) (S : HGState) : Assn :=
  Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
  Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV *
  Assn.list L.incEP S.incE * Assn.list L.viPrevP S.viPrev *
  Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext

private lemma sbdAssn_open_front (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      (L.hdrP ↦ S.nodeNext) * Assn.list (L.hdrP + 1) [S.teNext, S.adhNext, S.vNext, S.root] *
      Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf * sbdNodeRest L S *
      sbdEdgeRest1 L S * Assn.list L.hNodeP S.hNode * sbdEdgeRest2 L S *
      sbdAdhAssn L S *
      Assn.list L.hgL.descP L.hgL.descList *
      (L.hgL.hdrP ↦ S.hg.edgeNext) * hgRest1 L.hgL S.hg *
      Assn.list L.hgL.eActiveP S.hg.eActive * hgRest2 L.hgL S.hg *
      Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark := by
  unfold sbdAssn sbdNodeAssn sbdEdgeAssn sbdArenaAssn hgAssn
    sbdNodeRest sbdEdgeRest1 sbdEdgeRest2 hgRest1 hgRest2
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

theorem connChipFrontWrap_meets {w : ℕ} {prog : Program} {f frontCurP : ℕ}
    (hp : prog.procs[f]? = some (connChipFrontWrap frontCurP))
    (hfc : Meets w prog frontCurP ((connChipFrontCurrentSpec w).withCost fun _ _ => 250)) :
    Meets w prog f ((connChipFrontWrapSpec w).withCost fun _ _ => 360) := by
  sep_enter ⟨G, L, S, cap, hd, pair, Q⟩ with hV hAd hw1
  sep_apply sbdAssn_open_front L S
  sep_apply sbd_desc_front L
  sep_apply hg_desc_front L.hgL
  have h1 : L.descP + 1 < 2 ^ w := by have := hAd.descP; wr_omega
  have h2 : L.descP + 2 < 2 ^ w := by have := hAd.descP; wr_omega
  have h3 : L.descP + 3 < 2 ^ w := by have := hAd.descP; wr_omega
  have h12 : L.descP + 12 < 2 ^ w := by have := hAd.descP; wr_omega
  have h21 : L.descP + 21 < 2 ^ w := by have := hAd.descP; wr_omega
  have hhg4 : L.hgL.descP + 4 < 2 ^ w := by have := hAd.hgDescP; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hna : L.nActiveP + S.capN < 2 ^ w := hAd.nActiveP
  have hnl : L.nIsLeafP + S.capN < 2 ^ w := hAd.nIsLeafP
  have hea : L.hgL.eActiveP + S.hg.capE < 2 ^ w := hAd.hgEActiveP
  have hinv : L.eToHP + S.hg.capE < 2 ^ w := hAd.eToHP
  have hown : L.hNodeP + 2 * S.capTE < 2 ^ w := hAd.hNodeP
  sep_step from (ConnChipFrontIn.mk G S cap hd pair Q) with hbit hiff
  sep_apply (hg_desc_front L.hgL).symm
  sep_apply (sbd_desc_front L).symm
  sep_apply (sbdAssn_open_front L S).symm
  sep_run

/-! ## Wrapper 2: `connChipSeedWrap` (`connChipSeedCost + 200` steps) -/

/-- Input bundle for `connChipSeedWrap`. -/
structure ConnChipSeedWrapIn where
  L : HGLayout
  S : HGState
  seed : ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  emLen : ℕ
  remTank : ℕ

/-- Concrete `ConnChipSeedIn` constructed from `ConnChipSeedWrapIn` after slicing one stride of
`seedTank`. -/
def ConnChipSeedWrapIn.toSeedIn (x : ConnChipSeedWrapIn) : ConnChipSeedIn where
  enum :=
    { L := x.L
      S := x.S
      I := [x.seed]
      irest := List.replicate (2 * (3 * (x.s + 1) ^ x.r)) 0
      X := []
      xrest := List.replicate (x.kB + 1) 0
      vOut := List.replicate (connChipSeedSlotWidth x.s x.kB x.r) 0
      bdOut := List.replicate (connChipSeedSlotWidth x.s x.kB x.r) 0
      cb := List.replicate (connChipSeedSlotWidth x.s x.kB x.r) 0
      mb := List.replicate 4 0
      qb := List.replicate (3 * (x.s + 1) ^ x.r + 1) 0
      orest := List.replicate (connChipSeedOutLen x.s x.kB x.r) 0
      s := x.s
      kB := x.kB
      r := x.r
      p := 3 }
  seed := x.seed
  B := chipTreeMaxNodes x.s (x.kB + 1)
  W := connChipSeedWorkW x.s x.kB x.r
  pairDst := List.replicate 2 0

/-- Specification for `connChipSeedWrap`: consumes one stride of `seedTank`, splits the global
`emP`/`emAP` mark arrays to `x.S.capE` and restores them, and returns the exact `connChipSeedSpec`
decision and optional chip `(ptr, C)`. -/
def connChipSeedWrapSpec (w : ℕ) : Spec ConnChipSeedWrapIn where
  pre := fun x args =>
    ⨆ (base : ℕ) (emP : ℕ) (emAP : ℕ) (cntP : ℕ) (out : ℕ) (oldPtr : ℕ) (oldLen : ℕ),
      let stride := connChipSeedStride x.s x.kB x.r
      ⌜args = [x.L.descP, x.seed, base, connChipSeedSlotWidth x.s x.kB x.r,
          connChipSeedOutLen x.s x.kB x.r, connChipSeedWorkW x.s x.kB x.r,
          x.s, x.kB, x.r, emP, emAP, cntP, out] ∧
        x.S.Valid ∧ x.seed ∈ x.S.toHGraph.edges ∧ x.S.toHGraph.rank ≤ x.r ∧
        x.kB + 1 ≤ x.s ∧ x.S.toHGraph.IsUnbreakable x.s (x.kB + 1) ∧
        x.S.capE ≤ x.emLen ∧ x.L.FullAddrs w x.S ∧
        base + stride + 2 < 2 ^ w ∧
        cntP + (x.s + 2) < 2 ^ w ∧ out + 2 < 2 ^ w ∧
        stride + 2 < 2 ^ w⌝ *
      hgAssn x.L x.S *
      Assn.tank base (stride + x.remTank) *
      Assn.list emP (List.replicate x.emLen 0) *
      Assn.list emAP (List.replicate x.emLen 0) *
      Assn.list cntP (List.replicate (x.s + 2) 0) *
      (out ↦ oldPtr) * (out + 1 ↦ oldLen)
  post := fun x args result =>
    ⨆ (base : ℕ) (emP : ℕ) (emAP : ℕ) (cntP : ℕ) (out : ℕ) (ptr : ℕ) (C : List ℕ),
      let stride := connChipSeedStride x.s x.kB x.r
      ⌜args = [x.L.descP, x.seed, base, connChipSeedSlotWidth x.s x.kB x.r,
          connChipSeedOutLen x.s x.kB x.r, connChipSeedWorkW x.s x.kB x.r,
          x.s, x.kB, x.r, emP, emAP, cntP, out] ∧
        (result = 0 ∨ result = 1) ∧
        (result = 0 → ∀ D, x.seed ∈ D →
          ¬ x.S.toHGraph.IsConnChip x.s (x.kB + 1) D) ∧
        (result = 1 → C.Nodup ∧ C.length ≤ 3 * (x.s + 1) ^ x.r ∧
          C.toFinset ⊆ x.S.toHGraph.edges ∧ 2 ≤ C.length ∧
          2 ≤ (x.S.toHGraph.compl C.toFinset).card ∧
          x.S.toHGraph.IsDoublyWellLinked C.toFinset ∧
          x.S.toHGraph.lam C.toFinset ≤ max x.kB x.r)⌝ *
      hgAssn x.L x.S *
      Assn.tank (base + stride) x.remTank *
      Assn.list emP (List.replicate x.emLen 0) *
      Assn.list emAP (List.replicate x.emLen 0) *
      Assn.list cntP (List.replicate (x.s + 2) 0) *
      (out ↦ ptr) * (out + 1 ↦ C.length) * Assn.list ptr C

/-- Split one `connChipSeedStride`-sized tank into the exact 12 scratch buffers required by
`connChipSeedSpec.pre`, with leftover padding absorbed into `Assn.gc`. -/
lemma connChipSeed_tank_split (base s kB r : ℕ) :
    let slotW := connChipSeedSlotWidth s kB r
    let outLen := connChipSeedOutLen s kB r
    let workLen := connChipSeedWorkLen s kB r
    let T := 3 * (s + 1) ^ r
    Assn.tank base (connChipSeedStride s kB r) ≤
      (base ↦ 0) * Assn.list (base + 1) (List.replicate (2 * T) 0) *
      Assn.list (base + slotW) (List.replicate (kB + 1) 0) *
      Assn.list (base + 2 * slotW) (List.replicate slotW 0) *
      Assn.list (base + 3 * slotW) (List.replicate slotW 0) *
      (base + 4 * slotW ↦ 0) * (base + 4 * slotW + 1 ↦ 0) *
      Assn.list (base + 5 * slotW) (List.replicate slotW 0) *
      Assn.list (base + 6 * slotW) (List.replicate 4 0) *
      Assn.list (base + 7 * slotW) (List.replicate (T + 1) 0) *
      (base + 8 * slotW ↦ 0) *
      Assn.list (base + 9 * slotW) (List.replicate 2 0) *
      Assn.list (base + 10 * slotW) (List.replicate outLen 0) *
      Assn.tank (base + 10 * slotW + outLen) workLen * Assn.gc := by
  dsimp only
  wr_set slotW := connChipSeedSlotWidth s kB r
  wr_set outLen := connChipSeedOutLen s kB r
  wr_set workLen := connChipSeedWorkLen s kB r
  wr_set T := 3 * (s + 1) ^ r
  have h1 : 2 * T + 1 ≤ slotW := by
    have hmul : 2 * T + 1 ≤ (r + 1) * (2 * T + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
    dsimp only [T] at hmul
    unfold slotW connChipSeedSlotWidth; wr_omega
  have h2 : kB + 1 ≤ slotW := by unfold slotW connChipSeedSlotWidth; wr_omega
  have h3 : 4 ≤ slotW := by unfold slotW connChipSeedSlotWidth; wr_omega
  have h4 : T + 1 ≤ slotW := by wr_omega
  have h10_eq : Assn.tank base (10 * slotW) =
      Assn.tank base slotW *
      Assn.tank (base + slotW) slotW *
      Assn.tank (base + 2 * slotW) slotW *
      Assn.tank (base + 3 * slotW) slotW *
      Assn.tank (base + 4 * slotW) slotW *
      Assn.tank (base + 5 * slotW) slotW *
      Assn.tank (base + 6 * slotW) slotW *
      Assn.tank (base + 7 * slotW) slotW *
      Assn.tank (base + 8 * slotW) slotW *
      Assn.tank (base + 9 * slotW) slotW := by
    have hstep : ∀ (p k : ℕ), Assn.tank p ((k + 1) * slotW) =
        Assn.tank p (k * slotW) * Assn.tank (p + k * slotW) slotW := fun p k => by
      rw [Nat.add_mul, Nat.one_mul, tank_split_add]
    rw [show 10 * slotW = (9 + 1) * slotW from rfl, hstep,
      show 9 * slotW = (8 + 1) * slotW from rfl, hstep,
      show 8 * slotW = (7 + 1) * slotW from rfl, hstep,
      show 7 * slotW = (6 + 1) * slotW from rfl, hstep,
      show 6 * slotW = (5 + 1) * slotW from rfl, hstep,
      show 5 * slotW = (4 + 1) * slotW from rfl, hstep,
      show 4 * slotW = (3 + 1) * slotW from rfl, hstep,
      show 3 * slotW = (2 + 1) * slotW from rfl, hstep,
      show 2 * slotW = (1 + 1) * slotW from rfl, hstep, Nat.one_mul]
  have hsplit : Assn.tank base (connChipSeedStride s kB r) =
      Assn.tank base slotW *
      Assn.tank (base + slotW) slotW *
      Assn.tank (base + 2 * slotW) slotW *
      Assn.tank (base + 3 * slotW) slotW *
      Assn.tank (base + 4 * slotW) slotW *
      Assn.tank (base + 5 * slotW) slotW *
      Assn.tank (base + 6 * slotW) slotW *
      Assn.tank (base + 7 * slotW) slotW *
      Assn.tank (base + 8 * slotW) slotW *
      Assn.tank (base + 9 * slotW) slotW *
      Assn.tank (base + 10 * slotW) outLen *
      Assn.tank (base + 10 * slotW + outLen) workLen := by
    unfold connChipSeedStride
    rw [tank_split_add, tank_split_add, h10_eq, ← Nat.add_assoc]
  rw [hsplit]
  have b0 : Assn.tank base slotW ≤ (base ↦ 0) * Assn.list (base + 1) (List.replicate (2 * T) 0) * Assn.gc := by
    have ht := tank_to_list_gc base (2 * T + 1) slotW h1
    have hrep : Assn.list base (List.replicate (2 * T + 1) 0) =
        (base ↦ 0) * Assn.list (base + 1) (List.replicate (2 * T) 0) := by
      rw [show 2 * T + 1 = (2 * T).succ from rfl, List.replicate_succ, Assn.list]
    rwa [hrep] at ht
  have b1 := tank_to_list_gc (base + slotW) (kB + 1) slotW h2
  have b2 := tank_to_list_gc (base + 2 * slotW) slotW slotW le_rfl
  have b3 := tank_to_list_gc (base + 3 * slotW) slotW slotW le_rfl
  have b4 := tank_two_le_gc (base + 4 * slotW) slotW (by wr_omega)
  have b5 := tank_to_list_gc (base + 5 * slotW) slotW slotW le_rfl
  have b6 := tank_to_list_gc (base + 6 * slotW) 4 slotW h3
  have b7 := tank_to_list_gc (base + 7 * slotW) (T + 1) slotW h4
  have b8 := tank_one_le_gc (base + 8 * slotW) slotW (by wr_omega)
  have b9 := tank_to_list_gc (base + 9 * slotW) 2 slotW (by wr_omega)
  have b10 := tank_to_list_gc (base + 10 * slotW) outLen outLen le_rfl
  have hmul :
      Assn.tank base slotW * Assn.tank (base + slotW) slotW * Assn.tank (base + 2 * slotW) slotW *
      Assn.tank (base + 3 * slotW) slotW * Assn.tank (base + 4 * slotW) slotW *
      Assn.tank (base + 5 * slotW) slotW * Assn.tank (base + 6 * slotW) slotW *
      Assn.tank (base + 7 * slotW) slotW * Assn.tank (base + 8 * slotW) slotW *
      Assn.tank (base + 9 * slotW) slotW * Assn.tank (base + 10 * slotW) outLen *
      Assn.tank (base + 10 * slotW + outLen) workLen ≤
      ((base ↦ 0) * Assn.list (base + 1) (List.replicate (2 * T) 0) * Assn.gc) *
      (Assn.list (base + slotW) (List.replicate (kB + 1) 0) * Assn.gc) *
      (Assn.list (base + 2 * slotW) (List.replicate slotW 0) * Assn.gc) *
      (Assn.list (base + 3 * slotW) (List.replicate slotW 0) * Assn.gc) *
      ((base + 4 * slotW ↦ 0) * (base + 4 * slotW + 1 ↦ 0) * Assn.gc) *
      (Assn.list (base + 5 * slotW) (List.replicate slotW 0) * Assn.gc) *
      (Assn.list (base + 6 * slotW) (List.replicate 4 0) * Assn.gc) *
      (Assn.list (base + 7 * slotW) (List.replicate (T + 1) 0) * Assn.gc) *
      ((base + 8 * slotW ↦ 0) * Assn.gc) *
      (Assn.list (base + 9 * slotW) (List.replicate 2 0) * Assn.gc) *
      (Assn.list (base + 10 * slotW) (List.replicate outLen 0) * Assn.gc) *
      Assn.tank (base + 10 * slotW + outLen) workLen :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le b0 b1) b2) b3) b4) b5)
      b6) b7) b8) b9) b10) le_rfl
  refine hmul.trans (le_of_eq ?_)
  have hgc : ∀ A B : Assn, A * Assn.gc * (B * Assn.gc) = A * B * Assn.gc := fun A B => by
    calc A * Assn.gc * (B * Assn.gc) = A * B * (Assn.gc * Assn.gc) := by ac_rfl
      _ = A * B * Assn.gc := by rw [Assn.gc_mul_gc]
  simp only [hgc]
  ac_rfl

private lemma replicate_split {α : Type*} (a : α) {k n : ℕ} (h : k ≤ n) :
    List.replicate n a = List.replicate k a ++ List.replicate (n - k) a := by
  rw [← List.replicate_add, Nat.add_sub_cancel' h]

private def hgArraysAll (L : HGLayout) (S : HGState) : Assn :=
  Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
  Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
  Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
  Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV *
  Assn.list L.incEP S.incE * Assn.list L.viPrevP S.viPrev *
  Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext

private lemma hgAssn_open_numEdges (L : HGLayout) (S : HGState) :
    hgAssn L S =
      (L.descP ↦ L.hdrP) * Assn.list (L.descP + 1) L.descList.tail *
      (L.hdrP ↦ S.edgeNext) * (L.hdrP + 1 ↦ S.incNext) *
      (L.hdrP + 2 ↦ S.numEdges) * (L.hdrP + 3 ↦ S.totalInc) *
      hgArraysAll L S := by
  unfold hgAssn HGLayout.descList hgArraysAll
  simp only [List.tail_cons, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

set_option maxHeartbeats 800000 in
theorem connChipSeedWrap_meets {w : ℕ} {prog : Program} {f seedP : ℕ}
    (hp : prog.procs[f]? = some (connChipSeedWrap seedP))
    (hseed : Meets w prog seedP ((connChipSeedSpec w).withCost fun x _ => connChipSeedCost x)) :
    Meets w prog f ((connChipSeedWrapSpec w).withCost fun x _ =>
      connChipSeedCost x.toSeedIn + 200) := by
  sep_enter x with hV hSeedE hRank hks hUnbr hEmLe hAddrs hBaseW hCntW hOutW hStrW
  wr_set slotW := connChipSeedSlotWidth x.s x.kB x.r
  wr_set outLen := connChipSeedOutLen x.s x.kB x.r
  wr_set workW := connChipSeedWorkW x.s x.kB x.r
  wr_set workLen := connChipSeedWorkLen x.s x.kB x.r
  wr_set stride := connChipSeedStride x.s x.kB x.r
  wr_set T := 3 * (x.s + 1) ^ x.r
  -- Open `hgAssn` just enough to read `hdr := mem[descP]` and `total := mem[hdr + 2]`.
  sep_apply hgAssn_open_numEdges x.L x.S
  have hhdr2 : x.L.hdrP + 2 < 2 ^ w := by have := hAddrs.2.1; wr_omega
  sep_step -- hdr := mem[descP]
  sep_step -- total := mem[hdr + 2]
  sep_apply (hgAssn_open_numEdges x.L x.S).symm
  -- Split `seedTank` into `[base, base + stride)` + remainder, then into the 12 scratch buffers.
  sep_apply tank_split_add base stride x.remTank
  sep_apply connChipSeed_tank_split base x.s x.kB x.r
  -- Split `emP` and `emAP` at `x.S.capE`.
  have hem_eq : Assn.list emP (List.replicate x.emLen 0) =
      Assn.list emP (List.replicate x.S.capE 0) *
      Assn.list (emP + x.S.capE) (List.replicate (x.emLen - x.S.capE) 0) := by
    conv_lhs => rw [replicate_split 0 hEmLe, Assn.list_append, List.length_replicate]
  have hemA_eq : Assn.list emAP (List.replicate x.emLen 0) =
      Assn.list emAP (List.replicate x.S.capE 0) *
      Assn.list (emAP + x.S.capE) (List.replicate (x.emLen - x.S.capE) 0) := by
    conv_lhs => rw [replicate_split 0 hEmLe, Assn.list_append, List.length_replicate]
  sep_apply hem_eq
  sep_apply hemA_eq
  -- Advance pointer arithmetic (12 pure steps + 1 store `mem[iP] := seed`).
  have hstr_eq : stride = 10 * slotW + outLen + workLen := rfl
  have hfit1 : base + slotW < 2 ^ w := by wr_omega
  have hfit2 : base + slotW + slotW < 2 ^ w := by wr_omega
  have hfit3 : base + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit4 : base + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit5 : base + slotW + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit6 : base + slotW + slotW + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit7 : base + slotW + slotW + slotW + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit8 : base + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit9 : base + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit10 : base + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW < 2 ^ w := by wr_omega
  have hfit11 : base + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW + slotW + outLen < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step -- mem[iP] := seed
  -- Merge `(base ↦ x.seed)` with `Assn.list (base + 1) (replicate (2 * T) 0)`.
  have hiP_eq : (base ↦ x.seed) * Assn.list (base + 1) (List.replicate (2 * T) 0) =
      Assn.list base (x.toSeedIn.enum.I ++ x.toSeedIn.enum.irest) := by
    simp only [ConnChipSeedWrapIn.toSeedIn, List.cons_append, List.nil_append, Assn.list, T]
  sep_apply hiP_eq
  -- Verify `x.toSeedIn.enum.toRec.Ok w`.
  have hRecOk : x.toSeedIn.enum.toRec.Ok w := by
    have h2T1 : 2 * T + 1 ≤ slotW := by
      have hmul : 2 * T + 1 ≤ (x.r + 1) * (2 * T + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
      dsimp only [T] at hmul
      unfold slotW connChipSeedSlotWidth; wr_omega
    have hr2T : x.r * (1 + 2 * (3 * (x.s + 1) ^ x.r)) ≤ connChipSeedSlotWidth x.s x.kB x.r := by
      have hmul : x.r * (2 * (3 * (x.s + 1) ^ x.r) + 1) ≤ (x.r + 1) * (2 * (3 * (x.s + 1) ^ x.r) + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      unfold connChipSeedSlotWidth
      have hcomm : 1 + 2 * (3 * (x.s + 1) ^ x.r) = 2 * (3 * (x.s + 1) ^ x.r) + 1 := by wr_omega
      rw [hcomm]; wr_omega
    have hlc := lcBound_le_pow x.S.toHGraph x.s x.kB [x.seed] []
    simp only [List.length_nil, Nat.sub_zero] at hlc
    have hlc_mul : lcBound x.S.toHGraph x.s x.kB [x.seed] [] * (T + 1) ≤ outLen :=
      Nat.mul_le_mul_right (T + 1) hlc
    refine ⟨hV, List.nodup_singleton _, fun e he => by
        simp only [ConnChipSeedWrapIn.toSeedIn, LcChipIn.toRec, List.mem_singleton] at he
        exact he ▸ hSeedE,
      List.nodup_nil, hRank, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hAddrs.toLcAddrs⟩
    all_goals simp only [ConnChipSeedWrapIn.toSeedIn, LcChipIn.toRec,
      List.length_singleton, List.length_nil, List.length_replicate, Nat.zero_add]
    all_goals first | exact hr2T | exact hlc_mul | wr_omega
  have h2T1 : 2 * T + 1 ≤ slotW := by
    have hmul : 2 * T + 1 ≤ (x.r + 1) * (2 * T + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
    dsimp only [T] at hmul
    unfold slotW connChipSeedSlotWidth; wr_omega
  have ha2 : base + 2 * slotW = vOutP := by wr_omega
  have ha3 : base + 3 * slotW = vOutP + slotW := by wr_omega
  have ha4 : base + 4 * slotW = hdrP := by wr_omega
  have ha5 : base + 5 * slotW = hdrP + slotW := by wr_omega
  have ha6 : base + 6 * slotW = mP := by wr_omega
  have ha7 : base + 7 * slotW = mP + slotW := by wr_omega
  have ha8 : base + 8 * slotW = posP := by wr_omega
  have ha9 : base + 9 * slotW = posP + slotW := by wr_omega
  have ha10 : base + 10 * slotW = outP := by wr_omega
  have hwork_eq : Assn.tank (base + 10 * slotW + outLen) workLen =
      Assn.tank (outP + outLen)
        (24 * x.toSeedIn.W * chipTreeMaxNodes (x.toSeedIn.enum.s + 1) (x.toSeedIn.enum.kB + 1)) := by
    congr 1; wr_omega
  have hsf1 : outP + outLen +
      24 * x.toSeedIn.W * chipTreeMaxNodes (x.toSeedIn.enum.s + 1) (x.toSeedIn.enum.kB + 1) + 2 < 2 ^ w := by
    change outP + outLen + workLen + 2 < 2 ^ w; wr_omega
  have hsf2 : outP + x.toSeedIn.enum.orest.length < 2 ^ w := by
    simp only [ConnChipSeedWrapIn.toSeedIn, List.length_replicate]; wr_omega
  have hsf3 : base + (x.toSeedIn.enum.I.length + x.toSeedIn.enum.irest.length) < 2 ^ w := by
    simp only [ConnChipSeedWrapIn.toSeedIn, List.length_singleton, List.length_replicate]
    change base + (1 + 2 * T) < 2 ^ w; wr_omega
  have hsf4 : base + slotW + (x.toSeedIn.enum.X.length + x.toSeedIn.enum.xrest.length) < 2 ^ w := by
    simp only [ConnChipSeedWrapIn.toSeedIn, List.length_nil, List.length_replicate]
    have : x.kB + 1 ≤ slotW := by unfold slotW connChipSeedSlotWidth; wr_omega
    wr_omega
  have hsf5 : vOutP + x.toSeedIn.enum.vOut.length < 2 ^ w := by
    simp only [ConnChipSeedWrapIn.toSeedIn, List.length_replicate]; wr_omega
  have hsf6 : vOutP + slotW + x.toSeedIn.enum.bdOut.length < 2 ^ w := by
    simp only [ConnChipSeedWrapIn.toSeedIn, List.length_replicate]; wr_omega
  have hsf7 : mP + slotW + (x.toSeedIn.enum.p * (x.toSeedIn.enum.s + 1) ^ x.toSeedIn.enum.r + 1) < 2 ^ w := by
    simp only [ConnChipSeedWrapIn.toSeedIn]
    change mP + slotW + (T + 1) < 2 ^ w; wr_omega
  sep_apply (congrArg (fun p => Assn.list p (List.replicate slotW 0)) ha2)
  sep_apply (congrArg (fun p => Assn.list p (List.replicate slotW 0)) ha3)
  sep_apply (congrArg (fun p => (p ↦ 0) * (p + 1 ↦ 0)) ha4)
  sep_apply (congrArg (fun p => Assn.list p (List.replicate slotW 0)) ha5)
  sep_apply (congrArg (fun p => Assn.list p (List.replicate 4 0)) ha6)
  sep_apply (congrArg (fun p => Assn.list p (List.replicate (T + 1) 0)) ha7)
  sep_apply (congrArg (fun p => p ↦ 0) ha8)
  sep_apply (congrArg (fun p => Assn.list p (List.replicate 2 0)) ha9)
  sep_apply (congrArg (fun p => Assn.list p (List.replicate outLen 0)) ha10)
  sep_apply hwork_eq
  -- facts needed for the `seedP` call under `toSeedIn`
  have htot_seed : total = x.toSeedIn.enum.S.numEdges := by assumption
  have hks_seed : x.toSeedIn.enum.kB + 1 ≤ x.toSeedIn.enum.s := hks
  have hcnt_seed : cntP + (x.toSeedIn.enum.s + 1 + 1) < 2 ^ w := hCntW
  sep_step from x.toSeedIn with h_emA h_em h_cnt h_out hbit hno hyes
  try simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some] at h_emA h_em h_cnt h_out
  subst h_emA h_em h_cnt h_out
  sep_apply hem_eq.symm
  sep_apply hemA_eq.symm
  sep_run

end MinorDecomp
