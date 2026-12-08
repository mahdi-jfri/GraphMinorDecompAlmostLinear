module

public import MinorDecomp.Lean.TDToSBDLoopMath
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the split loop of Main Lemma 4.2

The split loop of the builder visits the places `j = k - 1, …, 0` of `ord`, and at a branching
node `b ≠ c` it splits the center along the arena edges of the bucket of `b`. Before place `j`,
the loop keeps `LoopInv … j S ar`:

* the invariant `StarTreeInv` of `TDToSBDStep` holds for the store `S` and the table `ar` of
  arena edges,
* the center has as many arena edges as there are items at the center (`topSet`), and
* each counter of the store is at most its value in the star `S0` plus the work of the splits
  done so far, which is the work of all splits minus the work of the splits still to come
  (`remW`).

`LoopCaps` says that the store has room for all splits and that all counters fit in a word. Under
it, `loopInv_ready` gives everything that one split needs (`SplitReady`), and `loopInv_split`
and `loopInv_skip` give the invariant at the next place. `loopInv_init` starts the loop at the
star, and `loopInv_final` ends it with the postcondition of Main Lemma 4.2. The size of the edges
split off at `b` is the boundary size `wB b` of the children of `b` (`loopInv_sumInc`), which
gives the cost.
-/

public section

open Finset

namespace MinorDecomp

lemma ValidSLL.length_le {head cap : ℕ} {nxt slots : List ℕ} (h : ValidSLL head nxt cap slots) :
    slots.length ≤ cap := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  calc slots.toFinset.card ≤ (range cap).card :=
        card_le_card fun s hs => mem_range.mpr (h.bounds s (List.mem_toFinset.mp hs)).2
    _ = cap := card_range cap

/-- The degree of a vertex of the arena is at most the number of incidence slots. -/
lemma HGState.Valid.vDeg_le {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    S.vDeg.getD v 0 ≤ S.capI := by
  obtain ⟨hdll, hlen, -⟩ := hV.vDLL v hv
  rw [← hlen]
  exact hdll.toValidSLL.length_le.trans hV.incNext_le

namespace LeafCtx

variable {G : Graph} {X : LeafCtx} {z c : Fin X.D.k}

private lemma remW_const (a j : ℕ) : X.remW c (fun _ => a) j = a * X.remW c (fun _ => 1) j := by
  unfold remW splitW; rw [mul_sum]
  refine sum_congr rfl fun j' _ => ?_
  split_ifs <;> simp

private lemma remW_kids2_le :
    X.remW c (fun b => (X.kidsI b).card + 2) X.D.k ≤ X.N + 3 * X.D.k := by
  rw [remW_add (fun b => (X.kidsI b).card) (fun _ => 2), remW_const]
  have := X.remW_kids_le (c := c)
  have := X.remW_one_le (c := c)
  wr_omega

private lemma splitW_le_remW (g : Fin X.D.k → ℕ) {j : ℕ} (hj : j < X.D.k) :
    X.splitW c g j ≤ X.remW c g X.D.k :=
  single_le_sum (f := X.splitW c g) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)

lemma card_kidsI_le (b : Fin X.D.k) : (X.kidsI b).card ≤ X.N + X.D.k :=
  (card_le_card fun _i hi => X.mem_items.mpr (X.isItem_of_isParI (X.mem_kidsI.mp hi))).trans
    card_items_le

/-! ## The invariant -/

variable (G X z c) in
/-- **The invariant of the split loop** before place `j` of `ord`, for the store `S` and the
table `ar` of arena edges. `S0` is the star that the loop starts from. -/
structure LoopInv (S0 : SBDState) (j : ℕ) (S : SBDState) (ar : List ℕ) : Prop where
  st : ∃ lab, StarTreeInv G X z c j 0 S ar lab
  deg : S.nDeg.getD 0 0 = (X.topSet z c j).card
  capN : S.capN = S0.capN
  capTE : S.capTE = S0.capTE
  capA : S.capA = S0.capA
  capV : S.hg.capV = S0.hg.capV
  capE : S.hg.capE = S0.hg.capE
  capI : S.hg.capI = S0.hg.capI
  nodeNext : S.nodeNext + X.remW c (fun _ => 1) j = S0.nodeNext + X.remW c (fun _ => 1) X.D.k
  teNext : S.teNext + X.remW c (fun _ => 1) j = S0.teNext + X.remW c (fun _ => 1) X.D.k
  adhNext : S.adhNext + X.remW c (X.wB G) j ≤ S0.adhNext + X.remW c (X.wB G) X.D.k
  vNext : S.vNext + 2 * X.remW c (X.wB G) j ≤ S0.vNext + 2 * X.remW c (X.wB G) X.D.k
  edgeNext : S.hg.edgeNext + X.remW c (fun b => (X.kidsI b).card + 2) j =
    S0.hg.edgeNext + X.remW c (fun b => (X.kidsI b).card + 2) X.D.k
  incNext : S.hg.incNext + 3 * X.remW c (X.wB G) j ≤
    S0.hg.incNext + 3 * X.remW c (X.wB G) X.D.k
  numEdges : S.hg.numEdges + 2 * X.remW c (fun _ => 1) j =
    S0.hg.numEdges + 2 * X.remW c (fun _ => 1) X.D.k
  totalInc : S.hg.totalInc + 2 * X.remW c (X.wB G) j ≤
    S0.hg.totalInc + 2 * X.remW c (X.wB G) X.D.k
  nSize : S.nSize.getD 0 0 ≤ S0.nSize.getD 0 0 + X.remW c (X.wB G) X.D.k + 1

variable (G X c) in
/-- **Room for all splits.** The star `S0` has room for all splits, and every counter fits in a
word of `w` bits. `M` bounds the boundary sizes of all children of split nodes, and the number
of items. -/
structure LoopCaps (w M : ℕ) (S0 : SBDState) : Prop where
  hW : X.remW c (X.wB G) X.D.k ≤ M
  hK : X.N + X.D.k ≤ M
  capN : S0.nodeNext + X.D.k + 1 ≤ S0.capN
  capTE : S0.teNext + X.D.k + 1 ≤ S0.capTE
  capA : S0.adhNext + M ≤ S0.capA
  capV : S0.vNext + 2 * M ≤ S0.hg.capV
  capE : S0.hg.edgeNext + M + 2 * X.D.k ≤ S0.hg.capE
  capI : S0.hg.incNext + 3 * M ≤ S0.hg.capI
  wN : S0.capN < 2 ^ w
  wTE : 2 * S0.capTE < 2 ^ w
  wA : S0.capA < 2 ^ w
  wV : S0.hg.capV + 1 < 2 ^ w
  wNE : S0.hg.numEdges + 2 * X.D.k + 4 < 2 ^ w
  wTI : S0.hg.totalInc + 3 * M < 2 ^ w
  wI : S0.hg.capI + M + 3 < 2 ^ w
  wNS : S0.nSize.getD 0 0 + 2 * M + 3 < 2 ^ w
  wM : 3 * M + 2 < 2 ^ w

/-! ## The edges split off at `b` -/

section Split

variable {S0 S : SBDState} {ar : List ℕ} {j : ℕ} (hC : X.IsCenter z c) (hj : j < X.D.k)
  (hb : X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c) (hI : LoopInv G X z c S0 (j + 1) S ar)
include hC hb hI

private lemma loopInv_top {i : ℕ ⊕ Fin X.D.k} (hi : i ∈ X.slotItems (X.ordNode hj).1) :
    ∃ lab, ∃ hst : StarTreeInv G X z c (j + 1) 0 S ar lab,
      ar.getD (X.enc i) 0 ∈ S.torsoEdgeSet 0 ∧
      (hst.vA.1.toSBD).edgeSide (arenaEdgeNbr hst.vA.1 ⟨0, hst.cN_lt, hst.cN_act⟩
          (hst.vA.1.two_le_degree ⟨0, hst.cN_lt, hst.cN_act⟩ hst.cN_int) (ar.getD (X.enc i) 0))
        ⟨0, hst.cN_lt, hst.cN_act⟩ = X.leafSetI i := by
  obtain ⟨lab, hst⟩ := hI.st
  have htop := X.isTop_of_isParI hC hb.1 hb.2 (idxOf_ordNode hj) (mem_slotItems.mp hi)
  exact ⟨lab, hst, hst.top hst.vA.1 _ i htop⟩

/-- The edges split off at `b` are arena edges at the center. -/
private lemma loopInv_sub : ∀ e ∈ copyVals ar (bucketSlots X.allPush (X.ordNode hj).1),
    e ∈ S.torsoEdgeSet 0 := by
  intro e he
  rw [copyVals_slots, List.mem_map] at he
  obtain ⟨i, hi, rfl⟩ := he
  obtain ⟨-, -, h, -⟩ := loopInv_top hC hj hb hI hi
  exact h

/-- The edges split off at `b` are different, since their sides are the leaf sets of different
items. -/
private lemma loopInv_nodup : (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)).Nodup := by
  rw [copyVals_slots]
  refine List.Nodup.map_on (fun i hi i' hi' h => ?_) (nodup_slotItems _)
  obtain ⟨lab, hst, -, h1⟩ := loopInv_top hC hj hb hI hi
  obtain ⟨lab', hst', -, h2⟩ := loopInv_top hC hj hb hI hi'
  have hii : X.leafSetI i = X.leafSetI i' := by
    rw [← h1, ← h2]
    simp only [h]
  exact X.leafSetI_injective (X.isItem_of_isParI (mem_slotItems.mp hi))
    (X.isItem_of_isParI (mem_slotItems.mp hi')) hii

omit hC hb hI in
lemma loopInv_length :
    (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)).length =
      (X.kidsI (X.ordNode hj)).card := by
  rw [length_copyVals, length_slots]

/-- **The size of the edges split off at `b`** is the boundary size `wB b` of the children of
`b`: the arena edge of a child item has the vertices of the boundary of its leaves. -/
lemma loopInv_sumInc :
    sumInc S (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)) = X.wB G (X.ordNode hj) := by
  classical
  rw [sumInc, copyVals_slots, List.map_map]
  have h1 : ∀ i ∈ X.slotItems (X.ordNode hj).1,
      ((fun e => (S.hg.toHGraph.inc e).card) ∘ fun i => ar.getD (X.enc i) 0) i = X.bdI G i := by
    intro i hi
    obtain ⟨lab, hst, hmem, hside⟩ := loopInv_top hC hj hb hI hi
    simp only [Function.comp]
    rw [arena_inc_card hst.vA (tN := ⟨0, hst.cN_lt, hst.cN_act⟩)
      (hst.vA.1.two_le_degree ⟨0, hst.cN_lt, hst.cN_act⟩ hst.cN_int) hmem]
    unfold bdI SuperbranchDecomp.adh
    rw [hside]
  rw [List.map_congr_left h1, ← List.sum_toFinset _ (nodup_slotItems _), toFinset_slotItems]
  rfl

/-- **Everything one split needs.** Under `LoopCaps`, the invariant before the split at `b`
gives `SplitReady`, when the scratch buffers have room for `M` entries (twice that for the
touched list). -/
theorem loopInv_ready {w M : ℕ} (hcap : LoopCaps G X c w M S0) {L : SBDLayout}
    (hL : L.AddrsOk S w) {nv nb ng nt nm : ℕ} (hnv : M ≤ nv) (hnb : M ≤ nb) (hng : M ≤ ng)
    (hnt : 2 * M ≤ nt) (hnm : M ≤ nm) :
    SplitReady w (HGraph.ofGraphNat G) L S (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1))
      nv nb ng nt nm := by
  obtain ⟨lab, hst⟩ := hI.st
  have hV := hst.vA.1
  have hsum := loopInv_sumInc hC hj hb hI
  have hlen := loopInv_length (ar := ar) hj
  wr_set b := X.ordNode hj
  have hjk : j + 1 ≤ X.D.k := hj
  have hW1 : X.remW c (X.wB G) (j + 1) = X.remW c (X.wB G) j + X.wB G b := by
    rw [remW_succ, splitW_split hj hb]
  have hO1 : X.remW c (fun _ => 1) (j + 1) = X.remW c (fun _ => 1) j + 1 := by
    rw [remW_succ, splitW_split hj hb]
  have hK1 : X.remW c (fun b => (X.kidsI b).card + 2) (j + 1) =
      X.remW c (fun b => (X.kidsI b).card + 2) j + ((X.kidsI b).card + 2) := by
    rw [remW_succ, splitW_split hj hb]
  have hWk := X.remW_mono (c := c) (X.wB G) hjk
  have hOk := X.remW_mono (c := c) (fun _ => 1) hjk
  have hO := X.remW_one_le (c := c)
  have hKk := X.remW_kids2_le (c := c)
  have hkb := X.card_kidsI_le b
  have hdeg := card_kidsI_add_two_le hC hb.1 hb.2 (idxOf_ordNode hj)
  have h2 := X.two_le_card_kidsI hb.1 (X.not_isZ_of_ne_center hC hb.1 hb.2)
  have hvd : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 ≤ S.hg.capI := fun lv hlv =>
    hV.hg_valid.vDeg_le hlv
  have := hI.nodeNext; have := hI.teNext; have := hI.adhNext; have := hI.vNext
  have := hI.edgeNext; have := hI.incNext; have := hI.numEdges; have := hI.totalInc
  have := hI.nSize; have := hI.capN; have := hI.capTE; have := hI.capA; have := hI.capV
  have := hI.capE; have := hI.capI; have := hI.deg
  have := hcap.hW; have := hcap.hK; have := hcap.capN; have := hcap.capTE; have := hcap.capA
  have := hcap.capV; have := hcap.capE; have := hcap.capI; have := hcap.wN; have := hcap.wTE
  have := hcap.wA; have := hcap.wV; have := hcap.wNE; have := hcap.wTI; have := hcap.wI
  have := hcap.wNS; have := hcap.wM
  refine ⟨hst.vA, hst.cN_lt, hst.cN_act, hst.cN_int, loopInv_nodup hC hj hb hI,
    loopInv_sub hC hj hb hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hL⟩ <;> (try rw [hsum]) <;> (try rw [hlen])
  all_goals first
    | wr_omega
    | intro lv hlv; have := hvd lv hlv; wr_omega

end Split

/-! ## The next place -/

/-- **After a split** at the node `b` of place `j`, the invariant holds before place `j`, with
the new arena edge at the center as the arena edge of `b`. -/
theorem loopInv_split {S0 S S' : SBDState} {ar mapOut' : List ℕ} {j : ℕ} (hC : X.IsCenter z c)
    (hN : X.N = G.n + G.m) (hj : j < X.D.k) (hb : X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c)
    (hI : LoopInv G X z c S0 (j + 1) S ar)
    (hD : SplitDone (HGraph.ofGraphNat G) S S'
      (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)) mapOut') :
    LoopInv G X z c S0 j S'
      (ar.set (X.N + (X.ordNode hj).1) (S'.hTorsoE.getD (2 * S.teNext) 0)) := by
  have hsum := loopInv_sumInc hC hj hb hI
  have hlen := loopInv_length (ar := ar) hj
  have hsub := loopInv_sub hC hj hb hI
  obtain ⟨hSp, hVA', hcV, hcE, hcI, hadh, hvN, heN, hiN, hnE, htI⟩ := hD
  obtain ⟨lab, hst⟩ := hI.st
  have hW1 : X.remW c (X.wB G) (j + 1) = X.remW c (X.wB G) j + X.wB G (X.ordNode hj) := by
    rw [remW_succ, splitW_split hj hb]
  have hO1 : X.remW c (fun _ => 1) (j + 1) = X.remW c (fun _ => 1) j + 1 := by
    rw [remW_succ, splitW_split hj hb]
  have hK1 : X.remW c (fun b => (X.kidsI b).card + 2) (j + 1) =
      X.remW c (fun b => (X.kidsI b).card + 2) j + ((X.kidsI (X.ordNode hj)).card + 2) := by
    rw [remW_succ, splitW_split hj hb]
  have hWb := X.splitW_le_remW (c := c) (X.wB G) hj
  rw [splitW_split hj hb] at hWb
  have hV := hst.vA.1
  have hlam : S.hg.toHGraph.lam (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)).toFinset ≤
      sumInc S (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)) := by
    refine lam_le_sumC _ fun e he => ?_
    exact torsoEdge_mem_edges hV (hV.two_le_degree ⟨0, hst.cN_lt, hst.cN_act⟩ hst.cN_int)
      (hsub e he)
  rw [hsum] at hlam hadh hvN hiN
  rw [hlen] at heN
  have hdeg := card_topSet_split hC hb.1 hb.2 (idxOf_ordNode hj)
  have hnS := hSp.nSize_t
  rw [hlen] at hnS
  have hsum' := hsum
  rw [sumInc] at hsum'
  rw [hsum'] at hnS
  have := hI.nodeNext; have := hI.teNext; have := hI.adhNext; have := hI.vNext
  have := hI.edgeNext; have := hI.incNext; have := hI.numEdges; have := hI.totalInc
  have := hI.nSize; have := hI.deg
  have hSp' := hSp
  have hsplit := starTreeInv_split hC hN hb.1 hb.2 (idxOf_ordNode hj) hst
    (B := X.slotItems (X.ordNode hj).1) (fun i => mem_slotItems) (mapOut := mapOut')
    (by rw [← copyVals_slots]; exact hSp')
  refine ⟨⟨_, hsplit⟩, ?_, by rw [hSp.capN_eq, hI.capN], by rw [hSp.capTE_eq, hI.capTE],
    by rw [hSp.capA_eq, hI.capA], by rw [hcV, hI.capV], by rw [hcE, hI.capE],
    by rw [hcI, hI.capI], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSp.nDeg_t, hI.deg, hlen]
    have := card_kidsI_add_two_le hC hb.1 hb.2 (idxOf_ordNode hj)
    wr_omega
  · rw [hSp.nodeNext_eq]; wr_omega
  · rw [hSp.teNext_eq]; wr_omega
  · wr_omega
  · wr_omega
  · wr_omega
  · wr_omega
  · wr_omega
  · wr_omega
  · rw [hnS]
    have h2 := X.two_le_card_kidsI hb.1 (X.not_isZ_of_ne_center hC hb.1 hb.2)
    have h3 := hI.nSize
    wr_omega

/-- **Without a split** at place `j`, the invariant carries over. -/
theorem loopInv_skip {S0 S : SBDState} {ar : List ℕ} {j : ℕ} (hj : j < X.D.k)
    (hb : ¬ (X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c)) (hI : LoopInv G X z c S0 (j + 1) S ar) :
    LoopInv G X z c S0 j S ar := by
  have hs : ∀ g : Fin X.D.k → ℕ, X.remW c g (j + 1) = X.remW c g j := fun g => by
    rw [remW_succ, splitW_skip hj hb, add_zero]
  obtain ⟨lab, hst⟩ := hI.st
  exact
    { st := ⟨lab, starTreeInv_skip hb (idxOf_ordNode hj) hst⟩
      deg := by rw [hI.deg, topSet_skip hb (idxOf_ordNode hj)]
      capN := hI.capN, capTE := hI.capTE, capA := hI.capA, capV := hI.capV, capE := hI.capE
      capI := hI.capI
      nodeNext := by rw [← hs]; exact hI.nodeNext
      teNext := by rw [← hs]; exact hI.teNext
      adhNext := by rw [← hs]; exact hI.adhNext
      vNext := by rw [← hs]; exact hI.vNext
      edgeNext := by rw [← hs]; exact hI.edgeNext
      incNext := by rw [← hs]; exact hI.incNext
      numEdges := by rw [← hs]; exact hI.numEdges
      totalInc := by rw [← hs]; exact hI.totalInc
      nSize := hI.nSize }

/-- **The start.** The star, with the identity as the table of arena edges, gives the invariant
before the last place. -/
theorem loopInv_init {S0 : SBDState} (hS : StarFacts G S0) (hG : G.IsValid) (hN3 : 3 ≤ G.n + G.m)
    (hN : X.N = G.n + G.m) :
    LoopInv G X z c S0 X.D.k S0 (List.range (X.N + X.D.k)) where
  st := ⟨fun _ => c, hS.starTreeInv hG hN3 X hN z c le_rfl _⟩
  deg := by rw [hS.nDeg0, card_topSet_init le_rfl, hN]
  capN := rfl
  capTE := rfl
  capA := rfl
  capV := rfl
  capE := rfl
  capI := rfl
  nodeNext := rfl
  teNext := rfl
  adhNext := le_rfl
  vNext := le_rfl
  edgeNext := rfl
  incNext := le_rfl
  numEdges := rfl
  totalInc := le_rfl
  nSize := by wr_omega

/-- **The end.** After the place `0`, the stored decomposition is valid with adhesions, and it
has the properties of Main Lemma 4.2 (`td_to_sbd_unbreakable`). -/
theorem loopInv_final {S0 S : SBDState} {ar : List ℕ} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k)
    (hD : X.D.IsTreeDecomposition G) (hunbr : X.D.IsUnbreakable G (2 * k) k)
    (hadh : ∀ a b : Fin X.D.k, X.D.tree.Adj a b → (X.D.bag a ∩ X.D.bag b).card ≤ 2 * k)
    (hC : X.IsCenter z c) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e))
    (hI : LoopInv G X z c S0 0 S ar) :
    ∃ hVA : S.ValidAdh (HGraph.ofGraphNat G),
      (hVA.1.toSBD).IsUnbreakable (2 * k) k ∧ (hVA.1.toSBD).adhSize ≤ 2 * k := by
  obtain ⟨lab, hst⟩ := hI.st
  exact ⟨hst.vA, starTreeInv_unbreakable hG hk hD hunbr hadh hC hN hatt hst⟩

end LeafCtx

end MinorDecomp
