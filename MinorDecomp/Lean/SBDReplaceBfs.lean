module

public import MinorDecomp.Lean.SBDReplaceHelpers
public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Subtree parent-reorientation BFS phase for Korhonen, Lemma 8.5 (`lem:superb_impl_breakbydecomp`)

Implements and verifies `sbdSubtreeBfs` and `sbdRecomputeSubtreePar`, which deactivate `t`,
select the new subtree root `rNew`, and run BFS over `[nodeNext0, nodeNext1)` in `qBuf` to
orient `nParEdge` on every newly copied internal node in time
`O(∑_{x ∈ [nodeNext0, nodeNext1)} (nDeg[x] + 1) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma sbd_list_5_rew (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

/-! ## Helper 7: `sbdRecomputeSubtreePar` (`O(∑_{x ∈ [nodeNext0, nodeNext1)} (nDeg[x] + 1) + 1)`) -/

/-- BFS loop over `[nodeNext0, nodeNext1)` starting from `rNew` to orient `nParEdge` on every
reachable node in `[nodeNext0, nodeNext1) \ {rNew}`. -/
wram_def sbdSubtreeBfs (nParP, nHeadP, hNodeP, hOppP, hEdgeP, hNextP, nodeNext0, rNew, qBufP) {
  mem[qBufP] := rNew
  qHead := 0
  qTail := 1
  while qHead < qTail {
    x := mem[qBufP + qHead]
    qHead := qHead + 1
    h := mem[nHeadP + x]
    while 0 < h {
      ho := mem[hOppP + h]
      y := mem[hNodeP + ho]
      te := mem[hEdgeP + h]
      if y < nodeNext0 {
      } else {
        if y == rNew {
        } else {
          py := mem[nParP + y]
          if py == 0 {
            mem[nParP + y] := te
            mem[qBufP + qTail] := y
            qTail := qTail + 1
          }
        }
      }
      h := mem[hNextP + h]
    }
  }
  return 0
}

/-- Phase 1 of `sbdRecomputeSubtreePar`: deactivate `t`, select the new subtree root `rNew`
(updating `hdr[4]` if `root = t`), and initialize `nParEdge[rNew]`. Returns `rNew`. -/
wram_def sbdDeactPickRoot (sbdDescP, t, nodeNext0) {
  hdrP := mem[sbdDescP]
  nActP := mem[sbdDescP + 2]
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  mem[nActP + t] := 0
  mem[nHeadP + t] := 0
  root := mem[hdrP + 4]
  if root == t {
    rNew := nodeNext0
    mem[hdrP + 4] := rNew
    mem[nParP + rNew] := 0
  } else {
    pTe := mem[nParP + t]
    u0 := mem[hNodeP + pTe + pTe]
    if u0 < nodeNext0 {
      rNew := mem[hNodeP + pTe + pTe + 1]
    } else {
      rNew := u0
    }
    mem[nParP + rNew] := pTe
  }
  return rNew
}

/-- Deactivate `t`, choose the new subtree root `rNew` (updating `root` if `t = root`, or orienting
`nParEdge[rNew] := nParEdge[t]` otherwise), and call `bfsP` to orient `nParEdge` on every newly
copied internal node in `[nodeNext0, nodeNext1)`. Returns `rNew`. -/
wram_def sbdRecomputeSubtreePar (pickP bfsP : ℕ) (sbdDescP, t, nodeNext0, nodeNext1, qBufP) {
  rNew := pickP(sbdDescP, t, nodeNext0)
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  x := bfsP(nParP, nHeadP, hNodeP, hOppP, hEdgeP, hNextP, nodeNext0, rNew, qBufP)
  return rNew
}

/-- Sum of `(S.nDeg[x] + 1)` over `x ∈ [a, b)`. -/
def sumDegRange (S : SBDState) (a b : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ico a b, (S.nDeg.getD x 0 + 1)

/-- Remaining BFS work over `[a, b)` excluding already-popped nodes `qBuf[0..qHead)`. -/
private def remBfsWork (S : SBDState) (a b : ℕ) (popped : List ℕ) : ℕ :=
  ∑ x ∈ (Finset.Ico a b).filter (fun x => x ∉ popped), (S.nDeg.getD x 0 + 1)

private lemma remBfsWork_nil (S : SBDState) (a b : ℕ) :
    remBfsWork S a b [] = sumDegRange S a b := by
  simp [remBfsWork, sumDegRange]

private lemma remBfsWork_pop (S : SBDState) (a b x : ℕ) (popped : List ℕ)
    (hx : a ≤ x ∧ x < b) (hnot : x ∉ popped) :
    remBfsWork S a b popped = remBfsWork S a b (popped ++ [x]) + (S.nDeg.getD x 0 + 1) := by
  unfold remBfsWork
  have hmem : x ∈ (Finset.Ico a b).filter (fun z => z ∉ popped) := by
    simp [Finset.mem_filter, Finset.mem_Ico, hx, hnot]
  have heq : (Finset.Ico a b).filter (fun z => z ∉ popped ++ [x]) =
      ((Finset.Ico a b).filter (fun z => z ∉ popped)).erase x := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, List.mem_append, List.mem_singleton, not_or]
    tauto
  rw [heq, Finset.sum_erase_add _ _ hmem]

/-- Read-only heap wrapper for `nEdgeHead, hNode, hOpp, hEdge, hNext` inside `sbdSubtreeBfs`. -/
def sbdBfsStaticAssn (L : SBDLayout) (S : SBDState) (nHead1 : List ℕ) : Assn :=
  Assn.list L.nEdgeHeadP nHead1 * Assn.list L.hNodeP S.hNode *
  Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge * Assn.list L.hNextP S.hNext

private lemma sbdBfsStaticAssn_unfold (L : SBDLayout) (S : SBDState) (nHead1 : List ℕ) :
    sbdBfsStaticAssn L S nHead1 =
      Assn.list L.nEdgeHeadP nHead1 * Assn.list L.hNodeP S.hNode *
      Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge * Assn.list L.hNextP S.hNext := rfl

/-- Input bundle for `sbdRecomputeSubtreeParSpec`. -/
structure RecompParIn where
  L : SBDLayout
  S : SBDState
  t : ℕ
  nodeNext0 : ℕ
  qBuf0 : List ℕ
  nodeSlots : ℕ → List ℕ

/-- The new subtree root chosen by `sbdRecomputeSubtreePar`. -/
def recompRoot (I : RecompParIn) : ℕ :=
  if I.S.root = I.t then I.nodeNext0
  else
    let pTe := I.S.nParEdge.getD I.t 0
    if I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 then I.S.hNode.getD (2 * pTe) 0
    else I.S.hNode.getD (2 * pTe + 1) 0

/-- Postcondition relation of `sbdRecomputeSubtreePar`. -/
structure RecompParPost (I : RecompParIn) (S' : SBDState) : Prop where
  structV : S'.StructValid
  caps : S'.capN = I.S.capN ∧ S'.capTE = I.S.capTE ∧ S'.capA = I.S.capA ∧
    S'.hg.capV = I.S.hg.capV ∧ S'.hg.capE = I.S.hg.capE ∧ S'.hg.capI = I.S.hg.capI
  hdr : S'.nodeNext = I.S.nodeNext ∧ S'.teNext = I.S.teNext ∧ S'.adhNext = I.S.adhNext ∧
    S'.vNext = I.S.vNext ∧ S'.root = (if I.S.root = I.t then recompRoot I else I.S.root)
  deact : S'.nActive = I.S.nActive.set I.t 0 ∧ S'.nEdgeHead = I.S.nEdgeHead.set I.t 0
  unchanged : S'.nIsLeaf = I.S.nIsLeaf ∧ S'.nLeafEdge = I.S.nLeafEdge ∧ S'.nDeg = I.S.nDeg ∧
    S'.nSize = I.S.nSize ∧ S'.teActive = I.S.teActive ∧ S'.teAdhHead = I.S.teAdhHead ∧
    S'.teAdhLen = I.S.teAdhLen ∧ S'.hNode = I.S.hNode ∧ S'.hOpp = I.S.hOpp ∧
    S'.hEdge = I.S.hEdge ∧ S'.hPrev = I.S.hPrev ∧ S'.hNext = I.S.hNext ∧
    S'.hTorsoE = I.S.hTorsoE ∧ S'.aVert = I.S.aVert ∧ S'.aNext = I.S.aNext ∧
    S'.hg = I.S.hg ∧ S'.vGlob = I.S.vGlob ∧ S'.eToH = I.S.eToH ∧ S'.gMark = I.S.gMark
  par_other : ∀ y < I.nodeNext0, S'.nParEdge.getD y 0 = I.S.nParEdge.getD y 0
  par_root : S'.nParEdge.getD (recompRoot I) 0 =
    if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0
  bfs_order : ∃ visited : List ℕ,
    visited.Nodup ∧ 1 ≤ visited.length ∧ visited.headD 0 = recompRoot I ∧
    (∀ x ∈ visited, I.nodeNext0 ≤ x ∧ x < I.S.nodeNext) ∧
    (∀ x ∈ visited, ∀ h ∈ I.nodeSlots x,
      let y := I.S.hNode.getD (I.S.hOpp.getD h 0) 0
      I.nodeNext0 ≤ y → y ∈ visited) ∧
    (∀ (i : ℕ) (hi : i < visited.length), 1 ≤ i →
      let x := visited[i]'hi
      let te := S'.nParEdge.getD x 0
      1 ≤ te ∧ te < I.S.teNext ∧
      ∃ (j : ℕ) (hj : j < i), ∃ h ∈ I.nodeSlots (visited[j]'(Nat.lt_trans hj hi)),
        I.S.hEdge.getD h 0 = te ∧ I.S.hNode.getD (I.S.hOpp.getD h 0) 0 = x)

def sbdRecomputeSubtreeParSpec (w : ℕ) : Spec RecompParIn where
  pre := fun I args =>
    ⨆ (qBufP : ℕ),
      ⌜args = [I.L.descP, I.t, I.nodeNext0, I.S.nodeNext, qBufP] ∧
        I.S.StructValid ∧ I.t < I.nodeNext0 ∧ I.nodeNext0 < I.S.nodeNext ∧
        I.S.nodeNext - I.nodeNext0 ≤ I.qBuf0.length ∧
        (I.S.root ≠ I.t →
          let pTe := I.S.nParEdge.getD I.t 0
          1 ≤ pTe ∧ pTe < I.S.teNext ∧
          (I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 → I.S.hNode.getD (2 * pTe) 0 < I.S.nodeNext) ∧
          (¬ I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 →
            I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe + 1) 0 ∧ I.S.hNode.getD (2 * pTe + 1) 0 < I.S.nodeNext)) ∧
        (∀ x, I.nodeNext0 ≤ x → x < I.S.nodeNext →
          I.S.nParEdge.getD x 0 = 0 ∧
          ValidDLL (I.S.nEdgeHead.getD x 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) (I.nodeSlots x) ∧
          (I.nodeSlots x).length = I.S.nDeg.getD x 0 ∧
          ∀ h ∈ I.nodeSlots x,
            1 ≤ I.S.hEdge.getD h 0 ∧ I.S.hEdge.getD h 0 < I.S.teNext ∧
            I.S.hOpp.getD h 0 < 2 * I.S.teNext ∧
            I.S.hNode.getD (I.S.hOpp.getD h 0) 0 < I.S.nodeNext) ∧
        1 < 2 ^ w ∧ I.L.AddrsOk I.S w ∧ qBufP + I.qBuf0.length < 2 ^ w⌝ *
      sbdAssn I.L I.S * Assn.list qBufP I.qBuf0
  post := fun I args r =>
    ⨆ (qBufP : ℕ) (S' : SBDState) (qBuf' : List ℕ),
      ⌜args = [I.L.descP, I.t, I.nodeNext0, I.S.nodeNext, qBufP] ∧
        r = recompRoot I ∧ qBuf'.length = I.qBuf0.length ∧
        RecompParPost I S' ∧ I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * Assn.list qBufP qBuf'

/-- Outer BFS loop invariant for `sbdRecomputeSubtreePar`. -/
structure BfsOuterInv (I : RecompParIn) (qHead qTail : ℕ) (par qBuf : List ℕ) : Prop where
  le_hd : qHead ≤ qTail
  pos_tl : 1 ≤ qTail
  le_len : qTail ≤ I.qBuf0.length
  len_par : par.length = I.S.capN
  len_q : qBuf.length = I.qBuf0.length
  nd_vis : (qBuf.take qTail).Nodup
  head_r : (qBuf.take qTail).headD 0 = recompRoot I
  vis_rng : ∀ x ∈ qBuf.take qTail, I.nodeNext0 ≤ x ∧ x < I.S.nodeNext
  par_other : ∀ y < I.nodeNext0, par.getD y 0 = I.S.nParEdge.getD y 0
  par_root : par.getD (recompRoot I) 0 = if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0
  par_zero_iff : ∀ y, I.nodeNext0 ≤ y → y < I.S.nodeNext → y ≠ recompRoot I →
    (par.getD y 0 ≠ 0 ↔ y ∈ qBuf.take qTail)
  closed : ∀ i < qHead, ∀ h ∈ I.nodeSlots (qBuf.getD i 0),
    let y := I.S.hNode.getD (I.S.hOpp.getD h 0) 0
    I.nodeNext0 ≤ y → y ∈ qBuf.take qTail
  parent_pred : ∀ (i : ℕ) (hi : i < (qBuf.take qTail).length), 1 ≤ i →
    let x := (qBuf.take qTail)[i]'hi
    let te := par.getD x 0
    1 ≤ te ∧ te < I.S.teNext ∧
    ∃ (j : ℕ) (hj : j < i), ∃ h ∈ I.nodeSlots ((qBuf.take qTail)[j]'(Nat.lt_trans hj hi)),
      I.S.hEdge.getD h 0 = te ∧ I.S.hNode.getD (I.S.hOpp.getD h 0) 0 = x

/-- Inner DLL scan invariant while processing `x = qBuf[qHead]` (whose popped prefix is `qHead + 1`). -/
private structure BfsInnerInv (I : RecompParIn) (qHead : ℕ) (x : ℕ) (done rem : List ℕ)
    (qTail : ℕ) (par qBuf : List ℕ) : Prop where
  split : I.nodeSlots x = done ++ rem
  sll : ValidSLL (rem.headD 0) I.S.hNext (2 * I.S.teNext) rem
  le_hd : qHead + 1 ≤ qTail
  le_len : qTail ≤ I.qBuf0.length
  len_par : par.length = I.S.capN
  len_q : qBuf.length = I.qBuf0.length
  nd_vis : (qBuf.take qTail).Nodup
  head_r : (qBuf.take qTail).headD 0 = recompRoot I
  x_at : qBuf.getD qHead 0 = x
  vis_rng : ∀ z ∈ qBuf.take qTail, I.nodeNext0 ≤ z ∧ z < I.S.nodeNext
  par_other : ∀ y < I.nodeNext0, par.getD y 0 = I.S.nParEdge.getD y 0
  par_root : par.getD (recompRoot I) 0 = if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0
  par_zero_iff : ∀ y, I.nodeNext0 ≤ y → y < I.S.nodeNext → y ≠ recompRoot I →
    (par.getD y 0 ≠ 0 ↔ y ∈ qBuf.take qTail)
  closed_prev : ∀ i < qHead, ∀ h ∈ I.nodeSlots (qBuf.getD i 0),
    let y := I.S.hNode.getD (I.S.hOpp.getD h 0) 0
    I.nodeNext0 ≤ y → y ∈ qBuf.take qTail
  closed_done : ∀ h ∈ done,
    let y := I.S.hNode.getD (I.S.hOpp.getD h 0) 0
    I.nodeNext0 ≤ y → y ∈ qBuf.take qTail
  parent_pred : ∀ (i : ℕ) (hi : i < (qBuf.take qTail).length), 1 ≤ i →
    let z := (qBuf.take qTail)[i]'hi
    let te := par.getD z 0
    1 ≤ te ∧ te < I.S.teNext ∧
    ∃ (j : ℕ) (hj : j < i), ∃ h ∈ I.nodeSlots ((qBuf.take qTail)[j]'(Nat.lt_trans hj hi)),
      I.S.hEdge.getD h 0 = te ∧ I.S.hNode.getD (I.S.hOpp.getD h 0) 0 = z

private lemma nodup_range_length_le {l : List ℕ} {a b : ℕ}
    (hnd : l.Nodup) (hrng : ∀ x ∈ l, a ≤ x ∧ x < b) : l.length ≤ b - a := by
  have hsub : l.toFinset ⊆ Finset.Ico a b := by
    intro x hx; simp only [Finset.mem_Ico]; exact hrng x (List.mem_toFinset.mp hx)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
    _ = b - a := Nat.card_Ico a b

private lemma take_set_append {l : List ℕ} {k y : ℕ} (hk : k < l.length) :
    (l.set k y).take (k + 1) = l.take k ++ [y] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left (Nat.le_of_lt hk)]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_lt hk)])]
      simp [Nat.min_eq_left (Nat.le_of_lt hk)]
    · have hi : i < k := by simp [Nat.min_eq_left (Nat.succ_le_of_lt hk)] at h1; wr_omega
      rw [ite_eq_right (Ne.symm hik), List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_lt hk)]; exact hi)]
      simp

private lemma bfsInner_step_push {I : RecompParIn} {qHead x qTail : ℕ}
    {done rest par qBuf : List ℕ} {h : ℕ}
    (hS : I.S.StructValid)
    (hBfs : BfsInnerInv I qHead x done (h :: rest) qTail par qBuf)
    (hx_slots : ∀ h' ∈ I.nodeSlots x, 1 ≤ I.S.hEdge.getD h' 0 ∧ I.S.hEdge.getD h' 0 < I.S.teNext ∧
      I.S.hOpp.getD h' 0 < 2 * I.S.teNext ∧ I.S.hNode.getD (I.S.hOpp.getD h' 0) 0 < I.S.nodeNext)
    (hqLen : I.S.nodeNext - I.nodeNext0 ≤ I.qBuf0.length)
    (hy_lo : I.nodeNext0 ≤ I.S.hNode.getD (I.S.hOpp.getD h 0) 0)
    (hy_ne : I.S.hNode.getD (I.S.hOpp.getD h 0) 0 ≠ recompRoot I)
    (hpy0 : par.getD (I.S.hNode.getD (I.S.hOpp.getD h 0) 0) 0 = 0) :
    let y := I.S.hNode.getD (I.S.hOpp.getD h 0) 0
    let te := I.S.hEdge.getD h 0
    qTail < qBuf.length ∧
    BfsInnerInv I qHead x (done ++ [h]) rest (qTail + 1) (par.set y te) (qBuf.set qTail y) := by
  intro y te
  have hh_in : h ∈ I.nodeSlots x := by rw [hBfs.split]; simp
  have hhb := hx_slots h hh_in
  have hy_lt : y < I.S.nodeNext := hhb.2.2.2
  have hy_cap : y < I.S.capN := lt_of_lt_of_le hy_lt hS.nodeNext_le
  have hy_not_vis : y ∉ qBuf.take qTail := by
    intro hm
    exact ((hBfs.par_zero_iff y hy_lo hy_lt hy_ne).mpr hm) hpy0
  have hlen_nd : (y :: qBuf.take qTail).Nodup := List.nodup_cons.mpr ⟨hy_not_vis, hBfs.nd_vis⟩
  have hlen_le : (y :: qBuf.take qTail).length ≤ I.S.nodeNext - I.nodeNext0 :=
    nodup_range_length_le hlen_nd fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hy_lo, hy_lt⟩
      · exact hBfs.vis_rng z hz
  have hqt_lt_q : qTail < qBuf.length := by
    rw [List.length_cons, List.length_take, hBfs.len_q] at hlen_le
    rw [hBfs.len_q]; wr_omega
  have htake_eq : (qBuf.set qTail y).take (qTail + 1) = qBuf.take qTail ++ [y] :=
    take_set_append hqt_lt_q
  have hsll_tail : ValidSLL (rest.headD 0) I.S.hNext (2 * I.S.teNext) rest := by
    have h1 := hBfs.sll.tail; rw [h1.head_eq] at h1; exact h1
  have htake_len : (qBuf.take qTail).length = qTail := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hqt_lt_q)
  refine ⟨hqt_lt_q, ⟨by rw [List.append_assoc, List.singleton_append]; exact hBfs.split,
    hsll_tail, by have := hBfs.le_hd; wr_omega, by rw [← hBfs.len_q]; wr_omega,
    by simp [hBfs.len_par], by simp [hBfs.len_q],
    by rw [htake_eq, List.nodup_append]; exact ⟨hBfs.nd_vis, List.nodup_singleton y,
      fun a ha b hb heq => by simp at hb; subst hb; subst heq; exact hy_not_vis ha⟩,
    by rw [htake_eq]; cases htk : qBuf.take qTail with
       | nil => have : qTail = 0 := by rw [← htake_len, htk]; rfl
                have := hBfs.le_hd; wr_omega
       | cons a as => have := hBfs.head_r; rw [htk] at this; simpa using this,
    by rw [hg_getD_set_ne (by have := hBfs.le_hd; wr_omega)]; exact hBfs.x_at,
    fun z hz => by
      rw [htake_eq, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hBfs.vis_rng z hz
      · exact ⟨hy_lo, hy_lt⟩,
    fun z hz => by rw [hg_getD_set_ne (by wr_omega)]; exact hBfs.par_other z hz,
    by rw [hg_getD_set_ne hy_ne]; exact hBfs.par_root,
    fun z hz1 hz2 hzne => by
      rw [htake_eq, List.mem_append, List.mem_singleton]
      by_cases hzy : z = y
      · subst hzy
        rw [hg_getD_set_self (by rw [hBfs.len_par]; exact hy_cap)]
        exact ⟨fun _ => Or.inr rfl, fun _ => by wr_omega⟩
      · rw [hg_getD_set_ne (Ne.symm hzy)]
        exact (hBfs.par_zero_iff z hz1 hz2 hzne).trans ⟨Or.inl, fun hr => hr.elim id (fun h => (hzy h).elim)⟩,
    fun i hi h' hh' hy' => by
      rw [hg_getD_set_ne (by have := hBfs.le_hd; wr_omega)] at hh'
      rw [htake_eq, List.mem_append]
      exact Or.inl (hBfs.closed_prev i hi h' hh' hy'),
    fun h' hh' hy' => by
      rw [htake_eq, List.mem_append, List.mem_singleton]
      rcases List.mem_append.mp hh' with hh1 | hh2
      · exact Or.inl (hBfs.closed_done h' hh1 hy')
      · simp only [List.mem_singleton] at hh2; subst hh2; exact Or.inr rfl,
    fun i hi hi1 => by
      have hi_len : i < qTail + 1 := by rw [htake_eq, List.length_append, List.length_singleton, htake_len] at hi; exact hi
      by_cases hiq : i = qTail
      · subst i
        have hz_eq : ((qBuf.set qTail y).take (qTail + 1))[qTail]'hi = y := by
          simp [htake_eq, List.getElem_append_right (by rw [htake_len]), htake_len]
        dsimp only; rw [hz_eq, hg_getD_set_self (by rw [hBfs.len_par]; exact hy_cap)]
        refine ⟨hhb.1, hhb.2.1, qHead, by have := hBfs.le_hd; wr_omega, h, ?_, rfl, rfl⟩
        have hqj_eq : ((qBuf.set qTail y).take (qTail + 1))[qHead]'(by have := hBfs.le_hd; wr_omega) = x := by
          simp only [List.getElem_take, List.getElem_set]
          rw [ite_eq_right (by have := hBfs.le_hd; wr_omega)]
          have hx_g := hBfs.x_at
          rwa [List.getD_eq_getElem qBuf 0 (by have := hBfs.le_hd; wr_omega)] at hx_g
        rw [hqj_eq]; exact hh_in
      · have hi_lt : i < qTail := by wr_omega
        have hi_tk : i < (qBuf.take qTail).length := by rw [htake_len]; exact hi_lt
        have hz_eq : ((qBuf.set qTail y).take (qTail + 1))[i]'hi = (qBuf.take qTail)[i]'hi_tk := by
          simp only [List.getElem_take, List.getElem_set, ite_eq_right (Ne.symm hiq)]
        have hz_ne_y : (qBuf.take qTail)[i]'hi_tk ≠ y := fun hEq =>
          hy_not_vis (hEq ▸ List.getElem_mem hi_tk)
        dsimp only; rw [hz_eq, hg_getD_set_ne (Ne.symm hz_ne_y)]
        obtain ⟨ht1, ht2, j, hj, h', hh', he', hn'⟩ := hBfs.parent_pred i hi_tk hi1
        refine ⟨ht1, ht2, j, hj, h', ?_, he', hn'⟩
        have hqj_eq : ((qBuf.set qTail y).take (qTail + 1))[j]'(Nat.lt_trans hj hi) =
            (qBuf.take qTail)[j]'(Nat.lt_trans hj hi_tk) := by
          simp only [List.getElem_take, List.getElem_set, ite_eq_right (by wr_omega : qTail ≠ j)]
        rw [hqj_eq]; exact hh'⟩⟩

private lemma bfsInner_step_skip {I : RecompParIn} {qHead x qTail : ℕ}
    {done rest par qBuf : List ℕ} {h : ℕ}
    (hBfs : BfsInnerInv I qHead x done (h :: rest) qTail par qBuf)
    (_hx_slots : ∀ h' ∈ I.nodeSlots x, 1 ≤ I.S.hEdge.getD h' 0 ∧ I.S.hEdge.getD h' 0 < I.S.teNext ∧
      I.S.hOpp.getD h' 0 < 2 * I.S.teNext ∧ I.S.hNode.getD (I.S.hOpp.getD h' 0) 0 < I.S.nodeNext)
    (hskip : I.nodeNext0 ≤ I.S.hNode.getD (I.S.hOpp.getD h 0) 0 →
      I.S.hNode.getD (I.S.hOpp.getD h 0) 0 ∈ qBuf.take qTail) :
    BfsInnerInv I qHead x (done ++ [h]) rest qTail par qBuf := by
  have hsll_tail : ValidSLL (rest.headD 0) I.S.hNext (2 * I.S.teNext) rest := by
    have h1 := hBfs.sll.tail; rw [h1.head_eq] at h1; exact h1
  refine ⟨by rw [List.append_assoc, List.singleton_append]; exact hBfs.split,
    hsll_tail, hBfs.le_hd, hBfs.le_len, hBfs.len_par, hBfs.len_q, hBfs.nd_vis, hBfs.head_r,
    hBfs.x_at, hBfs.vis_rng, hBfs.par_other, hBfs.par_root, hBfs.par_zero_iff,
    hBfs.closed_prev, fun h' hh' hy' => by
      rcases List.mem_append.mp hh' with hh1 | hh2
      · exact hBfs.closed_done h' hh1 hy'
      · simp only [List.mem_singleton] at hh2; subst hh2; exact hskip hy',
    hBfs.parent_pred⟩

/-- Spec for `sbdSubtreeBfs`. -/
def sbdSubtreeBfsSpec (w : ℕ) : Spec (RecompParIn × List ℕ × List ℕ) where
  pre := fun (I, par0, nHead1) args =>
    ⨆ (qBufP : ℕ),
      ⌜args = [I.L.nParEdgeP, I.L.nEdgeHeadP, I.L.hNodeP, I.L.hOppP, I.L.hEdgeP, I.L.hNextP,
          I.nodeNext0, recompRoot I, qBufP] ∧
        I.S.StructValid ∧ I.t < I.nodeNext0 ∧ I.nodeNext0 < I.S.nodeNext ∧
        I.S.nodeNext - I.nodeNext0 ≤ I.qBuf0.length ∧
        I.nodeNext0 ≤ recompRoot I ∧ recompRoot I < I.S.nodeNext ∧
        par0.length = I.S.capN ∧ nHead1 = I.S.nEdgeHead.set I.t 0 ∧
        (∀ y < I.nodeNext0, par0.getD y 0 = I.S.nParEdge.getD y 0) ∧
        par0.getD (recompRoot I) 0 = (if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0) ∧
        (∀ y, I.nodeNext0 ≤ y → y < I.S.nodeNext → y ≠ recompRoot I → par0.getD y 0 = 0) ∧
        (∀ x, I.nodeNext0 ≤ x → x < I.S.nodeNext →
          ValidDLL (I.S.nEdgeHead.getD x 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) (I.nodeSlots x) ∧
          (I.nodeSlots x).length = I.S.nDeg.getD x 0 ∧
          ∀ h ∈ I.nodeSlots x,
            1 ≤ I.S.hEdge.getD h 0 ∧ I.S.hEdge.getD h 0 < I.S.teNext ∧
            I.S.hOpp.getD h 0 < 2 * I.S.teNext ∧
            I.S.hNode.getD (I.S.hOpp.getD h 0) 0 < I.S.nodeNext) ∧
        1 < 2 ^ w ∧ I.L.AddrsOk I.S w ∧ qBufP + I.qBuf0.length < 2 ^ w⌝ *
      Assn.list I.L.nParEdgeP par0 * Assn.list qBufP I.qBuf0 * sbdBfsStaticAssn I.L I.S nHead1
  post := fun (I, _par0, nHead1) args r =>
    ⨆ (qBufP : ℕ) (par' : List ℕ) (qBuf' : List ℕ) (qTail : ℕ),
      ⌜args = [I.L.nParEdgeP, I.L.nEdgeHeadP, I.L.hNodeP, I.L.hOppP, I.L.hEdgeP, I.L.hNextP,
          I.nodeNext0, recompRoot I, qBufP] ∧ r = 0 ∧
        BfsOuterInv I qTail qTail par' qBuf'⌝ *
      Assn.list I.L.nParEdgeP par' * Assn.list qBufP qBuf' * sbdBfsStaticAssn I.L I.S nHead1

set_option maxHeartbeats 600000 in
theorem sbdSubtreeBfs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdSubtreeBfs) :
    Meets w p f ((sbdSubtreeBfsSpec w).withCost fun x _ =>
      100 * sumDegRange x.1.S x.1.nodeNext0 x.1.S.nodeNext + 60) := by
  sep_enter ⟨I, par0, nHead1⟩ with hS ht_lt hnn_lt hqLen hr_lo hr_hi hpar0_len hnH1_eq
    hpar0_o hpar0_r hpar0_z hslots h1W hAdS hqP
  have hq0_pos : 0 < I.qBuf0.length := by wr_omega
  have hr_W : recompRoot I < 2 ^ w := by have := hAdS.nParEdgeP; have := hS.nodeNext_le; wr_omega
  sep_step -- mem[qBufP] := rNew
  sep_step -- qHead := 0
  sep_step -- qTail := 1
  -- Outer while loop: `qHead < qTail`
  -- Registers: [nParP, nHeadP, hNodeP, hOppP, hEdgeP, hNextP, nodeNext0, rNew, qBufP,
  --             qHead, qTail, x, h, ho, y, te, py]
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.nParEdgeP, I.L.nEdgeHeadP, I.L.hNodeP, I.L.hOppP, I.L.hEdgeP, I.L.hNextP,
       I.nodeNext0, recompRoot I, qBufP, q.1, q.2.1,
       q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2],
      BfsOuterInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      100 * remBfsWork I.S I.nodeNext0 I.S.nodeNext (q.2.2.2.1.take q.1) + 20,
      [Assn.list I.L.nParEdgeP q.2.2.1, Assn.list qBufP q.2.2.2.1,
       sbdBfsStaticAssn I.L I.S nHead1]⟩ : SInv))
    (fun q => remBfsWork I.S I.nodeNext0 I.S.nodeNext (q.2.2.2.1.take q.1))
    from (0, 1, par0, I.qBuf0.set 0 (recompRoot I), 0, 0, 0, 0, 0, 0)
    with ⟨qHead, qTail, qPar, qBuf, qx, qh, qho, qy, qte, qpy⟩
  · have hqTail_le : qTail ≤ I.S.nodeNext - I.nodeNext0 := by
      have h1 := nodup_range_length_le hinv.nd_vis hinv.vis_rng
      rw [List.length_take, hinv.len_q, Nat.min_eq_left hinv.le_len] at h1; exact h1
    have hqH_lt_q : qHead < qBuf.length := by rw [hinv.len_q]; have := hinv.le_len; wr_omega
    have hx_mem : qBuf[qHead]'hqH_lt_q ∈ qBuf.take qTail := by
      have h1 : qHead < (qBuf.take qTail).length := by rw [List.length_take, hinv.len_q, Nat.min_eq_left hinv.le_len]; wr_omega
      have h2 : (qBuf.take qTail)[qHead]'h1 = qBuf[qHead]'hqH_lt_q := List.getElem_take
      rw [← h2]; exact List.getElem_mem h1
    have hx_rng := hinv.vis_rng _ hx_mem
    wr_set x := qBuf[qHead]'hqH_lt_q
    have hx_not_pop : x ∉ qBuf.take qHead := by
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
      have hj_lt : j < qHead := by rw [List.length_take] at hj; wr_omega
      have hj_tk : j < (qBuf.take qTail).length := by rw [List.length_take, hinv.len_q, Nat.min_eq_left hinv.le_len]; wr_omega
      have hqH_tk : qHead < (qBuf.take qTail).length := by rw [List.length_take, hinv.len_q, Nat.min_eq_left hinv.le_len]; wr_omega
      have heq_tk : (qBuf.take qTail)[j]'hj_tk = (qBuf.take qTail)[qHead]'hqH_tk := by
        simp only [List.getElem_take] at hjeq ⊢; exact hjeq
      have hfin : (⟨j, hj_tk⟩ : Fin (qBuf.take qTail).length) = ⟨qHead, hqH_tk⟩ :=
        List.nodup_iff_injective_getElem.mp hinv.nd_vis heq_tk
      have hjeq_nat : j = qHead := congrArg Fin.val hfin
      wr_omega
    have hpop_step : qBuf.take (qHead + 1) = qBuf.take qHead ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hqH_lt_q, Option.toList_some]
    have hwork_drop : remBfsWork I.S I.nodeNext0 I.S.nodeNext (qBuf.take qHead) =
        remBfsWork I.S I.nodeNext0 I.S.nodeNext (qBuf.take (qHead + 1)) + (I.S.nDeg.getD x 0 + 1) := by
      rw [hpop_step]; exact remBfsWork_pop I.S I.nodeNext0 I.S.nodeNext x (qBuf.take qHead) hx_rng hx_not_pop
    have hxs := hslots x hx_rng.1 hx_rng.2
    have hx_cap : x < I.S.capN := lt_of_lt_of_le hx_rng.2 hS.nodeNext_le
    have hx_nH1 : x < nHead1.length := by rw [hnH1_eq, List.length_set, hS.len_nEdgeHead]; exact hx_cap
    have hnH1_x : nHead1[x]'hx_nH1 = (I.nodeSlots x).headD 0 := by
      rw [← hxs.1.head_eq, ← List.getD_eq_getElem nHead1 0 hx_nH1, hnH1_eq,
        hg_getD_set_ne (by wr_omega : I.t ≠ x)]
    have hA_qB : qBufP + qBuf.length < 2 ^ w := by rw [hinv.len_q]; exact hqP
    have hA_nH1 : I.L.nEdgeHeadP + nHead1.length < 2 ^ w := by
      rw [hnH1_eq, List.length_set, hS.len_nEdgeHead]; exact hAdS.nEdgeHeadP
    have hqH1_W : qHead + 1 < 2 ^ w := by wr_omega
    sep_step -- x := mem[qBufP + qHead]
    sep_step -- qHead := qHead + 1
    sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1)
    sep_step; rw [hnH1_x] at *; try subst h
    sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1).symm
    -- Inner while loop: `0 < h`
    sep_while (fun (r : List ℕ × List ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[I.L.nParEdgeP, I.L.nEdgeHeadP, I.L.hNodeP, I.L.hOppP, I.L.hEdgeP, I.L.hNextP,
         I.nodeNext0, recompRoot I, qBufP, qHead + 1, r.2.2.1, x, r.2.1.headD 0,
         r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2],
        BfsInnerInv I qHead x r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 ∧
          r.2.2.2.2.1.take (qHead + 1) = qBuf.take (qHead + 1),
        90 * r.2.1.length + 100 * remBfsWork I.S I.nodeNext0 I.S.nodeNext (qBuf.take (qHead + 1)) + 30,
        [Assn.list I.L.nParEdgeP r.2.2.2.1, Assn.list qBufP r.2.2.2.2.1,
         sbdBfsStaticAssn I.L I.S nHead1]⟩ : SInv))
      (fun r => r.2.1.length)
      from ([], I.nodeSlots x, qTail, qPar, qBuf, qho, qy, qte, qpy)
      with ⟨done, rem, rTail, rPar, rBuf, rho, ry, rte, rpy⟩
    · cases rem with
      | nil => simp at hcond_1
      | cons hs rest =>
        have hI := hinv_1
        have htk_eq := hinv_1_1
        have hs_in : hs ∈ I.nodeSlots x := by rw [hI.split]; simp
        have hs_b := hxs.1.bounds hs hs_in
        have hs_e := hxs.2.2 hs hs_in
        have hs_cap : hs < 2 * I.S.capTE := by have := hS.teNext_le; wr_omega
        have hs_ho : hs < I.S.hOpp.length := by rw [hS.len_hOpp]; exact hs_cap
        have hs_he : hs < I.S.hEdge.length := by rw [hS.len_hEdge]; exact hs_cap
        have hs_hx : hs < I.S.hNext.length := by rw [hS.len_hNext]; exact hs_cap
        wr_set hoV := I.S.hOpp.getD hs 0
        wr_set yV := I.S.hNode.getD hoV 0
        wr_set teV := I.S.hEdge.getD hs 0
        have hho_hn : hoV < I.S.hNode.length := by rw [hS.len_hNode]; have := hS.teNext_le; wr_omega
        have hho_g : I.S.hOpp[hs]'hs_ho = hoV := (List.getD_eq_getElem I.S.hOpp 0 hs_ho).symm
        have hy_g : I.S.hNode[hoV]'hho_hn = yV := (List.getD_eq_getElem I.S.hNode 0 hho_hn).symm
        have hte_g : I.S.hEdge[hs]'hs_he = teV := (List.getD_eq_getElem I.S.hEdge 0 hs_he).symm
        have hnx_g : I.S.hNext[hs]'hs_hx = rest.headD 0 := by
          rw [← List.getD_eq_getElem I.S.hNext 0 hs_hx]
          cases rest with
          | nil => exact hI.sll.last_zero (List.cons_ne_nil hs [])
          | cons s2 r2 => exact hI.sll.step 0 (by simp)
        have hA_hO : I.L.hOppP + I.S.hOpp.length < 2 ^ w := by rw [hS.len_hOpp]; exact hAdS.hOppP
        have hA_hN : I.L.hNodeP + I.S.hNode.length < 2 ^ w := by rw [hS.len_hNode]; exact hAdS.hNodeP
        have hA_hE : I.L.hEdgeP + I.S.hEdge.length < 2 ^ w := by rw [hS.len_hEdge]; exact hAdS.hEdgeP
        have hA_hX : I.L.hNextP + I.S.hNext.length < 2 ^ w := by rw [hS.len_hNext]; exact hAdS.hNextP
        have hA_par : I.L.nParEdgeP + rPar.length < 2 ^ w := by rw [hI.len_par]; exact hAdS.nParEdgeP
        have hA_rB : qBufP + rBuf.length < 2 ^ w := by rw [hI.len_q]; exact hqP
        sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1)
        sep_step; simp only [List.headD_cons] at *; rw [hho_g] at *; try subst ho
        sep_step; rw [hy_g] at *; try subst y
        sep_step; rw [hte_g] at *; try subst te
        sep_step -- if y < nodeNext0
        · -- `y < nodeNext0`
          have hy_lt0 : ¬ I.nodeNext0 ≤ yV := by wr_omega
          have hI' := bfsInner_step_skip hI hxs.2.2 (fun h => (hy_lt0 h).elim)
          sep_step; sep_step; rw [hnx_g] at *
          sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1).symm
          sep_exists (done ++ [hs], rest, rTail, rPar, rBuf, hoV, yV, teV, rpy)
        · -- `nodeNext0 ≤ y`
          have hy_lo : I.nodeNext0 ≤ yV := by wr_omega
          sep_step -- if y == rNew
          · -- `y = rNew`
            have hy_eq : yV = recompRoot I := by wr_omega
            have hy_vis : yV ∈ rBuf.take rTail := by
              rw [hy_eq, ← hI.head_r]
              cases htk : rBuf.take rTail with
              | nil =>
                have hlen : (rBuf.take rTail).length = 0 := by rw [htk]; rfl
                rw [List.length_take] at hlen; have := hI.le_hd; have := hI.len_q; wr_omega
              | cons a as => simp
            have hI' := bfsInner_step_skip hI hxs.2.2 (fun _ => hy_vis)
            sep_step; sep_step; rw [hnx_g] at *
            sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1).symm
            sep_exists (done ++ [hs], rest, rTail, rPar, rBuf, hoV, yV, teV, rpy)
          · -- `y ≠ rNew`
            have hy_ne : yV ≠ recompRoot I := by assumption
            have hy_cap : yV < I.S.capN := lt_of_lt_of_le hs_e.2.2.2 hS.nodeNext_le
            have hy_par : yV < rPar.length := by rw [hI.len_par]; exact hy_cap
            have hpy_g : rPar[yV]'hy_par = rPar.getD yV 0 := (List.getD_eq_getElem rPar 0 hy_par).symm
            sep_step -- seq assoc
            sep_step; rw [hpy_g] at *
            sep_step -- if py == 0
            · have hpy0 : rPar.getD yV 0 = 0 := by assumption
              obtain ⟨hrt_lt, hI'⟩ := bfsInner_step_push hS hI hxs.2.2 hqLen hy_lo hy_ne hpy0
              have hte_W : teV < 2 ^ w := by have := hAdS.teActiveP; have := hS.teNext_le; wr_omega
              have hy_W : yV < 2 ^ w := by have := hAdS.nParEdgeP; wr_omega
              have hrt1_W : rTail + 1 < 2 ^ w := by wr_omega
              have htk' : (rBuf.set rTail yV).take (qHead + 1) = qBuf.take (qHead + 1) := by
                rw [← htk_eq]
                apply List.ext_getElem
                · simp [Nat.min_eq_left (by have := hI.le_hd; wr_omega : qHead + 1 ≤ rBuf.length)]
                · intro i h1 h2
                  simp only [List.getElem_take, List.getElem_set]
                  rw [ite_eq_right (by simp at h1; have := hI.le_hd; wr_omega)]
              sep_step; sep_step -- assoc + mem[nParP + y] := te
              sep_step; sep_step -- assoc + mem[qBufP + qTail] := y
              sep_step -- qTail := qTail + 1
              sep_step; rw [hnx_g] at * -- h := mem[hNextP + h]
              sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1).symm
              sep_exists (done ++ [hs], rest, rTail + 1, rPar.set yV teV, rBuf.set rTail yV,
                hoV, yV, teV, 0)
            · -- `py ≠ 0`: already visited
              have hpy_ne : rPar.getD yV 0 ≠ 0 := by assumption
              have hy_vis : yV ∈ rBuf.take rTail := (hI.par_zero_iff yV hy_lo hs_e.2.2.2 hy_ne).mp hpy_ne
              have hI' := bfsInner_step_skip hI hxs.2.2 (fun _ => hy_vis)
              sep_step; sep_step; rw [hnx_g] at *
              sep_apply (sbdBfsStaticAssn_unfold I.L I.S nHead1).symm
              sep_exists (done ++ [hs], rest, rTail, rPar, rBuf, hoV, yV, teV, rPar.getD yV 0)
    · -- Inner loop entry invariant
      refine ⟨rfl, hxs.1.head_eq ▸ hxs.1.toValidSLL, by wr_omega, hinv.le_len, hinv.len_par, hinv.len_q, hinv.nd_vis, hinv.head_r,
        List.getD_eq_getElem qBuf 0 hqH_lt_q, hinv.vis_rng, hinv.par_other, hinv.par_root,
        hinv.par_zero_iff, hinv.closed, fun _ hm => (List.not_mem_nil hm).elim, hinv.parent_pred⟩
    · -- Inner loop exit credit
      simp only [Expr.size]; rw [hinv_1_1]; wr_omega
    · -- Inner loop exit → outer measure decrease
      rw [hinv_1_1, hwork_drop]; wr_omega
    · -- Inner loop exit → outer invariant
      cases rem with
      | cons hs rest =>
        have hpos := (hinv_1.sll.bounds hs (List.mem_cons_self ..)).1
        simp only [List.headD_cons] at hcond_1; wr_omega
      | nil =>
        have hI := hinv_1
        have hdone_eq : done = I.nodeSlots x := by have := hI.split; simp at this; exact this.symm
        exact ⟨hI.le_hd, by have := hI.le_hd; wr_omega, hI.le_len, hI.len_par, hI.len_q, hI.nd_vis, hI.head_r,
          hI.vis_rng, hI.par_other, hI.par_root, hI.par_zero_iff,
          fun i hi h' hh' hy' => by
            by_cases hiq : i = qHead
            · subst hiq; rw [hI.x_at] at hh'; rw [← hdone_eq] at hh'
              exact hI.closed_done h' hh' hy'
            · exact hI.closed_prev i (by wr_omega) h' hh' hy',
          hI.parent_pred⟩
  · -- Outer loop exit: `qHead = qTail`
    have hEq : qHead = qTail := by have := hinv.le_hd; wr_omega
    subst hEq
    sep_step -- return 0
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of qBufP
      (Assn.le_iSup_of qPar (Assn.le_iSup_of qBuf (Assn.le_iSup_of qHead le_rfl)))) le_rfl)
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    have hpure : (Assn.pure (True ∧ True ∧ BfsOuterInv I qHead qHead qPar qBuf)) = 1 := by
      rw [show (True ∧ True ∧ BfsOuterInv I qHead qHead qPar qBuf) = True from
        propext (iff_true_intro ⟨trivial, trivial, hinv⟩), Assn.pure_true]
    rw [hpure, one_mul]
    have hcr : $ (100 * ↑(remBfsWork I.S I.nodeNext0 I.S.nodeNext (List.take qHead qBuf)) + 20 - 6 : ℤ) ≤ Assn.gc :=
      Assn.credits_le_gc (by wr_omega)
    calc $ (100 * ↑(remBfsWork I.S I.nodeNext0 I.S.nodeNext (List.take qHead qBuf)) + 20 - 6 : ℤ) *
          (Assn.list I.L.nParEdgeP qPar * (Assn.list qBufP qBuf * sbdBfsStaticAssn I.L I.S nHead1))
        = Assn.list I.L.nParEdgeP qPar * (Assn.list qBufP qBuf * sbdBfsStaticAssn I.L I.S nHead1) *
          $ (100 * ↑(remBfsWork I.S I.nodeNext0 I.S.nodeNext (List.take qHead qBuf)) + 20 - 6 : ℤ) := by ac_rfl
      _ ≤ Assn.list I.L.nParEdgeP qPar * (Assn.list qBufP qBuf * sbdBfsStaticAssn I.L I.S nHead1) * Assn.gc :=
          Assn.mul_le_mul_of_le le_rfl hcr
      _ = Assn.list I.L.nParEdgeP qPar * (Assn.list qBufP qBuf * (sbdBfsStaticAssn I.L I.S nHead1 * Assn.gc)) := by ac_rfl
  · -- Outer loop entry credit
    simp [remBfsWork_nil]; wr_omega
  · -- Outer loop entry invariant
    have htake1 : (I.qBuf0.set 0 (recompRoot I)).take 1 = [recompRoot I] := by
      have := take_set_append (l := I.qBuf0) (k := 0) (y := recompRoot I) hq0_pos
      simpa using this
    refine ⟨by wr_omega, le_rfl, by wr_omega, hpar0_len, by simp, by rw [htake1]; exact List.nodup_singleton _,
      by rw [htake1]; rfl,
      fun z hz => by rw [htake1, List.mem_singleton] at hz; subst hz; exact ⟨hr_lo, hr_hi⟩,
      hpar0_o, hpar0_r,
      fun y hy1 hy2 hyne => by
        rw [htake1, List.mem_singleton, hpar0_z y hy1 hy2 hyne]; simp [hyne],
      fun _ h => (Nat.not_lt_zero _ h).elim,
      fun i hi hi1 => by rw [htake1] at hi; simp at hi; wr_omega⟩

private lemma mk_recompParPost {I : RecompParIn} {qTail : ℕ} {par' qBuf' : List ℕ}
    (hS : I.S.StructValid) (hB : BfsOuterInv I qTail qTail par' qBuf') :
    let S' : SBDState :=
      { I.S with
        root := if I.S.root = I.t then recompRoot I else I.S.root
        nActive := I.S.nActive.set I.t 0
        nParEdge := par'
        nEdgeHead := I.S.nEdgeHead.set I.t 0 }
    RecompParPost I S' := by
  intro S'
  have hSV' : S'.StructValid :=
    ⟨by simp [S', hS.len_nActive], hS.len_nIsLeaf, hS.len_nLeafEdge, hS.len_nDeg, hS.len_nSize,
     hB.len_par, by simp [S', hS.len_nEdgeHead], hS.len_teActive, hS.len_teAdhHead, hS.len_teAdhLen,
     hS.len_hNode, hS.len_hOpp, hS.len_hEdge, hS.len_hPrev, hS.len_hNext, hS.len_hTorsoE,
     hS.len_aVert, hS.len_aNext, hS.len_vGlob, hS.len_eToH, hS.len_gMark,
     hS.nodeNext_le, hS.teNext_pos, hS.teNext_le, hS.adhNext_pos, hS.adhNext_le, hS.vNext_le,
     hS.hg_valid, hS.gMark_zero⟩
  have hqT_le : qTail ≤ qBuf'.length := by rw [hB.len_q]; exact hB.le_len
  refine ⟨hSV', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hB.par_other, hB.par_root,
    ⟨qBuf'.take qTail, hB.nd_vis, by rw [List.length_take]; have := hB.pos_tl; wr_omega,
     hB.head_r, hB.vis_rng, fun x hx h hh hy => by
       obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hx
       have hi_q : i < qTail := by rw [List.length_take] at hi; wr_omega
       have hxi : qBuf'.getD i 0 = x := by
         rw [List.getD_eq_getElem qBuf' 0 (by wr_omega)]; rw [← hieq]; simp
       exact hB.closed i hi_q h (hxi.symm ▸ hh) hy,
     hB.parent_pred⟩⟩

/-- Spec for `sbdDeactPickRoot`. -/
def sbdDeactPickRootSpec (w : ℕ) : Spec RecompParIn where
  pre := fun I args =>
    ⌜args = [I.L.descP, I.t, I.nodeNext0] ∧
      I.S.StructValid ∧ I.t < I.nodeNext0 ∧ I.nodeNext0 < I.S.nodeNext ∧
      (I.S.root ≠ I.t →
        let pTe := I.S.nParEdge.getD I.t 0
        1 ≤ pTe ∧ pTe < I.S.teNext ∧
        (I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 → I.S.hNode.getD (2 * pTe) 0 < I.S.nodeNext) ∧
        (¬ I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 →
          I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe + 1) 0 ∧ I.S.hNode.getD (2 * pTe + 1) 0 < I.S.nodeNext)) ∧
      I.L.AddrsOk I.S w⌝ *
    sbdAssn I.L I.S
  post := fun I args r =>
    let rNew := recompRoot I
    let S1 : SBDState :=
      { I.S with
        root := if I.S.root = I.t then rNew else I.S.root
        nActive := I.S.nActive.set I.t 0
        nParEdge := I.S.nParEdge.set rNew (if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0)
        nEdgeHead := I.S.nEdgeHead.set I.t 0 }
    ⌜args = [I.L.descP, I.t, I.nodeNext0] ∧ r = rNew ∧
      I.nodeNext0 ≤ rNew ∧ rNew < I.S.nodeNext⌝ *
    sbdAssn I.L S1

set_option maxHeartbeats 400000 in
theorem sbdDeactPickRoot_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdDeactPickRoot) :
    Meets w p f ((sbdDeactPickRootSpec w).withCost fun _ _ => 110) := by
  sep_enter I with hS ht_lt hnn_lt hparT hAdS
  have ht_cap : I.t < I.S.capN := lt_of_lt_of_le (by wr_omega) hS.nodeNext_le
  have ht_nA : I.t < I.S.nActive.length := by rw [hS.len_nActive]; exact ht_cap
  have ht_nH : I.t < I.S.nEdgeHead.length := by rw [hS.len_nEdgeHead]; exact ht_cap
  have ht_nP : I.t < I.S.nParEdge.length := by rw [hS.len_nParEdge]; exact ht_cap
  have hD23 := hAdS.descP; have hH5 := hAdS.hdrP
  have hA_nA : I.L.nActiveP + I.S.nActive.length < 2 ^ w := by rw [hS.len_nActive]; exact hAdS.nActiveP
  have hA_nH : I.L.nEdgeHeadP + I.S.nEdgeHead.length < 2 ^ w := by rw [hS.len_nEdgeHead]; exact hAdS.nEdgeHeadP
  have hA_nP : I.L.nParEdgeP + I.S.nParEdge.length < 2 ^ w := by rw [hS.len_nParEdge]; exact hAdS.nParEdgeP
  have hA_hN : I.L.hNodeP + I.S.hNode.length < 2 ^ w := by rw [hS.len_hNode]; exact hAdS.hNodeP
  sep_apply (sbdAssn_unfold I.L I.S)
  sep_apply (sbd_list_23_eq I.L)
  sep_step; try subst hhdrP
  sep_step; try subst hnActP
  sep_step; try subst hnParP
  sep_step; try subst hnHeadP
  sep_step; try subst hhNodeP
  sep_apply (sbd_list_23_eq I.L).symm
  sep_apply (sbdNodeAssn_unfold I.L I.S)
  sep_apply (sbd_list_5_rew I.L.hdrP I.S.nodeNext I.S.teNext I.S.adhNext I.S.vNext I.S.root)
  sep_step; sep_step; sep_step; try subst hroot
  sep_step -- if root == t
  · have hrt : I.S.root = I.t := by assumption
    have hrr : recompRoot I = I.nodeNext0 := by unfold recompRoot; rw [ite_eq_left hrt]
    have hnn0_nP : I.nodeNext0 < I.S.nParEdge.length := by rw [hS.len_nParEdge]; exact lt_of_lt_of_le hnn_lt hS.nodeNext_le
    have hnn0_W : I.nodeNext0 < 2 ^ w := by have := hAdS.nActiveP; have := hS.nodeNext_le; wr_omega
    sep_step; sep_step
    sep_step; sep_step
    sep_step
    wr_set S1 : SBDState :=
      { I.S with
        root := if I.S.root = I.t then recompRoot I else I.S.root
        nActive := I.S.nActive.set I.t 0
        nParEdge := I.S.nParEdge.set (recompRoot I) (if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0)
        nEdgeHead := I.S.nEdgeHead.set I.t 0 }
    have h1 : S1.root = I.nodeNext0 := by simp [S1, hrt, hrr]
    have h2 : S1.nParEdge = I.S.nParEdge.set I.nodeNext0 0 := by simp [S1, hrt, hrr]
    sep_apply (sbd_list_5_rew I.L.hdrP S1.nodeNext S1.teNext S1.adhNext S1.vNext I.nodeNext0).symm
    rw [← h2, ← h1,
      show sbdEdgeAssn I.L I.S = sbdEdgeAssn I.L S1 from rfl,
      show sbdAdhAssn I.L I.S = sbdAdhAssn I.L S1 from rfl,
      show sbdArenaAssn I.L I.S = sbdArenaAssn I.L S1 from rfl]
    sep_apply (sbdNodeAssn_unfold I.L S1).symm
    sep_apply (sbdAssn_unfold I.L S1).symm
    sep_run
  · have hrt_ne : I.S.root ≠ I.t := by assumption
    have hpt := hparT hrt_ne
    wr_set pTe := I.S.nParEdge.getD I.t 0
    have hpTe_g : I.S.nParEdge[I.t]'ht_nP = pTe := (List.getD_eq_getElem I.S.nParEdge 0 ht_nP).symm
    have h2p_hN : pTe + pTe < I.S.hNode.length := by rw [hS.len_hNode]; have := hS.teNext_le; wr_omega
    have h2p1_hN : pTe + pTe + 1 < I.S.hNode.length := by rw [hS.len_hNode]; have := hS.teNext_le; wr_omega
    have hu0_g : I.S.hNode[pTe + pTe]'h2p_hN = I.S.hNode.getD (2 * pTe) 0 := by
      rw [← List.getD_eq_getElem I.S.hNode 0 h2p_hN]; congr 1; wr_omega
    have hu1_g : I.S.hNode[pTe + pTe + 1]'h2p1_hN = I.S.hNode.getD (2 * pTe + 1) 0 := by
      rw [← List.getD_eq_getElem I.S.hNode 0 h2p1_hN]; congr 1; wr_omega
    have hrr_eq : recompRoot I =
        if I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 then I.S.hNode.getD (2 * pTe) 0
        else I.S.hNode.getD (2 * pTe + 1) 0 := by unfold recompRoot; rw [ite_eq_right hrt_ne]
    have hrr_rng : I.nodeNext0 ≤ recompRoot I ∧ recompRoot I < I.S.nodeNext := by
      rw [hrr_eq]; split_ifs with h0
      · exact ⟨h0, hpt.2.2.1 h0⟩
      · exact hpt.2.2.2 h0
    have hrr_nP : recompRoot I < I.S.nParEdge.length := by
      rw [hS.len_nParEdge]; exact lt_of_lt_of_le hrr_rng.2 hS.nodeNext_le
    have hpTe_W : pTe < 2 ^ w := by have := hAdS.teActiveP; have := hS.teNext_le; wr_omega
    sep_apply (sbdEdgeAssn_unfold I.L I.S)
    sep_step; sep_step; rw [hpTe_g] at *; try subst pTe_1
    sep_step; sep_step; rw [hu0_g] at *; try subst u0
    sep_step; sep_step
    · have hu0_nlo : ¬ I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 := by wr_omega
      have hrr1 : recompRoot I = I.S.hNode.getD (2 * pTe + 1) 0 := by rw [hrr_eq, ite_eq_right hu0_nlo]
      sep_step; rw [hu1_g] at *; try subst rNew
      rw [← hrr1]
      sep_step
      wr_set S1 : SBDState :=
        { I.S with
          root := if I.S.root = I.t then recompRoot I else I.S.root
          nActive := I.S.nActive.set I.t 0
          nParEdge := I.S.nParEdge.set (recompRoot I) (if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0)
          nEdgeHead := I.S.nEdgeHead.set I.t 0 }
      have h1 : S1.root = I.S.root := by simp [S1, hrt_ne]
      have h2 : S1.nParEdge = I.S.nParEdge.set (recompRoot I) pTe := by simp [S1, hrt_ne, pTe]
      sep_apply (sbd_list_5_rew I.L.hdrP S1.nodeNext S1.teNext S1.adhNext S1.vNext I.S.root).symm
      rw [← h1, ← h2,
        show sbdAdhAssn I.L I.S = sbdAdhAssn I.L S1 from rfl,
        show sbdArenaAssn I.L I.S = sbdArenaAssn I.L S1 from rfl]
      sep_apply (sbdNodeAssn_unfold I.L S1).symm
      sep_apply (sbdEdgeAssn_unfold I.L S1).symm
      sep_apply (sbdAssn_unfold I.L S1).symm
      sep_run
    · have hu0_lo : I.nodeNext0 ≤ I.S.hNode.getD (2 * pTe) 0 := by wr_omega
      have hrr0 : recompRoot I = I.S.hNode.getD (2 * pTe) 0 := by rw [hrr_eq, ite_eq_left hu0_lo]
      sep_step; try subst rNew
      rw [← hrr0]
      sep_step
      wr_set S1 : SBDState :=
        { I.S with
          root := if I.S.root = I.t then recompRoot I else I.S.root
          nActive := I.S.nActive.set I.t 0
          nParEdge := I.S.nParEdge.set (recompRoot I) (if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0)
          nEdgeHead := I.S.nEdgeHead.set I.t 0 }
      have h1 : S1.root = I.S.root := by simp [S1, hrt_ne]
      have h2 : S1.nParEdge = I.S.nParEdge.set (recompRoot I) pTe := by simp [S1, hrt_ne, pTe]
      sep_apply (sbd_list_5_rew I.L.hdrP S1.nodeNext S1.teNext S1.adhNext S1.vNext I.S.root).symm
      rw [← h1, ← h2,
        show sbdAdhAssn I.L I.S = sbdAdhAssn I.L S1 from rfl,
        show sbdArenaAssn I.L I.S = sbdArenaAssn I.L S1 from rfl]
      sep_apply (sbdNodeAssn_unfold I.L S1).symm
      sep_apply (sbdEdgeAssn_unfold I.L S1).symm
      sep_apply (sbdAssn_unfold I.L S1).symm
      sep_run

set_option maxHeartbeats 400000 in
theorem sbdRecomputeSubtreePar_meets {w : ℕ} {p : Program} {f pickP bfsP : ℕ}
    (hp : p.procs[f]? = some (sbdRecomputeSubtreePar pickP bfsP))
    (hPick : Meets w p pickP ((sbdDeactPickRootSpec w).withCost fun _ _ => 110))
    (hBfs : Meets w p bfsP ((sbdSubtreeBfsSpec w).withCost fun x _ =>
      100 * sumDegRange x.1.S x.1.nodeNext0 x.1.S.nodeNext + 60)) :
    Meets w p f ((sbdRecomputeSubtreeParSpec w).withCost fun I _ =>
      100 * sumDegRange I.S I.nodeNext0 I.S.nodeNext + 250) := by
  sep_enter I with hS ht_lt hnn_lt hqLen hparT hslots h1W hAdS hqP
  sep_step from I
  have hrr_lo : I.nodeNext0 ≤ recompRoot I := by assumption
  have hrr_hi : recompRoot I < I.S.nodeNext := by assumption
  wr_set par0 := I.S.nParEdge.set (recompRoot I) (if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0)
  wr_set S1 : SBDState :=
    { I.S with
      root := if I.S.root = I.t then recompRoot I else I.S.root
      nActive := I.S.nActive.set I.t 0
      nParEdge := par0
      nEdgeHead := I.S.nEdgeHead.set I.t 0 }
  have hD23 := hAdS.descP
  sep_apply (sbdAssn_unfold I.L S1)
  sep_apply (sbd_list_23_eq I.L)
  sep_step; try subst hnParP
  sep_step; try subst hnHeadP
  sep_step; try subst hhNodeP
  sep_step; try subst hhOppP
  sep_step; try subst hhEdgeP
  sep_step; try subst hhNextP
  sep_apply (sbd_list_23_eq I.L).symm
  sep_apply (sbdNodeAssn_unfold I.L S1)
  sep_apply (sbdEdgeAssn_unfold I.L S1)
  sep_apply (sbdBfsStaticAssn_unfold I.L I.S (I.S.nEdgeHead.set I.t 0)).symm
  have hrr_nP : recompRoot I < I.S.nParEdge.length := by
    rw [hS.len_nParEdge]; exact lt_of_lt_of_le hrr_hi hS.nodeNext_le
  have hpar0_l : par0.length = I.S.capN := by simp [par0, hS.len_nParEdge]
  have hpar0_o : ∀ y < I.nodeNext0, par0.getD y 0 = I.S.nParEdge.getD y 0 :=
    fun y hy => hg_getD_set_ne (by wr_omega)
  have hpar0_r : par0.getD (recompRoot I) 0 =
      if I.S.root = I.t then 0 else I.S.nParEdge.getD I.t 0 :=
    hg_getD_set_self hrr_nP
  have hpar0_z : ∀ y, I.nodeNext0 ≤ y → y < I.S.nodeNext → y ≠ recompRoot I →
      par0.getD y 0 = 0 := fun y hy1 hy2 hyne => by
    rw [hg_getD_set_ne (Ne.symm hyne)]; exact (hslots y hy1 hy2).1
  have hslots' : ∀ x, I.nodeNext0 ≤ x → x < I.S.nodeNext →
      ValidDLL (I.S.nEdgeHead.getD x 0) I.S.hPrev I.S.hNext (2 * I.S.teNext) (I.nodeSlots x) ∧
      (I.nodeSlots x).length = I.S.nDeg.getD x 0 ∧
      ∀ h ∈ I.nodeSlots x, 1 ≤ I.S.hEdge.getD h 0 ∧ I.S.hEdge.getD h 0 < I.S.teNext ∧
        I.S.hOpp.getD h 0 < 2 * I.S.teNext ∧ I.S.hNode.getD (I.S.hOpp.getD h 0) 0 < I.S.nodeNext :=
    fun x h1 h2 => (hslots x h1 h2).2
  sep_step from (I, par0, I.S.nEdgeHead.set I.t 0)
  sep_apply (sbdBfsStaticAssn_unfold I.L I.S (I.S.nEdgeHead.set I.t 0))
  wr_set S' : SBDState := { S1 with nParEdge := par' }
  rw [show [S1.nodeNext, S1.teNext, S1.adhNext, S1.vNext, S1.root] =
        [S'.nodeNext, S'.teNext, S'.adhNext, S'.vNext, S'.root] from rfl,
      show sbdAdhAssn I.L S1 = sbdAdhAssn I.L S' from rfl,
      show sbdArenaAssn I.L S1 = sbdArenaAssn I.L S' from rfl]
  sep_apply (sbdNodeAssn_unfold I.L S').symm
  sep_apply (sbdEdgeAssn_unfold I.L S').symm
  sep_apply (sbdAssn_unfold I.L S').symm
  have hB : BfsOuterInv I qTail qTail par' qBuf' := by assumption
  have hPost : RecompParPost I S' := mk_recompParPost hS hB
  have hAdS' : I.L.AddrsOk S' w :=
    ⟨hAdS.descP, hAdS.hdrP, hAdS.hgDescP, hAdS.hgHdrP, hAdS.hgVDegP, hAdS.hgVIncHeadP,
     hAdS.hgVMarkP, hAdS.hgEActiveP, hAdS.hgESizeP, hAdS.hgEIncHeadP, hAdS.hgEMarkP,
     hAdS.hgIncVP, hAdS.hgIncEP, hAdS.hgViPrevP, hAdS.hgViNextP, hAdS.hgEiNextP,
     hAdS.nActiveP, hAdS.nIsLeafP, hAdS.nLeafEdgeP, hAdS.nDegP, hAdS.nSizeP,
     hAdS.nParEdgeP, hAdS.nEdgeHeadP, hAdS.teActiveP, hAdS.teAdhHeadP, hAdS.teAdhLenP,
     hAdS.hNodeP, hAdS.hOppP, hAdS.hEdgeP, hAdS.hPrevP, hAdS.hNextP, hAdS.hTorsoEP,
     hAdS.aVertP, hAdS.aNextP, hAdS.vGlobP, hAdS.eToHP, hAdS.gMarkP⟩
  have hqLen' : qBuf'.length = I.qBuf0.length := hB.len_q
  sep_step

end MinorDecomp
