module

public import MinorDecomp.Dyn.WramRefineGraftCSR
public import MinorDecomp.Dyn.WramPrefixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 of the graft as one procedure (`refGraftPhase1`)

Phase 1 of the graft finds the units of Lemma 5.23: the parts of the explored region outside the
closure `X`. It builds a graph `H` with one vertex for each vertex of an explored bag outside `X`
and one vertex for each blockage, and finds the connected components of `H`. The procedure
`refGraftPhase1` runs the seven subroutines of this phase in order.

1. `refGraftBfsPrefix` lists the explored nodes top down.
2. `refGraftAssignIds` numbers the vertices of their bags that are not in `X`.
3. `refGraftCollectGEdges` lists the edges of their bags.
4. `refGraftEmitHxFromEdges` keeps the edges between numbered vertices, as edges of `H`.
5. `refGraftAddBlkEdges` joins the vertex of each blockage to the numbered vertices of its
   adhesion.
6. `refGraftBuildCSR` builds the adjacency lists of `H`.
7. `refGraftBfsComps` finds the components of `H`.

The spec states the result by the models of the subroutines, chained as in the pure phase spec
`refGraft_phase1_spec`: the queue `RefGraftPhase1In.expOrd`, the numbering
`RefGraftPhase1In.rIds`, the edges `RefGraftPhase1In.rG`, and so on up to the components
`RefGraftPhase1In.rBfs`. The pre states the facts that the subroutines ask for
(`RefGraftPhase1Valid`). The caller derives them from the facts of the decomposition.

Two points of the composition need care.

* The queue and the list of blockages are longer than the parts that the subroutines read. The
  proof splits them, and the models of the subroutines on the shorter lists agree with the models
  on the full lists (`refGraftAssignIdsModel_take`, `refGraftCollectGEdgesModel_take`,
  `refGraftAddBlkEdgesModel_take`).
* The arrays of `H` must have exactly `N_H + 1` or `N_H` words, where `N_H` is the number of
  vertices of `H`, known only at run time. The pre gives buffers with room for them, and the proof
  splits off the exact parts.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## The models on shorter lists -/

section RefGraftPhase1Take

/-- An entry before the cut is the same in the cut list. -/
lemma refGraftP1_getD_take {l : List ℕ} {K k : ℕ} (hk : k < K) :
    (l.take K).getD k 0 = l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

/-- The numbering reads only the first `k` entries of the queue. -/
lemma refGraftAssignIdsModel_take (B : ℕ) (expOrd blL bagFlat inXL : List ℕ) {K : ℕ} :
    ∀ k ≤ K, ∀ mapV vOf : List ℕ,
      refGraftAssignIdsModel B (expOrd.take K) blL bagFlat inXL k mapV vOf =
        refGraftAssignIdsModel B expOrd blL bagFlat inXL k mapV vOf
  | 0, _, _, _ => rfl
  | k + 1, hk, mapV, vOf => by
    simp only [refGraftAssignIdsModel]
    rw [refGraftAssignIdsModel_take B expOrd blL bagFlat inXL k (by wr_omega) mapV vOf,
      refGraftP1_getD_take (by wr_omega)]

/-- The collection of edges reads only the first `k` entries of the queue. -/
lemma refGraftCollectGEdgesModel_take (B : ℕ) (expOrd blL bagFlat edgesFlat : List ℕ) {K : ℕ} :
    ∀ k ≤ K, ∀ eU eV : List ℕ,
      refGraftCollectGEdgesModel B (expOrd.take K) blL bagFlat edgesFlat k eU eV =
        refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat k eU eV
  | 0, _, _, _ => rfl
  | k + 1, hk, eU, eV => by
    simp only [refGraftCollectGEdgesModel]
    rw [refGraftCollectGEdgesModel_take B expOrd blL bagFlat edgesFlat k (by wr_omega) eU eV,
      refGraftP1_getD_take (by wr_omega)]

/-- The edges of the blockages read only the first `k` blockages. -/
lemma refGraftAddBlkEdgesModel_take (B numV : ℕ) (blkL parL blL bagFlat mapV : List ℕ) {K : ℕ} :
    ∀ k ≤ K, ∀ (nHx : ℕ) (inBlk hxU hxV : List ℕ),
      refGraftAddBlkEdgesModel B numV (blkL.take K) parL blL bagFlat mapV k nHx inBlk hxU hxV =
        refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV k nHx inBlk hxU hxV
  | 0, _, _, _, _, _ => rfl
  | k + 1, hk, nHx, inBlk, hxU, hxV => by
    simp only [refGraftAddBlkEdgesModel]
    rw [refGraftAddBlkEdgesModel_take B numV blkL parL blL bagFlat mapV k (by wr_omega) nHx inBlk
      hxU hxV, refGraftP1_getD_take (by wr_omega)]

end RefGraftPhase1Take

/-! ## The procedure and its spec -/

section RefGraftPhase1

/-- Phase 1 of the graft. It returns the number of components of `H`, and writes the number of
explored nodes, the number of numbered vertices and the number of edges at `pRes`. -/
wram_def refGraftPhase1 (bfsPrefP assignP collectP emitP addBlkP csrP compsP : ℕ)
    (cap, root, B, nBlk, pLeft, pRight, pPar, pBagLen, pBag, pEdges, pInF, pInX, pMapV, pInBlk,
     pBlk, pQ, pVOf, pEU, pEV, pHxU, pHxV, pTmp, pDeg, pHead, pCur, pAdj, pCompId, pIsUnb,
     pBlkOf, pBfsQ, pRes) {
  nTot := bfsPrefP(pLeft, pRight, pInF, cap, root, pQ)
  numV := assignP(pQ, nTot, pBagLen, pBag, pInX, pMapV, pVOf, B)
  nE := collectP(pQ, nTot, pBagLen, pBag, pEdges, pEU, pEV, B)
  nHx1 := emitP(pEU, pEV, nE, pMapV, pHxU, pHxV)
  nHx := addBlkP(pBlk, nBlk, pPar, pBagLen, pBag, pInBlk, pMapV, pHxU, pHxV, pTmp, B, numV, nHx1)
  _r := csrP(numV + nBlk, nHx, pHxU, pHxV, pDeg, pHead, pCur, pAdj)
  nC := compsP(numV, nBlk, pHead, pAdj, pCompId, pIsUnb, pBlkOf, pBfsQ)
  mem[pRes + 0] := nTot
  mem[pRes + 1] := numV
  mem[pRes + 2] := nE
  return nC
}

/-- The input of Phase 1: the slots `cap`, the number `n` of vertices, the bag size `B`, the
number `nTot` of explored nodes, the number `nBlk` of blockages and the root slot; the arrays of
the decomposition; the marks of the explored nodes and of `X`; the list of blockages; the arrays
`mapV` and `inBlk` that the phase writes; and the work arrays. -/
structure RefGraftPhase1In where
  cap : ℕ
  n : ℕ
  B : ℕ
  nTot : ℕ
  nBlk : ℕ
  root : ℕ
  g : TdGeomArrays
  inFL : List ℕ
  inXL : List ℕ
  blkL : List ℕ
  mapV0 : List ℕ
  inBlk0 : List ℕ
  q0 : List ℕ
  vOf0 : List ℕ
  eU0 : List ℕ
  eV0 : List ℕ
  hxU0 : List ℕ
  hxV0 : List ℕ
  tmp0 : List ℕ
  deg0 : List ℕ
  head0 : List ℕ
  cur0 : List ℕ
  adj0 : List ℕ
  comp0 : List ℕ
  isUnb0 : List ℕ
  blkOf0 : List ℕ
  bfsQ0 : List ℕ
  res0 : List ℕ

namespace RefGraftPhase1In

variable (d : RefGraftPhase1In)

/-- The queue after the search; its first `nTot` entries list the explored nodes top down. -/
def expOrd : List ℕ :=
  (refGraftBfsPrefixIter d.cap d.g.leftList d.g.rightList d.inFL d.nTot 0 1
    (d.q0.set 0 d.root)).2.2

/-- The numbering of the vertices: their number, `mapV` and its inverse `vOf`. -/
def rIds : ℕ × List ℕ × List ℕ :=
  refGraftAssignIdsModel d.B d.expOrd d.g.blList d.g.bagFlat d.inXL d.nTot d.mapV0 d.vOf0

/-- The edges of the explored bags. -/
def rG : ℕ × List ℕ × List ℕ :=
  refGraftCollectGEdgesModel d.B d.expOrd d.g.blList d.g.bagFlat d.g.edgesFlat d.nTot d.eU0 d.eV0

/-- The edges of `H` between numbered vertices. -/
def rHx1 : ℕ × List ℕ × List ℕ :=
  refGraftEmitHxEdgesModel d.rG.2.1 d.rG.2.2 d.rIds.2.1 d.rG.1 d.hxU0 d.hxV0

/-- All edges of `H`, and the marks `inBlk` of the blockages. -/
def rHx2 : ℕ × List ℕ × List ℕ × List ℕ :=
  refGraftAddBlkEdgesModel d.B d.rIds.1 d.blkL d.g.parList d.g.blList d.g.bagFlat d.rIds.2.1
    d.nBlk d.rHx1.1 d.inBlk0 d.rHx1.2.1 d.rHx1.2.2

/-- The number of vertices of `H`. -/
def NH : ℕ := d.rIds.1 + d.nBlk

/-- The adjacency lists of `H`. -/
def rCsr : List ℕ × List ℕ :=
  refGraftBuildCSRModel d.NH d.rHx2.1 d.rHx2.2.2.1 d.rHx2.2.2.2 (d.head0.take (d.NH + 1))
    (d.cur0.take d.NH) d.adj0

/-- The components of `H`. -/
def rBfs : ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  refGraftBfsCompsModel d.rIds.1 d.nBlk d.rCsr.1 d.rCsr.2 (d.isUnb0.take d.NH)
    (d.blkOf0.take d.NH) d.bfsQ0

end RefGraftPhase1In

/-- The facts that the subroutines of Phase 1 ask for: the lengths of the arrays, the facts of
the search on the queue, the bounds of the slots and vertices that each subroutine reads, room in
the work arrays, and the word size. -/
irreducible_def RefGraftPhase1Valid (ws : ℕ) (d : RefGraftPhase1In) : Prop :=
  1 ≤ d.B ∧ 1 ≤ d.nTot ∧ d.root < d.cap ∧
  d.g.parList.length = d.cap ∧ d.g.leftList.length = d.cap ∧ d.g.rightList.length = d.cap ∧
  d.g.blList.length = d.cap ∧ d.g.bagFlat.length = d.cap * d.B ∧
  d.g.edgesFlat.length = d.cap * (d.B * d.B) ∧
  d.inFL.length = d.cap ∧ d.inXL.length = d.n ∧ d.mapV0.length = d.n ∧
  d.inBlk0.length = d.cap ∧ d.nBlk ≤ d.blkL.length ∧ d.nTot ≤ d.q0.length ∧
  (∀ k < d.nTot,
    let r := refGraftBfsPrefixIter d.cap d.g.leftList d.g.rightList d.inFL k 0 1
      (d.q0.set 0 d.root)
    k < r.2.1 ∧ r.2.1 ≤ d.nTot ∧ r.2.2.getD k 0 < d.cap ∧
    (refGraftBfsPrefixStep d.cap d.g.leftList d.g.rightList d.inFL r.1 r.2.1 r.2.2).2.1 ≤
      d.nTot) ∧
  (refGraftBfsPrefixIter d.cap d.g.leftList d.g.rightList d.inFL d.nTot 0 1
    (d.q0.set 0 d.root)).2.1 = d.nTot ∧
  d.nTot * d.B ≤ d.vOf0.length ∧
  (∀ i < d.nTot,
    d.expOrd.getD i 0 < d.cap ∧ d.g.blList.getD (d.expOrd.getD i 0) 0 ≤ d.B ∧
    ∀ j < d.g.blList.getD (d.expOrd.getD i 0) 0,
      (flatRow d.g.bagFlat d.B (d.expOrd.getD i 0)).getD j 0 < d.n) ∧
  d.eU0.length = d.eV0.length ∧ d.nTot * (d.B * d.B) ≤ d.eU0.length ∧
  (∀ e < d.rG.1, d.rG.2.1.getD e 0 < d.n ∧ d.rG.2.2.getD e 0 < d.n) ∧
  d.hxU0.length = d.hxV0.length ∧
  2 * d.nTot * (d.B * d.B) + 2 * d.nBlk * d.B ≤ d.hxU0.length ∧
  d.tmp0.length = d.B ∧
  (∀ k < d.nBlk,
    let b := d.blkL.getD k 0
    let p := d.g.parList.getD b 0
    b < d.cap ∧ p < d.cap ∧ b ≠ p ∧
    d.g.blList.getD b 0 ≤ d.B ∧ d.g.blList.getD p 0 ≤ d.B ∧
    (∀ j < d.g.blList.getD b 0, (flatRow d.g.bagFlat d.B b).getD j 0 < d.n) ∧
    ((flatRow d.g.bagFlat d.B b).take (d.g.blList.getD b 0)).Pairwise (· < ·) ∧
    ((flatRow d.g.bagFlat d.B p).take (d.g.blList.getD p 0)).Pairwise (· < ·)) ∧
  (∀ e < d.rHx2.1, d.rHx2.2.2.1.getD e 0 < d.NH ∧ d.rHx2.2.2.2.getD e 0 < d.NH) ∧
  d.NH ≤ d.deg0.length ∧ d.NH + 1 ≤ d.head0.length ∧ d.NH ≤ d.cur0.length ∧
  2 * d.nTot * (d.B * d.B) + 2 * d.nBlk * d.B ≤ d.adj0.length ∧
  d.NH ≤ d.comp0.length ∧ d.NH ≤ d.isUnb0.length ∧ d.NH ≤ d.blkOf0.length ∧
  d.NH ≤ d.bfsQ0.length ∧ d.res0.length = 3 ∧
  d.cap * (d.B * d.B) + d.cap * d.B + d.cap + d.n + d.B * d.B + 3 * d.B + d.nBlk +
    d.q0.length + d.vOf0.length + d.eU0.length + d.eV0.length + 2 * d.hxU0.length +
    d.hxV0.length + d.adj0.length + d.bfsQ0.length + 64 < 2 ^ ws

/-! ## What the models give -/

/-- A list of three words is the list of its three entries. -/
lemma refGraftP1_list_three {l : List ℕ} (h : l.length = 3) :
    l = [l.getD 0 0, l.getD 1 0, l.getD 2 0] := by
  match l, h with
  | [_, _, _], _ => rfl

/-- Adjacency lists built from edges with both ends below `N` have the shape that the search for
components asks for: the heads go up, they stay within the list, and each entry is below `N`. -/
lemma refGraftP1_csr_shape {N M : ℕ} {hxU hxV head0 cur0 adj0 : List ℕ}
    (hhL : head0.length = N + 1) (hcL : cur0.length = N) (haL : M ≤ adj0.length)
    (hu : ∀ e < M, hxU.getD e 0 < N ∧ hxV.getD e 0 < N) :
    ∀ u < N, (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).1.getD u 0 ≤
        (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).1.getD (u + 1) 0 ∧
      (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).1.getD (u + 1) 0 ≤
        (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).2.length ∧
      ∀ e, (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).1.getD u 0 ≤ e →
        e < (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).1.getD (u + 1) 0 →
        (refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0).2.getD e 0 < N := by
  intro u hu'
  obtain ⟨-, h2, -, h4, h5, h6⟩ := refGraftBuildCSRModel_spec N M hxU hxV head0 cur0 adj0 hhL
    hcL haL fun e he => (hu e he).1
  wr_set res := refGraftBuildCSRModel N M hxU hxV head0 cur0 adj0
  -- the heads go up from `u + 1` to `N`
  have hmono : ∀ j, u + 1 + j ≤ N → res.1.getD (u + 1) 0 ≤ res.1.getD (u + 1 + j) 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      exact le_trans (ih (by wr_omega)) (h5 (u + 1 + j) (by wr_omega))
  refine ⟨h5 u hu', ?_, fun e he1 he2 => ?_⟩
  · have := hmono (N - (u + 1)) (by wr_omega)
    rw [show u + 1 + (N - (u + 1)) = N by wr_omega, h4] at this
    wr_omega
  · obtain ⟨e', he', -, hv⟩ := (h6 u hu' (res.2.getD e 0)).1 ⟨e, he1, he2, rfl⟩
    rw [← hv]
    exact (hu e' he').2

/-- The lengths of the arrays that the search for components writes. -/
lemma refGraftP1_bfsComps_lengths {numV nBlk : ℕ} {headL adjL isUnb0 blkOf0 q0 : List ℕ}
    (hcsr : ∀ u < numV + nBlk, headL.getD u 0 ≤ headL.getD (u + 1) 0 ∧
      headL.getD (u + 1) 0 ≤ adjL.length ∧
      ∀ e, headL.getD u 0 ≤ e → e < headL.getD (u + 1) 0 → adjL.getD e 0 < numV + nBlk)
    (hisU : isUnb0.length = numV + nBlk) (hblk : blkOf0.length = numV + nBlk)
    (hqL : numV + nBlk ≤ q0.length) :
    (refGraftBfsCompsModel numV nBlk headL adjL isUnb0 blkOf0 q0).2.1.length = numV + nBlk ∧
    (refGraftBfsCompsModel numV nBlk headL adjL isUnb0 blkOf0 q0).2.2.1.length = numV + nBlk ∧
    (refGraftBfsCompsModel numV nBlk headL adjL isUnb0 blkOf0 q0).2.2.2.1.length =
      numV + nBlk ∧
    (refGraftBfsCompsModel numV nBlk headL adjL isUnb0 blkOf0 q0).2.2.2.2.length =
      q0.length := by
  obtain ⟨hc1, hl1, hl2, hl3, hl4, -⟩ :=
    refGraftBfsUnbLoop_props headL adjL numV nBlk hcsr isUnb0 blkOf0 q0 hqL numV le_rfl
  obtain ⟨-, hm1, hm2, hm3⟩ := refGraftBfsBlkLoop_props numV nBlk _ _ _ _ hl1 hc1 nBlk le_rfl
  dsimp only [refGraftBfsCompsModel]
  exact ⟨hm1, by rw [hm2, hl2, hisU], by rw [hm3, hl3, hblk], hl4⟩

namespace RefGraftPhase1In

variable {ws : ℕ} {d : RefGraftPhase1In}

/-- The queue keeps its length. -/
lemma expOrd_length : d.expOrd.length = d.q0.length := by
  rw [expOrd, refGraftBfsPrefixIter_length, List.length_set]

/-- The first `nTot` entries of the queue. -/
lemma take_length (h : RefGraftPhase1Valid ws d) : (d.expOrd.take d.nTot).length = d.nTot := by
  rw [RefGraftPhase1Valid_def] at h
  rw [List.length_take, expOrd_length]
  exact min_eq_left h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The numbering, run on the first `nTot` entries of the queue. -/
lemma rIds_take (h : RefGraftPhase1Valid ws d) :
    refGraftAssignIdsModel d.B (d.expOrd.take d.nTot) d.g.blList d.g.bagFlat d.inXL
      (d.expOrd.take d.nTot).length d.mapV0 d.vOf0 = d.rIds := by
  rw [take_length h, rIds]
  exact refGraftAssignIdsModel_take _ _ _ _ _ _ le_rfl _ _

/-- The edges, collected from the first `nTot` entries of the queue. -/
lemma rG_take (h : RefGraftPhase1Valid ws d) :
    refGraftCollectGEdgesModel d.B (d.expOrd.take d.nTot) d.g.blList d.g.bagFlat d.g.edgesFlat
      (d.expOrd.take d.nTot).length d.eU0 d.eV0 = d.rG := by
  rw [take_length h, rG]
  exact refGraftCollectGEdgesModel_take _ _ _ _ _ _ le_rfl _ _

/-- The edges of the blockages, from the first `nBlk` blockages. -/
lemma rHx2_take (h : RefGraftPhase1Valid ws d) :
    refGraftAddBlkEdgesModel d.B d.rIds.1 (d.blkL.take d.nBlk) d.g.parList d.g.blList
      d.g.bagFlat d.rIds.2.1 (d.blkL.take d.nBlk).length d.rHx1.1 d.inBlk0 d.rHx1.2.1
      d.rHx1.2.2 = d.rHx2 := by
  rw [RefGraftPhase1Valid_def] at h
  rw [List.length_take, min_eq_left h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rHx2]
  exact refGraftAddBlkEdgesModel_take _ _ _ _ _ _ _ _ le_rfl _ _ _ _

/-- The counts and lengths of the models of Phase 1. -/
lemma model_facts (h : RefGraftPhase1Valid ws d) :
    d.rIds.1 ≤ d.nTot * d.B ∧ d.rIds.2.1.length = d.n ∧ d.rIds.2.2.length = d.vOf0.length ∧
    d.rG.1 ≤ d.nTot * (d.B * d.B) ∧ d.rG.2.1.length = d.eU0.length ∧
    d.rG.2.2.length = d.eV0.length ∧
    d.rHx1.1 ≤ 2 * d.rG.1 ∧ d.rHx1.2.1.length = d.hxU0.length ∧
    d.rHx1.2.2.length = d.hxV0.length ∧
    d.rHx2.1 ≤ d.rHx1.1 + 2 * (d.nBlk * d.B) ∧ d.rHx2.2.1.length = d.cap ∧
    d.rHx2.2.2.1.length = d.hxU0.length ∧ d.rHx2.2.2.2.length = d.hxV0.length := by
  have hT := take_length h
  have hI := rIds_take h
  have hG := rG_take h
  have hX := rHx2_take h
  rw [RefGraftPhase1Valid_def] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmapL, hinBlkL, hblkL, -, -, -, -, hexp, -, -, -, -,
    -, -, hblkOk, -⟩ := h
  have hbl : ∀ i < (d.expOrd.take d.nTot).length,
      d.g.blList.getD ((d.expOrd.take d.nTot).getD i 0) 0 ≤ d.B := fun i hi => by
    rw [refGraftP1_getD_take (by wr_omega)]
    exact (hexp i (by wr_omega)).2.1
  obtain ⟨hI1, hI2, hI3⟩ := refGraftAssignIdsModel_props d.B (d.expOrd.take d.nTot) d.g.blList
    d.g.bagFlat d.inXL hbl _ le_rfl d.mapV0 d.vOf0
  obtain ⟨hG1, hG2, hG3⟩ := refGraftCollectGEdgesModel_props d.B (d.expOrd.take d.nTot)
    d.g.blList d.g.bagFlat d.g.edgesFlat hbl _ le_rfl d.eU0 d.eV0
  rw [hI, hT] at hI1
  rw [hI] at hI2 hI3
  rw [hG, hT] at hG1
  rw [hG] at hG2 hG3
  obtain ⟨hE1, hE2, hE3⟩ : d.rHx1.1 ≤ 2 * d.rG.1 ∧ d.rHx1.2.1.length = d.hxU0.length ∧
      d.rHx1.2.2.length = d.hxV0.length :=
    refGraftEmitHxEdgesModel_props d.rG.2.1 d.rG.2.2 d.rIds.2.1 d.rG.1 d.hxU0 d.hxV0
  have hTB : (d.blkL.take d.nBlk).length = d.nBlk := by rw [List.length_take]; wr_omega
  have hblB : ∀ i < (d.blkL.take d.nBlk).length,
      d.g.blList.getD ((d.blkL.take d.nBlk).getD i 0) 0 ≤ d.B := fun i hi => by
    rw [refGraftP1_getD_take (by wr_omega)]
    exact (hblkOk i (by wr_omega)).2.2.2.1
  obtain ⟨hX1, hX2, hX3, hX4⟩ := refGraftAddBlkEdgesModel_props d.B d.rIds.1
    (d.blkL.take d.nBlk) d.g.parList d.g.blList d.g.bagFlat d.rIds.2.1 hblB _ le_rfl d.rHx1.1
    d.inBlk0 d.rHx1.2.1 d.rHx1.2.2
  rw [hX, hTB] at hX1
  rw [hX] at hX2 hX3 hX4
  have hm : 2 * d.nBlk * d.B = 2 * (d.nBlk * d.B) := by ring
  refine ⟨hI1, hI2.trans (by wr_omega), hI3, hG1, hG2, hG3, hE1, ?_, ?_, by wr_omega,
    hX2.trans hinBlkL, ?_, ?_⟩
  · exact hE2
  · exact hE3
  · rw [hX3]; exact hE2
  · rw [hX4]; exact hE3

/-- The facts of the adjacency lists of `H` and of its components. -/
lemma csr_facts (h : RefGraftPhase1Valid ws d) :
    d.rCsr.1.length = d.NH + 1 ∧ d.rCsr.2.length = d.adj0.length ∧ d.rCsr.1.getD 0 0 = 0 ∧
    d.rCsr.1.getD d.NH 0 = d.rHx2.1 ∧
    (∀ u < d.NH, d.rCsr.1.getD u 0 ≤ d.rCsr.1.getD (u + 1) 0 ∧
      d.rCsr.1.getD (u + 1) 0 ≤ d.rCsr.2.length ∧
      ∀ e, d.rCsr.1.getD u 0 ≤ e → e < d.rCsr.1.getD (u + 1) 0 → d.rCsr.2.getD e 0 < d.NH) ∧
    d.rBfs.2.1.length = d.NH ∧ d.rBfs.2.2.1.length = d.NH ∧ d.rBfs.2.2.2.1.length = d.NH ∧
    d.rBfs.2.2.2.2.length = d.bfsQ0.length := by
  obtain ⟨-, -, -, hG1, -, -, hE1, -, -, hX1, -, -, -⟩ := model_facts h
  rw [RefGraftPhase1Valid_def] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhxN,
    hdegL, hheadL, hcurL, hadjL, hcompL, hisUL, hblkOfL, hbfsQL, -⟩ := h
  have hm1 : 2 * d.nTot * (d.B * d.B) = 2 * (d.nTot * (d.B * d.B)) := by ring
  have hm2 : 2 * d.nBlk * d.B = 2 * (d.nBlk * d.B) := by ring
  have hhL : (d.head0.take (d.NH + 1)).length = d.NH + 1 := by rw [List.length_take]; wr_omega
  have hcL : (d.cur0.take d.NH).length = d.NH := by rw [List.length_take]; wr_omega
  have haL : d.rHx2.1 ≤ d.adj0.length := by wr_omega
  obtain ⟨c1, c2, c3, c4, -, -⟩ := refGraftBuildCSRModel_spec d.NH d.rHx2.1 d.rHx2.2.2.1
    d.rHx2.2.2.2 _ _ d.adj0 hhL hcL haL fun e he => (hhxN e he).1
  have hshape := refGraftP1_csr_shape hhL hcL haL hhxN
  obtain ⟨b1, b2, b3, b4⟩ := refGraftP1_bfsComps_lengths (numV := d.rIds.1) (nBlk := d.nBlk)
    (headL := d.rCsr.1) (adjL := d.rCsr.2) (isUnb0 := d.isUnb0.take d.NH)
    (blkOf0 := d.blkOf0.take d.NH) (q0 := d.bfsQ0) hshape
    (by rw [List.length_take]; exact min_eq_left hisUL)
    (by rw [List.length_take]; exact min_eq_left hblkOfL) hbfsQL
  exact ⟨c1, c2, c3, c4, hshape, b1, b2, b3, b4⟩

end RefGraftPhase1In

/-- The cost of Phase 1: `O(nTot (B² + 1) + nBlk (B + 1) + 1)`. -/
def refGraftPhase1Cost (d : RefGraftPhase1In) : ℕ :=
  d.nTot * (d.B * d.B + 1) + d.nBlk * (d.B + 1) + 1

/-- Opaque bundle of the 27 input arrays of `refGraftPhase1`, so callers frame Phase 1 as 1 atom. -/
irreducible_def refGraftPhase1PreHeap (d : RefGraftPhase1In)
    (pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk pQ pVOf pEU pEV
     pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes : ℕ) : Assn :=
  Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
  Assn.list pPar d.g.parList * Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat *
  Assn.list pEdges d.g.edgesFlat * Assn.list pInF d.inFL * Assn.list pInX d.inXL *
  Assn.list pMapV d.mapV0 * Assn.list pInBlk d.inBlk0 * Assn.list pBlk d.blkL *
  Assn.list pQ d.q0 * Assn.list pVOf d.vOf0 * Assn.list pEU d.eU0 * Assn.list pEV d.eV0 *
  Assn.list pHxU d.hxU0 * Assn.list pHxV d.hxV0 * Assn.list pTmp d.tmp0 *
  Assn.list pDeg d.deg0 * Assn.list pHead d.head0 * Assn.list pCur d.cur0 *
  Assn.list pAdj d.adj0 * Assn.list pCompId d.comp0 * Assn.list pIsUnb d.isUnb0 *
  Assn.list pBlkOf d.blkOf0 * Assn.list pBfsQ d.bfsQ0 * Assn.list pRes d.res0

/-- Opaque bundle of the 27 output arrays of `refGraftPhase1`, so callers frame Phase 1 as 1 atom. -/
irreducible_def refGraftPhase1PostHeap (d : RefGraftPhase1In)
    (pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk pQ pVOf pEU pEV
     pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes : ℕ) : Assn :=
  Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
  Assn.list pPar d.g.parList * Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat *
  Assn.list pEdges d.g.edgesFlat * Assn.list pInF d.inFL * Assn.list pInX d.inXL *
  Assn.list pMapV d.rIds.2.1 * Assn.list pInBlk d.rHx2.2.1 * Assn.list pBlk d.blkL *
  Assn.list pQ d.expOrd * Assn.list pVOf d.rIds.2.2 * Assn.list pEU d.rG.2.1 *
  Assn.list pEV d.rG.2.2 *
  Assn.block pHxU d.hxU0.length * Assn.block pHxV d.hxV0.length * Assn.block pTmp d.B *
  Assn.block pDeg d.deg0.length * Assn.block pHead d.head0.length *
  Assn.block pCur d.cur0.length * Assn.block pAdj d.adj0.length *
  Assn.list pCompId (d.rBfs.2.1 ++ d.comp0.drop d.NH) *
  Assn.list pIsUnb (d.rBfs.2.2.1 ++ d.isUnb0.drop d.NH) *
  Assn.list pBlkOf (d.rBfs.2.2.2.1 ++ d.blkOf0.drop d.NH) *
  Assn.block pBfsQ d.bfsQ0.length * Assn.list pRes [d.nTot, d.rIds.1, d.rG.1]

/-- **Specification of `refGraftPhase1`.** The arguments are the scalars `cap`, `root`, `B`,
`nBlk` and twenty-seven addresses. The post gives the queue, the numbering, the edges, the marks
of the blockages and the components by the models of `RefGraftPhase1In`. The arrays of the
components keep the rest of their buffers after the first `N_H` words. The arrays of `H` and the
other work arrays come back with any content. -/
def refGraftPhase1Spec (ws : ℕ) : Spec RefGraftPhase1In where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pInF : ℕ)
      (pInX : ℕ) (pMapV : ℕ) (pInBlk : ℕ) (pBlk : ℕ) (pQ : ℕ) (pVOf : ℕ) (pEU : ℕ) (pEV : ℕ)
      (pHxU : ℕ) (pHxV : ℕ) (pTmp : ℕ) (pDeg : ℕ) (pHead : ℕ) (pCur : ℕ) (pAdj : ℕ)
      (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOf : ℕ) (pBfsQ : ℕ) (pRes : ℕ),
      ⌜args = [d.cap, d.root, d.B, d.nBlk, pLeft, pRight, pPar, pBagLen, pBag, pEdges, pInF,
          pInX, pMapV, pInBlk, pBlk, pQ, pVOf, pEU, pEV, pHxU, pHxV, pTmp, pDeg, pHead, pCur,
          pAdj, pCompId, pIsUnb, pBlkOf, pBfsQ, pRes] ∧
        RefGraftPhase1Valid ws d⌝ *
      refGraftPhase1PreHeap d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
        pQ pVOf pEU pEV pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes
  post := fun d args o =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pInF : ℕ)
      (pInX : ℕ) (pMapV : ℕ) (pInBlk : ℕ) (pBlk : ℕ) (pQ : ℕ) (pVOf : ℕ) (pEU : ℕ) (pEV : ℕ)
      (pHxU : ℕ) (pHxV : ℕ) (pTmp : ℕ) (pDeg : ℕ) (pHead : ℕ) (pCur : ℕ) (pAdj : ℕ)
      (pCompId : ℕ) (pIsUnb : ℕ) (pBlkOf : ℕ) (pBfsQ : ℕ) (pRes : ℕ),
      ⌜args = [d.cap, d.root, d.B, d.nBlk, pLeft, pRight, pPar, pBagLen, pBag, pEdges, pInF,
          pInX, pMapV, pInBlk, pBlk, pQ, pVOf, pEU, pEV, pHxU, pHxV, pTmp, pDeg, pHead, pCur,
          pAdj, pCompId, pIsUnb, pBlkOf, pBfsQ, pRes] ∧
        o = d.rBfs.1⌝ *
      refGraftPhase1PostHeap d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
        pQ pVOf pEU pEV pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes

/-- A list is its first `k` entries and the rest. -/
lemma refGraftP1_split {p k : ℕ} {xs : List ℕ} (hk : k ≤ xs.length) :
    Assn.list p xs = Assn.list p (xs.take k) * Assn.list (p + k) (xs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [Assn.list_append, List.length_take, min_eq_left hk]

/-- A list and the list after it are one list. -/
lemma refGraftP1_list_join {p k : ℕ} {l r : List ℕ} (hl : l.length = k) :
    Assn.list p l * Assn.list (p + k) r = Assn.list p (l ++ r) := by
  rw [Assn.list_append, hl]

/-- A list and the list after it fit in a block of their total length. -/
lemma refGraftP1_join_le_block {p k N : ℕ} {l r : List ℕ} (hl : l.length = k)
    (hN : k + r.length = N) :
    Assn.list p l * Assn.list (p + k) r ≤ Assn.block p N := by
  rw [refGraftP1_list_join hl]
  exact Assn.list_le_block (by rw [List.length_append]; wr_omega)

/-- The sum of the costs of the seven subroutines is within the constant times
`refGraftPhase1Cost`. Here `nV`, `mG` and `mH` are the numbers of vertices, of edges of the bags
and of edges of `H`. -/
lemma refGraftPhase1_cost_le {nTot B nBlk nV mG mH Ka Kc Ke Kb Kr Kq : ℕ}
    (hV : nV ≤ nTot * B) (hG : mG ≤ nTot * (B * B))
    (hH : mH ≤ 2 * (nTot * (B * B)) + 2 * (nBlk * B)) :
    110 * nTot + Ka * (nTot * (B + 1) + 1) + Kc * (nTot * (B * B + 1) + 1) + Ke * (mG + 1) +
      Kb * (nBlk * (B + 1) + 1) + Kr * (nV + nBlk + mH + 1) + Kq * (nV + nBlk + mH + 1) +
      200 ≤
    (200 + Ka + Kc + Ke + Kb + 3 * Kr + 3 * Kq) * (nTot * (B * B + 1) + nBlk * (B + 1) + 1) := by
  have hZ : nTot * B ≤ nTot * (B * B) := Nat.mul_le_mul_left nTot (Nat.le_mul_self B)
  rw [show nTot * (B + 1) = nTot * B + nTot by ring,
    show nTot * (B * B + 1) = nTot * (B * B) + nTot by ring,
    show nBlk * (B + 1) = nBlk * B + nBlk by ring]
  generalize nTot * (B * B) = X at *
  generalize nTot * B = Z at *
  generalize nBlk * B = Y at *
  generalize hc : X + nTot + (Y + nBlk) + 1 = c
  have h1 : Ka * (Z + nTot + 1) ≤ Ka * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Kc * (X + nTot + 1) ≤ Kc * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : Ke * (mG + 1) ≤ Ke * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h4 : Kb * (Y + nBlk + 1) ≤ Kb * c := Nat.mul_le_mul_left _ (by wr_omega)
  have h5 : Kr * (nV + nBlk + mH + 1) ≤ Kr * (3 * c) := Nat.mul_le_mul_left _ (by wr_omega)
  have h6 : Kq * (nV + nBlk + mH + 1) ≤ Kq * (3 * c) := Nat.mul_le_mul_left _ (by wr_omega)
  have h7 : 110 * nTot + 200 ≤ 200 * c := by wr_omega
  have hR : (200 + Ka + Kc + Ke + Kb + 3 * Kr + 3 * Kq) * c = 200 * c + Ka * c + Kc * c +
      Ke * c + Kb * c + Kr * (3 * c) + Kq * (3 * c) := by ring
  wr_omega

private irreducible_def p1Pre16_18 (d : RefGraftPhase1In) (pHxU pHxV pTmp : ℕ) : Assn :=
  Assn.list pHxU d.hxU0 * Assn.list pHxV d.hxV0 * Assn.list pTmp d.tmp0

private irreducible_def p1Pre19_22 (d : RefGraftPhase1In) (pDeg pHead pCur pAdj : ℕ) : Assn :=
  Assn.list pDeg d.deg0 * Assn.list pHead d.head0 * Assn.list pCur d.cur0 * Assn.list pAdj d.adj0

private irreducible_def p1Pre23_27 (d : RefGraftPhase1In)
    (pCompId pIsUnb pBlkOf pBfsQ pRes : ℕ) : Assn :=
  Assn.list pCompId d.comp0 * Assn.list pIsUnb d.isUnb0 * Assn.list pBlkOf d.blkOf0 *
  Assn.list pBfsQ d.bfsQ0 * Assn.list pRes d.res0

private irreducible_def p1Post1_15 (d : RefGraftPhase1In)
    (pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk pQ pVOf pEU pEV : ℕ) :
    Assn :=
  Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
  Assn.list pPar d.g.parList * Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat *
  Assn.list pEdges d.g.edgesFlat * Assn.list pInF d.inFL * Assn.list pInX d.inXL *
  Assn.list pMapV d.rIds.2.1 * Assn.list pInBlk d.rHx2.2.1 * Assn.list pBlk d.blkL *
  Assn.list pQ d.expOrd * Assn.list pVOf d.rIds.2.2 * Assn.list pEU d.rG.2.1 *
  Assn.list pEV d.rG.2.2

private irreducible_def p1Post16_26 (d : RefGraftPhase1In)
    (pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ : ℕ) : Assn :=
  Assn.block pHxU d.hxU0.length * Assn.block pHxV d.hxV0.length * Assn.block pTmp d.B *
  Assn.block pDeg d.deg0.length * Assn.block pHead d.head0.length *
  Assn.block pCur d.cur0.length * Assn.block pAdj d.adj0.length *
  Assn.list pCompId (d.rBfs.2.1 ++ d.comp0.drop d.NH) *
  Assn.list pIsUnb (d.rBfs.2.2.1 ++ d.isUnb0.drop d.NH) *
  Assn.list pBlkOf (d.rBfs.2.2.2.1 ++ d.blkOf0.drop d.NH) *
  Assn.block pBfsQ d.bfsQ0.length

private lemma p1_pre_unpack (d : RefGraftPhase1In)
    (pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk pQ pVOf pEU pEV
     pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes : ℕ) :
    refGraftPhase1PreHeap d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
      pQ pVOf pEU pEV pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes =
    Assn.list pLeft d.g.leftList * Assn.list pRight d.g.rightList *
    Assn.list pPar d.g.parList * Assn.list pBagLen d.g.blList * Assn.list pBag d.g.bagFlat *
    Assn.list pEdges d.g.edgesFlat * Assn.list pInF d.inFL * Assn.list pInX d.inXL *
    Assn.list pMapV d.mapV0 * Assn.list pInBlk d.inBlk0 * Assn.list pBlk d.blkL *
    Assn.list pQ d.q0 * Assn.list pVOf d.vOf0 * Assn.list pEU d.eU0 * Assn.list pEV d.eV0 *
    p1Pre16_18 d pHxU pHxV pTmp * p1Pre19_22 d pDeg pHead pCur pAdj *
    p1Pre23_27 d pCompId pIsUnb pBlkOf pBfsQ pRes := by
  rw [refGraftPhase1PreHeap_def, p1Pre16_18_def, p1Pre19_22_def, p1Pre23_27_def]
  simp only [← mul_assoc]

private lemma p1_post_pack (d : RefGraftPhase1In)
    (pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk pQ pVOf pEU pEV
     pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes : ℕ) :
    p1Post1_15 d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk pQ pVOf pEU pEV *
    p1Post16_26 d pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ *
    Assn.list pRes [d.nTot, d.rIds.1, d.rG.1] =
    refGraftPhase1PostHeap d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
      pQ pVOf pEU pEV pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes := by
  rw [refGraftPhase1PostHeap_def, p1Post1_15_def, p1Post16_26_def]
  simp only [← mul_assoc]

private lemma p1_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, (Q' = Q ∧ True) → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q :=
  h Q ⟨rfl, trivial⟩

set_option maxHeartbeats 2000000 in
/-- **Phase 1 meets its spec**, for callees with the costs of their `MeetsO` forms. -/
theorem refGraftPhase1_meets {ws : ℕ} {prog : Program}
    {f bfsPrefP assignP collectP emitP addBlkP csrP compsP Ka Kc Ke Kb Kr Kq : ℕ}
    (hp : prog.procs[f]? = some (refGraftPhase1 bfsPrefP assignP collectP emitP addBlkP csrP
      compsP))
    (hbfs : Meets ws prog bfsPrefP
      ((refGraftBfsPrefixSpec ws).withCost fun d _ => 110 * d.nExp + 40))
    (hasg : Meets ws prog assignP
      ((refGraftAssignIdsSpec ws).withCost fun d _ => Ka * (d.expOrd.length * (d.B + 1) + 1)))
    (hcol : Meets ws prog collectP ((refGraftCollectGEdgesSpec ws).withCost fun d _ =>
      Kc * (d.expOrd.length * (d.B * d.B + 1) + 1)))
    (hemit : Meets ws prog emitP
      ((refGraftEmitHxFromEdgesSpec ws).withCost fun d _ => Ke * (d.nEdges + 1)))
    (hadd : Meets ws prog addBlkP
      ((refGraftAddBlkEdgesSpec ws).withCost fun d _ => Kb * (d.blkL.length * (d.B + 1) + 1)))
    (hcsr : Meets ws prog csrP
      ((refGraftBuildCSRSpec ws).withCost fun d _ => Kr * (d.N_H + d.M_H + 1)))
    (hcmp : Meets ws prog compsP ((refGraftBfsCompsSpec ws).withCost fun d _ =>
      Kq * (d.numV + d.nBlk + d.headL.getD (d.numV + d.nBlk) 0 + 1))) :
    Meets ws prog f ((refGraftPhase1Spec ws).withCost fun d _ =>
      (200 + Ka + Kc + Ke + Kb + 3 * Kr + 3 * Kq) * refGraftPhase1Cost d) := by
  sep_enter d with hvalid
  have hT := RefGraftPhase1In.take_length hvalid
  have hI := RefGraftPhase1In.rIds_take hvalid
  have hG := RefGraftPhase1In.rG_take hvalid
  have hX := RefGraftPhase1In.rHx2_take hvalid
  obtain ⟨hI1, hI2, hI3, hG1, hG2, hG3, hE1, hE2, hE3, hX1, hX2, hX3, hX4⟩ :=
    RefGraftPhase1In.model_facts hvalid
  obtain ⟨hC1, hC2, hC3, hC4, hshape, hB1, hB2, hB3, hB4⟩ := RefGraftPhase1In.csr_facts hvalid
  have hEL := RefGraftPhase1In.expOrd_length (d := d)
  rw [RefGraftPhase1Valid_def] at hvalid
  rcases hvalid with ⟨hB, hnTot1, hroot, hparL, hleftL, hrightL, hblL, hbagL, hedgL, hinFL,
    hinXL, hmapL, hinBlkL, hblkL, hqL, hsteps, hfinal, hvOfL, hexp, heUV, heUL, hedgeN, hhxUV,
    hhxUL, htmpL, hblkOk, hhxN, hdegL, hheadL, hcurL, hadjL, hcompL, hisUL, hblkOfL, hbfsQL,
    hresL, hws⟩
  have hm1 : 2 * d.nTot * (d.B * d.B) = 2 * (d.nTot * (d.B * d.B)) := by ring
  have hm2 : 2 * d.nBlk * d.B = 2 * (d.nBlk * d.B) := by ring
  have hTB : (d.blkL.take d.nBlk).length = d.nBlk := by rw [List.length_take]; wr_omega
  have hNH : d.NH = d.rIds.1 + d.nBlk := rfl
  sep_words
  apply p1_hide_Q; intro Qpost hQpost
  sep_apply p1_pre_unpack d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
    pQ pVOf pEU pEV pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes
  -- Step 1: the search.
  sep_step from ((⟨d.cap, d.root, d.nTot, d.g.leftList, d.g.rightList, d.inFL, d.q0⟩ :
    RefGraftBfsPrefixIn))
  -- Step 2: the numbering, on the first `nTot` entries of the queue.
  sep_apply (show Assn.list pQ (refGraftBfsPrefixIter d.cap d.g.leftList d.g.rightList d.inFL
      d.nTot 0 1 (d.q0.set 0 d.root)).2.2 = Assn.list pQ (d.expOrd.take d.nTot) *
      Assn.list (pQ + d.nTot) (d.expOrd.drop d.nTot) from
      refGraftP1_split (xs := d.expOrd) (by wr_omega))
  have hA : ∀ i < (d.expOrd.take d.nTot).length,
      let t := (d.expOrd.take d.nTot).getD i 0
      t < d.cap ∧ d.g.blList.getD t 0 ≤ d.B ∧
      ∀ j < d.g.blList.getD t 0, (flatRow d.g.bagFlat d.B t).getD j 0 < d.n := by
    intro i hi
    rw [refGraftP1_getD_take (by wr_omega)]
    exact hexp i (by wr_omega)
  have hAc : ∀ i < (d.expOrd.take d.nTot).length,
      let t := (d.expOrd.take d.nTot).getD i 0
      t < d.cap ∧ d.g.blList.getD t 0 ≤ d.B := fun i hi => ⟨(hA i hi).1, (hA i hi).2.1⟩
  have hvA : (d.expOrd.take d.nTot).length * d.B ≤ d.vOf0.length := by rw [hT]; exact hvOfL
  have hwA : d.cap * d.B + d.n + d.vOf0.length + (d.expOrd.take d.nTot).length + 32 < 2 ^ ws := by
    rw [hT]; wr_omega
  sep_step from ((⟨d.cap, d.n, d.B, d.expOrd.take d.nTot, d.g.blList, d.g.bagFlat, d.inXL,
    d.mapV0, d.vOf0⟩ : RefGraftAssignIdsIn))
  rw [hI] at hnumV ⊢
  subst hnumV
  -- Step 3: the edges of the explored bags.
  have heA : (d.expOrd.take d.nTot).length * (d.B * d.B) ≤ d.eU0.length := by rw [hT]; exact heUL
  have hwC : d.cap * (d.B * d.B) + d.B * d.B + d.eU0.length + (d.expOrd.take d.nTot).length +
      32 < 2 ^ ws := by rw [hT]; wr_omega
  sep_step from ((⟨d.cap, d.B, d.expOrd.take d.nTot, d.g.blList, d.g.bagFlat, d.g.edgesFlat,
    d.eU0, d.eV0⟩ : RefGraftCollectGEdgesIn))
  rw [hG] at hnE ⊢
  subst hnE
  sep_apply (refGraftP1_list_join (p := pQ) (l := d.expOrd.take d.nTot)
    (r := d.expOrd.drop d.nTot) hT)
  rw [List.take_append_drop]
  -- Step 4: the edges of `H` between numbered vertices.
  sep_apply p1Pre16_18_def d pHxU pHxV pTmp
  have hE0 : d.rG.1 ≤ d.rG.2.1.length := by wr_omega
  have hE0' : d.rG.1 ≤ d.rG.2.2.length := by wr_omega
  have hEh : 2 * d.rG.1 ≤ d.hxU0.length := by wr_omega
  have hwE : d.n + d.hxU0.length + d.rG.2.1.length + d.rG.2.2.length + 32 < 2 ^ ws := by wr_omega
  sep_step from ((⟨d.n, d.rG.1, d.rG.2.1, d.rG.2.2, d.rIds.2.1, d.hxU0, d.hxV0⟩ :
    RefGraftEmitHxEdgesIn))
  rw [show refGraftEmitHxEdgesModel d.rG.2.1 d.rG.2.2 d.rIds.2.1 d.rG.1 d.hxU0 d.hxV0 = d.rHx1
    from rfl] at hnHx1 ⊢
  subst hnHx1
  -- Step 5: the edges of the blockages, from the first `nBlk` blockages.
  sep_apply (refGraftP1_split (p := pBlk) (xs := d.blkL) (k := d.nBlk) hblkL)
  have hBk : ∀ k < (d.blkL.take d.nBlk).length,
      let b := (d.blkL.take d.nBlk).getD k 0
      let p := d.g.parList.getD b 0
      b < d.cap ∧ p < d.cap ∧ b ≠ p ∧
      d.g.blList.getD b 0 ≤ d.B ∧ d.g.blList.getD p 0 ≤ d.B ∧
      (∀ j < d.g.blList.getD b 0, (flatRow d.g.bagFlat d.B b).getD j 0 < d.n) ∧
      ((flatRow d.g.bagFlat d.B b).take (d.g.blList.getD b 0)).Pairwise (· < ·) ∧
      ((flatRow d.g.bagFlat d.B p).take (d.g.blList.getD p 0)).Pairwise (· < ·) := by
    intro k hk
    rw [refGraftP1_getD_take (by wr_omega)]
    exact hblkOk k (by wr_omega)
  have hXh : d.rHx1.1 + 2 * (d.blkL.take d.nBlk).length * d.B ≤ d.rHx1.2.1.length := by
    rw [hTB, hE2]; wr_omega
  have hXU : d.rHx1.2.1.length = d.rHx1.2.2.length := by rw [hE2, hE3]; exact hhxUV
  have hwX : d.cap * d.B + d.n + d.rHx1.2.1.length + d.rIds.1 + (d.blkL.take d.nBlk).length +
      3 * d.B + 32 < 2 ^ ws := by rw [hTB, hE2]; wr_omega
  sep_step from ((⟨d.cap, d.n, d.B, d.rIds.1, d.rHx1.1, d.blkL.take d.nBlk, d.g.parList,
    d.g.blList, d.g.bagFlat, d.inBlk0, d.rIds.2.1, d.rHx1.2.1, d.rHx1.2.2, d.tmp0⟩ :
    RefGraftAddBlkEdgesIn))
  rw [hX] at hnHx ⊢
  subst hnHx
  have htmpF : tmpFinal.length = d.B := by assumption
  sep_apply (refGraftP1_list_join (p := pBlk) (l := d.blkL.take d.nBlk)
    (r := d.blkL.drop d.nBlk) hTB)
  rw [List.take_append_drop]
  sep_apply (Assn.list_le_block (a := pTmp) (l := tmpFinal) htmpF)
  sep_apply (p1Post1_15_def d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
    pQ pVOf pEU pEV).symm
  -- Step 6: the adjacency lists of `H`, in the first `N_H + 1` or `N_H` words of the buffers.
  sep_apply p1Pre19_22_def d pDeg pHead pCur pAdj
  sep_apply (refGraftP1_split (p := pDeg) (xs := d.deg0) (k := d.NH) hdegL)
  sep_apply (refGraftP1_split (p := pHead) (xs := d.head0) (k := d.NH + 1) hheadL)
  sep_apply (refGraftP1_split (p := pCur) (xs := d.cur0) (k := d.NH) hcurL)
  have hdT : (d.deg0.take d.NH).length = d.NH := by rw [List.length_take]; wr_omega
  have hhT : (d.head0.take (d.NH + 1)).length = d.NH + 1 := by rw [List.length_take]; wr_omega
  have hcT : (d.cur0.take d.NH).length = d.NH := by rw [List.length_take]; wr_omega
  have hMx : d.rHx2.1 ≤ d.rHx2.2.2.1.length := by rw [hX3]; wr_omega
  have hMy : d.rHx2.1 ≤ d.rHx2.2.2.2.length := by rw [hX4]; wr_omega
  have hMa : d.rHx2.1 ≤ d.adj0.length := by wr_omega
  have hMu : ∀ e < d.rHx2.1, d.rHx2.2.2.1.getD e 0 < d.NH := fun e he => (hhxN e he).1
  have hwR : d.NH + d.rHx2.2.2.1.length + d.rHx2.2.2.2.length + d.adj0.length + d.rHx2.1 +
      64 < 2 ^ ws := by rw [hX3, hX4, hNH]; wr_omega
  sep_step from ((⟨d.NH, d.rHx2.1, d.rHx2.2.2.1, d.rHx2.2.2.2, d.deg0.take d.NH,
    d.head0.take (d.NH + 1), d.cur0.take d.NH, d.adj0⟩ : RefGraftBuildCSRIn))
  rw [show refGraftBuildCSRModel d.NH d.rHx2.1 d.rHx2.2.2.1 d.rHx2.2.2.2
    (d.head0.take (d.NH + 1)) (d.cur0.take d.NH) d.adj0 = d.rCsr from rfl]
  have hdegF : degF.length = d.NH := by assumption
  have hcurF : curF.length = d.NH := by assumption
  -- Step 7: the components of `H`.
  sep_apply p1Pre23_27_def d pCompId pIsUnb pBlkOf pBfsQ pRes
  sep_apply (refGraftP1_split (p := pCompId) (xs := d.comp0) (k := d.NH) hcompL)
  sep_apply (refGraftP1_split (p := pIsUnb) (xs := d.isUnb0) (k := d.NH) hisUL)
  sep_apply (refGraftP1_split (p := pBlkOf) (xs := d.blkOf0) (k := d.NH) hblkOfL)
  have hcoT : (d.comp0.take d.NH).length = d.rIds.1 + d.nBlk := by
    rw [List.length_take]; wr_omega
  have hiuT : (d.isUnb0.take d.NH).length = d.rIds.1 + d.nBlk := by
    rw [List.length_take]; wr_omega
  have hboT : (d.blkOf0.take d.NH).length = d.rIds.1 + d.nBlk := by
    rw [List.length_take]; wr_omega
  have hC1' : d.rCsr.1.length = d.rIds.1 + d.nBlk + 1 := hC1
  have hqB : d.rIds.1 + d.nBlk ≤ d.bfsQ0.length := hbfsQL
  have hwQ : d.rCsr.2.length + (d.rIds.1 + d.nBlk) + d.bfsQ0.length + 64 < 2 ^ ws := by
    rw [hC2]; wr_omega
  sep_step from ((⟨d.rIds.1, d.nBlk, d.rCsr.1, d.rCsr.2, d.comp0.take d.NH, d.isUnb0.take d.NH,
    d.blkOf0.take d.NH, d.bfsQ0⟩ : RefGraftBfsCompsIn))
  rw [show refGraftBfsCompsModel d.rIds.1 d.nBlk d.rCsr.1 d.rCsr.2 (d.isUnb0.take d.NH)
    (d.blkOf0.take d.NH) d.bfsQ0 = d.rBfs from rfl] at hnC ⊢
  subst hnC
  -- Fold atoms 1..26 into `p1Post1_26` BEFORE the 3 `pRes` stores (so they run on 2 atoms!).
  sep_apply (Assn.list_le_block (a := pHxU) (l := d.rHx2.2.2.1) hX3)
  sep_apply (Assn.list_le_block (a := pHxV) (l := d.rHx2.2.2.2) hX4)
  sep_apply (refGraftP1_join_le_block (p := pDeg) (l := degF) (r := d.deg0.drop d.NH) hdegF
    (by rw [List.length_drop]; wr_omega))
  sep_apply (refGraftP1_join_le_block (p := pHead) (l := d.rCsr.1)
    (r := d.head0.drop (d.NH + 1)) hC1 (by rw [List.length_drop]; wr_omega))
  sep_apply (refGraftP1_join_le_block (p := pCur) (l := curF) (r := d.cur0.drop d.NH) hcurF
    (by rw [List.length_drop]; wr_omega))
  sep_apply (Assn.list_le_block (a := pAdj) (l := d.rCsr.2) hC2)
  sep_apply (refGraftP1_list_join (p := pCompId) (l := d.rBfs.2.1) (r := d.comp0.drop d.NH) hB1)
  sep_apply (refGraftP1_list_join (p := pIsUnb) (l := d.rBfs.2.2.1) (r := d.isUnb0.drop d.NH)
    hB2)
  sep_apply (refGraftP1_list_join (p := pBlkOf) (l := d.rBfs.2.2.2.1)
    (r := d.blkOf0.drop d.NH) hB3)
  sep_apply (Assn.list_le_block (a := pBfsQ) (l := d.rBfs.2.2.2.2) hB4)
  sep_apply (p1Post16_26_def d pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ).symm
  -- Steps 8–10: the three counts (3 atoms!).
  sep_apply (show Assn.list pRes d.res0 = Assn.list pRes [d.res0.getD 0 0, d.res0.getD 1 0,
    d.res0.getD 2 0] from congrArg _ (refGraftP1_list_three hresL))
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list pRes ((([d.res0.getD 0 0, d.res0.getD 1 0, d.res0.getD 2 0].set 0
      d.nTot).set 1 d.rIds.1).set 2 d.rG.1) = Assn.list pRes [d.nTot, d.rIds.1, d.rG.1] from rfl)
  sep_apply p1_post_pack d pLeft pRight pPar pBagLen pBag pEdges pInF pInX pMapV pInBlk pBlk
    pQ pVOf pEU pEV pHxU pHxV pTmp pDeg pHead pCur pAdj pCompId pIsUnb pBlkOf pBfsQ pRes
  rw [hQpost.1]; clear hQpost
  sep_step -- return nC
  -- The cost: `refGraftPhase1_cost_le`.
  have hC4' : d.rCsr.1.getD (d.rIds.1 + d.nBlk) 0 = d.rHx2.1 := hC4
  rw [hT, hTB, hC4', hNH]
  have hcost := refGraftPhase1_cost_le (Ka := Ka) (Kc := Kc) (Ke := Ke) (Kb := Kb) (Kr := Kr)
    (Kq := Kq) hI1 hG1 (show d.rHx2.1 ≤ 2 * (d.nTot * (d.B * d.B)) + 2 * (d.nBlk * d.B) by wr_omega)
  unfold refGraftPhase1Cost
  wr_omega

end RefGraftPhase1

end MinorDecomp.Dyn
