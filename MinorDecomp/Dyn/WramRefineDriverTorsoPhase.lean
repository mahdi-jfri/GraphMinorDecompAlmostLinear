module

public import MinorDecomp.Dyn.WramRefineDriverTDKeep
public import MinorDecomp.Dyn.WramRefineDriverLookup
public import MinorDecomp.Dyn.WramRefineTorso

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Steps 2 and 3 of `refRefine`: the torso, its shallow decomposition and its lookup data

After the closure stage (`refClosurePhase`), the refinement driver holds the closure `X` with its
marks and the chosen pieces `λ(a)`. This phase does three things in one scratch area at `hp`:

* it writes the torso of `X` as a graph `G` on `range |X|` (`refExtractTorso`), at `hp`;
* it builds a shallow binary tree decomposition `D_s` of `G` (`refShallowStage`, in the form
  `refShallowStage_keep` that gives back all of its space), with its 9-word header at `pOutHdr`;
* it builds the lookup data of `D_s` (`refLookupStage`) right after the end `hpEnd` of `D_s`.

The sizes of the parts depend on `G` and `D_s`, which the program finds. So the scratch area has
a size `refTorsoPhaseWords M w |X| capRaw` that bounds them through the bound `capRaw` on the raw
edges of `G` and the bound `M` on the coefficients of the lean algorithm.

The phase is stated for any input of `refExtractTorso` (`RefExtractTorsoIn`). The treewidth fact
that the shallow stage needs is a hypothesis of the pre, for every graph with the adjacency of the
torso (`RefTorsoAdj`). The driver proves it with `refTorso_not_treewidthGt`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section RefTorsoPhaseSizes

/-- The lean budget `M (n + 1) + M (m + 1)` for `nX` vertices and at most `capRaw` edges. -/
def refTorsoBud (M nX capRaw : ℕ) : ℕ :=
  M * (nX + 1) + M * (capRaw + 1)

/-- The space of `refShallowStage` as a function of the lean budget `b` (`refShallowSpace_eq`). -/
def refShallowWordsB (w b : ℕ) : ℕ :=
  8 + (8 + (b + 3 * b * (3 * w + 3 + 4) + 8) + (12 * b + 16)) +
    (2 * b * (14 + 7 * (3 * w + 3)) + 6 * (3 * w + 3) + 32)

/-- The scratch of `refExtractTorso`: two raw edge arrays, the counts, the heads, the buffer and
the seen marks. -/
def refTorsoScrWords (nX capRaw : ℕ) : ℕ :=
  3 * capRaw + 3 * nX + 1

/-- The lookup data of `D_s`: two orders and the depths (`cap` words each), the top nodes (`nX`
words) and the edge matrices (`cap (9w + 9)²` words), for `cap ≤ 4 b`. -/
def refTorsoLookupWords (w nX b : ℕ) : ℕ :=
  3 * (4 * b) + nX + 4 * b * ((9 * w + 9) * (9 * w + 9))

/-- The scratch of the torso phase: the graph `G`, the scratch of `refExtractTorso`, the space of
the shallow stage, and the lookup data. -/
def refTorsoPhaseWords (M w nX capRaw : ℕ) : ℕ :=
  (2 + 2 * capRaw) + refTorsoScrWords nX capRaw + refShallowWordsB w (refTorsoBud M nX capRaw) +
    refTorsoLookupWords w nX (refTorsoBud M nX capRaw)

/-- The space of `refShallowStage` in terms of the lean budget. -/
lemma refShallowSpace_eq_wordsB (M w : ℕ) (G : Graph) :
    refShallowSpace M w G = refShallowWordsB w (leanBudget M M G) := by
  rw [refShallowSpace_eq]
  rfl

/-- The space grows with the budget. -/
lemma refShallowWordsB_mono {w a b : ℕ} (h : a ≤ b) :
    refShallowWordsB w a ≤ refShallowWordsB w b := by
  unfold refShallowWordsB
  have h1 := Nat.mul_le_mul_right (3 * w + 3 + 4) (Nat.mul_le_mul_left 3 h)
  have h2 := Nat.mul_le_mul_right (14 + 7 * (3 * w + 3)) (Nat.mul_le_mul_left 2 h)
  wr_omega

/-- The space holds `(b + 1) (3w + 4)`, the cost of the lean call. -/
lemma refShallowWordsB_ge (w b : ℕ) :
    (b + 1) * (3 * w + 4) ≤ refShallowWordsB w b ∧ 9 * w + 9 ≤ refShallowWordsB w b ∧
      b * (9 * w + 9) ≤ refShallowWordsB w b := by
  unfold refShallowWordsB
  refine ⟨by wr_nlinarith, by wr_omega, by wr_nlinarith⟩

end RefTorsoPhaseSizes

section RefTorsoPhase

/-- The adjacency of the torso graph that `refExtractTorso` returns. -/
def RefTorsoAdj (t : RefExtractTorsoIn) (a b : ℕ) : Prop :=
  a < t.xToV.length ∧ b < t.xToV.length ∧
    ∃ i < t.base.order.length,
      s(t.xToV.getD a 0, t.xToV.getD b 0) ∈ (t.base.nodeGraph (t.base.order.getD i 0)).edges

/-- The torso phase of `refRefine`. The scratch at `hp` holds, in this order: the graph `G` of the
torso (`2 + 2 capRaw` words), the scratch of `refExtractTorso`, the space of the shallow stage
(from `hs`), and the lookup data, which starts at the end `hpEnd` of `D_s`. Returns `hpEnd`. -/
wram_def refTorsoPhase (torsoP shallowP lookupP : ℕ)
    (pOrder, ordLen, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx, nX, pVToX, capRaw,
     B, Mv, E, S_cl, w, M, hp, pOutHdr) {
  pRawA := hp + 2 * capRaw + 2
  pRawB := pRawA + capRaw
  pCnt := pRawB + capRaw
  pHead := pCnt + nX
  pBuf := pHead + nX + 1
  pSeen := pBuf + capRaw
  hs := pSeen + nX
  mG := torsoP(pOrder, ordLen, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx, nX, pVToX,
    pRawA, pRawB, pCnt, pHead, pBuf, pSeen, hp, B, Mv, E, S_cl)
  lenG := 2 * mG + 2
  hpEnd := shallowP(w, M, hp, lenG, hs, pOutHdr)
  cap := mem[pOutHdr + 2]
  bs := 9 * w + 9
  pBotOrd := hpEnd + cap
  pDep := pBotOrd + cap
  pTop := pDep + cap
  pLE := pTop + nX
  _l := lookupP(pOutHdr, bs, hp, hpEnd, pBotOrd, pDep, pTop, pLE)
  return hpEnd
}

/-- Input of `refTorsoPhase`: the input of `refExtractTorso`, the width `w` of the shallow stage
and the bound `M` on the lean coefficients. -/
structure RefTorsoPhaseIn where
  t : RefExtractTorsoIn
  w : ℕ
  M : ℕ

/-- The start of the shallow space in the scratch of the torso phase. -/
def refTorsoHs (hp nX capRaw : ℕ) : ℕ :=
  hp + (2 + 2 * capRaw) + refTorsoScrWords nX capRaw

/-- **Specification of `refTorsoPhase`.**

* Pre: the input of `refExtractTorso` is valid (`Pre`, the marks of `X`, the graphs of the order
  inside `X`), `M` bounds the lean coefficients, and every graph on `range |X|` with the
  adjacency of the torso has treewidth at most `w`. The memory is the read-only arrays of
  `refExtractTorso`, the scratch at `hp` and the header block at `pOutHdr`.
* Post: the torso `G` at `hp`, the shallow decomposition `D_s` (`RefShallowTD`) in the arrays at
  `pOutPar` with its header at `pOutHdr`, and the lookup data of `D_s` after its end `hpEnd`
  (the return value), valid with `TdEdgeLookupOk` for every pair of vertices. The rest of the
  scratch comes back as blocks. -/
noncomputable def refTorsoPhaseSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec RefTorsoPhaseIn where
  pre := fun d args =>
    ⨆ (pOrder : ℕ) (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pClState : ℕ)
      (pLamIdx : ℕ) (pVToX : ℕ) (hp : ℕ) (pOutHdr : ℕ),
      ⌜args = [pOrder, d.t.base.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          d.t.xToV.length, pVToX, d.t.base.capRaw, d.t.base.ell + 1,
          clMaxVerts d.t.base.c d.t.base.ell, clEntryWords d.t.base.c d.t.base.ell,
          clStateRowWords d.t.base.c d.t.base.ell, d.w, d.M, hp, pOutHdr] ∧
        d.t.base.Pre ws ∧
        MarkSetRep d.t.base.n d.t.inX d.t.xToV d.t.base.vToX d.t.X ∧
        (∀ i < d.t.base.order.length,
          let u := d.t.base.order.getD i 0
          (d.t.base.nodeGraph u).IsCanonical ∧ (d.t.base.nodeGraph u).verts ⊆ d.t.X) ∧
        1 ≤ d.M ∧ C (d.w + 2) ≤ d.M ∧ C' ≤ d.M ∧
        (∀ G : Graph, G.n = d.t.xToV.length → G.IsSimple →
          (∀ a b, G.adj.Adj a b ↔ RefTorsoAdj d.t a b) → ¬ G.TreewidthGt d.w) ∧
        pOutHdr + 9 < 2 ^ ws ∧
        hp + 2 * refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw + 512 < 2 ^ ws⌝ *
      Assn.list pOrder d.t.base.order *
      Assn.list pIsApp d.t.base.isApp *
      Assn.list pBagLen d.t.base.blList *
      Assn.list pBag d.t.base.bagFlat *
      Assn.list pEdges d.t.base.edgesFlat *
      Assn.list pClState d.t.base.clStateFlat *
      Assn.list pLamIdx d.t.base.lamIdx *
      Assn.list pVToX d.t.base.vToX *
      Assn.block hp (refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw) *
      Assn.block pOutHdr 9
  post := fun d args hpEnd =>
    ⨆ (pOrder : ℕ) (pIsApp : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pClState : ℕ)
      (pLamIdx : ℕ) (pVToX : ℕ) (hp : ℕ) (pOutHdr : ℕ) (G : Graph) (K : ℕ) (rootOut : ℕ)
      (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ) (out : RcOutTD) (topList : List ℕ)
      (depList : List ℕ) (edgesFlat : List ℕ),
      let nX := d.t.xToV.length
      let bs := 9 * d.w + 9
      let hs := refTorsoHs hp nX d.t.base.capRaw
      let pLE := hpEnd + capOut + capOut + capOut + nX
      ⌜args = [pOrder, d.t.base.order.length, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx,
          d.t.xToV.length, pVToX, d.t.base.capRaw, d.t.base.ell + 1,
          clMaxVerts d.t.base.c d.t.base.ell, clEntryWords d.t.base.c d.t.base.ell,
          clStateRowWords d.t.base.c d.t.base.ell, d.w, d.M, hp, pOutHdr] ∧
        G.n = nX ∧ G.m ≤ d.t.base.capRaw ∧ G.IsSimple ∧
        (∀ a b, G.adj.Adj a b ↔ RefTorsoAdj d.t a b) ∧
        1 ≤ K ∧ K ≤ leanBudget (C (d.w + 2)) C' G ∧
        1 ≤ ms ∧ ms ≤ capOut ∧ capOut ≤ 4 * K ∧
        out.outPar.getD rootOut capOut = capOut ∧
        hs ≤ pOutPar ∧ pOutPar + 4 * capOut + capOut * bs ≤ hpEnd ∧
        hpEnd ≤ hs + refShallowSpace d.M d.w G ∧
        pLE + capOut * (bs * bs) ≤
          hp + refTorsoPhaseWords d.M d.w nX d.t.base.capRaw ∧
        RefShallowTD d.w G K rootOut ms capOut out ∧
        RefLookupTdValid ws ⟨capOut, bs, G.n, topList, depList, out.outBL, out.outBag,
          edgesFlat, G.adj⟩ ∧
        ∀ u < G.n, ∀ v < G.n, TdEdgeLookupOk capOut bs G.n topList depList out.outBL
          out.outBag edgesFlat G.adj u v⌝ *
      Assn.list pOrder d.t.base.order *
      Assn.list pIsApp d.t.base.isApp *
      Assn.list pBagLen d.t.base.blList *
      Assn.list pBag d.t.base.bagFlat *
      Assn.list pEdges d.t.base.edgesFlat *
      Assn.list pClState d.t.base.clStateFlat *
      Assn.list pLamIdx d.t.base.lamIdx *
      Assn.list pVToX d.t.base.vToX *
      Assn.list hp G.encode *
      Assn.block (hp + 2 + 2 * G.m) (2 * (d.t.base.capRaw - G.m)) *
      Assn.block (hp + (2 + 2 * d.t.base.capRaw)) (refTorsoScrWords nX d.t.base.capRaw) *
      Assn.block hs (pOutPar - hs) *
      rcOutArraysAssn pOutPar capOut out *
      Assn.block (pOutPar + 4 * capOut + capOut * bs)
        (hpEnd - (pOutPar + 4 * capOut + capOut * bs)) *
      Assn.block hpEnd capOut * Assn.block (hpEnd + capOut) capOut *
      Assn.list (hpEnd + capOut + capOut) depList *
      Assn.list (hpEnd + capOut + capOut + capOut) topList *
      Assn.list pLE edgesFlat *
      Assn.block (pLE + capOut * (bs * bs))
        (hp + refTorsoPhaseWords d.M d.w nX d.t.base.capRaw - (pLE + capOut * (bs * bs))) *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd]

/-! ## Helpers for the memory and the sizes -/

/-- The words of a graph: `n`, `m` and two words per edge. -/
lemma refGraph_encode_length (G : Graph) : G.encode.length = 2 * G.m + 2 := by
  simp [Graph.encode, encPairs, Graph.m]
  wr_omega

/-- Two blocks, one right after the other, make one block. -/
lemma refBlock_cat {a b n k : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b k = Assn.block a (n + k) := by
  rw [h, ← Assn.block_add]

/-- A block splits at any size up to its own. -/
lemma refBlock_split_le {a n m : ℕ} (h : n ≤ m) :
    Assn.block a m = Assn.block a n * Assn.block (a + n) (m - n) := by
  rw [← Assn.block_add, Nat.add_sub_cancel' h]

/-- The scratch of `refExtractTorso` splits into its six arrays. -/
lemma refTorsoScr_split {hp pRawA pRawB pCnt pHead pBuf pSeen nX capRaw : ℕ}
    (h1 : pRawA = hp + 2 * capRaw + 2) (h2 : pRawB = pRawA + capRaw)
    (h3 : pCnt = pRawB + capRaw) (h4 : pHead = pCnt + nX) (h5 : pBuf = pHead + nX + 1)
    (h6 : pSeen = pBuf + capRaw) :
    Assn.block pRawA capRaw * Assn.block pRawB capRaw * Assn.block pCnt nX *
        Assn.block pHead (nX + 1) * Assn.block pBuf capRaw * Assn.block pSeen nX =
      Assn.block (hp + (2 + 2 * capRaw)) (refTorsoScrWords nX capRaw) := by
  rw [refBlock_cat (a := pRawA) (b := pRawB) (n := capRaw) (k := capRaw) h2,
    refBlock_cat (a := pRawA) (b := pCnt) (n := capRaw + capRaw) (k := nX) (by wr_omega),
    refBlock_cat (a := pRawA) (b := pHead) (n := capRaw + capRaw + nX) (k := nX + 1) (by wr_omega),
    refBlock_cat (a := pRawA) (b := pBuf) (n := capRaw + capRaw + nX + (nX + 1)) (k := capRaw)
      (by wr_omega),
    refBlock_cat (a := pRawA) (b := pSeen) (n := capRaw + capRaw + nX + (nX + 1) + capRaw)
      (k := nX) (by wr_omega)]
  unfold refTorsoScrWords
  congr 1 <;> wr_omega

/-- The scratch of the torso phase splits into the graph, the six arrays of `refExtractTorso`,
the shallow space `S` and the lookup space `L`. -/
lemma refTorsoPhase_split {hp pRawA pRawB pCnt pHead pBuf pSeen hs nX capRaw S L : ℕ}
    (h1 : pRawA = hp + 2 * capRaw + 2) (h2 : pRawB = pRawA + capRaw)
    (h3 : pCnt = pRawB + capRaw) (h4 : pHead = pCnt + nX) (h5 : pBuf = pHead + nX + 1)
    (h6 : pSeen = pBuf + capRaw) (h7 : hs = pSeen + nX) :
    Assn.block hp ((2 + 2 * capRaw) + refTorsoScrWords nX capRaw + S + L) =
      Assn.block hp (2 + 2 * capRaw) * Assn.block pRawA capRaw * Assn.block pRawB capRaw *
      Assn.block pCnt nX * Assn.block pHead (nX + 1) * Assn.block pBuf capRaw *
      Assn.block pSeen nX * Assn.block hs S * Assn.block (hs + S) L := by
  rw [refBlock_cat (a := hp) (b := pRawA) (n := 2 + 2 * capRaw) (k := capRaw) (by wr_omega),
    refBlock_cat (a := hp) (b := pRawB) (n := 2 + 2 * capRaw + capRaw) (k := capRaw) (by wr_omega),
    refBlock_cat (a := hp) (b := pCnt) (n := 2 + 2 * capRaw + capRaw + capRaw) (k := nX)
      (by wr_omega),
    refBlock_cat (a := hp) (b := pHead) (n := 2 + 2 * capRaw + capRaw + capRaw + nX)
      (k := nX + 1) (by wr_omega),
    refBlock_cat (a := hp) (b := pBuf) (n := 2 + 2 * capRaw + capRaw + capRaw + nX + (nX + 1))
      (k := capRaw) (by wr_omega),
    refBlock_cat (a := hp) (b := pSeen)
      (n := 2 + 2 * capRaw + capRaw + capRaw + nX + (nX + 1) + capRaw) (k := nX) (by wr_omega),
    refBlock_cat (a := hp) (b := hs)
      (n := 2 + 2 * capRaw + capRaw + capRaw + nX + (nX + 1) + capRaw + nX) (k := S) (by wr_omega),
    refBlock_cat (a := hp) (b := hs + S)
      (n := 2 + 2 * capRaw + capRaw + capRaw + nX + (nX + 1) + capRaw + nX + S) (k := L)
      (by wr_omega)]
  unfold refTorsoScrWords
  congr 1
  wr_omega

/-- The space after the end `e` of `D_s` splits into the lookup arrays and a rest. -/
lemma refLookup_split {e c nX bb R : ℕ} (h : c + c + c + nX + c * bb ≤ R) :
    Assn.block e R =
      Assn.block e c * Assn.block (e + c) c * Assn.block (e + c + c) c *
      Assn.block (e + c + c + c) nX * Assn.block (e + c + c + c + nX) (c * bb) *
      Assn.block (e + c + c + c + nX + c * bb) (R - (c + c + c + nX + c * bb)) := by
  rw [refBlock_cat (a := e) (b := e + c) (n := c) (k := c) rfl,
    refBlock_cat (a := e) (b := e + c + c) (n := c + c) (k := c) (by wr_omega),
    refBlock_cat (a := e) (b := e + c + c + c) (n := c + c + c) (k := nX) (by wr_omega),
    refBlock_cat (a := e) (b := e + c + c + c + nX) (n := c + c + c + nX) (k := c * bb)
      (by wr_omega),
    refBlock_cat (a := e) (b := e + c + c + c + nX + c * bb) (n := c + c + c + nX + c * bb)
      (k := R - (c + c + c + nX + c * bb)) (by wr_omega)]
  congr 1
  wr_omega

/-- The sizes of the torso phase: the lean budget, the shallow space, the capacity of `D_s`, and
the costs and word bounds of the shallow and lookup calls, all bounded through
`refTorsoPhaseWords`. -/
lemma refTorsoPhase_bounds {M w nX capRaw : ℕ} {G : Graph} {C : ℕ → ℕ} {C' K ms capOut : ℕ}
    (hM1 : 1 ≤ M) (hCM : C (w + 2) ≤ M) (hC'M : C' ≤ M) (hGn : G.n = nX) (hGm : G.m ≤ capRaw)
    (hK : K ≤ leanBudget (C (w + 2)) C' G) (hms : ms ≤ capOut) (hcap : capOut ≤ 4 * K) :
    refShallowSpace M w G ≤ refShallowWordsB w (refTorsoBud M nX capRaw) ∧
    capOut ≤ 4 * refTorsoBud M nX capRaw ∧
    capOut * ((9 * w + 9) * (9 * w + 9)) ≤
      4 * refTorsoBud M nX capRaw * ((9 * w + 9) * (9 * w + 9)) ∧
    refShallowSpace M w G + (leanBudget (C (w + 2)) C' G + 1) * (3 * w + 4) + 1 ≤
      2 * refTorsoPhaseWords M w nX capRaw + 1 ∧
    (ms + capOut) * ((9 * w + 9) * (9 * w + 9) + 1) + G.m * ((9 * w + 9) + 1) + 1 ≤
      4 * refTorsoPhaseWords M w nX capRaw + 1 ∧
    capOut * ((9 * w + 9) * (9 * w + 9)) + capOut * (9 * w + 9) + 2 * capOut + G.n + 2 * G.m +
      (9 * w + 9) + 64 ≤ 2 * refTorsoPhaseWords M w nX capRaw + 64 := by
  have hlb : leanBudget (C (w + 2)) C' G ≤ refTorsoBud M nX capRaw := by
    unfold leanBudget refTorsoBud
    rw [hGn]
    exact Nat.add_le_add (Nat.mul_le_mul hCM le_rfl) (Nat.mul_le_mul hC'M (by wr_omega))
  have hlbM : leanBudget M M G ≤ refTorsoBud M nX capRaw := by
    unfold leanBudget refTorsoBud
    rw [hGn]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul le_rfl (by wr_omega))
  wr_set b := refTorsoBud M nX capRaw with hb
  wr_set bs := 9 * w + 9 with hbs
  have hsp : refShallowSpace M w G ≤ refShallowWordsB w b := by
    rw [refShallowSpace_eq_wordsB]; exact refShallowWordsB_mono hlbM
  have hcapB : capOut ≤ 4 * b := by wr_omega
  have hcapbb : capOut * (bs * bs) ≤ 4 * b * (bs * bs) := Nat.mul_le_mul_right _ hcapB
  obtain ⟨hS1, hS2, hS3⟩ := refShallowWordsB_ge w b
  have hP : refTorsoPhaseWords M w nX capRaw =
      (2 + 2 * capRaw) + (3 * capRaw + 3 * nX + 1) + refShallowWordsB w b +
        (3 * (4 * b) + nX + 4 * b * (bs * bs)) := rfl
  have hb1 : capRaw + 1 ≤ b := by
    have h1 : capRaw + 1 ≤ M * (capRaw + 1) := Nat.le_mul_of_pos_left _ hM1
    have h2 : b = M * (nX + 1) + M * (capRaw + 1) := rfl
    wr_omega
  have hlbS : (leanBudget (C (w + 2)) C' G + 1) * (3 * w + 4) ≤ (b + 1) * (3 * w + 4) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hbs1 : 1 ≤ bs := by wr_omega
  have hcbs : capOut * bs ≤ capOut * (bs * bs) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hbs1)
  have hmsbb : (ms + capOut) * (bs * bs + 1) ≤ 8 * b * (bs * bs) + 8 * b := by
    have h1 : ms + capOut ≤ 8 * b := by wr_omega
    calc (ms + capOut) * (bs * bs + 1) ≤ 8 * b * (bs * bs + 1) := Nat.mul_le_mul_right _ h1
      _ = 8 * b * (bs * bs) + 8 * b := by ring
  have hmbs : G.m * (bs + 1) ≤ b * bs + capRaw := by
    have h1 : G.m * (bs + 1) ≤ capRaw * (bs + 1) := Nat.mul_le_mul_right _ hGm
    have h2 : capRaw * bs ≤ b * bs := Nat.mul_le_mul_right _ (by wr_omega)
    have h3 : capRaw * (bs + 1) = capRaw * bs + capRaw := by ring
    wr_omega
  have hb4 : 4 * b * (bs * bs) = 4 * (b * (bs * bs)) := by ring
  have hb8 : 8 * b * (bs * bs) = 8 * (b * (bs * bs)) := by ring
  have hbsS : b * bs ≤ refShallowWordsB w b := by rw [hbs]; exact hS3
  have hbsb : bs ≤ b * bs := Nat.le_mul_of_pos_left _ (by wr_omega)
  refine ⟨hsp, hcapB, hcapbb, by wr_omega, by wr_omega, by wr_omega⟩

/-! ## The proof -/

private lemma tp_se_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, (Q' = Q ∧ True) → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q :=
  h Q ⟨rfl, trivial⟩

private lemma tp_se_hide_Hs {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ H : Assn, (H = Hs.prod ∧ True) → SE w p names l c [H] s Q) :
    SE w p names l c Hs s Q := by
  have := h Hs.prod ⟨rfl, trivial⟩
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one] using this

private lemma tp_se_unhide_Hs {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {H : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hEq : H = Hs.prod ∧ True) (h : SE w p names l c Hs s Q) :
    SE w p names l c [H] s Q := by
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one, hEq.1] using h

/-- `refTorsoPhase` meets `refTorsoPhaseSpec`, with the costs of its three calls. -/
theorem refTorsoPhase_meets {ws : ℕ} {prog : Program} {f torsoP shallowP lookupP : ℕ}
    {C : ℕ → ℕ} {C' Kt Ks Kl : ℕ}
    (hf : prog.procs[f]? = some (refTorsoPhase torsoP shallowP lookupP))
    (htorso : Meets ws prog torsoP ((refExtractTorsoSpec ws).withCost fun d _ =>
      Kt * (d.base.order.length *
        (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) +
        d.xToV.length + d.base.capRaw + 1)))
    (hshallow : Meets ws prog shallowP ((refShallowStageKeepSpec ws C C').withCost fun d _ =>
      Ks * (refShallowSpace d.M d.w d.G + (leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4) +
        1)))
    (hlookup : Meets ws prog lookupP ((refLookupStageSpec ws).withCost fun d _ =>
      Kl * ((d.ms + d.cap) * (d.B * d.B + 1) + d.G.m * (d.B + 1) + 1))) :
    Meets ws prog f ((refTorsoPhaseSpec ws C C').withCost fun d _ =>
      Kt * (d.t.base.order.length *
        (clMaxVerts d.t.base.c d.t.base.ell * clMaxVerts d.t.base.c d.t.base.ell + 1) +
        d.t.xToV.length + d.t.base.capRaw + 1) +
      Ks * (2 * refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw + 1) +
      Kl * (4 * refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw + 1) + 150) := by
  sep_enter d with hbase hmark hcan hM1 hCM hC'M htw hwH hws
  have hP : refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw =
      (2 + 2 * d.t.base.capRaw) + refTorsoScrWords d.t.xToV.length d.t.base.capRaw +
        refShallowWordsB d.w (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) +
        refTorsoLookupWords d.w d.t.xToV.length (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) :=
    rfl
  have hScr : refTorsoScrWords d.t.xToV.length d.t.base.capRaw =
      3 * d.t.base.capRaw + 3 * d.t.xToV.length + 1 := rfl
  have hSB3 := (refShallowWordsB_ge d.w (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw)).2.1
  apply tp_se_hide_Q; intro Qpost hQpost
  apply tp_se_hide_Hs; intro Hpre hHpre
  sep_step -- pRawA
  sep_step -- pRawB
  sep_step -- pCnt
  sep_step -- pHead
  sep_step -- pBuf
  sep_step -- pSeen
  sep_step -- hs
  apply tp_se_unhide_Hs hHpre; clear hHpre
  sep_apply (show Assn.block hp (refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw) = _
    from refTorsoPhase_split hpRawA hpRawB hpCnt hpHead hpBuf hpSeen hhs)
  have hw1 : d.t.xToV.length + 3 * d.t.base.capRaw + 32 < 2 ^ ws := by wr_omega
  have hw2 : pRawA + d.t.base.capRaw ≤ 2 ^ ws := by wr_omega
  have hw3 : pRawB + d.t.base.capRaw ≤ 2 ^ ws := by wr_omega
  have hw4 : hp + 2 + 2 * d.t.base.capRaw < 2 ^ ws := by wr_omega
  sep_step from d.t with hGn hGm hsimp hadj
  sep_step -- lenG
  have hlenE : G.encode.length = lenG := by rw [hlenG, refGraph_encode_length]
  have hlbM : leanBudget d.M d.M G ≤ refTorsoBud d.M d.t.xToV.length d.t.base.capRaw := by
    unfold leanBudget refTorsoBud
    rw [hGn]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul le_rfl (by wr_omega))
  have hspace : refShallowSpace d.M d.w G ≤
      refShallowWordsB d.w (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) := by
    rw [refShallowSpace_eq_wordsB]
    exact refShallowWordsB_mono hlbM
  sep_apply (refBlock_split_le (a := hs) hspace)
  have htwG := htw G hGn hsimp hadj
  have hb1 : hp + G.encode.length < 2 ^ ws := by rw [refGraph_encode_length]; wr_omega
  have hb2 : hs + refShallowSpace d.M d.w G + 256 < 2 ^ ws := by wr_omega
  have hb3 : refShallowSpace d.M d.w G + 3 * d.w + 256 < 2 ^ ws := by wr_omega
  sep_step from (⟨d.w, d.M, G⟩ : RefShallowIn) with hlenE' hK1 hKle hms1 hms4 hmsc hcap4 hroot
    hhpo hpoE hEnd1 hEnd2 hTD
  sep_step -- cap
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcap
  subst hcap
  have hw9 : 9 * d.w + 9 < 2 ^ ws := by wr_omega
  apply tp_se_hide_Hs; intro Hmid hHmid
  sep_step -- bs
  subst hbs
  sep_step -- pBotOrd
  sep_step -- pDep
  sep_step -- pTop
  sep_step -- pLE
  subst hpDep hpLE
  apply tp_se_unhide_Hs hHmid; clear hHmid
  obtain ⟨-, hcapB, hcapbb, hcostS, hcostL, hwordL⟩ :=
    refTorsoPhase_bounds hM1 hCM hC'M hGn hGm hKle hmsc hcap4
  have hLWdef : refTorsoLookupWords d.w d.t.xToV.length
      (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) =
      3 * (4 * refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) + d.t.xToV.length +
        4 * refTorsoBud d.M d.t.xToV.length d.t.base.capRaw * ((9 * d.w + 9) * (9 * d.w + 9)) :=
    rfl
  have hspE : hpEnd ≤ hs + refShallowSpace d.M d.w G := by wr_omega
  clear hlenE' hlbM htwG hb1 hb2 hb3 hw1 hw2 hw3 hw4 htw hcan hbase hmark
  generalize hBudE : refTorsoBud d.M d.t.xToV.length d.t.base.capRaw = Bud at *
  generalize hSBE : refShallowWordsB d.w Bud = SB at *
  generalize hLWE : refTorsoLookupWords d.w d.t.xToV.length Bud = LW at *
  generalize hspE' : refShallowSpace d.M d.w G = sp at *
  sep_apply (refBlock_cat (a := hpEnd) (b := hs + sp) (n := hs + sp - hpEnd) (k := SB - sp)
    (by wr_omega))
  sep_apply (refBlock_cat (a := hpEnd) (b := hs + SB) (n := hs + sp - hpEnd + (SB - sp)) (k := LW)
    (by wr_omega))
  sep_apply (refLookup_split (e := hpEnd) (c := cap) (nX := d.t.xToV.length)
    (bb := (9 * d.w + 9) * (9 * d.w + 9)) (R := hs + sp - hpEnd + (SB - sp) + LW) (by wr_omega))
  sep_apply (show Assn.block (hpEnd + cap + cap + cap) d.t.xToV.length =
    Assn.block (hpEnd + cap + cap + cap) G.n by rw [hGn])
  have hTD' := hTD
  obtain ⟨D_out, hD, -, hwid, -, -, hrootE, hflat⟩ := hTD'
  subst hrootE
  sep_apply (show Assn.list pOutHdr [D_out.tree.root.1, ms, cap, pOutPar, pOutPar + cap,
      pOutPar + cap + cap, pOutPar + cap + cap + cap, pOutPar + cap + cap + cap + cap, hpEnd] =
    Assn.list pOutHdr (refShallowHdr D_out.tree.root.1 ms cap pOutPar hpEnd) from rfl)
  have hcard : ∀ x, (D_out.bag x).card ≤ 9 * d.w + 9 := fun x => by have := hwid x; wr_omega
  have hwL : refLookupWords ⟨G, ms, D_out, hD, cap, 9 * d.w + 9, out, pOutPar, hpEnd⟩ < 2 ^ ws := by
    unfold refLookupWords; dsimp only; wr_omega
  have hb4 : hpEnd + cap < 2 ^ ws := by wr_omega
  have hb5 : hpEnd + cap + cap < 2 ^ ws := by wr_omega
  sep_step from (⟨G, ms, D_out, hD, cap, 9 * d.w + 9, out, pOutPar, hpEnd⟩ : RefLookupIn)
    with hvalid hok
  have hsE : hs = refTorsoHs hp d.t.xToV.length d.t.base.capRaw := by
    unfold refTorsoHs; rw [hScr]; wr_omega
  sep_apply (refTorsoScr_split hpRawA hpRawB hpCnt hpHead hpBuf hpSeen)
  sep_apply (show Assn.list pOutHdr (refShallowHdr D_out.tree.root.1 ms cap pOutPar hpEnd) =
    Assn.list pOutHdr [D_out.tree.root.1, ms, cap, pOutPar, pOutPar + cap, pOutPar + cap + cap,
      pOutPar + cap + cap + cap, pOutPar + cap + cap + cap + cap, hpEnd] from rfl)
  have hpLEb : hpEnd + cap + cap + cap + d.t.xToV.length + cap * ((9 * d.w + 9) * (9 * d.w + 9)) ≤
      hp + refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw := by wr_omega
  sep_apply (show Assn.block
      (hpEnd + cap + cap + cap + d.t.xToV.length + cap * ((9 * d.w + 9) * (9 * d.w + 9)))
      (hs + sp - hpEnd + (SB - sp) + LW -
        (cap + cap + cap + d.t.xToV.length + cap * ((9 * d.w + 9) * (9 * d.w + 9)))) =
    Assn.block (hpEnd + cap + cap + cap + d.t.xToV.length + cap * ((9 * d.w + 9) * (9 * d.w + 9)))
      (hp + refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw -
        (hpEnd + cap + cap + cap + d.t.xToV.length + cap * ((9 * d.w + 9) * (9 * d.w + 9)))) from
    congrArg _ (by wr_omega))
  have hEndS : hpEnd ≤ hs + refShallowSpace d.M d.w G := by rw [hspE']; exact hspE
  subst hsE
  have hKs := Nat.mul_le_mul_left Ks hcostS
  have hKl := Nat.mul_le_mul_left Kl hcostL
  rw [hQpost.1]; clear hQpost
  sep_step -- return hpEnd
  sep_exists pOrder, pIsApp, pBagLen, pBag, pEdges, pClState, pLamIdx, pVToX, hp, pOutHdr, G,
    K_orig, D_out.tree.root.1, ms, cap, pOutPar, out, topList, depList, edgesFlat

/-- The cost of the torso phase, up to a constant: the raw edges of the order and the scratch
of the phase. -/
def refTorsoPhaseCost (d : RefTorsoPhaseIn) : ℕ :=
  d.t.base.order.length *
      (clMaxVerts d.t.base.c d.t.base.ell * clMaxVerts d.t.base.c d.t.base.ell + 1) +
    refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw + 1

/-- The cost of `refTorsoPhase` up to a constant, for callees with the given constants `Kt`,
`Ks` and `Kl`. The constant is the same for every word size and program. -/
theorem refTorsoPhase_meetsO (Kt Ks Kl : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f torsoP shallowP lookupP : ℕ} {C : ℕ → ℕ} {C' : ℕ},
      prog.procs[f]? = some (refTorsoPhase torsoP shallowP lookupP) →
      Meets ws prog torsoP ((refExtractTorsoSpec ws).withCost fun d _ =>
        Kt * (d.base.order.length *
          (clMaxVerts d.base.c d.base.ell * clMaxVerts d.base.c d.base.ell + 1) +
          d.xToV.length + d.base.capRaw + 1)) →
      Meets ws prog shallowP ((refShallowStageKeepSpec ws C C').withCost fun d _ =>
        Ks * (refShallowSpace d.M d.w d.G + (leanBudget (C (d.w + 2)) C' d.G + 1) *
          (3 * d.w + 4) + 1)) →
      Meets ws prog lookupP ((refLookupStageSpec ws).withCost fun d _ =>
        Kl * ((d.ms + d.cap) * (d.B * d.B + 1) + d.G.m * (d.B + 1) + 1)) →
      Meets ws prog f ((refTorsoPhaseSpec ws C C').withCost fun d _ =>
        K * refTorsoPhaseCost d) := by
  refine ⟨Kt + 2 * Ks + 4 * Kl + 150, fun hf hKt hKs hKl =>
    (refTorsoPhase_meets hf hKt hKs hKl).withCost_mono fun d _ => ?_⟩
  unfold refTorsoPhaseCost
  wr_set A := d.t.base.order.length *
    (clMaxVerts d.t.base.c d.t.base.ell * clMaxVerts d.t.base.c d.t.base.ell + 1)
  wr_set P := refTorsoPhaseWords d.M d.w d.t.xToV.length d.t.base.capRaw
  have hP : d.t.xToV.length + d.t.base.capRaw ≤ P := by
    have : P = (2 + 2 * d.t.base.capRaw) + refTorsoScrWords d.t.xToV.length d.t.base.capRaw +
      refShallowWordsB d.w (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) +
      refTorsoLookupWords d.w d.t.xToV.length (refTorsoBud d.M d.t.xToV.length d.t.base.capRaw) :=
      rfl
    unfold refTorsoScrWords at this
    wr_omega
  have h1 : Kt * (A + d.t.xToV.length + d.t.base.capRaw + 1) ≤ Kt * (A + P + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Ks * (2 * P + 1) ≤ 2 * Ks * (A + P + 1) := by wr_nlinarith
  have h3 : Kl * (4 * P + 1) ≤ 4 * Kl * (A + P + 1) := by wr_nlinarith
  have h4 : 150 ≤ 150 * (A + P + 1) := by wr_nlinarith
  have hR : (Kt + 2 * Ks + 4 * Kl + 150) * (A + P + 1) = Kt * (A + P + 1) + 2 * Ks * (A + P + 1) +
      4 * Kl * (A + P + 1) + 150 * (A + P + 1) := by ring
  wr_omega

end RefTorsoPhase

end MinorDecomp.Dyn
