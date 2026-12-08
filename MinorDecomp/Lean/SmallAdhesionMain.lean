module

public import MinorDecomp.Lean.SmallAdhesionLoop
public import MinorDecomp.Lean.SmallAdhesionBfs
import MinorDecomp.Lean.SmallAdhesionCost
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.6 as a program

**Korhonen, Main Lemma 4.6** (`the:highlevel:decreaseadhesion`):

> There is an algorithm that, given a superbranch decomposition `𝒯` of a hypergraph `G`, and an
> integer `k ≥ 1` so that the internal separations of `𝒯` are mixed-`k`-well-linked, the torsos
> of `𝒯` are `k`-tangle-unbreakable, and `adhsize(𝒯) ≤ 2k`, in time `O(k · ‖G‖)` outputs a
> superbranch decomposition `𝒯'` of `G` so that the internal separations of `𝒯'` have order
> `< k` and are doubly well-linked, and the torsos of `𝒯'` are `k`-tangle-unbreakable.

`saMain` lists the nodes from the root down (`saBfs`), and then runs the contraction loop
(`saLoop`), which moves each node `y ≠ root` into its parent when both are internal and the
adhesion of the edge between them has at least `k` vertices (Lemma 8.1). Two points of the proof:

* The time of the contractions. Lemma 8.1 moves the smaller side `u` in time `O(‖torso(u)‖)`, and a
  node that has absorbed others has a large torso. In the top-down order, the node `y` is moved at
  its own turn, before anything is moved into it, so its torso is still the torso in `𝒯`. The sum of
  these torso sizes is at most `3 (adhsize(𝒯) + 1) |E(G)| ≤ 3 (2k + 1) |E(G)|`.
* The torsos of `𝒯'` are `k`-tangle-unbreakable. We apply Lemma 12.1 to one contraction at a
  time, to a decomposition of the new torso with two nodes (`IsContractedOf.preserves`).

The internal separations of `𝒯'` are internal separations of `𝒯`, so they stay
mixed-`k`-well-linked. Since their order is less than `k`, both sides are well-linked
(`SAOut.sADone`).

The cost is `(4200 k + 5500) |E(G)| + 200` (`saMain_meets`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

namespace SBDState

/-- The hypotheses of Main Lemma 4.6 on the decomposition stored in `S`: the internal
separations are mixed-`k`-well-linked, the torsos are `k`-tangle-unbreakable, and the adhesions
have at most `2k` vertices. -/
@[expose] def SAPre (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
      2 ≤ hVA.1.toSBD.tree.degree y → G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide x y)) ∧
    (∀ t : hVA.1.toSBD.ι, 2 ≤ hVA.1.toSBD.tree.degree t →
      (hVA.1.toSBD.torso t).IsTangleUnbreakable k) ∧
    hVA.1.toSBD.adhSize ≤ 2 * k

/-- The output of Main Lemma 4.6 on the decomposition stored in `S`: the internal separations
have order `< k` and are doubly well-linked, and the torsos are `k`-tangle-unbreakable. -/
@[expose] def SADone (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
      2 ≤ hVA.1.toSBD.tree.degree y →
        (hVA.1.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.1.toSBD.edgeSide x y)) ∧
    (∀ t : hVA.1.toSBD.ι, 2 ≤ hVA.1.toSBD.tree.degree t →
      (hVA.1.toSBD.torso t).IsTangleUnbreakable k)

/-- A mixed-`k`-well-linked separation of order `< k` is doubly well-linked, because a
`k`-well-linked set `A` with `λ(A) ≤ k` is well-linked (`IsKWellLinked.isWellLinked_of_lam_le`). -/
lemma SAOut.sADone {G : HGraph ℕ ℕ} {k : ℕ} {S : SBDState} (h : SAOut G k S) : SADone G k S := by
  obtain ⟨hVA, hsep, hunb⟩ := h
  refine ⟨hVA, fun x y hxy hx hy => ?_, hunb⟩
  obtain ⟨hlt, hmix⟩ := hsep x y hxy hx hy
  have hlam : G.lam (hVA.1.toSBD.edgeSide x y) ≤ k := hlt.le
  refine ⟨hlt, ?_⟩
  rcases hmix with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.isWellLinked_of_lam_le (by rw [G.lam_compl]; exact hlam)⟩
  · exact ⟨h2.isWellLinked_of_lam_le hlam, h1⟩

/-- The bound `3 (2k + 1) |E(G)|` on the torso sizes of the internal nodes, which bounds the
vertices, edges and incidences that the contractions add to the arena. -/
@[expose] def saBound (k : ℕ) (G : HGraph ℕ ℕ) : ℕ := 3 * (2 * k + 1) * G.edges.card

/-- The room in the arena and in the word size that Main Lemma 4.6 needs, with `tcLen` the
length of the buffer of touched vertices. -/
structure SACaps (G : HGraph ℕ ℕ) (w k : ℕ) (S : SBDState) (tcLen : ℕ) : Prop where
  capV : S.vNext + saBound k G ≤ S.hg.capV
  capE : S.hg.edgeNext + saBound k G ≤ S.hg.capE
  capI : S.hg.incNext + saBound k G ≤ S.hg.capI
  tc : saBound k G ≤ tcLen
  wV : S.hg.capV + 1 < 2 ^ w
  wE : S.hg.numEdges + 2 < 2 ^ w
  wT : S.hg.totalInc + saBound k G < 2 ^ w
  wI : S.hg.capI + saBound k G < 2 ^ w
  wM : 3 * saBound k G + 1 < 2 ^ w

private lemma nSize_le_sum_saF {S : SBDState} {t : ℕ}
    (ht : t < S.capN) (hta : S.nActive.getD t 0 = 1) (ht0 : S.nIsLeaf.getD t 0 = 0) :
    S.nSize.getD t 0 ≤ ∑ u ∈ S.activeSet, saF S u := by
  have h : saF S t = S.nSize.getD t 0 := by unfold saF; simp only [ht0, ↓reduceIte]
  rw [← h]
  exact single_le_sum (f := saF S) (fun _ _ => Nat.zero_le _) (mem_activeSet.mpr ⟨ht, hta⟩)

end SBDState

/-- **Main Lemma 4.6.** List the nodes from the root down, then contract the internal edges of
adhesion at least `k`. -/
wram_def saMain (bfsP loopP : ℕ) (descP, k, qP, tcP, o2P) {
  hdrP := mem[descP]
  nParEdgeP := mem[descP + 7]
  nEdgeHeadP := mem[descP + 8]
  hNodeP := mem[descP + 12]
  hOppP := mem[descP + 13]
  hEdgeP := mem[descP + 14]
  hNextP := mem[descP + 16]
  root := mem[hdrP + 4]
  n := bfsP(nParEdgeP, nEdgeHeadP, hNodeP, hOppP, hEdgeP, hNextP, root, qP)
  z := loopP(descP, qP, n, k, tcP, o2P)
  return 0
}

/-- `saMain` makes no random choice. -/
theorem saMain_noRand (bfsP loopP : ℕ) :
    (saMain bfsP loopP).NoRand := by
  wram_no_rand

namespace SBDState

/-- The input of `saMain`: the store `S`, a buffer `q0` for the order of the nodes, and the
buffer `tc` of touched vertices. -/
structure SAMainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  q0 : List ℕ
  tc : List ℕ

/-- **Main Lemma 4.6.** From a store with the hypotheses `SAPre`, `saMain` reaches a store with
the output `SADone`, in the same arrays. -/
@[expose] def saMainSpec (w : ℕ) : Spec SAMainIn where
  pre := fun x args => ⨆ (qP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.k, qP, tcP, o2P] ∧ SAPre x.G x.k x.S ∧ x.L.AddrsOk x.S w ∧
      SACaps x.G w x.k x.S x.tc.length ∧ x.q0.length = x.S.capN ∧
      qP + x.S.capN < 2 ^ w ∧ tcP + x.tc.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list qP x.q0 * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args r => ⨆ (qP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (q : List ℕ)
      (tc' : List ℕ) (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, x.k, qP, tcP, o2P] ∧ r = 0 ∧ SADone x.G x.k S' ∧ x.L.AddrsOk S' w ∧
      S'.capN = x.S.capN ∧ S'.hg.capV = x.S.hg.capV ∧ S'.hg.capE = x.S.hg.capE ∧
      S'.hg.capI = x.S.hg.capI ∧ S'.vNext ≤ x.S.vNext + saBound x.k x.G ∧
      S'.hg.edgeNext ≤ x.S.hg.edgeNext + saBound x.k x.G ∧
      S'.hg.incNext ≤ x.S.hg.incNext + saBound x.k x.G ∧
      S'.hg.numEdges ≤ x.S.hg.numEdges ∧ S'.hg.totalInc ≤ x.S.hg.totalInc ∧
      q.length = x.S.capN ∧ tc'.length = x.tc.length ∧
      S'.capTE = x.S.capTE ∧ S'.capA = x.S.capA ∧ S'.nodeNext = x.S.nodeNext ∧
      S'.teNext = x.S.teNext ∧ S'.adhNext = x.S.adhNext⌝ *
    sbdAssn x.L S' * Assn.list qP q * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 1000000 in
theorem saMain_meets {w : ℕ} {p : Program} {f bfsP loopP : ℕ}
    (hp : p.procs[f]? = some (saMain bfsP loopP))
    (hbfs : Meets w p bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w p loopP ((saLoopSpec w).withCost fun x _ =>
      700 * saW x.S0 x.q x.n + 1400 * x.n + 30)) :
    Meets w p f ((saMainSpec w).withCost fun x _ =>
      (4200 * x.k + 5500) * x.G.edges.card + 200) := by
  sep_enter ⟨G, L, k, S, q0, tc⟩ with hpre hAd hcap hq0 hqP htcP ho2P
  obtain ⟨hVA, hmix, hunb, hadh⟩ := hpre
  have hV : S.Valid G := hVA.1
  have hgood : SAGood G k S := ⟨hVA, hmix, hunb⟩
  have hD := hAd.descP; have hH := hAd.hdrP
  have hbw := hV.bfsWork_le
  have hcost : (4200 * k + 5500) * G.edges.card = 700 * saBound k G + 3400 * G.edges.card := by
    unfold saBound; ring
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (bfsAssn_unfold L S).symm
  sep_step from (G, L, S, q0)
  have hqlen : q.length = S.capN := by assumption
  have hnc : n ≤ S.capN := by assumption
  have htop : S.IsTopOrder (q.take n) := by assumption
  have hsum : ∑ u ∈ S.activeSet, saF S u ≤ saBound k G := by
    unfold saBound
    calc _ ≤ 3 * (hVA.1.toSBD.adhSize + 1) * G.edges.card := hVA.sum_saF_le
      _ ≤ 3 * (2 * k + 1) * G.edges.card := by gcongr
  have hW := htop.saW_le (by wr_omega)
  have hnE := htop.n_eq (by wr_omega)
  have hcard := hV.card_active_le
  have hC : SACtx G w (saBound k G) S q n tc.length :=
    { valid := hV, top := htop, n_le := by wr_omega
      size_le := fun t ht hta ht0 => (nSize_le_sum_saF ht hta ht0).trans hsum
      work_le := hW.trans hsum
      capV := hcap.capV, capE := hcap.capE, capI := hcap.capI, tc := hcap.tc
      wV := hcap.wV, wE := hcap.wE, wT := hcap.wT, wI := hcap.wI, wM := hcap.wM }
  sep_apply (bfsAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step from (SALoopIn.mk G L k (saBound k G) S q n tc.length tc)
  sep_run
  all_goals
    have hI := ‹SAInv G L w k S q n tc.length n S' tc'›
    first
      | exact hI.final.sADone | exact hI.addrs | exact hI.capN | exact hI.capV
      | exact hI.capE | exact hI.capI | exact hI.numEdges | exact hI.totalInc | exact hI.tc_len
      | exact hI.capTE | exact hI.capA | exact hI.nodeNext | exact hI.teNext | exact hI.adhNext
      | (have := hI.vNext; wr_omega) | (have := hI.edgeNext; wr_omega) | (have := hI.incNext; wr_omega)

end SBDState

end MinorDecomp
