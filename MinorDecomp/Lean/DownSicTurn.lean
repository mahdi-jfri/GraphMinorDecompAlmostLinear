module

public import MinorDecomp.Lean.DownSicCase3
public import MinorDecomp.Lean.DownSicInv
public import MinorDecomp.Lean.DownWLTurnPost
import MinorDecomp.Wram.FastArithHook

/-!
# One turn of the loop of Lemma 9.2: hypotheses and ends

The loop of Lemma 9.2 has the same turns as that of Lemma 9.9: contract the children of
`y = q[i]` in `P_s` into `y` (Case 2), then split `y` (Case 3), here by the parts of Lemma 9.2.
This file proves the hypotheses of the calls of the turn from the invariant `ScInv`, and turns
their outputs back into the invariant at `i`. The proofs are those of Lemma 9.9 with `ScInv` in
place of `DwInv`. The sizes do not depend on which parts split `y`.

The new step is `lam_le_of_bd_parArena`: a part whose boundary lies in the parent hyperedge
`e_p` has order at most `λ(A)`. So the adhesions after the split have size at most `2k`
(`dw_split_adh`).
-/

public section

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {L : SBDLayout} {w k : ℕ} {S0 : SBDState} {q : List ℕ} {M i : ℕ}
  {S : SBDState} {ps : List ℕ}

/-- **The order of a part.** Let `A` be the hyperedges of the torso of `y` other than the parent
hyperedge `e_p`. A part `C ⊆ A` whose boundary lies in `V(e_p)` has `bd(C) ⊆ bd(A)`: a vertex of
`bd(C)` is in a hyperedge of `C ⊆ A` and in `e_p ∉ A`. So `λ(C) ≤ λ(A)`. -/
lemma lam_le_of_bd_parArena (hV : S.Valid G) (yN : S.ActiveNode) (hyr : yN.1 ≠ S.root)
    (hyl : S.nIsLeaf.getD yN.1 0 = 0) {D : List (List ℕ)}
    (hperm : D.flatten.Perm (S.childArena yN.1))
    (hbd : ∀ C ∈ D, S.hg.toHGraph.bd C.toFinset ⊆ S.hg.toHGraph.inc (S.parArena yN.1)) :
    ∀ C ∈ D, S.hg.toHGraph.lam C.toFinset ≤ S.hg.toHGraph.lam (S.childArena yN.1).toFinset := by
  intro C hC
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hyl
  obtain ⟨hpaT, hpaset, -⟩ := parArena_facts hV yN hyr ht
  have hpaE := hV.torsoEdgeSet_sub ht hpaT
  have hCA : C.toFinset ⊆ (S.childArena yN.1).toFinset := by
    intro e he
    rw [List.mem_toFinset] at he ⊢
    exact hperm.subset (List.mem_flatten.mpr ⟨C, hC, he⟩)
  have hpa : S.parArena yN.1 ∉ (S.childArena yN.1).toFinset := by
    rw [hpaset]; simp
  unfold HGraph.lam
  apply Finset.card_le_card
  intro v hv
  obtain ⟨⟨e, heC, heG, hve⟩, -⟩ := HGraph.mem_bd.mp hv
  exact HGraph.mem_bd.mpr ⟨⟨e, hCA heC, heG, hve⟩, ⟨_, hpaE, hpa, hbd C hC hv⟩⟩

/-- **The sizes at the start of the turn.** -/
theorem ScInv.turnSizes (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) :
    TurnSizes G k S0 S (q.getD i 0) ps :=
  LoopInv.turnSizes hP.toLoop hI hi hint

/-- **The hypotheses of `dwKids`** in the turn of `y = q[i]`. -/
theorem ScInv.kidsCtx (hP : ScPre G k S0 q) (hC : DwCtx w k S0 q M)
    (hI : ScInv G k S0 q (i + 1) S ps) (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {tcLen : ℕ}
    (htc : 2 * M ≤ tcLen) :
    KidsCtx w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen :=
  LoopInv.kidsCtx hP.toLoop hC hI hR hi hint htc

/-- **The sizes after Case 2.** -/
theorem ScMid.case2Sizes {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps) (hM : ScMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc) :
    Case2Sizes k S0 S1 (q.getD i 0) :=
  LoopMid.case2Sizes hP.toLoop hI hM hi hint hyr hK

/-- **The hypotheses of the split of Lemma 8.3** in Case 3 of the turn of `y = q[i]`. -/
theorem ScMid.famCtx {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : ScPre G k S0 q) (hC : DwCtx w k S0 q M) (hI : ScInv G k S0 q (i + 1) S ps)
    (hM : ScMid G k S0 q i S1 ps) (hi : i < q.length)
    (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    DwFamCtx w S1 (q.getD i 0) (S1.childArena (q.getD i 0)).length
      (lsSumInc S1.hg.toHGraph (S1.childArena (q.getD i 0))) :=
  LoopMid.famCtx hP.toLoop hC hI hM hi hint hyr hK hR1

/-- **A leaf.** The turn of a leaf changes nothing. -/
theorem ScInv.leaf_end (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S) (hi : i < q.length)
    (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) :
    0 < i ∧ ScInv G k S0 q i S ps ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S :=
  LoopInv.leaf_end hP.toLoop hI hR hi hl

/-- A node `q[i]` that is the root is `q[0]`. -/
lemma sc_root_index (hP : ScPre G k S0 q) (hi : i < q.length) (hr : q.getD i 0 = S0.root) :
    i = 0 :=
  hP.toLoop.root_index hi hr

/-- **The root.** After Case 2 at the root, the decomposition is downwards semi-internally
connected. -/
theorem ScMid.root_end {S1 : SBDState}
    (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps) (hM : ScMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hr : q.getD i 0 = S0.root)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    i = 0 ∧ ScOut G k S1 ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S1 := by
  obtain ⟨rfl, hR⟩ := LoopMid.root_end_res hP.toLoop hI hi hint hr hR1
  exact ⟨rfl, hM.atRoot hP, hR⟩

/-- **Another internal node.** After Cases 2 and 3, the invariant holds at `i`, and the
resources grew by at most the budget of the turn. -/
theorem ScMid.case3_end {S1 S2 : SBDState} {tcLen : ℕ} {tc : List ℕ} {x : DwSplitIn}
    {D : List (List ℕ)} {nodeOut' ps' : List ℕ}
    (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps) (hM : ScMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1)
    (hxG : x.G = G) (hxL : x.L = L) (hxS : x.S = S1) (hxy : x.y = q.getD i 0)
    (hxk : x.kk = 2 * k) (hok : ScSplitOk w x D S2 nodeOut')
    (hps1 : 2 ≤ D.length → ps' = ps.set (q.getD i 0) 1) (hps2 : D.length ≤ 1 → ps' = ps) :
    ScInv G k S0 q i S2 ps' ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S2 := by
  obtain ⟨hperm, hne, hsic, hbd, hlen, hcase, hA⟩ := hok
  have hperm' : D.flatten.Perm (S1.childArena (q.getD i 0)) := by rwa [hxS, hxy] at hperm
  have hsic' : ∀ C ∈ D, S1.hg.toHGraph.IsSemiInternallyConnected C.toFinset := by rwa [hxS] at hsic
  have hbd' : ∀ C ∈ D, S1.hg.toHGraph.bd C.toFinset ⊆
      S1.hg.toHGraph.inc (S1.parArena (q.getD i 0)) := by rwa [hxS, hxy] at hbd
  have hlen' : D.length ≤ 2 ^ (2 * k) := by rwa [hxk] at hlen
  exact LoopMid.case3_end hP.toLoop hI hM hi hint hyr hK hR1 hxG hxL hxS hxy
    hperm' hne hcase hA hps1 hps2 (fun h1 => hM.one hi hyr hperm' hsic' h1)
    (fun _ hch hadh => by
      have hyc : q.getD i 0 < S1.capN := hM.capN.symm ▸ (hP.top.lt_nodeNext hP.va.1 (getD_mem hi)).1
      let yN : S1.ActiveNode := ⟨q.getD i 0, hyc, hM.y_act⟩
      exact hM.split hP hi hyr hint hperm' hne hsic' hbd' hlen' hch
        (hadh yN rfl (lam_le_of_bd_parArena hM.va.1 yN (hM.root.symm ▸ hyr) hM.y_leaf hperm' hbd')))

end SBDState

end MinorDecomp
