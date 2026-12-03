module

public import MinorDecomp.Lean.DownSicCase3
public import MinorDecomp.Lean.DownSicInv
public import MinorDecomp.Lean.DownWLTurnPost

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
    TurnSizes G k S0 S (q.getD i 0) ps := by
  wr_set y := q.getD i 0 with hy_def
  have hyq : y ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  obtain ⟨hya, hyl, -, -, hdeg, hsz, -⟩ := hI.unr y hyq
  have hVA := hI.va
  have hV := hVA.1
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : y < S.capN := by rw [hI.capN]; exact hyS0.1
  have hyl' : S.nIsLeaf.getD y 0 = 0 := by rw [hyl]; exact hint
  let yN : S.ActiveNode := ⟨y, hyc, hya⟩
  have hs : S.nSize.getD y 0 = saF S0 y := by
    unfold saF; rw [if_pos hint]; exact hsz
  have hdl : (S.nodeHalfEdges y).length = S.nDeg.getD y 0 := (hV.node_dll y hyc hya).2.1
  have hds : S.nDeg.getD y 0 ≤ saF S0 y := by rw [← hs]; exact nDeg_le_nSize hV yN hyl'
  have hkl : (S.psKids y ps).length ≤ saF S0 y :=
    (psKids_length_le hV hyc hya ps).trans hds
  -- The children in `P_s`.
  have hok := psKids_ok hV hyc hya ps (fun c hc hpc => (hI.ps_node c hc.1 hc.2.1 hpc).1)
  have hkid : ∀ h ∈ S.psKids y ps, S.nDeg.getD (S.kidOf h) 0 ≤ 2 ^ (2 * k) + 1 ∧
      S.nSize.getD (S.kidOf h) 0 ≤ (2 * k + 1) * (2 ^ (2 * k) + 1) := by
    intro h hh
    have hm : S.kidOf h ∈ (S.psKids y ps).map S.kidOf := List.mem_map_of_mem hh
    obtain ⟨hch, hpc⟩ := (mem_psKids_iff hV hyc hya ps _).mp hm
    have hpn := hI.ps_node _ hch.1 hch.2.1 hpc
    have hd := hpn.2.2.1
    refine ⟨hd, ?_⟩
    have := nSize_le_deg hVA ⟨_, hch.1, hch.2.1⟩ hpn.1 (hI.adh hV)
    exact this.trans (Nat.mul_le_mul_left _ hd)
  have hks := kSize_le_mul (S := S) (hs := S.psKids y ps) (fun h hh => (hkid h hh).2)
  have hkd := kDeg_le_mul (S := S) (hs := S.psKids y ps) (fun h hh => (hkid h hh).1)
  have hE : dwE k (saF S0 y) = saF S0 y * ((2 * k + 1) * (2 ^ (2 * k) + 1)) + saF S0 y := by
    unfold dwE; ring
  have hm1 := Nat.mul_le_mul_right ((2 * k + 1) * (2 ^ (2 * k) + 1)) hkl
  have hm2 := Nat.mul_le_mul_right (2 ^ (2 * k) + 1) hkl
  have hm3 : saF S0 y * (2 ^ (2 * k) + 1) ≤ saF S0 y * ((2 * k + 1) * (2 ^ (2 * k) + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by wr_omega))
  exact ⟨hs, hdl ▸ hds, hkl, by wr_omega, by wr_omega⟩

/-- **The hypotheses of `dwKids`** in the turn of `y = q[i]`. -/
theorem ScInv.kidsCtx (hP : ScPre G k S0 q) (hC : DwCtx w k S0 q M)
    (hI : ScInv G k S0 q (i + 1) S ps) (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {tcLen : ℕ}
    (htc : 2 * M ≤ tcLen) :
    KidsCtx w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen := by
  have hT := hI.turnSizes hP hi hint
  have hB := hC.budget hi
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  wr_set y := q.getD i 0 with hy_def
  have hyq : y ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  obtain ⟨hya, -, -, -, -, -, -⟩ := hI.unr y hyq
  have hV := hI.va.1
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : y < S.capN := by rw [hI.capN]; exact hyS0.1
  have hok := psKids_ok hV hyc hya ps (fun c hc hpc => (hI.ps_node c hc.1 hc.2.1 hpc).1)
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have r1 := hR.vNext; have r2 := hR.edgeNext; have r3 := hR.incNext; have r4 := hR.numEdges
  have r5 := hR.totalInc
  have c1 := hC.vCap; have c2 := hC.eCap; have c3 := hC.iCap; have c4 := hC.wV
  have c5 := hC.wNum; have c6 := hC.wTot; have c7 := hC.wI; have c8 := hC.wM
  have hsz := hT.size
  exact ⟨hok.nodup, hok.mem, hok.leaf, by rw [hR.capV]; wr_omega, by rw [hR.capE]; wr_omega,
    by rw [hR.capI]; wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by rw [hR.capI]; wr_omega, by wr_omega⟩

/-- **The sizes after Case 2.** -/
theorem ScMid.case2Sizes {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps) (hM : ScMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc) :
    Case2Sizes k S0 S1 (q.getD i 0) := by
  have hT := hI.turnSizes hP hi hint
  wr_set y := q.getD i 0 with hy_def
  have hV1 := hM.va.1
  have hyc : y < S1.capN := hK.yc
  let yN : S1.ActiveNode := ⟨y, hyc, hK.ya⟩
  have hyr' : y ≠ S1.root := by rw [hM.root]; exact hyr
  have hsz := hK.ySize
  rw [List.take_length] at hsz
  have hk := hT.kSize
  rw [hT.size] at hsz
  have h1 : S1.nSize.getD y 0 ≤ dwE k (saF S0 y) := by wr_omega
  have h2 := nDeg_le_nSize hV1 yN hK.yl
  have h3 := childArena_length hV1 yN hyr' hK.yl
  have h4 := lsSumInc_childArena_le hV1 yN hK.yl
  have h5 : (S1.nodeHalfEdges y).length = S1.nDeg.getD y 0 := (hV1.node_dll y hyc hK.ya).2.1
  change S1.nDeg.getD y 0 ≤ S1.nSize.getD y 0 at h2
  change (S1.childArena y).length + 1 = S1.nDeg.getD y 0 at h3
  change lsSumInc S1.hg.toHGraph (S1.childArena y) ≤ S1.nSize.getD y 0 at h4
  exact ⟨by wr_omega, by wr_omega, by wr_omega, h1⟩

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
      (lsSumInc S1.hg.toHGraph (S1.childArena (q.getD i 0))) := by
  have hT := hI.turnSizes hP hi hint
  have hZ := hM.case2Sizes hP hI hi hint hyr hK
  have hB := hC.budget hi
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  wr_set y := q.getD i 0 with hy_def
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have n1 := hZ.n_le; have n2 := hZ.e_le; have n3 := hZ.size_le
  have r0 := hR1.nodeNext; have r0' := hR1.teNext; have r0'' := hR1.adhNext
  have r1 := hR1.vNext; have r2 := hR1.edgeNext; have r3 := hR1.incNext
  have r4 := hR1.numEdges; have r5 := hR1.totalInc
  have c0 := hC.nCap; have c0' := hC.teCap; have c0'' := hC.aCap
  have c1 := hC.vCap; have c2 := hC.eCap; have c3 := hC.iCap; have c4 := hC.wV
  have c5 := hC.wNum; have c6 := hC.wTot; have c7 := hC.wI; have c8 := hC.wM
  have c9 := hC.wN; have c10 := hC.wTE; have c11 := hC.wA
  have hcapN : S1.capN = S0.capN := hM.capN
  have hvd : ∀ lv < S1.hg.capV, S1.hg.vDeg.getD lv 0 ≤ S1.hg.capI := fun lv hlv =>
    vDeg_le_capI' hM.va.1.hg_valid hlv
  have hnN := hM.va.1.nodeNext_le
  have htN := hM.va.1.teNext_le
  refine ⟨by rw [hcapN]; wr_omega, by rw [hR1.capTE]; wr_omega, by rw [hR1.capA]; wr_omega,
    by rw [hR1.capV]; wr_omega, by rw [hR1.capE]; wr_omega, by rw [hR1.capI]; wr_omega, by wr_omega,
    by rw [hcapN] at hnN; wr_omega, by rw [hR1.capTE] at htN; wr_omega, ?_, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, fun lv hlv => ?_, by wr_omega, by wr_omega⟩
  · have := hM.va.1.adhNext_le; rw [hR1.capA] at this; wr_omega
  · have := hvd lv hlv; rw [hR1.capI] at this; wr_omega

/-- **A leaf.** The turn of a leaf changes nothing. -/
theorem ScInv.leaf_end (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S) (hi : i < q.length)
    (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) :
    0 < i ∧ ScInv G k S0 q i S ps ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S := by
  refine ⟨?_, hI.leaf hP hi hl, hR.mono (by rw [← dwSum_drop_mono S0 k hi]; wr_omega)⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    exact absurd (by rw [hP.top.head]; exact hP.root_int) hl
  · exact h0

/-- A node `q[i]` that is the root is `q[0]`. -/
lemma sc_root_index (hP : ScPre G k S0 q) (hi : i < q.length) (hr : q.getD i 0 = S0.root) :
    i = 0 := by
  by_contra h0
  have := getD_notMem_take hP.top.nodup hi
  rw [hr] at this
  exact this (hP.root_mem_take (by wr_omega))

/-- **The root.** After Case 2 at the root, the decomposition is downwards semi-internally
connected. -/
theorem ScMid.root_end {S1 : SBDState}
    (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps) (hM : ScMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hr : q.getD i 0 = S0.root)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    i = 0 ∧ ScOut G k S1 ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S1 := by
  have h0 := sc_root_index hP hi hr
  subst h0
  have hT := hI.turnSizes hP hi hint
  have h1 := dwE_le_dwStepCost k (saF S0 (q.getD 0 0))
  have h2 := hT.kSize; have h3 := hT.kDeg
  refine ⟨rfl, hM.atRoot hP, hR1.mono ?_⟩
  rw [← dwSum_drop_mono S0 k hi]; wr_omega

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
  obtain ⟨xG, xL, xS, xy, xkk, xNB, xA0, xF, xT, xstk, xo, xnodeOut, xvOut, xbdOut, xgBdOut,
    xtouched, xmapOut⟩ := x
  simp only at hxG hxL hxS hxy hxk
  subst hxG hxL hxS hxy hxk
  have hT := hI.turnSizes hP hi hint
  have hZ := hM.case2Sizes hP hI hi hint hyr hK
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  have hB := dwSum_drop_mono S0 k hi
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have n1 := hZ.n_le; have n2 := hZ.e_le
  obtain ⟨hperm, hne, hsic, hbd, hlen, hcase, hA⟩ := hok
  simp only at hperm hne hsic hbd hlen hcase hA
  have hV1 := hM.va.1
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : q.getD i 0 < xS.capN := by rw [hM.capN]; exact hyS0.1
  have hyr' : q.getD i 0 ≠ xS.root := by rw [hM.root]; exact hyr
  let yN : xS.ActiveNode := ⟨q.getD i 0, hyc, hM.y_act⟩
  rcases hcase with ⟨h1, rfl⟩ | ⟨h2, hpost⟩
  · rw [hps2 h1]
    exact ⟨hM.one hi hyr hperm hsic h1, hR1.mono (by wr_omega)⟩
  · rw [hps1 h2]
    have hch : SplitChain xG xS (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2 := by
      have := hpost.chain
      simp only [dwFam] at this
      rwa [csrBigParts_pwEnds] at this
    have hlam := lam_le_of_bd_parArena hV1 yN hyr' hM.y_leaf hperm hbd
    have hadh2 := dw_split_adh (x := ⟨xG, xL, xS, q.getD i 0, 2 * k, xNB, xA0, xF, xT, xstk, xo,
      xnodeOut, xvOut, xbdOut, xgBdOut, xtouched, xmapOut⟩) (k := k) hM.va hM.adh hyc hM.y_act
      hM.y_leaf hyr' hperm hlam hpost
    refine ⟨hM.split hP hi hyr hint hperm hne hsic hbd hlen hch hadh2, ?_⟩
    have hn : D.flatten.length ≤ (xS.childArena (q.getD i 0)).length := hperm.length_eq.le
    have hsE : lsSumInc xS.hg.toHGraph D.flatten ≤
        lsSumInc xS.hg.toHGraph (xS.childArena (q.getD i 0)) := (lsSumInc_perm _ hperm).le
    have := DwRes.split (x := ⟨xG, xL, xS, q.getD i 0, 2 * k, xNB, xA0, xF, xT, xstk, xo,
      xnodeOut, xvOut, xbdOut, xgBdOut, xtouched, xmapOut⟩) hR1 hpost hA hn hsE hne
    exact this.mono (by wr_omega)

end SBDState

end MinorDecomp
