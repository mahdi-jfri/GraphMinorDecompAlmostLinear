module

public import MinorDecomp.Lean.DownWLTurnPre

/-!
# The end of one turn of the loop of Lemma 9.9

The outputs of the calls in the turn of `y = q[i]` give the invariant of the loop at `i`
(`DwInv`), the resources used up to the turn (`DwRes`), and the cost of the turn within its
budget `dwStepCost k s`. There are three ends: `y` is a leaf (nothing to do), `y` is the root
(Case 2 only, and the decomposition is done), or `y` is another internal node (Cases 2 and 3).
-/

public section

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {L : SBDLayout} {w k : ℕ} {S0 : SBDState} {q : List ℕ} {M i : ℕ}
  {S : SBDState} {ps : List ℕ}

lemma dwSum_drop_mono (S0 : SBDState) (k : ℕ) {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    dwSum S0 k (q.drop (i + 1)) + dwStepCost k (saF S0 (q.getD i 0)) =
      dwSum S0 k (q.drop i) := by
  rw [dwSum_drop S0 k hi]; wr_omega

/-- **A leaf.** The turn of a leaf changes nothing. -/
theorem DwInv.leaf_end (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps)
    (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S) (hi : i < q.length)
    (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) :
    0 < i ∧ DwInv G k S0 q i S ps ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S := by
  refine ⟨?_, hI.leaf hP hi hl, hR.mono (by rw [← dwSum_drop_mono S0 k hi]; wr_omega)⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    exact absurd (by rw [hP.top.head]; exact hP.root_int) hl
  · exact h0

/-- A node `q[i]` that is the root is `q[0]`. -/
lemma root_index (hP : DwPre G k S0 q) (hi : i < q.length) (hr : q.getD i 0 = S0.root) :
    i = 0 := by
  by_contra h0
  have := getD_notMem_take hP.top.nodup hi
  rw [hr] at this
  exact this (root_mem_take hP (by wr_omega))

/-- **The root.** After Case 2 at the root, the decomposition is downwards well-linked. -/
theorem DwMid.root_end {S1 : SBDState}
    (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps) (hM : DwMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hr : q.getD i 0 = S0.root)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    i = 0 ∧ DwOut G k S1 ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S1 := by
  have h0 := root_index hP hi hr
  subst h0
  have hT := hI.turnSizes hP hi hint
  have h1 := dwE_le_dwStepCost k (saF S0 (q.getD 0 0))
  have h2 := hT.kSize; have h3 := hT.kDeg
  refine ⟨rfl, hM.atRoot hP, hR1.mono ?_⟩
  rw [← dwSum_drop_mono S0 k hi]; wr_omega

/-- **Another internal node.** After Cases 2 and 3, the invariant holds at `i`, and the
resources grew by at most the budget of the turn. -/
theorem DwMid.case3_end {S1 S2 : SBDState} {tcLen : ℕ} {tc : List ℕ} {x : DwSplitIn}
    {D : List (List ℕ)} {nodeOut' ps' : List ℕ}
    (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps) (hM : DwMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1)
    (hxG : x.G = G) (hxL : x.L = L) (hxS : x.S = S1) (hxy : x.y = q.getD i 0)
    (hok : DwSplitOk w x D S2 nodeOut')
    (hps1 : 2 ≤ D.length → ps' = ps.set (q.getD i 0) 1) (hps2 : D.length ≤ 1 → ps' = ps) :
    DwInv G k S0 q i S2 ps' ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S2 := by
  obtain ⟨xG, xL, xS, xy, xkk, xNB, xA0, xF, xT, xstk, xo, xnodeOut, xvOut, xbdOut, xgBdOut,
    xtouched, xmapOut⟩ := x
  simp only at hxG hxL hxS hxy
  subst hxG hxL hxS hxy
  have hT := hI.turnSizes hP hi hint
  have hZ := hM.case2Sizes hP hI hi hint hyr hK
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  have hB := dwSum_drop_mono S0 k hi
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have n1 := hZ.n_le; have n2 := hZ.e_le
  obtain ⟨hperm, hne, hwl, hlam, hlen, hcase, hA⟩ := hok
  simp only at hperm hne hwl hlam hlen hcase hA
  have hV1 := hM.va.1
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : q.getD i 0 < xS.capN := by rw [hM.capN]; exact hyS0.1
  have hyr' : q.getD i 0 ≠ xS.root := by rw [hM.root]; exact hyr
  let yN : xS.ActiveNode := ⟨q.getD i 0, hyc, hM.y_act⟩
  rcases hcase with ⟨h1, rfl⟩ | ⟨h2, hpost⟩
  · rw [hps2 h1]
    exact ⟨hM.one hi hyr hperm hwl h1, hR1.mono (by wr_omega)⟩
  · rw [hps1 h2]
    have hch : SplitChain xG xS (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2 := by
      have := hpost.chain
      simp only [dwFam] at this
      rwa [csrBigParts_pwEnds] at this
    have hadh2 := dw_split_adh (x := ⟨xG, xL, xS, q.getD i 0, xkk, xNB, xA0, xF, xT, xstk, xo,
      xnodeOut, xvOut, xbdOut, xgBdOut, xtouched, xmapOut⟩) (k := k) hM.va hM.adh hyc hM.y_act
      hM.y_leaf hyr' hperm hlam hpost
    have hDk := dw_parts_le hM.va hM.adh yN hyr' hM.y_leaf hlen
    refine ⟨hM.split hP hi hyr hint hperm hne hwl hDk hch hadh2, ?_⟩
    have hn : D.flatten.length ≤ (xS.childArena (q.getD i 0)).length := hperm.length_eq.le
    have hsE : lsSumInc xS.hg.toHGraph D.flatten ≤
        lsSumInc xS.hg.toHGraph (xS.childArena (q.getD i 0)) := (lsSumInc_perm _ hperm).le
    have := DwRes.split (x := ⟨xG, xL, xS, q.getD i 0, xkk, xNB, xA0, xF, xT, xstk, xo,
      xnodeOut, xvOut, xbdOut, xgBdOut, xtouched, xmapOut⟩) hR1 hpost hA hn hsE hne
    exact this.mono (by wr_omega)

/-- **The cost of a turn** fits in its budget. -/
lemma turn_cost_le {k s deg nK kS n sumE β : ℕ} (hβ : β ≤ 2 * k) (hdeg : deg ≤ s)
    (hnK : nK ≤ s) (hkS : s + kS ≤ dwE k s) (hn : n ≤ dwE k s) (hsE : sumE ≤ dwE k s) :
    dwSplitCost β (2 * k) n sumE + 80 * deg + 700 * kS + 1400 * nK + 400 ≤ dwStepCost k s := by
  have h1 := dwSplitCost_mono (r := 2 * k) (r' := 2 * k) hβ le_rfl hn hsE
  have h2 := le_dwE k s
  unfold dwStepCost
  wr_omega

end SBDState

end MinorDecomp
