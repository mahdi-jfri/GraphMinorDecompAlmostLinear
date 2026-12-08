module

public import MinorDecomp.Lean.DownWLTurnPre
import MinorDecomp.Wram.FastArithHook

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
  {S : SBDState} {ps : List ℕ} {sideP : Finset ℕ → Prop} {unbrA : ℕ}
  {psProp : SBDState → ℕ → Prop}

lemma dwSum_drop_mono (S0 : SBDState) (k : ℕ) {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    dwSum S0 k (q.drop (i + 1)) + dwStepCost k (saF S0 (q.getD i 0)) =
      dwSum S0 k (q.drop i) := by
  rw [dwSum_drop S0 k hi]; wr_omega

/-- **Generic leaf turn**: nothing changes. -/
theorem LoopInv.leaf_end (hP : LoopPre G k S0 q)
    (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S) (hi : i < q.length)
    (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) :
    0 < i ∧ LoopInv G k S0 q i S ps sideP unbrA psProp ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S := by
  refine ⟨?_, LoopInv.leaf hP hI hi hl, hR.mono (by rw [← dwSum_drop_mono S0 k hi]; wr_omega)⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    exact absurd (by rw [hP.top.head]; exact hP.root_int) hl
  · exact h0

/-- **A leaf** (Lemma 9.9). -/
theorem DwInv.leaf_end (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps)
    (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S) (hi : i < q.length)
    (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) :
    0 < i ∧ DwInv G k S0 q i S ps ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S :=
  LoopInv.leaf_end hP.toLoop hI hR hi hl

/-- A node `q[i]` that is the root is `q[0]`. -/
lemma LoopPre.root_index (hP : LoopPre G k S0 q) (hi : i < q.length) (hr : q.getD i 0 = S0.root) :
    i = 0 := by
  by_contra h0
  have := getD_notMem_take hP.top.nodup hi
  rw [hr] at this
  exact this (hP.root_mem_take (by wr_omega))

lemma root_index (hP : DwPre G k S0 q) (hi : i < q.length) (hr : q.getD i 0 = S0.root) :
    i = 0 :=
  hP.toLoop.root_index hi hr

/-- **Generic root turn resources.** -/
theorem LoopMid.root_end_res {S1 : SBDState}
    (hP : LoopPre G k S0 q) (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hr : q.getD i 0 = S0.root)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    i = 0 ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S1 := by
  have h0 := hP.root_index hi hr
  subst h0
  have hT := LoopInv.turnSizes hP hI hi hint
  have h1 := dwE_le_dwStepCost k (saF S0 (q.getD 0 0))
  have h2 := hT.kSize; have h3 := hT.kDeg
  exact ⟨rfl, hR1.mono (by rw [← dwSum_drop_mono S0 k hi]; wr_omega)⟩

/-- **The root** (Lemma 9.9). -/
theorem DwMid.root_end {S1 : SBDState}
    (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps) (hM : DwMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hr : q.getD i 0 = S0.root)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    i = 0 ∧ DwOut G k S1 ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S1 := by
  obtain ⟨rfl, hR⟩ := LoopMid.root_end_res hP.toLoop hI hi hint hr hR1
  exact ⟨rfl, hM.atRoot hP, hR⟩

/-- **Generic Case 3 end** (shared between Lemma 9.9 and Lemma 9.2). -/
theorem LoopMid.case3_end {S1 S2 : SBDState} {tcLen : ℕ} {tc : List ℕ} {x : DwSplitIn}
    {D : List (List ℕ)} {nodeOut' ps' : List ℕ}
    (hP : LoopPre G k S0 q) (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hM : LoopMid G k S0 q i S1 ps sideP unbrA psProp)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1)
    (hxG : x.G = G) (hxL : x.L = L) (hxS : x.S = S1) (hxy : x.y = q.getD i 0)
    (hperm : D.flatten.Perm (S1.childArena (q.getD i 0))) (hne : ∀ C ∈ D, C ≠ [])
    (hcase : (D.length ≤ 1 ∧ S2 = x.S) ∨
      (2 ≤ D.length ∧ SplitFamilyPost (dwFam x D) S2 nodeOut'))
    (hA : x.L.AddrsOk S2 w)
    (hps1 : 2 ≤ D.length → ps' = ps.set (q.getD i 0) 1) (hps2 : D.length ≤ 1 → ps' = ps)
    (hone : D.length ≤ 1 → LoopInv G k S0 q i S1 ps sideP unbrA psProp)
    (hsplit : 2 ≤ D.length →
      SplitChain G S1 (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2 →
      (∀ (yN : S1.ActiveNode), yN.1 = q.getD i 0 →
        (∀ C ∈ D, S1.hg.toHGraph.lam C.toFinset ≤ S1.hg.toHGraph.lam (S1.childArena (q.getD i 0)).toFinset) →
        ∀ hV2 : S2.Valid G, hV2.toSBD.adhSize ≤ 2 * k) →
      LoopInv G k S0 q i S2 (ps.set (q.getD i 0) 1) sideP unbrA psProp) :
    LoopInv G k S0 q i S2 ps' sideP unbrA psProp ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S2 := by
  obtain ⟨xG, xL, xS, xy, xkk, xNB, xA0, xF, xT, xstk, xo, xnodeOut, xvOut, xbdOut, xgBdOut,
    xtouched, xmapOut⟩ := x
  simp only at hxG hxL hxS hxy
  subst hxG hxL hxS hxy
  have hT := LoopInv.turnSizes hP hI hi hint
  have hZ := LoopMid.case2Sizes hP hI hM hi hint hyr hK
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  have hB := dwSum_drop_mono S0 k hi
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have n1 := hZ.n_le; have n2 := hZ.e_le
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : q.getD i 0 < xS.capN := by rw [hM.capN]; exact hyS0.1
  have hyr' : q.getD i 0 ≠ xS.root := by rw [hM.root]; exact hyr
  rcases hcase with ⟨h1, rfl⟩ | ⟨h2, hpost⟩
  · rw [hps2 h1]
    exact ⟨hone h1, hR1.mono (by wr_omega)⟩
  · rw [hps1 h2]
    have hch : SplitChain xG xS (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2 := by
      have := hpost.chain
      simp only [dwFam] at this
      rwa [csrBigParts_pwEnds] at this
    refine ⟨hsplit h2 hch (fun _ _ hlam => dw_split_adh (x := ⟨xG, xL, xS, q.getD i 0, xkk,
      xNB, xA0, xF, xT, xstk, xo, xnodeOut, xvOut, xbdOut, xgBdOut, xtouched, xmapOut⟩) (k := k)
      hM.va hM.adh hyc hM.y_act hM.y_leaf hyr' hperm hlam hpost), ?_⟩
    have hn : D.flatten.length ≤ (xS.childArena (q.getD i 0)).length := hperm.length_eq.le
    have hsE : lsSumInc xS.hg.toHGraph D.flatten ≤
        lsSumInc xS.hg.toHGraph (xS.childArena (q.getD i 0)) := (lsSumInc_perm _ hperm).le
    exact (DwRes.split (x := ⟨xG, xL, xS, q.getD i 0, xkk, xNB, xA0, xF, xT, xstk, xo,
      xnodeOut, xvOut, xbdOut, xgBdOut, xtouched, xmapOut⟩) hR1 hpost hA hn hsE hne).mono
      (by wr_omega)

/-- **Another internal node** (Lemma 9.9). -/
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
  obtain ⟨hperm, hne, hwl, hlam, hlen, hcase, hA⟩ := hok
  have hperm' : D.flatten.Perm (S1.childArena (q.getD i 0)) := by rwa [hxS, hxy] at hperm
  have hwl' : ∀ C ∈ D, S1.hg.toHGraph.IsWellLinked C.toFinset := by rwa [hxS] at hwl
  have hlam' : ∀ C ∈ D, S1.hg.toHGraph.lam C.toFinset ≤
      S1.hg.toHGraph.lam (S1.childArena (q.getD i 0)).toFinset := by rwa [hxS, hxy] at hlam
  have hlen' : D.length ≤ 2 ^ S1.hg.toHGraph.lam (S1.childArena (q.getD i 0)).toFinset := by
    rwa [hxS, hxy] at hlen
  exact LoopMid.case3_end hP.toLoop hI hM hi hint hyr hK hR1 hxG hxL hxS hxy
    hperm' hne hcase hA hps1 hps2 (fun h1 => hM.one hi hyr hperm' hwl' h1)
    (fun _ hch hadh => by
      have hyc : q.getD i 0 < S1.capN := hM.capN.symm ▸ (hP.top.lt_nodeNext hP.va.1 (getD_mem hi)).1
      let yN : S1.ActiveNode := ⟨q.getD i 0, hyc, hM.y_act⟩
      exact hM.split hP hi hyr hint hperm' hne hwl'
        (dw_parts_le hM.va hM.adh yN (hM.root.symm ▸ hyr) hM.y_leaf hlen') hch (hadh yN rfl hlam'))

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
