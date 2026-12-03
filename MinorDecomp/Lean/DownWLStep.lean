module

public import MinorDecomp.Lean.DownWLTurnPost
public import MinorDecomp.Lean.DownWLKids
public import MinorDecomp.Lean.DownWLKidsProg

/-!
# One turn of the loop of Lemma 9.9

The turn of the node `y = q[i]`. A leaf is skipped. For an internal node, `dwPsKids` lists the
half-edges of `y` towards its children in `P_s` and `dwKids` contracts these children into `y`
(Case 2). At the root the loop is then done. At another node, `dwCase3` splits `y` into
well-linked parts (Lemma 9.6 and Lemma 8.3) and puts `y` into `P_s` when there are at least two
parts (Case 3).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- The turn of `y = q[i]` in the loop of Lemma 9.9. -/
wram_def dwStep (psKidsP kidsP case3P : ℕ)
    (sbdDescP, qP, i, psP, bufP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hdrP := mem[sbdDescP]
  leafP := mem[sbdDescP + 3]
  nParP := mem[sbdDescP + 7]
  nHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  y := mem[qP + i]
  lf := mem[leafP + y]
  if lf == 0 {
    m := psKidsP(nParP, nHeadP, hNodeP, hOppP, hEdgeP, hNextP, psP, y, bufP)
    z := kidsP(sbdDescP, y, bufP, m, tcP, o2P)
    root := mem[hdrP + 4]
    if y == root {
    } else {
      h := case3P(sbdDescP, y, psP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
        nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
    }
  } else {
  }
  return 0
}

namespace SBDState

/-- The input of `dwStep`: the start `S₀` of the loop with its order `q` and the bound `M` on the
budget, the turn `i`, the store `S` and the flags `ps` before the turn, the tank at `b` of `R`
words, and the work areas. -/
structure DwStepIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S0 : SBDState
  q : List ℕ
  M : ℕ
  i : ℕ
  S : SBDState
  ps : List ℕ
  b : ℕ
  R : ℕ
  B : List ℕ
  A0 : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  o : List ℕ
  nodeOut : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  tc : List ℕ
  mapOut : List ℕ

/-- The work areas of the loop of Lemma 9.9: each has room for the bound `M`, and the addresses
are words. -/
@[expose] def DwAreas (w M : ℕ) (q : List ℕ) (capN : ℕ)
    (B A0 F T stk o nodeOut vOut bdOut gBdOut tc mapOut : List ℕ)
    (qP psP bufP hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P :
      ℕ) : Prop :=
  M ≤ B.length ∧ M ≤ A0.length ∧ M ≤ F.length ∧ M ≤ T.length ∧ M ≤ stk.length ∧
    M ≤ o.length ∧ M ≤ nodeOut.length ∧ M ≤ vOut.length ∧ M ≤ bdOut.length ∧
    M ≤ gBdOut.length ∧ 2 * M ≤ tc.length ∧ M ≤ mapOut.length ∧
    qP + q.length < 2 ^ w ∧ psP + capN < 2 ^ w ∧ bufP + B.length < 2 ^ w ∧ hpP < 2 ^ w ∧
    aP + A0.length < 2 ^ w ∧ fP + F.length < 2 ^ w ∧ tP + T.length < 2 ^ w ∧
    stP + stk.length < 2 ^ w ∧ outP + o.length + 1 < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
    nodeOutP + nodeOut.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
    bdOutP + bdOut.length < 2 ^ w ∧ gBdOutP + gBdOut.length < 2 ^ w ∧
    tcP + tc.length < 2 ^ w ∧ moP + mapOut.length < 2 ^ w ∧
    ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w

/-- **One turn of Lemma 9.9.** `dwStep` takes the invariant before the turn `i` to the invariant
after it, and at the root (`i = 0`) to a downwards well-linked decomposition. It uses at most the
budget `dwStepCost k s` of the turn, in time and in the arrays of the store. -/
@[expose] def dwStepSpec (w : ℕ) : Spec DwStepIn where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (bufP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ)
      (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ)
      (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, qP, x.i, psP, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, aP, fP, tP, stP,
          outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        DwPre x.G x.k x.S0 x.q ∧ DwCtx w x.k x.S0 x.q x.M ∧ x.i < x.q.length ∧
        DwInv x.G x.k x.S0 x.q (x.i + 1) x.S x.ps ∧
        DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop (x.i + 1))) x.S ∧
        dwSum x.S0 x.k (x.q.take (x.i + 1)) ≤ x.R ∧ x.b + x.R < 2 ^ w ∧
        DwAreas w x.M x.q x.S0.capN x.B x.A0 x.F x.T x.stk x.o x.nodeOut x.vOut x.bdOut
          x.gBdOut x.tc x.mapOut qP psP bufP hpP aP fP tP stP outP hP nodeOutP vOutP bdOutP
          gBdOutP tcP moP ohP o2P om2P⌝ *
      sbdAssn x.L x.S * Assn.list qP x.q * Assn.list psP x.ps * Assn.list bufP x.B *
      (hpP ↦ x.b) * Assn.tank x.b x.R *
      Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.tc * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args r =>
    ⨆ (qP : ℕ) (psP : ℕ) (bufP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ)
      (hP : ℕ) (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (S' : SBDState) (ps' : List ℕ) (b' : ℕ) (R' : ℕ)
      (B : List ℕ) (A : List ℕ) (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ)
      (nodeOut : List ℕ) (vOut : List ℕ) (bdOut : List ℕ) (gBdOut : List ℕ) (tc : List ℕ)
      (mapOut : List ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ)
      (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, qP, x.i, psP, bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP, aP, fP, tP, stP,
          outP, hP, nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧ r = 0 ∧
        (0 < x.i → DwInv x.G x.k x.S0 x.q x.i S' ps') ∧ (x.i = 0 → DwOut x.G x.k S') ∧
        DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop x.i)) S' ∧
        dwSum x.S0 x.k (x.q.take x.i) ≤ R' ∧ b' + R' < 2 ^ w ∧ ps'.length = x.ps.length ∧
        B.length = x.B.length ∧ A.length = x.A0.length ∧ F.length = x.F.length ∧
        T.length = x.T.length ∧ stk.length = x.stk.length ∧ o.length = x.o.length ∧
        nodeOut.length = x.nodeOut.length ∧ vOut.length = x.vOut.length ∧
        bdOut.length = x.bdOut.length ∧ gBdOut.length = x.gBdOut.length ∧
        tc.length = x.tc.length ∧ mapOut.length = x.mapOut.length⌝ *
      sbdAssn x.L S' * Assn.list qP x.q * Assn.list psP ps' * Assn.list bufP B *
      (hpP ↦ b') * Assn.tank b' R' *
      Assn.list aP A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * (outP ↦ o0) * Assn.list (outP + 1) o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP nodeOut * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      Assn.list gBdOutP gBdOut * Assn.list tcP tc * Assn.list moP mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)

set_option maxHeartbeats 4000000 in
theorem dwStep_meets {w : ℕ} {p : Program} {f psKidsP kidsP case3P : ℕ}
    (hp : p.procs[f]? = some (dwStep psKidsP kidsP case3P))
    (hpsk : Meets w p psKidsP ((dwPsKidsSpec w).withCost fun x _ =>
      80 * (x.S.nodeHalfEdges x.y).length + 30))
    (hkids : Meets w p kidsP ((dwKidsSpec w).withCost fun x _ =>
      700 * x.S0.kSize x.hs + 1400 * x.hs.length + 30))
    (hc3 : Meets w p case3P ((dwCase3Spec w).withCost fun x _ =>
      dwSplitCost (x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100)) :
    Meets w p f ((dwStepSpec w).withCost fun x _ => dwStepCost x.k (saF x.S0 (x.q.getD x.i 0))) := by
  sep_enter ⟨G, L, k, S0, q, M, i, S, ps, b, R, B, A0, F, T, stk, o, nodeOut, vOut, bdOut,
    gBdOut, tc, mapOut⟩ with hP hC hi hI hR hTk hbR hAr
  obtain ⟨hB, hA0, hF, hT, hstk, ho, hno, hvo, hbdo, hgbdo, htc, hmo, hqP, hpsP, hbufP, hhpP,
    haP, hfP, htP, hstP, houtP, hhP, hnoP, hvOP, hbdOP, hgbdOP, htcP, hmoP, hohP, ho2P,
    hom2P⟩ := hAr
  have hVA := hI.va
  have hV := hVA.1
  have hAd := hR.addrs
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : q.getD i 0 < S.capN := by rw [hI.capN]; exact hyS0.1
  have hyq : q.getD i 0 ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  obtain ⟨hya, hyl, -, -, -, -, -⟩ := hI.unr _ hyq
  have hq_g : q[i]'hi = q.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
  have hy_l : q.getD i 0 < S.nIsLeaf.length := by rw [hV.len_nIsLeaf]; exact hyc
  have hl_g : S.nIsLeaf[q.getD i 0]'hy_l = S.nIsLeaf.getD (q.getD i 0) 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hD := hAd.descP; have hH := hAd.hdrP; have hNL := hAd.nIsLeafP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_step; rw [hq_g] at *
  sep_apply (sbdNodeAssn_unfold L S)
  sep_step; rw [hl_g] at *; try subst lf
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step
  · -- An internal node.
    have hint' : S.nIsLeaf.getD (q.getD i 0) 0 = 0 := by assumption
    have hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0 := by rw [← hyl]; exact hint'
    have hTs := hI.turnSizes hP hi hint
    have hKC := hI.kidsCtx hP hC hR hi hint (tcLen := tc.length) (by wr_omega)
    have hpsl : ps.length = S.capN := by rw [hI.ps_len, hI.capN]
    have hpsP' : psP + S.capN < 2 ^ w := by rw [hI.capN]; exact hpsP
    have hdegB : (S.nodeHalfEdges (q.getD i 0)).length ≤ B.length := by
      have := hTs.deg; have := hC.budget hi; have := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
      have := le_dwE k (saF S0 (q.getD i 0)); wr_omega
    sep_apply (sbdAssn_unfold L S)
    sep_apply (sbdNodeAssn_unfold L S)
    sep_apply (sbdEdgeAssn_unfold L S)
    sep_apply (bfsAssn_unfold L S).symm
    sep_step
    sep_step from (⟨G, L, S, ps, q.getD i 0, B⟩ : DwKidsIn)
    sep_apply (bfsAssn_unfold L S)
    sep_apply (sbdEdgeAssn_unfold L S).symm
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    subst hm
    have hkB : (S.psKids (q.getD i 0) ps).length ≤ B_1.length := by
      have := hTs.kids_len; have := hC.budget hi
      have := dwE_le_dwStepCost k (saF S0 (q.getD i 0)); have := le_dwE k (saF S0 (q.getD i 0))
      wr_omega
    have hbufP1 : bufP + B_1.length < 2 ^ w := by wr_omega
    have htcP1 : tcP + tc.length < 2 ^ w := htcP
    sep_step
    sep_step from (⟨G, L, S, q.getD i 0, S.psKids (q.getD i 0) ps, tc, B_1⟩ : DwKidsLoopIn)
    have hch := h
    have hK := h_3
    have hM := hI.case2 hP hi hint hch
    have hR1 := hR.kids hK hch
    have hAd1 := hK.addrs
    have hH1 := hAd1.hdrP
    have htc1 := hK.tc_len
    have hcost0 := turn_cost_le (k := k) (β := 0) (n := 0) (sumE := 0) (Nat.zero_le _) hTs.deg
      hTs.kids_len hTs.kSize (Nat.zero_le _) (Nat.zero_le _)
    sep_step
    sep_apply (sbdAssn_unfold L S')
    sep_apply (sbd_list_five_eq L.hdrP S'.nodeNext S'.teNext S'.adhNext S'.vNext S'.root)
    sep_step
    sep_apply (sbd_list_five_eq L.hdrP S'.nodeNext S'.teNext S'.adhNext S'.vNext S'.root).symm
    sep_apply (sbdAssn_unfold L S').symm
    sep_step
    · -- The root: the loop is done.
      have hr : q.getD i 0 = S0.root := by rwa [← hM.root]
      obtain ⟨h0, hout, hres⟩ := hM.root_end hP hI hi hint hr hR1
      subst h0
      sep_run
      all_goals simp [dwSum]
    · -- Case 3.
      have hyr1 : q.getD i 0 ≠ S'.root := by assumption
      have hyr : q.getD i 0 ≠ S0.root := by rw [← hM.root]; exact hyr1
      have hZ := hM.case2Sizes hP hI hi hint hyr hK
      have hFC := hM.famCtx hP hC hI hi hint hyr hK hR1
      have hbud := hC.budget hi
      have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
      have hc2 := tank_le_dwStepCost k (saF S0 (q.getD i 0))
      have hTk' : dwSum S0 k (q.take i) + dwStepCost k (saF S0 (q.getD i 0)) ≤ R := by
        rw [← dwSum_take S0 k hi]; exact hTk
      have hpsl1 : ps.length = S'.capN := by rw [hI.ps_len, hM.capN]
      have hbw : dwBlkWords (2 * 2 ^ (2 * k)) (2 * k) (dwE k (saF S0 (q.getD i 0))) ≤ R := by
        unfold dwBlkWords; wr_omega
      have hwE : dwE k (saF S0 (q.getD i 0)) +
          dwBlkWords (2 * 2 ^ (2 * k)) (2 * k) (dwE k (saF S0 (q.getD i 0))) + 23 < 2 ^ w := by
        unfold dwBlkWords; have := hC.wM; wr_omega
      have n1 := hZ.n_le; have n2 := hZ.e_le; have n3 := hZ.deg_le
      have htc1' : 2 * lsSumInc S'.hg.toHGraph (S'.childArena (q.getD i 0)) ≤ tc'.length := by
        rw [htc1]; wr_omega
      have hpsP1 : psP + S'.capN < 2 ^ w := by rw [hM.capN]; exact hpsP
      have htcP2 : tcP + tc'.length < 2 ^ w := by rw [htc1]; exact htcP
      have hadh1 : ∀ hV : S'.Valid G, hV.toSBD.adhSize ≤ 2 * k := hM.adh
      have hVA1 := hK.va; have hya1 := hK.ya; have hyl1 := hK.yl; have hyc1 := hK.yc
      have hβ : S'.hg.toHGraph.lam (S'.childArena (q.getD i 0)).toFinset ≤ 2 * k :=
        (lam_childArena_le hVA1 ⟨_, hyc1, hya1⟩ hyr1 hyl1).trans (hadh1 hVA1.1)
      have hcost := turn_cost_le hβ hTs.deg hTs.kids_len hTs.kSize n1 n2
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; exact absurd hP.top.head hyr
        · exact h0
      have hblk := dwBlkWords_mono (NB := 2 * 2 ^ (2 * k)) (kk := 2 * k) n1
      have hc2' : dwBlkWords (2 * 2 ^ (2 * k)) (2 * k) (dwE k (saF S0 (q.getD i 0))) ≤
          dwStepCost k (saF S0 (q.getD i 0)) := hc2
      sep_step from (⟨G, L, S', q.getD i 0, 2 * k, 2 * 2 ^ (2 * k), dwE k (saF S0 (q.getD i 0)), ps,
        b, R, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut, tc', mapOut⟩ : DwCase3In)
      have hok := ‹DwSplitOk w _ _ _ _›
      obtain ⟨hInv, hRes⟩ := hM.case3_end hP hI hi hint hyr hK hR1 rfl rfl rfl rfl hok
        ‹2 ≤ D.length → _ = _› ‹D.length ≤ 1 → _ = _›
      have hpsl' : ps'.length = ps.length := by
        rcases Nat.lt_or_ge D.length 2 with h2 | h2
        · rw [‹D.length ≤ 1 → ps' = ps› (by wr_omega)]
        · rw [‹2 ≤ D.length → ps' = _› h2, List.length_set]
      sep_run
      all_goals exact fun _ => hInv
  · -- A leaf.
    have hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0 := by rwa [← hyl]
    obtain ⟨hi0, hInv, hRes⟩ := hI.leaf_end hP hR hi hl
    have hTk1 := dwSum_take S0 k hi
    have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
    sep_run

end SBDState

end MinorDecomp
