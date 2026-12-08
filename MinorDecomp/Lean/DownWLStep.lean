module

public import MinorDecomp.Lean.DownWLTurnPost
public import MinorDecomp.Lean.DownWLKids
public import MinorDecomp.Lean.DownWLKidsProg
import MinorDecomp.Wram.FastArithHook

/-!
# One turn of the loop of Lemma 9.9

The turn of the node `y = q[i]`. A leaf is skipped. For an internal node, `dwPsKids` lists the
half-edges of `y` towards its children in `P_s` and `dwKids` contracts these children into `y`
(Case 2). At the root the loop is then done. At another node, `dwCase3` splits `y` into parts
(Lemma 9.6 / Lemma 9.2 and Lemma 8.3) and puts `y` into `P_s` when there are at least two parts
(Case 3).

`dwStep_meets_gen` unifies the proofs of Lemma 9.9 (`dwStep_meets`) and Lemma 9.2 (`scStep_meets`),
keeping the scratch work areas folded in `DwScr.assn`.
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

/-- The input of `dwStep`: the start `S₀` of the loop with its order `q`, the turn `i`, the store
`S` and the flags `ps` before the turn, the tank at `b` of `R` words, and the scratch work areas
`dw` (with size parameter `dw.M`). -/
structure DwStepIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S0 : SBDState
  q : List ℕ
  i : ℕ
  S : SBDState
  ps : List ℕ
  b : ℕ
  R : ℕ
  dw : DwScr

/-- Generic turn specification shared by Lemma 9.9 (`dwStepSpec`) and Lemma 9.2 (`scStepSpec`). -/
def dwStepSpecGen (w : ℕ)
    (Pre : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → Prop)
    (Inv : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → ℕ → SBDState → List ℕ → Prop)
    (Out : HGraph ℕ ℕ → ℕ → SBDState → Prop) : Spec DwStepIn where
  pre := fun x args =>
    ⨆ (qP : ℕ) (psP : ℕ) (hpP : ℕ),
      ⌜args = [x.L.descP, qP, x.i, psP, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        Pre x.G x.k x.S0 x.q ∧ DwCtx w x.k x.S0 x.q x.dw.M ∧ x.i < x.q.length ∧
        Inv x.G x.k x.S0 x.q (x.i + 1) x.S x.ps ∧
        DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop (x.i + 1))) x.S ∧
        dwSum x.S0 x.k (x.q.take (x.i + 1)) ≤ x.R ∧ x.b + x.R < 2 ^ w ∧
        qP + x.q.length < 2 ^ w ∧ psP + x.S0.capN < 2 ^ w ∧ hpP < 2 ^ w ∧ x.dw.Ok w⌝ *
      sbdAssn x.L x.S * Assn.list qP x.q * Assn.list psP x.ps * (hpP ↦ x.b) *
      Assn.tank x.b x.R * x.dw.assn
  post := fun x args r =>
    ⨆ (qP : ℕ) (psP : ℕ) (hpP : ℕ) (S' : SBDState) (ps' : List ℕ) (b' : ℕ) (R' : ℕ),
      ⌜args = [x.L.descP, qP, x.i, psP, x.dw.bufP, 2 * x.k, 2 * 2 ^ (2 * x.k), hpP,
          x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP, x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP,
          x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP, x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        r = 0 ∧ (0 < x.i → Inv x.G x.k x.S0 x.q x.i S' ps') ∧ (x.i = 0 → Out x.G x.k S') ∧
        DwRes x.L w x.S0 (dwSum x.S0 x.k (x.q.drop x.i)) S' ∧
        dwSum x.S0 x.k (x.q.take x.i) ≤ R' ∧ b' + R' < 2 ^ w ∧ ps'.length = x.ps.length⌝ *
      sbdAssn x.L S' * Assn.list qP x.q * Assn.list psP ps' * (hpP ↦ b') *
      Assn.tank b' R' * x.dw.assn

/-- **One turn of Lemma 9.9.** -/
abbrev dwStepSpec (w : ℕ) : Spec DwStepIn :=
  dwStepSpecGen w DwPre DwInv DwOut

set_option maxHeartbeats 2000000 in
theorem dwStep_meets_gen {w : ℕ} {p : Program} {f psKidsP kidsP case3P : ℕ}
    {Pre : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → Prop}
    {Inv : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → ℕ → SBDState → List ℕ → Prop}
    {Mid : HGraph ℕ ℕ → ℕ → SBDState → List ℕ → ℕ → SBDState → List ℕ → Prop}
    {Out : HGraph ℕ ℕ → ℕ → SBDState → Prop}
    {Extra : ℕ → Prop}
    {PostOk : DwSplitIn → List (List ℕ) → SBDState → List ℕ → Prop}
    {βFn : SBDState → ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (dwStep psKidsP kidsP case3P))
    (hpsk : Meets w p psKidsP ((dwPsKidsSpec w).withCost fun x _ =>
      80 * (x.S.nodeHalfEdges x.y).length + 30))
    (hkids : Meets w p kidsP ((dwKidsSpec w).withCost fun x _ =>
      700 * x.S0.kSize x.hs + 1400 * x.hs.length + 30))
    (hc3 : Meets w p case3P ((dwCase3SpecGen w Extra PostOk).withCost fun x _ =>
      dwSplitCost (βFn x.S x.y x.kk) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100))
    (hPre_facts : ∀ {G k S0 q}, Pre G k S0 q →
      S0.ValidAdh G ∧ S0.IsTopOrder q ∧ Extra (2 * k))
    (hInv_facts : ∀ {G k S0 q i S ps}, Inv G k S0 q (i + 1) S ps →
      S.ValidAdh G ∧ S.capN = S0.capN ∧ ps.length = S0.capN ∧
        ∀ y ∈ q.take (i + 1), S.nActive.getD y 0 = 1 ∧ S.nIsLeaf.getD y 0 = S0.nIsLeaf.getD y 0)
    (hInv_turnSizes : ∀ {G k S0 q i S ps}, Pre G k S0 q → Inv G k S0 q (i + 1) S ps →
      i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 →
      TurnSizes G k S0 S (q.getD i 0) ps)
    (hInv_kidsCtx : ∀ {G L k S0 q M i S ps tcLen}, Pre G k S0 q → DwCtx w k S0 q M →
      Inv G k S0 q (i + 1) S ps → DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S →
      i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 → 2 * M ≤ tcLen →
      KidsCtx w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen)
    (hInv_case2 : ∀ {G k S0 q i S S1 ps}, Pre G k S0 q → Inv G k S0 q (i + 1) S ps →
      i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 →
      ContractChain G S (q.getD i 0) (S.psKids (q.getD i 0) ps) S1 →
      Mid G k S0 q i S1 ps)
    (hMid_facts : ∀ {G k S0 q i S1 ps}, Mid G k S0 q i S1 ps →
      S1.root = S0.root ∧ S1.capN = S0.capN ∧ ∀ hV : S1.Valid G, hV.toSBD.adhSize ≤ 2 * k)
    (hMid_root : ∀ {G L k S0 q i S S1 ps}, Pre G k S0 q → Inv G k S0 q (i + 1) S ps →
      Mid G k S0 q i S1 ps → i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 →
      q.getD i 0 = S0.root →
      DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
        S.kDeg (S.psKids (q.getD i 0) ps)) S1 →
      i = 0 ∧ Out G k S1 ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S1)
    (hMid_sizes : ∀ {G L k S0 q i S S1 ps tcLen tc}, Pre G k S0 q → Inv G k S0 q (i + 1) S ps →
      Mid G k S0 q i S1 ps → i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 →
      q.getD i 0 ≠ S0.root →
      KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
        (S.psKids (q.getD i 0) ps).length S1 tc →
      Case2Sizes k S0 S1 (q.getD i 0))
    (hMid_fam : ∀ {G L k S0 q M i S S1 ps tcLen tc}, Pre G k S0 q → DwCtx w k S0 q M →
      Inv G k S0 q (i + 1) S ps → Mid G k S0 q i S1 ps →
      i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 → q.getD i 0 ≠ S0.root →
      KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
        (S.psKids (q.getD i 0) ps).length S1 tc →
      DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
        S.kDeg (S.psKids (q.getD i 0) ps)) S1 →
      DwFamCtx w S1 (q.getD i 0) (S1.childArena (q.getD i 0)).length
        (lsSumInc S1.hg.toHGraph (S1.childArena (q.getD i 0))))
    (hMid_β : ∀ {G k S1 y}, S1.ValidAdh G → y < S1.capN → S1.nActive.getD y 0 = 1 →
      y ≠ S1.root → S1.nIsLeaf.getD y 0 = 0 → (∀ hV : S1.Valid G, hV.toSBD.adhSize ≤ 2 * k) →
      βFn S1 y (2 * k) ≤ 2 * k)
    (hMid_c3 : ∀ {G L k S0 q i S S1 S2 ps ps' tcLen tc x D nodeOut'},
      Pre G k S0 q → Inv G k S0 q (i + 1) S ps → Mid G k S0 q i S1 ps →
      i < q.length → S0.nIsLeaf.getD (q.getD i 0) 0 = 0 → q.getD i 0 ≠ S0.root →
      KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
        (S.psKids (q.getD i 0) ps).length S1 tc →
      DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
        S.kDeg (S.psKids (q.getD i 0) ps)) S1 →
      x.G = G → x.L = L → x.S = S1 → x.y = q.getD i 0 → x.kk = 2 * k →
      PostOk x D S2 nodeOut' →
      (2 ≤ D.length → ps' = ps.set (q.getD i 0) 1) → (D.length ≤ 1 → ps' = ps) →
      Inv G k S0 q i S2 ps' ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S2)
    (hInv_leaf : ∀ {G L k S0 q i S ps}, Pre G k S0 q → Inv G k S0 q (i + 1) S ps →
      DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S → i < q.length →
      S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0 →
      0 < i ∧ Inv G k S0 q i S ps ∧ DwRes L w S0 (dwSum S0 k (q.drop i)) S) :
    Meets w p f ((dwStepSpecGen w Pre Inv Out).withCost fun x _ =>
      dwStepCost x.k (saF x.S0 (x.q.getD x.i 0))) := by
  sep_enter ⟨G, L, k, S0, q, i, S, ps, b, R, dw⟩ with hP hC hi hI hR hTk hbR hqP hpsP hhpP hdwOk
  have hdwOk0 := hdwOk
  obtain ⟨hbufP, -, -, -, -, -, -, -, -, -, -, htcP, -, -, ho2P, -⟩ := hdwOk0
  obtain ⟨hPreVA, hPreTop, hExtraK⟩ := hPre_facts hP
  obtain ⟨hVA, hIcapN, hIpsl, hIunr⟩ := hInv_facts hI
  have hV := hVA.1
  have hAd := hR.addrs
  have hyS0 := hPreTop.lt_nodeNext hPreVA.1 (getD_mem hi)
  have hyc : q.getD i 0 < S.capN := by rw [hIcapN]; exact hyS0.1
  have hyq : q.getD i 0 ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  obtain ⟨hya, hyl⟩ := hIunr _ hyq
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
  sep_step; rw [hl_g] at *; subst lf
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step
  · -- An internal node.
    have hint' : S.nIsLeaf.getD (q.getD i 0) 0 = 0 := by assumption
    have hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0 := by rw [← hyl]; exact hint'
    have hTs := hInv_turnSizes hP hI hi hint
    have hKC := hInv_kidsCtx hP hC hI hR hi hint (tcLen := 2 * dw.M) le_rfl
    have hpsl : ps.length = S.capN := by rw [hIpsl, hIcapN]
    have hpsP' : psP + S.capN < 2 ^ w := by rw [hIcapN]; exact hpsP
    sep_apply (dw.assn_eq)
    sep_apply (dw_block_eq_list dw.bufP dw.M)
    rename' l => B
    have hBlen : B.length = dw.M := by assumption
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
    have hbufP1 : dw.bufP + B_1.length < 2 ^ w := by wr_omega
    sep_apply (dw.c3Assn_eq)
    sep_apply (dw.kidsAssn_eq)
    sep_apply (dw_block_eq_list dw.tcP (2 * dw.M))
    sep_apply (dw_block_two_eq dw.o2P)
    rename' l => tc
    have htclen : tc.length = 2 * dw.M := by assumption
    have htcP1 : dw.tcP + tc.length < 2 ^ w := by wr_omega
    have hKC' : KidsCtx w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tc.length := by
      rw [htclen]; exact hKC
    sep_step
    sep_step from (⟨G, L, S, q.getD i 0, S.psKids (q.getD i 0) ps, tc, B_1⟩ : DwKidsLoopIn)
    have hch : ContractChain G S (q.getD i 0) (S.psKids (q.getD i 0) ps) S' := by assumption
    have hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tc.length
        (S.psKids (q.getD i 0) ps).length S' tc' := by assumption
    have hM := hInv_case2 hP hI hi hint hch
    obtain ⟨hMroot, hMcapN, hMadh⟩ := hMid_facts hM
    have hR1 := hR.kids hK hch
    have hAd1 := hK.addrs
    have hH1 := hAd1.hdrP
    have htc1 := hK.tc_len
    sep_apply (Assn.list_le_block (a := dw.tcP) (l := tc') (n := 2 * dw.M) (by wr_omega))
    sep_apply (dw_cells_le_block_two dw.o2P _ _)
    sep_apply (dw.kidsAssn_eq).symm
    sep_apply (dw.c3Assn_eq).symm
    sep_apply (Assn.list_le_block (a := dw.bufP) (l := B_1) (n := dw.M) (by wr_omega))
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
      have hr : q.getD i 0 = S0.root := by rwa [← hMroot]
      obtain ⟨h0, hout, hres⟩ := hMid_root hP hI hM hi hint hr hR1
      subst h0
      sep_apply (dw.assn_eq).symm
      sep_run
      all_goals simp [dwSum]
    · -- Case 3.
      have hyr1 : q.getD i 0 ≠ S'.root := by assumption
      have hyr : q.getD i 0 ≠ S0.root := by rw [← hMroot]; exact hyr1
      have hZ := hMid_sizes hP hI hM hi hint hyr hK
      have hFC := hMid_fam hP hC hI hM hi hint hyr hK hR1
      have hbud := hC.budget hi
      have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
      have hc2 := tank_le_dwStepCost k (saF S0 (q.getD i 0))
      have hTk' : dwSum S0 k (q.take i) + dwStepCost k (saF S0 (q.getD i 0)) ≤ R := by
        rw [← dwSum_take S0 k hi]; exact hTk
      have hpsl1 : ps.length = S'.capN := by rw [hIpsl, hMcapN]
      have hbw : dwBlkWords (2 * 2 ^ (2 * k)) (2 * k) (dwE k (saF S0 (q.getD i 0))) ≤ R := by
        unfold dwBlkWords; wr_omega
      have hwE : dwE k (saF S0 (q.getD i 0)) +
          dwBlkWords (2 * 2 ^ (2 * k)) (2 * k) (dwE k (saF S0 (q.getD i 0))) + 23 < 2 ^ w := by
        unfold dwBlkWords; have := hC.wM; wr_omega
      have n1 := hZ.n_le; have n2 := hZ.e_le; have n3 := hZ.deg_le
      have hpsP1 : psP + S'.capN < 2 ^ w := by rw [hMcapN]; exact hpsP
      have hVA1 := hK.va; have hya1 := hK.ya; have hyl1 := hK.yl; have hyc1 := hK.yc
      have hβ := hMid_β hVA1 hyc1 hya1 hyr1 hyl1 hMadh
      have hcost := turn_cost_le hβ hTs.deg hTs.kids_len hTs.kSize n1 n2
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; exact absurd hPreTop.head hyr
        · exact h0
      have hblk := dwBlkWords_mono (NB := 2 * 2 ^ (2 * k)) (kk := 2 * k) n1
      have hc2' : dwBlkWords (2 * 2 ^ (2 * k)) (2 * k) (dwE k (saF S0 (q.getD i 0))) ≤
          dwStepCost k (saF S0 (q.getD i 0)) := hc2
      sep_step from (⟨G, L, S', q.getD i 0, 2 * k, 2 * 2 ^ (2 * k), dwE k (saF S0 (q.getD i 0)), ps,
        b, R, dw⟩ : DwCase3In)
      obtain ⟨xs, nodeOut', hxG, hxL, hxS, hxy, hxk, hok⟩ :=
        ‹∃ (xs : DwSplitIn) (nodeOut' : List ℕ), _›
      obtain ⟨hInv, hRes⟩ := hMid_c3 hP hI hM hi hint hyr hK hR1 hxG hxL hxS hxy hxk hok
        ‹2 ≤ D.length → _ = _› ‹D.length ≤ 1 → _ = _›
      have hpsl' : ps'.length = ps.length := by
        rcases Nat.lt_or_ge D.length 2 with h2 | h2
        · rw [‹D.length ≤ 1 → ps' = ps› (by wr_omega)]
        · rw [‹2 ≤ D.length → ps' = _› h2, List.length_set]
      sep_apply (dw.assn_eq).symm
      sep_run
      all_goals exact fun _ => hInv
  · -- A leaf.
    have hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0 := by rwa [← hyl]
    obtain ⟨hi0, hInv, hRes⟩ := hInv_leaf hP hI hR hi hl
    have hTk1 := dwSum_take S0 k hi
    have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
    sep_run

theorem dwStep_meets {w : ℕ} {p : Program} {f psKidsP kidsP case3P : ℕ}
    (hp : p.procs[f]? = some (dwStep psKidsP kidsP case3P))
    (hpsk : Meets w p psKidsP ((dwPsKidsSpec w).withCost fun x _ =>
      80 * (x.S.nodeHalfEdges x.y).length + 30))
    (hkids : Meets w p kidsP ((dwKidsSpec w).withCost fun x _ =>
      700 * x.S0.kSize x.hs + 1400 * x.hs.length + 30))
    (hc3 : Meets w p case3P ((dwCase3Spec w).withCost fun x _ =>
      dwSplitCost (x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100)) :
    Meets w p f ((dwStepSpec w).withCost fun x _ => dwStepCost x.k (saF x.S0 (x.q.getD x.i 0))) :=
  dwStep_meets_gen (Mid := DwMid) (βFn := fun S y _ => S.hg.toHGraph.lam (S.childArena y).toFinset)
    hp hpsk hkids hc3
    (fun hP => ⟨hP.va, hP.top, trivial⟩)
    (fun hI => ⟨hI.va, hI.capN, hI.ps_len, fun y hy =>
      ⟨(hI.unr y hy).1, (hI.unr y hy).2.1⟩⟩)
    (fun hP hI hi hint => hI.turnSizes hP hi hint)
    (fun hP hC hI hR hi hint htc => hI.kidsCtx hP hC hR hi hint htc)
    (fun hP hI hi hint hch => hI.case2 hP hi hint hch)
    (fun hM => ⟨hM.root, hM.capN, hM.adh⟩)
    (fun hP hI hM hi hint hr hR1 => hM.root_end hP hI hi hint hr hR1)
    (fun hP hI hM hi hint hyr hK => hM.case2Sizes hP hI hi hint hyr hK)
    (fun hP hC hI hM hi hint hyr hK hR1 => hM.famCtx hP hC hI hi hint hyr hK hR1)
    (fun hVA hyc hya hyr hyl hadh =>
      (lam_childArena_le hVA ⟨_, hyc, hya⟩ hyr hyl).trans (hadh hVA.1))
    (fun hP hI hM hi hint hyr hK hR1 hxG hxL hxS hxy _ hok hps1 hps2 =>
      hM.case3_end hP hI hi hint hyr hK hR1 hxG hxL hxS hxy hok hps1 hps2)
    (fun hP hI hR hi hl => hI.leaf_end hP hR hi hl)

end SBDState

end MinorDecomp
