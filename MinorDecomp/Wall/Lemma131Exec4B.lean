module

public import MinorDecomp.Wall.Lemma131Exec4BMath
public import MinorDecomp.Wall.Lemma131BudgetProof
import MinorDecomp.Wram.FastArithHook

/-!
# Stage-4B Executor Proofs (`l131Stage4BHi_meets`, `l131Stage4B_meets`) for Lemma 13.1

Proves the Word-RAM separation-logic specifications for `l131Stage4BHi` and `l131Stage4B`
(`l131RunPhase4Edges`, `l131RunPhase4Soc`, `l131RunPhase4Rend`) for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

/-! ## 1. Separation-Logic Helpers -/

private lemma free_split_e4b (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma e4b_weaken_list {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A B : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : A.prod ≤ B.prod * Assn.gc) (hSE : SE w p names l c B s Q) :
    SE w p names l c A s Q := by
  refine (Tri.gc_pre hSE).mono_pre fun ρ => ?_
  calc ⌜ρ = argRegs l⌝ * $ c * A.prod
      ≤ ⌜ρ = argRegs l⌝ * $ c * (B.prod * Assn.gc) := Assn.mul_le_mul_of_le le_rfl h
    _ = _ := by ac_rfl

private lemma e4b_drop_right (aKeep aDrop : Assn) [Affine aDrop] :
    aKeep * aDrop ≤ aKeep * Assn.gc :=
  c1_sep_drop_right aKeep aDrop

private lemma e4b_assoc20 (c a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : Assn) :
    c * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * (a9 * (a10 * (a11 * (a12 *
      (a13 * (a14 * (a15 * (a16 * (a17 * (a18 * (a19 * a20))))))))))))))))))) =
    c * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 *
      a13 * a14 * a15 * a16 * a17 * a18 * a19 * a20) := by ac_rfl

private lemma e4b_fullEnc_irrel (M : NodeMap) (outerW fEW : ℕ) (omE ceV idxs cf2 vTW : List ℕ)
    (nC : ℕ) (fP fV fE : ℕ → List ℕ) (capR p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : ℕ) :
    (L131WorkRendInput.mk M outerW fEW omE ceV idxs cf2 vTW nC fP fV fE capR
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15).fullEnc =
    (L131WorkRendInput.mk M outerW fEW omE ceV idxs cf2 vTW nC fP fV fE capR
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).fullEnc := rfl

private lemma e4b_pre_rearr
    (aG aZ aMz aCA0 aCA1 aCA2 aD aTrScr aS2 aMeta aPtr aP2 aRef aS3A aOutA aOutL aOutF1
     aS3B aPeP aRes3B aVOut aOutSph aS4A aOutB2 aOutF2 aPostP aKAnn aVOut4
     aCTG aPO aVO aEO aOmE aGws aCeE aOmM aCeV aRsph aMap aOmW aOnW aAnn aCF2 aVsW aVTW
     aF1 aF2 aF3 aF4 : Assn) :
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2) * aD * aTrScr * aS2 * aMeta * aPtr * aP2 * aRef *
      aS3A * aOutA * aOutL * aOutF1 * aS3B * aPeP * aRes3B * aVOut * aOutSph *
      aS4A * aOutB2 * aOutF2 * aPostP * aKAnn * aVOut4 *
      aCTG * (aPO * aVO * aEO) * aOmE * aGws * aCeE * aOmM * aCeV * aRsph *
      aMap * aOmW * aOnW * aAnn * aCF2 * aVsW * aVTW * (aF1 * aF2 * aF3 * aF4) =
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2 * aD * aTrScr * aOutA * aOutL * aOutF1 *
      aVOut * aOutSph * aOutB2 * aOutF2 * aVOut4 * aPO * aVO * aOmE * aGws *
      aOmM * aCeV * aRsph * aMap * aOmW * aOnW * aCF2 * aVsW * aVTW) *
      (aS2 * (aS3A * (aS3B * (aS4A * (aMeta * (aP2 * (aPtr * (aRef * (aPeP * (aRes3B *
        (aPostP * (aKAnn * ((aCeE * aAnn * aEO * aCTG) * (aF1 * (aF2 * (aF3 * aF4)))))))))))))))) := by
  ac_rfl

private lemma e4b_mid_rearr
    (aG aZ aMz aCA0 aCA1 aCA2 aD aTrScr aOutA aOutL aOutF1 aVOut aOutSph aOutB2 aOutF2 aVOut4
     aPO aVO aOmE aGws aOmM aCeV aRsph aMap aOmW aOnW aCF2 aVsW aVTW
     aS2 aS3A aS3B aS4A aP2 aMeta aPtr aRef aPeP aRes3B aPostP aKAnn
     aCeE aAnn aEO aCTG aEPtrs aMW aEW aETW aWBO aFreeS : Assn) :
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2 * aD * aTrScr * aOutA * aOutL * aOutF1 *
      aVOut * aOutSph * aOutB2 * aOutF2 * aVOut4 * aPO * aVO * aOmE * aGws *
      aOmM * aCeV * aRsph * aMap * aOmW * aOnW * aCF2 * aVsW * aVTW) *
      aS2 * aS3A * aS3B * aS4A * aP2 *
      (aMeta * aPtr * aRef * aPeP * aRes3B * aPostP * aKAnn) *
      (aCeE * aAnn * aEO * aCTG) * aEPtrs * aMW * aEW * aETW * aWBO * aFreeS =
    ((aZ * aMz * aCA0 * aCA1 * aCA2 * aD * aTrScr * aP2 * aS3A * aOutA * aOutF1 *
       aOutSph * aRsph * aGws * aOmM * aVsW * aOnW * aETW) *
      aS2 * aS3B * aS4A *
      (aMeta * aOutL * aPostP * aVOut4 * aEPtrs * aMW) *
      (aG * aEW * aVTW * aOmW) *
      aRef * aPeP * aVOut * aOutB2 * aOutF2 * aKAnn *
      aMap * aOmE * aCeV * aAnn * aPO * aVO * aWBO * aCF2 * aFreeS) *
    (aPtr * aRes3B * aCeE * aEO * aCTG) := by
  ac_rfl

private lemma e4b_post_rearr
    (aZ aMz aCA0 aCA1 aCA2 aD aTrScr aP2 aS3A aOutA aOutF1 aOutSph aRsph aGws aOmM aVsW aOnW aETW
     aS2 aS3B aS4A aS4B aMeta aOutL aPeP aVOut aPostP aVOut4 aEPtrs aMW aOutS aOutR aG aEW aVTW aSw aRw : Assn) :
    (aZ * aMz * aCA0 * aCA1 * aCA2 * aD * aTrScr * aP2 * aS3A * aOutA * aOutF1 *
      aOutSph * aRsph * aGws * aOmM * aVsW * aOnW * aETW) *
      aS2 * aS3B * aS4A * aS4B * aMeta * aOutL * aPeP * aVOut * aPostP * aVOut4 *
      aEPtrs * aMW * aOutS * aOutR * aG * aEW * aVTW * aSw * aRw =
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2) * aD * aTrScr * aS2 * aMeta * aP2 *
      aS3A * aOutA * aOutL * aOutF1 * aS3B * aPeP * aVOut * aOutSph *
      aS4A * aPostP * aVOut4 * aS4B * aEPtrs * aMW * aOutS * aOutR *
      aRsph * aGws * aSw * aRw * aVsW * aVTW * aEW * aETW * aOnW * aOmM := by
  ac_rfl

/-! ## 2. Proof of `l131Stage4BHi_meets` -/

public theorem l131Stage4BHi_meets {w : ℕ} {p : Program} {f socP rendP : ℕ}
    (hp : p.procs[f]? = some (l131Stage4BHi socP rendP))
    (hSoc : Meets w p socP ((l131RunPhase4SocSpec w).withCost fun u _ =>
      l131RunPhase4SocCost u.es.edges_work.length u.es.omW.length))
    (hRend : Meets w p rendP ((l131RunPhase4RendSpec w).withCost fun u _ =>
      l131RunPhase4RendCost u.wr.capR u.wr.idxs.length)) :
    Meets w p f ((l131Stage4BHiSpec w).withCost fun u _ =>
      l131RunPhase4SocCost u.sS.es.edges_work.length u.sS.es.omW.length +
      l131RunPhase4RendCost u.sR.wr.capR u.sR.wr.idxs.length + 220) := by
  sep_enter u with hL hP
  rcases hL with ⟨hpRBuf, hpTr, hp4Post, hp4V, hp4E, houtL, hpostP, hvOut4, hePtrs, hpVTW, hvTW, hpVOut⟩
  rcases hP with ⟨hmL, hoL, hppL, hv4L, heL, hSM, hrL, hpeL, hvL, hob2L, hof2L, hRM,
    hGv, hvTWL, hEWe, hOmW, hVTW, hlenS, hvsLt, hMwL, hOmEL, hCeVL, hOutW, hk1, hfEW,
    hCFL, hIdxs, hFullLe, hpS2, hpS3B, hpS4A, hpBuf, hpMeta, hpRef, hpTrB, hp3B1, hpVOutB,
    hp4P2, hp4PostB, hp4VB, hp4EB, hpSocB, hpRendB, hpG, hpEW, hpVTWB, hpOmW, hpSw,
    hpWT0, hpWT1, hpWT2, hpWLab, hpOm, hpCV, hpAnn, hpPO, hpPD, hpVO, hpVD, hpWBO, hpWBD, hpCF2⟩
  sep_step; (try subst pP2A)
  sep_step; (try subst pP2B)
  sep_step; (try subst p3B1)
  sep_step; (try subst p3BV)
  sep_step; (try subst pVOut); rw [← hpVOut]
  sep_step; (try subst p4P2)
  sep_step; (try subst p4Post)
  sep_step; (try subst p4V)
  let F_soc : Assn :=
    Assn.list u.pS2 [u.pWD, u.sS.pMeta, u.sR.pRef12, u.pNext2] *
    Assn.list u.pS3B [u.sR.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [u.sR.p4P2, u.sS.p4Post, u.sS.p4V, u.pNext4A] *
    Assn.list u.sR.pRef12 u.sR.refW * Assn.list (u.sR.p3B1 + 15) u.sR.pePtrs *
    Assn.list u.sR.pVOut u.sR.vOut * Assn.list (u.sR.p4P2 + 22) u.sR.outB2 *
    Assn.list (u.sR.p4P2 + 32) u.sR.outF2 * Assn.list (u.sR.p4Post + 14) [u.sR.wr.idxs.length] *
    l131MapPrefixAssn u.sR.wr.pWT0 u.sR.wr.pWT1 u.sR.wr.pWT2 u.sR.wr.pWLab u.sR.wr.M_work0 *
    Assn.list u.sR.wr.pOm u.sR.wr.omE * Assn.list u.sR.wr.pCV u.sR.wr.ceV *
    Assn.list u.sR.wr.pAnn u.sR.wr.idxs *
    Assn.adj u.sR.wr.pPO u.sR.wr.pPD u.sR.wr.nC u.sR.wr.fP *
    Assn.adj u.sR.wr.pVO u.sR.wr.pVD u.sR.wr.nC u.sR.wr.fV *
    Assn.adj u.sR.wr.pWBO u.sR.wr.pWBD (u.sR.wr.idxs.length + 1) u.sR.wr.fE *
    Assn.list u.sR.wr.pCF2 u.sR.wr.cellFace *
    Assn.free u.pBuf 4 * Assn.free u.sR.pBuf (l131RunPhase4RendSpace u.sR.wr.capR)
  refine e4b_weaken_list (B := [
    F_soc,
    l131EmitSocDescAssn u.sS.pMeta u.sS.pP3Tr u.sS.p4Post u.sS.p4V u.sS.p4E
      u.sS.metaW u.sS.outL u.sS.postPtrs u.sS.vOut4 u.sS.ePtrs u.sS.es.edges_work.length,
    l131EmitSocReadAssn u.sS.es,
    Assn.free u.sS.pSwork u.sS.es.capS,
    Assn.free u.sS.pBuf 9]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_soc]
    refine le_trans ?_ (Assn.le_mul_gc _)
    exact (by ac_rfl : _ = _).le
  sep_step from u.sS
  (try subst p4Rend); rw [← hpRBuf]
  let F_rend : Assn :=
    Assn.list u.pS2 [u.pWD, u.sS.pMeta, u.sR.pRef12, u.pNext2] *
    Assn.list u.pS3B [u.sR.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [u.sR.p4P2, u.sS.p4Post, u.sS.p4V, u.pNext4A] *
    Assn.list u.sS.pMeta u.sS.metaW *
    Assn.list (u.sS.p4E + 18) [u.sS.es.edges_work.length] *
    Assn.list u.sS.es.pG u.sS.es.G.encode *
    Assn.list u.sS.es.pEW (u.sS.es.edges_work.map Fin.val) *
    Assn.list (u.sS.pBuf + 7) [u.sS.pSwork, 2 + 2 * u.sS.es.edges_work.length + u.sS.es.omW.length + 1] *
    Assn.list u.sS.pSwork (concreteWorkSociety u.sS.es.G u.sS.es.vs_work u.sS.es.edges_work u.sS.es.omW).encode *
    Assn.free u.pBuf 4
  refine e4b_weaken_list (B := [
    F_rend,
    l131WorkRendDescAssn u.sR.pRef12 u.sR.pP3Tr u.sR.p3B1 u.sR.pVOut u.sR.p4P2 u.sR.p4Post u.sR.p4V u.sR.p4E
      u.sR.refW u.sR.outL u.sR.pePtrs u.sR.vOut u.sR.outB2 u.sR.outF2 u.sR.postPtrs u.sR.vOut4 u.sR.ePtrs u.sR.wr.idxs.length,
    l131WorkRendReadAssn u.sR.wr,
    Assn.free u.sR.pBuf (l131RunPhase4RendSpace u.sR.wr.capR)]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_soc, F_rend]
    unfold l131EmitSocDescAssn l131EmitSocReadAssn l131WorkRendDescAssn l131WorkRendReadAssn
    rw [hpTr, hp4Post, hp4V, hp4E, houtL, hpostP, hvOut4, hePtrs, hpVTW, hvTW]
    refine le_trans ?_ (e4b_drop_right _ (Assn.list u.sS.es.pOmW u.sS.es.omW))
    exact (by ac_rfl : _ = _).le
  have hpVTW_r : u.sR.wr.pVTW + u.sR.wr.vToWork.length < 2 ^ w := by
    rw [hpVTW, hvTW, hvTWL]; exact hpVTWB
  rw [← hpTr, ← hp4Post, ← hp4V, ← hp4E]
  sep_step from u.sR
  (try subst pNext)
  let F_st : Assn :=
    Assn.list u.pS2 [u.pWD, u.sS.pMeta, u.sR.pRef12, u.pNext2] *
    Assn.list u.pS3B [u.sR.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [u.sR.p4P2, u.sS.p4Post, u.sS.p4V, u.pNext4A] *
    Assn.list u.sS.pMeta u.sS.metaW *
    Assn.list (u.sS.pP3Tr + 10) u.sS.outL *
    Assn.list (u.sR.p3B1 + 15) u.sR.pePtrs *
    Assn.list u.sR.pVOut u.sR.vOut *
    Assn.list (u.sS.p4Post + 8) u.sS.postPtrs *
    Assn.list (u.sS.p4V + 10) u.sS.vOut4 *
    Assn.list (u.sS.p4E + 8) u.sS.ePtrs *
    Assn.list (u.sS.p4E + 18) [u.sS.es.edges_work.length] *
    Assn.list (u.sS.pBuf + 7) [u.sS.pSwork, 2 + 2 * u.sS.es.edges_work.length + u.sS.es.omW.length + 1] *
    Assn.list (u.sR.pBuf + 24) [u.sR.pBuf + 26, u.sR.wr.fullEnc.length] *
    Assn.list u.sS.es.pG u.sS.es.G.encode *
    Assn.list u.sS.es.pEW (u.sS.es.edges_work.map Fin.val) *
    Assn.list u.sS.es.pVTW u.sS.es.vToWork *
    Assn.list u.sS.pSwork (concreteWorkSociety u.sS.es.G u.sS.es.vs_work u.sS.es.edges_work u.sS.es.omW).encode *
    Assn.list (u.sR.pBuf + 26) u.sR.wr.fullEnc
  refine e4b_weaken_list (B := [F_st, Assn.free u.pBuf 4]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_rend, F_st]
    unfold l131WorkRendDescAssn l131WorkRendReadAssn
    rw [hpTr, hp4Post, hp4V, hp4E, houtL, hpostP, hvOut4, hePtrs, hpVTW, hvTW]
    refine le_trans ?_ (e4b_drop_right _
      (Assn.list u.sR.pRef12 u.sR.refW * Assn.list (u.sR.p4P2 + 22) u.sR.outB2 *
       Assn.list (u.sR.p4P2 + 32) u.sR.outF2 * Assn.list (u.sS.p4Post + 14) [u.sR.wr.idxs.length] *
       l131MapPrefixAssn u.sR.wr.pWT0 u.sR.wr.pWT1 u.sR.wr.pWT2 u.sR.wr.pWLab u.sR.wr.M_work0 *
       Assn.list u.sR.wr.pOm u.sR.wr.omE * Assn.list u.sR.wr.pCV u.sR.wr.ceV *
       Assn.list u.sR.wr.pAnn u.sR.wr.idxs *
       Assn.adj u.sR.wr.pPO u.sR.wr.pPD u.sR.wr.nC u.sR.wr.fP *
       Assn.adj u.sR.wr.pVO u.sR.wr.pVD u.sR.wr.nC u.sR.wr.fV *
       Assn.adj u.sR.wr.pWBO u.sR.wr.pWBD (u.sR.wr.idxs.length + 1) u.sR.wr.fE *
       Assn.list u.sR.wr.pCF2 u.sR.wr.cellFace))
    exact (by ac_rfl : _ = _).le
  sep_apply (show Assn.free u.pBuf 4 ≤ Assn.list u.pBuf [0, 0, 0, 0] from le_rfl)
  rw [hp4E]
  sep_step; sep_step; sep_step; sep_step
  sep_step
  · dsimp only [F_st]
    calc _ ≤ Assn.gc * _ :=
          Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) (by ac_rfl : _ = _).le
      _ = _ := mul_comm _ _

/-! ## 3. Core Executor Lemma (`l131Stage4B_core`) -/

private structure S4B_CoreBnds (w : ℕ) (sE : L131RunPhase4EdgesInput) (uHi : L131Stage4BHiInput)
    (pS2 pS3A pS3B pS4A pBuf pP2A pP2B pP2Ptr pP2 pP3Tr p3B1 p4Post p4E p4Soc p4Rend : ℕ)
    (n m rLen capS capR cost : ℕ) (metaW p2W : List ℕ) : Prop where
  hmL : metaW.length = 11
  hp2L : p2W.length = 12
  hm1 : metaW.getD 1 0 = n
  hm2 : metaW.getD 2 0 = m
  hp21 : p2W.getD 1 0 = rLen
  hpP2Ptr : pP2Ptr = pP2A + 11
  hpP2 : pP2 = pP2A + 21
  hcapS : capS = m + m + n + 4
  hcapS_lt : capS < 2 ^ w
  hcapR_lt : capR < 2 ^ w
  hcapR_eq : capR = l131CapR rLen n m
  hp4E : p4E = pBuf + 4
  hp4Soc : p4Soc = p4E + l131RunPhase4EdgesSpace m sE.we.ann.length capS
  hpS2 : pS2 + 4 < 2 ^ w
  hpS3A : pS3A + 3 < 2 ^ w
  hpS3B : pS3B + 4 < 2 ^ w
  hpS4A : pS4A + 4 < 2 ^ w
  hpP2A : pP2A + 11 < 2 ^ w
  hpP2B : pP2B + 12 < 2 ^ w
  hpP2_lt : pP2 + 12 < 2 ^ w
  hpP2Ptr_lt : pP2Ptr + 10 < 2 ^ w
  hp3B1 : p3B1 + 29 < 2 ^ w
  hp4Post : p4Post + 15 < 2 ^ w
  hp4E_lt : p4E + l131RunPhase4EdgesSpace m sE.we.ann.length capS < 2 ^ w
  hsE_pMeta : sE.pMeta = pP2A
  hsE_pP2Ptr : sE.pP2Ptr = pP2Ptr
  hsE_pRef12 : sE.pRef12 = pP2B
  hsE_p3B1 : sE.p3B1 = p3B1
  hsE_p4Post : sE.p4Post = p4Post
  hsE_capS : sE.we.capS = capS
  hsE_mG : sE.we.mG = m
  hsE_pBuf : sE.pBuf = p4E
  hsE_metaW : sE.metaW = metaW
  hsE_ptrL : sE.ptrW.length = 10
  hsE_refL : sE.refW.length = 12
  hsE_peL : sE.pePtrs.length = 12
  hsE_resL : sE.res3B.length = 2
  hsE_ppL : sE.postPtrs.length = 6
  hsE_match : sE.ArgsMatch
  hsE_ceE : ∀ e ∈ sE.we.ceE, e < sE.we.mG
  hsE_ann : ∀ i ∈ sE.we.ann, i < sE.we.nC ∧
    ∀ j ∈ sE.we.fE i, j < sE.we.compEdgeToG.length ∧ sE.we.compEdgeToG.getD j 0 < sE.we.mG
  hsE_2k : 2 + sE.we.ann.length < 2 ^ w
  hsE_pCeE : sE.we.pCeE + sE.we.ceE.length < 2 ^ w
  hsE_pAnn : sE.we.pAnn + sE.we.ann.length < 2 ^ w
  hsE_pEO : sE.we.pEO + sE.we.nC + 1 < 2 ^ w
  hsE_pED : sE.we.pED + start sE.we.fE sE.we.nC < 2 ^ w
  hsE_pCTG : sE.we.pCTG + sE.we.compEdgeToG.length < 2 ^ w
  huHi_link : uHi.Link
  huHi_pre : uHi.PreOk w
  huHi_pS2 : uHi.pS2 = pS2
  huHi_pTr : uHi.sS.pP3Tr = pP3Tr
  huHi_pS3B : uHi.pS3B = pS3B
  huHi_pS4A : uHi.pS4A = pS4A
  huHi_p4E : uHi.sS.p4E = p4E
  huHi_p4Soc : uHi.sS.pBuf = p4Soc
  huHi_p4Rend : uHi.sR.pBuf = p4Rend
  huHi_capR : uHi.sR.wr.capR = capR
  huHi_pBuf : uHi.pBuf = pBuf
  hcost : cost ≥ 100 +
    l131RunPhase4EdgesCost sE.we.ceE.length sE.we.ann.length
      (sE.we.ann.map fun i => (sE.we.fE i).length).sum sE.we.mG +
    (l131RunPhase4SocCost uHi.sS.es.edges_work.length uHi.sS.es.omW.length +
     l131RunPhase4RendCost uHi.sR.wr.capR uHi.sR.wr.idxs.length + 220) + 280

private lemma l131Stage4B_core {w : ℕ} {p : Program} {calcCapRP edgesP hiP : ℕ}
    (hCap : Meets w p calcCapRP ((l131CalcCapRSpec w).withCost fun _ _ => 100))
    (hEdges : Meets w p edgesP ((l131RunPhase4EdgesSpec w).withCost fun u _ =>
      l131RunPhase4EdgesCost u.we.ceE.length u.we.ann.length
        (u.we.ann.map fun i => (u.we.fE i).length).sum u.we.mG))
    (hHi : Meets w p hiP ((l131Stage4BHiSpec w).withCost fun u _ =>
      l131RunPhase4SocCost u.sS.es.edges_work.length u.sS.es.omW.length +
      l131RunPhase4RendCost u.sR.wr.capR u.sR.wr.idxs.length + 220))
    (F_pre F_keep : Assn) (Q : Outcome → Regs → Assn)
    (sE : L131RunPhase4EdgesInput) (uHi : L131Stage4BHiInput)
    (pS2 pS3A pS3B pS4A pBuf pWD pP2A pP2B pNext2 pP3Tr pP3P1 pNext3A
     p3B1 p3BV p3BE pNext3B p4P2 p4Post p4V pNext4A pP2Ptr pP2 p4E p4Soc p4Rend : ℕ)
    (n m rLen capS capR cost : ℕ) (metaW p2W : List ℕ)
    (hB : S4B_CoreBnds w sE uHi pS2 pS3A pS3B pS4A pBuf pP2A pP2B pP2Ptr pP2 pP3Tr p3B1 p4Post p4E p4Soc p4Rend
      n m rLen capS capR cost metaW p2W)
    (hMid :
      let s := sE.we; let k := s.ann.length; let pEBuf := sE.pBuf + 19
      let pEW := pEBuf + s.mG; let pETW := pEW + s.mG
      let pWBOff := pETW + s.mG + s.mG + 3
      let pWBDat := pWBOff + (k + 2) + (k + 1)
      let pSwork := pWBDat + s.mG
      let ow := workEOwnerList ⟨s.ceE, s.ann, s.nC, s.mG, s.fE, s.compEdgeToG⟩
      let es := workEdgesPref ow s.mG
      let ewOw := workEdgeOwners ow s.mG
      let sS := uHi.sS; let sR := uHi.sR; let r := sR.wr
      F_pre *
      Assn.list pS2 [pWD, pP2A, pP2B, pNext2] *
      Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
      Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
      Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
      Assn.list pP2 p2W *
      l131WorkEdgesDescAssn sE.pMeta sE.pP2Ptr sE.pRef12 sE.p3B1 sE.p4Post
        sE.metaW sE.ptrW sE.refW sE.pePtrs sE.res3B sE.postPtrs k *
      l131WorkEdgesReadAssn s *
      Assn.list (sE.pBuf + 8) (l131Phase4WorkEdgesPtrs s.mG k s.capS pEBuf) *
      Assn.list (sE.pBuf + 18) [es.length] *
      Assn.list pEW es * Assn.list pETW (eToWorkFold ow s.mG s.mG) *
      Assn.adj pWBOff pWBDat (k + 1) (bucketList ewOw es.length) *
      Assn.free pSwork s.capS ≤
      (F_keep *
       Assn.list uHi.pS2 [uHi.pWD, sS.pMeta, sR.pRef12, uHi.pNext2] *
       Assn.list uHi.pS3B [sR.p3B1, uHi.p3BV, uHi.p3BE, uHi.pNext3B] *
       Assn.list uHi.pS4A [sR.p4P2, sS.p4Post, sS.p4V, uHi.pNext4A] *
       l131EmitSocDescAssn sS.pMeta sS.pP3Tr sS.p4Post sS.p4V sS.p4E
         sS.metaW sS.outL sS.postPtrs sS.vOut4 sS.ePtrs sS.es.edges_work.length *
       l131EmitSocReadAssn sS.es *
       Assn.list sR.pRef12 sR.refW * Assn.list (sR.p3B1 + 15) sR.pePtrs *
       Assn.list sR.pVOut sR.vOut * Assn.list (sR.p4P2 + 22) sR.outB2 *
       Assn.list (sR.p4P2 + 32) sR.outF2 * Assn.list (sR.p4Post + 14) [r.idxs.length] *
       l131MapPrefixAssn r.pWT0 r.pWT1 r.pWT2 r.pWLab r.M_work0 *
       Assn.list r.pOm r.omE * Assn.list r.pCV r.ceV * Assn.list r.pAnn r.idxs *
       Assn.adj r.pPO r.pPD r.nC r.fP * Assn.adj r.pVO r.pVD r.nC r.fV *
       Assn.adj r.pWBO r.pWBD (r.idxs.length + 1) r.fE * Assn.list r.pCF2 r.cellFace *
       Assn.free sS.pSwork sS.es.capS) * Assn.gc)
    (hPost :
      let sS := uHi.sS; let s := sS.es; let sR := uHi.sR; let r := sR.wr
      let Sw := concreteWorkSociety s.G s.vs_work s.edges_work s.omW
      let lenS := 2 + 2 * s.edges_work.length + s.omW.length + 1
      let pRwork := sR.pBuf + 26
      let pEnd := sR.pBuf + l131RunPhase4RendSpace r.capR
      ∀ ρ : Regs,
        F_keep *
        Assn.list uHi.pS2 [uHi.pWD, sS.pMeta, sR.pRef12, uHi.pNext2] *
        Assn.list uHi.pS3B [sR.p3B1, uHi.p3BV, uHi.p3BE, uHi.pNext3B] *
        Assn.list uHi.pS4A [sR.p4P2, sS.p4Post, sS.p4V, uHi.pNext4A] *
        Assn.list uHi.pBuf [sS.p4E, sS.pBuf, sR.pBuf, pEnd] *
        Assn.list sS.pMeta sS.metaW * Assn.list (sS.pP3Tr + 10) sS.outL *
        Assn.list (sR.p3B1 + 15) sR.pePtrs * Assn.list sR.pVOut sR.vOut *
        Assn.list (sS.p4Post + 8) sS.postPtrs * Assn.list (sS.p4V + 10) sS.vOut4 *
        Assn.list (sS.p4E + 8) sS.ePtrs * Assn.list (sS.p4E + 18) [s.edges_work.length] *
        Assn.list (sS.pBuf + 7) [sS.pSwork, lenS] *
        Assn.list (sR.pBuf + 24) [pRwork, r.fullEnc.length] *
        Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
        Assn.list s.pVTW s.vToWork * Assn.list sS.pSwork Sw.encode * Assn.list pRwork r.fullEnc ≤
        Q (Outcome.returned pEnd) ρ * Assn.gc) :
    SE w p ["pS2", "pS3A", "pS3B", "pS4A", "pBuf", "pP2A", "pP2B", "pP2Ptr", "pP2",
            "n", "m", "rLen", "pP3Tr", "p3B1", "p4Post", "capS", "capR", "p4E", "p4Soc", "pNext"]
      [pS2, pS3A, pS3B, pS4A, pBuf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (cost : ℤ)
      [F_pre,
       Assn.list pS2 [pWD, pP2A, pP2B, pNext2],
       Assn.list pS3A [pP3Tr, pP3P1, pNext3A],
       Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B],
       Assn.list pS4A [p4P2, p4Post, p4V, pNext4A],
       Assn.list pP2A metaW,
       Assn.list pP2 p2W,
       Assn.list pP2Ptr sE.ptrW,
       Assn.list pP2B sE.refW,
       Assn.list (p3B1 + 15) sE.pePtrs,
       Assn.list (p3B1 + 27) sE.res3B,
       Assn.list (p4Post + 8) sE.postPtrs,
       Assn.list (p4Post + 14) [sE.we.ann.length],
       l131WorkEdgesReadAssn sE.we,
       Assn.free pBuf 4,
       Assn.free p4E (l131RunPhase4EdgesSpace m sE.we.ann.length capS),
       Assn.free p4Soc 9,
       Assn.free p4Rend (l131RunPhase4RendSpace capR)]
      (l131Stage4B calcCapRP edgesP hiP) Q := by
  rcases hB with ⟨hmL, hp2L, hm1, hm2, hp21, hpP2Ptr, hpP2, hcapS, hcapS_lt, hcapR_lt, hcapR_eq,
    hp4E, hp4Soc, hpS2, hpS3A, hpS3B, hpS4A, hpP2A, hpP2B, hpP2_lt, hpP2Ptr_lt, hp3B1, hp4Post, hp4E_lt,
    hsE_pMeta, hsE_pP2Ptr, hsE_pRef12, hsE_p3B1, hsE_p4Post, hsE_capS, hsE_mG, hsE_pBuf, hsE_metaW,
    hsE_ptrL, hsE_refL, hsE_peL, hsE_resL, hsE_ppL, hsE_match, hsE_ceE, hsE_ann, hsE_2k,
    hsE_pCeE, hsE_pAnn, hsE_pEO, hsE_pED, hsE_pCTG,
    huHi_link, huHi_pre, huHi_pS2, huHi_pTr, huHi_pS3B, huHi_pS4A, huHi_p4E, huHi_p4Soc, huHi_p4Rend,
    huHi_capR, huHi_pBuf, hcost⟩
  have hm1' : metaW[1]'(by wr_omega) = n := by rw [← List.getD_eq_getElem]; exact hm1
  have hm2' : metaW[2]'(by wr_omega) = m := by rw [← List.getD_eq_getElem]; exact hm2
  have hp21' : p2W[1]'(by wr_omega) = rLen := by rw [← List.getD_eq_getElem]; exact hp21
  dsimp only [l131Stage4B]
  sep_step; (try subst pP2A_1); sep_step; (try subst pP2B_1)
  sep_step; rw [← hpP2Ptr]
  sep_step; rw [← hpP2]
  sep_step; rw [hm1']
  sep_step; rw [hm2']
  sep_step; rw [hp21']
  sep_step; (try subst pP3Tr_1); sep_step; (try subst p3B1_1); sep_step; (try subst p4Post_1)
  sep_step; sep_step; (try subst capS_1); sep_step; (try subst capS_1); rw [← hcapS]
  sep_step from (rLen, n, m)
  rw [← hcapR_eq]
  sep_step; rw [← hp4E]
  refine e4b_weaken_list (B := [
    F_pre,
    Assn.list pS2 [pWD, pP2A, pP2B, pNext2],
    Assn.list pS3A [pP3Tr, pP3P1, pNext3A],
    Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B],
    Assn.list pS4A [p4P2, p4Post, p4V, pNext4A],
    Assn.list pP2 p2W,
    Assn.free pBuf 4,
    Assn.free p4Soc 9,
    Assn.free p4Rend (l131RunPhase4RendSpace capR),
    l131WorkEdgesDescAssn sE.pMeta sE.pP2Ptr sE.pRef12 sE.p3B1 sE.p4Post
      sE.metaW sE.ptrW sE.refW sE.pePtrs sE.res3B sE.postPtrs sE.we.ann.length,
    l131WorkEdgesReadAssn sE.we,
    Assn.free sE.pBuf (l131RunPhase4EdgesSpace sE.we.mG sE.we.ann.length sE.we.capS)]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    unfold l131WorkEdgesDescAssn
    rw [hsE_pMeta, hsE_pP2Ptr, hsE_pRef12, hsE_p3B1, hsE_p4Post, hsE_metaW, hsE_pBuf, hsE_mG, hsE_capS]
    refine le_trans ?_ (Assn.le_mul_gc _)
    exact (by ac_rfl : _ = _).le
  have hsE_buf_lt : sE.pBuf + l131RunPhase4EdgesSpace sE.we.mG sE.we.ann.length sE.we.capS < 2 ^ w := by
    rw [hsE_pBuf, hsE_mG, hsE_capS]; exact hp4E_lt
  rw [← hsE_pMeta, ← hsE_pP2Ptr, ← hsE_pRef12, ← hsE_p3B1, ← hsE_p4Post, ← hsE_capS, ← hsE_pBuf]
  sep_step from sE
  (try subst p4Soc_1)
  rw [hsE_pBuf, hsE_mG, hsE_capS, ← hp4Soc]
  clear hm1 hm2 hp21 hm1' hm2' hp21' hpP2Ptr hpP2 hcapS hcapS_lt hcapR_lt hcapR_eq
    hp4E hp4Soc hpS2 hpS3A hpS3B hpS4A hpP2A hpP2B hpP2_lt hpP2Ptr_lt hp3B1 hp4Post hp4E_lt
    hsE_pP2Ptr hsE_metaW
    hsE_ptrL hsE_refL hsE_peL hsE_resL hsE_ppL hsE_match hsE_ceE hsE_ann hsE_2k
    hsE_pCeE hsE_pAnn hsE_pEO hsE_pED hsE_pCTG
  refine e4b_weaken_list (B := [
    F_keep,
    Assn.list uHi.pS2 [uHi.pWD, uHi.sS.pMeta, uHi.sR.pRef12, uHi.pNext2],
    Assn.list uHi.pS3B [uHi.sR.p3B1, uHi.p3BV, uHi.p3BE, uHi.pNext3B],
    Assn.list uHi.pS4A [uHi.sR.p4P2, uHi.sS.p4Post, uHi.sS.p4V, uHi.pNext4A],
    l131EmitSocDescAssn uHi.sS.pMeta uHi.sS.pP3Tr uHi.sS.p4Post uHi.sS.p4V uHi.sS.p4E
      uHi.sS.metaW uHi.sS.outL uHi.sS.postPtrs uHi.sS.vOut4 uHi.sS.ePtrs uHi.sS.es.edges_work.length,
    l131EmitSocReadAssn uHi.sS.es,
    Assn.list uHi.sR.pRef12 uHi.sR.refW, Assn.list (uHi.sR.p3B1 + 15) uHi.sR.pePtrs,
    Assn.list uHi.sR.pVOut uHi.sR.vOut, Assn.list (uHi.sR.p4P2 + 22) uHi.sR.outB2,
    Assn.list (uHi.sR.p4P2 + 32) uHi.sR.outF2, Assn.list (uHi.sR.p4Post + 14) [uHi.sR.wr.idxs.length],
    l131MapPrefixAssn uHi.sR.wr.pWT0 uHi.sR.wr.pWT1 uHi.sR.wr.pWT2 uHi.sR.wr.pWLab uHi.sR.wr.M_work0,
    Assn.list uHi.sR.wr.pOm uHi.sR.wr.omE, Assn.list uHi.sR.wr.pCV uHi.sR.wr.ceV,
    Assn.list uHi.sR.wr.pAnn uHi.sR.wr.idxs,
    Assn.adj uHi.sR.wr.pPO uHi.sR.wr.pPD uHi.sR.wr.nC uHi.sR.wr.fP,
    Assn.adj uHi.sR.wr.pVO uHi.sR.wr.pVD uHi.sR.wr.nC uHi.sR.wr.fV,
    Assn.adj uHi.sR.wr.pWBO uHi.sR.wr.pWBD (uHi.sR.wr.idxs.length + 1) uHi.sR.wr.fE,
    Assn.list uHi.sR.wr.pCF2 uHi.sR.wr.cellFace,
    Assn.free uHi.sS.pSwork uHi.sS.es.capS,
    Assn.free pBuf 4,
    Assn.free p4Soc 9,
    Assn.free p4Rend (l131RunPhase4RendSpace capR)]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [hsE_pMeta, hsE_pRef12, hsE_p3B1, hsE_p4Post] at hMid ⊢
    rw [← hsE_pBuf, ← hsE_mG, ← hsE_capS]
    have hL :
        F_pre * (Assn.list pS2 [pWD, pP2A, pP2B, pNext2] * (Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
        (Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] * (Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
        (Assn.list pP2 p2W * (Assn.free pBuf 4 * (Assn.free p4Soc 9 * (Assn.free p4Rend (l131RunPhase4RendSpace capR) *
        (l131WorkEdgesDescAssn pP2A sE.pP2Ptr pP2B p3B1 p4Post
          sE.metaW sE.ptrW sE.refW sE.pePtrs sE.res3B sE.postPtrs sE.we.ann.length *
        (l131WorkEdgesReadAssn sE.we *
        (Assn.list (sE.pBuf + 8) (l131Phase4WorkEdgesPtrs sE.we.mG sE.we.ann.length sE.we.capS (sE.pBuf + 19)) *
        (Assn.list (sE.pBuf + 18) [(workEdgesPref (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG).length] *
        (Assn.list (sE.pBuf + 19 + sE.we.mG) (workEdgesPref (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG) *
        (Assn.list (sE.pBuf + 19 + sE.we.mG + sE.we.mG) (eToWorkFold (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG sE.we.mG) *
        (Assn.adj (sE.pBuf + 19 + sE.we.mG + sE.we.mG + sE.we.mG + sE.we.mG + 3)
          (sE.pBuf + 19 + sE.we.mG + sE.we.mG + sE.we.mG + sE.we.mG + 3 + (sE.we.ann.length + 2) + (sE.we.ann.length + 1))
          (sE.we.ann.length + 1)
          (bucketList (workEdgeOwners (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG)
            (workEdgesPref (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG).length) *
        Assn.free (sE.pBuf + 19 + sE.we.mG + sE.we.mG + sE.we.mG + sE.we.mG + 3 + (sE.we.ann.length + 2) + (sE.we.ann.length + 1) + sE.we.mG) sE.we.capS))))))))))))))) =
        (F_pre *
         Assn.list pS2 [pWD, pP2A, pP2B, pNext2] *
         Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
         Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
         Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
         Assn.list pP2 p2W *
         l131WorkEdgesDescAssn pP2A sE.pP2Ptr pP2B p3B1 p4Post
           sE.metaW sE.ptrW sE.refW sE.pePtrs sE.res3B sE.postPtrs sE.we.ann.length *
         l131WorkEdgesReadAssn sE.we *
         Assn.list (sE.pBuf + 8) (l131Phase4WorkEdgesPtrs sE.we.mG sE.we.ann.length sE.we.capS (sE.pBuf + 19)) *
         Assn.list (sE.pBuf + 18) [(workEdgesPref (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG).length] *
         Assn.list (sE.pBuf + 19 + sE.we.mG) (workEdgesPref (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG) *
         Assn.list (sE.pBuf + 19 + sE.we.mG + sE.we.mG) (eToWorkFold (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG sE.we.mG) *
         Assn.adj (sE.pBuf + 19 + sE.we.mG + sE.we.mG + sE.we.mG + sE.we.mG + 3)
           (sE.pBuf + 19 + sE.we.mG + sE.we.mG + sE.we.mG + sE.we.mG + 3 + (sE.we.ann.length + 2) + (sE.we.ann.length + 1))
           (sE.we.ann.length + 1)
           (bucketList (workEdgeOwners (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG)
             (workEdgesPref (workEOwnerList ⟨sE.we.ceE, sE.we.ann, sE.we.nC, sE.we.mG, sE.we.fE, sE.we.compEdgeToG⟩) sE.we.mG).length) *
         Assn.free (sE.pBuf + 19 + sE.we.mG + sE.we.mG + sE.we.mG + sE.we.mG + 3 + (sE.we.ann.length + 2) + (sE.we.ann.length + 1) + sE.we.mG) sE.we.capS) *
        (Assn.free pBuf 4 * Assn.free p4Soc 9 * Assn.free p4Rend (l131RunPhase4RendSpace capR)) := by ac_rfl
    rw [hL]
    refine le_trans (Assn.mul_le_mul_of_le hMid le_rfl) ?_
    exact (by ac_rfl : _ = _).le
  rw [← huHi_pS2, ← huHi_pTr, ← huHi_pS3B, ← huHi_pS4A, ← huHi_p4E, ← huHi_p4Soc, ← huHi_p4Rend, ← huHi_capR, ← huHi_pBuf]
  sep_step from uHi
  (try subst pNext)
  clear huHi_link huHi_pre huHi_pS2 huHi_pTr huHi_pS3B huHi_pS4A huHi_p4E huHi_p4Soc huHi_p4Rend huHi_capR huHi_pBuf hMid
  sep_step
  · rw [e4b_assoc20]
    have hgc (A : Assn) : Assn.gc * (A * Assn.gc) ≤ A * Assn.gc := by
      rw [show Assn.gc * (A * Assn.gc) = A * Assn.gc * Assn.gc by ac_rfl, Assn.mul_gc_mul_gc]
    refine le_trans ?_ (hgc _)
    rw [hsE_mG] at hcost
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) (hPost _)

/-! ## 4. Main Stage-4B Theorem (`l131Stage4B_meets`) -/

public theorem l131Stage4B_meets {w : ℕ} {p : Program} {f calcCapRP edgesP hiP : ℕ}
    (hp : p.procs[f]? = some (l131Stage4B calcCapRP edgesP hiP))
    (hCap : Meets w p calcCapRP ((l131CalcCapRSpec w).withCost fun _ _ => 100))
    (hEdges : Meets w p edgesP ((l131RunPhase4EdgesSpec w).withCost fun u _ =>
      l131RunPhase4EdgesCost u.we.ceE.length u.we.ann.length
        (u.we.ann.map fun i => (u.we.fE i).length).sum u.we.mG))
    (hHi : Meets w p hiP ((l131Stage4BHiSpec w).withCost fun u _ =>
      l131RunPhase4SocCost u.sS.es.edges_work.length u.sS.es.omW.length +
      l131RunPhase4RendCost u.sR.wr.capR u.sR.wr.idxs.length + 220)) :
    Meets w p f ((l131Stage4BSpec w).withCost fun x _ =>
      let u := x.s.u; let o := x.s.o; let o4 := x.o4
      let fE := fun i => (u.R0.cells.getD i emptyCell).edges
      l131Stage4BCost u.G.m o4.annIdxs.length (start fE u.s₀.R.cells.length)
        u.G.m u.G.m o.Γ_w.length u.s₀.R.encode.length u.G.n) := by
  sep_enter ⟨⟨u, o, pS3A, pS3B⟩, o4, pS4A, pS4B⟩ with
    hw1 hZcard hZmem hZinj hpG hpS2 hpS3A hpS3B hpS4A hpS4B
  have hM3 := s3b_math_facts u o hZcard hZmem hZinj
  have hM4 := s4a_math_facts ⟨u, o, pS3A, pS3B⟩ o4 hZcard hZmem hZinj
  have hM4B := s4b_math_facts ⟨u, o, pS3A, pS3B⟩ o4 hZcard hZmem hZinj
  have hR0_len : u.R0.cells.length = u.s₀.R.cells.length := List.length_map _
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen; wr_set oeLen := u.origE.length
  wr_set nC := u.s₀.R.cells.length; wr_set h := 6 * u.σ + 21; wr_set F := o.T.map.F
  wr_set lenE := o.Γ_e.length; wr_set lenW := o.Γ_w.length
  wr_set kSph := o.keptSphIdxs.length; wr_set fSph := o.M_sph.F
  wr_set kAnn := o4.annIdxs.length
  wr_set capR := l131CapR rLen u.G.n u.G.m; wr_set capS := l131CapS u.G.n u.G.m
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  wr_set pPrep := pP2A + 33; wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m
  wr_set pGTC := pCTG + oeLen; wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF
  wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  wr_set pRefBuf := pP2B + 20
  wr_set pP3Tr := pS3A + 3; wr_set pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  wr_set pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n F
  wr_set pTrBuf := pP3Tr + 12
  wr_set p3B1 := pS3B + 4
  wr_set p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
  wr_set p3BE := p3BV + l131RunPhase3SphVSpace u.G.n
  wr_set pNext3B := p3BE + l131RunPhase3SphEmitSpace capR
  wr_set pPEBuf := p3B1 + 29
  wr_set pOmE := pPEBuf + 4; wr_set pGws := pOmE + lenE
  wr_set pKept := pGws + lenW; wr_set pCF1 := pKept + nC
  wr_set pCeE := pCF1 + nC + u.G.m + 3 + (nC + 1) + nC + u.G.m
  wr_set pOmM := p3BV + 14; wr_set pCeV := pOmM + u.G.n + u.G.n; wr_set pRsph := p3BE + 23
  wr_set pVOut := p3BV + 10
  wr_set p4P2 := pS4A + 4
  wr_set p4Post := p4P2 + l131RunPhase4Peel2Space u.G.n fSph
  wr_set p4V := p4Post + l131RunPhase4PostSpace lenW u.G.n kSph nC
  wr_set pNext4A := p4V + l131RunPhase4VertsSpace u.G.n
  wr_set pMid2 := p4P2 + 35
  wr_set pTank2 := pMid2 + fSph
  wr_set pOTN2 := pTank2 + (fSph + fSph) + (u.G.n + 1) + fSph
  wr_set pWT0 := pOTN2 + fSph; wr_set pWT1 := pWT0 + fSph; wr_set pWT2 := pWT1 + fSph; wr_set pWLab := pWT2 + fSph
  wr_set pPostBuf := p4Post + 15
  wr_set pOmW := pPostBuf + 4; wr_set pOnW := pOmW + lenW
  wr_set pAnn := pOnW + u.G.n; wr_set pCF2 := pAnn + kSph
  wr_set pVsW := p4V + 14 + u.G.n; wr_set pVTW := pVsW + u.G.n
  wr_set p4E := pS4B + 4
  wr_set p4Soc := p4E + l131RunPhase4EdgesSpace u.G.m kAnn capS
  wr_set p4Rend := p4Soc + 9
  wr_set pNext4B := p4Rend + l131RunPhase4RendSpace capR
  wr_set pEBuf := p4E + 19
  wr_set pEW := pEBuf + u.G.m; wr_set pETW := pEW + u.G.m
  wr_set pWBO := pETW + u.G.m + u.G.m + 3
  wr_set pWBD := pWBO + (kAnn + 2) + (kAnn + 1)
  wr_set pSwork := pWBD + u.G.m
  wr_set pRwork := p4Rend + 26
  wr_set pPO := pRefBuf
  wr_set pPD := pPO + (nC + 1)
  wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1)
  wr_set fP := fun i => (u.R0.cells.getD i emptyCell).ports
  wr_set fV := fun i => (u.R0.cells.getD i emptyCell).verts
  wr_set fE := fun i => (u.R0.cells.getD i emptyCell).edges
  wr_set ctg := u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0
  wr_set metaW := u.prepIn.metaWords
  wr_set ptrW := l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep
  wr_set p2W := [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F]
  wr_set refW := l131Phase2RefinePtrs nC rLen oeLen pRefBuf
  wr_set outA := l131Phase3TracePtrsA u.G.n h pTrBuf
  wr_set outL := [lenE, lenW]
  wr_set outF1 := [fSph, o.f_e.1, o.f_ext.1]
  wr_set pePtrs := l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf
  wr_set res3B := [kSph, o.c_e.edges.length]
  wr_set vOut := [pOmM, pCeV, o.c_e.verts.length, p3BE]
  wr_set outB2 := l131PeelBufPtrs (u.G.n + 1) fSph pMid2
  wr_set outF2 := [o4.M_work0.F, o4.f_work.1, o4.f_e_work.1]
  wr_set postPtrs := l131Phase4PostPtrs lenW u.G.n kSph nC pPostBuf
  wr_set vOut4 := [pVsW, o4.vs_work.length, pVTW, pNext4A]
  wr_set ePtrs := l131Phase4WorkEdgesPtrs u.G.m kAnn capS pEBuf
  wr_set cf1 := mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore nC)
    (oldToNewTable o.T.map.toMap o.side₁) nC
  wr_set cf2 := mapSubFacesFold (o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable o.M_sph.toMap o4.side₂) nC kSph
  wr_set fE_b := bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length
  have hAdj : l131R0CellsAdjAssn pRefBuf rLen u.R0 =
      Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV * Assn.adj pEO pED nC fE := by
    unfold l131R0CellsAdjAssn; dsimp only; rw [hR0_len]
  have hAnn_mlen : (o4.annIdxs.map Fin.val).length = kAnn := List.length_map _
  have hEW_mlen : (o4.edges_work.map Fin.val).length = o4.edges_work.length := List.length_map _
  have hOmW_len : o4.Ω_work.length ≤ lenW := by
    have h1 : o4.Ω_work.length ≤ o.Γ_work_sph.length := List.length_filterMap_le _ _
    have h2 : o.Γ_work_sph.length = lenW := List.length_map _
    wr_omega
  have hPtrB :
      u.pBuf + 4 < 2 ^ w ∧ pP2A + 11 < 2 ^ w ∧ pP2A + 11 + 10 < 2 ^ w ∧
      pP2A + 21 + 12 < 2 ^ w ∧ pP2B + 12 < 2 ^ w ∧
      pS3A + 3 < 2 ^ w ∧ pP3Tr + 12 < 2 ^ w ∧
      pS3B + 4 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ pVOut + 4 < 2 ^ w ∧
      pS4A + 4 < 2 ^ w ∧ p4P2 + 35 < 2 ^ w ∧ p4Post + 15 < 2 ^ w ∧ p4V + 14 < 2 ^ w ∧
      pS4B + 4 < 2 ^ w ∧ p4E + l131RunPhase4EdgesSpace u.G.m kAnn capS < 2 ^ w ∧
      p4E + 19 < 2 ^ w ∧ p4Soc + 9 < 2 ^ w ∧ p4Rend + l131RunPhase4RendSpace capR < 2 ^ w ∧
      capS < 2 ^ w ∧ capR < 2 ^ w := by
    dsimp only [l131Stage2Space, l131Stage2ASpace, l131RunPhase2ASpace, l131Phase2PrepSpace,
      l131RunPhase2BSpace, l131Phase2RefineSpace,
      l131Stage3ASpace, l131RunPhase3TraceSpace, l131RunPhase3Peel1Space, l131PeelBufSpace,
      l131Stage3BSpace, l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase3SphVSpace, l131RunPhase3SphEmitSpace,
      l131Stage4ASpace, l131RunPhase4Peel2Space, l131RunPhase4PostSpace, l131RunPhase4VertsSpace,
      l131Stage4BSpace, l131RunPhase4EdgesSpace, l131Phase4WorkEdgesSpace, l131RunPhase4RendSpace,
      pP2A, pP2B, pP3Tr, pP3P1, p3B1, p3BV, p3BE, pVOut, p4P2, p4Post, p4V, p4E, p4Soc, p4Rend,
      rLen, nC, oeLen, lenE, lenW, kSph, fSph, kAnn, capS, capR] at *
    wr_omega
  have hArrB :
      pCeE + o.c_e.edges.length < 2 ^ w ∧ pAnn + kAnn < 2 ^ w ∧
      pEO + nC + 1 < 2 ^ w ∧ pED + start fE nC < 2 ^ w ∧ pCTG + ctg.length < 2 ^ w ∧
      pEW + o4.edges_work.length < 2 ^ w ∧ pVTW + u.G.n < 2 ^ w ∧
      pOmW + o4.Ω_work.length < 2 ^ w ∧ pSwork + capS < 2 ^ w ∧
      pWT0 + o4.M_work0.F < 2 ^ w ∧ pWT1 + o4.M_work0.F < 2 ^ w ∧
      pWT2 + o4.M_work0.F < 2 ^ w ∧ pWLab + o4.M_work0.F < 2 ^ w ∧
      pOmE + o.Ω_e.length < 2 ^ w ∧ pCeV + o.c_e.verts.length < 2 ^ w ∧
      pPO + nC + 1 < 2 ^ w ∧ pPD + start fP nC < 2 ^ w ∧
      pVO + nC + 1 < 2 ^ w ∧ pVD + start fV nC < 2 ^ w ∧
      pWBO + (kAnn + 1) + 1 < 2 ^ w ∧ pWBD + start fE_b (kAnn + 1) < 2 ^ w ∧
      pCF2 + nC < 2 ^ w ∧ 2 + kAnn < 2 ^ w ∧ o4.vs_work.length < 2 ^ w ∧
      o4.f_work.1 < 2 ^ w ∧ o4.f_e_work.1 < 2 ^ w ∧ u.G.n < 2 ^ w := by
    have hP_le := hM3.hP_le; have hV_le := hM3.hV_le; have hE_le := hM3.hE_le
    have hOmL := hM3.hOmL; have hCeV := hM4.hCeV_le; have hAnn_le := hM4.hAnn_le
    have hMwF := hM4.hMwF_le; have hVsW := hM4.hVsW_le
    have hCeE := hM4B.hCeE_len_le; have hEW := hM4B.hEW_len_le; have hBst := hM4B.hBuck_start_le
    have hctg_l : ctg.length = oeLen := List.length_map _
    have hfw := o4.f_work.2; have hfew := o4.f_e_work.2
    dsimp only [l131Stage2Space, l131Stage2ASpace, l131RunPhase2ASpace, l131Phase2PrepSpace,
      l131RunPhase2BSpace, l131Phase2RefineSpace,
      l131Stage3BSpace, l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase3SphVSpace, l131RunPhase3SphEmitSpace,
      l131Stage4ASpace, l131RunPhase4Peel2Space, l131PeelBufSpace, l131RunPhase4PostSpace, l131Phase4PostSpace, l131RunPhase4VertsSpace,
      l131Stage4BSpace, l131RunPhase4EdgesSpace, l131Phase4WorkEdgesSpace, l131RunPhase4RendSpace,
      pCeE, pCF1, pKept, pGws, pOmE, pPEBuf, p3B1, p3BV, pOmM, pCeV,
      pAnn, pOnW, pOmW, pPostBuf, p4Post, p4P2, pMid2, pTank2, pOTN2, pWT0, pWT1, pWT2, pWLab,
      pCF2, pVTW, pVsW, p4V, pEO, pED, pVO, pVD, pPO, pPD, pRefBuf, pP2B, pP2A, pCTG, pInZ, pPrep,
      pSwork, pWBD, pWBO, pETW, pEW, pEBuf, p4E, rLen, nC, oeLen, lenE, lenW, kSph, fSph, kAnn, capS, capR,
      fP, fV, fE, fE_b] at *
    wr_omega
  let sE : L131RunPhase4EdgesInput :=
    ⟨⟨o.c_e.edges, o4.annIdxs.map Fin.val, ctg, nC, u.G.m, capS, fE, pCeE, pAnn, pEO, pED, pCTG, pEBuf⟩,
     pP2A, pP2A + 11, pP2B, p3B1, p4Post, p4E, metaW, ptrW, refW, pePtrs, res3B, postPtrs⟩
  let sS : L131RunPhase4SocInput :=
    ⟨⟨u.G, o4.vs_work, o4.edges_work, o4.vToWork, o4.Ω_work, capS, u.pG, pEW, pVTW, pOmW⟩,
     pSwork, pP2A, pP3Tr, p4Post, p4V, p4E, p4Soc, metaW, outL, postPtrs, vOut4, ePtrs⟩
  let sR : L131RunPhase4RendInput :=
    ⟨⟨o4.M_work0, o4.f_work.1, o4.f_e_work.1, o.Ω_e, o.c_e.verts, o4.annIdxs.map Fin.val, cf2,
      o4.vToWork, nC, fP, fV, fE_b, capR, pWT0, pWT1, pWT2, pWLab, pOmE, pCeV, pAnn,
      pPO, pPD, pVO, pVD, pWBO, pWBD, pCF2, pVTW⟩,
     pP2B, pP3Tr, p3B1, pVOut, p4P2, p4Post, p4V, p4E, p4Rend,
     refW, outL, pePtrs, vOut, outB2, outF2, postPtrs, vOut4, ePtrs⟩
  let uHi : L131Stage4BHiInput := ⟨sS, sR, u.pBuf, pS3B, pS4A, pS4B, pWD, pNext2, p3BV, p3BE, pNext3B, pNext4A⟩
  let F_pre : Assn :=
    Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
    Assn.list pP3Tr outA * Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 15) outF1 *
    Assn.list pVOut vOut * Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
    Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
    Assn.list (p4V + 10) vOut4 *
    Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV *
    Assn.list pOmE o.Ω_e * Assn.list pGws (o.Γ_work_sph.map Fin.val) *
    Assn.list pOmM o.omM * Assn.list pCeV o.c_e.verts * Assn.list pRsph o.R_sph.encode *
    l131MapPrefixAssn pWT0 pWT1 pWT2 pWLab o4.M_work0 *
    Assn.list pOmW o4.Ω_work * Assn.list pOnW o4.onW * Assn.list pCF2 cf2 *
    Assn.list pVsW o4.vs_work * Assn.list pVTW o4.vToWork
  let F_keep : Assn :=
    Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
    Assn.list (pP2A + 21) p2W * Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
    Assn.list pP3Tr outA * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
    Assn.list pRsph o.R_sph.encode * Assn.list pGws (o.Γ_work_sph.map Fin.val) *
    Assn.list pOmM o.omM * Assn.list pVsW o4.vs_work * Assn.list pOnW o4.onW *
    Assn.list pETW o4.eToWork
  have hPreEq :
      l131Stage4AOutAssn ⟨u, o, pS3A, pS3B⟩ o4 pS4A * Assn.free pS4B (l131Stage4BSpace u.G.n u.G.m rLen kAnn) =
      ([F_pre,
        Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2],
        Assn.list pS3A [pP3Tr, pP3P1, pNext3A],
        Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B],
        Assn.list pS4A [p4P2, p4Post, p4V, pNext4A],
        Assn.list pP2A metaW,
        Assn.list (pP2A + 21) p2W,
        Assn.list (pP2A + 11) sE.ptrW,
        Assn.list pP2B sE.refW,
        Assn.list (p3B1 + 15) sE.pePtrs,
        Assn.list (p3B1 + 27) sE.res3B,
        Assn.list (p4Post + 8) sE.postPtrs,
        Assn.list (p4Post + 14) [sE.we.ann.length],
        l131WorkEdgesReadAssn sE.we,
        Assn.free pS4B 4,
        Assn.free p4E (l131RunPhase4EdgesSpace u.G.m sE.we.ann.length capS),
        Assn.free p4Soc 9,
        Assn.free p4Rend (l131RunPhase4RendSpace capR)] : List Assn).prod := by
    have hfs : Assn.free pS4B (l131Stage4BSpace u.G.n u.G.m rLen kAnn) =
        Assn.free pS4B 4 * Assn.free p4E (l131RunPhase4EdgesSpace u.G.m kAnn capS) *
        Assn.free p4Soc 9 * Assn.free p4Rend (l131RunPhase4RendSpace capR) := by
      rw [show l131Stage4BSpace u.G.n u.G.m rLen kAnn =
        4 + (l131RunPhase4EdgesSpace u.G.m kAnn capS + (9 + l131RunPhase4RendSpace capR)) by
        dsimp only [l131Stage4BSpace, capS, capR]; wr_omega]
      simp only [free_split_e4b, mul_assoc]; rfl
    have hcf1_r : cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length =
        cShrunkPref u.M₀ u.R0.cells u.iCore nC := by rw [hR0_len]
    unfold l131Stage4AOutAssn l131BaseGZAssn l131WorkEdgesReadAssn
    dsimp only [F_pre, sE]; rw [hAdj, hfs, hAnn_mlen, hcf1_r]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have h1 := e4b_pre_rearr (Assn.list u.pG u.G.encode) (Assn.list u.pZList u.zList) (Assn.list u.pMz u.mz)
      (u.pCAHp ↦ u.zCnt) (u.pCAHp + 1 ↦ u.pZList) (u.pCAHp + 2 ↦ u.pMz) (u.d.assn pWD)
      (l131TraceScratchAssn pTrBuf u.G.n h) (Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2])
      (Assn.list pP2A metaW) (Assn.list (pP2A + 11) ptrW) (Assn.list (pP2A + 21) p2W) (Assn.list pP2B refW)
      (Assn.list pS3A [pP3Tr, pP3P1, pNext3A]) (Assn.list pP3Tr outA) (Assn.list (pP3Tr + 10) outL)
      (Assn.list (pP3P1 + 15) outF1) (Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B])
      (Assn.list (p3B1 + 15) pePtrs) (Assn.list (p3B1 + 27) res3B) (Assn.list pVOut vOut)
      (Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length]) (Assn.list pS4A [p4P2, p4Post, p4V, pNext4A])
      (Assn.list (p4P2 + 22) outB2) (Assn.list (p4P2 + 32) outF2) (Assn.list (p4Post + 8) postPtrs)
      (Assn.list (p4Post + 14) [kAnn]) (Assn.list (p4V + 10) vOut4)
      (Assn.list pCTG ctg) (Assn.adj pPO pPD nC fP) (Assn.adj pVO pVD nC fV) (Assn.adj pEO pED nC fE)
      (Assn.list pOmE o.Ω_e) (Assn.list pGws (o.Γ_work_sph.map Fin.val)) (Assn.list pCeE o.c_e.edges)
      (Assn.list pOmM o.omM) (Assn.list pCeV o.c_e.verts) (Assn.list pRsph o.R_sph.encode)
      (l131MapPrefixAssn pWT0 pWT1 pWT2 pWLab o4.M_work0) (Assn.list pOmW o4.Ω_work) (Assn.list pOnW o4.onW)
      (Assn.list pAnn (o4.annIdxs.map Fin.val)) (Assn.list pCF2 cf2)
      (Assn.list pVsW o4.vs_work) (Assn.list pVTW o4.vToWork)
      (Assn.free pS4B 4) (Assn.free p4E (l131RunPhase4EdgesSpace u.G.m kAnn capS))
      (Assn.free p4Soc 9) (Assn.free p4Rend (l131RunPhase4RendSpace capR))
    exact h1
  have hsR_full : sR.wr.fullEnc = o4.R_work.encode := by
    dsimp only [sR]
    rw [e4b_fullEnc_irrel]
    exact hM4B.hRwork_eq
  have hAnn_nd : o4.annIdxs.Nodup := (List.nodup_finRange _).filter _ |>.filter _
  have hTotE2 : ((o4.annIdxs.map Fin.val).map fun i => (fE i).length).sum ≤ start fE nC := by
    rw [← hR0_len]; exact c1_cell_sum_le_start o4.annIdxs hAnn_nd fE
  have hCoreB : S4B_CoreBnds w sE uHi u.pBuf pS3A pS3B pS4A pS4B pP2A pP2B (pP2A + 11) (pP2A + 21)
      pP3Tr p3B1 p4Post p4E p4Soc p4Rend u.G.n u.G.m rLen capS capR
      (l131Stage4BCost u.G.m kAnn (start fE nC) u.G.m u.G.m lenW rLen u.G.n) metaW p2W := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only [capS, l131CapS]; wr_omega,
      hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      rfl, rfl, by dsimp only [sE]; rw [hAnn_mlen],
      hPtrB.1, hPtrB.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.1,
      hPtrB.2.1, hPtrB.2.2.2.2.1, hPtrB.2.2.2.1, hPtrB.2.2.1,
      hPtrB.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only [sE]; rw [hAnn_mlen]; exact hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, by
        dsimp only [sE, L131WorkEdgesInput.argWords, metaW, L131Phase2PrepInput.metaWords, L131Stage2Input.prepIn,
          ptrW, l131Phase2PrepPtrs, refW, l131Phase2RefinePtrs, pePtrs, l131Phase3SphPEPtrs, res3B,
          postPtrs, l131Phase4PostPtrs, pCeE, pCF1, pKept, pGws, pOmE, pAnn, pOnW, pOmW, pEO, pVO, pPD, pPO, pCTG, pInZ]
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl⟩,
      hM4B.hCeE_lt, hM4B.hAnn_fE, by dsimp only [sE]; rw [hAnn_mlen]; exact hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hArrB.1, by dsimp only [sE]; rw [hAnn_mlen]; exact hArrB.2.1, hArrB.2.2.1, hArrB.2.2.2.1, hArrB.2.2.2.2.1,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl,
        ⟨by dsimp only [uHi, sS, ePtrs, l131Phase4WorkEdgesPtrs, pSwork, pWBD, pWBO, pETW, pEW, pEBuf]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some],
         by dsimp only [uHi, sS, L131EmitSocInput.argWords, metaW, L131Phase2PrepInput.metaWords, L131Stage2Input.prepIn,
              ePtrs, l131Phase4WorkEdgesPtrs, vOut4, postPtrs, l131Phase4PostPtrs, outL, pEW, pOmW, pEBuf]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have h1 : o4.Ω_work.length = lenW := by
              have hb : o4.Ω_work.length = o.Γ_work_sph.length :=
                filterMap_some_length o.M_sph.lab o.Γ_work_sph fun c _ => let ⟨v, _, hv⟩ := hM3.hMs_some c; ⟨v, hv⟩
              rw [hb]; exact List.length_map _
            rw [h1]⟩,
        rfl, rfl, rfl, rfl, rfl,
        ⟨by dsimp only [uHi, sR, ePtrs, l131Phase4WorkEdgesPtrs, pWBO, pETW, pEW, pEBuf]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some],
         by dsimp only [uHi, sR, outB2, l131PeelBufPtrs, outF2, pWT0, pWT1, pWT2, pWLab, pOTN2, pTank2, pMid2]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some],
         by dsimp only [uHi, sR, pePtrs, l131Phase3SphPEPtrs, outL, vOut, ePtrs, l131Phase4WorkEdgesPtrs,
              pOmE, pCeV, pWBD, pWBO, pETW, pEW, pEBuf]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            rw [hM3.hOmL],
         by dsimp only [uHi, sR, postPtrs, l131Phase4PostPtrs, refW, l131Phase2RefinePtrs,
              ePtrs, l131Phase4WorkEdgesPtrs, vOut4, pAnn, pPO, pPD, pVO, pVD, pWBO, pWBD, pCF2, pVTW,
              pOnW, pOmW, pETW, pEW, pEBuf]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]⟩,
        u.hG, hM4B.hVTW_len, hM4B.hEW_ends, hM4B.hOmW_vs, hM4B.hVTW_eq, hM4B.hSw_le,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun z => by
          obtain ⟨v, hv_vs, hzv, hv_lt⟩ := hM4B.hMwork_vs z
          refine ⟨v, hzv, hM4B.hVTW_len.symm ▸ hv_lt, ?_⟩
          rw [hM4B.hVTW_eq v hv_vs]
          have h1 : o4.vs_work.idxOf v < o4.vs_work.length := List.idxOf_lt_length_iff.mpr hv_vs
          have h2 := hM4.hVsW_le
          have h3 := hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          wr_omega,
        fun v hv => hM4B.hVTW_len.symm ▸ hM4B.hOmE_lt v hv,
        fun v hv => hM4B.hVTW_len.symm ▸ hM4B.hCeV_lt v hv,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by dsimp only [uHi, sR]; rw [hAnn_mlen]; have := hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hM4B.hCF2_len,
        fun i hi => by
          obtain ⟨hi_lt, hP_lt, hV_lt⟩ := hM4B.hAnn_fPV i hi
          have hcf_lt := hM4B.hCF2_lt i hi
          have hmw_lt := hArrB.2.2.2.2.2.2.2.2.2.1
          refine ⟨hi_lt, fun v hv => hM4B.hVTW_len.symm ▸ hP_lt v hv,
            fun v hv => hM4B.hVTW_len.symm ▸ hV_lt v hv, ?_⟩
          dsimp only [uHi, sR, cf2, cf1, nC, kSph] at hcf_lt ⊢; wr_omega,
        by rw [hsR_full]; exact hM4B.hRwork_le,
        hPtrB.1, hPtrB.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hPtrB.2.1, hPtrB.2.2.2.2.1, hPtrB.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.1,
        hPtrB.2.2.2.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hpG, hArrB.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.1,
        hArrB.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2.2.1,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by dsimp only [uHi, sR]; rw [hAnn_mlen]; exact hArrB.2.1,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by dsimp only [uHi, sR]; rw [hAnn_mlen]; exact hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by dsimp only [uHi, sR]; rw [hAnn_mlen]; exact hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hArrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · have hCeE := hM4B.hCeE_len_le; have hEW := hM4B.hEW_len_le
      dsimp only at hCeE hEW
      dsimp only [sE, uHi, sS, sR]
      rw [hAnn_mlen]
      dsimp only [l131Stage4BCost, l131Stage4BHiCost, l131RunPhase4EdgesCost, l131Phase4WorkEdgesCost,
        markSliceValCost, l131RunPhase4SocCost, emitWorkSocietyCost, emitRelabelSliceCost,
        l131RunPhase4RendCost, l131Phase4WorkRendCost, capR, kAnn, lenW]
      wr_omega
  unfold SE
  rw [show ([l131Stage4AOutAssn ⟨u, o, pS3A, pS3B⟩ o4 pS4A,
      Assn.free pS4B (l131Stage4BSpace u.G.n u.G.m rLen kAnn)] : List Assn).prod =
      l131Stage4AOutAssn ⟨u, o, pS3A, pS3B⟩ o4 pS4A *
      Assn.free pS4B (l131Stage4BSpace u.G.n u.G.m rLen kAnn) by simp, hPreEq]
  refine l131Stage4B_core hCap hEdges hHi F_pre F_keep _ sE uHi
    u.pBuf pS3A pS3B pS4A pS4B pWD pP2A pP2B pNext2 pP3Tr pP3P1 pNext3A
    p3B1 p3BV p3BE pNext3B p4P2 p4Post p4V pNext4A (pP2A + 11) (pP2A + 21) p4E p4Soc p4Rend
    u.G.n u.G.m rLen capS capR
    (l131Stage4BCost u.G.m kAnn (start fE nC) u.G.m u.G.m lenW rLen u.G.n) metaW p2W hCoreB ?_ ?_
  · dsimp only [F_pre, F_keep, sE, uHi, sS, sR]
    unfold l131WorkEdgesDescAssn l131WorkEdgesReadAssn l131EmitSocDescAssn l131EmitSocReadAssn
    have hwEOw_eq : workEOwnerList ⟨o.c_e.edges, o4.annIdxs.map Fin.val, nC, u.G.m, fE, ctg⟩ = o4.wEOw := rfl
    have heTW_eq : eToWorkFold o4.wEOw u.G.m u.G.m = o4.eToWork := rfl
    rw [hwEOw_eq, hM4B.hWE_eq, hEW_mlen, heTW_eq, hAnn_mlen]
    refine le_trans
      (e4b_mid_rearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
      (e4b_drop_right _ _)
  · dsimp only [F_keep, uHi, sS, sR, l131Stage4BSpec, Spec.withCost]
    intro ρ
    have hRetEq : p4Rend + l131RunPhase4RendSpace capR = pS4B + l131Stage4BSpace u.G.n u.G.m rLen kAnn := by
      dsimp only [p4Rend, p4Soc, p4E, l131Stage4BSpace, capS, capR]; wr_omega
    have hSw_eq : concreteWorkSociety u.G o4.vs_work o4.edges_work o4.Ω_work = o4.S_work := rfl
    have hEq :
        (Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
         (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
         u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
         Assn.list (pP2A + 21) p2W * Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
         Assn.list pP3Tr outA * Assn.list (pP3P1 + 15) outF1 *
         Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
         Assn.list pRsph o.R_sph.encode * Assn.list pGws (o.Γ_work_sph.map Fin.val) *
         Assn.list pOmM o.omM * Assn.list pVsW o4.vs_work * Assn.list pOnW o4.onW *
         Assn.list pETW o4.eToWork) *
        Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] *
        Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
        Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
        Assn.list pS4B [p4E, p4Soc, p4Rend, p4Rend + l131RunPhase4RendSpace capR] *
        Assn.list pP2A metaW * Assn.list (pP3Tr + 10) outL *
        Assn.list (p3B1 + 15) pePtrs * Assn.list pVOut vOut *
        Assn.list (p4Post + 8) postPtrs * Assn.list (p4V + 10) vOut4 *
        Assn.list (p4E + 8) ePtrs * Assn.list (p4E + 18) [o4.edges_work.length] *
        Assn.list (p4Soc + 7) [pSwork, 2 + 2 * o4.edges_work.length + o4.Ω_work.length + 1] *
        Assn.list (p4Rend + 24) [p4Rend + 26, sR.wr.fullEnc.length] *
        Assn.list u.pG u.G.encode * Assn.list pEW (o4.edges_work.map Fin.val) *
        Assn.list pVTW o4.vToWork * Assn.list pSwork (concreteWorkSociety u.G o4.vs_work o4.edges_work o4.Ω_work).encode *
        Assn.list (p4Rend + 26) sR.wr.fullEnc =
        l131Stage4BOutAssn ⟨u, o, pS3A, pS3B⟩ o4 pS4A pS4B := by
      rw [hsR_full, hSw_eq, ← hM4B.hSw_len]
      unfold l131Stage4BOutAssn l131BaseGZAssn
      exact e4b_post_rearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hEq]
    refine le_trans ?_ (Assn.le_mul_gc _)
    intro h c hs
    rw [Assn.pure_mul_apply]
    exact ⟨⟨rfl, hRetEq⟩, hs⟩

end MinorDecomp.Wall
