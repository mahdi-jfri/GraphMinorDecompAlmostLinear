module

public import MinorDecomp.Wall.Lemma131Exec4CMath
public import MinorDecomp.Wall.Lemma131BudgetProof
import MinorDecomp.Wram.FastArithHook

/-!
# Stage-4C Executor Proofs (`l131CalcCapCP_meets`, `l131Stage4CHi_meets`, `l131Stage4C_meets`) for
Lemma 13.1

Proves the Word-RAM separation-logic specifications for `l131CalcCapCP`, `l131Stage4CHi`, and
`l131Stage4C` (`l131RunPhase4RingsRad`, `l131WriteHeaderA`, `l131WriteHeaderB`) for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

/-! ## 1. Separation-Logic Helpers -/

private lemma free_split_e4c (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma e4c_weaken_list {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A B : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : A.prod ≤ B.prod * Assn.gc) (hSE : SE w p names l c B s Q) :
    SE w p names l c A s Q := by
  refine (Tri.gc_pre hSE).mono_pre fun ρ => ?_
  calc ⌜ρ = argRegs l⌝ * $ c * A.prod
      ≤ ⌜ρ = argRegs l⌝ * $ c * (B.prod * Assn.gc) := Assn.mul_le_mul_of_le le_rfl h
    _ = _ := by ac_rfl

private lemma e4c_drop_right (aKeep aDrop : Assn) [Affine aDrop] :
    aKeep * aDrop ≤ aKeep * Assn.gc :=
  c1_sep_drop_right aKeep aDrop

private lemma e4c_pre_rearr
    (aG aZ aMz aCA0 aCA1 aCA2 aD aTrScr aS2 aMeta aP2 aS3A aOutA aOutL aOutF1
     aS3B aPeP aVOut aOutSph aS4A aPostP aVOut4 aS4B aEPtrs aMW aOutS aOutR
     aRsph aGws aSw aRw aVsW aVTW aEW aETW aOnW aOmM aFreeHp aFreeRR : Assn) :
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2) * aD * aTrScr * aS2 * aMeta * aP2 *
      aS3A * aOutA * aOutL * aOutF1 * aS3B * aPeP * aVOut * aOutSph *
      aS4A * aPostP * aVOut4 * aS4B * aEPtrs * aMW * aOutS * aOutR *
      aRsph * aGws * aSw * aRw * aVsW * aVTW * aEW * aETW * aOnW * aOmM * (aFreeHp * aFreeRR) =
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2 * aOutL * aOutF1 * aPeP * aOutSph *
      aMW * aOutS * aOutR * aRsph * aGws * aSw * aRw * aVsW * aEW) *
      (aS2 * (aS3A * (aS3B * (aS4A * (aS4B * (aMeta * (aP2 * (aOutA * (aVOut *
        (aPostP * (aVOut4 * (aEPtrs * (aD * (aTrScr * (aOnW * (aOmM * (aVTW * (aETW *
          (aFreeHp * aFreeRR))))))))))))))))))) := by
  ac_rfl

private lemma e4c_mid_rearr
    (aG aZ aMz aCA0 aCA1 aCA2 aOutL aOutF1 aPeP aOutSph aMW aOutS aOutR
     aRsph aGws aSw aRw aVsW aEW
     aS2 aS3A aS3B aS4A aS4B aMeta aP2 aOutA aVOut aPostP aVOut4 aEPtrs aD aOutC aOutRR : Assn) :
    (aG * aZ * aMz * aCA0 * aCA1 * aCA2 * aOutL * aOutF1 * aPeP * aOutSph *
      aMW * aOutS * aOutR * aRsph * aGws * aSw * aRw * aVsW * aEW) *
      aS2 * aS3A * aS3B * aS4A * aS4B *
      (aMeta * aP2 * aOutA * aVOut * aPostP * aVOut4 * aEPtrs) * aD * aOutC * aOutRR =
    ((aG * aZ * aMz * aRsph * aGws * aSw * aRw * aVsW * aEW) *
      aCA0 * aCA1 * aCA2 * aS3A * aS3B * aS4A * aS4B *
      aOutSph * aPeP * aOutL * aOutF1 * aOutS * aOutR * aVOut4 * aEPtrs * aMW * aOutC * aOutRR) *
      (aS2 * aMeta * aP2 * aOutA * aVOut * aPostP * aD) := by
  ac_rfl

private lemma e4c_post_rearr {P : Prop} (hP : P)
    (aG aZ aMz aRsph aGws aSw aRw aVsW aEW aCw aPw aRows aHp : Assn) :
    (aG * aZ * aMz * aRsph * aGws * aSw * aRw * aVsW * aEW) * aCw * aPw * aRows * aHp ≤
    ⌜P⌝ * aG * aZ * aMz * aHp * aRsph * aGws * aSw * aRw * aVsW * aEW * aCw * aPw * aRows := by
  have heq : ⌜P⌝ * aG * aZ * aMz * aHp * aRsph * aGws * aSw * aRw * aVsW * aEW * aCw * aPw * aRows =
      ⌜P⌝ * ((aG * aZ * aMz * aRsph * aGws * aSw * aRw * aVsW * aEW) * aCw * aPw * aRows * aHp) := by
    ac_rfl
  rw [heq]
  intro h c hs
  rw [Assn.pure_mul_apply]
  exact ⟨hP, hs⟩

/-! ## 2. Proofs of `l131CalcCapCP_meets` and `l131Stage4CHi_meets` -/

public theorem l131CalcCapCP_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131CalcCapCP) :
    Meets w p f ((l131CalcCapCPSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨σ, n⟩ with hCap
  have hmul : 2 * σ * n = σ * n + σ * n := by
    rw [Nat.mul_assoc, Nat.two_mul]
  have hCap' : σ * n + σ * n + 2 * σ + 1 < 2 ^ w := by
    dsimp only [l131CapCwork] at hCap; rw [hmul] at hCap; exact hCap
  have hsn : σ * n < 2 ^ w := by wr_omega
  have h2sn : σ * n + σ * n < 2 ^ w := by wr_omega
  have h1 : σ * n + σ * n + σ < 2 ^ w := by wr_omega
  have h2 : σ * n + σ * n + σ + σ < 2 ^ w := by wr_omega
  have h3 : σ * n + σ * n + σ + σ + 1 = l131CapCwork σ n := by
    dsimp only [l131CapCwork]; rw [hmul]; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst hcapC_1; subst hcapC; rw [h3]
  sep_step

public theorem l131Stage4CHi_meets {w : ℕ} {p : Program} {f hdrAP hdrBP : ℕ}
    (hp : p.procs[f]? = some (l131Stage4CHi hdrAP hdrBP))
    (hHdrA : Meets w p hdrAP ((l131WriteHeaderASpec w).withCost fun _ _ => 280))
    (hHdrB : Meets w p hdrBP ((l131WriteHeaderBSpec w).withCost fun _ _ => 260)) :
    Meets w p f ((l131Stage4CHiSpec w).withCost fun _ _ => 280 + 260 + 120) := by
  sep_enter u with hPre
  rcases hPre with ⟨h1, hSphL, hPeL, hLL, hF1L, hSocL, hRL, hV4L, hEL, hCL, hRRL,
    hpCA, hpS3A, hpS3B, hpS4A, hpS4B, hp3BE, hp3B1, hpTr, hpP1, hpSoc, hpRend, hp4V, hp4E, hpRR, hpHp⟩
  sep_step; (try subst pP3Tr)
  sep_step; (try subst pP3P1)
  sep_step; (try subst p3B1)
  sep_step; (try subst p3BE)
  sep_step; (try subst p4V)
  sep_step; (try subst p4E)
  sep_step; (try subst p4Soc)
  sep_step; (try subst p4Rend)
  let F_hdrA : Assn :=
    Assn.list u.pS3A [u.pP3Tr, u.pP3P1, u.pNext3A] *
    Assn.list u.pS3B [u.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [u.p4P2, u.p4Post, u.p4V, u.pNext4A] *
    Assn.list u.pS4B [u.p4E, u.p4Soc, u.p4Rend, u.pNext4B] *
    Assn.list (u.p4Rend + 24) u.outR * Assn.list (u.p4V + 10) u.vOut4 *
    Assn.list (u.p4E + 8) u.ePtrs * Assn.list (u.p4E + 18) [u.mW] *
    Assn.list (u.p4RR + 10) u.outC * Assn.list (u.p4RR + 12) u.outRR *
    Assn.free (u.hp + 12) 11
  refine e4c_weaken_list (B := [
    F_hdrA,
    u.pCAHp ↦ u.zCnt, u.pCAHp + 1 ↦ u.pZList, u.pCAHp + 2 ↦ u.pMz,
    Assn.list (u.p3BE + 21) u.outSph, Assn.list (u.p3B1 + 15) u.pePtrs,
    Assn.list (u.pP3Tr + 10) u.outL, Assn.list (u.pP3P1 + 15) u.outF1,
    Assn.list (u.p4Soc + 7) u.outSoc, Assn.free u.hp 12]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_hdrA]
    rw [show Assn.free u.hp 23 = Assn.free u.hp 12 * Assn.free (u.hp + 12) 11 from
      free_split_e4c u.hp 12 11]
    refine le_trans ?_ (Assn.le_mul_gc _)
    exact (by ac_rfl : _ = _).le
  sep_step from (u.zCnt, u.pZList, u.pMz, u.outSph, u.pePtrs, u.outL, u.outF1, u.outSoc,
    u.pCAHp, u.p3BE, u.p3B1, u.pP3Tr, u.pP3P1, u.p4Soc, u.hp)
  let hdrA_words : List ℕ :=
    [u.zCnt, u.pZList, u.pMz, 1, u.outSph.getD 0 0, u.outSph.getD 1 0,
     u.pePtrs.getD 2 0, u.outL.getD 1 0, u.outF1.getD 1 0, u.outF1.getD 2 0,
     u.outSoc.getD 0 0, u.outSoc.getD 1 0]
  refine e4c_weaken_list (B := [
    Assn.list u.hp hdrA_words,
    Assn.list (u.p4Rend + 24) u.outR, Assn.list (u.p4V + 10) u.vOut4,
    Assn.list (u.p4E + 8) u.ePtrs, Assn.list (u.p4E + 18) [u.mW],
    Assn.list (u.p4RR + 10) u.outC, Assn.list (u.p4RR + 12) u.outRR,
    Assn.free (u.hp + 12) 11]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_hdrA, hdrA_words]
    let aDrop : Assn :=
      Assn.list u.pS3A [u.pP3Tr, u.pP3P1, u.pNext3A] *
      Assn.list u.pS3B [u.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
      Assn.list u.pS4A [u.p4P2, u.p4Post, u.p4V, u.pNext4A] *
      Assn.list u.pS4B [u.p4E, u.p4Soc, u.p4Rend, u.pNext4B] *
      (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
      Assn.list (u.p3BE + 21) u.outSph * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 15) u.outF1 *
      Assn.list (u.p4Soc + 7) u.outSoc
    refine le_trans ?_ (e4c_drop_right _ aDrop)
    dsimp only [aDrop]
    exact (by ac_rfl : _ = _).le
  sep_step from (u.outR, u.vOut4, u.ePtrs, u.mW, u.outC, u.outRR, u.p4Rend, u.p4V, u.p4E, u.p4RR, u.hp)
  let hdrB_words : List ℕ :=
    [u.outR.getD 0 0, u.outR.getD 1 0, u.vOut4.getD 0 0, u.vOut4.getD 1 0,
     u.ePtrs.getD 1 0, u.mW, u.outC.getD 0 0, u.outC.getD 1 0,
     u.outRR.getD 0 0, u.outRR.getD 1 0, u.outRR.getD 2 0]
  refine e4c_weaken_list (B := [Assn.list u.hp (hdrA_words ++ hdrB_words)]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    have hApp : Assn.list u.hp hdrA_words * Assn.list (u.hp + 12) hdrB_words =
        Assn.list u.hp (hdrA_words ++ hdrB_words) := by
      rw [show u.hp + 12 = u.hp + hdrA_words.length from rfl, ← Assn.list_append]
    let aDrop : Assn :=
      Assn.list (u.p4Rend + 24) u.outR * Assn.list (u.p4V + 10) u.vOut4 *
      Assn.list (u.p4E + 8) u.ePtrs * Assn.list (u.p4E + 18) [u.mW] *
      Assn.list (u.p4RR + 10) u.outC * Assn.list (u.p4RR + 12) u.outRR
    refine le_trans ?_ (e4c_drop_right _ aDrop)
    rw [← hApp]; dsimp only [aDrop]
    exact (by ac_rfl : _ = _).le
  dsimp only [hdrA_words, hdrB_words, List.cons_append, List.nil_append]
  sep_step

/-! ## 3. Core Executor Proof `l131Stage4C_core` and `l131Stage4C_meets` -/

private structure S4C_CoreBnds (w : ℕ) (sRR : L131RunPhase4RingsRadInput) (uHi : L131Stage4CHiInput)
    (pCAHp pS2 pS3A pS3B pS4A pS4B p4RR hp pWD pP2A pP2 pP3Tr p3BV pVOut p4Post p4V p4E
     n σ capC capP cost : ℕ)
    (metaW p2W : List ℕ) : Prop where
  hmL : metaW.length = 11
  hp2L : p2W.length = 12
  hm1 : metaW.getD 1 0 = n
  hp24 : p2W.getD 4 0 = σ
  hpP2 : pP2A + 21 = pP2
  hpVOut : p3BV + 10 = pVOut
  hcapC : l131CapCwork σ n = capC
  hcapC_lt : l131CapCwork σ n < 2 ^ w
  hcapP : capC + σ = capP
  hcapP_lt : capP < 2 ^ w
  hpS2 : pS2 + 4 < 2 ^ w
  hpS3A : pS3A + 3 < 2 ^ w
  hpS3B : pS3B + 4 < 2 ^ w
  hpS4A : pS4A + 4 < 2 ^ w
  hpS4B : pS4B + 4 < 2 ^ w
  hpP2A : pP2A + 33 < 2 ^ w
  hpP2_lt : pP2 + 12 < 2 ^ w
  hp3BV_lt : p3BV + 14 < 2 ^ w
  hsRR_pWD : sRR.pWD = pWD
  hsRR_pMeta : sRR.pMeta = pP2A
  hsRR_pP2 : sRR.pP2 = pP2
  hsRR_pP3Tr : sRR.pP3Tr = pP3Tr
  hsRR_pVOut : sRR.pVOut = pVOut
  hsRR_p4Post : sRR.p4Post = p4Post
  hsRR_p4V : sRR.p4V = p4V
  hsRR_p4E : sRR.p4E = p4E
  hsRR_capC : sRR.capCwork = capC
  hsRR_capP : sRR.capP = capP
  hsRR_pBuf : sRR.pBuf = p4RR
  hsRR_metaW : sRR.metaW = metaW
  hsRR_p2W : sRR.p2W = p2W
  hsRR_outAL : sRR.outA.length = 10
  hsRR_vOutL : sRR.vOut.length = 4
  hsRR_postPL : sRR.postPtrs.length = 6
  hsRR_vOut4L : sRR.vOut4.length = 4
  hsRR_ePtrsL : sRR.ePtrs.length = 10
  hsRR_match : sRR.ArgsMatch
  hsRR_dFits : sRR.d.Fits w
  hsRR_pWD_lt : sRR.pWD + 13 < 2 ^ w
  hsRR_rmFits : sRR.rm.Fits w
  hsRR_hBnd : 2 * (sRR.sigma + 4) + 2 < sRR.d.h
  hsRR_2s : 2 * sRR.sigma + 14 < 2 ^ w
  hsRR_rInt : sRR.d.rInt + 4 * sRR.sigma + 11 < 2 ^ w
  hsRR_rings : ∀ r < sRR.sigma,
    let cs := layerCoords sRR.d.h (r + 4)
    WallCoordCycleValid sRR.d.gHV sRR.d.gHE sRR.d.gVV sRR.d.gVE sRR.rm.eToWork
      sRR.d.Q sRR.d.rInt sRR.d.jInt (cs.map Prod.fst) (cs.map Prod.snd) ∧
    (layerRawEs sRR.d sRR.rm.eToWork (r + 4)).length ≤ sRR.n + 1 ∧
    (∀ v ∈ layerRawVs sRR.d (r + 4), v < sRR.rm.vToWork.length)
  hsRR_rad : ∀ k < sRR.sigma,
    (BuildRadialInput.mk sRR.pWD sRR.d (2 * sRR.sigma + 6 - k) sRR.sigma
      (List.range sRR.mG) (sRR.pBuf + 16 + sRR.capCwork + sRR.mG) sRR.rm (sRR.n + 1) [] 0).Valid
  hsRR_encC : (encodeCycles sRR.ringsIn.rings).length ≤ sRR.capCwork
  hsRR_encP : (Transaction.encode ⟨sRR.radIn.radials⟩).length ≤ sRR.capP
  hsRR_pMeta_lt : sRR.pMeta + 11 < 2 ^ w
  hsRR_pP2_lt : sRR.pP2 + 12 < 2 ^ w
  hsRR_pTr_lt : sRR.pP3Tr + 10 < 2 ^ w
  hsRR_pVO_lt : sRR.pVOut + 4 < 2 ^ w
  hsRR_p4Post_lt : sRR.p4Post + 14 < 2 ^ w
  hsRR_p4V_lt : sRR.p4V + 14 < 2 ^ w
  hsRR_p4E_lt : sRR.p4E + 18 < 2 ^ w
  hsRR_pTrBuf : sRR.pTrBuf + 4 < 2 ^ w
  hsRR_pCR : sRR.pTrBuf + 4 + 8 * sRR.d.h < 2 ^ w
  hsRR_pCC : sRR.pTrBuf + 4 + 8 * sRR.d.h + 8 * sRR.d.h < 2 ^ w
  hsRR_pDV : sRR.pTrBuf + 4 + 8 * sRR.d.h + 8 * sRR.d.h + (sRR.n + 1) < 2 ^ w
  hsRR_pDE : sRR.pTrBuf + 4 + 8 * sRR.d.h + 8 * sRR.d.h + (sRR.n + 1) + (sRR.n + 1) < 2 ^ w
  hsRR_pBuf_lt : sRR.pBuf + l131RunPhase4RingsRadSpace sRR.mG sRR.sigma sRR.capCwork sRR.capP < 2 ^ w
  huHi_pre : uHi.PreOk w
  huHi_pCA : uHi.pCAHp = pCAHp
  huHi_pS3A : uHi.pS3A = pS3A
  huHi_pS3B : uHi.pS3B = pS3B
  huHi_pS4A : uHi.pS4A = pS4A
  huHi_pS4B : uHi.pS4B = pS4B
  huHi_p4RR : uHi.p4RR = p4RR
  huHi_hp : uHi.hp = hp
  hcost : 100 + l131RunPhase4RingsRadCost sRR.mG sRR.sigma sRR.d.h sRR.n + (280 + 260 + 120) + 120 ≤ cost

private lemma l131Stage4C_core {w : ℕ} {p : Program} {calcCapCP ringsRadP hiP : ℕ}
    (hCap : Meets w p calcCapCP ((l131CalcCapCPSpec w).withCost fun _ _ => 100))
    (hRR : Meets w p ringsRadP ((l131RunPhase4RingsRadSpec w).withCost fun u _ =>
      l131RunPhase4RingsRadCost u.mG u.sigma u.d.h u.n))
    (hHi : Meets w p hiP ((l131Stage4CHiSpec w).withCost fun _ _ => 280 + 260 + 120))
    (F_pre F_keep : Assn) (Q : Outcome → Regs → Assn)
    (sRR : L131RunPhase4RingsRadInput) (uHi : L131Stage4CHiInput)
    (pCAHp pS2 pS3A pS3B pS4A pS4B p4RR hp pWD pP2A pP2B pNext2 pP2
     pP3Tr pP3P1 pNext3A p3B1 p3BV p3BE pNext3B pVOut
     p4P2 p4Post p4V pNext4A p4E p4Soc p4Rend pNext4B : ℕ)
    (n σ capC capP cost : ℕ) (metaW p2W : List ℕ)
    (hB : S4C_CoreBnds w sRR uHi pCAHp pS2 pS3A pS3B pS4A pS4B p4RR hp pWD pP2A pP2 pP3Tr p3BV pVOut
      p4Post p4V p4E n σ capC capP cost metaW p2W)
    (hMid :
      let pCwork := sRR.pBuf + 16
      let pPwork := pCwork + sRR.capCwork + sRR.mG + 4
      let pRows := pPwork + sRR.capP
      let encC := encodeCycles sRR.ringsIn.rings
      let encP := Transaction.encode ⟨sRR.radIn.radials⟩
      let vEnd := sRR.pBuf + l131RunPhase4RingsRadSpace sRR.mG sRR.sigma sRR.capCwork sRR.capP
      F_pre *
      Assn.list pS2 [pWD, pP2A, pP2B, pNext2] *
      Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
      Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
      Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
      Assn.list pS4B [p4E, p4Soc, p4Rend, pNext4B] *
      l131RingsRadDescAssn sRR.pMeta sRR.pP2 sRR.pP3Tr sRR.pVOut sRR.p4Post sRR.p4V sRR.p4E
        sRR.metaW sRR.p2W sRR.outA sRR.vOut sRR.postPtrs sRR.vOut4 sRR.ePtrs *
      sRR.d.assn sRR.pWD *
      Assn.list (sRR.pBuf + 10) [pCwork, encC.length] *
      Assn.list (sRR.pBuf + 12) [pPwork, encP.length, pRows, vEnd] ≤
      (F_keep *
       (uHi.pCAHp ↦ uHi.zCnt) * (uHi.pCAHp + 1 ↦ uHi.pZList) * (uHi.pCAHp + 2 ↦ uHi.pMz) *
       Assn.list uHi.pS3A [uHi.pP3Tr, uHi.pP3P1, uHi.pNext3A] *
       Assn.list uHi.pS3B [uHi.p3B1, uHi.p3BV, uHi.p3BE, uHi.pNext3B] *
       Assn.list uHi.pS4A [uHi.p4P2, uHi.p4Post, uHi.p4V, uHi.pNext4A] *
       Assn.list uHi.pS4B [uHi.p4E, uHi.p4Soc, uHi.p4Rend, uHi.pNext4B] *
       Assn.list (uHi.p3BE + 21) uHi.outSph * Assn.list (uHi.p3B1 + 15) uHi.pePtrs *
       Assn.list (uHi.pP3Tr + 10) uHi.outL * Assn.list (uHi.pP3P1 + 15) uHi.outF1 *
       Assn.list (uHi.p4Soc + 7) uHi.outSoc * Assn.list (uHi.p4Rend + 24) uHi.outR *
       Assn.list (uHi.p4V + 10) uHi.vOut4 * Assn.list (uHi.p4E + 8) uHi.ePtrs *
       Assn.list (uHi.p4E + 18) [uHi.mW] * Assn.list (uHi.p4RR + 10) uHi.outC *
       Assn.list (uHi.p4RR + 12) uHi.outRR) * Assn.gc)
    (hPost :
      let pCwork := sRR.pBuf + 16
      let pPwork := pCwork + sRR.capCwork + sRR.mG + 4
      let pRows := pPwork + sRR.capP
      let encC := encodeCycles sRR.ringsIn.rings
      let encP := Transaction.encode ⟨sRR.radIn.radials⟩
      let vEnd := sRR.pBuf + l131RunPhase4RingsRadSpace sRR.mG sRR.sigma sRR.capCwork sRR.capP
      ∀ ρ : Regs,
        F_keep *
        Assn.list pCwork encC *
        Assn.list pPwork encP *
        Assn.list pRows (encList (markedRowsList sRR.d.rInt sRR.sigma)) *
        Assn.list uHi.hp [uHi.zCnt, uHi.pZList, uHi.pMz, 1,
          uHi.outSph.getD 0 0, uHi.outSph.getD 1 0, uHi.pePtrs.getD 2 0, uHi.outL.getD 1 0,
          uHi.outF1.getD 1 0, uHi.outF1.getD 2 0, uHi.outSoc.getD 0 0, uHi.outSoc.getD 1 0,
          uHi.outR.getD 0 0, uHi.outR.getD 1 0, uHi.vOut4.getD 0 0, uHi.vOut4.getD 1 0,
          uHi.ePtrs.getD 1 0, uHi.mW, uHi.outC.getD 0 0, uHi.outC.getD 1 0,
          uHi.outRR.getD 0 0, uHi.outRR.getD 1 0, uHi.outRR.getD 2 0] ≤
        Q (Outcome.returned vEnd) ρ * Assn.gc) :
    SE w p ["pCAHp", "pS2", "pS3A", "pS3B", "pS4A", "pS4B", "p4RR", "hp",
            "pWD", "pP2A", "pP2", "n", "sigma", "pP3Tr", "p3BV", "pVOut",
            "p4Post", "p4V", "p4E", "capC", "capP", "vEnd", "tmp"]
      [pCAHp, pS2, pS3A, pS3B, pS4A, pS4B, p4RR, hp,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (cost : ℤ)
      [F_pre,
       Assn.list pS2 [pWD, pP2A, pP2B, pNext2],
       Assn.list pS3A [pP3Tr, pP3P1, pNext3A],
       Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B],
       Assn.list pS4A [p4P2, p4Post, p4V, pNext4A],
       Assn.list pS4B [p4E, p4Soc, p4Rend, pNext4B],
       Assn.list pP2A metaW,
       Assn.list pP2 p2W,
       Assn.list pP3Tr sRR.outA,
       Assn.list pVOut sRR.vOut,
       Assn.list (p4Post + 8) sRR.postPtrs,
       Assn.list (p4V + 10) sRR.vOut4,
       Assn.list (p4E + 8) sRR.ePtrs,
       sRR.d.assn pWD,
       l131TraceScratchAssn sRR.pTrBuf sRR.n sRR.d.h,
       Assn.list sRR.rm.pOnW sRR.rm.onW,
       Assn.list sRR.rm.pOnE sRR.rm.onE,
       Assn.list sRR.rm.pVTW sRR.rm.vToWork,
       Assn.list sRR.rm.pETW sRR.rm.eToWork,
       Assn.free hp 23,
       Assn.free p4RR (l131RunPhase4RingsRadSpace sRR.mG sRR.sigma sRR.capCwork sRR.capP)]
      (l131Stage4C calcCapCP ringsRadP hiP) Q := by
  rcases hB with ⟨hmL, hp2L, hm1, hp24, hpP2, hpVOut, hcapC, hcapC_lt, hcapP, hcapP_lt,
    hpS2, hpS3A, hpS3B, hpS4A, hpS4B, hpP2A, hpP2_lt, hp3BV_lt,
    hsRR_pWD, hsRR_pMeta, hsRR_pP2, hsRR_pP3Tr, hsRR_pVOut, hsRR_p4Post, hsRR_p4V, hsRR_p4E,
    hsRR_capC, hsRR_capP, hsRR_pBuf, hsRR_metaW, hsRR_p2W,
    hsRR_outAL, hsRR_vOutL, hsRR_postPL, hsRR_vOut4L, hsRR_ePtrsL, hsRR_match,
    hsRR_dFits, hsRR_pWD_lt, hsRR_rmFits, hsRR_hBnd, hsRR_2s, hsRR_rInt,
    hsRR_rings, hsRR_rad, hsRR_encC, hsRR_encP,
    hsRR_pMeta_lt, hsRR_pP2_lt, hsRR_pTr_lt, hsRR_pVO_lt, hsRR_p4Post_lt, hsRR_p4V_lt, hsRR_p4E_lt,
    hsRR_pTrBuf, hsRR_pCR, hsRR_pCC, hsRR_pDV, hsRR_pDE, hsRR_pBuf_lt,
    huHi_pre, huHi_pCA, huHi_pS3A, huHi_pS3B, huHi_pS4A, huHi_pS4B, huHi_p4RR, huHi_hp, hcost⟩
  have hm1' : metaW[1]'(by wr_omega) = n := by rw [← List.getD_eq_getElem]; exact hm1
  have hp24' : p2W[4]'(by wr_omega) = σ := by rw [← List.getD_eq_getElem]; exact hp24
  dsimp only [l131Stage4C]
  sep_step; rw [List.getElem_cons_zero] at hpWD_1; subst pWD_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpP2A_1; subst pP2A_1
  sep_step; rw [hpP2]
  sep_step; rw [hm1']
  sep_step; rw [hp24']
  sep_step; rw [List.getElem_cons_zero] at hpP3Tr_1; subst pP3Tr_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hp3BV_1; subst p3BV_1
  sep_step; rw [hpVOut]
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hp4Post_1; subst p4Post_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hp4V_1; subst p4V_1
  sep_step; rw [List.getElem_cons_zero] at hp4E_1; subst p4E_1
  sep_step from (σ, n)
  rw [hcapC]
  sep_step; rw [hcapP]
  let F_rr : Assn :=
    F_pre *
    Assn.list pS2 [pWD, pP2A, pP2B, pNext2] *
    Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
    Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
    Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
    Assn.list pS4B [p4E, p4Soc, p4Rend, pNext4B] *
    Assn.free hp 23
  refine e4c_weaken_list (B := [
    F_rr,
    l131RingsRadDescAssn sRR.pMeta sRR.pP2 sRR.pP3Tr sRR.pVOut sRR.p4Post sRR.p4V sRR.p4E
      sRR.metaW sRR.p2W sRR.outA sRR.vOut sRR.postPtrs sRR.vOut4 sRR.ePtrs,
    sRR.d.assn sRR.pWD,
    l131TraceScratchAssn sRR.pTrBuf sRR.n sRR.d.h,
    Assn.list sRR.rm.pOnW sRR.rm.onW,
    Assn.list sRR.rm.pOnE sRR.rm.onE,
    Assn.list sRR.rm.pVTW sRR.rm.vToWork,
    Assn.list sRR.rm.pETW sRR.rm.eToWork,
    Assn.free sRR.pBuf (l131RunPhase4RingsRadSpace sRR.mG sRR.sigma sRR.capCwork sRR.capP)]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_rr]
    unfold l131RingsRadDescAssn
    rw [hsRR_pWD, hsRR_pMeta, hsRR_pP2, hsRR_pP3Tr, hsRR_pVOut, hsRR_p4Post, hsRR_p4V, hsRR_p4E,
      hsRR_pBuf, hsRR_metaW, hsRR_p2W]
    refine le_trans ?_ (Assn.le_mul_gc _)
    exact (by ac_rfl : _ = _).le
  rw [← hsRR_pWD, ← hsRR_pMeta, ← hsRR_pP2, ← hsRR_pP3Tr, ← hsRR_pVOut,
      ← hsRR_p4Post, ← hsRR_p4V, ← hsRR_p4E, ← hsRR_capC, ← hsRR_capP, ← hsRR_pBuf]
  sep_step from sRR
  (try subst vEnd)
  let pCwork := sRR.pBuf + 16
  let pPwork := pCwork + sRR.capCwork + sRR.mG + 4
  let pRows := pPwork + sRR.capP
  let encC := encodeCycles sRR.ringsIn.rings
  let encP := Transaction.encode ⟨sRR.radIn.radials⟩
  let F_out : Assn :=
    F_keep * Assn.list pCwork encC * Assn.list pPwork encP *
    Assn.list pRows (encList (markedRowsList sRR.d.rInt sRR.sigma))
  refine e4c_weaken_list (B := [
    F_out,
    uHi.pCAHp ↦ uHi.zCnt, uHi.pCAHp + 1 ↦ uHi.pZList, uHi.pCAHp + 2 ↦ uHi.pMz,
    Assn.list uHi.pS3A [uHi.pP3Tr, uHi.pP3P1, uHi.pNext3A],
    Assn.list uHi.pS3B [uHi.p3B1, uHi.p3BV, uHi.p3BE, uHi.pNext3B],
    Assn.list uHi.pS4A [uHi.p4P2, uHi.p4Post, uHi.p4V, uHi.pNext4A],
    Assn.list uHi.pS4B [uHi.p4E, uHi.p4Soc, uHi.p4Rend, uHi.pNext4B],
    Assn.list (uHi.p3BE + 21) uHi.outSph, Assn.list (uHi.p3B1 + 15) uHi.pePtrs,
    Assn.list (uHi.pP3Tr + 10) uHi.outL, Assn.list (uHi.pP3P1 + 15) uHi.outF1,
    Assn.list (uHi.p4Soc + 7) uHi.outSoc, Assn.list (uHi.p4Rend + 24) uHi.outR,
    Assn.list (uHi.p4V + 10) uHi.vOut4, Assn.list (uHi.p4E + 8) uHi.ePtrs,
    Assn.list (uHi.p4E + 18) [uHi.mW], Assn.list (uHi.p4RR + 10) uHi.outC,
    Assn.list (uHi.p4RR + 12) uHi.outRR, Assn.free uHi.hp 23]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_rr, F_out, pCwork, pPwork, pRows, encC, encP]
    rw [huHi_hp]
    have hMid' := Assn.mul_le_mul_of_le hMid
      (le_refl (Assn.list (sRR.pBuf + 16) (encodeCycles sRR.ringsIn.rings) *
        Assn.list (sRR.pBuf + 16 + sRR.capCwork + sRR.mG + 4) (Transaction.encode ⟨sRR.radIn.radials⟩) *
        Assn.list (sRR.pBuf + 16 + sRR.capCwork + sRR.mG + 4 + sRR.capP) (encList (markedRowsList sRR.d.rInt sRR.sigma)) *
        Assn.free hp 23))
    refine le_trans (le_trans ?_ hMid') ?_
    · exact (by ac_rfl : _ = _).le
    · exact (by ac_rfl : _ = _).le
  rw [hsRR_pBuf, ← huHi_pCA, ← huHi_pS3A, ← huHi_pS3B, ← huHi_pS4A, ← huHi_pS4B, ← huHi_p4RR, ← huHi_hp]
  sep_step from uHi
  rw [huHi_p4RR, ← hsRR_pBuf]
  sep_step
  · dsimp only [F_out, pCwork, pPwork, pRows, encC, encP]
    have hgc (A : Assn) : Assn.gc * (A * Assn.gc) ≤ A * Assn.gc := by
      rw [show Assn.gc * (A * Assn.gc) = A * Assn.gc * Assn.gc by ac_rfl, Assn.mul_gc_mul_gc]
    refine le_trans ?_ (hgc _)
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) (hPost _)

public theorem l131Stage4C_meets {w : ℕ} {p : Program} {f calcCapCP ringsRadP hiP : ℕ}
    (hp : p.procs[f]? = some (l131Stage4C calcCapCP ringsRadP hiP))
    (hCap : Meets w p calcCapCP ((l131CalcCapCPSpec w).withCost fun _ _ => 100))
    (hRR : Meets w p ringsRadP ((l131RunPhase4RingsRadSpec w).withCost fun u _ =>
      l131RunPhase4RingsRadCost u.mG u.sigma u.d.h u.n))
    (hHi : Meets w p hiP ((l131Stage4CHiSpec w).withCost fun _ _ => 280 + 260 + 120)) :
    Meets w p f ((l131Stage4CSpec w).withCost fun x _ =>
      l131Stage4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n) := by
  sep_enter x with h1 hdFits hZcard hZmem hZinj hpCA hrInt2 h2s hpG hpBuf hpS3A hpS3B hpS4A hpS4B hp4RR hpHp
  let s := x.s; let u := s.u; let o := s.o; let o4 := x.o4
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen
  wr_set nC := u.s₀.R.cells.length; wr_set oeLen := u.origE.length
  wr_set h := 6 * u.σ + 21; wr_set F := o.T.map.F
  wr_set lenE := o.Γ_e.length; wr_set lenW := o.Γ_w.length
  wr_set kSph := o.keptSphIdxs.length; wr_set fSph := o.M_sph.F
  wr_set kAnn := o4.annIdxs.length
  wr_set capR := l131CapR rLen u.G.n u.G.m; wr_set capS := l131CapS u.G.n u.G.m
  wr_set capC := l131CapCwork u.σ u.G.n; wr_set capP := l131CapP u.σ u.G.n
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  wr_set pP2 := pP2A + 21; wr_set pPrep := pP2A + 33
  wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m; wr_set pGTC := pCTG + oeLen
  wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF
  wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  wr_set pP3Tr := s.pS3A + 3; wr_set pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  wr_set pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n F
  wr_set pTrBuf := pP3Tr + 12
  wr_set p3B1 := s.pS3B + 4
  wr_set p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
  wr_set p3BE := p3BV + l131RunPhase3SphVSpace u.G.n
  wr_set pNext3B := p3BE + l131RunPhase3SphEmitSpace capR
  wr_set pPEBuf := p3B1 + 29
  wr_set pOmE := pPEBuf + 4; wr_set pGws := pOmE + lenE
  wr_set pOmM := p3BV + 14; wr_set pCeV := pOmM + u.G.n + u.G.n; wr_set pRsph := p3BE + 23
  wr_set p4P2 := x.pS4A + 4
  wr_set p4Post := p4P2 + l131RunPhase4Peel2Space u.G.n fSph
  wr_set p4V := p4Post + l131RunPhase4PostSpace lenW u.G.n kSph nC
  wr_set pNext4A := p4V + l131RunPhase4VertsSpace u.G.n
  wr_set pPostBuf := p4Post + 15
  wr_set pOmW := pPostBuf + 4; wr_set pOnW := pOmW + lenW
  wr_set pVsW := p4V + 14 + u.G.n; wr_set pVTW := pVsW + u.G.n
  wr_set p4E := x.pS4B + 4
  wr_set p4Soc := p4E + l131RunPhase4EdgesSpace u.G.m kAnn capS
  wr_set p4Rend := p4Soc + 9
  wr_set pNext4B := p4Rend + l131RunPhase4RendSpace capR
  wr_set pEBuf := p4E + 19
  wr_set pEW := pEBuf + u.G.m; wr_set pETW := pEW + u.G.m
  wr_set pWBOff := pETW + u.G.m + u.G.m + 3
  wr_set pWBDat := pWBOff + (kAnn + 2) + (kAnn + 1)
  wr_set pSwork := pWBDat + u.G.m
  wr_set pRwork := p4Rend + 26
  wr_set pCwork := x.p4RR + 16
  wr_set pPwork := pCwork + capC + u.G.m + 4
  wr_set pRows := pPwork + capP
  wr_set vEnd := x.p4RR + l131Stage4CSpace u.G.m u.σ u.G.n
  have hM4B := s4b_math_facts s o4 hZcard hZmem hZinj
  have hM4C := s4c_math_facts x hZcard hZmem hZinj
  wr_set p2W : List ℕ :=
    [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F]
  wr_set outA : List ℕ := l131Phase3TracePtrsA u.G.n h pTrBuf
  wr_set outL : List ℕ := [lenE, lenW]
  wr_set outF1 : List ℕ := [fSph, o.f_e.1, o.f_ext.1]
  wr_set pePtrs : List ℕ := l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf
  wr_set vOut : List ℕ := [pOmM, pCeV, o.c_e.verts.length, p3BE]
  wr_set outSph : List ℕ := [pRsph, o.R_sph.encode.length]
  wr_set postPtrs : List ℕ := l131Phase4PostPtrs lenW u.G.n kSph nC pPostBuf
  wr_set vOut4 : List ℕ := [pVsW, o4.vs_work.length, pVTW, pNext4A]
  wr_set ePtrs : List ℕ := l131Phase4WorkEdgesPtrs u.G.m kAnn capS pEBuf
  wr_set outSoc : List ℕ := [pSwork, o4.S_work.encode.length]
  wr_set outR : List ℕ := [pRwork, o4.R_work.encode.length]
  let rm : RadMaps := ⟨pOnW, pOmM, pVTW, pETW, o4.onW, o.omM, o4.vToWork, o4.eToWork⟩
  let sRR : L131RunPhase4RingsRadInput :=
    ⟨pWD, u.d, u.G.n, u.G.m, u.σ, capC, capP, rm, pTrBuf,
     pP2A, pP2, pP3Tr, p3BV + 10, p4Post, p4V, p4E, x.p4RR,
     u.prepIn.metaWords, p2W, outA, vOut, postPtrs, vOut4, ePtrs⟩
  have hRingsEq : sRR.ringsIn.rings = List.ofFn x.C_work := hM4C.hRings_eq pWD (8 * u.d.h) (u.G.n + 1) capC
  have hRadEq : sRR.radIn.radials = List.ofFn x.P_work :=
    hM4C.hRad_eq pWD pOnW pOmM pVTW pETW (u.G.n + 1) capP
  have hEncCEq : encodeCycles sRR.ringsIn.rings = encodeCycles (List.ofFn x.C_work) := by rw [hRingsEq]
  have hEncPEq : Transaction.encode ⟨sRR.radIn.radials⟩ = Transaction.encode ⟨List.ofFn x.P_work⟩ := by
    rw [hRadEq]
  have hRowsEq : encList (markedRowsList sRR.d.rInt sRR.sigma) = encList (List.ofFn fun m => (x.rows m).1) := by
    change encList (markedRowsList u.d.rInt u.σ) = _; rw [hM4C.hRows_eq]
  have hLenW : lenW = o.Γ_work_sph.length := by
    dsimp only [lenW, L131Stage3AOut.Γ_work_sph]; simp
  let encC := encodeCycles (List.ofFn x.C_work)
  let encP := Transaction.encode ⟨List.ofFn x.P_work⟩
  let uHi : L131Stage4CHiInput :=
    ⟨u.zCnt, u.pZList, u.pMz, o4.edges_work.length,
     outSph, pePtrs, outL, outF1, outSoc, outR, vOut4, ePtrs,
     [pCwork, encC.length], [pPwork, encP.length, pRows, vEnd],
     u.pCAHp, s.pS3A, s.pS3B, x.pS4A, x.pS4B, x.p4RR, x.hp,
     pP3Tr, pP3P1, pNext3A, p3B1, p3BV, p3BE, pNext3B,
     p4P2, p4Post, p4V, pNext4A, p4E, p4Soc, p4Rend, pNext4B⟩
  have hpS2_lt : u.pBuf + 4 < 2 ^ w := by
    dsimp only [u, s, l131Stage2Space, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hpWD_lt : pWD + 13 < 2 ^ w := by
    dsimp only [pWD, u, s, l131Stage2Space, l131Stage2ASpace] at hpBuf ⊢; wr_omega
  have hpP2A_lt : pP2A + 33 < 2 ^ w := by
    dsimp only [pP2A, u, s, l131Stage2Space, l131Stage2ASpace, l131RunPhase2ASpace, l131Phase2PrepSpace] at hpBuf ⊢; wr_omega
  have hpS3A_lt : s.pS3A + 3 < 2 ^ w := by dsimp only [u, s, l131Stage3ASpace] at hpS3A ⊢; wr_omega
  have hpTr_lt : pP3Tr + 12 < 2 ^ w := by
    dsimp only [pP3Tr, u, s, l131Stage3ASpace, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hpS3A ⊢; wr_omega
  have hpP1_lt : pP3P1 + 18 < 2 ^ w := by
    dsimp only [pP3P1, pP3Tr, h, u, s, l131Stage3ASpace, l131RunPhase3Peel1Space] at hpS3A ⊢; wr_omega
  have hpTrBuf_lt : pTrBuf + 4 < 2 ^ w := by
    dsimp only [pTrBuf, pP3Tr, u, s, l131Stage3ASpace, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hpS3A ⊢; wr_omega
  have hpDE_lt : pTrBuf + 4 + 8 * u.d.h + 8 * u.d.h + (u.G.n + 1) + (u.G.n + 1) < 2 ^ w := by
    have hdh : u.d.h = h := rfl
    rw [hdh]
    dsimp only [pTrBuf, pP3Tr, h, u, s, l131Stage3ASpace, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hpS3A ⊢; wr_omega
  have hpS3B_lt : s.pS3B + 4 < 2 ^ w := by dsimp only [u, s, l131Stage3BSpace] at hpS3B ⊢; wr_omega
  have hp3B1_lt : p3B1 + 27 < 2 ^ w := by
    dsimp only [p3B1, u, s, l131Stage3BSpace, l131RunPhase3SphPESpace] at hpS3B ⊢; wr_omega
  have hp3BV_lt : p3BV + 14 < 2 ^ w := by
    dsimp only [p3BV, p3B1, u, s, l131Stage3BSpace, l131RunPhase3SphVSpace] at hpS3B ⊢; wr_omega
  have hpOmM_lt : pOmM + o.omM.length < 2 ^ w := by
    rw [hM4C.honE_len]
    dsimp only [pOmM, p3BV, p3B1, u, s, l131Stage3BSpace, l131RunPhase3SphVSpace] at hpS3B ⊢; wr_omega
  have hp3BE_lt : p3BE + 23 < 2 ^ w := by
    dsimp only [p3BE, p3BV, p3B1, u, s, l131Stage3BSpace, l131RunPhase3SphEmitSpace] at hpS3B ⊢; wr_omega
  have hpS4A_lt : x.pS4A + 4 < 2 ^ w := by dsimp only [u, s, l131Stage4ASpace] at hpS4A ⊢; wr_omega
  have hp4Post_lt : p4Post + 14 < 2 ^ w := by
    dsimp only [p4Post, p4P2, u, s, l131Stage4ASpace, l131RunPhase4PostSpace] at hpS4A ⊢; wr_omega
  have hpOnW_lt : pOnW + o4.onW.length < 2 ^ w := by
    rw [hM4C.honW_len]
    dsimp only [pOnW, pOmW, pPostBuf, p4Post, p4P2, u, s, l131Stage4ASpace, l131RunPhase4PostSpace,
      l131Phase4PostSpace] at hpS4A ⊢; wr_omega
  have hp4V_lt : p4V + 14 < 2 ^ w := by
    dsimp only [p4V, p4Post, p4P2, u, s, l131Stage4ASpace, l131RunPhase4VertsSpace] at hpS4A ⊢; wr_omega
  have hpVTW_lt : pVTW + o4.vToWork.length < 2 ^ w := by
    rw [hM4B.hVTW_len]
    dsimp only [pVTW, pVsW, p4V, p4Post, p4P2, u, s, l131Stage4ASpace, l131RunPhase4VertsSpace] at hpS4A ⊢; wr_omega
  have hpS4B_lt : x.pS4B + 4 < 2 ^ w := by dsimp only [u, s, l131Stage4BSpace] at hpS4B ⊢; wr_omega
  have hp4E_lt : p4E + 19 < 2 ^ w := by
    dsimp only [p4E, u, s, l131Stage4BSpace, l131RunPhase4EdgesSpace] at hpS4B ⊢; wr_omega
  have hpETW_lt : pETW + o4.eToWork.length < 2 ^ w := by
    rw [hM4B.hETW_len]
    dsimp only [pETW, pEW, pEBuf, p4E, u, s, l131Stage4BSpace, l131RunPhase4EdgesSpace,
      l131Phase4WorkEdgesSpace] at hpS4B ⊢; wr_omega
  have hpSoc_lt : p4Soc + 9 < 2 ^ w := by
    dsimp only [p4Soc, p4E, capS, u, s, l131Stage4BSpace] at hpS4B ⊢; wr_omega
  have hpRend_lt : p4Rend + 26 < 2 ^ w := by
    dsimp only [p4Rend, p4Soc, p4E, capS, u, s, l131Stage4BSpace, l131RunPhase4RendSpace] at hpS4B ⊢; wr_omega
  have hsp4C : l131Stage4CSpace u.G.m u.σ u.G.n = 16 + capC + (u.G.m + 4 + capP + (3 * u.σ + 5)) := rfl
  have hp4RR' : x.p4RR + (16 + capC + (u.G.m + 4 + capP + (3 * u.σ + 5))) < 2 ^ w := by
    rw [← hsp4C]; exact hp4RR
  have hp4RR_16 : x.p4RR + 16 < 2 ^ w := by wr_omega
  have hcapC_lt : l131CapCwork u.σ u.G.n < 2 ^ w := by dsimp only [capC] at hp4RR'; wr_omega
  have hcapP_lt : capP < 2 ^ w := by wr_omega
  have hsRR_match : sRR.ArgsMatch := by
    dsimp only [L131RunPhase4RingsRadInput.ArgsMatch, sRR, rm, p2W, outA, vOut, postPtrs, vOut4, ePtrs,
      L131Stage2Input.prepIn, L131Phase2PrepInput.metaWords,
      l131Phase3TracePtrsA, l131Phase4PostPtrs, l131Phase4WorkEdgesPtrs]
    have hdh : u.d.h = h := rfl
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine List.cons.injEq .. |>.mpr ⟨rfl, List.cons.injEq .. |>.mpr ⟨rfl,
      List.cons.injEq .. |>.mpr ⟨rfl, List.cons.injEq .. |>.mpr ⟨by wr_omega,
      List.cons.injEq .. |>.mpr ⟨rfl, List.cons.injEq .. |>.mpr ⟨rfl,
      List.cons.injEq .. |>.mpr ⟨by wr_omega, List.cons.injEq .. |>.mpr ⟨by wr_omega,
      List.cons.injEq .. |>.mpr ⟨by wr_omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have huHi_pre : uHi.PreOk w := by
    refine ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hpCA, hpS3A_lt, hpS3B_lt, hpS4A_lt, hpS4B_lt,
      hp3BE_lt, hp3B1_lt, hpTr_lt, hpP1_lt, hpSoc_lt, hpRend_lt, hp4V_lt, hp4E_lt, hp4RR_16, hpHp⟩
  have hCoreB : S4C_CoreBnds w sRR uHi u.pCAHp u.pBuf s.pS3A s.pS3B x.pS4A x.pS4B x.p4RR x.hp
      pWD pP2A pP2 pP3Tr p3BV (p3BV + 10) p4Post p4V p4E u.G.n u.σ capC capP
      (l131Stage4CCost u.G.m u.σ u.G.n) u.prepIn.metaWords p2W := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcapC_lt, by dsimp only [capC, capP, l131CapCwork, l131CapP]; wr_omega,
      hcapP_lt, hpS2_lt, hpS3A_lt, hpS3B_lt, hpS4A_lt, hpS4B_lt, hpP2A_lt, by dsimp only [pP2]; wr_omega, hp3BV_lt,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, hsRR_match, hdFits, hpWD_lt, ⟨hpOnW_lt, hpOmM_lt, hpVTW_lt, hpETW_lt⟩,
      by have := u.hσ; show 2 * (u.σ + 4) + 2 < 6 * u.σ + 21; wr_omega, h2s, hrInt2,
      hM4C.hRings_pre, hM4C.hRad_pre pWD (x.p4RR + 16 + capC + u.G.m) pOnW pOmM pVTW pETW,
      by rw [hEncCEq]; exact hM4C.hEncC_le, by rw [hEncPEq]; exact hM4C.hEncP_le,
      by dsimp only [sRR]; wr_omega, by dsimp only [sRR, pP2]; wr_omega, by dsimp only [sRR]; wr_omega,
      by dsimp only [sRR]; wr_omega, hp4Post_lt, hp4V_lt, by dsimp only [sRR]; wr_omega,
      hpTrBuf_lt, by dsimp only [sRR]; wr_omega, by dsimp only [sRR]; wr_omega,
      by dsimp only [sRR]; wr_omega, hpDE_lt, hp4RR,
      huHi_pre, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [sRR, l131Stage4CCost]
    have hdh : u.d.h = 6 * u.σ + 21 := rfl
    rw [hdh]; wr_omega
  let F_pre : Assn :=
    Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3BE + 21) outSph *
    Assn.list (p4E + 18) [o4.edges_work.length] * Assn.list (p4Soc + 7) outSoc *
    Assn.list (p4Rend + 24) outR *
    Assn.list pRsph o.R_sph.encode * Assn.list pGws (o.Γ_work_sph.map Fin.val) *
    Assn.list pSwork o4.S_work.encode * Assn.list pRwork o4.R_work.encode *
    Assn.list pVsW o4.vs_work * Assn.list pEW (o4.edges_work.map Fin.val)
  let F_keep : Assn :=
    Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    Assn.list pRsph o.R_sph.encode * Assn.list pGws (o.Γ_work_sph.map Fin.val) *
    Assn.list pSwork o4.S_work.encode * Assn.list pRwork o4.R_work.encode *
    Assn.list pVsW o4.vs_work * Assn.list pEW (o4.edges_work.map Fin.val)
  refine e4c_weaken_list (B := [
    F_pre,
    Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2],
    Assn.list s.pS3A [pP3Tr, pP3P1, pNext3A],
    Assn.list s.pS3B [p3B1, p3BV, p3BE, pNext3B],
    Assn.list x.pS4A [p4P2, p4Post, p4V, pNext4A],
    Assn.list x.pS4B [p4E, p4Soc, p4Rend, pNext4B],
    Assn.list pP2A u.prepIn.metaWords,
    Assn.list pP2 p2W,
    Assn.list pP3Tr sRR.outA,
    Assn.list (p3BV + 10) sRR.vOut,
    Assn.list (p4Post + 8) sRR.postPtrs,
    Assn.list (p4V + 10) sRR.vOut4,
    Assn.list (p4E + 8) sRR.ePtrs,
    sRR.d.assn pWD,
    l131TraceScratchAssn sRR.pTrBuf sRR.n sRR.d.h,
    Assn.list sRR.rm.pOnW sRR.rm.onW,
    Assn.list sRR.rm.pOnE sRR.rm.onE,
    Assn.list sRR.rm.pVTW sRR.rm.vToWork,
    Assn.list sRR.rm.pETW sRR.rm.eToWork,
    Assn.free x.hp 23,
    Assn.free x.p4RR (l131RunPhase4RingsRadSpace sRR.mG sRR.sigma sRR.capCwork sRR.capP)]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [F_pre, sRR, rm, l131Stage4BOutAssn, l131BaseGZAssn, l131Stage4CSpace,
      p2W, outA, outL, outF1, pePtrs, vOut, outSph, postPtrs, vOut4, ePtrs, outSoc, outR]
    refine le_trans ?_ (Assn.le_mul_gc _)
    exact (e4c_pre_rearr ..).le
  refine l131Stage4C_core hCap hRR hHi F_pre F_keep _ sRR uHi
    u.pCAHp u.pBuf s.pS3A s.pS3B x.pS4A x.pS4B x.p4RR x.hp
    pWD pP2A pP2B pNext2 pP2 pP3Tr pP3P1 pNext3A p3B1 p3BV p3BE pNext3B (p3BV + 10)
    p4P2 p4Post p4V pNext4A p4E p4Soc p4Rend pNext4B
    u.G.n u.σ capC capP (l131Stage4CCost u.G.m u.σ u.G.n) u.prepIn.metaWords p2W hCoreB ?_ ?_
  · dsimp only [F_pre, F_keep, uHi, sRR, l131RingsRadDescAssn, encC, encP]
    rw [hEncCEq, hEncPEq]
    have hVEnd : x.p4RR + l131RunPhase4RingsRadSpace u.G.m u.σ capC capP = vEnd := rfl
    rw [hVEnd]
    refine le_trans (e4c_mid_rearr ..).le (e4c_drop_right _ _)
  · dsimp only [F_keep, uHi, sRR, encC, encP]
    intro ρ
    rw [hEncCEq, hEncPEq, hRowsEq]
    have hHdr :
        [u.zCnt, u.pZList, u.pMz, 1,
         outSph.getD 0 0, outSph.getD 1 0, pePtrs.getD 2 0, outL.getD 1 0,
         outF1.getD 1 0, outF1.getD 2 0, outSoc.getD 0 0, outSoc.getD 1 0,
         outR.getD 0 0, outR.getD 1 0, vOut4.getD 0 0, vOut4.getD 1 0,
         ePtrs.getD 1 0, o4.edges_work.length,
         ([pCwork, (encodeCycles (List.ofFn x.C_work)).length] : List ℕ).getD 0 0,
         ([pCwork, (encodeCycles (List.ofFn x.C_work)).length] : List ℕ).getD 1 0,
         ([pPwork, (Transaction.encode ⟨List.ofFn x.P_work⟩).length, pRows, vEnd] : List ℕ).getD 0 0,
         ([pPwork, (Transaction.encode ⟨List.ofFn x.P_work⟩).length, pRows, vEnd] : List ℕ).getD 1 0,
         ([pPwork, (Transaction.encode ⟨List.ofFn x.P_work⟩).length, pRows, vEnd] : List ℕ).getD 2 0] =
        [u.zCnt, u.pZList, u.pMz, 1,
         pRsph, o.R_sph.encode.length, pGws, o.Γ_work_sph.length, o.f_e.1, o.f_ext.1,
         pSwork, o4.S_work.encode.length, pRwork, o4.R_work.encode.length,
         pVsW, o4.vs_work.length, pEW, o4.edges_work.length,
         pCwork, (encodeCycles (List.ofFn x.C_work)).length,
         pPwork, (Transaction.encode ⟨List.ofFn x.P_work⟩).length, pRows] := by
      dsimp only [outSph, pePtrs, outL, outF1, outSoc, outR, vOut4, ePtrs,
        l131Phase3SphPEPtrs, l131Phase4WorkEdgesPtrs]
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hLenW]
      rfl
    rw [hHdr]
    refine le_trans ?_ (Assn.le_mul_gc _)
    dsimp only [Spec.withCost, l131Stage4CSpec]
    exact e4c_post_rearr ⟨rfl, rfl, hM4C.hWall⟩ _ _ _ _ _ _ _ _ _ _ _ _ _

end MinorDecomp.Wall
