module

public import MinorDecomp.Wall.Lemma131Exec4AMath
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Stage-4A Executor Proofs (`l131Stage4AHi`, `l131Stage4A`) for Lemma 13.1

Proves `l131Stage4AHi_meets` and `l131Stage4A_meets` for **Lemma 13.1** (`lem:wall-state`, Section
13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_e4a (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma e4a_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. Second Half (`l131Stage4AHi`) Specification and Proof -/

@[expose] public section

structure L131Stage4AHiInput where
  sP : L131RunPhase4PostInput
  sV : L131RunPhase4VertsInput
  pBuf : ℕ

structure L131Stage4AHiInput.Link (u : L131Stage4AHiInput) : Prop where
  hP2Ptr : u.sV.pP2Ptr = u.sP.pMeta + 11
  h4V : u.sV.pBuf = u.sP.pBuf + l131RunPhase4PostSpace u.sP.wp.gws.length u.sP.wp.nG
    u.sP.wp.kept.length u.sP.wp.cFace1.length
  hVm : u.sV.pMeta = u.sP.pMeta
  hVr : u.sV.pRef12 = u.sP.pRef12
  hV4P2 : u.sV.p4P2 = u.sP.p4P2
  hV4Post : u.sV.p4Post = u.sP.pBuf
  hVmW : u.sV.metaW = u.sP.metaW
  hVrW : u.sV.refW = u.sP.refW
  hVoB2 : u.sV.outB2 = u.sP.outB2
  hVpp : u.sV.postPtrs = l131Phase4PostPtrs u.sP.wp.gws.length u.sP.wp.nG
    u.sP.wp.kept.length u.sP.wp.cFace1.length (u.sP.pBuf + 15)
  hVpAnn : u.sV.wv.pAnn = u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG
  hVann : u.sV.wv.ann = filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length
  hVnG : u.sV.wv.inZ.length = u.sP.wp.nG
  hVnC : u.sV.wv.nC = u.sP.wp.cFace1.length

structure L131Stage4AHiInput.PreOk (w : ℕ) (u : L131Stage4AHiInput) : Prop where
  hw1 : 1 < 2 ^ w
  hmL : u.sP.metaW.length = 11
  hptrL : u.sV.ptrW.length = 10
  hrefL : u.sP.refW.length = 12
  holL : u.sP.outL.length = 2
  hob1L : u.sP.outB1.length = 10
  hpeL : u.sP.pePtrs.length = 12
  hresL : u.sP.res3B.length = 2
  hvoL : u.sV.vOut.length = 4
  hob2L : u.sP.outB2.length = 10
  hof2L : u.sV.outF2.length = 3
  hPm : u.sP.ArgsMatch
  hVm : u.sV.ArgsMatch
  hGws : ∀ x ∈ u.sP.wp.gws, x < u.sP.wp.sLab.length ∧ u.sP.wp.sLab.getD x 0 < u.sP.wp.nG
  hKept : ∀ i ∈ u.sP.wp.kept, i < u.sP.wp.cFace1.length ∧
    u.sP.wp.cFace1.getD i 0 < u.sP.wp.side2.length ∧ u.sP.wp.cFace1.getD i 0 < u.sP.wp.otn2.length
  hWLab : ∀ v ∈ u.sV.wv.wLab, v < u.sV.wv.inZ.length
  hCeV : ∀ v ∈ u.sV.wv.ceV, v < u.sV.wv.inZ.length
  hAnnV : ∀ i ∈ u.sV.wv.ann, i < u.sV.wv.nC ∧ ∀ v ∈ u.sV.wv.fV i, v < u.sV.wv.inZ.length
  hpBuf : u.pBuf + 4 < 2 ^ w
  hpM : u.sP.pMeta + 11 < 2 ^ w
  hpPtr : u.sV.pP2Ptr + 10 < 2 ^ w
  hpR : u.sP.pRef12 + 12 < 2 ^ w
  hpTr : u.sP.pP3Tr + 12 < 2 ^ w
  hpP1 : u.sP.pP3P1 + 18 < 2 ^ w
  hp3B1 : u.sP.p3B1 + 29 < 2 ^ w
  hpVOut : u.sV.pVOut + 4 < 2 ^ w
  hp4P2 : u.sP.p4P2 + 35 < 2 ^ w
  hp4Post : u.sP.pBuf + l131RunPhase4PostSpace u.sP.wp.gws.length u.sP.wp.nG
    u.sP.wp.kept.length u.sP.wp.cFace1.length < 2 ^ w
  hp4V : u.sV.pBuf + l131RunPhase4VertsSpace u.sV.wv.inZ.length < 2 ^ w
  hpSLab : u.sP.wp.pSLab + u.sP.wp.sLab.length < 2 ^ w
  hpGws : u.sP.wp.pGws + u.sP.wp.gws.length < 2 ^ w
  hpKept : u.sP.wp.pKept + u.sP.wp.kept.length < 2 ^ w
  hpCF1 : u.sP.wp.pCF1 + u.sP.wp.cFace1.length < 2 ^ w
  hpSide2 : u.sP.wp.pSide2 + u.sP.wp.side2.length < 2 ^ w
  hpOTN2 : u.sP.wp.pOTN2 + u.sP.wp.otn2.length < 2 ^ w
  hpInZ : u.sV.wv.pInZ + u.sV.wv.inZ.length < 2 ^ w
  hpWLab : u.sV.wv.pWLab + u.sV.wv.wLab.length < 2 ^ w
  hpCeV : u.sV.wv.pCeV + u.sV.wv.ceV.length < 2 ^ w
  hpVO : u.sV.wv.pVO + u.sV.wv.nC + 1 < 2 ^ w
  hpVD : u.sV.wv.pVD + start u.sV.wv.fV u.sV.wv.nC < 2 ^ w

def l131Stage4AHiSpec (w : ℕ) : Spec L131Stage4AHiInput where
  pre := fun u args =>
    let sP := u.sP; let sV := u.sV; let wp := sP.wp; let wv := sV.wv
    ⌜args = [sP.pMeta, sP.pRef12, sP.pP3Tr, sP.pP3P1, sP.p3B1, sV.pVOut, sP.p4P2, sP.pBuf, u.pBuf] ∧
      u.Link ∧ u.PreOk w⌝ *
    l131WorkPostDescAssn sP.pMeta sP.pRef12 sP.pP3Tr sP.pP3P1 sP.p3B1 sP.p4P2
      sP.metaW sP.refW sP.outL sP.outB1 sP.pePtrs sP.res3B sP.outB2 *
    l131WorkPostReadAssn wp *
    Assn.list sV.pP2Ptr sV.ptrW * Assn.list sV.pVOut sV.vOut * Assn.list (sV.p4P2 + 32) sV.outF2 *
    Assn.list wv.pInZ wv.inZ * Assn.list wv.pWLab wv.wLab * Assn.list wv.pCeV wv.ceV *
    Assn.adj wv.pVO wv.pVD wv.nC wv.fV *
    Assn.free u.pBuf 4 *
    Assn.free sP.pBuf (l131RunPhase4PostSpace wp.gws.length wp.nG wp.kept.length wp.cFace1.length) *
    Assn.free sV.pBuf (l131RunPhase4VertsSpace wv.inZ.length)
  post := fun u args ret =>
    let sP := u.sP; let sV := u.sV; let wp := sP.wp; let wv := sV.wv
    let pPostBuf := sP.pBuf + 15; let pOmW := pPostBuf + 4; let pOnW := pOmW + wp.gws.length
    let pAnn := pOnW + wp.nG; let pCF2 := pAnn + wp.kept.length
    let wpi : WorkPostPeelInput :=
      ⟨wp.sLab, wp.gws, wp.kept, wp.cFace1, wp.side2, wp.otn2, wp.nG, pOmW, pOnW, pAnn, pCF2⟩
    let wm : WorkMarkVertsInput := ⟨wv.wLab, wv.ceV, wv.ann, wv.nC, wv.inZ.length, wv.fV⟩
    let vs := workVertsPref wv.inZ (workVMarkList wm) wv.inZ.length
    let pVsW := sV.pBuf + 14 + wv.inZ.length; let pVTW := pVsW + wv.inZ.length
    let pEnd := sV.pBuf + l131RunPhase4VertsSpace wv.inZ.length
    ⌜args = [sP.pMeta, sP.pRef12, sP.pP3Tr, sP.pP3P1, sP.p3B1, sV.pVOut, sP.p4P2, sP.pBuf, u.pBuf] ∧
      ret = pEnd⌝ *
    Assn.list sP.pMeta sP.metaW * Assn.list sV.pP2Ptr sV.ptrW * Assn.list sP.pRef12 sP.refW *
    Assn.list (sP.pP3Tr + 10) sP.outL * Assn.list (sP.p3B1 + 15) sP.pePtrs *
    Assn.list (sP.p3B1 + 27) sP.res3B * Assn.list sV.pVOut sV.vOut *
    Assn.list (sP.p4P2 + 22) sP.outB2 * Assn.list (sV.p4P2 + 32) sV.outF2 *
    Assn.list (sP.pBuf + 8) sV.postPtrs * Assn.list (sP.pBuf + 14) [wv.ann.length] *
    Assn.list (sV.pBuf + 10) [pVsW, vs.length, pVTW, pEnd] *
    Assn.list u.pBuf [sP.p4P2, sP.pBuf, sV.pBuf, pEnd] *
    Assn.list wp.pGws wp.gws *
    Assn.list wv.pWLab wv.wLab * Assn.list wv.pCeV wv.ceV *
    Assn.adj wv.pVO wv.pVD wv.nC wv.fV *
    Assn.list pOmW (workOmW wpi) * Assn.list pOnW (workOnW wpi) *
    Assn.list pAnn wv.ann *
    Assn.list pCF2 (mapSubFacesFold wp.kept wp.cFace1 wp.otn2 wp.cFace1.length wp.kept.length) *
    Assn.list pVsW vs * Assn.list pVTW (vToWorkFold wv.inZ (workVMarkList wm) wv.inZ.length wv.inZ.length)

end

private lemma hi4a_free4 (a : ℕ) : Assn.free a 4 ≤ Assn.list a [0, 0, 0, 0] := le_rfl

private lemma hi4a_rearr_V1 (u : L131Stage4AHiInput) (hL : u.Link) :
    l131WorkPostDescAssn u.sP.pMeta u.sP.pRef12 u.sP.pP3Tr u.sP.pP3P1 u.sP.p3B1 u.sP.p4P2
      u.sP.metaW u.sP.refW u.sP.outL u.sP.outB1 u.sP.pePtrs u.sP.res3B u.sP.outB2 *
    Assn.list u.sV.pP2Ptr u.sV.ptrW * Assn.list u.sV.pVOut u.sV.vOut * Assn.list (u.sV.p4P2 + 32) u.sV.outF2 *
    Assn.list (u.sP.pBuf + 8) (l131Phase4PostPtrs u.sP.wp.gws.length u.sP.wp.nG
      u.sP.wp.kept.length u.sP.wp.cFace1.length (u.sP.pBuf + 15)) *
    Assn.list (u.sP.pBuf + 14) [(filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length).length] ≤
    (l131WorkVertsDescAssn u.sV.pMeta u.sV.pP2Ptr u.sV.pRef12 u.sV.pVOut u.sV.p4P2 u.sV.p4Post
      u.sV.metaW u.sV.ptrW u.sV.refW u.sV.vOut u.sV.outB2 u.sV.outF2 u.sV.postPtrs u.sV.wv.ann.length *
     Assn.list (u.sP.pP3Tr + 10) u.sP.outL * Assn.list (u.sP.p3B1 + 15) u.sP.pePtrs *
     Assn.list (u.sP.p3B1 + 27) u.sP.res3B) * Assn.gc := by
  unfold l131WorkPostDescAssn l131WorkVertsDescAssn
  rw [hL.hVm, hL.hVr, hL.hV4P2, hL.hV4Post, hL.hVmW, hL.hVrW, hL.hVoB2, hL.hVpp, hL.hVann]
  have hre :
      Assn.list u.sP.pMeta u.sP.metaW * Assn.list u.sP.pRef12 u.sP.refW *
      Assn.list (u.sP.pP3Tr + 10) u.sP.outL * Assn.list (u.sP.pP3P1 + 5) u.sP.outB1 *
      Assn.list (u.sP.p3B1 + 15) u.sP.pePtrs * Assn.list (u.sP.p3B1 + 27) u.sP.res3B *
      Assn.list (u.sP.p4P2 + 22) u.sP.outB2 *
      Assn.list u.sV.pP2Ptr u.sV.ptrW * Assn.list u.sV.pVOut u.sV.vOut * Assn.list (u.sP.p4P2 + 32) u.sV.outF2 *
      Assn.list (u.sP.pBuf + 8) (l131Phase4PostPtrs u.sP.wp.gws.length u.sP.wp.nG
        u.sP.wp.kept.length u.sP.wp.cFace1.length (u.sP.pBuf + 15)) *
      Assn.list (u.sP.pBuf + 14) [(filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length).length] =
      (Assn.list u.sP.pMeta u.sP.metaW * Assn.list u.sV.pP2Ptr u.sV.ptrW * Assn.list u.sP.pRef12 u.sP.refW *
       Assn.list u.sV.pVOut u.sV.vOut * Assn.list (u.sP.p4P2 + 22) u.sP.outB2 *
       Assn.list (u.sP.p4P2 + 32) u.sV.outF2 *
       Assn.list (u.sP.pBuf + 8) (l131Phase4PostPtrs u.sP.wp.gws.length u.sP.wp.nG
         u.sP.wp.kept.length u.sP.wp.cFace1.length (u.sP.pBuf + 15)) *
       Assn.list (u.sP.pBuf + 14) [(filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length).length] *
       Assn.list (u.sP.pP3Tr + 10) u.sP.outL * Assn.list (u.sP.p3B1 + 15) u.sP.pePtrs *
       Assn.list (u.sP.p3B1 + 27) u.sP.res3B) *
      Assn.list (u.sP.pP3P1 + 5) u.sP.outB1 := by ac_rfl
  rw [hre]; exact c1_sep_drop_right _ _

private lemma hi4a_rearr_V2 (u : L131Stage4AHiInput) (hL : u.Link) :
    l131WorkPostReadAssn u.sP.wp *
    Assn.list u.sV.wv.pInZ u.sV.wv.inZ * Assn.list u.sV.wv.pWLab u.sV.wv.wLab *
    Assn.list u.sV.wv.pCeV u.sV.wv.ceV *
    Assn.adj u.sV.wv.pVO u.sV.wv.pVD u.sV.wv.nC u.sV.wv.fV *
    Assn.list (u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG)
      (filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length) ≤
    (l131WorkVertsReadAssn u.sV.wv * Assn.list u.sP.wp.pGws u.sP.wp.gws) * Assn.gc := by
  unfold l131WorkPostReadAssn l131WorkVertsReadAssn
  rw [hL.hVpAnn, hL.hVann]
  have hre :
      Assn.list u.sP.wp.pSLab u.sP.wp.sLab * Assn.list u.sP.wp.pGws u.sP.wp.gws *
      Assn.list u.sP.wp.pKept u.sP.wp.kept * Assn.list u.sP.wp.pCF1 u.sP.wp.cFace1 *
      Assn.list u.sP.wp.pSide2 u.sP.wp.side2 * Assn.list u.sP.wp.pOTN2 u.sP.wp.otn2 *
      Assn.list u.sV.wv.pInZ u.sV.wv.inZ * Assn.list u.sV.wv.pWLab u.sV.wv.wLab *
      Assn.list u.sV.wv.pCeV u.sV.wv.ceV *
      Assn.adj u.sV.wv.pVO u.sV.wv.pVD u.sV.wv.nC u.sV.wv.fV *
      Assn.list (u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG)
        (filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length) =
      (Assn.list u.sV.wv.pInZ u.sV.wv.inZ * Assn.list u.sV.wv.pWLab u.sV.wv.wLab *
       Assn.list u.sV.wv.pCeV u.sV.wv.ceV *
       Assn.list (u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG)
         (filterSubCellsPref u.sP.wp.kept u.sP.wp.cFace1 u.sP.wp.side2 u.sP.wp.kept.length) *
       Assn.adj u.sV.wv.pVO u.sV.wv.pVD u.sV.wv.nC u.sV.wv.fV *
       Assn.list u.sP.wp.pGws u.sP.wp.gws) *
      (Assn.list u.sP.wp.pSLab u.sP.wp.sLab * Assn.list u.sP.wp.pKept u.sP.wp.kept *
       Assn.list u.sP.wp.pCF1 u.sP.wp.cFace1 * Assn.list u.sP.wp.pSide2 u.sP.wp.side2 *
       Assn.list u.sP.wp.pOTN2 u.sP.wp.otn2) := by ac_rfl
  rw [hre]; exact c1_sep_drop_right _ _

private lemma hi4a_rearr_end (u : L131Stage4AHiInput) (hL : u.Link) :
    l131WorkVertsDescAssn u.sV.pMeta u.sV.pP2Ptr u.sV.pRef12 u.sV.pVOut u.sV.p4P2 u.sV.p4Post
      u.sV.metaW u.sV.ptrW u.sV.refW u.sV.vOut u.sV.outB2 u.sV.outF2 u.sV.postPtrs u.sV.wv.ann.length *
    l131WorkVertsReadAssn u.sV.wv ≤
    (Assn.list u.sP.pMeta u.sP.metaW * Assn.list u.sV.pP2Ptr u.sV.ptrW * Assn.list u.sP.pRef12 u.sP.refW *
     Assn.list u.sV.pVOut u.sV.vOut * Assn.list (u.sP.p4P2 + 22) u.sP.outB2 *
     Assn.list (u.sV.p4P2 + 32) u.sV.outF2 * Assn.list (u.sP.pBuf + 8) u.sV.postPtrs *
     Assn.list (u.sP.pBuf + 14) [u.sV.wv.ann.length] *
     Assn.list u.sV.wv.pWLab u.sV.wv.wLab * Assn.list u.sV.wv.pCeV u.sV.wv.ceV *
     Assn.list (u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG) u.sV.wv.ann *
     Assn.adj u.sV.wv.pVO u.sV.wv.pVD u.sV.wv.nC u.sV.wv.fV) * Assn.gc := by
  unfold l131WorkVertsDescAssn l131WorkVertsReadAssn
  rw [hL.hVm, hL.hVr, hL.hV4P2, hL.hV4Post, hL.hVmW, hL.hVrW, hL.hVoB2, hL.hVpAnn]
  have hre :
      Assn.list u.sP.pMeta u.sP.metaW * Assn.list u.sV.pP2Ptr u.sV.ptrW * Assn.list u.sP.pRef12 u.sP.refW *
      Assn.list u.sV.pVOut u.sV.vOut * Assn.list (u.sP.p4P2 + 22) u.sP.outB2 *
      Assn.list (u.sP.p4P2 + 32) u.sV.outF2 * Assn.list (u.sP.pBuf + 8) u.sV.postPtrs *
      Assn.list (u.sP.pBuf + 14) [u.sV.wv.ann.length] *
      (Assn.list u.sV.wv.pInZ u.sV.wv.inZ * Assn.list u.sV.wv.pWLab u.sV.wv.wLab *
       Assn.list u.sV.wv.pCeV u.sV.wv.ceV *
       Assn.list (u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG) u.sV.wv.ann *
       Assn.adj u.sV.wv.pVO u.sV.wv.pVD u.sV.wv.nC u.sV.wv.fV) =
      (Assn.list u.sP.pMeta u.sP.metaW * Assn.list u.sV.pP2Ptr u.sV.ptrW * Assn.list u.sP.pRef12 u.sP.refW *
       Assn.list u.sV.pVOut u.sV.vOut * Assn.list (u.sP.p4P2 + 22) u.sP.outB2 *
       Assn.list (u.sP.p4P2 + 32) u.sV.outF2 * Assn.list (u.sP.pBuf + 8) u.sV.postPtrs *
       Assn.list (u.sP.pBuf + 14) [u.sV.wv.ann.length] *
       Assn.list u.sV.wv.pWLab u.sV.wv.wLab * Assn.list u.sV.wv.pCeV u.sV.wv.ceV *
       Assn.list (u.sP.pBuf + 15 + 4 + u.sP.wp.gws.length + u.sP.wp.nG) u.sV.wv.ann *
       Assn.adj u.sV.wv.pVO u.sV.wv.pVD u.sV.wv.nC u.sV.wv.fV) *
      Assn.list u.sV.wv.pInZ u.sV.wv.inZ := by ac_rfl
  rw [hre]; exact c1_sep_drop_right _ _

public theorem l131Stage4AHi_meets {w : ℕ} {p : Program} {f postP vertsP : ℕ}
    (hp : p.procs[f]? = some (l131Stage4AHi postP vertsP))
    (hPo : Meets w p postP ((l131RunPhase4PostSpec w).withCost fun u _ =>
      l131RunPhase4PostCost u.wp.gws.length u.wp.kept.length))
    (hVe : Meets w p vertsP ((l131RunPhase4VertsSpec w).withCost fun u _ =>
      l131RunPhase4VertsCost u.wv.wLab.length u.wv.ceV.length u.wv.ann.length
        (u.wv.ann.map fun i => (u.wv.fV i).length).sum u.wv.inZ.length)) :
    Meets w p f ((l131Stage4AHiSpec w).withCost fun u _ =>
      l131RunPhase4PostCost u.sP.wp.gws.length u.sP.wp.kept.length +
      l131RunPhase4VertsCost u.sV.wv.wLab.length u.sV.wv.ceV.length u.sV.wv.ann.length
        (u.sV.wv.ann.map fun i => (u.sV.wv.fV i).length).sum u.sV.wv.inZ.length + 220) := by
  sep_enter u with hL hP
  apply e4a_hide_post; intro Q' hQ'
  rcases hP with ⟨hw1, hmL, hptrL, hrefL, holL, hob1L, hpeL, hresL, hvoL, hob2L, hof2L,
    hPm, hVm, hGws, hKept, hWLab, hCeV, hAnnV, hpBuf, hpM, hpPtr, hpR, hpTr, hpP1, hp3B1,
    hpVOut, hp4P2, hp4Post, hp4V, hpSLab, hpGws, hpKept, hpCF1, hpSide2, hpOTN2,
    hpInZ, hpWLab, hpCeV, hpVO, hpVD⟩
  sep_apply (hi4a_free4 u.pBuf)
  sep_step; (try subst pP2Ptr); rw [← hL.hP2Ptr]
  sep_step from u.sP
  (try subst p4V); rw [← hL.h4V]
  clear holL hob1L hpeL hresL hPm hGws hKept hpTr hpP1 hp3B1 hpSLab hpGws hpKept hpCF1 hpSide2 hpOTN2
  sep_apply (hi4a_rearr_V1 u hL)
  sep_apply (hi4a_rearr_V2 u hL)
  have hV_args : u.sV.pMeta = u.sP.pMeta ∧ u.sV.pRef12 = u.sP.pRef12 ∧
      u.sV.p4P2 = u.sP.p4P2 ∧ u.sV.p4Post = u.sP.pBuf :=
    ⟨hL.hVm, hL.hVr, hL.hV4P2, hL.hV4Post⟩
  have hV_len : u.sV.metaW.length = 11 ∧ u.sV.refW.length = 12 ∧ u.sV.outB2.length = 10 ∧
      u.sV.postPtrs.length = 6 :=
    ⟨by rw [hL.hVmW]; exact hmL, by rw [hL.hVrW]; exact hrefL, by rw [hL.hVoB2]; exact hob2L,
     by rw [hL.hVpp]; rfl⟩
  have hAnn_le : u.sV.wv.ann.length ≤ u.sP.wp.kept.length := by
    rw [hL.hVann]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hV_ptr : u.sV.pMeta + 11 < 2 ^ w ∧ u.sV.pRef12 + 12 < 2 ^ w ∧ u.sV.p4P2 + 35 < 2 ^ w ∧
      u.sV.p4Post + 15 < 2 ^ w ∧ u.sV.wv.pAnn + u.sV.wv.ann.length < 2 ^ w :=
    ⟨by rw [hL.hVm]; exact hpM, by rw [hL.hVr]; exact hpR, by rw [hL.hV4P2]; exact hp4P2,
     by rw [hL.hV4Post]; dsimp only [l131RunPhase4PostSpace, l131Phase4PostSpace] at hp4Post; wr_omega,
     by rw [hL.hVpAnn]; dsimp only [l131RunPhase4PostSpace, l131Phase4PostSpace] at hp4Post; wr_omega⟩
  sep_step from u.sV
  (try subst pNext)
  clear hV_args hV_len hAnn_le hV_ptr hw1 hmL hptrL hrefL hvoL hob2L hof2L hVm
    hWLab hCeV hAnnV hpM hpPtr hpR hpVOut hp4P2 hp4Post hpInZ hpWLab hpCeV hpVO hpVD
  sep_step; sep_step; sep_step; sep_step
  sep_apply (hi4a_rearr_end u hL)
  subst hQ'
  sep_step

/-! ## 2. First Half (`l131Stage4A_core`) and Top-Level `l131Stage4A_meets` -/

private lemma e4a_pre_rearr (aBase aD aS2 aMeta aPtr aP2 aInZ aCTG aRef aPO aVO aEO
    aS3A aOutA aOutL aTrScr aOutB1 aOutF1 aST0 aST1 aST2 aSLab
    aS3B aPePtrs aRes3B aOmE aGws aKept aCF1 aCeE aVOut aOmM aCeV aOutSph aRsph aFree : Assn) :
    ((aBase * aD * aS2 * aMeta * aPtr * aP2 * aInZ * aCTG * aRef *
      (aPO * aVO * aEO) * aS3A * aOutA * aOutL * aTrScr * aOutB1 * aOutF1 *
      (aST0 * aST1 * aST2 * aSLab)) *
     aS3B * aPePtrs * aRes3B * aOmE * aGws * aKept * aCF1 * aCeE * aVOut * aOmM * aCeV * aOutSph * aRsph) * aFree =
    (aBase * aD * aTrScr * aP2 * aCTG * aPO * aEO * aOutA * aOmE * aCeE * aOmM * aOutSph * aRsph *
     aPtr * aRef * aVOut * aInZ * aCeV * aVO * aKept * aCF1 * aRes3B) *
    aS2 * aS3A * aS3B * aMeta *
    aOutL * aOutB1 * aOutF1 * aPePtrs * (aST0 * aST1 * aST2 * aSLab) * aGws * aFree := by
  ac_rfl

private lemma e4a_mid_rearr (aBase aD aTrScr aP2 aCTG aPO aEO aOutA aOmE aCeE aOmM aOutSph aRsph
    aPtr aRef aVOut aInZ aCeV aVO aKept aCF1 aRes3B
    aS2 aS3A aS3B aMeta
    aOutL aOutB1 aOutF1 aPePtrs aST0 aST1 aST2 aSLab aGws
    aOutB2 aOutF2 aSide2 aOTN2 aWT0 aWT1 aWT2 aWLab : Assn) :
    (aBase * aD * aTrScr * aP2 * aCTG * aPO * aEO * aOutA * aOmE * aCeE * aOmM * aOutSph * aRsph *
     aPtr * aRef * aVOut * aInZ * aCeV * aVO * aKept * aCF1 * aRes3B) *
    aS2 * aS3A * aS3B * aMeta *
    aOutL * aOutB1 * aOutF1 * aPePtrs * (aST0 * aST1 * aST2 * aSLab) * aGws *
    aOutB2 * aOutF2 * aSide2 * aOTN2 * (aWT0 * aWT1 * aWT2 * aWLab) =
    ((aBase * aD * aTrScr * aP2 * aCTG * aPO * aEO * aOutA * aOmE * aCeE * aOmM * aOutSph * aRsph *
      aS2 * aS3A * aS3B * aOutF1 * aWT0 * aWT1 * aWT2) *
     (aMeta * aRef * aOutL * aOutB1 * aPePtrs * aRes3B * aOutB2) *
     (aSLab * aGws * aKept * aCF1 * aSide2 * aOTN2) *
     aPtr * aVOut * aOutF2 * aInZ * aWLab * aCeV * aVO) *
    (aST0 * aST1 * aST2) := by
  ac_rfl

private lemma e4a_post_rearr (aBase aD aTrScr aP2 aCTG aPO aEO aOutA aOmE aCeE aOmM aOutSph aRsph
    aS2 aS3A aS3B aOutF1 aWT0 aWT1 aWT2
    aMeta aPtr aRef aOutL aPePtrs aRes3B aVOut aOutB2 aOutF2 aPostPtrs aKAnn aVOut4 aS4A
    aGws aWLab aCeV aVO aOmW aOnW aAnn aCF2 aVsW aVTW : Assn) :
    (aBase * aD * aTrScr * aP2 * aCTG * aPO * aEO * aOutA * aOmE * aCeE * aOmM * aOutSph * aRsph *
     aS2 * aS3A * aS3B * aOutF1 * aWT0 * aWT1 * aWT2) *
    aMeta * aPtr * aRef * aOutL * aPePtrs * aRes3B * aVOut * aOutB2 * aOutF2 * aPostPtrs * aKAnn * aVOut4 * aS4A *
    aGws * aWLab * aCeV * aVO * aOmW * aOnW * aAnn * aCF2 * aVsW * aVTW =
    aBase * aD * aTrScr * aS2 * aMeta * aPtr * aP2 * aRef * aS3A * aOutA * aOutL * aOutF1 *
    aS3B * aPePtrs * aRes3B * aVOut * aOutSph * aS4A * aOutB2 * aOutF2 * aPostPtrs * aKAnn * aVOut4 *
    aCTG * (aPO * aVO * aEO) * aOmE * aGws * aCeE * aOmM * aCeV * aRsph *
    (aWT0 * aWT1 * aWT2 * aWLab) * aOmW * aOnW * aAnn * aCF2 * aVsW * aVTW := by
  ac_rfl

private lemma e4a_step_drop_st (aKeep aST0 aST1 aST2 : Assn)
    [Affine aST0] [Affine aST1] [Affine aST2] :
    aKeep * (aST0 * aST1 * aST2) ≤ aKeep * Assn.gc :=
  c1_sep_drop_right _ _

private lemma e4a_weaken_list {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A B : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : A.prod ≤ B.prod * Assn.gc) (hSE : SE w p names l c B s Q) :
    SE w p names l c A s Q := by
  refine (Tri.gc_pre hSE).mono_pre fun ρ => ?_
  calc ⌜ρ = argRegs l⌝ * $ c * A.prod
      ≤ ⌜ρ = argRegs l⌝ * $ c * (B.prod * Assn.gc) := Assn.mul_le_mul_of_le le_rfl h
    _ = _ := by ac_rfl

private lemma e4a_assoc24 (c a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Assn) :
    c * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * (a9 * (a10 * (a11 * (a12 *
      (a13 * (a14 * (a15 * (a16 * (a17 * (a18 * (a19 * (a20 * (a21 * (a22 * (a23 * a24))))))))))))))))))))))) =
    c * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 *
      a13 * a14 * a15 * a16 * a17 * a18 * a19 * a20 * a21 * a22 * a23 * a24) := by ac_rfl

private structure S4A_CoreBnds (w : ℕ) (sP2 : L131RunPhase4Peel2Input)
    (pS2 pS3A pS3B pBuf pP2A pP2B p3BV pVOut p4Post p4V szPost szV : ℕ) (metaW : List ℕ) : Prop where
  hmL : metaW.length = 11
  hm1 : metaW.getD 1 0 = sP2.n
  hpS2 : pS2 + 4 < 2 ^ w
  hpS3A : pS3A + 3 < 2 ^ w
  hpS3B : pS3B + 4 < 2 ^ w
  hpP2A : pP2A + 11 < 2 ^ w
  hpVOut : pVOut = p3BV + 10
  hpVOut_lt : p3BV + 10 < 2 ^ w
  hp4P2 : sP2.pBuf = pBuf + 4
  hp4P2_lt : pBuf + 4 < 2 ^ w
  hp4Post : p4Post = sP2.pBuf + l131RunPhase4Peel2Space sP2.n sP2.M_sph.F
  holL : sP2.outL.length = 2
  hob1L : sP2.outB1.length = 10
  hof1L : sP2.outF1.length = 3
  hpeL : sP2.pePtrs.length = 12
  hP2m : sP2.ArgsMatch
  hMs_v : sP2.M_sph.IsValid
  hMs_χ : sP2.M_sph.eulerChar = 2
  hGws_cyc : sP2.M_sph.toMap.IsCycle sP2.Γ_work_sph
  hGw_le : sP2.Γ_work_sph.length ≤ sP2.n + 1
  hpTr : sP2.pP3Tr + 12 < 2 ^ w
  hpP1 : sP2.pP3P1 + 18 < 2 ^ w
  hp3B1 : sP2.p3B1 + 29 < 2 ^ w
  hpST0 : sP2.pST0 + sP2.M_sph.F < 2 ^ w
  hpST1 : sP2.pST1 + sP2.M_sph.F < 2 ^ w
  hpST2 : sP2.pST2 + sP2.M_sph.F < 2 ^ w
  hpSLab : sP2.pSLab + sP2.M_sph.F < 2 ^ w
  hpGws : sP2.pGws + sP2.Γ_work_sph.length < 2 ^ w
  hpP2Buf : sP2.pBuf + l131RunPhase4Peel2Space sP2.n sP2.M_sph.F < 2 ^ w
  hszPost : szPost = szPost
  hszV : szV = szV

private lemma l131Stage4A_core {w : ℕ} {p : Program} {peel2P hiP : ℕ}
    (hP2 : Meets w p peel2P ((l131RunPhase4Peel2Spec w).withCost fun u _ =>
      l131RunPhase4Peel2Cost u.M_sph.F u.Γ_work_sph.length))
    (hHi : Meets w p hiP ((l131Stage4AHiSpec w).withCost fun u _ =>
      l131RunPhase4PostCost u.sP.wp.gws.length u.sP.wp.kept.length +
      l131RunPhase4VertsCost u.sV.wv.wLab.length u.sV.wv.ceV.length u.sV.wv.ann.length
        (u.sV.wv.ann.map fun i => (u.sV.wv.fV i).length).sum u.sV.wv.inZ.length + 220))
    (F_pre : Assn) (Q : Outcome → Regs → Assn)
    (sP2 : L131RunPhase4Peel2Input)
    (pS2 pS3A pS3B pBuf pWD pP2A pP2B pNext2 pNext3A p3BV p3BE pNext3B pVOut p4Post p4V szPost szV cost : ℕ)
    (metaW : List ℕ)
    (hB : S4A_CoreBnds w sP2 pS2 pS3A pS3B pBuf pP2A pP2B p3BV pVOut p4Post p4V szPost szV metaW)
    (mkHi : ∀ (side₂ : List ℕ), side₂.length = sP2.M_sph.F →
      (∀ z : Fin sP2.M_sph.F, side₂.getD z.1 0 = 1 ↔ sP2.M_sph.toMap.SameFaceSide sP2.Γ_work_sph sP2.f_e z) →
      (∀ z < sP2.M_sph.F, side₂.getD z 0 = 0 ∨ side₂.getD z 0 = 1) →
      Σ' (uHi : L131Stage4AHiInput) (F_keep : Assn),
        uHi.Link ∧ uHi.PreOk w ∧
        uHi.sP.pMeta = pP2A ∧ uHi.sP.pRef12 = pP2B ∧ uHi.sP.pP3Tr = sP2.pP3Tr ∧
        uHi.sP.pP3P1 = sP2.pP3P1 ∧ uHi.sP.p3B1 = sP2.p3B1 ∧ uHi.sV.pVOut = pVOut ∧
        uHi.sP.p4P2 = sP2.pBuf ∧ uHi.sP.pBuf = p4Post ∧ uHi.sV.pBuf = p4V ∧ uHi.pBuf = pBuf ∧
        l131RunPhase4PostSpace uHi.sP.wp.gws.length uHi.sP.wp.nG uHi.sP.wp.kept.length uHi.sP.wp.cFace1.length = szPost ∧
        l131RunPhase4VertsSpace uHi.sV.wv.inZ.length = szV ∧
        (let F := sP2.M_sph.F; let capV := sP2.n + 1; let pMid2 := sP2.pBuf + 35
         let pTank2 := pMid2 + F; let pOTN2 := pTank2 + (F + F) + capV + F
         let pWT0 := pOTN2 + F; let pWT1 := pWT0 + F; let pWT2 := pWT1 + F; let pWLab := pWT2 + F
         let C' := sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e
         let kept₂ := keptFlagsBySide sP2.M_sph.toMap side₂
         let M_work0 := concretePeelMap sP2.M_sph C' kept₂
         let fWork := (oldToNewTable sP2.M_sph.toMap side₂).getD (sP2.M_sph.t2 (C'.getD 0 sP2.f_e)).1 0
         let fEW := (oldToNewTable sP2.M_sph.toMap side₂).getD sP2.f_e.1 0
         F_pre *
         Assn.list pS2 [pWD, pP2A, pP2B, pNext2] *
         Assn.list pS3A [sP2.pP3Tr, sP2.pP3P1, pNext3A] *
         Assn.list pS3B [sP2.p3B1, p3BV, p3BE, pNext3B] *
         Assn.list pP2A metaW *
         Assn.list (sP2.pP3Tr + 10) sP2.outL * Assn.list (sP2.pP3P1 + 5) sP2.outB1 *
         Assn.list (sP2.pP3P1 + 15) sP2.outF1 * Assn.list (sP2.p3B1 + 15) sP2.pePtrs *
         l131MapPrefixAssn sP2.pST0 sP2.pST1 sP2.pST2 sP2.pSLab sP2.M_sph *
         Assn.list sP2.pGws (sP2.Γ_work_sph.map Fin.val) *
         Assn.list (sP2.pBuf + 22) (l131PeelBufPtrs capV F pMid2) *
         Assn.list (sP2.pBuf + 32) [M_work0.F, fWork, fEW] *
         Assn.list pTank2 side₂ * Assn.list pOTN2 (oldToNewTable sP2.M_sph.toMap side₂) *
         l131MapPrefixAssn pWT0 pWT1 pWT2 pWLab M_work0 ≤
         (F_keep *
          l131WorkPostDescAssn uHi.sP.pMeta uHi.sP.pRef12 uHi.sP.pP3Tr uHi.sP.pP3P1 uHi.sP.p3B1 uHi.sP.p4P2
            uHi.sP.metaW uHi.sP.refW uHi.sP.outL uHi.sP.outB1 uHi.sP.pePtrs uHi.sP.res3B uHi.sP.outB2 *
          l131WorkPostReadAssn uHi.sP.wp *
          Assn.list uHi.sV.pP2Ptr uHi.sV.ptrW * Assn.list uHi.sV.pVOut uHi.sV.vOut *
          Assn.list (uHi.sV.p4P2 + 32) uHi.sV.outF2 *
          Assn.list uHi.sV.wv.pInZ uHi.sV.wv.inZ * Assn.list uHi.sV.wv.pWLab uHi.sV.wv.wLab *
          Assn.list uHi.sV.wv.pCeV uHi.sV.wv.ceV *
          Assn.adj uHi.sV.wv.pVO uHi.sV.wv.pVD uHi.sV.wv.nC uHi.sV.wv.fV) * Assn.gc) ∧
        (let sP := uHi.sP; let sV := uHi.sV; let wp := sP.wp; let wv := sV.wv
         let pPostBuf := sP.pBuf + 15; let pOmW := pPostBuf + 4; let pOnW := pOmW + wp.gws.length
         let pAnn := pOnW + wp.nG; let pCF2 := pAnn + wp.kept.length
         let wpi : WorkPostPeelInput :=
           ⟨wp.sLab, wp.gws, wp.kept, wp.cFace1, wp.side2, wp.otn2, wp.nG, pOmW, pOnW, pAnn, pCF2⟩
         let wm : WorkMarkVertsInput := ⟨wv.wLab, wv.ceV, wv.ann, wv.nC, wv.inZ.length, wv.fV⟩
         let vs := workVertsPref wv.inZ (workVMarkList wm) wv.inZ.length
         let pVsW := sV.pBuf + 14 + wv.inZ.length; let pVTW := pVsW + wv.inZ.length
         let pEnd := sV.pBuf + l131RunPhase4VertsSpace wv.inZ.length
         ∀ ρ : Regs,
           F_keep *
           Assn.list sP.pMeta sP.metaW * Assn.list sV.pP2Ptr sV.ptrW * Assn.list sP.pRef12 sP.refW *
           Assn.list (sP.pP3Tr + 10) sP.outL * Assn.list (sP.p3B1 + 15) sP.pePtrs *
           Assn.list (sP.p3B1 + 27) sP.res3B * Assn.list sV.pVOut sV.vOut *
           Assn.list (sP.p4P2 + 22) sP.outB2 * Assn.list (sV.p4P2 + 32) sV.outF2 *
           Assn.list (sP.pBuf + 8) sV.postPtrs * Assn.list (sP.pBuf + 14) [wv.ann.length] *
           Assn.list (sV.pBuf + 10) [pVsW, vs.length, pVTW, pEnd] *
           Assn.list uHi.pBuf [sP.p4P2, sP.pBuf, sV.pBuf, pEnd] *
           Assn.list wp.pGws wp.gws *
           Assn.list wv.pWLab wv.wLab * Assn.list wv.pCeV wv.ceV *
           Assn.adj wv.pVO wv.pVD wv.nC wv.fV *
           Assn.list pOmW (workOmW wpi) * Assn.list pOnW (workOnW wpi) *
           Assn.list pAnn wv.ann *
           Assn.list pCF2 (mapSubFacesFold wp.kept wp.cFace1 wp.otn2 wp.cFace1.length wp.kept.length) *
           Assn.list pVsW vs * Assn.list pVTW (vToWorkFold wv.inZ (workVMarkList wm) wv.inZ.length wv.inZ.length) ≤
           Q (Outcome.returned pEnd) ρ * Assn.gc) ∧
        cost ≥ l131RunPhase4Peel2Cost sP2.M_sph.F sP2.Γ_work_sph.length +
          (l131RunPhase4PostCost uHi.sP.wp.gws.length uHi.sP.wp.kept.length +
           l131RunPhase4VertsCost uHi.sV.wv.wLab.length uHi.sV.wv.ceV.length uHi.sV.wv.ann.length
             (uHi.sV.wv.ann.map fun i => (uHi.sV.wv.fV i).length).sum uHi.sV.wv.inZ.length + 220) + 180) :
    SE w p ["pS2", "pS3A", "pS3B", "pBuf", "pP2A", "pP2B", "pP3Tr", "pP3P1",
            "p3B1", "p3BV", "n", "pVOut", "p4P2", "p4Post", "pNext"]
      [pS2, pS3A, pS3B, pBuf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (cost : ℤ)
      [F_pre,
       Assn.list pS2 [pWD, pP2A, pP2B, pNext2],
       Assn.list pS3A [sP2.pP3Tr, sP2.pP3P1, pNext3A],
       Assn.list pS3B [sP2.p3B1, p3BV, p3BE, pNext3B],
       Assn.list pP2A metaW,
       Assn.list (sP2.pP3Tr + 10) sP2.outL, Assn.list (sP2.pP3P1 + 5) sP2.outB1,
       Assn.list (sP2.pP3P1 + 15) sP2.outF1, Assn.list (sP2.p3B1 + 15) sP2.pePtrs,
       l131MapPrefixAssn sP2.pST0 sP2.pST1 sP2.pST2 sP2.pSLab sP2.M_sph,
       Assn.list sP2.pGws (sP2.Γ_work_sph.map Fin.val),
       Assn.free pBuf 4,
       Assn.free sP2.pBuf (l131RunPhase4Peel2Space sP2.n sP2.M_sph.F),
       Assn.free p4Post szPost,
       Assn.free p4V szV]
      (l131Stage4A peel2P hiP) Q := by
  rcases hB with ⟨hmL, hm1, hpS2, hpS3A, hpS3B, hpP2A, hpVOut, hpVOut_lt, hp4P2, hp4P2_lt,
    hp4Post, holL, hob1L, hof1L, hpeL, hP2m, hMs_v, hMs_χ, hGws_cyc, hGw_le,
    hpTr, hpP1, hp3B1, hpST0, hpST1, hpST2, hpSLab, hpGws, hpP2Buf, _, _⟩
  have hm1' : metaW[1]'(by wr_omega) = sP2.n := by rw [← List.getD_eq_getElem]; exact hm1
  dsimp only [l131Stage4A]
  sep_step; (try subst pP2A_1); sep_step; (try subst pP2B_1)
  sep_step; (try subst pP3Tr); sep_step; (try subst pP3P1)
  sep_step; (try subst p3B1); sep_step; (try subst p3BV_1)
  sep_step; rw [hm1']
  sep_step; rw [← hpVOut]
  sep_step; rw [← hp4P2]
  sep_step from sP2
  (try subst p4Post_1); rw [← hp4Post]
  clear hm1 hm1' hpS2 hpS3A hpS3B hpP2A hpVOut hpVOut_lt hp4P2 hp4P2_lt hp4Post
    holL hob1L hof1L hpeL hP2m hMs_v hMs_χ hGws_cyc hGw_le
    hpTr hpP1 hp3B1 hpST0 hpST1 hpST2 hpSLab hpGws hpP2Buf
  rcases mkHi side₂ (by assumption) (by assumption) (by assumption) with
    ⟨uHi, F_keep, hHiL, hHiP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hszP, hszV, hMid, hPost, hCost⟩
  refine e4a_weaken_list (B := [F_keep,
      l131WorkPostDescAssn uHi.sP.pMeta uHi.sP.pRef12 uHi.sP.pP3Tr uHi.sP.pP3P1 uHi.sP.p3B1 uHi.sP.p4P2
        uHi.sP.metaW uHi.sP.refW uHi.sP.outL uHi.sP.outB1 uHi.sP.pePtrs uHi.sP.res3B uHi.sP.outB2,
      l131WorkPostReadAssn uHi.sP.wp,
      Assn.list uHi.sV.pP2Ptr uHi.sV.ptrW, Assn.list uHi.sV.pVOut uHi.sV.vOut,
      Assn.list (uHi.sV.p4P2 + 32) uHi.sV.outF2,
      Assn.list uHi.sV.wv.pInZ uHi.sV.wv.inZ, Assn.list uHi.sV.wv.pWLab uHi.sV.wv.wLab,
      Assn.list uHi.sV.wv.pCeV uHi.sV.wv.ceV,
      Assn.adj uHi.sV.wv.pVO uHi.sV.wv.pVD uHi.sV.wv.nC uHi.sV.wv.fV,
      Assn.free pBuf 4, Assn.free p4Post szPost, Assn.free p4V szV]) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    have hL :
        F_pre * (Assn.list pS2 [pWD, pP2A, pP2B, pNext2] * (Assn.list pS3A [sP2.pP3Tr, sP2.pP3P1, pNext3A] *
        (Assn.list pS3B [sP2.p3B1, p3BV, p3BE, pNext3B] * (Assn.list pP2A metaW *
        (Assn.free pBuf 4 * (Assn.free p4Post szPost * (Assn.free p4V szV *
        (Assn.list (sP2.pP3Tr + 10) sP2.outL * (Assn.list (sP2.pP3P1 + 5) sP2.outB1 *
        (Assn.list (sP2.pP3P1 + 15) sP2.outF1 * (Assn.list (sP2.p3B1 + 15) sP2.pePtrs *
        (l131MapPrefixAssn sP2.pST0 sP2.pST1 sP2.pST2 sP2.pSLab sP2.M_sph *
        (Assn.list sP2.pGws (sP2.Γ_work_sph.map Fin.val) *
        (Assn.list (sP2.pBuf + 22) (l131PeelBufPtrs (sP2.n + 1) sP2.M_sph.F (sP2.pBuf + 35)) *
        (Assn.list (sP2.pBuf + 32)
          [(concretePeelMap sP2.M_sph (sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e)
              (keptFlagsBySide sP2.M_sph.toMap side₂)).F,
           (oldToNewTable sP2.M_sph.toMap side₂).getD
             (sP2.M_sph.t2 ((sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e).getD 0 sP2.f_e)).1 0,
           (oldToNewTable sP2.M_sph.toMap side₂).getD sP2.f_e.1 0] *
        (Assn.list (sP2.pBuf + 35 + sP2.M_sph.F) side₂ *
        (Assn.list (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F)
          (oldToNewTable sP2.M_sph.toMap side₂) *
        l131MapPrefixAssn
          (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F)
          (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F)
          (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F)
          (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F)
          (concretePeelMap sP2.M_sph (sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e)
            (keptFlagsBySide sP2.M_sph.toMap side₂))))))))))))))))))) =
        (F_pre *
         Assn.list pS2 [pWD, pP2A, pP2B, pNext2] *
         Assn.list pS3A [sP2.pP3Tr, sP2.pP3P1, pNext3A] *
         Assn.list pS3B [sP2.p3B1, p3BV, p3BE, pNext3B] *
         Assn.list pP2A metaW *
         Assn.list (sP2.pP3Tr + 10) sP2.outL * Assn.list (sP2.pP3P1 + 5) sP2.outB1 *
         Assn.list (sP2.pP3P1 + 15) sP2.outF1 * Assn.list (sP2.p3B1 + 15) sP2.pePtrs *
         l131MapPrefixAssn sP2.pST0 sP2.pST1 sP2.pST2 sP2.pSLab sP2.M_sph *
         Assn.list sP2.pGws (sP2.Γ_work_sph.map Fin.val) *
         Assn.list (sP2.pBuf + 22) (l131PeelBufPtrs (sP2.n + 1) sP2.M_sph.F (sP2.pBuf + 35)) *
         Assn.list (sP2.pBuf + 32)
           [(concretePeelMap sP2.M_sph (sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e)
               (keptFlagsBySide sP2.M_sph.toMap side₂)).F,
            (oldToNewTable sP2.M_sph.toMap side₂).getD
              (sP2.M_sph.t2 ((sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e).getD 0 sP2.f_e)).1 0,
            (oldToNewTable sP2.M_sph.toMap side₂).getD sP2.f_e.1 0] *
         Assn.list (sP2.pBuf + 35 + sP2.M_sph.F) side₂ *
         Assn.list (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F)
           (oldToNewTable sP2.M_sph.toMap side₂) *
         l131MapPrefixAssn
           (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F)
           (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F)
           (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F)
           (sP2.pBuf + 35 + sP2.M_sph.F + (sP2.M_sph.F + sP2.M_sph.F) + (sP2.n + 1) + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F + sP2.M_sph.F)
           (concretePeelMap sP2.M_sph (sP2.M_sph.toMap.alignCycleToSide sP2.Γ_work_sph sP2.f_e)
             (keptFlagsBySide sP2.M_sph.toMap side₂))) *
        (Assn.free pBuf 4 * Assn.free p4Post szPost * Assn.free p4V szV) := by ac_rfl
    rw [hL]
    exact le_trans (Assn.mul_le_mul_of_le hMid le_rfl) (by
      have hR :
          (F_keep *
           l131WorkPostDescAssn uHi.sP.pMeta uHi.sP.pRef12 uHi.sP.pP3Tr uHi.sP.pP3P1 uHi.sP.p3B1 uHi.sP.p4P2
             uHi.sP.metaW uHi.sP.refW uHi.sP.outL uHi.sP.outB1 uHi.sP.pePtrs uHi.sP.res3B uHi.sP.outB2 *
           l131WorkPostReadAssn uHi.sP.wp *
           Assn.list uHi.sV.pP2Ptr uHi.sV.ptrW * Assn.list uHi.sV.pVOut uHi.sV.vOut *
           Assn.list (uHi.sV.p4P2 + 32) uHi.sV.outF2 *
           Assn.list uHi.sV.wv.pInZ uHi.sV.wv.inZ * Assn.list uHi.sV.wv.pWLab uHi.sV.wv.wLab *
           Assn.list uHi.sV.wv.pCeV uHi.sV.wv.ceV *
           Assn.adj uHi.sV.wv.pVO uHi.sV.wv.pVD uHi.sV.wv.nC uHi.sV.wv.fV) * Assn.gc *
          (Assn.free pBuf 4 * Assn.free p4Post szPost * Assn.free p4V szV) =
          (F_keep * (l131WorkPostDescAssn uHi.sP.pMeta uHi.sP.pRef12 uHi.sP.pP3Tr uHi.sP.pP3P1 uHi.sP.p3B1 uHi.sP.p4P2
             uHi.sP.metaW uHi.sP.refW uHi.sP.outL uHi.sP.outB1 uHi.sP.pePtrs uHi.sP.res3B uHi.sP.outB2 *
           (l131WorkPostReadAssn uHi.sP.wp *
           (Assn.list uHi.sV.pP2Ptr uHi.sV.ptrW * (Assn.list uHi.sV.pVOut uHi.sV.vOut *
           (Assn.list (uHi.sV.p4P2 + 32) uHi.sV.outF2 *
           (Assn.list uHi.sV.wv.pInZ uHi.sV.wv.inZ * (Assn.list uHi.sV.wv.pWLab uHi.sV.wv.wLab *
           (Assn.list uHi.sV.wv.pCeV uHi.sV.wv.ceV *
           (Assn.adj uHi.sV.wv.pVO uHi.sV.wv.pVD uHi.sV.wv.nC uHi.sV.wv.fV *
           (Assn.free pBuf 4 * (Assn.free p4Post szPost * Assn.free p4V szV)))))))))))) * Assn.gc := by ac_rfl
      rw [hR])
  rw [← h10, ← h8, ← hszP, ← h9, ← hszV]
  sep_step from uHi
  (try subst pNext)
  clear hHiL hHiP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hszP hszV hMid
  sep_step
  · rw [e4a_assoc24]
    have hgc (A : Assn) : Assn.gc * (A * Assn.gc) ≤ A * Assn.gc := by
      rw [show Assn.gc * (A * Assn.gc) = A * Assn.gc * Assn.gc by ac_rfl, Assn.mul_gc_mul_gc]
    refine le_trans ?_ (hgc _)
    exact Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) (hPost _)

public theorem l131Stage4A_meets {w : ℕ} {p : Program} {f peel2P hiP : ℕ}
    (hp : p.procs[f]? = some (l131Stage4A peel2P hiP))
    (hP2 : Meets w p peel2P ((l131RunPhase4Peel2Spec w).withCost fun u _ =>
      l131RunPhase4Peel2Cost u.M_sph.F u.Γ_work_sph.length))
    (hHi : Meets w p hiP ((l131Stage4AHiSpec w).withCost fun u _ =>
      l131RunPhase4PostCost u.sP.wp.gws.length u.sP.wp.kept.length +
      l131RunPhase4VertsCost u.sV.wv.wLab.length u.sV.wv.ceV.length u.sV.wv.ann.length
        (u.sV.wv.ann.map fun i => (u.sV.wv.fV i).length).sum u.sV.wv.inZ.length + 220)) :
    Meets w p f ((l131Stage4ASpec w).withCost fun x _ =>
      let s := x.s; let u := s.u; let o := s.o
      l131Stage4ACost o.M_sph.F o.Γ_w.length o.keptSphIdxs.length
        o.M_sph.F u.G.n o.keptSphIdxs.length
        (start (fun i => (u.R0.cells.getD i emptyCell).verts) u.s₀.R.cells.length) u.G.n) := by
  sep_enter x with hw1 hZcard hZmem hZinj hpG hpS2 hpS3A hpS3B hpS4A
  rcases x with ⟨⟨u, o, pS3A, pS3B⟩, pS4A⟩
  dsimp only at hw1 hZcard hZmem hZinj hpG hpS2 hpS3A hpS3B hpS4A ⊢
  have hM3 := s3b_math_facts u o hZcard hZmem hZinj
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen; wr_set oeLen := u.origE.length
  wr_set nC := u.s₀.R.cells.length; wr_set h := 6 * u.σ + 21; wr_set F := o.T.map.F
  wr_set lenE := o.Γ_e.length; wr_set lenW := o.Γ_w.length
  wr_set kSph := o.keptSphIdxs.length; wr_set fSph := o.M_sph.F
  wr_set capR := l131CapR rLen u.G.n u.G.m
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  wr_set pPrep := pP2A + 33; wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m
  wr_set pGTC := pCTG + oeLen; wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF
  wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  wr_set pRefBuf := pP2B + 20
  wr_set pP3Tr := pS3A + 3; wr_set pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  wr_set pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n F
  wr_set pTrBuf := pP3Tr + 12; wr_set pMid1 := pP3P1 + 18
  wr_set pOTN1 := pMid1 + F + (F + F) + (u.G.n + 1) + F
  wr_set pST0 := pOTN1 + F; wr_set pST1 := pST0 + F; wr_set pST2 := pST1 + F; wr_set pSLab := pST2 + F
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
  wr_set inZ := markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt
  wr_set ctg := u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0
  wr_set fP := fun i => (u.R0.cells.getD i emptyCell).ports
  wr_set fV := fun i => (u.R0.cells.getD i emptyCell).verts
  wr_set fE := fun i => (u.R0.cells.getD i emptyCell).edges
  wr_set pPO := pRefBuf; wr_set pPD := pPO + (nC + 1)
  wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1)
  wr_set cf1 := mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
    (oldToNewTable o.T.map.toMap o.side₁) nC
  wr_set metaW := u.prepIn.metaWords
  wr_set ptrW := l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep
  wr_set p2W := [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F]
  wr_set refW := l131Phase2RefinePtrs nC rLen oeLen pRefBuf
  wr_set outA := l131Phase3TracePtrsA u.G.n h pTrBuf
  wr_set outL := [lenE, lenW]
  wr_set outB1 := l131PeelBufPtrs (u.G.n + 1) F pMid1
  wr_set outF1 := [fSph, o.f_e.1, o.f_ext.1]
  wr_set pePtrs := l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf
  wr_set res3B := [kSph, o.c_e.edges.length]
  wr_set vOut := [pOmM, pCeV, o.c_e.verts.length, p3BE]
  have hR0_len : u.R0.cells.length = nC := List.length_map _
  have hGwLen : o.Γ_work_sph.length = lenW := by simp [L131Stage3AOut.Γ_work_sph, lenW]
  have hM3_bnds : fSph ≤ F ∧ lenW ≤ u.G.n ∧ kSph ≤ nC ∧ start fV nC ≤ rLen ∧
      inZ.length = u.G.n ∧ o.c_e.verts.length ≤ u.G.n :=
    ⟨hM3.hMsF_le_F, hM3.hGw_le, hM3.hk_le_nC, hM3.hV_le, hM3.hinZ_len, by
      rw [← hM3.hceV_eq]; simpa [centerVertsPref] using List.length_filter_le _ (List.range u.G.n)⟩
  have hPtrB : u.pBuf + 4 < 2 ^ w ∧ pP2A + 11 < 2 ^ w ∧ pP2A + 11 + 10 < 2 ^ w ∧
      pP2B + 12 < 2 ^ w ∧ pS3A + 3 < 2 ^ w ∧ pP3Tr + 12 < 2 ^ w ∧ pP3P1 + 18 < 2 ^ w ∧
      pS3B + 4 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ pVOut + 4 < 2 ^ w ∧ pS4A + 4 < 2 ^ w ∧
      p4P2 + l131RunPhase4Peel2Space u.G.n fSph < 2 ^ w ∧
      p4Post + l131RunPhase4PostSpace lenW u.G.n kSph nC < 2 ^ w ∧
      p4V + l131RunPhase4VertsSpace u.G.n < 2 ^ w := by
    have h1 := hM3_bnds.1
    dsimp only [l131Stage2Space, l131Stage2ASpace, l131RunPhase2ASpace, l131Phase2PrepSpace, l131RunPhase2BSpace, l131Phase2RefineSpace] at hpS2
    dsimp only [l131Stage3ASpace, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace, l131RunPhase3Peel1Space, l131PeelBufSpace] at hpS3A
    dsimp only [l131Stage3BSpace, l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase3SphVSpace, l131RunPhase3SphEmitSpace] at hpS3B
    dsimp only [l131Stage4ASpace, l131RunPhase4Peel2Space, l131PeelBufSpace, l131RunPhase4PostSpace, l131Phase4PostSpace, l131RunPhase4VertsSpace] at hpS4A
    dsimp only [pP2A, pP2B, pP3Tr, pP3P1, p3B1, p3BV, pVOut, p4P2, p4Post, p4V,
      oeLen, rLen, nC, h, F, lenE, lenW, kSph, fSph, capR,
      l131RunPhase2ASpace, l131Phase2PrepSpace, l131RunPhase2BSpace, l131Phase2RefineSpace,
      l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace, l131RunPhase3Peel1Space, l131PeelBufSpace,
      l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase3SphVSpace,
      l131RunPhase4Peel2Space, l131RunPhase4PostSpace, l131Phase4PostSpace, l131RunPhase4VertsSpace]
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  have hArrB : pST0 + fSph < 2 ^ w ∧ pST1 + fSph < 2 ^ w ∧ pST2 + fSph < 2 ^ w ∧ pSLab + fSph < 2 ^ w ∧
      pGws + lenW < 2 ^ w ∧ pKept + kSph < 2 ^ w ∧ pCF1 + nC < 2 ^ w ∧
      pInZ + u.G.n < 2 ^ w ∧ pCeV + o.c_e.verts.length < 2 ^ w ∧
      pVO + nC + 1 < 2 ^ w ∧ pVD + start fV nC < 2 ^ w := by
    have h1 := hM3_bnds.1; have h3 := hM3_bnds.2.2.1; have h4 := hM3_bnds.2.2.2.1; have h6 := hM3_bnds.2.2.2.2.2
    dsimp only [rLen, nC] at h4
    dsimp only [l131Stage2Space, l131Stage2ASpace, l131RunPhase2ASpace, l131Phase2PrepSpace, l131RunPhase2BSpace, l131Phase2RefineSpace] at hpS2
    dsimp only [l131Stage3ASpace, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace, l131RunPhase3Peel1Space, l131PeelBufSpace] at hpS3A
    dsimp only [l131Stage3BSpace, l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase3SphVSpace, l131RunPhase3SphEmitSpace] at hpS3B
    dsimp only [pST0, pST1, pST2, pSLab, pOTN1, pMid1, pP3P1, pP3Tr, pGws, pKept, pCF1, pOmE, pPEBuf,
      p3B1, pInZ, pPrep, pP2A, pCeV, pOmM, p3BV, pVO, pVD, pPD, pPO, pRefBuf, pP2B,
      oeLen, rLen, nC, h, F, lenE, lenW, kSph, fSph, capR,
      l131RunPhase2ASpace, l131Phase2PrepSpace, l131RunPhase2BSpace, l131Phase2RefineSpace,
      l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace, l131RunPhase3Peel1Space, l131PeelBufSpace,
      l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase3SphVSpace]
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega⟩
  have hAdj : l131R0CellsAdjAssn pRefBuf rLen u.R0 =
      Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV * Assn.adj pEO pED nC fE := by
    unfold l131R0CellsAdjAssn; dsimp only; rw [hR0_len]
  let F_pre : Assn :=
    l131BaseGZAssn u * u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
    Assn.list (pP2A + 21) p2W * Assn.list pCTG ctg *
    Assn.adj pPO pPD nC fP * Assn.adj pEO pED nC fE *
    Assn.list pP3Tr outA * Assn.list pOmE o.Ω_e * Assn.list pCeE o.c_e.edges *
    Assn.list pOmM o.omM * Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
    Assn.list pRsph o.R_sph.encode *
    Assn.list (pP2A + 11) ptrW * Assn.list pP2B refW * Assn.list pVOut vOut *
    Assn.list pInZ inZ * Assn.list pCeV o.c_e.verts * Assn.adj pVO pVD nC fV *
    Assn.list pKept (o.keptSphIdxs.map Fin.val) * Assn.list pCF1 cf1 * Assn.list (p3B1 + 27) res3B
  let sP2 : L131RunPhase4Peel2Input :=
    ⟨o.M_sph, o.Γ_work_sph, o.f_e, u.G.n, pST0, pST1, pST2, pSLab, pGws,
     pP3Tr, pP3P1, p3B1, p4P2, outL, outB1, outF1, pePtrs⟩
  have hPreEq : l131Stage3BOutAssn ⟨u, o, pS3A, pS3B⟩ *
      Assn.free pS4A (l131Stage4ASpace lenW u.G.n kSph nC fSph) =
      ([F_pre,
        Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2],
        Assn.list pS3A [sP2.pP3Tr, sP2.pP3P1, pNext3A],
        Assn.list pS3B [sP2.p3B1, p3BV, p3BE, pNext3B],
        Assn.list pP2A metaW,
        Assn.list (sP2.pP3Tr + 10) sP2.outL, Assn.list (sP2.pP3P1 + 5) sP2.outB1,
        Assn.list (sP2.pP3P1 + 15) sP2.outF1, Assn.list (sP2.p3B1 + 15) sP2.pePtrs,
        l131MapPrefixAssn sP2.pST0 sP2.pST1 sP2.pST2 sP2.pSLab sP2.M_sph,
        Assn.list sP2.pGws (sP2.Γ_work_sph.map Fin.val),
        Assn.free pS4A 4,
        Assn.free sP2.pBuf (l131RunPhase4Peel2Space sP2.n sP2.M_sph.F),
        Assn.free p4Post (l131RunPhase4PostSpace lenW u.G.n kSph nC),
        Assn.free p4V (l131RunPhase4VertsSpace u.G.n)] : List Assn).prod := by
    have hfs : Assn.free pS4A (l131Stage4ASpace lenW u.G.n kSph nC fSph) =
        Assn.free pS4A 4 * Assn.free p4P2 (l131RunPhase4Peel2Space u.G.n fSph) *
        Assn.free p4Post (l131RunPhase4PostSpace lenW u.G.n kSph nC) *
        Assn.free p4V (l131RunPhase4VertsSpace u.G.n) := by
      rw [show l131Stage4ASpace lenW u.G.n kSph nC fSph =
        4 + (l131RunPhase4Peel2Space u.G.n fSph +
          (l131RunPhase4PostSpace lenW u.G.n kSph nC + l131RunPhase4VertsSpace u.G.n)) by
        dsimp only [l131Stage4ASpace]; wr_omega]
      simp only [free_split_e4a, mul_assoc]; rfl
    unfold l131Stage3BOutAssn l131Stage3APersistAssn l131MapPrefixAssn
    dsimp only [F_pre, sP2]; rw [hAdj, hfs]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have h1 := e4a_pre_rearr (l131BaseGZAssn u) (u.d.assn pWD)
      (Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2]) (Assn.list pP2A metaW)
      (Assn.list (pP2A + 11) ptrW) (Assn.list (pP2A + 21) p2W) (Assn.list pInZ inZ)
      (Assn.list pCTG ctg) (Assn.list pP2B refW)
      (Assn.adj pPO pPD nC fP) (Assn.adj pVO pVD nC fV) (Assn.adj pEO pED nC fE)
      (Assn.list pS3A [pP3Tr, pP3P1, pNext3A]) (Assn.list pP3Tr outA)
      (Assn.list (pP3Tr + 10) outL) (l131TraceScratchAssn pTrBuf u.G.n h)
      (Assn.list (pP3P1 + 5) outB1) (Assn.list (pP3P1 + 15) outF1)
      (Assn.list pST0 (mapT0Table o.M_sph.toMap)) (Assn.list pST1 (mapT1Table o.M_sph.toMap))
      (Assn.list pST2 (mapT2Table o.M_sph.toMap)) (Assn.list pSLab (nodeMapLabTable o.M_sph))
      (Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B]) (Assn.list (p3B1 + 15) pePtrs)
      (Assn.list (p3B1 + 27) res3B) (Assn.list pOmE o.Ω_e)
      (Assn.list pGws (o.Γ_work_sph.map Fin.val)) (Assn.list pKept (o.keptSphIdxs.map Fin.val))
      (Assn.list pCF1 cf1) (Assn.list pCeE o.c_e.edges) (Assn.list pVOut vOut)
      (Assn.list pOmM o.omM) (Assn.list pCeV o.c_e.verts)
      (Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length]) (Assn.list pRsph o.R_sph.encode)
      (Assn.free pS4A 4 * Assn.free p4P2 (l131RunPhase4Peel2Space u.G.n fSph) *
       Assn.free p4Post (l131RunPhase4PostSpace lenW u.G.n kSph nC) *
       Assn.free p4V (l131RunPhase4VertsSpace u.G.n))
    simpa only [mul_assoc] using h1
  unfold SE
  rw [show ([l131Stage3BOutAssn ⟨u, o, pS3A, pS3B⟩,
      Assn.free pS4A (l131Stage4ASpace lenW u.G.n kSph nC fSph)] : List Assn).prod =
      l131Stage3BOutAssn ⟨u, o, pS3A, pS3B⟩ *
      Assn.free pS4A (l131Stage4ASpace lenW u.G.n kSph nC fSph) by simp, hPreEq]
  have hCoreB : S4A_CoreBnds w sP2 u.pBuf pS3A pS3B pS4A pP2A pP2B p3BV pVOut p4Post p4V
      (l131RunPhase4PostSpace lenW u.G.n kSph nC) (l131RunPhase4VertsSpace u.G.n) metaW :=
    ⟨rfl, rfl, hPtrB.1, hPtrB.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.1, hPtrB.2.1,
     rfl, by have := hPtrB.2.2.2.2.2.2.2.2.2.1; dsimp only [pVOut] at this; wr_omega,
     rfl, hPtrB.2.2.2.2.2.2.2.2.2.2.1, rfl,
     rfl, rfl, rfl, rfl,
     ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [sP2, outL, hGwLen]⟩,
     o.hMs_v, o.hMs_χ, o.hGws_cyc, by change o.Γ_work_sph.length ≤ u.G.n + 1; rw [hGwLen]; have := hM3_bnds.2.1; wr_omega,
     hPtrB.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.1,
     hArrB.1, hArrB.2.1, hArrB.2.2.1, hArrB.2.2.2.1,
     by change pGws + o.Γ_work_sph.length < 2 ^ w; rw [hGwLen]; exact hArrB.2.2.2.2.1,
     hPtrB.2.2.2.2.2.2.2.2.2.2.2.1, rfl, rfl⟩
  refine l131Stage4A_core hP2 hHi F_pre _ sP2 u.pBuf pS3A pS3B pS4A pWD pP2A pP2B pNext2 pNext3A
    p3BV p3BE pNext3B pVOut p4Post p4V (l131RunPhase4PostSpace lenW u.G.n kSph nC) (l131RunPhase4VertsSpace u.G.n)
    (l131Stage4ACost fSph lenW kSph fSph u.G.n kSph (start fV nC) u.G.n) metaW hCoreB ?_
  intro side₂ hs_len hs_side hs_01
  obtain ⟨hfw_lt, hfew_lt⟩ := lemma131_peel2_bounds o.hMs_v o.hMs_χ o.hGws_cyc o.f_e side₂ hs_side
  let o4 : L131Stage4AOut ⟨u, o, pS3A, pS3B⟩ := ⟨side₂, hs_len, hs_side, hs_01, hfw_lt, hfew_lt⟩
  have hM4 := s4a_math_facts ⟨u, o, pS3A, pS3B⟩ o4 hZcard hZmem hZinj
  wr_set pMid2 := p4P2 + 35
  wr_set pTank2 := pMid2 + fSph
  wr_set pOTN2 := pTank2 + (fSph + fSph) + (u.G.n + 1) + fSph
  wr_set pWT0 := pOTN2 + fSph; wr_set pWT1 := pWT0 + fSph; wr_set pWT2 := pWT1 + fSph; wr_set pWLab := pWT2 + fSph
  wr_set outB2 := l131PeelBufPtrs (u.G.n + 1) fSph pMid2
  wr_set outF2 := [o4.M_work0.F, o4.f_work.1, o4.f_e_work.1]
  wr_set pPostBuf := p4Post + 15
  wr_set pOmW := pPostBuf + 4; wr_set pOnW := pOmW + lenW
  wr_set pAnn := pOnW + u.G.n; wr_set pCF2 := pAnn + kSph
  wr_set postPtrs := l131Phase4PostPtrs lenW u.G.n kSph nC pPostBuf
  have hMwork_eq : concretePeelMap o.M_sph (o.M_sph.toMap.alignCycleToSide o.Γ_work_sph o.f_e)
      (keptFlagsBySide o.M_sph.toMap side₂) = o4.M_work0 := by
    dsimp only [L131Stage4AOut.M_work0, L131Stage4AOut.kept₂, o4]; rw [← hM4.hΓws'_eq]
  have houtF2_eq :
      [(concretePeelMap o.M_sph (o.M_sph.toMap.alignCycleToSide o.Γ_work_sph o.f_e)
          (keptFlagsBySide o.M_sph.toMap side₂)).F,
       (oldToNewTable o.M_sph.toMap side₂).getD
         (o.M_sph.t2 ((o.M_sph.toMap.alignCycleToSide o.Γ_work_sph o.f_e).getD 0 o.f_e)).1 0,
       (oldToNewTable o.M_sph.toMap side₂).getD o.f_e.1 0] = outF2 := by
    rw [hMwork_eq, hM4.hf_work_val, hM4.hf_e_work_val]
  let sP : L131RunPhase4PostInput :=
    ⟨⟨nodeMapLabTable o.M_sph, o.Γ_work_sph.map Fin.val, o.keptSphIdxs.map Fin.val, cf1, side₂,
      oldToNewTable o.M_sph.toMap side₂, u.G.n, pSLab, pGws, pKept, pCF1, pTank2, pOTN2, pPostBuf⟩,
     pP2A, pP2B, pP3Tr, pP3P1, p3B1, p4P2, p4Post,
     metaW, refW, outL, outB1, pePtrs, res3B, outB2⟩
  let sV : L131RunPhase4VertsInput :=
    ⟨⟨inZ, nodeMapLabTable o4.M_work0, o.c_e.verts, o4.annIdxs.map Fin.val, nC, fV,
      pInZ, pWLab, pCeV, pAnn, pVO, pVD⟩,
     pP2A, pP2A + 11, pP2B, pVOut, p4P2, p4Post, p4V,
     metaW, ptrW, refW, vOut, outB2, outF2, postPtrs⟩
  let uHi : L131Stage4AHiInput := ⟨sP, sV, pS4A⟩
  let F_keep : Assn :=
    l131BaseGZAssn u * u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
    Assn.list (pP2A + 21) p2W * Assn.list pCTG ctg *
    Assn.adj pPO pPD nC fP * Assn.adj pEO pED nC fE *
    Assn.list pP3Tr outA * Assn.list pOmE o.Ω_e * Assn.list pCeE o.c_e.edges *
    Assn.list pOmM o.omM * Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
    Assn.list pRsph o.R_sph.encode *
    Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] *
    Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
    Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
    Assn.list (pP3P1 + 15) outF1 *
    Assn.list pWT0 (mapT0Table o4.M_work0.toMap) *
    Assn.list pWT1 (mapT1Table o4.M_work0.toMap) *
    Assn.list pWT2 (mapT2Table o4.M_work0.toMap)
  have hcf1_len : cf1.length = nC := by simp [cf1, mapFacesPref]
  have hGws_mlen : (o.Γ_work_sph.map Fin.val).length = lenW := by simp [hGwLen]
  have hKept_mlen : (o.keptSphIdxs.map Fin.val).length = kSph := by simp [kSph]
  have hOTN2_len : (oldToNewTable o.M_sph.toMap side₂).length = fSph := by
    dsimp only [oldToNewTable]; rw [oldToNewPrefix_length]
  have hAnn_len : sV.wv.ann.length = o4.annIdxs.length := by simp [sV]
  have hAnn_nd : o4.annIdxs.Nodup := (List.nodup_finRange _).filter _ |>.filter _
  have hTotV2 : ((o4.annIdxs.map Fin.val).map fun i => (fV i).length).sum ≤ start fV nC := by
    rw [← hR0_len]; exact c1_cell_sum_le_start o4.annIdxs hAnn_nd fV
  refine ⟨uHi, F_keep, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hM3_bnds.2.2.2.2.1, hcf1_len.symm⟩
    · change p4V = p4Post + l131RunPhase4PostSpace (o.Γ_work_sph.map Fin.val).length u.G.n
        (o.keptSphIdxs.map Fin.val).length cf1.length
      rw [hGws_mlen, hKept_mlen, hcf1_len]
    · change postPtrs = l131Phase4PostPtrs (o.Γ_work_sph.map Fin.val).length u.G.n
        (o.keptSphIdxs.map Fin.val).length cf1.length (p4Post + 15)
      rw [hGws_mlen, hKept_mlen, hcf1_len]
    · change pAnn = p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n
      rw [hGws_mlen]
    · change o4.annIdxs.map Fin.val = filterSubCellsPref (o.keptSphIdxs.map Fin.val) cf1 side₂
        (o.keptSphIdxs.map Fin.val).length
      rw [hKept_mlen]; exact hM4.hAnn_eq.symm
  · have h4P2_b := hPtrB.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [l131RunPhase4Peel2Space, l131PeelBufSpace] at h4P2_b
    refine ⟨hw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, by dsimp only [uHi, sP, refW, l131Phase2RefinePtrs]; rw [hcf1_len]; rfl,
       by dsimp only [uHi, sP, outL]; rw [hGws_mlen]; rfl,
       by dsimp only [uHi, sP, res3B]; rw [hKept_mlen]; rfl, rfl, by
         dsimp only [uHi, sP, L131WorkPostInput.argWords, outB1, pePtrs, outL, res3B, outB2,
           l131PeelBufPtrs, l131Phase3SphPEPtrs, pSLab, pST2, pST1, pST0, pOTN1, pMid1,
           pGws, pOmE, pPEBuf, pKept, pCF1, pTank2, pOTN2, pMid2, fSph, F, lenE, lenW, nC]
         rw [hGws_mlen, hKept_mlen]
         simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl⟩,
      by dsimp only [L131RunPhase4VertsInput.ArgsMatch, uHi, sV, L131WorkVertsInput.argWords,
           metaW, L131Phase2PrepInput.metaWords, L131Stage2Input.prepIn, ptrW, l131Phase2PrepPtrs,
           outB2, l131PeelBufPtrs, outF2, vOut, postPtrs, l131Phase4PostPtrs, refW, l131Phase2RefinePtrs,
           pInZ, pWLab, pWT2, pWT1, pWT0, pOTN2, pTank2, pMid2, pAnn, pOnW, pOmW, pPostBuf,
           pVO, pVD, pPD, pPO, fSph, lenW, kSph, nC, rLen]
         rw [hM3_bnds.2.2.2.2.1, nodeMapLabTable_length]
         simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some],
      hM4.hGws_lt,
      by dsimp only [uHi, sP]; rw [hcf1_len]; exact hM4.hKept_cf1,
      by dsimp only [uHi, sV]; rw [hM3_bnds.2.2.2.2.1]; exact hM4.hWLab_lt,
      by dsimp only [uHi, sV]; rw [hM3_bnds.2.2.2.2.1]; exact hM4.hCeV_lt,
      by dsimp only [uHi, sV]; rw [hM3_bnds.2.2.2.2.1]; exact hM4.hAnn_fV,
      hPtrB.2.2.2.2.2.2.2.2.2.2.1, hPtrB.2.1, hPtrB.2.2.1, hPtrB.2.2.2.1,
      hPtrB.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.1, hPtrB.2.2.2.2.2.2.2.2.2.1,
      by change p4P2 + 35 < 2 ^ w; wr_omega,
      by change p4Post + l131RunPhase4PostSpace (o.Γ_work_sph.map Fin.val).length u.G.n
           (o.keptSphIdxs.map Fin.val).length cf1.length < 2 ^ w
         rw [hGws_mlen, hKept_mlen, hcf1_len]; exact hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by change p4V + l131RunPhase4VertsSpace inZ.length < 2 ^ w
         rw [hM3_bnds.2.2.2.2.1]; exact hPtrB.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by change pSLab + (nodeMapLabTable o.M_sph).length < 2 ^ w
         rw [nodeMapLabTable_length]; exact hArrB.2.2.2.1,
      by change pGws + (o.Γ_work_sph.map Fin.val).length < 2 ^ w
         rw [hGws_mlen]; exact hArrB.2.2.2.2.1,
      by change pKept + (o.keptSphIdxs.map Fin.val).length < 2 ^ w
         rw [hKept_mlen]; exact hArrB.2.2.2.2.2.1,
      by change pCF1 + cf1.length < 2 ^ w
         rw [hcf1_len]; exact hArrB.2.2.2.2.2.2.1,
      by change pTank2 + side₂.length < 2 ^ w; dsimp only [sP2] at hs_len; rw [hs_len]; dsimp only [pTank2, pMid2, fSph]; wr_omega,
      by change pOTN2 + (oldToNewTable o.M_sph.toMap side₂).length < 2 ^ w; rw [hOTN2_len]
         dsimp only [pOTN2, pTank2, pMid2, fSph]; wr_omega,
      by change pInZ + inZ.length < 2 ^ w; rw [hM3_bnds.2.2.2.2.1]; exact hArrB.2.2.2.2.2.2.2.1,
      by change pWLab + (nodeMapLabTable o4.M_work0).length < 2 ^ w
         rw [nodeMapLabTable_length]; have hMw := hM4.hMwF_le; change o4.M_work0.F ≤ fSph at hMw
         dsimp only [pWLab, pWT2, pWT1, pWT0, pOTN2, pTank2, pMid2, fSph] at hMw ⊢; wr_omega,
      hArrB.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.1, hArrB.2.2.2.2.2.2.2.2.2.2⟩
  · change l131RunPhase4PostSpace (o.Γ_work_sph.map Fin.val).length u.G.n
      (o.keptSphIdxs.map Fin.val).length cf1.length = l131RunPhase4PostSpace lenW u.G.n kSph nC
    rw [hGws_mlen, hKept_mlen, hcf1_len]
  · change l131RunPhase4VertsSpace inZ.length = l131RunPhase4VertsSpace u.G.n
    rw [hM3_bnds.2.2.2.2.1]
  · dsimp only [F_pre, F_keep, uHi, sP, sV, sP2]
    rw [houtF2_eq, hMwork_eq]
    unfold l131MapPrefixAssn l131WorkPostDescAssn l131WorkPostReadAssn
    refine le_trans
      (e4a_mid_rearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
      (e4a_step_drop_st _ _ _ _)
  · dsimp only [F_keep, uHi, sP, sV, l131Stage4ASpec, Spec.withCost]
    intro ρ
    have hVsW_eq : workVertsPref inZ (workVMarkList ⟨nodeMapLabTable o4.M_work0, o.c_e.verts,
        o4.annIdxs.map Fin.val, nC, inZ.length, fV⟩) inZ.length = o4.vs_work := by
      simpa only [hM3_bnds.2.2.2.2.1] using hM4.hVsW_eq
    have hVTW_eq : vToWorkFold inZ (workVMarkList ⟨nodeMapLabTable o4.M_work0, o.c_e.verts,
        o4.annIdxs.map Fin.val, nC, inZ.length, fV⟩) inZ.length inZ.length = o4.vToWork := by
      rw [hM3_bnds.2.2.2.2.1]; rfl
    have hRetEq : p4V + l131RunPhase4VertsSpace inZ.length =
        pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph := by
      rw [hM3_bnds.2.2.2.2.1]; dsimp only [p4V, p4Post, p4P2, l131Stage4ASpace]; wr_omega
    have hOnW_eq : workOnW ⟨nodeMapLabTable o.M_sph, o.Γ_work_sph.map Fin.val, o.keptSphIdxs.map Fin.val,
        cf1, side₂, oldToNewTable o.M_sph.toMap side₂, u.G.n, pOmW, pOnW, pAnn, pCF2⟩ = o4.onW := by
      unfold workOnW workOmW L131Stage4AOut.onW; dsimp only
      rw [hM4.hOmW_eq, hGws_mlen, ← hGwLen]
    have hEq :
        (l131BaseGZAssn u * u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
         Assn.list (pP2A + 21) p2W * Assn.list pCTG ctg *
         Assn.adj pPO pPD nC fP * Assn.adj pEO pED nC fE *
         Assn.list pP3Tr outA * Assn.list pOmE o.Ω_e * Assn.list pCeE o.c_e.edges *
         Assn.list pOmM o.omM * Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
         Assn.list pRsph o.R_sph.encode *
         Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] *
         Assn.list pS3A [pP3Tr, pP3P1, pNext3A] *
         Assn.list pS3B [p3B1, p3BV, p3BE, pNext3B] *
         Assn.list (pP3P1 + 15) outF1 *
         Assn.list pWT0 (mapT0Table o4.M_work0.toMap) *
         Assn.list pWT1 (mapT1Table o4.M_work0.toMap) *
         Assn.list pWT2 (mapT2Table o4.M_work0.toMap)) *
        Assn.list pP2A metaW * Assn.list (pP2A + 11) ptrW * Assn.list pP2B refW *
        Assn.list (pP3Tr + 10) outL * Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
        Assn.list pVOut vOut * Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
        Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [(o4.annIdxs.map Fin.val).length] *
        Assn.list (p4V + 10) [p4V + 14 + inZ.length,
          (workVertsPref inZ (workVMarkList ⟨nodeMapLabTable o4.M_work0, o.c_e.verts, o4.annIdxs.map Fin.val,
            nC, inZ.length, fV⟩) inZ.length).length,
          p4V + 14 + inZ.length + inZ.length, p4V + l131RunPhase4VertsSpace inZ.length] *
        Assn.list pS4A [p4P2, p4Post, p4V, p4V + l131RunPhase4VertsSpace inZ.length] *
        Assn.list pGws (o.Γ_work_sph.map Fin.val) *
        Assn.list pWLab (nodeMapLabTable o4.M_work0) * Assn.list pCeV o.c_e.verts *
        Assn.adj pVO pVD nC fV *
        Assn.list (p4Post + 15 + 4) (workOmW ⟨nodeMapLabTable o.M_sph, o.Γ_work_sph.map Fin.val,
          o.keptSphIdxs.map Fin.val, cf1, side₂, oldToNewTable o.M_sph.toMap side₂, u.G.n,
          p4Post + 15 + 4, p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length,
          p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n,
          p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n + (o.keptSphIdxs.map Fin.val).length⟩) *
        Assn.list (p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length) (workOnW ⟨nodeMapLabTable o.M_sph, o.Γ_work_sph.map Fin.val,
          o.keptSphIdxs.map Fin.val, cf1, side₂, oldToNewTable o.M_sph.toMap side₂, u.G.n,
          p4Post + 15 + 4, p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length,
          p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n,
          p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n + (o.keptSphIdxs.map Fin.val).length⟩) *
        Assn.list (p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n) (o4.annIdxs.map Fin.val) *
        Assn.list (p4Post + 15 + 4 + (o.Γ_work_sph.map Fin.val).length + u.G.n + (o.keptSphIdxs.map Fin.val).length)
          (mapSubFacesFold (o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable o.M_sph.toMap side₂) cf1.length (o.keptSphIdxs.map Fin.val).length) *
        Assn.list (p4V + 14 + inZ.length)
          (workVertsPref inZ (workVMarkList ⟨nodeMapLabTable o4.M_work0, o.c_e.verts, o4.annIdxs.map Fin.val,
            nC, inZ.length, fV⟩) inZ.length) *
        Assn.list (p4V + 14 + inZ.length + inZ.length)
          (vToWorkFold inZ (workVMarkList ⟨nodeMapLabTable o4.M_work0, o.c_e.verts, o4.annIdxs.map Fin.val,
            nC, inZ.length, fV⟩) inZ.length inZ.length) =
        l131Stage4AOutAssn ⟨u, o, pS3A, pS3B⟩ o4 pS4A := by
      rw [hVsW_eq, hVTW_eq, hM3_bnds.2.2.2.2.1, hGws_mlen, hKept_mlen, hcf1_len, List.length_map]
      have hOmW' : workOmW ⟨nodeMapLabTable o.M_sph, o.Γ_work_sph.map Fin.val, o.keptSphIdxs.map Fin.val,
          cf1, side₂, oldToNewTable o.M_sph.toMap side₂, u.G.n, pOmW, pOnW, pAnn, pCF2⟩ = o4.Ω_work := hM4.hOmW_eq
      change _ = l131Stage4AOutAssn ⟨u, o, pS3A, pS3B⟩ o4 pS4A
      rw [hOmW', hOnW_eq]
      unfold l131Stage4AOutAssn l131MapPrefixAssn
      dsimp only; rw [hAdj]
      exact e4a_post_rearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hEq]
    exact le_trans (le_iSup_of_le o4 fun h c hs => by
      rw [Assn.pure_mul_apply]; exact ⟨⟨rfl, hRetEq⟩, hs⟩) (Assn.le_mul_gc _)
  · have h1 : o4.M_work0.F ≤ fSph := hM4.hMwF_le
    have h2 : o4.annIdxs.length ≤ kSph := hM4.hAnn_le
    have h3 : o.c_e.verts.length ≤ u.G.n := hM4.hCeV_le
    change l131Stage4ACost fSph lenW kSph fSph u.G.n kSph (start fV nC) u.G.n ≥
      l131RunPhase4Peel2Cost fSph o.Γ_work_sph.length +
      (l131RunPhase4PostCost (o.Γ_work_sph.map Fin.val).length (o.keptSphIdxs.map Fin.val).length +
       l131RunPhase4VertsCost (nodeMapLabTable o4.M_work0).length o.c_e.verts.length (o4.annIdxs.map Fin.val).length
         ((o4.annIdxs.map Fin.val).map fun i => (fV i).length).sum inZ.length + 220) + 180
    rw [hGwLen, hGws_mlen, hKept_mlen, List.length_map, hM3_bnds.2.2.2.2.1, nodeMapLabTable_length]
    dsimp only [l131Stage4ACost, l131Stage4AHiCost, l131RunPhase4VertsCost, l131Phase4WorkVertsCost,
      workMarkVertsCost, collectWorkVertsCost, markSliceValCost]
    wr_omega

end MinorDecomp.Wall
