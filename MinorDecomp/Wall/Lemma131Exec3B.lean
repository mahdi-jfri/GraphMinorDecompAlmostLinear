module

public import MinorDecomp.Wall.Lemma131Exec3BMath
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Stage-3B Executor Proofs (`l131Stage3BHi`, `l131Stage3B`) for Lemma 13.1

Proves `l131Stage3BHi_meets` and `l131Stage3B_meets` for **Lemma 13.1** (`lem:wall-state`, Section
13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_e3b (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma e3b_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. Second Half (`l131Stage3BHi`) Specification and Proof -/

@[expose] public section

structure L131Stage3BHiInput where
  sV : L131RunPhase3SphVInput
  sE : L131RunPhase3SphEmitInput
  pBuf : ℕ

structure L131Stage3BHiInput.Link (u : L131Stage3BHiInput) : Prop where
  hP2Ptr : u.sV.pP2Ptr = u.sV.pMeta + 11
  h3BE : u.sE.pBuf = u.sV.pBuf + l131RunPhase3SphVSpace u.sV.sv.inZ.length
  hVOut : u.sE.pVOut = u.sV.pBuf + 10
  hEr : u.sE.pRef12 = u.sV.pRef12
  hEt : u.sE.pP3Tr = u.sV.pP3Tr
  hEp1 : u.sE.pP3P1 = u.sV.pP3P1
  hEb : u.sE.p3B1 = u.sV.p3B1
  hErW : u.sE.refW = u.sV.refW
  hEoL : u.sE.outL = u.sV.outL
  hEoB : u.sE.outB1 = u.sV.outB1
  hEoF : u.sE.outF1 = u.sV.outF1
  hEpe : u.sE.pePtrs = u.sV.pePtrs
  hEres : u.sE.res3B = u.sV.res3B
  hEpSL : u.sE.se.pSLab = u.sV.sv.pSLab
  hEsL : nodeMapLabTable u.sE.se.M_sph = u.sV.sv.sLab
  hEpOm : u.sE.se.pOm = u.sV.sv.pOmE
  hEcP : u.sE.se.c_e.ports = u.sV.sv.omE
  hEpK : u.sE.se.pKept = u.sV.sv.pKept
  hEi : u.sE.se.idxs = u.sV.sv.kept
  hEnC : u.sE.se.nC = u.sV.sv.nC
  hEpVO : u.sE.se.pVO = u.sV.sv.pVO
  hEpVD : u.sE.se.pVD = u.sV.sv.pVD
  hEfV : u.sE.se.fV = u.sV.sv.fV
  hEpCV : u.sE.se.pCV = u.sV.pBuf + 14 + u.sV.sv.inZ.length + u.sV.sv.inZ.length
  hEcV : u.sE.se.c_e.verts = centerVertsPref u.sV.sv.inZ
    (sphereOmMark ⟨u.sV.sv.omE, u.sV.sv.sLab, u.sV.sv.kept, u.sV.sv.nC, u.sV.sv.inZ.length, u.sV.sv.fV⟩)
    (sphereVMark ⟨u.sV.sv.omE, u.sV.sv.sLab, u.sV.sv.kept, u.sV.sv.nC, u.sV.sv.inZ.length, u.sV.sv.fV⟩)
    u.sV.sv.inZ.length
  hEvOut : u.sE.vOut = [u.sV.pBuf + 14, u.sE.se.pCV, u.sE.se.c_e.verts.length, u.sE.pBuf]

structure L131Stage3BHiInput.PreOk (w : ℕ) (u : L131Stage3BHiInput) : Prop where
  hw1 : 1 < 2 ^ w
  hmL : u.sV.metaW.length = 11
  hptrL : u.sV.ptrW.length = 10
  hrefL : u.sV.refW.length = 12
  holL : u.sV.outL.length = 2
  hobL : u.sV.outB1.length = 10
  hofL : u.sV.outF1.length = 3
  hpeL : u.sV.pePtrs.length = 12
  hresL : u.sV.res3B.length = 2
  hvoL : u.sE.vOut.length = 4
  hVm : u.sV.ArgsMatch
  hEm : u.sE.ArgsMatch
  hOm : ∀ v ∈ u.sV.sv.omE, v < u.sV.sv.inZ.length
  hSL : ∀ v ∈ u.sV.sv.sLab, v < u.sV.sv.inZ.length
  hfV : ∀ i ∈ u.sV.sv.kept, i < u.sV.sv.nC ∧ ∀ v ∈ u.sV.sv.fV i, v < u.sV.sv.inZ.length
  hLab : ∀ z : Fin u.sE.se.M_sph.F, ∃ v, u.sE.se.M_sph.lab z = some v ∧ v + 1 < 2 ^ w
  hk1 : u.sE.se.idxs.length + 1 < 2 ^ w
  hFace : u.sE.se.c_e.face < 2 ^ w
  hCF : u.sE.se.cellFace.length = u.sE.se.nC
  hkLt : ∀ i ∈ u.sE.se.idxs, i < u.sE.se.nC
  hEnc : u.sE.se.fullEnc.length ≤ u.sE.se.capR
  hpBuf : u.pBuf + 4 < 2 ^ w
  hpM : u.sV.pMeta + 11 < 2 ^ w
  hpPtr : u.sV.pP2Ptr + 10 < 2 ^ w
  hpR : u.sV.pRef12 + 12 < 2 ^ w
  hpTr : u.sV.pP3Tr + 12 < 2 ^ w
  hpP1 : u.sV.pP3P1 + 18 < 2 ^ w
  hp3B1 : u.sV.p3B1 + 29 < 2 ^ w
  hp3BV : u.sV.pBuf + l131RunPhase3SphVSpace u.sV.sv.inZ.length < 2 ^ w
  hp3BE : u.sE.pBuf + l131RunPhase3SphEmitSpace u.sE.se.capR < 2 ^ w
  hpInZ : u.sV.sv.pInZ + u.sV.sv.inZ.length < 2 ^ w
  hpOm : u.sV.sv.pOmE + u.sV.sv.omE.length < 2 ^ w
  hpSL : u.sV.sv.pSLab + u.sV.sv.sLab.length < 2 ^ w
  hpK : u.sV.sv.pKept + u.sV.sv.kept.length < 2 ^ w
  hpVO : u.sV.sv.pVO + u.sV.sv.nC + 1 < 2 ^ w
  hpVD : u.sV.sv.pVD + start u.sV.sv.fV u.sV.sv.nC < 2 ^ w
  hpST0 : u.sE.se.pST0 + u.sE.se.M_sph.F < 2 ^ w
  hpST1 : u.sE.se.pST1 + u.sE.se.M_sph.F < 2 ^ w
  hpST2 : u.sE.se.pST2 + u.sE.se.M_sph.F < 2 ^ w
  hpSL2 : u.sE.se.pSLab + u.sE.se.M_sph.F < 2 ^ w
  hpCV : u.sE.se.pCV + u.sE.se.c_e.verts.length < 2 ^ w
  hpCE : u.sE.se.pCE + u.sE.se.c_e.edges.length < 2 ^ w
  hpPO : u.sE.se.pPO + u.sE.se.nC + 1 < 2 ^ w
  hpPD : u.sE.se.pPD + start u.sE.se.fP u.sE.se.nC < 2 ^ w
  hpBO : u.sE.se.pBO + u.sE.se.idxs.length + 1 < 2 ^ w
  hpBD : u.sE.se.pBD + start u.sE.se.fE u.sE.se.idxs.length < 2 ^ w
  hpCF : u.sE.se.pCF1 + u.sE.se.nC < 2 ^ w

def l131Stage3BHiSpec (w : ℕ) : Spec L131Stage3BHiInput where
  pre := fun u args =>
    let sV := u.sV; let sE := u.sE; let nG := sV.sv.inZ.length
    ⌜args = [sV.pMeta, sV.pRef12, sV.pP3Tr, sV.pP3P1, sV.p3B1, sV.pBuf, sE.se.capR, u.pBuf] ∧
      u.Link ∧ u.PreOk w⌝ *
    l131SphVDescAssn sV.pMeta sV.pP2Ptr sV.pRef12 sV.pP3Tr sV.pP3P1 sV.p3B1
      sV.metaW sV.ptrW sV.refW sV.outL sV.outB1 sV.outF1 sV.pePtrs sV.res3B *
    l131SphVertsReadAssn sV.sv.inZ sV.sv.omE sV.sv.sLab sV.sv.kept sV.sv.nC sV.sv.fV
      sV.sv.pInZ sV.sv.pOmE sV.sv.pSLab sV.sv.pKept sV.sv.pVO sV.sv.pVD *
    Assn.list sE.se.pST0 (mapT0Table sE.se.M_sph.toMap) *
    Assn.list sE.se.pST1 (mapT1Table sE.se.M_sph.toMap) *
    Assn.list sE.se.pST2 (mapT2Table sE.se.M_sph.toMap) *
    Assn.list sE.se.pCE sE.se.c_e.edges *
    Assn.adj sE.se.pPO sE.se.pPD sE.se.nC sE.se.fP *
    Assn.adj sE.se.pBO sE.se.pBD sE.se.idxs.length sE.se.fE *
    Assn.list sE.se.pCF1 sE.se.cellFace *
    Assn.free u.pBuf 4 *
    Assn.free sV.pBuf (l131RunPhase3SphVSpace nG) *
    Assn.free sE.pBuf (l131RunPhase3SphEmitSpace sE.se.capR)
  post := fun u args ret =>
    let sV := u.sV; let sE := u.sE; let nG := sV.sv.inZ.length
    let pEnd := sE.pBuf + l131RunPhase3SphEmitSpace sE.se.capR
    ⌜args = [sV.pMeta, sV.pRef12, sV.pP3Tr, sV.pP3P1, sV.p3B1, sV.pBuf, sE.se.capR, u.pBuf] ∧
      ret = pEnd⌝ *
    l131SphEmitDescAssn sE.pRef12 sE.pP3Tr sE.pP3P1 sE.p3B1 sE.pVOut
      sE.refW sE.outL sE.outB1 sE.outF1 sE.pePtrs sE.res3B sE.vOut *
    Assn.list sV.pMeta sV.metaW * Assn.list sV.pP2Ptr sV.ptrW *
    Assn.list sV.sv.pInZ sV.sv.inZ *
    l131MapPrefixAssn sE.se.pST0 sE.se.pST1 sE.se.pST2 sE.se.pSLab sE.se.M_sph *
    Assn.list sV.sv.pOmE sV.sv.omE * Assn.list sE.se.pCV sE.se.c_e.verts *
    Assn.list sE.se.pCE sE.se.c_e.edges * Assn.list sV.sv.pKept sV.sv.kept *
    Assn.adj sE.se.pPO sE.se.pPD sE.se.nC sE.se.fP *
    Assn.adj sV.sv.pVO sV.sv.pVD sV.sv.nC sV.sv.fV *
    Assn.list sE.se.pCF1 sE.se.cellFace *
    Assn.list u.pBuf [sV.p3B1, sV.pBuf, sE.pBuf, pEnd] *
    Assn.list (sV.pBuf + 14) (sphereOmMark ⟨sV.sv.omE, sV.sv.sLab, sV.sv.kept, sV.sv.nC, nG, sV.sv.fV⟩) *
    Assn.list (sE.pBuf + 21) [sE.pBuf + 23, sE.se.fullEnc.length] *
    Assn.list (sE.pBuf + 23) sE.se.fullEnc

end

private lemma hi_rearr_E1 (u : L131Stage3BHiInput) (hL : u.Link) :
    l131SphVDescAssn u.sV.pMeta u.sV.pP2Ptr u.sV.pRef12 u.sV.pP3Tr u.sV.pP3P1 u.sV.p3B1
      u.sV.metaW u.sV.ptrW u.sV.refW u.sV.outL u.sV.outB1 u.sV.outF1 u.sV.pePtrs u.sV.res3B *
    Assn.list u.sE.pVOut [u.sV.pBuf + 14, u.sV.pBuf + 14 + u.sV.sv.inZ.length + u.sV.sv.inZ.length,
      (centerVertsPref u.sV.sv.inZ
        (sphereOmMark ⟨u.sV.sv.omE, u.sV.sv.sLab, u.sV.sv.kept, u.sV.sv.nC, u.sV.sv.inZ.length, u.sV.sv.fV⟩)
        (sphereVMark ⟨u.sV.sv.omE, u.sV.sv.sLab, u.sV.sv.kept, u.sV.sv.nC, u.sV.sv.inZ.length, u.sV.sv.fV⟩)
        u.sV.sv.inZ.length).length,
      u.sE.pBuf] =
    l131SphEmitDescAssn u.sE.pRef12 u.sE.pP3Tr u.sE.pP3P1 u.sE.p3B1 u.sE.pVOut
      u.sE.refW u.sE.outL u.sE.outB1 u.sE.outF1 u.sE.pePtrs u.sE.res3B u.sE.vOut *
    Assn.list u.sV.pMeta u.sV.metaW * Assn.list u.sV.pP2Ptr u.sV.ptrW := by
  unfold l131SphVDescAssn l131SphEmitDescAssn
  rw [hL.hEr, hL.hEt, hL.hEp1, hL.hEb, hL.hErW, hL.hEoL, hL.hEoB, hL.hEoF, hL.hEpe, hL.hEres,
    hL.hEvOut, hL.hEpCV, hL.hEcV]; ac_rfl

private lemma hi_rearr_E2 (u : L131Stage3BHiInput) (hL : u.Link) :
    l131SphVertsReadAssn u.sV.sv.inZ u.sV.sv.omE u.sV.sv.sLab u.sV.sv.kept u.sV.sv.nC u.sV.sv.fV
      u.sV.sv.pInZ u.sV.sv.pOmE u.sV.sv.pSLab u.sV.sv.pKept u.sV.sv.pVO u.sV.sv.pVD *
    Assn.list u.sE.se.pST0 (mapT0Table u.sE.se.M_sph.toMap) *
    Assn.list u.sE.se.pST1 (mapT1Table u.sE.se.M_sph.toMap) *
    Assn.list u.sE.se.pST2 (mapT2Table u.sE.se.M_sph.toMap) *
    Assn.list (u.sV.pBuf + 14 + u.sV.sv.inZ.length + u.sV.sv.inZ.length)
      (centerVertsPref u.sV.sv.inZ
        (sphereOmMark ⟨u.sV.sv.omE, u.sV.sv.sLab, u.sV.sv.kept, u.sV.sv.nC, u.sV.sv.inZ.length, u.sV.sv.fV⟩)
        (sphereVMark ⟨u.sV.sv.omE, u.sV.sv.sLab, u.sV.sv.kept, u.sV.sv.nC, u.sV.sv.inZ.length, u.sV.sv.fV⟩)
        u.sV.sv.inZ.length) *
    Assn.list u.sE.se.pCE u.sE.se.c_e.edges *
    Assn.adj u.sE.se.pPO u.sE.se.pPD u.sE.se.nC u.sE.se.fP *
    Assn.adj u.sE.se.pBO u.sE.se.pBD u.sE.se.idxs.length u.sE.se.fE *
    Assn.list u.sE.se.pCF1 u.sE.se.cellFace =
    l131SphEmitReadAssn u.sE.se * Assn.list u.sV.sv.pInZ u.sV.sv.inZ := by
  unfold l131SphVertsReadAssn l131SphEmitReadAssn
  rw [hL.hEpSL, hL.hEsL, hL.hEpOm, hL.hEcP, hL.hEpK, hL.hEi, hL.hEnC, hL.hEpVO, hL.hEpVD,
    hL.hEfV, hL.hEpCV, hL.hEcV]; ac_rfl

private lemma hi_drop_buckets (u : L131Stage3BHiInput) (hL : u.Link) :
    l131SphEmitReadAssn u.sE.se ≤
      (l131MapPrefixAssn u.sE.se.pST0 u.sE.se.pST1 u.sE.se.pST2 u.sE.se.pSLab u.sE.se.M_sph *
       Assn.list u.sV.sv.pOmE u.sV.sv.omE * Assn.list u.sE.se.pCV u.sE.se.c_e.verts *
       Assn.list u.sE.se.pCE u.sE.se.c_e.edges * Assn.list u.sV.sv.pKept u.sV.sv.kept *
       Assn.adj u.sE.se.pPO u.sE.se.pPD u.sE.se.nC u.sE.se.fP *
       Assn.adj u.sV.sv.pVO u.sV.sv.pVD u.sV.sv.nC u.sV.sv.fV *
       Assn.list u.sE.se.pCF1 u.sE.se.cellFace) * Assn.gc := by
  unfold l131SphEmitReadAssn l131MapPrefixAssn
  rw [hL.hEpOm, hL.hEcP, hL.hEpK, hL.hEi, hL.hEnC, hL.hEpVO, hL.hEpVD, hL.hEfV]
  have hre : Assn.list u.sE.se.pST0 (mapT0Table u.sE.se.M_sph.toMap) * Assn.list u.sE.se.pST1 (mapT1Table u.sE.se.M_sph.toMap) *
      Assn.list u.sE.se.pST2 (mapT2Table u.sE.se.M_sph.toMap) * Assn.list u.sE.se.pSLab (nodeMapLabTable u.sE.se.M_sph) *
      Assn.list u.sV.sv.pOmE u.sV.sv.omE * Assn.list u.sE.se.pCV u.sE.se.c_e.verts * Assn.list u.sE.se.pCE u.sE.se.c_e.edges *
      Assn.list u.sV.sv.pKept u.sV.sv.kept * Assn.adj u.sE.se.pPO u.sE.se.pPD u.sV.sv.nC u.sE.se.fP *
      Assn.adj u.sV.sv.pVO u.sV.sv.pVD u.sV.sv.nC u.sV.sv.fV *
      Assn.adj u.sE.se.pBO u.sE.se.pBD u.sV.sv.kept.length u.sE.se.fE * Assn.list u.sE.se.pCF1 u.sE.se.cellFace =
      (Assn.list u.sE.se.pST0 (mapT0Table u.sE.se.M_sph.toMap) * Assn.list u.sE.se.pST1 (mapT1Table u.sE.se.M_sph.toMap) *
       Assn.list u.sE.se.pST2 (mapT2Table u.sE.se.M_sph.toMap) * Assn.list u.sE.se.pSLab (nodeMapLabTable u.sE.se.M_sph) *
       Assn.list u.sV.sv.pOmE u.sV.sv.omE * Assn.list u.sE.se.pCV u.sE.se.c_e.verts * Assn.list u.sE.se.pCE u.sE.se.c_e.edges *
       Assn.list u.sV.sv.pKept u.sV.sv.kept * Assn.adj u.sE.se.pPO u.sE.se.pPD u.sV.sv.nC u.sE.se.fP *
       Assn.adj u.sV.sv.pVO u.sV.sv.pVD u.sV.sv.nC u.sV.sv.fV * Assn.list u.sE.se.pCF1 u.sE.se.cellFace) *
      Assn.adj u.sE.se.pBO u.sE.se.pBD u.sV.sv.kept.length u.sE.se.fE := by ac_rfl
  rw [hre]; exact c1_sep_drop_right _ _

private lemma hi_free4 (a : ℕ) : Assn.free a 4 ≤ Assn.list a [0, 0, 0, 0] := le_rfl

public theorem l131Stage3BHi_meets {w : ℕ} {p : Program} {f sphVP sphEmitP : ℕ}
    (hp : p.procs[f]? = some (l131Stage3BHi sphVP sphEmitP))
    (hV : Meets w p sphVP ((l131RunPhase3SphVSpec w).withCost fun u _ =>
      l131RunPhase3SphVCost u.sv.omE.length u.sv.sLab.length u.sv.kept.length
        (u.sv.kept.map fun i => (u.sv.fV i).length).sum u.sv.inZ.length))
    (hEm : Meets w p sphEmitP ((l131RunPhase3SphEmitSpec w).withCost fun u _ =>
      l131RunPhase3SphEmitCost u.se.capR u.se.idxs.length)) :
    Meets w p f ((l131Stage3BHiSpec w).withCost fun u _ =>
      l131RunPhase3SphVCost u.sV.sv.omE.length u.sV.sv.sLab.length u.sV.sv.kept.length
        (u.sV.sv.kept.map fun i => (u.sV.sv.fV i).length).sum u.sV.sv.inZ.length +
      l131RunPhase3SphEmitCost u.sE.se.capR u.sE.se.idxs.length + 220) := by
  sep_enter u with hL hP
  apply e3b_hide_post; intro Q' hQ'
  rcases hP with ⟨hw1, hmL, hptrL, hrefL, holL, hobL, hofL, hpeL, hresL, hvoL, hVm, hEm',
    hOm, hSL, hfV, hLab, hk1, hFace, hCF, hkLt, hEnc, hpBuf,
    hpM, hpPtr, hpR, hpTr, hpP1, hp3B1, hp3BV, hp3BE, hpInZ, hpOm, hpSL, hpK, hpVO, hpVD,
    hpST0, hpST1, hpST2, hpSL2, hpCV, hpCE, hpPO, hpPD, hpBO, hpBD, hpCF⟩
  sep_apply (hi_free4 u.pBuf)
  sep_step; (try subst pP2Ptr); rw [← hL.hP2Ptr]
  sep_step from u.sV
  (try subst p3BE); rw [← hL.h3BE]
  clear hw1 hmL hptrL hVm hOm hSL hfV hpM hpPtr hpInZ hpSL
  dsimp only [l131RunPhase3SphVSpace] at hp3BV
  sep_step; (try subst pVOut); rw [← hL.hVOut]
  sep_apply (hi_rearr_E1 u hL)
  sep_apply (hi_rearr_E2 u hL)
  have hE_args : u.sE.pRef12 = u.sV.pRef12 ∧ u.sE.pP3Tr = u.sV.pP3Tr ∧ u.sE.pP3P1 = u.sV.pP3P1 ∧ u.sE.p3B1 = u.sV.p3B1 :=
    ⟨hL.hEr, hL.hEt, hL.hEp1, hL.hEb⟩
  have hE_len : u.sE.refW.length = 12 ∧ u.sE.outL.length = 2 ∧ u.sE.outB1.length = 10 ∧
      u.sE.outF1.length = 3 ∧ u.sE.pePtrs.length = 12 ∧ u.sE.res3B.length = 2 :=
    ⟨by rw [hL.hErW]; exact hrefL, by rw [hL.hEoL]; exact holL, by rw [hL.hEoB]; exact hobL,
     by rw [hL.hEoF]; exact hofL, by rw [hL.hEpe]; exact hpeL, by rw [hL.hEres]; exact hresL⟩
  have hE_ptr : u.sE.pRef12 + 12 < 2 ^ w ∧ u.sE.pP3Tr + 12 < 2 ^ w ∧ u.sE.pP3P1 + 18 < 2 ^ w ∧
      u.sE.p3B1 + 29 < 2 ^ w ∧ u.sE.pVOut + 4 < 2 ^ w ∧
      u.sE.se.pOm + u.sE.se.c_e.ports.length < 2 ^ w ∧ u.sE.se.pKept + u.sE.se.idxs.length < 2 ^ w ∧
      u.sE.se.pVO + u.sE.se.nC + 1 < 2 ^ w ∧ u.sE.se.pVD + start u.sE.se.fV u.sE.se.nC < 2 ^ w :=
    ⟨by rw [hL.hEr]; exact hpR, by rw [hL.hEt]; exact hpTr, by rw [hL.hEp1]; exact hpP1,
     by rw [hL.hEb]; exact hp3B1,
     by rw [hL.hVOut]; wr_omega,
     by rw [hL.hEpOm, hL.hEcP]; exact hpOm, by rw [hL.hEpK, hL.hEi]; exact hpK,
     by rw [hL.hEpVO, hL.hEnC]; exact hpVO, by rw [hL.hEpVD, hL.hEfV, hL.hEnC]; exact hpVD⟩
  sep_step from u.sE
  (try subst pNext)
  clear hE_args hE_len hE_ptr hrefL holL hobL hofL hpeL hresL hvoL hEm' hLab hk1 hFace hCF hkLt hEnc
    hpR hpTr hpP1 hpOm hpK hpVO hpVD hpST0 hpST1 hpST2 hpSL2 hpCV hpCE hpPO hpPD hpBO hpBD hpCF
  sep_step; sep_step; sep_step; sep_step
  sep_apply (hi_drop_buckets u hL)
  subst hQ'
  sep_step

/-! ## 2. First Half (`l131Stage3B_core`) and Top-Level `l131Stage3B_meets` -/

private structure S3B_CoreLink (sPE : L131RunPhase3SphPEInput) (uHi : L131Stage3BHiInput)
    (pBuf rLen : ℕ) : Prop where
  hP2Ptr : sPE.pP2Ptr = sPE.pMeta + 11
  hP2 : sPE.pP2 = sPE.pMeta + 21
  h3B1 : sPE.pBuf = pBuf + 4
  h3BV : uHi.sV.pBuf = sPE.pBuf + l131RunPhase3SphPESpace sPE.post1.ge.length sPE.post1.gw.length sPE.post1.shrunk.length sPE.G.m
  hCapR : uHi.sE.se.capR = l131CapR rLen sPE.G.n sPE.G.m
  hpBuf : uHi.pBuf = pBuf
  hVm : uHi.sV.pMeta = sPE.pMeta
  hVp : uHi.sV.pP2Ptr = sPE.pP2Ptr
  hVr : uHi.sV.pRef12 = sPE.pRef12
  hVt : uHi.sV.pP3Tr = sPE.pP3Tr
  hVp1 : uHi.sV.pP3P1 = sPE.pP3P1
  hVb : uHi.sV.p3B1 = sPE.pBuf
  hVmW : uHi.sV.metaW = sPE.metaW
  hVpW : uHi.sV.ptrW = sPE.ptrW
  hVrW : uHi.sV.refW = sPE.refW
  hVoL : uHi.sV.outL = sPE.outL
  hVoB : uHi.sV.outB1 = sPE.outB1
  hVpe : uHi.sV.pePtrs = l131Phase3SphPEPtrs sPE.post1.ge.length sPE.post1.gw.length sPE.post1.shrunk.length sPE.G.m (sPE.pBuf + 29)
  hVinZ : uHi.sV.sv.inZ = sPE.inZ
  hVpInZ : uHi.sV.sv.pInZ = sPE.pInZ
  hVomE : uHi.sV.sv.omE = sPE.post1.ge.map (fun x => sPE.post1.lab.getD x 0)
  hVpOmE : uHi.sV.sv.pOmE = sPE.pBuf + 29 + 4
  hVk : uHi.sV.sv.kept = filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length
  hVpK : uHi.sV.sv.pKept = sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length
  hVnC : uHi.sV.sv.nC = sPE.post1.shrunk.length
  hVres : uHi.sV.res3B = [uHi.sV.sv.kept.length, (centerEdgesPref sPE.G sPE.inZ
    (markCellsMappedFold uHi.sV.sv.kept sPE.fE sPE.compEdgeToG 1 (List.replicate sPE.G.m 0) uHi.sV.sv.kept.length) sPE.G.m).length]
  hEpCE : uHi.sE.se.pCE = sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + uHi.sV.sv.nC + uHi.sV.sv.nC + sPE.G.m + 3 + (uHi.sV.sv.nC + 1) + uHi.sV.sv.nC + sPE.G.m
  hEcE : uHi.sE.se.c_e.edges = centerEdgesPref sPE.G sPE.inZ
    (markCellsMappedFold uHi.sV.sv.kept sPE.fE sPE.compEdgeToG 1 (List.replicate sPE.G.m 0) uHi.sV.sv.kept.length) sPE.G.m
  hEpBO : uHi.sE.se.pBO = sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + uHi.sV.sv.nC + uHi.sV.sv.nC + sPE.G.m + 3
  hEpBD : uHi.sE.se.pBD = uHi.sE.se.pBO + (uHi.sV.sv.nC + 1) + uHi.sV.sv.nC
  hEfE : uHi.sE.se.fE = bucketList (markCellsMappedFold uHi.sV.sv.kept sPE.fE sPE.compEdgeToG 1 (List.replicate sPE.G.m 0) uHi.sV.sv.kept.length) sPE.G.m
  hEpCF : uHi.sE.se.pCF1 = sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + uHi.sV.sv.nC
  hEcF : uHi.sE.se.cellFace = mapFacesPref sPE.post1.shrunk sPE.post1.otn uHi.sV.sv.nC

private structure S3B_PEOk (w : ℕ) (sPE : L131RunPhase3SphPEInput) : Prop where
  hmG : sPE.post1.mG = sPE.G.m
  hpBuf : sPE.post1.pBuf = sPE.pBuf + 29
  hMatch : sPE.ArgsMatch
  hge : ∀ x ∈ sPE.post1.ge, x < sPE.post1.lab.length
  hgw : ∀ x ∈ sPE.post1.gw, x < sPE.post1.otn.length
  hsh : ∀ fc ∈ sPE.post1.shrunk, fc < sPE.post1.side.length ∧ fc < sPE.post1.otn.length
  hG : sPE.G.IsValid
  hzL : sPE.inZ.length = sPE.G.n
  hzLe : ∀ v < sPE.G.n, sPE.inZ.getD v 0 ≤ 1
  hkLe : (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length ≤ sPE.post1.shrunk.length
  hkLt : ∀ i ∈ filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length, i < sPE.post1.shrunk.length
  h1k : 1 + (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length < 2 ^ w
  hfE : ∀ i ∈ filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length,
    ∀ j ∈ sPE.fE i, j < sPE.compEdgeToG.length ∧ sPE.compEdgeToG.getD j 0 < sPE.G.m
  hpMeta : sPE.pMeta + 11 < 2 ^ w
  hpP2Ptr : sPE.pP2Ptr + 10 < 2 ^ w
  hpP2 : sPE.pP2 + 12 < 2 ^ w
  hpRef : sPE.pRef12 + 12 < 2 ^ w
  hpTr : sPE.pP3Tr + 12 < 2 ^ w
  hpP1 : sPE.pP3P1 + 18 < 2 ^ w
  hpLab : sPE.post1.pLab + sPE.post1.lab.length < 2 ^ w
  hpGe : sPE.post1.pGe + sPE.post1.ge.length < 2 ^ w
  hpGw : sPE.post1.pGw + sPE.post1.gw.length < 2 ^ w
  hpOTN : sPE.post1.pOTN + sPE.post1.otn.length < 2 ^ w
  hpSide : sPE.post1.pSide + sPE.post1.side.length < 2 ^ w
  hpSh : sPE.post1.pSh + sPE.post1.shrunk.length < 2 ^ w
  hpG : sPE.pG + sPE.G.encode.length < 2 ^ w
  hpInZ : sPE.pInZ + sPE.G.n < 2 ^ w
  hpEO : sPE.pEO + sPE.post1.shrunk.length + 1 < 2 ^ w
  hpED : sPE.pED + start sPE.fE sPE.post1.shrunk.length < 2 ^ w
  hpCTG : sPE.pCTG + sPE.compEdgeToG.length < 2 ^ w

private lemma core_rearr_hi1 (sPE : L131RunPhase3SphPEInput) (uHi : L131Stage3BHiInput)
    (pBuf rLen : ℕ) (hS : S3B_CoreLink sPE uHi pBuf rLen) :
    l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
      sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1 *
    Assn.list (sPE.pP3P1 + 15) uHi.sV.outF1 *
    Assn.list (sPE.pBuf + 15) (l131Phase3SphPEPtrs sPE.post1.ge.length sPE.post1.gw.length sPE.post1.shrunk.length sPE.G.m (sPE.pBuf + 29)) *
    Assn.list (sPE.pBuf + 27) [(filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length,
      (centerEdgesPref sPE.G sPE.inZ (markCellsMappedFold (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length)
        sPE.fE sPE.compEdgeToG 1 (List.replicate sPE.G.m 0)
        (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length) sPE.G.m).length] =
    l131SphVDescAssn uHi.sV.pMeta uHi.sV.pP2Ptr uHi.sV.pRef12 uHi.sV.pP3Tr uHi.sV.pP3P1 uHi.sV.p3B1
      uHi.sV.metaW uHi.sV.ptrW uHi.sV.refW uHi.sV.outL uHi.sV.outB1 uHi.sV.outF1 uHi.sV.pePtrs uHi.sV.res3B *
    Assn.list sPE.pP2 sPE.p2W * Assn.list sPE.pP3Tr sPE.outA := by
  unfold l131SphPEDescAssn l131SphVDescAssn
  rw [hS.hVm, hS.hVp, hS.hVr, hS.hVt, hS.hVp1, hS.hVb, hS.hVmW, hS.hVpW, hS.hVrW, hS.hVoL, hS.hVoB,
    hS.hVpe, hS.hVres, ← hS.hVk]; ac_rfl

private lemma core_rearr_hi2 (sPE : L131RunPhase3SphPEInput) (uHi : L131Stage3BHiInput)
    (pBuf rLen : ℕ) (hS : S3B_CoreLink sPE uHi pBuf rLen) (hL : uHi.Link) :
    l131SphEdgesReadAssn sPE.G sPE.inZ sPE.compEdgeToG sPE.post1.shrunk.length sPE.fE
      sPE.pG sPE.pInZ sPE.pEO sPE.pED sPE.pCTG *
    Assn.list (sPE.pBuf + 29 + 4) (sPE.post1.ge.map fun x => sPE.post1.lab.getD x 0) *
    l131MapPrefixAssn uHi.sE.se.pST0 uHi.sE.se.pST1 uHi.sE.se.pST2 uHi.sE.se.pSLab uHi.sE.se.M_sph *
    Assn.list (sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length)
      (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length) *
    Assn.adj uHi.sV.sv.pVO uHi.sV.sv.pVD sPE.post1.shrunk.length uHi.sV.sv.fV *
    Assn.list (sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + sPE.post1.shrunk.length)
      (mapFacesPref sPE.post1.shrunk sPE.post1.otn sPE.post1.shrunk.length) *
    Assn.adj (sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + sPE.post1.shrunk.length +
        sPE.post1.shrunk.length + sPE.G.m + 3)
      (sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + sPE.post1.shrunk.length +
        sPE.post1.shrunk.length + sPE.G.m + 3 + (sPE.post1.shrunk.length + 1) + sPE.post1.shrunk.length)
      (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length
      (bucketList (markCellsMappedFold (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length)
        sPE.fE sPE.compEdgeToG 1 (List.replicate sPE.G.m 0)
        (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length) sPE.G.m) *
    Assn.list (sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length + sPE.post1.shrunk.length +
        sPE.post1.shrunk.length + sPE.G.m + 3 + (sPE.post1.shrunk.length + 1) + sPE.post1.shrunk.length + sPE.G.m)
      (centerEdgesPref sPE.G sPE.inZ (markCellsMappedFold (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length)
        sPE.fE sPE.compEdgeToG 1 (List.replicate sPE.G.m 0)
        (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length) sPE.G.m) =
    l131SphVertsReadAssn uHi.sV.sv.inZ uHi.sV.sv.omE uHi.sV.sv.sLab uHi.sV.sv.kept uHi.sV.sv.nC uHi.sV.sv.fV
      uHi.sV.sv.pInZ uHi.sV.sv.pOmE uHi.sV.sv.pSLab uHi.sV.sv.pKept uHi.sV.sv.pVO uHi.sV.sv.pVD *
    Assn.list uHi.sE.se.pST0 (mapT0Table uHi.sE.se.M_sph.toMap) *
    Assn.list uHi.sE.se.pST1 (mapT1Table uHi.sE.se.M_sph.toMap) *
    Assn.list uHi.sE.se.pST2 (mapT2Table uHi.sE.se.M_sph.toMap) *
    Assn.list uHi.sE.se.pCE uHi.sE.se.c_e.edges *
    Assn.adj uHi.sE.se.pBO uHi.sE.se.pBD uHi.sE.se.idxs.length uHi.sE.se.fE *
    Assn.list uHi.sE.se.pCF1 uHi.sE.se.cellFace *
    Assn.list sPE.pG sPE.G.encode *
    Assn.adj sPE.pEO sPE.pED sPE.post1.shrunk.length sPE.fE * Assn.list sPE.pCTG sPE.compEdgeToG := by
  unfold l131SphEdgesReadAssn l131SphVertsReadAssn l131MapPrefixAssn
  rw [hS.hVinZ, hS.hVpInZ, hS.hVomE, hS.hVpOmE, hS.hVpK, hS.hEpCE, hS.hEcE, hS.hEpBD, hS.hEpBO,
    hS.hEfE, hS.hEpCF, hS.hEcF, hL.hEpSL, hL.hEsL, hL.hEi, hS.hVk, hS.hVnC]; ac_rfl

private lemma core_rearr_end (sPE : L131RunPhase3SphPEInput) (uHi : L131Stage3BHiInput)
    (pBuf rLen : ℕ) (hS : S3B_CoreLink sPE uHi pBuf rLen) (hL : uHi.Link) :
    l131SphEmitDescAssn uHi.sE.pRef12 uHi.sE.pP3Tr uHi.sE.pP3P1 uHi.sE.p3B1 uHi.sE.pVOut
      uHi.sE.refW uHi.sE.outL uHi.sE.outB1 uHi.sE.outF1 uHi.sE.pePtrs uHi.sE.res3B uHi.sE.vOut *
    Assn.list uHi.sV.pMeta uHi.sV.metaW * Assn.list uHi.sV.pP2Ptr uHi.sV.ptrW *
    Assn.list sPE.pP2 sPE.p2W * Assn.list sPE.pP3Tr sPE.outA *
    Assn.list uHi.sV.sv.pInZ uHi.sV.sv.inZ * Assn.list sPE.pG sPE.G.encode *
    Assn.adj sPE.pEO sPE.pED sPE.post1.shrunk.length sPE.fE * Assn.list sPE.pCTG sPE.compEdgeToG =
    l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
      sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1 *
    Assn.list (sPE.pP3P1 + 15) uHi.sV.outF1 *
    l131SphEdgesReadAssn sPE.G sPE.inZ sPE.compEdgeToG uHi.sV.sv.nC sPE.fE sPE.pG sPE.pInZ sPE.pEO sPE.pED sPE.pCTG *
    Assn.list (sPE.pBuf + 15) uHi.sV.pePtrs * Assn.list (sPE.pBuf + 27) uHi.sV.res3B *
    Assn.list uHi.sE.pVOut uHi.sE.vOut := by
  unfold l131SphEmitDescAssn l131SphPEDescAssn l131SphEdgesReadAssn
  rw [hL.hEr, hL.hEt, hL.hEp1, hL.hEb, hL.hErW, hL.hEoL, hL.hEoB, hL.hEoF, hL.hEpe, hL.hEres,
    hS.hVm, hS.hVp, hS.hVr, hS.hVt, hS.hVp1, hS.hVb, hS.hVmW, hS.hVpW, hS.hVrW, hS.hVoL, hS.hVoB,
    hS.hVinZ, hS.hVpInZ, hS.hVnC]; ac_rfl

private lemma l131Stage3B_core {w : ℕ} {p : Program} {calcCapRP sphPEP hiP : ℕ}
    (hCap : Meets w p calcCapRP ((l131CalcCapRSpec w).withCost fun _ _ => 100))
    (hPE : Meets w p sphPEP ((l131RunPhase3SphPESpec w).withCost fun u _ =>
      l131RunPhase3SphPECost u.post1.ge.length u.post1.gw.length u.post1.shrunk.length u.G.m
        (filterCellsPref u.post1.shrunk u.post1.side u.post1.shrunk.length).length
        ((filterCellsPref u.post1.shrunk u.post1.side u.post1.shrunk.length).map fun i => (u.fE i).length).sum))
    (hHi : Meets w p hiP ((l131Stage3BHiSpec w).withCost fun u _ =>
      l131RunPhase3SphVCost u.sV.sv.omE.length u.sV.sv.sLab.length u.sV.sv.kept.length
        (u.sV.sv.kept.map fun i => (u.sV.sv.fV i).length).sum u.sV.sv.inZ.length +
      l131RunPhase3SphEmitCost u.sE.se.capR u.sE.se.idxs.length + 220))
    (sPE : L131RunPhase3SphPEInput) (uHi : L131Stage3BHiInput)
    (pS2 pS3A pBuf pWD pNext2 pNext3A rLen : ℕ) (F : Assn)
    (hS : S3B_CoreLink sPE uHi pBuf rLen) (hHiL : uHi.Link)
    (hPE_ok : S3B_PEOk w sPE) (hHiP : uHi.PreOk w)
    (hMeta : sPE.metaW.length = 11 ∧ sPE.metaW.getD 1 0 = sPE.G.n ∧ sPE.metaW.getD 2 0 = sPE.G.m ∧
      sPE.p2W.length = 12 ∧ sPE.p2W.getD 1 0 = rLen ∧
      sPE.ptrW.length = 10 ∧ sPE.refW.length = 12 ∧ sPE.outA.length = 10 ∧ sPE.outL.length = 2 ∧
      sPE.outB1.length = 10)
    (hpS2 : pS2 + 4 < 2 ^ w) (hpS3A : pS3A + 3 < 2 ^ w)
    (hpBuf : pBuf + l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.n sPE.G.m rLen < 2 ^ w) :
    SE w p ["pS2", "pS3A", "pBuf", "pP2A", "pP2B", "pP2Ptr", "pP2", "pP3Tr", "pP3P1", "n", "m", "rLen",
        "capR", "p3B1", "p3BV", "pNext"]
      [pS2, pS3A, pBuf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (l131Stage3BCost sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.m rLen sPE.G.n
        uHi.sE.se.M_sph.F uHi.sV.sv.kept.length
        (uHi.sV.sv.kept.map fun i => (sPE.fE i).length).sum
        (uHi.sV.sv.kept.map fun i => (uHi.sV.sv.fV i).length).sum : ℤ)
      [F, Assn.list pS2 [pWD, sPE.pMeta, sPE.pRef12, pNext2],
       Assn.list pS3A [sPE.pP3Tr, sPE.pP3P1, pNext3A],
       l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
         sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1,
       Assn.list (sPE.pP3P1 + 15) uHi.sV.outF1,
       l131SphPostReadAssn sPE.post1,
       l131SphEdgesReadAssn sPE.G sPE.inZ sPE.compEdgeToG uHi.sV.sv.nC sPE.fE sPE.pG sPE.pInZ sPE.pEO sPE.pED sPE.pCTG,
       Assn.adj uHi.sE.se.pPO uHi.sE.se.pPD uHi.sE.se.nC uHi.sE.se.fP,
       Assn.adj uHi.sV.sv.pVO uHi.sV.sv.pVD uHi.sV.sv.nC uHi.sV.sv.fV,
       l131MapPrefixAssn uHi.sE.se.pST0 uHi.sE.se.pST1 uHi.sE.se.pST2 uHi.sE.se.pSLab uHi.sE.se.M_sph,
       Assn.free pBuf (l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.n sPE.G.m rLen)]
      (l131Stage3B calcCapRP sphPEP hiP)
      (fun o _ =>
        let sV := uHi.sV; let sE := uHi.sE
        let pGws := sPE.pBuf + 29 + 4 + sPE.post1.ge.length
        let pRsph := sE.pBuf + 23
        let pEnd := pBuf + l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length sV.sv.nC sPE.G.n sPE.G.m rLen
        ⌜o.value = pEnd⌝ *
        F * Assn.list pS2 [pWD, sPE.pMeta, sPE.pRef12, pNext2] *
        Assn.list pS3A [sPE.pP3Tr, sPE.pP3P1, pNext3A] *
        l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
          sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1 *
        Assn.list (sPE.pP3P1 + 15) sV.outF1 *
        l131SphEdgesReadAssn sPE.G sPE.inZ sPE.compEdgeToG sV.sv.nC sPE.fE sPE.pG sPE.pInZ sPE.pEO sPE.pED sPE.pCTG *
        Assn.adj sE.se.pPO sE.se.pPD sE.se.nC sE.se.fP *
        Assn.adj sV.sv.pVO sV.sv.pVD sV.sv.nC sV.sv.fV *
        l131MapPrefixAssn sE.se.pST0 sE.se.pST1 sE.se.pST2 sE.se.pSLab sE.se.M_sph *
        Assn.list pBuf [sPE.pBuf, sV.pBuf, sE.pBuf, pEnd] *
        Assn.list (sPE.pBuf + 15) sV.pePtrs * Assn.list (sPE.pBuf + 27) sV.res3B *
        Assn.list sV.sv.pOmE sV.sv.omE *
        Assn.list pGws (sPE.post1.gw.map fun x => sPE.post1.otn.getD x 0) *
        Assn.list sV.sv.pKept sV.sv.kept * Assn.list sE.se.pCF1 sE.se.cellFace *
        Assn.list sE.se.pCE sE.se.c_e.edges * Assn.list sE.pVOut sE.vOut *
        Assn.list (sV.pBuf + 14) (sphereOmMark ⟨sV.sv.omE, sV.sv.sLab, sV.sv.kept, sV.sv.nC, sPE.G.n, sV.sv.fV⟩) *
        Assn.list sE.se.pCV sE.se.c_e.verts *
        Assn.list (sE.pBuf + 21) [pRsph, sE.se.fullEnc.length] *
        Assn.list pRsph sE.se.fullEnc) := by
  apply e3b_hide_post; intro Q' hQ'
  obtain ⟨hmL, hm1, hm2, hp2L, hp2_1, hptrL, hrefL, hoaL, holL, hobL⟩ := hMeta
  have hm1' : sPE.metaW[1]'(by wr_omega) = sPE.G.n := by rw [← List.getD_eq_getElem]; exact hm1
  have hm2' : sPE.metaW[2]'(by wr_omega) = sPE.G.m := by rw [← List.getD_eq_getElem]; exact hm2
  have hp2_1' : sPE.p2W[1]'(by wr_omega) = rLen := by rw [← List.getD_eq_getElem]; exact hp2_1
  have hVinZ_len : uHi.sV.sv.inZ.length = sPE.G.n := by rw [hS.hVinZ]; exact hPE_ok.hzL
  have h3BE : uHi.sE.pBuf = uHi.sV.pBuf + l131RunPhase3SphVSpace sPE.G.n := by rw [← hVinZ_len]; exact hHiL.h3BE
  have hB1 : pBuf + 4 < 2 ^ w ∧ sPE.pMeta + 33 < 2 ^ w ∧ pS2 + 4 < 2 ^ w ∧ pS3A + 3 < 2 ^ w :=
    ⟨by dsimp only [l131Stage3BSpace] at hpBuf; wr_omega,
     by have := hPE_ok.hpP2; rw [hS.hP2] at this; wr_omega, hpS2, hpS3A⟩
  have hB2 : sPE.pBuf + l131RunPhase3SphPESpace sPE.post1.ge.length sPE.post1.gw.length sPE.post1.shrunk.length sPE.G.m < 2 ^ w ∧
      l131CapR rLen sPE.G.n sPE.G.m < 2 ^ w := by
    have h3B1 := hS.h3B1; have hVnC := hS.hVnC
    dsimp only [l131Stage3BSpace, l131RunPhase3SphEmitSpace, l131CapR] at hpBuf ⊢
    exact ⟨by rw [h3B1, ← hVnC]; wr_omega, by wr_omega⟩
  clear hpS2 hpS3A hm1 hm2 hp2_1
  sep_apply (show Assn.free pBuf (l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.n sPE.G.m rLen) =
      Assn.free pBuf 4 *
      Assn.free sPE.pBuf (l131RunPhase3SphPESpace sPE.post1.ge.length sPE.post1.gw.length sPE.post1.shrunk.length sPE.G.m) *
      Assn.free uHi.sV.pBuf (l131RunPhase3SphVSpace uHi.sV.sv.inZ.length) *
      Assn.free uHi.sE.pBuf (l131RunPhase3SphEmitSpace uHi.sE.se.capR) by
    rw [show l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.n sPE.G.m rLen =
      4 + (l131RunPhase3SphPESpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.m +
        (l131RunPhase3SphVSpace sPE.G.n + l131RunPhase3SphEmitSpace (l131CapR rLen sPE.G.n sPE.G.m))) by
      dsimp only [l131Stage3BSpace]; wr_omega]
    simp only [free_split_e3b, hS.h3B1, hS.h3BV, h3BE, hS.hVnC, hVinZ_len, hS.hCapR, mul_assoc])
  sep_apply (show l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
      sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1 =
      Assn.list sPE.pMeta sPE.metaW * Assn.list sPE.pP2Ptr sPE.ptrW * Assn.list sPE.pP2 sPE.p2W *
      Assn.list sPE.pRef12 sPE.refW * Assn.list sPE.pP3Tr sPE.outA *
      Assn.list (sPE.pP3Tr + 10) sPE.outL * Assn.list (sPE.pP3P1 + 5) sPE.outB1 from rfl)
  dsimp only [l131Stage3B]
  sep_step; (try subst pP2A); sep_step; (try subst pP2B)
  sep_step; (try subst pP2Ptr); rw [← hS.hP2Ptr]
  sep_step; (try subst pP2); rw [← hS.hP2]
  sep_step; (try subst pP3Tr); sep_step; (try subst pP3P1)
  sep_step; (try subst n); rw [hm1']
  sep_step; (try subst m); rw [hm2']
  sep_step; (try subst rLen_1); rw [hp2_1']
  clear hm1' hm2' hp2_1'
  sep_step from (rLen, sPE.G.n, sPE.G.m)
  (try subst capR)
  sep_step; rw [← hS.h3B1]
  sep_apply (show Assn.list sPE.pMeta sPE.metaW * Assn.list sPE.pP2Ptr sPE.ptrW * Assn.list sPE.pP2 sPE.p2W *
      Assn.list sPE.pRef12 sPE.refW * Assn.list sPE.pP3Tr sPE.outA *
      Assn.list (sPE.pP3Tr + 10) sPE.outL * Assn.list (sPE.pP3P1 + 5) sPE.outB1 =
      l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
        sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1 from rfl)
  obtain ⟨hmG, hpBuf1, hMatch, hge, hgw, hsh, hG, hzL, hzLe, hkLe, hkLt, h1k, hfE,
    hpMeta, hpP2Ptr, hpP2, hpRef, hpTr, hpP1, hpLab, hpGe, hpGw, hpOTN, hpSide, hpSh,
    hpG, hpInZ, hpEO, hpED, hpCTG⟩ := hPE_ok
  rw [hS.hVnC]
  sep_step from sPE
  (try subst p3BV); rw [← hS.h3BV]
  clear hmG hpBuf1 hMatch hge hgw hsh hG hzL hzLe hkLe hkLt h1k hfE
    hpMeta hpP2Ptr hpP2 hpRef hpTr hpP1 hpLab hpGe hpGw hpOTN hpSide hpSh
    hpG hpInZ hpEO hpED hpCTG
  sep_apply (c1_sep_drop (l131SphPostReadAssn sPE.post1))
  sep_apply (c1_sep_drop (Assn.free
    (sPE.pBuf + 29 + 4 + sPE.post1.ge.length + sPE.post1.gw.length +
      (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length)
    (sPE.post1.shrunk.length - (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length)))
  sep_apply (core_rearr_hi1 sPE uHi pBuf rLen hS)
  sep_apply (core_rearr_hi2 sPE uHi pBuf rLen hS hHiL)
  have hHi_args : uHi.sV.pMeta = sPE.pMeta ∧ uHi.sV.pRef12 = sPE.pRef12 ∧ uHi.sV.pP3Tr = sPE.pP3Tr ∧
      uHi.sV.pP3P1 = sPE.pP3P1 ∧ uHi.sV.p3B1 = sPE.pBuf ∧ uHi.sE.se.capR = l131CapR rLen sPE.G.n sPE.G.m ∧
      uHi.pBuf = pBuf := ⟨hS.hVm, hS.hVr, hS.hVt, hS.hVp1, hS.hVb, hS.hCapR, hS.hpBuf⟩
  rw [← hS.hpBuf]
  sep_step from uHi
  (try subst pNext)
  clear hHi_args hHiP
  sep_apply (core_rearr_end sPE uHi pBuf rLen hS hHiL)
  have hret_eq : uHi.sE.pBuf + l131RunPhase3SphEmitSpace uHi.sE.se.capR =
      pBuf + l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.n sPE.G.m rLen := by
    rw [h3BE, hS.h3BV, hS.h3B1, hS.hCapR, ← hS.hVnC]; dsimp only [l131Stage3BSpace]; wr_omega
  rw [hS.hpBuf, hS.hVb, hret_eq, hVinZ_len]
  have hcost : l131Stage3BCost sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.m rLen sPE.G.n
        uHi.sE.se.M_sph.F uHi.sV.sv.kept.length
        (uHi.sV.sv.kept.map fun i => (sPE.fE i).length).sum
        (uHi.sV.sv.kept.map fun i => (uHi.sV.sv.fV i).length).sum ≥
      100 + l131RunPhase3SphPECost sPE.post1.ge.length sPE.post1.gw.length sPE.post1.shrunk.length sPE.G.m
        (filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).length
        ((filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length).map fun i => (sPE.fE i).length).sum +
      (l131RunPhase3SphVCost uHi.sV.sv.omE.length uHi.sV.sv.sLab.length uHi.sV.sv.kept.length
        (uHi.sV.sv.kept.map fun i => (uHi.sV.sv.fV i).length).sum uHi.sV.sv.inZ.length +
       l131RunPhase3SphEmitCost uHi.sE.se.capR uHi.sE.se.idxs.length + 220) + 180 := by
    rw [hS.hVnC, ← hS.hVk, hS.hVomE, List.length_map, ← hHiL.hEsL, nodeMapLabTable_length,
      hVinZ_len, hS.hCapR, hHiL.hEi]
    dsimp only [l131Stage3BCost, l131Stage3BHiCost]; wr_omega
  subst hQ'
  sep_step
  · rw [hS.hVnC, hVinZ_len] at hcost; wr_omega

private lemma e3b_pre_rearr (aG aZ1 aZ2 aZ3 aZ4 aZ5 aD aS2 aMeta aPtr aP2 aInZ aCTG aRef aPO aVO aEO aS3A
    aOutA aOutL aTrScr aOutB1 aOutF1 aSph aLab aSh aGe aGw aSide aOTN aFree : Assn) :
    ((aG * aZ1 * aZ2 * aZ3 * aZ4 * aZ5) * aD * aS2 * aMeta * aPtr * aP2 * aInZ * aCTG * aRef *
      (aPO * aVO * aEO) * aS3A * aOutA * aOutL * aTrScr * aOutB1 * aOutF1 * aSph) *
    (aLab * aSh * aGe * aGw * aSide * aOTN) * aFree =
    ((aZ1 * aZ2 * aZ3 * aZ4 * aZ5) * aD * aTrScr) * aS2 * aS3A * (aMeta * aPtr * aP2 * aRef * aOutA * aOutL * aOutB1) * aOutF1 *
    (aLab * aGe * aGw * aOTN * aSide * aSh) * (aG * aInZ * aEO * aCTG) * aPO * aVO * aSph * aFree := by
  ac_rfl

private lemma e3b_post_rearr (aG aZ1 aZ2 aZ3 aZ4 aZ5 aD aS2 aMeta aPtr aP2 aInZ aCTG aRef aPO aVO aEO aS3A
    aOutA aOutL aTrScr aOutB1 aOutF1 aSph aTail : Assn) :
    ((aZ1 * aZ2 * aZ3 * aZ4 * aZ5) * aD * aTrScr) * aS2 * aS3A * (aMeta * aPtr * aP2 * aRef * aOutA * aOutL * aOutB1) * aOutF1 *
    (aG * aInZ * aEO * aCTG) * aPO * aVO * aSph * aTail =
    ((aG * aZ1 * aZ2 * aZ3 * aZ4 * aZ5) * aD * aS2 * aMeta * aPtr * aP2 * aInZ * aCTG * aRef *
      (aPO * aVO * aEO) * aS3A * aOutA * aOutL * aTrScr * aOutB1 * aOutF1 * aSph) * aTail := by
  ac_rfl

public theorem l131Stage3B_meets {w : ℕ} {p : Program} {f calcCapRP sphPEP hiP : ℕ}
    (hp : p.procs[f]? = some (l131Stage3B calcCapRP sphPEP hiP))
    (hCap : Meets w p calcCapRP ((l131CalcCapRSpec w).withCost fun _ _ => 100))
    (hPE : Meets w p sphPEP ((l131RunPhase3SphPESpec w).withCost fun u _ =>
      l131RunPhase3SphPECost u.post1.ge.length u.post1.gw.length u.post1.shrunk.length u.G.m
        (filterCellsPref u.post1.shrunk u.post1.side u.post1.shrunk.length).length
        ((filterCellsPref u.post1.shrunk u.post1.side u.post1.shrunk.length).map fun i => (u.fE i).length).sum))
    (hHi : Meets w p hiP ((l131Stage3BHiSpec w).withCost fun u _ =>
      l131RunPhase3SphVCost u.sV.sv.omE.length u.sV.sv.sLab.length u.sV.sv.kept.length
        (u.sV.sv.kept.map fun i => (u.sV.sv.fV i).length).sum u.sV.sv.inZ.length +
      l131RunPhase3SphEmitCost u.sE.se.capR u.sE.se.idxs.length + 220)) :
    Meets w p f ((l131Stage3BSpec w).withCost fun s _ =>
      l131Stage3BCost s.o.Γ_e.length s.o.Γ_w.length s.u.s₀.R.cells.length s.u.G.m
        s.u.s₀.R.encode.length s.u.G.n s.o.M_sph.F s.o.keptSphIdxs.length
        ((s.o.keptSphIdxs.map Fin.val).map fun i => ((s.u.R0.cells.getD i emptyCell).edges).length).sum
        ((s.o.keptSphIdxs.map Fin.val).map fun i => ((s.u.R0.cells.getD i emptyCell).verts).length).sum) := by
  sep_enter s with hw1 hZcard hZmem hZinj hpG_lt hpS2Buf hpS3ABuf hpS3BBuf
  rcases s with ⟨u, o, pS3A, pS3B⟩
  have hM := s3b_math_facts u o hZcard hZmem hZinj
  have hR0_len' : u.R0.cells.length = u.s₀.R.cells.length := List.length_map _
  have hsh_len : (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length).length = u.s₀.R.cells.length := by
    rw [cShrunkPref_length, hR0_len']
  wr_set rLen := u.s₀.R.encode.length; wr_set capF := 4 * rLen; wr_set oeLen := u.origE.length
  wr_set nC := u.s₀.R.cells.length; wr_set h := 6 * u.σ + 21; wr_set F := o.T.map.F
  wr_set lenE := o.Γ_e.length; wr_set lenW := o.Γ_w.length
  wr_set pWD := u.pBuf + 4; wr_set pP2A := u.pBuf + 17
  wr_set pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  wr_set pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  wr_set pPrep := pP2A + 33; wr_set pInZ := pPrep; wr_set pCTG := pInZ + u.G.n + u.G.m
  wr_set pGTC := pCTG + oeLen; wr_set pT0 := pGTC + u.G.m; wr_set pT1 := pT0 + capF
  wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  wr_set pP2Ptr := pP2A + 11; wr_set pP2 := pP2A + 21; wr_set pRefBuf := pP2B + 20
  wr_set pPO := pRefBuf; wr_set pPD := pPO + (nC + 1); wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1); wr_set pSh := pED + rLen + nC + oeLen + nC
  wr_set pP3Tr := pS3A + 3; wr_set pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  wr_set pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n F
  wr_set pTrBuf := pP3Tr + 12; wr_set capV := u.G.n + 1
  wr_set pGe := pTrBuf + 4 + 8 * h + 8 * h + capV + capV + capV + capV; wr_set pGw := pGe + capV
  wr_set pMid1 := pP3P1 + 18; wr_set pTank1 := pMid1 + F; wr_set pOTN1 := pTank1 + (F + F) + capV + F
  wr_set pST0 := pOTN1 + F; wr_set pST1 := pST0 + F; wr_set pST2 := pST1 + F; wr_set pSLab := pST2 + F
  wr_set p3B1 := pS3B + 4; wr_set pPEBuf := p3B1 + 29
  wr_set p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
  wr_set p3BE := p3BV + l131RunPhase3SphVSpace u.G.n; wr_set capR := l131CapR rLen u.G.n u.G.m
  let inZ := markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt
  let ctg := u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0
  let fP := fun i => (u.R0.cells.getD i emptyCell).ports
  let fV := fun i => (u.R0.cells.getD i emptyCell).verts
  let fE := fun i => (u.R0.cells.getD i emptyCell).edges
  let ow := markCellsMappedFold (o.keptSphIdxs.map Fin.val) fE ctg 1 (List.replicate u.G.m 0) o.keptSphIdxs.length
  let p2W : List ℕ := [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F]
  let refW : List ℕ := l131Phase2RefinePtrs nC rLen oeLen pRefBuf
  let outA : List ℕ := l131Phase3TracePtrsA u.G.n h pTrBuf
  let outL : List ℕ := [lenE, lenW]
  let outB1 : List ℕ := l131PeelBufPtrs capV F pMid1
  let outF1 : List ℕ := [o.M_sph.F, o.f_e.1, o.f_ext.1]
  let pePtrs : List ℕ := l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf
  let res3B : List ℕ := [o.keptSphIdxs.length, o.c_e.edges.length]
  let pOmE := pPEBuf + 4; let pGws := pOmE + lenE; let pKept := pGws + lenW; let pCF1 := pKept + nC
  let pBOff := pCF1 + nC + u.G.m + 3; let pBDat := pBOff + (nC + 1) + nC; let pCeE := pBDat + u.G.m
  let pOmM := p3BV + 14; let pCeV := pOmM + u.G.n + u.G.n
  let post1 : L131SphPostInput := ⟨nodeMapLabTable o.T.map, o.Γ_e.map Fin.val, o.Γ_w.map Fin.val,
    oldToNewTable o.T.map.toMap o.side₁, o.side₁,
    cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length, pLab, pGe, pGw, pOTN1, pTank1, pSh, u.G.m, pPEBuf⟩
  let sPE : L131RunPhase3SphPEInput := ⟨post1, u.G, inZ, ctg, fE, u.pG, pInZ, pEO, pED, pCTG,
    pP2A, pP2Ptr, pP2, pP2B, pP3Tr, pP3P1, p3B1,
    u.prepIn.metaWords, l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep, p2W, refW, outA, outL, outB1⟩
  let sv : L131SphVertsInput := ⟨inZ, o.Ω_e, nodeMapLabTable o.M_sph, o.keptSphIdxs.map Fin.val,
    nC, fV, pInZ, pOmE, pSLab, pKept, pVO, pVD⟩
  let sV : L131RunPhase3SphVInput := ⟨sv, pP2A, pP2Ptr, pP2B, pP3Tr, pP3P1, p3B1, p3BV,
    u.prepIn.metaWords, l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep, refW, outL, outB1, outF1, pePtrs, res3B⟩
  let se : L131SphEmitInput := ⟨o.M_sph, o.c_e, o.keptSphIdxs.map Fin.val,
    mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length) (oldToNewTable o.T.map.toMap o.side₁) nC,
    nC, fP, fV, bucketList ow u.G.m, capR,
    pST0, pST1, pST2, pSLab, pOmE, pCeV, pCeE, pKept, pPO, pPD, pVO, pVD, pBOff, pBDat, pCF1⟩
  let sE : L131RunPhase3SphEmitInput := ⟨se, pP2B, pP3Tr, pP3P1, p3B1, p3BV + 10, p3BE,
    refW, outL, outB1, outF1, pePtrs, res3B, [pOmM, pCeV, o.c_e.verts.length, p3BE]⟩
  let uHi : L131Stage3BHiInput := ⟨sV, sE, pS3B⟩
  have hp2A_lt : pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen < 2 ^ w := by
    dsimp only [pP2A, l131Stage2Space, l131Stage2ASpace, rLen, oeLen, nC] at hpS2Buf ⊢; wr_omega
  have hp2B_lt : pP2B + l131RunPhase2BSpace nC rLen oeLen < 2 ^ w := by
    dsimp only [pP2B, pP2A, l131Stage2Space, l131Stage2ASpace, rLen, oeLen, nC] at hpS2Buf ⊢; wr_omega
  have hp3Tr_lt : pP3Tr + l131RunPhase3TraceSpace u.G.n h < 2 ^ w := by
    dsimp only [pP3Tr, l131Stage3ASpace, h, F] at hpS3ABuf ⊢; wr_omega
  have hp3P1_lt : pP3P1 + l131RunPhase3Peel1Space u.G.n F < 2 ^ w := by
    dsimp only [pP3P1, pP3Tr, l131Stage3ASpace, h, F] at hpS3ABuf ⊢; wr_omega
  have hp3B1_lt : p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m < 2 ^ w := by
    dsimp only [p3B1, l131Stage3BSpace, rLen, nC, lenE, lenW] at hpS3BBuf ⊢; wr_omega
  have hp3BV_lt : p3BV + l131RunPhase3SphVSpace u.G.n < 2 ^ w := by
    dsimp only [p3BV, p3B1, l131Stage3BSpace, rLen, nC, lenE, lenW] at hpS3BBuf ⊢; wr_omega
  have hp3BE_lt : p3BE + l131RunPhase3SphEmitSpace capR < 2 ^ w := by
    dsimp only [p3BE, p3BV, p3B1, l131Stage3BSpace, capR, rLen, nC, lenE, lenW] at hpS3BBuf ⊢; wr_omega
  have hkept_s : filterCellsPref sPE.post1.shrunk sPE.post1.side sPE.post1.shrunk.length = o.keptSphIdxs.map Fin.val := by
    dsimp only [sPE, post1]; rw [cShrunkPref_length]; exact hM.hkept_eq
  have hLink : S3B_CoreLink sPE uHi pS3B rLen :=
    ⟨rfl, rfl, rfl, by dsimp only [uHi, sV, sPE, post1]; rw [hsh_len, List.length_map, List.length_map],
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by dsimp only [uHi, sV, sPE, post1, pePtrs]; rw [hsh_len, List.length_map, List.length_map],
     rfl, rfl, hM.hOmE_eq.symm, rfl, hkept_s.symm,
     by dsimp only [uHi, sV, sv, sPE, post1, pKept, pGws, pOmE, pPEBuf, lenE, lenW]; simp only [List.length_map],
     hsh_len.symm,
     by dsimp only [uHi, sV, sPE, sv, res3B]; rw [List.length_map]; exact congrArg (fun x => [o.keptSphIdxs.length, x.length]) hM.hceE_eq.symm,
     by dsimp only [uHi, sE, se, sPE, post1, sV, sv, pCeE, pBDat, pBOff, pCF1, pKept, pGws, pOmE, pPEBuf, lenE, lenW]
        simp only [List.length_map],
     by dsimp only [uHi, sE, se, sPE, sV, sv]; rw [List.length_map]; exact hM.hceE_eq.symm,
     by dsimp only [uHi, sE, se, sPE, post1, sV, sv, pBOff, pCF1, pKept, pGws, pOmE, pPEBuf, lenE, lenW]
        simp only [List.length_map],
     rfl, by dsimp only [uHi, sE, se, sPE, sV, sv]; rw [List.length_map],
     by dsimp only [uHi, sE, se, sPE, post1, sV, sv, pCF1, pKept, pGws, pOmE, pPEBuf, lenE, lenW]
        simp only [List.length_map],
     rfl⟩
  have hHiL : uHi.Link :=
    ⟨rfl, by dsimp only [uHi, sE, sV, sv, inZ]; rw [hM.hinZ_len],
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl,
     by dsimp only [uHi, sE, se, sV, sv, pCeV, pOmM, inZ]; rw [hM.hinZ_len],
     by dsimp only [uHi, sE, se, sV, sv, inZ]; rw [hM.hinZ_len, ← hR0_len']; exact hM.hceV_eq.symm,
     rfl⟩
  have hfe : se.fullEnc = o.R_sph.encode := by
    have h1 := hM.hRsph_eq
    have h2 : se.fullEnc = (o.M_sph.encode ++ (o.keptSphIdxs.length + 1) :: o.c_e.encode) ++
      (EmitSphOrdInput.mk (o.keptSphIdxs.map Fin.val) u.R0.cells.length fP fV (bucketList ow u.G.m)
        (mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
          (oldToNewTable o.T.map.toMap o.side₁) u.R0.cells.length)
        (o.M_sph.encode ++ (o.keptSphIdxs.length + 1) :: o.c_e.encode) 0).encoded o.keptSphIdxs.length := by
      dsimp only [L131SphEmitInput.fullEnc, se]; simp only [List.length_map, hR0_len']
    exact h2.trans h1
  have hPE_ok : S3B_PEOk w sPE :=
    ⟨rfl, rfl,
     ⟨by dsimp only [sPE, post1, L131SphPostInput.argWords, L131Phase2PrepInput.metaWords, L131Stage2Input.prepIn,
           p2W, outA, outL, outB1, refW, l131Phase2RefinePtrs, l131Phase3TracePtrsA, l131PeelBufPtrs]
         simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_map, hsh_len]; rfl, rfl⟩,
     fun x hx => by rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rw [nodeMapLabTable_length]; exact c.2,
     fun x hx => by
       rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
       dsimp only [sPE, post1, oldToNewTable]; rw [oldToNewPrefix_length]; exact c.2,
     fun fc hfc => by
       have hlt := hM.hsh_lt fc hfc
       refine ⟨o.hside₁_len.symm ▸ hlt, ?_⟩
       dsimp only [sPE, post1, oldToNewTable]; rw [oldToNewPrefix_length]; exact hlt,
     u.hG, hM.hinZ_len, hM.hinZ_le1,
     by rw [hkept_s, List.length_map, hsh_len]; exact hM.hk_le_nC,
     fun i hi => by
       rw [hkept_s] at hi; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
       rw [hsh_len, ← hR0_len']; exact j.2,
     by rw [hkept_s, List.length_map]; have := hM.hk_le_nC
        dsimp only [l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt; wr_omega,
     fun i hi j hj => by
       rw [hkept_s] at hi; rcases List.mem_map.mp hi with ⟨k, _, rfl⟩
       dsimp only [sPE, fE] at hj; rw [List.getD_eq_getElem _ _ k.2] at hj; exact hM.hcell_e_lt k j hj,
     by dsimp only [sPE, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega,
     by dsimp only [sPE, pP2Ptr, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega,
     by dsimp only [sPE, pP2, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega,
     by dsimp only [sPE, pP2B, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by dsimp only [sPE, pP3Tr, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hp3Tr_lt ⊢; wr_omega,
     by dsimp only [sPE, pP3P1, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [nodeMapLabTable_length]; have := hM.hF_le_capF
        dsimp only [pLab, pT2, pT1, pT0, pGTC, pCTG, pInZ, pPrep, pP2A, capF, rLen, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [List.length_map]; have := hM.hGe_le
        dsimp only [pGe, pTrBuf, capV, pP3Tr, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hp3Tr_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [List.length_map]; have := hM.hGw_le
        dsimp only [pGw, pGe, pTrBuf, capV, pP3Tr, l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace] at hp3Tr_lt ⊢; wr_omega,
     by dsimp only [sPE, post1, oldToNewTable]; rw [oldToNewPrefix_length]
        dsimp only [pOTN1, pTank1, pMid1, capV, pP3P1, F, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [o.hside₁_len]
        dsimp only [pTank1, pMid1, pP3P1, F, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [hsh_len]
        dsimp only [pSh, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, pP2B, nC, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     hpG_lt,
     by dsimp only [sPE, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [hsh_len]
        dsimp only [pEO, pVD, pVO, pPD, pPO, pRefBuf, pP2B, nC, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by dsimp only [sPE, post1]; rw [hsh_len]; have := hM.hE_le
        dsimp only [fE, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, pP2B, nC, rLen, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by dsimp only [sPE]; rw [show ctg.length = oeLen from List.length_map _]
        dsimp only [pCTG, pInZ, pPrep, pP2A, l131RunPhase2ASpace, l131Phase2PrepSpace] at hp2A_lt ⊢; wr_omega⟩
  have hHiP : uHi.PreOk w :=
    ⟨hw1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by dsimp only [L131RunPhase3SphVInput.ArgsMatch, L131SphVertsInput.argWords, uHi, sV, sv, inZ,
          L131Phase2PrepInput.metaWords, L131Stage2Input.prepIn, refW, outL, outB1, outF1, pePtrs, res3B,
          l131Phase2PrepPtrs, l131Phase3SphPEPtrs, l131PeelBufPtrs, l131Phase2RefinePtrs]
        simp only [List.getD_cons_zero, List.getD_cons_succ, nodeMapLabTable_length, List.length_map, hM.hOmL, hM.hinZ_len]; rfl,
     ⟨rfl,
      by dsimp only [uHi, sE, se, outL, pePtrs, res3B, l131Phase3SphPEPtrs]
         simp only [List.getD_cons_zero, List.getD_cons_succ, L131Stage3AOut.c_e, concreteSphereCenterCell, hM.hOmL]; rfl,
      by dsimp only [uHi, sE, se, refW, pePtrs, res3B, l131Phase2RefinePtrs, l131Phase3SphPEPtrs]
         simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_map]; rfl⟩,
     by dsimp only [uHi, sV, sv, inZ]; rw [hM.hinZ_len]; exact hM.hOmE_lt,
     fun v hv => by
       dsimp only [uHi, sV, sv, inZ] at hv ⊢; rw [hM.hinZ_len]
       simp only [nodeMapLabTable, List.mem_map, List.mem_finRange] at hv
       rcases hv with ⟨z, _, rfl⟩; obtain ⟨v', hv', hzv'⟩ := hM.hMs_some z; simpa [hzv'] using hv',
     by dsimp only [uHi, sV, sv, inZ]; rw [hM.hinZ_len]; exact hM.hfV_lt,
     fun z => by
       obtain ⟨v, hv, hzv⟩ := hM.hMs_some z
       have hn_lt : u.G.n + 1 < 2 ^ w := by dsimp only [l131RunPhase3SphVSpace] at hp3BV_lt; wr_omega
       exact ⟨v, hzv, by wr_omega⟩,
     by dsimp only [uHi, sE, se]; rw [List.length_map]; have := hM.hk_le_nC
        dsimp only [l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt; wr_omega,
     by change o.f_e.1 < 2 ^ w; have := o.f_e.2; have := hM.hMsF_le_F
        dsimp only [l131RunPhase3Peel1Space, l131PeelBufSpace, F] at hp3P1_lt ⊢; wr_omega,
     by dsimp only [uHi, sE, se, mapFacesPref]; rw [List.length_map, List.length_range],
     fun i hi => by
       dsimp only [uHi, sE, se]; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; rw [← hR0_len']; exact j.2,
     by change se.fullEnc.length ≤ capR; rw [hfe]; exact hM.hRsph_len,
     by dsimp only [uHi, l131Stage3BSpace] at hpS3BBuf ⊢; wr_omega,
     hPE_ok.hpMeta, hPE_ok.hpP2Ptr, hPE_ok.hpRef, hPE_ok.hpTr, hPE_ok.hpP1,
     by dsimp only [uHi, sV, l131RunPhase3SphPESpace] at hp3B1_lt ⊢; wr_omega,
     by dsimp only [uHi, sV, sv, inZ]; rw [hM.hinZ_len]; exact hp3BV_lt,
     hp3BE_lt,
     by dsimp only [uHi, sV, sv, inZ]; rw [hM.hinZ_len]; exact hPE_ok.hpInZ,
     by dsimp only [uHi, sV, sv, pOmE, pPEBuf]; rw [hM.hOmL]
        dsimp only [l131RunPhase3SphPESpace, l131Phase3SphPESpace, lenE] at hp3B1_lt ⊢; wr_omega,
     by dsimp only [uHi, sV, sv]; rw [nodeMapLabTable_length]; have := hM.hMsF_le_F
        dsimp only [pSLab, pST2, pST1, pST0, pOTN1, pTank1, pMid1, capV, pP3P1, F,
          l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by dsimp only [uHi, sV, sv, pKept, pGws, pOmE, pPEBuf]; rw [List.length_map]; have := hM.hk_le_nC
        dsimp only [l131RunPhase3SphPESpace, l131Phase3SphPESpace] at hp3B1_lt ⊢; wr_omega,
     by dsimp only [uHi, sV, sv, pVO, pPD, pPO, pRefBuf, pP2B, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by have := hM.hV_le
        dsimp only [uHi, sV, sv, fV, pVD, pVO, pPD, pPO, pRefBuf, pP2B, nC, rLen, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by have := hM.hMsF_le_F
        dsimp only [uHi, sE, se, pST0, pOTN1, pTank1, pMid1, capV, pP3P1, F, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by have := hM.hMsF_le_F
        dsimp only [uHi, sE, se, pST1, pST0, pOTN1, pTank1, pMid1, capV, pP3P1, F, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by have := hM.hMsF_le_F
        dsimp only [uHi, sE, se, pST2, pST1, pST0, pOTN1, pTank1, pMid1, capV, pP3P1, F, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by have := hM.hMsF_le_F
        dsimp only [uHi, sE, se, pSLab, pST2, pST1, pST0, pOTN1, pTank1, pMid1, capV, pP3P1, F, l131RunPhase3Peel1Space, l131PeelBufSpace] at hp3P1_lt ⊢; wr_omega,
     by have hceV_le : o.c_e.verts.length ≤ u.G.n := by
          rw [← hM.hceV_eq]; simpa [centerVertsPref] using List.length_filter_le _ (List.range u.G.n)
        dsimp only [uHi, sE, se, pCeV, pOmM, l131RunPhase3SphVSpace] at hp3BV_lt ⊢; wr_omega,
     by have hceE_le : o.c_e.edges.length ≤ u.G.m := by
          rw [← hM.hceE_eq]; simpa [centerEdgesPref] using List.length_filter_le _ (List.range u.G.m)
        dsimp only [uHi, sE, se, pCeE, pBDat, pBOff, pCF1, pKept, pGws, pOmE, pPEBuf,
          l131RunPhase3SphPESpace, l131Phase3SphPESpace] at hp3B1_lt ⊢; wr_omega,
     by dsimp only [uHi, sE, se, pPO, pRefBuf, pP2B, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by have := hM.hP_le
        dsimp only [uHi, sE, se, fP, pPD, pPO, pRefBuf, pP2B, nC, rLen, l131RunPhase2BSpace, l131Phase2RefineSpace] at hp2B_lt ⊢; wr_omega,
     by dsimp only [uHi, sE, se, pBOff, pCF1, pKept, pGws, pOmE, pPEBuf]; rw [List.length_map]; have := hM.hk_le_nC
        dsimp only [l131RunPhase3SphPESpace, l131Phase3SphPESpace] at hp3B1_lt ⊢; wr_omega,
     by have hst_le : start (bucketList ow u.G.m) o.keptSphIdxs.length ≤ u.G.m := start_bucketList_le _ _ _
        dsimp only [uHi, sE, se, pBDat, pBOff, pCF1, pKept, pGws, pOmE, pPEBuf]; rw [List.length_map]
        dsimp only [l131RunPhase3SphPESpace, l131Phase3SphPESpace] at hp3B1_lt ⊢; wr_omega,
     by dsimp only [uHi, sE, se, pCF1, pKept, pGws, pOmE, pPEBuf,
          l131RunPhase3SphPESpace, l131Phase3SphPESpace] at hp3B1_lt ⊢; wr_omega⟩
  let F_frame : Assn :=
    (Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
      (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz)) *
    u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h
  have hcore := l131Stage3B_core hCap hPE hHi sPE uHi u.pBuf pS3A pS3B pWD pNext2 pNext3A rLen F_frame
    hLink hHiL hPE_ok hHiP ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by dsimp only [l131Stage2Space, l131Stage2ASpace, rLen, oeLen, nC] at hpS2Buf; wr_omega)
    (by dsimp only [l131Stage3ASpace, h, F] at hpS3ABuf; wr_omega)
    (by dsimp only [sPE, post1, uHi, sV, sv]; simp only [List.length_map]; exact hpS3BBuf)
  have hCostEq : l131Stage3BCost sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.m rLen sPE.G.n
      uHi.sE.se.M_sph.F uHi.sV.sv.kept.length
      (uHi.sV.sv.kept.map fun i => (sPE.fE i).length).sum
      (uHi.sV.sv.kept.map fun i => (uHi.sV.sv.fV i).length).sum =
      l131Stage3BCost lenE lenW nC u.G.m rLen u.G.n o.M_sph.F o.keptSphIdxs.length
        ((o.keptSphIdxs.map Fin.val).map fun i => (fE i).length).sum
        ((o.keptSphIdxs.map Fin.val).map fun i => (fV i).length).sum := by
    simp only [sPE, post1, uHi, sV, sv, sE, se, List.length_map, lenE, lenW]
  dsimp only [l131Stage3B] at hcore
  rw [hCostEq] at hcore
  have hAdjEq : l131R0CellsAdjAssn pRefBuf rLen u.R0 =
      Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV * Assn.adj pEO pED nC fE := by
    unfold l131R0CellsAdjAssn; rw [hR0_len']
  refine (hcore.tri.mono_pre fun ρ => ?_).mono_post fun res ρ => ?_
  · refine Assn.mul_le_mul_of_le le_rfl (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    unfold l131Stage3APersistAssn l131Stage3ATempAssn l131BaseGZAssn
      l131SphPEDescAssn l131SphPostReadAssn l131SphEdgesReadAssn
    simp only [F_frame, sPE, post1, uHi, sV, sv, sE, se, p2W, refW, outA, outL, outB1, outF1,
      inZ, ctg, fP, fV, fE, List.length_map, mul_assoc]
    have hAdj' : l131R0CellsAdjAssn (u.pBuf + 17 + l131RunPhase2ASpace u.G.n u.G.m u.origE.length u.s₀.R.encode.length + 20)
        u.s₀.R.encode.length u.R0 =
        Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV * Assn.adj pEO pED nC fE := hAdjEq
    rw [hAdj']
    have hpre := e3b_pre_rearr
      (Assn.list u.pG u.G.encode) (Assn.list u.pZList u.zList) (Assn.list u.pMz u.mz)
      (u.pCAHp ↦ u.zCnt) (u.pCAHp + 1 ↦ u.pZList) (u.pCAHp + 2 ↦ u.pMz) (u.d.assn pWD)
      (Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2]) (Assn.list pP2A u.prepIn.metaWords)
      (Assn.list pP2Ptr (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep))
      (Assn.list pP2 p2W) (Assn.list pInZ inZ) (Assn.list pCTG ctg) (Assn.list pP2B refW)
      (Assn.adj pPO pPD nC fP) (Assn.adj pVO pVD nC fV) (Assn.adj pEO pED nC fE)
      (Assn.list pS3A [pP3Tr, pP3P1, pNext3A]) (Assn.list pP3Tr outA) (Assn.list (pP3Tr + 10) outL)
      (l131TraceScratchAssn pTrBuf u.G.n h) (Assn.list (pP3P1 + 5) outB1) (Assn.list (pP3P1 + 15) outF1)
      (l131MapPrefixAssn pST0 pST1 pST2 pSLab o.M_sph) (Assn.list pLab (nodeMapLabTable o.T.map))
      (Assn.list pSh (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length))
      (Assn.list pGe (o.Γ_e.map Fin.val)) (Assn.list pGw (o.Γ_w.map Fin.val))
      (Assn.list pTank1 o.side₁) (Assn.list pOTN1 (oldToNewTable o.T.map.toMap o.side₁))
      (Assn.free pS3B (l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen))
    simpa only [p2W, refW, outA, outL, outB1, outF1, inZ, ctg, fP, fV, fE, mul_assoc] using hpre
  · simp only [Spec.withCost, l131Stage3BSpec, mul_assoc]
    refine Assn.pure_mul_le.mpr fun ho => ?_
    have hPostEq :
        F_frame * Assn.list u.pBuf [pWD, sPE.pMeta, sPE.pRef12, pNext2] *
        Assn.list pS3A [sPE.pP3Tr, sPE.pP3P1, pNext3A] *
        l131SphPEDescAssn sPE.pMeta sPE.pP2Ptr sPE.pP2 sPE.pRef12 sPE.pP3Tr sPE.pP3P1
          sPE.metaW sPE.ptrW sPE.p2W sPE.refW sPE.outA sPE.outL sPE.outB1 *
        Assn.list (sPE.pP3P1 + 15) uHi.sV.outF1 *
        l131SphEdgesReadAssn sPE.G sPE.inZ sPE.compEdgeToG uHi.sV.sv.nC sPE.fE sPE.pG sPE.pInZ sPE.pEO sPE.pED sPE.pCTG *
        Assn.adj uHi.sE.se.pPO uHi.sE.se.pPD uHi.sE.se.nC uHi.sE.se.fP *
        Assn.adj uHi.sV.sv.pVO uHi.sV.sv.pVD uHi.sV.sv.nC uHi.sV.sv.fV *
        l131MapPrefixAssn uHi.sE.se.pST0 uHi.sE.se.pST1 uHi.sE.se.pST2 uHi.sE.se.pSLab uHi.sE.se.M_sph *
        (Assn.list pS3B [sPE.pBuf, uHi.sV.pBuf, uHi.sE.pBuf,
          pS3B + l131Stage3BSpace sPE.post1.ge.length sPE.post1.gw.length uHi.sV.sv.nC sPE.G.n sPE.G.m rLen] *
        Assn.list (sPE.pBuf + 15) uHi.sV.pePtrs * Assn.list (sPE.pBuf + 27) uHi.sV.res3B *
        Assn.list uHi.sV.sv.pOmE uHi.sV.sv.omE *
        Assn.list (sPE.pBuf + 29 + 4 + sPE.post1.ge.length) (sPE.post1.gw.map fun x => sPE.post1.otn.getD x 0) *
        Assn.list uHi.sV.sv.pKept uHi.sV.sv.kept * Assn.list uHi.sE.se.pCF1 uHi.sE.se.cellFace *
        Assn.list uHi.sE.se.pCE uHi.sE.se.c_e.edges * Assn.list uHi.sE.pVOut uHi.sE.vOut *
        Assn.list (uHi.sV.pBuf + 14) (sphereOmMark ⟨uHi.sV.sv.omE, uHi.sV.sv.sLab, uHi.sV.sv.kept, uHi.sV.sv.nC, sPE.G.n, uHi.sV.sv.fV⟩) *
        Assn.list uHi.sE.se.pCV uHi.sE.se.c_e.verts *
        Assn.list (uHi.sE.pBuf + 21) [uHi.sE.pBuf + 23, uHi.sE.se.fullEnc.length] *
        Assn.list (uHi.sE.pBuf + 23) uHi.sE.se.fullEnc) = l131Stage3BOutAssn ⟨u, o, pS3A, pS3B⟩ := by
      unfold l131Stage3BOutAssn l131Stage3APersistAssn l131BaseGZAssn
        l131SphPEDescAssn l131SphEdgesReadAssn
      dsimp only [uHi, sE]; rw [hfe]
      have hNext3B : pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen =
          p3BE + l131RunPhase3SphEmitSpace capR := by
        dsimp only [p3BE, p3BV, p3B1, l131Stage3BSpace, capR]; wr_omega
      have hOmM_eq : sphereOmMark ⟨o.Ω_e, nodeMapLabTable o.M_sph, o.keptSphIdxs.map Fin.val, nC, u.G.n, fV⟩ = o.omM := by
        dsimp only [L131Stage3AOut.omM, fV]; congr 1; congr 1; exact hR0_len'.symm
      simp only [F_frame, sPE, post1, sV, sv, se, hM.hGws_eq, hOmM_eq, List.length_map,
        pePtrs, res3B, p2W, refW, outA, outL, outB1, outF1, inZ, ctg, fP, fV, fE, mul_assoc]
      have hAdj' : l131R0CellsAdjAssn (u.pBuf + 17 + l131RunPhase2ASpace u.G.n u.G.m u.origE.length u.s₀.R.encode.length + 20)
          u.s₀.R.encode.length u.R0 =
          Assn.adj pPO pPD nC fP * Assn.adj pVO pVD nC fV * Assn.adj pEO pED nC fE := hAdjEq
      rw [hNext3B, hAdj']
      have hpost := e3b_post_rearr
        (Assn.list u.pG u.G.encode) (Assn.list u.pZList u.zList) (Assn.list u.pMz u.mz)
        (u.pCAHp ↦ u.zCnt) (u.pCAHp + 1 ↦ u.pZList) (u.pCAHp + 2 ↦ u.pMz) (u.d.assn pWD)
        (Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2]) (Assn.list pP2A u.prepIn.metaWords)
        (Assn.list pP2Ptr (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep))
        (Assn.list pP2 p2W) (Assn.list pInZ inZ) (Assn.list pCTG ctg) (Assn.list pP2B refW)
        (Assn.adj pPO pPD nC fP) (Assn.adj pVO pVD nC fV) (Assn.adj pEO pED nC fE)
        (Assn.list pS3A [pP3Tr, pP3P1, pNext3A]) (Assn.list pP3Tr outA) (Assn.list (pP3Tr + 10) outL)
        (l131TraceScratchAssn pTrBuf u.G.n h) (Assn.list (pP3P1 + 5) outB1) (Assn.list (pP3P1 + 15) outF1)
        (l131MapPrefixAssn pST0 pST1 pST2 pSLab o.M_sph)
        (Assn.list pS3B [p3B1, p3BV, p3BE, p3BE + l131RunPhase3SphEmitSpace capR] *
          Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
          Assn.list pOmE o.Ω_e * Assn.list pGws (o.Γ_work_sph.map Fin.val) *
          Assn.list pKept (o.keptSphIdxs.map Fin.val) *
          Assn.list pCF1 (mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
            (oldToNewTable o.T.map.toMap o.side₁) nC) *
          Assn.list pCeE o.c_e.edges * Assn.list (p3BV + 10) [pOmM, pCeV, o.c_e.verts.length, p3BE] *
          Assn.list pOmM o.omM * Assn.list pCeV o.c_e.verts *
          Assn.list (p3BE + 21) [p3BE + 23, o.R_sph.encode.length] * Assn.list (p3BE + 23) o.R_sph.encode)
      simpa only [pePtrs, res3B, p2W, refW, outA, outL, outB1, outF1, inZ, ctg, fP, fV, fE, mul_assoc] using hpost
    have ho' : res.value = pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen := by
      simpa only [sPE, post1, uHi, sV, sv, List.length_map] using ho
    simp only [mul_assoc] at hPostEq ⊢
    exact (le_of_eq hPostEq).trans (Assn.le_pure_mul ⟨trivial, ho'⟩ le_rfl)

end MinorDecomp.Wall
