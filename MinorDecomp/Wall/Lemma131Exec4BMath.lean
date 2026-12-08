module

public import MinorDecomp.Wall.Lemma131Exec4AMath
public import MinorDecomp.Wall.Lemma131RunPhase4B
public import MinorDecomp.Wall.Lemma131OutBridge
import MinorDecomp.Wram.FastArithHook

/-!
# Stage-4B Executor Definitions, Specs, and Math Bridges (`l131Stage4B`) for Lemma 13.1

Defines the Stage-4B coordinators (`l131Stage4BHi`, `l131Stage4B`), their space/cost functions,
the Stage-4B output heap layout (`l131Stage4BOutAssn`), the specifications (`l131Stage4BHiSpec`,
`l131Stage4BSpec`), and the pure mathematical bridge (`S4B_Math`, `s4b_math_facts`) connecting
`l131RunPhase4Edges`, `l131RunPhase4Soc`, and `l131RunPhase4Rend` to `concreteEdgesWork`,
`concreteWorkSociety`, and `concreteWorkRend` for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-! ## 1. Affine Instances and Stage-4B Space/Cost/Programs -/

/-- Total heap space consumed by Stage 4B (4-word header + working edges/buckets + society +
working rendition). -/
def l131Stage4BSpace (n m rLen kAnn : ℕ) : ℕ :=
  4 + l131RunPhase4EdgesSpace m kAnn (l131CapS n m) + 9 + l131RunPhase4RendSpace (l131CapR rLen n m)

/-- Time budget for `l131Stage4BHi`. -/
def l131Stage4BHiCost (mW lenW rLen n m kAnn : ℕ) : ℕ :=
  l131RunPhase4SocCost mW lenW + l131RunPhase4RendCost (l131CapR rLen n m) kAnn + 220

/-- Total time budget for `l131Stage4B`. -/
def l131Stage4BCost (ceELen kAnn totE2 m mW lenW rLen n : ℕ) : ℕ :=
  100 + l131RunPhase4EdgesCost ceELen kAnn totE2 m +
  l131Stage4BHiCost mW lenW rLen n m kAnn + 280

/-- Second half of Stage 4B: emits `S_work.encode` and `R_work.encode`, writes
`[p4E, p4Soc, p4Rend, pNext]` at `pBuf + 0..3`, and returns `pNext`. -/
wram_def l131Stage4BHi (socP rendP : ℕ) (pS2, pP3Tr, pS3B, pS4A, p4E, p4Soc, capR, pBuf) {
  pP2A := mem[pS2 + 1]; pP2B := mem[pS2 + 2]
  p3B1 := mem[pS3B + 0]; p3BV := mem[pS3B + 1]; pVOut := p3BV + 10
  p4P2 := mem[pS4A + 0]; p4Post := mem[pS4A + 1]; p4V := mem[pS4A + 2]
  p4Rend := socP(pP2A, pP3Tr, p4Post, p4V, p4E, p4Soc)
  pNext := rendP(pP2B, pP3Tr, p3B1, pVOut, p4P2, p4Post, p4V, p4E, capR, p4Rend)
  mem[pBuf + 0] := p4E; mem[pBuf + 1] := p4Soc; mem[pBuf + 2] := p4Rend; mem[pBuf + 3] := pNext
  return pNext
}

/-- Stage-4B coordinator: computes `capS` and `capR`, runs working edge collection and bucketing,
then delegates working society and working rendition emission to `l131Stage4BHi`. -/
wram_def l131Stage4B (calcCapRP edgesP hiP : ℕ) (pS2, pS3A, pS3B, pS4A, pBuf) {
  pP2A := mem[pS2 + 1]; pP2B := mem[pS2 + 2]
  pP2Ptr := pP2A + 11; pP2 := pP2A + 21
  n := mem[pP2A + 1]; m := mem[pP2A + 2]; rLen := mem[pP2 + 1]
  pP3Tr := mem[pS3A + 0]; p3B1 := mem[pS3B + 0]; p4Post := mem[pS4A + 1]
  capS := m + m; capS := capS + n; capS := capS + 4
  capR := calcCapRP(rLen, n, m)
  p4E := pBuf + 4
  p4Soc := edgesP(pP2A, pP2Ptr, pP2B, p3B1, p4Post, capS, p4E)
  pNext := hiP(pS2, pP3Tr, pS3B, pS4A, p4E, p4Soc, capR, pBuf)
  return pNext
}

/-! ## 2. Stage-4B Specifications and Output Layout -/

structure L131Stage4BHiInput where
  sS : L131RunPhase4SocInput
  sR : L131RunPhase4RendInput
  (pS2 pS3B pS4A pBuf : ℕ)
  (pWD pNext2 p3BV p3BE pNext3B pNext4A : ℕ)

def L131Stage4BHiInput.Link (u : L131Stage4BHiInput) : Prop :=
  u.sR.pBuf = u.sS.pBuf + 9 ∧
  u.sR.pP3Tr = u.sS.pP3Tr ∧ u.sR.p4Post = u.sS.p4Post ∧
  u.sR.p4V = u.sS.p4V ∧ u.sR.p4E = u.sS.p4E ∧
  u.sR.outL = u.sS.outL ∧ u.sR.postPtrs = u.sS.postPtrs ∧
  u.sR.vOut4 = u.sS.vOut4 ∧ u.sR.ePtrs = u.sS.ePtrs ∧
  u.sR.wr.pVTW = u.sS.es.pVTW ∧ u.sR.wr.vToWork = u.sS.es.vToWork ∧
  u.sR.pVOut = u.p3BV + 10

def L131Stage4BHiInput.PreOk (w : ℕ) (u : L131Stage4BHiInput) : Prop :=
  let sS := u.sS; let s := sS.es; let lenS := 2 + 2 * s.edges_work.length + s.omW.length + 1
  let sR := u.sR; let r := sR.wr; let k := r.idxs.length
  sS.metaW.length = 11 ∧ sS.outL.length = 2 ∧ sS.postPtrs.length = 6 ∧
  sS.vOut4.length = 4 ∧ sS.ePtrs.length = 10 ∧ sS.ArgsMatch ∧
  sR.refW.length = 12 ∧ sR.pePtrs.length = 12 ∧ sR.vOut.length = 4 ∧
  sR.outB2.length = 10 ∧ sR.outF2.length = 3 ∧ sR.ArgsMatch ∧
  s.G.IsValid ∧ s.vToWork.length = s.G.n ∧
  (∀ e ∈ s.edges_work, (s.G.edge e).1 ∈ s.vs_work ∧ (s.G.edge e).2 ∈ s.vs_work) ∧
  (∀ v ∈ s.omW, v < s.G.n ∧ v ∈ s.vs_work) ∧
  (∀ v ∈ s.vs_work, s.vToWork.getD v 0 = s.vs_work.idxOf v) ∧
  lenS ≤ s.capS ∧ s.vs_work.length < 2 ^ w ∧
  (∀ z : Fin r.M_work0.F, ∃ v, r.M_work0.lab z = some v ∧
    v < r.vToWork.length ∧ r.vToWork.getD v 0 + 1 < 2 ^ w) ∧
  (∀ v ∈ r.omE, v < r.vToWork.length) ∧ (∀ v ∈ r.ceV, v < r.vToWork.length) ∧
  r.outerW < 2 ^ w ∧ k + 1 < 2 ^ w ∧ r.fEW < 2 ^ w ∧
  r.cellFace.length = r.nC ∧
  (∀ i ∈ r.idxs, i < r.nC ∧
    (∀ v ∈ r.fP i, v < r.vToWork.length) ∧
    (∀ v ∈ r.fV i, v < r.vToWork.length) ∧
    r.cellFace.getD i 0 < 2 ^ w) ∧
  r.fullEnc.length ≤ r.capR ∧
  u.pS2 + 4 < 2 ^ w ∧ u.pS3B + 4 < 2 ^ w ∧ u.pS4A + 4 < 2 ^ w ∧ u.pBuf + 4 < 2 ^ w ∧
  sS.pMeta + 11 < 2 ^ w ∧ sR.pRef12 + 12 < 2 ^ w ∧ sS.pP3Tr + 12 < 2 ^ w ∧
  sR.p3B1 + 29 < 2 ^ w ∧ sR.pVOut + 4 < 2 ^ w ∧ sR.p4P2 + 35 < 2 ^ w ∧
  sS.p4Post + 15 < 2 ^ w ∧ sS.p4V + 14 < 2 ^ w ∧ sS.p4E + 19 < 2 ^ w ∧
  sS.pBuf + 9 < 2 ^ w ∧ sR.pBuf + l131RunPhase4RendSpace r.capR < 2 ^ w ∧
  s.pG + s.G.encode.length < 2 ^ w ∧ s.pEW + s.edges_work.length < 2 ^ w ∧
  s.pVTW + s.G.n < 2 ^ w ∧ s.pOmW + s.omW.length < 2 ^ w ∧ sS.pSwork + s.capS < 2 ^ w ∧
  r.pWT0 + r.M_work0.F < 2 ^ w ∧ r.pWT1 + r.M_work0.F < 2 ^ w ∧
  r.pWT2 + r.M_work0.F < 2 ^ w ∧ r.pWLab + r.M_work0.F < 2 ^ w ∧
  r.pOm + r.omE.length < 2 ^ w ∧ r.pCV + r.ceV.length < 2 ^ w ∧
  r.pAnn + k < 2 ^ w ∧ r.pPO + r.nC + 1 < 2 ^ w ∧ r.pPD + start r.fP r.nC < 2 ^ w ∧
  r.pVO + r.nC + 1 < 2 ^ w ∧ r.pVD + start r.fV r.nC < 2 ^ w ∧
  r.pWBO + (k + 1) + 1 < 2 ^ w ∧ r.pWBD + start r.fE (k + 1) < 2 ^ w ∧
  r.pCF2 + r.nC < 2 ^ w

def l131Stage4BHiSpec (w : ℕ) : Spec L131Stage4BHiInput where
  pre := fun u args =>
    let sS := u.sS; let s := sS.es; let sR := u.sR; let r := sR.wr; let k := r.idxs.length
    ⌜args = [u.pS2, sS.pP3Tr, u.pS3B, u.pS4A, sS.p4E, sS.pBuf, r.capR, u.pBuf] ∧
      u.Link ∧ u.PreOk w⌝ *
    Assn.list u.pS2 [u.pWD, sS.pMeta, sR.pRef12, u.pNext2] *
    Assn.list u.pS3B [sR.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [sR.p4P2, sS.p4Post, sS.p4V, u.pNext4A] *
    l131EmitSocDescAssn sS.pMeta sS.pP3Tr sS.p4Post sS.p4V sS.p4E
      sS.metaW sS.outL sS.postPtrs sS.vOut4 sS.ePtrs s.edges_work.length *
    l131EmitSocReadAssn s *
    Assn.list sR.pRef12 sR.refW * Assn.list (sR.p3B1 + 15) sR.pePtrs *
    Assn.list sR.pVOut sR.vOut * Assn.list (sR.p4P2 + 22) sR.outB2 *
    Assn.list (sR.p4P2 + 32) sR.outF2 * Assn.list (sR.p4Post + 14) [k] *
    l131MapPrefixAssn r.pWT0 r.pWT1 r.pWT2 r.pWLab r.M_work0 *
    Assn.list r.pOm r.omE * Assn.list r.pCV r.ceV * Assn.list r.pAnn r.idxs *
    Assn.adj r.pPO r.pPD r.nC r.fP * Assn.adj r.pVO r.pVD r.nC r.fV *
    Assn.adj r.pWBO r.pWBD (k + 1) r.fE * Assn.list r.pCF2 r.cellFace *
    Assn.free sS.pSwork s.capS * Assn.free u.pBuf 4 *
    Assn.free sS.pBuf 9 * Assn.free sR.pBuf (l131RunPhase4RendSpace r.capR)
  post := fun u args ret =>
    let sS := u.sS; let s := sS.es; let sR := u.sR; let r := sR.wr
    let Sw := concreteWorkSociety s.G s.vs_work s.edges_work s.omW
    let lenS := 2 + 2 * s.edges_work.length + s.omW.length + 1
    let pRwork := sR.pBuf + 26
    let pEnd := sR.pBuf + l131RunPhase4RendSpace r.capR
    ⌜args = [u.pS2, sS.pP3Tr, u.pS3B, u.pS4A, sS.p4E, sS.pBuf, r.capR, u.pBuf] ∧ ret = pEnd⌝ *
    Assn.list u.pS2 [u.pWD, sS.pMeta, sR.pRef12, u.pNext2] *
    Assn.list u.pS3B [sR.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [sR.p4P2, sS.p4Post, sS.p4V, u.pNext4A] *
    Assn.list u.pBuf [sS.p4E, sS.pBuf, sR.pBuf, pEnd] *
    Assn.list sS.pMeta sS.metaW * Assn.list (sS.pP3Tr + 10) sS.outL *
    Assn.list (sR.p3B1 + 15) sR.pePtrs * Assn.list sR.pVOut sR.vOut *
    Assn.list (sS.p4Post + 8) sS.postPtrs * Assn.list (sS.p4V + 10) sS.vOut4 *
    Assn.list (sS.p4E + 8) sS.ePtrs * Assn.list (sS.p4E + 18) [s.edges_work.length] *
    Assn.list (sS.pBuf + 7) [sS.pSwork, lenS] *
    Assn.list (sR.pBuf + 24) [pRwork, r.fullEnc.length] *
    Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
    Assn.list s.pVTW s.vToWork * Assn.list sS.pSwork Sw.encode * Assn.list pRwork r.fullEnc

/-- Input bundle for Stage 4B. -/
structure L131Stage4BInput where
  s : L131Stage3BInput
  o4 : L131Stage4AOut s
  (pS4A pS4B : ℕ)

open Classical in
noncomputable def L131Stage4AOut.edges_work {s : L131Stage3BInput} (o4 : L131Stage4AOut s) :
    List (Fin s.u.G.m) :=
  concreteEdgesWork s.u.G s.o.c_e s.u.R0 (compEdgeToG s.u.G s.u.Z s.u.s₀.M_comp) o4.annIdxs

noncomputable def L131Stage4AOut.wEOw {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : List ℕ :=
  workEOwnerList ⟨s.o.c_e.edges, o4.annIdxs.map Fin.val, s.u.s₀.R.cells.length, s.u.G.m,
    fun i => (s.u.R0.cells.getD i emptyCell).edges,
    s.u.origE.map fun d => (delEdgeToG s.u.G s.u.Z).getD d 0⟩

noncomputable def L131Stage4AOut.eToWork {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : List ℕ :=
  eToWorkFold o4.wEOw s.u.G.m s.u.G.m

noncomputable def L131Stage4AOut.S_work {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : Society :=
  concreteWorkSociety s.u.G o4.vs_work o4.edges_work o4.Ω_work

open Classical in
noncomputable def L131Stage4AOut.R_work {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : Rendition :=
  concreteWorkRend o4.M_work0 o4.f_work o4.f_e_work s.o.Ω_e s.o.c_e s.u.R0
    (compEdgeToG s.u.G s.u.Z s.u.s₀.M_comp) o4.annIdxs o4.cellFace₂ o4.vs_work o4.edges_work

/-- Live heap assertion after Stage 4B, keeping only what Stage 4C and the final header need. -/
noncomputable def l131Stage4BOutAssn (s : L131Stage3BInput) (o4 : L131Stage4AOut s) (pS4A pS4B : ℕ) : Assn :=
  let u := s.u; let o := s.o
  let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
  let h := 6 * u.σ + 21; let F := o.T.map.F
  let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
  let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
  let kAnn := o4.annIdxs.length
  let capR := l131CapR rLen u.G.n u.G.m; let capS := l131CapS u.G.n u.G.m
  let pWD := u.pBuf + 4; let pP2A := u.pBuf + 17
  let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  let capF := 4 * rLen
  let pPrep := pP2A + 33; let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m
  let pGTC := pCTG + oeLen; let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF
  let pT2 := pT1 + capF; let pLab := pT2 + capF; let pIsN := pLab + capF
  let pP3Tr := s.pS3A + 3; let pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  let pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n F
  let pTrBuf := pP3Tr + 12
  let p3B1 := s.pS3B + 4
  let p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
  let p3BE := p3BV + l131RunPhase3SphVSpace u.G.n
  let pNext3B := p3BE + l131RunPhase3SphEmitSpace capR
  let pPEBuf := p3B1 + 29
  let pOmE := pPEBuf + 4; let pGws := pOmE + lenE
  let pOmM := p3BV + 14; let pCeV := pOmM + u.G.n + u.G.n; let pRsph := p3BE + 23
  let p4P2 := pS4A + 4
  let p4Post := p4P2 + l131RunPhase4Peel2Space u.G.n fSph
  let p4V := p4Post + l131RunPhase4PostSpace lenW u.G.n kSph nC
  let pNext4A := p4V + l131RunPhase4VertsSpace u.G.n
  let pPostBuf := p4Post + 15
  let pOmW := pPostBuf + 4; let pOnW := pOmW + lenW
  let pVsW := p4V + 14 + u.G.n; let pVTW := pVsW + u.G.n
  let p4E := pS4B + 4
  let p4Soc := p4E + l131RunPhase4EdgesSpace u.G.m kAnn capS
  let p4Rend := p4Soc + 9
  let pNext4B := p4Rend + l131RunPhase4RendSpace capR
  let pEBuf := p4E + 19
  let pEW := pEBuf + u.G.m; let pETW := pEW + u.G.m
  let pWBOff := pETW + u.G.m + u.G.m + 3
  let pWBDat := pWBOff + (kAnn + 2) + (kAnn + 1)
  let pSwork := pWBDat + u.G.m
  let pRwork := p4Rend + 26
  l131BaseGZAssn u *
  u.d.assn pWD *
  l131TraceScratchAssn pTrBuf u.G.n h *
  Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] *
  Assn.list pP2A u.prepIn.metaWords *
  Assn.list (pP2A + 21) [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F] *
  Assn.list s.pS3A [pP3Tr, pP3P1, pNext3A] *
  Assn.list pP3Tr (l131Phase3TracePtrsA u.G.n h pTrBuf) *
  Assn.list (pP3Tr + 10) [lenE, lenW] *
  Assn.list (pP3P1 + 15) [fSph, o.f_e.1, o.f_ext.1] *
  Assn.list s.pS3B [p3B1, p3BV, p3BE, pNext3B] *
  Assn.list (p3B1 + 15) (l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf) *
  Assn.list (p3BV + 10) [pOmM, pCeV, o.c_e.verts.length, p3BE] *
  Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
  Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
  Assn.list (p4Post + 8) (l131Phase4PostPtrs lenW u.G.n kSph nC pPostBuf) *
  Assn.list (p4V + 10) [pVsW, o4.vs_work.length, pVTW, pNext4A] *
  Assn.list pS4B [p4E, p4Soc, p4Rend, pNext4B] *
  Assn.list (p4E + 8) (l131Phase4WorkEdgesPtrs u.G.m kAnn capS pEBuf) *
  Assn.list (p4E + 18) [o4.edges_work.length] *
  Assn.list (p4Soc + 7) [pSwork, o4.S_work.encode.length] *
  Assn.list (p4Rend + 24) [pRwork, o4.R_work.encode.length] *
  Assn.list pRsph o.R_sph.encode *
  Assn.list pGws (o.Γ_work_sph.map Fin.val) *
  Assn.list pSwork o4.S_work.encode *
  Assn.list pRwork o4.R_work.encode *
  Assn.list pVsW o4.vs_work *
  Assn.list pVTW o4.vToWork *
  Assn.list pEW (o4.edges_work.map Fin.val) *
  Assn.list pETW o4.eToWork *
  Assn.list pOnW o4.onW *
  Assn.list pOmM o.omM

def l131Stage4BSpec (w : ℕ) : Spec L131Stage4BInput where
  pre := fun x args =>
    let s := x.s; let u := s.u; let o := s.o; let o4 := x.o4
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let h := 6 * u.σ + 21; let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    ⌜args = [u.pBuf, s.pS3A, s.pS3B, x.pS4A, x.pS4B] ∧ 1 < 2 ^ w ∧
      u.Z.card = u.zCnt ∧
      (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
      Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
      u.pG + u.G.encode.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
      s.pS3A + l131Stage3ASpace u.G.n h o.T.map.F < 2 ^ w ∧
      s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen < 2 ^ w ∧
      x.pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph < 2 ^ w ∧
      x.pS4B + l131Stage4BSpace u.G.n u.G.m rLen o4.annIdxs.length < 2 ^ w⌝ *
    l131Stage4AOutAssn s o4 x.pS4A *
    Assn.free x.pS4B (l131Stage4BSpace u.G.n u.G.m rLen o4.annIdxs.length)
  post := fun x args ret =>
    let s := x.s; let u := s.u; let o4 := x.o4
    let rLen := u.s₀.R.encode.length
    ⌜args = [u.pBuf, s.pS3A, s.pS3B, x.pS4A, x.pS4B] ∧
      ret = x.pS4B + l131Stage4BSpace u.G.n u.G.m rLen o4.annIdxs.length⌝ *
    l131Stage4BOutAssn s o4 x.pS4A x.pS4B

/-! ## 3. Pure Mathematical Bridges for Stage 4B -/

structure S4B_Math (s : L131Stage3BInput) (o4 : L131Stage4AOut s) : Prop where
  hCeE_lt : ∀ e ∈ s.o.c_e.edges, e < s.u.G.m
  hAnn_fE : ∀ i ∈ o4.annIdxs.map Fin.val, i < s.u.s₀.R.cells.length ∧
    ∀ j ∈ (s.u.R0.cells.getD i emptyCell).edges,
      j < (s.u.origE.map fun d => (delEdgeToG s.u.G s.u.Z).getD d 0).length ∧
      (s.u.origE.map fun d => (delEdgeToG s.u.G s.u.Z).getD d 0).getD j 0 < s.u.G.m
  hWE_eq : workEdgesPref o4.wEOw s.u.G.m = o4.edges_work.map Fin.val
  hETW_len : o4.eToWork.length = s.u.G.m
  hETW_eq : ∀ e ∈ o4.edges_work, o4.eToWork.getD e.1 0 = (o4.edges_work.map Fin.val).idxOf e.1
  hVTW_len : o4.vToWork.length = s.u.G.n
  hVTW_eq : ∀ v ∈ o4.vs_work, o4.vToWork.getD v 0 = o4.vs_work.idxOf v
  hEW_ends : ∀ e ∈ o4.edges_work, (s.u.G.edge e).1 ∈ o4.vs_work ∧ (s.u.G.edge e).2 ∈ o4.vs_work
  hOmW_vs : ∀ v ∈ o4.Ω_work, v < s.u.G.n ∧ v ∈ o4.vs_work
  hSw_len : o4.S_work.encode.length = 2 + 2 * o4.edges_work.length + o4.Ω_work.length + 1
  hSw_le : 2 + 2 * o4.edges_work.length + o4.Ω_work.length + 1 ≤ l131CapS s.u.G.n s.u.G.m
  hMwork_vs : ∀ z : Fin o4.M_work0.F, ∃ v ∈ o4.vs_work, o4.M_work0.lab z = some v ∧ v < s.u.G.n
  hOmE_lt : ∀ v ∈ s.o.Ω_e, v < s.u.G.n
  hCeV_lt : ∀ v ∈ s.o.c_e.verts, v < s.u.G.n
  hAnn_fPV : ∀ i ∈ o4.annIdxs.map Fin.val, i < s.u.s₀.R.cells.length ∧
    (∀ v ∈ (s.u.R0.cells.getD i emptyCell).ports, v < s.u.G.n) ∧
    (∀ v ∈ (s.u.R0.cells.getD i emptyCell).verts, v < s.u.G.n)
  hCF2_len :
    let cf1 := mapFacesPref (cShrunkPref s.u.M₀ s.u.R0.cells s.u.iCore s.u.s₀.R.cells.length)
      (oldToNewTable s.o.T.map.toMap s.o.side₁) s.u.s₀.R.cells.length
    (mapSubFacesFold (s.o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable s.o.M_sph.toMap o4.side₂)
      s.u.s₀.R.cells.length s.o.keptSphIdxs.length).length = s.u.s₀.R.cells.length
  hCF2_lt :
    let cf1 := mapFacesPref (cShrunkPref s.u.M₀ s.u.R0.cells s.u.iCore s.u.s₀.R.cells.length)
      (oldToNewTable s.o.T.map.toMap s.o.side₁) s.u.s₀.R.cells.length
    let cf2 := mapSubFacesFold (s.o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable s.o.M_sph.toMap o4.side₂)
      s.u.s₀.R.cells.length s.o.keptSphIdxs.length
    ∀ i ∈ o4.annIdxs.map Fin.val, cf2.getD i 0 < o4.M_work0.F
  hRwork_eq :
    let cf1 := mapFacesPref (cShrunkPref s.u.M₀ s.u.R0.cells s.u.iCore s.u.s₀.R.cells.length)
      (oldToNewTable s.o.T.map.toMap s.o.side₁) s.u.s₀.R.cells.length
    let cf2 := mapSubFacesFold (s.o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable s.o.M_sph.toMap o4.side₂)
      s.u.s₀.R.cells.length s.o.keptSphIdxs.length
    let fP := fun i => (s.u.R0.cells.getD i emptyCell).ports
    let fV := fun i => (s.u.R0.cells.getD i emptyCell).verts
    let fE := bucketList (workEdgeOwners o4.wEOw s.u.G.m) o4.edges_work.length
    let wr : L131WorkRendInput :=
      ⟨o4.M_work0, o4.f_work.1, o4.f_e_work.1, s.o.Ω_e, s.o.c_e.verts, o4.annIdxs.map Fin.val,
       cf2, o4.vToWork, s.u.s₀.R.cells.length, fP, fV, fE, l131CapR s.u.s₀.R.encode.length s.u.G.n s.u.G.m,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    wr.fullEnc = o4.R_work.encode
  hRwork_le : o4.R_work.encode.length ≤ l131CapR s.u.s₀.R.encode.length s.u.G.n s.u.G.m
  hBuck_start_le :
    start (bucketList (workEdgeOwners o4.wEOw s.u.G.m) o4.edges_work.length) (o4.annIdxs.length + 1) ≤ s.u.G.m
  hEW_len_le : o4.edges_work.length ≤ s.u.G.m
  hCeE_len_le : s.o.c_e.edges.length ≤ s.u.G.m
  hOmW_len_le : o4.Ω_work.length ≤ s.u.G.n
  hMwF_le : o4.M_work0.F ≤ s.o.M_sph.F

end

private lemma mapSubFacesFold_len (idxs cFace otn : List ℕ) (nC k : ℕ) :
    (mapSubFacesFold idxs cFace otn nC k).length = nC := by
  induction k with
  | zero => simp [mapSubFacesFold]
  | succ k ih => simp [mapSubFacesFold, ih]

private lemma eToWorkFold_len (wEOwner : List ℕ) (mG k : ℕ) :
    (eToWorkFold wEOwner mG k).length = mG := by
  induction k with
  | zero => simp [eToWorkFold]
  | succ k ih => simp only [eToWorkFold]; split_ifs <;> simp [ih]

private lemma vToWorkFold_len (inZ wVMark : List ℕ) (nG k : ℕ) :
    (vToWorkFold inZ wVMark nG k).length = nG := by
  induction k with
  | zero => simp [vToWorkFold]
  | succ k ih => simp only [vToWorkFold]; split_ifs <;> simp [ih]

private lemma bucketList_start_le_n (ewOw : List ℕ) (n k : ℕ) :
    start (bucketList ewOw n) k ≤ n := by
  have hsum : ∀ m, start (bucketList ewOw n) m =
      ((List.range n).filter fun x => decide (1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m)).length := by
    intro m
    induction m with
    | zero =>
      change 0 = _
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x _; simp only [decide_eq_true_eq]; wr_omega
    | succ m ih =>
      rw [start_succ, ih]
      unfold bucketList
      have hpart : ∀ l : List ℕ,
          (l.filter fun x => decide (1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m)).length +
          (l.filter fun x => ewOw.getD x 0 == m + 1).length =
          (l.filter fun x => decide (1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m + 1)).length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihl =>
          simp only [List.filter_cons]
          by_cases h1 : 1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m
          · have h2 : (ewOw.getD x 0 == m + 1) = false := beq_false_of_ne (by wr_omega)
            have h3 : 1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m + 1 := by wr_omega
            rw [decide_eq_true h1, h2, decide_eq_true h3]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; wr_omega
          · by_cases h2 : ewOw.getD x 0 = m + 1
            · have h3 : 1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m + 1 := by wr_omega
              rw [decide_eq_false h1, decide_eq_true h3, h2, beq_self_eq_true]
              simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; wr_omega
            · have h2f : (ewOw.getD x 0 == m + 1) = false := beq_false_of_ne h2
              have h3 : ¬ (1 ≤ ewOw.getD x 0 ∧ ewOw.getD x 0 ≤ m + 1) := by wr_omega
              rw [decide_eq_false h1, h2f, decide_eq_false h3]
              simp only [Bool.false_eq_true, ↓reduceIte]; exact ihl
      exact hpart (List.range n)
  rw [hsum k]
  exact le_trans (List.length_filter_le _ _) (by simp)

open Classical in
private lemma rend_work_mem_facts {G : Graph} (M_work0 : NodeMap) (f_work f_e_work : Fin M_work0.F)
    (Ω_e : List ℕ) (c_e : Cell) (R0 : Rendition) (ctg : List ℕ)
    (annIdxs : List (Fin R0.cells.length)) (cellFace₂ : Fin R0.cells.length → Fin M_work0.F)
    (vs_work : List ℕ) (edges_work : List (Fin G.m)) (Ω_work : List ℕ)
    (hvs_lt : ∀ v ∈ vs_work, v < G.n)
    (hMwork_some : ∀ z : Fin M_work0.F, ∃ v < G.n, M_work0.lab z = some v)
    (hR : (concreteWorkRend M_work0 f_work f_e_work Ω_e c_e R0 ctg annIdxs cellFace₂ vs_work edges_work).IsRendition
      (concreteWorkSociety G vs_work edges_work Ω_work)) :
    (∀ e ∈ edges_work, (G.edge e).1 ∈ vs_work ∧ (G.edge e).2 ∈ vs_work) ∧
    (∀ v ∈ Ω_work, v < G.n ∧ v ∈ vs_work) ∧
    (∀ z : Fin M_work0.F, ∃ v ∈ vs_work, M_work0.lab z = some v ∧ v < G.n) ∧
    (∀ v ∈ Ω_e, v ∈ vs_work) ∧
    (∀ v ∈ c_e.verts, v ∈ vs_work) ∧
    (∀ i ∈ annIdxs, (∀ v ∈ R0.cells[i].ports, v ∈ vs_work) ∧ (∀ v ∈ R0.cells[i].verts, v ∈ vs_work)) := by
  let Sw := concreteWorkSociety G vs_work edges_work Ω_work
  let Rw := concreteWorkRend M_work0 f_work f_e_work Ω_e c_e R0 ctg annIdxs cellFace₂ vs_work edges_work
  have hSw_n : Sw.graph.n = vs_work.length := rfl
  have hSw_m : Sw.graph.m = edges_work.length := List.length_map _
  have hCen_ok := hR.2.2.2.2.1 _ (List.getElem_mem (show 0 < Rw.cells.length by simp [Rw, concreteWorkRend]))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
    have hkm : k < Sw.graph.m := hSw_m.symm ▸ hk
    obtain ⟨ci, hci_e, _⟩ := hR.2.2.2.2.2.2.2.2.1 k hkm
    have hcell := hR.2.2.2.2.1 _ (List.getElem_mem ci.2)
    have hends := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem ci.2) k hci_e
    have h1 : (Sw.graph.edge ⟨k, hkm⟩).1 < vs_work.length := hSw_n ▸ hcell.2.2.1 _ hends.2.1
    have h2 : (Sw.graph.edge ⟨k, hkm⟩).2 < vs_work.length := hSw_n ▸ hcell.2.2.1 _ hends.2.2
    simp only [Sw, concreteWorkSociety, Graph.edge, List.getElem_map] at h1 h2
    exact ⟨List.idxOf_lt_length_iff.mp h1, List.idxOf_lt_length_iff.mp h2⟩
  · intro v hv
    obtain ⟨_, x, _, pos, _, _, hglab⟩ := hR.2.2.2.1
    have hvm : vs_work.idxOf v ∈ Sw.sites := List.mem_map_of_mem hv
    rcases List.mem_iff_getElem.mp hvm with ⟨idx, hidx, hget⟩
    have hisN : Rw.map.IsNode (vs_work.idxOf v) := ⟨_, by rw [← hget]; exact hglab ⟨idx, hidx⟩⟩
    have hv_in : v ∈ vs_work := List.idxOf_lt_length_iff.mp (hSw_n ▸ hR.2.2.1 _ hisN)
    exact ⟨hvs_lt v hv_in, hv_in⟩
  · intro z
    obtain ⟨v, hv_lt, hzv⟩ := hMwork_some z
    have hisN : Rw.map.IsNode (vs_work.idxOf v) :=
      ⟨z, by change (M_work0.relabelNodes vs_work.idxOf).lab z = _; simp [NodeMap.relabelNodes, hzv]⟩
    exact ⟨v, List.idxOf_lt_length_iff.mp (hSw_n ▸ hR.2.2.1 _ hisN), hzv, hv_lt⟩
  · intro v hv
    have hv1 : vs_work.idxOf v ∈ (Rw.cells[0]'(by simp [Rw, concreteWorkRend])).ports :=
      List.mem_map_of_mem hv
    exact List.idxOf_lt_length_iff.mp (hSw_n ▸ hCen_ok.2.2.1 _ (hCen_ok.2.1 _ hv1))
  · intro v hv
    have hv1 : vs_work.idxOf v ∈ (Rw.cells[0]'(by simp [Rw, concreteWorkRend])).verts :=
      List.mem_map_of_mem hv
    exact List.idxOf_lt_length_iff.mp (hSw_n ▸ hCen_ok.2.2.1 _ hv1)
  · intro i hi
    rcases List.mem_iff_getElem.mp hi with ⟨t, ht, rfl⟩
    have ht1 : t + 1 < Rw.cells.length := by simp [Rw, concreteWorkRend]; wr_omega
    have hck := hR.2.2.2.2.1 _ (List.getElem_mem ht1)
    constructor
    · intro v hv
      have hv1 : vs_work.idxOf v ∈ Rw.cells[t + 1].ports := by
        simp only [Rw, concreteWorkRend, List.getElem_cons_succ, List.getElem_map]
        exact List.mem_map_of_mem hv
      exact List.idxOf_lt_length_iff.mp (hSw_n ▸ hck.2.2.1 _ (hck.2.1 _ hv1))
    · intro v hv
      have hv1 : vs_work.idxOf v ∈ Rw.cells[t + 1].verts := by
        simp only [Rw, concreteWorkRend, List.getElem_cons_succ, List.getElem_map]
        exact List.mem_map_of_mem hv
      exact List.idxOf_lt_length_iff.mp (hSw_n ▸ hck.2.2.1 _ hv1)

private lemma s4b_rend_ok (s : L131Stage3BInput) (o4 : L131Stage4AOut s) :
    o4.R_work.IsRendition o4.S_work := by
  classical
  let u := s.u; let o := s.o
  let B := candSubwallInterior (by have := u.hσ; wr_omega : 3 ≤ 6 * u.σ + 21) u.W₀ u.a₀
  let B_Z := B.toDeleteVerts u.hdisjZ
  obtain ⟨_, _, edgeToG, hctg_eq, hctg_inj, hctg_edge, hctg_surj, _⟩ :=
    invEdgeTable_compEdgeToG_inv u.hG (by have := u.hσ; wr_omega : 2 ≤ 6 * u.σ + 21) B u.hdisjZ u.hFT.1 u.hFT.2.1
  have hcompEdge_lt : ∀ j : Fin B_Z.compassGraph.m, (compEdgeToG u.G u.Z u.s₀.M_comp).getD j.1 0 < u.G.m :=
    fun j => by rw [← hctg_eq j]; exact (edgeToG j).2
  have hcompEdge_inj : Function.Injective fun j : Fin B_Z.compassGraph.m =>
      (⟨(compEdgeToG u.G u.Z u.s₀.M_comp).getD j.1 0, hcompEdge_lt j⟩ : Fin u.G.m) := by
    intro j₁ j₂ heq; apply hctg_inj; apply Fin.ext
    rw [hctg_eq j₁, hctg_eq j₂]; exact congrArg Fin.val heq
  have hcompEdge_eq : ∀ j : Fin B_Z.compassGraph.m,
      u.G.edge ⟨(compEdgeToG u.G u.Z u.s₀.M_comp).getD j.1 0, hcompEdge_lt j⟩ = B_Z.compassGraph.edge j := by
    intro j
    have hf : (⟨(compEdgeToG u.G u.Z u.s₀.M_comp).getD j.1 0, hcompEdge_lt j⟩ : Fin u.G.m) = edgeToG j :=
      Fin.ext (hctg_eq j).symm
    rw [hf]; exact hctg_edge j
  have hcompEdge_surj : ∀ e : Fin u.G.m, (u.G.edge e).1 ∈ B_Z.compassVerts → (u.G.edge e).2 ∈ B_Z.compassVerts →
      ∃ j : Fin B_Z.compassGraph.m, (compEdgeToG u.G u.Z u.s₀.M_comp).getD j.1 0 = e.1 := by
    intro e h1 h2; obtain ⟨j, hj⟩ := hctg_surj e h1 h2; exact ⟨j, (hctg_eq j).symm.trans (congrArg Fin.val hj)⟩
  have hRcyl_pcomp : ∀ i : Fin u.R_cyl.cells.length, ∀ v ∈ u.R_cyl.cells[i].ports, v ∈ B_Z.compassVerts :=
    fun i v hv => o.hR0_pcomp ⟨i.1, o.hR0_len ▸ i.2⟩ v (o.hR0_ports i ▸ hv)
  obtain ⟨D, _, _, _, _, hDS, hDRw, _, _, _, _, _, _⟩ :=
    buildWallSphereDataConcrete u.hσ B u.hdisjZ o.hR0_len o.hR0_ports o.hR0_verts o.hR0_edges hRcyl_pcomp
      o.hR_cyl o.hOrd o.hCyl o.T o.hT_lab_comp (compEdgeToG u.G u.Z u.s₀.M_comp)
      hcompEdge_lt hcompEdge_inj hcompEdge_eq hcompEdge_surj
      (o.hC_all 2 (by wr_omega) (by have := u.hσ; wr_omega)).1
      (o.hC_all 2 (by wr_omega) (by have := u.hσ; wr_omega)).2.1
      (o.hC_all (u.σ + 5) (by wr_omega) (by dsimp only [u]; wr_omega)).1
      o.hGe o.hAve o.hGw o.hAvw o.hsep_e o.hper_e o.hsep_w o.hCw_in_e
      o.side₁ o.hside₁ o.hf_e_lt o.hf_ext_lt o4.side₂ o4.hside₂ o4.hf_work_lt o4.hf_e_work_lt
  have hDS' : D.S_work = o4.S_work := hDS
  have hDRw' : D.R_work = o4.R_work := hDRw
  rw [← hDS', ← hDRw']; exact D.hR_work

public lemma s4b_math_facts (s : L131Stage3BInput) (o4 : L131Stage4AOut s)
    (hZcard : s.u.Z.card = s.u.zCnt)
    (hZmem : ∀ i : Fin s.u.zCnt, s.u.zList.getD i.1 0 ∈ s.u.Z)
    (hZinj : Function.Injective (fun i : Fin s.u.zCnt => s.u.zList.getD i.1 0)) :
    S4B_Math s o4 := by
  classical
  let u := s.u; let o := s.o
  let ctg := u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0
  have hctg_def : ctg = compEdgeToG u.G u.Z u.s₀.M_comp := rfl
  let fP := fun i => (u.R0.cells.getD i emptyCell).ports
  let fV := fun i => (u.R0.cells.getD i emptyCell).verts
  let fE := fun i => (u.R0.cells.getD i emptyCell).edges
  have hM3 := s3b_math_facts u o hZcard hZmem hZinj
  have hM4 := s4a_math_facts s o4 hZcard hZmem hZinj
  have hR0_len : u.R0.cells.length = u.s₀.R.cells.length := List.length_map _
  obtain ⟨_, hcomp_len, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    l131Stage2_slot0_facts u.hG u.hσ u.W₀ u.a₀ u.hdisjZ u.hFT u.d rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let B := candSubwallInterior (by have := u.hσ; wr_omega : 3 ≤ 6 * u.σ + 21) u.W₀ u.a₀
  let B_Z := B.toDeleteVerts u.hdisjZ
  obtain ⟨_, _, edgeToG, hctg_eq, hctg_inj, _, _, _⟩ :=
    invEdgeTable_compEdgeToG_inv u.hG (by have := u.hσ; wr_omega : 2 ≤ 6 * u.σ + 21) B u.hdisjZ u.hFT.1 u.hFT.2.1
  have hRwork_rend : o4.R_work.IsRendition o4.S_work := s4b_rend_ok s o4
  have hvs_lt : ∀ v ∈ o4.vs_work, v < u.G.n := fun v hv =>
    List.mem_range.mp (List.mem_of_mem_filter hv)
  obtain ⟨hEW_ends, hOmW_vs, hMwork_vs, hOmE_vs, hCeV_vs, hCell_vs⟩ :=
    rend_work_mem_facts o4.M_work0 o4.f_work o4.f_e_work o.Ω_e o.c_e u.R0 ctg
      o4.annIdxs o4.cellFace₂ o4.vs_work o4.edges_work o4.Ω_work hvs_lt hM4.hMwork_some hRwork_rend
  have hSw_m : o4.S_work.graph.m = o4.edges_work.length := List.length_map _
  have hAnn_sub : ∀ i ∈ o4.annIdxs, i ∈ o.keptSphIdxs := fun i hi => (List.mem_filter.mp hi).1
  have hAnn_nd : o4.annIdxs.Nodup := (List.nodup_finRange _).filter _ |>.filter _
  have hEdgeLt : ∀ (i : Fin u.R0.cells.length) (j : ℕ), j ∈ u.R0.cells[i].edges →
      j < B_Z.compassGraph.m := fun i j hj => by
    have hi' : i.1 < u.R_cyl.cells.length := o.hR0_len.symm ▸ i.2
    have hj' : j ∈ u.R_cyl.cells[i.1].edges := (o.hR0_edges ⟨i.1, hi'⟩).symm ▸ hj
    exact (o.hR_cyl.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi') j hj').1
  have hR0_disj : ∀ i j : Fin u.R0.cells.length, i ≠ j → ∀ e ∈ u.R0.cells[i].edges, e ∉ u.R0.cells[j].edges := by
    intro i j hne e he1 he2
    have hi' : i.1 < u.R_cyl.cells.length := o.hR0_len.symm ▸ i.2
    have hj' : j.1 < u.R_cyl.cells.length := o.hR0_len.symm ▸ j.2
    have hi_e : e ∈ u.R_cyl.cells[i.1].edges := (o.hR0_edges ⟨i.1, hi'⟩).symm ▸ he1
    have hj_e : e ∈ u.R_cyl.cells[j.1].edges := (o.hR0_edges ⟨j.1, hj'⟩).symm ▸ he2
    obtain ⟨k, _, hk_u⟩ := o.hR_cyl.2.2.2.2.2.2.2.2.1 e (hEdgeLt i e he1)
    exact hne (Fin.ext (congrArg (Fin.val : Fin u.R_cyl.cells.length → ℕ)
      ((hk_u ⟨i.1, hi'⟩ hi_e).trans (hk_u ⟨j.1, hj'⟩ hj_e).symm)))
  have hctg_inj' : ∀ j₁ j₂, (∃ i ∈ o4.annIdxs, j₁ ∈ u.R0.cells[i].edges) →
      (∃ i ∈ o4.annIdxs, j₂ ∈ u.R0.cells[i].edges) → ctg.getD j₁ 0 = ctg.getD j₂ 0 → j₁ = j₂ := by
    intro j₁ j₂ ⟨i₁, _, hj₁⟩ ⟨i₂, _, hj₂⟩ heq
    have hlt1 := hEdgeLt i₁ j₁ hj₁; have hlt2 := hEdgeLt i₂ j₂ hj₂
    exact congrArg Fin.val (hctg_inj (a₁ := ⟨j₁, hlt1⟩) (a₂ := ⟨j₂, hlt2⟩)
      (Fin.ext (by rw [hctg_eq ⟨j₁, hlt1⟩, hctg_eq ⟨j₂, hlt2⟩]; exact heq)))
  have hce_disj : ∀ e ∈ o.c_e.edges, ∀ i ∈ o4.annIdxs, ∀ j ∈ u.R0.cells[i].edges, ctg.getD j 0 ≠ e := by
    intro e he i hi j hj heq
    have he' := List.mem_filter.mp he
    simp only [decide_eq_true_eq] at he'
    exact he'.2.2.2.2.2.2 i (hAnn_sub i hi) j hj heq
  have hWB := workEdges_bridge u.G o.c_e u.R0 ctg o4.annIdxs hAnn_nd hce_disj hR0_disj hctg_inj'
    fE (fun i => by dsimp only [fE]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
  have hwEOw_eq : o4.wEOw = workEOwnerList ⟨o.c_e.edges, o4.annIdxs.map Fin.val, u.R0.cells.length, u.G.m, fE, ctg⟩ := rfl
  have hWE_eq : workEdgesPref o4.wEOw u.G.m = o4.edges_work.map Fin.val := by
    rw [hwEOw_eq]; exact hWB.2.1
  have hETW_len : o4.eToWork.length = u.G.m := by
    unfold L131Stage4AOut.eToWork; exact eToWorkFold_len _ _ _
  have hETW_eq : ∀ e ∈ o4.edges_work, o4.eToWork.getD e.1 0 = (o4.edges_work.map Fin.val).idxOf e.1 := fun e he => by
    unfold L131Stage4AOut.eToWork
    have h1 := eToWorkFold_getD_eq o4.wEOw u.G.m e.1 (hWE_eq.symm ▸ List.mem_map_of_mem he)
    rwa [hWE_eq] at h1
  let inZ := markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt
  have hVTW_len : o4.vToWork.length = u.G.n := by
    unfold L131Stage4AOut.vToWork; dsimp only; exact vToWorkFold_len _ _ _ _
  have hVTW_eq : ∀ v ∈ o4.vs_work, o4.vToWork.getD v 0 = o4.vs_work.idxOf v := fun v hv => by
    unfold L131Stage4AOut.vToWork; dsimp only
    have h1 := vToWorkFold_getD_eq inZ
      (workVMarkList ⟨nodeMapLabTable o4.M_work0, o.c_e.verts, o4.annIdxs.map Fin.val, u.s₀.R.cells.length, u.G.n, fV⟩)
      u.G.n v (hM4.hVsW_eq.symm ▸ hv)
    rwa [hM4.hVsW_eq] at h1
  let cf1 := mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.s₀.R.cells.length)
    (oldToNewTable o.T.map.toMap o.side₁) u.s₀.R.cells.length
  let cf2 := mapSubFacesFold (o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable o.M_sph.toMap o4.side₂)
    u.s₀.R.cells.length o.keptSphIdxs.length
  have hcf1_eq' : ∀ j ∈ o.keptSphIdxs, cf1.getD j.1 0 = (o.cellFace₁ j).1 := fun j hj => by
    let shrunk : Fin u.R0.cells.length → Fin o.T.map.F := fun i =>
      o.T.shrunkFace (fun _ => false) ⟨i.1, o.hR0_len.symm ▸ i.2⟩
    have hsh_eq : ∀ i : Fin u.R0.cells.length, (shrunk i).1 = diskRefineShrunk u.M₀ u.R0.cells u.iCore i.1 :=
      fun i => o.hT_shr ⟨i.1, o.hR0_len.symm ▸ i.2⟩
    have hsh_in : shrunk j ∈ o.kept₁ := by
      have hfilt := (List.mem_filter.mp hj).2; simp only [beq_iff_eq] at hfilt
      simp only [L131Stage3AOut.kept₁, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, beq_iff_eq]
      exact Or.inl hfilt
    have h1 := mapFacesPref_getD_eq_cellFace1 o.Γ_e' o.side₁ shrunk hsh_eq o.f_e j hsh_in
    dsimp only [cf1]; rw [← hR0_len]; exact h1
  have hcf2_eq : ∀ i ∈ o4.annIdxs, cf2.getD i.1 0 = (o4.cellFace₂ i).1 := by
    intro i hi
    have hi_k : i ∈ o.keptSphIdxs := hAnn_sub i hi
    have hside_i : o4.side₂.getD (o.cellFace₁ i).1 0 = 1 := by
      have := (List.mem_filter.mp hi).2; simpa only [beq_iff_eq] using this
    have hk2 : o.cellFace₁ i ∈ o4.kept₂ := by
      simp only [L131Stage4AOut.kept₂, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, beq_iff_eq]
      exact Or.inl hside_i
    have h2 := mapSubFacesFold_getD_eq_cellFace2 o.keptSphIdxs o4.Γ_ws' o4.side₂ o.cellFace₁ cf1
      hcf1_eq' o4.f_work i hi_k hk2
    dsimp only [cf2]; rw [← hR0_len]; exact h2
  have hRwork_eq :
      let wr : L131WorkRendInput :=
        ⟨o4.M_work0, o4.f_work.1, o4.f_e_work.1, o.Ω_e, o.c_e.verts, o4.annIdxs.map Fin.val,
         cf2, o4.vToWork, u.s₀.R.cells.length, fP, fV,
         bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length,
         l131CapR u.s₀.R.encode.length u.G.n u.G.m,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      wr.fullEnc = o4.R_work.encode := by
    have hEm := emitWorkRend_eq_Rwork_encode o4.M_work0 o4.f_work o4.f_e_work o.Ω_e o.c_e u.R0 ctg
      o4.annIdxs o4.cellFace₂ o4.vs_work o4.edges_work o4.vToWork hVTW_eq
      (fun z => let ⟨v, hv, hzv, _⟩ := hMwork_vs z; ⟨v, hv, hzv⟩)
      hOmE_vs hCeV_vs hCell_vs fP fV (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length) cf2
      (fun i => by dsimp only [fP]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
      (fun i => by dsimp only [fV]; rw [List.getD_eq_getElem _ _ i.2]; rfl)
      (by rw [hwEOw_eq]; exact hWB.2.2.1)
      (fun t ht => by rw [hwEOw_eq]; exact hWB.2.2.2 t ht)
      hcf2_eq
    dsimp only [L131WorkRendInput.fullEnc, L131WorkRendInput.headIn, L131WorkRendInput.tailIn,
      L131WorkRendTailInput.ordEnc]
    have hH_eq :
        (WorkEmitHeadInput.mk o4.M_work0 o4.f_work.1 o4.f_e_work.1 (o4.annIdxs.map Fin.val).length
          o.Ω_e o.c_e.verts (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length 0)
          o4.vToWork 0 0 0 0 0 0 0 (l131CapR u.s₀.R.encode.length u.G.n u.G.m)).headPref =
        (WorkEmitHeadInput.mk o4.M_work0 o4.f_work.1 o4.f_e_work.1 o4.annIdxs.length
          o.Ω_e o.c_e.verts (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length 0)
          o4.vToWork 0 0 0 0 0 0 0 0).headPref := by
      simp only [WorkEmitHeadInput.headPref, WorkEmitHeadInput.centerCell, List.length_map]
    rw [hH_eq]
    have hO_eq : ∀ rem : ℕ,
        (EmitWorkOrdInput.mk (o4.annIdxs.map Fin.val) u.s₀.R.cells.length fP fV
          (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length) cf2 o4.vToWork
          (WorkEmitHeadInput.mk o4.M_work0 o4.f_work.1 o4.f_e_work.1 o4.annIdxs.length
            o.Ω_e o.c_e.verts (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length 0)
            o4.vToWork 0 0 0 0 0 0 0 0).headPref
          rem).encoded (o4.annIdxs.map Fin.val).length =
        (EmitWorkOrdInput.mk (o4.annIdxs.map Fin.val) u.R0.cells.length fP fV
          (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length) cf2 o4.vToWork
          (WorkEmitHeadInput.mk o4.M_work0 o4.f_work.1 o4.f_e_work.1 o4.annIdxs.length
            o.Ω_e o.c_e.verts (bucketList (workEdgeOwners o4.wEOw u.G.m) o4.edges_work.length 0)
            o4.vToWork 0 0 0 0 0 0 0 0).headPref 0).encoded o4.annIdxs.length := fun _ => by
      simp only [EmitWorkOrdInput.encoded, List.length_map]; rfl
    rw [hO_eq]; exact hEm
  have hEW_len_le : o4.edges_work.length ≤ u.G.m :=
    le_trans (List.length_filter_le _ _) (by simp [u])
  have hOmW_len_le : o4.Ω_work.length ≤ u.G.n := by
    have h1 : o4.Ω_work.length ≤ o.Γ_work_sph.length := List.length_filterMap_le _ _
    have h2 : o.Γ_work_sph.length = o.Γ_w.length := List.length_map _
    have h3 := hM3.hGw_le
    wr_omega
  have hSw_len : o4.S_work.encode.length = 2 + 2 * o4.edges_work.length + o4.Ω_work.length + 1 := by
    have hgl := graph_encode_length o4.S_work.graph
    rw [Society.encode, List.length_append, hgl, hSw_m]
    simp only [encList, List.length_cons, L131Stage4AOut.S_work, concreteWorkSociety, List.length_map]
    wr_omega
  have hRwork_le : o4.R_work.encode.length ≤ l131CapR u.s₀.R.encode.length u.G.n u.G.m := by
    have hF_le : o4.M_work0.F ≤ 4 * u.s₀.R.encode.length :=
      le_trans hM4.hMwF_le (le_trans hM3.hMsF_le_F hM3.hF_le_capF)
    have hOmE_le : o.Ω_e.length ≤ u.G.n := by rw [hM3.hOmL]; exact hM3.hGe_le
    have hdisj_w : ∀ t₁ t₂ (h1 : t₁ < o4.annIdxs.length) (h2 : t₂ < o4.annIdxs.length), t₁ ≠ t₂ →
        ∀ k : Fin o4.edges_work.length,
          (∃ j ∈ u.R0.cells[o4.annIdxs[t₁]'h1].edges, ctg.getD j 0 = (o4.edges_work[k]).1) →
          ¬ (∃ j ∈ u.R0.cells[o4.annIdxs[t₂]'h2].edges, ctg.getD j 0 = (o4.edges_work[k]).1) := by
      intro t₁ t₂ h1 h2 hne k ⟨j₁, hj₁, heq1⟩ ⟨j₂, hj₂, heq2⟩
      have hj_eq := hctg_inj' j₁ j₂ ⟨_, List.getElem_mem h1, hj₁⟩ ⟨_, List.getElem_mem h2, hj₂⟩ (heq1.trans heq2.symm)
      subst hj_eq
      have hi_ne : o4.annIdxs[t₁]'h1 ≠ o4.annIdxs[t₂]'h2 := fun h =>
        hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hAnn_nd (a₁ := ⟨t₁, h1⟩) (a₂ := ⟨t₂, h2⟩) h))
      exact hR0_disj _ _ hi_ne j₁ hj₁ hj₂
    simpa only [L131Stage4AOut.R_work, L131Stage2Input.R0, l131CapR, hctg_def] using
      Rwork_encode_length_le o4.M_work0 o4.f_work o4.f_e_work o.Ω_e o.c_e u.s₀.R u.origV ctg
        o4.annIdxs o4.cellFace₂ o4.vs_work o4.edges_work hAnn_nd hF_le hOmE_le hM4.hCeV_le hEW_len_le hdisj_w
  refine ⟨fun e he => List.mem_range.mp (List.mem_of_mem_filter he), ?_, hWE_eq, hETW_len, hETW_eq,
    hVTW_len, hVTW_eq, hEW_ends, hOmW_vs, hSw_len,
    by dsimp only [u] at hEW_len_le hOmW_len_le; dsimp only [l131CapS]; wr_omega,
    hMwork_vs, fun v hv => hvs_lt v (hOmE_vs v hv), hM4.hCeV_lt, ?_,
    mapSubFacesFold_len _ _ _ _ _, ?_, hRwork_eq, hRwork_le,
    le_trans (bucketList_start_le_n _ _ _) hEW_len_le, hEW_len_le,
    le_trans (List.length_filter_le _ _) (by simp), hOmW_len_le, hM4.hMwF_le⟩
  · intro i hi
    rcases List.mem_map.mp hi with ⟨i', hi', rfl⟩
    refine ⟨hR0_len ▸ i'.2, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ i'.2] at hj
    have hj' := hEdgeLt i' j hj
    have hcl : ctg.length = B_Z.compassGraph.m := by
      dsimp only [ctg, B_Z, B]; rw [← hcomp_len]; exact List.length_map _
    refine ⟨hcl.symm ▸ hj', ?_⟩
    change ctg.getD j 0 < u.G.m
    rw [hctg_def, ← hctg_eq ⟨j, hj'⟩]; exact (edgeToG ⟨j, hj'⟩).2
  · intro i hi
    rcases List.mem_map.mp hi with ⟨i', hi', rfl⟩
    have hcv := hCell_vs i' hi'
    refine ⟨hR0_len ▸ i'.2, fun v hv => ?_, fun v hv => ?_⟩
    · rw [List.getD_eq_getElem _ _ i'.2] at hv; exact hvs_lt v (hcv.1 v hv)
    · rw [List.getD_eq_getElem _ _ i'.2] at hv; exact hvs_lt v (hcv.2 v hv)
  · dsimp only; intro i hi
    rcases List.mem_map.mp hi with ⟨i', hi', rfl⟩
    rw [hcf2_eq i' hi']; exact (o4.cellFace₂ i').2

end MinorDecomp.Wall
