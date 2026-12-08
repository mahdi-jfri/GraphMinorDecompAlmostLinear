module

public import MinorDecomp.Wall.Lemma131RunPhase3A
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-3B Glue Coordinators (`R_sph` Vertices and Encoding) for Lemma 13.1

Composes `l131Phase3SphVerts` and `l131Phase3SphEmit` from `Lemma131Phase3Sph` for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `l131FillSphV`, `l131FillSphMC`, `l131FillSphOrd`: populate the vertex-collection and
  sphere-emission descriptor blocks from the Phase-2 / Phase-3A output tables.
- `l131RunPhase3SphVE`: runs `l131Phase3SphVerts` and `l131Phase3SphEmit`, producing `omMark`,
  `c_e.verts`, and the verbatim encoded sphere rendition `R_sph.encode`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_r3b (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma r3b_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

@[expose] public section

/-- Fill the 10-word `L131SphVertsInput.argWords` array `[nG, pInZ, pOmE, lenE, pSLab, fSph, pKept,
kSph, pVO, pVD]` at `pV`. -/
wram_def l131FillSphV (pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV) {
  a := mem[pMeta + 1]; mem[pV + 0] := a
  a := mem[pP2Ptr + 0]; mem[pV + 1] := a
  a := mem[p3B1 + 16]; mem[pV + 2] := a
  a := mem[pP3Tr + 10]; mem[pV + 3] := a
  a := mem[pP3P1 + 13]; mem[pV + 4] := a
  a := mem[pP3P1 + 15]; mem[pV + 5] := a
  a := mem[p3B1 + 18]; mem[pV + 6] := a
  a := mem[p3B1 + 27]; mem[pV + 7] := a
  a := mem[pRef12 + 3]; mem[pV + 8] := a
  a := mem[pRef12 + 4]; mem[pV + 9] := a
  return 0
}

def l131FillSphVSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
          ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (metaW, ptrW, refW, outL, outB1, outF1, pePtrs, res3B,
      pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV) args =>
    ⌜args = [pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV] ∧
      metaW.length = 11 ∧ ptrW.length = 10 ∧ refW.length = 12 ∧
      outL.length = 2 ∧ outB1.length = 10 ∧ outF1.length = 3 ∧
      pePtrs.length = 12 ∧ res3B.length = 2 ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧
      pP3Tr + 12 < 2 ^ w ∧ pP3P1 + 18 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ pV + 10 < 2 ^ w⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B * Assn.free pV 10
  post := fun (metaW, ptrW, refW, outL, outB1, outF1, pePtrs, res3B,
      pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV) args ret =>
    ⌜args = [pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV] ∧ ret = 0⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.list pV [metaW.getD 1 0, ptrW.getD 0 0, pePtrs.getD 1 0, outL.getD 0 0, outB1.getD 8 0,
      outF1.getD 0 0, pePtrs.getD 3 0, res3B.getD 0 0, refW.getD 3 0, refW.getD 4 0]

/-- Fill `pM5s = [pST0, pST1, pST2, pSLab, fSph]` (5 words) and
`pC7 = [pOmE, lenE, pCeV, ceVLen, pCeE, ceELen, fE]` (7 words). -/
wram_def l131FillSphMC (pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7) {
  a := mem[pP3P1 + 10]; mem[pM5s + 0] := a
  a := mem[pP3P1 + 11]; mem[pM5s + 1] := a
  a := mem[pP3P1 + 12]; mem[pM5s + 2] := a
  a := mem[pP3P1 + 13]; mem[pM5s + 3] := a
  a := mem[pP3P1 + 15]; mem[pM5s + 4] := a
  a := mem[p3B1 + 16]; mem[pC7 + 0] := a
  a := mem[pP3Tr + 10]; mem[pC7 + 1] := a
  a := mem[pVOut + 1]; mem[pC7 + 2] := a
  a := mem[pVOut + 2]; mem[pC7 + 3] := a
  a := mem[p3B1 + 25]; mem[pC7 + 4] := a
  a := mem[p3B1 + 28]; mem[pC7 + 5] := a
  a := mem[pP3P1 + 16]; mem[pC7 + 6] := a
  return 0
}

def l131FillSphMCSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (outL, outB1, outF1, pePtrs, res3B, vOut, pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7) args =>
    ⌜args = [pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7] ∧
      outL.length = 2 ∧ outB1.length = 10 ∧ outF1.length = 3 ∧
      pePtrs.length = 12 ∧ res3B.length = 2 ∧ vOut.length = 4 ∧
      pP3Tr + 12 < 2 ^ w ∧ pP3P1 + 18 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ pVOut + 4 < 2 ^ w ∧
      pM5s + 5 < 2 ^ w ∧ pC7 + 7 < 2 ^ w⌝ *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B * Assn.list pVOut vOut *
    Assn.free pM5s 5 * Assn.free pC7 7
  post := fun (outL, outB1, outF1, pePtrs, res3B, vOut, pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7) args ret =>
    ⌜args = [pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7] ∧ ret = 0⌝ *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B * Assn.list pVOut vOut *
    Assn.list pM5s [outB1.getD 5 0, outB1.getD 6 0, outB1.getD 7 0, outB1.getD 8 0, outF1.getD 0 0] *
    Assn.list pC7 [pePtrs.getD 1 0, outL.getD 0 0, vOut.getD 1 0, vOut.getD 2 0,
      pePtrs.getD 10 0, res3B.getD 1 0, outF1.getD 1 0]

/-- Fill `pOrd9 = [pKept, kSph, pPO, pPD, pVO, pVD, pBOff, pBDat, pCF1]` (9 words). -/
wram_def l131FillSphOrd (pRef12, p3B1, pOrd9) {
  a := mem[p3B1 + 18]; mem[pOrd9 + 0] := a
  a := mem[p3B1 + 27]; mem[pOrd9 + 1] := a
  a := mem[pRef12 + 1]; mem[pOrd9 + 2] := a
  a := mem[pRef12 + 2]; mem[pOrd9 + 3] := a
  a := mem[pRef12 + 3]; mem[pOrd9 + 4] := a
  a := mem[pRef12 + 4]; mem[pOrd9 + 5] := a
  a := mem[p3B1 + 22]; mem[pOrd9 + 6] := a
  a := mem[p3B1 + 24]; mem[pOrd9 + 7] := a
  a := mem[p3B1 + 19]; mem[pOrd9 + 8] := a
  return 0
}

def l131FillSphOrdSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (refW, pePtrs, res3B, pRef12, p3B1, pOrd9) args =>
    ⌜args = [pRef12, p3B1, pOrd9] ∧
      refW.length = 12 ∧ pePtrs.length = 12 ∧ res3B.length = 2 ∧
      pRef12 + 12 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ pOrd9 + 9 < 2 ^ w⌝ *
    Assn.list pRef12 refW * Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.free pOrd9 9
  post := fun (refW, pePtrs, res3B, pRef12, p3B1, pOrd9) args ret =>
    ⌜args = [pRef12, p3B1, pOrd9] ∧ ret = 0⌝ *
    Assn.list pRef12 refW * Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.list pOrd9 [pePtrs.getD 3 0, res3B.getD 0 0, refW.getD 1 0, refW.getD 2 0,
      refW.getD 3 0, refW.getD 4 0, pePtrs.getD 7 0, pePtrs.getD 9 0, pePtrs.getD 4 0]

def l131RunPhase3SphVSpace (nG : ℕ) : ℕ :=
  14 + 3 * nG

/-- Execute Phase 3B-Verts (`l131FillSphV` + `l131Phase3SphVerts`) inside `pBuf`, writing
`[pOmM, pCeV, ceVLen, pNext]` to `pBuf + 10 .. pBuf + 13` and returning `pNext`. -/
wram_def l131RunPhase3SphV (fillVP sphVertsP : ℕ)
    (pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pBuf) {
  pV := pBuf; pVOut := pBuf + 10; pVBuf := pBuf + 14
  tmp := fillVP(pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV)
  pNext := sphVertsP(pV, pVBuf, pVOut)
  return pNext
}

def l131RunPhase3SphEmitSpace (capRsph : ℕ) : ℕ :=
  23 + capRsph

/-- Execute Phase 3B-Emit (`l131FillSphMC` + `l131FillSphOrd` + `l131Phase3SphEmit`) inside `pBuf`,
writing `[pRsph, lenRsph]` to `pBuf + 21 .. pBuf + 22` and returning `pRsph + capRsph`. -/
wram_def l131RunPhase3SphEmit (fillMCP fillOrdP sphEmitP : ℕ)
    (pRef12, pP3Tr, pP3P1, p3B1, pVOut, capRsph, pBuf) {
  pM5s := pBuf; pC7 := pBuf + 5; pOrd9 := pBuf + 12; pOut3B := pBuf + 21; pRsph := pBuf + 23
  tmp := fillMCP(pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7)
  tmp := fillOrdP(pRef12, p3B1, pOrd9)
  lenR := sphEmitP(pM5s, pC7, pOrd9, pRsph)
  mem[pOut3B + 0] := pRsph; mem[pOut3B + 1] := lenR
  pNext := pRsph + capRsph
  return pNext
}

/-- Bundled descriptor tables read by `l131RunPhase3SphV`. -/
def l131SphVDescAssn (pMeta pP2Ptr pRef12 pP3Tr pP3P1 p3B1 : ℕ)
    (metaW ptrW refW outL outB1 outF1 pePtrs res3B : List ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
  Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 * Assn.list (pP3P1 + 15) outF1 *
  Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B

/-- Bundled descriptor tables read by `l131RunPhase3SphEmit`. -/
def l131SphEmitDescAssn (pRef12 pP3Tr pP3P1 p3B1 pVOut : ℕ)
    (refW outL outB1 outF1 pePtrs res3B vOut : List ℕ) : Assn :=
  Assn.list pRef12 refW * Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 *
  Assn.list (pP3P1 + 15) outF1 * Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
  Assn.list pVOut vOut

/-- Bundled read-only arrays for `l131RunPhase3SphV`. -/
def l131SphVertsReadAssn (inZ omE sLab idxs : List ℕ) (nC : ℕ) (fV : ℕ → List ℕ)
    (pInZ pOm pSLab pKept pVO pVD : ℕ) : Assn :=
  Assn.list pInZ inZ * Assn.list pOm omE * Assn.list pSLab sLab *
  Assn.list pKept idxs * Assn.adj pVO pVD nC fV

/-- Bundled read-only arrays for `l131RunPhase3SphEmit`. -/
def l131SphEmitReadAssn (s : L131SphEmitInput) : Assn :=
  Assn.list s.pST0 (mapT0Table s.M_sph.toMap) * Assn.list s.pST1 (mapT1Table s.M_sph.toMap) *
  Assn.list s.pST2 (mapT2Table s.M_sph.toMap) * Assn.list s.pSLab (nodeMapLabTable s.M_sph) *
  Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
  Assn.list s.pKept s.idxs * Assn.adj s.pPO s.pPD s.nC s.fP *
  Assn.adj s.pVO s.pVD s.nC s.fV * Assn.adj s.pBO s.pBD s.idxs.length s.fE *
  Assn.list s.pCF1 s.cellFace

structure L131RunPhase3SphVInput where
  sv : L131SphVertsInput
  (pMeta pP2Ptr pRef12 pP3Tr pP3P1 p3B1 pBuf : ℕ)
  (metaW ptrW refW outL outB1 outF1 pePtrs res3B : List ℕ)

def L131RunPhase3SphVInput.ArgsMatch (u : L131RunPhase3SphVInput) : Prop :=
  [u.metaW.getD 1 0, u.ptrW.getD 0 0, u.pePtrs.getD 1 0, u.outL.getD 0 0, u.outB1.getD 8 0,
   u.outF1.getD 0 0, u.pePtrs.getD 3 0, u.res3B.getD 0 0, u.refW.getD 3 0, u.refW.getD 4 0] = u.sv.argWords

def l131RunPhase3SphVSpec (w : ℕ) : Spec L131RunPhase3SphVInput where
  pre := fun u args =>
    let s := u.sv; let nG := s.inZ.length
    ⌜args = [u.pMeta, u.pP2Ptr, u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, u.pBuf] ∧ 1 < 2 ^ w ∧
      u.metaW.length = 11 ∧ u.ptrW.length = 10 ∧ u.refW.length = 12 ∧
      u.outL.length = 2 ∧ u.outB1.length = 10 ∧ u.outF1.length = 3 ∧
      u.pePtrs.length = 12 ∧ u.res3B.length = 2 ∧ u.ArgsMatch ∧
      (∀ v ∈ s.omE, v < nG) ∧ (∀ v ∈ s.sLab, v < nG) ∧
      (∀ i ∈ s.kept, i < s.nC ∧ ∀ v ∈ s.fV i, v < nG) ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pP2Ptr + 10 < 2 ^ w ∧ u.pRef12 + 12 < 2 ^ w ∧
      u.pP3Tr + 12 < 2 ^ w ∧ u.pP3P1 + 18 < 2 ^ w ∧ u.p3B1 + 29 < 2 ^ w ∧
      u.pBuf + l131RunPhase3SphVSpace nG < 2 ^ w ∧
      s.pInZ + nG < 2 ^ w ∧ s.pOmE + s.omE.length < 2 ^ w ∧ s.pSLab + s.sLab.length < 2 ^ w ∧
      s.pKept + s.kept.length < 2 ^ w ∧ s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w⌝ *
    l131SphVDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pP3Tr u.pP3P1 u.p3B1
      u.metaW u.ptrW u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B *
    l131SphVertsReadAssn s.inZ s.omE s.sLab s.kept s.nC s.fV s.pInZ s.pOmE s.pSLab s.pKept s.pVO s.pVD *
    Assn.free u.pBuf (l131RunPhase3SphVSpace nG)
  post := fun u args ret =>
    let s := u.sv; let nG := s.inZ.length
    let mv : SphereMarkVertsInput := ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩
    let omM := sphereOmMark mv
    let ceV := centerVertsPref s.inZ omM (sphereVMark mv) nG
    let pOmM := u.pBuf + 14; let pCeV := pOmM + nG + nG; let pNext := u.pBuf + l131RunPhase3SphVSpace nG
    ⌜args = [u.pMeta, u.pP2Ptr, u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, u.pBuf] ∧ ret = pNext⌝ *
    l131SphVDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pP3Tr u.pP3P1 u.p3B1
      u.metaW u.ptrW u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B *
    l131SphVertsReadAssn s.inZ s.omE s.sLab s.kept s.nC s.fV s.pInZ s.pOmE s.pSLab s.pKept s.pVO s.pVD *
    Assn.list (u.pBuf + 10) [pOmM, pCeV, ceV.length, pNext] *
    Assn.list pOmM omM * Assn.list pCeV ceV

def l131RunPhase3SphVCost (lenE fSph kSph totV nG : ℕ) : ℕ :=
  l131Phase3SphVertsCost lenE fSph kSph totV nG + 420

structure L131RunPhase3SphEmitInput where
  se : L131SphEmitInput
  (pRef12 pP3Tr pP3P1 p3B1 pVOut pBuf : ℕ)
  (refW outL outB1 outF1 pePtrs res3B vOut : List ℕ)

def L131RunPhase3SphEmitInput.ArgsMatch (u : L131RunPhase3SphEmitInput) : Prop :=
  let s := u.se; let k := s.idxs.length
  [u.outB1.getD 5 0, u.outB1.getD 6 0, u.outB1.getD 7 0, u.outB1.getD 8 0, u.outF1.getD 0 0] =
    [s.pST0, s.pST1, s.pST2, s.pSLab, s.M_sph.F] ∧
  [u.pePtrs.getD 1 0, u.outL.getD 0 0, u.vOut.getD 1 0, u.vOut.getD 2 0,
   u.pePtrs.getD 10 0, u.res3B.getD 1 0, u.outF1.getD 1 0] =
    [s.pOm, s.c_e.ports.length, s.pCV, s.c_e.verts.length, s.pCE, s.c_e.edges.length, s.c_e.face] ∧
  [u.pePtrs.getD 3 0, u.res3B.getD 0 0, u.refW.getD 1 0, u.refW.getD 2 0,
   u.refW.getD 3 0, u.refW.getD 4 0, u.pePtrs.getD 7 0, u.pePtrs.getD 9 0, u.pePtrs.getD 4 0] =
    [s.pKept, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pBO, s.pBD, s.pCF1]

def l131RunPhase3SphEmitSpec (w : ℕ) : Spec L131RunPhase3SphEmitInput where
  pre := fun u args =>
    let s := u.se; let k := s.idxs.length
    ⌜args = [u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, u.pVOut, s.capR, u.pBuf] ∧
      u.refW.length = 12 ∧ u.outL.length = 2 ∧ u.outB1.length = 10 ∧ u.outF1.length = 3 ∧
      u.pePtrs.length = 12 ∧ u.res3B.length = 2 ∧ u.vOut.length = 4 ∧ u.ArgsMatch ∧
      (∀ z : Fin s.M_sph.F, ∃ v, s.M_sph.lab z = some v ∧ v + 1 < 2 ^ w) ∧
      k + 1 < 2 ^ w ∧ s.c_e.face < 2 ^ w ∧ s.cellFace.length = s.nC ∧ (∀ i ∈ s.idxs, i < s.nC) ∧
      s.fullEnc.length ≤ s.capR ∧
      u.pRef12 + 12 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧ u.pP3P1 + 18 < 2 ^ w ∧
      u.p3B1 + 29 < 2 ^ w ∧ u.pVOut + 4 < 2 ^ w ∧
      u.pBuf + l131RunPhase3SphEmitSpace s.capR < 2 ^ w ∧
      s.pST0 + s.M_sph.F < 2 ^ w ∧ s.pST1 + s.M_sph.F < 2 ^ w ∧
      s.pST2 + s.M_sph.F < 2 ^ w ∧ s.pSLab + s.M_sph.F < 2 ^ w ∧
      s.pOm + s.c_e.ports.length < 2 ^ w ∧ s.pCV + s.c_e.verts.length < 2 ^ w ∧
      s.pCE + s.c_e.edges.length < 2 ^ w ∧ s.pKept + k < 2 ^ w ∧
      s.pPO + s.nC + 1 < 2 ^ w ∧ s.pPD + start s.fP s.nC < 2 ^ w ∧
      s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w ∧
      s.pBO + k + 1 < 2 ^ w ∧ s.pBD + start s.fE k < 2 ^ w ∧ s.pCF1 + s.nC < 2 ^ w⌝ *
    l131SphEmitDescAssn u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.pVOut
      u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B u.vOut *
    l131SphEmitReadAssn s *
    Assn.free u.pBuf (l131RunPhase3SphEmitSpace s.capR)
  post := fun u args ret =>
    let s := u.se; let pRsph := u.pBuf + 23
    ⌜args = [u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, u.pVOut, s.capR, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase3SphEmitSpace s.capR⌝ *
    l131SphEmitDescAssn u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.pVOut
      u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B u.vOut *
    l131SphEmitReadAssn s *
    Assn.list (u.pBuf + 21) [pRsph, s.fullEnc.length] *
    Assn.list pRsph s.fullEnc

def l131RunPhase3SphEmitCost (capR kSph : ℕ) : ℕ :=
  l131Phase3SphEmitCost capR kSph + 720

end

public theorem l131FillSphV_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillSphV) :
    Meets w p f ((l131FillSphVSpec w).withCost fun _ _ => 260) := by
  sep_enter ⟨metaW, ptrW, refW, outL, outB1, outF1, pePtrs, res3B,
      pMeta, pP2Ptr, pRef12, pP3Tr, pP3P1, p3B1, pV⟩ with
    hmL hpL hrL holL hobL hofL hpeL hresL hpM hpP hpR hpTr hpP1 hp3B hpV
  rcases metaW with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hmL; done)
  rcases ptrW with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨q9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpL; done)
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL; done)
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases outB1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hobL; done)
  rcases outF1 with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩
  all_goals try (simp at hofL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases res3B with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  all_goals try (simp at hresL; done)
  sep_apply (show Assn.free pV 10 =
      Assn.list pV (List.replicate 5 0) * Assn.list (pV + 5) (List.replicate 5 0) by
    have := free_split_r3b pV 5 5; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pV [m1, q0, e1, l0, b8] * Assn.list (pV + 5) [f0, e3, s0, r3, r4] =
      Assn.list pV [m1, q0, e1, l0, b8, f0, e3, s0, r3, r4] by
    rw [show pV + 5 = pV + ([m1, q0, e1, l0, b8] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131FillSphMC_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillSphMC) :
    Meets w p f ((l131FillSphMCSpec w).withCost fun _ _ => 280) := by
  sep_enter ⟨outL, outB1, outF1, pePtrs, res3B, vOut, pP3Tr, pP3P1, p3B1, pVOut, pM5s, pC7⟩ with
    holL hobL hofL hpeL hresL hvoL hpTr hpP1 hp3B hpVO hpM5 hpC7
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases outB1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hobL; done)
  rcases outF1 with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩
  all_goals try (simp at hofL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases res3B with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  all_goals try (simp at hresL; done)
  rcases vOut with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvoL; done)
  sep_apply (show Assn.free pM5s 5 = Assn.list pM5s (List.replicate 5 0) from rfl)
  sep_apply (show Assn.free pC7 7 =
      Assn.list pC7 (List.replicate 4 0) * Assn.list (pC7 + 4) (List.replicate 3 0) by
    have := free_split_r3b pC7 4 3; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pC7 [e1, l0, v1, v2] * Assn.list (pC7 + 4) [e10, s1, f1] =
      Assn.list pC7 [e1, l0, v1, v2, e10, s1, f1] by
    rw [show pC7 + 4 = pC7 + ([e1, l0, v1, v2] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131FillSphOrd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillSphOrd) :
    Meets w p f ((l131FillSphOrdSpec w).withCost fun _ _ => 240) := by
  sep_enter ⟨refW, pePtrs, res3B, pRef12, p3B1, pOrd9⟩ with hrL hpeL hresL hpR hp3B hpO
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases res3B with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  all_goals try (simp at hresL; done)
  sep_apply (show Assn.free pOrd9 9 =
      Assn.list pOrd9 (List.replicate 5 0) * Assn.list (pOrd9 + 5) (List.replicate 4 0) by
    have := free_split_r3b pOrd9 5 4; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pOrd9 [e3, s0, r1, r2, r3] * Assn.list (pOrd9 + 5) [r4, e7, e9, e4] =
      Assn.list pOrd9 [e3, s0, r1, r2, r3, r4, e7, e9, e4] by
    rw [show pOrd9 + 5 = pOrd9 + ([e3, s0, r1, r2, r3] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase3SphV_meets {w : ℕ} {p : Program} {f fillVP sphVertsP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase3SphV fillVP sphVertsP))
    (hFV : Meets w p fillVP ((l131FillSphVSpec w).withCost fun _ _ => 260))
    (hSV : Meets w p sphVertsP ((l131Phase3SphVertsSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase3SphVertsCost s.omE.length s.sLab.length s.kept.length
        (s.kept.map fun i => (s.fV i).length).sum s.inZ.length)) :
    Meets w p f ((l131RunPhase3SphVSpec w).withCost fun u _ =>
      l131RunPhase3SphVCost u.sv.omE.length u.sv.sLab.length u.sv.kept.length
        (u.sv.kept.map fun i => (u.sv.fV i).length).sum u.sv.inZ.length) := by
  sep_enter u with hw1 hmL hpL hrL holL hobL hofL hpeL hresL hMatch homE hslab hidxV
    hpM hpP hpR hpTr hpP1 hp3B hpBuf hpInZ hpOm hpSLab hpKept hpVO hpVD
  apply r3b_hide_post; intro Q' hQ'
  wr_set s := u.sv; wr_set nG := s.inZ.length
  wr_set pV := u.pBuf; wr_set pVOut := u.pBuf + 10; wr_set pVBuf := u.pBuf + 14
  have hpV_lt : pV + 10 < 2 ^ w := by dsimp only [pV, l131RunPhase3SphVSpace] at hpBuf ⊢; wr_omega
  have hpVO_lt : pVOut + 4 < 2 ^ w := by dsimp only [pVOut, l131RunPhase3SphVSpace] at hpBuf ⊢; wr_omega
  have hpVBuf_lt : pVBuf + 3 * nG < 2 ^ w := by dsimp only [pVBuf, l131RunPhase3SphVSpace] at hpBuf ⊢; wr_omega
  have hBnds := And.intro hw1 (And.intro hpM (And.intro hpP (And.intro hpR (And.intro hpTr
    (And.intro hpP1 (And.intro hp3B (And.intro hpBuf (And.intro hpInZ (And.intro hpOm
      (And.intro hpSLab (And.intro hpKept (And.intro hpVO (And.intro hpVD
        (And.intro hpV_lt (And.intro hpVO_lt hpVBuf_lt)))))))))))))))
  clear hw1 hpM hpP hpR hpTr hpP1 hp3B hpBuf hpInZ hpOm hpSLab hpKept hpVO hpVD hpV_lt hpVO_lt hpVBuf_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase3SphVSpace nG) =
      Assn.free pV 10 * Assn.free pVOut 4 * Assn.free pVBuf (3 * nG) by
    rw [show l131RunPhase3SphVSpace nG = 10 + (4 + 3 * nG) by dsimp only [l131RunPhase3SphVSpace]; wr_omega]
    simp only [free_split_r3b, mul_assoc]
    have h1 : u.pBuf + 10 + 4 = pVBuf := by wr_omega
    simp only [h1]; rfl)
  sep_step; sep_step; sep_step
  sep_apply (show l131SphVDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pP3Tr u.pP3P1 u.p3B1
        u.metaW u.ptrW u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B =
      Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pRef12 u.refW *
      Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 *
      Assn.list (u.pP3P1 + 15) u.outF1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.p3B1 + 27) u.res3B from rfl)
  sep_step from (u.metaW, u.ptrW, u.refW, u.outL, u.outB1, u.outF1, u.pePtrs, u.res3B,
    u.pMeta, u.pP2Ptr, u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, pV)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pRef12 u.refW *
      Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 *
      Assn.list (u.pP3P1 + 15) u.outF1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.p3B1 + 27) u.res3B =
      l131SphVDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pP3Tr u.pP3P1 u.p3B1
        u.metaW u.ptrW u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B from rfl)
  sep_apply (show Assn.list pV [u.metaW.getD 1 0, u.ptrW.getD 0 0, u.pePtrs.getD 1 0, u.outL.getD 0 0,
      u.outB1.getD 8 0, u.outF1.getD 0 0, u.pePtrs.getD 3 0, u.res3B.getD 0 0, u.refW.getD 3 0, u.refW.getD 4 0] =
      Assn.list pV s.argWords by rw [hMatch])
  sep_apply (show l131SphVertsReadAssn s.inZ s.omE s.sLab s.kept s.nC s.fV
        s.pInZ s.pOmE s.pSLab s.pKept s.pVO s.pVD =
      Assn.list s.pInZ s.inZ * Assn.list s.pOmE s.omE * Assn.list s.pSLab s.sLab *
      Assn.list s.pKept s.kept * Assn.adj s.pVO s.pVD s.nC s.fV from rfl)
  sep_step from (s, pV, pVBuf, pVOut)
  (try subst pNext)
  sep_apply (show Assn.list s.pInZ s.inZ * Assn.list s.pOmE s.omE * Assn.list s.pSLab s.sLab *
      Assn.list s.pKept s.kept * Assn.adj s.pVO s.pVD s.nC s.fV =
      l131SphVertsReadAssn s.inZ s.omE s.sLab s.kept s.nC s.fV
        s.pInZ s.pOmE s.pSLab s.pKept s.pVO s.pVD from rfl)
  have hEnd : pVBuf + 3 * nG = u.pBuf + l131RunPhase3SphVSpace nG := by
    dsimp only [pVBuf, l131RunPhase3SphVSpace]; wr_omega
  sep_apply (show Assn.list pVOut [pVBuf, pVBuf + nG + nG,
      (centerVertsPref s.inZ (sphereOmMark ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩)
        (sphereVMark ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩) nG).length, pVBuf + 3 * nG] =
      Assn.list pVOut [pVBuf, pVBuf + nG + nG,
        (centerVertsPref s.inZ (sphereOmMark ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩)
          (sphereVMark ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩) nG).length, u.pBuf + l131RunPhase3SphVSpace nG] by
    rw [hEnd])
  have hcost : l131RunPhase3SphVCost s.omE.length s.sLab.length s.kept.length
        (s.kept.map fun i => (s.fV i).length).sum nG ≥
      260 + l131Phase3SphVertsCost s.omE.length s.sLab.length s.kept.length
        (s.kept.map fun i => (s.fV i).length).sum nG + 120 := by
    dsimp only [l131RunPhase3SphVCost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase3SphVCost, s, nG] at *; wr_omega

public theorem l131RunPhase3SphEmit_meets {w : ℕ} {p : Program} {f fillMCP fillOrdP sphEmitP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase3SphEmit fillMCP fillOrdP sphEmitP))
    (hMC : Meets w p fillMCP ((l131FillSphMCSpec w).withCost fun _ _ => 280))
    (hOr : Meets w p fillOrdP ((l131FillSphOrdSpec w).withCost fun _ _ => 240))
    (hSE : Meets w p sphEmitP ((l131Phase3SphEmitSpec w).withCost fun (s, _, _, _, _) _ =>
      l131Phase3SphEmitCost s.capR s.idxs.length)) :
    Meets w p f ((l131RunPhase3SphEmitSpec w).withCost fun u _ =>
      l131RunPhase3SphEmitCost u.se.capR u.se.idxs.length) := by
  sep_enter u with hrL holL hobL hofL hpeL hresL hvoL hMatch hlabW hkW hfEW hcfL hidxLt hfullLe
    hpR hpTr hpP1 hp3B hpVO hpBuf hpST0 hpST1 hpST2 hpSLab hpOm hpCV hpCE hpKept
    hpPO hpPD hpVO_c hpVD hpBO hpBD hpCF1
  apply r3b_hide_post; intro Q' hQ'
  wr_set s := u.se; wr_set k := s.idxs.length
  wr_set pM5s := u.pBuf; wr_set pC7 := u.pBuf + 5; wr_set pOrd9 := u.pBuf + 12
  wr_set pOut3B := u.pBuf + 21; wr_set pRsph := u.pBuf + 23
  have hpM5_lt : pM5s + 5 < 2 ^ w := by dsimp only [pM5s, l131RunPhase3SphEmitSpace] at hpBuf ⊢; wr_omega
  have hpC7_lt : pC7 + 7 < 2 ^ w := by dsimp only [pC7, l131RunPhase3SphEmitSpace] at hpBuf ⊢; wr_omega
  have hpO9_lt : pOrd9 + 9 < 2 ^ w := by dsimp only [pOrd9, l131RunPhase3SphEmitSpace] at hpBuf ⊢; wr_omega
  have hpRsph_lt : pRsph + s.capR < 2 ^ w := by dsimp only [pRsph, l131RunPhase3SphEmitSpace] at hpBuf ⊢; wr_omega
  dsimp only [k] at hkW hpKept hpBO hpBD
  have hBnds := And.intro hkW (And.intro hfEW (And.intro hfullLe (And.intro hpR (And.intro hpTr
    (And.intro hpP1 (And.intro hp3B (And.intro hpVO (And.intro hpBuf (And.intro hpST0
      (And.intro hpST1 (And.intro hpST2 (And.intro hpSLab (And.intro hpOm (And.intro hpCV
        (And.intro hpCE (And.intro hpKept (And.intro hpPO (And.intro hpPD (And.intro hpVO_c
          (And.intro hpVD (And.intro hpBO (And.intro hpBD (And.intro hpCF1
            (And.intro hpM5_lt (And.intro hpC7_lt (And.intro hpO9_lt hpRsph_lt))))))))))))))))))))))))))
  clear hkW hfEW hfullLe hpR hpTr hpP1 hp3B hpVO hpBuf hpST0 hpST1 hpST2 hpSLab hpOm hpCV hpCE hpKept
    hpPO hpPD hpVO_c hpVD hpBO hpBD hpCF1 hpM5_lt hpC7_lt hpO9_lt hpRsph_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase3SphEmitSpace s.capR) =
      Assn.free pM5s 5 * Assn.free pC7 7 * Assn.free pOrd9 9 * Assn.free pOut3B 2 * Assn.free pRsph s.capR by
    rw [show l131RunPhase3SphEmitSpace s.capR = 5 + (7 + (9 + (2 + s.capR))) by
      dsimp only [l131RunPhase3SphEmitSpace]; wr_omega]
    simp only [free_split_r3b, mul_assoc]
    have h1 : u.pBuf + 5 + 7 = pOrd9 := by wr_omega
    have h2 : pOrd9 + 9 = pOut3B := by wr_omega
    have h3 : pOut3B + 2 = pRsph := by wr_omega
    simp only [h1, h2, h3]; rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131SphEmitDescAssn u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.pVOut
        u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B u.vOut =
      Assn.list u.pRef12 u.refW * Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 *
      Assn.list (u.pP3P1 + 15) u.outF1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.p3B1 + 27) u.res3B * Assn.list u.pVOut u.vOut from rfl)
  sep_step from (u.outL, u.outB1, u.outF1, u.pePtrs, u.res3B, u.vOut,
    u.pP3Tr, u.pP3P1, u.p3B1, u.pVOut, pM5s, pC7)
  sep_step from (u.refW, u.pePtrs, u.res3B, u.pRef12, u.p3B1, pOrd9)
  sep_apply (show Assn.list u.pRef12 u.refW * Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 *
      Assn.list (u.pP3P1 + 15) u.outF1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.p3B1 + 27) u.res3B * Assn.list u.pVOut u.vOut =
      l131SphEmitDescAssn u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.pVOut
        u.refW u.outL u.outB1 u.outF1 u.pePtrs u.res3B u.vOut from rfl)
  sep_apply (show Assn.list pM5s [u.outB1.getD 5 0, u.outB1.getD 6 0, u.outB1.getD 7 0, u.outB1.getD 8 0, u.outF1.getD 0 0] =
      Assn.list pM5s [s.pST0, s.pST1, s.pST2, s.pSLab, s.M_sph.F] by rw [hMatch.1])
  sep_apply (show Assn.list pC7 [u.pePtrs.getD 1 0, u.outL.getD 0 0, u.vOut.getD 1 0, u.vOut.getD 2 0,
      u.pePtrs.getD 10 0, u.res3B.getD 1 0, u.outF1.getD 1 0] =
      Assn.list pC7 [s.pOm, s.c_e.ports.length, s.pCV, s.c_e.verts.length, s.pCE, s.c_e.edges.length, s.c_e.face] by
    rw [hMatch.2.1])
  sep_apply (show Assn.list pOrd9 [u.pePtrs.getD 3 0, u.res3B.getD 0 0, u.refW.getD 1 0, u.refW.getD 2 0,
      u.refW.getD 3 0, u.refW.getD 4 0, u.pePtrs.getD 7 0, u.pePtrs.getD 9 0, u.pePtrs.getD 4 0] =
      Assn.list pOrd9 [s.pKept, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pBO, s.pBD, s.pCF1] by rw [hMatch.2.2])
  sep_apply (show l131SphEmitReadAssn s =
      Assn.list s.pST0 (mapT0Table s.M_sph.toMap) * Assn.list s.pST1 (mapT1Table s.M_sph.toMap) *
      Assn.list s.pST2 (mapT2Table s.M_sph.toMap) * Assn.list s.pSLab (nodeMapLabTable s.M_sph) *
      Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
      Assn.list s.pKept s.idxs * Assn.adj s.pPO s.pPD s.nC s.fP *
      Assn.adj s.pVO s.pVD s.nC s.fV * Assn.adj s.pBO s.pBD k s.fE * Assn.list s.pCF1 s.cellFace from rfl)
  sep_step from (s, pM5s, pC7, pOrd9, pRsph)
  (try subst lenR)
  sep_apply (show Assn.list s.pST0 (mapT0Table s.M_sph.toMap) * Assn.list s.pST1 (mapT1Table s.M_sph.toMap) *
      Assn.list s.pST2 (mapT2Table s.M_sph.toMap) * Assn.list s.pSLab (nodeMapLabTable s.M_sph) *
      Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
      Assn.list s.pKept s.idxs * Assn.adj s.pPO s.pPD s.nC s.fP *
      Assn.adj s.pVO s.pVD s.nC s.fV * Assn.adj s.pBO s.pBD k s.fE * Assn.list s.pCF1 s.cellFace =
      l131SphEmitReadAssn s from rfl)
  sep_apply (show Assn.free pOut3B 2 = Assn.list pOut3B (List.replicate 2 0) from rfl)
  sep_step; sep_step; sep_step
  have hcost : l131RunPhase3SphEmitCost s.capR k ≥
      280 + 240 + l131Phase3SphEmitCost s.capR k + 180 := by
    dsimp only [l131RunPhase3SphEmitCost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase3SphEmitCost, s, k] at *; wr_omega
  · dsimp only [pM5s, pRsph, l131RunPhase3SphEmitSpace, s] at *; wr_omega

end MinorDecomp.Wall
