module

public import MinorDecomp.Wall.Lemma131RunPhase3B
public import MinorDecomp.Wall.Lemma131Phase4A
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-4A Glue Coordinators (Peel 2, Working Post-Peel, and Working Vertices) for Lemma
13.1

Composes Peel 2 (`l131PeelBufAlloc`, `l131PeelRunWithFaces`) and the Phase-4A drivers
(`l131Phase4PostAlloc`, `l131Phase4WorkPost`, `l131Phase4WorkVerts`) for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `l131RunPhase4Peel2`: allocates Peel-2 buffers and runs Peel 2 on `(M_sph, Γ_work_sph, f_e)`,
  producing `(M_work0, f_work, f_e_work)`, `side₂`, and `oldToNew₂`.
- `l131FillWorkPostA`, `l131RunPhase4Post`: runs `l131Phase4PostAlloc` and `l131Phase4WorkPost`,
  producing `Ω_work`, `onW`, `annIdxs`, `kAnn`, and `cellFace₂`.
- `l131FillWorkVertsA`, `l131RunPhase4Verts`: runs `l131Phase4WorkVerts`, producing `vs_work`,
  `nWork`, and `vToWork`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_r4a (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma r4a_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. Peel 2: `l131RunPhase4Peel2` -/

@[expose] public section

def l131RunPhase4Peel2Space (n fSph : ℕ) : ℕ :=
  35 + l131PeelBufSpace (n + 1) fSph

/-- Allocate Peel-2 buffers inside `pBuf` and run Peel 2 (`M_sph, Γ_work_sph, f_e → M_work0,
f_work, f_e_work`). Layout inside `pBuf`: `pPeel2 = pBuf` (17), `pM5s = pBuf + 17` (5),
`pOutB2 = pBuf + 22` (10), `pOutF2 = pBuf + 32` (3), `pMid2 = pBuf + 35`. Returns `pNext`. -/
wram_def l131RunPhase4Peel2 (peelAllocP peelRunP : ℕ) (n, pP3Tr, pP3P1, p3B1, pBuf) {
  pST0 := mem[pP3P1 + 10]; pST1 := mem[pP3P1 + 11]
  pST2 := mem[pP3P1 + 12]; pSLab := mem[pP3P1 + 13]
  fSph := mem[pP3P1 + 15]; fE := mem[pP3P1 + 16]
  pGws := mem[p3B1 + 17]; lenW := mem[pP3Tr + 11]
  pPeel2 := pBuf; pM5s := pBuf + 17; pOutB2 := pBuf + 22
  pOutF2 := pBuf + 32; pMid2 := pBuf + 35
  capV := n + 1
  pNext := peelAllocP(capV, fSph, pMid2, pOutB2)
  mem[pM5s + 0] := pST0; mem[pM5s + 1] := pST1; mem[pM5s + 2] := pST2
  mem[pM5s + 3] := pSLab; mem[pM5s + 4] := fSph
  fWork := peelRunP(pM5s, pGws, lenW, fE, pPeel2, pOutB2, pOutF2)
  return pNext
}

structure L131RunPhase4Peel2Input where
  M_sph : NodeMap
  Γ_work_sph : List (Fin M_sph.F)
  f_e : Fin M_sph.F
  n : ℕ
  (pST0 pST1 pST2 pSLab pGws : ℕ)
  (pP3Tr pP3P1 p3B1 pBuf : ℕ)
  (outL outB1 outF1 pePtrs : List ℕ)

def L131RunPhase4Peel2Input.ArgsMatch (u : L131RunPhase4Peel2Input) : Prop :=
  u.outB1.getD 5 0 = u.pST0 ∧ u.outB1.getD 6 0 = u.pST1 ∧ u.outB1.getD 7 0 = u.pST2 ∧
  u.outB1.getD 8 0 = u.pSLab ∧ u.outF1.getD 0 0 = u.M_sph.F ∧ u.outF1.getD 1 0 = u.f_e.1 ∧
  u.pePtrs.getD 2 0 = u.pGws ∧ u.outL.getD 1 0 = u.Γ_work_sph.length

def l131RunPhase4Peel2Spec (w : ℕ) : Spec L131RunPhase4Peel2Input where
  pre := fun u args =>
    let F := u.M_sph.F
    ⌜args = [u.n, u.pP3Tr, u.pP3P1, u.p3B1, u.pBuf] ∧
      u.outL.length = 2 ∧ u.outB1.length = 10 ∧ u.outF1.length = 3 ∧ u.pePtrs.length = 12 ∧
      u.ArgsMatch ∧
      u.M_sph.IsValid ∧ u.M_sph.eulerChar = 2 ∧ u.M_sph.toMap.IsCycle u.Γ_work_sph ∧
      u.Γ_work_sph.length ≤ u.n + 1 ∧
      u.pP3Tr + 12 < 2 ^ w ∧ u.pP3P1 + 18 < 2 ^ w ∧ u.p3B1 + 29 < 2 ^ w ∧
      u.pST0 + F < 2 ^ w ∧ u.pST1 + F < 2 ^ w ∧ u.pST2 + F < 2 ^ w ∧ u.pSLab + F < 2 ^ w ∧
      u.pGws + u.Γ_work_sph.length < 2 ^ w ∧
      u.pBuf + l131RunPhase4Peel2Space u.n F < 2 ^ w⌝ *
    Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 *
    Assn.list (u.pP3P1 + 15) u.outF1 * Assn.list (u.p3B1 + 15) u.pePtrs *
    l131MapPrefixAssn u.pST0 u.pST1 u.pST2 u.pSLab u.M_sph *
    Assn.list u.pGws (u.Γ_work_sph.map Fin.val) *
    Assn.free u.pBuf (l131RunPhase4Peel2Space u.n F)
  post := fun u args ret =>
    let F := u.M_sph.F; let capV := u.n + 1; let pMid2 := u.pBuf + 35
    let pTank2 := pMid2 + F; let pOTN2 := pTank2 + (F + F) + capV + F
    let pWT0 := pOTN2 + F; let pWT1 := pWT0 + F; let pWT2 := pWT1 + F; let pWLab := pWT2 + F
    let C' := u.M_sph.toMap.alignCycleToSide u.Γ_work_sph u.f_e
    ⨆ (side₂ : List ℕ),
      let kept₂ := keptFlagsBySide u.M_sph.toMap side₂
      let M_work0 := concretePeelMap u.M_sph C' kept₂
      let fWork := (oldToNewTable u.M_sph.toMap side₂).getD (u.M_sph.t2 (C'.getD 0 u.f_e)).1 0
      let fEW := (oldToNewTable u.M_sph.toMap side₂).getD u.f_e.1 0
      ⌜args = [u.n, u.pP3Tr, u.pP3P1, u.p3B1, u.pBuf] ∧
        ret = u.pBuf + l131RunPhase4Peel2Space u.n F ∧
        side₂.length = F ∧
        (∀ z : Fin F, side₂.getD z.1 0 = 1 ↔ u.M_sph.toMap.SameFaceSide u.Γ_work_sph u.f_e z) ∧
        (∀ z < F, side₂.getD z 0 = 0 ∨ side₂.getD z 0 = 1)⌝ *
      Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 *
      Assn.list (u.pP3P1 + 15) u.outF1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      l131MapPrefixAssn u.pST0 u.pST1 u.pST2 u.pSLab u.M_sph *
      Assn.list u.pGws (u.Γ_work_sph.map Fin.val) *
      Assn.list (u.pBuf + 22) (l131PeelBufPtrs capV F pMid2) *
      Assn.list (u.pBuf + 32) [M_work0.F, fWork, fEW] *
      Assn.list pTank2 side₂ * Assn.list pOTN2 (oldToNewTable u.M_sph.toMap side₂) *
      l131MapPrefixAssn pWT0 pWT1 pWT2 pWLab M_work0

def l131RunPhase4Peel2Cost (fSph lenW : ℕ) : ℕ :=
  l131PeelRunWithFacesCost fSph lenW + 620

/-! ## 2. Working Post-Peel: `l131FillWorkPostA` and `l131RunPhase4Post` -/

/-- Fill the 8-word `L131WorkPostInput.argWords` array `[pSLab, pGws, lenW, pKept, kSph, pCF1,
pSide2, pOTN2]` at `pA`. -/
wram_def l131FillWorkPostA (pP3Tr, pP3P1, p3B1, p4P2, pA) {
  a := mem[pP3P1 + 13]; mem[pA + 0] := a
  a := mem[p3B1 + 17]; mem[pA + 1] := a
  a := mem[pP3Tr + 11]; mem[pA + 2] := a
  a := mem[p3B1 + 18]; mem[pA + 3] := a
  a := mem[p3B1 + 27]; mem[pA + 4] := a
  a := mem[p3B1 + 19]; mem[pA + 5] := a
  a := mem[p4P2 + 23]; mem[pA + 6] := a
  a := mem[p4P2 + 26]; mem[pA + 7] := a
  return 0
}

def l131FillWorkPostASpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (outL, outB1, pePtrs, res3B, outB2, pP3Tr, pP3P1, p3B1, p4P2, pA) args =>
    ⌜args = [pP3Tr, pP3P1, p3B1, p4P2, pA] ∧
      outL.length = 2 ∧ outB1.length = 10 ∧ pePtrs.length = 12 ∧ res3B.length = 2 ∧ outB2.length = 10 ∧
      pP3Tr + 12 < 2 ^ w ∧ pP3P1 + 18 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ p4P2 + 35 < 2 ^ w ∧ pA + 8 < 2 ^ w⌝ *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.list (p4P2 + 22) outB2 * Assn.free pA 8
  post := fun (outL, outB1, pePtrs, res3B, outB2, pP3Tr, pP3P1, p3B1, p4P2, pA) args ret =>
    ⌜args = [pP3Tr, pP3P1, p3B1, p4P2, pA] ∧ ret = 0⌝ *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.list (p4P2 + 22) outB2 *
    Assn.list pA [outB1.getD 8 0, pePtrs.getD 2 0, outL.getD 1 0, pePtrs.getD 3 0,
      res3B.getD 0 0, pePtrs.getD 4 0, outB2.getD 1 0, outB2.getD 4 0]

def l131RunPhase4PostSpace (lenW nG kSph nC : ℕ) : ℕ :=
  15 + l131Phase4PostSpace lenW nG kSph nC

/-- Bundled descriptor tables read by `l131RunPhase4Post`. -/
def l131WorkPostDescAssn (pMeta pRef12 pP3Tr pP3P1 p3B1 p4P2 : ℕ)
    (metaW refW outL outB1 pePtrs res3B outB2 : List ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list pRef12 refW * Assn.list (pP3Tr + 10) outL *
  Assn.list (pP3P1 + 5) outB1 * Assn.list (p3B1 + 15) pePtrs *
  Assn.list (p3B1 + 27) res3B * Assn.list (p4P2 + 22) outB2

/-- Bundled read-only arrays for `l131Phase4WorkPost`. -/
def l131WorkPostReadAssn (s : L131WorkPostInput) : Assn :=
  Assn.list s.pSLab s.sLab * Assn.list s.pGws s.gws * Assn.list s.pKept s.kept *
  Assn.list s.pCF1 s.cFace1 * Assn.list s.pSide2 s.side2 * Assn.list s.pOTN2 s.otn2

/-- Allocate and run `l131Phase4WorkPost` inside `pBuf`, writing `pPtrs` at `pBuf + 8` and `[kAnn]`
at `pBuf + 14`, returning `pNext`. -/
wram_def l131RunPhase4Post (fillWP postAllocP workPostP : ℕ)
    (pMeta, pRef12, pP3Tr, pP3P1, p3B1, p4P2, pBuf) {
  nG := mem[pMeta + 1]; nC := mem[pRef12 + 0]
  lenW := mem[pP3Tr + 11]; kSph := mem[p3B1 + 27]
  pA := pBuf; pPtrs := pBuf + 8; pKAnn := pBuf + 14; pPostBuf := pBuf + 15
  tmp := fillWP(pP3Tr, pP3P1, p3B1, p4P2, pA)
  pNext := postAllocP(lenW, nG, kSph, nC, pPostBuf, pPtrs)
  kAnn := workPostP(pA, pPtrs)
  mem[pKAnn + 0] := kAnn
  return pNext
}

structure L131RunPhase4PostInput where
  wp : L131WorkPostInput
  (pMeta pRef12 pP3Tr pP3P1 p3B1 p4P2 pBuf : ℕ)
  (metaW refW outL outB1 pePtrs res3B outB2 : List ℕ)

def L131RunPhase4PostInput.ArgsMatch (u : L131RunPhase4PostInput) : Prop :=
  let s := u.wp
  u.metaW.getD 1 0 = s.nG ∧ u.refW.getD 0 0 = s.cFace1.length ∧
  u.outL.getD 1 0 = s.gws.length ∧ u.res3B.getD 0 0 = s.kept.length ∧
  s.pBuf = u.pBuf + 15 ∧
  [u.outB1.getD 8 0, u.pePtrs.getD 2 0, u.outL.getD 1 0, u.pePtrs.getD 3 0,
   u.res3B.getD 0 0, u.pePtrs.getD 4 0, u.outB2.getD 1 0, u.outB2.getD 4 0] = s.argWords

def l131RunPhase4PostSpec (w : ℕ) : Spec L131RunPhase4PostInput where
  pre := fun u args =>
    let s := u.wp; let k := s.kept.length; let nC := s.cFace1.length
    ⌜args = [u.pMeta, u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, u.p4P2, u.pBuf] ∧ 1 < 2 ^ w ∧
      u.metaW.length = 11 ∧ u.refW.length = 12 ∧ u.outL.length = 2 ∧ u.outB1.length = 10 ∧
      u.pePtrs.length = 12 ∧ u.res3B.length = 2 ∧ u.outB2.length = 10 ∧ u.ArgsMatch ∧
      (∀ x ∈ s.gws, x < s.sLab.length ∧ s.sLab.getD x 0 < s.nG) ∧
      (∀ i ∈ s.kept, i < nC ∧ s.cFace1.getD i 0 < s.side2.length ∧ s.cFace1.getD i 0 < s.otn2.length) ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pRef12 + 12 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧
      u.pP3P1 + 18 < 2 ^ w ∧ u.p3B1 + 29 < 2 ^ w ∧ u.p4P2 + 35 < 2 ^ w ∧
      u.pBuf + l131RunPhase4PostSpace s.gws.length s.nG k nC < 2 ^ w ∧
      s.pSLab + s.sLab.length < 2 ^ w ∧ s.pGws + s.gws.length < 2 ^ w ∧
      s.pKept + k < 2 ^ w ∧ s.pCF1 + nC < 2 ^ w ∧
      s.pSide2 + s.side2.length < 2 ^ w ∧ s.pOTN2 + s.otn2.length < 2 ^ w⌝ *
    l131WorkPostDescAssn u.pMeta u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.p4P2
      u.metaW u.refW u.outL u.outB1 u.pePtrs u.res3B u.outB2 *
    l131WorkPostReadAssn s *
    Assn.free u.pBuf (l131RunPhase4PostSpace s.gws.length s.nG k nC)
  post := fun u args ret =>
    let s := u.wp; let k := s.kept.length; let nC := s.cFace1.length
    let pPostBuf := u.pBuf + 15; let pOmW := pPostBuf + 4; let pOnW := pOmW + s.gws.length
    let pAnn := pOnW + s.nG; let pCF2 := pAnn + k
    let wp : WorkPostPeelInput := ⟨s.sLab, s.gws, s.kept, s.cFace1, s.side2, s.otn2, s.nG, pOmW, pOnW, pAnn, pCF2⟩
    let ann := filterSubCellsPref s.kept s.cFace1 s.side2 k
    ⌜args = [u.pMeta, u.pRef12, u.pP3Tr, u.pP3P1, u.p3B1, u.p4P2, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase4PostSpace s.gws.length s.nG k nC⌝ *
    l131WorkPostDescAssn u.pMeta u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.p4P2
      u.metaW u.refW u.outL u.outB1 u.pePtrs u.res3B u.outB2 *
    l131WorkPostReadAssn s *
    Assn.list (u.pBuf + 8) (l131Phase4PostPtrs s.gws.length s.nG k nC pPostBuf) *
    Assn.list (u.pBuf + 14) [ann.length] *
    Assn.list pOmW (workOmW wp) * Assn.list pOnW (workOnW wp) *
    Assn.list pAnn ann * Assn.list pCF2 (mapSubFacesFold s.kept s.cFace1 s.otn2 nC k)

def l131RunPhase4PostCost (lenW kSph : ℕ) : ℕ :=
  workPostPeelCost lenW kSph + 820

/-! ## 3. Working Vertices: `l131FillWorkVertsA` and `l131RunPhase4Verts` -/

/-- Fill the 10-word `L131WorkVertsInput.argWords` array `[nG, pInZ, pWLab, fWork, pCeV, ceVLen,
pAnn, kAnn, pVO, pVD]` at `pA`. -/
wram_def l131FillWorkVertsA (pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA) {
  a := mem[pMeta + 1]; mem[pA + 0] := a
  a := mem[pP2Ptr + 0]; mem[pA + 1] := a
  a := mem[p4P2 + 30]; mem[pA + 2] := a
  a := mem[p4P2 + 32]; mem[pA + 3] := a
  a := mem[pVOut + 1]; mem[pA + 4] := a
  a := mem[pVOut + 2]; mem[pA + 5] := a
  a := mem[p4Post + 11]; mem[pA + 6] := a
  a := mem[p4Post + 14]; mem[pA + 7] := a
  a := mem[pRef12 + 3]; mem[pA + 8] := a
  a := mem[pRef12 + 4]; mem[pA + 9] := a
  return 0
}

def l131FillWorkVertsASpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (metaW, ptrW, refW, vOut, outB2, outF2, postPtrs, kAnn,
      pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA) args =>
    ⌜args = [pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA] ∧
      metaW.length = 11 ∧ ptrW.length = 10 ∧ refW.length = 12 ∧ vOut.length = 4 ∧
      outB2.length = 10 ∧ outF2.length = 3 ∧ postPtrs.length = 6 ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧
      pVOut + 4 < 2 ^ w ∧ p4P2 + 35 < 2 ^ w ∧ p4Post + 15 < 2 ^ w ∧ pA + 10 < 2 ^ w⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list pVOut vOut * Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
    Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] * Assn.free pA 10
  post := fun (metaW, ptrW, refW, vOut, outB2, outF2, postPtrs, kAnn,
      pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA) args ret =>
    ⌜args = [pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA] ∧ ret = 0⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list pVOut vOut * Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
    Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] *
    Assn.list pA [metaW.getD 1 0, ptrW.getD 0 0, outB2.getD 8 0, outF2.getD 0 0,
      vOut.getD 1 0, vOut.getD 2 0, postPtrs.getD 3 0, kAnn, refW.getD 3 0, refW.getD 4 0]

def l131RunPhase4VertsSpace (nG : ℕ) : ℕ :=
  14 + 3 * nG

/-- Bundled descriptor tables read by `l131RunPhase4Verts`. -/
def l131WorkVertsDescAssn (pMeta pP2Ptr pRef12 pVOut p4P2 p4Post : ℕ)
    (metaW ptrW refW vOut outB2 outF2 postPtrs : List ℕ) (kAnn : ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
  Assn.list pVOut vOut * Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
  Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn]

/-- Bundled read-only arrays for `l131Phase4WorkVerts`. -/
def l131WorkVertsReadAssn (s : L131WorkVertsInput) : Assn :=
  Assn.list s.pInZ s.inZ * Assn.list s.pWLab s.wLab * Assn.list s.pCeV s.ceV *
  Assn.list s.pAnn s.ann * Assn.adj s.pVO s.pVD s.nC s.fV

/-- Fill `pA` and run `l131Phase4WorkVerts` inside `pBuf`, writing `[pVsW, nWork, pVTW, pNext]` at
`pBuf + 10` and returning `pNext`. -/
wram_def l131RunPhase4Verts (fillWV workVertsP : ℕ)
    (pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pBuf) {
  pA := pBuf; pVOut4 := pBuf + 10; pVBuf := pBuf + 14
  tmp := fillWV(pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA)
  pNext := workVertsP(pA, pVBuf, pVOut4)
  return pNext
}

structure L131RunPhase4VertsInput where
  wv : L131WorkVertsInput
  (pMeta pP2Ptr pRef12 pVOut p4P2 p4Post pBuf : ℕ)
  (metaW ptrW refW vOut outB2 outF2 postPtrs : List ℕ)

def L131RunPhase4VertsInput.ArgsMatch (u : L131RunPhase4VertsInput) : Prop :=
  [u.metaW.getD 1 0, u.ptrW.getD 0 0, u.outB2.getD 8 0, u.outF2.getD 0 0,
   u.vOut.getD 1 0, u.vOut.getD 2 0, u.postPtrs.getD 3 0, u.wv.ann.length,
   u.refW.getD 3 0, u.refW.getD 4 0] = u.wv.argWords

def l131RunPhase4VertsSpec (w : ℕ) : Spec L131RunPhase4VertsInput where
  pre := fun u args =>
    let s := u.wv; let nG := s.inZ.length
    ⌜args = [u.pMeta, u.pP2Ptr, u.pRef12, u.pVOut, u.p4P2, u.p4Post, u.pBuf] ∧ 1 < 2 ^ w ∧
      u.metaW.length = 11 ∧ u.ptrW.length = 10 ∧ u.refW.length = 12 ∧ u.vOut.length = 4 ∧
      u.outB2.length = 10 ∧ u.outF2.length = 3 ∧ u.postPtrs.length = 6 ∧ u.ArgsMatch ∧
      (∀ v ∈ s.wLab, v < nG) ∧ (∀ v ∈ s.ceV, v < nG) ∧
      (∀ i ∈ s.ann, i < s.nC ∧ ∀ v ∈ s.fV i, v < nG) ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pP2Ptr + 10 < 2 ^ w ∧ u.pRef12 + 12 < 2 ^ w ∧
      u.pVOut + 4 < 2 ^ w ∧ u.p4P2 + 35 < 2 ^ w ∧ u.p4Post + 15 < 2 ^ w ∧
      u.pBuf + l131RunPhase4VertsSpace nG < 2 ^ w ∧
      s.pInZ + nG < 2 ^ w ∧ s.pWLab + s.wLab.length < 2 ^ w ∧ s.pCeV + s.ceV.length < 2 ^ w ∧
      s.pAnn + s.ann.length < 2 ^ w ∧ s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w⌝ *
    l131WorkVertsDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pVOut u.p4P2 u.p4Post
      u.metaW u.ptrW u.refW u.vOut u.outB2 u.outF2 u.postPtrs s.ann.length *
    l131WorkVertsReadAssn s *
    Assn.free u.pBuf (l131RunPhase4VertsSpace nG)
  post := fun u args ret =>
    let s := u.wv; let nG := s.inZ.length
    let wm : WorkMarkVertsInput := ⟨s.wLab, s.ceV, s.ann, s.nC, nG, s.fV⟩
    let wvm := workVMarkList wm
    let vs := workVertsPref s.inZ wvm nG
    let pVsW := u.pBuf + 14 + nG; let pVTW := pVsW + nG
    ⌜args = [u.pMeta, u.pP2Ptr, u.pRef12, u.pVOut, u.p4P2, u.p4Post, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase4VertsSpace nG⌝ *
    l131WorkVertsDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pVOut u.p4P2 u.p4Post
      u.metaW u.ptrW u.refW u.vOut u.outB2 u.outF2 u.postPtrs s.ann.length *
    l131WorkVertsReadAssn s *
    Assn.list (u.pBuf + 10) [pVsW, vs.length, pVTW, u.pBuf + l131RunPhase4VertsSpace nG] *
    Assn.list pVsW vs * Assn.list pVTW (vToWorkFold s.inZ wvm nG nG)

def l131RunPhase4VertsCost (fWork ceVLen kAnn totV nG : ℕ) : ℕ :=
  l131Phase4WorkVertsCost fWork ceVLen kAnn totV nG + 400

end

/-! ## 4. Proofs -/

public theorem l131RunPhase4Peel2_meets {w : ℕ} {p : Program} {f peelAllocP peelRunP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4Peel2 peelAllocP peelRunP))
    (hPA : Meets w p peelAllocP ((l131PeelBufAllocSpec w).withCost fun _ _ => 260))
    (hPR : Meets w p peelRunP ((l131PeelRunWithFacesSpec w).withCost fun (u, _, _, _) _ =>
      l131PeelRunWithFacesCost u.M.F u.C.length)) :
    Meets w p f ((l131RunPhase4Peel2Spec w).withCost fun u _ =>
      l131RunPhase4Peel2Cost u.M_sph.F u.Γ_work_sph.length) := by
  sep_enter u with holL hobL hofL hpeL hMatch hMval hMeul hMcyc hGwLe
    hpTr hpP1 hp3B hpST0 hpST1 hpST2 hpSLab hpGws hpBuf
  apply r4a_hide_post; intro Q' hQ'
  wr_set F := u.M_sph.F; wr_set capV := u.n + 1
  wr_set pPeel2 := u.pBuf; wr_set pM5s := u.pBuf + 17; wr_set pOutB2 := u.pBuf + 22
  wr_set pOutF2 := u.pBuf + 32; wr_set pMid2 := u.pBuf + 35
  wr_set pOnC := pMid2; wr_set pTank := pOnC + F; wr_set pCycA := pTank + (F + F)
  wr_set pKept := pCycA + capV; wr_set pOTN := pKept + F; wr_set pNT0 := pOTN + F
  wr_set pNT1 := pNT0 + F; wr_set pNT2 := pNT1 + F; wr_set pNLab := pNT2 + F
  have hob5 : u.outB1[5]'(by wr_omega) = u.pST0 := by rw [← List.getD_eq_getElem]; exact hMatch.1
  have hob6 : u.outB1[6]'(by wr_omega) = u.pST1 := by rw [← List.getD_eq_getElem]; exact hMatch.2.1
  have hob7 : u.outB1[7]'(by wr_omega) = u.pST2 := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.1
  have hob8 : u.outB1[8]'(by wr_omega) = u.pSLab := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.1
  have hof0 : u.outF1[0]'(by wr_omega) = F := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.1
  have hof1 : u.outF1[1]'(by wr_omega) = u.f_e.1 := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.2.1
  have hpe2 : u.pePtrs[2]'(by wr_omega) = u.pGws := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.2.2.1
  have hol1 : u.outL[1]'(by wr_omega) = u.Γ_work_sph.length := by
    rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.2.2.2
  have hcapV_lt : u.n + 1 < 2 ^ w := by
    dsimp only [l131RunPhase4Peel2Space, l131PeelBufSpace] at hpBuf; wr_omega
  have hpMid_lt : pMid2 + l131PeelBufSpace capV F < 2 ^ w := by
    dsimp only [pMid2, capV, l131RunPhase4Peel2Space] at hpBuf ⊢; wr_omega
  have hBnds := And.intro hGwLe (And.intro hpTr (And.intro hpP1 (And.intro hp3B
    (And.intro hpST0 (And.intro hpST1 (And.intro hpST2 (And.intro hpSLab
      (And.intro hpGws (And.intro hpBuf (And.intro hpMid_lt hcapV_lt))))))))))
  clear hGwLe hpTr hpP1 hp3B hpST0 hpST1 hpST2 hpSLab hpGws hpBuf hpMid_lt hcapV_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase4Peel2Space u.n F) =
      Assn.free pPeel2 17 * Assn.free pM5s 5 * Assn.free pOutB2 10 *
      Assn.free pOutF2 3 * Assn.free pMid2 (l131PeelBufSpace capV F) by
    rw [show l131RunPhase4Peel2Space u.n F = 17 + (5 + (10 + (3 + l131PeelBufSpace capV F))) by
      dsimp only [l131RunPhase4Peel2Space, capV]; wr_omega]
    simp only [free_split_r4a, mul_assoc]
    have h1 : u.pBuf + 17 + 5 = pOutB2 := by wr_omega
    have h2 : pOutB2 + 10 = pOutF2 := by wr_omega
    have h3 : pOutF2 + 3 = pMid2 := by wr_omega
    simp only [h1, h2, h3]; rfl)
  sep_step; subst pST0; rw [hob5]
  sep_step; subst pST1; rw [hob6]
  sep_step; subst pST2; rw [hob7]
  sep_step; subst pSLab; rw [hob8]
  sep_step; subst fSph; rw [hof0]
  sep_step; subst fE; rw [hof1]
  sep_step; subst pGws; rw [hpe2]
  sep_step; subst lenW; rw [hol1]
  clear hob5 hob6 hob7 hob8 hof0 hof1 hpe2 hol1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (capV, F, pMid2, pOutB2)
  (try subst pNext)
  sep_apply (show Assn.free pM5s 5 = Assn.list pM5s (List.replicate 5 0) from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131MapPrefixAssn u.pST0 u.pST1 u.pST2 u.pSLab u.M_sph =
      Assn.list u.pST0 (mapT0Table u.M_sph.toMap) * Assn.list u.pST1 (mapT1Table u.M_sph.toMap) *
      Assn.list u.pST2 (mapT2Table u.M_sph.toMap) * Assn.list u.pSLab (nodeMapLabTable u.M_sph) from rfl)
  sep_apply (show Assn.free pMid2 (l131PeelBufSpace capV F) =
      Assn.free pOnC F * Assn.free pTank (F + F) * Assn.free pCycA capV *
      Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F by
    rw [show l131PeelBufSpace capV F = F + ((F + F) + (capV + (F + (F + (F + (F + (F + F))))))) by
      dsimp only [l131PeelBufSpace]; wr_omega]
    simp only [free_split_r4a, mul_assoc]; rfl)
  sep_step from (⟨u.M_sph, u.Γ_work_sph, u.f_e, u.pST0, u.pST1, u.pST2, u.pSLab,
    u.pGws, pPeel2, pMid2, capV⟩, pM5s, pOutB2, pOutF2)
  (try subst fWork)
  sep_apply (show
      Assn.list u.pST0 (mapT0Table u.M_sph.toMap) * Assn.list u.pST1 (mapT1Table u.M_sph.toMap) *
      Assn.list u.pST2 (mapT2Table u.M_sph.toMap) * Assn.list u.pSLab (nodeMapLabTable u.M_sph) =
      l131MapPrefixAssn u.pST0 u.pST1 u.pST2 u.pSLab u.M_sph from rfl)
  let C' := u.M_sph.toMap.alignCycleToSide u.Γ_work_sph u.f_e
  let M_work0 := concretePeelMap u.M_sph C' (keptFlagsBySide u.M_sph.toMap side)
  sep_apply (show
      Assn.list pNT0 (mapT0Table M_work0.toMap) * Assn.list pNT1 (mapT1Table M_work0.toMap) *
      Assn.list pNT2 (mapT2Table M_work0.toMap) * Assn.list pNLab (nodeMapLabTable M_work0) =
      l131MapPrefixAssn pNT0 pNT1 pNT2 pNLab M_work0 from rfl)
  have hcost : l131RunPhase4Peel2Cost F u.Γ_work_sph.length ≥
      260 + l131PeelRunWithFacesCost F u.Γ_work_sph.length + 280 := by
    dsimp only [l131RunPhase4Peel2Cost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase4Peel2Cost, F] at *; wr_omega
  · dsimp only [pPeel2, pMid2, capV, F, l131RunPhase4Peel2Space]; exact Nat.add_assoc _ _ _

public theorem l131FillWorkPostA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillWorkPostA) :
    Meets w p f ((l131FillWorkPostASpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨outL, outB1, pePtrs, res3B, outB2, pP3Tr, pP3P1, p3B1, p4P2, pA⟩ with
    holL hobL hpeL hresL hob2L hpTr hpP1 hp3B hp4P2 hpA
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases outB1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hobL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases res3B with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  all_goals try (simp at hresL; done)
  rcases outB2 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hob2L; done)
  sep_apply (show Assn.free pA 8 =
      Assn.list pA (List.replicate 4 0) * Assn.list (pA + 4) (List.replicate 4 0) by
    have := free_split_r4a pA 4 4; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pA [b8, e2, l1, e3] * Assn.list (pA + 4) [s0, e4, w1, w4] =
      Assn.list pA [b8, e2, l1, e3, s0, e4, w1, w4] by
    rw [show pA + 4 = pA + ([b8, e2, l1, e3] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase4Post_meets {w : ℕ} {p : Program} {f fillWP postAllocP workPostP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4Post fillWP postAllocP workPostP))
    (hFW : Meets w p fillWP ((l131FillWorkPostASpec w).withCost fun _ _ => 220))
    (hPA : Meets w p postAllocP ((l131Phase4PostAllocSpec w).withCost fun _ _ => 180))
    (hWP : Meets w p workPostP ((l131Phase4WorkPostSpec w).withCost fun (s, _, _) _ =>
      workPostPeelCost s.gws.length s.kept.length + 220)) :
    Meets w p f ((l131RunPhase4PostSpec w).withCost fun u _ =>
      l131RunPhase4PostCost u.wp.gws.length u.wp.kept.length) := by
  sep_enter u with hw1 hmL hrL holL hobL hpeL hresL hob2L hMatch hgws hkept
    hpM hpR hpTr hpP1 hp3B hp4P2 hpBuf hpSL hpGws hpKept hpCF1 hpS2 hpO2
  apply r4a_hide_post; intro Q' hQ'
  wr_set s := u.wp; wr_set k := s.kept.length; wr_set nC := s.cFace1.length
  wr_set pA := u.pBuf; wr_set pPtrs := u.pBuf + 8; wr_set pKAnn := u.pBuf + 14; wr_set pPostBuf := u.pBuf + 15
  wr_set pOut4 := pPostBuf; wr_set pOmW := pOut4 + 4; wr_set pOnW := pOmW + s.gws.length
  wr_set pAnn := pOnW + s.nG; wr_set pCF2 := pAnn + k
  have hm1 : u.metaW[1]'(by wr_omega) = s.nG := by rw [← List.getD_eq_getElem]; exact hMatch.1
  have hr0 : u.refW[0]'(by wr_omega) = nC := by rw [← List.getD_eq_getElem]; exact hMatch.2.1
  have hl1 : u.outL[1]'(by wr_omega) = s.gws.length := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.1
  have hs0 : u.res3B[0]'(by wr_omega) = k := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.1
  have hpBuf_eq : s.pBuf = pPostBuf := hMatch.2.2.2.2.1
  have hpPost_lt : pPostBuf + l131Phase4PostSpace s.gws.length s.nG k nC < 2 ^ w := by
    dsimp only [pPostBuf, l131RunPhase4PostSpace] at hpBuf ⊢; wr_omega
  have hpA_lt : pA + 8 < 2 ^ w := by dsimp only [pA, l131RunPhase4PostSpace] at hpBuf ⊢; wr_omega
  have hpP_lt : pPtrs + 6 < 2 ^ w := by dsimp only [pPtrs, l131RunPhase4PostSpace] at hpBuf ⊢; wr_omega
  dsimp only [k, nC] at hpBuf hpKept hpCF1 hpPost_lt
  have hpPost_s : s.pBuf + l131Phase4PostSpace s.gws.length s.nG s.kept.length s.cFace1.length < 2 ^ w :=
    hpBuf_eq.symm ▸ hpPost_lt
  have hBnds := And.intro hw1 (And.intro hpM (And.intro hpR (And.intro hpTr (And.intro hpP1
    (And.intro hp3B (And.intro hp4P2 (And.intro hpBuf (And.intro hpSL (And.intro hpGws
      (And.intro hpKept (And.intro hpCF1 (And.intro hpS2 (And.intro hpO2
        (And.intro hpPost_lt (And.intro hpPost_s (And.intro hpA_lt hpP_lt))))))))))))))))
  clear hw1 hpM hpR hpTr hpP1 hp3B hp4P2 hpBuf hpSL hpGws hpKept hpCF1 hpS2 hpO2
    hpPost_lt hpPost_s hpA_lt hpP_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase4PostSpace s.gws.length s.nG k nC) =
      Assn.free pA 8 * Assn.free pPtrs 6 * Assn.free pKAnn 1 *
      Assn.free pPostBuf (l131Phase4PostSpace s.gws.length s.nG k nC) by
    rw [show l131RunPhase4PostSpace s.gws.length s.nG k nC =
        8 + (6 + (1 + l131Phase4PostSpace s.gws.length s.nG k nC)) by
      dsimp only [l131RunPhase4PostSpace]; wr_omega]
    simp only [free_split_r4a, mul_assoc]
    have h1 : u.pBuf + 8 + 6 = pKAnn := by wr_omega
    have h2 : pKAnn + 1 = pPostBuf := by wr_omega
    simp only [h1, h2]; rfl)
  sep_apply (show l131WorkPostDescAssn u.pMeta u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.p4P2
        u.metaW u.refW u.outL u.outB1 u.pePtrs u.res3B u.outB2 =
      Assn.list u.pMeta u.metaW * Assn.list u.pRef12 u.refW * Assn.list (u.pP3Tr + 10) u.outL *
      Assn.list (u.pP3P1 + 5) u.outB1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.p3B1 + 27) u.res3B * Assn.list (u.p4P2 + 22) u.outB2 from rfl)
  sep_step; subst nG; rw [hm1]
  sep_step; subst nC_1; rw [hr0]
  sep_step; subst lenW; rw [hl1]
  sep_step; subst kSph; rw [hs0]
  clear hm1 hr0 hl1 hs0
  sep_step; sep_step; sep_step; sep_step
  sep_step from (u.outL, u.outB1, u.pePtrs, u.res3B, u.outB2, u.pP3Tr, u.pP3P1, u.p3B1, u.p4P2, pA)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list u.pRef12 u.refW * Assn.list (u.pP3Tr + 10) u.outL *
      Assn.list (u.pP3P1 + 5) u.outB1 * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list (u.p3B1 + 27) u.res3B * Assn.list (u.p4P2 + 22) u.outB2 =
      l131WorkPostDescAssn u.pMeta u.pRef12 u.pP3Tr u.pP3P1 u.p3B1 u.p4P2
        u.metaW u.refW u.outL u.outB1 u.pePtrs u.res3B u.outB2 from rfl)
  sep_step from (s.gws.length, s.nG, s.kept.length, s.cFace1.length, pPostBuf, pPtrs)
  (try subst pNext)
  sep_apply (show Assn.list pA [u.outB1.getD 8 0, u.pePtrs.getD 2 0, u.outL.getD 1 0,
      u.pePtrs.getD 3 0, u.res3B.getD 0 0, u.pePtrs.getD 4 0, u.outB2.getD 1 0, u.outB2.getD 4 0] =
      Assn.list pA s.argWords by rw [hMatch.2.2.2.2.2])
  sep_apply (show l131WorkPostReadAssn s =
      Assn.list s.pSLab s.sLab * Assn.list s.pGws s.gws * Assn.list s.pKept s.kept *
      Assn.list s.pCF1 s.cFace1 * Assn.list s.pSide2 s.side2 * Assn.list s.pOTN2 s.otn2 from rfl)
  sep_apply (show Assn.free pPostBuf (l131Phase4PostSpace s.gws.length s.nG k nC) =
      Assn.free pOut4 4 * Assn.free pOmW s.gws.length * Assn.free pOnW s.nG *
      Assn.free pAnn k * Assn.free pCF2 nC by
    rw [show l131Phase4PostSpace s.gws.length s.nG k nC = 4 + (s.gws.length + (s.nG + (k + nC))) by
      dsimp only [l131Phase4PostSpace]; wr_omega]
    simp only [free_split_r4a, mul_assoc]; rfl)
  sep_apply (show Assn.list pPtrs (l131Phase4PostPtrs s.gws.length s.nG k nC pPostBuf) =
      Assn.list pPtrs (l131Phase4PostPtrs s.gws.length s.nG k nC s.pBuf) by rw [hpBuf_eq])
  sep_apply (show Assn.free pOut4 4 * Assn.free pOmW s.gws.length * Assn.free pOnW s.nG *
        Assn.free pAnn k * Assn.free pCF2 nC =
      Assn.free s.pBuf 4 * Assn.free (s.pBuf + 4) s.gws.length *
      Assn.free (s.pBuf + 4 + s.gws.length) s.nG *
      Assn.free (s.pBuf + 4 + s.gws.length + s.nG) k *
      Assn.free (s.pBuf + 4 + s.gws.length + s.nG + k) nC by rw [hpBuf_eq])
  sep_step from (s, pA, pPtrs)
  (try subst kAnn)
  sep_apply (show Assn.list s.pSLab s.sLab * Assn.list s.pGws s.gws * Assn.list s.pKept s.kept *
      Assn.list s.pCF1 s.cFace1 * Assn.list s.pSide2 s.side2 * Assn.list s.pOTN2 s.otn2 =
      l131WorkPostReadAssn s from rfl)
  sep_apply (show Assn.free pKAnn 1 = Assn.list pKAnn (List.replicate 1 0) from rfl)
  sep_step
  have hcost : l131RunPhase4PostCost s.gws.length k ≥
      220 + 180 + (workPostPeelCost s.gws.length k + 220) + 180 := by
    dsimp only [l131RunPhase4PostCost]; wr_omega
  rw [hpBuf_eq]
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase4PostCost, s, k] at *; wr_omega
  · dsimp only [pA, pPostBuf, l131RunPhase4PostSpace, s]; exact Nat.add_assoc _ _ _

public theorem l131FillWorkVertsA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillWorkVertsA) :
    Meets w p f ((l131FillWorkVertsASpec w).withCost fun _ _ => 260) := by
  sep_enter ⟨metaW, ptrW, refW, vOut, outB2, outF2, postPtrs, kAnn,
      pMeta, pP2Ptr, pRef12, pVOut, p4P2, p4Post, pA⟩ with
    hmL hpL hrL hvoL hob2L hof2L hppL hpM hpP hpR hpVO hp4P2 hp4Post hpA
  rcases metaW with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hmL; done)
  rcases ptrW with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨q9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpL; done)
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL; done)
  rcases vOut with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvoL; done)
  rcases outB2 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hob2L; done)
  rcases outF2 with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩
  all_goals try (simp at hof2L; done)
  rcases postPtrs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hppL; done)
  sep_apply (show Assn.free pA 10 =
      Assn.list pA (List.replicate 5 0) * Assn.list (pA + 5) (List.replicate 5 0) by
    have := free_split_r4a pA 5 5; simpa [Assn.free] using this)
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
  sep_apply (show Assn.list pA [m1, q0, w8, f0, v1] * Assn.list (pA + 5) [v2, t3, kAnn, r3, r4] =
      Assn.list pA [m1, q0, w8, f0, v1, v2, t3, kAnn, r3, r4] by
    rw [show pA + 5 = pA + ([m1, q0, w8, f0, v1] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase4Verts_meets {w : ℕ} {p : Program} {f fillWV workVertsP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4Verts fillWV workVertsP))
    (hFW : Meets w p fillWV ((l131FillWorkVertsASpec w).withCost fun _ _ => 260))
    (hWV : Meets w p workVertsP ((l131Phase4WorkVertsSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase4WorkVertsCost s.wLab.length s.ceV.length s.ann.length
        (s.ann.map fun i => (s.fV i).length).sum s.inZ.length)) :
    Meets w p f ((l131RunPhase4VertsSpec w).withCost fun u _ =>
      l131RunPhase4VertsCost u.wv.wLab.length u.wv.ceV.length u.wv.ann.length
        (u.wv.ann.map fun i => (u.wv.fV i).length).sum u.wv.inZ.length) := by
  sep_enter u with hw1 hmL hpL hrL hvoL hob2L hof2L hppL hMatch hwl hcv hann
    hpM hpP hpR hpVO hp4P2 hp4Post hpBuf hpInZ hpWLab hpCeV hpAnn hpVO_c hpVD
  apply r4a_hide_post; intro Q' hQ'
  wr_set s := u.wv; wr_set nG := s.inZ.length
  wr_set pA := u.pBuf; wr_set pVOut4 := u.pBuf + 10; wr_set pVBuf := u.pBuf + 14
  have hpA_lt : pA + 10 < 2 ^ w := by dsimp only [pA, l131RunPhase4VertsSpace] at hpBuf ⊢; wr_omega
  have hpVO4_lt : pVOut4 + 4 < 2 ^ w := by dsimp only [pVOut4, l131RunPhase4VertsSpace] at hpBuf ⊢; wr_omega
  have hpVBuf_lt : pVBuf + 3 * nG < 2 ^ w := by dsimp only [pVBuf, l131RunPhase4VertsSpace] at hpBuf ⊢; wr_omega
  have hBnds := And.intro hw1 (And.intro hpM (And.intro hpP (And.intro hpR (And.intro hpVO
    (And.intro hp4P2 (And.intro hp4Post (And.intro hpBuf (And.intro hpInZ (And.intro hpWLab
      (And.intro hpCeV (And.intro hpAnn (And.intro hpVO_c (And.intro hpVD
        (And.intro hpA_lt (And.intro hpVO4_lt hpVBuf_lt)))))))))))))))
  clear hw1 hpM hpP hpR hpVO hp4P2 hp4Post hpBuf hpInZ hpWLab hpCeV hpAnn hpVO_c hpVD
    hpA_lt hpVO4_lt hpVBuf_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase4VertsSpace nG) =
      Assn.free pA 10 * Assn.free pVOut4 4 * Assn.free pVBuf (3 * nG) by
    rw [show l131RunPhase4VertsSpace nG = 10 + (4 + 3 * nG) by dsimp only [l131RunPhase4VertsSpace]; wr_omega]
    simp only [free_split_r4a, mul_assoc]
    have h1 : u.pBuf + 10 + 4 = pVBuf := by wr_omega
    simp only [h1]; rfl)
  sep_step; sep_step; sep_step
  sep_apply (show l131WorkVertsDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pVOut u.p4P2 u.p4Post
        u.metaW u.ptrW u.refW u.vOut u.outB2 u.outF2 u.postPtrs s.ann.length =
      Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pRef12 u.refW *
      Assn.list u.pVOut u.vOut * Assn.list (u.p4P2 + 22) u.outB2 * Assn.list (u.p4P2 + 32) u.outF2 *
      Assn.list (u.p4Post + 8) u.postPtrs * Assn.list (u.p4Post + 14) [s.ann.length] from rfl)
  sep_step from (u.metaW, u.ptrW, u.refW, u.vOut, u.outB2, u.outF2, u.postPtrs, s.ann.length,
    u.pMeta, u.pP2Ptr, u.pRef12, u.pVOut, u.p4P2, u.p4Post, pA)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pRef12 u.refW *
      Assn.list u.pVOut u.vOut * Assn.list (u.p4P2 + 22) u.outB2 * Assn.list (u.p4P2 + 32) u.outF2 *
      Assn.list (u.p4Post + 8) u.postPtrs * Assn.list (u.p4Post + 14) [s.ann.length] =
      l131WorkVertsDescAssn u.pMeta u.pP2Ptr u.pRef12 u.pVOut u.p4P2 u.p4Post
        u.metaW u.ptrW u.refW u.vOut u.outB2 u.outF2 u.postPtrs s.ann.length from rfl)
  sep_apply (show Assn.list pA [u.metaW.getD 1 0, u.ptrW.getD 0 0, u.outB2.getD 8 0, u.outF2.getD 0 0,
      u.vOut.getD 1 0, u.vOut.getD 2 0, u.postPtrs.getD 3 0, s.ann.length, u.refW.getD 3 0, u.refW.getD 4 0] =
      Assn.list pA s.argWords by rw [hMatch])
  sep_apply (show l131WorkVertsReadAssn s =
      Assn.list s.pInZ s.inZ * Assn.list s.pWLab s.wLab * Assn.list s.pCeV s.ceV *
      Assn.list s.pAnn s.ann * Assn.adj s.pVO s.pVD s.nC s.fV from rfl)
  sep_step from (s, pA, pVBuf, pVOut4)
  (try subst pNext)
  sep_apply (show Assn.list s.pInZ s.inZ * Assn.list s.pWLab s.wLab * Assn.list s.pCeV s.ceV *
      Assn.list s.pAnn s.ann * Assn.adj s.pVO s.pVD s.nC s.fV =
      l131WorkVertsReadAssn s from rfl)
  have hEnd : pVBuf + 3 * nG = u.pBuf + l131RunPhase4VertsSpace nG := by
    dsimp only [pVBuf, l131RunPhase4VertsSpace]; wr_omega
  sep_apply (show Assn.list pVOut4 [pVBuf + nG,
        (workVertsPref s.inZ (workVMarkList ⟨s.wLab, s.ceV, s.ann, s.nC, nG, s.fV⟩) nG).length,
        pVBuf + nG + nG, pVBuf + 3 * nG] =
      Assn.list pVOut4 [pVBuf + nG,
        (workVertsPref s.inZ (workVMarkList ⟨s.wLab, s.ceV, s.ann, s.nC, nG, s.fV⟩) nG).length,
        pVBuf + nG + nG, u.pBuf + l131RunPhase4VertsSpace nG] by rw [hEnd])
  have hcost : l131RunPhase4VertsCost s.wLab.length s.ceV.length s.ann.length
        (s.ann.map fun i => (s.fV i).length).sum nG ≥
      260 + l131Phase4WorkVertsCost s.wLab.length s.ceV.length s.ann.length
        (s.ann.map fun i => (s.fV i).length).sum nG + 120 := by
    dsimp only [l131RunPhase4VertsCost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase4VertsCost, s, nG] at *; wr_omega

end MinorDecomp.Wall
