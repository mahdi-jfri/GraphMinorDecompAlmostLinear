module

public import MinorDecomp.Wall.Lemma131RunPhase4A
public import MinorDecomp.Wall.Lemma131Phase4B
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-4B Glue Coordinators (Working Edges, Society, and Working Rendition) for Lemma 13.1

Composes the verified Phase-4A/4B edge, society, and working-rendition drivers of `Lemma131Phase4A`
and `Lemma131Phase4B` for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

- `l131FillWorkEdgesA`, `l131RunPhase4Edges`: runs `l131Phase4WorkEdgesAlloc` and
  `l131Phase4WorkEdges`, producing `edges_work`, `mWork`, `eToWork`, the `kAnn + 1` CSR edge
  buckets, and the allocated `pSwork` buffer.
- `l131FillEmitSocA`, `l131RunPhase4Soc`: runs `l131Phase4EmitSoc` into `pSwork`, emitting
  `S_work.encode`.
- `l131FillWorkRendMC`, `l131FillWorkRendOrd`, `l131RunPhase4Rend`: runs `l131Phase4WorkRend`,
  emitting `R_work.encode`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_r4b (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma r4b_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

private lemma offsets_len_r4b (n : ℕ) (f : ℕ → List ℕ) : (offsets n f).length = n + 1 := by
  simp [offsets]

private lemma offsets_one_r4b (k : ℕ) (f : ℕ → List ℕ) :
    (offsets (k + 1) f)[1]'(by simp [offsets]) = (f 0).length := by
  simp [offsets, start]

/-! ## 1. Working Edges & Buckets: `l131FillWorkEdgesA` and `l131RunPhase4Edges` -/

@[expose] public section

/-- Fill the 8-word `L131WorkEdgesInput.argWords` array `[mG, pCeE, ceELen, pAnn, kAnn, pEO, pED,
pCTG]` at `pA`. -/
wram_def l131FillWorkEdgesA (pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA) {
  a := mem[pMeta + 2]; mem[pA + 0] := a
  a := mem[p3B1 + 25]; mem[pA + 1] := a
  a := mem[p3B1 + 28]; mem[pA + 2] := a
  a := mem[p4Post + 11]; mem[pA + 3] := a
  a := mem[p4Post + 14]; mem[pA + 4] := a
  a := mem[pRef12 + 5]; mem[pA + 5] := a
  a := mem[pRef12 + 6]; mem[pA + 6] := a
  a := mem[pP2Ptr + 2]; mem[pA + 7] := a
  return 0
}

def l131FillWorkEdgesASpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (metaW, ptrW, refW, pePtrs, res3B, postPtrs, kAnn,
      pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA) args =>
    ⌜args = [pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA] ∧
      metaW.length = 11 ∧ ptrW.length = 10 ∧ refW.length = 12 ∧ pePtrs.length = 12 ∧
      res3B.length = 2 ∧ postPtrs.length = 6 ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧
      p3B1 + 29 < 2 ^ w ∧ p4Post + 15 < 2 ^ w ∧ pA + 8 < 2 ^ w⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] * Assn.free pA 8
  post := fun (metaW, ptrW, refW, pePtrs, res3B, postPtrs, kAnn,
      pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA) args ret =>
    ⌜args = [pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA] ∧ ret = 0⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
    Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] *
    Assn.list pA [metaW.getD 2 0, pePtrs.getD 10 0, res3B.getD 1 0, postPtrs.getD 3 0,
      kAnn, refW.getD 5 0, refW.getD 6 0, ptrW.getD 2 0]

def l131RunPhase4EdgesSpace (mG kAnn capS : ℕ) : ℕ :=
  19 + l131Phase4WorkEdgesSpace mG kAnn capS

/-- Bundled descriptor tables read by `l131RunPhase4Edges`. -/
def l131WorkEdgesDescAssn (pMeta pP2Ptr pRef12 p3B1 p4Post : ℕ)
    (metaW ptrW refW pePtrs res3B postPtrs : List ℕ) (kAnn : ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
  Assn.list (p3B1 + 15) pePtrs * Assn.list (p3B1 + 27) res3B *
  Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn]

/-- Bundled read-only arrays for `l131Phase4WorkEdges`. -/
def l131WorkEdgesReadAssn (s : L131WorkEdgesInput) : Assn :=
  Assn.list s.pCeE s.ceE * Assn.list s.pAnn s.ann *
  Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG

/-- Allocate and run `l131Phase4WorkEdges` inside `pBuf`, writing `pEPtrs` at `pBuf + 8` and
`[mWork]` at `pBuf + 18`, keeping `Assn.free pSwork capS` ready for `l131RunPhase4Soc`, and
returning `pNext`.
-/
wram_def l131RunPhase4Edges (fillWE eAllocP workEdgesP : ℕ)
    (pMeta, pP2Ptr, pRef12, p3B1, p4Post, capS, pBuf) {
  mG := mem[pMeta + 2]; kAnn := mem[p4Post + 14]
  pA := pBuf; pEPtrs := pBuf + 8; pMW := pBuf + 18; pEBuf := pBuf + 19
  tmp := fillWE(pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA)
  pNext := eAllocP(mG, kAnn, capS, pEBuf, pEPtrs)
  mW := workEdgesP(pA, pEPtrs)
  mem[pMW + 0] := mW
  return pNext
}

structure L131RunPhase4EdgesInput where
  we : L131WorkEdgesInput
  (pMeta pP2Ptr pRef12 p3B1 p4Post pBuf : ℕ)
  (metaW ptrW refW pePtrs res3B postPtrs : List ℕ)

def L131RunPhase4EdgesInput.ArgsMatch (u : L131RunPhase4EdgesInput) : Prop :=
  let s := u.we
  u.metaW.getD 2 0 = s.mG ∧ s.pBuf = u.pBuf + 19 ∧
  [u.metaW.getD 2 0, u.pePtrs.getD 10 0, u.res3B.getD 1 0, u.postPtrs.getD 3 0,
   s.ann.length, u.refW.getD 5 0, u.refW.getD 6 0, u.ptrW.getD 2 0] = s.argWords

def l131RunPhase4EdgesSpec (w : ℕ) : Spec L131RunPhase4EdgesInput where
  pre := fun u args =>
    let s := u.we; let k := s.ann.length
    ⌜args = [u.pMeta, u.pP2Ptr, u.pRef12, u.p3B1, u.p4Post, s.capS, u.pBuf] ∧
      u.metaW.length = 11 ∧ u.ptrW.length = 10 ∧ u.refW.length = 12 ∧ u.pePtrs.length = 12 ∧
      u.res3B.length = 2 ∧ u.postPtrs.length = 6 ∧ u.ArgsMatch ∧
      (∀ e ∈ s.ceE, e < s.mG) ∧
      (∀ i ∈ s.ann, i < s.nC ∧ ∀ j ∈ s.fE i, j < s.compEdgeToG.length ∧ s.compEdgeToG.getD j 0 < s.mG) ∧
      2 + k < 2 ^ w ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pP2Ptr + 10 < 2 ^ w ∧ u.pRef12 + 12 < 2 ^ w ∧
      u.p3B1 + 29 < 2 ^ w ∧ u.p4Post + 15 < 2 ^ w ∧
      u.pBuf + l131RunPhase4EdgesSpace s.mG k s.capS < 2 ^ w ∧
      s.pCeE + s.ceE.length < 2 ^ w ∧ s.pAnn + k < 2 ^ w ∧
      s.pEO + s.nC + 1 < 2 ^ w ∧ s.pED + start s.fE s.nC < 2 ^ w ∧
      s.pCTG + s.compEdgeToG.length < 2 ^ w⌝ *
    l131WorkEdgesDescAssn u.pMeta u.pP2Ptr u.pRef12 u.p3B1 u.p4Post
      u.metaW u.ptrW u.refW u.pePtrs u.res3B u.postPtrs k *
    l131WorkEdgesReadAssn s *
    Assn.free u.pBuf (l131RunPhase4EdgesSpace s.mG k s.capS)
  post := fun u args ret =>
    let s := u.we; let k := s.ann.length; let pEBuf := u.pBuf + 19
    let pEW := pEBuf + s.mG; let pETW := pEW + s.mG
    let pWBOff := pETW + s.mG + s.mG + 3
    let pWBDat := pWBOff + (k + 2) + (k + 1)
    let pSwork := pWBDat + s.mG
    let ow := workEOwnerList ⟨s.ceE, s.ann, s.nC, s.mG, s.fE, s.compEdgeToG⟩
    let es := workEdgesPref ow s.mG
    let ewOw := workEdgeOwners ow s.mG
    ⌜args = [u.pMeta, u.pP2Ptr, u.pRef12, u.p3B1, u.p4Post, s.capS, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase4EdgesSpace s.mG k s.capS⌝ *
    l131WorkEdgesDescAssn u.pMeta u.pP2Ptr u.pRef12 u.p3B1 u.p4Post
      u.metaW u.ptrW u.refW u.pePtrs u.res3B u.postPtrs k *
    l131WorkEdgesReadAssn s *
    Assn.list (u.pBuf + 8) (l131Phase4WorkEdgesPtrs s.mG k s.capS pEBuf) *
    Assn.list (u.pBuf + 18) [es.length] *
    Assn.list pEW es * Assn.list pETW (eToWorkFold ow s.mG s.mG) *
    Assn.adj pWBOff pWBDat (k + 1) (bucketList ewOw es.length) *
    Assn.free pSwork s.capS

def l131RunPhase4EdgesCost (ceELen kAnn totE mG : ℕ) : ℕ :=
  l131Phase4WorkEdgesCost ceELen kAnn totE mG + 680

/-! ## 2. Working Society: `l131FillEmitSocA` and `l131RunPhase4Soc` -/

/-- Fill the 7-word `L131EmitSocInput.argWords` array `[pG, pEW, mW, nW, pVTW, pOmW, lenW]` at `pA`.
-/
wram_def l131FillEmitSocA (pMeta, pP3Tr, p4Post, p4V, p4E, pA) {
  a := mem[pMeta + 0]; mem[pA + 0] := a
  a := mem[p4E + 9]; mem[pA + 1] := a
  a := mem[p4E + 18]; mem[pA + 2] := a
  a := mem[p4V + 11]; mem[pA + 3] := a
  a := mem[p4V + 12]; mem[pA + 4] := a
  a := mem[p4Post + 9]; mem[pA + 5] := a
  a := mem[pP3Tr + 11]; mem[pA + 6] := a
  return 0
}

def l131FillEmitSocASpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (metaW, outL, postPtrs, vOut4, ePtrs, mW,
      pMeta, pP3Tr, p4Post, p4V, p4E, pA) args =>
    ⌜args = [pMeta, pP3Tr, p4Post, p4V, p4E, pA] ∧
      metaW.length = 11 ∧ outL.length = 2 ∧ postPtrs.length = 6 ∧ vOut4.length = 4 ∧ ePtrs.length = 10 ∧
      pMeta + 11 < 2 ^ w ∧ pP3Tr + 12 < 2 ^ w ∧ p4Post + 15 < 2 ^ w ∧
      p4V + 14 < 2 ^ w ∧ p4E + 19 < 2 ^ w ∧ pA + 7 < 2 ^ w⌝ *
    Assn.list pMeta metaW * Assn.list (pP3Tr + 10) outL * Assn.list (p4Post + 8) postPtrs *
    Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs * Assn.list (p4E + 18) [mW] * Assn.free pA 7
  post := fun (metaW, outL, postPtrs, vOut4, ePtrs, mW,
      pMeta, pP3Tr, p4Post, p4V, p4E, pA) args ret =>
    ⌜args = [pMeta, pP3Tr, p4Post, p4V, p4E, pA] ∧ ret = 0⌝ *
    Assn.list pMeta metaW * Assn.list (pP3Tr + 10) outL * Assn.list (p4Post + 8) postPtrs *
    Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs * Assn.list (p4E + 18) [mW] *
    Assn.list pA [metaW.getD 0 0, ePtrs.getD 1 0, mW, vOut4.getD 1 0, vOut4.getD 2 0,
      postPtrs.getD 1 0, outL.getD 1 0]

/-- Bundled descriptor tables read by `l131RunPhase4Soc`. -/
def l131EmitSocDescAssn (pMeta pP3Tr p4Post p4V p4E : ℕ)
    (metaW outL postPtrs vOut4 ePtrs : List ℕ) (mW : ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list (pP3Tr + 10) outL * Assn.list (p4Post + 8) postPtrs *
  Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs * Assn.list (p4E + 18) [mW]

/-- Bundled read-only arrays for `l131Phase4EmitSoc`. -/
def l131EmitSocReadAssn (s : L131EmitSocInput) : Assn :=
  Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
  Assn.list s.pVTW s.vToWork * Assn.list s.pOmW s.omW

/-- Fill `pA` at `pBuf` (7 words), emit `S_work.encode` into `pSwork = mem[p4E + 16]`, write
`[pSwork, lenS]` at `pBuf + 7`, and return `pBuf + 9`. -/
wram_def l131RunPhase4Soc (fillSoc emitSocP : ℕ) (pMeta, pP3Tr, p4Post, p4V, p4E, pBuf) {
  pSwork := mem[p4E + 16]
  pA := pBuf; pOutS := pBuf + 7
  tmp := fillSoc(pMeta, pP3Tr, p4Post, p4V, p4E, pA)
  lenS := emitSocP(pA, pSwork)
  mem[pOutS + 0] := pSwork; mem[pOutS + 1] := lenS
  pNext := pBuf + 9
  return pNext
}

structure L131RunPhase4SocInput where
  es : L131EmitSocInput
  (pSwork pMeta pP3Tr p4Post p4V p4E pBuf : ℕ)
  (metaW outL postPtrs vOut4 ePtrs : List ℕ)

def L131RunPhase4SocInput.ArgsMatch (u : L131RunPhase4SocInput) : Prop :=
  u.ePtrs.getD 8 0 = u.pSwork ∧
  [u.metaW.getD 0 0, u.ePtrs.getD 1 0, u.es.edges_work.length, u.vOut4.getD 1 0,
   u.vOut4.getD 2 0, u.postPtrs.getD 1 0, u.outL.getD 1 0] = u.es.argWords

def l131RunPhase4SocSpec (w : ℕ) : Spec L131RunPhase4SocInput where
  pre := fun u args =>
    let s := u.es
    let len := 2 + 2 * s.edges_work.length + s.omW.length + 1
    ⌜args = [u.pMeta, u.pP3Tr, u.p4Post, u.p4V, u.p4E, u.pBuf] ∧
      u.metaW.length = 11 ∧ u.outL.length = 2 ∧ u.postPtrs.length = 6 ∧
      u.vOut4.length = 4 ∧ u.ePtrs.length = 10 ∧ u.ArgsMatch ∧
      s.G.IsValid ∧ s.vToWork.length = s.G.n ∧
      (∀ e ∈ s.edges_work, (s.G.edge e).1 ∈ s.vs_work ∧ (s.G.edge e).2 ∈ s.vs_work) ∧
      (∀ v ∈ s.omW, v < s.G.n ∧ v ∈ s.vs_work) ∧
      (∀ v ∈ s.vs_work, s.vToWork.getD v 0 = s.vs_work.idxOf v) ∧
      len ≤ s.capS ∧ s.vs_work.length < 2 ^ w ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧ u.p4Post + 15 < 2 ^ w ∧
      u.p4V + 14 < 2 ^ w ∧ u.p4E + 19 < 2 ^ w ∧ u.pBuf + 9 < 2 ^ w ∧
      s.pG + s.G.encode.length < 2 ^ w ∧ s.pEW + s.edges_work.length < 2 ^ w ∧
      s.pVTW + s.G.n < 2 ^ w ∧ s.pOmW + s.omW.length < 2 ^ w ∧ u.pSwork + s.capS < 2 ^ w⌝ *
    l131EmitSocDescAssn u.pMeta u.pP3Tr u.p4Post u.p4V u.p4E
      u.metaW u.outL u.postPtrs u.vOut4 u.ePtrs s.edges_work.length *
    l131EmitSocReadAssn s *
    Assn.free u.pSwork s.capS * Assn.free u.pBuf 9
  post := fun u args ret =>
    let s := u.es
    let Sw := concreteWorkSociety s.G s.vs_work s.edges_work s.omW
    let len := 2 + 2 * s.edges_work.length + s.omW.length + 1
    ⌜args = [u.pMeta, u.pP3Tr, u.p4Post, u.p4V, u.p4E, u.pBuf] ∧ ret = u.pBuf + 9⌝ *
    l131EmitSocDescAssn u.pMeta u.pP3Tr u.p4Post u.p4V u.p4E
      u.metaW u.outL u.postPtrs u.vOut4 u.ePtrs s.edges_work.length *
    l131EmitSocReadAssn s *
    Assn.list (u.pBuf + 7) [u.pSwork, len] *
    Assn.list u.pSwork Sw.encode

def l131RunPhase4SocCost (mW lenW : ℕ) : ℕ :=
  emitWorkSocietyCost mW lenW + 520

/-! ## 3. Working Rendition: `l131FillWorkRendMC`, `l131FillWorkRendOrd`, and `l131RunPhase4Rend` -/

/-- Fill `pM7` (7 words) and `pC7` (7 words) for `l131Phase4WorkRend`, reading `(fE 0).length` from
`mem[pWBO + 1]`. -/
wram_def l131FillWorkRendMC (pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7) {
  a := mem[p4P2 + 27]; mem[pM7 + 0] := a
  a := mem[p4P2 + 28]; mem[pM7 + 1] := a
  a := mem[p4P2 + 29]; mem[pM7 + 2] := a
  a := mem[p4P2 + 30]; mem[pM7 + 3] := a
  a := mem[p4P2 + 32]; mem[pM7 + 4] := a
  a := mem[p4P2 + 33]; mem[pM7 + 5] := a
  a := mem[p4P2 + 34]; mem[pM7 + 6] := a
  a := mem[p3B1 + 16]; mem[pC7 + 0] := a
  a := mem[pP3Tr + 10]; mem[pC7 + 1] := a
  a := mem[pVOut + 1]; mem[pC7 + 2] := a
  a := mem[pVOut + 2]; mem[pC7 + 3] := a
  a := mem[p4E + 15]; mem[pC7 + 4] := a
  pWBO := mem[p4E + 13]; a := mem[pWBO + 1]; mem[pC7 + 5] := a
  a := mem[p4Post + 14]; mem[pC7 + 6] := a
  return 0
}

def l131FillWorkRendMCSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × (ℕ → List ℕ) ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (outL, pePtrs, vOut, outB2, outF2, ePtrs, kAnn, fE,
      pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7) args =>
    let pWBO := ePtrs.getD 5 0
    ⌜args = [pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7] ∧
      outL.length = 2 ∧ pePtrs.length = 12 ∧ vOut.length = 4 ∧
      outB2.length = 10 ∧ outF2.length = 3 ∧ ePtrs.length = 10 ∧
      pP3Tr + 12 < 2 ^ w ∧ p3B1 + 29 < 2 ^ w ∧ pVOut + 4 < 2 ^ w ∧
      p4P2 + 35 < 2 ^ w ∧ p4Post + 15 < 2 ^ w ∧ p4E + 19 < 2 ^ w ∧
      pWBO + (kAnn + 1) + 1 < 2 ^ w ∧ pM7 + 7 < 2 ^ w ∧ pC7 + 7 < 2 ^ w⌝ *
    Assn.list (pP3Tr + 10) outL * Assn.list (p3B1 + 15) pePtrs * Assn.list pVOut vOut *
    Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
    Assn.list (p4Post + 14) [kAnn] * Assn.list (p4E + 8) ePtrs *
    Assn.list pWBO (offsets (kAnn + 1) fE) * Assn.free pM7 7 * Assn.free pC7 7
  post := fun (outL, pePtrs, vOut, outB2, outF2, ePtrs, kAnn, fE,
      pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7) args ret =>
    let pWBO := ePtrs.getD 5 0
    ⌜args = [pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7] ∧ ret = 0⌝ *
    Assn.list (pP3Tr + 10) outL * Assn.list (p3B1 + 15) pePtrs * Assn.list pVOut vOut *
    Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
    Assn.list (p4Post + 14) [kAnn] * Assn.list (p4E + 8) ePtrs *
    Assn.list pWBO (offsets (kAnn + 1) fE) *
    Assn.list pM7 [outB2.getD 5 0, outB2.getD 6 0, outB2.getD 7 0, outB2.getD 8 0,
      outF2.getD 0 0, outF2.getD 1 0, outF2.getD 2 0] *
    Assn.list pC7 [pePtrs.getD 1 0, outL.getD 0 0, vOut.getD 1 0, vOut.getD 2 0,
      ePtrs.getD 7 0, (fE 0).length, kAnn]

/-- Fill `pOrd10` (10 words) for `l131Phase4WorkRend`. -/
wram_def l131FillWorkRendOrd (pRef12, p4Post, p4V, p4E, pOrd10) {
  a := mem[p4Post + 11]; mem[pOrd10 + 0] := a
  a := mem[p4Post + 14]; mem[pOrd10 + 1] := a
  a := mem[pRef12 + 1]; mem[pOrd10 + 2] := a
  a := mem[pRef12 + 2]; mem[pOrd10 + 3] := a
  a := mem[pRef12 + 3]; mem[pOrd10 + 4] := a
  a := mem[pRef12 + 4]; mem[pOrd10 + 5] := a
  a := mem[p4E + 13]; mem[pOrd10 + 6] := a
  a := mem[p4E + 15]; mem[pOrd10 + 7] := a
  a := mem[p4Post + 12]; mem[pOrd10 + 8] := a
  a := mem[p4V + 12]; mem[pOrd10 + 9] := a
  return 0
}

def l131FillWorkRendOrdSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (refW, postPtrs, kAnn, vOut4, ePtrs, pRef12, p4Post, p4V, p4E, pOrd10) args =>
    ⌜args = [pRef12, p4Post, p4V, p4E, pOrd10] ∧
      refW.length = 12 ∧ postPtrs.length = 6 ∧ vOut4.length = 4 ∧ ePtrs.length = 10 ∧
      pRef12 + 12 < 2 ^ w ∧ p4Post + 15 < 2 ^ w ∧ p4V + 14 < 2 ^ w ∧ p4E + 19 < 2 ^ w ∧
      pOrd10 + 10 < 2 ^ w⌝ *
    Assn.list pRef12 refW * Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] *
    Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs * Assn.free pOrd10 10
  post := fun (refW, postPtrs, kAnn, vOut4, ePtrs, pRef12, p4Post, p4V, p4E, pOrd10) args ret =>
    ⌜args = [pRef12, p4Post, p4V, p4E, pOrd10] ∧ ret = 0⌝ *
    Assn.list pRef12 refW * Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] *
    Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs *
    Assn.list pOrd10 [postPtrs.getD 3 0, kAnn, refW.getD 1 0, refW.getD 2 0, refW.getD 3 0,
      refW.getD 4 0, ePtrs.getD 5 0, ePtrs.getD 7 0, postPtrs.getD 4 0, vOut4.getD 2 0]

def l131RunPhase4RendSpace (capR : ℕ) : ℕ :=
  26 + capR

/-- Bundled descriptor tables read by `l131RunPhase4Rend`. -/
def l131WorkRendDescAssn (pRef12 pP3Tr p3B1 pVOut p4P2 p4Post p4V p4E : ℕ)
    (refW outL pePtrs vOut outB2 outF2 postPtrs vOut4 ePtrs : List ℕ) (kAnn : ℕ) : Assn :=
  Assn.list pRef12 refW * Assn.list (pP3Tr + 10) outL * Assn.list (p3B1 + 15) pePtrs *
  Assn.list pVOut vOut * Assn.list (p4P2 + 22) outB2 * Assn.list (p4P2 + 32) outF2 *
  Assn.list (p4Post + 8) postPtrs * Assn.list (p4Post + 14) [kAnn] *
  Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs

/-- Bundled read-only arrays for `l131Phase4WorkRend`. -/
def l131WorkRendReadAssn (s : L131WorkRendInput) : Assn :=
  l131MapPrefixAssn s.pWT0 s.pWT1 s.pWT2 s.pWLab s.M_work0 *
  Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pAnn s.idxs *
  Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
  Assn.adj s.pWBO s.pWBD (s.idxs.length + 1) s.fE *
  Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork

/-- Fill `pM7, pC7, pOrd10` and invoke `l131Phase4WorkRend` into `pRwork = pBuf + 26`, writing
`[pRwork, lenR]` at `pBuf + 24` and returning `pRwork + capR`. -/
wram_def l131RunPhase4Rend (fillMC fillOrd workRendP : ℕ)
    (pRef12, pP3Tr, p3B1, pVOut, p4P2, p4Post, p4V, p4E, capR, pBuf) {
  pM7 := pBuf; pC7 := pBuf + 7; pOrd10 := pBuf + 14; pOutR := pBuf + 24; pRwork := pBuf + 26
  tmp := fillMC(pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7)
  tmp := fillOrd(pRef12, p4Post, p4V, p4E, pOrd10)
  lenR := workRendP(pM7, pC7, pOrd10, pRwork)
  mem[pOutR + 0] := pRwork; mem[pOutR + 1] := lenR
  pNext := pRwork + capR
  return pNext
}

structure L131RunPhase4RendInput where
  wr : L131WorkRendInput
  (pRef12 pP3Tr p3B1 pVOut p4P2 p4Post p4V p4E pBuf : ℕ)
  (refW outL pePtrs vOut outB2 outF2 postPtrs vOut4 ePtrs : List ℕ)

def L131RunPhase4RendInput.ArgsMatch (u : L131RunPhase4RendInput) : Prop :=
  let s := u.wr; let k := s.idxs.length
  u.ePtrs.getD 5 0 = s.pWBO ∧
  [u.outB2.getD 5 0, u.outB2.getD 6 0, u.outB2.getD 7 0, u.outB2.getD 8 0,
   u.outF2.getD 0 0, u.outF2.getD 1 0, u.outF2.getD 2 0] =
    [s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.M_work0.F, s.outerW, s.fEW] ∧
  [u.pePtrs.getD 1 0, u.outL.getD 0 0, u.vOut.getD 1 0, u.vOut.getD 2 0,
   u.ePtrs.getD 7 0, (s.fE 0).length, k] =
    [s.pOm, s.omE.length, s.pCV, s.ceV.length, s.pWBD, (s.fE 0).length, k] ∧
  [u.postPtrs.getD 3 0, k, u.refW.getD 1 0, u.refW.getD 2 0, u.refW.getD 3 0,
   u.refW.getD 4 0, u.ePtrs.getD 5 0, u.ePtrs.getD 7 0, u.postPtrs.getD 4 0, u.vOut4.getD 2 0] =
    [s.pAnn, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pWBO, s.pWBD, s.pCF2, s.pVTW]

def l131RunPhase4RendSpec (w : ℕ) : Spec L131RunPhase4RendInput where
  pre := fun u args =>
    let s := u.wr; let k := s.idxs.length
    ⌜args = [u.pRef12, u.pP3Tr, u.p3B1, u.pVOut, u.p4P2, u.p4Post, u.p4V, u.p4E, s.capR, u.pBuf] ∧
      u.refW.length = 12 ∧ u.outL.length = 2 ∧ u.pePtrs.length = 12 ∧ u.vOut.length = 4 ∧
      u.outB2.length = 10 ∧ u.outF2.length = 3 ∧ u.postPtrs.length = 6 ∧
      u.vOut4.length = 4 ∧ u.ePtrs.length = 10 ∧ u.ArgsMatch ∧
      (∀ z : Fin s.M_work0.F, ∃ v, s.M_work0.lab z = some v ∧
        v < s.vToWork.length ∧ s.vToWork.getD v 0 + 1 < 2 ^ w) ∧
      (∀ v ∈ s.omE, v < s.vToWork.length) ∧ (∀ v ∈ s.ceV, v < s.vToWork.length) ∧
      s.outerW < 2 ^ w ∧ k + 1 < 2 ^ w ∧ s.fEW < 2 ^ w ∧
      s.cellFace.length = s.nC ∧
      (∀ i ∈ s.idxs, i < s.nC ∧
        (∀ v ∈ s.fP i, v < s.vToWork.length) ∧
        (∀ v ∈ s.fV i, v < s.vToWork.length) ∧
        s.cellFace.getD i 0 < 2 ^ w) ∧
      s.fullEnc.length ≤ s.capR ∧
      u.pRef12 + 12 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧ u.p3B1 + 29 < 2 ^ w ∧
      u.pVOut + 4 < 2 ^ w ∧ u.p4P2 + 35 < 2 ^ w ∧ u.p4Post + 15 < 2 ^ w ∧
      u.p4V + 14 < 2 ^ w ∧ u.p4E + 19 < 2 ^ w ∧ u.pBuf + l131RunPhase4RendSpace s.capR < 2 ^ w ∧
      s.pWT0 + s.M_work0.F < 2 ^ w ∧ s.pWT1 + s.M_work0.F < 2 ^ w ∧
      s.pWT2 + s.M_work0.F < 2 ^ w ∧ s.pWLab + s.M_work0.F < 2 ^ w ∧
      s.pOm + s.omE.length < 2 ^ w ∧ s.pCV + s.ceV.length < 2 ^ w ∧
      s.pAnn + k < 2 ^ w ∧ s.pPO + s.nC + 1 < 2 ^ w ∧ s.pPD + start s.fP s.nC < 2 ^ w ∧
      s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w ∧
      s.pWBO + (k + 1) + 1 < 2 ^ w ∧ s.pWBD + start s.fE (k + 1) < 2 ^ w ∧
      s.pCF2 + s.nC < 2 ^ w ∧ s.pVTW + s.vToWork.length < 2 ^ w⌝ *
    l131WorkRendDescAssn u.pRef12 u.pP3Tr u.p3B1 u.pVOut u.p4P2 u.p4Post u.p4V u.p4E
      u.refW u.outL u.pePtrs u.vOut u.outB2 u.outF2 u.postPtrs u.vOut4 u.ePtrs k *
    l131WorkRendReadAssn s *
    Assn.free u.pBuf (l131RunPhase4RendSpace s.capR)
  post := fun u args ret =>
    let s := u.wr; let k := s.idxs.length; let pRwork := u.pBuf + 26
    ⌜args = [u.pRef12, u.pP3Tr, u.p3B1, u.pVOut, u.p4P2, u.p4Post, u.p4V, u.p4E, s.capR, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase4RendSpace s.capR⌝ *
    l131WorkRendDescAssn u.pRef12 u.pP3Tr u.p3B1 u.pVOut u.p4P2 u.p4Post u.p4V u.p4E
      u.refW u.outL u.pePtrs u.vOut u.outB2 u.outF2 u.postPtrs u.vOut4 u.ePtrs k *
    l131WorkRendReadAssn s *
    Assn.list (u.pBuf + 24) [pRwork, s.fullEnc.length] *
    Assn.list pRwork s.fullEnc

def l131RunPhase4RendCost (capR kAnn : ℕ) : ℕ :=
  l131Phase4WorkRendCost capR kAnn + 780

end

/-! ## 4. Proofs -/

public theorem l131FillWorkEdgesA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillWorkEdgesA) :
    Meets w p f ((l131FillWorkEdgesASpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨metaW, ptrW, refW, pePtrs, res3B, postPtrs, kAnn,
      pMeta, pP2Ptr, pRef12, p3B1, p4Post, pA⟩ with
    hmL hpL hrL hpeL hresL hppL hpM hpP hpR hp3B hp4Post hpA
  rcases metaW with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hmL; done)
  rcases ptrW with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨q9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpL; done)
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases res3B with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  all_goals try (simp at hresL; done)
  rcases postPtrs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hppL; done)
  sep_apply (show Assn.free pA 8 =
      Assn.list pA (List.replicate 4 0) * Assn.list (pA + 4) (List.replicate 4 0) by
    have := free_split_r4b pA 4 4; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pA [m2, e10, s1, t3] * Assn.list (pA + 4) [kAnn, r5, r6, q2] =
      Assn.list pA [m2, e10, s1, t3, kAnn, r5, r6, q2] by
    rw [show pA + 4 = pA + ([m2, e10, s1, t3] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase4Edges_meets {w : ℕ} {p : Program} {f fillWE eAllocP workEdgesP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4Edges fillWE eAllocP workEdgesP))
    (hFW : Meets w p fillWE ((l131FillWorkEdgesASpec w).withCost fun _ _ => 220))
    (hEA : Meets w p eAllocP ((l131Phase4WorkEdgesAllocSpec w).withCost fun _ _ => 280))
    (hWE : Meets w p workEdgesP ((l131Phase4WorkEdgesSpec w).withCost fun (s, _, _) _ =>
      l131Phase4WorkEdgesCost s.ceE.length s.ann.length
        (s.ann.map fun i => (s.fE i).length).sum s.mG)) :
    Meets w p f ((l131RunPhase4EdgesSpec w).withCost fun u _ =>
      l131RunPhase4EdgesCost u.we.ceE.length u.we.ann.length
        (u.we.ann.map fun i => (u.we.fE i).length).sum u.we.mG) := by
  sep_enter u with hmL hpL hrL hpeL hresL hppL hMatch hce hann h2k
    hpM hpP hpR hp3B hp4Post hpBuf hpCE hpAnn hpEO hpED hpCTG
  apply r4b_hide_post; intro Q' hQ'
  wr_set s := u.we; wr_set k := s.ann.length
  wr_set pA := u.pBuf; wr_set pEPtrs := u.pBuf + 8; wr_set pMW := u.pBuf + 18; wr_set pEBuf := u.pBuf + 19
  wr_set pWEOw := pEBuf; wr_set pEW := pWEOw + s.mG; wr_set pETW := pEW + s.mG
  wr_set pEWOw := pETW + s.mG; wr_set pB3 := pEWOw + s.mG; wr_set pWBOff := pB3 + 3
  wr_set pWBCur := pWBOff + (k + 2); wr_set pWBDat := pWBCur + (k + 1); wr_set pSwork := pWBDat + s.mG
  have hm2 : u.metaW[2]'(by wr_omega) = s.mG := by rw [← List.getD_eq_getElem]; exact hMatch.1
  have hpBuf_eq : s.pBuf = pEBuf := hMatch.2.1
  have hpEB_lt : pEBuf + l131Phase4WorkEdgesSpace s.mG k s.capS < 2 ^ w := by
    dsimp only [pEBuf, l131RunPhase4EdgesSpace] at hpBuf ⊢; wr_omega
  have hpA_lt : pA + 8 < 2 ^ w := by dsimp only [pA, l131RunPhase4EdgesSpace] at hpBuf ⊢; wr_omega
  have hpEP_lt : pEPtrs + 10 < 2 ^ w := by dsimp only [pEPtrs, l131RunPhase4EdgesSpace] at hpBuf ⊢; wr_omega
  dsimp only [k] at h2k hpBuf hpAnn hpEB_lt
  have hpEB_s : s.pBuf + l131Phase4WorkEdgesSpace s.mG s.ann.length s.capS < 2 ^ w :=
    hpBuf_eq.symm ▸ hpEB_lt
  have hBnds := And.intro h2k (And.intro hpM (And.intro hpP (And.intro hpR (And.intro hp3B
    (And.intro hp4Post (And.intro hpBuf (And.intro hpCE (And.intro hpAnn (And.intro hpEO
      (And.intro hpED (And.intro hpCTG (And.intro hpEB_lt (And.intro hpEB_s
        (And.intro hpA_lt hpEP_lt))))))))))))))
  clear h2k hpM hpP hpR hp3B hp4Post hpBuf hpCE hpAnn hpEO hpED hpCTG hpEB_lt hpEB_s hpA_lt hpEP_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase4EdgesSpace s.mG k s.capS) =
      Assn.free pA 8 * Assn.free pEPtrs 10 * Assn.free pMW 1 *
      Assn.free pEBuf (l131Phase4WorkEdgesSpace s.mG k s.capS) by
    rw [show l131RunPhase4EdgesSpace s.mG k s.capS =
        8 + (10 + (1 + l131Phase4WorkEdgesSpace s.mG k s.capS)) by
      dsimp only [l131RunPhase4EdgesSpace]; wr_omega]
    simp only [free_split_r4b, mul_assoc]
    have h1 : u.pBuf + 8 + 10 = pMW := by wr_omega
    have h2 : pMW + 1 = pEBuf := by wr_omega
    simp only [h1, h2]; rfl)
  sep_apply (show l131WorkEdgesDescAssn u.pMeta u.pP2Ptr u.pRef12 u.p3B1 u.p4Post
        u.metaW u.ptrW u.refW u.pePtrs u.res3B u.postPtrs k =
      Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pRef12 u.refW *
      Assn.list (u.p3B1 + 15) u.pePtrs * Assn.list (u.p3B1 + 27) u.res3B *
      Assn.list (u.p4Post + 8) u.postPtrs * Assn.list (u.p4Post + 14) [k] from rfl)
  sep_step; subst mG; rw [hm2]
  sep_step; (try subst kAnn)
  clear hm2
  sep_step; sep_step; sep_step; sep_step
  sep_step from (u.metaW, u.ptrW, u.refW, u.pePtrs, u.res3B, u.postPtrs, k,
    u.pMeta, u.pP2Ptr, u.pRef12, u.p3B1, u.p4Post, pA)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pRef12 u.refW *
      Assn.list (u.p3B1 + 15) u.pePtrs * Assn.list (u.p3B1 + 27) u.res3B *
      Assn.list (u.p4Post + 8) u.postPtrs * Assn.list (u.p4Post + 14) [k] =
      l131WorkEdgesDescAssn u.pMeta u.pP2Ptr u.pRef12 u.p3B1 u.p4Post
        u.metaW u.ptrW u.refW u.pePtrs u.res3B u.postPtrs k from rfl)
  sep_step from (s.mG, s.ann.length, s.capS, pEBuf, pEPtrs)
  (try subst pNext)
  sep_apply (show Assn.list pA [u.metaW.getD 2 0, u.pePtrs.getD 10 0, u.res3B.getD 1 0,
      u.postPtrs.getD 3 0, k, u.refW.getD 5 0, u.refW.getD 6 0, u.ptrW.getD 2 0] =
      Assn.list pA s.argWords by rw [hMatch.2.2])
  sep_apply (show l131WorkEdgesReadAssn s =
      Assn.list s.pCeE s.ceE * Assn.list s.pAnn s.ann *
      Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG from rfl)
  sep_apply (show Assn.free pEBuf (l131Phase4WorkEdgesSpace s.mG k s.capS) =
      Assn.free pWEOw s.mG * Assn.free pEW s.mG * Assn.free pETW s.mG * Assn.free pEWOw s.mG *
      Assn.free pB3 3 * Assn.free pWBOff (k + 2) * Assn.free pWBCur (k + 1) *
      Assn.free pWBDat s.mG * Assn.free pSwork s.capS by
    rw [show l131Phase4WorkEdgesSpace s.mG k s.capS =
        s.mG + (s.mG + (s.mG + (s.mG + (3 + ((k + 2) + ((k + 1) + (s.mG + s.capS))))))) by
      dsimp only [l131Phase4WorkEdgesSpace]; wr_omega]
    simp only [free_split_r4b, mul_assoc]; rfl)
  sep_apply (show Assn.list pEPtrs (l131Phase4WorkEdgesPtrs s.mG s.ann.length s.capS pEBuf) =
      Assn.list pEPtrs (l131Phase4WorkEdgesPtrs s.mG s.ann.length s.capS s.pBuf) by rw [hpBuf_eq])
  sep_apply (show Assn.free pWEOw s.mG * Assn.free pEW s.mG * Assn.free pETW s.mG * Assn.free pEWOw s.mG *
        Assn.free pB3 3 * Assn.free pWBOff (k + 2) * Assn.free pWBCur (k + 1) * Assn.free pWBDat s.mG =
      Assn.free s.pBuf s.mG * Assn.free (s.pBuf + s.mG) s.mG *
      Assn.free (s.pBuf + s.mG + s.mG) s.mG * Assn.free (s.pBuf + s.mG + s.mG + s.mG) s.mG *
      Assn.free (s.pBuf + s.mG + s.mG + s.mG + s.mG) 3 *
      Assn.free (s.pBuf + s.mG + s.mG + s.mG + s.mG + 3) (k + 2) *
      Assn.free (s.pBuf + s.mG + s.mG + s.mG + s.mG + 3 + (k + 2)) (k + 1) *
      Assn.free (s.pBuf + s.mG + s.mG + s.mG + s.mG + 3 + (k + 2) + (k + 1)) s.mG by
    rw [hpBuf_eq])
  sep_step from (s, pA, pEPtrs)
  (try subst mW)
  sep_apply (show Assn.list s.pCeE s.ceE * Assn.list s.pAnn s.ann *
      Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG =
      l131WorkEdgesReadAssn s from rfl)
  sep_apply (show Assn.free pMW 1 = Assn.list pMW (List.replicate 1 0) from rfl)
  sep_step
  have hcost : l131RunPhase4EdgesCost s.ceE.length k (s.ann.map fun i => (s.fE i).length).sum s.mG ≥
      220 + 280 + l131Phase4WorkEdgesCost s.ceE.length k (s.ann.map fun i => (s.fE i).length).sum s.mG + 160 := by
    dsimp only [l131RunPhase4EdgesCost]; wr_omega
  rw [hpBuf_eq]
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase4EdgesCost, s, k] at *; wr_omega
  · dsimp only [pA, pEBuf, l131RunPhase4EdgesSpace, s]; exact Nat.add_assoc _ _ _

public theorem l131FillEmitSocA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillEmitSocA) :
    Meets w p f ((l131FillEmitSocASpec w).withCost fun _ _ => 200) := by
  sep_enter ⟨metaW, outL, postPtrs, vOut4, ePtrs, mW,
      pMeta, pP3Tr, p4Post, p4V, p4E, pA⟩ with
    hmL holL hppL hvo4L hepL hpM hpTr hp4Post hp4V hp4E hpA
  rcases metaW with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hmL; done)
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases postPtrs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hppL; done)
  rcases vOut4 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvo4L; done)
  rcases ePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hepL; done)
  sep_apply (show Assn.free pA 7 =
      Assn.list pA (List.replicate 4 0) * Assn.list (pA + 4) (List.replicate 3 0) by
    have := free_split_r4b pA 4 3; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pA [m0, e1, mW, v1] * Assn.list (pA + 4) [v2, t1, l1] =
      Assn.list pA [m0, e1, mW, v1, v2, t1, l1] by
    rw [show pA + 4 = pA + ([m0, e1, mW, v1] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase4Soc_meets {w : ℕ} {p : Program} {f fillSoc emitSocP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4Soc fillSoc emitSocP))
    (hFS : Meets w p fillSoc ((l131FillEmitSocASpec w).withCost fun _ _ => 200))
    (hES : Meets w p emitSocP ((l131Phase4EmitSocSpec w).withCost fun (s, _, _) _ =>
      emitWorkSocietyCost s.edges_work.length s.omW.length + 180)) :
    Meets w p f ((l131RunPhase4SocSpec w).withCost fun u _ =>
      l131RunPhase4SocCost u.es.edges_work.length u.es.omW.length) := by
  sep_enter u with hmL holL hppL hvo4L hepL hMatch hG hvtwL heMem homMem hvtwEq hcap hnwW
    hpM hpTr hp4Post hp4V hp4E hpBuf hpG hpEW hpVTW hpOm hpS
  apply r4b_hide_post; intro Q' hQ'
  wr_set s := u.es; wr_set pA := u.pBuf; wr_set pOutS := u.pBuf + 7
  have hep8 : u.ePtrs[8]'(by wr_omega) = u.pSwork := by rw [← List.getD_eq_getElem]; exact hMatch.1
  have hpA_lt : pA + 7 < 2 ^ w := by dsimp only [pA] at hpBuf ⊢; wr_omega
  have hBnds := And.intro hcap (And.intro hnwW (And.intro hpM (And.intro hpTr (And.intro hp4Post
    (And.intro hp4V (And.intro hp4E (And.intro hpBuf (And.intro hpG (And.intro hpEW
      (And.intro hpVTW (And.intro hpOm (And.intro hpS hpA_lt))))))))))))
  clear hcap hnwW hpM hpTr hp4Post hp4V hp4E hpBuf hpG hpEW hpVTW hpOm hpS hpA_lt
  sep_apply (show Assn.free u.pBuf 9 = Assn.free pA 7 * Assn.free pOutS 2 by
    have := free_split_r4b u.pBuf 7 2; simpa [pA, pOutS] using this)
  sep_apply (show l131EmitSocDescAssn u.pMeta u.pP3Tr u.p4Post u.p4V u.p4E
        u.metaW u.outL u.postPtrs u.vOut4 u.ePtrs s.edges_work.length =
      Assn.list u.pMeta u.metaW * Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.p4Post + 8) u.postPtrs *
      Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs *
      Assn.list (u.p4E + 18) [s.edges_work.length] from rfl)
  sep_step; subst pSwork; rw [hep8]
  clear hep8
  sep_step; sep_step
  sep_step from (u.metaW, u.outL, u.postPtrs, u.vOut4, u.ePtrs, s.edges_work.length,
    u.pMeta, u.pP3Tr, u.p4Post, u.p4V, u.p4E, pA)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.p4Post + 8) u.postPtrs *
      Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs *
      Assn.list (u.p4E + 18) [s.edges_work.length] =
      l131EmitSocDescAssn u.pMeta u.pP3Tr u.p4Post u.p4V u.p4E
        u.metaW u.outL u.postPtrs u.vOut4 u.ePtrs s.edges_work.length from rfl)
  sep_apply (show Assn.list pA [u.metaW.getD 0 0, u.ePtrs.getD 1 0, s.edges_work.length,
      u.vOut4.getD 1 0, u.vOut4.getD 2 0, u.postPtrs.getD 1 0, u.outL.getD 1 0] =
      Assn.list pA s.argWords by rw [hMatch.2])
  sep_apply (show l131EmitSocReadAssn s =
      Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
      Assn.list s.pVTW s.vToWork * Assn.list s.pOmW s.omW from rfl)
  sep_step from (s, pA, u.pSwork)
  (try subst lenS)
  sep_apply (show Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
      Assn.list s.pVTW s.vToWork * Assn.list s.pOmW s.omW = l131EmitSocReadAssn s from rfl)
  sep_apply (show Assn.free pOutS 2 = Assn.list pOutS (List.replicate 2 0) from rfl)
  sep_step; sep_step; sep_step
  have hcost : l131RunPhase4SocCost s.edges_work.length s.omW.length ≥
      200 + (emitWorkSocietyCost s.edges_work.length s.omW.length + 180) + 120 := by
    dsimp only [l131RunPhase4SocCost]; wr_omega
  subst hQ'
  sep_step

public theorem l131FillWorkRendMC_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillWorkRendMC) :
    Meets w p f ((l131FillWorkRendMCSpec w).withCost fun _ _ => 320) := by
  sep_enter ⟨outL, pePtrs, vOut, outB2, outF2, ePtrs, kAnn, fE,
      pP3Tr, p3B1, pVOut, p4P2, p4Post, p4E, pM7, pC7⟩ with
    holL hpeL hvoL hob2L hof2L hepL hpTr hp3B hpVO hp4P2 hp4Post hp4E hpWBO hpM7 hpC7
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases vOut with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvoL; done)
  rcases outB2 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hob2L; done)
  rcases outF2 with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩
  all_goals try (simp at hof2L; done)
  rcases ePtrs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hepL; done)
  have hpWBO' : u5 + (kAnn + 1) + 1 < 2 ^ w := hpWBO
  sep_apply (show Assn.list ([u0, u1, u2, u3, u4, u5, u6, u7, u8, u9].getD 5 0) (offsets (kAnn + 1) fE) =
      Assn.list u5 (offsets (kAnn + 1) fE) from rfl)
  have hoffLen : (offsets (kAnn + 1) fE).length = kAnn + 2 := offsets_len_r4b (kAnn + 1) fE
  sep_apply (show Assn.free pM7 7 =
      Assn.list pM7 (List.replicate 4 0) * Assn.list (pM7 + 4) (List.replicate 3 0) by
    have := free_split_r4b pM7 4 3; simpa [Assn.free] using this)
  sep_apply (show Assn.free pC7 7 =
      Assn.list pC7 (List.replicate 4 0) * Assn.list (pC7 + 4) (List.replicate 3 0) by
    have := free_split_r4b pC7 4 3; simpa [Assn.free] using this)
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
  sep_step; (try subst pWBO)
  sep_step; subst a; rw [offsets_one_r4b]
  sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pM7 [w5, w6, w7, w8] * Assn.list (pM7 + 4) [f0, f1, f2] =
      Assn.list pM7 [w5, w6, w7, w8, f0, f1, f2] by
    rw [show pM7 + 4 = pM7 + ([w5, w6, w7, w8] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_apply (show Assn.list pC7 [e1, l0, v1, v2] * Assn.list (pC7 + 4) [u7, (fE 0).length, kAnn] =
      Assn.list pC7 [e1, l0, v1, v2, u7, (fE 0).length, kAnn] by
    rw [show pC7 + 4 = pC7 + ([e1, l0, v1, v2] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131FillWorkRendOrd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillWorkRendOrd) :
    Meets w p f ((l131FillWorkRendOrdSpec w).withCost fun _ _ => 260) := by
  sep_enter ⟨refW, postPtrs, kAnn, vOut4, ePtrs, pRef12, p4Post, p4V, p4E, pOrd10⟩ with
    hrL hppL hvo4L hepL hpR hp4Post hp4V hp4E hpO
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL; done)
  rcases postPtrs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hppL; done)
  rcases vOut4 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvo4L; done)
  rcases ePtrs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hepL; done)
  sep_apply (show Assn.free pOrd10 10 =
      Assn.list pOrd10 (List.replicate 5 0) * Assn.list (pOrd10 + 5) (List.replicate 5 0) by
    have := free_split_r4b pOrd10 5 5; simpa [Assn.free] using this)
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
  sep_apply (show Assn.list pOrd10 [t3, kAnn, r1, r2, r3] * Assn.list (pOrd10 + 5) [r4, u5, u7, t4, v2] =
      Assn.list pOrd10 [t3, kAnn, r1, r2, r3, r4, u5, u7, t4, v2] by
    rw [show pOrd10 + 5 = pOrd10 + ([t3, kAnn, r1, r2, r3] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase4Rend_meets {w : ℕ} {p : Program} {f fillMC fillOrd workRendP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4Rend fillMC fillOrd workRendP))
    (hMC : Meets w p fillMC ((l131FillWorkRendMCSpec w).withCost fun _ _ => 320))
    (hOr : Meets w p fillOrd ((l131FillWorkRendOrdSpec w).withCost fun _ _ => 260))
    (hWR : Meets w p workRendP ((l131Phase4WorkRendSpec w).withCost fun (s, _, _, _, _) _ =>
      l131Phase4WorkRendCost s.capR s.idxs.length)) :
    Meets w p f ((l131RunPhase4RendSpec w).withCost fun u _ =>
      l131RunPhase4RendCost u.wr.capR u.wr.idxs.length) := by
  sep_enter u with hrL holL hpeL hvoL hob2L hof2L hppL hvo4L hepL hMatch hlabW homLt hcvLt
    houW hkW hfEW hcfL hidxOk hfullLe hpR hpTr hp3B hpVO hp4P2 hp4Post hp4V hp4E hpBuf
    hpWT0 hpWT1 hpWT2 hpWLab hpOm hpCV hpAnn hpPO hpPD hpVO_c hpVD hpWBO hpWBD hpCF2 hpVTW
  apply r4b_hide_post; intro Q' hQ'
  wr_set s := u.wr; wr_set k := s.idxs.length
  wr_set pM7 := u.pBuf; wr_set pC7 := u.pBuf + 7; wr_set pOrd10 := u.pBuf + 14
  wr_set pOutR := u.pBuf + 24; wr_set pRwork := u.pBuf + 26
  have hpWBO_eq : u.ePtrs.getD 5 0 = s.pWBO := hMatch.1
  have hpM7_lt : pM7 + 7 < 2 ^ w := by dsimp only [pM7, l131RunPhase4RendSpace] at hpBuf ⊢; wr_omega
  have hpC7_lt : pC7 + 7 < 2 ^ w := by dsimp only [pC7, l131RunPhase4RendSpace] at hpBuf ⊢; wr_omega
  have hpO10_lt : pOrd10 + 10 < 2 ^ w := by dsimp only [pOrd10, l131RunPhase4RendSpace] at hpBuf ⊢; wr_omega
  have hpRw_lt : pRwork + s.capR < 2 ^ w := by dsimp only [pRwork, l131RunPhase4RendSpace] at hpBuf ⊢; wr_omega
  dsimp only [k] at hkW hpAnn hpWBO hpWBD
  have hpWBO_e : u.ePtrs.getD 5 0 + (s.idxs.length + 1) + 1 < 2 ^ w := hpWBO_eq.symm ▸ hpWBO
  have hBnds := And.intro houW (And.intro hkW (And.intro hfEW (And.intro hfullLe (And.intro hpR
    (And.intro hpTr (And.intro hp3B (And.intro hpVO (And.intro hp4P2 (And.intro hp4Post
      (And.intro hp4V (And.intro hp4E (And.intro hpBuf (And.intro hpWT0 (And.intro hpWT1
        (And.intro hpWT2 (And.intro hpWLab (And.intro hpOm (And.intro hpCV (And.intro hpAnn
          (And.intro hpPO (And.intro hpPD (And.intro hpVO_c (And.intro hpVD (And.intro hpWBO
            (And.intro hpWBO_e (And.intro hpWBD (And.intro hpCF2 (And.intro hpVTW
              (And.intro hpM7_lt (And.intro hpC7_lt (And.intro hpO10_lt hpRw_lt)))))))))))))))))))))))))))))))
  clear houW hkW hfEW hfullLe hpR hpTr hp3B hpVO hp4P2 hp4Post hp4V hp4E hpBuf
    hpWT0 hpWT1 hpWT2 hpWLab hpOm hpCV hpAnn hpPO hpPD hpVO_c hpVD hpWBO hpWBO_e hpWBD hpCF2 hpVTW
    hpM7_lt hpC7_lt hpO10_lt hpRw_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase4RendSpace s.capR) =
      Assn.free pM7 7 * Assn.free pC7 7 * Assn.free pOrd10 10 * Assn.free pOutR 2 * Assn.free pRwork s.capR by
    rw [show l131RunPhase4RendSpace s.capR = 7 + (7 + (10 + (2 + s.capR))) by
      dsimp only [l131RunPhase4RendSpace]; wr_omega]
    simp only [free_split_r4b, mul_assoc]
    have h1 : u.pBuf + 7 + 7 = pOrd10 := by wr_omega
    have h2 : pOrd10 + 10 = pOutR := by wr_omega
    have h3 : pOutR + 2 = pRwork := by wr_omega
    simp only [h1, h2, h3]; rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131WorkRendDescAssn u.pRef12 u.pP3Tr u.p3B1 u.pVOut u.p4P2 u.p4Post u.p4V u.p4E
        u.refW u.outL u.pePtrs u.vOut u.outB2 u.outF2 u.postPtrs u.vOut4 u.ePtrs k =
      Assn.list u.pRef12 u.refW * Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list u.pVOut u.vOut * Assn.list (u.p4P2 + 22) u.outB2 * Assn.list (u.p4P2 + 32) u.outF2 *
      Assn.list (u.p4Post + 8) u.postPtrs * Assn.list (u.p4Post + 14) [k] *
      Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs from rfl)
  sep_apply (show l131WorkRendReadAssn s =
      Assn.list s.pWT0 (mapT0Table s.M_work0.toMap) * Assn.list s.pWT1 (mapT1Table s.M_work0.toMap) *
      Assn.list s.pWT2 (mapT2Table s.M_work0.toMap) * Assn.list s.pWLab (nodeMapLabTable s.M_work0) *
      Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pAnn s.idxs *
      Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
      Assn.list (u.ePtrs.getD 5 0) (offsets (k + 1) s.fE) * Assn.list s.pWBD (targets (k + 1) s.fE) *
      Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork by
    rw [hpWBO_eq]; simp only [l131WorkRendReadAssn, l131MapPrefixAssn, Assn.adj, mul_assoc]; rfl)
  sep_step from (u.outL, u.pePtrs, u.vOut, u.outB2, u.outF2, u.ePtrs, k, s.fE,
    u.pP3Tr, u.p3B1, u.pVOut, u.p4P2, u.p4Post, u.p4E, pM7, pC7)
  sep_step from (u.refW, u.postPtrs, k, u.vOut4, u.ePtrs, u.pRef12, u.p4Post, u.p4V, u.p4E, pOrd10)
  sep_apply (show Assn.list u.pRef12 u.refW * Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.p3B1 + 15) u.pePtrs *
      Assn.list u.pVOut u.vOut * Assn.list (u.p4P2 + 22) u.outB2 * Assn.list (u.p4P2 + 32) u.outF2 *
      Assn.list (u.p4Post + 8) u.postPtrs * Assn.list (u.p4Post + 14) [k] *
      Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs =
      l131WorkRendDescAssn u.pRef12 u.pP3Tr u.p3B1 u.pVOut u.p4P2 u.p4Post u.p4V u.p4E
        u.refW u.outL u.pePtrs u.vOut u.outB2 u.outF2 u.postPtrs u.vOut4 u.ePtrs k from rfl)
  sep_apply (show Assn.list (u.ePtrs.getD 5 0) (offsets (k + 1) s.fE) * Assn.list s.pWBD (targets (k + 1) s.fE) =
      Assn.adj s.pWBO s.pWBD (k + 1) s.fE by rw [hpWBO_eq]; rfl)
  sep_apply (show Assn.list pM7 [u.outB2.getD 5 0, u.outB2.getD 6 0, u.outB2.getD 7 0, u.outB2.getD 8 0,
      u.outF2.getD 0 0, u.outF2.getD 1 0, u.outF2.getD 2 0] =
      Assn.list pM7 [s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.M_work0.F, s.outerW, s.fEW] by rw [hMatch.2.1])
  sep_apply (show Assn.list pC7 [u.pePtrs.getD 1 0, u.outL.getD 0 0, u.vOut.getD 1 0, u.vOut.getD 2 0,
      u.ePtrs.getD 7 0, (s.fE 0).length, k] =
      Assn.list pC7 [s.pOm, s.omE.length, s.pCV, s.ceV.length, s.pWBD, (s.fE 0).length, k] by
    rw [hMatch.2.2.1])
  sep_apply (show Assn.list pOrd10 [u.postPtrs.getD 3 0, k, u.refW.getD 1 0, u.refW.getD 2 0,
      u.refW.getD 3 0, u.refW.getD 4 0, u.ePtrs.getD 5 0, u.ePtrs.getD 7 0, u.postPtrs.getD 4 0, u.vOut4.getD 2 0] =
      Assn.list pOrd10 [s.pAnn, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pWBO, s.pWBD, s.pCF2, s.pVTW] by
    rw [hMatch.2.2.2])
  sep_step from (s, pM7, pC7, pOrd10, pRwork)
  (try subst lenR)
  sep_apply (show
      Assn.list s.pWT0 (mapT0Table s.M_work0.toMap) * Assn.list s.pWT1 (mapT1Table s.M_work0.toMap) *
      Assn.list s.pWT2 (mapT2Table s.M_work0.toMap) * Assn.list s.pWLab (nodeMapLabTable s.M_work0) *
      Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pAnn s.idxs *
      Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
      Assn.adj s.pWBO s.pWBD (k + 1) s.fE *
      Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork =
      l131WorkRendReadAssn s from rfl)
  sep_apply (show Assn.free pOutR 2 = Assn.list pOutR (List.replicate 2 0) from rfl)
  sep_step; sep_step; sep_step
  have hcost : l131RunPhase4RendCost s.capR k ≥
      320 + 260 + l131Phase4WorkRendCost s.capR k + 180 := by
    dsimp only [l131RunPhase4RendCost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase4RendCost, s, k] at *; wr_omega
  · dsimp only [pM7, pRwork, l131RunPhase4RendSpace, s] at *; wr_omega

end MinorDecomp.Wall
