module

public import MinorDecomp.Wall.Lemma131Phase1CA
public import MinorDecomp.Wall.Lemma131Phase2
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-1/2 Glue Coordinators for Lemma 13.1

Connects Phase 1 (`l131SliceWallToQ`, `l131Phase1RunCA`) to Phase 2 (`l131Phase2Prep*`,
`l131Phase2Refine*`) of **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

- `l131BuildWallDesc`: populates the 13-word `WallDesc` descriptor for the flat interior subwall
  `B` from `pW0` and Claim 13.A's slot-0 entry in `pOutTbl`.
- `l131FillP2Meta` and `l131FillP2Rec`: build the Phase-2 metadata and refinement input descriptors.
- `l131RunPhase2A`: allocates and executes `l131Phase2PrepAlloc`, `l131Phase2PrepEdges`, and
  `l131Phase2PrepMap`, producing `pMeta`, `pP2Ptr`, `pP2`, `inZ`, `compEdgeToG`, `gToComp`, and the
  unpacked map tables `(t0, t1, t2, lab, isNode)`.
- `l131RunPhase2B`: allocates and executes `l131Phase2RefineAlloc`, `l131Phase2UnpackCore`,
  `l131WriteTracedDesc`, and `l131Phase2RunRefine`, producing `pRef12`, `pTD`, `[iCore, fFin]`,
  unpacked cell CSRs, `eToC`, `cBase`, `cShrunk`, and the refined map `M_fin`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_r12 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma r12_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. `l131BuildWallDesc`, `l131FillP2Meta`, and `l131FillP2Rec` -/

@[expose] public section

/-- Build the 13-word `WallDesc` at `pWD` from the 10-word `W₀` pointer table `pW0` and slot 0 of
Claim 13.A's `pOutTbl`. -/
wram_def l131BuildWallDesc (pW0, pOutTbl, Q, h, pWD) {
  rInt := mem[pOutTbl + 1]; jInt := mem[pOutTbl + 2]
  a := mem[pW0 + 0]; mem[pWD + 0] := a
  a := mem[pW0 + 1]; mem[pWD + 1] := a
  a := mem[pW0 + 2]; mem[pWD + 2] := a
  a := mem[pW0 + 3]; mem[pWD + 3] := a
  a := mem[pW0 + 4]; mem[pWD + 4] := a
  a := mem[pW0 + 5]; mem[pWD + 5] := a
  a := mem[pW0 + 6]; mem[pWD + 6] := a
  a := mem[pW0 + 7]; mem[pWD + 7] := a
  a := mem[pW0 + 8]; mem[pWD + 8] := a
  mem[pWD + 9] := Q; mem[pWD + 10] := rInt; mem[pWD + 11] := jInt; mem[pWD + 12] := h
  return 0
}

def l131BuildWallDescSpec (w : ℕ) : Spec (WallDesc × ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (d, pBufCA, outTbl, pW0, pOutTbl, pWD) args =>
    ⌜args = [pW0, pOutTbl, d.Q, d.h, pWD] ∧
      4 ≤ outTbl.length ∧ outTbl.getD 1 0 = d.rInt ∧ outTbl.getD 2 0 = d.jInt ∧
      d.Q < 2 ^ w ∧ d.h < 2 ^ w ∧
      pW0 + 10 < 2 ^ w ∧ pOutTbl + outTbl.length < 2 ^ w ∧ pWD + 13 < 2 ^ w⌝ *
    Assn.list pW0 [d.pOH, d.pVH, d.pOHE, d.pHE, d.pOV, d.pVV, d.pOVE, d.pVE, d.pBT, pBufCA] *
    Assn.list pOutTbl outTbl * Assn.free pWD 13
  post := fun (d, pBufCA, outTbl, pW0, pOutTbl, pWD) args ret =>
    ⌜args = [pW0, pOutTbl, d.Q, d.h, pWD] ∧ ret = 0⌝ *
    Assn.list pW0 [d.pOH, d.pVH, d.pOHE, d.pHE, d.pOV, d.pVV, d.pOVE, d.pVE, d.pBT, pBufCA] *
    Assn.list pOutTbl outTbl * Assn.list pWD d.words

/-- Populate the 11-word `L131Phase2PrepInput.metaWords` record at `pMeta` from `pG`, `pCAHp[0..2]`,
and flat rendition slot `pSlot`. -/
wram_def l131FillP2Meta (pG, pCAHp, pSlot, pMeta) {
  n := mem[pG + 0]; m := mem[pG + 1]
  zCnt := mem[pCAHp + 0]; pZList := mem[pCAHp + 1]; pMz := mem[pCAHp + 2]
  pR := mem[pSlot + 1]; rLen := mem[pSlot + 2]
  pOV := mem[pSlot + 3]; pOE := mem[pSlot + 5]; oeLen := mem[pSlot + 6]
  mem[pMeta + 0] := pG; mem[pMeta + 1] := n; mem[pMeta + 2] := m
  mem[pMeta + 3] := pZList; mem[pMeta + 4] := zCnt; mem[pMeta + 5] := pMz
  mem[pMeta + 6] := pR; mem[pMeta + 7] := rLen
  mem[pMeta + 8] := pOV; mem[pMeta + 9] := pOE; mem[pMeta + 10] := oeLen
  return 0
}

def l131FillP2MetaSpec (w : ℕ) : Spec (L131Phase2PrepInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pCAHp, pSlot, pMeta) args =>
    let rLen := s.R_ind.encode.length
    ⌜args = [s.pG, pCAHp, pSlot, pMeta] ∧
      s.pG + s.G.encode.length < 2 ^ w ∧ pCAHp + 5 < 2 ^ w ∧ pSlot + 7 < 2 ^ w ∧ pMeta + 11 < 2 ^ w⌝ *
    Assn.list s.pG s.G.encode *
    (pCAHp ↦ s.zCnt) * (pCAHp + 1 ↦ s.pZList) * (pCAHp + 2 ↦ s.pMz) *
    (pSlot + 1 ↦ s.pR) * (pSlot + 2 ↦ rLen) * (pSlot + 3 ↦ s.pOV) *
    (pSlot + 5 ↦ s.pOE) * (pSlot + 6 ↦ s.origE.length) *
    Assn.free pMeta 11
  post := fun (s, pCAHp, pSlot, pMeta) args ret =>
    let rLen := s.R_ind.encode.length
    ⌜args = [s.pG, pCAHp, pSlot, pMeta] ∧ ret = 0⌝ *
    Assn.list s.pG s.G.encode *
    (pCAHp ↦ s.zCnt) * (pCAHp + 1 ↦ s.pZList) * (pCAHp + 2 ↦ s.pMz) *
    (pSlot + 1 ↦ s.pR) * (pSlot + 2 ↦ rLen) * (pSlot + 3 ↦ s.pOV) *
    (pSlot + 5 ↦ s.pOE) * (pSlot + 6 ↦ s.origE.length) *
    Assn.list pMeta s.metaWords

/-- Populate the 12-word `L131Phase2RefineInput.p2Words` record at `pP2` from `pMeta`, `pP2Ptr`,
`sigma`, and `f0`. -/
wram_def l131FillP2Rec (pMeta, pP2Ptr, sigma, f0, pP2) {
  a := mem[pMeta + 6]; mem[pP2 + 0] := a
  a := mem[pMeta + 7]; mem[pP2 + 1] := a
  a := mem[pMeta + 8]; mem[pP2 + 2] := a
  a := mem[pMeta + 10]; mem[pP2 + 3] := a
  mem[pP2 + 4] := sigma
  a := mem[pP2Ptr + 3]; mem[pP2 + 5] := a
  a := mem[pP2Ptr + 4]; mem[pP2 + 6] := a
  a := mem[pP2Ptr + 5]; mem[pP2 + 7] := a
  a := mem[pP2Ptr + 6]; mem[pP2 + 8] := a
  a := mem[pP2Ptr + 7]; mem[pP2 + 9] := a
  a := mem[pP2Ptr + 8]; mem[pP2 + 10] := a
  mem[pP2 + 11] := f0
  return 0
}

def l131FillP2RecSpec (w : ℕ) : Spec (L131Phase2PrepInput × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (s, sigma, pMeta, pPrepBuf, pP2Ptr, pP2) args =>
    let rLen := s.R_ind.encode.length
    ⌜args = [pMeta, pP2Ptr, sigma, s.R_ind.map.F, pP2] ∧
      sigma < 2 ^ w ∧ s.R_ind.map.F < 2 ^ w ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pP2 + 12 < 2 ^ w⌝ *
    Assn.list pMeta s.metaWords *
    Assn.list pP2Ptr (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pPrepBuf) *
    Assn.free pP2 12
  post := fun (s, sigma, pMeta, pPrepBuf, pP2Ptr, pP2) args ret =>
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let pGTC := pPrepBuf + s.G.n + s.G.m + s.origE.length
    let pT0 := pGTC + s.G.m; let pT1 := pT0 + capF; let pT2 := pT1 + capF
    let pLab := pT2 + capF; let pIsN := pLab + capF
    ⌜args = [pMeta, pP2Ptr, sigma, s.R_ind.map.F, pP2] ∧ ret = 0⌝ *
    Assn.list pMeta s.metaWords *
    Assn.list pP2Ptr (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pPrepBuf) *
    Assn.list pP2 [s.pR, rLen, s.pOV, s.origE.length, sigma, pGTC, pT0, pT1, pT2, pLab, pIsN, s.R_ind.map.F]

end

public theorem l131BuildWallDesc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131BuildWallDesc) :
    Meets w p f ((l131BuildWallDescSpec w).withCost fun _ _ => 240) := by
  sep_enter ⟨d, pBufCA, outTbl, pW0, pOutTbl, pWD⟩ with hlen hr hj hQ hh hpW0 hpOT hpWD
  have hOT1 : outTbl[1]'(by wr_omega) = d.rInt := by rw [← List.getD_eq_getElem]; exact hr
  have hOT2 : outTbl[2]'(by wr_omega) = d.jInt := by rw [← List.getD_eq_getElem]; exact hj
  sep_apply (show Assn.free pWD 13 =
      Assn.list pWD (List.replicate 5 0) * Assn.list (pWD + 5) (List.replicate 4 0) *
      Assn.list (pWD + 9) (List.replicate 4 0) by
    have h1 := free_split_r12 pWD 5 8; have h2 := free_split_r12 (pWD + 5) 4 4
    rw [show (13 : ℕ) = 5 + 8 by rfl, h1, show (8 : ℕ) = 4 + 4 by rfl, h2]
    simp only [Nat.add_assoc, Assn.free, mul_assoc])
  sep_step
  sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; sep_step; sep_step; sep_step
  have hjoin : Assn.list pWD [d.pOH, d.pVH, d.pOHE, d.pHE, d.pOV] *
      Assn.list (pWD + 5) [d.pVV, d.pOVE, d.pVE, d.pBT] *
      Assn.list (pWD + 9) [d.Q, outTbl[1]'(by wr_omega), outTbl[2]'(by wr_omega), d.h] =
      Assn.list pWD d.words := by
    rw [hOT1, hOT2]
    rw [show pWD + 5 = pWD + ([d.pOH, d.pVH, d.pOHE, d.pHE, d.pOV] : List ℕ).length from rfl,
      ← Assn.list_append]
    rw [show pWD + 9 = pWD + ([d.pOH, d.pVH, d.pOHE, d.pHE, d.pOV] ++
      [d.pVV, d.pOVE, d.pVE, d.pBT]).length from rfl, ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

public theorem l131FillP2Meta_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillP2Meta) :
    Meets w p f ((l131FillP2MetaSpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨s, pCAHp, pSlot, pMeta⟩ with hpG hpCA hpSl hpM
  have hGL : 2 ≤ s.G.encode.length := by simp [Graph.encode, encPairs]
  have hG0 : s.G.encode[0]'(by wr_omega) = s.G.n := by simp [Graph.encode]
  have hG1 : s.G.encode[1]'(by wr_omega) = s.G.m := by simp [Graph.encode, encPairs, Graph.m]
  sep_apply (show Assn.free pMeta 11 =
      Assn.list pMeta (List.replicate 6 0) * Assn.list (pMeta + 6) (List.replicate 5 0) by
    have := free_split_r12 pMeta 6 5; simpa [Assn.free] using this)
  sep_step; subst n; rw [hG0]
  sep_step; subst m; rw [hG1]
  sep_step; sep_step; sep_step
  sep_step; sep_step; (try subst rLen)
  sep_step; sep_step; sep_step; (try subst oeLen)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hjoin : Assn.list pMeta [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz] *
      Assn.list (pMeta + 6) [s.pR, s.R_ind.encode.length, s.pOV, s.pOE, s.origE.length] =
      Assn.list pMeta s.metaWords := by
    rw [show pMeta + 6 = pMeta + ([s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

public theorem l131FillP2Rec_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillP2Rec) :
    Meets w p f ((l131FillP2RecSpec w).withCost fun _ _ => 240) := by
  sep_enter ⟨s, sigma, pMeta, pPrepBuf, pP2Ptr, pP2⟩ with hsig hf0 hpM hpP hpP2
  wr_set rLen := s.R_ind.encode.length; wr_set capF := 4 * rLen
  wr_set pInZ := pPrepBuf; wr_set pDel := pInZ + s.G.n; wr_set pCTG := pDel + s.G.m; wr_set pGTC := pCTG + s.origE.length
  wr_set pT0 := pGTC + s.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  have hMW : s.metaWords = [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz, s.pR, rLen, s.pOV, s.pOE, s.origE.length] := rfl
  have hPW : l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pPrepBuf =
      [pInZ, pDel, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, pIsN + s.G.n] := rfl
  sep_apply (congrArg (Assn.list pMeta) hMW)
  sep_apply (congrArg (Assn.list pP2Ptr) hPW)
  sep_apply (show Assn.free pP2 12 =
      Assn.list pP2 (List.replicate 6 0) * Assn.list (pP2 + 6) (List.replicate 6 0) by
    have := free_split_r12 pP2 6 6; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step
  sep_apply (congrArg (Assn.list pMeta) hMW.symm)
  sep_apply (congrArg (Assn.list pP2Ptr) hPW.symm)
  have hjoin : Assn.list pP2 [s.pR, rLen, s.pOV, s.origE.length, sigma, pGTC] *
      Assn.list (pP2 + 6) [pT0, pT1, pT2, pLab, pIsN, s.R_ind.map.F] =
      Assn.list pP2 [s.pR, rLen, s.pOV, s.origE.length, sigma, pGTC, pT0, pT1, pT2, pLab, pIsN, s.R_ind.map.F] := by
    rw [show pP2 + 6 = pP2 + ([s.pR, rLen, s.pOV, s.origE.length, sigma, pGTC] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

/-! ## 2. `l131RunPhase2A` and `l131RunPhase2B` -/

@[expose] public section

def l131RunPhase2ASpace (n m oeLen rLen : ℕ) : ℕ :=
  33 + l131Phase2PrepSpace n m oeLen rLen

/-- Bundled Claim 13.A header & slot-0 pointstos read by `l131RunPhase2A`. -/
def l131P2SlotAssn (pCAHp pSlot : ℕ) (s : L131Phase2PrepInput) : Assn :=
  (pCAHp ↦ s.zCnt) * (pCAHp + 1 ↦ s.pZList) * (pCAHp + 2 ↦ s.pMz) *
  (pSlot + 1 ↦ s.pR) * (pSlot + 2 ↦ s.R_ind.encode.length) * (pSlot + 3 ↦ s.pOV) *
  (pSlot + 5 ↦ s.pOE) * (pSlot + 6 ↦ s.origE.length)

/-- Bundled read-only inputs for `l131RunPhase2A`. -/
def l131P2ReadAssn (s : L131Phase2PrepInput) : Assn :=
  Assn.list s.pG s.G.encode * Assn.list s.pZList s.zList * Assn.list s.pMz s.mz *
  Assn.list s.pOE s.origE * Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV

/-- Bundled unpacked map tables `(t0, t1, t2, lab)` with `capF - M.F` trailing free space. -/
def l131MapTablesAssn (pT0 pT1 pT2 pLab capF : ℕ) (M : NodeMap) : Assn :=
  Assn.list pT0 (mapT0Table M.toMap) * Assn.free (pT0 + M.F) (capF - M.F) *
  Assn.list pT1 (mapT1Table M.toMap) * Assn.free (pT1 + M.F) (capF - M.F) *
  Assn.list pT2 (mapT2Table M.toMap) * Assn.free (pT2 + M.F) (capF - M.F) *
  Assn.list pLab (nodeMapLabTable M) * Assn.free (pLab + M.F) (capF - M.F)

/-- Execute Phase 2A (metadata, bump-allocation, apex mask, edge maps, map table unpack, and
`pP2` record) inside `pBuf`, returning `pNext`. -/
wram_def l131RunPhase2A (fillMetaP prepAllocP prepEdgesP prepMapP fillP2P : ℕ)
    (pIn, pCAHp, pOutTbl, pBuf) {
  pG := mem[pIn + 0]; sigma := mem[pIn + 2]; pSlot := mem[pOutTbl + 3]
  pMeta := pBuf; pP2Ptr := pBuf + 11; pP2 := pBuf + 21; pPrepBuf := pBuf + 33
  tmp := fillMetaP(pG, pCAHp, pSlot, pMeta)
  n := mem[pMeta + 1]; m := mem[pMeta + 2]; rLen := mem[pMeta + 7]; oeLen := mem[pMeta + 10]
  pNext := prepAllocP(n, m, oeLen, rLen, pPrepBuf, pP2Ptr)
  dLen := prepEdgesP(pMeta, pP2Ptr)
  f0 := prepMapP(pMeta, pP2Ptr)
  tmp := fillP2P(pMeta, pP2Ptr, sigma, f0, pP2)
  return pNext
}

structure L131RunPhase2AInput where
  prep : L131Phase2PrepInput
  sigma : ℕ
  (inW outTbl : List ℕ)
  (pIn pCAHp pOutTbl pSlot pBuf : ℕ)

def l131RunPhase2ASpec (w : ℕ) : Spec L131RunPhase2AInput where
  pre := fun u args =>
    let s := u.prep
    let rLen := s.R_ind.encode.length
    let delToG := delEdgeToG s.G s.Z
    ⌜args = [u.pIn, u.pCAHp, u.pOutTbl, u.pBuf] ∧ s.G.IsValid ∧ 1 < 2 ^ w ∧
      u.inW.length = 20 ∧ u.inW.getD 0 0 = s.pG ∧ u.inW.getD 2 0 = u.sigma ∧ u.sigma < 2 ^ w ∧
      4 ≤ u.outTbl.length ∧ u.outTbl.getD 3 0 = u.pSlot ∧
      s.zCnt ≤ s.zList.length ∧ (∀ t < s.zCnt, s.zList.getD t 0 < s.G.n) ∧
      s.mz.length = s.G.n ∧ (∀ v < s.G.n, s.mz.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      (∀ j < s.origE.length, s.origE.getD j 0 < delToG.length ∧ delToG.getD (s.origE.getD j 0) 0 < s.G.m) ∧
      s.R_ind.map.F ≤ 4 * rLen ∧
      (∀ z : Fin s.R_ind.map.F, ∃ v < s.origV.length, s.R_ind.map.lab z = some v) ∧
      (∀ v < s.origV.length, s.origV.getD v 0 < s.G.n) ∧
      u.pIn + 20 < 2 ^ w ∧ u.pCAHp + 5 < 2 ^ w ∧ u.pOutTbl + u.outTbl.length < 2 ^ w ∧
      u.pSlot + 7 < 2 ^ w ∧ u.pBuf + l131RunPhase2ASpace s.G.n s.G.m s.origE.length rLen < 2 ^ w ∧
      s.pG + s.G.encode.length < 2 ^ w ∧ s.pZList + s.zList.length < 2 ^ w ∧
      s.pMz + s.G.n < 2 ^ w ∧ s.pOE + s.origE.length < 2 ^ w ∧
      s.pR + rLen < 2 ^ w ∧ s.pOV + s.origV.length < 2 ^ w⌝ *
    Assn.list u.pIn u.inW * Assn.list u.pOutTbl u.outTbl *
    l131P2SlotAssn u.pCAHp u.pSlot s * l131P2ReadAssn s *
    Assn.free u.pBuf (l131RunPhase2ASpace s.G.n s.G.m s.origE.length rLen)
  post := fun u args ret =>
    let s := u.prep
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let R0 := relabelRendToCompass s.origV s.R_ind
    let delToG := delEdgeToG s.G s.Z
    let pPrep := u.pBuf + 33
    let pInZ := pPrep; let pCTG := pInZ + s.G.n + s.G.m; let pGTC := pCTG + s.origE.length
    let pT0 := pGTC + s.G.m; let pT1 := pT0 + capF; let pT2 := pT1 + capF
    let pLab := pT2 + capF; let pIsN := pLab + capF
    ⌜args = [u.pIn, u.pCAHp, u.pOutTbl, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase2ASpace s.G.n s.G.m s.origE.length rLen⌝ *
    Assn.list u.pIn u.inW * Assn.list u.pOutTbl u.outTbl *
    l131P2SlotAssn u.pCAHp u.pSlot s * l131P2ReadAssn s *
    Assn.list u.pBuf s.metaWords *
    Assn.list (u.pBuf + 11) (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pPrep) *
    Assn.list (u.pBuf + 21) [s.pR, rLen, s.pOV, s.origE.length, u.sigma, pGTC, pT0, pT1, pT2, pLab, pIsN, s.R_ind.map.F] *
    Assn.list pInZ (markSliceFold s.zList 0 1 (List.replicate s.G.n 0) s.zCnt) *
    Assn.list pCTG (s.origE.map fun d => delToG.getD d 0) *
    Assn.list pGTC (invEdgeTable s.G.m s.origE delToG s.origE.length) *
    l131MapTablesAssn pT0 pT1 pT2 pLab capF R0.map *
    Assn.list pIsN (isNodeTablePrefix R0.map s.G.n R0.map.F)

def l131RunPhase2ACost (zCnt m oeLen f0 : ℕ) : ℕ :=
  markSliceValCost zCnt + prepCompassEdgesCost m oeLen + unpackMapTablesCost f0 + 1200

def l131RunPhase2BSpace (nC rLen oeLen : ℕ) : ℕ :=
  20 + l131Phase2RefineSpace nC rLen oeLen

/-- Bundled read-only arrays for `l131RunPhase2B`. -/
def l131P2BReadAssn (s : L131Phase2RefineInput) : Assn :=
  Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV * Assn.list s.pGTC s.gToComp

/-- Bundled unpacked cell CSRs, cell-face table, and `eToC` produced by `l131RunPhase2B`. -/
def l131P2BCellsAssn (pRefBuf rLen oeLen : ℕ) (R0 : Rendition) : Assn :=
  let nC := R0.cells.length
  let fP := fun i => (R0.cells.getD i emptyCell).ports
  let fV := fun i => (R0.cells.getD i emptyCell).verts
  let fE := fun i => (R0.cells.getD i emptyCell).edges
  let pPO := pRefBuf; let pPD := pPO + (nC + 1); let pVO := pPD + rLen; let pVD := pVO + (nC + 1)
  let pEO := pVD + rLen; let pED := pEO + (nC + 1); let pCF := pED + rLen; let pEC := pCF + nC
  Assn.adj pPO pPD nC fP * Assn.free (pPD + start fP nC) (rLen - start fP nC) *
  Assn.adj pVO pVD nC fV * Assn.free (pVD + start fV nC) (rLen - start fV nC) *
  Assn.adj pEO pED nC fE * Assn.free (pED + start fE nC) (rLen - start fE nC) *
  Assn.list pCF (R0.cells.map Cell.face) * Assn.list pEC (edgeToCellPrefix R0.cells oeLen nC)

/-- Execute Phase 2B (cell CSR allocation and unpack, core cell lookup, `TracedMapDesc` creation,
and chord refinement) inside `pBuf`, writing `[iCore, fFin]` to `pBuf + 18 .. pBuf + 19` and
returning `pNext`. -/
wram_def l131RunPhase2B (refAllocP unpackCoreP writeTDP runRefP : ℕ) (pP2, pWD, pBuf) {
  pR := mem[pP2 + 0]; rLen := mem[pP2 + 1]; oeLen := mem[pP2 + 3]; f0 := mem[pP2 + 11]
  pRef12 := pBuf; pTD := pBuf + 12; pRes2 := pBuf + 18; pRefBuf := pBuf + 20
  pNext := refAllocP(pR, rLen, oeLen, f0, pRefBuf, pRef12)
  iCore := unpackCoreP(pP2, pWD, pRef12)
  tmp := writeTDP(pP2, pRef12, pTD)
  fFin := runRefP(pP2, pRef12, iCore)
  mem[pRes2 + 0] := iCore; mem[pRes2 + 1] := fFin
  return pNext
}

def l131RunPhase2BSpec (w : ℕ) : Spec (L131Phase2RefineInput × ℕ × ℕ) where
  pre := fun (s, pP2, pBuf) args =>
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let R0 := relabelRendToCompass s.origV s.R_ind
    let nC := s.R_ind.cells.length; let eIdx := readCoreEdgeIdx s.d s.sigma
    ⌜args = [pP2, s.pWD, pBuf] ∧ s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
      start (fun i => (R0.cells.getD i emptyCell).ports) nC ≤ rLen ∧
      start (fun i => (R0.cells.getD i emptyCell).verts) nC ≤ rLen ∧
      start (fun i => (R0.cells.getD i emptyCell).edges) nC ≤ rLen ∧
      (∀ c ∈ s.R_ind.cells, (∀ u ∈ c.ports, u < s.origV.length) ∧
        (∀ u ∈ c.verts, u < s.origV.length) ∧ (∀ e ∈ c.edges, e < s.oeLen) ∧ c.face < s.R_ind.map.F) ∧
      s.R_ind.map.F + 12 * nC ≤ capF ∧
      s.d.rInt + (s.sigma + 7) < s.d.Q ∧
      s.d.jInt + (2 * (s.sigma + 7) + (s.sigma + 7) % 2) < 2 * s.d.Q - 1 ∧
      0 < (s.d.gHE eIdx).length ∧ (s.d.gHV eIdx).length = (s.d.gHE eIdx).length + 1 ∧
      (∀ e ∈ s.d.gHE eIdx, e < s.gToComp.length ∧ s.gToComp.getD e 0 < s.oeLen) ∧
      readCoreCellVal s.d s.sigma s.gToComp (edgeToCellPrefix R0.cells s.oeLen nC) < 2 ^ w ∧
      pP2 + 12 < 2 ^ w ∧ pBuf + l131RunPhase2BSpace nC rLen s.oeLen < 2 ^ w ∧
      s.pR + rLen < 2 ^ w ∧ s.pOV + s.origV.length < 2 ^ w ∧ s.pGTC + s.gToComp.length < 2 ^ w ∧
      s.pT0 + capF < 2 ^ w ∧ s.pT1 + capF < 2 ^ w ∧ s.pT2 + capF < 2 ^ w ∧ s.pLab + capF < 2 ^ w⌝ *
    Assn.list pP2 s.p2Words * s.d.assn s.pWD * l131P2BReadAssn s *
    l131MapTablesAssn s.pT0 s.pT1 s.pT2 s.pLab capF R0.map *
    Assn.free pBuf (l131RunPhase2BSpace nC rLen s.oeLen)
  post := fun (s, pP2, pBuf) args ret =>
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let R0 := relabelRendToCompass s.origV s.R_ind
    let nC := s.R_ind.cells.length
    let eToC := edgeToCellPrefix R0.cells s.oeLen nC
    let iCore := readCoreCellVal s.d s.sigma s.gToComp eToC
    let M₀ : BaseMap := ⟨R0.map, fun _ => false⟩
    let Mf := diskRefineFold M₀ R0.cells iCore R0.cells.length
    let pRefBuf := pBuf + 20
    let pPO := pRefBuf; let pCF := pPO + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen
    let pEC := pCF + nC; let pBase := pEC + s.oeLen; let pSh := pBase + nC
    ⌜args = [pP2, s.pWD, pBuf] ∧ ret = pBuf + l131RunPhase2BSpace nC rLen s.oeLen⌝ *
    Assn.list pP2 s.p2Words * s.d.assn s.pWD * l131P2BReadAssn s *
    Assn.list pBuf (l131Phase2RefinePtrs nC rLen s.oeLen pRefBuf) *
    Assn.list (pBuf + 12) [s.pIsN, pEC, pPO, pCF, pBase, s.pLab] *
    Assn.list (pBuf + 18) [iCore, Mf.F] *
    l131P2BCellsAssn pRefBuf rLen s.oeLen R0 *
    Assn.list pBase (cBasePref M₀ R0.cells iCore R0.cells.length) *
    Assn.list pSh (cShrunkPref M₀ R0.cells iCore R0.cells.length) *
    l131MapTablesAssn s.pT0 s.pT1 s.pT2 s.pLab capF Mf.toNodeMap

def l131RunPhase2BCost (rLen nC : ℕ) : ℕ :=
  unpackCellsCost rLen + readCoreFromDescCost + refineOrdCellsCost nC + 1200

end

public theorem l131RunPhase2A_meets {w : ℕ} {p : Program}
    {f fillMetaP prepAllocP prepEdgesP prepMapP fillP2P : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase2A fillMetaP prepAllocP prepEdgesP prepMapP fillP2P))
    (hFM : Meets w p fillMetaP ((l131FillP2MetaSpec w).withCost fun _ _ => 220))
    (hPA : Meets w p prepAllocP ((l131Phase2PrepAllocSpec w).withCost fun _ _ => 250))
    (hPE : Meets w p prepEdgesP ((l131Phase2PrepEdgesSpec w).withCost fun (s, _, _, _) _ =>
      markSliceValCost s.zCnt + prepCompassEdgesCost s.G.m s.origE.length + 140))
    (hPM : Meets w p prepMapP ((l131Phase2PrepMapSpec w).withCost fun (s, _, _, _) _ =>
      unpackMapTablesCost s.R_ind.map.F + 120))
    (hFP : Meets w p fillP2P ((l131FillP2RecSpec w).withCost fun _ _ => 240)) :
    Meets w p f ((l131RunPhase2ASpec w).withCost fun u _ =>
      l131RunPhase2ACost u.prep.zCnt u.prep.G.m u.prep.origE.length u.prep.R_ind.map.F) := by
  sep_enter u with hG hw1 hinL hin0 hin2 hsig hotL hot3 hzLe hzLt hmzL hmz hoe hFle hlab hov
    hpIn hpCA hpOT hpSl hpBuf hpG hpZ hpMz hpOE hpR hpOV
  apply r12_hide_post; intro Q' hQ'
  wr_set s := u.prep; wr_set rLen := s.R_ind.encode.length; wr_set capF := 4 * rLen
  wr_set pMeta := u.pBuf; wr_set pP2Ptr := u.pBuf + 11; wr_set pP2 := u.pBuf + 21; wr_set pPrep := u.pBuf + 33
  wr_set pInZ := pPrep; wr_set pDel := pInZ + s.G.n; wr_set pCTG := pDel + s.G.m; wr_set pGTC := pCTG + s.origE.length
  wr_set pT0 := pGTC + s.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  have hin0' : u.inW[0]'(by wr_omega) = s.pG := by rw [← List.getD_eq_getElem]; exact hin0
  have hin2' : u.inW[2]'(by wr_omega) = u.sigma := by rw [← List.getD_eq_getElem]; exact hin2
  have hot3' : u.outTbl[3]'(by wr_omega) = u.pSlot := by rw [← List.getD_eq_getElem]; exact hot3
  have hpPrep_lt : pPrep + l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen < 2 ^ w := by
    dsimp only [pPrep, l131RunPhase2ASpace] at *; wr_omega
  have hf0_lt : s.R_ind.map.F < 2 ^ w := by
    dsimp only [l131RunPhase2ASpace, l131Phase2PrepSpace, capF] at *; wr_omega
  have hBnds := And.intro hpIn (And.intro hpCA (And.intro hpOT (And.intro hpSl (And.intro hpBuf
    (And.intro hpG (And.intro hpZ (And.intro hpMz (And.intro hpOE (And.intro hpR (And.intro hpOV
      (And.intro hsig (And.intro hFle (And.intro hzLe (And.intro hw1 (And.intro hpPrep_lt hf0_lt)))))))))))))))
  clear hpIn hpCA hpOT hpSl hpBuf hpG hpZ hpMz hpOE hpR hpOV hsig hFle hzLe hw1 hpPrep_lt hf0_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase2ASpace s.G.n s.G.m s.origE.length rLen) =
      Assn.free pMeta 11 * Assn.free pP2Ptr 10 * Assn.free pP2 12 *
      Assn.free pPrep (l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen) by
    rw [show l131RunPhase2ASpace s.G.n s.G.m s.origE.length rLen =
        11 + (10 + (12 + l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen)) by
      dsimp only [l131RunPhase2ASpace]; wr_omega]
    simp only [free_split_r12, mul_assoc]
    have ha1 : u.pBuf + 11 + 10 = pP2 := by wr_omega
    have ha2 : pP2 + 12 = pPrep := by wr_omega
    simp only [ha1, ha2]; rfl)
  sep_step; subst pG; rw [hin0']
  sep_step; subst sigma; rw [hin2']
  sep_step; subst pSlot; rw [hot3']
  clear hin0' hin2' hot3'
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131P2SlotAssn u.pCAHp u.pSlot s =
      (u.pCAHp ↦ s.zCnt) * (u.pCAHp + 1 ↦ s.pZList) * (u.pCAHp + 2 ↦ s.pMz) *
      (u.pSlot + 1 ↦ s.pR) * (u.pSlot + 2 ↦ rLen) * (u.pSlot + 3 ↦ s.pOV) *
      (u.pSlot + 5 ↦ s.pOE) * (u.pSlot + 6 ↦ s.origE.length) from rfl)
  sep_apply (show l131P2ReadAssn s =
      Assn.list s.pG s.G.encode * Assn.list s.pZList s.zList * Assn.list s.pMz s.mz *
      Assn.list s.pOE s.origE * Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV from rfl)
  sep_step from (s, u.pCAHp, u.pSlot, pMeta)
  sep_apply (show (u.pCAHp ↦ s.zCnt) * (u.pCAHp + 1 ↦ s.pZList) * (u.pCAHp + 2 ↦ s.pMz) *
      (u.pSlot + 1 ↦ s.pR) * (u.pSlot + 2 ↦ rLen) * (u.pSlot + 3 ↦ s.pOV) *
      (u.pSlot + 5 ↦ s.pOE) * (u.pSlot + 6 ↦ s.origE.length) = l131P2SlotAssn u.pCAHp u.pSlot s from rfl)
  sep_apply (show Assn.list pMeta s.metaWords =
      Assn.list pMeta [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz, s.pR, rLen, s.pOV, s.pOE, s.origE.length] from rfl)
  sep_step; (try subst n); sep_step; (try subst m); sep_step; (try subst rLen_1); sep_step; (try subst oeLen)
  sep_apply (show Assn.list pMeta [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz, s.pR, rLen, s.pOV, s.pOE, s.origE.length] =
      Assn.list pMeta s.metaWords from rfl)
  sep_step from (s.G.n, s.G.m, s.origE.length, rLen, pPrep, pP2Ptr)
  (try subst pNext)
  sep_apply (show Assn.free pPrep (l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen) =
      Assn.free pInZ s.G.n * Assn.free pDel s.G.m * Assn.free pCTG s.origE.length * Assn.free pGTC s.G.m *
      Assn.free pT0 (4 * capF + s.G.n) by
    rw [show l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen =
        s.G.n + (s.G.m + (s.origE.length + (s.G.m + (4 * capF + s.G.n)))) by
      dsimp only [l131Phase2PrepSpace, capF]; wr_omega]
    simp only [free_split_r12, mul_assoc]; rfl)
  sep_step from (s, pMeta, pPrep, pP2Ptr)
  sep_apply (show Assn.free pT0 (4 * capF + s.G.n) =
      Assn.free pT0 capF * Assn.free pT1 capF * Assn.free pT2 capF * Assn.free pLab capF * Assn.free pIsN s.G.n by
    rw [show 4 * capF + s.G.n = capF + (capF + (capF + (capF + s.G.n))) by wr_omega]
    simp only [free_split_r12, mul_assoc]; rfl)
  sep_step from (s, pMeta, pPrep, pP2Ptr)
  (try subst f0)
  sep_apply (show Assn.list s.pG s.G.encode * Assn.list s.pZList s.zList * Assn.list s.pMz s.mz *
      Assn.list s.pOE s.origE * Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV = l131P2ReadAssn s from rfl)
  sep_apply (show
      Assn.list pT0 (mapT0Table (relabelRendToCompass s.origV s.R_ind).map.toMap) *
      Assn.free (pT0 + (relabelRendToCompass s.origV s.R_ind).map.F) (capF - (relabelRendToCompass s.origV s.R_ind).map.F) *
      Assn.list pT1 (mapT1Table (relabelRendToCompass s.origV s.R_ind).map.toMap) *
      Assn.free (pT1 + (relabelRendToCompass s.origV s.R_ind).map.F) (capF - (relabelRendToCompass s.origV s.R_ind).map.F) *
      Assn.list pT2 (mapT2Table (relabelRendToCompass s.origV s.R_ind).map.toMap) *
      Assn.free (pT2 + (relabelRendToCompass s.origV s.R_ind).map.F) (capF - (relabelRendToCompass s.origV s.R_ind).map.F) *
      Assn.list pLab (nodeMapLabTable (relabelRendToCompass s.origV s.R_ind).map) *
      Assn.free (pLab + (relabelRendToCompass s.origV s.R_ind).map.F) (capF - (relabelRendToCompass s.origV s.R_ind).map.F) =
      l131MapTablesAssn pT0 pT1 pT2 pLab capF (relabelRendToCompass s.origV s.R_ind).map from rfl)
  sep_step from (s, u.sigma, pMeta, pPrep, pP2Ptr, pP2)
  have hcost : l131RunPhase2ACost s.zCnt s.G.m s.origE.length s.R_ind.map.F ≥
      220 + 250 + (markSliceValCost s.zCnt + prepCompassEdgesCost s.G.m s.origE.length + 140) +
      (unpackMapTablesCost s.R_ind.map.F + 120) + 240 + 180 := by
    dsimp only [l131RunPhase2ACost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [pPrep, l131RunPhase2ASpace, s, rLen]; wr_omega

public theorem l131RunPhase2B_meets {w : ℕ} {p : Program}
    {f refAllocP unpackCoreP writeTDP runRefP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase2B refAllocP unpackCoreP writeTDP runRefP))
    (hRA : Meets w p refAllocP ((l131Phase2RefineAllocSpec w).withCost fun _ _ => 300))
    (hUC : Meets w p unpackCoreP ((l131Phase2UnpackCoreSpec w).withCost fun (s, _, _, _) _ =>
      unpackCellsCost s.R_ind.encode.length + readCoreFromDescCost + 300))
    (hWT : Meets w p writeTDP ((l131WriteTracedDescSpec w).withCost fun _ _ => 140))
    (hRR : Meets w p runRefP ((l131Phase2RunRefineSpec w).withCost fun (u, _, _) _ =>
      refineOrdCellsCost u.cells.length + 220)) :
    Meets w p f ((l131RunPhase2BSpec w).withCost fun (s, _, _) _ =>
      l131RunPhase2BCost s.R_ind.encode.length s.R_ind.cells.length) := by
  sep_enter ⟨s, pP2, pBuf⟩ with hFits hpWD hPcap hVcap hEcap hcells hFcap hrow hcol hpos hlen heMem hiC_lt
    hpP2 hpBuf hpR hpOV hpGTC hpT0 hpT1 hpT2 hpLab
  apply r12_hide_post; intro Q' hQ'
  wr_set rLen := s.R_ind.encode.length; wr_set capF := 4 * rLen; wr_set nC := s.R_ind.cells.length
  wr_set R0 := relabelRendToCompass s.origV s.R_ind
  wr_set pRef12 := pBuf; wr_set pTD := pBuf + 12; wr_set pRes2 := pBuf + 18; wr_set pRefBuf := pBuf + 20
  wr_set pPO := pRefBuf; wr_set pPD := pPO + (nC + 1); wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1); wr_set pCF := pED + rLen; wr_set pEC := pCF + nC
  wr_set pBase := pEC + s.oeLen; wr_set pSh := pBase + nC
  have hR0_len : R0.cells.length = nC := List.length_map _
  have hpRefBuf_lt : pRefBuf + l131Phase2RefineSpace s.R_ind.cells.length s.R_ind.encode.length s.oeLen < 2 ^ w := by
    dsimp only [pRefBuf, l131RunPhase2BSpace, nC, rLen] at *; wr_omega
  have hpBuf_raw : pBuf + l131RunPhase2BSpace s.R_ind.cells.length s.R_ind.encode.length s.oeLen < 2 ^ w := hpBuf
  have hpR_raw : s.pR + s.R_ind.encode.length < 2 ^ w := hpR
  let M₀ : BaseMap := ⟨R0.map, fun _ => false⟩
  have hFcap' : M₀.F + 12 * R0.cells.length ≤ capF := by rw [hR0_len]; exact hFcap
  have hPO_lt : pPO + R0.cells.length + 1 < 2 ^ w := by
    rw [hR0_len]; dsimp only [pPO, pRefBuf, l131RunPhase2BSpace, l131Phase2RefineSpace] at *; wr_omega
  have hCF_lt : pCF + R0.cells.length < 2 ^ w := by
    rw [hR0_len]; dsimp only [pCF, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, l131RunPhase2BSpace, l131Phase2RefineSpace] at *; wr_omega
  have hBase_lt : pBase + R0.cells.length < 2 ^ w := by
    rw [hR0_len]; dsimp only [pBase, pEC, pCF, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, l131RunPhase2BSpace, l131Phase2RefineSpace] at *; wr_omega
  have hSh_lt : pSh + R0.cells.length < 2 ^ w := by
    rw [hR0_len]; dsimp only [pSh, pBase, pEC, pCF, pED, pEO, pVD, pVO, pPD, pPO, pRefBuf, l131RunPhase2BSpace, l131Phase2RefineSpace] at *; wr_omega
  have hBnds := And.intro hpWD (And.intro hPcap (And.intro hVcap (And.intro hEcap (And.intro hFcap
    (And.intro hrow (And.intro hcol (And.intro hpos (And.intro hiC_lt (And.intro hpP2 (And.intro hpBuf_raw
      (And.intro hpR_raw (And.intro hpOV (And.intro hpGTC (And.intro hpT0 (And.intro hpT1 (And.intro hpT2
        (And.intro hpLab hpRefBuf_lt)))))))))))))))))
  have hBnds2 := And.intro hFcap' (And.intro hPO_lt (And.intro hCF_lt (And.intro hBase_lt hSh_lt)))
  clear hpWD hPcap hVcap hEcap hFcap hrow hcol hpos hiC_lt hpP2 hpBuf hpBuf_raw hpR hpR_raw hpOV hpGTC hpT0 hpT1 hpT2 hpLab
    hpRefBuf_lt hFcap' hPO_lt hCF_lt hBase_lt hSh_lt
  dsimp only [R0, nC, rLen, capF] at hBnds
  sep_apply (show Assn.free pBuf (l131RunPhase2BSpace nC rLen s.oeLen) =
      Assn.free pRef12 12 * Assn.free pTD 6 * Assn.free pRes2 2 *
      Assn.free pRefBuf (l131Phase2RefineSpace nC rLen s.oeLen) by
    rw [show l131RunPhase2BSpace nC rLen s.oeLen = 12 + (6 + (2 + l131Phase2RefineSpace nC rLen s.oeLen)) by
      dsimp only [l131RunPhase2BSpace]; wr_omega]
    simp only [free_split_r12, mul_assoc]
    have ha1 : pBuf + 12 + 6 = pRes2 := by wr_omega
    have ha2 : pRes2 + 2 = pRefBuf := by wr_omega
    simp only [ha1, ha2]; rfl)
  sep_apply (show Assn.list pP2 s.p2Words =
      Assn.list pP2 [s.pR, rLen, s.pOV, s.oeLen, s.sigma, s.pGTC, s.pT0, s.pT1, s.pT2, s.pLab, s.pIsN, s.R_ind.map.F] from rfl)
  sep_step; (try subst pR); sep_step; (try subst rLen_1); sep_step; (try subst oeLen); sep_step; (try subst f0)
  sep_apply (show Assn.list pP2 [s.pR, rLen, s.pOV, s.oeLen, s.sigma, s.pGTC, s.pT0, s.pT1, s.pT2, s.pLab, s.pIsN, s.R_ind.map.F] =
      Assn.list pP2 s.p2Words from rfl)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131P2BReadAssn s =
      Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV * Assn.list s.pGTC s.gToComp from rfl)
  sep_step from (s.R_ind, s.pR, s.oeLen, pRefBuf, pRef12, 0)
  (try subst pNext)
  sep_apply (show Assn.free pRefBuf (l131Phase2RefineSpace nC rLen s.oeLen) =
      Assn.free pPO (nC + 1) * Assn.free pPD rLen * Assn.free pVO (nC + 1) * Assn.free pVD rLen *
      Assn.free pEO (nC + 1) * Assn.free pED rLen * Assn.free pCF nC * Assn.free pEC s.oeLen *
      Assn.free pBase nC * Assn.free pSh nC by
    rw [show l131Phase2RefineSpace nC rLen s.oeLen =
        (nC + 1) + (rLen + ((nC + 1) + (rLen + ((nC + 1) + (rLen + (nC + (s.oeLen + (nC + nC)))))))) by
      dsimp only [l131Phase2RefineSpace]; wr_omega]
    simp only [free_split_r12, mul_assoc]; rfl)
  have hcells3 : ∀ c ∈ s.R_ind.cells, (∀ u ∈ c.ports, u < s.origV.length) ∧
      (∀ u ∈ c.verts, u < s.origV.length) ∧ (∀ e ∈ c.edges, e < s.oeLen) :=
    fun c hc => ⟨(hcells c hc).1, (hcells c hc).2.1, (hcells c hc).2.2.1⟩
  sep_step from (s, pP2, pRefBuf, pRef12)
  (try subst iCore)
  sep_apply (show Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV * Assn.list s.pGTC s.gToComp =
      l131P2BReadAssn s from rfl)
  sep_step from (s, pP2, pRefBuf, pRef12, pTD)
  let fP := fun i => (R0.cells.getD i emptyCell).ports
  let fV := fun i => (R0.cells.getD i emptyCell).verts
  let fE := fun i => (R0.cells.getD i emptyCell).edges
  let eToC := edgeToCellPrefix R0.cells s.oeLen nC
  let iCore := readCoreCellVal s.d s.sigma s.gToComp eToC
  have hR0_faces : ∀ c ∈ R0.cells, c.face < M₀.F := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    exact (hcells c0 hc0).2.2.2
  sep_apply (show Assn.adj pPO pPD nC fP =
      Assn.list pPO (offsets nC fP) * Assn.list pPD (targets nC fP) from rfl)
  sep_apply (show l131MapTablesAssn s.pT0 s.pT1 s.pT2 s.pLab capF R0.map =
      Assn.list s.pT0 (mapT0Table M₀.toMap) * Assn.free (s.pT0 + M₀.F) (capF - M₀.F) *
      Assn.list s.pT1 (mapT1Table M₀.toMap) * Assn.free (s.pT1 + M₀.F) (capF - M₀.F) *
      Assn.list s.pT2 (mapT2Table M₀.toMap) * Assn.free (s.pT2 + M₀.F) (capF - M₀.F) *
      Assn.list s.pLab (nodeMapLabTable M₀.toNodeMap) * Assn.free (s.pLab + M₀.F) (capF - M₀.F) from rfl)
  sep_apply (show Assn.list pP2 s.p2Words =
      Assn.list pP2 (L131RunRefineInput.mk M₀ R0.cells capF iCore s.pT0 s.pT1 s.pT2 s.pLab pPO pCF pBase pSh
        s.pR rLen s.pOV s.oeLen s.sigma s.pGTC s.pIsN pPD pVO pVD pEO pED pEC (pSh + nC)).p2Words from rfl)
  sep_apply (show Assn.list pRef12 (l131Phase2RefinePtrs nC rLen s.oeLen pRefBuf) =
      Assn.list pRef12 (L131RunRefineInput.mk M₀ R0.cells capF iCore s.pT0 s.pT1 s.pT2 s.pLab pPO pCF pBase pSh
        s.pR rLen s.pOV s.oeLen s.sigma s.pGTC s.pIsN pPD pVO pVD pEO pED pEC (pSh + nC)).refWords by
    simp only [l131Phase2RefinePtrs, L131RunRefineInput.refWords, hR0_len]; rfl)
  sep_apply (show Assn.list pPO (offsets nC fP) = Assn.list pPO (offsets R0.cells.length fP) by rw [hR0_len])
  sep_apply (show Assn.free pBase nC = Assn.free pBase R0.cells.length by rw [hR0_len])
  sep_apply (show Assn.free pSh nC = Assn.free pSh R0.cells.length by rw [hR0_len])
  sep_step from (⟨M₀, R0.cells, capF, iCore, s.pT0, s.pT1, s.pT2, s.pLab, pPO, pCF, pBase, pSh,
    s.pR, rLen, s.pOV, s.oeLen, s.sigma, s.pGTC, s.pIsN,
    pPD, pVO, pVD, pEO, pED, pEC, pSh + nC⟩, pP2, pRef12)
  (try subst fFin)
  sep_apply (show Assn.list pP2 (L131RunRefineInput.mk M₀ R0.cells capF iCore s.pT0 s.pT1 s.pT2 s.pLab pPO pCF pBase pSh
        s.pR rLen s.pOV s.oeLen s.sigma s.pGTC s.pIsN pPD pVO pVD pEO pED pEC (pSh + nC)).p2Words =
      Assn.list pP2 s.p2Words from rfl)
  sep_apply (show Assn.list pRef12 (L131RunRefineInput.mk M₀ R0.cells capF iCore s.pT0 s.pT1 s.pT2 s.pLab pPO pCF pBase pSh
        s.pR rLen s.pOV s.oeLen s.sigma s.pGTC s.pIsN pPD pVO pVD pEO pED pEC (pSh + nC)).refWords =
      Assn.list pRef12 (l131Phase2RefinePtrs nC rLen s.oeLen pRefBuf) by
    simp only [l131Phase2RefinePtrs, L131RunRefineInput.refWords, hR0_len]; rfl)
  sep_apply (show Assn.list pPO (offsets R0.cells.length fP) = Assn.list pPO (offsets nC fP) by rw [hR0_len])
  sep_apply (show Assn.list pPO (offsets nC fP) * Assn.list pPD (targets nC fP) =
      Assn.adj pPO pPD nC fP from rfl)
  let Mf := diskRefineFold M₀ R0.cells iCore R0.cells.length
  sep_apply (show
      Assn.list s.pT0 (mapT0Table Mf.toMap) * Assn.free (s.pT0 + Mf.F) (capF - Mf.F) *
      Assn.list s.pT1 (mapT1Table Mf.toMap) * Assn.free (s.pT1 + Mf.F) (capF - Mf.F) *
      Assn.list s.pT2 (mapT2Table Mf.toMap) * Assn.free (s.pT2 + Mf.F) (capF - Mf.F) *
      Assn.list s.pLab (nodeMapLabTable Mf.toNodeMap) * Assn.free (s.pLab + Mf.F) (capF - Mf.F) =
      l131MapTablesAssn s.pT0 s.pT1 s.pT2 s.pLab capF Mf.toNodeMap from rfl)
  sep_apply (show
      Assn.adj pPO pPD nC fP * Assn.free (pPD + start fP nC) (rLen - start fP nC) *
      Assn.adj pVO pVD nC fV * Assn.free (pVD + start fV nC) (rLen - start fV nC) *
      Assn.adj pEO pED nC fE * Assn.free (pED + start fE nC) (rLen - start fE nC) *
      Assn.list pCF (R0.cells.map Cell.face) * Assn.list pEC eToC =
      l131P2BCellsAssn pRefBuf rLen s.oeLen R0 by
    simp only [l131P2BCellsAssn, hR0_len]; rfl)
  sep_apply (show Assn.free pRes2 2 = Assn.list pRes2 (List.replicate 2 0) from rfl)
  sep_step; sep_step
  sep_apply (show Assn.list pRes2 (((List.replicate 2 0).set 0 iCore).set 1 Mf.F) =
      Assn.list pRes2 [iCore, Mf.F] from rfl)
  have hcost : l131RunPhase2BCost s.R_ind.encode.length s.R_ind.cells.length ≥
      300 + (unpackCellsCost s.R_ind.encode.length + readCoreFromDescCost + 300) + 140 +
      (refineOrdCellsCost R0.cells.length + 220) + 200 := by
    rw [hR0_len]; dsimp only [l131RunPhase2BCost, nC]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [pRef12, pRefBuf, l131RunPhase2BSpace, l131RunPhase2BCost, nC, rLen] at *; wr_omega
  · dsimp only [pRef12, pRefBuf, l131RunPhase2BSpace, nC, rLen]; wr_omega

end MinorDecomp.Wall
