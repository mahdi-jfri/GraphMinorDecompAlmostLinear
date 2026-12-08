module

public import MinorDecomp.Wall.Lemma131RunPhases12
public import MinorDecomp.Wall.Lemma131Phase3Trace
public import MinorDecomp.Wall.Lemma131Phase3Sph
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-3A Glue Coordinators (Tracing, Sphere Peel, and Sphere Edges) for Lemma 13.1

Composes the verified Phase-3A and Phase-3B-Part-1 drivers of `Lemma131Phase3Trace` and
`Lemma131Phase3Sph` for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

- `l131RunPhase3Trace`: allocates trace buffers and traces `Γ_e` (`ℓ = 2`) and `Γ_w` (`ℓ = σ + 5`).
- `l131RunPhase3Peel1`: allocates Peel-1 buffers, reads `fCen = mem[pCF + iCore]`, and runs Peel 1
  (`M_fin, Γ_e, f_cen → M_sph, f_e, f_ext`).
- `l131FillSphA1`, `l131FillSphA2`, `l131RunPhase3SphPE`: runs `l131Phase3SphPEAlloc`,
  `l131Phase3SphPost`, and `l131Phase3SphEdges` to compute `Ω_e`, `Γ_work_sph`, `keptSphIdxs`,
  `cellFace₁`, bucketed sphere edges, and `c_e.edges`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_r3a (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

public instance l131Affine_block {a n : ℕ} : Affine (Assn.block a n) := by
  unfold Assn.block; infer_instance

public instance l131Affine_adj {o t n : ℕ} {f : ℕ → List ℕ} : Affine (Assn.adj o t n f) := by
  unfold Assn.adj; infer_instance

private lemma r3a_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. Phase-3A Coordinators: `l131RunPhase3Trace` and `l131RunPhase3Peel1` -/

@[expose] public section

def l131RunPhase3TraceSpace (n h : ℕ) : ℕ :=
  12 + l131Phase3TraceAllocASpace n h

def l131RunPhase3Peel1Space (n F : ℕ) : ℕ :=
  18 + l131PeelBufSpace (n + 1) F

/-- Reusable clean trace-scratch assertion `(pScr4, pCR, pCC, pDV, pDE)` preserved for Phase 4B. -/
def l131TraceScratchAssn (pTrBuf n h : ℕ) : Assn :=
  let capC := 8 * h; let capV := n + 1
  let pCR := pTrBuf + 4; let pCC := pCR + capC; let pDV := pCC + capC; let pDE := pDV + capV
  Assn.list pTrBuf [pCR, pCC, pDV, pDE] *
  Assn.free pCR capC * Assn.free pCC capC * Assn.free pDV capV * Assn.free pDE capV

/-- Bundled peeled map tables `(t0, t1, t2, lab)` without trailing free tails. -/
def l131MapPrefixAssn (pT0 pT1 pT2 pLab : ℕ) (M : NodeMap) : Assn :=
  Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
  Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M)

/-- Bundled free tails after `M.F` for the 4 map tables of capacity `cap`. -/
def l131MapTailAssn (pT0 pT1 pT2 pLab cap : ℕ) (M : NodeMap) : Assn :=
  Assn.free (pT0 + M.F) (cap - M.F) * Assn.free (pT1 + M.F) (cap - M.F) *
  Assn.free (pT2 + M.F) (cap - M.F) * Assn.free (pLab + M.F) (cap - M.F)

/-- Allocate trace buffers and trace `Γ_e` (`ℓ = 2`) and `Γ_w` (`ℓ = σ + 5`) inside `pBuf`.
Layout inside `pBuf`: `pOutA = pBuf` (10), `pOutL = pBuf + 10` (2), `pTrBuf = pBuf + 12`.
Returns `pMid1 = pBuf + 12 + l131Phase3TraceAllocASpace n h`. -/
wram_def l131RunPhase3Trace (allocAP tracksP : ℕ) (n, pP2, pWD, pTD, pBuf) {
  sigma := mem[pP2 + 4]; pGTC := mem[pP2 + 5]
  pOutA := pBuf; pOutL := pBuf + 10; pTrBuf := pBuf + 12
  pMid1 := allocAP(n, pWD, pTrBuf, pOutA)
  tmp := tracksP(pWD, sigma, pGTC, pTD, pOutA, pOutL)
  return pMid1
}

def l131RunPhase3TraceSpec (w : ℕ) : Spec (L131TraceTracksInput × List ℕ × ℕ × ℕ) where
  pre := fun (s, p2W, pP2, pBuf) args =>
    let nC := s.td.cells.length
    ⌜args = [s.n, pP2, s.pWD, s.pTD, pBuf] ∧
      p2W.length = 12 ∧ p2W.getD 4 0 = s.sigma ∧ p2W.getD 5 0 = s.pGTC ∧
      s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧ s.td.Fits w ∧ s.pTD + 6 < 2 ^ w ∧
      2 * (s.sigma + 5) + 2 < s.d.h ∧
      (∀ ell ∈ [2, s.sigma + 5],
        let cs := layerCoords s.d.h ell
        WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.gToComp s.d.Q s.d.rInt s.d.jInt
          (cs.map Prod.fst) (cs.map Prod.snd) ∧
        (layerRawEs s.d s.gToComp ell).length ≤ s.n ∧
        (∀ v ∈ layerRawVs s.d ell, v < s.td.isNode.length) ∧
        (∀ e ∈ layerRawEs s.d s.gToComp ell, e < s.td.eToC.length ∧ s.td.eToC.getD e 0 < nC ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
            s.td.base (s.td.eToC.getD e 0) + 4 ≤ s.td.M_fin.F) ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
            s.td.base (s.td.eToC.getD e 0) + 12 ≤ s.td.M_fin.F))) ∧
      layerTrackFlags s.d s.gToComp s.td 2 = s.Γ_e.map Fin.val ∧
      layerTrackFlags s.d s.gToComp s.td (s.sigma + 5) = s.Γ_w.map Fin.val ∧
      (layerTrackPos s.d s.td 2).length = s.Γ_e.length ∧
      (layerTrackPos s.d s.td (s.sigma + 5)).length = s.Γ_w.length ∧
      pP2 + 12 < 2 ^ w ∧ s.pGTC + s.gToComp.length < 2 ^ w ∧
      pBuf + l131RunPhase3TraceSpace s.n s.d.h < 2 ^ w⌝ *
    Assn.list pP2 p2W * s.d.assn s.pWD * s.td.assn s.pTD * Assn.list s.pGTC s.gToComp *
    Assn.free pBuf (l131RunPhase3TraceSpace s.n s.d.h)
  post := fun (s, p2W, pP2, pBuf) args ret =>
    let capV := s.n + 1; let pTrBuf := pBuf + 12
    let pGe := pTrBuf + 4 + 8 * s.d.h + 8 * s.d.h + capV + capV + capV + capV
    let pGw := pGe + capV; let pPeel1 := pGw + capV
    ⌜args = [s.n, pP2, s.pWD, s.pTD, pBuf] ∧ ret = pBuf + l131RunPhase3TraceSpace s.n s.d.h⌝ *
    Assn.list pP2 p2W * s.d.assn s.pWD * s.td.assn s.pTD * Assn.list s.pGTC s.gToComp *
    Assn.list pBuf (l131Phase3TracePtrsA s.n s.d.h pTrBuf) *
    Assn.list (pBuf + 10) [s.Γ_e.length, s.Γ_w.length] *
    l131TraceScratchAssn pTrBuf s.n s.d.h *
    Assn.list pGe (s.Γ_e.map Fin.val) * Assn.free (pGe + s.Γ_e.length) (capV - s.Γ_e.length) *
    Assn.list pGw (s.Γ_w.map Fin.val) * Assn.free (pGw + s.Γ_w.length) (capV - s.Γ_w.length) *
    Assn.free pPeel1 17

def l131RunPhase3TraceCost (h n : ℕ) : ℕ :=
  l131Phase3TraceTracksCost h n + 500

/-- Allocate Peel-1 buffers inside `pBuf`, read `fCen = mem[pCF + iCore]`, and run Peel 1
(`M_fin, Γ_e, f_cen → M_sph, f_e, f_ext`). Layout inside `pBuf`:
`pM5 = pBuf` (5), `pOutB1 = pBuf + 5` (10), `pOutF1 = pBuf + 15` (3), `pMid1 = pBuf + 18`. -/
wram_def l131RunPhase3Peel1 (peelAllocP peelRunP : ℕ) (n, pP2, pRef12, pRes2, pP3Tr, pBuf) {
  pT0 := mem[pP2 + 6]; pT1 := mem[pP2 + 7]; pT2 := mem[pP2 + 8]; pLab := mem[pP2 + 9]
  pCF := mem[pRef12 + 7]; iCore := mem[pRes2 + 0]; fFin := mem[pRes2 + 1]
  pGe := mem[pP3Tr + 7]; pPeel1 := mem[pP3Tr + 9]; lenE := mem[pP3Tr + 10]
  pM5 := pBuf; pOutB1 := pBuf + 5; pOutF1 := pBuf + 15; pMid1 := pBuf + 18
  capV := n + 1
  pNext := peelAllocP(capV, fFin, pMid1, pOutB1)
  mem[pM5 + 0] := pT0; mem[pM5 + 1] := pT1; mem[pM5 + 2] := pT2
  mem[pM5 + 3] := pLab; mem[pM5 + 4] := fFin
  fCen := mem[pCF + iCore]
  fSph := peelRunP(pM5, pGe, lenE, fCen, pPeel1, pOutB1, pOutF1)
  return pNext
}

structure L131RunPhase3Peel1Input where
  M_fin : NodeMap
  Γ_e : List (Fin M_fin.F)
  cellFaces : List ℕ
  (n iCore : ℕ)
  hiCore : iCore < cellFaces.length
  hfCen : cellFaces[iCore]'hiCore < M_fin.F
  (pT0 pT1 pT2 pLab pCF pGe pPeel1 : ℕ)
  (pP2 pRef12 pRes2 pP3Tr pBuf : ℕ)
  (p2W refW outA outL : List ℕ)

def L131RunPhase3Peel1Input.ArgsMatch (u : L131RunPhase3Peel1Input) : Prop :=
  u.p2W.getD 6 0 = u.pT0 ∧ u.p2W.getD 7 0 = u.pT1 ∧ u.p2W.getD 8 0 = u.pT2 ∧
  u.p2W.getD 9 0 = u.pLab ∧ u.refW.getD 7 0 = u.pCF ∧
  u.outA.getD 7 0 = u.pGe ∧ u.outA.getD 9 0 = u.pPeel1 ∧ u.outL.getD 0 0 = u.Γ_e.length

def l131RunPhase3Peel1Spec (w : ℕ) : Spec L131RunPhase3Peel1Input where
  pre := fun u args =>
    let F := u.M_fin.F
    ⌜args = [u.n, u.pP2, u.pRef12, u.pRes2, u.pP3Tr, u.pBuf] ∧
      u.p2W.length = 12 ∧ u.refW.length = 12 ∧ u.outA.length = 10 ∧ u.outL.length = 2 ∧
      u.ArgsMatch ∧
      u.M_fin.IsValid ∧ u.M_fin.eulerChar = 2 ∧ u.M_fin.toMap.IsCycle u.Γ_e ∧
      u.Γ_e.length ≤ u.n + 1 ∧
      u.pP2 + 12 < 2 ^ w ∧ u.pRef12 + 12 < 2 ^ w ∧ u.pRes2 + 2 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧
      u.pT0 + F < 2 ^ w ∧ u.pT1 + F < 2 ^ w ∧ u.pT2 + F < 2 ^ w ∧ u.pLab + F < 2 ^ w ∧
      u.pCF + u.cellFaces.length < 2 ^ w ∧ u.pGe + u.Γ_e.length < 2 ^ w ∧ u.pPeel1 + 17 < 2 ^ w ∧
      u.pBuf + l131RunPhase3Peel1Space u.n F < 2 ^ w⌝ *
    Assn.list u.pP2 u.p2W * Assn.list u.pRef12 u.refW * Assn.list u.pRes2 [u.iCore, F] *
    Assn.list u.pP3Tr u.outA * Assn.list (u.pP3Tr + 10) u.outL *
    Assn.list u.pCF u.cellFaces *
    l131MapPrefixAssn u.pT0 u.pT1 u.pT2 u.pLab u.M_fin *
    Assn.list u.pGe (u.Γ_e.map Fin.val) * Assn.free u.pPeel1 17 *
    Assn.free u.pBuf (l131RunPhase3Peel1Space u.n F)
  post := fun u args ret =>
    let F := u.M_fin.F; let capV := u.n + 1; let pMid1 := u.pBuf + 18
    let pTank1 := pMid1 + F; let pOTN1 := pTank1 + (F + F) + capV + F
    let pNT0 := pOTN1 + F; let pNT1 := pNT0 + F; let pNT2 := pNT1 + F; let pNLab := pNT2 + F
    let fCen : Fin F := ⟨u.cellFaces[u.iCore]'u.hiCore, u.hfCen⟩
    let C' := u.M_fin.toMap.alignCycleToSide u.Γ_e fCen
    ⨆ (side₁ : List ℕ),
      let kept₁ := keptFlagsBySide u.M_fin.toMap side₁
      let M_sph := concretePeelMap u.M_fin C' kept₁
      let fE := (oldToNewTable u.M_fin.toMap side₁).getD (u.M_fin.t2 (C'.getD 0 fCen)).1 0
      let fExt := (oldToNewTable u.M_fin.toMap side₁).getD fCen.1 0
      ⌜args = [u.n, u.pP2, u.pRef12, u.pRes2, u.pP3Tr, u.pBuf] ∧
        ret = u.pBuf + l131RunPhase3Peel1Space u.n F ∧
        side₁.length = F ∧
        (∀ z : Fin F, side₁.getD z.1 0 = 1 ↔ u.M_fin.toMap.SameFaceSide u.Γ_e fCen z) ∧
        (∀ z < F, side₁.getD z 0 = 0 ∨ side₁.getD z 0 = 1)⌝ *
      Assn.list u.pP2 u.p2W * Assn.list u.pRef12 u.refW * Assn.list u.pRes2 [u.iCore, F] *
      Assn.list u.pP3Tr u.outA * Assn.list (u.pP3Tr + 10) u.outL *
      Assn.list u.pCF u.cellFaces *
      l131MapPrefixAssn u.pT0 u.pT1 u.pT2 u.pLab u.M_fin *
      Assn.list u.pGe (u.Γ_e.map Fin.val) *
      Assn.list u.pBuf [u.pT0, u.pT1, u.pT2, u.pLab, F] *
      Assn.list (u.pBuf + 5) (l131PeelBufPtrs capV F pMid1) *
      Assn.list (u.pBuf + 15) [M_sph.F, fE, fExt] *
      Assn.list pTank1 side₁ * Assn.list pOTN1 (oldToNewTable u.M_fin.toMap side₁) *
      l131MapPrefixAssn pNT0 pNT1 pNT2 pNLab M_sph *
      l131MapTailAssn pNT0 pNT1 pNT2 pNLab F M_sph

def l131RunPhase3Peel1Cost (F lenE : ℕ) : ℕ :=
  l131PeelRunWithFacesCost F lenE + 620

end

public theorem l131RunPhase3Trace_meets {w : ℕ} {p : Program} {f allocAP tracksP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase3Trace allocAP tracksP))
    (hAA : Meets w p allocAP ((l131Phase3TraceAllocASpec w).withCost fun _ _ => 280))
    (hTT : Meets w p tracksP ((l131Phase3TraceTracksSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase3TraceTracksCost s.d.h s.n)) :
    Meets w p f ((l131RunPhase3TraceSpec w).withCost fun (s, _, _, _) _ =>
      l131RunPhase3TraceCost s.d.h s.n) := by
  sep_enter ⟨s, p2W, pP2, pBuf⟩ with hp2L hp2_4 hp2_5 hFits hpWD htdFits hpTD hsh hEll
    htr2 htrW hps2 hpsW hpP2 hpGTC hpBuf
  apply r3a_hide_post; intro Q' hQ'
  wr_set capV := s.n + 1; wr_set capC := 8 * s.d.h
  wr_set pOutA := pBuf; wr_set pOutL := pBuf + 10; wr_set pTrBuf := pBuf + 12
  wr_set pScr4 := pTrBuf; wr_set pCR := pScr4 + 4; wr_set pCC := pCR + capC; wr_set pDV := pCC + capC
  wr_set pDE := pDV + capV; wr_set pPos1 := pDE + capV; wr_set pPos2 := pPos1 + capV
  wr_set pGe := pPos2 + capV; wr_set pGw := pGe + capV; wr_set pPeel1 := pGw + capV
  have hp2_4' : p2W[4]'(by wr_omega) = s.sigma := by rw [← List.getD_eq_getElem]; exact hp2_4
  have hp2_5' : p2W[5]'(by wr_omega) = s.pGTC := by rw [← List.getD_eq_getElem]; exact hp2_5
  have hpTr_lt : pTrBuf + l131Phase3TraceAllocASpace s.n s.d.h < 2 ^ w := by
    dsimp only [pTrBuf, l131RunPhase3TraceSpace] at hpBuf ⊢; wr_omega
  have hBnds := And.intro hpWD (And.intro hpTD (And.intro hsh (And.intro hpP2
    (And.intro hpGTC (And.intro hpBuf hpTr_lt)))))
  clear hpWD hpTD hsh hpP2 hpGTC hpBuf hpTr_lt
  sep_apply (show Assn.free pBuf (l131RunPhase3TraceSpace s.n s.d.h) =
      Assn.free pOutA 10 * Assn.free pOutL 2 * Assn.free pTrBuf (l131Phase3TraceAllocASpace s.n s.d.h) by
    rw [show l131RunPhase3TraceSpace s.n s.d.h = 10 + (2 + l131Phase3TraceAllocASpace s.n s.d.h) by
      dsimp only [l131RunPhase3TraceSpace]; wr_omega]
    simp only [free_split_r3a, mul_assoc]
    have h1 : pBuf + 10 + 2 = pTrBuf := by wr_omega
    simp only [h1]; rfl)
  sep_step; rw [hp2_4']
  sep_step; rw [hp2_5']
  clear hp2_4' hp2_5'
  sep_step; sep_step; sep_step
  sep_apply (show s.d.assn s.pWD =
      Assn.list s.pWD s.d.words *
      wallReadAssn s.d.pOH s.d.pVH s.d.pOHE s.d.pHE s.d.pOV s.d.pVV s.d.pOVE s.d.pVE s.d.pBT s.d.Q
        s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt from rfl)
  sep_step from (s.n, s.pWD, s.d, pTrBuf, pOutA)
  (try subst pMid1)
  sep_apply (show Assn.list s.pWD s.d.words *
      wallReadAssn s.d.pOH s.d.pVH s.d.pOHE s.d.pHE s.d.pOV s.d.pVV s.d.pOVE s.d.pVE s.d.pBT s.d.Q
        s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt = s.d.assn s.pWD from rfl)
  sep_apply (show Assn.free pTrBuf (l131Phase3TraceAllocASpace s.n s.d.h) =
      Assn.free pScr4 4 * Assn.free pCR capC * Assn.free pCC capC *
      Assn.free pDV capV * Assn.free pDE capV * Assn.free pPos1 capV * Assn.free pPos2 capV *
      Assn.free pGe capV * Assn.free pGw capV * Assn.free pPeel1 17 by
    rw [show l131Phase3TraceAllocASpace s.n s.d.h =
        4 + (capC + (capC + (capV + (capV + (capV + (capV + (capV + (capV + 17)))))))) by
      dsimp only [l131Phase3TraceAllocASpace, capC, capV]; wr_omega]
    simp only [free_split_r3a, mul_assoc]; rfl)
  sep_step from (s, pTrBuf, pOutA, pOutL)
  sep_apply (show Assn.list pScr4 [pCR, pCC, pDV, pDE] *
      Assn.free pCR capC * Assn.free pCC capC * Assn.free pDV capV * Assn.free pDE capV =
      l131TraceScratchAssn pTrBuf s.n s.d.h from rfl)
  have hcost : l131RunPhase3TraceCost s.d.h s.n ≥
      280 + l131Phase3TraceTracksCost s.d.h s.n + 140 := by
    dsimp only [l131RunPhase3TraceCost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [pOutA, pTrBuf, l131RunPhase3TraceSpace]; exact Nat.add_assoc _ _ _

public theorem l131RunPhase3Peel1_meets {w : ℕ} {p : Program} {f peelAllocP peelRunP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase3Peel1 peelAllocP peelRunP))
    (hPA : Meets w p peelAllocP ((l131PeelBufAllocSpec w).withCost fun _ _ => 260))
    (hPR : Meets w p peelRunP ((l131PeelRunWithFacesSpec w).withCost fun (u, _, _, _) _ =>
      l131PeelRunWithFacesCost u.M.F u.C.length)) :
    Meets w p f ((l131RunPhase3Peel1Spec w).withCost fun u _ =>
      l131RunPhase3Peel1Cost u.M_fin.F u.Γ_e.length) := by
  sep_enter u with hp2L hrefL hoaL holL hMatch hMval hMeul hMcyc hGeLe
    hpP2 hpRef hpRes2 hp3Tr hpT0 hpT1 hpT2 hpLab hpCF hpGe hpPeel hpBuf
  apply r3a_hide_post; intro Q' hQ'
  wr_set F := u.M_fin.F; wr_set capV := u.n + 1
  wr_set pM5 := u.pBuf; wr_set pOutB1 := u.pBuf + 5; wr_set pOutF1 := u.pBuf + 15; wr_set pMid1 := u.pBuf + 18
  wr_set pOnC := pMid1; wr_set pTank := pOnC + F; wr_set pCycA := pTank + (F + F)
  wr_set pKept := pCycA + capV; wr_set pOTN := pKept + F; wr_set pNT0 := pOTN + F
  wr_set pNT1 := pNT0 + F; wr_set pNT2 := pNT1 + F; wr_set pNLab := pNT2 + F
  have hp2_6 : u.p2W[6]'(by wr_omega) = u.pT0 := by rw [← List.getD_eq_getElem]; exact hMatch.1
  have hp2_7 : u.p2W[7]'(by wr_omega) = u.pT1 := by rw [← List.getD_eq_getElem]; exact hMatch.2.1
  have hp2_8 : u.p2W[8]'(by wr_omega) = u.pT2 := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.1
  have hp2_9 : u.p2W[9]'(by wr_omega) = u.pLab := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.1
  have href7 : u.refW[7]'(by wr_omega) = u.pCF := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.1
  have hoa7 : u.outA[7]'(by wr_omega) = u.pGe := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.2.1
  have hoa9 : u.outA[9]'(by wr_omega) = u.pPeel1 := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.2.2.1
  have hol0 : u.outL[0]'(by wr_omega) = u.Γ_e.length := by
    rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.2.2.2.2
  have hcapV_lt : u.n + 1 < 2 ^ w := by
    dsimp only [l131RunPhase3Peel1Space, l131PeelBufSpace] at hpBuf; wr_omega
  have hpMid_lt : pMid1 + l131PeelBufSpace capV F < 2 ^ w := by
    dsimp only [pMid1, capV, l131RunPhase3Peel1Space] at hpBuf ⊢; wr_omega
  have hBnds := And.intro hGeLe (And.intro hpP2 (And.intro hpRef (And.intro hpRes2 (And.intro hp3Tr
    (And.intro hpT0 (And.intro hpT1 (And.intro hpT2 (And.intro hpLab (And.intro hpCF
      (And.intro hpGe (And.intro hpPeel (And.intro hpBuf (And.intro hpMid_lt
        (And.intro hcapV_lt u.hiCore))))))))))))))
  clear hGeLe hpP2 hpRef hpRes2 hp3Tr hpT0 hpT1 hpT2 hpLab hpCF hpGe hpPeel hpBuf hpMid_lt hcapV_lt
  sep_apply (show Assn.free u.pBuf (l131RunPhase3Peel1Space u.n F) =
      Assn.free pM5 5 * Assn.free pOutB1 10 * Assn.free pOutF1 3 * Assn.free pMid1 (l131PeelBufSpace capV F) by
    rw [show l131RunPhase3Peel1Space u.n F = 5 + (10 + (3 + l131PeelBufSpace capV F)) by
      dsimp only [l131RunPhase3Peel1Space, capV]; wr_omega]
    simp only [free_split_r3a, mul_assoc]
    have h1 : u.pBuf + 5 + 10 = pOutF1 := by wr_omega
    have h2 : pOutF1 + 3 = pMid1 := by wr_omega
    simp only [h1, h2]; rfl)
  sep_step; subst pT0; rw [hp2_6]
  sep_step; subst pT1; rw [hp2_7]
  sep_step; subst pT2; rw [hp2_8]
  sep_step; subst pLab; rw [hp2_9]
  sep_step; subst pCF; rw [href7]
  sep_step; (try subst iCore); sep_step; (try subst fFin)
  sep_step; subst pGe; rw [hoa7]
  sep_step; subst pPeel1; rw [hoa9]
  sep_step; subst lenE; rw [hol0]
  clear hp2_6 hp2_7 hp2_8 hp2_9 href7 hoa7 hoa9 hol0
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (capV, F, pMid1, pOutB1)
  (try subst pNext)
  sep_apply (show Assn.free pM5 5 = Assn.list pM5 (List.replicate 5 0) from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; (try subst fCen)
  sep_apply (show l131MapPrefixAssn u.pT0 u.pT1 u.pT2 u.pLab u.M_fin =
      Assn.list u.pT0 (mapT0Table u.M_fin.toMap) * Assn.list u.pT1 (mapT1Table u.M_fin.toMap) *
      Assn.list u.pT2 (mapT2Table u.M_fin.toMap) * Assn.list u.pLab (nodeMapLabTable u.M_fin) from rfl)
  sep_apply (show Assn.free pMid1 (l131PeelBufSpace capV F) =
      Assn.free pOnC F * Assn.free pTank (F + F) * Assn.free pCycA capV *
      Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F by
    rw [show l131PeelBufSpace capV F = F + ((F + F) + (capV + (F + (F + (F + (F + (F + F))))))) by
      dsimp only [l131PeelBufSpace]; wr_omega]
    simp only [free_split_r3a, mul_assoc]; rfl)
  let fCenFin : Fin F := ⟨u.cellFaces[u.iCore]'u.hiCore, u.hfCen⟩
  sep_step from (⟨u.M_fin, u.Γ_e, fCenFin, u.pT0, u.pT1, u.pT2, u.pLab, u.pGe, u.pPeel1, pMid1, capV⟩,
    pM5, pOutB1, pOutF1)
  (try subst fSph)
  sep_apply (show
      Assn.list u.pT0 (mapT0Table u.M_fin.toMap) * Assn.list u.pT1 (mapT1Table u.M_fin.toMap) *
      Assn.list u.pT2 (mapT2Table u.M_fin.toMap) * Assn.list u.pLab (nodeMapLabTable u.M_fin) =
      l131MapPrefixAssn u.pT0 u.pT1 u.pT2 u.pLab u.M_fin from rfl)
  let C' := u.M_fin.toMap.alignCycleToSide u.Γ_e fCenFin
  let M_sph := concretePeelMap u.M_fin C' (keptFlagsBySide u.M_fin.toMap side)
  sep_apply (show
      Assn.list pNT0 (mapT0Table M_sph.toMap) * Assn.list pNT1 (mapT1Table M_sph.toMap) *
      Assn.list pNT2 (mapT2Table M_sph.toMap) * Assn.list pNLab (nodeMapLabTable M_sph) =
      l131MapPrefixAssn pNT0 pNT1 pNT2 pNLab M_sph from rfl)
  sep_apply (show
      Assn.free (pNT0 + M_sph.F) (F - M_sph.F) * Assn.free (pNT1 + M_sph.F) (F - M_sph.F) *
      Assn.free (pNT2 + M_sph.F) (F - M_sph.F) * Assn.free (pNLab + M_sph.F) (F - M_sph.F) =
      l131MapTailAssn pNT0 pNT1 pNT2 pNLab F M_sph from rfl)
  have hcost : l131RunPhase3Peel1Cost F u.Γ_e.length ≥
      260 + l131PeelRunWithFacesCost F u.Γ_e.length + 280 := by
    dsimp only [l131RunPhase3Peel1Cost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase3Peel1Cost, F] at *; wr_omega
  · dsimp only [pM5, pMid1, capV, F, l131RunPhase3Peel1Space]; exact Nat.add_assoc _ _ _

/-! ## 2. Phase-3B Part 1: `l131FillSphA1`, `l131FillSphA2`, `l131RunPhase3SphPE` -/

@[expose] public section

/-- Fill the 9-word `L131SphPostInput.argWords` array `[pLab, pGe, lenE, pGw, lenW, pOTN1, pSide1,
pSh, nC]` at `pA1`. (`pP3Tr` holds `outA` at `+0` and `outL` at `+10`; `pP3P1` holds `outB1` at `+5`.) -/
wram_def l131FillSphA1 (pP2, pRef12, pP3Tr, pP3P1, pA1) {
  a := mem[pP2 + 9]; mem[pA1 + 0] := a
  a := mem[pP3Tr + 7]; mem[pA1 + 1] := a
  a := mem[pP3Tr + 10]; mem[pA1 + 2] := a
  a := mem[pP3Tr + 8]; mem[pA1 + 3] := a
  a := mem[pP3Tr + 11]; mem[pA1 + 4] := a
  a := mem[pP3P1 + 9]; mem[pA1 + 5] := a
  a := mem[pP3P1 + 6]; mem[pA1 + 6] := a
  a := mem[pRef12 + 10]; mem[pA1 + 7] := a
  a := mem[pRef12 + 0]; mem[pA1 + 8] := a
  return 0
}

def l131FillSphA1Spec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p2W, refW, outA, outL, outB1, pP2, pRef12, pP3Tr, pP3P1, pA1) args =>
    ⌜args = [pP2, pRef12, pP3Tr, pP3P1, pA1] ∧
      p2W.length = 12 ∧ refW.length = 12 ∧ outA.length = 10 ∧ outL.length = 2 ∧ outB1.length = 10 ∧
      pP2 + 12 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧ pP3Tr + 12 < 2 ^ w ∧ pP3P1 + 18 < 2 ^ w ∧ pA1 + 9 < 2 ^ w⌝ *
    Assn.list pP2 p2W * Assn.list pRef12 refW *
    Assn.list pP3Tr outA * Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 *
    Assn.free pA1 9
  post := fun (p2W, refW, outA, outL, outB1, pP2, pRef12, pP3Tr, pP3P1, pA1) args ret =>
    ⌜args = [pP2, pRef12, pP3Tr, pP3P1, pA1] ∧ ret = 0⌝ *
    Assn.list pP2 p2W * Assn.list pRef12 refW *
    Assn.list pP3Tr outA * Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1 *
    Assn.list pA1 [p2W.getD 9 0, outA.getD 7 0, outL.getD 0 0, outA.getD 8 0, outL.getD 1 0,
      outB1.getD 4 0, outB1.getD 1 0, refW.getD 10 0, refW.getD 0 0]

/-- Fill the 6-word `L131SphEdgesInput.argWords` array `[pG, mG, pInZ, pEO, pED, pCTG]` at `pA2`. -/
wram_def l131FillSphA2 (pMeta, pP2Ptr, pRef12, pA2) {
  a := mem[pMeta + 0]; mem[pA2 + 0] := a
  a := mem[pMeta + 2]; mem[pA2 + 1] := a
  a := mem[pP2Ptr + 0]; mem[pA2 + 2] := a
  a := mem[pRef12 + 5]; mem[pA2 + 3] := a
  a := mem[pRef12 + 6]; mem[pA2 + 4] := a
  a := mem[pP2Ptr + 2]; mem[pA2 + 5] := a
  return 0
}

def l131FillSphA2Spec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (metaW, ptrW, refW, pMeta, pP2Ptr, pRef12, pA2) args =>
    ⌜args = [pMeta, pP2Ptr, pRef12, pA2] ∧
      metaW.length = 11 ∧ ptrW.length = 10 ∧ refW.length = 12 ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧ pA2 + 6 < 2 ^ w⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW * Assn.free pA2 6
  post := fun (metaW, ptrW, refW, pMeta, pP2Ptr, pRef12, pA2) args ret =>
    ⌜args = [pMeta, pP2Ptr, pRef12, pA2] ∧ ret = 0⌝ *
    Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pRef12 refW *
    Assn.list pA2 [metaW.getD 0 0, metaW.getD 2 0, ptrW.getD 0 0,
      refW.getD 5 0, refW.getD 6 0, ptrW.getD 2 0]

def l131RunPhase3SphPESpace (lenE lenW nC mG : ℕ) : ℕ :=
  29 + l131Phase3SphPESpace lenE lenW nC mG

/-- Execute Phase 3B Part 1 (fill `pA1`/`pA2`, allocate `pPtrs`, run `l131Phase3SphPost` and
`l131Phase3SphEdges`), writing `[kSph, ceELen]` to `pBuf + 27 .. pBuf + 28` and returning `pNext`.
-/
wram_def l131RunPhase3SphPE (fillA1P fillA2P peAllocP sphPostP sphEdgesP : ℕ)
    (pMeta, pP2Ptr, pP2, pRef12, pP3Tr, pP3P1, pBuf) {
  pA1 := pBuf; pA2 := pBuf + 9; pPtrs := pBuf + 15; pRes := pBuf + 27; pPEBuf := pBuf + 29
  tmp := fillA1P(pP2, pRef12, pP3Tr, pP3P1, pA1)
  tmp := fillA2P(pMeta, pP2Ptr, pRef12, pA2)
  lenE := mem[pA1 + 2]; lenW := mem[pA1 + 4]; nC := mem[pA1 + 8]; mG := mem[pA2 + 1]
  pNext := peAllocP(lenE, lenW, nC, mG, pPEBuf, pPtrs)
  kSph := sphPostP(pA1, pPtrs)
  ceELen := sphEdgesP(pA2, kSph, pPtrs)
  mem[pRes + 0] := kSph; mem[pRes + 1] := ceELen
  return pNext
}

/-- Bundled descriptor tables read by `l131RunPhase3SphPE`. -/
def l131SphPEDescAssn (pMeta pP2Ptr pP2 pRef12 pP3Tr pP3P1 : ℕ)
    (metaW ptrW p2W refW outA outL outB1 : List ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list pP2Ptr ptrW * Assn.list pP2 p2W * Assn.list pRef12 refW *
  Assn.list pP3Tr outA * Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 5) outB1

/-- Bundled read-only arrays for `l131Phase3SphPost`. -/
def l131SphPostReadAssn (s1 : L131SphPostInput) : Assn :=
  Assn.list s1.pLab s1.lab * Assn.list s1.pGe s1.ge * Assn.list s1.pGw s1.gw *
  Assn.list s1.pOTN s1.otn * Assn.list s1.pSide s1.side * Assn.list s1.pSh s1.shrunk

/-- Bundled read-only arrays for `l131Phase3SphEdges`. -/
def l131SphEdgesReadAssn (G : Graph) (inZ compEdgeToG : List ℕ) (nC : ℕ)
    (fE : ℕ → List ℕ) (pG pInZ pEO pED pCTG : ℕ) : Assn :=
  Assn.list pG G.encode * Assn.list pInZ inZ * Assn.adj pEO pED nC fE * Assn.list pCTG compEdgeToG

structure L131RunPhase3SphPEInput where
  post1 : L131SphPostInput
  G : Graph
  (inZ compEdgeToG : List ℕ)
  fE : ℕ → List ℕ
  (pG pInZ pEO pED pCTG : ℕ)
  (pMeta pP2Ptr pP2 pRef12 pP3Tr pP3P1 pBuf : ℕ)
  (metaW ptrW p2W refW outA outL outB1 : List ℕ)

def L131RunPhase3SphPEInput.ArgsMatch (u : L131RunPhase3SphPEInput) : Prop :=
  let s1 := u.post1; let nC := s1.shrunk.length
  [u.p2W.getD 9 0, u.outA.getD 7 0, u.outL.getD 0 0, u.outA.getD 8 0, u.outL.getD 1 0,
   u.outB1.getD 4 0, u.outB1.getD 1 0, u.refW.getD 10 0, u.refW.getD 0 0] =
    [s1.pLab, s1.pGe, s1.ge.length, s1.pGw, s1.gw.length, s1.pOTN, s1.pSide, s1.pSh, nC] ∧
  [u.metaW.getD 0 0, u.metaW.getD 2 0, u.ptrW.getD 0 0,
   u.refW.getD 5 0, u.refW.getD 6 0, u.ptrW.getD 2 0] =
    [u.pG, u.G.m, u.pInZ, u.pEO, u.pED, u.pCTG]

def l131RunPhase3SphPESpec (w : ℕ) : Spec L131RunPhase3SphPEInput where
  pre := fun u args =>
    let s1 := u.post1; let nC := s1.shrunk.length
    let pPEBuf := u.pBuf + 29
    let kept := filterCellsPref s1.shrunk s1.side nC
    ⌜args = [u.pMeta, u.pP2Ptr, u.pP2, u.pRef12, u.pP3Tr, u.pP3P1, u.pBuf] ∧
      s1.mG = u.G.m ∧ s1.pBuf = pPEBuf ∧
      u.metaW.length = 11 ∧ u.ptrW.length = 10 ∧ u.p2W.length = 12 ∧ u.refW.length = 12 ∧
      u.outA.length = 10 ∧ u.outL.length = 2 ∧ u.outB1.length = 10 ∧
      u.ArgsMatch ∧
      (∀ x ∈ s1.ge, x < s1.lab.length) ∧ (∀ x ∈ s1.gw, x < s1.otn.length) ∧
      (∀ fc ∈ s1.shrunk, fc < s1.side.length ∧ fc < s1.otn.length) ∧
      u.G.IsValid ∧ u.inZ.length = u.G.n ∧ (∀ v < u.G.n, u.inZ.getD v 0 ≤ 1) ∧
      kept.length ≤ nC ∧ (∀ i ∈ kept, i < nC) ∧ 1 + kept.length < 2 ^ w ∧
      (∀ i ∈ kept, ∀ j ∈ u.fE i, j < u.compEdgeToG.length ∧ u.compEdgeToG.getD j 0 < u.G.m) ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pP2Ptr + 10 < 2 ^ w ∧ u.pP2 + 12 < 2 ^ w ∧
      u.pRef12 + 12 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧ u.pP3P1 + 18 < 2 ^ w ∧
      u.pBuf + l131RunPhase3SphPESpace s1.ge.length s1.gw.length nC u.G.m < 2 ^ w ∧
      s1.pLab + s1.lab.length < 2 ^ w ∧ s1.pGe + s1.ge.length < 2 ^ w ∧
      s1.pGw + s1.gw.length < 2 ^ w ∧ s1.pOTN + s1.otn.length < 2 ^ w ∧
      s1.pSide + s1.side.length < 2 ^ w ∧ s1.pSh + nC < 2 ^ w ∧
      u.pG + u.G.encode.length < 2 ^ w ∧ u.pInZ + u.G.n < 2 ^ w ∧
      u.pEO + nC + 1 < 2 ^ w ∧ u.pED + start u.fE nC < 2 ^ w ∧
      u.pCTG + u.compEdgeToG.length < 2 ^ w⌝ *
    l131SphPEDescAssn u.pMeta u.pP2Ptr u.pP2 u.pRef12 u.pP3Tr u.pP3P1
      u.metaW u.ptrW u.p2W u.refW u.outA u.outL u.outB1 *
    l131SphPostReadAssn s1 *
    l131SphEdgesReadAssn u.G u.inZ u.compEdgeToG nC u.fE u.pG u.pInZ u.pEO u.pED u.pCTG *
    Assn.free u.pBuf (l131RunPhase3SphPESpace s1.ge.length s1.gw.length nC u.G.m)
  post := fun u args ret =>
    let s1 := u.post1; let nC := s1.shrunk.length
    let pPEBuf := u.pBuf + 29
    let kept := filterCellsPref s1.shrunk s1.side nC
    let ow := markCellsMappedFold kept u.fE u.compEdgeToG 1 (List.replicate u.G.m 0) kept.length
    let ceE := centerEdgesPref u.G u.inZ ow u.G.m
    let pOmE := pPEBuf + 4; let pGws := pOmE + s1.ge.length
    let pKept := pGws + s1.gw.length; let pCF1 := pKept + nC
    let pBOff := pCF1 + nC + u.G.m + 3; let pBDat := pBOff + (nC + 1) + nC
    let pCeE := pBDat + u.G.m
    ⌜args = [u.pMeta, u.pP2Ptr, u.pP2, u.pRef12, u.pP3Tr, u.pP3P1, u.pBuf] ∧
      ret = u.pBuf + l131RunPhase3SphPESpace s1.ge.length s1.gw.length nC u.G.m⌝ *
    l131SphPEDescAssn u.pMeta u.pP2Ptr u.pP2 u.pRef12 u.pP3Tr u.pP3P1
      u.metaW u.ptrW u.p2W u.refW u.outA u.outL u.outB1 *
    l131SphPostReadAssn s1 *
    l131SphEdgesReadAssn u.G u.inZ u.compEdgeToG nC u.fE u.pG u.pInZ u.pEO u.pED u.pCTG *
    Assn.list (u.pBuf + 15) (l131Phase3SphPEPtrs s1.ge.length s1.gw.length nC u.G.m pPEBuf) *
    Assn.list (u.pBuf + 27) [kept.length, ceE.length] *
    Assn.list pOmE (s1.ge.map fun x => s1.lab.getD x 0) *
    Assn.list pGws (s1.gw.map fun x => s1.otn.getD x 0) *
    Assn.list pKept kept * Assn.free (pKept + kept.length) (nC - kept.length) *
    Assn.list pCF1 (mapFacesPref s1.shrunk s1.otn nC) *
    Assn.adj pBOff pBDat kept.length (bucketList ow u.G.m) *
    Assn.list pCeE ceE

def l131RunPhase3SphPECost (lenE lenW nC mG kSph totE : ℕ) : ℕ :=
  spherePostPeelCost lenE lenW nC + l131Phase3SphEdgesCost kSph mG totE + 1300

end

public theorem l131FillSphA1_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillSphA1) :
    Meets w p f ((l131FillSphA1Spec w).withCost fun _ _ => 240) := by
  sep_enter ⟨p2W, refW, outA, outL, outB1, pP2, pRef12, pP3Tr, pP3P1, pA1⟩ with
    hp2L hrefL hoaL holL hobL hpP2 hpRef hpTr hpP1 hpA1
  rcases p2W with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hp2L; done)
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrefL; done)
  rcases outA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hoaL; done)
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases outB1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hobL; done)
  sep_apply (show Assn.free pA1 9 =
      Assn.list pA1 (List.replicate 5 0) * Assn.list (pA1 + 5) (List.replicate 4 0) by
    have := free_split_r3a pA1 5 4; simpa [Assn.free] using this)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list pA1 [x9, a7, l0, a8, l1] * Assn.list (pA1 + 5) [b4, b1, r10, r0] =
      Assn.list pA1 [x9, a7, l0, a8, l1, b4, b1, r10, r0] by
    rw [show pA1 + 5 = pA1 + ([x9, a7, l0, a8, l1] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131FillSphA2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillSphA2) :
    Meets w p f ((l131FillSphA2Spec w).withCost fun _ _ => 180) := by
  sep_enter ⟨metaW, ptrW, refW, pMeta, pP2Ptr, pRef12, pA2⟩ with hmL hpL hrL hpM hpP hpR hpA2
  rcases metaW with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hmL; done)
  rcases ptrW with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨q9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpL; done)
  rcases refW with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | ⟨r9, _ | ⟨r10, _ | ⟨r11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL; done)
  sep_apply (show Assn.free pA2 6 = Assn.list pA2 (List.replicate 6 0) from rfl)
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step

public theorem l131RunPhase3SphPE_meets {w : ℕ} {p : Program}
    {f fillA1P fillA2P peAllocP sphPostP sphEdgesP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase3SphPE fillA1P fillA2P peAllocP sphPostP sphEdgesP))
    (hA1 : Meets w p fillA1P ((l131FillSphA1Spec w).withCost fun _ _ => 240))
    (hA2 : Meets w p fillA2P ((l131FillSphA2Spec w).withCost fun _ _ => 180))
    (hAl : Meets w p peAllocP ((l131Phase3SphPEAllocSpec w).withCost fun _ _ => 280))
    (hPo : Meets w p sphPostP ((l131Phase3SphPostSpec w).withCost fun (s, _, _) _ =>
      spherePostPeelCost s.ge.length s.gw.length s.shrunk.length + 220))
    (hEd : Meets w p sphEdgesP ((l131Phase3SphEdgesSpec w).withCost fun (s, _, _) _ =>
      l131Phase3SphEdgesCost s.kept.length s.G.m (s.kept.map fun i => (s.fE i).length).sum)) :
    Meets w p f ((l131RunPhase3SphPESpec w).withCost fun u _ =>
      let kept := filterCellsPref u.post1.shrunk u.post1.side u.post1.shrunk.length
      l131RunPhase3SphPECost u.post1.ge.length u.post1.gw.length u.post1.shrunk.length u.G.m
        kept.length (kept.map fun i => (u.fE i).length).sum) := by
  sep_enter u with hmG_eq hpB_eq hmL hpL hp2L hrL hoaL holL hobL hMatch
    hge hgw hsh hG hinZL hinZ hkLe hkLt hkW hfE
    hpM hpP hpP2 hpR hpTr hpP1 hpBuf hpLab hpGe hpGw hpOTN hpSide hpSh hpG hpInZ hpEO hpED hpCTG
  apply r3a_hide_post; intro Q' hQ'
  wr_set s1 := u.post1; wr_set nC := s1.shrunk.length
  wr_set pA1 := u.pBuf; wr_set pA2 := u.pBuf + 9; wr_set pPtrs := u.pBuf + 15
  wr_set pRes := u.pBuf + 27; wr_set pPEBuf := u.pBuf + 29
  wr_set kept := filterCellsPref s1.shrunk s1.side nC
  wr_set pOut4 := pPEBuf; wr_set pOmE := pOut4 + 4; wr_set pGws := pOmE + s1.ge.length
  wr_set pKept := pGws + s1.gw.length; wr_set pCF1 := pKept + nC; wr_set pEOw := pCF1 + nC
  wr_set pB3 := pEOw + u.G.m; wr_set pBOff := pB3 + 3; wr_set pBCur := pBOff + (nC + 1)
  wr_set pBDat := pBCur + nC; wr_set pCeE := pBDat + u.G.m
  have hpA1_lt : pA1 + 9 < 2 ^ w := by dsimp only [pA1, l131RunPhase3SphPESpace] at hpBuf ⊢; wr_omega
  have hpA2_lt : pA2 + 6 < 2 ^ w := by dsimp only [pA2, l131RunPhase3SphPESpace] at hpBuf ⊢; wr_omega
  have hpPtrs_lt : pPtrs + 12 < 2 ^ w := by dsimp only [pPtrs, l131RunPhase3SphPESpace] at hpBuf ⊢; wr_omega
  have hpPE_lt : pPEBuf + l131Phase3SphPESpace s1.ge.length s1.gw.length nC u.G.m < 2 ^ w := by
    dsimp only [pPEBuf, l131RunPhase3SphPESpace] at hpBuf ⊢; wr_omega
  have hpPE_lt1 : s1.pBuf + l131Phase3SphPESpace s1.ge.length s1.gw.length s1.shrunk.length s1.mG < 2 ^ w := by
    rw [hpB_eq, hmG_eq]; exact hpPE_lt
  have hBnds := And.intro hpM (And.intro hpP (And.intro hpP2 (And.intro hpR (And.intro hpTr
    (And.intro hpP1 (And.intro hpBuf (And.intro hpLab (And.intro hpGe (And.intro hpGw
      (And.intro hpOTN (And.intro hpSide (And.intro hpSh (And.intro hpG (And.intro hpInZ
        (And.intro hpEO (And.intro hpED (And.intro hpCTG (And.intro hkLe (And.intro hkW
          (And.intro hpA1_lt (And.intro hpA2_lt (And.intro hpPtrs_lt
            (And.intro hpPE_lt hpPE_lt1)))))))))))))))))))))))
  clear hpM hpP hpP2 hpR hpTr hpP1 hpBuf hpLab hpGe hpGw hpOTN hpSide hpSh hpG hpInZ hpEO hpED hpCTG
    hkLe hkW hpA1_lt hpA2_lt hpPtrs_lt hpPE_lt hpPE_lt1
  sep_apply (show Assn.free u.pBuf (l131RunPhase3SphPESpace s1.ge.length s1.gw.length nC u.G.m) =
      Assn.free pA1 9 * Assn.free pA2 6 * Assn.free pPtrs 12 * Assn.free pRes 2 *
      Assn.free pPEBuf (l131Phase3SphPESpace s1.ge.length s1.gw.length nC u.G.m) by
    rw [show l131RunPhase3SphPESpace s1.ge.length s1.gw.length nC u.G.m =
        9 + (6 + (12 + (2 + l131Phase3SphPESpace s1.ge.length s1.gw.length nC u.G.m))) by
      dsimp only [l131RunPhase3SphPESpace]; wr_omega]
    simp only [free_split_r3a, mul_assoc]
    have h1 : u.pBuf + 9 + 6 = pPtrs := by wr_omega
    have h2 : pPtrs + 12 = pRes := by wr_omega
    have h3 : pRes + 2 = pPEBuf := by wr_omega
    simp only [h1, h2, h3]; rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131SphPEDescAssn u.pMeta u.pP2Ptr u.pP2 u.pRef12 u.pP3Tr u.pP3P1
        u.metaW u.ptrW u.p2W u.refW u.outA u.outL u.outB1 =
      Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pP2 u.p2W *
      Assn.list u.pRef12 u.refW * Assn.list u.pP3Tr u.outA *
      Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 from rfl)
  sep_step from (u.p2W, u.refW, u.outA, u.outL, u.outB1, u.pP2, u.pRef12, u.pP3Tr, u.pP3P1, pA1)
  sep_step from (u.metaW, u.ptrW, u.refW, u.pMeta, u.pP2Ptr, u.pRef12, pA2)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list u.pP2Ptr u.ptrW * Assn.list u.pP2 u.p2W *
      Assn.list u.pRef12 u.refW * Assn.list u.pP3Tr u.outA *
      Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 5) u.outB1 =
      l131SphPEDescAssn u.pMeta u.pP2Ptr u.pP2 u.pRef12 u.pP3Tr u.pP3P1
        u.metaW u.ptrW u.p2W u.refW u.outA u.outL u.outB1 from rfl)
  sep_apply (show Assn.list pA1 [u.p2W.getD 9 0, u.outA.getD 7 0, u.outL.getD 0 0, u.outA.getD 8 0,
      u.outL.getD 1 0, u.outB1.getD 4 0, u.outB1.getD 1 0, u.refW.getD 10 0, u.refW.getD 0 0] =
      Assn.list pA1 [s1.pLab, s1.pGe, s1.ge.length, s1.pGw, s1.gw.length, s1.pOTN, s1.pSide, s1.pSh, nC] by
    rw [hMatch.1])
  sep_apply (show Assn.list pA2 [u.metaW.getD 0 0, u.metaW.getD 2 0, u.ptrW.getD 0 0,
      u.refW.getD 5 0, u.refW.getD 6 0, u.ptrW.getD 2 0] =
      Assn.list pA2 [u.pG, u.G.m, u.pInZ, u.pEO, u.pED, u.pCTG] by
    rw [hMatch.2])
  sep_step; (try subst lenE); sep_step; (try subst lenW); sep_step; (try subst nC_1); sep_step; (try subst mG)
  sep_step from (s1.ge.length, s1.gw.length, nC, u.G.m, pPEBuf, pPtrs)
  (try subst pNext)
  sep_apply (show Assn.free pPEBuf (l131Phase3SphPESpace s1.ge.length s1.gw.length nC u.G.m) =
      Assn.free pOut4 4 * Assn.free pOmE s1.ge.length * Assn.free pGws s1.gw.length *
      Assn.free pKept nC * Assn.free pCF1 nC * Assn.free pEOw (3 + 2 * nC + 1 + 3 * u.G.m) by
    rw [show l131Phase3SphPESpace s1.ge.length s1.gw.length nC u.G.m =
        4 + (s1.ge.length + (s1.gw.length + (nC + (nC + (3 + 2 * nC + 1 + 3 * u.G.m))))) by
      dsimp only [l131Phase3SphPESpace]; wr_omega]
    simp only [free_split_r3a, mul_assoc]; rfl)
  sep_apply (show l131SphPostReadAssn s1 =
      Assn.list s1.pLab s1.lab * Assn.list s1.pGe s1.ge * Assn.list s1.pGw s1.gw *
      Assn.list s1.pOTN s1.otn * Assn.list s1.pSide s1.side * Assn.list s1.pSh s1.shrunk from rfl)
  sep_apply (show Assn.list pPtrs (l131Phase3SphPEPtrs s1.ge.length s1.gw.length nC u.G.m pPEBuf) =
      Assn.list pPtrs (l131Phase3SphPEPtrs s1.ge.length s1.gw.length s1.shrunk.length s1.mG s1.pBuf) by
    rw [hpB_eq, hmG_eq])
  sep_apply (show Assn.free pOut4 4 * Assn.free pOmE s1.ge.length * Assn.free pGws s1.gw.length *
      Assn.free pKept nC * Assn.free pCF1 nC =
      Assn.free s1.pBuf 4 * Assn.free (s1.pBuf + 4) s1.ge.length *
      Assn.free (s1.pBuf + 4 + s1.ge.length) s1.gw.length *
      Assn.free (s1.pBuf + 4 + s1.ge.length + s1.gw.length) s1.shrunk.length *
      Assn.free (s1.pBuf + 4 + s1.ge.length + s1.gw.length + s1.shrunk.length) s1.shrunk.length by
    rw [hpB_eq])
  sep_step from (s1, pA1, pPtrs)
  (try subst kSph)
  sep_apply (show
      Assn.list s1.pLab s1.lab * Assn.list s1.pGe s1.ge * Assn.list s1.pGw s1.gw *
      Assn.list s1.pOTN s1.otn * Assn.list s1.pSide s1.side * Assn.list s1.pSh s1.shrunk =
      l131SphPostReadAssn s1 from rfl)
  sep_apply (show Assn.list pPtrs (l131Phase3SphPEPtrs s1.ge.length s1.gw.length s1.shrunk.length s1.mG s1.pBuf) =
      Assn.list pPtrs (l131Phase3SphPEPtrs s1.ge.length s1.gw.length nC u.G.m pPEBuf) by
    rw [hpB_eq, hmG_eq])
  sep_apply (show Assn.list (s1.pBuf + 4 + s1.ge.length + s1.gw.length) kept = Assn.list pKept kept by
    rw [hpB_eq])
  sep_apply (show Assn.free pEOw (3 + 2 * nC + 1 + 3 * u.G.m) =
      Assn.free pEOw u.G.m * Assn.free pB3 3 * Assn.free pBOff (nC + 1) *
      Assn.free pBCur nC * Assn.free pBDat u.G.m * Assn.free pCeE u.G.m by
    rw [show 3 + 2 * nC + 1 + 3 * u.G.m = u.G.m + (3 + ((nC + 1) + (nC + (u.G.m + u.G.m)))) by wr_omega]
    simp only [free_split_r3a, mul_assoc]; rfl)
  sep_apply (show l131SphEdgesReadAssn u.G u.inZ u.compEdgeToG nC u.fE u.pG u.pInZ u.pEO u.pED u.pCTG =
      Assn.list u.pG u.G.encode * Assn.list u.pInZ u.inZ * Assn.adj u.pEO u.pED nC u.fE *
      Assn.list u.pCTG u.compEdgeToG from rfl)
  sep_step from (⟨u.G, u.inZ, kept, u.compEdgeToG, nC, s1.ge.length, s1.gw.length, u.fE,
    u.pG, u.pInZ, u.pEO, u.pED, u.pCTG, pPEBuf⟩, pA2, pPtrs)
  (try subst ceELen)
  sep_apply (show Assn.list u.pG u.G.encode * Assn.list u.pInZ u.inZ * Assn.adj u.pEO u.pED nC u.fE *
      Assn.list u.pCTG u.compEdgeToG =
      l131SphEdgesReadAssn u.G u.inZ u.compEdgeToG nC u.fE u.pG u.pInZ u.pEO u.pED u.pCTG from rfl)
  sep_apply (show Assn.list (s1.pBuf + 4) (s1.ge.map fun x => s1.lab.getD x 0) =
      Assn.list pOmE (s1.ge.map fun x => s1.lab.getD x 0) by rw [hpB_eq])
  sep_apply (show Assn.list (s1.pBuf + 4 + s1.ge.length) (s1.gw.map fun x => s1.otn.getD x 0) =
      Assn.list pGws (s1.gw.map fun x => s1.otn.getD x 0) by rw [hpB_eq])
  sep_apply (show Assn.free (s1.pBuf + 4 + s1.ge.length + s1.gw.length + kept.length) (s1.shrunk.length - kept.length) =
      Assn.free (pKept + kept.length) (nC - kept.length) by rw [hpB_eq])
  sep_apply (show Assn.list (s1.pBuf + 4 + s1.ge.length + s1.gw.length + s1.shrunk.length)
      (mapFacesPref s1.shrunk s1.otn s1.shrunk.length) =
      Assn.list pCF1 (mapFacesPref s1.shrunk s1.otn nC) by rw [hpB_eq])
  sep_apply (show Assn.free pRes 2 = Assn.list pRes (List.replicate 2 0) from rfl)
  sep_step; sep_step
  have hcost : l131RunPhase3SphPECost s1.ge.length s1.gw.length nC u.G.m kept.length
        (kept.map fun i => (u.fE i).length).sum ≥
      240 + 180 + 280 + (spherePostPeelCost s1.ge.length s1.gw.length nC + 220) +
      l131Phase3SphEdgesCost kept.length u.G.m (kept.map fun i => (u.fE i).length).sum + 240 := by
    dsimp only [l131RunPhase3SphPECost]; wr_omega
  subst hQ'
  sep_step
  · dsimp only [l131RunPhase3SphPECost, s1, nC, kept] at *; wr_omega
  · dsimp only [pA1, pPEBuf, l131RunPhase3SphPESpace, s1, nC]; exact Nat.add_assoc _ _ _

end MinorDecomp.Wall
