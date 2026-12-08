module

public import MinorDecomp.Wall.Lemma131Exec3BMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage-4A Specification and Mathematical Bridges (`l131Stage4A`) for Lemma 13.1

Defines the Stage-4A coordinators (`l131Stage4AHi`, `l131Stage4A`), output bundle `L131Stage4AOut`,
output heap invariant `l131Stage4AOutAssn`, specification `l131Stage4ASpec`, and pure mathematical
bridge `s4a_math_facts` connecting Peel 2, `workPostPeel`, and `l131Phase4WorkVerts` to
`concretePeelMap`, `concreteVsWork`, `Ω_work`, `onW`, `annIdxs`, `cellFace₂`, and `vToWork` for
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

/-! ## 1. `Affine` Instances and Stage-4A Coordinators -/

@[expose] public section

def l131Stage4ASpace (lenW n kSph nC fSph : ℕ) : ℕ :=
  4 + l131RunPhase4Peel2Space n fSph +
  l131RunPhase4PostSpace lenW n kSph nC + l131RunPhase4VertsSpace n

def l131Stage4AHiCost (lenW kSph fWork ceVLen kAnn totV2 n : ℕ) : ℕ :=
  l131RunPhase4PostCost lenW kSph +
  l131RunPhase4VertsCost fWork ceVLen kAnn totV2 n + 220

def l131Stage4ACost (fSph lenW kSph fWork ceVLen kAnn totV2 n : ℕ) : ℕ :=
  l131RunPhase4Peel2Cost fSph lenW +
  l131Stage4AHiCost lenW kSph fWork ceVLen kAnn totV2 n + 240

/-- Second half of Stage 4A: runs `l131RunPhase4Post` and `l131RunPhase4Verts`, writes
`[p4P2, p4Post, p4V, pNext]` to `pBuf + 0..3`, and returns `pNext`. -/
wram_def l131Stage4AHi (postP vertsP : ℕ)
    (pP2A, pP2B, pP3Tr, pP3P1, p3B1, pVOut, p4P2, p4Post, pBuf) {
  pP2Ptr := pP2A + 11
  p4V := postP(pP2A, pP2B, pP3Tr, pP3P1, p3B1, p4P2, p4Post)
  pNext := vertsP(pP2A, pP2Ptr, pP2B, pVOut, p4P2, p4Post, p4V)
  mem[pBuf + 0] := p4P2; mem[pBuf + 1] := p4Post; mem[pBuf + 2] := p4V; mem[pBuf + 3] := pNext
  return pNext
}

/-- Run Stage 4A (`l131RunPhase4Peel2`, `l131Stage4AHi`) inside `pBuf`, writing
`[p4P2, p4Post, p4V, pNext]` at `pBuf + 0..3` and returning `pNext`. -/
wram_def l131Stage4A (peel2P hiP : ℕ) (pS2, pS3A, pS3B, pBuf) {
  pP2A := mem[pS2 + 1]; pP2B := mem[pS2 + 2]
  pP3Tr := mem[pS3A + 0]; pP3P1 := mem[pS3A + 1]
  p3B1 := mem[pS3B + 0]; p3BV := mem[pS3B + 1]
  n := mem[pP2A + 1]; pVOut := p3BV + 10
  p4P2 := pBuf + 4
  p4Post := peel2P(n, pP3Tr, pP3P1, p3B1, p4P2)
  pNext := hiP(pP2A, pP2B, pP3Tr, pP3P1, p3B1, pVOut, p4P2, p4Post, pBuf)
  return pNext
}

/-! ## 2. Stage-4A Output Bundle and Heap Invariant -/

structure L131Stage4AInput where
  s : L131Stage3BInput
  pS4A : ℕ

/-- Concrete Peel-2 output bundle produced by Stage 4A, matching `lemma131_concrete_stage2_forall`.
-/
structure L131Stage4AOut (s : L131Stage3BInput) where
  side₂ : List ℕ
  hside₂_len : side₂.length = s.o.M_sph.F
  hside₂ : ∀ z : Fin s.o.M_sph.F,
    side₂.getD z.1 0 = 1 ↔ s.o.M_sph.toMap.SameFaceSide s.o.Γ_work_sph s.o.f_e z
  hside₂_01 : ∀ z < s.o.M_sph.F, side₂.getD z 0 = 0 ∨ side₂.getD z 0 = 1
  hf_work_lt : (keptFlagsBySide s.o.M_sph.toMap side₂).idxOf
    (s.o.M_sph.t2 ((alignCycleBySide s.o.M_sph.toMap s.o.Γ_work_sph side₂)[0]'(by
      rw [alignCycleBySide_eq _ s.o.f_e side₂ hside₂, Map.alignCycleToSide_length]
      exact s.o.hGws_cyc.1))) <
    (concretePeelMap s.o.M_sph (alignCycleBySide s.o.M_sph.toMap s.o.Γ_work_sph side₂)
      (keptFlagsBySide s.o.M_sph.toMap side₂)).F
  hf_e_work_lt : (keptFlagsBySide s.o.M_sph.toMap side₂).idxOf s.o.f_e <
    (concretePeelMap s.o.M_sph (alignCycleBySide s.o.M_sph.toMap s.o.Γ_work_sph side₂)
      (keptFlagsBySide s.o.M_sph.toMap side₂)).F

noncomputable def L131Stage4AOut.Γ_ws' {s : L131Stage3BInput} (o4 : L131Stage4AOut s) :
    List (Fin s.o.M_sph.F) :=
  alignCycleBySide s.o.M_sph.toMap s.o.Γ_work_sph o4.side₂

noncomputable def L131Stage4AOut.kept₂ {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : List (Fin s.o.M_sph.F) :=
  keptFlagsBySide s.o.M_sph.toMap o4.side₂

noncomputable def L131Stage4AOut.M_work0 {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : NodeMap :=
  concretePeelMap s.o.M_sph o4.Γ_ws' o4.kept₂

noncomputable def L131Stage4AOut.f_work {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : Fin o4.M_work0.F :=
  ⟨_, o4.hf_work_lt⟩

noncomputable def L131Stage4AOut.f_e_work {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : Fin o4.M_work0.F :=
  ⟨_, o4.hf_e_work_lt⟩

noncomputable def L131Stage4AOut.annIdxs {s : L131Stage3BInput} (o4 : L131Stage4AOut s) :
    List (Fin s.u.R0.cells.length) :=
  s.o.keptSphIdxs.filter fun i => o4.side₂.getD (s.o.cellFace₁ i).1 0 == 1

noncomputable def L131Stage4AOut.cellFace₂ {s : L131Stage3BInput} (o4 : L131Stage4AOut s) :
    Fin s.u.R0.cells.length → Fin o4.M_work0.F := fun i =>
  let idx := o4.kept₂.idxOf (s.o.cellFace₁ i)
  if h : idx < o4.M_work0.F then ⟨idx, h⟩ else o4.f_work

open Classical in
noncomputable def L131Stage4AOut.vs_work {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : List ℕ :=
  concreteVsWork s.u.G s.u.Z o4.M_work0 s.o.c_e s.u.R0 o4.annIdxs

noncomputable def L131Stage4AOut.Ω_work {s : L131Stage3BInput} (_o4 : L131Stage4AOut s) : List ℕ :=
  s.o.Γ_work_sph.filterMap s.o.M_sph.lab

noncomputable def L131Stage4AOut.onW {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : List ℕ :=
  markSliceFold o4.Ω_work 0 1 (List.replicate s.u.G.n 0) s.o.Γ_work_sph.length

noncomputable def L131Stage4AOut.vToWork {s : L131Stage3BInput} (o4 : L131Stage4AOut s) : List ℕ :=
  let inZ := markSliceFold s.u.zList 0 1 (List.replicate s.u.G.n 0) s.u.zCnt
  let fV := fun i => (s.u.R0.cells.getD i emptyCell).verts
  let wm : WorkMarkVertsInput :=
    ⟨nodeMapLabTable o4.M_work0, s.o.c_e.verts, o4.annIdxs.map Fin.val, s.u.s₀.R.cells.length, s.u.G.n, fV⟩
  vToWorkFold inZ (workVMarkList wm) s.u.G.n s.u.G.n

/-- Persistent heap state produced by Stage 4A (retaining all live arrays needed by Stages 4B and
4C while dropping dead Stage-3B and Peel-2 scratch). -/
noncomputable def l131Stage4AOutAssn (s : L131Stage3BInput) (o4 : L131Stage4AOut s) (pS4A : ℕ) : Assn :=
  let u := s.u; let o := s.o
  let rLen := u.s₀.R.encode.length; let capF := 4 * rLen; let oeLen := u.origE.length
  let nC := u.s₀.R.cells.length; let h := 6 * u.σ + 21
  let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
  let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
  let capR := l131CapR rLen u.G.n u.G.m
  let pWD := u.pBuf + 4; let pP2A := u.pBuf + 17
  let pP2B := pP2A + l131RunPhase2ASpace u.G.n u.G.m oeLen rLen
  let pNext2 := pP2B + l131RunPhase2BSpace nC rLen oeLen
  let pPrep := pP2A + 33; let pInZ := pPrep; let pCTG := pInZ + u.G.n + u.G.m
  let pGTC := pCTG + oeLen; let pT0 := pGTC + u.G.m; let pT1 := pT0 + capF
  let pT2 := pT1 + capF; let pLab := pT2 + capF; let pIsN := pLab + capF
  let pRefBuf := pP2B + 20
  let pP3Tr := s.pS3A + 3; let pP3P1 := pP3Tr + l131RunPhase3TraceSpace u.G.n h
  let pNext3A := pP3P1 + l131RunPhase3Peel1Space u.G.n o.T.map.F
  let pTrBuf := pP3Tr + 12
  let p3B1 := s.pS3B + 4
  let p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
  let p3BE := p3BV + l131RunPhase3SphVSpace u.G.n
  let pNext3B := p3BE + l131RunPhase3SphEmitSpace capR
  let pPEBuf := p3B1 + 29
  let pOmE := pPEBuf + 4; let pGws := pOmE + lenE
  let pKept := pGws + lenW; let pCF1 := pKept + nC
  let pCeE := pCF1 + nC + u.G.m + 3 + (nC + 1) + nC + u.G.m
  let pOmM := p3BV + 14; let pCeV := pOmM + u.G.n + u.G.n
  let pRsph := p3BE + 23
  let p4P2 := pS4A + 4
  let p4Post := p4P2 + l131RunPhase4Peel2Space u.G.n fSph
  let p4V := p4Post + l131RunPhase4PostSpace lenW u.G.n kSph nC
  let pNext4A := p4V + l131RunPhase4VertsSpace u.G.n
  let pMid2 := p4P2 + 35
  let pOTN2 := pMid2 + fSph + (fSph + fSph) + (u.G.n + 1) + fSph
  let pWT0 := pOTN2 + fSph; let pWT1 := pWT0 + fSph; let pWT2 := pWT1 + fSph; let pWLab := pWT2 + fSph
  let pPostBuf := p4Post + 15
  let pOmW := pPostBuf + 4; let pOnW := pOmW + lenW
  let pAnn := pOnW + u.G.n; let pCF2 := pAnn + kSph
  let pVsW := p4V + 14 + u.G.n; let pVTW := pVsW + u.G.n
  let cf1 := mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
    (oldToNewTable o.T.map.toMap o.side₁) nC
  l131BaseGZAssn u * u.d.assn pWD * l131TraceScratchAssn pTrBuf u.G.n h *
  Assn.list u.pBuf [pWD, pP2A, pP2B, pNext2] *
  Assn.list pP2A u.prepIn.metaWords *
  Assn.list (pP2A + 11) (l131Phase2PrepPtrs u.G.n u.G.m oeLen rLen pPrep) *
  Assn.list (pP2A + 21) [u.s₀.outPtr, rLen, u.s₀.ovPtr, oeLen, u.σ, pGTC, pT0, pT1, pT2, pLab, pIsN, u.s₀.R.map.F] *
  Assn.list pP2B (l131Phase2RefinePtrs nC rLen oeLen pRefBuf) *
  Assn.list s.pS3A [pP3Tr, pP3P1, pNext3A] *
  Assn.list pP3Tr (l131Phase3TracePtrsA u.G.n h pTrBuf) *
  Assn.list (pP3Tr + 10) [lenE, lenW] *
  Assn.list (pP3P1 + 15) [fSph, o.f_e.1, o.f_ext.1] *
  Assn.list s.pS3B [p3B1, p3BV, p3BE, pNext3B] *
  Assn.list (p3B1 + 15) (l131Phase3SphPEPtrs lenE lenW nC u.G.m pPEBuf) *
  Assn.list (p3B1 + 27) [kSph, o.c_e.edges.length] *
  Assn.list (p3BV + 10) [pOmM, pCeV, o.c_e.verts.length, p3BE] *
  Assn.list (p3BE + 21) [pRsph, o.R_sph.encode.length] *
  Assn.list pS4A [p4P2, p4Post, p4V, pNext4A] *
  Assn.list (p4P2 + 22) (l131PeelBufPtrs (u.G.n + 1) fSph pMid2) *
  Assn.list (p4P2 + 32) [o4.M_work0.F, o4.f_work.1, o4.f_e_work.1] *
  Assn.list (p4Post + 8) (l131Phase4PostPtrs lenW u.G.n kSph nC pPostBuf) *
  Assn.list (p4Post + 14) [o4.annIdxs.length] *
  Assn.list (p4V + 10) [pVsW, o4.vs_work.length, pVTW, pNext4A] *
  Assn.list pCTG (u.origE.map fun d => (delEdgeToG u.G u.Z).getD d 0) *
  l131R0CellsAdjAssn pRefBuf rLen u.R0 *
  Assn.list pOmE o.Ω_e *
  Assn.list pGws (o.Γ_work_sph.map Fin.val) *
  Assn.list pCeE o.c_e.edges *
  Assn.list pOmM o.omM *
  Assn.list pCeV o.c_e.verts *
  Assn.list pRsph o.R_sph.encode *
  l131MapPrefixAssn pWT0 pWT1 pWT2 pWLab o4.M_work0 *
  Assn.list pOmW o4.Ω_work *
  Assn.list pOnW o4.onW *
  Assn.list pAnn (o4.annIdxs.map Fin.val) *
  Assn.list pCF2 (mapSubFacesFold (o.keptSphIdxs.map Fin.val) cf1 (oldToNewTable o.M_sph.toMap o4.side₂) nC kSph) *
  Assn.list pVsW o4.vs_work *
  Assn.list pVTW o4.vToWork

def l131Stage4ASpec (w : ℕ) : Spec L131Stage4AInput where
  pre := fun x args =>
    let s := x.s; let u := s.u; let o := s.o
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let h := 6 * u.σ + 21; let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    ⌜args = [u.pBuf, s.pS3A, s.pS3B, x.pS4A] ∧ 1 < 2 ^ w ∧
      u.Z.card = u.zCnt ∧
      (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
      Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
      u.pG + u.G.encode.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
      s.pS3A + l131Stage3ASpace u.G.n h o.T.map.F < 2 ^ w ∧
      s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen < 2 ^ w ∧
      x.pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph < 2 ^ w⌝ *
    l131Stage3BOutAssn s *
    Assn.free x.pS4A (l131Stage4ASpace lenW u.G.n kSph nC fSph)
  post := fun x args ret =>
    let s := x.s; let u := s.u; let o := s.o
    let nC := u.s₀.R.cells.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    ⨆ (o4 : L131Stage4AOut s),
      ⌜args = [u.pBuf, s.pS3A, s.pS3B, x.pS4A] ∧
        ret = x.pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph⌝ *
      l131Stage4AOutAssn s o4 x.pS4A

/-! ## 3. Pure Mathematical Bridges for Stage 4A -/

structure S4A_Math (s : L131Stage3BInput) (o4 : L131Stage4AOut s) : Prop where
  hR0_len : s.u.R0.cells.length = s.u.s₀.R.cells.length
  hMwork_some : ∀ z : Fin o4.M_work0.F, ∃ v < s.u.G.n, o4.M_work0.lab z = some v
  hΓws'_eq : o4.Γ_ws' = s.o.M_sph.toMap.alignCycleToSide s.o.Γ_work_sph s.o.f_e
  hf_work_val : (oldToNewTable s.o.M_sph.toMap o4.side₂).getD
    (s.o.M_sph.t2 ((s.o.M_sph.toMap.alignCycleToSide s.o.Γ_work_sph s.o.f_e).getD 0 s.o.f_e)).1 0 = o4.f_work.1
  hf_e_work_val : (oldToNewTable s.o.M_sph.toMap o4.side₂).getD s.o.f_e.1 0 = o4.f_e_work.1
  hGws_lt : ∀ x ∈ s.o.Γ_work_sph.map Fin.val,
    x < (nodeMapLabTable s.o.M_sph).length ∧ (nodeMapLabTable s.o.M_sph).getD x 0 < s.u.G.n
  hKept_cf1 :
    let cf1 := mapFacesPref (cShrunkPref s.u.M₀ s.u.R0.cells s.u.iCore s.u.R0.cells.length)
      (oldToNewTable s.o.T.map.toMap s.o.side₁) s.u.s₀.R.cells.length
    ∀ i ∈ s.o.keptSphIdxs.map Fin.val,
      i < s.u.s₀.R.cells.length ∧ cf1.getD i 0 < o4.side₂.length ∧
      cf1.getD i 0 < (oldToNewTable s.o.M_sph.toMap o4.side₂).length
  hOmW_eq : (s.o.Γ_work_sph.map Fin.val).map (fun x => (nodeMapLabTable s.o.M_sph).getD x 0) = o4.Ω_work
  hAnn_eq :
    let cf1 := mapFacesPref (cShrunkPref s.u.M₀ s.u.R0.cells s.u.iCore s.u.R0.cells.length)
      (oldToNewTable s.o.T.map.toMap s.o.side₁) s.u.s₀.R.cells.length
    filterSubCellsPref (s.o.keptSphIdxs.map Fin.val) cf1 o4.side₂ s.o.keptSphIdxs.length =
      o4.annIdxs.map Fin.val
  hWLab_lt : ∀ v ∈ nodeMapLabTable o4.M_work0, v < s.u.G.n
  hCeV_lt : ∀ v ∈ s.o.c_e.verts, v < s.u.G.n
  hAnn_fV : ∀ i ∈ o4.annIdxs.map Fin.val, i < s.u.s₀.R.cells.length ∧
    ∀ v ∈ (s.u.R0.cells.getD i emptyCell).verts, v < s.u.G.n
  hVsW_eq :
    let inZ := markSliceFold s.u.zList 0 1 (List.replicate s.u.G.n 0) s.u.zCnt
    let fV := fun i => (s.u.R0.cells.getD i emptyCell).verts
    let wm : WorkMarkVertsInput :=
      ⟨nodeMapLabTable o4.M_work0, s.o.c_e.verts, o4.annIdxs.map Fin.val, s.u.s₀.R.cells.length, s.u.G.n, fV⟩
    workVertsPref inZ (workVMarkList wm) s.u.G.n = o4.vs_work
  hMwF_le : o4.M_work0.F ≤ s.o.M_sph.F
  hAnn_le : o4.annIdxs.length ≤ s.o.keptSphIdxs.length
  hCeV_le : s.o.c_e.verts.length ≤ s.u.G.n
  hVsW_le : o4.vs_work.length ≤ s.u.G.n

end

public lemma s4a_math_facts (s : L131Stage3BInput) (o4 : L131Stage4AOut s)
    (hZcard : s.u.Z.card = s.u.zCnt)
    (hZmem : ∀ i : Fin s.u.zCnt, s.u.zList.getD i.1 0 ∈ s.u.Z)
    (hZinj : Function.Injective (fun i : Fin s.u.zCnt => s.u.zList.getD i.1 0)) :
    S4A_Math s o4 := by
  let u := s.u; let o := s.o
  have hM3 := s3b_math_facts u o hZcard hZmem hZinj
  have hR0_len : u.R0.cells.length = u.s₀.R.cells.length := List.length_map _
  obtain ⟨hinZ_len, _, hinZ_iff⟩ := markSliceFold_zList_spec (nG := u.G.n) hZcard hZmem hZinj
  have hΓws'_eq : o4.Γ_ws' = o.M_sph.toMap.alignCycleToSide o.Γ_work_sph o.f_e :=
    alignCycleBySide_eq o.Γ_work_sph o.f_e o4.side₂ o4.hside₂
  have hMwork_some : ∀ z : Fin o4.M_work0.F, ∃ v < u.G.n, o4.M_work0.lab z = some v := fun z => by
    have hz_k : z.1 < o4.kept₂.length := z.2
    have hlab : o4.M_work0.lab z = o.M_sph.lab (o4.kept₂[z.1]'hz_k) := rfl
    rw [hlab]; exact hM3.hMs_some _
  have hΓws'_pos : 0 < o4.Γ_ws'.length := by
    rw [hΓws'_eq, Map.alignCycleToSide_length]; exact o.hGws_cyc.1
  have h0_mem : o.M_sph.t2 (o4.Γ_ws'[0]'hΓws'_pos) ∈ o4.kept₂ := by
    have hlt := o4.hf_work_lt
    exact List.idxOf_lt_length_iff.mp hlt
  have hfe_mem : o.f_e ∈ o4.kept₂ := List.idxOf_lt_length_iff.mp o4.hf_e_work_lt
  have hf_work_val : (oldToNewTable o.M_sph.toMap o4.side₂).getD
      (o.M_sph.t2 ((o.M_sph.toMap.alignCycleToSide o.Γ_work_sph o.f_e).getD 0 o.f_e)).1 0 = o4.f_work.1 := by
    have h0' : (o.M_sph.toMap.alignCycleToSide o.Γ_work_sph o.f_e).getD 0 o.f_e = o4.Γ_ws'[0]'hΓws'_pos := by
      rw [← hΓws'_eq, List.getD_eq_getElem _ _ hΓws'_pos]
    rw [h0', oldToNewTable_getD_eq o.M_sph.toMap o4.side₂ _ h0_mem]; rfl
  have hf_e_work_val : (oldToNewTable o.M_sph.toMap o4.side₂).getD o.f_e.1 0 = o4.f_e_work.1 := by
    rw [oldToNewTable_getD_eq o.M_sph.toMap o4.side₂ _ hfe_mem]; rfl
  have hGws_lt : ∀ x ∈ o.Γ_work_sph.map Fin.val,
      x < (nodeMapLabTable o.M_sph).length ∧ (nodeMapLabTable o.M_sph).getD x 0 < u.G.n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨z, _, rfl⟩
    refine ⟨by rw [nodeMapLabTable_length]; exact z.2, ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [nodeMapLabTable_length]; exact z.2)]
    obtain ⟨v, hv, hlab⟩ := hM3.hMs_some z
    simpa [nodeMapLabTable, hlab] using hv
  let shrunk : Fin u.R0.cells.length → Fin o.T.map.F := fun i =>
    o.T.shrunkFace (fun _ => false) ⟨i.1, o.hR0_len.symm ▸ i.2⟩
  have hsh_eq : ∀ i : Fin u.R0.cells.length, (shrunk i).1 = diskRefineShrunk u.M₀ u.R0.cells u.iCore i.1 :=
    fun i => o.hT_shr ⟨i.1, o.hR0_len.symm ▸ i.2⟩
  have hcf1_eq : ∀ i ∈ o.keptSphIdxs,
      (mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
        (oldToNewTable o.T.map.toMap o.side₁) u.s₀.R.cells.length).getD i.1 0 = (o.cellFace₁ i).1 := by
    intro i hi
    have hside : o.side₁.getD (shrunk i).1 0 = 1 := by
      simp only [L131Stage3AOut.keptSphIdxs, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hi
      exact hi
    have hmem : shrunk i ∈ o.kept₁ := by
      simp only [L131Stage3AOut.kept₁, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, beq_iff_eq]
      exact Or.inl hside
    rw [← hR0_len]
    exact mapFacesPref_getD_eq_cellFace1 o.Γ_e' o.side₁ shrunk hsh_eq o.f_e i hmem
  have hKept_cf1 :
      let cf1 := mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
        (oldToNewTable o.T.map.toMap o.side₁) u.s₀.R.cells.length
      ∀ i ∈ o.keptSphIdxs.map Fin.val,
        i < u.s₀.R.cells.length ∧ cf1.getD i 0 < o4.side₂.length ∧
        cf1.getD i 0 < (oldToNewTable o.M_sph.toMap o4.side₂).length := by
    intro cf1 x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    refine ⟨hR0_len ▸ i.2, ?_, ?_⟩
    · rw [hcf1_eq i hi, o4.hside₂_len]; exact (o.cellFace₁ i).2
    · rw [hcf1_eq i hi]; dsimp only [oldToNewTable]; rw [oldToNewPrefix_length]; exact (o.cellFace₁ i).2
  have hOmW_eq : (o.Γ_work_sph.map Fin.val).map (fun x => (nodeMapLabTable o.M_sph).getD x 0) = o4.Ω_work :=
    mapLookup_lab_eq_filterMap o.M_sph o.Γ_work_sph (fun c _ => by
      obtain ⟨v, _, hlab⟩ := hM3.hMs_some c; exact ⟨v, hlab⟩)
  have hAnn_eq :
      let cf1 := mapFacesPref (cShrunkPref u.M₀ u.R0.cells u.iCore u.R0.cells.length)
        (oldToNewTable o.T.map.toMap o.side₁) u.s₀.R.cells.length
      filterSubCellsPref (o.keptSphIdxs.map Fin.val) cf1 o4.side₂ o.keptSphIdxs.length =
        o4.annIdxs.map Fin.val :=
    filterSubCellsPref_eq_annIdxs o.keptSphIdxs o.cellFace₁ _ o4.side₂ hcf1_eq
  have hWLab_lt : ∀ v ∈ nodeMapLabTable o4.M_work0, v < u.G.n := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
    have ht' : t < o4.M_work0.F := by rw [nodeMapLabTable_length] at ht; exact ht
    obtain ⟨w, hw, hlab⟩ := hMwork_some ⟨t, ht'⟩
    simpa [nodeMapLabTable, hlab] using hw
  have hCeV_lt : ∀ v ∈ o.c_e.verts, v < u.G.n := by
    intro v hv; rw [← hM3.hceV_eq] at hv
    exact List.mem_range.mp (List.mem_of_mem_filter hv)
  have hAnn_fV : ∀ i ∈ o4.annIdxs.map Fin.val, i < u.s₀.R.cells.length ∧
      ∀ v ∈ (u.R0.cells.getD i emptyCell).verts, v < u.G.n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hi_k : i ∈ o.keptSphIdxs := List.mem_of_mem_filter hi
    exact hM3.hfV_lt i.1 (List.mem_map.mpr ⟨i, hi_k, rfl⟩)
  have hVsW_eq :
      let inZ := markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt
      let fV := fun i => (u.R0.cells.getD i emptyCell).verts
      let wm : WorkMarkVertsInput :=
        ⟨nodeMapLabTable o4.M_work0, o.c_e.verts, o4.annIdxs.map Fin.val, u.s₀.R.cells.length, u.G.n, fV⟩
      workVertsPref inZ (workVMarkList wm) u.G.n = o4.vs_work := by
    have h1 := workVertsPref_eq_concrete u.G u.Z o4.M_work0 o.c_e u.R0 o4.annIdxs
      (markSliceFold u.zList 0 1 (List.replicate u.G.n 0) u.zCnt)
      (fun v hv => hinZ_iff v hv)
      (fun z => by obtain ⟨v, _, hlab⟩ := hMwork_some z; exact ⟨v, hlab⟩)
      (fun i => (u.R0.cells.getD i emptyCell).verts)
      (fun i => by simp)
    simpa only [← hR0_len, L131Stage4AOut.vs_work] using h1
  have hMwF_le : o4.M_work0.F ≤ o.M_sph.F := by
    change (keptFlagsBySide o.M_sph.toMap o4.side₂).length ≤ o.M_sph.F
    simpa [keptFlagsBySide] using List.length_filter_le _ (List.finRange o.M_sph.F)
  have hAnn_le : o4.annIdxs.length ≤ o.keptSphIdxs.length := List.length_filter_le _ _
  have hCeV_le : o.c_e.verts.length ≤ u.G.n := by
    rw [← hM3.hceV_eq]; simpa [centerVertsPref] using List.length_filter_le _ (List.range u.G.n)
  have hVsW_le : o4.vs_work.length ≤ u.G.n := by
    rw [← hVsW_eq]; simpa [workVertsPref] using List.length_filter_le _ (List.range u.G.n)
  exact ⟨hR0_len, hMwork_some, hΓws'_eq, hf_work_val, hf_e_work_val, hGws_lt, hKept_cf1,
    hOmW_eq, hAnn_eq, hWLab_lt, hCeV_lt, hAnn_fV, hVsW_eq, hMwF_le, hAnn_le, hCeV_le, hVsW_le⟩

end MinorDecomp.Wall
