module

public import MinorDecomp.Wall.Lemma131PeelAlgo
public import MinorDecomp.Wall.Lemma131SphereAlgo
public import MinorDecomp.Wall.Lemma131Bucket
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Sphere-Rendition Phase Drivers for Lemma 13.1

Composes the verified primitives from `Lemma131PeelAlgo`, `Lemma131Marks`, `Lemma131Bucket`,
`Lemma131EmitEncode`, and `Lemma131SphereAlgo` into small, descriptor-based sub-drivers (each with
at most 3 procedure calls) implementing the sphere-rendition phase of **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `peelFromDesc`: 1-argument descriptor wrapper around `peelMapSide` (reused by both the sphere
  and working-cylinder peeling steps).
- `spherePostPeel`: computes `Ω_e`, `Γ_work_sph`, `keptSphIdxs`, and `cellFace₁` via two
  `mapLookupArray` calls and `filterCellsAndFaces`.
- `sphereEdgesPhase`: marks `eOwner` via `markCellsMappedVal`, buckets non-vortex cell edges via
  `bucketByOwner`, and collects `c_e.edges` via `collectCenterEdges`.
- `sphereMarkVerts`: populates `omMark` (`Ω_e`) and `vMark` (`M_sph` nodes ∪ kept non-vortex cell
  vertices) via `markSliceVal` and `markCellsVal`.
- `sphereEmitHead`: emits `M_sph.encode ++ (kSph + 1) :: c_e.encode` via `emitNodeMap` and
  `emitCell`; followed by `emitSphOrdCells`, this yields `R_sph.encode` verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. `peelFromDesc`: 1-Argument Descriptor Wrapper Around `peelMapSide` -/

@[expose] public section

/-- Descriptor bundle for `peelMapSide` stored as a 17-word array at `pD`. -/
structure PeelDesc where
  (pT0 pT1 pT2 pLab pCyc pOnC pTank pCycA pKept pOTN pNT0 pNT1 pNT2 pNLab : ℕ)
  s : PeelMapInput

def PeelDesc.words (d : PeelDesc) : List ℕ :=
  [d.pT0, d.pT1, d.pT2, d.pLab, d.s.M.F, d.pCyc, d.s.C.length, d.s.f_side.1,
   d.pOnC, d.pTank, d.pCycA, d.pKept, d.pOTN, d.pNT0, d.pNT1, d.pNT2, d.pNLab]

def PeelDesc.Fits (w : ℕ) (d : PeelDesc) : Prop :=
  let F := d.s.M.F
  d.s.M.IsValid ∧ d.s.M.eulerChar = 2 ∧ d.s.M.toMap.IsCycle d.s.C ∧
  d.pT0 + F < 2 ^ w ∧ d.pT1 + F < 2 ^ w ∧ d.pT2 + F < 2 ^ w ∧ d.pLab + F < 2 ^ w ∧
  d.pCyc + d.s.C.length < 2 ^ w ∧ d.pOnC + F < 2 ^ w ∧ d.pTank + F + F < 2 ^ w ∧
  d.pCycA + d.s.C.length < 2 ^ w ∧ d.pKept + F < 2 ^ w ∧ d.pOTN + F < 2 ^ w ∧
  d.pNT0 + F < 2 ^ w ∧ d.pNT1 + F < 2 ^ w ∧ d.pNT2 + F < 2 ^ w ∧ d.pNLab + F < 2 ^ w

def PeelDesc.preAssn (d : PeelDesc) (pD : ℕ) : Assn :=
  let F := d.s.M.F
  Assn.list pD d.words *
  Assn.list d.pT0 (mapT0Table d.s.M.toMap) * Assn.list d.pT1 (mapT1Table d.s.M.toMap) *
  Assn.list d.pT2 (mapT2Table d.s.M.toMap) * Assn.list d.pLab (nodeMapLabTable d.s.M) *
  Assn.list d.pCyc (d.s.C.map Fin.val) *
  Assn.free d.pOnC F * Assn.tank d.pTank (F + F + d.s.rTank) *
  Assn.free d.pCycA d.s.C.length * Assn.free d.pKept F * Assn.free d.pOTN F *
  Assn.free d.pNT0 F * Assn.free d.pNT1 F * Assn.free d.pNT2 F * Assn.free d.pNLab F

def PeelDesc.postAssn (d : PeelDesc) (pD : ℕ) (side : List ℕ) : Assn :=
  let F := d.s.M.F
  let C' := d.s.M.toMap.alignCycleToSide d.s.C d.s.f_side
  let kept := keptFlagsBySide d.s.M.toMap side
  let M' := concretePeelMap d.s.M C' kept
  Assn.list pD d.words *
  Assn.list d.pT0 (mapT0Table d.s.M.toMap) * Assn.list d.pT1 (mapT1Table d.s.M.toMap) *
  Assn.list d.pT2 (mapT2Table d.s.M.toMap) * Assn.list d.pLab (nodeMapLabTable d.s.M) *
  Assn.list d.pCyc (d.s.C.map Fin.val) *
  Assn.list d.pOnC (cycleMarkArray d.s.M.toMap d.s.C) *
  Assn.list d.pTank side * Assn.block (d.pTank + F) F * Assn.tank (d.pTank + (F + F)) d.s.rTank *
  Assn.list d.pCycA (C'.map Fin.val) *
  Assn.list d.pKept (kept.map Fin.val) * Assn.free (d.pKept + M'.F) (F - M'.F) *
  Assn.list d.pOTN (oldToNewTable d.s.M.toMap side) *
  Assn.list d.pNT0 (mapT0Table M'.toMap) * Assn.free (d.pNT0 + M'.F) (F - M'.F) *
  Assn.list d.pNT1 (mapT1Table M'.toMap) * Assn.free (d.pNT1 + M'.F) (F - M'.F) *
  Assn.list d.pNT2 (mapT2Table M'.toMap) * Assn.free (d.pNT2 + M'.F) (F - M'.F) *
  Assn.list d.pNLab (nodeMapLabTable M') * Assn.free (d.pNLab + M'.F) (F - M'.F)

/-- Unpack the 17-word descriptor at `pD` and call `peelMapSide`, returning `M'.F`. -/
wram_def peelFromDesc (peelP : ℕ) (pD) {
  a0 := mem[pD + 0]; a1 := mem[pD + 1]; a2 := mem[pD + 2]; a3 := mem[pD + 3]
  a4 := mem[pD + 4]; a5 := mem[pD + 5]; a6 := mem[pD + 6]; a7 := mem[pD + 7]
  a8 := mem[pD + 8]; a9 := mem[pD + 9]; a10 := mem[pD + 10]; a11 := mem[pD + 11]
  a12 := mem[pD + 12]; a13 := mem[pD + 13]; a14 := mem[pD + 14]; a15 := mem[pD + 15]
  a16 := mem[pD + 16]
  res := peelP(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16)
  return res
}

def peelFromDescSpec (w : ℕ) : Spec (ℕ × PeelDesc) where
  pre := fun (pD, d) args =>
    ⌜args = [pD] ∧ pD + 17 < 2 ^ w ∧ d.Fits w⌝ * d.preAssn pD
  post := fun (pD, d) args ret =>
    let F := d.s.M.F
    let C' := d.s.M.toMap.alignCycleToSide d.s.C d.s.f_side
    ⨆ side : List ℕ,
      let kept := keptFlagsBySide d.s.M.toMap side
      let M' := concretePeelMap d.s.M C' kept
      ⌜args = [pD] ∧ ret = M'.F ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ d.s.M.toMap.SameFaceSide d.s.C d.s.f_side z) ∧
        (∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1)⌝ *
      d.postAssn pD side

def peelFromDescCost (F len : ℕ) : ℕ := peelMapSideCost F len + 200

end

public theorem peelFromDesc_meets {w : ℕ} {p : Program} {f peelP : ℕ}
    (hp : p.procs[f]? = some (peelFromDesc peelP))
    (hPeel : Meets w p peelP ((peelMapSideSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length)) :
    Meets w p f ((peelFromDescSpec w).withCost fun x _ => peelFromDescCost x.2.s.M.F x.2.s.C.length) := by
  sep_enter ⟨pD, d⟩ with hpD hFits
  rcases d with ⟨pT0, pT1, pT2, pLab, pCyc, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, s⟩
  rcases s with ⟨M, C, f_side, rTank⟩
  rcases hFits with ⟨hM, hχ, hC, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  dsimp only [peelFromDescCost] at *
  let d0 : PeelDesc := ⟨pT0, pT1, pT2, pLab, pCyc, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab,
    ⟨M, C, f_side, rTank⟩⟩
  have hunp : d0.preAssn pD =
      Assn.list pD [pT0, pT1, pT2, pLab, M.F, pCyc, C.length, f_side.1, pOnC, pTank, pCycA, pKept,
        pOTN, pNT0, pNT1, pNT2, pNLab] *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pCyc (C.map Fin.val) *
      Assn.free pOnC M.F * Assn.tank pTank (M.F + M.F + rTank) *
      Assn.free pCycA C.length * Assn.free pKept M.F * Assn.free pOTN M.F *
      Assn.free pNT0 M.F * Assn.free pNT1 M.F * Assn.free pNT2 M.F * Assn.free pNLab M.F := by
    simp only [d0, PeelDesc.preAssn, PeelDesc.words, mul_assoc]
  sep_apply hunp
  sep_step; try subst a0; sep_step; try subst a1; sep_step; try subst a2; sep_step; try subst a3
  sep_step; try subst a4; sep_step; try subst a5; sep_step; try subst a6; sep_step; try subst a7
  sep_step; try subst a8; sep_step; try subst a9; sep_step; try subst a10; sep_step; try subst a11
  sep_step; try subst a12; sep_step; try subst a13; sep_step; try subst a14; sep_step; try subst a15
  sep_step; try subst a16
  sep_step from (⟨M, C, f_side, rTank⟩ : PeelMapInput)
  try subst res
  have hpost :
      Assn.list pD [pT0, pT1, pT2, pLab, M.F, pCyc, C.length, f_side.1, pOnC, pTank, pCycA, pKept,
        pOTN, pNT0, pNT1, pNT2, pNLab] *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pCyc (C.map Fin.val) *
      Assn.list pOnC (cycleMarkArray M.toMap C) *
      Assn.list pTank side * Assn.block (pTank + M.F) M.F * Assn.tank (pTank + (M.F + M.F)) rTank *
      Assn.list pCycA ((M.toMap.alignCycleToSide C f_side).map Fin.val) *
      Assn.list pKept ((keptFlagsBySide M.toMap side).map Fin.val) *
      Assn.free (pKept + (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F)
        (M.F - (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F) *
      Assn.list pOTN (oldToNewTable M.toMap side) *
      Assn.list pNT0 (mapT0Table (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).toMap) *
      Assn.free (pNT0 + (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F)
        (M.F - (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F) *
      Assn.list pNT1 (mapT1Table (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).toMap) *
      Assn.free (pNT1 + (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F)
        (M.F - (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F) *
      Assn.list pNT2 (mapT2Table (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).toMap) *
      Assn.free (pNT2 + (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F)
        (M.F - (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F) *
      Assn.list pNLab (nodeMapLabTable (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side))) *
      Assn.free (pNLab + (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F)
        (M.F - (concretePeelMap M (M.toMap.alignCycleToSide C f_side) (keptFlagsBySide M.toMap side)).F) =
      d0.postAssn pD side := by
    simp only [d0, PeelDesc.postAssn, PeelDesc.words, mul_assoc]
  sep_apply hpost
  dsimp only [d0]
  sep_step

/-! ## 2. `spherePostPeel`: Build `Ω_e`, `Γ_work_sph`, `keptSphIdxs`, and `cellFace₁` -/

@[expose] public section

/-- After peeling `T.map` along `Γ_e`, map `Γ_e ↦ Ω_e`, `Γ_w ↦ Γ_work_sph`, and filter kept
non-vortex cells and remapped faces into `pOut4 = [pOmE, pGws, pKept, pCF1]`, returning `kSph`. -/
wram_def spherePostPeel (mapP filtP : ℕ)
    (pLab, pGe, lenE, pGw, lenW, pOTN, pSide, pShrunk, nC, pOut4) {
  pOmE := mem[pOut4 + 0]; pGws := mem[pOut4 + 1]
  pKept := mem[pOut4 + 2]; pCF1 := mem[pOut4 + 3]
  tmp := mapP(pGe, lenE, pLab, pOmE)
  tmp := mapP(pGw, lenW, pOTN, pGws)
  kSph := filtP(nC, pShrunk, pSide, pOTN, pKept, pCF1)
  return kSph
}

structure SpherePostPeelInput where
  (lab ge gw otn side shrunk : List ℕ)
  (pOmE pGws pKept pCF1 : ℕ)

def spherePostPeelSpec (w : ℕ) : Spec SpherePostPeelInput where
  pre := fun s args =>
    ⨆ (pLab : ℕ) (pGe : ℕ) (pGw : ℕ) (pOTN : ℕ) (pSide : ℕ) (pSh : ℕ) (pOut4 : ℕ),
      ⌜args = [pLab, pGe, s.ge.length, pGw, s.gw.length, pOTN, pSide, pSh, s.shrunk.length, pOut4] ∧
        (∀ x ∈ s.ge, x < s.lab.length) ∧
        (∀ x ∈ s.gw, x < s.otn.length) ∧
        (∀ fc ∈ s.shrunk, fc < s.side.length ∧ fc < s.otn.length) ∧
        pLab + s.lab.length < 2 ^ w ∧ pGe + s.ge.length < 2 ^ w ∧
        pGw + s.gw.length < 2 ^ w ∧ pOTN + s.otn.length < 2 ^ w ∧
        pSide + s.side.length < 2 ^ w ∧ pSh + s.shrunk.length < 2 ^ w ∧
        pOut4 + 4 < 2 ^ w ∧
        s.pOmE + s.ge.length < 2 ^ w ∧ s.pGws + s.gw.length < 2 ^ w ∧
        s.pKept + s.shrunk.length < 2 ^ w ∧ s.pCF1 + s.shrunk.length < 2 ^ w⌝ *
      Assn.list pLab s.lab * Assn.list pGe s.ge * Assn.list pGw s.gw *
      Assn.list pOTN s.otn * Assn.list pSide s.side * Assn.list pSh s.shrunk *
      Assn.list pOut4 [s.pOmE, s.pGws, s.pKept, s.pCF1] *
      Assn.free s.pOmE s.ge.length * Assn.free s.pGws s.gw.length *
      Assn.free s.pKept s.shrunk.length * Assn.free s.pCF1 s.shrunk.length
  post := fun s args ret =>
    let kept := filterCellsPref s.shrunk s.side s.shrunk.length
    ⨆ (pLab : ℕ) (pGe : ℕ) (pGw : ℕ) (pOTN : ℕ) (pSide : ℕ) (pSh : ℕ) (pOut4 : ℕ),
      ⌜args = [pLab, pGe, s.ge.length, pGw, s.gw.length, pOTN, pSide, pSh, s.shrunk.length, pOut4] ∧
        ret = kept.length⌝ *
      Assn.list pLab s.lab * Assn.list pGe s.ge * Assn.list pGw s.gw *
      Assn.list pOTN s.otn * Assn.list pSide s.side * Assn.list pSh s.shrunk *
      Assn.list pOut4 [s.pOmE, s.pGws, s.pKept, s.pCF1] *
      Assn.list s.pOmE (s.ge.map fun x => s.lab.getD x 0) *
      Assn.list s.pGws (s.gw.map fun x => s.otn.getD x 0) *
      Assn.list s.pKept kept * Assn.free (s.pKept + kept.length) (s.shrunk.length - kept.length) *
      Assn.list s.pCF1 (mapFacesPref s.shrunk s.otn s.shrunk.length)

def spherePostPeelCost (lenE lenW nC : ℕ) : ℕ :=
  mapLookupArrayCost lenE + mapLookupArrayCost lenW + filterCellsAndFacesCost nC + 100

end

public theorem spherePostPeel_meets {w : ℕ} {p : Program} {f mapP filtP : ℕ}
    (hp : p.procs[f]? = some (spherePostPeel mapP filtP))
    (hMap : Meets w p mapP ((mapLookupArraySpec w).withCost fun x _ => mapLookupArrayCost x.1.length))
    (hFilt : Meets w p filtP ((filterCellsAndFacesSpec w).withCost fun x _ => filterCellsAndFacesCost x.1.length)) :
    Meets w p f ((spherePostPeelSpec w).withCost fun s _ =>
      spherePostPeelCost s.ge.length s.gw.length s.shrunk.length) := by
  sep_enter s with hge hgw hsh hpL hpGe hpGw hpOTN hpSide hpSh hpO4 hpOm hpGws hpKept hpCF1
  rcases s with ⟨lab, ge, gw, otn, side, shrunk, pOmE, pGws, pKept, pCF1⟩
  dsimp only [spherePostPeelCost] at *
  sep_step; try subst pOmE_1; sep_step; try subst pGws_1
  sep_step; try subst pKept_1; sep_step; try subst pCF1_1
  sep_step from (ge, lab)
  sep_step from (gw, otn)
  sep_step from (shrunk, side, otn)
  try subst kSph
  sep_step

/-! ## 3. `sphereEdgesPhase` and `sphereMarkVerts` -/

@[expose] public section

/-- Mark `eOwner` on kept ordinary sphere cells, bucket non-vortex cell edges into `kSph` CSR
buckets (`pB3 = [pBOff, pBCur, pBDat]`), and extract `c_e.edges`, returning `ceELen`. -/
wram_def sphereEdgesPhase (markCellsMapP bucketP colEdgeP : ℕ)
    (pG, mG, pZ, pKept, kSph, pEO, pED, pCTG, pEOw, pB3, pCeE) {
  pBOff := mem[pB3 + 0]; pBCur := mem[pB3 + 1]; pBDat := mem[pB3 + 2]
  tmp := markCellsMapP(pKept, kSph, pEO, pED, pCTG, 1, pEOw)
  tot := bucketP(pEOw, mG, kSph, pBOff, pBCur, pBDat)
  ceELen := colEdgeP(pG, mG, pZ, pEOw, pCeE)
  return ceELen
}

structure SphereEdgesInput where
  G : Graph
  (inZ kept : List ℕ)
  nC : ℕ
  fE : ℕ → List ℕ
  compEdgeToG : List ℕ
  (pBOff pBCur pBDat : ℕ)

def sphereEdgesOwner (s : SphereEdgesInput) : List ℕ :=
  markCellsMappedFold s.kept s.fE s.compEdgeToG 1 (List.replicate s.G.m 0) s.kept.length

def sphereEdgesPhaseSpec (w : ℕ) : Spec SphereEdgesInput where
  pre := fun s args =>
    let k := s.kept.length
    ⨆ (pG : ℕ) (pZ : ℕ) (pKept : ℕ) (pEO : ℕ) (pED : ℕ) (pCTG : ℕ) (pEOw : ℕ) (pB3 : ℕ) (pCeE : ℕ),
      ⌜args = [pG, s.G.m, pZ, pKept, k, pEO, pED, pCTG, pEOw, pB3, pCeE] ∧
        s.G.IsValid ∧ s.inZ.length = s.G.n ∧ (∀ v < s.G.n, s.inZ.getD v 0 ≤ 1) ∧
        (∀ i ∈ s.kept, i < s.nC) ∧
        (∀ i ∈ s.kept, ∀ j ∈ s.fE i, j < s.compEdgeToG.length ∧ s.compEdgeToG.getD j 0 < s.G.m) ∧
        1 + k < 2 ^ w ∧
        pG + s.G.encode.length < 2 ^ w ∧ pZ + s.G.n < 2 ^ w ∧ pKept + k < 2 ^ w ∧
        pEO + s.nC + 1 < 2 ^ w ∧ pED + start s.fE s.nC < 2 ^ w ∧
        pCTG + s.compEdgeToG.length < 2 ^ w ∧ pEOw + s.G.m < 2 ^ w ∧ pB3 + 3 < 2 ^ w ∧
        s.pBOff + k + 1 < 2 ^ w ∧ s.pBCur + k < 2 ^ w ∧ s.pBDat + s.G.m < 2 ^ w ∧
        pCeE + s.G.m < 2 ^ w⌝ *
      Assn.list pG s.G.encode * Assn.list pZ s.inZ * Assn.list pKept s.kept *
      Assn.adj pEO pED s.nC s.fE * Assn.list pCTG s.compEdgeToG *
      Assn.free pEOw s.G.m * Assn.list pB3 [s.pBOff, s.pBCur, s.pBDat] *
      Assn.free s.pBOff (k + 1) * Assn.free s.pBCur k * Assn.free s.pBDat s.G.m *
      Assn.free pCeE s.G.m
  post := fun s args ret =>
    let k := s.kept.length
    let ow := sphereEdgesOwner s
    let ceE := centerEdgesPref s.G s.inZ ow s.G.m
    ⨆ (pG : ℕ) (pZ : ℕ) (pKept : ℕ) (pEO : ℕ) (pED : ℕ) (pCTG : ℕ) (pEOw : ℕ) (pB3 : ℕ) (pCeE : ℕ),
      ⌜args = [pG, s.G.m, pZ, pKept, k, pEO, pED, pCTG, pEOw, pB3, pCeE] ∧ ret = ceE.length⌝ *
      Assn.list pG s.G.encode * Assn.list pZ s.inZ * Assn.list pKept s.kept *
      Assn.adj pEO pED s.nC s.fE * Assn.list pCTG s.compEdgeToG *
      Assn.list pEOw ow * Assn.list pB3 [s.pBOff, s.pBCur, s.pBDat] *
      Assn.adj s.pBOff s.pBDat k (bucketList ow s.G.m) *
      Assn.free (s.pBDat + start (bucketList ow s.G.m) k) (s.G.m - start (bucketList ow s.G.m) k) *
      Assn.block s.pBCur k *
      Assn.list pCeE ceE * Assn.free (pCeE + ceE.length) (s.G.m - ceE.length)

def sphereEdgesPhaseCost (s : SphereEdgesInput) : ℕ :=
  markCellsMappedValCost ⟨s.kept, s.nC, s.fE, s.compEdgeToG, 1, List.replicate s.G.m 0⟩ +
  bucketByOwnerCost s.kept.length s.G.m + collectCenterEdgesCost s.G.m + 100

end

private lemma markCellsMappedFold_le (idxs : List ℕ) (f : ℕ → List ℕ) (mapTbl : List ℕ)
    (baseVal : ℕ) (dst : List ℕ) (h0 : ∀ x < dst.length, dst.getD x 0 ≤ baseVal) :
    ∀ k ≤ idxs.length, ∀ x < dst.length,
      (markCellsMappedFold idxs f mapTbl baseVal dst k).getD x 0 ≤ baseVal + k - 1 ∨
      (markCellsMappedFold idxs f mapTbl baseVal dst k).getD x 0 ≤ baseVal := by
  intro k
  induction k with
  | zero => intro _ x hx; exact Or.inr (h0 x hx)
  | succ m ih =>
    intro hm x hx
    have hlen := markCellsMappedFold_length idxs f mapTbl baseVal dst m
    simp only [markCellsMappedFold]
    rw [markMappedFold_getD _ 0 mapTbl (baseVal + m) _ _ x (by rw [hlen]; exact hx)]
    split_ifs
    · exact Or.inl (by wr_omega)
    · rcases ih (by wr_omega) x hx with h | h
      · exact Or.inl (by wr_omega)
      · exact Or.inr h

public theorem sphereEdgesPhase_meets {w : ℕ} {p : Program} {f markCellsMapP bucketP colEdgeP : ℕ}
    (hp : p.procs[f]? = some (sphereEdgesPhase markCellsMapP bucketP colEdgeP))
    (hMM : Meets w p markCellsMapP ((markCellsMappedValSpec w).withCost fun s _ => markCellsMappedValCost s))
    (hBk : Meets w p bucketP ((bucketByOwnerSpec w).withCost fun x _ => bucketByOwnerCost x.2 x.1.length))
    (hCE : Meets w p colEdgeP ((collectCenterEdgesSpec w).withCost fun x _ => collectCenterEdgesCost x.1.m)) :
    Meets w p f ((sphereEdgesPhaseSpec w).withCost fun s _ => sphereEdgesPhaseCost s) := by
  sep_enter s with hG hzL hzLe hkeptLt hfELt hkW hpG hpZ hpKept hpEO hpED hpCTG hpEOw hpB3 hpBO hpBC hpBD hpCeE
  rcases s with ⟨G, inZ, kept, nC, fE, compEdgeToG, pBOff, pBCur, pBDat⟩
  dsimp only [sphereEdgesPhaseCost] at *
  have hfree0 : Assn.free pEOw G.m = Assn.list pEOw (List.replicate G.m 0) := rfl
  sep_apply hfree0
  sep_step; try subst pBOff_1; sep_step; try subst pBCur_1; sep_step; try subst pBDat_1
  have hfELt' : ∀ i ∈ kept, ∀ j ∈ fE i, j < compEdgeToG.length ∧
      compEdgeToG.getD j 0 < (List.replicate G.m 0).length := by
    simpa only [List.length_replicate] using hfELt
  sep_step from (⟨kept, nC, fE, compEdgeToG, 1, List.replicate G.m 0⟩ : MarkCellsMappedInput)
  let ow := markCellsMappedFold kept fE compEdgeToG 1 (List.replicate G.m 0) kept.length
  have howEq : markCellsMappedFold kept fE compEdgeToG 1 (List.replicate G.m 0) kept.length = ow := rfl
  have howL : ow.length = G.m := by
    simpa [ow] using markCellsMappedFold_length kept fE compEdgeToG 1 (List.replicate G.m 0) kept.length
  have howLe : ∀ e < ow.length, ow.getD e 0 ≤ kept.length := by
    intro e he
    have h0 : ∀ x < (List.replicate G.m 0).length, (List.replicate G.m 0).getD x 0 ≤ 1 := by
      intro x hx; rw [List.getD_eq_getElem _ _ hx, List.getElem_replicate]; wr_omega
    rcases markCellsMappedFold_le kept fE compEdgeToG 1 (List.replicate G.m 0) h0
        kept.length le_rfl e (by simp; wr_omega) with h | h
    · dsimp only [ow]; wr_omega
    · by_cases hk0 : kept.length = 0
      · simp [ow, hk0, markCellsMappedFold]
      · dsimp only [ow]; wr_omega
  rw [howEq, ← howL]
  sep_step from (ow, kept.length)
  rw [howL]
  sep_step from (G, inZ, ow)
  try subst ceELen
  have hcurB : Assn.list pBCur (scatterCursors ow kept.length G.m G.m) ≤ Assn.block pBCur kept.length :=
    Assn.list_le_block (by simp [scatterCursors])
  sep_apply hcurB
  have howS : ow = sphereEdgesOwner ⟨G, inZ, kept, nC, fE, compEdgeToG, pBOff, pBCur, pBDat⟩ := rfl
  rw [howS]
  sep_step

@[expose] public section

/-- Populate `omMark` (for `Ω_e`) and `vMark` (for `M_sph` nodes and kept non-vortex cell vertices).
-/
wram_def sphereMarkVerts (markSlP markCellsP : ℕ)
    (pOmE, lenE, pSLab, fSph, pKept, kSph, pVO, pVD, pOmM, pVM) {
  tmp := markSlP(pOmE, 0, lenE, 1, pOmM)
  tmp := markSlP(pSLab, 0, fSph, 1, pVM)
  tmp := markCellsP(pKept, kSph, pVO, pVD, pVM)
  return 0
}

structure SphereMarkVertsInput where
  (omE sLab kept : List ℕ)
  (nC nG : ℕ)
  fV : ℕ → List ℕ

def sphereOmMark (s : SphereMarkVertsInput) : List ℕ :=
  markSliceFold s.omE 0 1 (List.replicate s.nG 0) s.omE.length

def sphereVMark (s : SphereMarkVertsInput) : List ℕ :=
  markCellsFold s.kept s.fV (markSliceFold s.sLab 0 1 (List.replicate s.nG 0) s.sLab.length) s.kept.length

def sphereMarkVertsSpec (w : ℕ) : Spec SphereMarkVertsInput where
  pre := fun s args =>
    ⨆ (pOmE : ℕ) (pSLab : ℕ) (pKept : ℕ) (pVO : ℕ) (pVD : ℕ) (pOmM : ℕ) (pVM : ℕ),
      ⌜args = [pOmE, s.omE.length, pSLab, s.sLab.length, pKept, s.kept.length, pVO, pVD, pOmM, pVM] ∧
        1 < 2 ^ w ∧
        (∀ v ∈ s.omE, v < s.nG) ∧ (∀ v ∈ s.sLab, v < s.nG) ∧
        (∀ i ∈ s.kept, i < s.nC ∧ ∀ v ∈ s.fV i, v < s.nG) ∧
        pOmE + s.omE.length < 2 ^ w ∧ pSLab + s.sLab.length < 2 ^ w ∧ pKept + s.kept.length < 2 ^ w ∧
        pVO + s.nC + 1 < 2 ^ w ∧ pVD + start s.fV s.nC < 2 ^ w ∧
        pOmM + s.nG < 2 ^ w ∧ pVM + s.nG < 2 ^ w⌝ *
      Assn.list pOmE s.omE * Assn.list pSLab s.sLab * Assn.list pKept s.kept *
      Assn.adj pVO pVD s.nC s.fV * Assn.free pOmM s.nG * Assn.free pVM s.nG
  post := fun s args ret =>
    ⨆ (pOmE : ℕ) (pSLab : ℕ) (pKept : ℕ) (pVO : ℕ) (pVD : ℕ) (pOmM : ℕ) (pVM : ℕ),
      ⌜args = [pOmE, s.omE.length, pSLab, s.sLab.length, pKept, s.kept.length, pVO, pVD, pOmM, pVM] ∧
        ret = 0⌝ *
      Assn.list pOmE s.omE * Assn.list pSLab s.sLab * Assn.list pKept s.kept *
      Assn.adj pVO pVD s.nC s.fV * Assn.list pOmM (sphereOmMark s) * Assn.list pVM (sphereVMark s)

def sphereMarkVertsCost (s : SphereMarkVertsInput) : ℕ :=
  markSliceValCost s.omE.length + markSliceValCost s.sLab.length +
  markCellsValCost ⟨s.kept, s.nC, s.fV, List.replicate s.nG 0⟩ + 70

end

public theorem sphereMarkVerts_meets {w : ℕ} {p : Program} {f markSlP markCellsP : ℕ}
    (hp : p.procs[f]? = some (sphereMarkVerts markSlP markCellsP))
    (hSl : Meets w p markSlP ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1))
    (hCl : Meets w p markCellsP ((markCellsValSpec w).withCost fun s _ => markCellsValCost s)) :
    Meets w p f ((sphereMarkVertsSpec w).withCost fun s _ => sphereMarkVertsCost s) := by
  sep_enter s with hw1 homLt hlabLt hkeptOk hpOmE hpSLab hpKept hpVO hpVD hpOmM hpVM
  rcases s with ⟨omE, sLab, kept, nC, nG, fV⟩
  dsimp only [sphereMarkVertsCost] at *
  have hfrOm : Assn.free pOmM nG = Assn.list pOmM (List.replicate nG 0) := rfl
  have hfrVM : Assn.free pVM nG = Assn.list pVM (List.replicate nG 0) := rfl
  sep_apply hfrOm; sep_apply hfrVM
  have homLt' : ∀ t < omE.length, omE.getD (0 + t) 0 < (List.replicate nG 0).length := fun t ht => by
    rw [List.length_replicate, Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact homLt _ (List.getElem_mem ht)
  sep_step from (omE, 0, omE.length, 1, List.replicate nG 0)
  have hlabLt' : ∀ t < sLab.length, sLab.getD (0 + t) 0 < (List.replicate nG 0).length := fun t ht => by
    rw [List.length_replicate, Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hlabLt _ (List.getElem_mem ht)
  sep_step from (sLab, 0, sLab.length, 1, List.replicate nG 0)
  let v1 := markSliceFold sLab 0 1 (List.replicate nG 0) sLab.length
  have hv1L : v1.length = nG := by simpa [v1] using markSliceFold_length sLab 0 1 (List.replicate nG 0) sLab.length
  have hkLt : ∀ i ∈ kept, i < nC := fun i hi => (hkeptOk i hi).1
  have hvLt : ∀ i ∈ kept, ∀ v ∈ fV i, v < v1.length := fun i hi v hv => by rw [hv1L]; exact (hkeptOk i hi).2 v hv
  sep_step from (⟨kept, nC, fV, v1⟩ : MarkCellsInput)
  sep_step
  · dsimp only [markCellsValCost]; wr_omega

/-! ## 4. `sphereEmitHead`: Emit `M_sph.encode ++ (kSph + 1) :: c_e.encode` -/

@[expose] public section

/-- Emit `M_sph.encode`, the cell count `kSph + 1`, and the exterior center cell `c_e.encode` at
`pOut`, returning the cursor ready for `emitSphOrdCells`. -/
wram_def sphereEmitHead (emitMapP emitCellP : ℕ) (pM4, fSph, pC7, kSph, pOut) {
  t0 := mem[pM4 + 0]; t1 := mem[pM4 + 1]; t2 := mem[pM4 + 2]; lab := mem[pM4 + 3]
  pos := emitMapP(t0, t1, t2, lab, fSph, pOut, 0)
  mem[pOut + pos] := kSph + 1
  pos := pos + 1
  pOm := mem[pC7 + 0]; lenE := mem[pC7 + 1]
  pCV := mem[pC7 + 2]; lenV := mem[pC7 + 3]
  pCE := mem[pC7 + 4]; lenCE := mem[pC7 + 5]; fE := mem[pC7 + 6]
  pos := emitCellP(pOm, 0, lenE, pCV, 0, lenV, pCE, 0, lenCE, fE, pOut, pos)
  return pos
}

structure SphereEmitHeadInput where
  M_sph : NodeMap
  c_e : Cell
  kSph : ℕ
  (pT0 pT1 pT2 pLab pOm pCV pCE : ℕ)
  rem : ℕ

def sphereEmitHeadSpec (w : ℕ) : Spec SphereEmitHeadInput where
  pre := fun s args =>
    let headLen := 1 + 4 * s.M_sph.F + 1 + s.c_e.encode.length
    ⨆ (pM4 : ℕ) (pC7 : ℕ) (pOut : ℕ),
      ⌜args = [pM4, s.M_sph.F, pC7, s.kSph, pOut] ∧
        (∀ z : Fin s.M_sph.F, ∃ v, s.M_sph.lab z = some v ∧ v + 1 < 2 ^ w) ∧
        s.kSph + 1 < 2 ^ w ∧ s.c_e.face < 2 ^ w ∧ headLen ≤ s.rem ∧
        pM4 + 4 < 2 ^ w ∧ pC7 + 7 < 2 ^ w ∧
        s.pT0 + s.M_sph.F < 2 ^ w ∧ s.pT1 + s.M_sph.F < 2 ^ w ∧
        s.pT2 + s.M_sph.F < 2 ^ w ∧ s.pLab + s.M_sph.F < 2 ^ w ∧
        s.pOm + s.c_e.ports.length < 2 ^ w ∧ s.pCV + s.c_e.verts.length < 2 ^ w ∧
        s.pCE + s.c_e.edges.length < 2 ^ w ∧ pOut + s.rem < 2 ^ w⌝ *
      Assn.list pM4 [s.pT0, s.pT1, s.pT2, s.pLab] *
      Assn.list pC7 [s.pOm, s.c_e.ports.length, s.pCV, s.c_e.verts.length, s.pCE, s.c_e.edges.length, s.c_e.face] *
      Assn.list s.pT0 (mapT0Table s.M_sph.toMap) * Assn.list s.pT1 (mapT1Table s.M_sph.toMap) *
      Assn.list s.pT2 (mapT2Table s.M_sph.toMap) * Assn.list s.pLab (nodeMapLabTable s.M_sph) *
      Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
      Assn.free pOut s.rem
  post := fun s args ret =>
    let pref := s.M_sph.encode ++ (s.kSph + 1) :: s.c_e.encode
    ⨆ (pM4 : ℕ) (pC7 : ℕ) (pOut : ℕ),
      ⌜args = [pM4, s.M_sph.F, pC7, s.kSph, pOut] ∧ ret = pref.length⌝ *
      Assn.list pM4 [s.pT0, s.pT1, s.pT2, s.pLab] *
      Assn.list pC7 [s.pOm, s.c_e.ports.length, s.pCV, s.c_e.verts.length, s.pCE, s.c_e.edges.length, s.c_e.face] *
      Assn.list s.pT0 (mapT0Table s.M_sph.toMap) * Assn.list s.pT1 (mapT1Table s.M_sph.toMap) *
      Assn.list s.pT2 (mapT2Table s.M_sph.toMap) * Assn.list s.pLab (nodeMapLabTable s.M_sph) *
      Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
      Assn.list pOut pref * Assn.free (pOut + pref.length) (s.rem - pref.length)

def sphereEmitHeadCost (s : SphereEmitHeadInput) : ℕ :=
  emitNodeMapCost s.M_sph.F + emitCellCost s.c_e.ports.length s.c_e.verts.length s.c_e.edges.length + 140

end

public theorem sphereEmitHead_meets {w : ℕ} {p : Program} {f emitMapP emitCellP : ℕ}
    (hp : p.procs[f]? = some (sphereEmitHead emitMapP emitCellP))
    (hEM : Meets w p emitMapP ((emitNodeMapSpec w).withCost fun x _ => emitNodeMapCost x.1.F))
    (hEC : Meets w p emitCellP ((emitCellSpec w).withCost fun s _ => emitCellCost s.pLen s.vLen s.eLen)) :
    Meets w p f ((sphereEmitHeadSpec w).withCost fun s _ => sphereEmitHeadCost s) := by
  sep_enter s with hlab hkW hfW hrem hpM4 hpC7 hp0 hp1 hp2 hpL hpOm hpCV hpCE hpOut
  rcases s with ⟨M_sph, c_e, kSph, pT0, pT1, pT2, pLab, pOm, pCV, pCE, rem⟩
  dsimp only [sphereEmitHeadCost] at *
  have hinit0 : Assn.free pOut rem = Assn.list pOut [] * Assn.free (pOut + ([] : List ℕ).length) rem := by
    simp [Assn.list_nil]
  have hcel : c_e.encode.length = c_e.ports.length + c_e.verts.length + c_e.edges.length + 4 :=
    cell_encode_length c_e
  sep_apply hinit0
  sep_step; try subst t0; sep_step; try subst t1; sep_step; try subst t2; sep_step; try subst lab
  sep_step from (M_sph, ([] : List ℕ), rem)
  try subst pos
  rw [show ([] : List ℕ).length + 1 + 4 * M_sph.F = 1 + 4 * M_sph.F by simp]
  have hmL : M_sph.encode.length = 1 + 4 * M_sph.F := nodeMap_encode_length M_sph
  have hsp1 : Assn.free (pOut + (1 + 4 * M_sph.F)) (rem - (1 + 4 * M_sph.F)) =
      (pOut + (1 + 4 * M_sph.F) ↦ 0) * Assn.free (pOut + (1 + 4 * M_sph.F + 1)) (rem - (1 + 4 * M_sph.F) - 1) := by
    have h1 := Assn.free_add' (pOut + (1 + 4 * M_sph.F)) 1 (rem - (1 + 4 * M_sph.F) - 1)
    rw [show 1 + (rem - (1 + 4 * M_sph.F) - 1) = rem - (1 + 4 * M_sph.F) by wr_omega,
        Assn.free_succ, Assn.free_zero, mul_one,
        show pOut + (1 + 4 * M_sph.F) + 1 = pOut + (1 + 4 * M_sph.F + 1) by wr_omega] at h1
    exact h1
  sep_apply hsp1
  sep_step -- mem[pOut + pos] := kSph + 1
  sep_step; try subst pos -- pos := pos + 1
  have hjoin1 : Assn.list pOut M_sph.encode * (pOut + (1 + 4 * M_sph.F) ↦ kSph + 1) =
      Assn.list pOut (M_sph.encode ++ [kSph + 1]) := by
    rw [Assn.list_append, hmL, Assn.list_cons, Assn.list_nil, mul_one]
  sep_apply hjoin1
  sep_step; try subst pOm_1; sep_step; try subst lenE
  sep_step; try subst pCV_1; sep_step; try subst lenV
  sep_step; try subst pCE_1; sep_step; try subst lenCE; sep_step; try subst fE
  have hp1L : (M_sph.encode ++ [kSph + 1]).length = 1 + 4 * M_sph.F + 1 := by simp [hmL]
  rw [← hp1L]
  sep_step from (⟨c_e.ports, 0, c_e.ports.length, c_e.verts, 0, c_e.verts.length,
    c_e.edges, 0, c_e.edges.length, c_e.face, M_sph.encode ++ [kSph + 1],
    rem - (1 + 4 * M_sph.F) - 1⟩ : EmitCellInput)
  try subst pos
  have hce_eq : (EmitCellInput.mk c_e.ports 0 c_e.ports.length c_e.verts 0 c_e.verts.length
      c_e.edges 0 c_e.edges.length c_e.face (M_sph.encode ++ [kSph + 1])
      (rem - (1 + 4 * M_sph.F) - 1)).toCell = c_e := by
    cases c_e; simp [EmitCellInput.toCell]
  have hpref_eq : (M_sph.encode ++ [kSph + 1]) ++ c_e.encode = M_sph.encode ++ (kSph + 1) :: c_e.encode := by
    simp [List.append_assoc]
  have hpref_len : (M_sph.encode ++ (kSph + 1) :: c_e.encode).length =
      (M_sph.encode ++ [kSph + 1]).length + (c_e.ports.length + c_e.verts.length + c_e.edges.length + 4) := by
    simp [hp1L, hmL, hcel]; wr_omega
  rw [hce_eq, hpref_eq, ← hpref_len, Nat.sub_sub, Nat.sub_sub,
      show 1 + 4 * M_sph.F + (1 + (c_e.ports.length + c_e.verts.length + c_e.edges.length + 4)) =
        (M_sph.encode ++ (kSph + 1) :: c_e.encode).length by rw [hpref_len, hp1L]; wr_omega]
  sep_step

end MinorDecomp.Wall
