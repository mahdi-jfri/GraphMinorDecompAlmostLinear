module

public import MinorDecomp.Nest.L107ChildCylLayout
import MinorDecomp.Wram.FastArithHook

/-!
# Stage Specifications and Assembly of `l107ChildCylCore` (`L107ChildCylStageSpecs`)

Definitions-only specification file for the 6-stage decomposition of `l107ChildCylCore`
against the fixed scratch layout of `L107ChildCylLayout.lean`:

1. **Stage 1 (`l107ChildCylStage1`)**: loads sphere peeling slices (`l107LoadPeelSlices`) into
   `bLoad` and runs 1- or 2-cut sphere peeling (`l107ChildPeel1Or2`) into `bPeel` (2 calls).
2. **Stage 2 (`l107ChildCylStage2`)**: computes opening sets (`l107ChildBuildOpeningSets`) into
   `bSets` and copies `vList` and `eList` into `hp + 8` via `copyArray` (3 calls).
3. **Stage 3 (`l107ChildCylStage3`)**: computes radial path endpoints into `hp + 8 + vLen + eLen`
   and inner-cycle edge masks into `bRay` via `l107ChildRayEndsAndInner` (1 call).
4. **Stage 4 (`l107ChildCylStage4`)**: extracts `topList`/`ctrPorts`, relabels `M_c.lab`,
   and refines boundary 2-terminal cells to build `T_c.map` into `bMaps` via `l107ChildCylBuildMaps`
   (1 call).
5. **Stage 5 (`l107ChildCylStage5`)**: writes the child cylinder `encParts` header and parts `0..3`
   into `outP` via `l107EmitCylP0To3` (1 call).
6. **Stage 6 (`l107ChildCylStage6`)**: emits parts `4..8` (`l107EmitCylP4To8`) and all
   variable-count tail parts (`l107EmitCylTail`), assembling `Assn.list outP out` (2 calls).
7. **Core (`l107ChildCylCore`)**: computes the fixed layout pointers, runs Stages 1–6 in sequence,
   writes the 8-word output header at `hp`, and returns `hp + used` (6 calls).

Each stage's memory footprint is wrapped in a single named heap assertion (`l107Stage*Heap`) with
a pure collapse lemma `l107Stage*Heap_le_block` to `Assn.block`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

@[expose] public section

/-! ## 0. Shared ghost-input projections -/

/-- Project `L107CylCoreInput` to the peeling input `L107PeelInput` for Stage 1. -/
def L107CylCoreInput.toPeelInput (s : L107CylCoreInput) : L107PeelInput where
  G := s.S.graph
  n := s.n
  B := s.d.sph s.o
  m := s.m
  hm := by have := s.hmq; wr_omega

/-- Canonical `L107SphereChildData` witness chosen for `s : L107CylCoreInput`. -/
noncomputable def L107CylCoreInput.chData (s : L107CylCoreInput) :=
  Classical.choice (s.d.l107ChildOf s.hmq s.hA s.o)

/-- Encoded child cylinder words for `s : L107CylCoreInput` using `s.chData`. -/
noncomputable def L107CylCoreInput.outWords (s : L107CylCoreInput) : List ℕ :=
  encodeCylinder s.chData.ch.T_c s.chData.ch.hR_c (fun _ => false)
    s.chData.ch.hN_c (s.d.childRay s.hP s.hmq s.chData.ch)

/-- Output region size `nV + nE + nG + l107CylOutCap` reserved at `hp + 8`. -/
noncomputable def L107CylCoreInput.outReg (s : L107CylCoreInput) : ℕ :=
  let cylLen := (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
  let sphLen := (s.d.sph s.o).words.length
  let nG := s.nG s.o
  s.S.graph.n + s.S.graph.m + nG + l107CylOutCap s.n cylLen sphLen nG

/-! ## 1. Stage 1: Load sphere slices and peel (`L107ChildCylStage1`) -/

/-- Stage 1 of `l107ChildCylCore`: load peeling slices into `bLoad`, then run `l107ChildPeel1Or2`
into `bPeel` (2 calls). -/
wram_def l107ChildCylStage1 (loadPeelP peelP : ℕ)
    (n, m, sphP, sphLen, bLoad, bPeel) {
  pT0 := bLoad
  pT1 := bLoad + sphLen
  pT2 := bLoad + 2 * sphLen
  pLab := bLoad + 3 * sphLen
  pTop := bLoad + 4 * sphLen
  pMCyc := bLoad + 5 * sphLen
  metaP := bLoad + 6 * sphLen
  t0 := loadPeelP(n, m, sphP, pT0, pT1, pT2, pLab, pTop, pMCyc, metaP)
  F := mem[metaP]
  fOpen := mem[metaP + 1]
  fOut := mem[metaP + 2]
  topLen := mem[metaP + 4]
  mLen := mem[metaP + 5]
  outMP := bPeel
  inTopP := bPeel + sphLen
  otnP := bPeel + 2 * sphLen
  mT0P := bPeel + 3 * sphLen
  mT1P := bPeel + 4 * sphLen
  mT2P := bPeel + 5 * sphLen
  mLabP := bPeel + 6 * sphLen
  peelResP := bPeel + 7 * sphLen
  peelScrP := peelResP + 3
  t1 := peelP(pT0, pT1, pT2, pLab, F, pTop, topLen, fOpen, fOut, m, pMCyc, mLen,
    outMP, inTopP, otnP, mT0P, mT1P, mT2P, mLabP, peelResP, peelScrP)
  return 0
}

def l107ChildCylStage1Cost (sphLen : ℕ) : ℕ :=
  2600 * (sphLen + 1)

/-- Heap contents of the `bLoad` block after Stage 1. -/
noncomputable def l107Stage1LoadHeap (s : L107PeelInput) (bLoad : ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let topW := (s.B.Γ (BandSphere.top s.n)).map Fin.val
  let mW := s.mCycWords
  (Assn.list bLoad (mapT0Table s.B.M.toMap) * Assn.free (bLoad + F) (sphLen - F)) *
  (Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) * Assn.free (bLoad + sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) * Assn.free (bLoad + 2 * sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc s.B.M) * Assn.free (bLoad + 3 * sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 4 * sphLen) topW * Assn.free (bLoad + 4 * sphLen + topW.length) (sphLen - topW.length)) *
  (Assn.list (bLoad + 5 * sphLen) mW * Assn.free (bLoad + 5 * sphLen + mW.length) (sphLen - mW.length)) *
  Assn.list (bLoad + 6 * sphLen) [F, s.B.fOpen.1, s.B.fOut.1, s.B.cells.length, topW.length, mW.length]

/-- Heap contents of the `bPeel` block after Stage 1. -/
noncomputable def l107Stage1PeelHeap (s : L107PeelInput) (bPeel : ℕ)
    (outM inTop otn : List ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let M_c := s.B.l107PeelMap s.m s.hm
  (Assn.list bPeel outM * Assn.free (bPeel + F) (sphLen - F)) *
  (Assn.list (bPeel + sphLen) inTop * Assn.free (bPeel + sphLen + F) (sphLen - F)) *
  (Assn.list (bPeel + 2 * sphLen) otn * Assn.free (bPeel + 2 * sphLen + F) (sphLen - F)) *
  (Assn.list (bPeel + 3 * sphLen) (mapT0Table M_c.toMap) *
    Assn.free (bPeel + 3 * sphLen + M_c.F) (F - M_c.F) *
    Assn.free (bPeel + 3 * sphLen + F) (sphLen - F)) *
  (Assn.list (bPeel + 4 * sphLen) (mapT1Table M_c.toMap) *
    Assn.free (bPeel + 4 * sphLen + M_c.F) (F - M_c.F) *
    Assn.free (bPeel + 4 * sphLen + F) (sphLen - F)) *
  (Assn.list (bPeel + 5 * sphLen) (mapT2Table M_c.toMap) *
    Assn.free (bPeel + 5 * sphLen + M_c.F) (F - M_c.F) *
    Assn.free (bPeel + 5 * sphLen + F) (sphLen - F)) *
  (Assn.list (bPeel + 6 * sphLen) (nodeMapLabEnc M_c) *
    Assn.free (bPeel + 6 * sphLen + M_c.F) (F - M_c.F) *
    Assn.free (bPeel + 6 * sphLen + F) (sphLen - F)) *
  Assn.list (bPeel + 7 * sphLen) [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] *
  Assn.block (bPeel + 7 * sphLen + 3) (10 * sphLen)

/-- Pure validity predicate on `(outM, inTop, otn)` produced by Stage 1. -/
def L107Stage1OutValid (s : L107PeelInput) (outM inTop otn : List ℕ) : Prop :=
  let F := s.B.M.F
  outM.length = F ∧ (∀ z : Fin F, outM.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
  (∀ z < F, outM.getD z 0 = 0 ∨ outM.getD z 0 = 1) ∧
  inTop.length = F ∧ (∀ z : Fin F, inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
  (∀ z < F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1) ∧
  L107PeelOtnValid s otn

/-- Word-RAM specification for Stage 1 (`l107ChildCylStage1`). -/
noncomputable def l107ChildCylStage1Spec (w : ℕ) : Spec L107PeelInput where
  pre := fun s args =>
    let sphLen := s.B.words.length
    ⨆ (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ),
      ⌜args = [s.n, s.m, sphP, sphLen, bLoad, bPeel] ∧
        2 < 2 ^ w ∧
        sphP + sphLen < 2 ^ w ∧
        bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
        bPeel + l107CylSzPeel sphLen < 2 ^ w⌝ *
      Assn.list sphP s.B.words *
      Assn.free bLoad (l107CylSzLoad sphLen) *
      Assn.free bPeel (l107CylSzPeel sphLen)
  post := fun s args ret =>
    let sphLen := s.B.words.length
    ⨆ (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.n, s.m, sphP, sphLen, bLoad, bPeel] ∧ ret = 0 ∧
        L107Stage1OutValid s outM inTop otn⌝ *
      Assn.list sphP s.B.words *
      l107Stage1LoadHeap s bLoad *
      l107Stage1PeelHeap s bPeel outM inTop otn

/-! ## 2. Stage 2: Build opening sets and copy `vList`, `eList` (`L107ChildCylStage2`) -/

/-- Stage 2 of `l107ChildCylCore`: compute opening vertex/edge sets into `bSets` via
`l107ChildBuildOpeningSets`, then copy `vList` and `eList` tightly into `hp + 8` (3 calls). -/
wram_def l107ChildCylStage2 (buildSetsP copyP : ℕ)
    (n, m, o, nV, nE, cylP, sphP, sphLen, regVP, regEP, coreVP, coreEP, z2P, sideP,
      bPeel, bSets, hp) {
  p1 := mem[cylP + 2]
  gEdgesP := cylP + p1 + 2
  outMP := bPeel
  inTopP := bPeel + sphLen
  vListP := bSets
  eListP := bSets + nV
  vCtrP := bSets + nV + nE
  eCtrP := bSets + 2 * nV + nE
  vInvP := bSets + 2 * nV + 2 * nE
  eInvP := bSets + 3 * nV + 2 * nE
  eCtrMaskP := bSets + 3 * nV + 3 * nE
  rimSP := bSets + 3 * nV + 4 * nE
  survKsP := bSets + 4 * nV + 4 * nE
  isIntP := bSets + 4 * nV + 4 * nE + sphLen
  setsResP := bSets + 4 * nV + 4 * nE + 2 * sphLen
  setsScrP := setsResP + 5
  t0 := buildSetsP(nV, nE, m, n, o, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
    sphP, outMP, inTopP, vListP, eListP, vCtrP, eCtrP, vInvP, eInvP,
    eCtrMaskP, rimSP, survKsP, isIntP, setsResP, setsScrP)
  vLen := mem[setsResP]
  eLen := mem[setsResP + 1]
  t1 := copyP(vListP, hp + 8, vLen)
  t2 := copyP(eListP, hp + 8 + vLen, eLen)
  return 0
}

def l107ChildCylStage2Cost (nV nE sphLen : ℕ) : ℕ :=
  l107ChildBuildSetsCost nV nE sphLen + 17 * nV + 17 * nE + 300

/-- All `bSets` sub-buffers except the 5-word summary `setsResP`. -/
noncomputable def l107Stage2SetsBody (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nC := B.cells.length
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let survKs := B.l107PeelSurvKs s.m
  let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat
  (Assn.list bSets vList * Assn.free (bSets + vList.length) (nV - vList.length)) *
  (Assn.list (bSets + nV) eList * Assn.free (bSets + nV + eList.length) (nE - eList.length)) *
  (Assn.list (bSets + nV + nE) V_ctr * Assn.free (bSets + nV + nE + V_ctr.length) (nV - V_ctr.length)) *
  (Assn.list (bSets + 2 * nV + nE) E_ctr * Assn.free (bSets + 2 * nV + nE + E_ctr.length) (nE - E_ctr.length)) *
  Assn.list (bSets + 2 * nV + 2 * nE) (List.ofFn fun v : Fin nV => l107ChildVInv vList v.1) *
  Assn.list (bSets + 3 * nV + 2 * nE) (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
  Assn.list (bSets + 3 * nV + 3 * nE) (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
  Assn.list (bSets + 3 * nV + 4 * nE) (setMask nV (s.d.rimS s.m s.o)) *
  (Assn.list (bSets + 4 * nV + 4 * nE) (survKs.map Fin.val) *
    Assn.free (bSets + 4 * nV + 4 * nE + survKs.length) (nC - survKs.length) *
    Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC)) *
  (Assn.list (bSets + 4 * nV + 4 * nE + sphLen) isIntW *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + isIntW.length) (nC - isIntW.length) *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC)) *
  Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen)

/-- Heap contents of the `bSets` block after Stage 2 (keeping `setsResP` exposed at the top level
for O(1) unfolding). -/
noncomputable def l107Stage2SetsHeap (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let survKs := B.l107PeelSurvKs s.m
  l107Stage2SetsBody s bSets *
  Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
    [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length]

/-- Word-RAM specification for Stage 2 (`l107ChildCylStage2`). -/
noncomputable def l107ChildCylStage2Spec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let outReg := s.outReg
    ⨆ (cylP : ℕ) (sphP : ℕ) (regVP : ℕ) (regEP : ℕ) (coreVP : ℕ) (coreEP : ℕ)
      (z2P : ℕ) (sideP : ℕ) (bPeel : ℕ) (bSets : ℕ) (hp : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.n, s.m, s.o.1, nV, nE, cylP, sphP, sphLen, regVP, regEP,
               coreVP, coreEP, z2P, sideP, bPeel, bSets, hp] ∧
        s.S.graph.IsValid ∧ L107Stage1OutValid s.toPeelInput outM inTop otn ∧
        2 < 2 ^ w ∧ s.κ.openings + 1 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ nE + 1 < 2 ^ w ∧
        cylP + cylEnc.length < 2 ^ w ∧ sphP + sphLen < 2 ^ w ∧
        regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧
        coreVP + nV < 2 ^ w ∧ coreEP + nE < 2 ^ w ∧
        z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
        bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
        bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
        hp + 8 + outReg < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list coreVP (setMask nV B.coreV) *
      Assn.list coreEP (setMask nE B.coreE) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      Assn.free bSets (l107CylSzSets sphLen nV nE) *
      Assn.free (hp + 8) outReg
  post := fun s args ret =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let outReg := s.outReg
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    ⨆ (cylP : ℕ) (sphP : ℕ) (regVP : ℕ) (regEP : ℕ) (coreVP : ℕ) (coreEP : ℕ)
      (z2P : ℕ) (sideP : ℕ) (bPeel : ℕ) (bSets : ℕ) (hp : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.n, s.m, s.o.1, nV, nE, cylP, sphP, sphLen, regVP, regEP,
               coreVP, coreEP, z2P, sideP, bPeel, bSets, hp] ∧ ret = 0 ∧
        L107Stage1OutValid s.toPeelInput outM inTop otn⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list coreVP (setMask nV B.coreV) *
      Assn.list coreEP (setMask nE B.coreE) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      Assn.list (hp + 8) vList *
      Assn.list (hp + 8 + vList.length) eList *
      Assn.free (hp + 8 + vList.length + eList.length) (outReg - (vList.length + eList.length))

/-! ## 3. Stage 3: Radial path endpoints and inner-cycle edge masks (`L107ChildCylStage3`) -/

/-- Stage 3 of `l107ChildCylCore`: compute `rayEnds` at `hp + 8 + vLen + eLen` and inner-cycle
edge masks in `bRay` via `l107ChildRayEndsAndInner` (1 call). -/
wram_def l107ChildCylStage3 (rayInnerP : ℕ)
    (n, m, nV, nE, nG, cylP, sphP, sphLen, gapP, cutP, bSets, bRay, hp) {
  q := 3 * n - m
  eListP := bSets + nV
  eInvP := bSets + 3 * nV + 2 * nE
  eCtrMaskP := bSets + 3 * nV + 3 * nE
  rimSP := bSets + 3 * nV + 4 * nE
  survKsP := bSets + 4 * nV + 4 * nE
  setsResP := bSets + 4 * nV + 4 * nE + 2 * sphLen
  vLen := mem[setsResP]
  eLen := mem[setsResP + 1]
  nSurv := mem[setsResP + 4]
  rayEndP := hp + 8 + vLen + eLen
  masksP := bRay
  rayScrP := bRay + q * nE
  t0 := rayInnerP(q, m, n, nG, cylP, gapP, cutP, rimSP, sphP, survKsP, nSurv,
    eCtrMaskP, eListP, eLen, eInvP, rayEndP, masksP, rayScrP)
  return 0
}

def l107ChildCylStage3Cost (n cylLen sphLen : ℕ) : ℕ :=
  l107ChildRayInnerCost n cylLen sphLen + 200

/-- Heap contents of the `bRay` block after Stage 3. -/
noncomputable def l107Stage3RayHeap (s : L107CylCoreInput) (bRay : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let nE := s.S.graph.m
  let hmq : s.m + s.q ≤ 3 * s.n := by have := s.hmq; wr_omega
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let masksFlat := (List.ofFn fun i : Fin s.q =>
    l107ChildInnerMask B s.m s.q hmq E_ctr eList i).flatten
  (Assn.list bRay masksFlat *
    Assn.free (bRay + s.q * eList.length) ((3 * s.n - s.m) * nE - s.q * eList.length)) *
  Assn.block (bRay + (3 * s.n - s.m) * nE) (l107ChildRayInnerScratch sphLen nE)

/-- Word-RAM specification for Stage 3 (`l107ChildCylStage3`). -/
noncomputable def l107ChildCylStage3Spec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    ⨆ (cylP : ℕ) (sphP : ℕ) (gapP : ℕ) (cutP : ℕ) (bSets : ℕ) (bRay : ℕ) (hp : ℕ),
      ⌜args = [s.n, s.m, nV, nE, nG, cylP, sphP, sphLen, gapP, cutP, bSets, bRay, hp] ∧
        2 < 2 ^ w ∧ 3 * s.n < 2 ^ w ∧
        cylP + cylEnc.length < 2 ^ w ∧ sphP + sphLen < 2 ^ w ∧
        gapP + nG < 2 ^ w ∧ cutP + nG < 2 ^ w ∧
        bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
        bRay + l107CylSzRay s.n s.m sphLen nE < 2 ^ w ∧
        hp + 8 + outReg < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      l107Stage2SetsHeap s bSets *
      Assn.free bRay (l107CylSzRay s.n s.m sphLen nE) *
      Assn.free (hp + 8 + vList.length + eList.length) (outReg - (vList.length + eList.length))
  post := fun s args ret =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    ⨆ (cylP : ℕ) (sphP : ℕ) (gapP : ℕ) (cutP : ℕ) (bSets : ℕ) (bRay : ℕ) (hp : ℕ),
      ⌜args = [s.n, s.m, nV, nE, nG, cylP, sphP, sphLen, gapP, cutP, bSets, bRay, hp] ∧
        ret = 0⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      l107Stage2SetsHeap s bSets *
      l107Stage3RayHeap s bRay *
      Assn.list (hp + 8 + vList.length + eList.length) rayEnds *
      Assn.free (hp + 8 + vList.length + eList.length + nG)
        (outReg - (vList.length + eList.length + nG))

/-! ## 4. Stage 4: Build child host/traced maps and terminal lists (`L107ChildCylStage4`) -/

/-- Stage 4 of `l107ChildCylCore`: extract `topList`/`ctrPorts`, relabel `M_c.lab` into `rcLab`,
and refine boundary 2-terminal cells to build `T_c.map` in `bMaps` via `l107ChildCylBuildMaps` (1
call). -/
wram_def l107ChildCylStage4 (buildMapsP : ℕ)
    (m, nV, nE, sphP, sphLen, bLoad, bPeel, bSets, bMaps) {
  pLab := bLoad + 3 * sphLen
  pTop := bLoad + 4 * sphLen
  pMCyc := bLoad + 5 * sphLen
  metaP := bLoad + 6 * sphLen
  nCells := mem[metaP + 3]
  topLen := mem[metaP + 4]
  mLen := mem[metaP + 5]
  otnP := bPeel + 2 * sphLen
  mT0P := bPeel + 3 * sphLen
  mT1P := bPeel + 4 * sphLen
  mT2P := bPeel + 5 * sphLen
  mLabP := bPeel + 6 * sphLen
  peelResP := bPeel + 7 * sphLen
  Fc := mem[peelResP]
  vInvP := bSets + 2 * nV + 2 * nE
  survKsP := bSets + 4 * nV + 4 * nE
  isIntP := bSets + 4 * nV + 4 * nE + sphLen
  setsResP := bSets + 4 * nV + 4 * nE + 2 * sphLen
  nSurv := mem[setsResP + 4]
  cap := 3 * sphLen + 4
  topBufP := bMaps
  ctrBufP := bMaps + sphLen
  rcLabP := bMaps + 2 * sphLen
  trT0P := bMaps + 3 * sphLen
  trT1P := trT0P + cap
  trT2P := trT1P + cap
  trLabP := trT2P + cap
  pFaces := trLabP + cap
  pU := pFaces + sphLen
  pV := pU + sphLen
  res2P := pV + sphLen
  t0 := buildMapsP(m, nCells, nSurv, Fc, topLen, mLen, sphP, pLab, pTop, pMCyc, vInvP,
    survKsP, isIntP, otnP, mT0P, mT1P, mT2P, mLabP,
    topBufP, ctrBufP, rcLabP, trT0P, trT1P, trT2P, trLabP, pFaces, pU, pV, res2P)
  return 0
}

def l107ChildCylStage4Cost (sphLen : ℕ) : ℕ :=
  800 * (sphLen + 1)

/-- Heap contents of the `bMaps` block after Stage 4. -/
noncomputable def l107Stage4MapsHeap (s : L107CylCoreInput) (bMaps : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let cap := l107CylCap sphLen
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let nV := s.S.graph.n
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let M_c := B.l107PeelMap s.m hm
  let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
  let ctrPorts := B.l107PeelCtrPorts s.m hm
  let T_map := s.chData.ch.T_c.map
  (Assn.list bMaps B.topList * Assn.free (bMaps + B.topList.length) (sphLen - B.topList.length)) *
  (Assn.list (bMaps + sphLen) ctrPorts *
    Assn.free (bMaps + sphLen + ctrPorts.length) (sphLen - ctrPorts.length)) *
  (Assn.list (bMaps + 2 * sphLen) (nodeMapLabEnc R_c_map) *
    Assn.free (bMaps + 2 * sphLen + M_c.F) (sphLen - M_c.F)) *
  (Assn.list (bMaps + 3 * sphLen) (mapT0Table T_map.toMap) *
    Assn.free (bMaps + 3 * sphLen + T_map.F) (cap - T_map.F)) *
  (Assn.list (bMaps + 3 * sphLen + cap) (mapT1Table T_map.toMap) *
    Assn.free (bMaps + 3 * sphLen + cap + T_map.F) (cap - T_map.F)) *
  (Assn.list (bMaps + 3 * sphLen + 2 * cap) (mapT2Table T_map.toMap) *
    Assn.free (bMaps + 3 * sphLen + 2 * cap + T_map.F) (cap - T_map.F)) *
  (Assn.list (bMaps + 3 * sphLen + 3 * cap) (nodeMapLabEnc T_map) *
    Assn.free (bMaps + 3 * sphLen + 3 * cap + T_map.F) (cap - T_map.F)) *
  Assn.block (bMaps + 3 * sphLen + 4 * cap) sphLen *
  Assn.block (bMaps + 4 * sphLen + 4 * cap) sphLen *
  Assn.block (bMaps + 5 * sphLen + 4 * cap) sphLen *
  Assn.list (bMaps + 6 * sphLen + 4 * cap) [ctrPorts.length, T_map.F]

/-- Word-RAM specification for Stage 4 (`l107ChildCylStage4`). -/
noncomputable def l107ChildCylStage4Spec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    ⨆ (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.m, nV, nE, sphP, sphLen, bLoad, bPeel, bSets, bMaps] ∧
        L107Stage1OutValid s.toPeelInput outM inTop otn ∧
        2 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ l107CylCap sphLen < 2 ^ w ∧
        sphP + sphLen < 2 ^ w ∧
        bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
        bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
        bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
        bMaps + l107CylSzMaps sphLen < 2 ^ w⌝ *
      Assn.list sphP B.words *
      l107Stage1LoadHeap s.toPeelInput bLoad *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      Assn.free bMaps (l107CylSzMaps sphLen)
  post := fun s args ret =>
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    ⨆ (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.m, nV, nE, sphP, sphLen, bLoad, bPeel, bSets, bMaps] ∧ ret = 0 ∧
        L107Stage1OutValid s.toPeelInput outM inTop otn⌝ *
      Assn.list sphP B.words *
      l107Stage1LoadHeap s.toPeelInput bLoad *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      l107Stage4MapsHeap s bMaps

/-! ## 5. Stage 5: Emit child cylinder header and parts 0..3 (`L107ChildCylStage5`) -/

/-- Canonical `L107EmitP0To3Input` associated to `s : L107CylCoreInput` and `otn`. -/
noncomputable def L107CylCoreInput.emitP03In (s : L107CylCoreInput) (otn : List ℕ)
    (bodyCap : ℕ) : L107EmitP0To3Input :=
  let B := s.d.sph s.o
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let vInv := List.ofFn fun v : Fin nV => l107ChildVInv vList v.1
  let eInv := List.ofFn fun e : Fin nE => l107ChildEInv eList e.1
  let survKs := (B.l107PeelSurvKs s.m).map Fin.val
  let M_c := B.l107PeelMap s.m hm
  let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
  { nParts := 9 + 3 * s.q + 2 * s.nG s.o + (1 + survKs.length),
    q := s.q, nG := s.nG s.o, nCells := B.cells.length,
    cells := B.cells, sphParts := B.parts, gEdges := s.S.graph.edges,
    vLen := vList.length, eList := eList, rev := s.d.rev s.o, top := B.topList,
    ctrPorts := B.l107PeelCtrPorts s.m hm, vCtr := V_ctr, eCtr := E_ctr,
    vInv := vInv, eInv := eInv, survKs := survKs, otn := otn,
    rcT0 := mapT0Table R_c_map.toMap, rcT1 := mapT1Table R_c_map.toMap,
    rcT2 := mapT2Table R_c_map.toMap, rcLab := nodeMapLabEnc R_c_map,
    outerF := (B.l107PeelOuterF s.m hm).1, ctrF := (B.l107PeelCenterF s.m hm).1,
    bodyCap := bodyCap }

/-- Stage 5 of `l107ChildCylCore`: write the `encParts` header and parts `0..3` of the child
cylinder at `outP = hp + 8 + vLen + eLen + nG` via `l107EmitCylP0To3`, returning `cur1` (1 call). -/
wram_def l107ChildCylStage5 (emitP03P : ℕ)
    (n, m, rev, nV, nE, nG, cylP, sphP, sphLen, bLoad, bPeel, bSets, bMaps, hp) {
  p1 := mem[cylP + 2]
  gEdgesP := cylP + p1 + 2
  metaP := bLoad + 6 * sphLen
  nCells := mem[metaP + 3]
  topLen := mem[metaP + 4]
  otnP := bPeel + 2 * sphLen
  mT0P := bPeel + 3 * sphLen
  mT1P := bPeel + 4 * sphLen
  mT2P := bPeel + 5 * sphLen
  peelResP := bPeel + 7 * sphLen
  Fc := mem[peelResP]
  outerF := mem[peelResP + 1]
  ctrF := mem[peelResP + 2]
  eListP := bSets + nV
  vCtrP := bSets + nV + nE
  eCtrP := bSets + 2 * nV + nE
  vInvP := bSets + 2 * nV + 2 * nE
  eInvP := bSets + 3 * nV + 2 * nE
  survKsP := bSets + 4 * nV + 4 * nE
  setsResP := bSets + 4 * nV + 4 * nE + 2 * sphLen
  vLen := mem[setsResP]
  eLen := mem[setsResP + 1]
  vCtrLen := mem[setsResP + 2]
  eCtrLen := mem[setsResP + 3]
  nSurv := mem[setsResP + 4]
  cap := 3 * sphLen + 4
  topBufP := bMaps
  ctrBufP := bMaps + sphLen
  rcLabP := bMaps + 2 * sphLen
  res2P := bMaps + 6 * sphLen + 4 * cap
  ctrPortsLen := mem[res2P]
  q := 3 * n - m
  nParts := 9 + 3 * q + 2 * nG + 1 + nSurv
  outP := hp + 8 + vLen + eLen + nG
  cur1 := emitP03P(nParts, q, nG, nCells, nSurv, vLen, eLen, rev, topLen, ctrPortsLen,
    vCtrLen, eCtrLen, Fc, outerF, ctrF, sphP, gEdgesP, eListP, vCtrP, eCtrP,
    vInvP, eInvP, survKsP, otnP, topBufP, ctrBufP, mT0P, mT1P, mT2P, rcLabP, outP)
  return cur1
}

def l107ChildCylStage5Cost (n cylLen sphLen nG : ℕ) : ℕ :=
  12500 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- Partial child-cylinder output buffer after Stage 5 (`header + p0..p3` written, remaining
header slots `outP + 6..` and trailing body buffer still free). -/
noncomputable def l107Stage5EmitHeap (s : L107CylCoreInput) (otn : List ℕ)
    (outP outRem : ℕ) : Assn :=
  let B := s.d.sph s.o
  let nSurv := (B.l107PeelSurvKs s.m).length
  let nParts := 9 + 3 * s.q + 2 * s.nG s.o + (1 + nSurv)
  let hdrLen := nParts + 2
  let p03 := l107CylP0To3Parts (s.emitP03In otn 0)
  (outP ↦ nParts) * (outP + 1 ↦ hdrLen) *
  Assn.list (outP + 2) (partEnds hdrLen p03) *
  Assn.free (outP + 6) 5 *
  Assn.free (outP + 11) (3 * s.q + 2 * s.nG s.o + (1 + nSurv)) *
  Assn.list (outP + hdrLen) p03.flatten *
  Assn.free (outP + hdrLen + p03.flatten.length) (outRem - (hdrLen + p03.flatten.length))

/-- Word-RAM specification for Stage 5 (`l107ChildCylStage5`). -/
noncomputable def l107ChildCylStage5Spec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    ⨆ (cylP : ℕ) (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ) (hp : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.n, s.m, (s.d.rev s.o).toNat, nV, nE, nG, cylP, sphP, sphLen,
               bLoad, bPeel, bSets, bMaps, hp] ∧
        s.S.graph.IsValid ∧ L107Stage1OutValid s.toPeelInput outM inTop otn ∧
        2 < 2 ^ w ∧ 3 * s.n < 2 ^ w ∧
        cylP + cylEnc.length < 2 ^ w ∧ sphP + sphLen < 2 ^ w ∧
        bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
        bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
        bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
        bMaps + l107CylSzMaps sphLen < 2 ^ w ∧
        hp + 8 + outReg < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      l107Stage1LoadHeap s.toPeelInput bLoad *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      l107Stage4MapsHeap s bMaps *
      Assn.free (hp + 8 + vList.length + eList.length + nG)
        (outReg - (vList.length + eList.length + nG))
  post := fun s args ret =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let nSurv := (B.l107PeelSurvKs s.m).length
    let hdrLen := 9 + 3 * s.q + 2 * nG + (1 + nSurv) + 2
    ⨆ (cylP : ℕ) (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ) (hp : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [s.n, s.m, (s.d.rev s.o).toNat, nV, nE, nG, cylP, sphP, sphLen,
               bLoad, bPeel, bSets, bMaps, hp] ∧
        ret = hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length ∧
        L107Stage1OutValid s.toPeelInput outM inTop otn⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      l107Stage1LoadHeap s.toPeelInput bLoad *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      l107Stage4MapsHeap s bMaps *
      l107Stage5EmitHeap s otn (hp + 8 + vList.length + eList.length + nG)
        (outReg - (vList.length + eList.length + nG))

/-! ## 6. Stage 6: Emit parts 4..8 and tail parts, assembling `out` (`L107ChildCylStage6`) -/

/-- Stage 6 of `l107ChildCylCore`: emit parts `4..8` (`l107EmitCylP4To8`) and all variable-count
tail parts (`l107EmitCylTail`), assembling `Assn.list outP out` and returning `out.length` (2
calls). -/
wram_def l107ChildCylStage6 (emitP48P emitTailP : ℕ)
    (n, m, nV, nE, nG, cylP, sphP, sphLen, gapP, joinP, bLoad, bPeel, bSets, bRay, bMaps,
      hp, cur1) {
  p0 := mem[cylP + 1]
  sCnt := mem[cylP + p0]
  kCnt := mem[cylP + p0 + 1]
  metaP := bLoad + 6 * sphLen
  nCells := mem[metaP + 3]
  otnP := bPeel + 2 * sphLen
  peelResP := bPeel + 7 * sphLen
  Fc := mem[peelResP]
  outerF := mem[peelResP + 1]
  ctrF := mem[peelResP + 2]
  vInvP := bSets + 2 * nV + 2 * nE
  eInvP := bSets + 3 * nV + 2 * nE
  survKsP := bSets + 4 * nV + 4 * nE
  isIntP := bSets + 4 * nV + 4 * nE + sphLen
  setsResP := bSets + 4 * nV + 4 * nE + 2 * sphLen
  vLen := mem[setsResP]
  eLen := mem[setsResP + 1]
  nSurv := mem[setsResP + 4]
  cap := 3 * sphLen + 4
  trT0P := bMaps + 3 * sphLen
  trT1P := trT0P + cap
  trT2P := trT1P + cap
  trLabP := trT2P + cap
  res2P := bMaps + 6 * sphLen + 4 * cap
  Ftr := mem[res2P + 1]
  q := 3 * n - m
  rayEndP := hp + 8 + vLen + eLen
  outP := rayEndP + nG
  cur2 := emitP48P(nCells, nSurv, Fc, Ftr, outerF, ctrF, sphP, survKsP, isIntP, otnP,
    trT0P, trT1P, trT2P, trLabP, outP, cur1)
  cur3 := emitTailP(n, m, q, sCnt, kCnt, nG, nCells, nSurv, eLen, Fc,
    cylP, sphP, vInvP, eInvP, survKsP, isIntP, otnP, gapP, joinP, rayEndP, bRay, outP, cur2)
  return cur3
}

def l107ChildCylStage6Cost (n cylLen sphLen nG : ℕ) : ℕ :=
  12500 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- Word-RAM specification for Stage 6 (`l107ChildCylStage6`). -/
noncomputable def l107ChildCylStage6Spec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    let nSurv := (B.l107PeelSurvKs s.m).length
    let hdrLen := 9 + 3 * s.q + 2 * nG + (1 + nSurv) + 2
    ⨆ (cylP : ℕ) (sphP : ℕ) (gapP : ℕ) (joinP : ℕ)
      (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bRay : ℕ) (bMaps : ℕ) (hp : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      let cur1 := hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length
      ⌜args = [s.n, s.m, nV, nE, nG, cylP, sphP, sphLen, gapP, joinP,
               bLoad, bPeel, bSets, bRay, bMaps, hp, cur1] ∧
        s.S.graph.IsValid ∧ L107Stage1OutValid s.toPeelInput outM inTop otn ∧
        2 < 2 ^ w ∧ 3 * s.n < 2 ^ w ∧
        cylP + cylEnc.length < 2 ^ w ∧ sphP + sphLen < 2 ^ w ∧
        gapP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧
        bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
        bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
        bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
        bRay + l107CylSzRay s.n s.m sphLen nE < 2 ^ w ∧
        bMaps + l107CylSzMaps sphLen < 2 ^ w ∧
        hp + 8 + outReg < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list joinP (List.ofFn fun k => s.d.join s.o k) *
      Assn.list (hp + 8 + vList.length + eList.length) rayEnds *
      l107Stage1LoadHeap s.toPeelInput bLoad *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      l107Stage3RayHeap s bRay *
      l107Stage4MapsHeap s bMaps *
      l107Stage5EmitHeap s otn (hp + 8 + vList.length + eList.length + nG)
        (outReg - (vList.length + eList.length + nG))
  post := fun s args ret =>
    let B := s.d.sph s.o
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    let out := s.outWords
    let nSurv := (B.l107PeelSurvKs s.m).length
    let hdrLen := 9 + 3 * s.q + 2 * nG + (1 + nSurv) + 2
    ⨆ (cylP : ℕ) (sphP : ℕ) (gapP : ℕ) (joinP : ℕ)
      (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bRay : ℕ) (bMaps : ℕ) (hp : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      let cur1 := hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length
      ⌜args = [s.n, s.m, nV, nE, nG, cylP, sphP, sphLen, gapP, joinP,
               bLoad, bPeel, bSets, bRay, bMaps, hp, cur1] ∧
        ret = out.length ∧
        L107Stage1OutValid s.toPeelInput outM inTop otn⌝ *
      Assn.list cylP cylEnc *
      Assn.list sphP B.words *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list joinP (List.ofFn fun k => s.d.join s.o k) *
      Assn.list (hp + 8 + vList.length + eList.length) rayEnds *
      l107Stage1LoadHeap s.toPeelInput bLoad *
      l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
      l107Stage2SetsHeap s bSets *
      l107Stage3RayHeap s bRay *
      l107Stage4MapsHeap s bMaps *
      Assn.list (hp + 8 + vList.length + eList.length + nG) out *
      Assn.free (hp + 8 + vList.length + eList.length + nG + out.length)
        (outReg - (vList.length + eList.length + nG + out.length))

/-! ## 7. Top-level `l107ChildCylCore`: sequence of the 6 stages -/

/-- Kind-generic, parts-only child cylinder core procedure: computes the fixed scratch layout
addresses, calls Stages 1–6 in sequence, writes the 8-word output header at `hp`, and returns
`hp + used` (6 calls). -/
wram_def l107ChildCylCore (stage1P stage2P stage3P stage4P stage5P stage6P : ℕ)
    (n, m, o, rev, cylP, cylLen, sphP, sphLen, coreVP, coreEP, regVP, regEP, z2P, sideP,
      gapP, cutP, joinP, nG, hp) {
  p1 := mem[cylP + 2]
  nV := mem[cylP + p1]
  nE := mem[cylP + p1 + 1]
  outCap := 40 * (n + 1) * (cylLen + sphLen + nG + 1)
  outReg := nV + nE + nG + outCap
  bLoad := hp + 8 + outReg
  bPeel := bLoad + 6 * sphLen + 6
  bSets := bPeel + 17 * sphLen + 3
  szSets := 4 * nV + 4 * nE + 2 * sphLen + 5 + 32 * (nV + nE + sphLen + 1)
  bRay := bSets + szSets
  szRay := (3 * n - m) * nE + 32 * (sphLen + nE + 1)
  bMaps := bRay + szRay
  t1 := stage1P(n, m, sphP, sphLen, bLoad, bPeel)
  t2 := stage2P(n, m, o, nV, nE, cylP, sphP, sphLen, regVP, regEP, coreVP, coreEP, z2P, sideP,
    bPeel, bSets, hp)
  t3 := stage3P(n, m, nV, nE, nG, cylP, sphP, sphLen, gapP, cutP, bSets, bRay, hp)
  t4 := stage4P(m, nV, nE, sphP, sphLen, bLoad, bPeel, bSets, bMaps)
  cur1 := stage5P(n, m, rev, nV, nE, nG, cylP, sphP, sphLen, bLoad, bPeel, bSets, bMaps, hp)
  outLen := stage6P(n, m, nV, nE, nG, cylP, sphP, sphLen, gapP, joinP,
    bLoad, bPeel, bSets, bRay, bMaps, hp, cur1)
  setsResP := bSets + 4 * nV + 4 * nE + 2 * sphLen
  vLen := mem[setsResP]
  eLen := mem[setsResP + 1]
  vListP := hp + 8
  eListP := vListP + vLen
  rayEndP := eListP + eLen
  outP := rayEndP + nG
  mem[hp] := outP
  mem[hp + 1] := outLen
  mem[hp + 2] := rayEndP
  mem[hp + 3] := nG
  mem[hp + 4] := vListP
  mem[hp + 5] := vLen
  mem[hp + 6] := eListP
  mem[hp + 7] := eLen
  return outP + outLen
}

end

end MinorDecomp
