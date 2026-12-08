module

public import MinorDecomp.Wall.Lemma131WallSlice
public import MinorDecomp.Wall.Lemma131EdgeMaps
public import MinorDecomp.Wall.Lemma131UnpackCells
public import MinorDecomp.Wall.Lemma131RefineAlgo
public import MinorDecomp.Wall.Lemma131TraceAlgo
public import MinorDecomp.Wall.Lemma131RingsAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Preparation, Unpacking, Refinement, and Boundary-Track Drivers for Lemma 13.1

Composes the verified primitives from `Lemma131WallSlice`, `Lemma131WallRead`, `Lemma131EdgeMaps`,
`Lemma131UnpackMap`, `Lemma131UnpackCells`, `Lemma131RefineAlgo`, and `Lemma131TraceAlgo` into small
descriptor-based sub-drivers (each with at most 4 procedure calls) for the first half of
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `sliceWallHoriz` & `sliceWallVert`: slice the input `H × H` wall CSRs and branch table to the
  top-left `Q × Q` subwall `W₀ = W.properSubwallAt`.
- `prepCompassEdges`: builds `delEdgeToG`, `compEdgeToG`, and `gToCompEdge`.
- `readCoreFromDesc`: unpacks `WallDesc` and invokes `readCoreEdge` on the top-row edge of layer
  `σ + 7` to locate `i_core`.
- `traceGndFromDesc` & `traceBoundaryTrack`: traces a grounded layer cycle `ell` (`2` or `σ + 5`)
  of `B` via `emitLayerCoords`, `traceFromWallDesc`, `traceGroundedCycle`, and `zeroFour`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. `sliceWallHoriz` & `sliceWallVert`: Top-Left `H × H → Q × Q` Wall Slicing -/

@[expose] public section

/-- Slice `wallHorizVerts`, `wallHorizEdges`, and `wallBranchTable` from `H × H` wall `pSrc5`
(`[oh, vh, ohe, hE, bt]`) into `Q × Q` buffers `pDst5` (`[oh0, vh0, ohe0, hE0, bt0]`). -/
wram_def sliceWallHoriz (sliceGridP sliceBtP : ℕ) (pSrc5, pDst5, H, Q) {
  sCol := H + H - 1; dCol := Q + Q - 1
  s0 := mem[pSrc5 + 0]; s1 := mem[pSrc5 + 1]; d0 := mem[pDst5 + 0]; d1 := mem[pDst5 + 1]
  tmp := sliceGridP(s0, s1, d0, d1, Q, sCol, dCol, 1, 1)
  s2 := mem[pSrc5 + 2]; s3 := mem[pSrc5 + 3]; d2 := mem[pDst5 + 2]; d3 := mem[pDst5 + 3]
  tmp := sliceGridP(s2, s3, d2, d3, Q, sCol, dCol, 1, 1)
  s4 := mem[pSrc5 + 4]; d4 := mem[pDst5 + 4]
  tmp := sliceBtP(s4, d4, H, Q)
  return 0
}

structure SliceHorizInput where
  (gHV gHE : ℕ → List ℕ)
  bt : List ℕ
  (H Q capHV capHE : ℕ)
  (sOH sVH sOHE sHE sBT dOH dVH dOHE dHE dBT : ℕ)

def SliceHorizInput.gHV0 (s : SliceHorizInput) : ℕ → List ℕ :=
  sliceGridFn s.gHV s.Q (2 * s.H - 1) (2 * s.Q - 1) 1 1

def SliceHorizInput.gHE0 (s : SliceHorizInput) : ℕ → List ℕ :=
  sliceGridFn s.gHE s.Q (2 * s.H - 1) (2 * s.Q - 1) 1 1

def sliceWallHorizSpec (w : ℕ) : Spec SliceHorizInput where
  pre := fun s args =>
    let nHS := s.H * (2 * s.H - 1)
    let nHD := s.Q * (2 * s.Q - 1)
    ⨆ (pSrc5 : ℕ) (pDst5 : ℕ),
      ⌜args = [pSrc5, pDst5, s.H, s.Q] ∧
        2 ≤ s.Q ∧ s.Q ≤ s.H ∧ s.bt.length = s.H * (2 * s.H) ∧
        start s.gHV0 nHD ≤ s.capHV ∧ start s.gHE0 nHD ≤ s.capHE ∧
        s.H * (2 * s.H) + 2 * s.H < 2 ^ w ∧
        pSrc5 + 5 < 2 ^ w ∧ pDst5 + 5 < 2 ^ w ∧
        s.sOH + nHS + 1 < 2 ^ w ∧ s.sVH + start s.gHV nHS < 2 ^ w ∧
        s.sOHE + nHS + 1 < 2 ^ w ∧ s.sHE + start s.gHE nHS < 2 ^ w ∧
        s.sBT + s.H * (2 * s.H) < 2 ^ w ∧
        s.dOH + nHD + 1 < 2 ^ w ∧ s.dVH + s.capHV < 2 ^ w ∧
        s.dOHE + nHD + 1 < 2 ^ w ∧ s.dHE + s.capHE < 2 ^ w ∧
        s.dBT + s.Q * (2 * s.Q) < 2 ^ w⌝ *
      Assn.list pSrc5 [s.sOH, s.sVH, s.sOHE, s.sHE, s.sBT] *
      Assn.list pDst5 [s.dOH, s.dVH, s.dOHE, s.dHE, s.dBT] *
      Assn.adj s.sOH s.sVH nHS s.gHV * Assn.adj s.sOHE s.sHE nHS s.gHE * Assn.list s.sBT s.bt *
      Assn.free s.dOH (nHD + 1) * Assn.free s.dVH s.capHV *
      Assn.free s.dOHE (nHD + 1) * Assn.free s.dHE s.capHE * Assn.free s.dBT (s.Q * (2 * s.Q))
  post := fun s args ret =>
    let nHS := s.H * (2 * s.H - 1)
    let nHD := s.Q * (2 * s.Q - 1)
    let mHV := start s.gHV0 nHD
    let mHE := start s.gHE0 nHD
    ⨆ (pSrc5 : ℕ) (pDst5 : ℕ),
      ⌜args = [pSrc5, pDst5, s.H, s.Q] ∧ ret = 0⌝ *
      Assn.list pSrc5 [s.sOH, s.sVH, s.sOHE, s.sHE, s.sBT] *
      Assn.list pDst5 [s.dOH, s.dVH, s.dOHE, s.dHE, s.dBT] *
      Assn.adj s.sOH s.sVH nHS s.gHV * Assn.adj s.sOHE s.sHE nHS s.gHE * Assn.list s.sBT s.bt *
      Assn.adj s.dOH s.dVH nHD s.gHV0 * Assn.free (s.dVH + mHV) (s.capHV - mHV) *
      Assn.adj s.dOHE s.dHE nHD s.gHE0 * Assn.free (s.dHE + mHE) (s.capHE - mHE) *
      Assn.list s.dBT (sliceBtList s.bt s.H s.Q)

def sliceWallHorizCost (s : SliceHorizInput) : ℕ :=
  sliceGridCsrCost s.Q (2 * s.Q - 1) (start s.gHV0 (s.Q * (2 * s.Q - 1))) +
  sliceGridCsrCost s.Q (2 * s.Q - 1) (start s.gHE0 (s.Q * (2 * s.Q - 1))) +
  sliceWallBtCost s.Q + 140

/-- Slice `wallVertVerts` and `wallVertEdges` from `H × H` wall `pSrc4` (`[ov, vv, ove, vE]`)
into `Q × Q` buffers `pDst4` (`[ov0, vv0, ove0, vE0]`). -/
wram_def sliceWallVert (sliceGridP : ℕ) (pSrc4, pDst4, H, Q) {
  sCol := H + H; dCol := Q + Q; rows := Q - 1
  s0 := mem[pSrc4 + 0]; s1 := mem[pSrc4 + 1]; d0 := mem[pDst4 + 0]; d1 := mem[pDst4 + 1]
  tmp := sliceGridP(s0, s1, d0, d1, rows, sCol, dCol, 0, 0)
  s2 := mem[pSrc4 + 2]; s3 := mem[pSrc4 + 3]; d2 := mem[pDst4 + 2]; d3 := mem[pDst4 + 3]
  tmp := sliceGridP(s2, s3, d2, d3, rows, sCol, dCol, 0, 0)
  return 0
}

structure SliceVertInput where
  (gVV gVE : ℕ → List ℕ)
  (H Q capVV capVE : ℕ)
  (sOV sVV sOVE sVE dOV dVV dOVE dVE : ℕ)

def SliceVertInput.gVV0 (s : SliceVertInput) : ℕ → List ℕ :=
  sliceGridFn s.gVV (s.Q - 1) (2 * s.H) (2 * s.Q) 0 0

def SliceVertInput.gVE0 (s : SliceVertInput) : ℕ → List ℕ :=
  sliceGridFn s.gVE (s.Q - 1) (2 * s.H) (2 * s.Q) 0 0

def sliceWallVertSpec (w : ℕ) : Spec SliceVertInput where
  pre := fun s args =>
    let nVS := (s.H - 1) * (2 * s.H)
    let nVD := (s.Q - 1) * (2 * s.Q)
    ⨆ (pSrc4 : ℕ) (pDst4 : ℕ),
      ⌜args = [pSrc4, pDst4, s.H, s.Q] ∧
        2 ≤ s.Q ∧ s.Q ≤ s.H ∧
        start s.gVV0 nVD ≤ s.capVV ∧ start s.gVE0 nVD ≤ s.capVE ∧
        s.H * (2 * s.H) + 2 * s.H < 2 ^ w ∧
        pSrc4 + 4 < 2 ^ w ∧ pDst4 + 4 < 2 ^ w ∧
        s.sOV + nVS + 1 < 2 ^ w ∧ s.sVV + start s.gVV nVS < 2 ^ w ∧
        s.sOVE + nVS + 1 < 2 ^ w ∧ s.sVE + start s.gVE nVS < 2 ^ w ∧
        s.dOV + nVD + 1 < 2 ^ w ∧ s.dVV + s.capVV < 2 ^ w ∧
        s.dOVE + nVD + 1 < 2 ^ w ∧ s.dVE + s.capVE < 2 ^ w⌝ *
      Assn.list pSrc4 [s.sOV, s.sVV, s.sOVE, s.sVE] *
      Assn.list pDst4 [s.dOV, s.dVV, s.dOVE, s.dVE] *
      Assn.adj s.sOV s.sVV nVS s.gVV * Assn.adj s.sOVE s.sVE nVS s.gVE *
      Assn.free s.dOV (nVD + 1) * Assn.free s.dVV s.capVV *
      Assn.free s.dOVE (nVD + 1) * Assn.free s.dVE s.capVE
  post := fun s args ret =>
    let nVS := (s.H - 1) * (2 * s.H)
    let nVD := (s.Q - 1) * (2 * s.Q)
    let mVV := start s.gVV0 nVD
    let mVE := start s.gVE0 nVD
    ⨆ (pSrc4 : ℕ) (pDst4 : ℕ),
      ⌜args = [pSrc4, pDst4, s.H, s.Q] ∧ ret = 0⌝ *
      Assn.list pSrc4 [s.sOV, s.sVV, s.sOVE, s.sVE] *
      Assn.list pDst4 [s.dOV, s.dVV, s.dOVE, s.dVE] *
      Assn.adj s.sOV s.sVV nVS s.gVV * Assn.adj s.sOVE s.sVE nVS s.gVE *
      Assn.adj s.dOV s.dVV nVD s.gVV0 * Assn.free (s.dVV + mVV) (s.capVV - mVV) *
      Assn.adj s.dOVE s.dVE nVD s.gVE0 * Assn.free (s.dVE + mVE) (s.capVE - mVE)

def sliceWallVertCost (s : SliceVertInput) : ℕ :=
  sliceGridCsrCost (s.Q - 1) (2 * s.Q) (start s.gVV0 ((s.Q - 1) * (2 * s.Q))) +
  sliceGridCsrCost (s.Q - 1) (2 * s.Q) (start s.gVE0 ((s.Q - 1) * (2 * s.Q))) + 120

end

public theorem sliceWallHoriz_meets {w : ℕ} {p : Program} {f sliceGridP sliceBtP : ℕ}
    (hp : p.procs[f]? = some (sliceWallHoriz sliceGridP sliceBtP))
    (hSG : Meets w p sliceGridP ((sliceGridCsrSpec w).withCost fun x _ =>
      sliceGridCsrCost x.2.2.1 x.2.2.2.2.1
        (start (sliceGridFn x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)
          (x.2.2.1 * x.2.2.2.2.1))))
    (hSB : Meets w p sliceBtP ((sliceWallBtSpec w).withCost fun x _ => sliceWallBtCost x.2.2)) :
    Meets w p f ((sliceWallHorizSpec w).withCost fun s _ => sliceWallHorizCost s) := by
  sep_enter s with hQ2 hQH hbtL hcHV hcHE hHfit hpS hpD hs0 hs1 hs2 hs3 hs4 hd0 hd1 hd2 hd3 hd4
  rcases s with ⟨gHV, gHE, bt, H, Q, capHV, capHE, sOH, sVH, sOHE, sHE, sBT, dOH, dVH, dOHE, dHE, dBT⟩
  dsimp only [sliceWallHorizCost] at *
  have hle1 : Q * (2 * H - 1) ≤ H * (2 * H - 1) := Nat.mul_le_mul_right _ hQH
  have hfit1 : Q * (2 * H - 1) + (2 * H - 1) < 2 ^ w := by
    have : Q * (2 * H - 1) ≤ H * (2 * H) :=
      le_trans hle1 (Nat.mul_le_mul_left H (by wr_omega))
    wr_omega
  have h2H : H + H - 1 = 2 * H - 1 := by wr_omega
  have h2Q : Q + Q - 1 = 2 * Q - 1 := by wr_omega
  sep_step; (try subst sCol); rw [h2H]
  sep_step; (try subst dCol); rw [h2Q]
  sep_step; try subst s0; sep_step; try subst s1; sep_step; try subst d0; sep_step; try subst d1
  -- unfold capacity bounds for sliceGridCsr calls
  have hcHV' : start (sliceGridFn gHV Q (2 * H - 1) (2 * Q - 1) 1 1) (Q * (2 * Q - 1)) ≤ capHV := hcHV
  have hcHE' : start (sliceGridFn gHE Q (2 * H - 1) (2 * Q - 1) 1 1) (Q * (2 * Q - 1)) ≤ capHE := hcHE
  sep_step from (gHV, H * (2 * H - 1), Q, 2 * H - 1, 2 * Q - 1, 1, 1, capHV)
  sep_step; try subst s2; sep_step; try subst s3; sep_step; try subst d2; sep_step; try subst d3
  sep_step from (gHE, H * (2 * H - 1), Q, 2 * H - 1, 2 * Q - 1, 1, 1, capHE)
  sep_step; try subst s4; sep_step; try subst d4
  sep_step from (bt, H, Q)
  have hhv : sliceGridFn gHV Q (2 * H - 1) (2 * Q - 1) 1 1 =
      (SliceHorizInput.mk gHV gHE bt H Q capHV capHE sOH sVH sOHE sHE sBT dOH dVH dOHE dHE dBT).gHV0 := rfl
  have hhe : sliceGridFn gHE Q (2 * H - 1) (2 * Q - 1) 1 1 =
      (SliceHorizInput.mk gHV gHE bt H Q capHV capHE sOH sVH sOHE sHE sBT dOH dVH dOHE dHE dBT).gHE0 := rfl
  rw [hhv, hhe]
  sep_step

public theorem sliceWallVert_meets {w : ℕ} {p : Program} {f sliceGridP : ℕ}
    (hp : p.procs[f]? = some (sliceWallVert sliceGridP))
    (hSG : Meets w p sliceGridP ((sliceGridCsrSpec w).withCost fun x _ =>
      sliceGridCsrCost x.2.2.1 x.2.2.2.2.1
        (start (sliceGridFn x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)
          (x.2.2.1 * x.2.2.2.2.1)))) :
    Meets w p f ((sliceWallVertSpec w).withCost fun s _ => sliceWallVertCost s) := by
  sep_enter s with hQ2 hQH hcVV hcVE hHfit hpS hpD hs0 hs1 hs2 hs3 hd0 hd1 hd2 hd3
  rcases s with ⟨gVV, gVE, H, Q, capVV, capVE, sOV, sVV, sOVE, sVE, dOV, dVV, dOVE, dVE⟩
  dsimp only [sliceWallVertCost] at *
  have hle1 : (Q - 1) * (2 * H) ≤ (H - 1) * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
  have hfit1 : (Q - 1) * (2 * H) + 2 * H < 2 ^ w := by
    have : (Q - 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  sep_step; rw [show H + H = 2 * H by wr_omega]
  sep_step; rw [show Q + Q = 2 * Q by wr_omega]
  sep_step
  sep_step; try subst s0; sep_step; try subst s1; sep_step; try subst d0; sep_step; try subst d1
  -- unfold capacity bounds for sliceGridCsr calls
  have hcVV' : start (sliceGridFn gVV (Q - 1) (2 * H) (2 * Q) 0 0) ((Q - 1) * (2 * Q)) ≤ capVV := hcVV
  have hcVE' : start (sliceGridFn gVE (Q - 1) (2 * H) (2 * Q) 0 0) ((Q - 1) * (2 * Q)) ≤ capVE := hcVE
  sep_step from (gVV, (H - 1) * (2 * H), Q - 1, 2 * H, 2 * Q, 0, 0, capVV)
  sep_step; try subst s2; sep_step; try subst s3; sep_step; try subst d2; sep_step; try subst d3
  sep_step from (gVE, (H - 1) * (2 * H), Q - 1, 2 * H, 2 * Q, 0, 0, capVE)
  have hvv : sliceGridFn gVV (Q - 1) (2 * H) (2 * Q) 0 0 =
      (SliceVertInput.mk gVV gVE H Q capVV capVE sOV sVV sOVE sVE dOV dVV dOVE dVE).gVV0 := rfl
  have hve : sliceGridFn gVE (Q - 1) (2 * H) (2 * Q) 0 0 =
      (SliceVertInput.mk gVV gVE H Q capVV capVE sOV sVV sOVE sVE dOV dVV dOVE dVE).gVE0 := rfl
  rw [hvv, hve]
  sep_step

/-! ## 2. `prepCompassEdges` and `readCoreFromDesc` -/

@[expose] public section

/-- Compute `delEdgeToG`, `compEdgeToG`, and `gToCompEdge`, returning `(delEdgeToG G Z).length`. -/
wram_def prepCompassEdges (delEdgeP compEdgeP : ℕ)
    (pG, pMz, pDel, pOE, oeLen, pCTG, pGTC) {
  dLen := delEdgeP(pG, pMz, pDel)
  tmp := compEdgeP(pOE, oeLen, pDel, pCTG, pGTC)
  return dLen
}

structure PrepEdgesInput where
  G : Graph
  Z : Finset ℕ
  (mz origE : List ℕ)

def prepCompassEdgesSpec (w : ℕ) : Spec PrepEdgesInput where
  pre := fun s args =>
    let delToG := delEdgeToG s.G s.Z
    ⨆ (pG : ℕ) (pMz : ℕ) (pDel : ℕ) (pOE : ℕ) (pCTG : ℕ) (pGTC : ℕ),
      ⌜args = [pG, pMz, pDel, pOE, s.origE.length, pCTG, pGTC] ∧
        s.G.IsValid ∧ s.mz.length = s.G.n ∧
        (∀ v < s.G.n, s.mz.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
        (∀ j < s.origE.length, s.origE.getD j 0 < delToG.length) ∧
        (∀ j < s.origE.length, delToG.getD (s.origE.getD j 0) 0 < s.G.m) ∧
        pG + s.G.encode.length < 2 ^ w ∧ pMz + s.G.n < 2 ^ w ∧ pDel + s.G.m < 2 ^ w ∧
        pOE + s.origE.length < 2 ^ w ∧ pCTG + s.origE.length < 2 ^ w ∧ pGTC + s.G.m < 2 ^ w⌝ *
      Assn.list pG s.G.encode * Assn.list pMz s.mz * Assn.free pDel s.G.m *
      Assn.list pOE s.origE * Assn.free pCTG s.origE.length * Assn.free pGTC s.G.m
  post := fun s args ret =>
    let delToG := delEdgeToG s.G s.Z
    let ctg := s.origE.map fun d => delToG.getD d 0
    let gtc := invEdgeTable s.G.m s.origE delToG s.origE.length
    ⨆ (pG : ℕ) (pMz : ℕ) (pDel : ℕ) (pOE : ℕ) (pCTG : ℕ) (pGTC : ℕ),
      ⌜args = [pG, pMz, pDel, pOE, s.origE.length, pCTG, pGTC] ∧ ret = delToG.length⌝ *
      Assn.list pG s.G.encode * Assn.list pMz s.mz *
      Assn.list pDel delToG * Assn.free (pDel + delToG.length) (s.G.m - delToG.length) *
      Assn.list pOE s.origE * Assn.list pCTG ctg * Assn.list pGTC gtc

def prepCompassEdgesCost (mG oeLen : ℕ) : ℕ :=
  buildDelEdgeToGCost mG + buildCompEdgeMapsCost oeLen + 50

/-- Unpack `wDesc` and call `readCoreEdge` on the top-row edge of layer `sigma + 7` to locate `i_core`. -/
wram_def readCoreFromDesc (readCoreP : ℕ) (wDesc, sigma, pGTC, pEC) {
  oh := mem[wDesc + 0]; vh := mem[wDesc + 1]
  ohe := mem[wDesc + 2]; hE := mem[wDesc + 3]
  bt := mem[wDesc + 8]; Q := mem[wDesc + 9]
  rInt := mem[wDesc + 10]; jInt := mem[wDesc + 11]
  ell := sigma + 7
  colOff := ell + ell + ell % 2
  res := readCoreP(oh, vh, ohe, hE, bt, Q, rInt + ell, jInt + colOff, pGTC, pEC)
  return res
}

structure ReadCoreDescInput where
  pWD : ℕ
  d : WallDesc
  sigma : ℕ
  (gToComp eToCell : List ℕ)

def readCoreEdgeIdx (d : WallDesc) (sigma : ℕ) : ℕ :=
  let ell := sigma + 7
  (d.rInt + ell) * (2 * d.Q - 1) + (d.jInt + (2 * ell + ell % 2))

def readCoreCellVal (d : WallDesc) (sigma : ℕ) (gToComp eToCell : List ℕ) : ℕ :=
  let ell := sigma + 7
  let row := d.rInt + ell
  let col := d.jInt + (2 * ell + ell % 2)
  let eIdx := row * (2 * d.Q - 1) + col
  let startV := d.bt.getD (row * (2 * d.Q) + col) 0
  let eComp := (orientSegE (d.gHV eIdx) (d.gHE eIdx) gToComp startV).headD 0
  eToCell.getD eComp 0

def readCoreFromDescSpec (w : ℕ) : Spec ReadCoreDescInput where
  pre := fun s args =>
    let ell := s.sigma + 7
    let row := s.d.rInt + ell
    let col := s.d.jInt + (2 * ell + ell % 2)
    let eIdx := row * (2 * s.d.Q - 1) + col
    ⨆ (pGTC : ℕ) (pEC : ℕ),
      ⌜args = [s.pWD, s.sigma, pGTC, pEC] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        row < s.d.Q ∧ col < 2 * s.d.Q - 1 ∧
        0 < (s.d.gHE eIdx).length ∧
        (s.d.gHV eIdx).length = (s.d.gHE eIdx).length + 1 ∧
        (∀ e ∈ s.d.gHE eIdx, e < s.gToComp.length ∧ s.gToComp.getD e 0 < s.eToCell.length) ∧
        pGTC + s.gToComp.length < 2 ^ w ∧ pEC + s.eToCell.length < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pGTC s.gToComp * Assn.list pEC s.eToCell
  post := fun s args ret =>
    ⨆ (pGTC : ℕ) (pEC : ℕ),
      ⌜args = [s.pWD, s.sigma, pGTC, pEC] ∧
        ret = readCoreCellVal s.d s.sigma s.gToComp s.eToCell⌝ *
      s.d.assn s.pWD * Assn.list pGTC s.gToComp * Assn.list pEC s.eToCell

def readCoreFromDescCost : ℕ := 260

end

public theorem prepCompassEdges_meets {w : ℕ} {p : Program} {f delEdgeP compEdgeP : ℕ}
    (hp : p.procs[f]? = some (prepCompassEdges delEdgeP compEdgeP))
    (hDel : Meets w p delEdgeP ((buildDelEdgeToGSpec w).withCost fun x _ => buildDelEdgeToGCost x.1.m))
    (hComp : Meets w p compEdgeP ((buildCompEdgeMapsSpec w).withCost fun x _ => buildCompEdgeMapsCost x.1.length)) :
    Meets w p f ((prepCompassEdgesSpec w).withCost fun s _ => prepCompassEdgesCost s.G.m s.origE.length) := by
  sep_enter s with hG hmzL hmz hoeD hoeM hpG hpMz hpDel hpOE hpCTG hpGTC
  rcases s with ⟨G, Z, mz, origE⟩
  dsimp only [prepCompassEdgesCost] at *
  have hdel_le : (delEdgeToG G Z).length ≤ G.m := by
    simpa [delEdgeToG] using List.length_filter_le _ (List.range G.m)
  sep_step from (G, Z, mz, G.m)
  try subst dLen
  sep_step from (origE, delEdgeToG G Z, G.m)
  sep_step

public theorem readCoreFromDesc_meets {w : ℕ} {p : Program} {f readCoreP : ℕ}
    (hp : p.procs[f]? = some (readCoreFromDesc readCoreP))
    (hRC : Meets w p readCoreP ((readCoreEdgeSpec w).withCost fun _ _ => 120)) :
    Meets w p f ((readCoreFromDescSpec w).withCost fun _ _ => readCoreFromDescCost) := by
  sep_enter s with hFits hpWD hrow hcol hpos hlen heMem hpGTC hpEC
  rcases s with ⟨pWD, d, sigma, gToComp, eToCell⟩
  rcases d with ⟨pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h, gHV, gHE, gVV, gVE, bt⟩
  rcases hFits with ⟨hQ2, hbtl, hhfit, hpOH, hpVH, hpOHE, hpHE, hpOV, hpVV, hpOVE, hpVE, hpBT⟩
  dsimp only [readCoreFromDescCost] at *
  let d0 : WallDesc := ⟨pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h, gHV, gHE, gVV, gVE, bt⟩
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2; wr_omega
  have hunp : d0.assn pWD =
      Assn.list pWD [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h] *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV * Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV * Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt := by
    simp only [d0, WallDesc.assn, WallDesc.words, wallReadAssn, mul_assoc]
  sep_apply hunp
  sep_step; try subst oh; sep_step; try subst vh
  sep_step; try subst ohe; sep_step; try subst hE
  sep_step; try subst bt_1; sep_step; try subst Q_1
  sep_step; try subst rInt_1; sep_step; try subst jInt_1
  sep_step
  sep_step; (try subst colOff)
  rw [show (sigma + 7) + (sigma + 7) + (sigma + 7) % 2 = 2 * (sigma + 7) + (sigma + 7) % 2 by wr_omega]
  sep_step from (gHV, gHE, bt, Q, rInt + (sigma + 7), jInt + (2 * (sigma + 7) + (sigma + 7) % 2), gToComp, eToCell)
  try subst res
  sep_apply hunp.symm
  dsimp only [d0]
  sep_step

/-! ## 3. `traceGndFromDesc` and `traceBoundaryTrack` -/

@[expose] public section

/-- Unpack the 6-word traced-map descriptor `pTD = [pIsN, pEC, pPO, pF, pBase, pLab]` and invoke
`traceGroundedCycle`, returning `ps.length`. -/
wram_def traceGndFromDesc (traceGndP : ℕ) (pCV, pCE, len, pTD, pPos, pOut) {
  pIsN := mem[pTD + 0]; pEC := mem[pTD + 1]; pPO := mem[pTD + 2]
  pF := mem[pTD + 3]; pBase := mem[pTD + 4]; pLab := mem[pTD + 5]
  res := traceGndP(pCV, pCE, len, pIsN, pEC, pPO, pF, pBase, pLab, pPos, pOut)
  return res
}

structure TracedMapDesc where
  M_fin : NodeMap
  cells : List Cell
  base : ℕ → ℕ
  (isNode eToC : List ℕ)
  (pIsN pEC pPO pF pBase pLab : ℕ)

def TracedMapDesc.words (td : TracedMapDesc) : List ℕ :=
  [td.pIsN, td.pEC, td.pPO, td.pF, td.pBase, td.pLab]

def TracedMapDesc.Fits (w : ℕ) (td : TracedMapDesc) : Prop :=
  let nC := td.cells.length
  td.pIsN + td.isNode.length < 2 ^ w ∧ td.pEC + td.eToC.length < 2 ^ w ∧
  td.pPO + nC + 1 < 2 ^ w ∧ td.pF + nC < 2 ^ w ∧
  td.pBase + nC < 2 ^ w ∧ td.pLab + td.M_fin.F < 2 ^ w

def TracedMapDesc.assn (td : TracedMapDesc) (pTD : ℕ) : Assn :=
  let nC := td.cells.length
  let fP := fun k => (td.cells.getD k emptyCell).ports
  Assn.list pTD td.words *
  Assn.list td.pIsN td.isNode * Assn.list td.pEC td.eToC *
  Assn.list td.pPO (offsets nC fP) * Assn.list td.pF (td.cells.map Cell.face) *
  Assn.list td.pBase ((List.range nC).map td.base) *
  Assn.list td.pLab (nodeMapLabTable td.M_fin)

structure TraceGndDescInput where
  pTD : ℕ
  td : TracedMapDesc
  (cV cE : List ℕ)

def traceGndFromDescSpec (w : ℕ) : Spec TraceGndDescInput where
  pre := fun s args =>
    let nC := s.td.cells.length
    ⨆ (pCV : ℕ) (pCE : ℕ) (pPos : ℕ) (pOut : ℕ),
      ⌜args = [pCV, pCE, s.cV.length, s.pTD, pPos, pOut] ∧
        s.td.Fits w ∧ s.pTD + 6 < 2 ^ w ∧
        s.cV.length = s.cE.length ∧
        (∀ v ∈ s.cV, v < s.td.isNode.length) ∧
        (∀ e ∈ s.cE, e < s.td.eToC.length ∧ s.td.eToC.getD e 0 < nC ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
            s.td.base (s.td.eToC.getD e 0) + 4 ≤ s.td.M_fin.F) ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
            s.td.base (s.td.eToC.getD e 0) + 12 ≤ s.td.M_fin.F)) ∧
        pCV + s.cV.length < 2 ^ w ∧ pCE + s.cE.length < 2 ^ w ∧
        pPos + s.cV.length < 2 ^ w ∧ pOut + s.cV.length < 2 ^ w⌝ *
      s.td.assn s.pTD * Assn.list pCV s.cV * Assn.list pCE s.cE *
      Assn.free pPos s.cV.length * Assn.free pOut s.cV.length
  post := fun s args ret =>
    let ps := nodePositionsNat s.td.isNode s.cV s.cV.length
    let gamma := traceGroundedList s.td.M_fin s.td.cells s.td.base s.td.eToC s.cV s.cE ps
    ⨆ (pCV : ℕ) (pCE : ℕ) (pPos : ℕ) (pOut : ℕ),
      ⌜args = [pCV, pCE, s.cV.length, s.pTD, pPos, pOut] ∧ ret = ps.length⌝ *
      s.td.assn s.pTD * Assn.list pCV s.cV * Assn.list pCE s.cE *
      Assn.list pPos ps * Assn.free (pPos + ps.length) (s.cV.length - ps.length) *
      Assn.list pOut gamma * Assn.free (pOut + ps.length) (s.cV.length - ps.length)

def traceGndFromDescCost (len : ℕ) : ℕ := traceGroundedCycleCost len + 90

/-- Trace layer `ell` of `wDesc` into its grounded flag-cycle `pTrOut` via `emitLayerCoords`,
`traceFromWallDesc`, `traceGndFromDesc`, and `zeroFour`, returning `trLen`. -/
wram_def traceBoundaryTrack (emitCoordsP traceDescP traceGndDescP zeroFourP : ℕ)
    (wDesc, ell, pGTC, pTD, pScr4, pPos, pTrOut) {
  h := mem[wDesc + 12]
  pCR := mem[pScr4 + 0]; pCC := mem[pScr4 + 1]
  pDV := mem[pScr4 + 2]; pDE := mem[pScr4 + 3]
  cLen := emitCoordsP(h, ell, pCR, pCC)
  cycLen := traceDescP(wDesc, pCR, pCC, cLen, pGTC, pDV, pDE)
  trLen := traceGndDescP(pDV, pDE, cycLen, pTD, pPos, pTrOut)
  tmp := zeroFourP(pCR, cLen, pCC, cLen, pDV, cycLen, pDE, cycLen)
  return trLen
}

structure TraceBoundaryInput where
  pWD : ℕ
  d : WallDesc
  ell : ℕ
  gToComp : List ℕ
  pTD : ℕ
  td : TracedMapDesc
  (pCR pCC pDV pDE capC capV : ℕ)

/-- Irreducible node-position list of layer `ell` in `td`. -/
irreducible_def layerTrackPos (d : WallDesc) (td : TracedMapDesc) (ell : ℕ) : List ℕ :=
  let rawV := layerRawVs d ell
  nodePositionsNat td.isNode rawV rawV.length

/-- Irreducible grounded flag-trace list of layer `ell` in `td`. -/
irreducible_def layerTrackFlags (d : WallDesc) (gToComp : List ℕ) (td : TracedMapDesc) (ell : ℕ) : List ℕ :=
  traceGroundedList td.M_fin td.cells td.base td.eToC (layerRawVs d ell) (layerRawEs d gToComp ell)
    (layerTrackPos d td ell)

def traceBoundaryTrackSpec (w : ℕ) : Spec TraceBoundaryInput where
  pre := fun s args =>
    let cs := layerCoords s.d.h s.ell
    let rawV := layerRawVs s.d s.ell
    let rawE := layerRawEs s.d s.gToComp s.ell
    let nC := s.td.cells.length
    ⨆ (pGTC : ℕ) (pScr4 : ℕ) (pPos : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.ell, pGTC, s.pTD, pScr4, pPos, pOut] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        s.td.Fits w ∧ s.pTD + 6 < 2 ^ w ∧
        2 * s.ell + 2 < s.d.h ∧ 8 * s.d.h ≤ s.capC ∧
        WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.gToComp s.d.Q s.d.rInt s.d.jInt
          (cs.map Prod.fst) (cs.map Prod.snd) ∧
        rawE.length ≤ s.capV ∧
        (∀ v ∈ rawV, v < s.td.isNode.length) ∧
        (∀ e ∈ rawE, e < s.td.eToC.length ∧ s.td.eToC.getD e 0 < nC ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
            s.td.base (s.td.eToC.getD e 0) + 4 ≤ s.td.M_fin.F) ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
            s.td.base (s.td.eToC.getD e 0) + 12 ≤ s.td.M_fin.F)) ∧
        pGTC + s.gToComp.length < 2 ^ w ∧ pScr4 + 4 < 2 ^ w ∧
        s.pCR + s.capC < 2 ^ w ∧ s.pCC + s.capC < 2 ^ w ∧
        s.pDV + s.capV < 2 ^ w ∧ s.pDE + s.capV < 2 ^ w ∧
        pPos + s.capV < 2 ^ w ∧ pOut + s.capV < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pGTC s.gToComp * s.td.assn s.pTD *
      Assn.list pScr4 [s.pCR, s.pCC, s.pDV, s.pDE] *
      Assn.free s.pCR s.capC * Assn.free s.pCC s.capC *
      Assn.free s.pDV s.capV * Assn.free s.pDE s.capV *
      Assn.free pPos s.capV * Assn.free pOut s.capV
  post := fun s args ret =>
    let ps := layerTrackPos s.d s.td s.ell
    let gamma := layerTrackFlags s.d s.gToComp s.td s.ell
    ⨆ (pGTC : ℕ) (pScr4 : ℕ) (pPos : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.ell, pGTC, s.pTD, pScr4, pPos, pOut] ∧ ret = ps.length⌝ *
      s.d.assn s.pWD * Assn.list pGTC s.gToComp * s.td.assn s.pTD *
      Assn.list pScr4 [s.pCR, s.pCC, s.pDV, s.pDE] *
      Assn.free s.pCR s.capC * Assn.free s.pCC s.capC *
      Assn.free s.pDV s.capV * Assn.free s.pDE s.capV *
      Assn.block pPos s.capV *
      Assn.list pOut gamma * Assn.free (pOut + ps.length) (s.capV - ps.length)

def traceBoundaryTrackCost (h cycLen : ℕ) : ℕ :=
  emitLayerCoordsCost h + traceFromWallDescCost (8 * h) cycLen +
  traceGndFromDescCost cycLen + zeroFourCost (8 * h) (8 * h) cycLen cycLen + 140

end

public theorem traceGndFromDesc_meets {w : ℕ} {p : Program} {f traceGndP : ℕ}
    (hp : p.procs[f]? = some (traceGndFromDesc traceGndP))
    (hTG : Meets w p traceGndP ((traceGroundedCycleSpec w).withCost fun s _ =>
      traceGroundedCycleCost s.cV.length)) :
    Meets w p f ((traceGndFromDescSpec w).withCost fun s _ => traceGndFromDescCost s.cV.length) := by
  sep_enter s with hFits hpTD hlen hvLt heLt hpCV hpCE hpPos hpOut
  rcases s with ⟨pTD, td, cV, cE⟩
  rcases td with ⟨M_fin, cells, base, isNode, eToC, pIsN, pEC, pPO, pF, pBase, pLab⟩
  rcases hFits with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only [traceGndFromDescCost] at *
  let td0 : TracedMapDesc := ⟨M_fin, cells, base, isNode, eToC, pIsN, pEC, pPO, pF, pBase, pLab⟩
  have hunp : td0.assn pTD =
      Assn.list pTD [pIsN, pEC, pPO, pF, pBase, pLab] *
      Assn.list pIsN isNode * Assn.list pEC eToC *
      Assn.list pPO (offsets cells.length fun k => (cells.getD k emptyCell).ports) *
      Assn.list pF (cells.map Cell.face) * Assn.list pBase ((List.range cells.length).map base) *
      Assn.list pLab (nodeMapLabTable M_fin) := by
    simp only [td0, TracedMapDesc.assn, TracedMapDesc.words, mul_assoc]
  sep_apply hunp
  sep_step; try subst pIsN_1; sep_step; try subst pEC_1; sep_step; try subst pPO_1
  sep_step; try subst pF_1; sep_step; try subst pBase_1; sep_step; try subst pLab_1
  have he1 : ∀ e ∈ cE, e < eToC.length := fun e he => (heLt e he).1
  have he2 : ∀ e ∈ cE, eToC.getD e 0 < cells.length := fun e he => (heLt e he).2.1
  have hbase : ∀ e ∈ cE, let i := eToC.getD e 0
      ((cells[i]?.map (fun c => c.ports.length)).getD 0 = 2 → base i + 4 ≤ M_fin.F) ∧
      ((cells[i]?.map (fun c => c.ports.length)).getD 0 = 3 → base i + 12 ≤ M_fin.F) :=
    fun e he => (heLt e he).2.2
  sep_step from (⟨M_fin, cells, base, isNode, eToC, cV, cE⟩ : TraceCycleInput)
  try subst res
  sep_apply hunp.symm
  dsimp only [td0]
  sep_step

public theorem traceBoundaryTrack_meets {w : ℕ} {p : Program}
    {f emitCoordsP traceDescP traceGndDescP zeroFourP : ℕ}
    (hp : p.procs[f]? = some (traceBoundaryTrack emitCoordsP traceDescP traceGndDescP zeroFourP))
    (hEC : Meets w p emitCoordsP ((emitLayerCoordsSpec w).withCost fun x _ => emitLayerCoordsCost x.1))
    (hTr : Meets w p traceDescP ((traceFromWallDescSpec w).withCost fun s _ =>
      traceFromWallDescCost s.cR.length
        (wallCoordCycleE s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt s.eMap s.d.Q s.d.rInt s.d.jInt
          s.cR s.cC s.cR.length).length))
    (hTG : Meets w p traceGndDescP ((traceGndFromDescSpec w).withCost fun s _ =>
      traceGndFromDescCost s.cV.length))
    (hZ4 : Meets w p zeroFourP ((zeroFourSpec w).withCost fun x _ =>
      zeroFourCost x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1)) :
    Meets w p f ((traceBoundaryTrackSpec w).withCost fun s _ =>
      traceBoundaryTrackCost s.d.h (layerRawEs s.d s.gToComp s.ell).length) := by
  sep_enter s with hFits hpWD htdFits hpTD hll hcapC hVal hcapV hvOk heOk hpGTC hpS4 hpCR hpCC hpDV hpDE hpPos hpOut
  rcases s with ⟨pWD, d, ell, gToComp, pTD, td, pCR, pCC, pDV, pDE, capC, capV⟩
  dsimp only [traceBoundaryTrackCost] at *
  have hhfit : 4 * d.h + 4 < 2 ^ w := hFits.2.2.1
  have hcs_def : elemWallLayerCoords d.h ell = layerCoords d.h ell := (layerCoords_def d.h ell).symm
  have hcs_len : (layerCoords d.h ell).length = 8 * (d.h - 1 - 2 * ell) - 2 := by
    rw [layerCoords_def]; exact elemWallLayerCoords_length hll
  have hcs_le : (layerCoords d.h ell).length ≤ capC := by wr_omega
  have hcs_l : ((layerCoords d.h ell).map Prod.fst).length = (layerCoords d.h ell).length := List.length_map ..
  have hcs_r : ((layerCoords d.h ell).map Prod.snd).length = (layerCoords d.h ell).length := List.length_map ..
  have hvs_eq : wallCoordCycleV d.gHV d.gVV d.bt d.Q d.rInt d.jInt
      ((layerCoords d.h ell).map Prod.fst) ((layerCoords d.h ell).map Prod.snd)
      ((layerCoords d.h ell).map Prod.fst).length = layerRawVs d ell := by rw [layerRawVs_def, hcs_l]
  have hes_eq : wallCoordCycleE d.gHV d.gHE d.gVV d.gVE d.bt gToComp d.Q d.rInt d.jInt
      ((layerCoords d.h ell).map Prod.fst) ((layerCoords d.h ell).map Prod.snd)
      ((layerCoords d.h ell).map Prod.fst).length = layerRawEs d gToComp ell := by rw [layerRawEs_def, hcs_l]
  have hrawV_len : (layerRawVs d ell).length = (layerRawEs d gToComp ell).length := by
    rw [← hvs_eq, ← hes_eq]; exact wallCoordCycleV_length_eq (bt := d.bt) hVal le_rfl
  have hwd_unp : d.assn pWD = Assn.list pWD d.words *
      wallReadAssn d.pOH d.pVH d.pOHE d.pHE d.pOV d.pVV d.pOVE d.pVE d.pBT d.Q d.gHV d.gHE d.gVV d.gVE d.bt := rfl
  have hwd_len : d.words.length = 13 := rfl
  have hwd_12 : d.words[12]'(by wr_omega) = d.h := rfl
  sep_apply hwd_unp
  sep_step; (try subst h); rw [hwd_12]
  sep_apply hwd_unp.symm
  sep_step; try subst pCR_1; sep_step; try subst pCC_1
  sep_step; try subst pDV_1; sep_step; try subst pDE_1
  sep_step from (d.h, ell, capC)
  try subst cLen
  rw [hcs_def]
  have hLfit : ((layerCoords d.h ell).map Prod.fst).length + 1 < 2 ^ w := by rw [hcs_l]; wr_omega
  have hcapV_es : (wallCoordCycleE d.gHV d.gHE d.gVV d.gVE d.bt gToComp d.Q d.rInt d.jInt
      ((layerCoords d.h ell).map Prod.fst) ((layerCoords d.h ell).map Prod.snd)
      ((layerCoords d.h ell).map Prod.fst).length).length ≤ capV := by rw [hes_eq]; exact hcapV
  rw [← hcs_l]
  sep_step from (⟨pWD, d, (layerCoords d.h ell).map Prod.fst, (layerCoords d.h ell).map Prod.snd, gToComp, capV⟩ : TraceDescInput)
  try subst cycLen
  rw [hvs_eq, hes_eq, ← hrawV_len]
  have hspPos : Assn.free pPos capV =
      Assn.free pPos (layerRawVs d ell).length * Assn.free (pPos + (layerRawVs d ell).length) (capV - (layerRawVs d ell).length) := by
    rw [← Assn.free_add', Nat.add_sub_of_le (by wr_omega)]
  have hspOut : Assn.free pOut capV =
      Assn.free pOut (layerRawVs d ell).length * Assn.free (pOut + (layerRawVs d ell).length) (capV - (layerRawVs d ell).length) := by
    rw [← Assn.free_add', Nat.add_sub_of_le (by wr_omega)]
  sep_apply hspPos; sep_apply hspOut
  sep_step from (⟨pTD, td, layerRawVs d ell, layerRawEs d gToComp ell⟩ : TraceGndDescInput)
  try subst trLen
  have hps_def : nodePositionsNat td.isNode (layerRawVs d ell) (layerRawVs d ell).length =
      layerTrackPos d td ell := (layerTrackPos_def d td ell).symm
  have hgam_def : traceGroundedList td.M_fin td.cells td.base td.eToC (layerRawVs d ell)
      (layerRawEs d gToComp ell) (layerTrackPos d td ell) =
      layerTrackFlags d gToComp td ell := (layerTrackFlags_def d gToComp td ell).symm
  rw [hps_def, hgam_def, hrawV_len, hcs_l]
  sep_step from (((layerCoords d.h ell).length, (layerCoords d.h ell).map Prod.fst),
    ((layerCoords d.h ell).length, (layerCoords d.h ell).map Prod.snd),
    ((layerRawEs d gToComp ell).length, layerRawVs d ell),
    ((layerRawEs d gToComp ell).length, layerRawEs d gToComp ell))
  have hps_le : (layerTrackPos d td ell).length ≤ (layerRawEs d gToComp ell).length := by
    rw [layerTrackPos_def, ← hrawV_len]
    simpa [nodePositionsNat] using List.length_filter_le _ (List.range (layerRawVs d ell).length)
  have hjoinCR : Assn.free pCR (layerCoords d.h ell).length * Assn.free (pCR + (layerCoords d.h ell).length) (capC - (layerCoords d.h ell).length) = Assn.free pCR capC := by rw [← Assn.free_add', Nat.add_sub_of_le hcs_le]
  have hjoinCC : Assn.free pCC (layerCoords d.h ell).length * Assn.free (pCC + (layerCoords d.h ell).length) (capC - (layerCoords d.h ell).length) = Assn.free pCC capC := by rw [← Assn.free_add', Nat.add_sub_of_le hcs_le]
  have hjoinDV : Assn.free pDV (layerRawEs d gToComp ell).length * Assn.free (pDV + (layerRawVs d ell).length) (capV - (layerRawVs d ell).length) = Assn.free pDV capV := by rw [hrawV_len, ← Assn.free_add', Nat.add_sub_of_le hcapV]
  have hjoinDE : Assn.free pDE (layerRawEs d gToComp ell).length * Assn.free (pDE + (layerRawEs d gToComp ell).length) (capV - (layerRawEs d gToComp ell).length) = Assn.free pDE capV := by rw [← Assn.free_add', Nat.add_sub_of_le hcapV]
  have hjoinOut : Assn.free (pOut + (layerTrackPos d td ell).length) ((layerRawEs d gToComp ell).length - (layerTrackPos d td ell).length) *
      Assn.free (pOut + (layerRawEs d gToComp ell).length) (capV - (layerRawEs d gToComp ell).length) =
      Assn.free (pOut + (layerTrackPos d td ell).length) (capV - (layerTrackPos d td ell).length) := by
    rw [show pOut + (layerRawEs d gToComp ell).length = pOut + (layerTrackPos d td ell).length +
        ((layerRawEs d gToComp ell).length - (layerTrackPos d td ell).length) by wr_omega, ← Assn.free_add']
    congr 1; wr_omega
  have hblkPos : Assn.list pPos (layerTrackPos d td ell) *
      Assn.free (pPos + (layerTrackPos d td ell).length) ((layerRawEs d gToComp ell).length - (layerTrackPos d td ell).length) *
      Assn.free (pPos + (layerRawEs d gToComp ell).length) (capV - (layerRawEs d gToComp ell).length) ≤
      Assn.block pPos capV := by
    rw [show pPos + (layerRawEs d gToComp ell).length = pPos + (layerTrackPos d td ell).length +
        ((layerRawEs d gToComp ell).length - (layerTrackPos d td ell).length) by wr_omega,
        mul_assoc, ← Assn.free_add',
        show (layerRawEs d gToComp ell).length - (layerTrackPos d td ell).length + (capV - (layerRawEs d gToComp ell).length) =
          capV - (layerTrackPos d td ell).length by wr_omega]
    exact (Assn.list_append pPos (layerTrackPos d td ell) (List.replicate (capV - (layerTrackPos d td ell).length) 0)).symm ▸
      Assn.list_le_block (by simp; wr_omega)
  sep_apply hjoinCR; sep_apply hjoinCC; sep_apply hjoinDV; sep_apply hjoinDE
  sep_apply hjoinOut; sep_apply hblkPos
  sep_step
  · dsimp only [traceFromWallDescCost, traceWallCoordCycleCost, zeroFourCost]
    clear * - hcs_len hll; wr_omega

end MinorDecomp.Wall
