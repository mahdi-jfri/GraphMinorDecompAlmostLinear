module

public import MinorDecomp.Wall.Lemma131Phase1
public import MinorDecomp.Wall.Lemma131RunPhase4C
public import MinorDecomp.Wall.Lemma131OutBridge
import MinorDecomp.Wram.FastArithHook

/-!
# Total Heap-Space and Time-Credit Budget Verification for Lemma 13.1

Proves that the sum of all per-phase heap allocations and time credits across Phases 1–4 of
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) fits inside
`lemma131SpaceNM C_disk p σ n m` and `lemma131TimeNM C_disk p σ n m`, respectively, with explicit
linear headroom.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- Linear output buffer capacity for `R_sph.encode` and `R_work.encode` (`Rsph_encode_length_le`,
`Rwork_encode_length_le`). -/
def l131CapR (rLen n m : ℕ) : ℕ :=
  20 * rLen + 2 * n + 2 * m + 20

/-- Linear output buffer capacity for `S_work.encode`. -/
def l131CapS (n m : ℕ) : ℕ :=
  2 * m + n + 4

/-- Linear output buffer capacity for `encodeCycles C_work` (`encodeCycles_length_le`). -/
def l131CapCwork (σ n : ℕ) : ℕ :=
  2 * σ * n + 2 * σ + 1

/-- Linear output buffer capacity for `Transaction.encode P_work` (`transaction_encode_length_le`).
-/
def l131CapP (σ n : ℕ) : ℕ :=
  2 * σ * n + 3 * σ + 1

/-- Total post-Claim-C.A heap space consumed across Phases 2–4. -/
def l131PostCASpace (n m σ oeLen rLen nC fFin fSph lenE lenW kSph kAnn : ℕ) : ℕ :=
  let h := 6 * σ + 21
  let capR := l131CapR rLen n m
  let capS := l131CapS n m
  let capC := l131CapCwork σ n
  let capP := l131CapP σ n
  (4 + 13 + l131RunPhase2ASpace n m oeLen rLen + l131RunPhase2BSpace nC rLen oeLen) +
  (3 + l131RunPhase3TraceSpace n h + l131RunPhase3Peel1Space n fFin) +
  (4 + l131RunPhase3SphPESpace lenE lenW nC m + l131RunPhase3SphVSpace n + l131RunPhase3SphEmitSpace capR) +
  (4 + l131RunPhase4Peel2Space n fSph + l131RunPhase4PostSpace lenW n kSph nC + l131RunPhase4VertsSpace n) +
  (4 + l131RunPhase4EdgesSpace m kAnn capS + 9 + l131RunPhase4RendSpace capR) +
  l131RunPhase4RingsRadSpace m σ capC capP

/-- Total post-Claim-C.A time credit consumed across Phases 2–4 (including all stage coordinators
and header writers). -/
def l131PostCATime (n m σ zCnt oeLen rLen f0 nC fFin fSph fWork lenE lenW
    kSph totE1 totV1 kAnn totV2 totE2 ceVLen ceELen mW : ℕ) : ℕ :=
  let h := 6 * σ + 21
  let capR := l131CapR rLen n m
  240 + l131RunPhase2ACost zCnt m oeLen f0 + l131RunPhase2BCost rLen nC +
  l131RunPhase3TraceCost h n + l131RunPhase3Peel1Cost fFin lenE +
  l131RunPhase3SphPECost lenE lenW nC m kSph totE1 +
  l131RunPhase3SphVCost lenE fSph kSph totV1 n +
  l131RunPhase3SphEmitCost capR kSph +
  l131RunPhase4Peel2Cost fSph lenW +
  l131RunPhase4PostCost lenW kSph +
  l131RunPhase4VertsCost fWork ceVLen kAnn totV2 n +
  l131RunPhase4EdgesCost ceELen kAnn totE2 m +
  l131RunPhase4SocCost mW lenW +
  l131RunPhase4RendCost capR kAnn +
  l131RunPhase4RingsRadCost m σ h n +
  280 + 260 + 5000

end

public lemma c1_p_choose_two_le_Q2 (p σ : ℕ) :
    p.choose 2 ≤ wallStateHeight p σ * wallStateHeight p σ := by
  have h1 : p.choose 2 ≤ claim13AT p := by unfold claim13AT; wr_omega
  have h2 : claim13AT p ≤ wallStateHeight p σ := by
    have hH := claim13AHeight_sub_one_ge p (6 * σ + 21)
    have hst : 1 ≤ claim13AStep p (6 * σ + 21) := by unfold claim13AStep; wr_omega
    have hmul : claim13AT p * 1 ≤ (claim13AT p + 1) * claim13AStep p (6 * σ + 21) :=
      Nat.mul_le_mul (by wr_omega) hst
    change claim13AT p ≤ claim13AHeight p (6 * σ + 21)
    wr_omega
  exact le_trans (le_trans h1 h2) (Nat.le_mul_self _)

public lemma c1_cell_sum_le_start {nC : ℕ} (idxs : List (Fin nC)) (hnd : idxs.Nodup)
    (f : ℕ → List ℕ) :
    ((idxs.map Fin.val).map fun i => (f i).length).sum ≤ start f nC := by
  have hsum_range : ∀ k, ((List.range k).map fun i => (f i).length).sum = start f k := fun k => by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
          List.sum_singleton, start_succ]
  have hsub : idxs.map Fin.val ⊆ List.range nC := fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact List.mem_range.mpr i.2
  have hnd' : (idxs.map Fin.val).Nodup := hnd.map Fin.val_injective
  rw [← hsum_range nC]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (s := (idxs.map Fin.val).toFinset)
    (t := (List.range nC).toFinset) (f := fun i => (f i).length)
    (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    (fun _ _ _ => Nat.zero_le _)
  rwa [List.sum_toFinset _ hnd', List.sum_toFinset _ List.nodup_range] at h2

public theorem lemma131_totalSpace_le (C_disk p σ n m oeLen rLen nC fFin fSph lenE lenW kSph kAnn : ℕ)
    (_hQ2 : 2 ≤ wallStateHeight p σ)
    (hrB : rLen ≤ flatTestCoreBudgetNM C_disk n m)
    (hoe : oeLen ≤ m)
    (hnC : 4 * nC ≤ rLen)
    (hfFin : fFin ≤ 4 * rLen)
    (hfSph : fSph ≤ 4 * rLen)
    (hlenE : lenE ≤ n) (hlenW : lenW ≤ n)
    (hkSph : kSph ≤ nC) (hkAnn : kAnn ≤ nC) :
    let Q := wallStateHeight p σ
    23 + 20 + 10 + l131SliceSpace Q n m + 2 + 19 + claim13ABudgetNM C_disk p n m +
      l131PostCASpace n m σ oeLen rLen nC fFin fSph lenE lenW kSph kAnn ≤
      lemma131SpaceNM C_disk p σ n m := by
  simp only [l131PostCASpace, lemma131SpaceNM,
    l131CapR, l131CapS, l131CapCwork, l131CapP,
    l131RunPhase2ASpace, l131Phase2PrepSpace,
    l131RunPhase2BSpace, l131Phase2RefineSpace,
    l131RunPhase3TraceSpace, l131Phase3TraceAllocASpace,
    l131RunPhase3Peel1Space, l131RunPhase4Peel2Space, l131PeelBufSpace,
    l131RunPhase3SphPESpace, l131Phase3SphPESpace,
    l131RunPhase3SphVSpace, l131RunPhase3SphEmitSpace,
    l131RunPhase4PostSpace, l131Phase4PostSpace,
    l131RunPhase4VertsSpace,
    l131RunPhase4EdgesSpace, l131Phase4WorkEdgesSpace,
    l131RunPhase4RendSpace,
    l131RunPhase4RingsRadSpace, l131Phase4RadRowsSpace]
  wr_set Q := wallStateHeight p σ
  have hSlice : l131SliceSpace Q n m ≤ 10 * Q * Q + 2 * n + 4 * m + 26 := by
    unfold l131SliceSpace l131SliceHSpace l131SliceVSpace
    have h1 : Q * (2 * Q - 1) ≤ 2 * Q * Q := by
      calc Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left Q (Nat.sub_le _ _)
      _ = 2 * Q * Q := by ring
    have h2 : (Q - 1) * (2 * Q) ≤ 2 * Q * Q := by
      calc (Q - 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 * Q * Q := by ring
    have h3 : Q * (2 * Q) = 2 * Q * Q := by ring
    dsimp only; wr_nlinarith
  wr_nlinarith

public theorem lemma131_totalTime_le (C_disk p σ n m zCnt oeLen rLen f0 nC fFin fSph fWork
    lenE lenW kSph totE1 totV1 kAnn totV2 totE2 ceVLen ceELen mW : ℕ)
    (hz : zCnt ≤ wallStateHeight p σ * wallStateHeight p σ)
    (hrB : rLen ≤ flatTestCoreBudgetNM C_disk n m)
    (hoe : oeLen ≤ m)
    (hf0 : 4 * f0 ≤ rLen)
    (hnC : 4 * nC ≤ rLen)
    (hfFin : fFin ≤ 4 * rLen) (hfSph : fSph ≤ 4 * rLen) (hfWork : fWork ≤ 4 * rLen)
    (hlenE : lenE ≤ n) (hlenW : lenW ≤ n)
    (hkSph : kSph ≤ nC) (hkAnn : kAnn ≤ nC)
    (htotE1 : totE1 ≤ rLen) (htotV1 : totV1 ≤ rLen)
    (htotV2 : totV2 ≤ rLen) (htotE2 : totE2 ≤ rLen)
    (hceV : ceVLen ≤ n) (hceE : ceELen ≤ m) (hmW : mW ≤ m) :
    let Q := wallStateHeight p σ
    l131SliceCost Q n m + (claim13ABudgetNM C_disk p n m + 700) +
      l131PostCATime n m σ zCnt oeLen rLen f0 nC fFin fSph fWork lenE lenW
        kSph totE1 totV1 kAnn totV2 totE2 ceVLen ceELen mW ≤
      lemma131TimeNM C_disk p σ n m := by
  simp only [l131PostCATime, lemma131TimeNM, l131SliceCost, l131CapR,
    l131RunPhase2ACost, markSliceValCost, prepCompassEdgesCost, buildDelEdgeToGCost, buildCompEdgeMapsCost,
      unpackMapTablesCost,
    l131RunPhase2BCost, unpackCellsCost, readCoreFromDescCost, refineOrdCellsCost, refineOneCellCost,
      refineCell3Cost, addMapEdgeCost, writeQuadCost,
    l131RunPhase3TraceCost, l131Phase3TraceTracksCost, traceBoundaryTrackCost, emitLayerCoordsCost,
      traceFromWallDescCost, traceWallCoordCycleCost, traceGndFromDescCost, traceGroundedCycleCost,
      collectNodePositionsCost, traceGroundedStepCost, lookupChordCost, zeroFourCost,
    l131RunPhase3Peel1Cost, l131PeelRunWithFacesCost, peelFromDescCost, peelMapSideCost, peelMapScanCost,
      peelMapBuildCost, markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost,
      collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost,
    l131RunPhase3SphPECost, spherePostPeelCost, mapLookupArrayCost, filterCellsAndFacesCost,
      l131Phase3SphEdgesCost, bucketByOwnerCost, countBucketsCost, prefixSumBucketsCost, scatterBucketsCost,
      collectCenterEdgesCost,
    l131RunPhase3SphVCost, l131Phase3SphVertsCost, collectCenterVertsCost,
    l131RunPhase3SphEmitCost, l131Phase3SphEmitCost,
    l131RunPhase4Peel2Cost,
    l131RunPhase4PostCost, workPostPeelCost, filterSubCellsAndFacesCost,
    l131RunPhase4VertsCost, l131Phase4WorkVertsCost, collectWorkVertsCost,
    l131RunPhase4EdgesCost, l131Phase4WorkEdgesCost, workCollectBucketEdgesCost, collectWorkEdgesCost,
    l131RunPhase4SocCost, emitWorkSocietyCost, emitRelabelSliceCost,
    l131RunPhase4RendCost, l131Phase4WorkRendCost,
    l131RunPhase4RingsRadCost, liftAllRingsCost, liftOneRingCost,
      l131Phase4RadialsRowsCost, fillIdArrCost, buildAllRadialsCost, buildOneRadialCost, emitMarkedRowsCost]
  wr_set Q := wallStateHeight p σ
  wr_nlinarith

end MinorDecomp.Wall
