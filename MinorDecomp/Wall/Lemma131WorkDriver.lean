module

public import MinorDecomp.Wall.Lemma131SphereDriver
public import MinorDecomp.Wall.Lemma131RingsAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Working-Cylinder Phase Drivers for Lemma 13.1

Composes the verified primitives from `Lemma131Marks`, `Lemma131Bucket`, `Lemma131EmitEncode`,
`Lemma131WorkAlgo`, and `Lemma131RingsAlgo` into small descriptor-based sub-drivers (each with at
most 3 procedure calls) implementing the working-cylinder construction of **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `workPostPeel`: computes `Ω_work`, populates the radial-trimming indicator `onW` on `0 .. G.n - 1`,
  and filters `keptSphIdxs` to `annIdxs` and `cellFace₂` via `mapLookupArray`, `markSliceVal`, and
  `filterSubCellsAndFaces`.
- `workMarkVerts`: populates `wVMark` (`M_work0` nodes ∪ `c_e.verts` ∪ kept annulus cell vertices)
  for `collectWorkVerts`.
- `workMarkEdges` & `workCollectBucketEdges`: marks `wEOwner` (`1` on `c_e.edges`, `t + 2` on
  annulus cell `t`), collects `edges_work` / `eToWork` / `ewOwner` via `collectWorkEdges`, and
  partitions `ewOwner` into `kAnn + 1` CSR buckets via `bucketByOwner`.
- `workEmitRendHead`: emits `(M_work0.relabelNodes vToWork).encode ++ [f_work, kAnn + 1] ++
  (mkWorkCenter).encode`; followed by `emitWorkOrdCells` and `center = 0`, this yields
  `R_work.encode` verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. `workPostPeel`: Compute `Ω_work`, `onW`, `annIdxs`, and `cellFace₂` -/

@[expose] public section

/-- After peeling `M_sph` along `Γ_work_sph`, compute `Ω_work`, mark `onW`, and filter
`keptSphIdxs` to `annIdxs` and `cellFace₂` (`pOut4 = [pOmW, pOnW, pAnn, pCF2]`), returning `kAnn`. -/
wram_def workPostPeel (mapP markSlP filtSubP : ℕ)
    (pSLab, pGws, lenW, pKept, kSph, pCF1, pSide2, pOTN2, pOut4) {
  pOmW := mem[pOut4 + 0]; pOnW := mem[pOut4 + 1]
  pAnn := mem[pOut4 + 2]; pCF2 := mem[pOut4 + 3]
  tmp := mapP(pGws, lenW, pSLab, pOmW)
  tmp := markSlP(pOmW, 0, lenW, 1, pOnW)
  kAnn := filtSubP(pKept, kSph, pCF1, pSide2, pOTN2, pAnn, pCF2)
  return kAnn
}

structure WorkPostPeelInput where
  (sLab gws kept cFace1 side2 otn2 : List ℕ)
  nG : ℕ
  (pOmW pOnW pAnn pCF2 : ℕ)

def workOmW (s : WorkPostPeelInput) : List ℕ :=
  s.gws.map fun x => s.sLab.getD x 0

def workOnW (s : WorkPostPeelInput) : List ℕ :=
  markSliceFold (workOmW s) 0 1 (List.replicate s.nG 0) s.gws.length

def workPostPeelSpec (w : ℕ) : Spec WorkPostPeelInput where
  pre := fun s args =>
    let k := s.kept.length
    let nC := s.cFace1.length
    ⨆ (pSLab : ℕ) (pGws : ℕ) (pKept : ℕ) (pCF1 : ℕ) (pSide2 : ℕ) (pOTN2 : ℕ) (pOut4 : ℕ),
      ⌜args = [pSLab, pGws, s.gws.length, pKept, k, pCF1, pSide2, pOTN2, pOut4] ∧
        1 < 2 ^ w ∧
        (∀ x ∈ s.gws, x < s.sLab.length ∧ s.sLab.getD x 0 < s.nG) ∧
        (∀ i ∈ s.kept, i < nC ∧ s.cFace1.getD i 0 < s.side2.length ∧ s.cFace1.getD i 0 < s.otn2.length) ∧
        pSLab + s.sLab.length < 2 ^ w ∧ pGws + s.gws.length < 2 ^ w ∧ pKept + k < 2 ^ w ∧
        pCF1 + nC < 2 ^ w ∧ pSide2 + s.side2.length < 2 ^ w ∧ pOTN2 + s.otn2.length < 2 ^ w ∧
        pOut4 + 4 < 2 ^ w ∧
        s.pOmW + s.gws.length < 2 ^ w ∧ s.pOnW + s.nG < 2 ^ w ∧
        s.pAnn + k < 2 ^ w ∧ s.pCF2 + nC < 2 ^ w⌝ *
      Assn.list pSLab s.sLab * Assn.list pGws s.gws * Assn.list pKept s.kept *
      Assn.list pCF1 s.cFace1 * Assn.list pSide2 s.side2 * Assn.list pOTN2 s.otn2 *
      Assn.list pOut4 [s.pOmW, s.pOnW, s.pAnn, s.pCF2] *
      Assn.free s.pOmW s.gws.length * Assn.free s.pOnW s.nG *
      Assn.free s.pAnn k * Assn.free s.pCF2 nC
  post := fun s args ret =>
    let k := s.kept.length
    let nC := s.cFace1.length
    let ann := filterSubCellsPref s.kept s.cFace1 s.side2 k
    ⨆ (pSLab : ℕ) (pGws : ℕ) (pKept : ℕ) (pCF1 : ℕ) (pSide2 : ℕ) (pOTN2 : ℕ) (pOut4 : ℕ),
      ⌜args = [pSLab, pGws, s.gws.length, pKept, k, pCF1, pSide2, pOTN2, pOut4] ∧
        ret = ann.length⌝ *
      Assn.list pSLab s.sLab * Assn.list pGws s.gws * Assn.list pKept s.kept *
      Assn.list pCF1 s.cFace1 * Assn.list pSide2 s.side2 * Assn.list pOTN2 s.otn2 *
      Assn.list pOut4 [s.pOmW, s.pOnW, s.pAnn, s.pCF2] *
      Assn.list s.pOmW (workOmW s) * Assn.list s.pOnW (workOnW s) *
      Assn.list s.pAnn ann * Assn.free (s.pAnn + ann.length) (k - ann.length) *
      Assn.list s.pCF2 (mapSubFacesFold s.kept s.cFace1 s.otn2 nC k)

def workPostPeelCost (lenW kSph : ℕ) : ℕ :=
  mapLookupArrayCost lenW + markSliceValCost lenW + filterSubCellsAndFacesCost kSph + 100

end

public theorem workPostPeel_meets {w : ℕ} {p : Program} {f mapP markSlP filtSubP : ℕ}
    (hp : p.procs[f]? = some (workPostPeel mapP markSlP filtSubP))
    (hMap : Meets w p mapP ((mapLookupArraySpec w).withCost fun x _ => mapLookupArrayCost x.1.length))
    (hSl : Meets w p markSlP ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1))
    (hFS : Meets w p filtSubP ((filterSubCellsAndFacesSpec w).withCost fun s _ =>
      filterSubCellsAndFacesCost s.idxs.length)) :
    Meets w p f ((workPostPeelSpec w).withCost fun s _ => workPostPeelCost s.gws.length s.kept.length) := by
  sep_enter s with hw1 hgws hkept hpSL hpGws hpKept hpCF1 hpS2 hpO2 hpO4 hpOmW hpOnW hpAnn hpCF2
  rcases s with ⟨sLab, gws, kept, cFace1, side2, otn2, nG, pOmW, pOnW, pAnn, pCF2⟩
  dsimp only [workPostPeelCost] at *
  have hfrOn : Assn.free pOnW nG = Assn.list pOnW (List.replicate nG 0) := rfl
  sep_apply hfrOn
  sep_step; try subst pOmW_1; sep_step; try subst pOnW_1
  sep_step; try subst pAnn_1; sep_step; try subst pCF2_1
  have hgws1 : ∀ x ∈ gws, x < sLab.length := fun x hx => (hgws x hx).1
  sep_step from (gws, sLab)
  let omW := gws.map fun x => sLab.getD x 0
  have homW_l : omW.length = gws.length := List.length_map ..
  have homW_lt : ∀ t < gws.length, omW.getD (0 + t) 0 < (List.replicate nG 0).length := fun t ht => by
    rw [List.length_replicate, Nat.zero_add, List.getD_eq_getElem _ _ (by wr_omega)]
    simp only [omW, List.getElem_map]; exact (hgws _ (List.getElem_mem ht)).2
  sep_step from (omW, 0, gws.length, 1, List.replicate nG 0)
  sep_step from (⟨kept, cFace1, side2, otn2⟩ : FilterSubCellsInput)
  try subst kAnn
  sep_step

/-! ## 2. `workMarkVerts`, `workMarkEdges`, and `workCollectBucketEdges` -/

@[expose] public section

/-- Populate `wVMark` (`M_work0` nodes ∪ `c_e.verts` ∪ kept annulus cell vertices). -/
wram_def workMarkVerts (markSlP markCellsP : ℕ)
    (pWLab, fWork, pCeV, ceVLen, pAnn, kAnn, pVO, pVD, pWVM) {
  tmp := markSlP(pWLab, 0, fWork, 1, pWVM)
  tmp := markSlP(pCeV, 0, ceVLen, 1, pWVM)
  tmp := markCellsP(pAnn, kAnn, pVO, pVD, pWVM)
  return 0
}

structure WorkMarkVertsInput where
  (wLab ceV ann : List ℕ)
  (nC nG : ℕ)
  fV : ℕ → List ℕ

def workVMarkList (s : WorkMarkVertsInput) : List ℕ :=
  let v1 := markSliceFold s.wLab 0 1 (List.replicate s.nG 0) s.wLab.length
  let v2 := markSliceFold s.ceV 0 1 v1 s.ceV.length
  markCellsFold s.ann s.fV v2 s.ann.length

def workMarkVertsSpec (w : ℕ) : Spec WorkMarkVertsInput where
  pre := fun s args =>
    ⨆ (pWL : ℕ) (pCV : ℕ) (pAnn : ℕ) (pVO : ℕ) (pVD : ℕ) (pVM : ℕ),
      ⌜args = [pWL, s.wLab.length, pCV, s.ceV.length, pAnn, s.ann.length, pVO, pVD, pVM] ∧
        1 < 2 ^ w ∧
        (∀ v ∈ s.wLab, v < s.nG) ∧ (∀ v ∈ s.ceV, v < s.nG) ∧
        (∀ i ∈ s.ann, i < s.nC ∧ ∀ v ∈ s.fV i, v < s.nG) ∧
        pWL + s.wLab.length < 2 ^ w ∧ pCV + s.ceV.length < 2 ^ w ∧ pAnn + s.ann.length < 2 ^ w ∧
        pVO + s.nC + 1 < 2 ^ w ∧ pVD + start s.fV s.nC < 2 ^ w ∧ pVM + s.nG < 2 ^ w⌝ *
      Assn.list pWL s.wLab * Assn.list pCV s.ceV * Assn.list pAnn s.ann *
      Assn.adj pVO pVD s.nC s.fV * Assn.free pVM s.nG
  post := fun s args ret =>
    ⨆ (pWL : ℕ) (pCV : ℕ) (pAnn : ℕ) (pVO : ℕ) (pVD : ℕ) (pVM : ℕ),
      ⌜args = [pWL, s.wLab.length, pCV, s.ceV.length, pAnn, s.ann.length, pVO, pVD, pVM] ∧
        ret = 0⌝ *
      Assn.list pWL s.wLab * Assn.list pCV s.ceV * Assn.list pAnn s.ann *
      Assn.adj pVO pVD s.nC s.fV * Assn.list pVM (workVMarkList s)

def workMarkVertsCost (s : WorkMarkVertsInput) : ℕ :=
  markSliceValCost s.wLab.length + markSliceValCost s.ceV.length +
  markCellsValCost ⟨s.ann, s.nC, s.fV, List.replicate s.nG 0⟩ + 70

/-- Mark `wEOwner`: `1` on `c_e.edges` and `t + 2` on kept annulus cell `t`. -/
wram_def workMarkEdges (markSlP markCellsMapP : ℕ)
    (pCeE, ceELen, pAnn, kAnn, pEO, pED, pCTG, pWEOw) {
  tmp := markSlP(pCeE, 0, ceELen, 1, pWEOw)
  tmp := markCellsMapP(pAnn, kAnn, pEO, pED, pCTG, 2, pWEOw)
  return 0
}

structure WorkMarkEdgesInput where
  (ceE ann : List ℕ)
  (nC mG : ℕ)
  fE : ℕ → List ℕ
  compEdgeToG : List ℕ

def workEOwnerList (s : WorkMarkEdgesInput) : List ℕ :=
  let e1 := markSliceFold s.ceE 0 1 (List.replicate s.mG 0) s.ceE.length
  markCellsMappedFold s.ann s.fE s.compEdgeToG 2 e1 s.ann.length

def workMarkEdgesSpec (w : ℕ) : Spec WorkMarkEdgesInput where
  pre := fun s args =>
    ⨆ (pCE : ℕ) (pAnn : ℕ) (pEO : ℕ) (pED : ℕ) (pCTG : ℕ) (pOw : ℕ),
      ⌜args = [pCE, s.ceE.length, pAnn, s.ann.length, pEO, pED, pCTG, pOw] ∧
        (∀ e ∈ s.ceE, e < s.mG) ∧
        (∀ i ∈ s.ann, i < s.nC ∧ ∀ j ∈ s.fE i, j < s.compEdgeToG.length ∧ s.compEdgeToG.getD j 0 < s.mG) ∧
        2 + s.ann.length < 2 ^ w ∧
        pCE + s.ceE.length < 2 ^ w ∧ pAnn + s.ann.length < 2 ^ w ∧
        pEO + s.nC + 1 < 2 ^ w ∧ pED + start s.fE s.nC < 2 ^ w ∧
        pCTG + s.compEdgeToG.length < 2 ^ w ∧ pOw + s.mG < 2 ^ w⌝ *
      Assn.list pCE s.ceE * Assn.list pAnn s.ann * Assn.adj pEO pED s.nC s.fE *
      Assn.list pCTG s.compEdgeToG * Assn.free pOw s.mG
  post := fun s args ret =>
    ⨆ (pCE : ℕ) (pAnn : ℕ) (pEO : ℕ) (pED : ℕ) (pCTG : ℕ) (pOw : ℕ),
      ⌜args = [pCE, s.ceE.length, pAnn, s.ann.length, pEO, pED, pCTG, pOw] ∧ ret = 0⌝ *
      Assn.list pCE s.ceE * Assn.list pAnn s.ann * Assn.adj pEO pED s.nC s.fE *
      Assn.list pCTG s.compEdgeToG * Assn.list pOw (workEOwnerList s)

def workMarkEdgesCost (s : WorkMarkEdgesInput) : ℕ :=
  markSliceValCost s.ceE.length +
  markCellsMappedValCost ⟨s.ann, s.nC, s.fE, s.compEdgeToG, 2, List.replicate s.mG 0⟩ + 60

/-- Extract `edges_work`, `eToWork`, `ewOwner` via `collectWorkEdges`, then bucket `ewOwner`
into `kAnn + 1` CSR buckets (`pB3 = [pWBOff, pWBCur, pWBDat]`), returning `mWork`. -/
wram_def workCollectBucketEdges (colWorkEP bucketP : ℕ)
    (mG, kAnn, pWEOw, pEW, pETW, pEWOw, pB3) {
  mW := colWorkEP(mG, pWEOw, pEW, pETW, pEWOw)
  pBO := mem[pB3 + 0]; pBC := mem[pB3 + 1]; pBD := mem[pB3 + 2]
  tot := bucketP(pEWOw, mW, kAnn + 1, pBO, pBC, pBD)
  return mW
}

structure WorkCollectBucketInput where
  wEOwner : List ℕ
  kAnn : ℕ
  (pBO pBC pBD : ℕ)

def workCollectBucketEdgesSpec (w : ℕ) : Spec WorkCollectBucketInput where
  pre := fun s args =>
    let mG := s.wEOwner.length
    ⨆ (pWEOw : ℕ) (pEW : ℕ) (pETW : ℕ) (pEWOw : ℕ) (pB3 : ℕ),
      ⌜args = [mG, s.kAnn, pWEOw, pEW, pETW, pEWOw, pB3] ∧
        (∀ e < mG, s.wEOwner.getD e 0 ≤ s.kAnn + 1) ∧
        pWEOw + mG < 2 ^ w ∧ pEW + mG < 2 ^ w ∧ pETW + mG < 2 ^ w ∧ pEWOw + mG < 2 ^ w ∧
        pB3 + 3 < 2 ^ w ∧
        s.pBO + (s.kAnn + 1) + 1 < 2 ^ w ∧ s.pBC + (s.kAnn + 1) < 2 ^ w ∧ s.pBD + mG < 2 ^ w⌝ *
      Assn.list pWEOw s.wEOwner * Assn.free pEW mG * Assn.free pETW mG * Assn.free pEWOw mG *
      Assn.list pB3 [s.pBO, s.pBC, s.pBD] *
      Assn.free s.pBO (s.kAnn + 2) * Assn.free s.pBC (s.kAnn + 1) * Assn.free s.pBD mG
  post := fun s args ret =>
    let mG := s.wEOwner.length
    let es := workEdgesPref s.wEOwner mG
    let ewOw := workEdgeOwners s.wEOwner mG
    ⨆ (pWEOw : ℕ) (pEW : ℕ) (pETW : ℕ) (pEWOw : ℕ) (pB3 : ℕ),
      ⌜args = [mG, s.kAnn, pWEOw, pEW, pETW, pEWOw, pB3] ∧ ret = es.length⌝ *
      Assn.list pWEOw s.wEOwner *
      Assn.list pEW es * Assn.free (pEW + es.length) (mG - es.length) *
      Assn.list pETW (eToWorkFold s.wEOwner mG mG) *
      Assn.list pEWOw ewOw * Assn.free (pEWOw + es.length) (mG - es.length) *
      Assn.list pB3 [s.pBO, s.pBC, s.pBD] *
      Assn.adj s.pBO s.pBD (s.kAnn + 1) (bucketList ewOw es.length) *
      Assn.free (s.pBD + start (bucketList ewOw es.length) (s.kAnn + 1))
        (mG - start (bucketList ewOw es.length) (s.kAnn + 1)) *
      Assn.block s.pBC (s.kAnn + 1)

def workCollectBucketEdgesCost (mG kAnn : ℕ) : ℕ :=
  collectWorkEdgesCost mG + bucketByOwnerCost (kAnn + 1) mG + 90

end

public theorem workMarkVerts_meets {w : ℕ} {p : Program} {f markSlP markCellsP : ℕ}
    (hp : p.procs[f]? = some (workMarkVerts markSlP markCellsP))
    (hSl : Meets w p markSlP ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1))
    (hCl : Meets w p markCellsP ((markCellsValSpec w).withCost fun s _ => markCellsValCost s)) :
    Meets w p f ((workMarkVertsSpec w).withCost fun s _ => workMarkVertsCost s) := by
  sep_enter s with hw1 hwl hcv hann hpWL hpCV hpAnn hpVO hpVD hpVM
  rcases s with ⟨wLab, ceV, ann, nC, nG, fV⟩
  dsimp only [workMarkVertsCost] at *
  have hfr : Assn.free pVM nG = Assn.list pVM (List.replicate nG 0) := rfl
  sep_apply hfr
  have hwl' : ∀ t < wLab.length, wLab.getD (0 + t) 0 < (List.replicate nG 0).length := fun t ht => by
    rw [List.length_replicate, Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hwl _ (List.getElem_mem ht)
  sep_step from (wLab, 0, wLab.length, 1, List.replicate nG 0)
  let v1 := markSliceFold wLab 0 1 (List.replicate nG 0) wLab.length
  have hv1L : v1.length = nG := by simpa [v1] using markSliceFold_length wLab 0 1 (List.replicate nG 0) wLab.length
  have hcv' : ∀ t < ceV.length, ceV.getD (0 + t) 0 < v1.length := fun t ht => by
    rw [hv1L, Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hcv _ (List.getElem_mem ht)
  sep_step from (ceV, 0, ceV.length, 1, v1)
  let v2 := markSliceFold ceV 0 1 v1 ceV.length
  have hv2L : v2.length = nG := by rw [markSliceFold_length, hv1L]
  have ha1 : ∀ i ∈ ann, i < nC := fun i hi => (hann i hi).1
  have ha2 : ∀ i ∈ ann, ∀ v ∈ fV i, v < v2.length := fun i hi v hv => by rw [hv2L]; exact (hann i hi).2 v hv
  sep_step from (⟨ann, nC, fV, v2⟩ : MarkCellsInput)
  sep_step
  · dsimp only [markCellsValCost]; wr_omega

public theorem workMarkEdges_meets {w : ℕ} {p : Program} {f markSlP markCellsMapP : ℕ}
    (hp : p.procs[f]? = some (workMarkEdges markSlP markCellsMapP))
    (hSl : Meets w p markSlP ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1))
    (hMM : Meets w p markCellsMapP ((markCellsMappedValSpec w).withCost fun s _ => markCellsMappedValCost s)) :
    Meets w p f ((workMarkEdgesSpec w).withCost fun s _ => workMarkEdgesCost s) := by
  sep_enter s with hce hann h2W hpCE hpAnn hpEO hpED hpCTG hpOw
  rcases s with ⟨ceE, ann, nC, mG, fE, compEdgeToG⟩
  dsimp only [workMarkEdgesCost] at *
  have hfr : Assn.free pOw mG = Assn.list pOw (List.replicate mG 0) := rfl
  sep_apply hfr
  have hce' : ∀ t < ceE.length, ceE.getD (0 + t) 0 < (List.replicate mG 0).length := fun t ht => by
    rw [List.length_replicate, Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hce _ (List.getElem_mem ht)
  sep_step from (ceE, 0, ceE.length, 1, List.replicate mG 0)
  let e1 := markSliceFold ceE 0 1 (List.replicate mG 0) ceE.length
  have he1L : e1.length = mG := by simpa [e1] using markSliceFold_length ceE 0 1 (List.replicate mG 0) ceE.length
  have ha1 : ∀ i ∈ ann, i < nC := fun i hi => (hann i hi).1
  have ha2 : ∀ i ∈ ann, ∀ j ∈ fE i, j < compEdgeToG.length ∧ compEdgeToG.getD j 0 < e1.length :=
    fun i hi j hj => by rw [he1L]; exact (hann i hi).2 j hj
  sep_step from (⟨ann, nC, fE, compEdgeToG, 2, e1⟩ : MarkCellsMappedInput)
  sep_step
  · dsimp only [markCellsMappedValCost]; wr_omega

public theorem workCollectBucketEdges_meets {w : ℕ} {p : Program} {f colWorkEP bucketP : ℕ}
    (hp : p.procs[f]? = some (workCollectBucketEdges colWorkEP bucketP))
    (hCol : Meets w p colWorkEP ((collectWorkEdgesSpec w).withCost fun L _ => collectWorkEdgesCost L.length))
    (hBk : Meets w p bucketP ((bucketByOwnerSpec w).withCost fun x _ => bucketByOwnerCost x.2 x.1.length)) :
    Meets w p f ((workCollectBucketEdgesSpec w).withCost fun s _ =>
      workCollectBucketEdgesCost s.wEOwner.length s.kAnn) := by
  sep_enter s with howLe hpW hpEW hpET hpEWO hpB3 hpBO hpBC hpBD
  rcases s with ⟨wEOwner, kAnn, pBO, pBC, pBD⟩
  dsimp only [workCollectBucketEdgesCost] at *
  sep_step from wEOwner
  try subst mW
  sep_step; try subst pBO_1; sep_step; try subst pBC_1; sep_step; try subst pBD_1
  let es := workEdgesPref wEOwner wEOwner.length
  let ewOw := workEdgeOwners wEOwner wEOwner.length
  have hes_le : es.length ≤ wEOwner.length := by
    simpa [es, workEdgesPref] using List.length_filter_le _ (List.range wEOwner.length)
  have hew_l : ewOw.length = es.length := by simp [ewOw, es, workEdgeOwners]
  have hspBD : Assn.free pBD wEOwner.length =
      Assn.free pBD es.length * Assn.free (pBD + es.length) (wEOwner.length - es.length) := by
    rw [← Assn.free_add', Nat.add_sub_of_le hes_le]
  sep_apply hspBD
  have hew_le : ∀ t < ewOw.length, ewOw.getD t 0 ≤ kAnn + 1 := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]; simp only [ewOw, workEdgeOwners, List.getElem_map]
    have hmem : es[t]'(by wr_omega) ∈ es := List.getElem_mem (by wr_omega)
    have hlt : es[t]'(by wr_omega) < wEOwner.length := by
      simp only [es, workEdgesPref, List.mem_filter, List.mem_range] at hmem; exact hmem.1
    exact howLe _ hlt
  rw [← hew_l]
  sep_step from (ewOw, kAnn + 1)
  have hst_le : start (bucketList ewOw ewOw.length) (kAnn + 1) ≤ ewOw.length :=
    start_bucketList_le ewOw (kAnn + 1) ewOw.length
  have hjoinBD : Assn.free (pBD + start (bucketList ewOw ewOw.length) (kAnn + 1))
        (ewOw.length - start (bucketList ewOw ewOw.length) (kAnn + 1)) *
      Assn.free (pBD + ewOw.length) (wEOwner.length - ewOw.length) =
      Assn.free (pBD + start (bucketList ewOw ewOw.length) (kAnn + 1))
        (wEOwner.length - start (bucketList ewOw ewOw.length) (kAnn + 1)) := by
    rw [show pBD + ewOw.length = pBD + start (bucketList ewOw ewOw.length) (kAnn + 1) +
        (ewOw.length - start (bucketList ewOw ewOw.length) (kAnn + 1)) by wr_omega, ← Assn.free_add']
    congr 1; wr_omega
  have hcurB : Assn.list pBC (scatterCursors ewOw (kAnn + 1) ewOw.length ewOw.length) ≤
      Assn.block pBC (kAnn + 1) := Assn.list_le_block (by simp [scatterCursors])
  sep_apply hjoinBD; sep_apply hcurB
  rw [hew_l]
  sep_step
  · dsimp only [bucketByOwnerCost, countBucketsCost, prefixSumBucketsCost, scatterBucketsCost]; wr_omega

/-! ## 3. `workEmitRendHead`: Emit `M_work.encode ++ [f_work, kAnn + 1] ++ c_e_work.encode` -/

@[expose] public section

/-- Emit `(M_work0.relabelNodes vToWork).encode`, `[f_work, kAnn + 1]`, and the relabeled center
cell `c_e_work.encode` (using bucket `0` of `(pWBOff, pWBDat)`), returning `pos`. -/
wram_def workEmitRendHead (emitMapRelP emitCellRelP : ℕ) (pM6, pC7, pVTW, pOut) {
  t0 := mem[pM6 + 0]; t1 := mem[pM6 + 1]; t2 := mem[pM6 + 2]
  lab := mem[pM6 + 3]; fW := mem[pM6 + 4]; outerW := mem[pM6 + 5]
  pos := emitMapRelP(t0, t1, t2, lab, fW, pVTW, pOut, 0)
  kAnn := mem[pC7 + 6]
  mem[pOut + pos] := outerW
  mem[pOut + pos + 1] := kAnn + 1
  pos := pos + 2
  pOm := mem[pC7 + 0]; lenE := mem[pC7 + 1]
  pCV := mem[pC7 + 2]; lenV := mem[pC7 + 3]
  pCE := mem[pC7 + 4]; lenCE := mem[pC7 + 5]
  fEW := mem[pM6 + 6]
  pos := emitCellRelP(pOm, 0, lenE, pCV, 0, lenV, pCE, 0, lenCE, fEW, pVTW, pOut, pos)
  return pos
}

structure WorkEmitHeadInput where
  M_work0 : NodeMap
  (outerW fEW kAnn : ℕ)
  (omE ceV ceE_work vToWork : List ℕ)
  (pT0 pT1 pT2 pLab pOm pCV pCE : ℕ)
  rem : ℕ

def WorkEmitHeadInput.centerCell (s : WorkEmitHeadInput) : Cell where
  ports := s.omE.map (fun v => s.vToWork.getD v 0)
  verts := s.ceV.map (fun v => s.vToWork.getD v 0)
  edges := s.ceE_work
  face := s.fEW

def WorkEmitHeadInput.headPref (s : WorkEmitHeadInput) : List ℕ :=
  (s.M_work0.relabelNodes (fun v => s.vToWork.getD v 0)).encode ++
    s.outerW :: (s.kAnn + 1) :: s.centerCell.encode

def workEmitRendHeadSpec (w : ℕ) : Spec WorkEmitHeadInput where
  pre := fun s args =>
    ⨆ (pM6 : ℕ) (pC7 : ℕ) (pVTW : ℕ) (pOut : ℕ),
      ⌜args = [pM6, pC7, pVTW, pOut] ∧
        (∀ z : Fin s.M_work0.F, ∃ v, s.M_work0.lab z = some v ∧
          v < s.vToWork.length ∧ s.vToWork.getD v 0 + 1 < 2 ^ w) ∧
        (∀ v ∈ s.omE, v < s.vToWork.length) ∧
        (∀ v ∈ s.ceV, v < s.vToWork.length) ∧
        s.outerW < 2 ^ w ∧ s.kAnn + 1 < 2 ^ w ∧ s.fEW < 2 ^ w ∧
        s.headPref.length ≤ s.rem ∧
        pM6 + 7 < 2 ^ w ∧ pC7 + 7 < 2 ^ w ∧ pVTW + s.vToWork.length < 2 ^ w ∧
        s.pT0 + s.M_work0.F < 2 ^ w ∧ s.pT1 + s.M_work0.F < 2 ^ w ∧
        s.pT2 + s.M_work0.F < 2 ^ w ∧ s.pLab + s.M_work0.F < 2 ^ w ∧
        s.pOm + s.omE.length < 2 ^ w ∧ s.pCV + s.ceV.length < 2 ^ w ∧
        s.pCE + s.ceE_work.length < 2 ^ w ∧ pOut + s.rem < 2 ^ w⌝ *
      Assn.list pM6 [s.pT0, s.pT1, s.pT2, s.pLab, s.M_work0.F, s.outerW, s.fEW] *
      Assn.list pC7 [s.pOm, s.omE.length, s.pCV, s.ceV.length, s.pCE, s.ceE_work.length, s.kAnn] *
      Assn.list s.pT0 (mapT0Table s.M_work0.toMap) * Assn.list s.pT1 (mapT1Table s.M_work0.toMap) *
      Assn.list s.pT2 (mapT2Table s.M_work0.toMap) * Assn.list s.pLab (nodeMapLabTable s.M_work0) *
      Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pCE s.ceE_work *
      Assn.list pVTW s.vToWork * Assn.free pOut s.rem
  post := fun s args ret =>
    ⨆ (pM6 : ℕ) (pC7 : ℕ) (pVTW : ℕ) (pOut : ℕ),
      ⌜args = [pM6, pC7, pVTW, pOut] ∧ ret = s.headPref.length⌝ *
      Assn.list pM6 [s.pT0, s.pT1, s.pT2, s.pLab, s.M_work0.F, s.outerW, s.fEW] *
      Assn.list pC7 [s.pOm, s.omE.length, s.pCV, s.ceV.length, s.pCE, s.ceE_work.length, s.kAnn] *
      Assn.list s.pT0 (mapT0Table s.M_work0.toMap) * Assn.list s.pT1 (mapT1Table s.M_work0.toMap) *
      Assn.list s.pT2 (mapT2Table s.M_work0.toMap) * Assn.list s.pLab (nodeMapLabTable s.M_work0) *
      Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pCE s.ceE_work *
      Assn.list pVTW s.vToWork *
      Assn.list pOut s.headPref * Assn.free (pOut + s.headPref.length) (s.rem - s.headPref.length)

def workEmitRendHeadCost (s : WorkEmitHeadInput) : ℕ :=
  emitNodeMapRelabelCost s.M_work0.F +
  emitCellRelabelCost s.omE.length s.ceV.length s.ceE_work.length + 180

end

public theorem workEmitRendHead_meets {w : ℕ} {p : Program} {f emitMapRelP emitCellRelP : ℕ}
    (hp : p.procs[f]? = some (workEmitRendHead emitMapRelP emitCellRelP))
    (hEM : Meets w p emitMapRelP ((emitNodeMapRelabelSpec w).withCost fun x _ => emitNodeMapRelabelCost x.1.F))
    (hEC : Meets w p emitCellRelP ((emitCellRelabelSpec w).withCost fun s _ =>
      emitCellRelabelCost s.pLen s.vLen s.eLen)) :
    Meets w p f ((workEmitRendHeadSpec w).withCost fun s _ => workEmitRendHeadCost s) := by
  sep_enter s with hlab homLt hcvLt houW hkW hfEW hrem hpM6 hpC7 hpVTW hp0 hp1 hp2 hpL hpOm hpCV hpCE hpOut
  rcases s with ⟨M_work0, outerW, fEW, kAnn, omE, ceV, ceE_work, vToWork, pT0, pT1, pT2, pLab, pOm, pCV, pCE, rem⟩
  dsimp only [workEmitRendHeadCost] at *
  let S : WorkEmitHeadInput := ⟨M_work0, outerW, fEW, kAnn, omE, ceV, ceE_work, vToWork,
    pT0, pT1, pT2, pLab, pOm, pCV, pCE, rem⟩
  let Mrel := M_work0.relabelNodes (fun v => vToWork.getD v 0)
  have hmL : Mrel.encode.length = 1 + 4 * M_work0.F := by
    simpa [Mrel, NodeMap.relabelNodes] using nodeMap_encode_length Mrel
  have hcL : S.centerCell.encode.length = omE.length + ceV.length + ceE_work.length + 4 := by
    simp [WorkEmitHeadInput.centerCell, S, cell_encode_length]
  have hhL : S.headPref.length = 1 + 4 * M_work0.F + 2 + (omE.length + ceV.length + ceE_work.length + 4) := by
    simp only [WorkEmitHeadInput.headPref, S, List.length_append, List.length_cons, hcL]
    have : (M_work0.relabelNodes fun v => vToWork.getD v 0).encode.length = 1 + 4 * M_work0.F := hmL
    wr_omega
  have hrem' : S.headPref.length ≤ rem := hrem
  have hinit0 : Assn.free pOut rem = Assn.list pOut [] * Assn.free (pOut + ([] : List ℕ).length) rem := by
    simp [Assn.list_nil]
  sep_apply hinit0
  sep_step; try subst t0; sep_step; try subst t1; sep_step; try subst t2
  sep_step; try subst lab; sep_step; try subst fW; sep_step; try subst outerW_1
  sep_step from (M_work0, vToWork, ([] : List ℕ), rem)
  try subst pos
  rw [show ([] : List ℕ).length + 1 + 4 * M_work0.F = 1 + 4 * M_work0.F by simp]
  sep_step; try subst kAnn_1
  have hsp2 : Assn.free (pOut + (1 + 4 * M_work0.F)) (rem - (1 + 4 * M_work0.F)) =
      (pOut + (1 + 4 * M_work0.F) ↦ 0) * (pOut + (1 + 4 * M_work0.F) + 1 ↦ 0) *
      Assn.free (pOut + (1 + 4 * M_work0.F + 2)) (rem - (1 + 4 * M_work0.F) - 2) := by
    have h1 := Assn.free_add' (pOut + (1 + 4 * M_work0.F)) 2 (rem - (1 + 4 * M_work0.F) - 2)
    rw [show 2 + (rem - (1 + 4 * M_work0.F) - 2) = rem - (1 + 4 * M_work0.F) by wr_omega,
        Assn.free_succ, Assn.free_succ, Assn.free_zero, mul_one,
        show pOut + (1 + 4 * M_work0.F) + 1 + 1 = pOut + (1 + 4 * M_work0.F + 2) by wr_omega] at h1
    exact h1
  sep_apply hsp2
  sep_step -- mem[pOut + pos] := outerW
  sep_step -- mem[pOut + pos + 1] := kAnn + 1
  sep_step; try subst pos -- pos := pos + 2
  have hjoin2 : Assn.list pOut Mrel.encode * (pOut + (1 + 4 * M_work0.F) ↦ outerW) *
      (pOut + (1 + 4 * M_work0.F) + 1 ↦ kAnn + 1) =
      Assn.list pOut (Mrel.encode ++ [outerW, kAnn + 1]) := by
    rw [Assn.list_append, hmL, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hjoin2
  sep_step; try subst pOm_1; sep_step; try subst lenE
  sep_step; try subst pCV_1; sep_step; try subst lenV
  sep_step; try subst pCE_1; sep_step; try subst lenCE; sep_step; try subst fEW_1
  have hp2L : (Mrel.encode ++ [outerW, kAnn + 1]).length = 1 + 4 * M_work0.F + 2 := by simp [hmL]
  have hom_g : ∀ t < omE.length, omE.getD (0 + t) 0 < vToWork.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact homLt _ (List.getElem_mem ht)
  have hcv_g : ∀ t < ceV.length, ceV.getD (0 + t) 0 < vToWork.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hcvLt _ (List.getElem_mem ht)
  rw [← hp2L]
  sep_step from (⟨omE, 0, omE.length, ceV, 0, ceV.length, ceE_work, 0, ceE_work.length, fEW,
    vToWork, Mrel.encode ++ [outerW, kAnn + 1], rem - (1 + 4 * M_work0.F) - 2⟩ : EmitCellRelabInput)
  try subst pos
  have hcell_eq : (EmitCellRelabInput.mk omE 0 omE.length ceV 0 ceV.length ceE_work 0 ceE_work.length
      fEW vToWork (Mrel.encode ++ [outerW, kAnn + 1]) (rem - (1 + 4 * M_work0.F) - 2)).toCell =
      S.centerCell := by simp [EmitCellRelabInput.toCell, WorkEmitHeadInput.centerCell, S]
  have hpref_eq : (Mrel.encode ++ [outerW, kAnn + 1]) ++ S.centerCell.encode = S.headPref := by
    simp [WorkEmitHeadInput.headPref, S, Mrel, List.append_assoc]
  rw [hcell_eq, hpref_eq, hp2L, Nat.sub_sub, Nat.sub_sub,
      show 1 + 4 * M_work0.F + 2 + (omE.length + ceV.length + ceE_work.length + 4) = S.headPref.length by wr_omega,
      show 1 + 4 * M_work0.F + (2 + (omE.length + ceV.length + ceE_work.length + 4)) = S.headPref.length by wr_omega]
  dsimp only [S]
  sep_step

end MinorDecomp.Wall
