module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Proof of Child Cylinder Core Stage 3 (`L107ChildCylStage3`)

Proves `l107ChildCylStage3_meets`: `l107ChildCylStage3` meets `l107ChildCylStage3Spec w` with
cost `l107ChildCylStage3Cost`, computing radial path endpoints at `hp + 8 + vLen + eLen` and
inner-cycle edge masks in `bRay` via `l107ChildRayEndsAndInner`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

private noncomputable def s3SetsRest (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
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
  Assn.free (bSets + nV + eList.length) (nE - eList.length) *
  (Assn.list (bSets + nV + nE) V_ctr * Assn.free (bSets + nV + nE + V_ctr.length) (nV - V_ctr.length)) *
  (Assn.list (bSets + 2 * nV + nE) E_ctr * Assn.free (bSets + 2 * nV + nE + E_ctr.length) (nE - E_ctr.length)) *
  Assn.list (bSets + 2 * nV + 2 * nE) (List.ofFn fun v : Fin nV => l107ChildVInv vList v.1) *
  Assn.free (bSets + 4 * nV + 4 * nE + survKs.length) (nC - survKs.length) *
  Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC) *
  (Assn.list (bSets + 4 * nV + 4 * nE + sphLen) isIntW *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + isIntW.length) (nC - isIntW.length) *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC)) *
  Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen)

private lemma s3SetsBody_split (s : L107CylCoreInput) (bSets : ℕ) :
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let survKs := B.l107PeelSurvKs s.m
    l107Stage2SetsBody s bSets =
      s3SetsRest s bSets *
      Assn.list (bSets + nV) eList *
      Assn.list (bSets + 3 * nV + 2 * nE) (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
      Assn.list (bSets + 3 * nV + 3 * nE) (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
      Assn.list (bSets + 3 * nV + 4 * nE) (setMask nV (s.d.rimS s.m s.o)) *
      Assn.list (bSets + 4 * nV + 4 * nE) (survKs.map Fin.val) := by
  dsimp only [l107Stage2SetsBody, s3SetsRest]
  ac_rfl

private noncomputable def s3HidePre (s : L107CylCoreInput)
    (cylP sphP gapP cutP bSets bRay hp : ℕ) : Assn :=
  let B := s.d.sph s.o
  let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let outReg := s.outReg
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  Assn.list cylP cylEnc *
  Assn.list sphP B.words *
  Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
  Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
  l107Stage2SetsBody s bSets *
  Assn.free bRay (l107CylSzRay s.n s.m sphLen nE) *
  Assn.free (hp + 8 + vList.length + eList.length) (outReg - (vList.length + eList.length))

private lemma s3_split_ray_exact (s : L107CylCoreInput) (bRay : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let nE := s.S.graph.m
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    Assn.free bRay (l107CylSzRay s.n s.m sphLen nE) =
      Assn.free bRay (s.q * eList.length) *
      Assn.free (bRay + s.q * eList.length) ((3 * s.n - s.m) * nE - s.q * eList.length) *
      Assn.free (bRay + (3 * s.n - s.m) * nE) (l107ChildRayInnerScratch sphLen nE) := by
  intro B sphLen nE eList
  have hq : s.q = 3 * s.n - s.m := by have := s.hmq; wr_omega
  have heList_le : eList.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have hle : s.q * eList.length ≤ (3 * s.n - s.m) * nE := by
    rw [hq]; exact Nat.mul_le_mul_left _ heList_le
  rw [l107_split_ray bRay s.n s.m sphLen nE,
      l107_free_split_sub bRay (s.q * eList.length) ((3 * s.n - s.m) * nE) hle]

private lemma s3_split_out_exact (s : L107CylCoreInput) (hp : ℕ) :
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nG := s.nG s.o
    let outReg := s.outReg
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    Assn.free (hp + 8 + vList.length + eList.length) (outReg - (vList.length + eList.length)) =
      Assn.free (hp + 8 + vList.length + eList.length) nG *
      Assn.free (hp + 8 + vList.length + eList.length + nG)
        (outReg - (vList.length + eList.length + nG)) := by
  intro nV nE nG outReg vList eList
  have hv_le : vList.length ≤ nV := (List.length_filter_le _ _).trans (by simp)
  have he_le : eList.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have hle : nG ≤ outReg - (vList.length + eList.length) := by
    dsimp only [outReg, L107CylCoreInput.outReg, nV, nE, nG]; wr_omega
  rw [l107_free_split_sub _ nG _ hle, Nat.sub_sub]

private lemma s3Ray_fold (s : L107CylCoreInput) (bRay : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let nE := s.S.graph.m
    let hmq : s.m + s.q ≤ 3 * s.n := by have := s.hmq; wr_omega
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let masksFlat := (List.ofFn fun i : Fin s.q =>
      l107ChildInnerMask B s.m s.q hmq E_ctr eList i).flatten
    Assn.list bRay masksFlat *
    Assn.free (bRay + s.q * eList.length) ((3 * s.n - s.m) * nE - s.q * eList.length) *
    Assn.block (bRay + (3 * s.n - s.m) * nE) (l107ChildRayInnerScratch sphLen nE) =
      l107Stage3RayHeap s bRay := rfl

attribute [local irreducible] l107ChildRayInnerCost l107ChildRayInnerScratch

set_option maxHeartbeats 400000 in
/-- Stage 3 (`l107ChildCylStage3`) meets `l107ChildCylStage3Spec w`. -/
public theorem l107ChildCylStage3_meets {w : ℕ} {p : Program} {f rayInnerP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage3 rayInnerP))
    (hRayInner : Meets w p rayInnerP (l107ChildRayEndsAndInnerSpec w)) :
    Meets w p f ((l107ChildCylStage3Spec w).withCost fun s _ =>
      l107ChildCylStage3Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length) := by
  sep_enter s with hw2 h3nW hcylP hsphP hgapP hcutP hbSets hbRay hhp
  dsimp only [l107ChildCylStage3Cost] at *
  generalize hPost : (fun (o : Outcome) (_ : Regs) =>
    (l107ChildCylStage3Spec w).post s _ o.value) = postFn
  -- Unfold only the top-level `l107Stage2SetsHeap` so `setsResP` is exposed
  sep_apply (show l107Stage2SetsHeap s bSets =
      l107Stage2SetsBody s bSets *
      Assn.list (bSets + 4 * s.S.graph.n + 4 * s.S.graph.m + 2 * (s.d.sph s.o).words.length)
        [(l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length,
         (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length,
         (setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o)).length,
         (setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o)).length,
         ((s.d.sph s.o).l107PeelSurvKs s.m).length] from rfl)
  -- Hide all atoms except `setsResP` during pointer arithmetic & metadata loads
  sep_apply (show
      Assn.list cylP (encodeCylinder s.T s.hR s.arcChoice s.hN s.P) *
      Assn.list sphP (s.d.sph s.o).words *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      l107Stage2SetsBody s bSets *
      Assn.free bRay (l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m) *
      Assn.free (hp_1 + 8 + (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length +
          (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length)
        (s.outReg - ((l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length +
          (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length)) =
      s3HidePre s cylP sphP gapP cutP bSets bRay hp_1 from rfl)
  -- Pre-prove arithmetic bounds for all 13 setup statements
  have hsets_exp : bSets + 4 * s.S.graph.n + 4 * s.S.graph.m + 2 * (s.d.sph s.o).words.length + 5 +
      32 * (s.S.graph.n + s.S.graph.m + (s.d.sph s.o).words.length + 1) < 2 ^ w := by
    unfold l107CylSzSets l107ChildBuildSetsScratch at hbSets; wr_omega
  have hray_exp : bRay + (3 * s.n - s.m) * s.S.graph.m +
      l107ChildRayInnerScratch (s.d.sph s.o).words.length s.S.graph.m < 2 ^ w := by
    unfold l107CylSzRay at hbRay; wr_omega
  have hq_eq : 3 * s.n - s.m = s.q := by have := s.hmq; wr_omega
  have hm_le : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  have hv_le : (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length ≤ s.S.graph.n :=
    (List.length_filter_le _ _).trans (by simp)
  have he_le : (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length ≤ s.S.graph.m :=
    (List.length_filter_le _ _).trans (by simp)
  have hout_ge : s.S.graph.n + s.S.graph.m + s.nG s.o ≤ s.outReg := by
    unfold L107CylCoreInput.outReg; dsimp only; wr_omega
  have hsurv_le : ((s.d.sph s.o).l107PeelSurvKs s.m).length ≤ (s.d.sph s.o).words.length := by
    have h1 : ((s.d.sph s.o).l107PeelSurvKs s.m).length ≤ (s.d.sph s.o).cells.length := by
      unfold BandSphere.l107PeelSurvKs
      exact (List.length_filter_le _ _).trans (by simp)
    have h2 : 2 * (s.d.sph s.o).cells.length ≤ (s.d.sph s.o).words.length :=
      (s.d.sph s.o).sph_cells_le_words
    wr_omega
  -- Step through the 13 setup statements (heap has only 2 atoms!)
  sep_step; rw [hq_eq] at hq; subst q
  sep_step; subst eListP
  sep_step; subst eInvP
  sep_step; subst eCtrMaskP
  sep_step; subst rimSP
  sep_step; subst survKsP
  sep_step; subst setsResP
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hvLen; subst vLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heLen; subst eLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnSurv; subst nSurv
  sep_step; subst rayEndP
  sep_step
  have hqnE_lt : s.q * s.S.graph.m < 2 ^ w := by rw [← hq_eq]; wr_omega
  have hbRay_qnE : bRay + s.q * s.S.graph.m < 2 ^ w := by rw [← hq_eq]; wr_omega
  sep_step; subst rayScrP
  -- Unwrap hidden pre atoms and split bSets, bRay, and output free region
  sep_apply (show s3HidePre s cylP sphP gapP cutP bSets bRay hp_1 =
      Assn.list cylP (encodeCylinder s.T s.hR s.arcChoice s.hN s.P) *
      Assn.list sphP (s.d.sph s.o).words *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      l107Stage2SetsBody s bSets *
      Assn.free bRay (l107CylSzRay s.n s.m (s.d.sph s.o).words.length s.S.graph.m) *
      Assn.free (hp_1 + 8 + (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length +
          (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length)
        (s.outReg - ((l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length +
          (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length)) from rfl)
  sep_apply (s3SetsBody_split s bSets)
  sep_apply (s3_split_ray_exact s bRay)
  sep_apply (s3_split_out_exact s hp_1)
  -- Align `bRay + (3 * s.n - s.m) * nE` with `bRay + s.q * nE`
  sep_apply (show Assn.free (bRay + (3 * s.n - s.m) * s.S.graph.m)
        (l107ChildRayInnerScratch (s.d.sph s.o).words.length s.S.graph.m) =
      Assn.free (bRay + s.q * s.S.graph.m)
        (l107ChildRayInnerScratch (s.d.sph s.o).words.length s.S.graph.m) by rw [hq_eq])
  -- Pre-prove all side conditions of `l107ChildRayEndsAndInnerSpec`
  have hsc_rim : bSets + 3 * s.S.graph.n + 4 * s.S.graph.m + s.S.graph.n < 2 ^ w := by wr_omega
  have hsc_surv : bSets + 4 * s.S.graph.n + 4 * s.S.graph.m +
      ((s.d.sph s.o).l107PeelSurvKs s.m).length < 2 ^ w := by wr_omega
  have hsc_eCtr : bSets + 3 * s.S.graph.n + 3 * s.S.graph.m + s.S.graph.m < 2 ^ w := by wr_omega
  have hsc_eList : bSets + s.S.graph.n +
      (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length < 2 ^ w := by wr_omega
  have hsc_eInv : bSets + 3 * s.S.graph.n + 2 * s.S.graph.m + s.S.graph.m < 2 ^ w := by wr_omega
  have hsc_rayEnd : hp_1 + 8 +
      (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length +
      (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length + s.nG s.o < 2 ^ w := by wr_omega
  have hsc_masks : bRay + s.q *
      (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length < 2 ^ w := by
    have : s.q * (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length ≤
        (3 * s.n - s.m) * s.S.graph.m := by
      rw [hq_eq]; exact Nat.mul_le_mul_left _ he_le
    wr_omega
  have hsc_scr : bRay + s.q * s.S.graph.m +
      l107ChildRayInnerScratch (s.d.sph s.o).words.length s.S.graph.m < 2 ^ w := by
    rw [← hq_eq]; exact hray_exp
  -- Call `rayInnerP`
  sep_step from s
  -- Re-align `bRay + s.q * nE` back to `bRay + (3 * s.n - s.m) * nE` and fold stage heaps
  sep_apply (show Assn.block (bRay + s.q * s.S.graph.m)
        (l107ChildRayInnerScratch (s.d.sph s.o).words.length s.S.graph.m) =
      Assn.block (bRay + (3 * s.n - s.m) * s.S.graph.m)
        (l107ChildRayInnerScratch (s.d.sph s.o).words.length s.S.graph.m) by rw [hq_eq])
  sep_apply (s3Ray_fold s bRay)
  sep_apply (s3SetsBody_split s bSets).symm
  sep_apply (show l107Stage2SetsBody s bSets *
      Assn.list (bSets + 4 * s.S.graph.n + 4 * s.S.graph.m + 2 * (s.d.sph s.o).words.length)
        [(l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)).length,
         (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o)).length,
         (setList s.S.graph.n (s.d.ctrV s.m s.Z₂ s.side s.o)).length,
         (setList s.S.graph.m (s.d.ctrE s.m s.Z₂ s.side s.o)).length,
         ((s.d.sph s.o).l107PeelSurvKs s.m).length] =
      l107Stage2SetsHeap s bSets from rfl)
  subst hPost
  sep_step

end MinorDecomp
