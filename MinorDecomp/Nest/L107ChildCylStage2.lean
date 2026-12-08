module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Proof of Child Cylinder Core Stage 2 (`L107ChildCylStage2`)

Proves `l107ChildCylStage2_meets`: `l107ChildCylStage2` meets `l107ChildCylStage2Spec w` with
cost `l107ChildCylStage2Cost s.S.graph.n s.S.graph.m (s.d.sph s.o).words.length`, calling
`l107ChildBuildOpeningSets` into `bSets` and copying `vList` and `eList` tightly into `hp + 8`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

private noncomputable def l107Stage2InputsHide (s : L107CylCoreInput)
    (sphP regVP regEP coreVP coreEP z2P sideP : ℕ) : Assn :=
  let B := s.d.sph s.o
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  Assn.list sphP B.words *
  Assn.list regVP (setMask nV (s.d.regV s.m)) *
  Assn.list regEP (setMask nE (s.d.regE s.m)) *
  Assn.list coreVP (setMask nV B.coreV) *
  Assn.list coreEP (setMask nE B.coreE) *
  Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
  Assn.list sideP (sideWords nV s.side)

private noncomputable def l107Stage2PeelRest (s : L107PeelInput) (bPeel : ℕ) (otn : List ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let M_c := s.B.l107PeelMap s.m s.hm
  Assn.free (bPeel + F) (sphLen - F) *
  Assn.free (bPeel + sphLen + F) (sphLen - F) *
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

private lemma l107Stage2Peel_split (s : L107PeelInput) (bPeel : ℕ) (outM inTop otn : List ℕ) :
    l107Stage1PeelHeap s bPeel outM inTop otn =
      Assn.list bPeel outM *
      Assn.list (bPeel + s.B.words.length) inTop *
      l107Stage2PeelRest s bPeel otn := by
  dsimp only [l107Stage1PeelHeap, l107Stage2PeelRest]
  ac_rfl

private noncomputable def l107Stage2SetsRest (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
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
  Assn.free (bSets + vList.length) (nV - vList.length) *
  Assn.free (bSets + nV + eList.length) (nE - eList.length) *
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

private lemma l107Stage2Sets_fold (s : L107CylCoreInput) (bSets : ℕ) :
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let sphLen := (s.d.sph s.o).words.length
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let survKs := (s.d.sph s.o).l107PeelSurvKs s.m
    Assn.list bSets vList * Assn.list (bSets + nV) eList *
    l107Stage2SetsRest s bSets *
    Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
      [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] =
    l107Stage2SetsHeap s bSets := by
  dsimp only [l107Stage2SetsRest, l107Stage2SetsHeap, l107Stage2SetsBody]
  ac_rfl

private noncomputable def l107Stage2CylHide (s : L107CylCoreInput) (cylP : ℕ) : Assn :=
  Assn.list cylP (encodeCylinder s.T s.hR s.arcChoice s.hN s.P)

private noncomputable def l107Stage2VEHide (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
  Assn.list bSets (l107ChildSetList s.S.graph.n (s.d.holeV s.m s.Z₂ s.side s.o)) *
  Assn.list (bSets + s.S.graph.n) (l107ChildSetList s.S.graph.m (s.d.holeE s.m s.Z₂ s.side s.o))

private lemma l107_split_outReg_ve (hp nV nE outReg vLen eLen : ℕ)
    (hv : vLen ≤ nV) (he : eLen ≤ nE) (ho : nV + nE ≤ outReg) :
    Assn.free (hp + 8) outReg =
      Assn.list (hp + 8) (List.replicate vLen 0) *
      Assn.list (hp + 8 + vLen) (List.replicate eLen 0) *
      Assn.free (hp + 8 + vLen + eLen) (outReg - (vLen + eLen)) := by
  rw [l107_free_split_sub (hp + 8) vLen outReg (by wr_omega),
      l107_free_split_sub (hp + 8 + vLen) eLen (outReg - vLen) (by wr_omega),
      Nat.sub_sub, ← mul_assoc]
  rfl

/-! ### Bundled opaque wrapper for `l107ChildBuildOpeningSetsSpec` -/

/-- Bundled pure precondition for calling `l107ChildBuildOpeningSets` from Stage 2. -/
private def S2BSPre (w : ℕ) (s : L107BuildSetsInput) (sphLen : ℕ)
    (gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets : ℕ) : Prop :=
  let B := s.d.sph s.o
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  sphLen = B.words.length ∧ s.S.graph.IsValid ∧ 2 < 2 ^ w ∧
  s.κ.openings + 1 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ nE + 1 < 2 ^ w ∧
  gEdgesP + 2 * nE < 2 ^ w ∧
  regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧
  coreVP + nV < 2 ^ w ∧ coreEP + nE < 2 ^ w ∧
  z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
  sphP + sphLen < 2 ^ w ∧
  bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
  bSets + l107CylSzSets sphLen nV nE < 2 ^ w

/-- Packed input/output heap for `l107ChildBuildOpeningSets` on `bSets` (keeps `sep_frame` to 4
atoms!). -/
private noncomputable def s2BSInHeap (s : L107BuildSetsInput) (sphLen : ℕ)
    (gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets : ℕ) : Assn :=
  let B := s.d.sph s.o
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  Assn.list gEdgesP (s.S.graph.edges.flatMap fun p => [p.1, p.2]) *
  Assn.list regVP (setMask nV (s.d.regV s.m)) *
  Assn.list regEP (setMask nE (s.d.regE s.m)) *
  Assn.list coreVP (setMask nV B.coreV) *
  Assn.list coreEP (setMask nE B.coreE) *
  Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
  Assn.list sideP (sideWords nV s.side) *
  Assn.list sphP B.words *
  Assn.list bPeel s.outM * Assn.list (bPeel + sphLen) s.inTop *
  Assn.free bSets (l107CylSzSets sphLen nV nE)

private noncomputable def s2BSOutHeap (s : L107BuildSetsInput) (sphLen : ℕ)
    (gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets : ℕ) : Assn :=
  let B := s.d.sph s.o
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
  Assn.list gEdgesP (s.S.graph.edges.flatMap fun p => [p.1, p.2]) *
  Assn.list regVP (setMask nV (s.d.regV s.m)) *
  Assn.list regEP (setMask nE (s.d.regE s.m)) *
  Assn.list coreVP (setMask nV B.coreV) *
  Assn.list coreEP (setMask nE B.coreE) *
  Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
  Assn.list sideP (sideWords nV s.side) *
  Assn.list sphP B.words *
  Assn.list bPeel s.outM * Assn.list (bPeel + sphLen) s.inTop *
  Assn.list bSets vList * Assn.list (bSets + nV) eList *
  Assn.free (bSets + vList.length) (nV - vList.length) *
  Assn.free (bSets + nV + eList.length) (nE - eList.length) *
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
  Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) *
  Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
    [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length]

private noncomputable def s2BSWrapSpec (w : ℕ) : Spec (L107BuildSetsInput × ℕ) where
  pre := fun ⟨s, sphLen⟩ args =>
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    ⨆ (gEdgesP : ℕ) (regVP : ℕ) (regEP : ℕ) (coreVP : ℕ) (coreEP : ℕ)
      (z2P : ℕ) (sideP : ℕ) (sphP : ℕ) (bPeel : ℕ) (bSets : ℕ),
      ⌜args = [nV, nE, s.m, s.n, s.o.1, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
               sphP, bPeel, bPeel + sphLen, bSets, bSets + nV, bSets + nV + nE,
               bSets + 2 * nV + nE, bSets + 2 * nV + 2 * nE, bSets + 3 * nV + 2 * nE,
               bSets + 3 * nV + 3 * nE, bSets + 3 * nV + 4 * nE, bSets + 4 * nV + 4 * nE,
               bSets + 4 * nV + 4 * nE + sphLen, bSets + 4 * nV + 4 * nE + 2 * sphLen,
               bSets + 4 * nV + 4 * nE + 2 * sphLen + 5] ∧
        S2BSPre w s sphLen gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets⌝ *
      s2BSInHeap s sphLen gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets *
      $ (l107ChildBuildSetsCost nV nE sphLen : ℤ)
  post := fun ⟨s, sphLen⟩ args ret =>
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    ⨆ (gEdgesP : ℕ) (regVP : ℕ) (regEP : ℕ) (coreVP : ℕ) (coreEP : ℕ)
      (z2P : ℕ) (sideP : ℕ) (sphP : ℕ) (bPeel : ℕ) (bSets : ℕ),
      ⌜args = [nV, nE, s.m, s.n, s.o.1, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
               sphP, bPeel, bPeel + sphLen, bSets, bSets + nV, bSets + nV + nE,
               bSets + 2 * nV + nE, bSets + 2 * nV + 2 * nE, bSets + 3 * nV + 2 * nE,
               bSets + 3 * nV + 3 * nE, bSets + 3 * nV + 4 * nE, bSets + 4 * nV + 4 * nE,
               bSets + 4 * nV + 4 * nE + sphLen, bSets + 4 * nV + 4 * nE + 2 * sphLen,
               bSets + 4 * nV + 4 * nE + 2 * sphLen + 5] ∧ ret = 0⌝ *
      s2BSOutHeap s sphLen gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets

private lemma l107Stage2_wrap_buildSets {w : ℕ} {p : Program} {buildSetsP : ℕ}
    (hSets : Meets w p buildSetsP (l107ChildBuildOpeningSetsSpec w)) :
    Meets w p buildSetsP (s2BSWrapSpec w) := by
  obtain ⟨body, hbody, htri⟩ := hSets
  refine ⟨body, hbody, fun ⟨s, sphLen⟩ args => ?_⟩
  simp only [s2BSWrapSpec, Assn.mul_iSup]
  refine Tri.exists_pre fun gEdgesP => Tri.exists_pre fun regVP => Tri.exists_pre fun regEP =>
    Tri.exists_pre fun coreVP => Tri.exists_pre fun coreEP => Tri.exists_pre fun z2P =>
    Tri.exists_pre fun sideP => Tri.exists_pre fun sphP => Tri.exists_pre fun bPeel =>
    Tri.exists_pre fun bSets => ?_
  refine Tri.mono_pre (P := fun ρ =>
      ⌜args = [s.S.graph.n, s.S.graph.m, s.m, s.n, s.o.1, gEdgesP, regVP, regEP, coreVP, coreEP,
               z2P, sideP, sphP, bPeel, bPeel + sphLen, bSets, bSets + s.S.graph.n,
               bSets + s.S.graph.n + s.S.graph.m, bSets + 2 * s.S.graph.n + s.S.graph.m,
               bSets + 2 * s.S.graph.n + 2 * s.S.graph.m, bSets + 3 * s.S.graph.n + 2 * s.S.graph.m,
               bSets + 3 * s.S.graph.n + 3 * s.S.graph.m, bSets + 3 * s.S.graph.n + 4 * s.S.graph.m,
               bSets + 4 * s.S.graph.n + 4 * s.S.graph.m,
               bSets + 4 * s.S.graph.n + 4 * s.S.graph.m + sphLen,
               bSets + 4 * s.S.graph.n + 4 * s.S.graph.m + 2 * sphLen,
               bSets + 4 * s.S.graph.n + 4 * s.S.graph.m + 2 * sphLen + 5] ∧
        S2BSPre w s sphLen gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets⌝ *
      (⌜ρ = argRegs args⌝ *
        s2BSInHeap s sphLen gEdgesP regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets *
        $ (l107ChildBuildSetsCost s.S.graph.n s.S.graph.m sphLen : ℤ)))
    (Tri.pure_pre fun ⟨hargs, hpre⟩ => ?_) (fun ρ => le_of_eq (by ac_rfl))
  rcases hpre with ⟨hsphLen, hGv, hw2, hkop, hnV1, hnE1, hgeP, hregVP, hregEP, hcoreVP, hcoreEP,
    hz2P, hsideP, hsphP, hbPeel, hbSets⟩
  subst hsphLen
  let B := s.d.sph s.o
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nC := B.cells.length
  let sphLen := B.words.length
  have hF : B.M.F ≤ sphLen := by have := B.sph_F_le_words; wr_omega
  have hC : nC ≤ sphLen := by have := B.sph_cells_le_words; wr_omega
  have hbase := htri s args
  let fr : Assn :=
    Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC) *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC)
  have hfr := Tri.frame (R := fr) hbase
  refine (hfr.mono_pre fun ρ => ?_).mono_post fun o _ => ?_
  · dsimp only [l107ChildBuildOpeningSetsSpec, s2BSInHeap]
    have hsp : Assn.free bSets (l107CylSzSets sphLen nV nE) =
        Assn.free bSets nV * Assn.free (bSets + nV) nE *
        Assn.free (bSets + nV + nE) nV * Assn.free (bSets + 2 * nV + nE) nE *
        Assn.free (bSets + 2 * nV + 2 * nE) nV * Assn.free (bSets + 3 * nV + 2 * nE) nE *
        Assn.free (bSets + 3 * nV + 3 * nE) nE * Assn.free (bSets + 3 * nV + 4 * nE) nV *
        Assn.free (bSets + 4 * nV + 4 * nE) nC *
        Assn.free (bSets + 4 * nV + 4 * nE + sphLen) nC *
        Assn.free (bSets + 4 * nV + 4 * nE + 2 * sphLen) 5 *
        Assn.free (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) *
        fr := by
      rw [l107_split_sets bSets sphLen nV nE,
          l107_free_split_sub (bSets + 4 * nV + 4 * nE) nC sphLen hC,
          l107_free_split_sub (bSets + 4 * nV + 4 * nE + sphLen) nC sphLen hC]
      dsimp only [fr]; ac_rfl
    rw [hsp]
    have hside :
        args = [nV, nE, s.m, s.n, s.o.1, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
          sphP, bPeel, bPeel + sphLen, bSets, bSets + nV, bSets + nV + nE,
          bSets + 2 * nV + nE, bSets + 2 * nV + 2 * nE, bSets + 3 * nV + 2 * nE,
          bSets + 3 * nV + 3 * nE, bSets + 3 * nV + 4 * nE, bSets + 4 * nV + 4 * nE,
          bSets + 4 * nV + 4 * nE + sphLen, bSets + 4 * nV + 4 * nE + 2 * sphLen,
          bSets + 4 * nV + 4 * nE + 2 * sphLen + 5] ∧
        s.S.graph.IsValid ∧ 2 < 2 ^ w ∧
        s.κ.openings + 1 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ nE + 1 < 2 ^ w ∧
        gEdgesP + 2 * nE < 2 ^ w ∧
        regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧
        coreVP + nV < 2 ^ w ∧ coreEP + nE < 2 ^ w ∧
        z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
        sphP + sphLen < 2 ^ w ∧
        bPeel + B.M.F < 2 ^ w ∧ bPeel + sphLen + B.M.F < 2 ^ w ∧
        bSets + nV < 2 ^ w ∧ bSets + nV + nE < 2 ^ w ∧
        bSets + nV + nE + nV < 2 ^ w ∧ bSets + 2 * nV + nE + nE < 2 ^ w ∧
        bSets + 2 * nV + 2 * nE + nV < 2 ^ w ∧ bSets + 3 * nV + 2 * nE + nE < 2 ^ w ∧
        bSets + 3 * nV + 3 * nE + nE < 2 ^ w ∧ bSets + 3 * nV + 4 * nE + nV < 2 ^ w ∧
        bSets + 4 * nV + 4 * nE + nC < 2 ^ w ∧ bSets + 4 * nV + 4 * nE + sphLen + nC < 2 ^ w ∧
        bSets + 4 * nV + 4 * nE + 2 * sphLen + 5 < 2 ^ w ∧
        bSets + 4 * nV + 4 * nE + 2 * sphLen + 5 + l107ChildBuildSetsScratch nV nE sphLen < 2 ^ w := by
      change bPeel + (17 * sphLen + 3) < 2 ^ w at hbPeel
      change bSets + (4 * nV + 4 * nE + 2 * sphLen + 5 + l107ChildBuildSetsScratch nV nE sphLen) < 2 ^ w at hbSets
      exact ⟨hargs, hGv, hw2, hkop, hnV1, hnE1, hgeP, hregVP, hregEP, hcoreVP, hcoreEP,
        hz2P, hsideP, hsphP, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
        by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
      (le_iSup_of_le gEdgesP <| le_iSup_of_le regVP <| le_iSup_of_le regEP <|
       le_iSup_of_le coreVP <| le_iSup_of_le coreEP <| le_iSup_of_le z2P <|
       le_iSup_of_le sideP <| le_iSup_of_le sphP <| le_iSup_of_le bPeel <|
       le_iSup_of_le (bPeel + sphLen) <| le_iSup_of_le bSets <| le_iSup_of_le (bSets + nV) <|
       le_iSup_of_le (bSets + nV + nE) <| le_iSup_of_le (bSets + 2 * nV + nE) <|
       le_iSup_of_le (bSets + 2 * nV + 2 * nE) <| le_iSup_of_le (bSets + 3 * nV + 2 * nE) <|
       le_iSup_of_le (bSets + 3 * nV + 3 * nE) <| le_iSup_of_le (bSets + 3 * nV + 4 * nE) <|
       le_iSup_of_le (bSets + 4 * nV + 4 * nE) <| le_iSup_of_le (bSets + 4 * nV + 4 * nE + sphLen) <|
       le_iSup_of_le (bSets + 4 * nV + 4 * nE + 2 * sphLen) <|
       le_iSup_of_le (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) le_rfl)) le_rfl)
    refine le_trans (Assn.le_pure_mul hside le_rfl) ?_
    sep_entail
  · dsimp only [l107ChildBuildOpeningSetsSpec]
    simp only [Assn.iSup_mul]
    refine iSup_le fun a1 => iSup_le fun a2 => iSup_le fun a3 => iSup_le fun a4 =>
      iSup_le fun a5 => iSup_le fun a6 => iSup_le fun a7 => iSup_le fun a8 =>
      iSup_le fun a9 => iSup_le fun a10 => iSup_le fun a11 => iSup_le fun a12 =>
      iSup_le fun a13 => iSup_le fun a14 => iSup_le fun a15 => iSup_le fun a16 =>
      iSup_le fun a17 => iSup_le fun a18 => iSup_le fun a19 => iSup_le fun a20 =>
      iSup_le fun a21 => iSup_le fun a22 => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha, hret⟩ => ?_
    rw [hargs] at ha
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22⟩ := ha
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
    refine le_iSup_of_le gEdgesP <| le_iSup_of_le regVP <| le_iSup_of_le regEP <|
      le_iSup_of_le coreVP <| le_iSup_of_le coreEP <| le_iSup_of_le z2P <|
      le_iSup_of_le sideP <| le_iSup_of_le sphP <| le_iSup_of_le bPeel <| le_iSup_of_le bSets ?_
    refine Assn.le_pure_mul ⟨hargs, hret⟩ ?_
    dsimp only [s2BSOutHeap, fr]
    sep_entail

/-- Stage 2 (`l107ChildCylStage2`) meets `l107ChildCylStage2Spec w`. -/
public theorem l107ChildCylStage2_meets {w : ℕ} {p : Program} {f buildSetsP copyP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage2 buildSetsP copyP))
    (hSets : Meets w p buildSetsP (l107ChildBuildOpeningSetsSpec w))
    (hCopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((l107ChildCylStage2Spec w).withCost fun s _ =>
      l107ChildCylStage2Cost s.S.graph.n s.S.graph.m (s.d.sph s.o).words.length) := by
  have hSetsW := l107Stage2_wrap_buildSets hSets
  clear hSets
  sep_enter s with hGv hv hw2 hkop hnV1 hnE1 hcylP hsphP hregVP hregEP hcoreVP hcoreEP
    hz2P hsideP hbPeel hbSets hhp
  dsimp only [l107ChildCylStage2Cost] at *
  have hmeta := l107_cyl_meta_get s.T s.hR s.arcChoice s.hN s.P
  have hp1_get : (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).getD 2 0 =
      partStart (cylParts s.T s.hR s.arcChoice s.hN s.P) 1 := hmeta.2.1
  have hp1_lt : 2 < (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length := by
    have := hmeta.2.2.2.2.2.2.1; wr_omega
  have hp1_add : partStart (cylParts s.T s.hR s.arcChoice s.hN s.P) 1 + 2 + 2 * s.S.graph.m ≤
      (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length := by
    have h1 : 1 < (cylParts s.T s.hR s.arcChoice s.hN s.P).length := by rw [cylParts_length]; wr_omega
    have hle := partStart_add_le (cylParts s.T s.hR s.arcChoice s.hN s.P) h1
    rw [cylParts_getD_graph] at hle
    have hfm : (s.S.graph.edges.flatMap fun p => [p.1, p.2]).length = 2 * s.S.graph.m := by
      dsimp only [Graph.m]
      induction s.S.graph.edges with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
    have hgl : s.S.graph.encode.length = 2 + 2 * s.S.graph.m := by
      simp only [Graph.encode, encPairs, List.length_cons, hfm]; wr_omega
    change _ ≤ (encParts (cylParts s.T s.hR s.arcChoice s.hN s.P)).length; wr_omega
  clear hmeta
  wr_set p1v := partStart (cylParts s.T s.hR s.arcChoice s.hN s.P) 1 with hp1v
  wr_set cylW := encodeCylinder s.T s.hR s.arcChoice s.hN s.P with hcylW
  wr_set cylLen := cylW.length with hcylLen
  wr_set sphW := (s.d.sph s.o).words with hsphW
  wr_set sphLen := sphW.length with hsphLen
  wr_set nV := s.S.graph.n with hnV
  wr_set nE := s.S.graph.m with hnE
  wr_set outReg := s.outReg with houtReg
  have houtReg_ge : nV + nE ≤ outReg := by
    rw [houtReg]; dsimp only [L107CylCoreInput.outReg]; wr_omega
  clear_value p1v cylW cylLen sphW sphLen nV nE outReg
  have hbPeel' : bPeel + (17 * sphLen + 3) < 2 ^ w := hbPeel
  have hbSets' : bSets + (4 * nV + 4 * nE + 2 * sphLen + 5 + 32 * (nV + nE + sphLen + 1)) < 2 ^ w := hbSets
  have hw37 : 37 < 2 ^ w := by wr_omega
  -- Hide all non-cylP Assn.lists before `p1 := mem[cylP + 2]`
  sep_apply (show Assn.list sphP sphW *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list coreVP (setMask nV (s.d.sph s.o).coreV) *
      Assn.list coreEP (setMask nE (s.d.sph s.o).coreE) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) =
      l107Stage2InputsHide s sphP regVP regEP coreVP coreEP z2P sideP by
    rw [hsphW, hnV, hnE]; rfl)
  -- Step 1: p1 := mem[cylP + 2], then compute all 15 offset expressions cleanly!
  have hcyl2_lt : 2 < cylW.length := by rw [← hcylLen]; exact hp1_lt
  have hcyl2 : cylW[2]'hcyl2_lt = p1v := by
    rw [← List.getD_eq_getElem cylW 0 hcyl2_lt, hp1_get]
  sep_step
  rw [hcyl2]
  clear hcyl2 hcyl2_lt hp1_get hp1_lt
  sep_step; subst gEdgesP
  sep_step; sep_step; sep_step; sep_step
  sep_step; subst vCtrP
  sep_step; subst eCtrP
  sep_step; subst vInvP
  sep_step; subst eInvP
  sep_step; subst eCtrMaskP
  sep_step; subst rimSP
  sep_step; subst survKsP
  sep_step; subst isIntP
  sep_step; subst setsResP
  sep_step; subst setsScrP
  -- Focus cylP on gEdges, pack into s2BSInHeap (1 single atom!), call buildSetsP!
  have hfoc := l107_cyl_focus_gEdges s.T s.hR s.arcChoice s.hN s.P cylP
  dsimp only at hfoc
  rw [← hp1v, ← hcylW, ← hnV, ← hnE] at hfoc
  sep_apply hfoc
  have hpeelSp := l107Stage2Peel_split s.toPeelInput bPeel outM inTop otn
  change l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn =
    Assn.list bPeel outM * Assn.list (bPeel + (s.d.sph s.o).words.length) inTop *
    l107Stage2PeelRest s.toPeelInput bPeel otn at hpeelSp
  rw [← hsphW, ← hsphLen] at hpeelSp
  sep_apply hpeelSp
  let bsIn : L107BuildSetsInput :=
    { D := s.D, p := s.p, n := s.n, S := s.S, R := s.R, T := s.T, hR := s.hR,
      arcChoice := s.arcChoice, s := s.s, C := s.C, hN := s.hN, K := s.K, P := s.P,
      c := s.c, κ := s.κ, r := s.r, blk := s.blk, L := s.L, Gd := s.Gd, gpairs := s.gpairs,
      nG := s.nG, gap := s.gap, d := s.d, m := s.m, q := s.q, hmq := s.hmq,
      Z₂ := s.Z₂, side := s.side, hA := s.hA, o := s.o, outM := outM, inTop := inTop,
      houtM_len := hv.1, houtM_iff := hv.2.1, houtM_01 := hv.2.2.1,
      hinTop_len := hv.2.2.2.1, hinTop_iff := hv.2.2.2.2.1, hinTop_01 := hv.2.2.2.2.2.1 }
  sep_apply (show Assn.list (cylP + p1v + 2) (s.S.graph.edges.flatMap fun p => [p.1, p.2]) *
      l107Stage2InputsHide s sphP regVP regEP coreVP coreEP z2P sideP *
      Assn.list bPeel outM * Assn.list (bPeel + sphLen) inTop *
      Assn.free bSets (l107CylSzSets sphLen nV nE) =
      s2BSInHeap bsIn sphLen (cylP + p1v + 2) regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets by
    rw [hnV, hnE]; dsimp only [l107Stage2InputsHide, s2BSInHeap, bsIn]; ac_rfl)
  have hpre : S2BSPre w bsIn sphLen (cylP + p1v + 2) regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets :=
    ⟨by rw [hsphLen, hsphW], hGv, hw2, hkop, by rw [← hnV]; exact hnV1, by rw [← hnE]; exact hnE1,
     by rw [← hnE]; wr_omega, by rw [← hnV]; exact hregVP, by rw [← hnE]; exact hregEP,
     by rw [← hnV]; exact hcoreVP, by rw [← hnE]; exact hcoreEP,
     by rw [← hnV]; exact hz2P, by rw [← hnV]; exact hsideP, hsphP, hbPeel,
     by rw [← hnV, ← hnE]; exact hbSets⟩
  have hbn : nV = bsIn.S.graph.n := hnV
  have hbm : nE = bsIn.S.graph.m := hnE
  sep_step from (bsIn, sphLen)
  clear hSetsW hpre hbn hbm hp1_add hGv hkop hnV1 hnE1
  -- Unpack s2BSOutHeap directly into restored inputs + l107Stage2SetsRest + vList/eList + setsResP!
  sep_apply (show s2BSOutHeap bsIn sphLen (cylP + p1v + 2) regVP regEP coreVP coreEP z2P sideP sphP bPeel bSets =
      Assn.list (cylP + p1v + 2) (s.S.graph.edges.flatMap fun p => [p.1, p.2]) *
      l107Stage2InputsHide s sphP regVP regEP coreVP coreEP z2P sideP *
      Assn.list bPeel outM * Assn.list (bPeel + sphLen) inTop *
      l107Stage2VEHide s bSets *
      l107Stage2SetsRest s bSets *
      Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
        [(l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)).length,
         (l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)).length,
         (setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)).length,
         (setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)).length,
         ((s.d.sph s.o).l107PeelSurvKs s.m).length] by
    rw [hsphLen, hsphW, hnV, hnE]
    dsimp only [s2BSOutHeap, l107Stage2InputsHide, l107Stage2VEHide, l107Stage2SetsRest, bsIn]
    ac_rfl)
  sep_apply hfoc.symm
  clear hfoc
  sep_apply (show Assn.list cylP cylW = l107Stage2CylHide s cylP by rw [hcylW]; rfl)
  sep_apply hpeelSp.symm
  clear hpeelSp
  -- Read vLen and eLen from setsResP (ONLY setsResP is an Assn.list in heap!)
  sep_step; sep_step
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hvLen heLen
  subst vLen eLen
  -- Unwrap vList & eList behind opaque variables, split outReg, call copyP twice!
  wr_set vL := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o) with hvL_def
  wr_set eL := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o) with heL_def
  have hvL_le : vL.length ≤ nV := by
    rw [hvL_def]; exact (List.length_filter_le _ _).trans (by simp)
  have heL_le : eL.length ≤ nE := by
    rw [heL_def]; exact (List.length_filter_le _ _).trans (by simp)
  clear_value vL eL
  sep_apply (show l107Stage2VEHide s bSets =
      Assn.list bSets vL * Assn.list (bSets + nV) eL by rw [hvL_def, heL_def, hnV, hnE]; rfl)
  sep_apply (l107_split_outReg_ve hp_1 nV nE outReg vL.length eL.length hvL_le heL_le houtReg_ge)
  sep_step from (vL, List.replicate vL.length 0)
  sep_step from (eL, List.replicate eL.length 0)
  -- Fold l107Stage2SetsHeap and restore cylP + inputs
  have hsetsFold := l107Stage2Sets_fold s bSets
  dsimp only at hsetsFold
  rw [← hsphW, ← hsphLen, ← hnV, ← hnE, ← hvL_def, ← heL_def] at hsetsFold
  sep_apply hsetsFold
  clear hsetsFold
  sep_apply (show l107Stage2CylHide s cylP = Assn.list cylP cylW by rw [hcylW]; rfl)
  sep_apply (show l107Stage2InputsHide s sphP regVP regEP coreVP coreEP z2P sideP =
      Assn.list sphP sphW *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list coreVP (setMask nV (s.d.sph s.o).coreV) *
      Assn.list coreEP (setMask nE (s.d.sph s.o).coreE) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) by rw [hsphW, hnV, hnE]; rfl)
  rw [show bsIn.S.graph.n = nV from hnV.symm, show bsIn.S.graph.m = nE from hnE.symm]
  have hcred : (0 : ℤ) ≤ ↑(l107ChildBuildSetsCost nV nE sphLen + 17 * nV + 17 * nE + 300) - 133 -
      ↑(l107ChildBuildSetsCost nV nE sphLen) - 39 - ↑(17 * vL.length + 10) - 7 -
      ↑(17 * eL.length + 10) - 9 := by wr_omega
  clear hvL_le heL_le houtReg_ge hbPeel hbPeel' hbSets hbSets' hw37 hregVP hregEP hcoreVP hcoreEP
    hz2P hsideP hcylP hsphP hhp hw2 hCopy
  subst hsphLen hcylLen hcylW hsphW hvL_def heL_def hnV hnE houtReg
  sep_step

end MinorDecomp
