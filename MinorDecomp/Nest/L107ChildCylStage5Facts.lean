module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Plain Specification and Heap-Split Helpers for Stage 5 (`L107ChildCylStage5Facts`)

Contains the plain-variable specification `s5PlainSpec`, its symbolic-execution proof
`s5Plain_meets`, the stage-heap split lemmas (`s5_split_load`, `s5_split_peel`, `s5_split_sets`,
`s5_split_maps`), the output-buffer split lemma (`s5_free_out_split`), and the plain-variable
AC rearrangement lemmas used by `L107ChildCylStage5`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Plain-variable specification and proof for `l107ChildCylStage5` -/

@[expose] public section

/-- Plain-variable input record for `l107ChildCylStage5`. -/
structure S5Plain where
  p03In : L107EmitP0To3Input
  n : ℕ
  m : ℕ
  nV : ℕ
  nE : ℕ
  sphLen : ℕ
  p1 : ℕ
  cylPre : List ℕ
  meta0 : ℕ
  meta1 : ℕ
  meta2 : ℕ
  meta5 : ℕ
  Ftr : ℕ
  budget : ℕ

/-- Plain-variable specification of `l107ChildCylStage5`, owning only the slices touched by Stage 5.
-/
def s5PlainSpec (w : ℕ) : Spec S5Plain where
  pre := fun x args =>
    let p03 := x.p03In
    let sphW := encParts p03.sphParts
    let gFlat := p03.gEdges.flatMap fun p => [p.1, p.2]
    let ps := l107CylP0To3Parts p03
    let hdrLen := p03.nParts + 2
    let nSurv := p03.survKs.length
    let Fc := p03.rcT0.length
    let cap := 3 * x.sphLen + 4
    ⨆ (cylP : ℕ) (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ) (hp : ℕ),
      let outP := hp + 8 + p03.vLen + p03.eList.length + p03.nG
      ⌜args = [x.n, x.m, p03.rev.toNat, x.nV, x.nE, p03.nG, cylP, sphP, x.sphLen,
               bLoad, bPeel, bSets, bMaps, hp] ∧
        2 < x.cylPre.length ∧ x.cylPre.getD 2 0 = x.p1 ∧
        2 < 2 ^ w ∧ 3 * x.n < 2 ^ w ∧ x.m + p03.q = 3 * x.n ∧
        p03.nParts = 9 + 3 * p03.q + 2 * p03.nG + (1 + nSurv) ∧
        cylP + x.cylPre.length < 2 ^ w ∧
        cylP + x.p1 + 2 + gFlat.length < 2 ^ w ∧
        sphP + sphW.length < 2 ^ w ∧
        bLoad + 6 * x.sphLen + 6 < 2 ^ w ∧
        bPeel + 7 * x.sphLen + 3 < 2 ^ w ∧
        bPeel + 2 * x.sphLen + p03.otn.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen + 5 < 2 ^ w ∧
        bSets + x.nV + p03.eList.length < 2 ^ w ∧
        bSets + x.nV + x.nE + p03.vCtr.length < 2 ^ w ∧
        bSets + 2 * x.nV + x.nE + p03.eCtr.length < 2 ^ w ∧
        bSets + 2 * x.nV + 2 * x.nE + p03.vInv.length < 2 ^ w ∧
        bSets + 3 * x.nV + 2 * x.nE + p03.eInv.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + nSurv < 2 ^ w ∧
        bMaps + 6 * x.sphLen + 4 * cap + 2 < 2 ^ w ∧
        bMaps + p03.top.length < 2 ^ w ∧
        bMaps + x.sphLen + p03.ctrPorts.length < 2 ^ w ∧
        outP + hdrLen + p03.bodyCap < 2 ^ w ∧
        p03.rcT1.length = Fc ∧ p03.rcT2.length = Fc ∧ p03.rcLab.length = Fc ∧
        ps.flatten.length ≤ p03.bodyCap ∧
        (∀ e ∈ p03.eList, e < p03.gEdges.length ∧
          (p03.gEdges.getD e (0, 0)).1 < p03.vInv.length ∧
          (p03.gEdges.getD e (0, 0)).2 < p03.vInv.length) ∧
        (∀ v ∈ p03.top, v < p03.vInv.length) ∧
        (∀ v ∈ p03.ctrPorts, v < p03.vInv.length) ∧
        (∀ v ∈ p03.vCtr, v < p03.vInv.length) ∧
        (∀ e ∈ p03.eCtr, e < p03.eInv.length) ∧
        (∀ k ∈ p03.survKs,
          k < p03.nCells ∧ k < p03.cells.length ∧
          3 + p03.nCells + k < p03.sphParts.length ∧
          p03.sphParts.getD (3 + k) [] = (p03.cells.getD k ⟨[], [], [], 0⟩).encode ∧
          0 < (p03.sphParts.getD (3 + p03.nCells + k) []).length ∧
          (p03.sphParts.getD (3 + p03.nCells + k) []).getD 0 0 < p03.otn.length ∧
          (∀ v ∈ (p03.cells.getD k ⟨[], [], [], 0⟩).ports, v < p03.vInv.length) ∧
          (∀ v ∈ (p03.cells.getD k ⟨[], [], [], 0⟩).verts, v < p03.vInv.length) ∧
          (∀ e ∈ (p03.cells.getD k ⟨[], [], [], 0⟩).edges, e < p03.eInv.length)) ∧
        l107EmitCylP0To3Cost p03.eList.length p03.top.length Fc p03.ctrPorts.length
          p03.vCtr.length p03.eCtr.length
          (l107SurvCellsOut p03.sphParts p03.nCells p03.cells p03.survKs
            p03.otn p03.vInv p03.eInv).length nSurv + 400 ≤ x.budget⌝ *
      Assn.list cylP x.cylPre *
      Assn.list (cylP + x.p1 + 2) gFlat *
      Assn.list sphP sphW *
      Assn.list (bLoad + 6 * x.sphLen) [x.meta0, x.meta1, x.meta2, p03.nCells, p03.top.length, x.meta5] *
      Assn.list (bPeel + 2 * x.sphLen) p03.otn *
      Assn.list (bPeel + 3 * x.sphLen) p03.rcT0 *
      Assn.list (bPeel + 4 * x.sphLen) p03.rcT1 *
      Assn.list (bPeel + 5 * x.sphLen) p03.rcT2 *
      Assn.list (bPeel + 7 * x.sphLen) [Fc, p03.outerF, p03.ctrF] *
      Assn.list (bSets + x.nV) p03.eList *
      Assn.list (bSets + x.nV + x.nE) p03.vCtr *
      Assn.list (bSets + 2 * x.nV + x.nE) p03.eCtr *
      Assn.list (bSets + 2 * x.nV + 2 * x.nE) p03.vInv *
      Assn.list (bSets + 3 * x.nV + 2 * x.nE) p03.eInv *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE) p03.survKs *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [p03.vLen, p03.eList.length, p03.vCtr.length, p03.eCtr.length, nSurv] *
      Assn.list bMaps p03.top *
      Assn.list (bMaps + x.sphLen) p03.ctrPorts *
      Assn.list (bMaps + 2 * x.sphLen) p03.rcLab *
      Assn.list (bMaps + 6 * x.sphLen + 4 * cap) [p03.ctrPorts.length, x.Ftr] *
      Assn.free outP 6 *
      Assn.free (outP + hdrLen) p03.bodyCap *
      $ (x.budget : ℤ)
  post := fun x args ret =>
    let p03 := x.p03In
    let sphW := encParts p03.sphParts
    let gFlat := p03.gEdges.flatMap fun p => [p.1, p.2]
    let ps := l107CylP0To3Parts p03
    let hdrLen := p03.nParts + 2
    let nSurv := p03.survKs.length
    let Fc := p03.rcT0.length
    let cap := 3 * x.sphLen + 4
    ⨆ (cylP : ℕ) (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ) (hp : ℕ),
      let outP := hp + 8 + p03.vLen + p03.eList.length + p03.nG
      ⌜args = [x.n, x.m, p03.rev.toNat, x.nV, x.nE, p03.nG, cylP, sphP, x.sphLen,
               bLoad, bPeel, bSets, bMaps, hp] ∧
        ret = hdrLen + ps.flatten.length⌝ *
      Assn.list cylP x.cylPre *
      Assn.list (cylP + x.p1 + 2) gFlat *
      Assn.list sphP sphW *
      Assn.list (bLoad + 6 * x.sphLen) [x.meta0, x.meta1, x.meta2, p03.nCells, p03.top.length, x.meta5] *
      Assn.list (bPeel + 2 * x.sphLen) p03.otn *
      Assn.list (bPeel + 3 * x.sphLen) p03.rcT0 *
      Assn.list (bPeel + 4 * x.sphLen) p03.rcT1 *
      Assn.list (bPeel + 5 * x.sphLen) p03.rcT2 *
      Assn.list (bPeel + 7 * x.sphLen) [Fc, p03.outerF, p03.ctrF] *
      Assn.list (bSets + x.nV) p03.eList *
      Assn.list (bSets + x.nV + x.nE) p03.vCtr *
      Assn.list (bSets + 2 * x.nV + x.nE) p03.eCtr *
      Assn.list (bSets + 2 * x.nV + 2 * x.nE) p03.vInv *
      Assn.list (bSets + 3 * x.nV + 2 * x.nE) p03.eInv *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE) p03.survKs *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [p03.vLen, p03.eList.length, p03.vCtr.length, p03.eCtr.length, nSurv] *
      Assn.list bMaps p03.top *
      Assn.list (bMaps + x.sphLen) p03.ctrPorts *
      Assn.list (bMaps + 2 * x.sphLen) p03.rcLab *
      Assn.list (bMaps + 6 * x.sphLen + 4 * cap) [p03.ctrPorts.length, x.Ftr] *
      (outP ↦ p03.nParts) * (outP + 1 ↦ hdrLen) *
      Assn.list (outP + 2) (partEnds hdrLen ps) *
      Assn.list (outP + hdrLen) ps.flatten *
      Assn.free (outP + hdrLen + ps.flatten.length) (p03.bodyCap - ps.flatten.length)

end

attribute [local irreducible] l107EmitCylP0To3Cost

public section

set_option maxHeartbeats 800000 in
/-- `l107ChildCylStage5` meets the plain-variable specification `s5PlainSpec w`. -/
theorem s5Plain_meets {w : ℕ} {p : Program} {f emitP03P : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage5 emitP03P))
    (hE03 : Meets w p emitP03P ((l107EmitCylP0To3Spec w).withCost fun s _ =>
      l107EmitCylP0To3Cost s.eList.length s.top.length s.rcT0.length s.ctrPorts.length
        s.vCtr.length s.eCtr.length
        (l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv).length
        s.survKs.length)) :
    Meets w p f (s5PlainSpec w) := by
  sep_enter x with hcylPre2 hcylGet2 hw2 h3nW hmq hnPartsEq hcylPreW hgFlatW hsphW hbLoadW
    hbPeelW hotnW hbSetsW heListW hvCtrW heCtrW hvInvW heInvW hsurvKsW hbMapsW htopW hctrPW
    houtW hrcT1 hrcT2 hrcLab hcapP03 heListDom htopDom hctrPDom hvCtrDom heCtrDom hsurvDom hcost
  rcases x with ⟨p03, n, m, nV, nE, sphLen, p1v, cylPre, meta0, meta1, meta2, meta5, Ftr, budget⟩
  dsimp only at *
  generalize hPost : (fun (o : Outcome) (_ : Regs) => _) = postFn
  have hget2 : cylPre[2]'hcylPre2 = p1v := by
    rw [← List.getD_eq_getElem cylPre 0 hcylPre2]; exact hcylGet2
  sep_step; rw [hget2]
  sep_step; subst gEdgesP
  sep_step; subst metaP
  sep_step; subst nCells
  sep_step; subst topLen
  sep_step; subst otnP
  sep_step; subst mT0P
  sep_step; subst mT1P
  sep_step; subst mT2P
  sep_step; subst peelResP
  sep_step; subst Fc
  sep_step; subst outerF
  sep_step; subst ctrF
  sep_step
  sep_step; subst vCtrP
  sep_step; subst eCtrP
  sep_step; subst vInvP
  sep_step; subst eInvP
  sep_step; subst survKsP
  sep_step; subst setsResP
  sep_step; subst vLen
  sep_step; subst eLen
  sep_step; subst vCtrLen
  sep_step; subst eCtrLen
  sep_step; subst nSurv
  sep_step; subst cap
  sep_step
  sep_step
  sep_step; subst rcLabP
  sep_step; subst res2P
  sep_step; subst ctrPortsLen
  sep_step; subst q
  have hqEq : 3 * n - m = p03.q := by wr_omega
  rw [hqEq]
  sep_step; subst nParts
  have hnPEq : 9 + 3 * p03.q + 2 * p03.nG + 1 + p03.survKs.length = p03.nParts := by wr_omega
  rw [hnPEq]
  sep_step; subst outP
  sep_step from p03
  sep_step
  subst hPost
  sep_exists cylP, sphP, bLoad, bPeel, bSets, bMaps, hp_1

/-! ## 2. Stage-heap split lemmas and AC helpers for Stage 5 -/

/-- Untouched part of `l107Stage1LoadHeap` framed across Stage 5. -/
noncomputable def s5LoadRest (s : L107PeelInput) (bLoad : ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let topW := (s.B.Γ (BandSphere.top s.n)).map Fin.val
  let mW := s.mCycWords
  (Assn.list bLoad (mapT0Table s.B.M.toMap) * Assn.free (bLoad + F) (sphLen - F)) *
  (Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) * Assn.free (bLoad + sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) * Assn.free (bLoad + 2 * sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc s.B.M) * Assn.free (bLoad + 3 * sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 4 * sphLen) topW * Assn.free (bLoad + 4 * sphLen + topW.length) (sphLen - topW.length)) *
  (Assn.list (bLoad + 5 * sphLen) mW * Assn.free (bLoad + 5 * sphLen + mW.length) (sphLen - mW.length))

lemma s5_split_load (s : L107PeelInput) (bLoad : ℕ) :
    l107Stage1LoadHeap s bLoad =
      s5LoadRest s bLoad *
      Assn.list (bLoad + 6 * s.B.words.length)
        [s.B.M.F, s.B.fOpen.1, s.B.fOut.1, s.B.cells.length,
          ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length, s.mCycWords.length] := by
  unfold l107Stage1LoadHeap s5LoadRest; rfl

/-- Untouched part of `l107Stage1PeelHeap` framed across Stage 5. -/
noncomputable def s5PeelRest (s : L107PeelInput) (bPeel : ℕ) (outM inTop : List ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let M_c := s.B.l107PeelMap s.m s.hm
  (Assn.list bPeel outM * Assn.free (bPeel + F) (sphLen - F)) *
  (Assn.list (bPeel + sphLen) inTop * Assn.free (bPeel + sphLen + F) (sphLen - F)) *
  Assn.free (bPeel + 2 * sphLen + F) (sphLen - F) *
  (Assn.free (bPeel + 3 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 3 * sphLen + F) (sphLen - F)) *
  (Assn.free (bPeel + 4 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 4 * sphLen + F) (sphLen - F)) *
  (Assn.free (bPeel + 5 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 5 * sphLen + F) (sphLen - F)) *
  (Assn.list (bPeel + 6 * sphLen) (nodeMapLabEnc M_c) *
    Assn.free (bPeel + 6 * sphLen + M_c.F) (F - M_c.F) *
    Assn.free (bPeel + 6 * sphLen + F) (sphLen - F)) *
  Assn.block (bPeel + 7 * sphLen + 3) (10 * sphLen)

lemma s5_split_peel (s : L107PeelInput) (bPeel : ℕ) (outM inTop otn : List ℕ) :
    let sphLen := s.B.words.length
    let M_c := s.B.l107PeelMap s.m s.hm
    l107Stage1PeelHeap s bPeel outM inTop otn =
      s5PeelRest s bPeel outM inTop *
      Assn.list (bPeel + 2 * sphLen) otn *
      Assn.list (bPeel + 3 * sphLen) (mapT0Table M_c.toMap) *
      Assn.list (bPeel + 4 * sphLen) (mapT1Table M_c.toMap) *
      Assn.list (bPeel + 5 * sphLen) (mapT2Table M_c.toMap) *
      Assn.list (bPeel + 7 * sphLen)
        [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] := by
  unfold l107Stage1PeelHeap s5PeelRest; dsimp only; ac_rfl

/-- Untouched part of `l107Stage2SetsHeap` framed across Stage 5. -/
noncomputable def s5SetsRest (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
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
  Assn.free (bSets + nV + nE + V_ctr.length) (nV - V_ctr.length) *
  Assn.free (bSets + 2 * nV + nE + E_ctr.length) (nE - E_ctr.length) *
  Assn.list (bSets + 3 * nV + 3 * nE) (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
  Assn.list (bSets + 3 * nV + 4 * nE) (setMask nV (s.d.rimS s.m s.o)) *
  (Assn.free (bSets + 4 * nV + 4 * nE + survKs.length) (nC - survKs.length) *
    Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC)) *
  (Assn.list (bSets + 4 * nV + 4 * nE + sphLen) isIntW *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + isIntW.length) (nC - isIntW.length) *
    Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC)) *
  Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen)

lemma s5_split_sets (s : L107CylCoreInput) (bSets : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let survKs := B.l107PeelSurvKs s.m
    l107Stage2SetsHeap s bSets =
      s5SetsRest s bSets *
      Assn.list (bSets + nV) eList *
      Assn.list (bSets + nV + nE) V_ctr *
      Assn.list (bSets + 2 * nV + nE) E_ctr *
      Assn.list (bSets + 2 * nV + 2 * nE) (List.ofFn fun v : Fin nV => l107ChildVInv vList v.1) *
      Assn.list (bSets + 3 * nV + 2 * nE) (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
      Assn.list (bSets + 4 * nV + 4 * nE) (survKs.map Fin.val) *
      Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
        [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] := by
  unfold l107Stage2SetsHeap l107Stage2SetsBody s5SetsRest; dsimp only; ac_rfl

/-- Untouched part of `l107Stage4MapsHeap` framed across Stage 5. -/
noncomputable def s5MapsRest (s : L107CylCoreInput) (bMaps : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let cap := l107CylCap sphLen
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let M_c := B.l107PeelMap s.m hm
  let ctrPorts := B.l107PeelCtrPorts s.m hm
  let T_map := s.chData.ch.T_c.map
  Assn.free (bMaps + B.topList.length) (sphLen - B.topList.length) *
  Assn.free (bMaps + sphLen + ctrPorts.length) (sphLen - ctrPorts.length) *
  Assn.free (bMaps + 2 * sphLen + M_c.F) (sphLen - M_c.F) *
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
  Assn.block (bMaps + 5 * sphLen + 4 * cap) sphLen

lemma s5_split_maps (s : L107CylCoreInput) (bMaps : ℕ) :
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
    l107Stage4MapsHeap s bMaps =
      s5MapsRest s bMaps *
      Assn.list bMaps B.topList *
      Assn.list (bMaps + sphLen) ctrPorts *
      Assn.list (bMaps + 2 * sphLen) (nodeMapLabEnc R_c_map) *
      Assn.list (bMaps + 6 * sphLen + 4 * cap) [ctrPorts.length, T_map.F] := by
  unfold l107Stage4MapsHeap s5MapsRest; dsimp only; ac_rfl

lemma s5_free_out_split (outP hdrTail outRem : ℕ)
    (hle : 11 + hdrTail ≤ outRem) :
    Assn.free outP outRem =
      Assn.free outP 6 * Assn.free (outP + 6) 5 *
      Assn.free (outP + 11) hdrTail *
      Assn.free (outP + (11 + hdrTail)) (outRem - (11 + hdrTail)) := by
  have h1 : 6 ≤ outRem := by wr_omega
  have h2 : 5 ≤ outRem - 6 := by wr_omega
  have h3 : hdrTail ≤ outRem - 6 - 5 := by wr_omega
  rw [l107_free_split_sub outP 6 outRem h1,
      l107_free_split_sub (outP + 6) 5 (outRem - 6) h2,
      l107_free_split_sub (outP + 6 + 5) hdrTail (outRem - 6 - 5) h3]
  have ha1 : outP + 6 + 5 = outP + 11 := by wr_omega
  have ha2 : outP + 11 + hdrTail = outP + (11 + hdrTail) := by wr_omega
  have hs : outRem - 6 - 5 - hdrTail = outRem - (11 + hdrTail) := by wr_omega
  rw [ha1, ha2, hs]; simp only [mul_assoc]

lemma s5_pre_rhs_reassoc
    (P0 Q A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 C Rf : Assn) :
    (P0 * (Q * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 *
      A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 * A21 * A22 * C)) * Rf =
    P0 * (Q * ((A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 *
      A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 * A21 * A22 * C) * Rf)) := by
  ac_rfl

lemma s5_pre_ac
    (cylPre cylMid1 cylMid2 gFlat cylPost sph
     loadR loadMeta
     peelR otn mT0 mT1 mT2 peelRes
     setsR eList vCtr eCtr vInv eInv survKs setsRes
     mapsR top ctrP rcLab mapsRes
     out6 out5 outTail outBody C : Assn) :
    ((cylPre * cylMid1 * cylMid2 * gFlat * cylPost) * sph *
      (loadR * loadMeta) *
      (peelR * otn * mT0 * mT1 * mT2 * peelRes) *
      (setsR * eList * vCtr * eCtr * vInv * eInv * survKs * setsRes) *
      (mapsR * top * ctrP * rcLab * mapsRes) *
      (out6 * out5 * outTail * outBody)) * C =
    (cylPre * gFlat * sph * loadMeta * otn * mT0 * mT1 * mT2 * peelRes *
      eList * vCtr * eCtr * vInv * eInv * survKs * setsRes *
      top * ctrP * rcLab * mapsRes * out6 * outBody * C) *
    (cylMid1 * cylMid2 * cylPost * loadR * peelR * setsR * mapsR * out5 * outTail) := by
  ac_rfl

lemma s5_post_ac
    (cylPre cylMid1 cylMid2 gFlat cylPost sph
     loadR loadMeta
     peelR otn mT0 mT1 mT2 peelRes
     setsR eList vCtr eCtr vInv eInv survKs setsRes
     mapsR top ctrP rcLab mapsRes
     out0 out1 outEnds out5 outTail outFlat outRem : Assn) :
    cylPre * (gFlat * (sph * (loadMeta * (otn * (mT0 * (mT1 * (mT2 * (peelRes *
      (eList * (vCtr * (eCtr * (vInv * (eInv * (survKs * (setsRes *
      (top * (ctrP * (rcLab * (mapsRes *
      (out0 * (out1 * (outEnds * (outFlat * (outRem *
      (cylMid1 * (cylMid2 * (cylPost * (loadR * (peelR * (setsR * (mapsR *
      (out5 * outTail)))))))))))))))))))))))))))))))) =
    cylPre * (cylMid1 * (cylMid2 * (gFlat * (cylPost * (sph *
      (loadR * (loadMeta *
      (peelR * (otn * (mT0 * (mT1 * (mT2 * (peelRes *
      (setsR * (eList * (vCtr * (eCtr * (vInv * (eInv * (survKs * (setsRes *
      (mapsR * (top * (ctrP * (rcLab * (mapsRes *
      (out0 * (out1 * (outEnds * (out5 * (outTail * (outFlat * outRem)))))))))))))))))))))))))))))))) := by
  ac_rfl

lemma s5_pull_pure (P0 Q A1 A2 A3 A4 A5 A6 A7 C : Assn) :
    P0 * (Q * A1 * A2 * A3 * A4 * A5 * A6 * A7 * C) =
    Q * (P0 * ((A1 * A2 * A3 * A4 * A5 * A6 * A7) * C)) := by ac_rfl

lemma s5_survOut_le_p03 (p03 : L107EmitP0To3Input) :
    (l107SurvCellsOut p03.sphParts p03.nCells p03.cells p03.survKs
      p03.otn p03.vInv p03.eInv).length ≤ (l107CylP0To3Parts p03).flatten.length := by
  simp only [l107CylP0To3Parts, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, List.length_cons, List.length_nil]
  wr_omega

end

end MinorDecomp
