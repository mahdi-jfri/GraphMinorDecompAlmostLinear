module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4 of `l107ChildCylCore` (`L107ChildCylStage4`)

Proves `l107ChildCylStage4_meets`: `l107ChildCylStage4` meets `l107ChildCylStage4Spec w` with cost
`l107ChildCylStage4Cost`, extracting `topList`/`ctrPorts`, relabeling `M_c.lab` into `rcLab`, and
refining boundary 2-terminal cells to build `T_c.map` in `bMaps` via `l107ChildCylBuildMaps`.

Following `L107ChildCylStage6`, the body is proved first against a plain-variable specification
`s4PlainSpec` that owns only the arrays touched by Stage 4, and then lifted to
`l107ChildCylStage4Spec` via `Tri.frame` and `Tri.conseq`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Plain-variable specification and proof for `l107ChildCylStage4` -/

private structure S4Plain where
  bmIn : L107CylBuildMapsInput
  nV : ℕ
  nE : ℕ
  sphLen : ℕ
  meta0 : ℕ
  meta1 : ℕ
  meta2 : ℕ
  outerF : ℕ
  ctrF : ℕ
  vLen : ℕ
  eLen : ℕ
  vCtrLen : ℕ
  eCtrLen : ℕ
  budget : ℕ

private def s4PlainSpec (w : ℕ) : Spec S4Plain where
  pre := fun x args =>
    let bm := x.bmIn
    let Fc := bm.R_c_map.F
    let nSurv := bm.survKs.length
    let ctrLen := if bm.m = 0 then bm.ports.length else bm.mCyc.length
    let cap := 3 * x.sphLen + 4
    let outPR := l107PrepRefineLists bm.sphW bm.nCells bm.survKs bm.isIntW bm.otn bm.vInv
    ⨆ (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ),
      ⌜args = [bm.m, x.nV, x.nE, sphP, x.sphLen, bLoad, bPeel, bSets, bMaps] ∧
        -- Layout & arithmetic bounds
        bm.cap = cap ∧
        7 < 2 ^ w ∧ cap < 2 ^ w ∧
        sphP + bm.sphW.length < 2 ^ w ∧
        bLoad + 6 * x.sphLen + 6 < 2 ^ w ∧
        bPeel + 7 * x.sphLen + 3 < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen + 5 < 2 ^ w ∧
        bMaps + 6 * x.sphLen + 4 * cap + 2 < 2 ^ w ∧
        bm.lab.length ≤ x.sphLen ∧ bm.topCyc.length ≤ x.sphLen ∧ bm.mCyc.length ≤ x.sphLen ∧
        bm.otn.length ≤ x.sphLen ∧ Fc ≤ x.sphLen ∧ ctrLen ≤ x.sphLen ∧
        nSurv ≤ x.sphLen ∧ bm.vInv.length = x.nV ∧
        -- Domain preconditions for `l107ChildCylBuildMaps`
        bm.isIntW.length = nSurv ∧ bm.mLab.length = Fc ∧
        (bm.mLab.map fun c => if c = 0 then 0 else bm.vInv.getD (c - 1) 0 + 1) =
          nodeMapLabEnc bm.R_c_map ∧
        (∀ c ∈ bm.mLab, c = 0 ∨ c - 1 < bm.vInv.length) ∧
        (∀ v < bm.vInv.length, bm.vInv.getD v 0 + 1 < 2 ^ w) ∧
        (∀ z ∈ bm.topCyc, z < bm.lab.length) ∧
        (bm.m = 0 → 4 < bm.sphW.length ∧ bm.sphW.getD 3 0 = bm.portsStart ∧
          bm.sphW.getD 4 0 = bm.portsStart + bm.ports.length ∧
          bm.portsStart + bm.ports.length ≤ bm.sphW.length ∧
          (bm.sphW.drop bm.portsStart).take bm.ports.length = bm.ports) ∧
        (bm.m ≠ 0 → ∀ z ∈ bm.mCyc, z < bm.lab.length) ∧
        outPR.1 = (List.ofFn fun p : Fin bm.bdryCells.length => (bm.bdryFaces p).1) ∧
        outPR.2.1 = (bm.bdryCells.map fun c => c.ports.getD 0 0) ∧
        outPR.2.2 = (bm.bdryCells.map fun c => c.ports.getD 1 0) ∧
        (∀ j < nSurv, bm.isIntW.getD j 0 = 0 →
          let k := bm.survKs.getD j 0
          4 + bm.nCells + k < bm.sphW.length ∧
          bm.sphW.getD (4 + bm.nCells + k) 0 < bm.sphW.length ∧
          bm.sphW.getD (bm.sphW.getD (4 + bm.nCells + k) 0) 0 < bm.otn.length ∧
          4 + k < bm.sphW.length ∧
          bm.sphW.getD (4 + k) 0 + 2 < bm.sphW.length ∧
          bm.sphW.getD (bm.sphW.getD (4 + k) 0 + 1) 0 < bm.vInv.length ∧
          bm.sphW.getD (bm.sphW.getD (4 + k) 0 + 2) 0 < bm.vInv.length) ∧
        bm.R_c_map.IsValid ∧
        (∀ i : Fin bm.bdryCells.length, bm.bdryCells[i].ports.length = 2) ∧
        (∀ i : Fin bm.bdryCells.length, bm.bdryCells[i].ports.Nodup) ∧
        (∀ i : Fin bm.bdryCells.length, bm.R_c_map.AppearsAround (bm.bdryFaces i) bm.bdryCells[i].ports) ∧
        (∀ i j : Fin bm.bdryCells.length, i ≠ j → ¬ bm.R_c_map.SameFace (bm.bdryFaces i) (bm.bdryFaces j)) ∧
        (∀ i : Fin bm.bdryCells.length, bm.bdryCells[i].ports.getD 0 0 + 1 < 2 ^ w ∧
          bm.bdryCells[i].ports.getD 1 0 + 1 < 2 ^ w) ∧
        Fc + 4 * bm.bdryCells.length ≤ cap ∧ bm.bdryCells.length ≤ nSurv ∧
        -- Cost budget
        l107ChildCylBuildMapsCost Fc bm.topCyc.length ctrLen nSurv + 300 ≤ x.budget⌝ *
      Assn.list sphP bm.sphW *
      Assn.list (bLoad + 3 * x.sphLen) bm.lab *
      Assn.list (bLoad + 4 * x.sphLen) bm.topCyc *
      Assn.list (bLoad + 5 * x.sphLen) bm.mCyc *
      Assn.list (bLoad + 6 * x.sphLen) [x.meta0, x.meta1, x.meta2, bm.nCells, bm.topCyc.length, bm.mCyc.length] *
      Assn.list (bPeel + 2 * x.sphLen) bm.otn *
      Assn.list (bPeel + 3 * x.sphLen) (mapT0Table bm.R_c_map.toMap) *
      Assn.list (bPeel + 4 * x.sphLen) (mapT1Table bm.R_c_map.toMap) *
      Assn.list (bPeel + 5 * x.sphLen) (mapT2Table bm.R_c_map.toMap) *
      Assn.list (bPeel + 6 * x.sphLen) bm.mLab *
      Assn.list (bPeel + 7 * x.sphLen) [Fc, x.outerF, x.ctrF] *
      Assn.list (bSets + 2 * x.nV + 2 * x.nE) bm.vInv *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE) bm.survKs *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + x.sphLen) bm.isIntW *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [x.vLen, x.eLen, x.vCtrLen, x.eCtrLen, nSurv] *
      Assn.free bMaps bm.topCyc.length *
      Assn.free (bMaps + x.sphLen) ctrLen *
      Assn.free (bMaps + 2 * x.sphLen) Fc *
      Assn.free (bMaps + 3 * x.sphLen) cap *
      Assn.free (bMaps + 3 * x.sphLen + cap) cap *
      Assn.free (bMaps + 3 * x.sphLen + 2 * cap) cap *
      Assn.free (bMaps + 3 * x.sphLen + 3 * cap) cap *
      Assn.free (bMaps + 3 * x.sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 4 * x.sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 5 * x.sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 6 * x.sphLen + 4 * cap) 2 *
      $ (x.budget : ℤ)
  post := fun x args ret =>
    let bm := x.bmIn
    let Fc := bm.R_c_map.F
    let nSurv := bm.survKs.length
    let cap := 3 * x.sphLen + 4
    let M_tr := l107ChildRefineList bm.R_c_map bm.bdryCells bm.bdryFaces
    let topList := bm.topCyc.map fun z => bm.lab.getD z 0 - 1
    let ctrPorts := if bm.m = 0 then bm.ports else bm.mCyc.map fun z => bm.lab.getD z 0 - 1
    ⨆ (sphP : ℕ) (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bMaps : ℕ),
      ⌜args = [bm.m, x.nV, x.nE, sphP, x.sphLen, bLoad, bPeel, bSets, bMaps] ∧ ret = 0⌝ *
      Assn.list sphP bm.sphW *
      Assn.list (bLoad + 3 * x.sphLen) bm.lab *
      Assn.list (bLoad + 4 * x.sphLen) bm.topCyc *
      Assn.list (bLoad + 5 * x.sphLen) bm.mCyc *
      Assn.list (bLoad + 6 * x.sphLen) [x.meta0, x.meta1, x.meta2, bm.nCells, bm.topCyc.length, bm.mCyc.length] *
      Assn.list (bPeel + 2 * x.sphLen) bm.otn *
      Assn.list (bPeel + 3 * x.sphLen) (mapT0Table bm.R_c_map.toMap) *
      Assn.list (bPeel + 4 * x.sphLen) (mapT1Table bm.R_c_map.toMap) *
      Assn.list (bPeel + 5 * x.sphLen) (mapT2Table bm.R_c_map.toMap) *
      Assn.list (bPeel + 6 * x.sphLen) bm.mLab *
      Assn.list (bPeel + 7 * x.sphLen) [Fc, x.outerF, x.ctrF] *
      Assn.list (bSets + 2 * x.nV + 2 * x.nE) bm.vInv *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE) bm.survKs *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + x.sphLen) bm.isIntW *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [x.vLen, x.eLen, x.vCtrLen, x.eCtrLen, nSurv] *
      Assn.list bMaps topList *
      Assn.list (bMaps + x.sphLen) ctrPorts *
      Assn.list (bMaps + 2 * x.sphLen) (nodeMapLabEnc bm.R_c_map) *
      Assn.list (bMaps + 3 * x.sphLen) (mapT0Table M_tr.toMap) *
        Assn.free (bMaps + 3 * x.sphLen + M_tr.F) (cap - M_tr.F) *
      Assn.list (bMaps + 3 * x.sphLen + cap) (mapT1Table M_tr.toMap) *
        Assn.free (bMaps + 3 * x.sphLen + cap + M_tr.F) (cap - M_tr.F) *
      Assn.list (bMaps + 3 * x.sphLen + 2 * cap) (mapT2Table M_tr.toMap) *
        Assn.free (bMaps + 3 * x.sphLen + 2 * cap + M_tr.F) (cap - M_tr.F) *
      Assn.list (bMaps + 3 * x.sphLen + 3 * cap) (nodeMapLabEnc M_tr) *
        Assn.free (bMaps + 3 * x.sphLen + 3 * cap + M_tr.F) (cap - M_tr.F) *
      Assn.block (bMaps + 3 * x.sphLen + 4 * cap) nSurv *
      Assn.block (bMaps + 4 * x.sphLen + 4 * cap) nSurv *
      Assn.block (bMaps + 5 * x.sphLen + 4 * cap) nSurv *
      Assn.list (bMaps + 6 * x.sphLen + 4 * cap) [ctrPorts.length, M_tr.F]

attribute [local irreducible] l107ChildCylBuildMapsCost

set_option maxHeartbeats 1200000 in
private theorem s4Plain_meets {w : ℕ} {p : Program} {f buildMapsP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage4 buildMapsP))
    (hBuildMaps : Meets w p buildMapsP ((l107ChildCylBuildMapsSpec w).withCost fun x _ =>
      l107ChildCylBuildMapsCost x.R_c_map.F x.topCyc.length
        (if x.m = 0 then x.ports.length else x.mCyc.length) x.survKs.length)) :
    Meets w p f (s4PlainSpec w) := by
  sep_enter x with hcapEq hw7 hcapW hsphW hbLoad hbPeel hbSets hbMaps
    hlabLe htopLe hmCycLe hotnLe hFcLe hctrLe hsurvLe hvInvL
    hisL hmLabL hrelabel hdomC hvInvW htopD hm0D hmneD ho1 ho21 ho22 hprepD
    hRcV hlen2 hnd2 happ2 hdisj2 hportW hcapBdry hbdryLe hcost
  rcases x with ⟨bm, nV, nE, sphLen, meta0, meta1, meta2, outerF, ctrF,
    vLen, eLen, vCtrLen, eCtrLen, budget⟩
  dsimp only at *
  generalize hPost : (fun (o : Outcome) (_ : Regs) => (s4PlainSpec w).post _ _ o.value) = postFn
  -- bLoad pointers & metadata
  sep_step; subst pLab
  sep_step; subst pTop
  sep_step; subst pMCyc
  sep_step; subst metaP
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnCells; subst nCells
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at htopLen; subst topLen
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmLen; subst mLen
  -- bPeel pointers & Fc
  sep_step; subst otnP
  sep_step; subst mT0P
  sep_step; subst mT1P
  sep_step; subst mT2P
  sep_step; subst mLabP
  sep_step; subst peelResP
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hFc; subst Fc
  -- bSets pointers & nSurv
  sep_step; subst vInvP
  sep_step; subst survKsP
  sep_step; subst isIntP
  sep_step; subst setsResP
  sep_step; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnSurv; subst nSurv
  -- bMaps pointers
  sep_step; subst cap
  sep_step
  sep_step
  sep_step; subst rcLabP
  sep_step; subst trT0P
  sep_step; subst trT1P
  sep_step; subst trT2P
  sep_step; subst trLabP
  sep_step; subst pFaces
  sep_step; subst pU
  sep_step; subst pV
  sep_step; subst res2P
  -- Rewrite address expressions to match `l107ChildCylBuildMapsSpec`
  have ha_t2 : bMaps + 3 * sphLen + 2 * (3 * sphLen + 4) =
      bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) := by wr_omega
  have ha_tl : bMaps + 3 * sphLen + 3 * (3 * sphLen + 4) =
      bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) := by wr_omega
  have ha_pF : bMaps + 3 * sphLen + 4 * (3 * sphLen + 4) =
      bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) := by wr_omega
  have ha_pU : bMaps + 4 * sphLen + 4 * (3 * sphLen + 4) =
      bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen := by wr_omega
  have ha_pV : bMaps + 5 * sphLen + 4 * (3 * sphLen + 4) =
      bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen := by wr_omega
  have ha_r2 : bMaps + 6 * sphLen + 4 * (3 * sphLen + 4) =
      bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen + sphLen := by wr_omega
  sep_apply (show Assn.free (bMaps + 3 * sphLen) (3 * sphLen + 4) = Assn.free (bMaps + 3 * sphLen) bm.cap by rw [hcapEq])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4)) (3 * sphLen + 4) =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4)) bm.cap by rw [hcapEq])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + 2 * (3 * sphLen + 4)) (3 * sphLen + 4) =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4)) bm.cap by rw [hcapEq, ha_t2])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + 3 * (3 * sphLen + 4)) (3 * sphLen + 4) =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4)) bm.cap by rw [hcapEq, ha_tl])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + 4 * (3 * sphLen + 4)) bm.survKs.length =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4)) bm.survKs.length by rw [ha_pF])
  sep_apply (show Assn.free (bMaps + 4 * sphLen + 4 * (3 * sphLen + 4)) bm.survKs.length =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen) bm.survKs.length by rw [ha_pU])
  sep_apply (show Assn.free (bMaps + 5 * sphLen + 4 * (3 * sphLen + 4)) bm.survKs.length =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen) bm.survKs.length by rw [ha_pV])
  sep_apply (show Assn.free (bMaps + 6 * sphLen + 4 * (3 * sphLen + 4)) 2 =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen + sphLen) 2 by rw [ha_r2])
  -- Pre-prove all side conditions of `l107ChildCylBuildMapsSpec`
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hcapBdry' : bm.R_c_map.F + 4 * bm.bdryCells.length ≤ bm.cap := by rw [hcapEq]; exact hcapBdry
  have hcapW' : bm.cap < 2 ^ w := by rw [hcapEq]; exact hcapW
  have hpLabW : bLoad + 3 * sphLen + bm.lab.length < 2 ^ w := by wr_omega
  have hpTopW : bLoad + 4 * sphLen + bm.topCyc.length < 2 ^ w := by wr_omega
  have hpMCycW : bLoad + 5 * sphLen + bm.mCyc.length < 2 ^ w := by wr_omega
  have hvInvW' : bSets + 2 * nV + 2 * nE + bm.vInv.length < 2 ^ w := by wr_omega
  have hsurvW : bSets + 4 * nV + 4 * nE + bm.survKs.length < 2 ^ w := by wr_omega
  have hisW : bSets + 4 * nV + 4 * nE + sphLen + bm.survKs.length < 2 ^ w := by wr_omega
  have hotnW : bPeel + 2 * sphLen + bm.otn.length < 2 ^ w := by wr_omega
  have hmLabW : bPeel + 6 * sphLen + bm.R_c_map.F < 2 ^ w := by wr_omega
  have htopBufW : bMaps + bm.topCyc.length < 2 ^ w := by wr_omega
  have hctrBufW : bMaps + sphLen + (if bm.m = 0 then bm.ports.length else bm.mCyc.length) < 2 ^ w := by wr_omega
  have hrcLabW : bMaps + 2 * sphLen + bm.R_c_map.F < 2 ^ w := by wr_omega
  have htr0W : bMaps + 3 * sphLen + bm.cap < 2 ^ w := by rw [hcapEq]; wr_omega
  have htr1W : bMaps + 3 * sphLen + (3 * sphLen + 4) + bm.cap < 2 ^ w := by rw [hcapEq]; wr_omega
  have htr2W : bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + bm.cap < 2 ^ w := by rw [hcapEq]; wr_omega
  have htrLW : bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + bm.cap < 2 ^ w := by rw [hcapEq]; wr_omega
  have hpFW : bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + bm.survKs.length < 2 ^ w := by wr_omega
  have hpUW : bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + bm.survKs.length < 2 ^ w := by wr_omega
  have hpVW : bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen + bm.survKs.length < 2 ^ w := by wr_omega
  have hr2W : bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen + sphLen + 2 < 2 ^ w := by wr_omega
  -- Call `buildMapsP`
  sep_step from bm
  -- Rewrite address expressions back for postcondition
  let M_tr := l107ChildRefineList bm.R_c_map bm.bdryCells bm.bdryFaces
  sep_apply (show Assn.free (bMaps + 3 * sphLen + M_tr.F) (bm.cap - M_tr.F) =
      Assn.free (bMaps + 3 * sphLen + M_tr.F) (3 * sphLen + 4 - M_tr.F) by rw [hcapEq])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + M_tr.F) (bm.cap - M_tr.F) =
      Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + M_tr.F) (3 * sphLen + 4 - M_tr.F) by rw [hcapEq])
  sep_apply (show Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4)) (mapT2Table M_tr.toMap) =
      Assn.list (bMaps + 3 * sphLen + 2 * (3 * sphLen + 4)) (mapT2Table M_tr.toMap) by rw [← ha_t2])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + M_tr.F) (bm.cap - M_tr.F) =
      Assn.free (bMaps + 3 * sphLen + 2 * (3 * sphLen + 4) + M_tr.F) (3 * sphLen + 4 - M_tr.F) by rw [hcapEq, ← ha_t2])
  sep_apply (show Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4)) (nodeMapLabEnc M_tr) =
      Assn.list (bMaps + 3 * sphLen + 3 * (3 * sphLen + 4)) (nodeMapLabEnc M_tr) by rw [← ha_tl])
  sep_apply (show Assn.free (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + M_tr.F) (bm.cap - M_tr.F) =
      Assn.free (bMaps + 3 * sphLen + 3 * (3 * sphLen + 4) + M_tr.F) (3 * sphLen + 4 - M_tr.F) by rw [hcapEq, ← ha_tl])
  sep_apply (show Assn.block (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4)) bm.survKs.length =
      Assn.block (bMaps + 3 * sphLen + 4 * (3 * sphLen + 4)) bm.survKs.length by rw [← ha_pF])
  sep_apply (show Assn.block (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen) bm.survKs.length =
      Assn.block (bMaps + 4 * sphLen + 4 * (3 * sphLen + 4)) bm.survKs.length by rw [← ha_pU])
  sep_apply (show Assn.block (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen) bm.survKs.length =
      Assn.block (bMaps + 5 * sphLen + 4 * (3 * sphLen + 4)) bm.survKs.length by rw [← ha_pV])
  sep_apply (show Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4) + sphLen + sphLen + sphLen)
        [(if bm.m = 0 then bm.ports else bm.mCyc.map fun z => bm.lab.getD z 0 - 1).length, M_tr.F] =
      Assn.list (bMaps + 6 * sphLen + 4 * (3 * sphLen + 4))
        [(if bm.m = 0 then bm.ports else bm.mCyc.map fun z => bm.lab.getD z 0 - 1).length, M_tr.F] by rw [← ha_r2])
  -- Return 0
  subst hPost
  sep_step

/-! ## 2. Opaque heap-focusing wrappers and pure assembly for Stage 4 -/

private noncomputable def s4LoadRest (s : L107PeelInput) (bLoad : ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let topW := (s.B.Γ (BandSphere.top s.n)).map Fin.val
  let mW := s.mCycWords
  (Assn.list bLoad (mapT0Table s.B.M.toMap) * Assn.free (bLoad + F) (sphLen - F)) *
  (Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) * Assn.free (bLoad + sphLen + F) (sphLen - F)) *
  (Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) * Assn.free (bLoad + 2 * sphLen + F) (sphLen - F)) *
  Assn.free (bLoad + 3 * sphLen + F) (sphLen - F) *
  Assn.free (bLoad + 4 * sphLen + topW.length) (sphLen - topW.length) *
  Assn.free (bLoad + 5 * sphLen + mW.length) (sphLen - mW.length)

private lemma s4Load_split (s : L107CylCoreInput) (bLoad : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let topW := (B.Γ (BandSphere.top s.n)).map Fin.val
    let mW := s.toPeelInput.mCycWords
    l107Stage1LoadHeap s.toPeelInput bLoad =
      s4LoadRest s.toPeelInput bLoad *
      Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc B.M) *
      Assn.list (bLoad + 4 * sphLen) topW *
      Assn.list (bLoad + 5 * sphLen) mW *
      Assn.list (bLoad + 6 * sphLen) [B.M.F, B.fOpen.1, B.fOut.1, B.cells.length, topW.length, mW.length] := by
  dsimp only [l107Stage1LoadHeap, s4LoadRest, L107CylCoreInput.toPeelInput]; ac_rfl

private noncomputable def s4PeelRest (s : L107PeelInput) (bPeel : ℕ) (outM inTop : List ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let M_c := s.B.l107PeelMap s.m s.hm
  (Assn.list bPeel outM * Assn.free (bPeel + F) (sphLen - F)) *
  (Assn.list (bPeel + sphLen) inTop * Assn.free (bPeel + sphLen + F) (sphLen - F)) *
  Assn.free (bPeel + 2 * sphLen + F) (sphLen - F) *
  (Assn.free (bPeel + 3 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 3 * sphLen + F) (sphLen - F)) *
  (Assn.free (bPeel + 4 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 4 * sphLen + F) (sphLen - F)) *
  (Assn.free (bPeel + 5 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 5 * sphLen + F) (sphLen - F)) *
  (Assn.free (bPeel + 6 * sphLen + M_c.F) (F - M_c.F) * Assn.free (bPeel + 6 * sphLen + F) (sphLen - F)) *
  Assn.block (bPeel + 7 * sphLen + 3) (10 * sphLen)

private lemma s4Peel_split (s : L107CylCoreInput) (bPeel : ℕ) (outM inTop otn : List ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let M_c := B.l107PeelMap s.m hm
    l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn =
      s4PeelRest s.toPeelInput bPeel outM inTop *
      Assn.list (bPeel + 2 * sphLen) otn *
      Assn.list (bPeel + 3 * sphLen) (mapT0Table M_c.toMap) *
      Assn.list (bPeel + 4 * sphLen) (mapT1Table M_c.toMap) *
      Assn.list (bPeel + 5 * sphLen) (mapT2Table M_c.toMap) *
      Assn.list (bPeel + 6 * sphLen) (nodeMapLabEnc M_c) *
      Assn.list (bPeel + 7 * sphLen) [M_c.F, (B.l107PeelOuterF s.m hm).1, (B.l107PeelCenterF s.m hm).1] := by
  dsimp only [l107Stage1PeelHeap, s4PeelRest, L107CylCoreInput.toPeelInput]; ac_rfl

private noncomputable def s4SetsRest (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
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
  Assn.list (bSets + 3 * nV + 2 * nE) (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
  Assn.list (bSets + 3 * nV + 3 * nE) (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
  Assn.list (bSets + 3 * nV + 4 * nE) (setMask nV (s.d.rimS s.m s.o)) *
  Assn.free (bSets + 4 * nV + 4 * nE + survKs.length) (nC - survKs.length) *
  Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC) *
  Assn.free (bSets + 4 * nV + 4 * nE + sphLen + isIntW.length) (nC - isIntW.length) *
  Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC) *
  Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen)

private lemma s4Sets_split (s : L107CylCoreInput) (bSets : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let survKs := B.l107PeelSurvKs s.m
    let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat
    l107Stage2SetsHeap s bSets =
      s4SetsRest s bSets *
      Assn.list (bSets + 2 * nV + 2 * nE) (List.ofFn fun v : Fin nV => l107ChildVInv vList v.1) *
      Assn.list (bSets + 4 * nV + 4 * nE) (survKs.map Fin.val) *
      Assn.list (bSets + 4 * nV + 4 * nE + sphLen) isIntW *
      Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
        [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] := by
  dsimp only [l107Stage2SetsHeap, l107Stage2SetsBody, s4SetsRest]; ac_rfl

private noncomputable def s4MapsSlack (s : L107CylCoreInput) (bMaps : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let cap := 3 * sphLen + 4
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let M_c := B.l107PeelMap s.m hm
  let ctrPorts := B.l107PeelCtrPorts s.m hm
  let nSurv := (B.l107PeelSurvKs s.m).length
  Assn.free (bMaps + B.topList.length) (sphLen - B.topList.length) *
  Assn.free (bMaps + sphLen + ctrPorts.length) (sphLen - ctrPorts.length) *
  Assn.free (bMaps + 2 * sphLen + M_c.F) (sphLen - M_c.F) *
  Assn.free (bMaps + 3 * sphLen + 4 * cap + nSurv) (sphLen - nSurv) *
  Assn.free (bMaps + 4 * sphLen + 4 * cap + nSurv) (sphLen - nSurv) *
  Assn.free (bMaps + 5 * sphLen + 4 * cap + nSurv) (sphLen - nSurv)

private lemma s4Maps_split (s : L107CylCoreInput) (bMaps : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let cap := 3 * sphLen + 4
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let M_c := B.l107PeelMap s.m hm
    let ctrPorts := B.l107PeelCtrPorts s.m hm
    let nSurv := (B.l107PeelSurvKs s.m).length
    Assn.free bMaps (l107CylSzMaps sphLen) =
      s4MapsSlack s bMaps *
      Assn.free bMaps B.topList.length *
      Assn.free (bMaps + sphLen) ctrPorts.length *
      Assn.free (bMaps + 2 * sphLen) M_c.F *
      Assn.free (bMaps + 3 * sphLen) cap *
      Assn.free (bMaps + 3 * sphLen + cap) cap *
      Assn.free (bMaps + 3 * sphLen + 2 * cap) cap *
      Assn.free (bMaps + 3 * sphLen + 3 * cap) cap *
      Assn.free (bMaps + 3 * sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 4 * sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 5 * sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 6 * sphLen + 4 * cap) 2 := by
  intro B sphLen cap hm M_c ctrPorts nSurv
  have hF : 4 * B.M.F + 1 ≤ sphLen := B.sph_F_le_words
  have hC : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hMcF : M_c.F ≤ B.M.F := B.l107PeelMap_F_le s.m hm
  have htop_le : B.topList.length ≤ sphLen := by
    have h1 := (l107CylCore_top_m_le B s.m hm).1
    have h2 : B.topList.length = (B.Γ (BandSphere.top s.n)).length := by simp [BandSphere.topList]
    simp only [List.length_map] at h1; wr_omega
  have hctr_le : ctrPorts.length ≤ sphLen := by
    dsimp only [ctrPorts, BandSphere.l107PeelCtrPorts]
    split_ifs with h0
    · exact B.sph_ports_le_words
    · have h1 := (l107CylCore_top_m_le B s.m hm).2
      simp only [L107PeelInput.mCycWords, h0, ↓reduceDIte, List.length_map] at h1
      simpa only [List.length_map] using h1
  have hsurv_le : nSurv ≤ sphLen := by
    have h1 : nSurv ≤ B.cells.length := by
      dsimp only [nSurv]; unfold BandSphere.l107PeelSurvKs
      exact (List.length_filter_le _ _).trans (by simp)
    wr_omega
  rw [l107_split_maps bMaps sphLen]
  change Assn.free bMaps sphLen * Assn.free (bMaps + sphLen) sphLen *
    Assn.free (bMaps + 2 * sphLen) sphLen *
    Assn.free (bMaps + 3 * sphLen) cap * Assn.free (bMaps + 3 * sphLen + cap) cap *
    Assn.free (bMaps + 3 * sphLen + 2 * cap) cap * Assn.free (bMaps + 3 * sphLen + 3 * cap) cap *
    Assn.free (bMaps + 3 * sphLen + 4 * cap) sphLen *
    Assn.free (bMaps + 4 * sphLen + 4 * cap) sphLen *
    Assn.free (bMaps + 5 * sphLen + 4 * cap) sphLen *
    Assn.free (bMaps + 6 * sphLen + 4 * cap) 2 = _
  rw [l107_free_split_sub bMaps B.topList.length sphLen htop_le,
      l107_free_split_sub (bMaps + sphLen) ctrPorts.length sphLen hctr_le,
      l107_free_split_sub (bMaps + 2 * sphLen) M_c.F sphLen (by wr_omega),
      l107_free_split_sub (bMaps + 3 * sphLen + 4 * cap) nSurv sphLen hsurv_le,
      l107_free_split_sub (bMaps + 4 * sphLen + 4 * cap) nSurv sphLen hsurv_le,
      l107_free_split_sub (bMaps + 5 * sphLen + 4 * cap) nSurv sphLen hsurv_le]
  dsimp only [s4MapsSlack, B, sphLen, cap, M_c, ctrPorts, nSurv]; ac_rfl

private lemma s4Maps_merge_post (s : L107CylCoreInput) (bMaps : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let cap := 3 * sphLen + 4
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let nV := s.S.graph.n
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let M_c := B.l107PeelMap s.m hm
    let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
    let ctrPorts := B.l107PeelCtrPorts s.m hm
    let nSurv := (B.l107PeelSurvKs s.m).length
    let T_map := s.chData.ch.T_c.map
    s4MapsSlack s bMaps *
    Assn.list bMaps B.topList *
    Assn.list (bMaps + sphLen) ctrPorts *
    Assn.list (bMaps + 2 * sphLen) (nodeMapLabEnc R_c_map) *
    Assn.list (bMaps + 3 * sphLen) (mapT0Table T_map.toMap) *
      Assn.free (bMaps + 3 * sphLen + T_map.F) (cap - T_map.F) *
    Assn.list (bMaps + 3 * sphLen + cap) (mapT1Table T_map.toMap) *
      Assn.free (bMaps + 3 * sphLen + cap + T_map.F) (cap - T_map.F) *
    Assn.list (bMaps + 3 * sphLen + 2 * cap) (mapT2Table T_map.toMap) *
      Assn.free (bMaps + 3 * sphLen + 2 * cap + T_map.F) (cap - T_map.F) *
    Assn.list (bMaps + 3 * sphLen + 3 * cap) (nodeMapLabEnc T_map) *
      Assn.free (bMaps + 3 * sphLen + 3 * cap + T_map.F) (cap - T_map.F) *
    Assn.block (bMaps + 3 * sphLen + 4 * cap) nSurv *
    Assn.block (bMaps + 4 * sphLen + 4 * cap) nSurv *
    Assn.block (bMaps + 5 * sphLen + 4 * cap) nSurv *
    Assn.list (bMaps + 6 * sphLen + 4 * cap) [ctrPorts.length, T_map.F] ≤
      l107Stage4MapsHeap s bMaps := by
  intro B sphLen cap hm nV vList M_c R_c_map ctrPorts nSurv T_map
  have hC : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hsurv_le : nSurv ≤ sphLen := by
    have h1 : nSurv ≤ B.cells.length := by
      dsimp only [nSurv]; unfold BandSphere.l107PeelSurvKs
      exact (List.length_filter_le _ _).trans (by simp)
    wr_omega
  have hb1 : Assn.block (bMaps + 3 * sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 3 * sphLen + 4 * cap + nSurv) (sphLen - nSurv) ≤
      Assn.block (bMaps + 3 * sphLen + 4 * cap) sphLen := l107_block_free_le_block hsurv_le
  have hb2 : Assn.block (bMaps + 4 * sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 4 * sphLen + 4 * cap + nSurv) (sphLen - nSurv) ≤
      Assn.block (bMaps + 4 * sphLen + 4 * cap) sphLen := l107_block_free_le_block hsurv_le
  have hb3 : Assn.block (bMaps + 5 * sphLen + 4 * cap) nSurv *
      Assn.free (bMaps + 5 * sphLen + 4 * cap + nSurv) (sphLen - nSurv) ≤
      Assn.block (bMaps + 5 * sphLen + 4 * cap) sphLen := l107_block_free_le_block hsurv_le
  dsimp only [s4MapsSlack, l107Stage4MapsHeap, l107CylCap]
  calc _ = (Assn.list bMaps B.topList * Assn.free (bMaps + B.topList.length) (sphLen - B.topList.length)) *
        (Assn.list (bMaps + sphLen) ctrPorts * Assn.free (bMaps + sphLen + ctrPorts.length) (sphLen - ctrPorts.length)) *
        (Assn.list (bMaps + 2 * sphLen) (nodeMapLabEnc R_c_map) * Assn.free (bMaps + 2 * sphLen + M_c.F) (sphLen - M_c.F)) *
        (Assn.list (bMaps + 3 * sphLen) (mapT0Table T_map.toMap) * Assn.free (bMaps + 3 * sphLen + T_map.F) (cap - T_map.F)) *
        (Assn.list (bMaps + 3 * sphLen + cap) (mapT1Table T_map.toMap) * Assn.free (bMaps + 3 * sphLen + cap + T_map.F) (cap - T_map.F)) *
        (Assn.list (bMaps + 3 * sphLen + 2 * cap) (mapT2Table T_map.toMap) * Assn.free (bMaps + 3 * sphLen + 2 * cap + T_map.F) (cap - T_map.F)) *
        (Assn.list (bMaps + 3 * sphLen + 3 * cap) (nodeMapLabEnc T_map) * Assn.free (bMaps + 3 * sphLen + 3 * cap + T_map.F) (cap - T_map.F)) *
        (Assn.block (bMaps + 3 * sphLen + 4 * cap) nSurv * Assn.free (bMaps + 3 * sphLen + 4 * cap + nSurv) (sphLen - nSurv)) *
        (Assn.block (bMaps + 4 * sphLen + 4 * cap) nSurv * Assn.free (bMaps + 4 * sphLen + 4 * cap + nSurv) (sphLen - nSurv)) *
        (Assn.block (bMaps + 5 * sphLen + 4 * cap) nSurv * Assn.free (bMaps + 5 * sphLen + 4 * cap + nSurv) (sphLen - nSurv)) *
        Assn.list (bMaps + 6 * sphLen + 4 * cap) [ctrPorts.length, T_map.F] := by
          dsimp only [B, sphLen, cap, M_c, R_c_map, ctrPorts, nSurv, T_map]; ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le le_rfl hb1) hb2) hb3) le_rfl

private lemma s4_cost_le {Fc topLen ctrLen nSurv sphLen : ℕ}
    (hFc : 4 * Fc + 1 ≤ sphLen) (htop : topLen ≤ sphLen) (hctr : ctrLen ≤ sphLen)
    (hnSurv : 2 * nSurv ≤ sphLen) :
    l107ChildCylBuildMapsCost Fc topLen ctrLen nSurv + 300 ≤ l107ChildCylStage4Cost sphLen := by
  rw [l107ChildCylBuildMapsCost.eq_def]
  unfold l107ChildCylStage4Cost
  wr_omega

private lemma s4_pre_ac
    (P0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15
      F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 C R1 R2 R3 R4 : Assn) :
    P0 * (A1 * (R1 * (A2 * (A3 * (A4 * (A5 * (R2 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 *
      (R3 * (A12 * (A13 * (A14 * (A15 * (R4 * (F1 * (F2 * (F3 * (F4 * (F5 * (F6 * (F7 *
      (F8 * (F9 * (F10 * (F11 * C)))))))))))))))))))))))))))))) =
    P0 * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 * (A12 * (A13 *
      (A14 * (A15 * (F1 * (F2 * (F3 * (F4 * (F5 * (F6 * (F7 * (F8 * (F9 * (F10 * (F11 *
      (C * (R1 * (R2 * (R3 * R4)))))))))))))))))))))))))))))) := by ac_rfl

private lemma s4_post_ac
    (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15
      B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 R1 R2 R3 R4 : Assn) :
    A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 * (A12 * (A13 * (A14 * (A15 *
      (B1 * (B2 * (B3 * (B4 * (B5 * (B6 * (B7 * (B8 * (B9 * (B10 * (B11 * (B12 * (B13 * (B14 * (B15 *
      (R1 * (R2 * (R3 * R4)))))))))))))))))))))))))))))))) =
    A1 * (R1 * (A2 * (A3 * (A4 * (A5 * (R2 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 *
      (R3 * (A12 * (A13 * (A14 * (A15 * (R4 * (B1 * (B2 * (B3 * (B4 * (B5 * (B6 * (B7 * (B8 *
      (B9 * (B10 * (B11 * (B12 * (B13 * (B14 * B15)))))))))))))))))))))))))))))))) := by ac_rfl

/-! ## 3. Main theorem: `l107ChildCylStage4_meets` -/

set_option maxHeartbeats 800000 in
/-- Stage 4 of `l107ChildCylCore` meets `l107ChildCylStage4Spec w` with cost
`l107ChildCylStage4Cost`. -/
public theorem l107ChildCylStage4_meets {w : ℕ} {p : Program} {f buildMapsP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage4 buildMapsP))
    (hBuildMaps : Meets w p buildMapsP ((l107ChildCylBuildMapsSpec w).withCost fun x _ =>
      l107ChildCylBuildMapsCost x.R_c_map.F x.topCyc.length
        (if x.m = 0 then x.ports.length else x.mCyc.length) x.survKs.length)) :
    Meets w p f ((l107ChildCylStage4Spec w).withCost fun s _ =>
      l107ChildCylStage4Cost (s.d.sph s.o).words.length) := by
  have hplain := (s4Plain_meets hp hBuildMaps).tri hp
  refine ⟨_, hp, fun s args => ?_⟩
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let cap := 3 * sphLen + 4
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let vInv := List.ofFn fun v : Fin nV => l107ChildVInv vList v.1
  let survKs := (B.l107PeelSurvKs s.m).map Fin.val
  let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat
  let M_c := B.l107PeelMap s.m hm
  let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
  let topCyc := (B.Γ (BandSphere.top s.n)).map Fin.val
  let mCyc := s.toPeelInput.mCycWords
  let ctrPorts := B.l107PeelCtrPorts s.m hm
  let nSurv := (B.l107PeelSurvKs s.m).length
  let bdryKs := l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)
  let bdryCells : List Cell := bdryKs.map fun j =>
    s.chData.ch.R_c.cells[j.1 + 1]'(by rw [s.chData.hRc_len, ← B.l107PeelOrdCells_length s.m hm]; have := j.2; wr_omega)
  let bdryFaces : Fin bdryCells.length → Fin R_c_map.F := fun p =>
    let j := bdryKs[p.1]'(by simpa [bdryCells] using p.2)
    ⟨((B.l107PeelOrdCells s.m hm)[j.1]'j.2).face, B.l107PeelOrdCells_face_lt s.m hm j⟩
  -- Unpack ⨆ binders and pure facts from pre
  dsimp only [Spec.withCost, l107ChildCylStage4Spec]
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine Tri.exists_pre fun sphP => Tri.exists_pre fun bLoad => Tri.exists_pre fun bPeel =>
    Tri.exists_pre fun bSets => Tri.exists_pre fun bMaps => Tri.exists_pre fun outM =>
    Tri.exists_pre fun inTop => Tri.exists_pre fun otn => ?_
  refine Tri.conseq (P := fun ρ =>
      ⌜args = [s.m, nV, nE, sphP, sphLen, bLoad, bPeel, bSets, bMaps] ∧
        L107Stage1OutValid s.toPeelInput outM inTop otn ∧
        2 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ l107CylCap sphLen < 2 ^ w ∧
        sphP + sphLen < 2 ^ w ∧
        bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
        bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
        bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
        bMaps + l107CylSzMaps sphLen < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ *
       Assn.list sphP B.words *
       l107Stage1LoadHeap s.toPeelInput bLoad *
       l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
       l107Stage2SetsHeap s bSets *
       Assn.free bMaps (l107CylSzMaps sphLen) *
       $ (l107ChildCylStage4Cost sphLen : ℤ)))
    ?_ (fun ρ => le_trans (le_of_eq (by simp only [mul_assoc]; exact mul_left_comm _ _ _)) (Assn.le_mul_gc _))
    (fun _ _ => Assn.le_mul_gc _)
  refine Tri.pure_pre fun hPre => ?_
  rcases hPre with ⟨hargs, hSt1, hw2, hnV1, hcapW, hsphP, hbLoad, hbPeel, hbSets, hbMaps⟩
  have hotnV : L107PeelOtnValid s.toPeelInput otn := hSt1.2.2.2.2.2.2
  have hotnL : otn.length = B.M.F := hotnV.1
  have hF_le : 4 * B.M.F + 1 ≤ sphLen := B.sph_F_le_words
  have hC_le : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hMcF_le : M_c.F ≤ B.M.F := B.l107PeelMap_F_le s.m hm
  obtain ⟨htop_le, hmCyc_le⟩ := l107CylCore_top_m_le B s.m hm
  have hsurv_le : nSurv ≤ B.cells.length := by
    dsimp only [nSurv]; unfold BandSphere.l107PeelSurvKs
    exact (List.length_filter_le _ _).trans (by simp)
  have hsurvKsL : survKs.length = nSurv := List.length_map _
  have hisIntL : isIntW.length = nSurv := by simp [isIntW, nSurv, BandSphere.l107PeelOrdCells_length]
  have hbdry_le : bdryCells.length ≤ nSurv := by
    simp only [bdryCells, List.length_map, bdryKs, l107ChildBdryKs, nSurv]
    exact (List.length_filter_le _ _).trans (by simp [BandSphere.l107PeelOrdCells_length])
  obtain ⟨hrelabel, hdomC, hvInvW, htopD, htopEq, hm0D, hmneD, hctrEq,
      ho1, ho21, ho22, hprepD, hRcV, hlen2, hnd2, happ2, hdisj2, hportW, hrefEq⟩ :=
    l107CylCore_buildMaps_pre s hnV1 hotnV s.chData
  have htopLenEq : topCyc.length = B.topList.length := by
    simp [topCyc, BandSphere.topList]
  have hctrLenEq : (if s.m = 0 then B.ports.length else mCyc.length) = ctrPorts.length := by
    dsimp only [ctrPorts]; rw [← hctrEq]
    split_ifs
    · rfl
    · simp [mCyc, L107CylCoreInput.toPeelInput]
  have hctr_le : (if s.m = 0 then B.ports.length else mCyc.length) ≤ sphLen := by
    split_ifs
    · exact B.sph_ports_le_words
    · exact hmCyc_le
  let bmIn : L107CylBuildMapsInput :=
    { m := s.m, nCells := B.cells.length, sphW := B.words, portsStart := partStart B.parts 2,
      ports := B.ports, lab := nodeMapLabEnc B.M, topCyc := topCyc, mCyc := mCyc,
      vInv := vInv, survKs := survKs, isIntW := isIntW, otn := otn,
      mLab := nodeMapLabEnc M_c, R_c_map := R_c_map, bdryCells := bdryCells,
      bdryFaces := bdryFaces, cap := cap }
  let x : S4Plain :=
    { bmIn := bmIn, nV := nV, nE := nE, sphLen := sphLen,
      meta0 := B.M.F, meta1 := B.fOpen.1, meta2 := B.fOut.1,
      outerF := (B.l107PeelOuterF s.m hm).1, ctrF := (B.l107PeelCenterF s.m hm).1,
      vLen := vList.length, eLen := eList.length,
      vCtrLen := V_ctr.length, eCtrLen := E_ctr.length,
      budget := l107ChildCylStage4Cost sphLen }
  have hcost : l107ChildCylBuildMapsCost R_c_map.F topCyc.length
      (if s.m = 0 then B.ports.length else mCyc.length) survKs.length + 300 ≤ x.budget := by
    rw [hsurvKsL]
    exact s4_cost_le (by change 4 * M_c.F + 1 ≤ sphLen; wr_omega) htop_le hctr_le (by wr_omega)
  let R : Assn :=
    s4LoadRest s.toPeelInput bLoad *
    s4PeelRest s.toPeelInput bPeel outM inTop *
    s4SetsRest s bSets *
    s4MapsSlack s bMaps
  refine ((hplain x args).frame R).conseq (fun ρ => ?_) (fun o _ => ?_)
  · -- Precondition entailment
    rw [s4Load_split s bLoad, s4Peel_split s bPeel outM inTop otn, s4Sets_split s bSets,
      s4Maps_split s bMaps]
    refine le_trans ?_ (Assn.le_mul_gc _)
    have hpreFact :
        args = [bmIn.m, x.nV, x.nE, sphP, x.sphLen, bLoad, bPeel, bSets, bMaps] ∧
        bmIn.cap = cap ∧ 7 < 2 ^ w ∧ cap < 2 ^ w ∧
        sphP + bmIn.sphW.length < 2 ^ w ∧
        bLoad + 6 * x.sphLen + 6 < 2 ^ w ∧
        bPeel + 7 * x.sphLen + 3 < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen + 5 < 2 ^ w ∧
        bMaps + 6 * x.sphLen + 4 * cap + 2 < 2 ^ w ∧
        bmIn.lab.length ≤ x.sphLen ∧ bmIn.topCyc.length ≤ x.sphLen ∧ bmIn.mCyc.length ≤ x.sphLen ∧
        bmIn.otn.length ≤ x.sphLen ∧ bmIn.R_c_map.F ≤ x.sphLen ∧
        (if bmIn.m = 0 then bmIn.ports.length else bmIn.mCyc.length) ≤ x.sphLen ∧
        bmIn.survKs.length ≤ x.sphLen ∧ bmIn.vInv.length = x.nV ∧
        bmIn.isIntW.length = bmIn.survKs.length ∧ bmIn.mLab.length = bmIn.R_c_map.F ∧
        (bmIn.mLab.map fun c => if c = 0 then 0 else bmIn.vInv.getD (c - 1) 0 + 1) =
          nodeMapLabEnc bmIn.R_c_map ∧
        (∀ c ∈ bmIn.mLab, c = 0 ∨ c - 1 < bmIn.vInv.length) ∧
        (∀ v < bmIn.vInv.length, bmIn.vInv.getD v 0 + 1 < 2 ^ w) ∧
        (∀ z ∈ bmIn.topCyc, z < bmIn.lab.length) ∧
        (bmIn.m = 0 → 4 < bmIn.sphW.length ∧ bmIn.sphW.getD 3 0 = bmIn.portsStart ∧
          bmIn.sphW.getD 4 0 = bmIn.portsStart + bmIn.ports.length ∧
          bmIn.portsStart + bmIn.ports.length ≤ bmIn.sphW.length ∧
          (bmIn.sphW.drop bmIn.portsStart).take bmIn.ports.length = bmIn.ports) ∧
        (bmIn.m ≠ 0 → ∀ z ∈ bmIn.mCyc, z < bmIn.lab.length) ∧
        (l107PrepRefineLists bmIn.sphW bmIn.nCells bmIn.survKs bmIn.isIntW bmIn.otn bmIn.vInv).1 =
          (List.ofFn fun p : Fin bmIn.bdryCells.length => (bmIn.bdryFaces p).1) ∧
        (l107PrepRefineLists bmIn.sphW bmIn.nCells bmIn.survKs bmIn.isIntW bmIn.otn bmIn.vInv).2.1 =
          (bmIn.bdryCells.map fun c => c.ports.getD 0 0) ∧
        (l107PrepRefineLists bmIn.sphW bmIn.nCells bmIn.survKs bmIn.isIntW bmIn.otn bmIn.vInv).2.2 =
          (bmIn.bdryCells.map fun c => c.ports.getD 1 0) ∧
        (∀ j < bmIn.survKs.length, bmIn.isIntW.getD j 0 = 0 →
          let k := bmIn.survKs.getD j 0
          4 + bmIn.nCells + k < bmIn.sphW.length ∧
          bmIn.sphW.getD (4 + bmIn.nCells + k) 0 < bmIn.sphW.length ∧
          bmIn.sphW.getD (bmIn.sphW.getD (4 + bmIn.nCells + k) 0) 0 < bmIn.otn.length ∧
          4 + k < bmIn.sphW.length ∧
          bmIn.sphW.getD (4 + k) 0 + 2 < bmIn.sphW.length ∧
          bmIn.sphW.getD (bmIn.sphW.getD (4 + k) 0 + 1) 0 < bmIn.vInv.length ∧
          bmIn.sphW.getD (bmIn.sphW.getD (4 + k) 0 + 2) 0 < bmIn.vInv.length) ∧
        bmIn.R_c_map.IsValid ∧
        (∀ i : Fin bmIn.bdryCells.length, bmIn.bdryCells[i].ports.length = 2) ∧
        (∀ i : Fin bmIn.bdryCells.length, bmIn.bdryCells[i].ports.Nodup) ∧
        (∀ i : Fin bmIn.bdryCells.length, bmIn.R_c_map.AppearsAround (bmIn.bdryFaces i) bmIn.bdryCells[i].ports) ∧
        (∀ i j : Fin bmIn.bdryCells.length, i ≠ j → ¬ bmIn.R_c_map.SameFace (bmIn.bdryFaces i) (bmIn.bdryFaces j)) ∧
        (∀ i : Fin bmIn.bdryCells.length, bmIn.bdryCells[i].ports.getD 0 0 + 1 < 2 ^ w ∧
          bmIn.bdryCells[i].ports.getD 1 0 + 1 < 2 ^ w) ∧
        bmIn.R_c_map.F + 4 * bmIn.bdryCells.length ≤ cap ∧
        bmIn.bdryCells.length ≤ bmIn.survKs.length ∧
        l107ChildCylBuildMapsCost bmIn.R_c_map.F bmIn.topCyc.length
          (if bmIn.m = 0 then bmIn.ports.length else bmIn.mCyc.length) bmIn.survKs.length + 300 ≤ x.budget := by
      unfold l107CylSzLoad at hbLoad
      unfold l107CylSzPeel at hbPeel
      unfold l107CylSzSets l107ChildBuildSetsScratch at hbSets
      unfold l107CylSzMaps l107CylCap at hbMaps
      unfold l107CylCap at hcapW
      refine ⟨hargs, rfl, by wr_omega, hcapW, hsphP,
        by dsimp only [x]; wr_omega, by dsimp only [x]; wr_omega, by dsimp only [x]; wr_omega,
        by dsimp only [x, cap]; wr_omega,
        by simp [bmIn, x, nodeMapLabEnc_length]; wr_omega, htop_le, hmCyc_le,
        by dsimp [bmIn, x]; wr_omega, by change M_c.F ≤ sphLen; wr_omega, hctr_le,
        by dsimp [bmIn, x]; rw [hsurvKsL]; wr_omega, by simp [bmIn, x, vInv],
        by dsimp [bmIn]; rw [hisIntL, hsurvKsL], by simp [bmIn, R_c_map, nodeMapLabEnc_length],
        hrelabel, hdomC, hvInvW, htopD, hm0D, hmneD, ho1, ho21, ho22, hprepD,
        hRcV, hlen2, hnd2, happ2, hdisj2, hportW,
        by change M_c.F + 4 * bdryCells.length ≤ 3 * sphLen + 4; wr_omega,
        by dsimp [bmIn]; rw [hsurvKsL]; exact hbdry_le, hcost⟩
    dsimp only [s4PlainSpec]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel
      (Assn.le_iSup_of bSets (Assn.le_iSup_of bMaps ?_))))
    have hsetsResEq : Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
        [vList.length, eList.length, V_ctr.length, E_ctr.length, nSurv] =
        Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
          [x.vLen, x.eLen, x.vCtrLen, x.eCtrLen, bmIn.survKs.length] := by
      rw [hsurvKsL]
    have htopFree : Assn.free bMaps B.topList.length = Assn.free bMaps bmIn.topCyc.length := by
      rw [← htopLenEq]
    have hctrFree : Assn.free (bMaps + sphLen) ctrPorts.length =
        Assn.free (bMaps + x.sphLen) (if bmIn.m = 0 then bmIn.ports.length else bmIn.mCyc.length) := by
      rw [← hctrLenEq]
    have hpFFree : Assn.free (bMaps + 3 * sphLen + 4 * cap) nSurv =
        Assn.free (bMaps + 3 * x.sphLen + 4 * (3 * x.sphLen + 4)) bmIn.survKs.length := by
      rw [hsurvKsL]
    have hpUFree : Assn.free (bMaps + 4 * sphLen + 4 * cap) nSurv =
        Assn.free (bMaps + 4 * x.sphLen + 4 * (3 * x.sphLen + 4)) bmIn.survKs.length := by
      rw [hsurvKsL]
    have hpVFree : Assn.free (bMaps + 5 * sphLen + 4 * cap) nSurv =
        Assn.free (bMaps + 5 * x.sphLen + 4 * (3 * x.sphLen + 4)) bmIn.survKs.length := by
      rw [hsurvKsL]
    rw [hsetsResEq, htopFree, hctrFree, hpFFree, hpUFree, hpVFree]
    simp only [mul_assoc]
    refine le_trans ?_ (Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul hpreFact le_rfl))
    dsimp only [R, x, bmIn, cap, nV, nE, sphLen, B, vList, eList, V_ctr, E_ctr, vInv, survKs,
      isIntW, M_c, R_c_map, topCyc, mCyc, ctrPorts, nSurv]
    simp only [mul_assoc]
    exact le_of_eq (s4_pre_ac ..)
  · -- Postcondition entailment
    dsimp only [s4PlainSpec]
    conv_lhs => simp only [Assn.iSup_mul]
    refine iSup_le fun sphP' => iSup_le fun bLoad' => iSup_le fun bPeel' =>
      iSup_le fun bSets' => iSup_le fun bMaps' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs', hret'⟩ => ?_
    have heq := hargs.symm.trans hargs'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, rfl, _, rfl, rfl, rfl, rfl⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of sphP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel
      (Assn.le_iSup_of bSets (Assn.le_iSup_of bMaps (Assn.le_iSup_of outM
        (Assn.le_iSup_of inTop (Assn.le_iSup_of otn ?_)))))))
    refine Assn.le_pure_mul ⟨hargs, hret', hSt1⟩ ?_
    have hsetsResEq : Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [x.vLen, x.eLen, x.vCtrLen, x.eCtrLen, bmIn.survKs.length] =
        Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
          [vList.length, eList.length, V_ctr.length, E_ctr.length, nSurv] := by
      rw [hsurvKsL]
    have htopListEq : (bmIn.topCyc.map fun z => bmIn.lab.getD z 0 - 1) = B.topList := htopEq
    have hctrPortsEq : (if bmIn.m = 0 then bmIn.ports else bmIn.mCyc.map fun z => bmIn.lab.getD z 0 - 1) =
        ctrPorts := hctrEq
    have hMtrEq : l107ChildRefineList bmIn.R_c_map bmIn.bdryCells bmIn.bdryFaces = s.chData.ch.T_c.map := hrefEq
    rw [hsetsResEq, htopListEq, hctrPortsEq, hMtrEq, hsurvKsL,
      s4Load_split s bLoad, s4Peel_split s bPeel outM inTop otn, s4Sets_split s bSets]
    have hmapsLe := s4Maps_merge_post s bMaps
    dsimp only [R, x, bmIn, cap, nV, nE, sphLen, B, vList, eList, V_ctr, E_ctr, vInv, survKs,
      isIntW, M_c, R_c_map, topCyc, mCyc, ctrPorts, nSurv] at hmapsLe ⊢
    refine le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hmapsLe))))
    simp only [mul_assoc]
    exact s4_post_ac ..

end MinorDecomp
