module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import WordRAM.Sep.Tactic

/-!
# Stage 6 of `l107ChildCylCore` (`L107ChildCylStage6`)

Proves `l107ChildCylStage6_meets`: `l107ChildCylStage6` meets `l107ChildCylStage6Spec w` with cost
`l107ChildCylStage6Cost`, emitting parts `4..8` via `l107EmitCylP4To8` and all variable-count tail
parts via `l107EmitCylTail`, and assembling the full encoded child cylinder `Assn.list outP out`.

The body is proved first against a plain-variable specification
`s6PlainSpec` that owns only the arrays touched by Stage 6, and then lifted to
`l107ChildCylStage6Spec` via `Tri.frame` and `Tri.conseq`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Plain-variable specification and proof for `l107ChildCylStage6` -/

private structure S6Plain where
  p48In : L107EmitP4To8Input
  pTailIn : L107EmitTailInput
  nV : ℕ
  nE : ℕ
  sphLen : ℕ
  vLen : ℕ
  vCtrLen : ℕ
  eCtrLen : ℕ
  ctrPortsLen : ℕ
  meta0 : ℕ
  meta1 : ℕ
  meta2 : ℕ
  meta4 : ℕ
  meta5 : ℕ
  p0 : ℕ
  budget : ℕ

private def s6PlainSpec (w : ℕ) : Spec S6Plain where
  pre := fun x args =>
    let p4 := x.p48In
    let pT := x.pTailIn
    let cylW := encParts pT.cylPartsL
    let sphW := encParts pT.sphParts
    let nG := pT.gapL.length
    let nSurv := pT.survKs.length
    let Ftr := p4.trT0.length
    let cap := 3 * x.sphLen + 4
    let cur1 := p4.cur0
    let p48 := l107CylP4To8Parts p4
    let cur2 := cur1 + p48.flatten.length
    let hdrCnt := 3 * pT.q + 2 * nG + (1 + nSurv)
    ⨆ (cylP : ℕ) (sphP : ℕ) (gapP : ℕ) (joinP : ℕ)
      (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bRay : ℕ) (bMaps : ℕ) (hp : ℕ),
      let rayEndP := hp + 8 + x.vLen + pT.eLen
      let outP := rayEndP + nG
      ⌜args = [pT.n, pT.m, x.nV, x.nE, nG, cylP, sphP, x.sphLen, gapP, joinP,
               bLoad, bPeel, bSets, bRay, bMaps, hp, cur1] ∧
        -- Consistency between p48In and pTailIn
        p4.sphW = sphW ∧ p4.nCells = pT.nCells ∧ p4.survKs = pT.survKs ∧
        p4.isIntW = pT.isIntW ∧ p4.otn = pT.otn ∧ p4.Fc = pT.Fc ∧
        pT.cur0 = cur2 ∧ pT.cap = p4.cap - p48.flatten.length ∧
        -- Cylinder metadata reads
        1 < cylW.length ∧ cylW.getD 1 0 = x.p0 ∧
        x.p0 + 1 < cylW.length ∧ cylW.getD x.p0 0 = pT.s ∧ cylW.getD (x.p0 + 1) 0 = pT.K ∧
        -- Arithmetic & address bounds for Stage 6
        2 < 2 ^ w ∧ 3 * pT.n < 2 ^ w ∧ pT.m + pT.q = 3 * pT.n ∧
        cylP + cylW.length < 2 ^ w ∧ sphP + sphW.length < 2 ^ w ∧
        gapP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧
        bLoad + 6 * x.sphLen + 6 < 2 ^ w ∧
        bPeel + 7 * x.sphLen + 3 < 2 ^ w ∧
        bPeel + 2 * x.sphLen + pT.otn.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen + 5 < 2 ^ w ∧
        bSets + 2 * x.nV + 2 * x.nE + pT.vInv.length < 2 ^ w ∧
        bSets + 3 * x.nV + 2 * x.nE + pT.eInv.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + nSurv < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + x.sphLen + nSurv < 2 ^ w ∧
        bRay + pT.q * pT.eLen < 2 ^ w ∧
        bMaps + 6 * x.sphLen + 4 * cap + 2 < 2 ^ w ∧
        outP + cur1 + p4.cap < 2 ^ w ∧ outP + 11 + hdrCnt < 2 ^ w ∧
        -- Domain preconditions for emitP48
        pT.isIntW.length = nSurv ∧
        p4.trT1.length = Ftr ∧ p4.trT2.length = Ftr ∧ p4.trLab.length = Ftr ∧
        pT.Fc + 4 * nSurv + 2 < 2 ^ w ∧
        p48.flatten.length ≤ p4.cap ∧
        (∀ j < nSurv, pT.isIntW.getD j 0 = 1 →
          let k := pT.survKs.getD j 0
          4 + pT.nCells + k < sphW.length ∧
          sphW.getD (4 + pT.nCells + k) 0 + 1 < sphW.length ∧
          sphW.getD (sphW.getD (4 + pT.nCells + k) 0) 0 < pT.otn.length ∧
          sphW.getD (sphW.getD (4 + pT.nCells + k) 0 + 1) 0 < pT.otn.length) ∧
        -- Domain preconditions for emitTail
        pT.joinL.length = nG ∧ pT.rayEnds.length = nG ∧
        pT.masks.length = pT.q ∧ (∀ c ∈ pT.masks, c.length = pT.eLen) ∧
        (l107CylTailParts pT).flatten.length ≤ pT.cap ∧
        3 + 2 * pT.nCells + (3 * pT.n + 2) + pT.m + pT.q ≤ pT.sphParts.length ∧
        9 + 2 * pT.s + pT.K ≤ pT.cylPartsL.length ∧
        (∀ i < pT.q, ∀ v ∈ pT.sphParts.getD (3 + 2 * pT.nCells + pT.m + i) [], v < pT.vInv.length) ∧
        (∀ i < pT.q, ∀ e ∈ pT.sphParts.getD (3 + 2 * pT.nCells + (3 * pT.n + 2) + pT.m + i) [],
          e < pT.eInv.length) ∧
        (∀ k < nG,
          let g := pT.gapL.getD k 0
          let rayV := pT.cylPartsL.getD (9 + 2 * pT.s + g) []
          let rayE := pT.cylPartsL.getD (9 + 2 * pT.s + pT.K + g) []
          let lo := pT.joinL.getD k 0
          let hi := pT.rayEnds.getD k 0
          9 + 2 * pT.s + pT.K + g < pT.cylPartsL.length ∧ lo ≤ hi ∧
          lo + (hi - lo + 1) ≤ rayV.length ∧
          lo + (hi - lo) ≤ rayE.length ∧
          (∀ v ∈ (rayV.drop lo).take (hi - lo + 1), v < pT.vInv.length) ∧
          (∀ e ∈ (rayE.drop lo).take (hi - lo), e < pT.eInv.length)) ∧
        (∀ j < nSurv, pT.isIntW.getD j 0 = 1 →
          let k := pT.survKs.getD j 0
          let cP := pT.sphParts.getD (3 + k) []
          let rP := pT.sphParts.getD (3 + pT.nCells + k) []
          let d := cP.getD 0 0
          k < pT.nCells ∧ 3 + pT.nCells + k < pT.sphParts.length ∧
          0 < cP.length ∧ 2 + d * d ≤ rP.length ∧
          rP.getD 0 0 < pT.otn.length ∧
          ∀ r < d, ∀ c < d, c ≠ r → rP.getD (2 + r * d + c) 0 < pT.otn.length) ∧
        -- Cost budget
        l107EmitCylP4To8Cost Ftr nSurv +
          l107EmitCylTailCost (l107CylTailParts pT).flatten.length pT.q nG nSurv + 400 ≤ x.budget⌝ *
      Assn.list cylP cylW *
      Assn.list sphP sphW *
      Assn.list gapP pT.gapL *
      Assn.list joinP pT.joinL *
      Assn.list rayEndP pT.rayEnds *
      Assn.list (bLoad + 6 * x.sphLen) [x.meta0, x.meta1, x.meta2, pT.nCells, x.meta4, x.meta5] *
      Assn.list (bPeel + 2 * x.sphLen) pT.otn *
      Assn.list (bPeel + 7 * x.sphLen) [pT.Fc, p4.outerF, p4.ctrF] *
      Assn.list (bSets + 2 * x.nV + 2 * x.nE) pT.vInv *
      Assn.list (bSets + 3 * x.nV + 2 * x.nE) pT.eInv *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE) pT.survKs *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + x.sphLen) pT.isIntW *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [x.vLen, pT.eLen, x.vCtrLen, x.eCtrLen, nSurv] *
      Assn.list bRay pT.masks.flatten *
      Assn.list (bMaps + 3 * x.sphLen) p4.trT0 *
      Assn.list (bMaps + 3 * x.sphLen + cap) p4.trT1 *
      Assn.list (bMaps + 3 * x.sphLen + 2 * cap) p4.trT2 *
      Assn.list (bMaps + 3 * x.sphLen + 3 * cap) p4.trLab *
      Assn.list (bMaps + 6 * x.sphLen + 4 * cap) [x.ctrPortsLen, Ftr] *
      Assn.free (outP + 6) 5 *
      Assn.free (outP + 11) hdrCnt *
      Assn.free (outP + cur1) p4.cap *
      $ (x.budget : ℤ)
  post := fun x args ret =>
    let p4 := x.p48In
    let pT := x.pTailIn
    let cylW := encParts pT.cylPartsL
    let sphW := encParts pT.sphParts
    let nG := pT.gapL.length
    let nSurv := pT.survKs.length
    let Ftr := p4.trT0.length
    let cap := 3 * x.sphLen + 4
    let cur1 := p4.cur0
    let p48 := l107CylP4To8Parts p4
    let cur2 := cur1 + p48.flatten.length
    let pTail := l107CylTailParts pT
    ⨆ (cylP : ℕ) (sphP : ℕ) (gapP : ℕ) (joinP : ℕ)
      (bLoad : ℕ) (bPeel : ℕ) (bSets : ℕ) (bRay : ℕ) (bMaps : ℕ) (hp : ℕ),
      let rayEndP := hp + 8 + x.vLen + pT.eLen
      let outP := rayEndP + nG
      ⌜args = [pT.n, pT.m, x.nV, x.nE, nG, cylP, sphP, x.sphLen, gapP, joinP,
               bLoad, bPeel, bSets, bRay, bMaps, hp, cur1] ∧
        ret = cur2 + pTail.flatten.length⌝ *
      Assn.list cylP cylW *
      Assn.list sphP sphW *
      Assn.list gapP pT.gapL *
      Assn.list joinP pT.joinL *
      Assn.list rayEndP pT.rayEnds *
      Assn.list (bLoad + 6 * x.sphLen) [x.meta0, x.meta1, x.meta2, pT.nCells, x.meta4, x.meta5] *
      Assn.list (bPeel + 2 * x.sphLen) pT.otn *
      Assn.list (bPeel + 7 * x.sphLen) [pT.Fc, p4.outerF, p4.ctrF] *
      Assn.list (bSets + 2 * x.nV + 2 * x.nE) pT.vInv *
      Assn.list (bSets + 3 * x.nV + 2 * x.nE) pT.eInv *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE) pT.survKs *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + x.sphLen) pT.isIntW *
      Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [x.vLen, pT.eLen, x.vCtrLen, x.eCtrLen, nSurv] *
      Assn.list bRay pT.masks.flatten *
      Assn.list (bMaps + 3 * x.sphLen) p4.trT0 *
      Assn.list (bMaps + 3 * x.sphLen + cap) p4.trT1 *
      Assn.list (bMaps + 3 * x.sphLen + 2 * cap) p4.trT2 *
      Assn.list (bMaps + 3 * x.sphLen + 3 * cap) p4.trLab *
      Assn.list (bMaps + 6 * x.sphLen + 4 * cap) [x.ctrPortsLen, Ftr] *
      Assn.list (outP + 6) (partEnds cur1 p48) *
      Assn.list (outP + 11) (partEnds cur2 pTail) *
      Assn.list (outP + cur1) p48.flatten *
      Assn.list (outP + cur2) pTail.flatten *
      Assn.free (outP + cur2 + pTail.flatten.length) (pT.cap - pTail.flatten.length)

attribute [local irreducible] l107EmitCylP4To8Cost l107EmitCylTailCost

set_option maxHeartbeats 1200000 in
private theorem s6Plain_meets {w : ℕ} {p : Program} {f emitP48P emitTailP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage6 emitP48P emitTailP))
    (hEmit48 : Meets w p emitP48P ((l107EmitCylP4To8Spec w).withCost fun x _ =>
      l107EmitCylP4To8Cost x.trT0.length x.survKs.length))
    (hEmitTail : Meets w p emitTailP ((l107EmitCylTailSpec w).withCost fun x _ =>
      l107EmitCylTailCost (l107CylTailParts x).flatten.length x.q x.gapL.length x.survKs.length)) :
    Meets w p f (s6PlainSpec w) := by
  sep_enter x with hsphEq hncEq hskEq hisEq hotnEq hFcEq hcur2Eq hcap2Eq
    hcyl1Lt hcylG1 hp0Lt hcylGs hcylGk
    hw2 h3nW hmq hcylW hsphW hgapW hjoinW
    hbLoad hbPeel hotnW hbSets hvInvW heInvW hskW hisW hbRay hbMaps houtW hhdrW
    hisL ht1L ht2L hlbL hFcW hp48Cap hp48Dom
    hjoinL hreL hmL hmCL hpTailCap hsphEnd hcylEnd hrvD hreD hraysD hchD hcost
  rcases x with ⟨p4, pT, nV, nE, sphLen, vLen, vCtrLen, eCtrLen, ctrPortsLen,
    meta0, meta1, meta2, meta4, meta5, p0v, budget⟩
  dsimp only at *
  -- Generalize postcondition so `sep_step` never unfolds it
  generalize hPost : (fun (o : Outcome) (_ : Regs) => (s6PlainSpec w).post _ _ o.value) = postFn
  -- Read p0, sCnt, kCnt from cylP
  sep_step
  have hp0_eq : p0 = p0v := by
    rw [hp0, ← List.getD_eq_getElem _ 0 hcyl1Lt]; exact hcylG1
  subst hp0_eq
  sep_step
  have hsCnt_eq : sCnt = pT.s := by
    rw [hsCnt, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hcylGs
  subst hsCnt_eq
  sep_step
  have hkCnt_eq : kCnt = pT.K := by
    rw [hkCnt, ← List.getD_eq_getElem _ 0 hp0Lt]; exact hcylGk
  subst hkCnt_eq
  -- metaP, nCells
  sep_step; subst metaP
  sep_step; subst nCells
  -- otnP, peelResP, Fc, outerF, ctrF
  sep_step; subst otnP
  sep_step; subst peelResP
  sep_step; subst Fc
  sep_step; subst outerF
  sep_step; subst ctrF
  -- bSets pointers and metadata
  sep_step; subst vInvP
  sep_step; subst eInvP
  sep_step; subst survKsP
  sep_step; subst isIntP
  sep_step; subst setsResP
  sep_step; subst vLen_1
  sep_step; subst eLen
  sep_step; subst nSurv
  -- bMaps pointers and Ftr
  sep_step; subst cap
  sep_step; subst trT0P
  sep_step; subst trT1P
  sep_step; subst trT2P
  sep_step; subst trLabP
  sep_step; subst res2P
  sep_step; subst Ftr
  -- q, rayEndP, outP
  sep_step
  have hq_eq : q = pT.q := by wr_omega
  subst hq_eq
  sep_step; subst rayEndP
  sep_step; subst outP
  -- Pre-prove side conditions for emitP48P
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hp4_isL : p4.isIntW.length = p4.survKs.length := by rw [hisEq, hskEq]; exact hisL
  have hp4_FcW : p4.Fc + 4 * p4.survKs.length + 2 < 2 ^ w := by rw [hFcEq, hskEq]; exact hFcW
  have hp4_sphW : sphP + p4.sphW.length < 2 ^ w := by rw [hsphEq]; exact hsphW
  have hp4_skW : bSets + 4 * nV + 4 * nE + p4.survKs.length < 2 ^ w := by rw [hskEq]; exact hskW
  have hp4_isW : bSets + 4 * nV + 4 * nE + sphLen + p4.survKs.length < 2 ^ w := by rw [hskEq]; exact hisW
  have hp4_otnW : bPeel + 2 * sphLen + p4.otn.length < 2 ^ w := by rw [hotnEq]; exact hotnW
  have hp4_out11 : hp_1 + 8 + vLen + pT.eLen + pT.gapL.length + 11 < 2 ^ w := by wr_omega
  have hp4_dom : ∀ j < p4.survKs.length, p4.isIntW.getD j 0 = 1 →
      let k := p4.survKs.getD j 0
      4 + p4.nCells + k < p4.sphW.length ∧
      p4.sphW.getD (4 + p4.nCells + k) 0 + 1 < p4.sphW.length ∧
      p4.sphW.getD (p4.sphW.getD (4 + p4.nCells + k) 0) 0 < p4.otn.length ∧
      p4.sphW.getD (p4.sphW.getD (4 + p4.nCells + k) 0 + 1) 0 < p4.otn.length := by
    rw [hskEq, hisEq, hncEq, hsphEq, hotnEq]; exact hp48Dom
  -- Rewrite atoms so emitP48P matches by exact syntax
  sep_apply (show Assn.list sphP (encParts pT.sphParts) = Assn.list sphP p4.sphW by rw [hsphEq])
  sep_apply (show Assn.list (bPeel + 2 * sphLen) pT.otn = Assn.list (bPeel + 2 * sphLen) p4.otn by rw [hotnEq])
  sep_apply (show Assn.list (bSets + 4 * nV + 4 * nE) pT.survKs = Assn.list (bSets + 4 * nV + 4 * nE) p4.survKs by rw [hskEq])
  sep_apply (show Assn.list (bSets + 4 * nV + 4 * nE + sphLen) pT.isIntW = Assn.list (bSets + 4 * nV + 4 * nE + sphLen) p4.isIntW by rw [hisEq])
  sep_apply (show Assn.list (bMaps + 3 * sphLen + 2 * (3 * sphLen + 4)) p4.trT2 =
      Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4)) p4.trT2 by congr 1; wr_omega)
  sep_apply (show Assn.list (bMaps + 3 * sphLen + 3 * (3 * sphLen + 4)) p4.trLab =
      Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4)) p4.trLab by congr 1; wr_omega)
  -- Call emitP48P
  sep_step from p4
  -- Restore atoms for emitTailP and postcondition
  sep_apply (show Assn.list sphP p4.sphW = Assn.list sphP (encParts pT.sphParts) by rw [hsphEq])
  sep_apply (show Assn.list (bPeel + 2 * sphLen) p4.otn = Assn.list (bPeel + 2 * sphLen) pT.otn by rw [hotnEq])
  sep_apply (show Assn.list (bSets + 4 * nV + 4 * nE) p4.survKs = Assn.list (bSets + 4 * nV + 4 * nE) pT.survKs by rw [hskEq])
  sep_apply (show Assn.list (bSets + 4 * nV + 4 * nE + sphLen) p4.isIntW = Assn.list (bSets + 4 * nV + 4 * nE + sphLen) pT.isIntW by rw [hisEq])
  sep_apply (show Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4)) p4.trT2 =
      Assn.list (bMaps + 3 * sphLen + 2 * (3 * sphLen + 4)) p4.trT2 by congr 1; wr_omega)
  sep_apply (show Assn.list (bMaps + 3 * sphLen + (3 * sphLen + 4) + (3 * sphLen + 4) + (3 * sphLen + 4)) p4.trLab =
      Assn.list (bMaps + 3 * sphLen + 3 * (3 * sphLen + 4)) p4.trLab by congr 1; wr_omega)
  sep_apply (show Assn.free (hp_1 + 8 + vLen + pT.eLen + pT.gapL.length + p4.cur0 + (l107CylP4To8Parts p4).flatten.length)
        (p4.cap - (l107CylP4To8Parts p4).flatten.length) =
      Assn.free (hp_1 + 8 + vLen + pT.eLen + pT.gapL.length + pT.cur0) pT.cap by
    rw [hcur2Eq, hcap2Eq]; congr 1; wr_omega)
  -- Pre-prove side conditions for emitTailP
  have hpT_reW : hp_1 + 8 + vLen + pT.eLen + pT.gapL.length < 2 ^ w := by wr_omega
  have hpT_outW : hp_1 + 8 + vLen + pT.eLen + pT.gapL.length + pT.cur0 + pT.cap < 2 ^ w := by
    rw [hcur2Eq, hcap2Eq]; wr_omega
  -- Call emitTailP
  sep_step from pT
  -- Return cur3
  subst hPost
  sep_step
  rw [hskEq]
  wr_linarith [hcost]

/-! ## 2. Opaque heap-focusing wrappers and pure assembly for Stage 6 -/

private noncomputable def s6LoadRest (s : L107PeelInput) (bLoad : ℕ) : Assn :=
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

private lemma s6Load_split (s : L107CylCoreInput) (bLoad : ℕ) :
    let B := s.d.sph s.o
    l107Stage1LoadHeap s.toPeelInput bLoad =
      s6LoadRest s.toPeelInput bLoad *
      Assn.list (bLoad + 6 * B.words.length)
        [B.M.F, B.fOpen.1, B.fOut.1, B.cells.length,
         ((B.Γ (BandSphere.top s.n)).map Fin.val).length, s.toPeelInput.mCycWords.length] := rfl

private noncomputable def s6PeelRest (s : L107PeelInput) (bPeel : ℕ) (outM inTop : List ℕ) : Assn :=
  let sphLen := s.B.words.length
  let F := s.B.M.F
  let M_c := s.B.l107PeelMap s.m s.hm
  (Assn.list bPeel outM * Assn.free (bPeel + F) (sphLen - F)) *
  (Assn.list (bPeel + sphLen) inTop * Assn.free (bPeel + sphLen + F) (sphLen - F)) *
  Assn.free (bPeel + 2 * sphLen + F) (sphLen - F) *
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
  Assn.block (bPeel + 7 * sphLen + 3) (10 * sphLen)

private lemma s6Peel_split (s : L107CylCoreInput) (bPeel : ℕ) (outM inTop otn : List ℕ) :
    let B := s.d.sph s.o
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn =
      s6PeelRest s.toPeelInput bPeel outM inTop *
      Assn.list (bPeel + 2 * B.words.length) otn *
      Assn.list (bPeel + 7 * B.words.length)
        [(B.l107PeelMap s.m hm).F, (B.l107PeelOuterF s.m hm).1, (B.l107PeelCenterF s.m hm).1] := by
  dsimp only [l107Stage1PeelHeap, s6PeelRest, L107CylCoreInput.toPeelInput]; ac_rfl

private noncomputable def s6SetsRest (s : L107CylCoreInput) (bSets : ℕ) : Assn :=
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
  Assn.list (bSets + 3 * nV + 3 * nE) (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
  Assn.list (bSets + 3 * nV + 4 * nE) (setMask nV (s.d.rimS s.m s.o)) *
  Assn.free (bSets + 4 * nV + 4 * nE + survKs.length) (nC - survKs.length) *
  Assn.free (bSets + 4 * nV + 4 * nE + nC) (sphLen - nC) *
  Assn.free (bSets + 4 * nV + 4 * nE + sphLen + isIntW.length) (nC - isIntW.length) *
  Assn.free (bSets + 4 * nV + 4 * nE + sphLen + nC) (sphLen - nC) *
  Assn.block (bSets + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen)

private lemma s6Sets_split (s : L107CylCoreInput) (bSets : ℕ) :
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
      s6SetsRest s bSets *
      Assn.list (bSets + 2 * nV + 2 * nE) (List.ofFn fun v : Fin nV => l107ChildVInv vList v.1) *
      Assn.list (bSets + 3 * nV + 2 * nE) (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
      Assn.list (bSets + 4 * nV + 4 * nE) (survKs.map Fin.val) *
      Assn.list (bSets + 4 * nV + 4 * nE + sphLen) isIntW *
      Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
        [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] := by
  dsimp only [l107Stage2SetsHeap, l107Stage2SetsBody, s6SetsRest]; ac_rfl

private noncomputable def s6RayRest (s : L107CylCoreInput) (bRay : ℕ) : Assn :=
  let B := s.d.sph s.o
  let sphLen := B.words.length
  let nE := s.S.graph.m
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  Assn.free (bRay + s.q * eList.length) ((3 * s.n - s.m) * nE - s.q * eList.length) *
  Assn.block (bRay + (3 * s.n - s.m) * nE) (l107ChildRayInnerScratch sphLen nE)

private lemma s6Ray_split (s : L107CylCoreInput) (bRay : ℕ) :
    let B := s.d.sph s.o
    let nE := s.S.graph.m
    let hmq : s.m + s.q ≤ 3 * s.n := by have := s.hmq; wr_omega
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let masksFlat := (List.ofFn fun i : Fin s.q =>
      l107ChildInnerMask B s.m s.q hmq E_ctr eList i).flatten
    l107Stage3RayHeap s bRay = s6RayRest s bRay * Assn.list bRay masksFlat := by
  dsimp only [l107Stage3RayHeap, s6RayRest]; ac_rfl

private noncomputable def s6MapsRest (s : L107CylCoreInput) (bMaps : ℕ) : Assn :=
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
  Assn.free (bMaps + 3 * sphLen + T_map.F) (cap - T_map.F) *
  Assn.free (bMaps + 3 * sphLen + cap + T_map.F) (cap - T_map.F) *
  Assn.free (bMaps + 3 * sphLen + 2 * cap + T_map.F) (cap - T_map.F) *
  Assn.free (bMaps + 3 * sphLen + 3 * cap + T_map.F) (cap - T_map.F) *
  Assn.block (bMaps + 3 * sphLen + 4 * cap) sphLen *
  Assn.block (bMaps + 4 * sphLen + 4 * cap) sphLen *
  Assn.block (bMaps + 5 * sphLen + 4 * cap) sphLen

private lemma s6Maps_split (s : L107CylCoreInput) (bMaps : ℕ) :
    let B := s.d.sph s.o
    let sphLen := B.words.length
    let cap := 3 * sphLen + 4
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let ctrPorts := B.l107PeelCtrPorts s.m hm
    let T_map := s.chData.ch.T_c.map
    l107Stage4MapsHeap s bMaps =
      s6MapsRest s bMaps *
      Assn.list (bMaps + 3 * sphLen) (mapT0Table T_map.toMap) *
      Assn.list (bMaps + 3 * sphLen + cap) (mapT1Table T_map.toMap) *
      Assn.list (bMaps + 3 * sphLen + 2 * cap) (mapT2Table T_map.toMap) *
      Assn.list (bMaps + 3 * sphLen + 3 * cap) (nodeMapLabEnc T_map) *
      Assn.list (bMaps + 6 * sphLen + 4 * cap) [ctrPorts.length, T_map.F] := by
  dsimp only [l107Stage4MapsHeap, s6MapsRest, l107CylCap]; ac_rfl

private noncomputable def s6EmitHead (s : L107CylCoreInput) (otn : List ℕ) (outP : ℕ) : Assn :=
  let B := s.d.sph s.o
  let nSurv := (B.l107PeelSurvKs s.m).length
  let nParts := 9 + 3 * s.q + 2 * s.nG s.o + (1 + nSurv)
  let hdrLen := nParts + 2
  let p03 := l107CylP0To3Parts (s.emitP03In otn 0)
  (outP ↦ nParts) * (outP + 1 ↦ hdrLen) *
  Assn.list (outP + 2) (partEnds hdrLen p03) *
  Assn.list (outP + hdrLen) p03.flatten

private lemma s6Emit_split (s : L107CylCoreInput) (otn : List ℕ) (outP outRem : ℕ) :
    let B := s.d.sph s.o
    let nSurv := (B.l107PeelSurvKs s.m).length
    let hdrLen := 9 + 3 * s.q + 2 * s.nG s.o + (1 + nSurv) + 2
    let cur1 := hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length
    l107Stage5EmitHeap s otn outP outRem =
      s6EmitHead s otn outP *
      Assn.free (outP + 6) 5 *
      Assn.free (outP + 11) (3 * s.q + 2 * s.nG s.o + (1 + nSurv)) *
      Assn.free (outP + cur1) (outRem - cur1) := by
  dsimp only [l107Stage5EmitHeap, s6EmitHead]
  rw [Nat.add_assoc outP]
  ac_rfl

private lemma s6_assemble_out (s : L107CylCoreInput) (otn : List ℕ) (outP : ℕ)
    (p48 pTail : List (List ℕ))
    (hp48Len : p48.length = 5)
    (hallLen : (l107CylP0To3Parts (s.emitP03In otn 0) ++ p48 ++ pTail).length =
      9 + 3 * s.q + 2 * s.nG s.o + (1 + ((s.d.sph s.o).l107PeelSurvKs s.m).length))
    (henc : encParts (l107CylP0To3Parts (s.emitP03In otn 0) ++ p48 ++ pTail) = s.outWords) :
    let nSurv := ((s.d.sph s.o).l107PeelSurvKs s.m).length
    let hdrLen := 9 + 3 * s.q + 2 * s.nG s.o + (1 + nSurv) + 2
    let cur1 := hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length
    let cur2 := cur1 + p48.flatten.length
    s6EmitHead s otn outP *
    Assn.list (outP + 6) (partEnds cur1 p48) *
    Assn.list (outP + 11) (partEnds cur2 pTail) *
    Assn.list (outP + cur1) p48.flatten *
    Assn.list (outP + cur2) pTail.flatten =
      Assn.list outP s.outWords := by
  intro nSurv hdrLen cur1 cur2
  let p03 := l107CylP0To3Parts (s.emitP03In otn 0)
  have hp03Len : p03.length = 4 := rfl
  have hthree := assn_encParts_three_split outP p03 p48 pTail
  dsimp only at hthree
  rw [hallLen, hp03Len, hp48Len, henc] at hthree
  have h6 : outP + 2 + 4 = outP + 6 := by wr_omega
  have h11 : outP + 2 + 4 + 5 = outP + 11 := by wr_omega
  rw [h6, h11] at hthree
  rw [← hthree]
  dsimp only [s6EmitHead, p03, cur1, cur2, hdrLen, nSurv]
  ac_rfl

private lemma s6_cost_le {n cylLen sphLen nG q Ftr nSurv tailFlatLen outLen : ℕ}
    (hq : q ≤ 3 * n)
    (hFtr : Ftr ≤ 3 * sphLen)
    (hnSurv : 2 * nSurv ≤ sphLen)
    (htail : tailFlatLen ≤ outLen)
    (hout : outLen ≤ 40 * (n + 1) * (cylLen + sphLen + nG + 1)) :
    l107EmitCylP4To8Cost Ftr nSurv + l107EmitCylTailCost tailFlatLen q nG nSurv + 400 ≤
      l107ChildCylStage6Cost n cylLen sphLen nG := by
  rw [l107EmitCylP4To8Cost.eq_def, l107EmitCylTailCost.eq_def]
  unfold l107ChildCylStage6Cost
  have h1 : cylLen + sphLen + nG + 1 ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2 : n ≤ (n + 1) * (cylLen + sphLen + nG + 1) := by wr_nlinarith
  wr_nlinarith

private lemma s6_pre_ac
    (P0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23
      R1 R2 R3 R4 R5 R6 : Assn) :
    P0 * (A1 * (A2 * (A3 * (A4 * (A5 * (R1 * (A6 * (R2 * (A7 * (A8 * (R3 * (A9 * (A10 *
      (A11 * (A12 * (A13 * (R4 * (A14 * (R5 * (A15 * (A16 * (A17 * (A18 * (A19 * (R6 *
      (A20 * (A21 * (A22 * A23)))))))))))))))))))))))))))) =
    P0 * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 * (A12 * (A13 *
      (A14 * (A15 * (A16 * (A17 * (A18 * (A19 * (A20 * (A21 * (A22 * (A23 *
      (R1 * (R2 * (R3 * (R4 * (R5 * R6)))))))))))))))))))))))))))) := by ac_rfl

private lemma s6_post_ac
    (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 B1 B2 B3 B4 B5
      R1 R2 R3 R4 R5 R6 : Assn) :
    A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 * (A12 * (A13 *
      (A14 * (A15 * (A16 * (A17 * (A18 * (A19 * (B1 * (B2 * (B3 * (B4 * (B5 *
      (R1 * (R2 * (R3 * (R4 * (R5 * R6)))))))))))))))))))))))))))) =
    A1 * (A2 * (A3 * (A4 * (A5 * (R1 * (A6 * (R2 * (A7 * (A8 * (R3 * (A9 * (A10 *
      (A11 * (A12 * (A13 * (R4 * (A14 * (R5 * (A15 * (A16 * (A17 * (A18 * (A19 * (R6 *
      (B1 * (B2 * (B3 * (B4 * B5)))))))))))))))))))))))))))) := by ac_rfl

/-! ## 3. Main theorem: `l107ChildCylStage6_meets` -/

set_option maxHeartbeats 600000 in
/-- Stage 6 of `l107ChildCylCore` meets `l107ChildCylStage6Spec w` with cost
`l107ChildCylStage6Cost`. -/
public theorem l107ChildCylStage6_meets {w : ℕ} {p : Program} {f emitP48P emitTailP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage6 emitP48P emitTailP))
    (hEmit48 : Meets w p emitP48P ((l107EmitCylP4To8Spec w).withCost fun x _ =>
      l107EmitCylP4To8Cost x.trT0.length x.survKs.length))
    (hEmitTail : Meets w p emitTailP ((l107EmitCylTailSpec w).withCost fun x _ =>
      l107EmitCylTailCost (l107CylTailParts x).flatten.length x.q x.gapL.length x.survKs.length)) :
    Meets w p f ((l107ChildCylStage6Spec w).withCost fun s _ =>
      l107ChildCylStage6Cost s.n (encodeCylinder s.T s.hR s.arcChoice s.hN s.P).length
        (s.d.sph s.o).words.length (s.nG s.o)) := by
  have hplain := (s6Plain_meets hp hEmit48 hEmitTail).tri hp
  refine ⟨_, hp, fun s args => ?_⟩
  let B := s.d.sph s.o
  let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
  let cylPartsL := cylParts s.T s.hR s.arcChoice s.hN s.P
  let sphLen := B.words.length
  let nV := s.S.graph.n
  let nE := s.S.graph.m
  let nG := s.nG s.o
  let outReg := s.outReg
  let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
  let hmq : s.m + s.q ≤ 3 * s.n := by have := s.hmq; wr_omega
  let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
  let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
  let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
  let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
  let vInv := List.ofFn fun v : Fin nV => l107ChildVInv vList v.1
  let eInv := List.ofFn fun e : Fin nE => l107ChildEInv eList e.1
  let survKs := (B.l107PeelSurvKs s.m).map Fin.val
  let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m hm j).toNat
  let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
  let masks := List.ofFn fun i : Fin s.q => l107ChildInnerMask B s.m s.q hmq E_ctr eList i
  let M_c := B.l107PeelMap s.m hm
  let outerF := (B.l107PeelOuterF s.m hm).1
  let ctrF := (B.l107PeelCenterF s.m hm).1
  let T_map := s.chData.ch.T_c.map
  let nSurv := (B.l107PeelSurvKs s.m).length
  let nParts := 9 + 3 * s.q + 2 * nG + (1 + nSurv)
  let hdrLen := nParts + 2
  let outRem := outReg - (vList.length + eList.length + nG)
  -- Unpack ⨆ binders and pure facts from pre
  dsimp only [Spec.withCost, l107ChildCylStage6Spec]
  simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine Tri.exists_pre fun cylP => Tri.exists_pre fun sphP => Tri.exists_pre fun gapP =>
    Tri.exists_pre fun joinP => Tri.exists_pre fun bLoad => Tri.exists_pre fun bPeel =>
    Tri.exists_pre fun bSets => Tri.exists_pre fun bRay => Tri.exists_pre fun bMaps =>
    Tri.exists_pre fun hp_1 => Tri.exists_pre fun outM => Tri.exists_pre fun inTop =>
    Tri.exists_pre fun otn => ?_
  -- Pull out the pure precondition fact
  refine Tri.conseq (P := fun ρ => ⌜args = [s.n, s.m, nV, nE, nG, cylP, sphP, sphLen, gapP, joinP,
        bLoad, bPeel, bSets, bRay, bMaps, hp_1,
        hdrLen + (l107CylP0To3Parts (s.emitP03In otn 0)).flatten.length] ∧
      s.S.graph.IsValid ∧ L107Stage1OutValid s.toPeelInput outM inTop otn ∧
      2 < 2 ^ w ∧ 3 * s.n < 2 ^ w ∧
      cylP + cylEnc.length < 2 ^ w ∧ sphP + sphLen < 2 ^ w ∧
      gapP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧
      bLoad + l107CylSzLoad sphLen < 2 ^ w ∧
      bPeel + l107CylSzPeel sphLen < 2 ^ w ∧
      bSets + l107CylSzSets sphLen nV nE < 2 ^ w ∧
      bRay + l107CylSzRay s.n s.m sphLen nE < 2 ^ w ∧
      bMaps + l107CylSzMaps sphLen < 2 ^ w ∧
      hp_1 + 8 + outReg < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ *
       Assn.list cylP cylEnc * Assn.list sphP B.words *
       Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
       Assn.list joinP (List.ofFn fun k => s.d.join s.o k) *
       Assn.list (hp_1 + 8 + vList.length + eList.length) rayEnds *
       l107Stage1LoadHeap s.toPeelInput bLoad *
       l107Stage1PeelHeap s.toPeelInput bPeel outM inTop otn *
       l107Stage2SetsHeap s bSets *
       l107Stage3RayHeap s bRay *
       l107Stage4MapsHeap s bMaps *
       l107Stage5EmitHeap s otn (hp_1 + 8 + vList.length + eList.length + nG) outRem *
       $ (l107ChildCylStage6Cost s.n cylEnc.length sphLen nG : ℤ)))
    ?_ (fun ρ => le_trans (le_of_eq (by simp only [mul_assoc]; exact mul_left_comm _ _ _)) (Assn.le_mul_gc _))
    (fun _ _ => Assn.le_mul_gc _)
  refine Tri.pure_pre fun hPre => ?_
  rcases hPre with ⟨hargs, hGv, hSt1, hw2, h3nW, hcylP, hsphP, hgapP, hjoinP,
    hbLoad, hbPeel, hbSets, hbRay, hbMaps, hhp⟩
  -- Pure math derivations
  let p03 := l107CylP0To3Parts (s.emitP03In otn 0)
  let cur1 := hdrLen + p03.flatten.length
  let outP0 := hp_1 + 8 + vList.length + eList.length + nG
  let p48In : L107EmitP4To8Input :=
    { sphW := B.words, nCells := B.cells.length, survKs := survKs, isIntW := isIntW,
      otn := otn, Fc := M_c.F, outerF := outerF, ctrF := ctrF,
      trT0 := mapT0Table T_map.toMap, trT1 := mapT1Table T_map.toMap,
      trT2 := mapT2Table T_map.toMap, trLab := nodeMapLabEnc T_map,
      cur0 := cur1, cap := outRem - cur1 }
  let p48 := l107CylP4To8Parts p48In
  let cur2 := cur1 + p48.flatten.length
  let pTailIn : L107EmitTailInput :=
    { n := s.n, m := s.m, q := s.q, s := s.s, K := s.K, nCells := B.cells.length,
      eLen := eList.length, Fc := M_c.F, cylPartsL := cylPartsL, sphParts := B.parts,
      vInv := vInv, eInv := eInv, survKs := survKs, isIntW := isIntW, otn := otn,
      gapL := List.ofFn (fun k => (s.gap s.o k).1), joinL := List.ofFn (fun k => s.d.join s.o k),
      rayEnds := rayEnds, masks := masks, cur0 := cur2, cap := outRem - cur2 }
  let pTail := l107CylTailParts pTailIn
  let x : S6Plain :=
    { p48In := p48In, pTailIn := pTailIn,
      nV := nV, nE := nE, sphLen := sphLen, vLen := vList.length,
      vCtrLen := V_ctr.length, eCtrLen := E_ctr.length,
      ctrPortsLen := (B.l107PeelCtrPorts s.m hm).length,
      meta0 := B.M.F, meta1 := B.fOpen.1, meta2 := B.fOut.1,
      meta4 := ((B.Γ (BandSphere.top s.n)).map Fin.val).length,
      meta5 := s.toPeelInput.mCycWords.length,
      p0 := partStart cylPartsL 0,
      budget := l107ChildCylStage6Cost s.n cylEnc.length sphLen nG }
  have hotnV : L107PeelOtnValid s.toPeelInput otn := hSt1.2.2.2.2.2.2
  have hotnL : otn.length = B.M.F := hotnV.1
  have hF_le : 4 * B.M.F + 1 ≤ sphLen := B.sph_F_le_words
  have hC_le : 2 * B.cells.length ≤ sphLen := B.sph_cells_le_words
  have hMcF_le : M_c.F ≤ B.M.F := B.l107PeelMap_F_le s.m hm
  have hvList_le : vList.length ≤ nV := (List.length_filter_le _ _).trans (by simp)
  have heList_le : eList.length ≤ nE := (List.length_filter_le _ _).trans (by simp)
  have hsurv_le : nSurv ≤ B.cells.length := by
    dsimp only [nSurv]; unfold BandSphere.l107PeelSurvKs
    exact (List.length_filter_le _ _).trans (by simp)
  have hsurvKsL : survKs.length = nSurv := List.length_map _
  have hisIntL : isIntW.length = nSurv := by simp [isIntW, nSurv, BandSphere.l107PeelOrdCells_length]
  have hT_F_le : T_map.F ≤ B.M.F + 4 * B.cells.length := by
    dsimp only [T_map]; rw [s.chData.hT_map]; unfold l107ChildTracedMap
    have hbdry : (l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)).length ≤
        B.cells.length := by
      unfold l107ChildBdryKs
      have h1 : ((List.finRange (B.l107PeelOrdCells s.m hm).length).filter
          (fun k => !B.l107PeelIsInt s.m hm k)).length ≤ (B.l107PeelSurvKs s.m).length :=
        (List.length_filter_le _ _).trans (by simp [BandSphere.l107PeelOrdCells_length])
      exact h1.trans hsurv_le
    dsimp only; rw [l107ChildRefineList_F, List.length_map]
    change M_c.F + 4 * (l107ChildBdryKs (B.l107PeelOrdCells s.m hm).length (B.l107PeelIsInt s.m hm)).length ≤ _
    wr_omega
  have houtCap_le : 40 * (s.n + 1) * (cylEnc.length + sphLen + nG + 1) ≤ outRem := by
    dsimp only [outRem, outReg, L107CylCoreInput.outReg, l107CylOutCap, cylEnc, sphLen, B, nG]; wr_omega
  have houtLen_le : s.outWords.length ≤ 40 * (s.n + 1) * (cylEnc.length + sphLen + nG + 1) :=
    l107ChildCyl_length_le_parts s.d s.hP s.hgap s.hmq s.hA s.o s.chData
  obtain ⟨hcyl1, _, hcylS, hcylK, _, _, hcylP0Lt, _⟩ :=
    l107_cyl_meta_get s.T s.hR s.arcChoice s.hN s.P
  have hcylLen2 : 1 < cylEnc.length := by
    have : 0 < cylPartsL.length := by rw [cylParts_length]; wr_omega
    unfold cylEnc encodeCylinder encParts; simp [partStarts_length]
  obtain ⟨hallLen, hencEq, _, _, _, _, _, _, hp48Dom, hsphEnd, hcylEnd, hringsV, hringsE,
      hraysD, hchordsD⟩ :=
    l107CylCore_emit_pre s hGv hotnV s.chData
  have hallLen' : (p03 ++ p48 ++ pTail).length = nParts :=
    hallLen.trans (by simp only [List.length_map]; rfl)
  have hencEq' : encParts (p03 ++ p48 ++ pTail) = s.outWords := hencEq
  have houtLenEq : s.outWords.length = hdrLen + p03.flatten.length + p48.flatten.length + pTail.flatten.length := by
    rw [← hencEq']; unfold encParts
    simp only [List.length_append, List.length_cons, partStarts_length, hallLen',
      List.flatten_append, List.length_append]
    dsimp only [hdrLen]; wr_omega
  have hmasksW : bRay + s.q * eList.length < 2 ^ w := by
    have hq_eq : 3 * s.n - s.m = s.q := by have := s.hmq; wr_omega
    have : s.q * eList.length ≤ (3 * s.n - s.m) * nE := by
      rw [hq_eq]; exact Nat.mul_le_mul_left _ heList_le
    unfold l107CylSzRay l107ChildRayInnerScratch at hbRay; wr_omega
  have ht0L : (mapT0Table T_map.toMap).length = T_map.F := mapT0Table_length _
  have ht1L : (mapT1Table T_map.toMap).length = T_map.F := mapT1Table_length _
  have ht2L : (mapT2Table T_map.toMap).length = T_map.F := mapT2Table_length _
  have hlbL : (nodeMapLabEnc T_map).length = T_map.F := nodeMapLabEnc_length _
  have hcost : l107EmitCylP4To8Cost T_map.F nSurv +
      l107EmitCylTailCost pTail.flatten.length s.q nG nSurv + 400 ≤ x.budget :=
    s6_cost_le (by have := s.hmq; wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) houtLen_le
  -- Frame out the untouched stage-heap pieces and apply `hplain x args`
  let R : Assn :=
    s6LoadRest s.toPeelInput bLoad *
    s6PeelRest s.toPeelInput bPeel outM inTop *
    s6SetsRest s bSets *
    s6RayRest s bRay *
    s6MapsRest s bMaps *
    s6EmitHead s otn outP0
  refine ((hplain x args).frame R).conseq (fun ρ => ?_) (fun o _ => ?_)
  · -- Precondition entailment
    rw [s6Load_split s bLoad, s6Peel_split s bPeel outM inTop otn, s6Sets_split s bSets,
      s6Ray_split s bRay, s6Maps_split s bMaps, s6Emit_split s otn outP0 outRem]
    refine le_trans ?_ (Assn.le_mul_gc _)
    have hpreFact :
        args = [pTailIn.n, pTailIn.m, x.nV, x.nE, pTailIn.gapL.length, cylP, sphP, x.sphLen,
          gapP, joinP, bLoad, bPeel, bSets, bRay, bMaps, hp_1, p48In.cur0] ∧
        p48In.sphW = encParts pTailIn.sphParts ∧ p48In.nCells = pTailIn.nCells ∧
        p48In.survKs = pTailIn.survKs ∧ p48In.isIntW = pTailIn.isIntW ∧
        p48In.otn = pTailIn.otn ∧ p48In.Fc = pTailIn.Fc ∧
        pTailIn.cur0 = p48In.cur0 + p48.flatten.length ∧
        pTailIn.cap = p48In.cap - p48.flatten.length ∧
        1 < (encParts pTailIn.cylPartsL).length ∧
        (encParts pTailIn.cylPartsL).getD 1 0 = x.p0 ∧
        x.p0 + 1 < (encParts pTailIn.cylPartsL).length ∧
        (encParts pTailIn.cylPartsL).getD x.p0 0 = pTailIn.s ∧
        (encParts pTailIn.cylPartsL).getD (x.p0 + 1) 0 = pTailIn.K ∧
        2 < 2 ^ w ∧ 3 * pTailIn.n < 2 ^ w ∧ pTailIn.m + pTailIn.q = 3 * pTailIn.n ∧
        cylP + (encParts pTailIn.cylPartsL).length < 2 ^ w ∧
        sphP + (encParts pTailIn.sphParts).length < 2 ^ w ∧
        gapP + pTailIn.gapL.length < 2 ^ w ∧ joinP + pTailIn.gapL.length < 2 ^ w ∧
        bLoad + 6 * x.sphLen + 6 < 2 ^ w ∧
        bPeel + 7 * x.sphLen + 3 < 2 ^ w ∧
        bPeel + 2 * x.sphLen + pTailIn.otn.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen + 5 < 2 ^ w ∧
        bSets + 2 * x.nV + 2 * x.nE + pTailIn.vInv.length < 2 ^ w ∧
        bSets + 3 * x.nV + 2 * x.nE + pTailIn.eInv.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + pTailIn.survKs.length < 2 ^ w ∧
        bSets + 4 * x.nV + 4 * x.nE + x.sphLen + pTailIn.survKs.length < 2 ^ w ∧
        bRay + pTailIn.q * pTailIn.eLen < 2 ^ w ∧
        bMaps + 6 * x.sphLen + 4 * (3 * x.sphLen + 4) + 2 < 2 ^ w ∧
        (hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length) + p48In.cur0 + p48In.cap < 2 ^ w ∧
        (hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length) + 11 +
          (3 * pTailIn.q + 2 * pTailIn.gapL.length + (1 + pTailIn.survKs.length)) < 2 ^ w ∧
        pTailIn.isIntW.length = pTailIn.survKs.length ∧
        p48In.trT1.length = p48In.trT0.length ∧ p48In.trT2.length = p48In.trT0.length ∧
        p48In.trLab.length = p48In.trT0.length ∧
        pTailIn.Fc + 4 * pTailIn.survKs.length + 2 < 2 ^ w ∧
        p48.flatten.length ≤ p48In.cap ∧
        (∀ j < pTailIn.survKs.length, pTailIn.isIntW.getD j 0 = 1 →
          let k := pTailIn.survKs.getD j 0
          4 + pTailIn.nCells + k < (encParts pTailIn.sphParts).length ∧
          (encParts pTailIn.sphParts).getD (4 + pTailIn.nCells + k) 0 + 1 < (encParts pTailIn.sphParts).length ∧
          (encParts pTailIn.sphParts).getD ((encParts pTailIn.sphParts).getD (4 + pTailIn.nCells + k) 0) 0 < pTailIn.otn.length ∧
          (encParts pTailIn.sphParts).getD ((encParts pTailIn.sphParts).getD (4 + pTailIn.nCells + k) 0 + 1) 0 < pTailIn.otn.length) ∧
        pTailIn.joinL.length = pTailIn.gapL.length ∧ pTailIn.rayEnds.length = pTailIn.gapL.length ∧
        pTailIn.masks.length = pTailIn.q ∧ (∀ c ∈ pTailIn.masks, c.length = pTailIn.eLen) ∧
        pTail.flatten.length ≤ pTailIn.cap ∧
        3 + 2 * pTailIn.nCells + (3 * pTailIn.n + 2) + pTailIn.m + pTailIn.q ≤ pTailIn.sphParts.length ∧
        9 + 2 * pTailIn.s + pTailIn.K ≤ pTailIn.cylPartsL.length ∧
        (∀ i < pTailIn.q, ∀ v ∈ pTailIn.sphParts.getD (3 + 2 * pTailIn.nCells + pTailIn.m + i) [], v < pTailIn.vInv.length) ∧
        (∀ i < pTailIn.q, ∀ e ∈ pTailIn.sphParts.getD (3 + 2 * pTailIn.nCells + (3 * pTailIn.n + 2) + pTailIn.m + i) [],
          e < pTailIn.eInv.length) ∧
        (∀ k < pTailIn.gapL.length,
          let g := pTailIn.gapL.getD k 0
          let rayV := pTailIn.cylPartsL.getD (9 + 2 * pTailIn.s + g) []
          let rayE := pTailIn.cylPartsL.getD (9 + 2 * pTailIn.s + pTailIn.K + g) []
          let lo := pTailIn.joinL.getD k 0
          let hi := pTailIn.rayEnds.getD k 0
          9 + 2 * pTailIn.s + pTailIn.K + g < pTailIn.cylPartsL.length ∧ lo ≤ hi ∧
          lo + (hi - lo + 1) ≤ rayV.length ∧
          lo + (hi - lo) ≤ rayE.length ∧
          (∀ v ∈ (rayV.drop lo).take (hi - lo + 1), v < pTailIn.vInv.length) ∧
          (∀ e ∈ (rayE.drop lo).take (hi - lo), e < pTailIn.eInv.length)) ∧
        (∀ j < pTailIn.survKs.length, pTailIn.isIntW.getD j 0 = 1 →
          let k := pTailIn.survKs.getD j 0
          let cP := pTailIn.sphParts.getD (3 + k) []
          let rP := pTailIn.sphParts.getD (3 + pTailIn.nCells + k) []
          let d := cP.getD 0 0
          k < pTailIn.nCells ∧ 3 + pTailIn.nCells + k < pTailIn.sphParts.length ∧
          0 < cP.length ∧ 2 + d * d ≤ rP.length ∧
          rP.getD 0 0 < pTailIn.otn.length ∧
          ∀ r < d, ∀ c < d, c ≠ r → rP.getD (2 + r * d + c) 0 < pTailIn.otn.length) ∧
        l107EmitCylP4To8Cost p48In.trT0.length pTailIn.survKs.length +
          l107EmitCylTailCost pTail.flatten.length pTailIn.q pTailIn.gapL.length pTailIn.survKs.length + 400 ≤ x.budget := by
      unfold l107CylSzLoad at hbLoad
      unfold l107CylSzPeel at hbPeel
      unfold l107CylSzSets l107ChildBuildSetsScratch at hbSets
      unfold l107CylSzMaps l107CylCap at hbMaps
      refine ⟨by rw [hargs]; simp only [x, pTailIn, p48In, List.length_ofFn]; rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only [pTailIn, p48In, cur2]; wr_omega,
        hcylLen2, hcyl1, by exact Nat.lt_trans (Nat.lt_succ_self _) hcylP0Lt,
        hcylS, hcylK,
        hw2, h3nW, s.hmq, hcylP, hsphP,
        by simpa [pTailIn, nG] using hgapP, by simpa [pTailIn, nG] using hjoinP,
        by dsimp only [x]; wr_omega, by dsimp only [x]; wr_omega, by dsimp [x, pTailIn]; wr_omega,
        by dsimp only [x]; wr_omega, by simp [x, pTailIn, vInv]; wr_omega, by simp [x, pTailIn, eInv]; wr_omega,
        by dsimp [x, pTailIn]; rw [hsurvKsL]; wr_omega,
        by dsimp [x, pTailIn]; rw [hsurvKsL]; wr_omega,
        hmasksW, by dsimp only [x]; wr_omega,
        by simp only [pTailIn, p48In, List.length_ofFn]; dsimp only [cur1, outRem, x]; wr_omega,
        by simp only [pTailIn, List.length_ofFn, hsurvKsL]; dsimp only [outRem, hdrLen, nParts, cur1, x]; wr_omega,
        by dsimp [pTailIn]; rw [hisIntL, hsurvKsL],
        by dsimp [p48In]; rw [ht1L, ht0L],
        by dsimp [p48In]; rw [ht2L, ht0L],
        by dsimp [p48In]; rw [hlbL, ht0L],
        by dsimp [pTailIn]; rw [hsurvKsL]; wr_omega,
        by dsimp only [p48In, cur1]; wr_omega,
        hp48Dom,
        by simp [pTailIn], by simp [pTailIn, rayEnds],
        by simp [pTailIn, masks],
        fun c hc => by simp only [pTailIn, masks, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; simp [pTailIn, l107ChildInnerMask],
        by dsimp only [pTailIn, cur2, cur1]; wr_omega,
        hsphEnd, hcylEnd, hringsV, hringsE,
        fun k hk => hraysD k (by simpa [pTailIn] using hk), hchordsD,
        by simpa only [p48In, pTailIn, ht0L, hsurvKsL, List.length_ofFn] using hcost⟩
    dsimp only [s6PlainSpec]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of gapP
      (Assn.le_iSup_of joinP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel
        (Assn.le_iSup_of bSets (Assn.le_iSup_of bRay (Assn.le_iSup_of bMaps
          (Assn.le_iSup_of hp_1 ?_)))))))))
    have hgapLen : pTailIn.gapL.length = nG := by simp [pTailIn, nG]
    have hskLen : pTailIn.survKs.length = nSurv := hsurvKsL
    have hhdrEq : Assn.free (hp_1 + 8 + vList.length + eList.length + nG + 11)
        (3 * s.q + 2 * nG + (1 + nSurv)) =
        Assn.free (hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + 11)
          (3 * pTailIn.q + 2 * pTailIn.gapL.length + (1 + pTailIn.survKs.length)) := by
      rw [hgapLen, hskLen]
    have hcurEq : Assn.free (outP0 + cur1) (outRem - cur1) =
        Assn.free (hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + p48In.cur0) p48In.cap := by
      rw [hgapLen]
    have h6Eq : Assn.free (outP0 + 6) 5 =
        Assn.free (hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + 6) 5 := by
      rw [hgapLen]
    have hsetsResEq : Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
        [vList.length, eList.length, V_ctr.length, E_ctr.length, nSurv] =
        Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
          [x.vLen, pTailIn.eLen, x.vCtrLen, x.eCtrLen, pTailIn.survKs.length] := by
      rw [hskLen]
    have hres2Eq : Assn.list (bMaps + 6 * sphLen + 4 * (3 * sphLen + 4))
        [(B.l107PeelCtrPorts s.m hm).length, T_map.F] =
        Assn.list (bMaps + 6 * x.sphLen + 4 * (3 * x.sphLen + 4))
          [x.ctrPortsLen, p48In.trT0.length] := by
      dsimp only [p48In]; rw [ht0L]
    rw [h6Eq, hhdrEq, hcurEq, hsetsResEq, hres2Eq]
    simp only [mul_assoc]
    refine le_trans ?_ (Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul hpreFact le_rfl))
    dsimp only [R, x, p48In, pTailIn, outP0, nG, nV, nE, sphLen, B, cylEnc, cylPartsL,
      vList, eList, V_ctr, E_ctr, vInv, eInv, survKs, isIntW, rayEnds, masks, M_c, outerF, ctrF, T_map, nSurv]
    simp only [mul_assoc]
    exact le_of_eq (s6_pre_ac ..)
  · -- Postcondition entailment
    dsimp only [s6PlainSpec]
    conv_lhs => simp only [Assn.iSup_mul]
    refine iSup_le fun cylP' => iSup_le fun sphP' => iSup_le fun gapP' =>
      iSup_le fun joinP' => iSup_le fun bLoad' => iSup_le fun bPeel' =>
      iSup_le fun bSets' => iSup_le fun bRay' => iSup_le fun bMaps' =>
      iSup_le fun hp' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs', hret'⟩ => ?_
    have heq := hargs.symm.trans hargs'
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨_, _, _, _, _, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := heq
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cylP (Assn.le_iSup_of sphP (Assn.le_iSup_of gapP
      (Assn.le_iSup_of joinP (Assn.le_iSup_of bLoad (Assn.le_iSup_of bPeel
        (Assn.le_iSup_of bSets (Assn.le_iSup_of bRay (Assn.le_iSup_of bMaps
          (Assn.le_iSup_of hp_1 (Assn.le_iSup_of outM (Assn.le_iSup_of inTop
            (Assn.le_iSup_of otn ?_))))))))))))
    have hret_out : o.value = s.outWords.length := by
      rw [hret', houtLenEq]
    have hpostFact : args = [s.n, s.m, nV, nE, nG, cylP, sphP, sphLen, gapP, joinP,
        bLoad, bPeel, bSets, bRay, bMaps, hp_1, cur1] ∧
        o.value = s.outWords.length ∧ L107Stage1OutValid s.toPeelInput outM inTop otn :=
      ⟨hargs, hret_out, hSt1⟩
    refine Assn.le_pure_mul hpostFact ?_
    have hgapLen : pTailIn.gapL.length = nG := by simp [pTailIn, nG]
    have hskLen : pTailIn.survKs.length = nSurv := hsurvKsL
    have hfreeEq : Assn.free (hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length +
          (p48In.cur0 + p48.flatten.length) + pTail.flatten.length)
          (pTailIn.cap - pTail.flatten.length) =
        Assn.free (hp_1 + 8 + vList.length + eList.length + nG + s.outWords.length)
          (outReg - (vList.length + eList.length + nG + s.outWords.length)) := by
      rw [hgapLen, houtLenEq]; dsimp only [x, pTailIn, p48In, outRem, cur2, cur1]
      congr 1 <;> wr_omega
    have houtAssm := s6_assemble_out s otn outP0 p48 pTail rfl hallLen' hencEq'
    rw [s6Load_split s bLoad, s6Peel_split s bPeel outM inTop otn, s6Sets_split s bSets,
      s6Ray_split s bRay, s6Maps_split s bMaps, ← houtAssm, ← hfreeEq]
    have h6 : hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + 6 = outP0 + 6 := by rw [hgapLen]
    have h11 : hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + 11 = outP0 + 11 := by rw [hgapLen]
    have hc1 : hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + p48In.cur0 = outP0 + cur1 := by rw [hgapLen]
    have hc2 : hp_1 + 8 + x.vLen + pTailIn.eLen + pTailIn.gapL.length + (p48In.cur0 + p48.flatten.length) =
        outP0 + cur2 := by rw [hgapLen]
    have hsetsResEq : Assn.list (bSets + 4 * x.nV + 4 * x.nE + 2 * x.sphLen)
        [x.vLen, pTailIn.eLen, x.vCtrLen, x.eCtrLen, pTailIn.survKs.length] =
        Assn.list (bSets + 4 * nV + 4 * nE + 2 * sphLen)
          [vList.length, eList.length, V_ctr.length, E_ctr.length, nSurv] := by
      rw [hskLen]
    have hres2Eq : Assn.list (bMaps + 6 * x.sphLen + 4 * (3 * x.sphLen + 4))
        [x.ctrPortsLen, p48In.trT0.length] =
        Assn.list (bMaps + 6 * sphLen + 4 * (3 * sphLen + 4))
          [(B.l107PeelCtrPorts s.m hm).length, T_map.F] := by
      dsimp only [p48In]; rw [ht0L]
    rw [h6, h11, hc1, hc2, hsetsResEq, hres2Eq]
    dsimp only [R, x, p48In, pTailIn, outP0, nG, nV, nE, sphLen, B, cylEnc, cylPartsL,
      vList, eList, V_ctr, E_ctr, vInv, eInv, survKs, isIntW, rayEnds, masks, M_c, outerF, ctrF, T_map, nSurv]
    simp only [mul_assoc]
    exact le_of_eq (s6_post_ac ..)

end MinorDecomp
