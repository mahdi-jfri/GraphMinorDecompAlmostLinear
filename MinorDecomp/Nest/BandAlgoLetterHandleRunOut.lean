/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunOutPart2
public import MinorDecomp.Nest.BandAlgoLetterChildEntryHandle
public import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith

/-!
# Top-Level Stage (f) Procedure for the Handle Letter Program (`lhRunOut`)

Implements and verifies Stage (f) (`lhRunOut`, calls 27–32) of the handle Lemma 10.7 Word-RAM
program (`bandLetterHandleRun`):

1. `lhRunOutPart1`: builds `out.opening`, `portsMask`, `out.voutMask`, and `out.eoutMask`.
2. `lhRunOutPart2`: builds `out.cut`, `out.join`, `out.sel`, the 7-word `lhRunOutAuxDesc`
   (completing `lhRunOutAuxTabs`), and the hole lists `(Vh, Eh, [Vh.length, Eh.length])`.
3. `"lb.fillHostHole"`: serializes `B.encode = (letterFillHostDet hs.H hs.holeIdx.1 Vh Eh).encode`.
4. `"letterChildCylHandle"`: builds `(letterHandleDet idx st).cyl'` via `lhRunChildCylSpec`.
5. `"lb.emitEncParts5"`: emits `(letterHandleDet idx st).answerWords` at `outPtr := vCyl`,
   stores `(outPtr, out.length)` at `(hp, hp + 1)`, and returns `outPtr + out.length`.

Proves `lhRunOut_meets` against `(lhRunOutExactSpec w).withCost fun x _ => lhRunOutExactCost x.1 x.2.1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Table-Splitting and Block-Collapse Helpers -/

private noncomputable def lhRunOutMainRect0Rest (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pSelAll rc.selAll *
  Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL

private theorem lhRunOut_main_split_rect0 (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pZl rc.Zl * lhRunOutMainRect0Rest G rc pt := by
  unfold lhRunRectTabs lhRunOutMainRect0Rest
  simp only [mul_assoc]

private theorem lhRunOut_main_split_host (hs : LetterHandleHostDet) (pt : LhRunHostPtrs) :
    lhRunHostTabs hs pt =
      Assn.list pt.pDesc (pt.desc hs) * Assn.list pt.pHEnc hs.H.encode := rfl

private lemma lhRunOut_cyl_zone_le_block {hpCyl pCyl vCyl : ℕ} {cyl' : List ℕ}
    (h1 : hpCyl + 2 ≤ pCyl) (h2 : pCyl + cyl'.length ≤ vCyl) :
    (hpCyl ↦ pCyl) * (hpCyl + 1 ↦ cyl'.length) *
    Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
    Assn.list pCyl cyl' *
    Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) ≤
    Assn.block hpCyl (vCyl - hpCyl) := by
  calc _ ≤ Assn.block hpCyl 1 * Assn.block (hpCyl + 1) 1 *
            Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
            Assn.block pCyl cyl'.length *
            Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (lhRunOut_pointsTo_le_block hpCyl pCyl) (lhRunOut_pointsTo_le_block (hpCyl + 1) cyl'.length))
          le_rfl) (Assn.list_le_block rfl)) le_rfl
    _ ≤ Assn.block hpCyl 2 * Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
            Assn.block pCyl cyl'.length *
            Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (lhRunOut_block_add hpCyl 1 1) le_rfl) le_rfl) le_rfl
    _ ≤ Assn.block hpCyl (pCyl - hpCyl) *
            Assn.block pCyl cyl'.length *
            Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
          rw [show pCyl - hpCyl = 2 + (pCyl - (hpCyl + 2)) by omega]
          exact lhRunOut_block_add hpCyl 2 (pCyl - (hpCyl + 2))) le_rfl) le_rfl
    _ ≤ Assn.block hpCyl (pCyl - hpCyl + cyl'.length) *
            Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length)) :=
        Assn.mul_le_mul_of_le (by
          have ha : hpCyl + (pCyl - hpCyl) = pCyl := by omega
          simpa only [ha] using lhRunOut_block_add hpCyl (pCyl - hpCyl) cyl'.length) le_rfl
    _ ≤ Assn.block hpCyl (pCyl - hpCyl + cyl'.length + (vCyl - (pCyl + cyl'.length))) := by
          have ha : hpCyl + (pCyl - hpCyl + cyl'.length) = pCyl + cyl'.length := by omega
          simpa only [ha] using
            lhRunOut_block_add hpCyl (pCyl - hpCyl + cyl'.length) (vCyl - (pCyl + cyl'.length))
    _ = Assn.block hpCyl (vCyl - hpCyl) := by congr 1; omega

private lemma lhRunOut_list_free_le_block {p cap : ℕ} {xs : List ℕ} (hle : xs.length ≤ cap) :
    Assn.list p xs * Assn.free (p + xs.length) (cap - xs.length) ≤ Assn.block p cap := by
  calc _ ≤ Assn.block p xs.length * Assn.block (p + xs.length) (cap - xs.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (lhRunOut_free_le_block _ _)
    _ ≤ Assn.block p (xs.length + (cap - xs.length)) := lhRunOut_block_add p _ _
    _ = Assn.block p cap := by congr 1; omega

private lemma lhRunOut_mk_auxFits (idx : Lemma107Idx) (st : LetterHandleStripOut) (w pAuxDesc : ℕ)
    (hW : pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + 3 * idx.n +
      (lhOutD idx st).opening.length + 2 * idx.S.graph.n + 3 * idx.S.graph.m < 2 ^ w) :
    (⟨pAuxDesc,
      pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n,
      pAuxDesc + 7,
      pAuxDesc + 7 + idx.S.graph.n,
      pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m,
      pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n,
      pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n⟩ :
      LhRunOutAuxPtrs).Fits idx st w := by
  dsimp only [LhRunOutAuxPtrs.Fits]
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
  show pAuxDesc + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
    (lhOutD idx st).opening.length < 2 ^ w
  omega

private lemma lhRunOut_120_cyl (nIdx cylLen sphLen : ℕ) :
    120 * lhRunChildCylSpace nIdx cylLen sphLen nIdx + 150 * sphLen ≤
      lhRunChildCylCost nIdx cylLen sphLen nIdx := by
  unfold lhRunChildCylSpace lhRunChildCylCost
  have hK : sphLen ≤ (nIdx + 1) * (cylLen + sphLen + nIdx + 1) := by
    calc sphLen ≤ 1 * (cylLen + sphLen + nIdx + 1) := by omega
      _ ≤ (nIdx + 1) * (cylLen + sphLen + nIdx + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  have h1 : 120 * (400 * (nIdx + 1) * (cylLen + sphLen + nIdx + 1)) =
      48000 * ((nIdx + 1) * (cylLen + sphLen + nIdx + 1)) := by ring
  have h2 : 60000 * (nIdx + 1) * (cylLen + sphLen + nIdx + 1) =
      60000 * ((nIdx + 1) * (cylLen + sphLen + nIdx + 1)) := by ring
  rw [h1, h2]
  omega

private lemma lhRunOut_cost_bound (nIdx : ℕ)
    {cylLen sphLen n m hLen zlLen bLen vhLen ehLen cyl'Len cylSpace cylCost : ℕ}
    (hGn : n ≤ cylLen) (hGm : m ≤ cylLen)
    (hZl : zlLen ≤ n) (hVh : vhLen ≤ n) (hEh : ehLen ≤ m)
    (hB : bLen ≤ hLen + vhLen + ehLen) (hCyl' : cyl'Len ≤ cylSpace)
    (h120 : 120 * cylSpace + 150 * sphLen ≤ cylCost) :
    lhRunOutPart1Cost n m + lhRunOutPart2Cost cylLen sphLen n m nIdx +
      lbFillHostHoleCost hLen vhLen ehLen + cylCost +
      lbEmitEncParts5Cost zlLen bLen vhLen ehLen cyl'Len + 500 ≤
    3 * cylCost + 1000 * hLen + 3000 * cylLen + 1000 * nIdx + 5000 := by
  unfold lhRunOutPart1Cost lhRunOutPart2Cost lbFillHostHoleCost lbEmitEncParts5Cost
  omega

private lemma lhRunOut_collapse_work (idx : Lemma107Idx) (st : LetterHandleStripOut)
    {hp bCap pCyl vCyl : ℕ} {Vh Eh Benc cyl' : List ℕ}
    (hVhLe : Vh.length ≤ idx.S.graph.n) (hEhLe : Eh.length ≤ idx.S.graph.m)
    (hBLe : Benc.length ≤ bCap)
    (hSelLen : (lhOutD idx st).sel.length = idx.n)
    (hc1 : hp + 2 + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
        (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m +
        idx.S.graph.n + idx.S.graph.m + 2 + bCap + 2 ≤ pCyl)
    (hc2 : pCyl + cyl'.length ≤ vCyl) :
    let G := idx.S.graph
    let pAuxDesc := hp + 2
    let pVout := pAuxDesc + 7
    let pEout := pVout + G.n
    let pCut := pEout + G.m
    let pJoin := pCut + idx.n
    let pSel := pJoin + idx.n
    let pOpen := pSel + idx.n
    let pPortsMask := pOpen + (lhOutD idx st).opening.length
    let pVh := pPortsMask + 6 * G.n + 5 * G.m
    let pEh := pVh + G.n
    let pLens := pEh + G.m
    let pBOut := pLens + 2
    let hpCyl := pBOut + bCap
    let ptAux : LhRunOutAuxPtrs := ⟨pAuxDesc, pOpen, pVout, pEout, pCut, pJoin, pSel⟩
    lhRunOutAuxTabs idx st ptAux *
    Assn.block pPortsMask (6 * G.n + 5 * G.m) *
    (Assn.list pVh Vh * Assn.free (pVh + Vh.length) (G.n - Vh.length)) *
    (Assn.list pEh Eh * Assn.free (pEh + Eh.length) (G.m - Eh.length)) *
    Assn.list pLens [Vh.length, Eh.length] *
    (Assn.list pBOut Benc * Assn.free (pBOut + Benc.length) (bCap - Benc.length)) *
    ((hpCyl ↦ pCyl) * (hpCyl + 1 ↦ cyl'.length) *
      Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
      Assn.list pCyl cyl' *
      Assn.block (pCyl + cyl'.length) (vCyl - (pCyl + cyl'.length))) ≤
    Assn.block (hp + 2) (vCyl - (hp + 2)) := by
  intro G pAuxDesc pVout pEout pCut pJoin pSel pOpen pPortsMask pVh pEh pLens pBOut hpCyl ptAux
  have hZoneA : lhRunOutAuxTabs idx st ptAux ≤
      Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length) :=
    lhRunOut_auxTabs_le_block idx st pAuxDesc (lhRunOut_out_lens idx st).1
      (lhRunOut_out_lens idx st).2.1 (lhRunOut_out_lens idx st).2.2.2.2.1
      (lhRunOut_out_lens idx st).2.2.2.2.2 hSelLen
  have hZoneD := lhRunOut_cyl_zone_le_block hc1 hc2
  have hZ1 : Assn.list pVh Vh * Assn.free (pVh + Vh.length) (G.n - Vh.length) ≤
      Assn.block pVh G.n := lhRunOut_list_free_le_block hVhLe
  have hZ2 : Assn.list pEh Eh * Assn.free (pEh + Eh.length) (G.m - Eh.length) ≤
      Assn.block pEh G.m := lhRunOut_list_free_le_block hEhLe
  have hZ3 : Assn.list pLens [Vh.length, Eh.length] ≤ Assn.block pLens 2 :=
    Assn.list_le_block rfl
  have hZ4 : Assn.list pBOut Benc * Assn.free (pBOut + Benc.length) (bCap - Benc.length) ≤
      Assn.block pBOut bCap := lhRunOut_list_free_le_block hBLe
  calc _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length) *
            Assn.block pPortsMask (6 * G.n + 5 * G.m) *
            Assn.block pVh G.n * Assn.block pEh G.m * Assn.block pLens 2 *
            Assn.block pBOut bCap * Assn.block hpCyl (vCyl - hpCyl) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            hZoneA le_rfl) hZ1) hZ2) hZ3) hZ4) hZoneD
    _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m)) *
            Assn.block pVh G.n * Assn.block pEh G.m * Assn.block pLens 2 *
            Assn.block pBOut bCap * Assn.block hpCyl (vCyl - hpCyl) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
            have : pPortsMask = pAuxDesc + (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length) := by
              dsimp only [pPortsMask, pOpen, pSel, pJoin, pCut, pEout, pVout]; omega
            rw [this]; exact lhRunOut_block_add pAuxDesc _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n) *
            Assn.block pEh G.m * Assn.block pLens 2 *
            Assn.block pBOut bCap * Assn.block hpCyl (vCyl - hpCyl) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (by
            have : pVh = pAuxDesc + (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m)) := by
              dsimp only [pVh, pPortsMask, pOpen, pSel, pJoin, pCut, pEout, pVout]; omega
            rw [this]; exact lhRunOut_block_add pAuxDesc _ _) le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m) *
            Assn.block pLens 2 * Assn.block pBOut bCap * Assn.block hpCyl (vCyl - hpCyl) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
          have : pEh = pAuxDesc + (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n) := by
            dsimp only [pEh, pVh, pPortsMask, pOpen, pSel, pJoin, pCut, pEout, pVout]; omega
          rw [this]; exact lhRunOut_block_add pAuxDesc _ _) le_rfl) le_rfl) le_rfl
    _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m + 2) *
            Assn.block pBOut bCap * Assn.block hpCyl (vCyl - hpCyl) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (by
          have : pLens = pAuxDesc + (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m) := by
            dsimp only [pLens, pEh, pVh, pPortsMask, pOpen, pSel, pJoin, pCut, pEout, pVout]; omega
          rw [this]; exact lhRunOut_block_add pAuxDesc _ _) le_rfl) le_rfl
    _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m + 2 + bCap) *
            Assn.block hpCyl (vCyl - hpCyl) :=
        Assn.mul_le_mul_of_le (by
          have : pBOut = pAuxDesc + (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m + 2) := by
            dsimp only [pBOut, pLens, pEh, pVh, pPortsMask, pOpen, pSel, pJoin, pCut, pEout, pVout]; omega
          rw [this]; exact lhRunOut_block_add pAuxDesc _ _) le_rfl
    _ ≤ Assn.block pAuxDesc (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m + 2 + bCap + (vCyl - hpCyl)) := by
        have : hpCyl = pAuxDesc + (7 + G.n + G.m + 3 * idx.n + (lhOutD idx st).opening.length + (6 * G.n + 5 * G.m) + G.n + G.m + 2 + bCap) := by
          dsimp only [hpCyl, pBOut, pLens, pEh, pVh, pPortsMask, pOpen, pSel, pJoin, pCut, pEout, pVout]; omega
        rw [this]; exact lhRunOut_block_add pAuxDesc _ _
    _ = Assn.block (hp + 2) (vCyl - (hp + 2)) := by
        have hvge : hpCyl ≤ vCyl := by
          dsimp only [hpCyl, pBOut, pLens, pEh, pVh, pPortsMask, pOpen, pSel, pJoin, pCut,
            pEout, pVout, pAuxDesc, G]
          omega
        have hhp2 : hp + 2 = pAuxDesc := rfl
        rw [← hhp2]
        congr 1
        dsimp only [hpCyl, pBOut, pLens, pEh, pVh, pPortsMask, pOpen, pSel, pJoin, pCut,
          pEout, pVout, pAuxDesc, G] at hvge ⊢
        omega

private lemma lhRunOut_crop_desc_fit {idx : Lemma107Idx} {pt : LhRunCropPtrs} {w : ℕ}
    (h : pt.Fits idx w) : pt.pDesc + 52 < 2 ^ w := h.1

private lemma lhRunOut_rect_desc_zl_fit {G : Graph} {rc : LetterCrossRectDet}
    {pt : LhRunRectPtrs} {w : ℕ} (h : pt.Fits G rc w) :
    pt.pDesc + 38 < 2 ^ w ∧ pt.pZl + rc.Zl.length < 2 ^ w := ⟨h.1, h.2.1⟩

private lemma lhRunOut_host_fits {hs : LetterHandleHostDet} {pt : LhRunHostPtrs} {w : ℕ}
    (h : pt.Fits hs w) : pt.pDesc + 3 < 2 ^ w ∧ pt.pHEnc + hs.H.encode.length < 2 ^ w := h

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet in
private lemma lhRunOut_cyl'_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    (letterHandleDet idx st).cyl' = (lhOutD idx st).cyl' := rfl

/-! ## 2. Top-Level Procedure `lhRunOut` -/

@[expose] public section

/-- **Stage (f) (`lhRunOut`) of the handle Lemma 10.7 Word-RAM program.**
Calls `lhRunOutPart1`, `lhRunOutPart2`, `"lb.fillHostHole"`, `"letterChildCylHandle"`, and
`"lb.emitEncParts5"` to emit `(letterHandleDet idx st).answerWords` at `outPtr := vCyl`,
writes `(outPtr, out.length)` at `(hp, hp + 1)`, and returns `outPtr + out.length`. -/
wram_def lhRunOut (part1P part2P fillHostP childCylP emit5P : ℕ)
    (pParam, nIdx, cylPtr, gapPtr, pCropDesc, pr0Desc, pr1Desc, pSpDesc, pHostDesc, hp) {
  pAuxDesc := hp + 2
  opLen := part1P(nIdx, cylPtr, pCropDesc, pr0Desc, pr1Desc, pSpDesc, pAuxDesc)
  pBOut := part2P(nIdx, cylPtr, gapPtr, pCropDesc, pr0Desc, pSpDesc, pAuxDesc, opLen)
  n := mem[pCropDesc + 4]
  m := mem[pCropDesc + 5]
  lenZl := mem[pr0Desc + 0]
  pZl := mem[pr0Desc + 16]
  hLen := mem[pHostDesc + 0]
  holeIdx := mem[pHostDesc + 1]
  pHEnc := mem[pHostDesc + 2]
  pLens := pBOut - 2
  pEh := pLens - m
  pVh := pEh - n
  lenVh := mem[pLens + 0]
  lenEh := mem[pLens + 1]
  bLen := fillHostP(pHEnc, hLen, holeIdx, pVh, lenVh, pEh, lenEh, pBOut)
  hpCyl := pBOut + hLen + lenVh + lenEh
  vCyl := childCylP(nIdx, cylPtr, gapPtr, pSpDesc, pAuxDesc, hpCyl)
  pCyl := mem[hpCyl + 0]
  lenCyl := mem[hpCyl + 1]
  outLen := emit5P(pZl, lenZl, pBOut, bLen, pVh, lenVh, pEh, lenEh, pCyl, lenCyl, vCyl)
  mem[hp + 0] := vCyl
  mem[hp + 1] := outLen
  return vCyl + outLen
}

end

/-! ## 3. Verification Theorem `lhRunOut_meets` -/

set_option maxHeartbeats 3200000 in
attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleHostDet letterHandleOutDet letterHandleDet
  letterFillHostDet Rendition.encode ascCompactList encParts lpSphereWords lhSphRec
  lhRunChildCylSpace lhRunChildCylCost
  lhRunOutMainRect0Rest lhRunInputTabs lhRunCropTabs lhRunRectTabs lhRunSphereTabs
  lhRunHostTabs lhRunOutAuxTabs
  LhRunInputPtrs.Fits LhRunCropPtrs.Fits LhRunRectPtrs.Fits LhRunSpherePtrs.Fits
  LhRunHostPtrs.Fits LhRunOutAuxPtrs.Fits
  Lemma107Pre lhRunStripPost LhRunSphChordOk in
/-- **`lhRunOut` meets `lhRunOutExactSpec w`** in exact-linear time `lhRunOutExactCost`. -/
public theorem lhRunOut_meets {w : ℕ} {p : Program}
    {fn part1P part2P fillHostP childCylP emit5P : ℕ}
    (hproc : p.procs[fn]? = some (lhRunOut part1P part2P fillHostP childCylP emit5P))
    (hp1 : Meets w p part1P ((lhRunOutPart1Spec w).withCost fun x _ =>
      lhRunOutPart1Cost x.1.S.graph.n x.1.S.graph.m))
    (hp2 : Meets w p part2P ((lhRunOutPart2Spec w).withCost fun x _ =>
      lhRunOutPart2Cost x.1.cylEnc.length
        (lpSphereWords (lhSphRec (idx := x.1) (lhSpD x.1 x.2.1) (lhOutD x.1 x.2.1).opening)).length
        x.1.S.graph.n x.1.S.graph.m x.1.n))
    (hfill : Meets w p fillHostP ((lbFillHostHoleSpec w).withCost fun x _ =>
      lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length))
    (hcyl : Meets w p childCylP ((lhRunChildCylSpec w).withCost fun x _ =>
      letterChildCylHandleCost x))
    (hemit5 : Meets w p emit5P ((lbEmitEncParts5Spec w).withCost fun x _ =>
      lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length)) :
    Meets w p fn ((lhRunOutExactSpec w).withCost fun x _ => lhRunOutExactCost x.1 x.2.1) := by
  sep_enter ⟨idx, st, ptIn, ptCrop, pr0, pr1, ptSp, ptHost, rem⟩ with
    hpre hℓ hst hchok hfIn hfCrop hfr0 hfr1 hfSp hfHost hhpW
  set G := idx.S.graph
  set cr := letterHandleCropDet idx
  set rc := lhRcD idx st
  set rfA := lhRfA idx
  set rfR := lhRfR idx st
  set sp := lhSpD idx st
  set hs := letterHandleHostDet cr rc rfA rfR sp
  set out := lhOutD idx st
  set sphLen := (lpSphereWords (lhSphRec (idx := idx) sp out.opening)).length
  set cylSpace := lhRunChildCylSpace idx.n idx.cylEnc.length sphLen idx.n
  set cylCost := lhRunChildCylCost idx.n idx.cylEnc.length sphLen idx.n
  set Vh := ascCompactList G.n out.holeVMask
  set Eh := ascCompactList G.m out.holeEMask
  set B := letterFillHostDet hs.H hs.holeIdx.1 Vh Eh
  set ans := (letterHandleDet idx st).answerWords
  have hF : LhRunOutFacts idx st := lhRunOut_facts idx st hℓ hpre hst
  have hSpaceDef : lhRunOutExactSpace idx st =
      2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100 := rfl
  have hCostDef : lhRunOutExactCost idx st =
      3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length + 1000 * idx.n + 5000 := rfl
  rw [hSpaceDef] at hhpW ⊢
  rw [hCostDef]
  -- Basic size bounds.
  have hGnLe : G.n ≤ idx.cylEnc.length := hF.hGn_le
  have hGmLe : G.m ≤ idx.cylEnc.length := hF.hGm_le
  have hOpLe : out.opening.length ≤ G.n := hF.hOp_len
  have hZlLe : (rc 0).Zl.length ≤ G.n := hF.hZl_len
  have hVhLe : Vh.length ≤ G.n := lhRunOut_ascCompact_len_le G.n out.holeVMask
  have hEhLe : Eh.length ≤ G.m := lhRunOut_ascCompact_len_le G.m out.holeEMask
  have hBLe : B.encode.length ≤ hs.H.encode.length + Vh.length + Eh.length :=
    lhRunOut_fillHost_len_le hs.H hs.holeIdx Vh Eh
  have hw10 : 10 < 2 ^ w := by omega
  have hw4 : 4 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  -- Contiguous addresses from `hp`.
  set pAuxDescV := hp + 2
  set pVoutV := pAuxDescV + 7
  set pEoutV := pVoutV + G.n
  set pCutV := pEoutV + G.m
  set pJoinV := pCutV + idx.n
  set pSelV := pJoinV + idx.n
  set pOpenV := pSelV + idx.n
  set opLenV := out.opening.length
  set pPortsMaskV := pOpenV + opLenV
  set pTopNodeV := pPortsMaskV + 2 * G.n + 3 * G.m
  set pVhV := pPortsMaskV + 6 * G.n + 5 * G.m
  set pEhV := pVhV + G.n
  set pLensV := pEhV + G.m
  set pBOutV := pLensV + 2
  set bCap := hs.H.encode.length + Vh.length + Eh.length
  set hpCylV := pBOutV + bCap
  set prepSz := 11 + 8 * G.n + 7 * G.m + 3 * idx.n + opLenV + bCap
  have hhpCylEq : hpCylV = hp + prepSz := by
    dsimp only [hpCylV, pBOutV, pLensV, pEhV, pVhV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV,
      pEoutV, pVoutV, pAuxDescV, prepSz]
    omega
  have hprepLe : prepSz ≤ 11 + 18 * idx.cylEnc.length + 3 * idx.n + hs.H.encode.length := by
    dsimp only [prepSz, bCap, opLenV]; omega
  -- Remaining budget after `hpCylV + cylSpace` covers `ans.length + rem`.
  set tailSpace := 2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n +
    100 - prepSz - cylSpace
  have hSplitAll :
      Assn.free hp (2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n +
        100 + rem) =
      Assn.free hp 2 *
      Assn.free pAuxDescV 7 *
      Assn.free pVoutV G.n * Assn.free pEoutV G.m *
      Assn.free pCutV (3 * idx.n) *
      Assn.free pOpenV (opLenV + 2 * G.n + 3 * G.m) *
      Assn.free pTopNodeV (5 * G.n + 3 * G.m + 2) *
      Assn.free pBOutV B.encode.length *
      Assn.free (pBOutV + B.encode.length) (bCap - B.encode.length) *
      Assn.free hpCylV (cylSpace + (tailSpace + rem)) := by
    have hsum :
        2 * cylSpace + 2 * hs.H.encode.length + 30 * idx.cylEnc.length + 10 * idx.n + 100 + rem =
        2 + (7 + (G.n + (G.m + (3 * idx.n + ((opLenV + 2 * G.n + 3 * G.m) +
          ((5 * G.n + 3 * G.m + 2) + (B.encode.length + ((bCap - B.encode.length) +
          (cylSpace + (tailSpace + rem)))))))))) := by
      dsimp only [tailSpace, prepSz, bCap, opLenV]; omega
    rw [hsum]
    repeat rw [lhRunOut_free_add]
    have ha1 : hp + 2 = pAuxDescV := rfl
    have ha2 : pAuxDescV + 7 = pVoutV := rfl
    have ha3 : pVoutV + G.n = pEoutV := rfl
    have ha4 : pEoutV + G.m = pCutV := rfl
    have ha5 : pCutV + 3 * idx.n = pOpenV := by dsimp only [pOpenV, pSelV, pJoinV]; omega
    have ha6 : pOpenV + (opLenV + 2 * G.n + 3 * G.m) = pTopNodeV := by
      dsimp only [pTopNodeV, pPortsMaskV]; omega
    have ha7 : pTopNodeV + (5 * G.n + 3 * G.m + 2) = pBOutV := by
      dsimp only [pBOutV, pLensV, pEhV, pVhV, pTopNodeV]; omega
    have ha8 : pBOutV + B.encode.length + (bCap - B.encode.length) = hpCylV := by
      dsimp only [hpCylV]; omega
    simp only [mul_assoc, ← Nat.add_assoc, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
  sep_apply hSplitAll
  -- Step 1: `pAuxDesc := hp + 2`, then call `lhRunOutPart1`.
  sep_step
  have hp1W : pAuxDescV + 7 + G.n + G.m + 3 * idx.n + out.opening.length + 2 * G.n + 3 * G.m < 2 ^ w := by
    dsimp only [pAuxDescV]; omega
  sep_apply (show Assn.free pOpenV (opLenV + 2 * G.n + 3 * G.m) =
      Assn.free (pAuxDescV + 7 + G.n + G.m + 3 * idx.n) (out.opening.length + 2 * G.n + 3 * G.m) by
    dsimp only [pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV, opLenV]; congr 1; omega)
  sep_step from (idx, st, ptIn, ptCrop, pr0, pr1, ptSp)
  -- Step 2: call `lhRunOutPart2`.
  have hp2W : pAuxDescV + 7 + G.n + G.m + 3 * idx.n + out.opening.length + 2 * G.n + 3 * G.m +
      5 * G.n + 3 * G.m + 2 < 2 ^ w := by
    dsimp only [pAuxDescV]; omega
  sep_apply (show Assn.free pTopNodeV (5 * G.n + 3 * G.m + 2) =
      Assn.free (pAuxDescV + 7 + G.n + G.m + 3 * idx.n + out.opening.length + 2 * G.n + 3 * G.m)
        (5 * G.n + 3 * G.m + 2) by
    dsimp only [pTopNodeV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV, opLenV]
    congr 1; omega)
  sep_step from (idx, st, ptIn, ptCrop, pr0, ptSp)
  have hpBOutEq : pBOut = pBOutV := by
    dsimp only [pBOutV, pLensV, pEhV, pVhV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV,
      pVoutV, opLenV]
    omega
  subst hpBOutEq
  -- Step 3: read descriptor fields (`n, m, lenZl, pZl, hLen, holeIdx, pHEnc, lenVh, lenEh`).
  have hCrDesc := lhRunOut_crop_desc_fit hfCrop
  obtain ⟨hR0Desc, hR0Zl⟩ := lhRunOut_rect_desc_zl_fit hfr0
  obtain ⟨hHDesc, hHEncW⟩ := lhRunOut_host_fits hfHost
  sep_apply (lhRunMain_cropTabs_split_desc idx ptCrop)
  sep_apply (lhRunOut_main_split_rect0 G (rc 0) pr0)
  sep_apply (lhRunOut_main_split_host hs ptHost)
  have hdlCr : (ptCrop.desc idx).length = 52 := rfl
  have hdlR0 : (pr0.desc (rc 0)).length = 38 := rfl
  have hdlH : (ptHost.desc hs).length = 3 := rfl
  iterate 7 sep_step
  obtain rfl : n = G.n := by assumption
  obtain rfl : m = G.m := by assumption
  obtain rfl : lenZl = (rc 0).Zl.length := by assumption
  obtain rfl : pZl = pr0.pZl := by assumption
  obtain rfl : hLen = hs.H.encode.length := by assumption
  obtain rfl : holeIdx = hs.holeIdx.1 := by assumption
  obtain rfl : pHEnc = ptHost.pHEnc := by assumption
  clear hn hm hlenZl hpZl hhLen hholeIdx hpHEnc hdlCr hdlR0 hdlH
  iterate 5 sep_step
  have hpEhEq : pEh = pEhV := by dsimp only [pBOutV, pLensV, pEhV]; omega
  have hpVhEq : pVh = pVhV := by dsimp only [pEhV, pVhV]; omega
  subst hpEhEq hpVhEq
  obtain rfl : lenVh = Vh.length := by assumption
  obtain rfl : lenEh = Eh.length := by
    have hidx : pBOutV - 2 + 1 -
        (hp + 2 + 7 + idx.S.graph.n + idx.S.graph.m + idx.n + idx.n + idx.n +
          (lhOutD idx st).opening.length + 6 * idx.S.graph.n + 5 * idx.S.graph.m +
          idx.S.graph.n + idx.S.graph.m) = 1 := by
      dsimp only [pBOutV, pLensV, pEhV, pVhV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV,
        pEoutV, pVoutV, pAuxDescV, opLenV]
      omega
    rw [hlenEh]
    simp only [hidx]
    rfl
  clear hlenVh hlenEh
  -- Step 4: `"lb.fillHostHole"`.
  have hpBOutW : pBOutV + B.encode.length < 2 ^ w := by
    dsimp only [pBOutV, pLensV, pEhV, pVhV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV,
      pVoutV, pAuxDescV, opLenV] at *; omega
  have hpVhW : pVhV + Vh.length < 2 ^ w := by
    dsimp only [pVhV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV, pAuxDescV, opLenV]
    omega
  have hpEhW : pEhV + Eh.length < 2 ^ w := by
    dsimp only [pEhV, pVhV, pPortsMaskV, pOpenV, pSelV, pJoinV, pCutV, pEoutV, pVoutV, pAuxDescV, opLenV]
    omega
  sep_step from (⟨hs.H, hs.holeIdx, Vh, Eh⟩ : FillHostHoleInput)
  -- Step 5: `hpCyl := pBOut + hLen + lenVh + lenEh`, then call `"letterChildCylHandle"`.
  sep_step
  have hhpCylEqV : hpCyl = hpCylV := by
    dsimp only [hpCylV, bCap]; omega
  subst hhpCylEqV
  set ptAux : LhRunOutAuxPtrs := ⟨pAuxDescV, pOpenV, pVoutV, pEoutV, pCutV, pJoinV, pSelV⟩
  have hAuxFits : ptAux.Fits idx st w := lhRunOut_mk_auxFits idx st w pAuxDescV hp1W
  have hCylFreeW : hpCylV + cylSpace + (tailSpace + rem) < 2 ^ w := by
    rw [hhpCylEq]; dsimp only [tailSpace, prepSz, bCap, opLenV]; omega
  sep_step from (idx, st, ptIn, ptSp, ptAux, tailSpace + rem) with hc1 hc2 hc3
  change vCyl ≤ hpCylV + cylSpace at hc3
  clear hfIn hfCrop hfr0 hfr1 hfSp hfHost hAuxFits hpre hℓ hst hchok
  -- `cyl' := (letterHandleDet idx st).cyl'`, bounded by `cylSpace`.
  set cyl' := (letterHandleDet idx st).cyl'
  have hCylLenLe : cyl'.length ≤ cylSpace := by omega
  -- Step 6: read `pCyl` and `lenCyl`, then call `"lb.emitEncParts5"`.
  sep_step
  sep_step
  have hAnsEq : ans = encParts [(rc 0).Zl, B.encode, Vh, Eh, cyl'] := by
    dsimp only [ans, cyl']
    rw [lhRunOut_cyl'_eq]
    exact lhRunOut_answerWords_eq idx st
  have hAnsLen : ans.length = 7 + (rc 0).Zl.length + B.encode.length + Vh.length + Eh.length +
      cyl'.length := by
    rw [hAnsEq, encParts_length]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  have hAnsLeTail : ans.length ≤ tailSpace := by
    dsimp only [tailSpace, prepSz, bCap, opLenV]; omega
  set extraFree := tailSpace - ans.length
  have hTailSplit : Assn.free vCyl (tailSpace + rem) =
      Assn.free vCyl ans.length * Assn.free (vCyl + ans.length) rem *
      Assn.free (vCyl + ans.length + rem) extraFree := by
    rw [show tailSpace + rem = ans.length + (rem + extraFree) by dsimp only [extraFree]; omega]
    rw [lhRunOut_free_add, lhRunOut_free_add, mul_assoc]
  sep_apply hTailSplit
  sep_apply (show Assn.free vCyl ans.length =
      Assn.free vCyl (encParts [(rc 0).Zl, B.encode, Vh, Eh, cyl']).length by rw [hAnsEq])
  have hvCylW : vCyl + (encParts [(rc 0).Zl, B.encode, Vh, Eh, cyl']).length < 2 ^ w := by
    rw [← hAnsEq]; omega
  have hpCylW : pCyl + cyl'.length < 2 ^ w := by omega
  sep_step from (⟨(rc 0).Zl, B.encode, Vh, Eh, cyl'⟩ : EmitParts5Input)
  have houtLenEq : outLen = ans.length := by rw [hAnsEq]; assumption
  subst houtLenEq
  sep_apply (show Assn.list vCyl (encParts [(rc 0).Zl, B.encode, Vh, Eh, cyl']) =
      Assn.list vCyl ans by rw [hAnsEq])
  -- Step 7: store `(vCyl, ans.length)` at `(hp, hp + 1)`.
  sep_apply (show Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) by simp [Assn.free])
  sep_step
  sep_step
  -- Step 8: collapse Zones A, B, C, D into `Assn.block (hp + 2) (vCyl - (hp + 2))`.
  sep_apply (lhRunOut_collapse_work idx st hVhLe hEhLe hBLe hF.hSel_len hc1 hc2)
  sep_apply (lhRunOut_free_le_gc (vCyl + ans.length + rem) extraFree)
  -- Re-fold input tables.
  sep_apply (lhRunMain_cropTabs_split_desc idx ptCrop).symm
  sep_apply (lhRunOut_main_split_rect0 G (rc 0) pr0).symm
  sep_apply (lhRunOut_main_split_host hs ptHost).symm
  -- Cost bound: `120 * cylSpace + 150 * sphLen ≤ cylCost` and `letterChildCylHandleCost = cylCost`.
  have hChildCostEq : letterChildCylHandleCost (idx, st, ptIn, ptSp, ptAux, tailSpace + rem) =
      cylCost := rfl
  have hSphEq : (lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening)).length =
      sphLen := rfl
  have h120Cyl : 120 * cylSpace + 150 * sphLen ≤ cylCost :=
    lhRunOut_120_cyl idx.n idx.cylEnc.length sphLen
  have hCost := lhRunOut_cost_bound idx.n (hLen := hs.H.encode.length)
    hGnLe hGmLe hZlLe hVhLe hEhLe hBLe hCylLenLe h120Cyl
  rw [hChildCostEq, hSphEq]
  sep_apply (show Assn.list vCyl ans =
      Assn.list vCyl ans * Assn.block (vCyl + ans.length) (vCyl + ans.length - (vCyl + ans.length)) by
    simp)
  sep_step
  · dsimp only [G] at hCost ⊢
    have hCostZ : ((lhRunOutPart1Cost idx.S.graph.n idx.S.graph.m +
        lhRunOutPart2Cost idx.cylEnc.length sphLen idx.S.graph.n idx.S.graph.m idx.n +
        lbFillHostHoleCost hs.H.encode.length Vh.length Eh.length + cylCost +
        lbEmitEncParts5Cost (rc 0).Zl.length B.encode.length Vh.length Eh.length cyl'.length +
        500 : ℕ) : ℤ) ≤
        ((3 * cylCost + 1000 * hs.H.encode.length + 3000 * idx.cylEnc.length +
        1000 * idx.n + 5000 : ℕ) : ℤ) := Nat.cast_le.mpr hCost
    push_cast at hCostZ ⊢
    linarith only [hCostZ]
  · rw [hSpaceDef]
    have h1 : prepSz + cylSpace ≤ 2 * cylSpace + 2 * hs.H.encode.length +
        30 * idx.cylEnc.length + 10 * idx.n + 100 := by linarith only [hprepLe]
    have h2 : prepSz + cylSpace + tailSpace = 2 * cylSpace + 2 * hs.H.encode.length +
        30 * idx.cylEnc.length + 10 * idx.n + 100 := by
      dsimp only [tailSpace]
      rw [Nat.sub_sub]
      exact Nat.add_sub_of_le h1
    linarith only [hc3, hhpCylEq, hAnsLeTail, h2]

end MinorDecomp
