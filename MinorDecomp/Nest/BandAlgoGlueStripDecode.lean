/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueStripMain
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: `lcDecodeStrip`

Top-level procedure `lcDecodeStrip`, orchestrating `lcStripTables`, `lcSetSlice`,
`lcOrientTx`, `lcPackCropTx`, `lcSelAll`, `lcPullTxPath` (for paths `8n - 2` and `1`), and
`lcStripEnds` to write all strip-decode outputs matching `letterStripRectDet` in linear time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Top-level strip decode: calls `lcStripTables`, `lcSetSlice` (for `xqMask`),
`lcOrientTx` (for `rails_g`), `lcPackCropTx` (with zero bounds, for `rails_S`), `lcSelAll`,
`lcPullTxPath` (for `pullR` and `pullL`), and `lcStripEnds`. -/
wram_def lcDecodeStrip
    (stripTables setSlice orientTx packCrop selAll pullPathP stripEnds : ℕ)
    (pMZ, nG, pMV, pME, mG, pKeptV, pKeptE, nBig,
     pQOrig, n8, pXQ, nX, pYQd, nY, pCrop, pZeros,
     pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE,
     pXQMask, pRailsG, pRailsS, pSelTab, pSelAll,
     pPullRV, pPullRE, pPullLV, pPullLE, pEnds, pInX, pInY) {
  nz := stripTables(pMZ, nG, pMV, pME, mG, pKeptV, pKeptE, nBig,
    pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE)
  t1 := setSlice(pXQ, 0, nX, pXQMask, nG, 1)
  t2 := orientTx(pQOrig, 0, n8, pXQMask, pRailsG)
  t3 := packCrop(pRailsG, 0, n8, pZeros, pZeros + n8, pKeptV, pKeptE, pRailsS)
  t4 := selAll(pCrop, pRailsG, pSelTab, pSelAll)
  t5 := pullPathP(pRailsG, n8 - 2, 0, pVInv, pEInv, pPullRV, pPullRE)
  t6 := pullPathP(pRailsG, 1, 1, pVInv, pEInv, pPullLV, pPullLE)
  t7 := stripEnds(pRailsG, pRailsS, n8, pXQ, nX, pYQd, nY, pKeptV, pEnds, pInX, pInY)
  return nz
}

/-- Input of `lcDecodeStrip`. -/
structure DecodeStripInput where
  nG : ℕ
  mG : ℕ
  nBig : ℕ
  M_Z : List ℕ
  M_V : List ℕ
  M_E : List ℕ
  keptV : List ℕ
  keptE : List ℕ
  Q_orig : List Path
  n8 : ℕ
  XQ : List ℕ
  YQd : List ℕ
  P_crop : List Path

/-- Specification of `lcDecodeStrip`: writes all strip-decode outputs matching
`letterStripRectDet`. -/
def lcDecodeStripSpec (w : ℕ) : Spec DecodeStripInput where
  pre := fun x args =>
    ⨆ (pMZ : ℕ) (pMV : ℕ) (pME : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pQOrig : ℕ) (pXQ : ℕ) (pYQd : ℕ) (pCrop : ℕ) (pZeros : ℕ)
      (pOrigZ : ℕ) (pZInv : ℕ) (pZl : ℕ) (pZMask : ℕ)
      (pOrigV : ℕ) (pVInv : ℕ) (pOrigE : ℕ) (pEInv : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (pXQMask : ℕ) (pRailsG : ℕ) (pRailsS : ℕ) (pSelTab : ℕ) (pSelAll : ℕ)
      (pPullRV : ℕ) (pPullRE : ℕ) (pPullLV : ℕ) (pPullLE : ℕ)
      (pEnds : ℕ) (pInX : ℕ) (pInY : ℕ),
      let origZ := ascCompactList x.nG x.M_Z
      let origV := subOrigV x.nG (markPred x.M_V)
      let origE := ascCompactList x.mG x.M_E
      let xqMask := markListMask x.nG x.XQ
      let railsGTx := lcOrientTxDet x.Q_orig 0 x.n8 xqMask
      let railsG := railsGTx.paths
      let zeros := List.replicate x.n8 0
      let railsSTx := lcCropTxDet railsG 0 x.n8 zeros zeros x.keptV x.keptE
      let r1 := railsG.getD 1 ⟨[], []⟩
      let rR := railsG.getD (x.n8 - 2) ⟨[], []⟩
      let i1 := x.XQ.idxOf r1.first
      let iR := x.XQ.idxOf rR.first
      let jR := x.YQd.idxOf rR.last
      let j1 := x.YQd.idxOf r1.last
      ⌜args = [pMZ, x.nG, pMV, pME, x.mG, pKeptV, pKeptE, x.nBig,
          pQOrig, x.n8, pXQ, x.XQ.length, pYQd, x.YQd.length, pCrop, pZeros,
          pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE,
          pXQMask, pRailsG, pRailsS, pSelTab, pSelAll,
          pPullRV, pPullRE, pPullLV, pPullLE, pEnds, pInX, pInY] ∧
        x.M_Z.length = x.nG ∧ x.M_V.length = x.nG ∧ x.M_E.length = x.mG ∧
        x.nG ≤ x.keptV.length ∧ x.mG ≤ x.keptE.length ∧
        3 ≤ x.n8 ∧ x.n8 ≤ x.Q_orig.length ∧
        (∀ j < x.n8, let P := x.Q_orig.getD j ⟨[], []⟩
          P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
          (∀ v ∈ P.verts, v < x.nG) ∧ (∀ e ∈ P.edges, e < x.mG)) ∧
        (∀ P ∈ x.P_crop, 0 < P.verts.length ∧ P.first < x.nG) ∧
        (∀ u ∈ x.XQ, u < x.keptV.length) ∧ (∀ u ∈ x.YQd, u < x.keptV.length) ∧
        i1 + 1 + (iR - i1 - 1) ≤ x.XQ.length ∧ jR + 1 + (j1 - jR - 1) ≤ x.YQd.length ∧
        (∀ v ∈ r1.verts, x.M_V.getD v 0 ≠ 0) ∧ (∀ e ∈ r1.edges, x.M_E.getD e 0 ≠ 0) ∧
        (∀ v ∈ rR.verts, x.M_V.getD v 0 ≠ 0) ∧ (∀ e ∈ rR.edges, x.M_E.getD e 0 ≠ 0) ∧
        pMZ + x.nG < 2 ^ w ∧ pMV + x.nG < 2 ^ w ∧ pME + x.mG < 2 ^ w ∧
        pKeptV + x.keptV.length < 2 ^ w ∧ pKeptE + x.keptE.length < 2 ^ w ∧
        pQOrig + (Transaction.mk x.Q_orig).encode.length < 2 ^ w ∧
        pXQ + x.XQ.length < 2 ^ w ∧ pYQd + x.YQd.length < 2 ^ w ∧
        pCrop + (Transaction.mk x.P_crop).encode.length < 2 ^ w ∧ pZeros + (x.n8 + x.n8) < 2 ^ w ∧
        pOrigZ + x.nG < 2 ^ w ∧ pZInv + x.nG < 2 ^ w ∧ pZl + origZ.length < 2 ^ w ∧
        pZMask + x.nBig < 2 ^ w ∧ pOrigV + x.nG < 2 ^ w ∧ pVInv + x.nG < 2 ^ w ∧
        pOrigE + x.mG < 2 ^ w ∧ pEInv + x.mG < 2 ^ w ∧
        pEmbV + origV.length < 2 ^ w ∧ pEmbE + origE.length < 2 ^ w ∧
        pXQMask + x.nG < 2 ^ w ∧ pRailsG + railsGTx.encode.length < 2 ^ w ∧
        pRailsS + railsSTx.encode.length < 2 ^ w ∧ pSelTab + x.nG < 2 ^ w ∧
        pSelAll + x.n8 < 2 ^ w ∧
        pPullRV + rR.verts.length < 2 ^ w ∧ pPullRE + rR.edges.length < 2 ^ w ∧
        pPullLV + r1.verts.length < 2 ^ w ∧ pPullLE + r1.edges.length < 2 ^ w ∧
        pEnds + 8 < 2 ^ w ∧ pInX + (iR - i1 - 1) < 2 ^ w ∧ pInY + (j1 - jR - 1) < 2 ^ w ∧
        x.P_crop.length + 1 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
      Assn.list pMZ x.M_Z * Assn.list pMV x.M_V * Assn.list pME x.M_E *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pQOrig (Transaction.mk x.Q_orig).encode *
      Assn.list pXQ x.XQ * Assn.list pYQd x.YQd *
      Assn.list pCrop (Transaction.mk x.P_crop).encode * Assn.free pZeros (x.n8 + x.n8) *
      Assn.free pOrigZ x.nG * Assn.free pZInv x.nG * Assn.free pZl origZ.length *
      Assn.free pZMask x.nBig * Assn.free pOrigV x.nG * Assn.free pVInv x.nG *
      Assn.free pOrigE x.mG * Assn.free pEInv x.mG *
      Assn.free pEmbV origV.length * Assn.free pEmbE origE.length *
      Assn.free pXQMask x.nG * Assn.free pRailsG railsGTx.encode.length *
      Assn.free pRailsS railsSTx.encode.length * Assn.free pSelTab x.nG *
      Assn.free pSelAll x.n8 *
      Assn.free pPullRV rR.verts.length * Assn.free pPullRE rR.edges.length *
      Assn.free pPullLV r1.verts.length * Assn.free pPullLE r1.edges.length *
      Assn.free pEnds 8 * Assn.free pInX (iR - i1 - 1) * Assn.free pInY (j1 - jR - 1)
  post := fun x args ret =>
    ⨆ (pMZ : ℕ) (pMV : ℕ) (pME : ℕ) (pKeptV : ℕ) (pKeptE : ℕ)
      (pQOrig : ℕ) (pXQ : ℕ) (pYQd : ℕ) (pCrop : ℕ) (pZeros : ℕ)
      (pOrigZ : ℕ) (pZInv : ℕ) (pZl : ℕ) (pZMask : ℕ)
      (pOrigV : ℕ) (pVInv : ℕ) (pOrigE : ℕ) (pEInv : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (pXQMask : ℕ) (pRailsG : ℕ) (pRailsS : ℕ) (pSelTab : ℕ) (pSelAll : ℕ)
      (pPullRV : ℕ) (pPullRE : ℕ) (pPullLV : ℕ) (pPullLE : ℕ)
      (pEnds : ℕ) (pInX : ℕ) (pInY : ℕ)
      (vInv : List ℕ) (eInv : List ℕ),
      let origZ := ascCompactList x.nG x.M_Z
      let Zl := origZ.map (x.keptV.getD · 0)
      let origV := subOrigV x.nG (markPred x.M_V)
      let origE := ascCompactList x.mG x.M_E
      let vInvT := ascInvTable x.nG origV
      let eInvT := ascInvTable x.mG origE
      let xqMask := markListMask x.nG x.XQ
      let railsGTx := lcOrientTxDet x.Q_orig 0 x.n8 xqMask
      let railsG := railsGTx.paths
      let zeros := List.replicate x.n8 0
      let railsSTx := lcCropTxDet railsG 0 x.n8 zeros zeros x.keptV x.keptE
      let railsS := railsSTx.paths
      let r1 := railsG.getD 1 ⟨[], []⟩
      let rR := railsG.getD (x.n8 - 2) ⟨[], []⟩
      let s1 := railsS.getD 1 ⟨[], []⟩
      let sR := railsS.getD (x.n8 - 2) ⟨[], []⟩
      let i1 := x.XQ.idxOf r1.first
      let iR := x.XQ.idxOf rR.first
      let jR := x.YQd.idxOf rR.last
      let j1 := x.YQd.idxOf r1.last
      let pullSt := pullPath (fun u => vInvT.getD u 0) (fun e => eInvT.getD e 0)
      let pR := pullSt rR
      let pL := (pullSt r1).reverse
      ⌜args = [pMZ, x.nG, pMV, pME, x.mG, pKeptV, pKeptE, x.nBig,
          pQOrig, x.n8, pXQ, x.XQ.length, pYQd, x.YQd.length, pCrop, pZeros,
          pOrigZ, pZInv, pZl, pZMask, pOrigV, pVInv, pOrigE, pEInv, pEmbV, pEmbE,
          pXQMask, pRailsG, pRailsS, pSelTab, pSelAll,
          pPullRV, pPullRE, pPullLV, pPullLE, pEnds, pInX, pInY] ∧
        ret = Zl.length ∧
        vInv.length = x.nG ∧
        (∀ i < x.nG, x.M_V.getD i 0 ≠ 0 → vInv.getD i 0 = vInvT.getD i 0) ∧
        eInv.length = x.mG ∧
        (∀ i < x.mG, x.M_E.getD i 0 ≠ 0 → eInv.getD i 0 = eInvT.getD i 0)⌝ *
      Assn.list pMZ x.M_Z * Assn.list pMV x.M_V * Assn.list pME x.M_E *
      Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pQOrig (Transaction.mk x.Q_orig).encode *
      Assn.list pXQ x.XQ * Assn.list pYQd x.YQd *
      Assn.list pCrop (Transaction.mk x.P_crop).encode * Assn.free pZeros (x.n8 + x.n8) *
      Assn.list pZl Zl * Assn.list pZMask (markListMask x.nBig Zl) *
      Assn.list pOrigV origV * Assn.list pVInv vInv *
      Assn.list pOrigE origE * Assn.list pEInv eInv *
      Assn.list pEmbV (origV.map (x.keptV.getD · 0)) *
      Assn.list pEmbE (origE.map (x.keptE.getD · 0)) *
      Assn.list pRailsG railsGTx.encode * Assn.list pRailsS railsSTx.encode *
      Assn.list pSelAll (railsG.map fun P => (x.P_crop.map Path.first).idxOf P.first) *
      Assn.list pPullRV pR.verts * Assn.list pPullRE pR.edges *
      Assn.list pPullLV pL.verts * Assn.list pPullLE pL.edges *
      Assn.list pEnds [s1.first, sR.first, sR.last, s1.last, i1, iR, jR, j1] *
      Assn.list pInX (((x.XQ.drop (i1 + 1)).take (iR - i1 - 1)).map (x.keptV.getD · 0)) *
      Assn.list pInY (((x.YQd.drop (jR + 1)).take (j1 - jR - 1)).map (x.keptV.getD · 0))

/-- Cost of `lcDecodeStrip`: linear in `nG`, `mG`, `|XQ|`, `|YQd|`, `|P_crop|`, and
`|Q_orig.encode|`. -/
def lcDecodeStripCost (x : DecodeStripInput) : ℕ :=
  600 * x.nG + 300 * x.mG + 400 * x.XQ.length + 340 * x.YQd.length +
    100 * x.P_crop.length + 720 * x.n8 + 450 * (Transaction.mk x.Q_orig).encode.length + 1600

end

private lemma orientTx_encode_length_le (Ps : List Path) (r : ℕ) (mask : List ℕ)
    (hr : r ≤ Ps.length) :
    (lcOrientTxDet Ps 0 r mask).encode.length ≤ (Transaction.mk Ps).encode.length := by
  have h1 : ((lcOrientTxDet Ps 0 r mask).paths.flatMap Path.encode).length =
      ((Ps.take r).flatMap Path.encode).length := by
    have htake : Ps.take r = (List.range r).map (fun j => Ps.getD j ⟨[], []⟩) := by
      apply List.ext_getElem (by simp; wr_omega)
      intro j hj1 hj2
      have hj : j < Ps.length := by simp at hj2; wr_omega
      simp only [List.getElem_take, List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem _ _ hj).symm
    rw [htake]
    simp only [lcOrientTxDet, List.length_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.zero_add, lcOrientPathDet_encode_length]
  have h2 := glue_path_flatMap_take_le Ps r
  simp only [Transaction.encode, List.length_cons]
  wr_omega

private lemma path_encode_length_le_tx {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    Ps[k].encode.length ≤ (Transaction.mk Ps).encode.length := by
  have h1 := glue_path_flatMap_take_succ Ps hk
  have h2 := glue_path_flatMap_take_le Ps (k + 1)
  simp only [Transaction.encode, List.length_cons]; wr_omega

set_option maxHeartbeats 8000000 in
public theorem lcDecodeStrip_meets {w : ℕ} {p : Program}
    {fn stripTables setSlice orientTx packCrop selAll pullPathP stripEnds : ℕ}
    (hp : p.procs[fn]? = some (lcDecodeStrip stripTables setSlice orientTx packCrop selAll
      pullPathP stripEnds))
    (hst : Meets w p stripTables ((lcStripTablesSpec w).withCost fun x _ => lcStripTablesCost x))
    (hset : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hori : Meets w p orientTx ((lcOrientTxSpec w).withCost fun x _ => lcOrientTxCost x))
    (hpck : Meets w p packCrop ((lcPackCropTxSpec w).withCost fun x _ => lcPackCropTxCost x))
    (hsel : Meets w p selAll ((lcSelAllSpec w).withCost fun x _ => lcSelAllCost x))
    (hpul : Meets w p pullPathP ((lcPullTxPathSpec w).withCost fun x _ => lcPullTxPathCost x))
    (hend : Meets w p stripEnds ((lcStripEndsSpec w).withCost fun x _ => lcStripEndsCost x)) :
    Meets w p fn ((lcDecodeStripSpec w).withCost fun x _ => lcDecodeStripCost x) := by
  sep_enter x with hMZL hMVL hMEL hKV hKE hn8 hQlen hQok hCropOk hXkv hYkv hiB hjB
    hr1V hr1E hrRV hrRE hpMZ hpMV hpME hpKV hpKE hpQO hpXQ hpYQ hpCr hpZe
    hpOZ hpZI hpZl hpZM hpOV hpVI hpOE hpEI hpEV hpEE
    hpXM hpRG hpRS hpST hpSA hpRV hpRE hpLV hpLE hpEn hpIX hpIY hCrFit hw
  rcases x with ⟨nG, mG, nBig, M_Z, M_V, M_E, keptV, keptE, Q_orig, n8, XQ, YQd, P_crop⟩
  dsimp only [lcDecodeStripCost] at *
  wr_set origZ := ascCompactList nG M_Z with horigZ
  wr_set origV := subOrigV nG (markPred M_V) with horigV
  wr_set origE := ascCompactList mG M_E with horigE
  wr_set xqMask := markListMask nG XQ with hxqMask
  wr_set railsGTx := lcOrientTxDet Q_orig 0 n8 xqMask with hrailsGTx
  wr_set railsG := railsGTx.paths with hrailsG
  wr_set zeros := List.replicate n8 0 with hzeros
  wr_set railsSTx := lcCropTxDet railsG 0 n8 zeros zeros keptV keptE with hrailsSTx
  wr_set railsS := railsSTx.paths with hrailsS
  wr_set r1 := railsG.getD 1 ⟨[], []⟩ with hr1
  wr_set rR := railsG.getD (n8 - 2) ⟨[], []⟩ with hrR
  have hrGL : railsG.length = n8 := by simp [railsG, railsGTx, lcOrientTxDet]
  have hrSL : railsS.length = n8 := by simp [railsS, railsSTx, lcCropTxDet]
  have hxqL : xqMask.length = nG := by simp [xqMask, markListMask]
  have hxq01 : ∀ v ∈ xqMask, v = 0 ∨ v = 1 := by
    intro v hv; simp only [xqMask, markListMask, List.mem_map] at hv
    rcases hv with ⟨_, _, rfl⟩; split_ifs <;> simp
  have hQfirst : ∀ j < n8, 0 < (Q_orig.getD (0 + j) ⟨[], []⟩).verts.length ∧
      (Q_orig.getD (0 + j) ⟨[], []⟩).first < xqMask.length := fun j hj => by
    obtain ⟨_, h1, hV, _⟩ := hQok j hj
    refine ⟨by rw [Nat.zero_add]; wr_omega, ?_⟩
    rw [hxqL]; apply hV
    cases hv : (Q_orig.getD j ⟨[], []⟩).verts with
    | nil => rw [hv] at h1; simp at h1
    | cons a as => simp only [Nat.zero_add, Path.first, hv, List.headD_cons, List.mem_cons, true_or]
  have hrGok : ∀ j < n8,
      let P := railsG.getD j ⟨[], []⟩
      P.edges.length + 1 = P.verts.length ∧ 1 < P.verts.length ∧
      (∀ v ∈ P.verts, v < nG) ∧ (∀ e ∈ P.edges, e < mG) := fun j hj => by
    have hget : railsG.getD j ⟨[], []⟩ = lcOrientPathDet xqMask (Q_orig.getD j ⟨[], []⟩) := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp [railsG, railsGTx, lcOrientTxDet]
    obtain ⟨hE, hV1, hV, hEm⟩ := hQok j hj
    dsimp only
    rw [hget]
    unfold lcOrientPathDet
    split_ifs
    · exact ⟨hE, hV1, hV, hEm⟩
    · refine ⟨by simpa [Path.reverse] using hE, by simpa [Path.reverse] using hV1,
        fun v hv => hV v (List.mem_reverse.mp hv),
        fun e he => hEm e (List.mem_reverse.mp he)⟩
  have hCropRG : ∀ j < n8, CropPathOk (zeros.getD j 0) (zeros.getD j 0) keptV keptE
      (railsG.getD (0 + j) ⟨[], []⟩) := fun j hj => by
    obtain ⟨hE, hV1, hV, hEm⟩ := hrGok j hj
    have hz0 : zeros.getD j 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [zeros]; exact hj)]; simp [zeros]
    rw [Nat.zero_add, hz0]
    exact ⟨hE, by wr_omega, fun v hv => lt_of_lt_of_le (hV v hv) hKV,
      fun e he => lt_of_lt_of_le (hEm e he) hKE⟩
  have hrGfirst : ∀ P ∈ railsG, 0 < P.verts.length ∧ P.first < nG := fun P hP => by
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨j, hj, rfl⟩
    have hj' : j < n8 := by wr_omega
    obtain ⟨_, hV1, hV, _⟩ := hrGok j hj'
    rw [List.getD_eq_getElem _ _ hj] at hV1 hV
    refine ⟨by wr_omega, hV _ ?_⟩
    cases hv : railsG[j].verts with
    | nil => simp [hv] at hV1
    | cons a as => simp [Path.first, hv]
  have hr1_ok := hrGok 1 (by wr_omega)
  have hrR_ok := hrGok (n8 - 2) (by wr_omega)
  have hs1p : 0 < (railsS.getD 1 ⟨[], []⟩).verts.length := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    simp only [railsS, railsSTx, lcCropTxDet, List.getElem_map, List.getElem_range]
    have hz0 : zeros.getD 1 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [zeros]; wr_omega)]; simp [zeros]
    rw [hz0, Nat.zero_add, lcCropPath_verts_length 0 0 keptV keptE _ (by wr_omega)]
    wr_omega
  have hsRp : 0 < (railsS.getD (n8 - 2) ⟨[], []⟩).verts.length := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    simp only [railsS, railsSTx, lcCropTxDet, List.getElem_map, List.getElem_range]
    have hz0 : zeros.getD (n8 - 2) 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [zeros]; wr_omega)]; simp [zeros]
    rw [hz0, Nat.zero_add, lcCropPath_verts_length 0 0 keptV keptE _ (by wr_omega)]
    wr_omega
  have hEncLe : railsGTx.encode.length ≤ (Transaction.mk Q_orig).encode.length :=
    orientTx_encode_length_le Q_orig n8 xqMask hQlen
  have hPRLe : rR.encode.length ≤ railsGTx.encode.length := by
    have : rR = railsG[n8 - 2]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    rw [this]; exact path_encode_length_le_tx (by wr_omega)
  have hPLLe : r1.encode.length ≤ railsGTx.encode.length := by
    have : r1 = railsG[1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    rw [this]; exact path_encode_length_le_tx (by wr_omega)
  sep_step from (⟨nG, mG, nBig, M_Z, M_V, M_E, keptV, keptE⟩ : StripTablesInput)
  have hnz' : nz = (origZ.map (keptV.getD · 0)).length := by assumption
  have hvInvL : vInv.length = nG := by assumption
  have hvInvG : ∀ i < nG, M_V.getD i 0 ≠ 0 → vInv.getD i 0 = (ascInvTable nG origV).getD i 0 := by
    assumption
  have heInvL : eInv.length = mG := by assumption
  have heInvG : ∀ i < mG, M_E.getD i 0 ≠ 0 → eInv.getD i 0 = (ascInvTable mG origE).getD i 0 := by
    assumption
  sep_apply (show Assn.free pXQMask nG = Assn.list pXQMask (List.replicate nG 0) by rfl)
  sep_step from (XQ, 0, XQ.length, List.replicate nG 0, 1)
  rw [List.drop_zero, List.take_length, lcSetFold_markListMask]
  sep_step from (⟨Q_orig, 0, n8, xqMask⟩ : OrientTxInput)
  have hzeroL : zeros.length = n8 := List.length_replicate
  have hpZe1 : pZeros + zeros.length < 2 ^ w := by wr_omega
  have hpZe2 : pZeros + n8 + zeros.length < 2 ^ w := by wr_omega
  sep_apply (show Assn.free pZeros (n8 + n8) = Assn.list pZeros zeros * Assn.list (pZeros + n8) zeros by
    rw [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate])
  sep_step from (⟨railsG, 0, n8, zeros, zeros, keptV, keptE⟩ : PackCropTxInput)
  sep_apply (show Assn.list pZeros zeros * Assn.list (pZeros + n8) zeros = Assn.free pZeros (n8 + n8) by
    rw [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate])
  sep_step from (⟨nG, P_crop, railsG⟩ : SelAllInput)
  have hrRv : ∀ v ∈ (railsG.getD (n8 - 2) ⟨[], []⟩).verts, v < vInv.length :=
    fun v hv => hvInvL ▸ hrR_ok.2.2.1 v hv
  have hrRe : ∀ e ∈ (railsG.getD (n8 - 2) ⟨[], []⟩).edges, e < eInv.length :=
    fun e he => heInvL ▸ hrR_ok.2.2.2 e he
  have hr1v : ∀ v ∈ (railsG.getD 1 ⟨[], []⟩).verts, v < vInv.length :=
    fun v hv => hvInvL ▸ hr1_ok.2.2.1 v hv
  have hr1e : ∀ e ∈ (railsG.getD 1 ⟨[], []⟩).edges, e < eInv.length :=
    fun e he => heInvL ▸ hr1_ok.2.2.2 e he
  have hpVI' : pVInv + vInv.length < 2 ^ w := by wr_omega
  have hpEI' : pEInv + eInv.length < 2 ^ w := by wr_omega
  sep_step from (⟨railsG, n8 - 2, 0, vInv, eInv⟩ : PullTxPathInput)
  sep_step from (⟨railsG, 1, 1, vInv, eInv⟩ : PullTxPathInput)
  sep_step from (⟨railsG, railsS, n8, XQ, YQd, keptV⟩ : StripEndsInput)
  have hpR_eq : pullPath (vInv.getD · 0) (eInv.getD · 0) rR =
      pullPath ((ascInvTable nG origV).getD · 0) ((ascInvTable mG origE).getD · 0) rR :=
    pullPath_congr (fun v hv => hvInvG v (hrR_ok.2.2.1 v hv) (hrRV v hv))
      (fun e he => heInvG e (hrR_ok.2.2.2 e he) (hrRE e he))
  have hpL_eq : pullPath (vInv.getD · 0) (eInv.getD · 0) r1 =
      pullPath ((ascInvTable nG origV).getD · 0) ((ascInvTable mG origE).getD · 0) r1 :=
    pullPath_congr (fun v hv => hvInvG v (hr1_ok.2.2.1 v hv) (hr1V v hv))
      (fun e he => heInvG e (hr1_ok.2.2.2 e he) (hr1E e he))
  have h1ne0 : ¬ (1 = 0) := by wr_omega
  simp only [↓reduceIte, h1ne0]
  rw [hpR_eq, hpL_eq]
  dsimp only [lcStripTablesCost, lcOrientTxCost, lcPackCropTxCost, lcSelAllCost,
    lcPullTxPathCost, lcStripEndsCost]
  sep_run
  have hrgE : ({ paths := railsG } : Transaction).encode.length = railsGTx.encode.length := rfl
  rw [hrgE, ← hrR, ← hr1]
  wr_omega

end MinorDecomp
