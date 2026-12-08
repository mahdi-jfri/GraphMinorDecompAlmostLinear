/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostLists
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoPasteTwo
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Crosscap Host Skeleton Builder (`BandAlgoLetterCrossRunHostSkel`)

Word-RAM procedure `lcRunHostSkel`: builds `Yb_cap = [yR] ++ inY ++ [y1]`, runs
`lcCrossHostLists`, writes `crosscapBaseT1`/`crosscapBaseVCls` via `lcRunWriteCrossBase`, and
builds the encoded crosscap host skeleton `B_host.encode` via `bandBuildSkelMain` (4 calls).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Build `Yb_cap`, host corners `pCorners`, edge CSR `(pOffs, pFlat)`, and encoded crosscap host
skeleton `B_host.encode` at `pBOut`, using scratch memory `pScr`. Returns `B_host.encode.length`. -/
wram_def lcRunHostSkel (copyOff crossHostLists writeCrossBase buildSkel : ℕ)
    (pInX, inXLen, pInY, inYLen, yR, y1, pXb, xbLen,
     pW1N, w1NL, pW2N, w2NL, pS1N, s1NL, pS2N, s2NL,
     pCorners, pOffs, pFlat, pBOut, pScr, capF) {
  pYbCap := pScr
  ybLen := inYLen + 2
  mem[pYbCap + 0] := yR
  d1 := copyOff(pInY, 0, pYbCap, 1, inYLen)
  mem[pYbCap + inYLen + 1] := y1
  pPair := pYbCap + ybLen
  d2 := crossHostLists(pInX, inXLen, pInY, inYLen, pXb, xbLen, pYbCap, ybLen,
    pW1N, w1NL, pW2N, w2NL, pS1N, s1NL, pS2N, s2NL, pPair, pCorners, pOffs, pFlat)
  pBT1 := pPair + 2
  pBVCls := pBT1 + 24
  d3 := writeCrossBase(pBT1, pBVCls)
  pT0 := pBVCls + 24
  pT1 := pT0 + capF
  pT2 := pT1 + capF
  pLab := pT2 + capF
  bEncLen := buildSkel(6, pBT1, pBVCls, pCorners, pOffs, pFlat, pT0, pT1, pT2, pLab, pBOut)
  return bEncLen
}

/-- Pure input record for `lcRunHostSkel`. -/
structure LcRunHostSkelIn where
  inX : List ℕ
  inY : List ℕ
  yR : ℕ
  y1 : ℕ
  Xb : List ℕ
  w1Nds : List ℕ
  w2Nds : List ℕ
  s1Nds : List ℕ
  s2Nds : List ℕ
  capFlat : ℕ
  capF : ℕ

/-- Associated `CrossHostListsInput` of `LcRunHostSkelIn`. -/
def LcRunHostSkelIn.toListsIn (x : LcRunHostSkelIn) : CrossHostListsInput :=
  { inX := x.inX, inY := x.inY, Xb := x.Xb, Yb_cap := [x.yR] ++ x.inY ++ [x.y1]
    w1Nds := x.w1Nds, w2Nds := x.w2Nds, s1Nds := x.s1Nds, s2Nds := x.s2Nds, cap := x.capFlat }

/-- Host skeleton `NodeMap` built by `lcRunHostSkel`. -/
def LcRunHostSkelIn.B (x : LcRunHostSkelIn) : NodeMap :=
  let lx := x.toListsIn
  mkBandSkelDet crosscapBaseMap crosscapBaseVCls
    (lcCrossHostCorners lx) (lcCrossHostEdgeLists lx) (by simp [lcCrossHostEdgeLists])

/-- Scratch size required by `lcRunHostSkel`. -/
def lcRunHostSkelScrSize (x : LcRunHostSkelIn) : ℕ :=
  x.inY.length + 4 * x.capF + 52

/-- Linear cost of `lcRunHostSkel`. -/
def lcRunHostSkelCost (x : LcRunHostSkelIn) : ℕ :=
  600 * x.inX.length + 2400 * x.inY.length + 1700 * x.Xb.length +
    150 * (x.w1Nds.length + x.w2Nds.length + x.s1Nds.length + x.s2Nds.length) +
    900 * x.capFlat + 16000

/-- Specification of `lcRunHostSkel`: writes `lcCrossHostCorners x.toListsIn` to `pCorners`,
`csrListOffs edges` to `pOffs`, `edges.flatten ++ pad` to `pFlat`, and `x.B.encode` to `pBOut`,
returning `x.B.encode.length`, and leaving `pScr` as a block of size `lcRunHostSkelScrSize x`. -/
def lcRunHostSkelSpec (w : ℕ) : Spec LcRunHostSkelIn where
  pre := fun x args =>
    let lx := x.toListsIn
    let w1S := lx.w1Nds.getD 0 0; let w1E := lx.w1Nds.getLastD 0
    let w2S := lx.w2Nds.getD 0 0; let w2E := lx.w2Nds.getLastD 0
    let s1S := lx.s1Nds.getD 0 0; let s1E := lx.s1Nds.getLastD 0
    let s2S := lx.s2Nds.getD 0 0; let s2E := lx.s2Nds.getLastD 0
    let iX0 := max (lx.inX.idxOf w2S) (lx.inX.idxOf s1S)
    let iX1 := min (lx.inX.idxOf w1E) (lx.inX.idxOf s2E)
    let iY0 := max (lx.inY.idxOf w2E) (lx.inY.idxOf s2S)
    let iY1 := min (lx.inY.idxOf w1S) (lx.inY.idxOf s1E)
    let c0 := lx.inX.getD iX0 0; let c1 := lx.inX.getD iX1 0
    let c2 := lx.inY.getD iY1 0; let c3 := lx.inY.getD iY0 0
    let cs := lcCrossHostCorners lx
    let edges := lcCrossHostEdgeLists lx
    ⨆ (pInX : ℕ) (pInY : ℕ) (pXb : ℕ)
      (pW1N : ℕ) (pW2N : ℕ) (pS1N : ℕ) (pS2N : ℕ)
      (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (pBOut : ℕ) (pScr : ℕ),
      ⌜args = [pInX, x.inX.length, pInY, x.inY.length, x.yR, x.y1, pXb, x.Xb.length,
          pW1N, x.w1Nds.length, pW2N, x.w2Nds.length, pS1N, x.s1Nds.length, pS2N, x.s2Nds.length,
          pCorners, pOffs, pFlat, pBOut, pScr, x.capF] ∧
        0 < lx.w1Nds.length ∧ 0 < lx.w2Nds.length ∧ 0 < lx.s1Nds.length ∧ 0 < lx.s2Nds.length ∧
        iX0 < lx.inX.length ∧ iX1 < lx.inX.length ∧ iY0 < lx.inY.length ∧ iY1 < lx.inY.length ∧
        lx.Xb.idxOf c0 < lx.Xb.length ∧ lx.Xb.idxOf c1 < lx.Xb.length ∧
        lx.Xb.idxOf w1E < lx.Xb.length ∧ lx.Xb.idxOf w2S < lx.Xb.length ∧
        lx.Xb.idxOf s1S < lx.Xb.length ∧ lx.Xb.idxOf s2E < lx.Xb.length ∧
        lx.Yb_cap.idxOf c2 < lx.Yb_cap.length ∧ lx.Yb_cap.idxOf c3 < lx.Yb_cap.length ∧
        lx.Yb_cap.idxOf w1S < lx.Yb_cap.length ∧ lx.Yb_cap.idxOf w2E < lx.Yb_cap.length ∧
        lx.Yb_cap.idxOf s1E < lx.Yb_cap.length ∧ lx.Yb_cap.idxOf s2S < lx.Yb_cap.length ∧
        edges.flatten.length + 1 ≤ x.capFlat ∧
        24 + 4 * edges.flatten.length ≤ x.capF ∧ x.capF + 4 < 2 ^ w ∧
        (∀ c ∈ cs, c + 1 < 2 ^ w) ∧ (∀ u ∈ edges.flatten, u + 1 < 2 ^ w) ∧
        x.yR < 2 ^ w ∧ x.y1 < 2 ^ w ∧
        pInX + x.inX.length < 2 ^ w ∧ pInY + x.inY.length < 2 ^ w ∧
        pXb + x.Xb.length < 2 ^ w ∧
        pW1N + x.w1Nds.length < 2 ^ w ∧ pW2N + x.w2Nds.length < 2 ^ w ∧
        pS1N + x.s1Nds.length < 2 ^ w ∧ pS2N + x.s2Nds.length < 2 ^ w ∧
        pCorners + 4 < 2 ^ w ∧ pOffs + 7 < 2 ^ w ∧ pFlat + x.capFlat < 2 ^ w ∧
        pBOut + (1 + 4 * x.capF) < 2 ^ w ∧
        pScr + lcRunHostSkelScrSize x < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pInX x.inX * Assn.list pInY x.inY * Assn.list pXb x.Xb *
      Assn.list pW1N x.w1Nds * Assn.list pW2N x.w2Nds *
      Assn.list pS1N x.s1Nds * Assn.list pS2N x.s2Nds *
      Assn.free pCorners 4 * Assn.free pOffs 7 * Assn.free pFlat x.capFlat *
      Assn.free pBOut (1 + 4 * x.capF) *
      Assn.free pScr (lcRunHostSkelScrSize x)
  post := fun x args ret =>
    let lx := x.toListsIn
    let edges := lcCrossHostEdgeLists lx
    ⨆ (pInX : ℕ) (pInY : ℕ) (pXb : ℕ)
      (pW1N : ℕ) (pW2N : ℕ) (pS1N : ℕ) (pS2N : ℕ)
      (pCorners : ℕ) (pOffs : ℕ) (pFlat : ℕ) (pBOut : ℕ) (pScr : ℕ),
      ⌜args = [pInX, x.inX.length, pInY, x.inY.length, x.yR, x.y1, pXb, x.Xb.length,
          pW1N, x.w1Nds.length, pW2N, x.w2Nds.length, pS1N, x.s1Nds.length, pS2N, x.s2Nds.length,
          pCorners, pOffs, pFlat, pBOut, pScr, x.capF] ∧
        ret = x.B.encode.length ∧ x.B.encode.length ≤ 1 + 4 * x.capF⌝ *
      Assn.list pInX x.inX * Assn.list pInY x.inY * Assn.list pXb x.Xb *
      Assn.list pW1N x.w1Nds * Assn.list pW2N x.w2Nds *
      Assn.list pS1N x.s1Nds * Assn.list pS2N x.s2Nds *
      Assn.list pCorners (lcCrossHostCorners lx) *
      Assn.list pOffs (csrListOffs edges) *
      Assn.list pFlat (edges.flatten ++ List.replicate (x.capFlat - edges.flatten.length) 0) *
      Assn.list pBOut x.B.encode *
      Assn.block (pBOut + x.B.encode.length) (1 + 4 * x.capF - x.B.encode.length) *
      Assn.block pScr (lcRunHostSkelScrSize x)

end

private lemma csrListOffs_getD_eq (es : List (List ℕ)) {i : ℕ} (hi : i ≤ es.length) :
    (csrListOffs es).getD i 0 = (es.take i).flatten.length := by
  rw [← glue_tab_csrListOffs, List.getD_eq_getElem _ _ (by simp [tab]; wr_omega)]
  simp [tab]

private lemma csrEdgeLists_csrListOffs (es : List (List ℕ)) :
    csrEdgeLists es.length (csrListOffs es) es.flatten = es := by
  apply List.ext_getElem (by simp [csrEdgeLists])
  intro i hi1 hi2
  have hi : i < es.length := hi2
  simp only [csrEdgeLists, List.getElem_ofFn,
    csrListOffs_getD_eq es (le_of_lt hi), csrListOffs_getD_eq es (Nat.succ_le_of_lt hi)]
  have htake : es.take (i + 1) = es.take i ++ [es[i]] := List.take_succ_eq_append_getElem hi
  have hfl : es.flatten = (es.take i).flatten ++ (es[i] ++ (es.drop (i + 1)).flatten) := by
    have h1 : es = es.take i ++ es[i] :: es.drop (i + 1) := by
      have h2 := List.take_append_drop i es
      rw [List.drop_eq_getElem_cons hi] at h2
      exact h2.symm
    conv_lhs => rw [h1]
    simp only [List.flatten_append, List.flatten_cons]
  rw [show i.succ = i + 1 from rfl, htake, hfl]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, Nat.add_sub_cancel_left, List.drop_left, List.take_left]

private lemma crosscapBaseVCls_lt : ∀ z < 24, crosscapBaseVCls.getD z 0 < 4 := by
  intro z hz
  have : ∀ i : Fin 24, crosscapBaseVCls.getD i.1 0 < 4 := by decide
  exact this ⟨z, hz⟩

private lemma ybCap_build (inY : List ℕ) (yR y1 : ℕ) :
    (((List.replicate (inY.length + 2) 0).set 0 yR).take 1 ++
      (inY.drop 0).take inY.length ++
      ((List.replicate (inY.length + 2) 0).set 0 yR).drop (1 + inY.length)).set (inY.length + 1) y1 =
    [yR] ++ inY ++ [y1] := by
  have h1 : ((List.replicate (inY.length + 2) 0).set 0 yR).take 1 = [yR] := by
    have : inY.length + 2 = (inY.length + 1) + 1 := by wr_omega
    rw [this, List.replicate_succ]; simp
  have h2 : ((List.replicate (inY.length + 2) 0).set 0 yR).drop (1 + inY.length) = [0] := by
    apply List.ext_getElem (by simp; wr_omega)
    intro k hk1 hk2
    have hk : k = 0 := by simp at hk2; wr_omega
    subst hk
    simp only [List.getElem_drop, List.getElem_set_ne (show 0 ≠ 1 + inY.length + 0 by wr_omega),
      List.getElem_replicate, List.getElem_singleton]
  rw [h1, h2, List.drop_zero, List.take_length]
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  by_cases hlast : k = inY.length + 1
  · subst hlast
    rw [List.getElem_set_self]
    simp [List.getElem_append_right]
  · rw [List.getElem_set_ne (Ne.symm hlast)]
    have hk : k < ([yR] ++ inY).length := by simp at hk2 ⊢; wr_omega
    rw [List.getElem_append_left hk, List.getElem_append_left hk]

set_option maxHeartbeats 2400000 in
public theorem lcRunHostSkel_meets {w : ℕ} {p : Program}
    {fn copyOff crossHostLists writeCrossBase buildSkel : ℕ}
    (hp : p.procs[fn]? = some (lcRunHostSkel copyOff crossHostLists writeCrossBase buildSkel))
    (hCopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20))
    (hLists : Meets w p crossHostLists
      ((lcCrossHostListsSpec w).withCost fun x _ => lcCrossHostListsCost x))
    (hBase : Meets w p writeCrossBase
      ((lcRunWriteCrossBaseSpec w).withCost fun _ _ => lcRunWriteCrossBaseCost))
    (hSkel : Meets w p buildSkel ((bandBuildSkelMainSpec w).withCost fun x _ =>
      1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200)) :
    Meets w p fn ((lcRunHostSkelSpec w).withCost fun x _ => lcRunHostSkelCost x) := by
  sep_enter x with hw1 hw2 hs1 hs2 hiX0 hiX1 hiY0 hiY1 hx0 hx1 hw1e hw2s hs1s hs2e
    hy2 hy3 hw1s hw2e hs1e hs2s hflatCap hFCap hFw hcsW hflW hyRw hy1w
    hpInX hpInY hpXb hpW1 hpW2 hpS1 hpS2 hpCo hpOf hpFl hpBO hpScr hw24
  rcases x with ⟨inX, inY, yR, y1, Xb, w1Nds, w2Nds, s1Nds, s2Nds, capFlat, capF⟩
  dsimp only [LcRunHostSkelIn.toListsIn, LcRunHostSkelIn.B, lcRunHostSkelScrSize,
    lcRunHostSkelCost] at *
  wr_set lx : CrossHostListsInput :=
    { inX := inX, inY := inY, Xb := Xb, Yb_cap := [yR] ++ inY ++ [y1]
      w1Nds := w1Nds, w2Nds := w2Nds, s1Nds := s1Nds, s2Nds := s2Nds, cap := capFlat }
  wr_set cs := lcCrossHostCorners lx
  wr_set edges := lcCrossHostEdgeLists lx
  have hedgesL : edges.length = 6 := by simp [edges, lcCrossHostEdgeLists]
  have hcsL : cs.length = 4 := by simp [cs, lcCrossHostCorners]
  have hB_eq : mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs edges
      (by simp [edges, lcCrossHostEdgeLists]) =
      mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
        (csrEdgeLists 6 (csrListOffs edges) edges.flatten) (by simp [csrEdgeLists]) := by
    have heq : csrEdgeLists 6 (csrListOffs edges) edges.flatten = edges := by
      rw [← hedgesL]; exact csrEdgeLists_csrListOffs edges
    congr 1; exact heq.symm
  have hBF : (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs edges
      (by simp [edges, lcCrossHostEdgeLists])).F = 24 + 4 * edges.flatten.length :=
    lcRun_mkBandSkelDet_F _ _ _ _ _
  have hBEncL : (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs edges
      (by simp [edges, lcCrossHostEdgeLists])).encode.length =
      1 + 4 * (24 + 4 * edges.flatten.length) := by
    rw [← hBF]; simp [NodeMap.encode, Map.encode]; wr_omega
  -- Split scratch `Assn.free pScr (inY.length + 4 * capF + 52)` into its 8 sub-buffers
  sep_apply (show Assn.free pScr (inY.length + 4 * capF + 52) =
      Assn.free pScr (inY.length + 2) *
      Assn.free (pScr + (inY.length + 2)) 2 *
      Assn.free (pScr + (inY.length + 2) + 2) 24 *
      Assn.free (pScr + (inY.length + 2) + 2 + 24) 24 *
      Assn.free (pScr + (inY.length + 2) + 2 + 24 + 24) capF *
      Assn.free (pScr + (inY.length + 2) + 2 + 24 + 24 + capF) capF *
      Assn.free (pScr + (inY.length + 2) + 2 + 24 + 24 + capF + capF) capF *
      Assn.free (pScr + (inY.length + 2) + 2 + 24 + 24 + capF + capF + capF) capF by
    have hsz : inY.length + 4 * capF + 52 =
        (inY.length + 2) + 2 + 24 + 24 + capF + capF + capF + capF := by wr_omega
    rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate, Nat.add_assoc]
    ac_rfl)
  -- Split `Assn.free pBOut (1 + 4 * capF)` into `1 + 4 * (24 + 4 * edges.flatten.length)` + tail
  sep_apply (show Assn.free pBOut (1 + 4 * capF) =
      Assn.free pBOut (1 + 4 * (24 + 4 * edges.flatten.length)) *
      Assn.free (pBOut + (1 + 4 * (24 + 4 * edges.flatten.length)))
        (1 + 4 * capF - (1 + 4 * (24 + 4 * edges.flatten.length))) by
    have hsz : 1 + 4 * capF = (1 + 4 * (24 + 4 * edges.flatten.length)) +
        (1 + 4 * capF - (1 + 4 * (24 + 4 * edges.flatten.length))) := by wr_omega
    conv_lhs => rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate,
      List.length_append])
  -- 1. Build `Yb_cap` at `pScr`
  sep_step; sep_step
  sep_apply (show Assn.free pScr (inY.length + 2) =
      Assn.list pScr (List.replicate (inY.length + 2) 0) from rfl)
  sep_step
  sep_step from (inY, 0, inY.length, (List.replicate (inY.length + 2) 0).set 0 yR, 1)
  sep_step
  rw [ybCap_build inY yR y1]
  -- 2. Call `lcCrossHostLists`
  have hlxY : lx.Yb_cap.length = inY.length + 2 := by simp [lx]
  sep_step
  sep_step from lx
  -- Split `pFlat` into `edges.flatten` and the unused padding
  sep_apply (show Assn.list pFlat
        (edges.flatten ++ List.replicate (capFlat - edges.flatten.length) 0) =
      Assn.list pFlat edges.flatten *
      Assn.list (pFlat + edges.flatten.length)
        (List.replicate (capFlat - edges.flatten.length) 0) by
    rw [Assn.list_append])
  -- 3. Call `lcRunWriteCrossBase`
  sep_step; sep_step
  sep_step from ()
  -- 4. Call `bandBuildSkelMain`
  sep_step; sep_step; sep_step; sep_step
  have hoffLen : (csrListOffs edges).length = 7 := by simp [csrListOffs, hedgesL]
  have hoff0 : (csrListOffs edges).getD 0 0 = 0 := by
    rw [csrListOffs_getD_eq edges (Nat.zero_le _)]; simp
  have hoff6 : (csrListOffs edges).getD 6 0 = edges.flatten.length := by
    rw [csrListOffs_getD_eq edges (by wr_omega), show 6 = edges.length from hedgesL.symm, List.take_length]
  have hmono : ∀ e < 6, (csrListOffs edges).getD e 0 ≤ (csrListOffs edges).getD (e + 1) 0 := by
    intro e he
    rw [csrListOffs_getD_eq edges (by wr_omega), csrListOffs_getD_eq edges (by wr_omega),
      List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.length_append]
    wr_omega
  have hcan := crosscapBaseMap_canonical
  have ht1eq := crosscapBaseT1_eq
  have ht1len : crosscapBaseT1.length = 24 := by decide
  have hvlen : crosscapBaseVCls.length = 24 := by decide
  have hvlt : ∀ z < 24, crosscapBaseVCls.getD z 0 < cs.length := by
    rw [hcsL]; exact crosscapBaseVCls_lt
  sep_step from (crosscapBaseMap, 6, capF, crosscapBaseT1, crosscapBaseVCls, cs,
    csrListOffs edges, edges.flatten)
  rcases h with ⟨hB, hbEnc⟩
  have hB_cond : 4 * (csrEdgeLists 6 (csrListOffs edges) edges.flatten).length ≤ 24 := hB
  wr_set B := mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs edges
      (by simp [edges, lcCrossHostEdgeLists])
  have hB_eq' : mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
      (csrEdgeLists 6 (csrListOffs edges) edges.flatten) hB_cond = B := hB_eq.symm
  rw [hB_eq', hBF, ← hBEncL] at hbEnc
  sep_apply (show
      (if hB : 4 * (csrEdgeLists 6 (csrListOffs edges) edges.flatten).length ≤ 24 then
        Assn.list pT0 (tab capF (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
            (csrEdgeLists 6 (csrListOffs edges) edges.flatten) hB).t0N) *
        Assn.list (pT0 + capF) (tab capF (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
            (csrEdgeLists 6 (csrListOffs edges) edges.flatten) hB).t1N) *
        Assn.list pT2 (tab capF (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
            (csrEdgeLists 6 (csrListOffs edges) edges.flatten) hB).t2N) *
        Assn.list (pT2 + capF) (tab capF (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
            (csrEdgeLists 6 (csrListOffs edges) edges.flatten) hB).labN) *
        Assn.list pBOut (mkBandSkelDet crosscapBaseMap crosscapBaseVCls cs
            (csrEdgeLists 6 (csrListOffs edges) edges.flatten) hB).encode
      else Assn.emp) =
      Assn.list pT0 (tab capF B.t0N) * Assn.list (pT0 + capF) (tab capF B.t1N) *
      Assn.list pT2 (tab capF B.t2N) * Assn.list (pT2 + capF) (tab capF B.labN) *
      Assn.list pBOut B.encode by
    rw [dite_eq_left hB_cond, hB_eq'])
  -- Stitch `pFlat` back together
  sep_apply (show Assn.list pFlat edges.flatten *
      Assn.list (pFlat + edges.flatten.length)
        (List.replicate (capFlat - edges.flatten.length) 0) =
      Assn.list pFlat (edges.flatten ++ List.replicate (capFlat - edges.flatten.length) 0) by
    rw [Assn.list_append])
  -- Fold all 8 scratch sub-buffers back into `Assn.block pScr (inY.length + 4 * capF + 52)`
  sep_apply (Assn.list_le_block (a := pScr) (l := lx.Yb_cap) (n := inY.length + 2) hlxY)
  sep_apply (Assn.list_le_block (a := pScr + ybLen) (l := pairEnd) (n := 2) (by assumption))
  sep_apply (Assn.list_le_block (a := pBT1) (l := crosscapBaseT1) (n := 24) ht1len)
  sep_apply (Assn.list_le_block (a := pBT1 + 24) (l := crosscapBaseVCls) (n := 24) hvlen)
  sep_apply (Assn.list_le_block (a := pT0) (n := capF) (surf_length_tab _ _))
  sep_apply (Assn.list_le_block (a := pT0 + capF) (n := capF) (surf_length_tab _ _))
  sep_apply (Assn.list_le_block (a := pT2) (n := capF) (surf_length_tab _ _))
  sep_apply (Assn.list_le_block (a := pT2 + capF) (n := capF) (surf_length_tab _ _))
  sep_apply (show
      Assn.block pScr (inY.length + 2) *
      Assn.block (pScr + ybLen) 2 *
      Assn.block pBT1 24 *
      Assn.block (pBT1 + 24) 24 *
      Assn.block pT0 capF *
      Assn.block (pT0 + capF) capF *
      Assn.block pT2 capF *
      Assn.block (pT2 + capF) capF =
      Assn.block pScr (inY.length + 4 * capF + 52) by
    rw [hpT2, hpT0, hpBT1, hybLen]
    rw [← Assn.block_add pScr (inY.length + 2) 2,
      Nat.add_assoc pScr (inY.length + 2) 2, ← Assn.block_add pScr _ 24,
      Nat.add_assoc pScr _ 24, ← Assn.block_add pScr _ 24,
      Nat.add_assoc pScr _ 24, ← Assn.block_add pScr _ capF,
      Nat.add_assoc pScr _ capF, ← Assn.block_add pScr _ capF,
      Nat.add_assoc pScr _ capF, ← Assn.block_add pScr _ capF,
      Nat.add_assoc pScr _ capF, ← Assn.block_add pScr _ capF]
    congr 1; wr_omega)
  sep_apply (show Assn.free (pBOut + (1 + 4 * (24 + 4 * edges.flatten.length)))
        (1 + 4 * capF - (1 + 4 * (24 + 4 * edges.flatten.length))) ≤
      Assn.block (pBOut + B.encode.length) (1 + 4 * capF - B.encode.length) by
    rw [hBEncL]
    exact Assn.list_le_block List.length_replicate)
  have hCostAux : lcCrossHostListsCost lx + lcRunWriteCrossBaseCost ≤
      600 * inX.length + 2300 * inY.length + 1700 * Xb.length +
        150 * (w1Nds.length + w2Nds.length + s1Nds.length + s2Nds.length) + 8000 := by
    simp [lcCrossHostListsCost, lcRunWriteCrossBaseCost, lx]; wr_omega
  dsimp only [lcRunHostSkelSpec, LcRunHostSkelIn.B, LcRunHostSkelIn.toListsIn, lcRunHostSkelScrSize]
  sep_run
  change B.encode.length ≤ 1 + 4 * capF; wr_omega

end MinorDecomp
