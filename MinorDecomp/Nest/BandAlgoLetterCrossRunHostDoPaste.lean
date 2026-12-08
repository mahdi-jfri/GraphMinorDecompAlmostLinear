/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDoPasteAux
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Step 5: Crosscap Host Cycle Paste Wrapper (`lcRunHostDoPasteSpec`,
`lcRunHostDoPaste_meets`)

Bridges `lcRunHostDoPasteAux_meets` (`BandAlgoLetterCrossRunHostDoPasteAux.lean`) to the Stage (e)
specification `lcRunHostDoPasteSpec` via kernel-opaque `meets_adapt`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Linear cost of `lcRunHostDoPaste`. -/
noncomputable def lcRunHostDoPasteCost (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  1080000 * lcRunHostSize idx st

/-- Specification of `lcRunHostDoPaste`. -/
noncomputable def lcRunHostDoPasteSpec (w : ℕ) :
    Spec (Lemma107Idx × LetterCrossStripOut × LcRunSpherePtrs) where
  pre := fun (idx, st, ptSp) args =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let lx := lcRunHostListsIn idx st (40 * S)
    let cs := lcCrossHostCorners lx
    let es := lcCrossHostEdgeLists lx
    let B := lcRunHostB idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    ⨆ (hp : ℕ),
      ⌜args = [ptSp.pDesc, S, hp, farA.1.F, farR.1.F, near.1.F] ∧
        LcRunHostFacts idx st ∧
        sp.W2.nds.getD 0 0 < idx.S.graph.n ∧ sp.S1.nds.getD 0 0 < idx.S.graph.n ∧
        ptSp.Fits idx st w ∧
        hp + 38 + 15694 * S < 2 ^ w ∧
        idx.S.graph.n + 1 < 2 ^ w ∧ 16 < 2 ^ w⌝ *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pXb sp.Xb *
      Assn.list ptSp.pW2Nds sp.W2.nds *
      Assn.list ptSp.pS1Nds sp.S1.nds *
      Assn.free hp 13 *
      Assn.list (hp + 13) cs *
      Assn.list (hp + 17) (csrListOffs es) *
      Assn.list (hp + 24) [farA.2.2.2] *
      Assn.list (hp + 25) [farR.2.2.2] *
      Assn.list (hp + 26) [near.2.2.2, gt.length] *
      Assn.free (hp + 28) 1 * Assn.free (hp + 29) 9 *
      Assn.list (hp + 38) (es.flatten ++ List.replicate (40 * S - es.flatten.length) 0) *
      Assn.list (hp + 38 + 40 * S) B.encode *
      Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
      Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
      Assn.list (hp + 38 + 1582 * S) farA.1.encode *
      Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
      Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
      Assn.list (hp + 38 + 1632 * S) farR.1.encode *
      Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
      Assn.list (hp + 38 + 2757 * S) (tab near.1.F near.1.t0N) *
      Assn.list (hp + 38 + 3007 * S) (tab near.1.F near.1.t1N) *
      Assn.list (hp + 38 + 3257 * S) (tab near.1.F near.1.labN) *
      Assn.list (hp + 38 + 3507 * S) near.1.encode *
      Assn.free (hp + 38 + 6268 * S) (9426 * S)
  post := fun (idx, st, ptSp) args _ =>
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let S := lcRunHostSize idx st
    let lx := lcRunHostListsIn idx st (40 * S)
    let cs := lcCrossHostCorners lx
    let es := lcCrossHostEdgeLists lx
    let B := lcRunHostB idx st
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    let gt := sp.Γ.getD (3 * idx.n + 1) []
    let res := letterPasteRingDet B (lcRunHostPcs idx st)
    ⨆ (hp : ℕ) (pHMap : ℕ) (junkP : Assn),
      ⌜args = [ptSp.pDesc, S, hp, farA.1.F, farR.1.F, near.1.F] ∧
        pHMap + res.1.encode.length < 2 ^ w ∧
        Assn.list pHMap res.1.encode *
        Assn.list (hp + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
        Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F)
          ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
        Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
          ((List.range near.1.F).map (res.2.2.getD 2 id)) * junkP ≤
          Assn.block (hp + 38 + 6268 * S) (9426 * S)⌝ *
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptSp.pXb sp.Xb *
      Assn.list ptSp.pW2Nds sp.W2.nds *
      Assn.list ptSp.pS1Nds sp.S1.nds *
      Assn.list hp [pHMap,
        hp + 38 + 6268 * S + 3,
        hp + 38 + 6268 * S + 3 + farA.1.F,
        hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F,
        near.2.2.2, hp + 38 + 1757 * S, gt.length,
        hp + 38 + 2007 * S, hp + 38 + 2507 * S,
        hp + 38 + 1577 * S, hp + 38 + 1579 * S,
        hp + 38 + 1627 * S, hp + 38 + 1629 * S] *
      Assn.list (hp + 13) cs *
      Assn.list (hp + 17) (csrListOffs es) *
      Assn.list (hp + 24) [farA.2.2.2] *
      Assn.list (hp + 25) [farR.2.2.2] *
      Assn.list (hp + 26) [near.2.2.2, gt.length] *
      Assn.block (hp + 28) 10 *
      Assn.list (hp + 38) (es.flatten ++ List.replicate (40 * S - es.flatten.length) 0) *
      Assn.list (hp + 38 + 40 * S) B.encode *
      Assn.list (hp + 38 + 1580 * S) (tab farA.1.F farA.1.t0N) *
      Assn.list (hp + 38 + 1581 * S) (tab farA.1.F farA.1.t1N) *
      Assn.list (hp + 38 + 1582 * S) farA.1.encode *
      Assn.list (hp + 38 + 1630 * S) (tab farR.1.F farR.1.t0N) *
      Assn.list (hp + 38 + 1631 * S) (tab farR.1.F farR.1.t1N) *
      Assn.list (hp + 38 + 1632 * S) farR.1.encode *
      Assn.list (hp + 38 + 2507 * S) near.2.2.1 *
      Assn.list (hp + 38 + 2757 * S) (tab near.1.F near.1.t0N) *
      Assn.list (hp + 38 + 3007 * S) (tab near.1.F near.1.t1N) *
      Assn.list (hp + 38 + 3257 * S) (tab near.1.F near.1.labN) *
      Assn.list (hp + 38 + 3507 * S) near.1.encode *
      Assn.list pHMap res.1.encode *
      Assn.list (hp + 38 + 6268 * S + 3) ((List.range farA.1.F).map (res.2.2.getD 0 id)) *
      Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F)
        ((List.range farR.1.F).map (res.2.2.getD 1 id)) *
      Assn.list (hp + 38 + 6268 * S + 3 + farA.1.F + farR.1.F)
        ((List.range near.1.F).map (res.2.2.getD 2 id)) *
      junkP

end

private theorem meets_adapt_dp {α β : Type} {w : ℕ} {p : Program} {fn : ℕ} {S : Spec α} {S' : Spec β}
    (hS : Meets w p fn S)
    (H : ∀ y args h c, S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v) :
    Meets w p fn S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args st ω h hf c hp hd hin hok hw => ?_⟩
  obtain ⟨hρ, hp⟩ := Assn.pure_mul_apply.mp hp
  obtain ⟨x, hx, hpost⟩ := H y args h c hp
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq, rest⟩

private theorem list75_dp_getD
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
     a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47
     a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70
     a71 a72 a73 a74 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37,
      a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56,
      a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74]
    L.length = 75 ∧ L.getD 0 0 = a0 ∧ L.getD 9 0 = a9 ∧ L.getD 11 0 = a11 ∧
      L.getD 44 0 = a44 ∧ L.getD 45 0 = a45 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csr_slice6_4 (e0 e1 e2 e3 e4 e5 : List ℕ) (cap : ℕ)
    (_hcap : [e0, e1, e2, e3, e4, e5].flatten.length ≤ cap) :
    let es := [e0, e1, e2, e3, e4, e5]
    let offs := csrListOffs es
    let flat := es.flatten ++ List.replicate (cap - es.flatten.length) 0
    offs.length = 7 ∧
    (flat.drop (offs.getD 4 0)).take (offs.getD 5 0 - offs.getD 4 0) = es.getD 4 [] ∧
    offs.getD 4 0 ≤ offs.getD 5 0 ∧
    offs.getD 5 0 ≤ flat.length := by
  have hL : (csrListOffs [e0, e1, e2, e3, e4, e5]).length = 7 := by simp [csrListOffs]
  have h4 : (csrListOffs [e0, e1, e2, e3, e4, e5]).getD 4 0 =
      e0.length + e1.length + e2.length + e3.length := by
    simp [csrListOffs]; wr_omega
  have h5 : (csrListOffs [e0, e1, e2, e3, e4, e5]).getD 5 0 =
      e0.length + e1.length + e2.length + e3.length + e4.length := by
    simp [csrListOffs]; wr_omega
  refine ⟨hL, ?_, by wr_omega, by rw [h5]; simp [List.length_append, List.length_replicate]; wr_omega⟩
  rw [h4, h5]
  have hsub : e0.length + e1.length + e2.length + e3.length + e4.length -
      (e0.length + e1.length + e2.length + e3.length) = e4.length := by wr_omega
  rw [hsub]
  have hfl : ([e0, e1, e2, e3, e4, e5].flatten ++
      List.replicate (cap - [e0, e1, e2, e3, e4, e5].flatten.length) 0) =
      (e0 ++ e1 ++ e2 ++ e3) ++ (e4 ++ (e5 ++
        List.replicate (cap - [e0, e1, e2, e3, e4, e5].flatten.length) 0)) := by
    simp [List.append_assoc]
  rw [hfl, List.drop_left' (by simp [List.length_append]; wr_omega), List.take_left]
  rfl

private theorem lcCrossHostCorners_len_dp (lx : CrossHostListsInput) :
    (lcCrossHostCorners lx).length = 4 := rfl

private theorem lcCrossHostCorners_getD0_dp (lx : CrossHostListsInput) :
    (lcCrossHostCorners lx).getD 0 0 =
      lx.inX.getD (max (lx.inX.idxOf (lx.w2Nds.getD 0 0))
        (lx.inX.idxOf (lx.s1Nds.getD 0 0))) 0 := rfl

private theorem lcCrossHostEdgeLists_len_dp (lx : CrossHostListsInput) :
    (lcCrossHostEdgeLists lx).length = 6 := rfl

private theorem lcCrossHostEdgeLists_csr6_dp (lx : CrossHostListsInput) (cap : ℕ)
    (hcap : (lcCrossHostEdgeLists lx).flatten.length ≤ cap) :
    let es := lcCrossHostEdgeLists lx
    let offs := csrListOffs es
    let flat := es.flatten ++ List.replicate (cap - es.flatten.length) 0
    offs.length = 7 ∧
    (flat.drop (offs.getD 4 0)).take (offs.getD 5 0 - offs.getD 4 0) = es.getD 4 [] ∧
    offs.getD 4 0 ≤ offs.getD 5 0 ∧
    offs.getD 5 0 ≤ flat.length :=
  csr_slice6_4 _ _ _ _ _ _ cap hcap

private theorem lcRunHostB_F_ge_16 (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    16 ≤ (lcRunHostB idx st).F := by
  unfold lcRunHostB
  rw [lcRun_mkBandSkelDet_F]
  have h24 : crosscapBaseMap.F = 24 := rfl
  wr_omega

private theorem lcRunHostSize_pos_dp (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    1 ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_MA_le_dp (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_A.F ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostSize_MR_le_dp (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)).M_R.F ≤ lcRunHostSize idx st := by
  unfold lcRunHostSize; dsimp only; wr_omega

private theorem lcRunHostListsIn_corners_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) (c : ℕ) :
    lcCrossHostCorners (lcRunHostListsIn idx st c) = lcCrossHostCorners (lcRunHostListsIn idx st 0) :=
  rfl

private theorem lcRunHostListsIn_edges_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) (c : ℕ) :
    lcCrossHostEdgeLists (lcRunHostListsIn idx st c) =
      lcCrossHostEdgeLists (lcRunHostListsIn idx st 0) :=
  rfl

private theorem paste_space_rem_eq_dp (f : CrossHostFlagsInput) (B : NodeMap) (r1 r2 : ℕ) :
    lcRunHostPasteSpace ⟨f, B, r1⟩ = lcRunHostPasteSpace ⟨f, B, r2⟩ := rfl

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet lcCrossHostCorners lcCrossHostEdgeLists
  lcRunHostB lcRunHostFarA lcRunHostFarR lcRunHostNear lcRunHostSize
  lcBankSeg lcAlignFlag Map.faceStep

private theorem pin_pcs_eq_gen (Xb : List ℕ) (w2S s1S : ℕ) (cs : List ℕ) (es : List (List ℕ))
    (farA farR near : NodeMap × List ℕ × List ℕ × ℕ) (fOut : ℕ) (B : NodeMap) (cap rem : ℕ)
    (hBdryA : farA.2.2.2 < farA.1.F) (hBdryR : farR.2.2.2 < farR.1.F)
    (hfOutN : near.2.2.1.getD fOut 0 < near.1.F) :
    ({ flags := {
        Xb := Xb, w2Start := w2S, s1Start := s1S,
        c0 := cs.getD 0 0, c1 := cs.getD 1 0, c3 := cs.getD 3 0,
        edgesFlat := es.flatten ++ List.replicate (cap - es.flatten.length) 0,
        edgesOffs := csrListOffs es, sR := es.getD 4 [],
        farA := farA.1, capA := farA.1.F, farA_bdry := ⟨farA.2.2.2, hBdryA⟩,
        farR := farR.1, capR := farR.1.F, farR_bdry := ⟨farR.2.2.2, hBdryR⟩,
        nearM := near.1, capN := near.1.F,
        fOut_near := ⟨near.2.2.1.getD fOut 0, hfOutN⟩ },
       B := B, rem := rem } : LcRunHostPasteIn).pcs =
    [(0, farA.1, if h : farA.2.2.2 < farA.1.F then
        (farA.1.faceStep^[(lcBankSeg Xb w2S (cs.getD 0 0)).length] ⟨farA.2.2.2, h⟩).1 else 0),
     (2, farR.1, if h : farR.2.2.2 < farR.1.F then
        (farR.1.faceStep^[(lcBankSeg Xb s1S (cs.getD 0 0)).length] ⟨farR.2.2.2, h⟩).1 else 0),
     (16, near.1, if h : near.2.2.1.getD fOut 0 < near.1.F then
        lcAlignFlag near.1 ⟨near.2.2.1.getD fOut 0, h⟩ (cs.getD 1 0)
          ((es.getD 4 [] ++ [cs.getD 3 0]).headD 0) else 0)] := by
  unfold LcRunHostPasteIn.pcs
  dsimp only
  simp only [hBdryA, hBdryR, hfOutN, ↓reduceDIte]

private theorem lcRunHost_pin_pcs_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) (cap rem : ℕ) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let lx := lcRunHostListsIn idx st cap
    let cs := lcCrossHostCorners lx
    let es := lcCrossHostEdgeLists lx
    let farA := lcRunHostFarA idx st
    let farR := lcRunHostFarR idx st
    let near := lcRunHostNear idx st
    ∀ (hBdryA : farA.2.2.2 < farA.1.F)
      (hBdryR : farR.2.2.2 < farR.1.F)
      (hfOutN : near.2.2.1.getD sp.fOut 0 < near.1.F),
    ({ flags := {
        Xb := sp.Xb, w2Start := sp.W2.nds.getD 0 0, s1Start := sp.S1.nds.getD 0 0,
        c0 := cs.getD 0 0, c1 := cs.getD 1 0, c3 := cs.getD 3 0,
        edgesFlat := es.flatten ++ List.replicate (cap - es.flatten.length) 0,
        edgesOffs := csrListOffs es, sR := es.getD 4 [],
        farA := farA.1, capA := farA.1.F, farA_bdry := ⟨farA.2.2.2, hBdryA⟩,
        farR := farR.1, capR := farR.1.F, farR_bdry := ⟨farR.2.2.2, hBdryR⟩,
        nearM := near.1, capN := near.1.F,
        fOut_near := ⟨near.2.2.1.getD sp.fOut 0, hfOutN⟩ },
       B := lcRunHostB idx st, rem := rem } : LcRunHostPasteIn).pcs =
      lcRunHostPcs idx st := by
  intro cr rc2 rf sp lx cs es farA farR near hBdryA hBdryR hfOutN
  have h1 := pin_pcs_eq_gen sp.Xb (sp.W2.nds.getD 0 0) (sp.S1.nds.getD 0 0) cs es
    farA farR near sp.fOut (lcRunHostB idx st) cap rem hBdryA hBdryR hfOutN
  have hc : cs = lcCrossHostCorners (lcRunHostListsIn idx st 0) :=
    lcRunHostListsIn_corners_eq idx st cap
  have he : es = lcCrossHostEdgeLists (lcRunHostListsIn idx st 0) :=
    lcRunHostListsIn_edges_eq idx st cap
  rw [h1, hc, he]
  rfl

attribute [local irreducible] lcRunHostPcs lcRunHostXFlags LcRunHostPasteIn.pcs
  lcRunHostPasteSpace letterPasteRingDet

/-- Correctness and linear cost of `lcRunHostDoPaste`. -/
public theorem lcRunHostDoPaste_meets {w : ℕ} {p : Program} {fn hostPasteP writeHdrP : ℕ}
    (hproc : p.procs[fn]? = some (lcRunHostDoPaste hostPasteP writeHdrP))
    (hPaste : Meets w p hostPasteP ((lcRunHostPasteSpec w).withCost fun x _ =>
      lcRunHostPasteCost x))
    (hHdr : Meets w p writeHdrP ((lcRunHostWriteHdrSpec w).withCost fun _ _ =>
      lcRunHostWriteHdrCost)) :
    Meets w p fn ((lcRunHostDoPasteSpec w).withCost fun x _ => lcRunHostDoPasteCost x.1 x.2.1) := by
  refine meets_adapt_dp (lcRunHostDoPasteAux_meets hproc hPaste hHdr) fun ⟨idx, st, ptSp⟩ args h c hpre => ?_
  dsimp only [Spec.withCost, lcRunHostDoPasteSpec, lcRunHostDoPasteCost] at hpre ⊢
  obtain ⟨h1, h2, c1, c2, hdisj, hunion, hc, hsp, hcost⟩ := hpre
  simp only [Assn.iSup_apply] at hsp
  obtain ⟨hp, hpre'⟩ := hsp
  simp only [mul_assoc] at hpre'
  obtain ⟨⟨hargs, hFacts, hw2G, hs1G, hSpF, hhpW, hGnW, hw16⟩, hmem⟩ :=
    Assn.pure_mul_apply.mp hpre'
  wr_set cr := letterCrossCropDet idx
  wr_set rc2 := letterCrossRectDet idx cr st
  wr_set rf := letterCrossRefineDet cr rc2
  wr_set sp := letterCrossSphereDet idx cr rc2 rf
  wr_set S := lcRunHostSize idx st
  wr_set lx := lcRunHostListsIn idx st (40 * S)
  wr_set cs := lcCrossHostCorners lx
  wr_set es := lcCrossHostEdgeLists lx
  wr_set B := lcRunHostB idx st
  wr_set farA := lcRunHostFarA idx st
  wr_set farR := lcRunHostFarR idx st
  wr_set near := lcRunHostNear idx st
  wr_set gt := sp.Γ.getD (3 * idx.n + 1) []
  obtain ⟨hfa, hFA⟩ := hFacts.hFarA
  obtain ⟨hfr, hFR⟩ := hFacts.hFarR
  have hN := hFacts.hNear
  have hLists := hFacts.hLists
  dsimp only at hLists
  have hBdryA : farA.2.2.2 < farA.1.F := hFA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBdryR : farR.2.2.2 < farR.1.F := hFR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfOutN : near.2.2.1.getD sp.fOut 0 < near.1.F := hN.2.2.2.2.2.2.2.2.2.1
  let flg : CrossHostFlagsInput :=
    { Xb := sp.Xb, w2Start := sp.W2.nds.getD 0 0, s1Start := sp.S1.nds.getD 0 0,
      c0 := cs.getD 0 0, c1 := cs.getD 1 0, c3 := cs.getD 3 0,
      edgesFlat := es.flatten ++ List.replicate (40 * S - es.flatten.length) 0,
      edgesOffs := csrListOffs es, sR := es.getD 4 [],
      farA := farA.1, capA := farA.1.F, farA_bdry := ⟨farA.2.2.2, hBdryA⟩,
      farR := farR.1, capR := farR.1.F, farR_bdry := ⟨farR.2.2.2, hBdryR⟩,
      nearM := near.1, capN := near.1.F,
      fOut_near := ⟨near.2.2.1.getD sp.fOut 0, hfOutN⟩ }
  let pin0 : LcRunHostPasteIn := { flags := flg, B := B, rem := 0 }
  let pin : LcRunHostPasteIn := { flags := flg, B := B, rem := 9170 * S - lcRunHostPasteSpace pin0 }
  have hpcsEq : pin.pcs = lcRunHostPcs idx st :=
    lcRunHost_pin_pcs_eq idx st (40 * S) _ hBdryA hBdryR hfOutN
  have hSpEq : lcRunHostPasteSpace pin = lcRunHostPasteSpace pin0 := paste_space_rem_eq_dp flg B _ 0
  let x : LcRunHostDoPasteAuxIn :=
    { pin := pin, S := S, Gn := idx.S.graph.n,
      DSp := lcRunSphereDesc idx st ptSp, pSpDesc := ptSp.pDesc,
      pXb := ptSp.pXb, pW2Nds := ptSp.pW2Nds, pS1Nds := ptSp.pS1Nds,
      w2Nds := sp.W2.nds, s1Nds := sp.S1.nds, cs := cs,
      fOut := sp.fOut, nearOtn := near.2.2.1, gamLen := gt.length,
      nearBdry := near.2.2.2, hp := hp }
  refine ⟨x, ?_, fun v => ?_⟩
  · refine ⟨h1, h2, c1, c2, hdisj, hunion, hc, ?_, hcost⟩
    dsimp only [lcRunHostDoPasteAuxSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, ?_⟩, hmem⟩
    have hS_pos : 1 ≤ S := lcRunHostSize_pos_dp idx st
    have hA_le : farA.1.F ≤ S :=
      le_trans hFA.2.2.2.2.2.2.2.2.2.2.2.1 (lcRunHostSize_MA_le_dp idx st)
    have hR_le : farR.1.F ≤ S :=
      le_trans hFR.2.2.2.2.2.2.2.2.2.2.2.1 (lcRunHostSize_MR_le_dp idx st)
    have hN_le : near.1.F ≤ 250 * S := le_trans hN.2.2.2.2.2.2.2.2.1 hN.2.2.2.1
    have hB_le : B.F ≤ 184 * S := hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hSpLe : lcRunHostPasteSpace pin ≤ 9170 * S :=
      lcRunHostPasteSpace_le_9170 pin S hS_pos hB_le hA_le hR_le hN_le
    have hEsLe : es.flatten.length + 1 ≤ 40 * S :=
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCsLt : ∀ c ∈ cs, c < idx.S.graph.n :=
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hEsLt : ∀ u ∈ es.flatten, u < idx.S.graph.n :=
      hLists.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCsL : cs.length = 4 := lcCrossHostCorners_len_dp lx
    have hEsLe' : es.flatten.length ≤ 40 * S := Nat.le_of_succ_le hEsLe
    have hCsr := lcCrossHostEdgeLists_csr6_dp lx (40 * S) hEsLe'
    have hDSp := list75_dp_getD (ptSp.pXb) (ptSp.pYb) (ptSp.pInG1) (ptSp.pInG2)
      (ptSp.pOmC) (ptSp.pLam) (ptSp.pW1Phi) (ptSp.pW1Nds) (ptSp.pS1Phi) (ptSp.pS1Nds)
      (ptSp.pW2Phi) (ptSp.pW2Nds) (ptSp.pS2Phi) (ptSp.pS2Nds)
      (ptSp.pSphT0) (ptSp.pSphT1) (ptSp.pSphT2) (ptSp.pSphLb)
      (ptSp.pSphNodeMask) (ptSp.pSphEdgeCell) (ptSp.pSphFace) (ptSp.pSphNp)
      (ptSp.pSphPF) (ptSp.pSphPO) (ptSp.pSphVF) (ptSp.pSphVO) (ptSp.pSphEF) (ptSp.pSphEO)
      (ptSp.pSphFA) (ptSp.pSphFB) (ptSp.pSphChord)
      (ptSp.pDVFlat) (ptSp.pDVOffs) (ptSp.pDEFlat) (ptSp.pDEOffs)
      (ptSp.pGamFlat) (ptSp.pGamOffs) (ptSp.pInVAll) (ptSp.pInEAll) (ptSp.pCoreEAll)
      (ptSp.pCoreVTop) (ptSp.pCoreETop) (sp.fa) (sp.fOpen) (sp.fOut)
      (sp.Xb.length) (sp.Yb.length) (sp.inG1.length) (sp.inG2.length) (sp.Ωc.length) (sp.Λ.length)
      (sp.W1.i1) (sp.W1.i2) (sp.W1.Φ.length) (sp.W1.nds.length)
      (sp.S1.i1) (sp.S1.i2) (sp.S1.Φ.length) (sp.S1.nds.length)
      (sp.W2.i1) (sp.W2.i2) (sp.W2.Φ.length) (sp.W2.nds.length)
      (sp.S2.i1) (sp.S2.i2) (sp.S2.Φ.length) (sp.S2.nds.length)
      (sp.A_sph.F) (sp.sphCells.length) ((sp.sphCells.map Cell.ports).flatten.length)
      ((sp.sphCells.map Cell.verts).flatten.length) ((sp.sphCells.map Cell.edges).flatten.length)
      ((sp.D.map Cycle.verts).flatten.length) ((sp.D.map Cycle.edges).flatten.length)
      (sp.Γ.flatten.length)
    have hc0m : cs.getD 0 0 ∈ cs := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have hc1m : cs.getD 1 0 ∈ cs := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have hc3m : cs.getD 3 0 ∈ cs := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have hsRG : (es.getD 4 [] ++ [cs.getD 3 0]).headD 0 < idx.S.graph.n := by
      cases hs4 : es.getD 4 [] with
      | nil => exact hCsLt _ hc3m
      | cons a tl =>
        simp only [List.cons_append, List.headD_cons]
        have ha4 : a ∈ es.getD 4 [] := by rw [hs4]; simp
        have h4L : 4 < es.length := by rw [lcCrossHostEdgeLists_len_dp lx]; wr_omega
        rw [List.getD_eq_getElem _ _ h4L] at ha4
        exact hEsLt a (List.mem_flatten.mpr ⟨es[4]'h4L, List.getElem_mem _, ha4⟩)
    have hFlLen : flg.edgesFlat.length = 40 * S := by
      dsimp only [flg]; rw [List.length_append, List.length_replicate]; wr_omega
    have hNearBdryLt : near.2.2.2 < 250 * S :=
      lt_of_lt_of_le hN.2.2.2.2.2.2.2.2.2.2.1 hN_le
    have hGtLenLe : gt.length ≤ 250 * S := hN.2.2.2.2.2.2.2.1
    refine ⟨hS_pos, rfl, rfl, rfl, hSpEq.symm ▸ rfl, hSpLe, hB_le, lcRunHostB_F_ge_16 idx st,
      hFacts.hSizes.1, hA_le, hR_le, hN_le, hFlLen,
      hCsr.1, hCsr.2.1, hCsr.2.2.1, hCsr.2.2.2,
      hpcsEq.symm ▸ hFacts.hPaste.1,
      hLists.2.1, hLists.2.2.1, rfl, rfl, hCsL, rfl, rfl, rfl,
      by rw [hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hN.1,
      by rw [hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.1,
      rfl, hDSp.1, hDSp.2.1, hDSp.2.2.1, hDSp.2.2.2.1, hDSp.2.2.2.2.1, hDSp.2.2.2.2.2,
      hLists.2.2.2.2.2.2.2.2.2.2.2.1, hLists.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only [x, pin, flg]; rw [lcCrossHostCorners_getD0_dp lx]; exact hLists.2.2.2.2.2.2.2.2.1,
      hw2G, hs1G, hCsLt _ hc0m, hCsLt _ hc1m, hCsLt _ hc3m, hsRG,
      hSpF.1, hSpF.2.1, hSpF.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpF.2.2.2.2.2.2.2.2.2.2.1,
      by dsimp only [x]; wr_omega,
      by dsimp only [x]; wr_omega,
      hhpW, hGnW, hw16⟩
  · intro h' c' hq
    simp only [lcRunHostDoPasteAuxSpec, Assn.iSup_apply] at hq ⊢
    obtain ⟨pHMap, junkP, hq⟩ := hq
    refine ⟨hp, pHMap, junkP, ?_⟩
    have hxpin : x.pin = pin := rfl
    rw [hxpin, hpcsEq] at hq
    exact hq

end MinorDecomp
