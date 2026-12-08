/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts4
public import MinorDecomp.Nest.BandAlgoLetterCrossCertSphere
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Nest.BandAlgoGlueChords
import MinorDecomp.Nest.BandAlgoGlueRefine
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) FVar Builders for Chords and Levels (`BandAlgoLetterCrossRunSphereFacts5`)

Provides FVar-parameterized proofs of the chord-extraction facts (`lcRun_chordsEx_fvar`)
and per-level cycle/mask facts (`lcRun_level_fvar`) for `LcRunSphereFacts`, keeping
`letterCrossSphereDet` opaque during proof checking.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
open MinorDecomp.LetterHostCert

public section

theorem lcRun_chordsEx_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (sp : LetterCrossSphereDet) (S_sz : ℕ)
    (ch : rfc.toSetup.Chords)
    (hg_room : cr.g + 3 * idx.n + 3 < idx.s)
    (hS_cyl : idx.cylEnc.length ≤ S_sz)
    (hM_A : rf.M_A = rfc.msA.M'.toNodeMap) (hM_R : rf.M_R = rfc.msR.M'.toNodeMap)
    (hfa_lt : sp.fa < rf.M_A.F) (hfr_lt : rc2.f_rect < rf.M_R.F)
    (hfa_eq : sp.fa = rfc.toSetup.fa.1) (hfr_eq : rc2.f_rect = rfc.toSetup.fr.1)
    (hΩc_eq : sp.Ωc = rfc.toSetup.Ωc) (hΛ_eq : sp.Λ = rfc.toSetup.Λ)
    (hXb_eq : sp.Xb = rfc.toSetup.Xb) (hYb_eq : sp.Yb = rfc.toSetup.Yb)
    (houterCells_eq : cr.outerCells = sc.ext.rc.outerCells)
    (hrectCells_eq : rc2.rectCells = liftRectCells sc.ext.rc rc.prep.rect)
    (hradX_eq : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) = rfc.toSetup.radX k)
    (hradY_eq : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) = rfc.toSetup.radY k)
    (hrails_S : ∀ k : Fin (8 * idx.n), rc2.rails_S.getD k.1 ⟨[], []⟩ = sc.ext.rc.emb.pushPath (sc.ext.st.rails k))
    (hfX_eq : ∀ k : Fin (8 * idx.n), bandCutDet (rfc.toSetup.radX k) (markListMask idx.S.graph.n cr.Ω_g) = rfc.toSetup.fX k)
    (hfY_eq : ∀ k : Fin (8 * idx.n), bandCutDet (rfc.toSetup.radY k) (markListMask idx.S.graph.n cr.Ω_g) = rfc.toSetup.fY k)
    (hring_eq : ∀ (i : Fin (3 * idx.n + 3)) (hlt : cr.g + 1 + i.1 < idx.s),
      idx.C ⟨cr.g + 1 + i.1, hlt⟩ = idx.C (rfc.toSetup.ring i))
    (hax_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (rfc.toSetup.ring i)).verts) (rfc.toSetup.radX k).verts =
        rfc.toSetup.cyc.ax i k)
    (hay_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (rfc.toSetup.ring i)).verts) (rfc.toSetup.radY k).verts =
        rfc.toSetup.cyc.ay i k)
    (htr_W1 : let G := idx.S.graph; let inA := lcNodeMaskDet rf.M_A G.n
      let ecA := lcEdgeCellTabDet cr.outerCells G.m
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      tracePathDet rfc.toSetup.pathW1 (fun v => decide (inA.getD v 0 ≠ 0)) (fun e => ecA.getD e 0) (chordLookup10 chA) =
      tracePathDet rfc.toSetup.pathW1 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA)
    (htr_W2 : let G := idx.S.graph; let inA := lcNodeMaskDet rf.M_A G.n
      let ecA := lcEdgeCellTabDet cr.outerCells G.m
      let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
      tracePathDet rfc.toSetup.pathW2 (fun v => decide (inA.getD v 0 ≠ 0)) (fun e => ecA.getD e 0) (chordLookup10 chA) =
      tracePathDet rfc.toSetup.pathW2 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA)
    (htr_S1 : let G := idx.S.graph; let inR := lcNodeMaskDet rf.M_R G.n
      let ecR := lcEdgeCellTabDet rc2.rectCells G.m
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.aS))
        (fun v => decide (inR.getD v 0 ≠ 0)) (fun e => ecR.getD e 0) (chordLookup10 chR) =
      tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.aS))
        (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR)
    (htr_S2 : let G := idx.S.graph; let inR := lcNodeMaskDet rf.M_R G.n
      let ecR := lcEdgeCellTabDet rc2.rectCells G.m
      let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
      tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.bS)).reverse
        (fun v => decide (inR.getD v 0 ≠ 0)) (fun e => ecR.getD e 0) (chordLookup10 chR) =
      tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.bS)).reverse
        (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR)
    (hW1_c :
      let tr := tracePathDet rfc.toSetup.pathW1 (lcIsNodeFn rfc.msA.M'.toNodeMap idx.S.graph.n)
                  (lcEdgeCellFn sc.ext.rc.outerCells idx.S.graph.m) rf.chordA
      sp.W1 = lcBuildChordPiece rfc.msA.M'.toNodeMap rfc.toSetup.fa.1 rfc.toSetup.Ωc tr.1 tr.2)
    (hW2_c :
      let tr := tracePathDet rfc.toSetup.pathW2 (lcIsNodeFn rfc.msA.M'.toNodeMap idx.S.graph.n)
                  (lcEdgeCellFn sc.ext.rc.outerCells idx.S.graph.m) rf.chordA
      sp.W2 = lcBuildChordPiece rfc.msA.M'.toNodeMap rfc.toSetup.fa.1 rfc.toSetup.Ωc tr.1 tr.2)
    (hS1_c :
      let tr := tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.aS))
                  (lcIsNodeFn rfc.msR.M'.toNodeMap idx.S.graph.n)
                  (lcEdgeCellFn (liftRectCells sc.ext.rc rc.prep.rect) idx.S.graph.m) rf.chordR
      sp.S1 = lcBuildChordPiece rfc.msR.M'.toNodeMap rfc.toSetup.fr.1 rfc.toSetup.Λ tr.1 tr.2)
    (hS2_c :
      let tr := tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.bS)).reverse
                  (lcIsNodeFn rfc.msR.M'.toNodeMap idx.S.graph.n)
                  (lcEdgeCellFn (liftRectCells sc.ext.rc rc.prep.rect) idx.S.graph.m) rf.chordR
      sp.S2 = lcBuildChordPiece rfc.msR.M'.toNodeMap rfc.toSetup.fr.1 rfc.toSetup.Λ tr.1 tr.2)
    (hW1_m : sp.W1.Matches ch.W1) (hS1_m : sp.S1.Matches ch.S1)
    (hW2_m : sp.W2.Matches ch.W2) (hS2_m : sp.S2.Matches ch.S2)
    (ψ0 : NodeMapIso ch.W1.piece sp.W1.piece)
    (hψ0 : (ψ0.e (rfc.msA.M'.toMap.splitBdryFlag ch.W1.hM.1 ch.W1.hχ ch.W1.C ch.W1.isCycle ch.W1.side)).1 = sp.W1.bdry)
    (ψ1 : NodeMapIso ch.S1.piece sp.S1.piece)
    (hψ1 : (ψ1.e (rfc.msR.M'.toMap.splitBdryFlag ch.S1.hM.1 ch.S1.hχ ch.S1.C ch.S1.isCycle ch.S1.side)).1 = sp.S1.bdry)
    (ψ2 : NodeMapIso ch.W2.piece sp.W2.piece)
    (hψ2 : (ψ2.e (rfc.msA.M'.toMap.splitBdryFlag ch.W2.hM.1 ch.W2.hχ ch.W2.C ch.W2.isCycle ch.W2.side)).1 = sp.W2.bdry)
    (ψ3 : NodeMapIso ch.S2.piece sp.S2.piece)
    (hψ3 : (ψ3.e (rfc.msR.M'.toMap.splitBdryFlag ch.S2.hM.1 ch.S2.hχ ch.S2.C ch.S2.isCycle ch.S2.side)).1 = sp.S2.bdry)
    (hRing4 :
      let rIn : CrossRing4ListsInput :=
        ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
          sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩
      (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S_sz ∧
      (∀ c ∈ lcCrossRing4Corners rIn, c < idx.S.graph.n) ∧
      (∀ u ∈ (lcCrossRing4Edges rIn).flatten, u < idx.S.graph.n)) :
    let G := idx.S.graph
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let Ci := idx.C ⟨cr.g + 1 + ex, by dsimp only [ex]; wr_omega⟩
    let rMask := markListMask G.n Ci.verts
    let omMask := markListMask G.n cr.Ω_g
    let jA := rc2.selAll.getD aS 0; let jB := rc2.selAll.getD bS 0
    let radXa := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
    let radYa := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
    let radXb := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
    let radYb := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
    let axA := lastIdxInMask rMask radXa.verts; let ayA := lastIdxInMask rMask radYa.verts
    let axB := lastIdxInMask rMask radXb.verts; let ayB := lastIdxInMask rMask radYb.verts
    let fXA := bandCutDet radXa omMask; let fYA := bandCutDet radYa omMask
    let fXB := bandCutDet radXb omMask; let fYB := bandCutDet radYb omMask
    let uA := radXa.verts.getD axA 0; let vA := radYa.verts.getD ayA 0
    let uB := radXb.verts.getD axB 0; let vB := radYb.verts.getD ayB 0
    let arcG := lcCycleArcAvoiding Ci uB vA [uA, vB]
    let arcW := lcCycleArcAvoiding Ci vB uA [uB, vA]
    let pathW1 := lcChordPathDet radYa ayA fYA arcG radXb axB fXB
    let pathW2 := lcChordPathDet radXa axA fXA arcW radYb ayB fYB
    let railA := rc2.rails_S.getD aS ⟨[], []⟩; let railB := rc2.rails_S.getD bS ⟨[], []⟩
    let inA := lcNodeMaskDet rf.M_A G.n; let ecA := lcEdgeCellTabDet cr.outerCells G.m
    let chA := lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length
    let inR := lcNodeMaskDet rf.M_R G.n; let ecR := lcEdgeCellTabDet rc2.rectCells G.m
    let chR := lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length
    let trW1 := tracePathDet pathW1 (fun v => decide (inA.getD v 0 ≠ 0)) (fun e => ecA.getD e 0) (chordLookup10 chA)
    let trS1 := tracePathDet railA (fun v => decide (inR.getD v 0 ≠ 0)) (fun e => ecR.getD e 0) (chordLookup10 chR)
    let trW2 := tracePathDet pathW2 (fun v => decide (inA.getD v 0 ≠ 0)) (fun e => ecA.getD e 0) (chordLookup10 chA)
    let trS2 := tracePathDet railB.reverse (fun v => decide (inR.getD v 0 ≠ 0)) (fun e => ecR.getD e 0) (chordLookup10 chR)
    axA ≤ fXA ∧ fXA < radXa.verts.length ∧ fXA ≤ radXa.edges.length ∧
    ayA ≤ fYA ∧ fYA < radYa.verts.length ∧ fYA ≤ radYa.edges.length ∧
    axB ≤ fXB ∧ fXB < radXb.verts.length ∧ fXB ≤ radXb.edges.length ∧
    ayB ≤ fYB ∧ fYB < radYb.verts.length ∧ fYB ≤ radYb.edges.length ∧
    uA ∈ Ci.verts ∧ vA ∈ Ci.verts ∧ uB ∈ Ci.verts ∧ vB ∈ Ci.verts ∧
    pathW1.verts.length ≤ 4 * S_sz ∧ pathW1.edges.length ≤ 4 * S_sz ∧
    pathW2.verts.length ≤ 4 * S_sz ∧ pathW2.edges.length ≤ 4 * S_sz ∧
    (∀ e ∈ pathW1.edges, e < G.m ∧ 10 * ecA.getD e 0 + 10 ≤ chA.length) ∧
    (∀ e ∈ railA.edges, e < G.m ∧ 10 * ecR.getD e 0 + 10 ≤ chR.length) ∧
    (∀ e ∈ pathW2.edges, e < G.m ∧ 10 * ecA.getD e 0 + 10 ≤ chA.length) ∧
    (∀ e ∈ railB.reverse.edges, e < G.m ∧ 10 * ecR.getD e 0 + 10 ≤ chR.length) ∧
    sp.W1 = lcBuildChordPiece rf.M_A sp.fa sp.Ωc trW1.1 trW1.2 ∧
    sp.S1 = lcBuildChordPiece rf.M_R rc2.f_rect sp.Λ trS1.1 trS1.2 ∧
    sp.W2 = lcBuildChordPiece rf.M_A sp.fa sp.Ωc trW2.1 trW2.2 ∧
    sp.S2 = lcBuildChordPiece rf.M_R rc2.f_rect sp.Λ trS2.1 trS2.2 ∧
    rf.M_A.toMap.IsCycle (lcChordCycleDet rf.M_A ⟨sp.fa, hfa_lt⟩ sp.Ωc.length sp.W1.i1 sp.W1.i2 sp.W1.Φ).1 ∧
    rf.M_R.toMap.IsCycle (lcChordCycleDet rf.M_R ⟨rc2.f_rect, hfr_lt⟩ sp.Λ.length sp.S1.i1 sp.S1.i2 sp.S1.Φ).1 ∧
    rf.M_A.toMap.IsCycle (lcChordCycleDet rf.M_A ⟨sp.fa, hfa_lt⟩ sp.Ωc.length sp.W2.i1 sp.W2.i2 sp.W2.Φ).1 ∧
    rf.M_R.toMap.IsCycle (lcChordCycleDet rf.M_R ⟨rc2.f_rect, hfr_lt⟩ sp.Λ.length sp.S2.i1 sp.S2.i2 sp.S2.Φ).1 ∧
    0 < sp.Ωc.length ∧ 0 < sp.Λ.length ∧
    sp.W1.i1 < sp.Ωc.length ∧ sp.W1.i2 < sp.Ωc.length ∧
    sp.S1.i1 < sp.Λ.length ∧ sp.S1.i2 < sp.Λ.length ∧
    sp.W2.i1 < sp.Ωc.length ∧ sp.W2.i2 < sp.Ωc.length ∧
    sp.S2.i1 < sp.Λ.length ∧ sp.S2.i2 < sp.Λ.length ∧
    (∀ z ∈ sp.W1.Φ, z < rf.M_A.F) ∧ (∀ z ∈ sp.S1.Φ, z < rf.M_R.F) ∧
    (∀ z ∈ sp.W2.Φ, z < rf.M_A.F) ∧ (∀ z ∈ sp.S2.Φ, z < rf.M_R.F) ∧
    sp.W1.bdry < sp.W1.piece.F ∧ sp.W1.piece.F ≤ rf.M_A.F ∧
    sp.S1.bdry < sp.S1.piece.F ∧ sp.S1.piece.F ≤ rf.M_R.F ∧
    sp.W2.bdry < sp.W2.piece.F ∧ sp.W2.piece.F ≤ rf.M_A.F ∧
    sp.S2.bdry < sp.S2.piece.F ∧ sp.S2.piece.F ≤ rf.M_R.F ∧
    sp.W1.otn.length = rf.M_A.F ∧ (∀ z ∈ sp.W1.otn, z < sp.W1.piece.F) ∧ sp.W1.side.length = rf.M_A.F ∧
    sp.S1.otn.length = rf.M_R.F ∧ (∀ z ∈ sp.S1.otn, z < sp.S1.piece.F) ∧ sp.S1.side.length = rf.M_R.F ∧
    sp.W2.otn.length = rf.M_A.F ∧ (∀ z ∈ sp.W2.otn, z < sp.W2.piece.F) ∧ sp.W2.side.length = rf.M_A.F ∧
    sp.S2.otn.length = rf.M_R.F ∧ (∀ z ∈ sp.S2.otn, z < sp.S2.piece.F) ∧ sp.S2.side.length = rf.M_R.F ∧
    2 ≤ sp.W1.nds.length ∧ 2 ≤ sp.S1.nds.length ∧ 2 ≤ sp.W2.nds.length ∧ 2 ≤ sp.S2.nds.length ∧
    sp.W2.nds.getD 0 0 ∈ sp.Xb ∧ sp.S1.nds.getD 0 0 ∈ sp.Xb ∧
    sp.W1.nds.getLastD 0 ∈ sp.Xb ∧ sp.S2.nds.getLastD 0 ∈ sp.Xb ∧
    sp.W1.nds.getD 0 0 ∈ sp.Yb ∧ sp.S1.nds.getLastD 0 ∈ sp.Yb ∧
    sp.W2.nds.getLastD 0 ∈ sp.Yb ∧ sp.S2.nds.getD 0 0 ∈ sp.Yb ∧
    (let rIn : CrossRing4ListsInput :=
       ⟨rc2.xR, rc2.y1, rc2.x1, rc2.yR, sp.Xb, sp.Yb, sp.inG1, sp.inG2, rc2.inR, rc2.inL,
         sp.W1.nds, sp.S1.nds, sp.W2.nds, sp.S2.nds, 20 * S_sz⟩
     (lcCrossRing4Edges rIn).flatten.length ≤ 20 * S_sz ∧
     (∀ c ∈ lcCrossRing4Corners rIn, c < G.n) ∧
     (∀ u ∈ (lcCrossRing4Edges rIn).flatten, u < G.n)) := by
  dsimp only
  let su := rfc.toSetup
  have hCA := letterAnnulus_cells sc.ext.rc rfc.msA
  have hCR := letterRect_cells sc.ext.rc rc.prep.rect rfc.msR
  have hW1p := su.pathW1_props; have hW2p := su.pathW2_props
  have hS1p := su.rail_props su.aS su.aS_inner.1 su.aS_inner.2
  have hS2p := su.rail_props su.bS su.bS_inner.1 su.bS_inner.2
  have hpW1 := lcRun_chord_piece_props ch.W1 hW1_c hW1_m ψ0 hψ0
  have hpS1 := lcRun_chord_piece_props ch.S1 hS1_c hS1_m ψ1 hψ1
  have hpW2 := lcRun_chord_piece_props ch.W2 hW2_c hW2_m ψ2 hψ2
  have hpS2 := lcRun_chord_piece_props ch.S2 hS2_c hS2_m ψ3 hψ3
  have haS_eq : 2 + (3 * idx.n + 2) = su.aS.1 := by simp [LetterCrossSetup.aS, letterRailA, letterEx]
  have hbS_eq : 8 * idx.n - 3 - (3 * idx.n + 2) = su.bS.1 := by simp [LetterCrossSetup.bS, letterRailB, letterEx]
  have hCi : idx.C ⟨cr.g + 1 + (3 * idx.n + 2), by wr_omega⟩ = idx.C (su.ring (letterEx idx.n)) :=
    hring_eq (letterEx idx.n) (by wr_omega)
  have hradXa : (if h : rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) = su.radX su.aS := by
    simpa [haS_eq] using hradX_eq su.aS
  have hradYa : (if h : idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨idx.r + rc2.selAll.getD (2 + (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) = su.radY su.aS := by
    simpa [haS_eq] using hradY_eq su.aS
  have hradXb : (if h : rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) = su.radX su.bS := by
    simpa [hbS_eq] using hradX_eq su.bS
  have hradYb : (if h : idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.K then
      idx.P ⟨idx.r + rc2.selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0, h⟩ else ⟨[], []⟩) = su.radY su.bS := by
    simpa [hbS_eq] using hradY_eq su.bS
  have hrailA_eq : rc2.rails_S.getD (2 + (3 * idx.n + 2)) ⟨[], []⟩ =
      sc.ext.rc.emb.pushPath (sc.ext.st.rails su.aS) := by rw [haS_eq]; exact hrails_S su.aS
  have hrailB_eq : rc2.rails_S.getD (8 * idx.n - 3 - (3 * idx.n + 2)) ⟨[], []⟩ =
      sc.ext.rc.emb.pushPath (sc.ext.st.rails su.bS) := by rw [hbS_eq]; exact hrails_S su.bS
  have haG_ex : lcCycleArcAvoiding (idx.C (su.ring (letterEx idx.n)))
      ((su.radX su.bS).verts.getD (su.cyc.ax (letterEx idx.n) su.bS) 0)
      ((su.radY su.aS).verts.getD (su.cyc.ay (letterEx idx.n) su.aS) 0)
      [(su.radX su.aS).verts.getD (su.cyc.ax (letterEx idx.n) su.aS) 0,
       (su.radY su.bS).verts.getD (su.cyc.ay (letterEx idx.n) su.bS) 0] =
      su.cyc.arcG (letterEx idx.n) := su.cyc.arcG_eq (letterEx idx.n)
  have haW_ex : lcCycleArcAvoiding (idx.C (su.ring (letterEx idx.n)))
      ((su.radY su.bS).verts.getD (su.cyc.ay (letterEx idx.n) su.bS) 0)
      ((su.radX su.aS).verts.getD (su.cyc.ax (letterEx idx.n) su.aS) 0)
      [(su.radX su.bS).verts.getD (su.cyc.ax (letterEx idx.n) su.bS) 0,
       (su.radY su.aS).verts.getD (su.cyc.ay (letterEx idx.n) su.aS) 0] =
      su.cyc.arcW (letterEx idx.n) := su.cyc.arcW_eq (letterEx idx.n)
  rw [hradXa, hradYa, hradXb, hradYb, hCi,
    hax_eq (letterEx idx.n) su.aS, hay_eq (letterEx idx.n) su.aS,
    hax_eq (letterEx idx.n) su.bS, hay_eq (letterEx idx.n) su.bS,
    hfX_eq su.aS, hfY_eq su.aS, hfX_eq su.bS, hfY_eq su.bS,
    haG_ex, haW_ex, hrailA_eq, hrailB_eq]
  have hpW1_eq : lcChordPathDet (su.radY su.aS) (su.cyc.ay (letterEx idx.n) su.aS) (su.fY su.aS)
      (su.cyc.arcG (letterEx idx.n)) (su.radX su.bS) (su.cyc.ax (letterEx idx.n) su.bS) (su.fX su.bS) = su.pathW1 := rfl
  have hpW2_eq : lcChordPathDet (su.radX su.aS) (su.cyc.ax (letterEx idx.n) su.aS) (su.fX su.aS)
      (su.cyc.arcW (letterEx idx.n)) (su.radY su.bS) (su.cyc.ay (letterEx idx.n) su.bS) (su.fY su.bS) = su.pathW2 := rfl
  rw [hpW1_eq, hpW2_eq]
  have haxA1 : su.cyc.ax (letterEx idx.n) su.aS < su.fX su.aS := su.ax_lt_fX (letterEx idx.n) su.aS
  have hfXA1 : su.fX su.aS < (su.radX su.aS).verts.length :=
    (letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel su.aS))).1
  have hlXA : (su.radX su.aS).edges.length + 1 = (su.radX su.aS).verts.length :=
    (su.hX_orth (su.ext.sel su.aS)).1.1.2.2.1
  have hayA1 : su.cyc.ay (letterEx idx.n) su.aS < su.fY su.aS := su.ay_lt_fY (letterEx idx.n) su.aS
  have hfYA1 : su.fY su.aS < (su.radY su.aS).verts.length :=
    (letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel su.aS))).1
  have hlYA : (su.radY su.aS).edges.length + 1 = (su.radY su.aS).verts.length :=
    (su.hY_orth (su.ext.sel su.aS)).1.1.2.2.1
  have haxB1 : su.cyc.ax (letterEx idx.n) su.bS < su.fX su.bS := su.ax_lt_fX (letterEx idx.n) su.bS
  have hfXB1 : su.fX su.bS < (su.radX su.bS).verts.length :=
    (letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel su.bS))).1
  have hlXB : (su.radX su.bS).edges.length + 1 = (su.radX su.bS).verts.length :=
    (su.hX_orth (su.ext.sel su.bS)).1.1.2.2.1
  have hayB1 : su.cyc.ay (letterEx idx.n) su.bS < su.fY su.bS := su.ay_lt_fY (letterEx idx.n) su.bS
  have hfYB1 : su.fY su.bS < (su.radY su.bS).verts.length :=
    (letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel su.bS))).1
  have hlYB : (su.radY su.bS).edges.length + 1 = (su.radY su.bS).verts.length :=
    (su.hY_orth (su.ext.sel su.bS)).1.1.2.2.1
  have harcG_le : (su.cyc.arcG (letterEx idx.n)).edges.length ≤ idx.cylEnc.length := by
    have h1 := (su.cyc.harcG (letterEx idx.n)).1.2.2.1
    have h2 : (su.cyc.arcG (letterEx idx.n)).verts.length ≤ (idx.C (su.ring (letterEx idx.n))).verts.length :=
      lcRun_nodup_subset_length_le (su.cyc.harcG (letterEx idx.n)).1.2.1 (su.cyc.harcG (letterEx idx.n)).2.2.2.2.1
    have h3 := lcRun_ring_verts_le_cylEnc idx (su.ring (letterEx idx.n)); wr_omega
  have harcW_le : (su.cyc.arcW (letterEx idx.n)).edges.length ≤ idx.cylEnc.length := by
    have h1 := (su.cyc.harcW (letterEx idx.n)).1.2.2.1
    have h2 : (su.cyc.arcW (letterEx idx.n)).verts.length ≤ (idx.C (su.ring (letterEx idx.n))).verts.length :=
      lcRun_nodup_subset_length_le (su.cyc.harcW (letterEx idx.n)).1.2.1 (su.cyc.harcW (letterEx idx.n)).2.2.2.2.1
    have h3 := lcRun_ring_verts_le_cylEnc idx (su.ring (letterEx idx.n)); wr_omega
  have hrXAl : (su.radX su.aS).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
  have hrYAl : (su.radY su.aS).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
  have hrXBl : (su.radX su.bS).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
  have hrYBl : (su.radY su.bS).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
  dsimp only [su] at hpW1_eq hpW2_eq haxA1 hfXA1 hlXA hayA1 hfYA1 hlYA haxB1 hfXB1 hlXB hayB1 hfYB1 hlYB harcG_le harcW_le hrXAl hrYAl hrXBl hrYBl ⊢
  have hpW1_v : rfc.toSetup.pathW1.verts.length ≤ 4 * S_sz := by
    rw [← hpW1_eq, lcChordPathDet_verts_length (rfc.toSetup.cyc.harcG (letterEx idx.n)).1.2.2.1]; wr_omega
  have hpW1_e : rfc.toSetup.pathW1.edges.length ≤ 4 * S_sz := by
    rw [← hpW1_eq, lcChordPathDet_edges_length]; wr_omega
  have hpW2_v : rfc.toSetup.pathW2.verts.length ≤ 4 * S_sz := by
    rw [← hpW2_eq, lcChordPathDet_verts_length (rfc.toSetup.cyc.harcW (letterEx idx.n)).1.2.2.1]; wr_omega
  have hpW2_e : rfc.toSetup.pathW2.edges.length ≤ 4 * S_sz := by
    rw [← hpW2_eq, lcChordPathDet_edges_length]; wr_omega
  have hA_eb : ∀ e, (∃ c ∈ sc.ext.rc.outerCells, e ∈ c.edges) →
      e < idx.S.graph.m ∧ 10 * (lcEdgeCellTabDet cr.outerCells idx.S.graph.m).getD e 0 + 10 ≤
        (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length).length := by
    intro e ⟨c, hc, he⟩
    have hpos : 0 < cr.outerCells.length := by
      rw [houterCells_eq]; cases h : sc.ext.rc.outerCells with | nil => simp [h] at hc | cons _ _ => simp
    exact ⟨(hCA.1 c hc e he).1,
      by rw [lcRefineChordTabDet_length]; have := lcRun_edgeCellTab_lt cr.outerCells idx.S.graph.m e hpos; wr_omega⟩
  have hR_eb : ∀ e, (∃ c ∈ liftRectCells sc.ext.rc rc.prep.rect, e ∈ c.edges) →
      e < idx.S.graph.m ∧ 10 * (lcEdgeCellTabDet rc2.rectCells idx.S.graph.m).getD e 0 + 10 ≤
        (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length).length := by
    intro e ⟨c, hc, he⟩
    have hpos : 0 < rc2.rectCells.length := by
      rw [hrectCells_eq]; cases h : liftRectCells sc.ext.rc rc.prep.rect with | nil => simp [h] at hc | cons _ _ => simp
    exact ⟨(hCR.1 c hc e he).1,
      by rw [lcRefineChordTabDet_length]; have := lcRun_edgeCellTab_lt rc2.rectCells idx.S.graph.m e hpos; wr_omega⟩
  have hcyc_tr : ∀ {M₁ M₂ : NodeMap} (hM : M₁ = M₂) {f1 f2 : ℕ} (hf : f1 = f2)
      (h1 : f1 < M₁.F) (h2 : f2 < M₂.F) (L i1 i2 : ℕ) (Φ : List ℕ),
      M₁.toMap.IsCycle (lcChordCycleDet M₁ ⟨f1, h1⟩ L i1 i2 Φ).1 →
      M₂.toMap.IsCycle (lcChordCycleDet M₂ ⟨f2, h2⟩ L i1 i2 Φ).1 := by
    intro M₁ M₂ hM f1 f2 hf; subst hM; subst hf; intros; assumption
  have hget0 : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (c : LetterChord M f Ω),
      c.nds.getD 0 0 = c.nds[0]'(by have := c.hlen; wr_omega) := fun c =>
    List.getD_eq_getElem _ _ (by have := c.hlen; wr_omega)
  have hgetL : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (c : LetterChord M f Ω),
      c.nds.getLastD 0 = c.nds[c.Φ.length]'(by have := c.hlen; wr_omega) := fun c => by
    have hlt : c.Φ.length < c.nds.length := by have := c.hlen; wr_omega
    have hsub : c.nds.length - 1 = c.Φ.length := by have := c.hlen; wr_omega
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hsub,
      List.getElem?_eq_getElem hlt, Option.getD_some]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by rw [List.getD_eq_getElem (rfc.toSetup.radX rfc.toSetup.aS).verts 0 (by wr_omega)]; exact su.cyc.hax_C (letterEx idx.n) su.aS,
    by rw [List.getD_eq_getElem (rfc.toSetup.radY rfc.toSetup.aS).verts 0 (by wr_omega)]; exact su.cyc.hay_C (letterEx idx.n) su.aS,
    by rw [List.getD_eq_getElem (rfc.toSetup.radX rfc.toSetup.bS).verts 0 (by wr_omega)]; exact su.cyc.hax_C (letterEx idx.n) su.bS,
    by rw [List.getD_eq_getElem (rfc.toSetup.radY rfc.toSetup.bS).verts 0 (by wr_omega)]; exact su.cyc.hay_C (letterEx idx.n) su.bS,
    hpW1_v, hpW1_e, hpW2_v, hpW2_e,
    fun e he => hA_eb e (hCA.2.2.2.2 e (hW1p.2.2.2.2.2.1 e he)),
    fun e he => hR_eb e (hCR.2.2.2.2 e (hS1p.2.2.2.2.1 e he)),
    fun e he => hA_eb e (hCA.2.2.2.2 e (hW2p.2.2.2.2.2.1 e he)),
    fun e he => hR_eb e (hCR.2.2.2.2 e (hS2p.2.2.2.2.1 e (List.mem_reverse.mp he))),
    by rw [htr_W1, hW1_c, hM_A, hfa_eq, hΩc_eq, houterCells_eq],
    by rw [htr_S1, hS1_c, hM_R, hfr_eq, hΛ_eq, hrectCells_eq],
    by rw [htr_W2, hW2_c, hM_A, hfa_eq, hΩc_eq, houterCells_eq],
    by rw [htr_S2, hS2_c, hM_R, hfr_eq, hΛ_eq, hrectCells_eq],
    by rw [hΩc_eq]; exact hcyc_tr hM_A.symm hfa_eq.symm su.fa.2 _ _ _ _ _ hpW1.1,
    by rw [hΛ_eq]; exact hcyc_tr hM_R.symm hfr_eq.symm su.fr.2 _ _ _ _ _ hpS1.1,
    by rw [hΩc_eq]; exact hcyc_tr hM_A.symm hfa_eq.symm su.fa.2 _ _ _ _ _ hpW2.1,
    by rw [hΛ_eq]; exact hcyc_tr hM_R.symm hfr_eq.symm su.fr.2 _ _ _ _ _ hpS2.1,
    hΩc_eq ▸ hpW1.2.1, hΛ_eq ▸ hpS1.2.1,
    hΩc_eq ▸ hpW1.2.2.1, hΩc_eq ▸ hpW1.2.2.2.1,
    hΛ_eq ▸ hpS1.2.2.1, hΛ_eq ▸ hpS1.2.2.2.1,
    hΩc_eq ▸ hpW2.2.2.1, hΩc_eq ▸ hpW2.2.2.2.1,
    hΛ_eq ▸ hpS2.2.2.1, hΛ_eq ▸ hpS2.2.2.2.1,
    by rw [hM_A]; exact hpW1.2.2.2.2.1, by rw [hM_R]; exact hpS1.2.2.2.2.1,
    by rw [hM_A]; exact hpW2.2.2.2.2.1, by rw [hM_R]; exact hpS2.2.2.2.2.1,
    hpW1.2.2.2.2.2.1, by rw [hM_A]; exact hpW1.2.2.2.2.2.2.1,
    hpS1.2.2.2.2.2.1, by rw [hM_R]; exact hpS1.2.2.2.2.2.2.1,
    hpW2.2.2.2.2.2.1, by rw [hM_A]; exact hpW2.2.2.2.2.2.2.1,
    hpS2.2.2.2.2.2.1, by rw [hM_R]; exact hpS2.2.2.2.2.2.2.1,
    by rw [hM_A]; exact hpW1.2.2.2.2.2.2.2.1, hpW1.2.2.2.2.2.2.2.2.1,
    by rw [hM_A]; exact hpW1.2.2.2.2.2.2.2.2.2.1,
    by rw [hM_R]; exact hpS1.2.2.2.2.2.2.2.1, hpS1.2.2.2.2.2.2.2.2.1,
    by rw [hM_R]; exact hpS1.2.2.2.2.2.2.2.2.2.1,
    by rw [hM_A]; exact hpW2.2.2.2.2.2.2.2.1, hpW2.2.2.2.2.2.2.2.2.1,
    by rw [hM_A]; exact hpW2.2.2.2.2.2.2.2.2.2.1,
    by rw [hM_R]; exact hpS2.2.2.2.2.2.2.2.1, hpS2.2.2.2.2.2.2.2.2.1,
    by rw [hM_R]; exact hpS2.2.2.2.2.2.2.2.2.2.1,
    hpW1.2.2.2.2.2.2.2.2.2.2, hpS1.2.2.2.2.2.2.2.2.2.2,
    hpW2.2.2.2.2.2.2.2.2.2.2, hpS2.2.2.2.2.2.2.2.2.2.2,
    by rw [hW2_m.2.1, hXb_eq, hget0 ch.W2, ch.W2.hfirst]
       have hmem := su.mem_Xb_of_inX (su.wX_inX su.aS_inner)
       simpa [ch.W2_i₁, List.getElem_idxOf] using hmem,
    by rw [hS1_m.2.1, hXb_eq, hget0 ch.S1, ch.S1.hfirst]
       have hmem := su.mem_Xb_of_inX (su.cX_inX su.aS_inner)
       simpa [ch.S1_i₁, List.getElem_idxOf] using hmem,
    by rw [hW1_m.2.1, hXb_eq, hgetL ch.W1, ch.W1.hlast]
       have hmem := su.mem_Xb_of_inX (su.wX_inX su.bS_inner)
       simpa [ch.W1_i₂, List.getElem_idxOf] using hmem,
    by rw [hS2_m.2.1, hXb_eq, hgetL ch.S2, ch.S2.hlast]
       have hmem := su.mem_Xb_of_inX (su.cX_inX su.bS_inner)
       simpa [ch.S2_i₂, List.getElem_idxOf] using hmem,
    by rw [hW1_m.2.1, hYb_eq, hget0 ch.W1, ch.W1.hfirst]
       have hmem := su.mem_Yb_of_inY (su.wY_inY su.aS_inner)
       simpa [ch.W1_i₁, List.getElem_idxOf] using hmem,
    by rw [hS1_m.2.1, hYb_eq, hgetL ch.S1, ch.S1.hlast]
       have hmem := su.mem_Yb_of_inY (su.cY_inY su.aS_inner)
       simpa [ch.S1_i₂, List.getElem_idxOf] using hmem,
    by rw [hW2_m.2.1, hYb_eq, hgetL ch.W2, ch.W2.hlast]
       have hmem := su.mem_Yb_of_inY (su.wY_inY su.bS_inner)
       simpa [ch.W2_i₂, List.getElem_idxOf] using hmem,
    by rw [hS2_m.2.1, hYb_eq, hget0 ch.S2, ch.S2.hfirst]
       have hmem := su.mem_Yb_of_inY (su.cY_inY su.bS_inner)
       simpa [ch.S2_i₁, List.getElem_idxOf] using hmem,
    hRing4⟩

theorem lcRun_level_fvar {idx : Lemma107Idx} {hn10 : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    {cc : LetterCrossCropCert idx hn10 hs hc_room hK} {st : LetterCrossStripOut}
    {sc : LetterCrossStripCert idx hn10 hs hc_room hK cc st}
    {rc : LetterCrossRectCert idx hn10 hs hc_room hK cc st sc}
    {rfc : LetterCrossRefineCert idx hn10 hs hc_room hK cc st sc rc}
    {ch : rfc.toSetup.Chords}
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (sp : LetterCrossSphereDet) (hsHost : LetterCrossHostDet) (chTab : List ℕ) (S_sz : ℕ)
    (shC : LetterCrossSphereHostData rfc.toSetup ch sp hsHost)
    (hg_room : cr.g + 3 * idx.n + 3 < idx.s)
    (hS_cyl : idx.cylEnc.length ≤ S_sz)
    (hS_rails : (Transaction.mk rc2.rails_S).encode.length ≤ S_sz)
    (hRailsS : ∀ k < 8 * idx.n,
      let R := rc2.rails_S.getD k ⟨[], []⟩
      R.edges.length + 1 = R.verts.length ∧ R.verts.length ≤ (Transaction.mk rc2.rails_S).encode.length)
    (hradX_eq : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) = rfc.toSetup.radX k)
    (hradY_eq : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) = rfc.toSetup.radY k)
    (hbx_eq : ∀ k : Fin (8 * idx.n), cr.bX0.getD (rc2.selAll.getD k.1 0) 0 = sc.ext.bX0 (sc.ext.sel k))
    (hby_eq : ∀ k : Fin (8 * idx.n), cr.bY0.getD (rc2.selAll.getD k.1 0) 0 = sc.ext.bY0 (sc.ext.sel k))
    (hring_eq : ∀ (i : Fin (3 * idx.n + 3)) (hlt : cr.g + 1 + i.1 < idx.s),
      idx.C ⟨cr.g + 1 + i.1, hlt⟩ = idx.C (rfc.toSetup.ring i))
    (hax_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (rfc.toSetup.ring i)).verts) (rfc.toSetup.radX k).verts =
        rfc.toSetup.cyc.ax i k)
    (hay_eq : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (rfc.toSetup.ring i)).verts) (rfc.toSetup.radY k).verts =
        rfc.toSetup.cyc.ay i k)
    (hD_eq :
      let G := idx.S.graph
      let radX (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
      let radY (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
      let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0; let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
      let ringAt (i : ℕ) : Cycle := if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
      let ax (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radX k).verts
      let ay (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radY k).verts
      let mkArcs (i : ℕ) : Path × Path :=
        let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt i
        let uA := (radX rA).verts.getD (ax i rA) 0; let vA := (radY rA).verts.getD (ay i rA) 0
        let uB := (radX rB).verts.getD (ax i rB) 0; let vB := (radY rB).verts.getD (ay i rB) 0
        (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
      sp.D = (List.range (3 * idx.n + 2)).map fun i =>
        let rA := 2 + i; let rB := 8 * idx.n - 3 - i
        let midA := lcMidPath (radX rA) (ax i rA) (bx rA) (rc2.rails_S.getD rA ⟨[], []⟩) (radY rA) (ay i rA) (by_ rA)
        let midB := lcMidPath (radX rB) (ax i rB) (bx rB) (rc2.rails_S.getD rB ⟨[], []⟩) (radY rB) (ay i rB) (by_ rB)
        gluePathsToCycle [midA, (mkArcs i).1.reverse, midB, (mkArcs i).2])
    (hΓ_eq : sp.Γ = sp.D.map fun D => traceCycleDet D (lcIsNodeFn sp.A_sph idx.S.graph.n)
      (lcEdgeCellFn sp.sphCells idx.S.graph.m) sp.sphChord)
    (hchTab_len : chTab.length = 10 * sp.sphCells.length)
    (hchTab_lookup : ∀ k < sp.sphCells.length, ∀ a ∈ (sp.sphCells.getD k emptyCell).ports,
      ∀ b ∈ (sp.sphCells.getD k emptyCell).ports, a ≠ b →
      chordLookup10 chTab k a b = sp.sphChord k a b)
    (i : ℕ) (hi : i < 3 * idx.n + 2) :
    let hRing_lt : cr.g + 1 + i < idx.s := by wr_omega
    let G := idx.S.graph
    let rA := 2 + i; let rB := 8 * idx.n - 3 - i
    let Ci := idx.C ⟨cr.g + 1 + i, hRing_lt⟩
    let rMask := markListMask G.n Ci.verts
    let jA := rc2.selAll.getD rA 0; let jB := rc2.selAll.getD rB 0
    let radXA := if h : jA < idx.K then idx.P ⟨jA, h⟩ else ⟨[], []⟩
    let radYA := if h : idx.r + jA < idx.K then idx.P ⟨idx.r + jA, h⟩ else ⟨[], []⟩
    let radXB := if h : jB < idx.K then idx.P ⟨jB, h⟩ else ⟨[], []⟩
    let radYB := if h : idx.r + jB < idx.K then idx.P ⟨idx.r + jB, h⟩ else ⟨[], []⟩
    let axA := lastIdxInMask rMask radXA.verts; let ayA := lastIdxInMask rMask radYA.verts
    let axB := lastIdxInMask rMask radXB.verts; let ayB := lastIdxInMask rMask radYB.verts
    let bxA := cr.bX0.getD jA 0; let byA := cr.bY0.getD jA 0
    let bxB := cr.bX0.getD jB 0; let byB := cr.bY0.getD jB 0
    (axA ≤ bxA ∧ bxA < radXA.verts.length ∧ bxA ≤ radXA.edges.length ∧
     ayA ≤ byA ∧ byA < radYA.verts.length ∧ byA ≤ radYA.edges.length ∧
     axB ≤ bxB ∧ bxB < radXB.verts.length ∧ bxB ≤ radXB.edges.length ∧
     ayB ≤ byB ∧ byB < radYB.verts.length ∧ byB ≤ radYB.edges.length ∧
     radXA.verts.getD axA 0 ∈ Ci.verts ∧ radYA.verts.getD ayA 0 ∈ Ci.verts ∧
     radXB.verts.getD axB 0 ∈ Ci.verts ∧ radYB.verts.getD ayB 0 ∈ Ci.verts ∧
     (let railA := rc2.rails_S.getD rA ⟨[], []⟩; let railB := rc2.rails_S.getD rB ⟨[], []⟩
      let arcG := lcCycleArcAvoiding Ci (radXB.verts.getD axB 0) (radYA.verts.getD ayA 0)
        [radXA.verts.getD axA 0, radYB.verts.getD ayB 0]
      let arcW := lcCycleArcAvoiding Ci (radYB.verts.getD ayB 0) (radXA.verts.getD axA 0)
        [radXB.verts.getD axB 0, radYA.verts.getD ayA 0]
      let midA := lcMidPath radXA axA bxA railA radYA ayA byA
      let midB := lcMidPath radXB axB bxB railB radYB ayB byB
      let segs := [midA, arcG.reverse, midB, arcW]
      (∀ P ∈ segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) ∧
      sp.D.getD i ⟨[], []⟩ = gluePathsToCycle segs)) ∧
    (let D := sp.D.getD i ⟨[], []⟩; let Γ := sp.Γ.getD i []
     let isNode := lcNodeMaskDet sp.A_sph G.n; let edgeCell := lcEdgeCellTabDet sp.sphCells G.m
     D.edges.length = D.verts.length ∧ D.verts.length ≤ 10 * S_sz ∧
     (∀ v ∈ D.verts, v < G.n) ∧
     (∀ e ∈ D.edges, e < G.m ∧ 10 * edgeCell.getD e 0 + 10 ≤ chTab.length) ∧
     traceCycleDet D (fun v => decide (isNode.getD v 0 ≠ 0))
       (fun e => edgeCell.getD e 0) (chordLookup10 chTab) = Γ ∧
     (∀ z ∈ Γ, z < sp.A_sph.F) ∧
     (∀ (hfO : sp.fOpen < sp.A_sph.F) (side : List ℕ),
       IsFaceSideArray sp.A_sph.F (mapT0Table sp.A_sph.toMap) (mapT1Table sp.A_sph.toMap)
         (mapT2Table sp.A_sph.toMap) (cycleMarkArray sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ))
         sp.fOpen side →
       side = lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ) ⟨sp.fOpen, hfO⟩)) := by
  wr_set su := rfc.toSetup
  have hlt_ring : cr.g + 1 + i < idx.s := by wr_omega
  let iFin : Fin (3 * idx.n + 3) := ⟨i, by wr_omega⟩
  let iFin2 : Fin (3 * idx.n + 2) := ⟨i, hi⟩
  let rAF : Fin (8 * idx.n) := letterRailA hn10 iFin
  let rBF : Fin (8 * idx.n) := letterRailB hn10 iFin
  have hrAF_val : rAF.1 = 2 + i := rfl
  have hrBF_val : rBF.1 = 8 * idx.n - 3 - i := rfl
  have hCi : idx.C ⟨cr.g + 1 + i, hlt_ring⟩ = idx.C (su.ring iFin) := hring_eq iFin hlt_ring
  have hradXA : (let j := rc2.selAll.getD (2 + i) 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) = su.radX rAF := hradX_eq rAF
  have hradYA : (let j := rc2.selAll.getD (2 + i) 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) = su.radY rAF := hradY_eq rAF
  have hradXB : (let j := rc2.selAll.getD (8 * idx.n - 3 - i) 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) = su.radX rBF := hradX_eq rBF
  have hradYB : (let j := rc2.selAll.getD (8 * idx.n - 3 - i) 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) = su.radY rBF := hradY_eq rBF
  have hbxA : cr.bX0.getD (rc2.selAll.getD (2 + i) 0) 0 = sc.ext.bX0 (sc.ext.sel rAF) := hbx_eq rAF
  have hbyA : cr.bY0.getD (rc2.selAll.getD (2 + i) 0) 0 = sc.ext.bY0 (sc.ext.sel rAF) := hby_eq rAF
  have hbxB : cr.bX0.getD (rc2.selAll.getD (8 * idx.n - 3 - i) 0) 0 = sc.ext.bX0 (sc.ext.sel rBF) := hbx_eq rBF
  have hbyB : cr.bY0.getD (rc2.selAll.getD (8 * idx.n - 3 - i) 0) 0 = sc.ext.bY0 (sc.ext.sel rBF) := hby_eq rBF
  have hlenXA : (su.radX rAF).edges.length + 1 = (su.radX rAF).verts.length := (su.hX_orth (su.ext.sel rAF)).1.1.2.2.1
  have hlenYA : (su.radY rAF).edges.length + 1 = (su.radY rAF).verts.length := (su.hY_orth (su.ext.sel rAF)).1.1.2.2.1
  have hlenXB : (su.radX rBF).edges.length + 1 = (su.radX rBF).verts.length := (su.hX_orth (su.ext.sel rBF)).1.1.2.2.1
  have hlenYB : (su.radY rBF).edges.length + 1 = (su.radY rBF).verts.length := (su.hY_orth (su.ext.sel rBF)).1.1.2.2.1
  have haxA_b : su.cyc.ax iFin rAF ≤ sc.ext.bX0 (sc.ext.sel rAF) := Nat.le_of_lt (su.cyc.hax iFin rAF)
  have hbxA_lt : sc.ext.bX0 (sc.ext.sel rAF) + 1 < (su.radX rAF).verts.length := sc.ext.hbX0 (sc.ext.sel rAF)
  have hayA_b : su.cyc.ay iFin rAF ≤ sc.ext.bY0 (sc.ext.sel rAF) := Nat.le_of_lt (su.cyc.hay iFin rAF)
  have hbyA_lt : sc.ext.bY0 (sc.ext.sel rAF) + 1 < (su.radY rAF).verts.length := sc.ext.hbY0 (sc.ext.sel rAF)
  have haxB_b : su.cyc.ax iFin rBF ≤ sc.ext.bX0 (sc.ext.sel rBF) := Nat.le_of_lt (su.cyc.hax iFin rBF)
  have hbxB_lt : sc.ext.bX0 (sc.ext.sel rBF) + 1 < (su.radX rBF).verts.length := sc.ext.hbX0 (sc.ext.sel rBF)
  have hayB_b : su.cyc.ay iFin rBF ≤ sc.ext.bY0 (sc.ext.sel rBF) := Nat.le_of_lt (su.cyc.hay iFin rBF)
  have hbyB_lt : sc.ext.bY0 (sc.ext.sel rBF) + 1 < (su.radY rBF).verts.length := sc.ext.hbY0 (sc.ext.sel rBF)
  have hrailA_len := (hRailsS (2 + i) (hrAF_val ▸ rAF.2)).1
  have hrailB_len := (hRailsS (8 * idx.n - 3 - i) (hrBF_val ▸ rBF.2)).1
  have haG_i : lcCycleArcAvoiding (idx.C (su.ring iFin))
      ((su.radX rBF).verts.getD (su.cyc.ax iFin rBF) 0)
      ((su.radY rAF).verts.getD (su.cyc.ay iFin rAF) 0)
      [(su.radX rAF).verts.getD (su.cyc.ax iFin rAF) 0,
       (su.radY rBF).verts.getD (su.cyc.ay iFin rBF) 0] = su.cyc.arcG iFin := su.cyc.arcG_eq iFin
  have haW_i : lcCycleArcAvoiding (idx.C (su.ring iFin))
      ((su.radY rBF).verts.getD (su.cyc.ay iFin rBF) 0)
      ((su.radX rAF).verts.getD (su.cyc.ax iFin rAF) 0)
      [(su.radX rBF).verts.getD (su.cyc.ax iFin rBF) 0,
       (su.radY rAF).verts.getD (su.cyc.ay iFin rAF) 0] = su.cyc.arcW iFin := su.cyc.arcW_eq iFin
  have hD_get : sp.D.getD i ⟨[], []⟩ =
      gluePathsToCycle [
        lcMidPath (su.radX rAF) (su.cyc.ax iFin rAF) (sc.ext.bX0 (sc.ext.sel rAF))
          (rc2.rails_S.getD (2 + i) ⟨[], []⟩) (su.radY rAF) (su.cyc.ay iFin rAF) (sc.ext.bY0 (sc.ext.sel rAF)),
        (su.cyc.arcG iFin).reverse,
        lcMidPath (su.radX rBF) (su.cyc.ax iFin rBF) (sc.ext.bX0 (sc.ext.sel rBF))
          (rc2.rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩) (su.radY rBF) (su.cyc.ay iFin rBF) (sc.ext.bY0 (sc.ext.sel rBF)),
        su.cyc.arcW iFin] := by
    rw [hD_eq, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    dsimp only
    rw [dite_eq_left hlt_ring, hCi, hradXA, hradYA, hradXB, hradYB,
      hax_eq iFin rAF, hay_eq iFin rAF, hax_eq iFin rBF, hay_eq iFin rBF,
      hbxA, hbyA, hbxB, hbyB, haG_i, haW_i]
  have hsegs_ok : ∀ P ∈ [
        lcMidPath (su.radX rAF) (su.cyc.ax iFin rAF) (sc.ext.bX0 (sc.ext.sel rAF))
          (rc2.rails_S.getD (2 + i) ⟨[], []⟩) (su.radY rAF) (su.cyc.ay iFin rAF) (sc.ext.bY0 (sc.ext.sel rAF)),
        (su.cyc.arcG iFin).reverse,
        lcMidPath (su.radX rBF) (su.cyc.ax iFin rBF) (sc.ext.bX0 (sc.ext.sel rBF))
          (rc2.rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩) (su.radY rBF) (su.cyc.ay iFin rBF) (sc.ext.bY0 (sc.ext.sel rBF)),
        su.cyc.arcW iFin], 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1 := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact lcRun_midPath_verts_pos _ _ _ _ _ _ _ hrailA_len
    · have h1 := (su.cyc.harcG iFin).1.2.2.1; simp only [Path.reverse, List.length_reverse]; wr_omega
    · exact lcRun_midPath_verts_pos _ _ _ _ _ _ _ hrailB_len
    · have h1 := (su.cyc.harcW iFin).1.2.2.1; wr_omega
  have hD_sph : sp.D.getD i ⟨[], []⟩ = shC.sph.D iFin2 := shC.hD_det iFin2
  have hD_cyc := shC.sph.D_cyc iFin2
  have hD_len_le : (sp.D.getD i ⟨[], []⟩).verts.length ≤ 10 * S_sz := by
    rw [hD_get, (lcRun_gluePathsToCycle_lengths _ hsegs_ok).2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Path.reverse, List.length_reverse]
    have hmA := lcRun_midPath_edges_le (su.radX rAF) (su.cyc.ax iFin rAF) (sc.ext.bX0 (sc.ext.sel rAF))
      (rc2.rails_S.getD (2 + i) ⟨[], []⟩) (su.radY rAF) (su.cyc.ay iFin rAF) (sc.ext.bY0 (sc.ext.sel rAF))
      haxA_b (by wr_omega) hayA_b (by wr_omega)
    have hmB := lcRun_midPath_edges_le (su.radX rBF) (su.cyc.ax iFin rBF) (sc.ext.bX0 (sc.ext.sel rBF))
      (rc2.rails_S.getD (8 * idx.n - 3 - i) ⟨[], []⟩) (su.radY rBF) (su.cyc.ay iFin rBF) (sc.ext.bY0 (sc.ext.sel rBF))
      haxB_b (by wr_omega) hayB_b (by wr_omega)
    have hXAl : (su.radX rAF).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
    have hYAl : (su.radY rAF).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
    have hXBl : (su.radX rBF).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
    have hYBl : (su.radY rBF).verts.length ≤ idx.cylEnc.length := lcRun_ray_verts_le_cylEnc idx _
    have hrAl := (hRailsS (2 + i) (hrAF_val ▸ rAF.2)).2
    have hrBl := (hRailsS (8 * idx.n - 3 - i) (hrBF_val ▸ rBF.2)).2
    have haG_le : (su.cyc.arcG iFin).edges.length ≤ idx.cylEnc.length := by
      have h1 := (su.cyc.harcG iFin).1.2.2.1
      have h2 : (su.cyc.arcG iFin).verts.length ≤ (idx.C (su.ring iFin)).verts.length :=
        lcRun_nodup_subset_length_le (su.cyc.harcG iFin).1.2.1 (su.cyc.harcG iFin).2.2.2.2.1
      have h3 := lcRun_ring_verts_le_cylEnc idx (su.ring iFin); wr_omega
    have haW_le : (su.cyc.arcW iFin).edges.length ≤ idx.cylEnc.length := by
      have h1 := (su.cyc.harcW iFin).1.2.2.1
      have h2 : (su.cyc.arcW iFin).verts.length ≤ (idx.C (su.ring iFin)).verts.length :=
        lcRun_nodup_subset_length_le (su.cyc.harcW iFin).1.2.1 (su.cyc.harcW iFin).2.2.2.2.1
      have h3 := lcRun_ring_verts_le_cylEnc idx (su.ring iFin); wr_omega
    wr_omega
  have hΓ_get : sp.Γ.getD i [] =
      traceCycleDet (sp.D.getD i ⟨[], []⟩) (lcIsNodeFn sp.A_sph idx.S.graph.n)
        (lcEdgeCellFn sp.sphCells idx.S.graph.m) sp.sphChord := by
    rw [hΓ_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, shC.hD_len]; exact hi),
      List.getElem_map, List.getD_eq_getElem _ _ (by rw [shC.hD_len]; exact hi)]
  have hΓ_trace_eq :
      traceCycleDet (sp.D.getD i ⟨[], []⟩)
        (fun v => decide ((lcNodeMaskDet sp.A_sph idx.S.graph.n).getD v 0 ≠ 0))
        (fun e => (lcEdgeCellTabDet sp.sphCells idx.S.graph.m).getD e 0)
        (chordLookup10 chTab) = sp.Γ.getD i [] := by
    rw [hΓ_get, hD_sph]
    have hcongr := lcRun_traceCycleDet_chord_congr shC.sph iFin2
      (ch1 := chordLookup10 chTab) (ch2 := sp.sphChord)
      (fun k a ha b hb hab => by
        have hk' : k.1 < sp.sphCells.length := by rw [shC.hsphCells]; exact k.2
        have ha' : a ∈ (sp.sphCells.getD k.1 emptyCell).ports := by
          rw [shC.hsphCells, List.getD_eq_getElem _ _ k.2]; exact ha
        have hb' : b ∈ (sp.sphCells.getD k.1 emptyCell).ports := by
          rw [shC.hsphCells, List.getD_eq_getElem _ _ k.2]; exact hb
        exact (hchTab_lookup k.1 hk' a ha' b hb' hab).trans (shC.hchord k a b ha hb hab))
      (fun k a ha b hb hab => shC.hchord k a b ha hb hab)
    simpa only [shC.hM, shC.hsphCells] using hcongr
  have hΓ_lt : ∀ z ∈ sp.Γ.getD i [], z < sp.A_sph.F := by
    intro z hz; rw [shC.hΓ iFin2] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; rw [shC.hM]; exact w.2
  have hSphVal : sp.A_sph.IsValid := shC.hM ▸ shC.sph.valid
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [hCi, hradXA, hradYA, hradXB, hradYB,
      hax_eq iFin rAF, hay_eq iFin rAF, hax_eq iFin rBF, hay_eq iFin rBF,
      hbxA, hbyA, hbxB, hbyB, haG_i, haW_i]
    refine ⟨haxA_b, by wr_omega, by wr_omega, hayA_b, by wr_omega, by wr_omega,
      haxB_b, by wr_omega, by wr_omega, hayB_b, by wr_omega, by wr_omega,
      by rw [List.getD_eq_getElem (su.radX rAF).verts 0 (by wr_omega)]; exact su.cyc.hax_C iFin rAF,
      by rw [List.getD_eq_getElem (su.radY rAF).verts 0 (by wr_omega)]; exact su.cyc.hay_C iFin rAF,
      by rw [List.getD_eq_getElem (su.radX rBF).verts 0 (by wr_omega)]; exact su.cyc.hax_C iFin rBF,
      by rw [List.getD_eq_getElem (su.radY rBF).verts 0 (by wr_omega)]; exact su.cyc.hay_C iFin rBF,
      hsegs_ok, hD_get⟩
  · refine ⟨by rw [hD_sph]; exact hD_cyc.2.1, hD_len_le,
      fun v hv => by rw [hD_sph] at hv; exact hD_cyc.2.2.2.2.1 v hv,
      fun e he => by
        rw [hD_sph] at he; refine ⟨lcRun_cycle_edges_lt hD_cyc e he, ?_⟩
        obtain ⟨k, _⟩ := shC.sph.D_cov iFin2 e he
        have hpos : 0 < sp.sphCells.length := by
          rw [shC.hsphCells]; exact Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
        have hlt := lcRun_edgeCellTab_lt sp.sphCells idx.S.graph.m e hpos
        rw [hchTab_len]; wr_omega,
      hΓ_trace_eq, hΓ_lt,
      fun hfO side hside => lcRun_side_eq_of_isFaceSideArray hSphVal _ hfO hside⟩

end

end MinorDecomp
