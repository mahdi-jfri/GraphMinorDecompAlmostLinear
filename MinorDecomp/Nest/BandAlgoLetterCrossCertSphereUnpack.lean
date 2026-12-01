/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import Mathlib.Data.List.GetD

/-!
# Unpacking the Paste, Cell, and Layer Fields of `letterCrossSphereDet`

Exposes the structural equalities relating the paste, kept-cell, and layer fields of
`letterCrossSphereDet idx cr rc2 rf` (`A_sph`, `fOpen`, `fOut`, `sphCells`, `sphFaceAs`,
`sphFaceBs`, `sphChord`, `Γ`, `sideTop`, `onCTop`, `insideV`, `insideE`, `coreE`, `coreVTop`,
`coreETop`) to its front-end fields (`Xb`, `Yb`, `inG1`, `inG2`, `W1`, `S1`, `W2`, `S2`, `D`).
Isolating this unfolding in a small module keeps `letterCrossSphereDet` opaque in downstream
certification files.
-/

namespace MinorDecomp

private noncomputable def lcPastePack (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (Xb Yb inG1 inG2 : List ℕ)
    (W1 S1 W2 S2 : LetterCrossChordDet) :
    NodeMap × ℕ × ℕ × List Cell × List ℕ × List ℕ × (ℕ → ℕ → ℕ → ℕ) :=
  let pwA := Xb.idxOf (W2.nds.getD 0 0); let pcA := Xb.idxOf (S1.nds.getD 0 0)
  let pwB := Xb.idxOf (W1.nds.getLastD 0); let pcB := Xb.idxOf (S2.nds.getLastD 0)
  let qwA := Yb.idxOf (W1.nds.getD 0 0); let qcA := Yb.idxOf (S1.nds.getLastD 0)
  let qwB := Yb.idxOf (W2.nds.getLastD 0); let qcB := Yb.idxOf (S2.nds.getD 0 0)
  let b0p := max pwB pcB; let b1p := min qwA qcA; let b2p := min pwA pcA; let b3p := max qwB qcB
  let inO0 := (lcSlice Yb (b1p + 1) (qwA + 1) ++ W1.nds.tail.dropLast ++ lcSlice Xb pwB b0p).reverse
  let inO1 := (lcSlice Xb (b2p + 1) (pcA + 1) ++ S1.nds.tail.dropLast ++
    (lcSlice Yb (b1p + 1) (qcA + 1)).reverse).reverse
  let inO2 := lcSlice Xb (b2p + 1) (pwA + 1) ++ W2.nds.tail.dropLast ++ lcSlice Yb qwB b3p
  let inO3 := ((lcSlice Xb pcB b0p).reverse ++ S2.nds.tail.dropLast.reverse ++
    lcSlice Yb qcB b3p).reverse
  let B4 := letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR
    (Xb.getD b0p 0) (Yb.getD b1p 0) (Xb.getD b2p 0) (Yb.getD b3p 0)
    inG1 rc2.inL inG2.reverse rc2.inR.reverse inO0 inO1 inO2 inO3
    (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse (lcSlice Yb 1 b1p)
    (lcSlice Xb 1 b2p) (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse
  let g0 := if h : W1.bdry < W1.piece.F then
    (W1.piece.faceStep^[lcFindFaceRot W1.piece ⟨W1.bdry, h⟩ W1.piece.F rc2.xR] ⟨W1.bdry, h⟩).1 else 0
  let g1 := if h : S1.bdry < S1.piece.F then
    (S1.piece.faceStep^[lcFindFaceRot S1.piece ⟨S1.bdry, h⟩ S1.piece.F rc2.y1] ⟨S1.bdry, h⟩).1 else 0
  let g2 := if h : W2.bdry < W2.piece.F then
    (W2.piece.t1 (W2.piece.faceStep^[lcFindFaceRot W2.piece ⟨W2.bdry, h⟩ W2.piece.F rc2.x1] ⟨W2.bdry, h⟩)).1 else 0
  let g3 := if h : S2.bdry < S2.piece.F then
    (S2.piece.t1 (S2.piece.faceStep^[lcFindFaceRot S2.piece ⟨S2.bdry, h⟩ S2.piece.F rc2.yR] ⟨S2.bdry, h⟩)).1 else 0
  let (P1, l1, r1) := lcPasteNDet B4 W1.piece 2 g0
  let (P2, l2, r2) := lcPasteNDet P1 S1.piece (l1 6) g1
  let (P3, l3, r3) := lcPasteNDet P2 W2.piece (l2 (l1 10)) g2
  let (A_sph, l4, r4) := lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3
  let fOpen := l4 (l3 (l2 (l1 0)))
  let fOut := l4 (l3 (l2 (l1 16)))
  let map0 (z : ℕ) : ℕ := l4 (l3 (l2 (r1 (W1.otn.getD z 0))))
  let map1 (z : ℕ) : ℕ := l4 (l3 (r2 (S1.otn.getD z 0)))
  let map2 (z : ℕ) : ℕ := l4 (r3 (W2.otn.getD z 0))
  let map3 (z : ℕ) : ℕ := r4 (S2.otn.getD z 0)
  let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :=
    ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
      let c := cs.getD k emptyCell
      (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))
  let pieceRecs :=
    keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W1.side map0 rf.chordA ++
    keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S1.side map1 rf.chordR ++
    keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W2.side map2 rf.chordA ++
    keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S2.side map3 rf.chordR
  (A_sph, fOpen, fOut, pieceRecs.map fun r => r.1, pieceRecs.map fun r => r.2.1,
   pieceRecs.map fun r => r.2.2.1,
   fun k a b => (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)

private theorem lcPastePack_unpack_of (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet)
    (hpk : (sp.A_sph, sp.fOpen, sp.fOut, sp.sphCells, sp.sphFaceAs, sp.sphFaceBs, sp.sphChord) =
      lcPastePack cr rc2 rf sp.Xb sp.Yb sp.inG1 sp.inG2 sp.W1 sp.S1 sp.W2 sp.S2) :
    let Xb := sp.Xb; let Yb := sp.Yb; let inG1 := sp.inG1; let inG2 := sp.inG2
    let W1 := sp.W1; let S1 := sp.S1; let W2 := sp.W2; let S2 := sp.S2
    let pwA := Xb.idxOf (W2.nds.getD 0 0); let pcA := Xb.idxOf (S1.nds.getD 0 0)
    let pwB := Xb.idxOf (W1.nds.getLastD 0); let pcB := Xb.idxOf (S2.nds.getLastD 0)
    let qwA := Yb.idxOf (W1.nds.getD 0 0); let qcA := Yb.idxOf (S1.nds.getLastD 0)
    let qwB := Yb.idxOf (W2.nds.getLastD 0); let qcB := Yb.idxOf (S2.nds.getD 0 0)
    let b0p := max pwB pcB; let b1p := min qwA qcA; let b2p := min pwA pcA; let b3p := max qwB qcB
    let inO0 := (lcSlice Yb (b1p + 1) (qwA + 1) ++ W1.nds.tail.dropLast ++ lcSlice Xb pwB b0p).reverse
    let inO1 := (lcSlice Xb (b2p + 1) (pcA + 1) ++ S1.nds.tail.dropLast ++
      (lcSlice Yb (b1p + 1) (qcA + 1)).reverse).reverse
    let inO2 := lcSlice Xb (b2p + 1) (pwA + 1) ++ W2.nds.tail.dropLast ++ lcSlice Yb qwB b3p
    let inO3 := ((lcSlice Xb pcB b0p).reverse ++ S2.nds.tail.dropLast.reverse ++
      lcSlice Yb qcB b3p).reverse
    let B4 := letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR
      (Xb.getD b0p 0) (Yb.getD b1p 0) (Xb.getD b2p 0) (Yb.getD b3p 0)
      inG1 rc2.inL inG2.reverse rc2.inR.reverse inO0 inO1 inO2 inO3
      (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse (lcSlice Yb 1 b1p)
      (lcSlice Xb 1 b2p) (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse
    let g0 := if h : W1.bdry < W1.piece.F then
      (W1.piece.faceStep^[lcFindFaceRot W1.piece ⟨W1.bdry, h⟩ W1.piece.F rc2.xR] ⟨W1.bdry, h⟩).1 else 0
    let g1 := if h : S1.bdry < S1.piece.F then
      (S1.piece.faceStep^[lcFindFaceRot S1.piece ⟨S1.bdry, h⟩ S1.piece.F rc2.y1] ⟨S1.bdry, h⟩).1 else 0
    let g2 := if h : W2.bdry < W2.piece.F then
      (W2.piece.t1 (W2.piece.faceStep^[lcFindFaceRot W2.piece ⟨W2.bdry, h⟩ W2.piece.F rc2.x1] ⟨W2.bdry, h⟩)).1 else 0
    let g3 := if h : S2.bdry < S2.piece.F then
      (S2.piece.t1 (S2.piece.faceStep^[lcFindFaceRot S2.piece ⟨S2.bdry, h⟩ S2.piece.F rc2.yR] ⟨S2.bdry, h⟩)).1 else 0
    ∃ (P1 : NodeMap) (l1 r1 : ℕ → ℕ) (P2 : NodeMap) (l2 r2 : ℕ → ℕ)
      (P3 : NodeMap) (l3 r3 : ℕ → ℕ) (A_sph : NodeMap) (l4 r4 : ℕ → ℕ),
      let map0 (z : ℕ) : ℕ := l4 (l3 (l2 (r1 (W1.otn.getD z 0))))
      let map1 (z : ℕ) : ℕ := l4 (l3 (r2 (S1.otn.getD z 0)))
      let map2 (z : ℕ) : ℕ := l4 (r3 (W2.otn.getD z 0))
      let map3 (z : ℕ) : ℕ := r4 (S2.otn.getD z 0)
      let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :=
        ((List.range cs.length).filter fun k =>
          decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
          let c := cs.getD k emptyCell
          (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))
      let pieceRecs :=
        keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W1.side map0 rf.chordA ++
        keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S1.side map1 rf.chordR ++
        keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W2.side map2 rf.chordA ++
        keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S2.side map3 rf.chordR
      lcPasteNDet B4 W1.piece 2 g0 = (P1, l1, r1) ∧
      lcPasteNDet P1 S1.piece (l1 6) g1 = (P2, l2, r2) ∧
      lcPasteNDet P2 W2.piece (l2 (l1 10)) g2 = (P3, l3, r3) ∧
      lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3 = (A_sph, l4, r4) ∧
      sp.A_sph = A_sph ∧
      sp.fOpen = l4 (l3 (l2 (l1 0))) ∧
      sp.fOut = l4 (l3 (l2 (l1 16))) ∧
      sp.sphCells = pieceRecs.map (fun r => r.1) ∧
      sp.sphFaceAs = pieceRecs.map (fun r => r.2.1) ∧
      sp.sphFaceBs = pieceRecs.map (fun r => r.2.2.1) ∧
      sp.sphChord = (fun k a b => (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) := by
  intro Xb Yb inG1 inG2 W1 S1 W2 S2 pwA pcA pwB pcB qwA qcA qwB qcB
    b0p b1p b2p b3p inO0 inO1 inO2 inO3 B4 g0 g1 g2 g3
  have h : ∃ P1 l1 r1 P2 l2 r2 P3 l3 r3 A_sph l4 r4,
      lcPasteNDet B4 W1.piece 2 g0 = (P1, l1, r1) ∧
      lcPasteNDet P1 S1.piece (l1 6) g1 = (P2, l2, r2) ∧
      lcPasteNDet P2 W2.piece (l2 (l1 10)) g2 = (P3, l3, r3) ∧
      lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3 = (A_sph, l4, r4) ∧
      lcPastePack cr rc2 rf Xb Yb inG1 inG2 W1 S1 W2 S2 =
        let map0 (z : ℕ) : ℕ := l4 (l3 (l2 (r1 (W1.otn.getD z 0))))
        let map1 (z : ℕ) : ℕ := l4 (l3 (r2 (S1.otn.getD z 0)))
        let map2 (z : ℕ) : ℕ := l4 (r3 (W2.otn.getD z 0))
        let map3 (z : ℕ) : ℕ := r4 (S2.otn.getD z 0)
        let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :=
          ((List.range cs.length).filter fun k =>
            decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
            let c := cs.getD k emptyCell
            (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))
        let pieceRecs :=
          keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W1.side map0 rf.chordA ++
          keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S1.side map1 rf.chordR ++
          keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W2.side map2 rf.chordA ++
          keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S2.side map3 rf.chordR
        (A_sph, l4 (l3 (l2 (l1 0))), l4 (l3 (l2 (l1 16))),
         pieceRecs.map fun r => r.1, pieceRecs.map fun r => r.2.1, pieceRecs.map fun r => r.2.2.1,
         fun k a b => (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) := by
    dsimp only [lcPastePack]
    rcases h1 : lcPasteNDet B4 W1.piece 2 g0 with ⟨P1, l1, r1⟩
    rcases h2 : lcPasteNDet P1 S1.piece (l1 6) g1 with ⟨P2, l2, r2⟩
    rcases h3 : lcPasteNDet P2 W2.piece (l2 (l1 10)) g2 with ⟨P3, l3, r3⟩
    rcases h4 : lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3 with ⟨A_sph, l4, r4⟩
    exact ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, A_sph, l4, r4,
      rfl, by simp [h2], by simp [h3], by simp [h4], rfl⟩
  obtain ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, A_sph, l4, r4, h1, h2, h3, h4, heq⟩ := h
  have hpk' := hpk.trans heq
  exact ⟨P1, l1, r1, P2, l2, r2, P3, l3, r3, A_sph, l4, r4, h1, h2, h3, h4,
    congrArg Prod.fst hpk', congrArg (fun q => q.2.1) hpk', congrArg (fun q => q.2.2.1) hpk',
    congrArg (fun q => q.2.2.2.1) hpk', congrArg (fun q => q.2.2.2.2.1) hpk',
    congrArg (fun q => q.2.2.2.2.2.1) hpk', congrArg (fun q => q.2.2.2.2.2.2) hpk'⟩

private noncomputable def lcLayerPack (idx : Lemma107Idx) (A_sph : NodeMap) (fOpen : ℕ)
    (sphCells : List Cell) (sphFaceAs : List ℕ) (sphChord : ℕ → ℕ → ℕ → ℕ) (Ds : List Cycle) :
    List (List ℕ) × List ℕ × List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ) ×
      List ℕ × List ℕ :=
  let G := idx.S.graph
  let Γs := Ds.map fun D => traceCycleDet D (lcIsNodeFn A_sph G.n)
    (lcEdgeCellFn sphCells G.m) sphChord
  let mkSide (Γ_raw : List ℕ) : List ℕ :=
    if h : fOpen < A_sph.F then lcSideMaskDet A_sph.toMap (lcFlagsFin A_sph Γ_raw) ⟨fOpen, h⟩ else []
  let sides := Γs.map mkSide
  let insideVs := (List.range (3 * idx.n + 2)).map fun i =>
    bandInsideVertMaskDet G.n A_sph (sides.getD i []) sphCells sphFaceAs (Ds.getD i ⟨[], []⟩)
  let insideEs := (List.range (3 * idx.n + 2)).map fun i =>
    bandInsideEdgeMaskDet G.m (sides.getD i []) sphCells sphFaceAs (Ds.getD i ⟨[], []⟩)
  let coreEs := (List.range (3 * idx.n + 2)).map fun i =>
    bandCoreEdgeMaskDet G.m (sides.getD i []) sphCells sphFaceAs
  let top := 3 * idx.n + 1; let sideTop := sides.getD top []
  let onCTop := lcOnCycleMaskDet A_sph.toMap (lcFlagsFin A_sph (Γs.getD top []))
  (Γs, sideTop, onCTop, insideVs, insideEs, coreEs,
   bandCoreVertMaskDet G.n A_sph sideTop onCTop sphCells sphFaceAs, coreEs.getD top [])

private theorem lcLayerPack_unpack_of (idx : Lemma107Idx) (sp : LetterCrossSphereDet)
    (hlp : (sp.Γ, sp.sideTop, sp.onCTop, sp.insideV, sp.insideE, sp.coreE, sp.coreVTop, sp.coreETop) =
      lcLayerPack idx sp.A_sph sp.fOpen sp.sphCells sp.sphFaceAs sp.sphChord sp.D) :
    let mkSide (Γ_raw : List ℕ) : List ℕ :=
      if h : sp.fOpen < sp.A_sph.F then
        lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩ else []
    sp.Γ = sp.D.map (fun D => traceCycleDet D (lcIsNodeFn sp.A_sph idx.S.graph.n)
      (lcEdgeCellFn sp.sphCells idx.S.graph.m) sp.sphChord) ∧
    sp.sideTop = (sp.Γ.map mkSide).getD (3 * idx.n + 1) [] ∧
    sp.onCTop = lcOnCycleMaskDet sp.A_sph.toMap
      (lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])) ∧
    sp.insideV = (List.range (3 * idx.n + 2)).map (fun i =>
      bandInsideVertMaskDet idx.S.graph.n sp.A_sph ((sp.Γ.map mkSide).getD i [])
        sp.sphCells sp.sphFaceAs (sp.D.getD i ⟨[], []⟩)) ∧
    sp.insideE = (List.range (3 * idx.n + 2)).map (fun i =>
      bandInsideEdgeMaskDet idx.S.graph.m ((sp.Γ.map mkSide).getD i [])
        sp.sphCells sp.sphFaceAs (sp.D.getD i ⟨[], []⟩)) ∧
    sp.coreE = (List.range (3 * idx.n + 2)).map (fun i =>
      bandCoreEdgeMaskDet idx.S.graph.m ((sp.Γ.map mkSide).getD i [])
        sp.sphCells sp.sphFaceAs) ∧
    sp.coreVTop = bandCoreVertMaskDet idx.S.graph.n sp.A_sph sp.sideTop sp.onCTop
      sp.sphCells sp.sphFaceAs ∧
    sp.coreETop = sp.coreE.getD (3 * idx.n + 1) [] := by
  have hΓ : sp.Γ = _ := congrArg Prod.fst hlp
  have hsT : sp.sideTop = _ := congrArg (fun q => q.2.1) hlp
  have hoT : sp.onCTop = _ := congrArg (fun q => q.2.2.1) hlp
  have hiV : sp.insideV = _ := congrArg (fun q => q.2.2.2.1) hlp
  have hiE : sp.insideE = _ := congrArg (fun q => q.2.2.2.2.1) hlp
  have hcE : sp.coreE = _ := congrArg (fun q => q.2.2.2.2.2.1) hlp
  have hcVT : sp.coreVTop = _ := congrArg (fun q => q.2.2.2.2.2.2.1) hlp
  have hcET : sp.coreETop = _ := congrArg (fun q => q.2.2.2.2.2.2.2) hlp
  refine ⟨hΓ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsT, hΓ]; rfl
  · rw [hoT, hΓ]; rfl
  · rw [hiV, hΓ]; rfl
  · rw [hiE, hΓ]; rfl
  · rw [hcE, hΓ]; rfl
  · rw [hcVT, hsT, hoT]; rfl
  · rw [hcET, hcE]; rfl

private theorem unpack_paste_pack (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    let sp := letterCrossSphereDet idx cr rc2 rf
    (sp.A_sph, sp.fOpen, sp.fOut, sp.sphCells, sp.sphFaceAs, sp.sphFaceBs, sp.sphChord) =
      lcPastePack cr rc2 rf sp.Xb sp.Yb sp.inG1 sp.inG2 sp.W1 sp.S1 sp.W2 sp.S2 := by
  dsimp only [letterCrossSphereDet, lcPastePack]

private theorem unpack_layer_pack (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    let sp := letterCrossSphereDet idx cr rc2 rf
    (sp.Γ, sp.sideTop, sp.onCTop, sp.insideV, sp.insideE, sp.coreE, sp.coreVTop, sp.coreETop) =
      lcLayerPack idx sp.A_sph sp.fOpen sp.sphCells sp.sphFaceAs sp.sphChord sp.D := by
  dsimp only [letterCrossSphereDet, lcLayerPack]

public section

/-- Structural unpacking predicate for the 4-step paste and kept-cell fields of
`letterCrossSphereDet`. -/
@[expose] def LetterCrossPasteSpec (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet) : Prop :=
  let Xb := sp.Xb; let Yb := sp.Yb; let inG1 := sp.inG1; let inG2 := sp.inG2
  let W1 := sp.W1; let S1 := sp.S1; let W2 := sp.W2; let S2 := sp.S2
  let pwA := Xb.idxOf (W2.nds.getD 0 0); let pcA := Xb.idxOf (S1.nds.getD 0 0)
  let pwB := Xb.idxOf (W1.nds.getLastD 0); let pcB := Xb.idxOf (S2.nds.getLastD 0)
  let qwA := Yb.idxOf (W1.nds.getD 0 0); let qcA := Yb.idxOf (S1.nds.getLastD 0)
  let qwB := Yb.idxOf (W2.nds.getLastD 0); let qcB := Yb.idxOf (S2.nds.getD 0 0)
  let b0p := max pwB pcB; let b1p := min qwA qcA; let b2p := min pwA pcA; let b3p := max qwB qcB
  let inO0 := (lcSlice Yb (b1p + 1) (qwA + 1) ++ W1.nds.tail.dropLast ++ lcSlice Xb pwB b0p).reverse
  let inO1 := (lcSlice Xb (b2p + 1) (pcA + 1) ++ S1.nds.tail.dropLast ++
    (lcSlice Yb (b1p + 1) (qcA + 1)).reverse).reverse
  let inO2 := lcSlice Xb (b2p + 1) (pwA + 1) ++ W2.nds.tail.dropLast ++ lcSlice Yb qwB b3p
  let inO3 := ((lcSlice Xb pcB b0p).reverse ++ S2.nds.tail.dropLast.reverse ++
    lcSlice Yb qcB b3p).reverse
  let B4 := letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR
    (Xb.getD b0p 0) (Yb.getD b1p 0) (Xb.getD b2p 0) (Yb.getD b3p 0)
    inG1 rc2.inL inG2.reverse rc2.inR.reverse inO0 inO1 inO2 inO3
    (lcSlice Xb (b0p + 1) (Xb.length - 1)).reverse (lcSlice Yb 1 b1p)
    (lcSlice Xb 1 b2p) (lcSlice Yb (b3p + 1) (Yb.length - 1)).reverse
  let g0 := if h : W1.bdry < W1.piece.F then
    (W1.piece.faceStep^[lcFindFaceRot W1.piece ⟨W1.bdry, h⟩ W1.piece.F rc2.xR] ⟨W1.bdry, h⟩).1 else 0
  let g1 := if h : S1.bdry < S1.piece.F then
    (S1.piece.faceStep^[lcFindFaceRot S1.piece ⟨S1.bdry, h⟩ S1.piece.F rc2.y1] ⟨S1.bdry, h⟩).1 else 0
  let g2 := if h : W2.bdry < W2.piece.F then
    (W2.piece.t1 (W2.piece.faceStep^[lcFindFaceRot W2.piece ⟨W2.bdry, h⟩ W2.piece.F rc2.x1] ⟨W2.bdry, h⟩)).1 else 0
  let g3 := if h : S2.bdry < S2.piece.F then
    (S2.piece.t1 (S2.piece.faceStep^[lcFindFaceRot S2.piece ⟨S2.bdry, h⟩ S2.piece.F rc2.yR] ⟨S2.bdry, h⟩)).1 else 0
  ∃ (P1 : NodeMap) (l1 r1 : ℕ → ℕ) (P2 : NodeMap) (l2 r2 : ℕ → ℕ)
    (P3 : NodeMap) (l3 r3 : ℕ → ℕ) (A_sph : NodeMap) (l4 r4 : ℕ → ℕ),
    let map0 (z : ℕ) : ℕ := l4 (l3 (l2 (r1 (W1.otn.getD z 0))))
    let map1 (z : ℕ) : ℕ := l4 (l3 (r2 (S1.otn.getD z 0)))
    let map2 (z : ℕ) : ℕ := l4 (r3 (W2.otn.getD z 0))
    let map3 (z : ℕ) : ℕ := r4 (S2.otn.getD z 0)
    let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :=
      ((List.range cs.length).filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        let c := cs.getD k emptyCell
        (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (ch k a b))
    let pieceRecs :=
      keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W1.side map0 rf.chordA ++
      keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S1.side map1 rf.chordR ++
      keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A W2.side map2 rf.chordA ++
      keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R S2.side map3 rf.chordR
    lcPasteNDet B4 W1.piece 2 g0 = (P1, l1, r1) ∧
    lcPasteNDet P1 S1.piece (l1 6) g1 = (P2, l2, r2) ∧
    lcPasteNDet P2 W2.piece (l2 (l1 10)) g2 = (P3, l3, r3) ∧
    lcPasteNDet P3 S2.piece (l3 (l2 (l1 14))) g3 = (A_sph, l4, r4) ∧
    sp.A_sph = A_sph ∧
    sp.fOpen = l4 (l3 (l2 (l1 0))) ∧
    sp.fOut = l4 (l3 (l2 (l1 16))) ∧
    sp.sphCells = pieceRecs.map (fun r => r.1) ∧
    sp.sphFaceAs = pieceRecs.map (fun r => r.2.1) ∧
    sp.sphFaceBs = pieceRecs.map (fun r => r.2.2.1) ∧
    sp.sphChord = (fun k a b => (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)

/-- Structural unpacking of the 4-step paste and kept-cell fields of `letterCrossSphereDet`. -/
theorem letterCrossSphereDet_paste_unpack (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    LetterCrossPasteSpec cr rc2 rf (letterCrossSphereDet idx cr rc2 rf) :=
  lcPastePack_unpack_of cr rc2 rf (letterCrossSphereDet idx cr rc2 rf)
    (unpack_paste_pack idx cr rc2 rf)

/-- Structural unpacking predicate for the layer-computation fields of `letterCrossSphereDet`. -/
@[expose] def LetterCrossLayersSpec (G : Graph) (n : ℕ) (sp : LetterCrossSphereDet) : Prop :=
  let mkSide (Γ_raw : List ℕ) : List ℕ :=
    if h : sp.fOpen < sp.A_sph.F then
      lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩ else []
  sp.Γ = sp.D.map (fun D => traceCycleDet D (lcIsNodeFn sp.A_sph G.n)
    (lcEdgeCellFn sp.sphCells G.m) sp.sphChord) ∧
  sp.sideTop = (sp.Γ.map mkSide).getD (3 * n + 1) [] ∧
  sp.onCTop = lcOnCycleMaskDet sp.A_sph.toMap
    (lcFlagsFin sp.A_sph (sp.Γ.getD (3 * n + 1) [])) ∧
  sp.insideV = (List.range (3 * n + 2)).map (fun i =>
    bandInsideVertMaskDet G.n sp.A_sph ((sp.Γ.map mkSide).getD i [])
      sp.sphCells sp.sphFaceAs (sp.D.getD i ⟨[], []⟩)) ∧
  sp.insideE = (List.range (3 * n + 2)).map (fun i =>
    bandInsideEdgeMaskDet G.m ((sp.Γ.map mkSide).getD i [])
      sp.sphCells sp.sphFaceAs (sp.D.getD i ⟨[], []⟩)) ∧
  sp.coreE = (List.range (3 * n + 2)).map (fun i =>
    bandCoreEdgeMaskDet G.m ((sp.Γ.map mkSide).getD i [])
      sp.sphCells sp.sphFaceAs) ∧
  sp.coreVTop = bandCoreVertMaskDet G.n sp.A_sph sp.sideTop sp.onCTop
    sp.sphCells sp.sphFaceAs ∧
  sp.coreETop = sp.coreE.getD (3 * n + 1) []

/-- Structural unpacking of the layer-computation fields of `letterCrossSphereDet`. -/
theorem letterCrossSphereDet_layers_unpack (idx : Lemma107Idx)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    LetterCrossLayersSpec idx.S.graph idx.n (letterCrossSphereDet idx cr rc2 rf) :=
  lcLayerPack_unpack_of idx (letterCrossSphereDet idx cr rc2 rf)
    (unpack_layer_pack idx cr rc2 rf)

/-- Entries of `markListMask` below its length are `0` or `1`. -/
theorem lcMarkListMask_bit (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 0 ∨ (markListMask N ls).getD i 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs <;> simp

/-- Entries of `bandVoutMaskDet` below its length are `0` or `1`. -/
theorem lcVoutMaskDet_bit (n : ℕ) (innerVMask z1Mask rectVMask portsMask : List ℕ)
    {v : ℕ} (hv : v < n) :
    (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask).getD v 0 = 0 ∨
    (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask).getD v 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [bandVoutMaskDet, hv])]
  simp only [bandVoutMaskDet, List.getElem_ofFn]
  split_ifs <;> simp

/-- Entries of `bandEoutMaskDet` below its length are `0` or `1`. -/
theorem lcEoutMaskDet_bit (G : Graph) (innerEMask z1Mask rectEMask : List ℕ)
    {e : ℕ} (he : e < G.m) :
    (bandEoutMaskDet G innerEMask z1Mask rectEMask).getD e 0 = 0 ∨
    (bandEoutMaskDet G innerEMask z1Mask rectEMask).getD e 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [bandEoutMaskDet, he])]
  simp only [bandEoutMaskDet, List.getElem_ofFn]
  split_ifs <;> simp

/-- Entries of `(letterCrossCropDet idx).vMask_g` below `idx.S.graph.n` are `0` or `1`. -/
theorem lcCropDet_vMask_bit (idx : Lemma107Idx) {v : ℕ} (hv : v < idx.S.graph.n) :
    (letterCrossCropDet idx).vMask_g.getD v 0 = 0 ∨
    (letterCrossCropDet idx).vMask_g.getD v 0 = 1 := by
  unfold letterCrossCropDet innerSideVertMask
  exact lcMarkListMask_bit _ _ hv

/-- Entries of `(letterCrossCropDet idx).eMask_g` below `idx.S.graph.m` are `0` or `1`. -/
theorem lcCropDet_eMask_bit (idx : Lemma107Idx) {e : ℕ} (he : e < idx.S.graph.m) :
    (letterCrossCropDet idx).eMask_g.getD e 0 = 0 ∨
    (letterCrossCropDet idx).eMask_g.getD e 0 = 1 := by
  unfold letterCrossCropDet innerSideEdgeMask
  exact lcMarkListMask_bit _ _ he

/-- The hole index of `letterCrossHostDet` is always `0`. -/
theorem lcHostDet_holeIdx (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet) :
    (letterCrossHostDet cr rc2 rf sp).holeIdx.1 = 0 := by
  unfold letterCrossHostDet
  dsimp only

/-- Indexing `(letterCrossOutDet idx cr rc2 sp).cut` at `k < idx.n`. -/
theorem lcOutDet_cut_getElem (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (sp : LetterCrossSphereDet) {k : ℕ} (hk : k < idx.n)
    (h2 : k < (letterCrossOutDet idx cr rc2 sp).cut.length) :
    (letterCrossOutDet idx cr rc2 sp).cut[k]'h2 =
      bandCutDet (idx.P (idx.gap ⟨k, hk⟩))
        (markListMask idx.S.graph.n (letterCrossOutDet idx cr rc2 sp).opening) := by
  simp only [letterCrossOutDet, List.getElem_map, List.getElem_range, dite_eq_left hk]

/-- Indexing `(letterCrossOutDet idx cr rc2 sp).join` at `k < idx.n`. -/
theorem lcOutDet_join_getElem (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (sp : LetterCrossSphereDet) {k : ℕ} (hk : k < idx.n)
    (h2 : k < (letterCrossOutDet idx cr rc2 sp).join.length) :
    (letterCrossOutDet idx cr rc2 sp).join[k]'h2 =
      bandJoinDet (idx.P (idx.gap ⟨k, hk⟩)) ((letterCrossOutDet idx cr rc2 sp).cut.getD k 0)
        (markListMask idx.S.graph.n (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts)
        (markListMask idx.S.graph.n ((lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])).map
          fun z => sp.A_sph.labN z.1 - 1)) := by
  simp only [letterCrossOutDet, List.getElem_map, List.getElem_range, dite_eq_left hk]

end

end MinorDecomp
