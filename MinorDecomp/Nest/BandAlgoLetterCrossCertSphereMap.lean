/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertChords
public import MinorDecomp.Nest.BandAlgoLetterCrossCertRing
import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.BandAlgoLetterHostCert
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4c-1 Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertSphereMap`)

Certifies the 4-step cycle paste and kept-cell records of Stage 4 (`letterCrossSphereDet`):
constructs `X : ch.PieceRing` directly on `letterRing4SkelDet`, builds the isomorphism
`e : NodeMapIso sp.A_sph X.toChordRing.toRing.fin.A` aligning the opening face `fOpen`, outside
face `fOut`, kept cells `sphCells`, face flags `sphFaceAs`/`sphFaceBs`, and chord lookup
`sphChord` with `X.toChordRing`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert

/-! ## 1. Helper Lemmas (Private) -/

/-- Align one piece's `keepFrom` list with `letterKeptCells` and `letterKeptAt`. -/
private theorem keepFrom_align {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) (cs : List Cell)
    (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])
    (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (chordFn : ℕ → ℕ → ℕ → ℕ)
    (hfAs : ∀ t : Fin cs.length, fAs.getD t.1 0 = (refs t).faceA.1)
    (hfBs : ∀ t : Fin cs.length, fBs.getD t.1 0 = (refs t).faceB.1)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide ch.C ch.side z)
    (hchord : ∀ (t : Fin cs.length) (a b : ℕ),
      a ∈ cs[t].ports → b ∈ cs[t].ports → a ≠ b → chordFn t.1 a b = ((refs t).chord a b).1) :
    let recs := ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
      let c := cs.getD k emptyCell
      (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (chordFn k a b))
    recs.map (fun r => r.1) = letterKeptCells ch cs refs ∧
    recs.length = (letterKeptCells ch cs refs).length ∧
    ∀ (j : Fin (letterKeptCells ch cs refs).length) (hj : j.1 < recs.length),
      let t := letterKeptAt ch cs refs j
      (recs[j.1]'hj).2.1 = mp (refs t).faceA.1 ∧
      (recs[j.1]'hj).2.2.1 = mp (refs t).faceB.1 ∧
      ∀ a b, a ∈ cs[t].ports → b ∈ cs[t].ports → a ≠ b →
        (recs[j.1]'hj).2.2.2 a b = mp ((refs t).chord a b).1 := by
  classical
  intro recs
  have hbq : ∀ t : Fin cs.length,
      decide (onChosenSide M.toMap ch.C ch.side (refs t).faceA ∧
        onChosenSide M.toMap ch.C ch.side (refs t).faceB) =
      decide (side.getD (fAs.getD t.1 0) 0 = 1 ∧ side.getD (fBs.getD t.1 0) 0 = 1) := fun t => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hfAs t, hfBs t, hside]
    exact and_congr ⟨fun h => h.symm, fun h => h.symm⟩ ⟨fun h => h.symm, fun h => h.symm⟩
  have hfst : recs.map (fun r => r.1) = letterKeptCells ch cs refs := by
    simp only [recs, List.map_map, Function.comp_def]
    exact (finRange_filter_map _ _ (fun t : Fin cs.length => cs[t])
      (fun k => cs.getD k emptyCell) hbq (fun t _ => (List.getD_eq_getElem _ _ t.2).symm)).symm
  have hidx_eq : ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)) =
      (letterKeptIdx ch cs refs).map Fin.val := by
    have h := (finRange_filter_map
      (fun t : Fin cs.length => decide (onChosenSide M.toMap ch.C ch.side (refs t).faceA ∧
        onChosenSide M.toMap ch.C ch.side (refs t).faceB))
      (fun k => decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1))
      (fun t : Fin cs.length => t.1) id hbq (fun _ _ => rfl)).symm
    simpa [letterKeptIdx] using h
  have hlen : recs.length = (letterKeptCells ch cs refs).length :=
    (List.length_map _).symm.trans (congrArg List.length hfst)
  refine ⟨hfst, hlen, fun j hj => ?_⟩
  have hj1 : j.1 < ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).length := by
    rw [hidx_eq, List.length_map, ← letterKeptCells_length]; exact j.2
  have hkt : ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1))[j.1]'hj1 =
      (letterKeptAt ch cs refs j).1 := by
    have h1 : (((List.range cs.length).filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1))[j.1]'hj1) =
        ((letterKeptIdx ch cs refs).map Fin.val)[j.1]'(hidx_eq ▸ hj1) := by
      simp only [hidx_eq]
    rw [h1, List.getElem_map]; rfl
  refine ⟨?_, ?_, fun a b ha hb hab => ?_⟩
  · simp only [recs, List.getElem_map, hkt, hfAs]
  · simp only [recs, List.getElem_map, hkt, hfBs]
  · simp only [recs, List.getElem_map, hkt, hchord _ a b ha hb hab]

/-- Indexing into a 4-block concatenation `(R0 ++ R1 ++ R2 ++ R3)` via `letterCellPairs`. -/
private theorem getElem_append4_of_pair {α : Type*} (R0 R1 R2 R3 : List α) (cs : Fin 4 → List Cell)
    (h0 : R0.length = (cs 0).length) (h1 : R1.length = (cs 1).length)
    (h2 : R2.length = (cs 2).length) (h3 : R3.length = (cs 3).length)
    (t : Fin (letterCells cs).length) {i : Fin 4} {j : ℕ} (hj : j < (cs i).length)
    (hp : (letterCellPairs cs)[t.1]'(letterCells_lt cs t) = (i, j)) :
    have hlen : (R0 ++ R1 ++ R2 ++ R3).length = (letterCells cs).length := by
      rw [letterCells_fin4]; simp [h0, h1, h2, h3]
    match i, hj with
    | ⟨0, _⟩, hj => (R0 ++ R1 ++ R2 ++ R3)[t.1]'(hlen.symm ▸ t.2) = R0[j]'(h0 ▸ hj)
    | ⟨1, _⟩, hj => (R0 ++ R1 ++ R2 ++ R3)[t.1]'(hlen.symm ▸ t.2) = R1[j]'(h1 ▸ hj)
    | ⟨2, _⟩, hj => (R0 ++ R1 ++ R2 ++ R3)[t.1]'(hlen.symm ▸ t.2) = R2[j]'(h2 ▸ hj)
    | ⟨3, _⟩, hj => (R0 ++ R1 ++ R2 ++ R3)[t.1]'(hlen.symm ▸ t.2) = R3[j]'(h3 ▸ hj) := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hp_eq : letterCellPairs cs =
      ((List.range (cs 0).length).map (fun j => ((0 : Fin 4), j))) ++
      ((List.range (cs 1).length).map (fun j => ((1 : Fin 4), j))) ++
      ((List.range (cs 2).length).map (fun j => ((2 : Fin 4), j))) ++
      ((List.range (cs 3).length).map (fun j => ((3 : Fin 4), j))) := by
    simp only [letterCellPairs, h4, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  have hlen : (R0 ++ R1 ++ R2 ++ R3).length = (letterCells cs).length := by
    rw [letterCells_fin4]; simp [h0, h1, h2, h3]
  wr_set P0 := (List.range (cs 0).length).map (fun j => ((0 : Fin 4), j))
  wr_set P1 := (List.range (cs 1).length).map (fun j => ((1 : Fin 4), j))
  wr_set P2 := (List.range (cs 2).length).map (fun j => ((2 : Fin 4), j))
  wr_set P3 := (List.range (cs 3).length).map (fun j => ((3 : Fin 4), j))
  have hP0 : P0.length = (cs 0).length := by simp [P0]
  have hP1 : P1.length = (cs 1).length := by simp [P1]
  have hP2 : P2.length = (cs 2).length := by simp [P2]
  have hP3 : P3.length = (cs 3).length := by simp [P3]
  have ht_lt : t.1 < (P0 ++ P1 ++ P2 ++ P3).length := by
    rw [← hp_eq]; exact letterCells_lt cs t
  have hpair_val : (letterCellPairs cs)[t.1]'(letterCells_lt cs t) = (P0 ++ P1 ++ P2 ++ P3)[t.1]'ht_lt := by
    simp only [hp_eq]
  have hRlen : (R0 ++ R1 ++ R2 ++ R3).length = R0.length + R1.length + R2.length + R3.length := by
    simp [Nat.add_assoc]
  by_cases c0 : t.1 < R0.length
  · have hp0 : (P0 ++ P1 ++ P2 ++ P3)[t.1]'ht_lt = (0, t.1) := by
      have hc0' : t.1 < P0.length := by wr_omega
      rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
          List.getElem_append_left (by simp [List.length_append]; wr_omega),
          List.getElem_append_left hc0']
      simp [P0]
    have hpi : (i, j) = (0, t.1) := hp.symm.trans (hpair_val.trans hp0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpi
    dsimp only
    rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
        List.getElem_append_left (by simp [List.length_append]; wr_omega),
        List.getElem_append_left c0]
  · by_cases c1 : t.1 < R0.length + R1.length
    · have hp1 : (P0 ++ P1 ++ P2 ++ P3)[t.1]'ht_lt = (1, t.1 - R0.length) := by
        rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
            List.getElem_append_left (by simp [List.length_append]; wr_omega),
            List.getElem_append_right (by wr_omega)]
        simp [P1, hP0, h0]
      have hpi : (i, j) = (1, t.1 - R0.length) := hp.symm.trans (hpair_val.trans hp1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpi
      dsimp only
      rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
          List.getElem_append_left (by simp [List.length_append]; wr_omega),
          List.getElem_append_right (by wr_omega)]
    · by_cases c2 : t.1 < R0.length + R1.length + R2.length
      · have hp2 : (P0 ++ P1 ++ P2 ++ P3)[t.1]'ht_lt = (2, t.1 - (R0.length + R1.length)) := by
          rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
              List.getElem_append_right (by simp [List.length_append]; wr_omega)]
          simp [P2, hP0, hP1, h0, h1]
        have hpi : (i, j) = (2, t.1 - (R0.length + R1.length)) := hp.symm.trans (hpair_val.trans hp2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpi
        dsimp only
        rw [List.getElem_append_left (by simp [List.length_append]; wr_omega),
            List.getElem_append_right (by simp [List.length_append]; wr_omega)]
        simp [List.length_append]
      · have hp3 : (P0 ++ P1 ++ P2 ++ P3)[t.1]'ht_lt = (3, t.1 - (R0.length + R1.length + R2.length)) := by
          rw [List.getElem_append_right (by simp [List.length_append]; wr_omega)]
          simp [P3, hP0, hP1, hP2, h0, h1, h2, Nat.add_assoc]
        have hpi : (i, j) = (3, t.1 - (R0.length + R1.length + R2.length)) :=
          hp.symm.trans (hpair_val.trans hp3)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpi
        dsimp only
        rw [List.getElem_append_right (by simp [List.length_append]; wr_omega)]
        simp [List.length_append, Nat.add_assoc]

/-! ## 2. Stage 4c-1 Certificate Structure (Parameterized by FVars) -/

public section

/-- Certificate data for Stage 4c-1: the cycle skeleton `X`, the isomorphism
`e : NodeMapIso sp.A_sph X.toChordRing.toRing.fin.A`, and alignment of `fOpen`, `fOut`,
`sphCells`, `sphFaceAs`, `sphFaceBs`, and `sphChord` with `X.toChordRing`. -/
structure LetterCrossSphereMapData
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (sp : LetterCrossSphereDet) where
  X : ch.PieceRing
  e : NodeMapIso sp.A_sph X.toChordRing.toRing.fin.A
  hfOpen_lt : sp.fOpen < sp.A_sph.F
  hfOut_lt : sp.fOut < sp.A_sph.F
  hfo : e.e ⟨sp.fOpen, hfOpen_lt⟩ = X.toChordRing.toRing.fo
  hft : e.e ⟨sp.fOut, hfOut_lt⟩ = X.toChordRing.toRing.ft
  hsphCells : sp.sphCells = X.toChordRing.cells
  hsphFaceAs_len : sp.sphFaceAs.length = X.toChordRing.cells.length
  hsphFaceAs : ∀ t : Fin X.toChordRing.cells.length,
    sp.sphFaceAs.getD t.1 0 = (e.symm.e (X.toChordRing.cellRefs t).faceA).1
  hsphFaceBs_len : sp.sphFaceBs.length = X.toChordRing.cells.length
  hsphFaceBs : ∀ t : Fin X.toChordRing.cells.length,
    sp.sphFaceBs.getD t.1 0 = (e.symm.e (X.toChordRing.cellRefs t).faceB).1
  hsphChord : ∀ (t : Fin X.toChordRing.cells.length) (a b : ℕ),
    a ∈ (X.toChordRing.cells[t.1]'t.2).ports → b ∈ (X.toChordRing.cells[t.1]'t.2).ports → a ≠ b →
    sp.sphChord t.1 a b = (e.symm.e ((X.toChordRing.cellRefs t).chord a b)).1

end

private theorem ofEq_trans_symm_val {M₁ M₂ M₃ : NodeMap} (e : NodeMapIso M₁ M₂) (h : M₂ = M₃)
    (z : Fin M₁.F) : ((e.trans (NodeMapIso.ofEq h)).symm.symm.e z).1 = (e.e z).1 := by
  subst h; rfl

private theorem kept_chord_side {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (c0 : LetterChord M f Ω)
    {cs : List Cell} (refs : ∀ q : Fin cs.length, CellRefinement M cs[q])
    (jf : Fin (letterKeptCells c0 cs refs).length) {a b : ℕ}
    (ha : a ∈ cs[letterKeptAt c0 cs refs jf].ports)
    (hb : b ∈ cs[letterKeptAt c0 cs refs jf].ports) (hab : a ≠ b) :
    onChosenSide M.toMap c0.C c0.side ((refs (letterKeptAt c0 cs refs jf)).chord a b) :=
  not_not.mp (c0.lift.not_U_of_sameFace c0.hM.1 (not_not.mpr (letterKeptAt_side c0 cs refs jf).1)
    ((refs (letterKeptAt c0 cs refs jf)).chord_sameFace_faceA a ha b hb hab).symm)

private theorem chordRing_cellRefs_spec {k : ℕ} (Y : LetterChordRing k)
    (t : Fin Y.cells.length) :
    ∃ (i : Fin k) (j : ℕ) (hj : j < (Y.keptCells i).length),
      (letterCellPairs Y.keptCells)[t.1]'(letterCells_lt Y.keptCells t) = (i, j) ∧
      Y.cells[t.1]'t.2 = (Y.keptCells i)[j]'hj ∧
      (Y.cellRefs t).faceA = (Y.lift i).f (letterKeptRefs (Y.ch i) (Y.cs i) (Y.refs i) ⟨j, hj⟩).faceA ∧
      (Y.cellRefs t).faceB = (Y.lift i).f (letterKeptRefs (Y.ch i) (Y.cs i) (Y.refs i) ⟨j, hj⟩).faceB ∧
      ∀ a b, (Y.cellRefs t).chord a b =
        (Y.lift i).f ((letterKeptRefs (Y.ch i) (Y.cs i) (Y.refs i) ⟨j, hj⟩).chord a b) :=
  letterCellRefs_spec Y.lift (fun i => (Y.ch i).hM) Y.toRing.fin.valid
    (fun i => letterKeptRefs (Y.ch i) (Y.cs i) (Y.refs i))
    (fun i j => Y.kept_ok i (letterKeptRefs_side _ _ _ j).1)
    (fun i j => Y.kept_ok i (letterKeptRefs_side _ _ _ j).2)
    (fun i x hx => Y.lift_farSide i x hx) t

private theorem rec_of_kept {M A spA : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (c0 : LetterChord M f Ω) {cs : List Cell}
    (refs : ∀ q : Fin cs.length, CellRefinement M cs[q])
    {e : NodeMapIso spA A} {L : Fin M.F → Fin A.F} {mp : ℕ → ℕ}
    (hmp : ∀ z : Fin M.F, onChosenSide M.toMap c0.C c0.side z → (e.symm.e (L z)).1 = mp z.1)
    {j : Fin (letterKeptCells c0 cs refs).length}
    {rec : Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)}
    (hrecA : rec.2.1 = mp (refs (letterKeptAt c0 cs refs j)).faceA.1)
    (hrecB : rec.2.2.1 = mp (refs (letterKeptAt c0 cs refs j)).faceB.1)
    (hrecC : ∀ a b, a ∈ cs[letterKeptAt c0 cs refs j].ports →
      b ∈ cs[letterKeptAt c0 cs refs j].ports → a ≠ b →
      rec.2.2.2 a b = mp ((refs (letterKeptAt c0 cs refs j)).chord a b).1)
    {cell : Cell} (hcell : cell = (letterKeptCells c0 cs refs)[j])
    {ref : CellRefinement A cell}
    (hA : ref.faceA = L (letterKeptRefs c0 cs refs j).faceA)
    (hB : ref.faceB = L (letterKeptRefs c0 cs refs j).faceB)
    (hC : ∀ a b, ref.chord a b = L ((letterKeptRefs c0 cs refs j).chord a b)) :
    rec.2.1 = (e.symm.e ref.faceA).1 ∧
    rec.2.2.1 = (e.symm.e ref.faceB).1 ∧
    ∀ a b, a ∈ cell.ports → b ∈ cell.ports → a ≠ b →
      rec.2.2.2 a b = (e.symm.e (ref.chord a b)).1 := by
  have hside := letterKeptAt_side c0 cs refs j
  have hce : cell = cs[letterKeptAt c0 cs refs j] := hcell.trans (letterKeptCells_getElem _ _ _ j)
  refine ⟨?_, ?_, fun a b ha hb hab => ?_⟩
  · rw [hrecA, ← hmp _ hside.1, hA, letterKeptRefs_faceA]
  · rw [hrecB, ← hmp _ hside.2, hB, letterKeptRefs_faceB]
  · rw [hce] at ha hb
    rw [hrecC a b ha hb hab, ← hmp _ (kept_chord_side c0 refs j ha hb hab), hC a b]
    exact congrArg (fun z => (e.symm.e (L z)).1) (CellRefinement.letterCast_chord _ _ a b).symm

private theorem letterCrossSphereMap_cells
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet)
    (X : ch.PieceRing) (e : NodeMapIso sp.A_sph X.toChordRing.toRing.fin.A)
    (hfOpen_lt : sp.fOpen < sp.A_sph.F) (hfOut_lt : sp.fOut < sp.A_sph.F)
    (hfo : e.e ⟨sp.fOpen, hfOpen_lt⟩ = X.toChordRing.toRing.fo)
    (hft : e.e ⟨sp.fOut, hfOut_lt⟩ = X.toChordRing.toRing.ft)
    (map0 map1 map2 map3 : ℕ → ℕ)
    (hmap0 : ∀ z : Fin su.msA.M'.F, onChosenSide su.msA.M'.toMap ch.W1.C ch.W1.side z →
      (e.symm.e ((X.toChordRing.lift 0).f z)).1 = map0 z.1)
    (hmap1 : ∀ z : Fin su.msR.M'.F, onChosenSide su.msR.M'.toMap ch.S1.C ch.S1.side z →
      (e.symm.e ((X.toChordRing.lift 1).f z)).1 = map1 z.1)
    (hmap2 : ∀ z : Fin su.msA.M'.F, onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side z →
      (e.symm.e ((X.toChordRing.lift 2).f z)).1 = map2 z.1)
    (hmap3 : ∀ z : Fin su.msR.M'.F, onChosenSide su.msR.M'.toMap ch.S2.C ch.S2.side z →
      (e.symm.e ((X.toChordRing.lift 3).f z)).1 = map3 z.1)
    (houter_eq : cr.outerCells = su.ext.rc.outerCells)
    (hrect_eq : rc2.rectCells = liftRectCells su.ext.rc su.prep.rect)
    (hfaA : ∀ t : Fin su.ext.rc.outerCells.length, rf.faceAs_A.getD t.1 0 = (su.msA.refs t).faceA.1)
    (hfbA : ∀ t : Fin su.ext.rc.outerCells.length, rf.faceBs_A.getD t.1 0 = (su.msA.refs t).faceB.1)
    (hchA : ∀ (t : Fin su.ext.rc.outerCells.length) (a b : ℕ),
      a ∈ su.ext.rc.outerCells[t].ports → b ∈ su.ext.rc.outerCells[t].ports → a ≠ b →
      rf.chordA t.1 a b = ((su.msA.refs t).chord a b).1)
    (hfaR : ∀ t : Fin (liftRectCells su.ext.rc su.prep.rect).length,
      rf.faceAs_R.getD t.1 0 = (su.msR.refs t).faceA.1)
    (hfbR : ∀ t : Fin (liftRectCells su.ext.rc su.prep.rect).length,
      rf.faceBs_R.getD t.1 0 = (su.msR.refs t).faceB.1)
    (hchR : ∀ (t : Fin (liftRectCells su.ext.rc su.prep.rect).length) (a b : ℕ),
      a ∈ (liftRectCells su.ext.rc su.prep.rect)[t].ports →
      b ∈ (liftRectCells su.ext.rc su.prep.rect)[t].ports → a ≠ b →
      rf.chordR t.1 a b = ((su.msR.refs t).chord a b).1)
    (hW1_side : ∀ z : Fin su.msA.M'.F, sp.W1.side.getD z.1 0 = 1 ↔ su.msA.M'.toMap.SameFaceSide ch.W1.C ch.W1.side z)
    (hS1_side : ∀ z : Fin su.msR.M'.F, sp.S1.side.getD z.1 0 = 1 ↔ su.msR.M'.toMap.SameFaceSide ch.S1.C ch.S1.side z)
    (hW2_side : ∀ z : Fin su.msA.M'.F, sp.W2.side.getD z.1 0 = 1 ↔ su.msA.M'.toMap.SameFaceSide ch.W2.C ch.W2.side z)
    (hS2_side : ∀ z : Fin su.msR.M'.F, sp.S2.side.getD z.1 0 = 1 ↔ su.msR.M'.toMap.SameFaceSide ch.S2.C ch.S2.side z)
    (hrec_eqs :
      let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (chf : ℕ → ℕ → ℕ → ℕ) :=
        ((List.range cs.length).filter fun k =>
          decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
          let c := cs.getD k emptyCell
          (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (chf k a b))
      let pieceRecs :=
        keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side map0 rf.chordA ++
        keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S1.side map1 rf.chordR ++
        keepFrom cr.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side map2 rf.chordA ++
        keepFrom rc2.rectCells rf.faceAs_R rf.faceBs_R sp.S2.side map3 rf.chordR
      sp.sphCells = pieceRecs.map (fun r => r.1) ∧
      sp.sphFaceAs = pieceRecs.map (fun r => r.2.1) ∧
      sp.sphFaceBs = pieceRecs.map (fun r => r.2.2.1) ∧
      sp.sphChord = (fun k a b => (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)) :
    Nonempty (LetterCrossSphereMapData su ch sp) := by
  let keepFrom (cs : List Cell) (fAs fBs side : List ℕ) (mp : ℕ → ℕ) (chf : ℕ → ℕ → ℕ → ℕ) :=
    ((List.range cs.length).filter fun k =>
      decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
      let c := cs.getD k emptyCell
      (c, mp (fAs.getD k 0), mp (fBs.getD k 0), fun a b => mp (chf k a b))
  wr_set R0 := keepFrom su.ext.rc.outerCells rf.faceAs_A rf.faceBs_A sp.W1.side map0 rf.chordA
  wr_set R1 := keepFrom (liftRectCells su.ext.rc su.prep.rect) rf.faceAs_R rf.faceBs_R sp.S1.side map1 rf.chordR
  wr_set R2 := keepFrom su.ext.rc.outerCells rf.faceAs_A rf.faceBs_A sp.W2.side map2 rf.chordA
  wr_set R3 := keepFrom (liftRectCells su.ext.rc su.prep.rect) rf.faceAs_R rf.faceBs_R sp.S2.side map3 rf.chordR
  have hR0 := keepFrom_align ch.W1 su.ext.rc.outerCells su.msA.refs rf.faceAs_A rf.faceBs_A
    sp.W1.side map0 rf.chordA hfaA hfbA hW1_side hchA
  have hR1 := keepFrom_align ch.S1 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs rf.faceAs_R
    rf.faceBs_R sp.S1.side map1 rf.chordR hfaR hfbR hS1_side hchR
  have hR2 := keepFrom_align ch.W2 su.ext.rc.outerCells su.msA.refs rf.faceAs_A rf.faceBs_A
    sp.W2.side map2 rf.chordA hfaA hfbA hW2_side hchA
  have hR3 := keepFrom_align ch.S2 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs rf.faceAs_R
    rf.faceBs_R sp.S2.side map3 rf.chordR hfaR hfbR hS2_side hchR
  wr_set pieceRecs := R0 ++ R1 ++ R2 ++ R3
  have hsphCells_pr : sp.sphCells = pieceRecs.map (fun r => r.1) := by
    simpa only [pieceRecs, R0, R1, R2, R3, keepFrom, houter_eq, hrect_eq] using hrec_eqs.1
  have hsphFaceAs_pr : sp.sphFaceAs = pieceRecs.map (fun r => r.2.1) := by
    simpa only [pieceRecs, R0, R1, R2, R3, keepFrom, houter_eq, hrect_eq] using hrec_eqs.2.1
  have hsphFaceBs_pr : sp.sphFaceBs = pieceRecs.map (fun r => r.2.2.1) := by
    simpa only [pieceRecs, R0, R1, R2, R3, keepFrom, houter_eq, hrect_eq] using hrec_eqs.2.2.1
  have hsphChord_pr : sp.sphChord =
      (fun k a b => (pieceRecs.getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) := by
    simpa only [pieceRecs, R0, R1, R2, R3, keepFrom, houter_eq, hrect_eq] using hrec_eqs.2.2.2
  have hsphCells : sp.sphCells = X.toChordRing.cells := by
    rw [hsphCells_pr]
    change pieceRecs.map (fun r => r.1) = letterCells X.toChordRing.keptCells
    rw [letterCells_fin4]
    simp only [pieceRecs, List.map_append]
    rw [hR0.1, hR1.1, hR2.1, hR3.1]
    rfl
  have hpr_len : pieceRecs.length = X.toChordRing.cells.length := by
    have := congrArg List.length hsphCells
    rw [hsphCells_pr, List.length_map] at this
    exact this
  have hrec_spec : ∀ t : Fin X.toChordRing.cells.length,
      (pieceRecs[t.1]'(hpr_len.symm ▸ t.2)).2.1 = (e.symm.e (X.toChordRing.cellRefs t).faceA).1 ∧
      (pieceRecs[t.1]'(hpr_len.symm ▸ t.2)).2.2.1 = (e.symm.e (X.toChordRing.cellRefs t).faceB).1 ∧
      ∀ a b, a ∈ (X.toChordRing.cells[t.1]'t.2).ports → b ∈ (X.toChordRing.cells[t.1]'t.2).ports → a ≠ b →
        (pieceRecs[t.1]'(hpr_len.symm ▸ t.2)).2.2.2 a b =
          (e.symm.e ((X.toChordRing.cellRefs t).chord a b)).1 := by
    intro t
    obtain ⟨i, j, hj, hpair, hcell_eq, hA_eq, hB_eq, hCh_eq⟩ :=
      chordRing_cellRefs_spec X.toChordRing t
    have hget := getElem_append4_of_pair R0 R1 R2 R3 X.toChordRing.keptCells
      hR0.2.1 hR1.2.1 hR2.2.1 hR3.2.1 t hj hpair
    fin_cases i
    · dsimp only at hcell_eq hA_eq hB_eq hCh_eq
      have hget' : pieceRecs[t.1]'(hpr_len.symm ▸ t.2) = R0[j]'(hR0.2.1.symm ▸ hj) := hget
      have hRi := hR0.2.2 ⟨j, hj⟩ (hR0.2.1.symm ▸ hj)
      rw [hget']
      exact rec_of_kept ch.W1 su.msA.refs hmap0 hRi.1 hRi.2.1 hRi.2.2 hcell_eq hA_eq hB_eq hCh_eq
    · dsimp only at hcell_eq hA_eq hB_eq hCh_eq
      have hget' : pieceRecs[t.1]'(hpr_len.symm ▸ t.2) = R1[j]'(hR1.2.1.symm ▸ hj) := hget
      have hRi := hR1.2.2 ⟨j, hj⟩ (hR1.2.1.symm ▸ hj)
      rw [hget']
      exact rec_of_kept ch.S1 su.msR.refs hmap1 hRi.1 hRi.2.1 hRi.2.2 hcell_eq hA_eq hB_eq hCh_eq
    · dsimp only at hcell_eq hA_eq hB_eq hCh_eq
      have hget' : pieceRecs[t.1]'(hpr_len.symm ▸ t.2) = R2[j]'(hR2.2.1.symm ▸ hj) := hget
      have hRi := hR2.2.2 ⟨j, hj⟩ (hR2.2.1.symm ▸ hj)
      rw [hget']
      exact rec_of_kept ch.W2 su.msA.refs hmap2 hRi.1 hRi.2.1 hRi.2.2 hcell_eq hA_eq hB_eq hCh_eq
    · dsimp only at hcell_eq hA_eq hB_eq hCh_eq
      have hget' : pieceRecs[t.1]'(hpr_len.symm ▸ t.2) = R3[j]'(hR3.2.1.symm ▸ hj) := hget
      have hRi := hR3.2.2 ⟨j, hj⟩ (hR3.2.1.symm ▸ hj)
      rw [hget']
      exact rec_of_kept ch.S2 su.msR.refs hmap3 hRi.1 hRi.2.1 hRi.2.2 hcell_eq hA_eq hB_eq hCh_eq
  exact ⟨{
    X := X, e := e, hfOpen_lt := hfOpen_lt, hfOut_lt := hfOut_lt, hfo := hfo, hft := hft
    hsphCells := hsphCells
    hsphFaceAs_len := by rw [hsphFaceAs_pr, List.length_map, hpr_len]
    hsphFaceAs := fun t => by
      rw [hsphFaceAs_pr, List.getD_eq_getElem _ _ (by rw [List.length_map, hpr_len]; exact t.2),
        List.getElem_map]
      exact (hrec_spec t).1
    hsphFaceBs_len := by rw [hsphFaceBs_pr, List.length_map, hpr_len]
    hsphFaceBs := fun t => by
      rw [hsphFaceBs_pr, List.getD_eq_getElem _ _ (by rw [List.length_map, hpr_len]; exact t.2),
        List.getElem_map]
      exact (hrec_spec t).2.1
    hsphChord := fun t a b ha hb hab => by
      rw [hsphChord_pr]
      dsimp only
      rw [List.getD_eq_getElem _ _ (hpr_len.symm ▸ t.2)]
      exact (hrec_spec t).2.2 a b ha hb hab
  }⟩

/-! ## 3. FVar-Parameterized Proof -/

private theorem letterCrossSphereMap_of
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
    {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
    {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
    (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
    (ch : su.Chords) (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet)
    (rf : LetterCrossRefineDet) (sp : LetterCrossSphereDet)
    (houter_eq : cr.outerCells = su.ext.rc.outerCells)
    (hrect_eq : rc2.rectCells = liftRectCells su.ext.rc su.prep.rect)
    (hxR_eq : rc2.xR = su.xR') (hy1_eq : rc2.y1 = su.y1')
    (hx1_eq : rc2.x1 = su.x1') (hyR_eq : rc2.yR = su.yR')
    (hinL_eq : rc2.inL = su.Ls) (hinR_eq : rc2.inR = su.Rs)
    (hfaA : ∀ t : Fin su.ext.rc.outerCells.length, rf.faceAs_A.getD t.1 0 = (su.msA.refs t).faceA.1)
    (hfbA : ∀ t : Fin su.ext.rc.outerCells.length, rf.faceBs_A.getD t.1 0 = (su.msA.refs t).faceB.1)
    (hchA : ∀ (t : Fin su.ext.rc.outerCells.length) (a b : ℕ),
      a ∈ su.ext.rc.outerCells[t].ports → b ∈ su.ext.rc.outerCells[t].ports → a ≠ b →
      rf.chordA t.1 a b = ((su.msA.refs t).chord a b).1)
    (hfaR : ∀ t : Fin (liftRectCells su.ext.rc su.prep.rect).length,
      rf.faceAs_R.getD t.1 0 = (su.msR.refs t).faceA.1)
    (hfbR : ∀ t : Fin (liftRectCells su.ext.rc su.prep.rect).length,
      rf.faceBs_R.getD t.1 0 = (su.msR.refs t).faceB.1)
    (hchR : ∀ (t : Fin (liftRectCells su.ext.rc su.prep.rect).length) (a b : ℕ),
      a ∈ (liftRectCells su.ext.rc su.prep.rect)[t].ports →
      b ∈ (liftRectCells su.ext.rc su.prep.rect)[t].ports → a ≠ b →
      rf.chordR t.1 a b = ((su.msR.refs t).chord a b).1)
    (hXb_eq : sp.Xb = su.Xb) (hYb_eq : sp.Yb = su.Yb)
    (hinG1_eq : sp.inG1 = su.prep.inG1) (hinG2_eq : sp.inG2 = su.prep.inG2)
    (hW1_m : sp.W1.Matches ch.W1) (hS1_m : sp.S1.Matches ch.S1)
    (hW2_m : sp.W2.Matches ch.W2) (hS2_m : sp.S2.Matches ch.S2)
    (hW1_side : ∀ z : Fin su.msA.M'.F, sp.W1.side.getD z.1 0 = 1 ↔ su.msA.M'.toMap.SameFaceSide ch.W1.C ch.W1.side z)
    (hS1_side : ∀ z : Fin su.msR.M'.F, sp.S1.side.getD z.1 0 = 1 ↔ su.msR.M'.toMap.SameFaceSide ch.S1.C ch.S1.side z)
    (hW2_side : ∀ z : Fin su.msA.M'.F, sp.W2.side.getD z.1 0 = 1 ↔ su.msA.M'.toMap.SameFaceSide ch.W2.C ch.W2.side z)
    (hS2_side : ∀ z : Fin su.msR.M'.F, sp.S2.side.getD z.1 0 = 1 ↔ su.msR.M'.toMap.SameFaceSide ch.S2.C ch.S2.side z)
    (ψ0 : NodeMapIso ch.W1.piece sp.W1.piece)
    (hψ0_otn : ∀ z hz, (ψ0.e (su.msA.M'.toMap.splitIn ch.W1.hM.1 ch.W1.hχ ch.W1.C ch.W1.isCycle ch.W1.side z hz)).1 = sp.W1.otn.getD z.1 0)
    (hψ0_bdry : (ψ0.e (su.msA.M'.toMap.splitBdryFlag ch.W1.hM.1 ch.W1.hχ ch.W1.C ch.W1.isCycle ch.W1.side)).1 = sp.W1.bdry)
    (ψ1 : NodeMapIso ch.S1.piece sp.S1.piece)
    (hψ1_otn : ∀ z hz, (ψ1.e (su.msR.M'.toMap.splitIn ch.S1.hM.1 ch.S1.hχ ch.S1.C ch.S1.isCycle ch.S1.side z hz)).1 = sp.S1.otn.getD z.1 0)
    (hψ1_bdry : (ψ1.e (su.msR.M'.toMap.splitBdryFlag ch.S1.hM.1 ch.S1.hχ ch.S1.C ch.S1.isCycle ch.S1.side)).1 = sp.S1.bdry)
    (ψ2 : NodeMapIso ch.W2.piece sp.W2.piece)
    (hψ2_otn : ∀ z hz, (ψ2.e (su.msA.M'.toMap.splitIn ch.W2.hM.1 ch.W2.hχ ch.W2.C ch.W2.isCycle ch.W2.side z hz)).1 = sp.W2.otn.getD z.1 0)
    (hψ2_bdry : (ψ2.e (su.msA.M'.toMap.splitBdryFlag ch.W2.hM.1 ch.W2.hχ ch.W2.C ch.W2.isCycle ch.W2.side)).1 = sp.W2.bdry)
    (ψ3 : NodeMapIso ch.S2.piece sp.S2.piece)
    (hψ3_otn : ∀ z hz, (ψ3.e (su.msR.M'.toMap.splitIn ch.S2.hM.1 ch.S2.hχ ch.S2.C ch.S2.isCycle ch.S2.side z hz)).1 = sp.S2.otn.getD z.1 0)
    (hψ3_bdry : (ψ3.e (su.msR.M'.toMap.splitBdryFlag ch.S2.hM.1 ch.S2.hχ ch.S2.C ch.S2.isCycle ch.S2.side)).1 = sp.S2.bdry)
    (hup : LetterCrossPasteSpec cr rc2 rf sp) :
    Nonempty (LetterCrossSphereMapData su ch sp) := by
  -- 1. Build `X : ch.PieceRing` directly on `letterRing4SkelDet`.
  obtain ⟨X, r0, r1, r2, r3, hr0, hr1, hr2, hr3, hXB, hXfs, hv0, hv1, hv2, hv3,
    hXg0, hXg1, hXg2, hXg3⟩ := pieceRing_of_skelDet su ch
  -- Align the skeleton arguments with `ch.labels`.
  have hfirst_of : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {pc : LetterCrossChordDet}
      {W : LetterChord M f Ω}, pc.Matches W → pc.nds.getD 0 0 = Ω[W.i₁]'W.hi₁ := fun {M f Ω pc W} h => by
    rw [h.2.1, List.getD_eq_getElem _ _ (by have := W.hlen; wr_omega), W.hfirst]
  have hlast_of : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {pc : LetterCrossChordDet}
      {W : LetterChord M f Ω}, pc.Matches W → pc.nds.getLastD 0 = Ω[W.i₂]'W.hi₂ := fun {M f Ω pc W} h => by
    have hlt : W.Φ.length < W.nds.length := by have := W.hlen; wr_omega
    rw [h.2.1, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, W.hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hlt]
    exact W.hlast
  have hgetIdx : ∀ {l : List ℕ} {i v : ℕ} (hi : i < l.length), i = l.idxOf v → l[i]'hi = v := by
    intro l i v hi h; subst h; exact List.getElem_idxOf hi
  have hW1_0 : sp.W1.nds.getD 0 0 = su.wY su.aS := (hfirst_of hW1_m).trans (hgetIdx ch.W1.hi₁ ch.W1_i₁)
  have hW1_L : sp.W1.nds.getLastD 0 = su.wX su.bS := (hlast_of hW1_m).trans (hgetIdx ch.W1.hi₂ ch.W1_i₂)
  have hS1_0 : sp.S1.nds.getD 0 0 = su.cX su.aS := (hfirst_of hS1_m).trans (hgetIdx ch.S1.hi₁ ch.S1_i₁)
  have hS1_L : sp.S1.nds.getLastD 0 = su.cY su.aS := (hlast_of hS1_m).trans (hgetIdx ch.S1.hi₂ ch.S1_i₂)
  have hW2_0 : sp.W2.nds.getD 0 0 = su.wX su.aS := (hfirst_of hW2_m).trans (hgetIdx ch.W2.hi₁ ch.W2_i₁)
  have hW2_L : sp.W2.nds.getLastD 0 = su.wY su.bS := (hlast_of hW2_m).trans (hgetIdx ch.W2.hi₂ ch.W2_i₂)
  have hS2_0 : sp.S2.nds.getD 0 0 = su.cY su.bS := (hfirst_of hS2_m).trans (hgetIdx ch.S2.hi₁ ch.S2_i₁)
  have hS2_L : sp.S2.nds.getLastD 0 = su.cX su.bS := (hlast_of hS2_m).trans (hgetIdx ch.S2.hi₂ ch.S2_i₂)
  have hW1_mid : sp.W1.nds.tail.dropLast = ch.W1.mid := by
    rw [hW1_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.W1]
  have hS1_mid : sp.S1.nds.tail.dropLast = ch.S1.mid := by
    rw [hS1_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.S1]
  have hW2_mid : sp.W2.nds.tail.dropLast = ch.W2.mid := by
    rw [hW2_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.W2]
  have hS2_mid : sp.S2.nds.tail.dropLast = ch.S2.mid := by
    rw [hS2_m.2.1, ← letterChord_mid_eq_tail_dropLast ch.S2]
  -- Align the four sealing-face flags `g0..g3` with `(ψi.e (X.g i)).1`.
  have hbd0_lt : sp.W1.bdry < sp.W1.piece.F := hψ0_bdry ▸ (ψ0.e ch.W1.bdry).2
  have hbd1_lt : sp.S1.bdry < sp.S1.piece.F := hψ1_bdry ▸ (ψ1.e ch.S1.bdry).2
  have hbd2_lt : sp.W2.bdry < sp.W2.piece.F := hψ2_bdry ▸ (ψ2.e ch.W2.bdry).2
  have hbd3_lt : sp.S2.bdry < sp.S2.piece.F := hψ3_bdry ▸ (ψ3.e ch.S2.bdry).2
  have hbd0_eq : (⟨sp.W1.bdry, hbd0_lt⟩ : Fin sp.W1.piece.F) = ψ0.e ch.W1.bdry :=
    Fin.ext hψ0_bdry.symm
  have hbd1_eq : (⟨sp.S1.bdry, hbd1_lt⟩ : Fin sp.S1.piece.F) = ψ1.e ch.S1.bdry :=
    Fin.ext hψ1_bdry.symm
  have hbd2_eq : (⟨sp.W2.bdry, hbd2_lt⟩ : Fin sp.W2.piece.F) = ψ2.e ch.W2.bdry :=
    Fin.ext hψ2_bdry.symm
  have hbd3_eq : (⟨sp.S2.bdry, hbd3_lt⟩ : Fin sp.S2.piece.F) = ψ3.e ch.S2.bdry :=
    Fin.ext hψ3_bdry.symm
  have hfl_bdry : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (c0 : LetterChord M f Ω),
      c0.piece.faceLabs c0.bdry = c0.ν.map some := fun c0 => by
    have h := (c0.piece_face 0).2.2.2; rw [List.rotate_zero] at h; exact h
  have hrot0 : lcFindFaceRot sp.W1.piece ⟨sp.W1.bdry, hbd0_lt⟩ sp.W1.piece.F rc2.xR = r0 := by
    rw [hbd0_eq, hxR_eq, ← hv0]
    exact lcFindFaceRot_spec (ψ0.isValid_iff.mp ch.W1.piece_valid)
      ((ψ0.faceLabs_eq ch.W1.bdry).trans (hfl_bdry ch.W1)) ch.W1.ν_nodup hr0
  have hrot1 : lcFindFaceRot sp.S1.piece ⟨sp.S1.bdry, hbd1_lt⟩ sp.S1.piece.F rc2.y1 = r1 := by
    rw [hbd1_eq, hy1_eq, ← hv1]
    exact lcFindFaceRot_spec (ψ1.isValid_iff.mp ch.S1.piece_valid)
      ((ψ1.faceLabs_eq ch.S1.bdry).trans (hfl_bdry ch.S1)) ch.S1.ν_nodup hr1
  have hrot2 : lcFindFaceRot sp.W2.piece ⟨sp.W2.bdry, hbd2_lt⟩ sp.W2.piece.F rc2.x1 = r2 := by
    rw [hbd2_eq, hx1_eq, ← hv2]
    exact lcFindFaceRot_spec (ψ2.isValid_iff.mp ch.W2.piece_valid)
      ((ψ2.faceLabs_eq ch.W2.bdry).trans (hfl_bdry ch.W2)) ch.W2.ν_nodup hr2
  have hrot3 : lcFindFaceRot sp.S2.piece ⟨sp.S2.bdry, hbd3_lt⟩ sp.S2.piece.F rc2.yR = r3 := by
    rw [hbd3_eq, hyR_eq, ← hv3]
    exact lcFindFaceRot_spec (ψ3.isValid_iff.mp ch.S2.piece_valid)
      ((ψ3.faceLabs_eq ch.S2.bdry).trans (hfl_bdry ch.S2)) ch.S2.ν_nodup hr3
  have hg0_eq : (if h : sp.W1.bdry < sp.W1.piece.F then
      (sp.W1.piece.faceStep^[lcFindFaceRot sp.W1.piece ⟨sp.W1.bdry, h⟩ sp.W1.piece.F rc2.xR]
        ⟨sp.W1.bdry, h⟩).1 else 0) = (ψ0.e (X.g 0)).1 := by
    rw [dite_eq_left hbd0_lt, hrot0, hbd0_eq, hXg0, ψ0.map_faceStep_iter]
  have hg1_eq : (if h : sp.S1.bdry < sp.S1.piece.F then
      (sp.S1.piece.faceStep^[lcFindFaceRot sp.S1.piece ⟨sp.S1.bdry, h⟩ sp.S1.piece.F rc2.y1]
        ⟨sp.S1.bdry, h⟩).1 else 0) = (ψ1.e (X.g 1)).1 := by
    rw [dite_eq_left hbd1_lt, hrot1, hbd1_eq, hXg1, ψ1.map_faceStep_iter]
  have hg2_eq : (if h : sp.W2.bdry < sp.W2.piece.F then
      (sp.W2.piece.t1 (sp.W2.piece.faceStep^[lcFindFaceRot sp.W2.piece ⟨sp.W2.bdry, h⟩ sp.W2.piece.F rc2.x1]
        ⟨sp.W2.bdry, h⟩)).1 else 0) = (ψ2.e (X.g 2)).1 := by
    rw [dite_eq_left hbd2_lt, hrot2, hbd2_eq, hXg2, ψ2.map_faceStep_iter, ψ2.map_t1]
  have hg3_eq : (if h : sp.S2.bdry < sp.S2.piece.F then
      (sp.S2.piece.t1 (sp.S2.piece.faceStep^[lcFindFaceRot sp.S2.piece ⟨sp.S2.bdry, h⟩ sp.S2.piece.F rc2.yR]
        ⟨sp.S2.bdry, h⟩)).1 else 0) = (ψ3.e (X.g 3)).1 := by
    rw [dite_eq_left hbd3_lt, hrot3, hbd3_eq, hXg3, ψ3.map_faceStep_iter, ψ3.map_t1]
  -- Extract the 4 paste steps and kept-cell records from `hup`.
  obtain ⟨P1, l1, r1f, P2, l2, r2f, P3, l3, r3f, A_sph, l4, r4f,
    hp1, hp2, hp3, hp4, hAsph_eq, hfOpen_eq, hfOut_eq, hsphCells_eq, hsphFaceAs_eq,
    hsphFaceBs_eq, hsphChord_eq⟩ := hup
  have hB4_eq : letterRing4SkelDet rc2.xR rc2.y1 rc2.x1 rc2.yR
      (sp.Xb.getD (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0))) 0)
      (sp.Yb.getD (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0))) 0)
      (sp.Xb.getD (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0))) 0)
      (sp.Yb.getD (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0))) 0)
      sp.inG1 rc2.inL sp.inG2.reverse rc2.inR.reverse
      (lcSlice sp.Yb (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)) + 1)
        (sp.Yb.idxOf (sp.W1.nds.getD 0 0) + 1) ++ sp.W1.nds.tail.dropLast ++
        lcSlice sp.Xb (sp.Xb.idxOf (sp.W1.nds.getLastD 0))
          (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)))).reverse
      (lcSlice sp.Xb (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)) + 1)
        (sp.Xb.idxOf (sp.S1.nds.getD 0 0) + 1) ++ sp.S1.nds.tail.dropLast ++
        (lcSlice sp.Yb (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0)) + 1)
          (sp.Yb.idxOf (sp.S1.nds.getLastD 0) + 1)).reverse).reverse
      (lcSlice sp.Xb (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0)) + 1)
        (sp.Xb.idxOf (sp.W2.nds.getD 0 0) + 1) ++ sp.W2.nds.tail.dropLast ++
        lcSlice sp.Yb (sp.Yb.idxOf (sp.W2.nds.getLastD 0))
          (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0))))
      ((lcSlice sp.Xb (sp.Xb.idxOf (sp.S2.nds.getLastD 0))
          (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)))).reverse ++
        sp.S2.nds.tail.dropLast.reverse ++
        lcSlice sp.Yb (sp.Yb.idxOf (sp.S2.nds.getD 0 0))
          (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)))).reverse
      (lcSlice sp.Xb (max (sp.Xb.idxOf (sp.W1.nds.getLastD 0)) (sp.Xb.idxOf (sp.S2.nds.getLastD 0)) + 1)
        (sp.Xb.length - 1)).reverse
      (lcSlice sp.Yb 1 (min (sp.Yb.idxOf (sp.W1.nds.getD 0 0)) (sp.Yb.idxOf (sp.S1.nds.getLastD 0))))
      (lcSlice sp.Xb 1 (min (sp.Xb.idxOf (sp.W2.nds.getD 0 0)) (sp.Xb.idxOf (sp.S1.nds.getD 0 0))))
      (lcSlice sp.Yb (max (sp.Yb.idxOf (sp.W2.nds.getLastD 0)) (sp.Yb.idxOf (sp.S2.nds.getD 0 0)) + 1)
        (sp.Yb.length - 1)).reverse = X.B := by
    rw [hXB, hxR_eq, hy1_eq, hx1_eq, hyR_eq, hXb_eq, hYb_eq, hinG1_eq, hinG2_eq, hinL_eq, hinR_eq,
      hW1_0, hW1_L, hS1_0, hS1_L, hW2_0, hW2_L, hS2_0, hS2_L, hW1_mid, hS1_mid, hW2_mid, hS2_mid]
    rfl
  -- 2. Four concrete paste steps matching `X.toChordRing.toRing.build 0..4`.
  let D := X.toChordRing.toRing
  let S0 := D.build 0 (by wr_omega)
  let S1 := D.build 1 (by wr_omega)
  let S2 := D.build 2 (by wr_omega)
  let S3 := D.build 3 (by wr_omega)
  let S4 := D.build 4 (by wr_omega)
  have hfs0 : (D.fs 0).1 = 0 := hXfs 0
  have hfs1 : (D.fs 1).1 = 16 := hXfs 1
  have hfs2 : (D.q 0).1 = 2 := hXfs 2
  have hfs3 : (D.q 1).1 = 6 := hXfs 3
  have hfs4 : (D.q 2).1 = 10 := hXfs 4
  have hfs5 : (D.q 3).1 = 14 := hXfs 5
  have hp1' : lcPasteNDet X.B sp.W1.piece (S0.x1 (by wr_omega)).1 (ψ0.e (X.g 0)).1 =
      (P1, l1, r1f) := by
    have hx : (S0.x1 (by wr_omega)).1 = 2 := hfs2
    rw [hx, ← hB4_eq, ← hg0_eq]; exact hp1
  obtain ⟨e1, he1L, he1R⟩ := letterRing_pasteStep_iso (NodeMapIso.ofEq rfl : NodeMapIso S0.A X.B)
    ψ0 rfl rfl S0.valid.1 (D.hP 0).1 X.hB.1 (ψ0.isValid_iff.mp ch.W1.piece_valid).1
    (S0.x1_faceLength (by wr_omega)) (D.hg_simple 0) (S0.pasteMap_pos (by wr_omega)) hp1'
  have hS1_B : ∀ a : Fin D.B.F, ¬ D.glued 1 a → (e1.e (S1.liftB.f a)).1 = l1 a.1 := fun a ha => by
    obtain ⟨_, h2⟩ := S0.not_x1_of_not_glued_succ (by wr_omega) ha
    exact he1L (S0.liftB.f a) h2
  have hp2' : lcPasteNDet P1 sp.S1.piece (e1.e (S1.x1 (by wr_omega))).1 (ψ1.e (X.g 1)).1 =
      (P2, l2, r2f) := by
    have hx : (e1.e (S1.x1 (by wr_omega))).1 = l1 6 :=
      (hS1_B (D.q 1) (D.not_glued_self (j := 1) (by wr_omega))).trans (congrArg l1 hfs3)
    rw [hx, ← hg1_eq]; exact hp2
  obtain ⟨e2, he2L, he2R⟩ := letterRing_pasteStep_iso e1 ψ1 rfl rfl
    S1.valid.1 (D.hP 1).1 (e1.toMapIso.isClosed_iff.mp S1.valid.1)
    (ψ1.isValid_iff.mp ch.S1.piece_valid).1
    (S1.x1_faceLength (by wr_omega)) (D.hg_simple 1) (S1.pasteMap_pos (by wr_omega)) hp2'
  have hS2_B : ∀ a : Fin D.B.F, ¬ D.glued 2 a → (e2.e (S2.liftB.f a)).1 = l2 (l1 a.1) := fun a ha => by
    obtain ⟨h1, h2⟩ := S1.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he2L (S1.liftB.f a) h2).trans (congrArg l2 (hS1_B a h1))
  have hp3' : lcPasteNDet P2 sp.W2.piece (e2.e (S2.x1 (by wr_omega))).1 (ψ2.e (X.g 2)).1 =
      (P3, l3, r3f) := by
    have hx : (e2.e (S2.x1 (by wr_omega))).1 = l2 (l1 10) :=
      (hS2_B (D.q 2) (D.not_glued_self (j := 2) (by wr_omega))).trans
        (congrArg (fun x => l2 (l1 x)) hfs4)
    rw [hx, ← hg2_eq]; exact hp3
  obtain ⟨e3, he3L, he3R⟩ := letterRing_pasteStep_iso e2 ψ2 rfl rfl
    S2.valid.1 (D.hP 2).1 (e2.toMapIso.isClosed_iff.mp S2.valid.1)
    (ψ2.isValid_iff.mp ch.W2.piece_valid).1
    (S2.x1_faceLength (by wr_omega)) (D.hg_simple 2) (S2.pasteMap_pos (by wr_omega)) hp3'
  have hS3_B : ∀ a : Fin D.B.F, ¬ D.glued 3 a → (e3.e (S3.liftB.f a)).1 = l3 (l2 (l1 a.1)) :=
    fun a ha => by
      obtain ⟨h1, h2⟩ := S2.not_x1_of_not_glued_succ (by wr_omega) ha
      exact (he3L (S2.liftB.f a) h2).trans (congrArg l3 (hS2_B a h1))
  have hp4' : lcPasteNDet P3 sp.S2.piece (e3.e (S3.x1 (by wr_omega))).1 (ψ3.e (X.g 3)).1 =
      (A_sph, l4, r4f) := by
    have hx : (e3.e (S3.x1 (by wr_omega))).1 = l3 (l2 (l1 14)) :=
      (hS3_B (D.q 3) (D.not_glued_self (j := 3) (by wr_omega))).trans
        (congrArg (fun x => l3 (l2 (l1 x))) hfs5)
    rw [hx, ← hg3_eq]; exact hp4
  obtain ⟨e4, he4L, he4R⟩ := letterRing_pasteStep_iso e3 ψ3 rfl rfl
    S3.valid.1 (D.hP 3).1 (e3.toMapIso.isClosed_iff.mp S3.valid.1)
    (ψ3.isValid_iff.mp ch.S2.piece_valid).1
    (S3.x1_faceLength (by wr_omega)) (D.hg_simple 3) (S3.pasteMap_pos (by wr_omega)) hp4'
  have hS4_B : ∀ a : Fin D.B.F, ¬ D.glued 4 a →
      (e4.e (S4.liftB.f a)).1 = l4 (l3 (l2 (l1 a.1))) := fun a ha => by
    obtain ⟨h1, h2⟩ := S3.not_x1_of_not_glued_succ (by wr_omega) ha
    exact (he4L (S3.liftB.f a) h2).trans (congrArg l4 (hS3_B a h1))
  let e4' : NodeMapIso D.fin.A sp.A_sph := e4.trans (NodeMapIso.ofEq hAsph_eq.symm)
  let e : NodeMapIso sp.A_sph D.fin.A := e4'.symm
  have he_symm_val : ∀ z : Fin D.fin.A.F, (e.symm.e z).1 = (e4.e z).1 :=
    ofEq_trans_symm_val e4 hAsph_eq.symm
  have hng_fo : ¬ D.glued 4 (D.fs 0) := fun ⟨i, _, hq⟩ => by
    have := congrArg Fin.val (D.hfs_ne _ _ hq); simp at this
  have hng_ft : ¬ D.glued 4 (D.fs 1) := fun ⟨i, _, hq⟩ => by
    have := congrArg Fin.val (D.hfs_ne _ _ hq); simp at this
  have hfo_val : (e.symm.e D.fo).1 = sp.fOpen := by
    rw [he_symm_val, hS4_B (D.fs 0) hng_fo, hfs0, hfOpen_eq]
  have hft_val : (e.symm.e D.ft).1 = sp.fOut := by
    rw [he_symm_val, hS4_B (D.fs 1) hng_ft, hfs1, hfOut_eq]
  have hfOpen_lt : sp.fOpen < sp.A_sph.F := hfo_val ▸ (e.symm.e D.fo).2
  have hfOut_lt : sp.fOut < sp.A_sph.F := hft_val ▸ (e.symm.e D.ft).2
  have hfo : e.e ⟨sp.fOpen, hfOpen_lt⟩ = D.fo := by
    have : (⟨sp.fOpen, hfOpen_lt⟩ : Fin sp.A_sph.F) = e.symm.e D.fo := Fin.ext hfo_val.symm
    rw [this]; exact e.toMapIso.equiv.apply_symm_apply D.fo
  have hft : e.e ⟨sp.fOut, hfOut_lt⟩ = D.ft := by
    have : (⟨sp.fOut, hfOut_lt⟩ : Fin sp.A_sph.F) = e.symm.e D.ft := Fin.ext hft_val.symm
    rw [this]; exact e.toMapIso.equiv.apply_symm_apply D.ft
  -- 3. Piece lift equations: `e4` sends `X.toChordRing.lift i` to `map0..map3`.
  have hmap0 : ∀ z : Fin su.msA.M'.F, onChosenSide su.msA.M'.toMap ch.W1.C ch.W1.side z →
      (e.symm.e ((X.toChordRing.lift 0).f z)).1 = l4 (l3 (l2 (r1f (sp.W1.otn.getD z.1 0)))) := by
    intro z hz
    have hnb : ¬ (D.P 0).SameFace (D.g 0) (ch.W1.lift.f z) :=
      fun h => ch.W1.lift_not_bdry hz ((X.hg_bdry 0).symm.trans h)
    have h1 : (e1.e ((S1.liftP 0 (by decide)).f (ch.W1.lift.f z))).1 =
        r1f (sp.W1.otn.getD z.1 0) := by
      change (e1.e ((S0.newLiftP (by decide) ⟨0, by decide⟩ (by decide)).f (ch.W1.lift.f z))).1 = _
      exact (congrArg (fun x => (e1.e x).1) (S0.newLiftP_new (by decide) (by decide) (ch.W1.lift.f z))).trans <|
        (he1R _ hnb).trans (by rw [letterSplitLift_f _ _ _ _ hz, hψ0_otn z (Or.inl hz)])
    have h2 : (e2.e ((S2.liftP 0 (by decide)).f (ch.W1.lift.f z))).1 =
        l2 (r1f (sp.W1.otn.getD z.1 0)) :=
      (congrArg (fun x => (e2.e x).1) (S1.newLiftP_old (by decide) 0 (by decide) (by decide) (ch.W1.lift.f z))).trans <|
        (he2L _ (S1.liftP_not_x1 (by decide) 0 (by decide) hnb)).trans (congrArg l2 h1)
    have h3 : (e3.e ((S3.liftP 0 (by decide)).f (ch.W1.lift.f z))).1 =
        l3 (l2 (r1f (sp.W1.otn.getD z.1 0))) :=
      (congrArg (fun x => (e3.e x).1) (S2.newLiftP_old (by decide) 0 (by decide) (by decide) (ch.W1.lift.f z))).trans <|
        (he3L _ (S2.liftP_not_x1 (by decide) 0 (by decide) hnb)).trans (congrArg l3 h2)
    rw [he_symm_val]
    exact (congrArg (fun x => (e4.e x).1) (S3.newLiftP_old (by decide) 0 (by decide) (by decide) (ch.W1.lift.f z))).trans <|
      (he4L _ (S3.liftP_not_x1 (by decide) 0 (by decide) hnb)).trans (congrArg l4 h3)
  have hmap1 : ∀ z : Fin su.msR.M'.F, onChosenSide su.msR.M'.toMap ch.S1.C ch.S1.side z →
      (e.symm.e ((X.toChordRing.lift 1).f z)).1 = l4 (l3 (r2f (sp.S1.otn.getD z.1 0))) := by
    intro z hz
    have hnb : ¬ (D.P 1).SameFace (D.g 1) (ch.S1.lift.f z) :=
      fun h => ch.S1.lift_not_bdry hz ((X.hg_bdry 1).symm.trans h)
    have h2 : (e2.e ((S2.liftP 1 (by decide)).f (ch.S1.lift.f z))).1 =
        r2f (sp.S1.otn.getD z.1 0) := by
      change (e2.e ((S1.newLiftP (by decide) ⟨1, by decide⟩ (by decide)).f (ch.S1.lift.f z))).1 = _
      exact (congrArg (fun x => (e2.e x).1) (S1.newLiftP_new (by decide) (by decide) (ch.S1.lift.f z))).trans <|
        (he2R _ hnb).trans (by rw [letterSplitLift_f _ _ _ _ hz, hψ1_otn z (Or.inl hz)])
    have h3 : (e3.e ((S3.liftP 1 (by decide)).f (ch.S1.lift.f z))).1 =
        l3 (r2f (sp.S1.otn.getD z.1 0)) :=
      (congrArg (fun x => (e3.e x).1) (S2.newLiftP_old (by decide) 1 (by decide) (by decide) (ch.S1.lift.f z))).trans <|
        (he3L _ (S2.liftP_not_x1 (by decide) 1 (by decide) hnb)).trans (congrArg l3 h2)
    rw [he_symm_val]
    exact (congrArg (fun x => (e4.e x).1) (S3.newLiftP_old (by decide) 1 (by decide) (by decide) (ch.S1.lift.f z))).trans <|
      (he4L _ (S3.liftP_not_x1 (by decide) 1 (by decide) hnb)).trans (congrArg l4 h3)
  have hmap2 : ∀ z : Fin su.msA.M'.F, onChosenSide su.msA.M'.toMap ch.W2.C ch.W2.side z →
      (e.symm.e ((X.toChordRing.lift 2).f z)).1 = l4 (r3f (sp.W2.otn.getD z.1 0)) := by
    intro z hz
    have hnb : ¬ (D.P 2).SameFace (D.g 2) (ch.W2.lift.f z) :=
      fun h => ch.W2.lift_not_bdry hz ((X.hg_bdry 2).symm.trans h)
    have h3 : (e3.e ((S3.liftP 2 (by decide)).f (ch.W2.lift.f z))).1 =
        r3f (sp.W2.otn.getD z.1 0) := by
      change (e3.e ((S2.newLiftP (by decide) ⟨2, by decide⟩ (by decide)).f (ch.W2.lift.f z))).1 = _
      exact (congrArg (fun x => (e3.e x).1) (S2.newLiftP_new (by decide) (by decide) (ch.W2.lift.f z))).trans <|
        (he3R _ hnb).trans (by rw [letterSplitLift_f _ _ _ _ hz, hψ2_otn z (Or.inl hz)])
    rw [he_symm_val]
    exact (congrArg (fun x => (e4.e x).1) (S3.newLiftP_old (by decide) 2 (by decide) (by decide) (ch.W2.lift.f z))).trans <|
      (he4L _ (S3.liftP_not_x1 (by decide) 2 (by decide) hnb)).trans (congrArg l4 h3)
  have hmap3 : ∀ z : Fin su.msR.M'.F, onChosenSide su.msR.M'.toMap ch.S2.C ch.S2.side z →
      (e.symm.e ((X.toChordRing.lift 3).f z)).1 = r4f (sp.S2.otn.getD z.1 0) := by
    intro z hz
    have hnb : ¬ (D.P 3).SameFace (D.g 3) (ch.S2.lift.f z) :=
      fun h => ch.S2.lift_not_bdry hz ((X.hg_bdry 3).symm.trans h)
    rw [he_symm_val]
    have hstep : (S3.newLiftP (by wr_omega) 3 (by wr_omega)).f (ch.S2.lift.f z) =
        (S3.liftR (by wr_omega)).f (ch.S2.lift.f z) := S3.newLiftP_new (by wr_omega) (by wr_omega) _
    calc (e4.e ((S3.newLiftP (by wr_omega) 3 (by wr_omega)).f (ch.S2.lift.f z))).1
        = (e4.e ((S3.liftR (by wr_omega)).f (ch.S2.lift.f z))).1 := congrArg (fun x => (e4.e x).1) hstep
      _ = r4f (ψ3.e (ch.S2.lift.f z)).1 := he4R _ hnb
      _ = r4f (sp.S2.otn.getD z.1 0) := by rw [letterSplitLift_f _ _ _ _ hz, hψ3_otn z (Or.inl hz)]
  -- 4. Certify kept-cell records via `letterCrossSphereMap_cells`.
  exact letterCrossSphereMap_cells su ch cr rc2 rf sp X e hfOpen_lt hfOut_lt hfo hft
    (fun z => l4 (l3 (l2 (r1f (sp.W1.otn.getD z 0)))))
    (fun z => l4 (l3 (r2f (sp.S1.otn.getD z 0))))
    (fun z => l4 (r3f (sp.W2.otn.getD z 0)))
    (fun z => r4f (sp.S2.otn.getD z 0))
    hmap0 hmap1 hmap2 hmap3 houter_eq hrect_eq hfaA hfbA hchA hfaR hfbR hchR
    hW1_side hS1_side hW2_side hS2_side
    ⟨hsphCells_eq, hsphFaceAs_eq, hsphFaceBs_eq, hsphChord_eq⟩

/-! ## 4. Main Stage 4c-1 Certification Theorem -/

public section

/-- **Stage 4c-1 certification (`letterCrossSphereMap_cert`):** constructs `X : chc.ch.PieceRing`
directly on `letterRing4SkelDet` and certifies the 4-step cycle paste and kept-cell records of
`letterCrossStage4 idx st`. -/
theorem letterCrossSphereMap_cert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc)
    (cycC : LetterCrossCyclesCert idx hn hs hc_room hK cc st sc rc rfc)
    (chc : LetterCrossChordsCert idx hn hs hc_room hK cc st sc rc rfc) :
    Nonempty (LetterCrossSphereMapData rfc.toSetup chc.ch (letterCrossStage4 idx st)) :=
  letterCrossSphereMap_of rfc.toSetup chc.ch
    (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))
    (letterCrossStage4 idx st)
    (by change (letterCrossCropDet idx).outerCells = sc.ext.rc.outerCells; rw [cc.houterCells_eq, sc.hrc])
    rc.hrectCells rc.hxR rc.hy1 rc.hx1 rc.hyR rc.hinL rc.hinR
    (fun t => by rw [rfc.hfaceAs_A, List.getD_eq_getElem _ _ (by simp; exact t.2), List.getElem_map, List.getElem_finRange]; rfl)
    (fun t => by rw [rfc.hfaceBs_A, List.getD_eq_getElem _ _ (by simp; exact t.2), List.getElem_map, List.getElem_finRange]; rfl)
    (fun t a b ha hb hab => rfc.hchordA t a ha b hb hab)
    (fun t => by rw [rfc.hfaceAs_R, List.getD_eq_getElem _ _ (by simp; exact t.2), List.getElem_map, List.getElem_finRange]; rfl)
    (fun t => by rw [rfc.hfaceBs_R, List.getD_eq_getElem _ _ (by simp; exact t.2), List.getElem_map, List.getElem_finRange]; rfl)
    (fun t a b ha hb hab => rfc.hchordR t a ha b hb hab)
    cycC.hXb cycC.hYb cycC.hinG1 cycC.hinG2
    chc.hW1_m chc.hS1_m chc.hW2_m chc.hS2_m
    chc.hW1_side chc.hS1_side chc.hW2_side chc.hS2_side
    chc.ψ0 chc.hψ0_otn chc.hψ0_bdry chc.ψ1 chc.hψ1_otn chc.hψ1_bdry
    chc.ψ2 chc.hψ2_otn chc.hψ2_bdry chc.ψ3 chc.hψ3_otn chc.hψ3_bdry
    (letterCrossSphereDet_paste_unpack idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)))

end

end MinorDecomp
