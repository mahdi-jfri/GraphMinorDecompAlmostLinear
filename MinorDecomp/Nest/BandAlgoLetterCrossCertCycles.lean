/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossCertRefine
public import MinorDecomp.Nest.Lemma107LetterCrossChords
import MinorDecomp.Nest.BandAlgoLetterHandleArcs
import MinorDecomp.Nest.BandAlgoPlanarCertBand
import all MinorDecomp.Nest.BandAlgoLetterCrossDet
import all MinorDecomp.Nest.BandAlgoCropMath
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4a Certification for Crosscap Lemma 10.7 (`BandAlgoLetterCrossCertCycles`)

Certifies the front end of Stage 4 (`letterCrossSphereDet`):
1. `LetterCrossCycles` contact, arc, and cycle uniqueness (`ax_eq`, `ay_eq`, `arcG_eq`, `arcW_eq`,
   `D_eq`) matching `lastIdxInMask`, `lcCycleArcAvoiding`, `lcMidPath`, and `spliceCycleDet`.
2. Boundary, gap, boundary, rotated-hole flag, chord-piece inputs, and level-cycle certification
   (`letterCrossCycles_cert`) tying `letterCrossSphereDet`'s `Xb`, `Yb`, `inG1`, `inG2`, `Ωc`, `Λ`,
   `fa`, `W1`, `S1`, `W2`, `S2`, and `D` to `rfc.toSetup`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. Contacts, Arcs, and Level Cycles for `LetterCrossCycles` -/

/-- The cycle of level `i` of a crosscap band: cycle `g + 1 + i`. -/
abbrev letterCrossLevelRing {s n : ℕ} {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (i : Fin (3 * n + 3)) : Fin s :=
  ⟨g.1 + 1 + i.1, by have := i.2; wr_omega⟩

namespace LetterCrossCycles

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s n : ℕ} {hn : 10 ≤ n} {C : Fin s → Cycle}
  {hN : T.IsNest hR C} {g : Fin s} {hg_room : g.1 + 3 * n + 3 < s}
  {rc : RingCropData T hR arcChoice hN g} {radX radY : Fin (8 * n) → Path}
  {bx by_ : Fin (8 * n) → ℕ} {hbx : ∀ k, bx k + 1 < (radX k).verts.length}
  {hby : ∀ k, by_ k + 1 < (radY k).verts.length} {railSub : Fin (8 * n) → Path}
  {E_rect : Set ℕ} {g1 g2 : ℕ} {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (cyc : LetterCrossCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby railSub
    E_rect radG1 radG2)

/-- The `X` contact of path `k` with the cycle of level `i` matches `lastIdxInMask`. -/
theorem ax_eq (hXorth : ∀ k (r : Fin s), IsOrthogonalToCycle (radX k) (C r))
    (hXlen : ∀ k, (radX k).edges.length + 1 = (radX k).verts.length)
    (i : Fin (3 * n + 3)) (k : Fin (8 * n)) :
    lastIdxInMask (markListMask S.graph.n (C (letterCrossLevelRing hg_room i)).verts)
      (radX k).verts = cyc.ax i k := by
  have hax := cyc.hax i k
  have hbxk := hbx k
  refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
    (hXorth k _) (hXlen k) (by wr_omega) (cyc.hax_C i k) fun he hC => ?_
  refine (cyc.hmid i k).2.2.2.2.2.2 _ ?_ hC
  simp only [letterMid, Path.append, Path.subpath, List.append_assoc, List.mem_append,
    List.mem_map, List.mem_range]
  refine Or.inl ⟨0, by wr_omega, ?_⟩
  rw [Nat.add_zero, List.getD_eq_getElem _ _ he]

/-- The `Y` contact of path `k` with the cycle of level `i` matches `lastIdxInMask`. -/
theorem ay_eq (hYorth : ∀ k (r : Fin s), IsOrthogonalToCycle (radY k) (C r))
    (hYlen : ∀ k, (radY k).edges.length + 1 = (radY k).verts.length)
    (i : Fin (3 * n + 3)) (k : Fin (8 * n)) :
    lastIdxInMask (markListMask S.graph.n (C (letterCrossLevelRing hg_room i)).verts)
      (radY k).verts = cyc.ay i k := by
  have hay := cyc.hay i k
  have hbyk := hby k
  refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
    (hYorth k _) (hYlen k) (by wr_omega) (cyc.hay_C i k) fun he hC => ?_
  refine (cyc.hmid i k).2.2.2.2.2.2 _ ?_ hC
  simp only [letterMid, Path.append, Path.subpath, Path.reverse, List.append_assoc,
    List.mem_append, List.mem_map, List.mem_range, List.mem_reverse]
  refine Or.inr (Or.inr ⟨0, by wr_omega, ?_⟩)
  rw [Nat.add_zero, List.getD_eq_getElem _ _ he]

private theorem first_mem {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  unfold Path.first
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil h
  rw [hxl]; exact List.mem_cons_self

private theorem last_mem {P : Path} (h : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

/-- The first gap arc `arcG i` matches `lcCycleArcAvoiding`. -/
theorem arcG_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    let uA := (radX a).verts.getD (cyc.ax i a) 0
    let vA := (radY a).verts.getD (cyc.ay i a) 0
    let uB := (radX b).verts.getD (cyc.ax i b) 0
    let vB := (radY b).verts.getD (cyc.ay i b) 0
    lcCycleArcAvoiding (C (letterCrossLevelRing hg_room i)) uB vA [uA, vB] = cyc.arcG i := by
  intro a b uA vA uB vB
  obtain ⟨hpG, -, hfG, hlG, hvG, heG⟩ := cyc.harcG i
  obtain ⟨hpW, -, hfW, hlW, hvW, -⟩ := cyc.harcW i
  have huA : uA = (cyc.arcW i).last := by
    dsimp only [uA]; rw [List.getD_eq_getElem _ _ (by have := cyc.hax i a; have := hbx a; wr_omega)]
    exact hlW.symm
  have hvA : vA = (cyc.arcG i).last := by
    dsimp only [vA]; rw [List.getD_eq_getElem _ _ (by have := cyc.hay i a; have := hby a; wr_omega)]
    exact hlG.symm
  have huB : uB = (cyc.arcG i).first := by
    dsimp only [uB]; rw [List.getD_eq_getElem _ _ (by have := cyc.hax i b; have := hbx b; wr_omega)]
    exact hfG.symm
  have hvB : vB = (cyc.arcW i).first := by
    dsimp only [vB]; rw [List.getD_eq_getElem _ _ (by have := cyc.hay i b; have := hby b; wr_omega)]
    exact hfW.symm
  rw [huB, hvA]
  refine lcCycleArcAvoiding_eq (hN.grounded _).1 hpG hvG heG ?_ (w := uA) (by simp)
    (by rw [huA]; exact hvW _ (last_mem hpW.1))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [huA]; exact fun h => Set.disjoint_left.mp (cyc.harc_disj i) h (last_mem hpW.1)
  · rw [hvB]; exact fun h => Set.disjoint_left.mp (cyc.harc_disj i) h (first_mem hpW.1)

/-- The second gap arc `arcW i` matches `lcCycleArcAvoiding`. -/
theorem arcW_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    let uA := (radX a).verts.getD (cyc.ax i a) 0
    let vA := (radY a).verts.getD (cyc.ay i a) 0
    let uB := (radX b).verts.getD (cyc.ax i b) 0
    let vB := (radY b).verts.getD (cyc.ay i b) 0
    lcCycleArcAvoiding (C (letterCrossLevelRing hg_room i)) vB uA [uB, vA] = cyc.arcW i := by
  intro a b uA vA uB vB
  obtain ⟨hpG, -, hfG, hlG, hvG, -⟩ := cyc.harcG i
  obtain ⟨hpW, -, hfW, hlW, hvW, heW⟩ := cyc.harcW i
  have huA : uA = (cyc.arcW i).last := by
    dsimp only [uA]; rw [List.getD_eq_getElem _ _ (by have := cyc.hax i a; have := hbx a; wr_omega)]
    exact hlW.symm
  have hvA : vA = (cyc.arcG i).last := by
    dsimp only [vA]; rw [List.getD_eq_getElem _ _ (by have := cyc.hay i a; have := hby a; wr_omega)]
    exact hlG.symm
  have huB : uB = (cyc.arcG i).first := by
    dsimp only [uB]; rw [List.getD_eq_getElem _ _ (by have := cyc.hax i b; have := hbx b; wr_omega)]
    exact hfG.symm
  have hvB : vB = (cyc.arcW i).first := by
    dsimp only [vB]; rw [List.getD_eq_getElem _ _ (by have := cyc.hay i b; have := hby b; wr_omega)]
    exact hfW.symm
  rw [hvB, huA]
  refine lcCycleArcAvoiding_eq (hN.grounded _).1 hpW hvW heW ?_ (w := uB) (by simp)
    (by rw [huB]; exact hvG _ (first_mem hpG.1))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [huB]; exact fun h => Set.disjoint_left.mp (cyc.harc_disj i) (first_mem hpG.1) h
  · rw [hvA]; exact fun h => Set.disjoint_left.mp (cyc.harc_disj i) (last_mem hpG.1) h

/-- The glued level cycle `D i` matches `spliceCycleDet` and `lcMidPath`. -/
theorem D_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    let mid (k : Fin (8 * n)) : Path :=
      lcMidPath (radX k) (cyc.ax i k) (bx k) (rc.emb.pushPath (railSub k))
        (radY k) (cyc.ay i k) (by_ k)
    spliceCycleDet [mid a, (cyc.arcG i).reverse, mid b, cyc.arcW i] = cyc.D i :=
  (cyc.hD_eq i).symm

end LetterCrossCycles

/-! ## 2. List Rotation and Mask Helpers -/

private lemma markListMask_getD_eq_one_iff (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 1 ↔ i ∈ ls := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp [h]

private lemma rotate_split_from_inG2 {Ω : List ℕ} (hnd : Ω.Nodup) {shift x1 y1 x0 : ℕ}
    {Xb_tail inG1 Yb_tail inG2 : List ℕ}
    (hrot : Ω.rotate shift = (x1 :: Xb_tail) ++ inG1 ++ (y1 :: Yb_tail) ++ inG2)
    (hx0 : x0 ∈ inG2) :
    let L := Ω.rotate (Ω.idxOf x0)
    let a0 := L.idxOf x1
    let b0 := L.idxOf y1
    let Xb := x1 :: Xb_tail
    let Yb := y1 :: Yb_tail
    shift % Ω.length = Ω.idxOf x1 ∧
    (L.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length)) = inG1 ∧
    (L.drop (b0 + Yb.length)) ++ (L.take a0) = inG2 := by
  intro L a0 b0 Xb Yb
  have hpos : 0 < Ω.length := by
    have := congrArg List.length hrot; simp at this; wr_omega
  have hget0 : (Ω.rotate shift)[0]'(by rw [List.length_rotate]; exact hpos) = x1 := by
    simp [hrot]
  rw [List.getElem_rotate, Nat.zero_add] at hget0
  have hx1_mem : x1 ∈ Ω := hget0 ▸ List.getElem_mem (Nat.mod_lt shift hpos)
  have hix1_lt : Ω.idxOf x1 < Ω.length := List.idxOf_lt_length_iff.mpr hx1_mem
  have hmod_x1 : shift % Ω.length = Ω.idxOf x1 :=
    hnd.getElem_inj_iff.mp (hget0.trans (List.getElem_idxOf hix1_lt).symm)
  obtain ⟨g2a, g2b, hg2⟩ := List.mem_iff_append.mp hx0
  have hS : Ω.rotate shift = (Xb ++ inG1 ++ Yb ++ g2a) ++ (x0 :: g2b) := by
    rw [hrot, hg2]; simp [Xb, Yb, List.append_assoc]
  wr_set k := (Xb ++ inG1 ++ Yb ++ g2a).length
  have hSk : Ω.rotate (shift + k) = (x0 :: g2b) ++ (Xb ++ inG1 ++ Yb ++ g2a) := by
    rw [← List.rotate_rotate, hS, List.rotate_append_length_eq]
  have hget_x0 : (Ω.rotate (shift + k))[0]'(by rw [List.length_rotate]; exact hpos) = x0 := by
    simp [hSk]
  rw [List.getElem_rotate, Nat.zero_add] at hget_x0
  have hx0_mem : x0 ∈ Ω := hget_x0 ▸ List.getElem_mem (Nat.mod_lt (shift + k) hpos)
  have hix0_lt : Ω.idxOf x0 < Ω.length := List.idxOf_lt_length_iff.mpr hx0_mem
  have hmod_x0 : (shift + k) % Ω.length = Ω.idxOf x0 :=
    hnd.getElem_inj_iff.mp (hget_x0.trans (List.getElem_idxOf hix0_lt).symm)
  have hL : L = (x0 :: g2b) ++ Xb ++ inG1 ++ Yb ++ g2a := by
    dsimp only [L]
    rw [← hmod_x0, List.rotate_mod, hSk]
    simp [List.append_assoc]
  have hL_nd : L.Nodup := List.nodup_rotate.mpr hnd
  have ha0 : a0 = (x0 :: g2b).length := by
    have hL1 : L = (x0 :: g2b) ++ (x1 :: (Xb_tail ++ inG1 ++ Yb ++ g2a)) := by
      rw [hL]; simp [Xb, List.append_assoc]
    have hlt : (x0 :: g2b).length < L.length := by rw [hL1]; simp
    have hget : L[(x0 :: g2b).length]'hlt = x1 := by
      have h := List.getElem_append_right (as := x0 :: g2b)
        (bs := x1 :: (Xb_tail ++ inG1 ++ Yb ++ g2a)) (i := (x0 :: g2b).length)
        (h₁ := le_refl _) (h₂ := by rw [hL1] at hlt; exact hlt)
      simp [hL1]
    have := List.Nodup.idxOf_getElem hL_nd (x0 :: g2b).length hlt
    rwa [hget] at this
  have hb0 : b0 = (x0 :: g2b).length + Xb.length + inG1.length := by
    have hL2 : L = ((x0 :: g2b) ++ Xb ++ inG1) ++ (y1 :: (Yb_tail ++ g2a)) := by
      rw [hL]; simp [Yb, List.append_assoc]
    have hlen : ((x0 :: g2b) ++ Xb ++ inG1).length = (x0 :: g2b).length + Xb.length + inG1.length := by
      simp [List.length_append]; wr_omega
    have hlt : ((x0 :: g2b) ++ Xb ++ inG1).length < L.length := by rw [hL2]; simp
    have hget : L[((x0 :: g2b) ++ Xb ++ inG1).length]'hlt = y1 := by
      have h := List.getElem_append_right (as := (x0 :: g2b) ++ Xb ++ inG1)
        (bs := y1 :: (Yb_tail ++ g2a)) (i := ((x0 :: g2b) ++ Xb ++ inG1).length)
        (h₁ := le_refl _) (h₂ := by rw [hL2] at hlt; exact hlt)
      simp [hL2]
    have := List.Nodup.idxOf_getElem hL_nd ((x0 :: g2b) ++ Xb ++ inG1).length hlt
    rw [hget, hlen] at this
    exact this
  refine ⟨hmod_x1, ?_, ?_⟩
  · have hsub : b0 - (a0 + Xb.length) = inG1.length := by wr_omega
    rw [hsub, ha0, hL]
    have hL3 : (x0 :: g2b) ++ Xb ++ inG1 ++ Yb ++ g2a = ((x0 :: g2b) ++ Xb) ++ (inG1 ++ (Yb ++ g2a)) := by
      simp [List.append_assoc]
    rw [hL3, show (x0 :: g2b).length + Xb.length = ((x0 :: g2b) ++ Xb).length by simp; wr_omega,
      List.drop_left, List.take_left]
  · rw [hb0, ha0, hL]
    have hL4 : (x0 :: g2b) ++ Xb ++ inG1 ++ Yb ++ g2a =
        ((x0 :: g2b) ++ Xb ++ inG1 ++ Yb) ++ g2a := by simp [List.append_assoc]
    have hL5 : (x0 :: g2b) ++ Xb ++ inG1 ++ Yb ++ g2a =
        (x0 :: g2b) ++ (Xb ++ inG1 ++ Yb ++ g2a) := by simp [List.append_assoc]
    rw [hL4, show (x0 :: g2b).length + Xb.length + inG1.length + Yb.length =
        ((x0 :: g2b) ++ Xb ++ inG1 ++ Yb).length by simp; wr_omega, List.drop_left,
      ← hL4, hL5, List.take_left, hg2]

/-! ## 3. Stage 4a Certificate (`LetterCrossCyclesCert` and `letterCrossCycles_cert`) -/

/-- Stage 4 deterministic sphere output from `(idx, st)`. -/
noncomputable abbrev letterCrossStage4 (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    LetterCrossSphereDet :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  letterCrossSphereDet idx cr rc2 (letterCrossRefineDet cr rc2)

/-- Certified Stage 4a bundle tying the front end of `letterCrossSphereDet` (`Xb`, `Yb`, `inG1`,
`inG2`, `Ωc`, `Λ`, `fa`, `W1`, `S1`, `W2`, `S2`, and `D`) to `rfc.toSetup`. -/
structure LetterCrossCyclesCert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc) where
  hXb : (letterCrossStage4 idx st).Xb = rfc.toSetup.Xb
  hYb : (letterCrossStage4 idx st).Yb = rfc.toSetup.Yb
  hinG1 : (letterCrossStage4 idx st).inG1 = rfc.toSetup.prep.inG1
  hinG2 : (letterCrossStage4 idx st).inG2 = rfc.toSetup.prep.inG2
  hΩc : (letterCrossStage4 idx st).Ωc = rfc.toSetup.Ωc
  hΛ : (letterCrossStage4 idx st).Λ = rfc.toSetup.Λ
  hfa : (letterCrossStage4 idx st).fa = rfc.toSetup.fa.1
  hW1 :
    let rf := letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
    let tr := tracePathDet rfc.toSetup.pathW1 (lcIsNodeFn rfc.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn sc.ext.rc.outerCells idx.S.graph.m) rf.chordA
    (letterCrossStage4 idx st).W1 =
      lcBuildChordPiece rfc.msA.M'.toNodeMap rfc.toSetup.fa.1 rfc.toSetup.Ωc tr.1 tr.2
  hW2 :
    let rf := letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
    let tr := tracePathDet rfc.toSetup.pathW2 (lcIsNodeFn rfc.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn sc.ext.rc.outerCells idx.S.graph.m) rf.chordA
    (letterCrossStage4 idx st).W2 =
      lcBuildChordPiece rfc.msA.M'.toNodeMap rfc.toSetup.fa.1 rfc.toSetup.Ωc tr.1 tr.2
  hS1 :
    let rf := letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
    let tr := tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.aS))
      (lcIsNodeFn rfc.msR.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn (liftRectCells sc.ext.rc rc.prep.rect) idx.S.graph.m) rf.chordR
    (letterCrossStage4 idx st).S1 =
      lcBuildChordPiece rfc.msR.M'.toNodeMap rfc.toSetup.fr.1 rfc.toSetup.Λ tr.1 tr.2
  hS2 :
    let rf := letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
    let tr := tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails rfc.toSetup.bS)).reverse
      (lcIsNodeFn rfc.msR.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn (liftRectCells sc.ext.rc rc.prep.rect) idx.S.graph.m) rf.chordR
    (letterCrossStage4 idx st).S2 =
      lcBuildChordPiece rfc.msR.M'.toNodeMap rfc.toSetup.fr.1 rfc.toSetup.Λ tr.1 tr.2
  hD_len : (letterCrossStage4 idx st).D.length = 3 * idx.n + 2
  hD : ∀ i : Fin (3 * idx.n + 2),
    (letterCrossStage4 idx st).D.getD i.1 ⟨[], []⟩ = rfc.toSetup.cyc.D ⟨i.1, by wr_omega⟩

private lemma crop_x0_eq (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (hr0 : 0 < idx.r) :
    (letterCrossCropDet idx).x0 =
      (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) ⟨0, hr0⟩)).verts[
        sc.ext.bX0 ⟨0, hr0⟩]'(Nat.lt_of_succ_lt (sc.ext.hbX0 ⟨0, hr0⟩)) := by
  have h0K : 0 < idx.K := by have := hK; rw [letterCross_blocks] at this; wr_omega
  have h1 : (letterCrossCropDet idx).x0 =
      (if h : 0 < idx.K then idx.P ⟨0, h⟩ else ⟨[], []⟩).verts.getD
        ((letterCrossCropDet idx).bX0.getD 0 0) 0 := rfl
  rw [h1, dite_eq_left h0K, cc.hbX0_eq ⟨0, hr0⟩, ← sc.hbX0]
  exact List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt (sc.ext.hbX0 ⟨0, hr0⟩))

private theorem letterCrossSphereDet_front_unpack (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet) :
    let G := idx.S.graph; let omMask := markListMask G.n cr.Ω_g
    let radX (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
    let radY (k : ℕ) : Path := let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
    let bx (k : ℕ) : ℕ := cr.bX0.getD (rc2.selAll.getD k 0) 0; let by_ (k : ℕ) : ℕ := cr.bY0.getD (rc2.selAll.getD k 0) 0
    let fX (k : ℕ) : ℕ := bandCutDet (radX k) omMask; let fY (k : ℕ) : ℕ := bandCutDet (radY k) omMask
    let ringAt (i : ℕ) : Cycle := if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
    let ax (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radX k).verts
    let ay (i k : ℕ) : ℕ := lastIdxInMask (markListMask G.n (ringAt i).verts) (radY k).verts
    let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0); let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
    let Xb := [rc2.x1] ++ rc2.inX ++ [rc2.xR]; let Yb := [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]
    let inG1 := (L_Ω.drop (a0 + Xb.length)).take (b0 - (a0 + Xb.length))
    let inG2 := (L_Ω.drop (b0 + Yb.length)) ++ (L_Ω.take a0)
    let Ωc := Xb ++ inG1 ++ Yb ++ inG2; let Λ := Xb ++ rc2.inR ++ Yb.reverse ++ rc2.inL
    let fa := if h : cr.hole_out < rf.M_A.F then (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, h⟩).1 else 0
    let mkArcs (i : ℕ) : Path × Path :=
      let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt i
      let uA := (radX rA).verts.getD (ax i rA) 0; let vA := (radY rA).verts.getD (ay i rA) 0
      let uB := (radX rB).verts.getD (ax i rB) 0; let vB := (radY rB).verts.getD (ay i rB) 0
      (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
    let ex := 3 * idx.n + 2; let aS := 2 + ex; let bS := 8 * idx.n - 3 - ex
    let pathW1 := (((radY aS).subpath (ay ex aS) (fY aS)).reverse.append (mkArcs ex).1.reverse).append ((radX bS).subpath (ax ex bS) (fX bS))
    let pathW2 := (((radX aS).subpath (ax ex aS) (fX aS)).reverse.append (mkArcs ex).2.reverse).append ((radY bS).subpath (ay ex bS) (fY bS))
    let trW1 := tracePathDet pathW1 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
    let trW2 := tracePathDet pathW2 (lcIsNodeFn rf.M_A G.n) (lcEdgeCellFn cr.outerCells G.m) rf.chordA
    let trS1 := tracePathDet (rc2.rails_S.getD aS ⟨[], []⟩) (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
    let trS2 := tracePathDet (rc2.rails_S.getD bS ⟨[], []⟩).reverse (lcIsNodeFn rf.M_R G.n) (lcEdgeCellFn rc2.rectCells G.m) rf.chordR
    let Ds := (List.range (3 * idx.n + 2)).map fun i =>
      let rA := 2 + i; let rB := 8 * idx.n - 3 - i
      let midA := lcMidPath (radX rA) (ax i rA) (bx rA) (rc2.rails_S.getD rA ⟨[], []⟩) (radY rA) (ay i rA) (by_ rA)
      let midB := lcMidPath (radX rB) (ax i rB) (bx rB) (rc2.rails_S.getD rB ⟨[], []⟩) (radY rB) (ay i rB) (by_ rB)
      spliceCycleDet [midA, (mkArcs i).1.reverse, midB, (mkArcs i).2]
    let sp := letterCrossSphereDet idx cr rc2 rf
    sp.Xb = Xb ∧ sp.Yb = Yb ∧ sp.inG1 = inG1 ∧ sp.inG2 = inG2 ∧ sp.Ωc = Ωc ∧ sp.Λ = Λ ∧ sp.fa = fa ∧
    sp.W1 = lcBuildChordPiece rf.M_A fa Ωc trW1.1 trW1.2 ∧ sp.W2 = lcBuildChordPiece rf.M_A fa Ωc trW2.1 trW2.2 ∧
    sp.S1 = lcBuildChordPiece rf.M_R rc2.f_rect Λ trS1.1 trS1.2 ∧ sp.S2 = lcBuildChordPiece rf.M_R rc2.f_rect Λ trS2.1 trS2.2 ∧
    sp.D = Ds := by
  intro G omMask radX radY bx by_ fX fY ringAt ax ay L_Ω a0 b0 Xb Yb inG1 inG2 Ωc Λ fa mkArcs
    ex aS bS pathW1 pathW2 trW1 trW2 trS1 trS2 Ds sp
  dsimp only [sp, letterCrossSphereDet]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem letterCrossSphereDet_front_of (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc)
    (cr : LetterCrossCropDet) (rc2 : LetterCrossRectDet) (rf : LetterCrossRefineDet)
    (hΩ_g : cr.Ω_g = rfc.toSetup.ext.rc.Ω_g)
    (houterCells : cr.outerCells = rfc.toSetup.ext.rc.outerCells)
    (hhole_out : cr.hole_out = rfc.toSetup.ext.rc.hole_out.1)
    (hg_eq : cr.g = idx.c + Wall.lemma106L idx.p + 1)
    (hbX0_cr : ∀ j : Fin idx.r, cr.bX0.getD j.1 0 = rfc.toSetup.ext.bX0 j)
    (hbY0_cr : ∀ j : Fin idx.r, cr.bY0.getD j.1 0 = rfc.toSetup.ext.bY0 j)
    (hx0_inG2 : cr.x0 ∈ rfc.toSetup.prep.inG2)
    (hM_A : rf.M_A = rfc.msA.M'.toNodeMap)
    (hM_R : rf.M_R = rfc.msR.M'.toNodeMap)
    (hrectCells : rc2.rectCells = liftRectCells sc.ext.rc rc.prep.rect)
    (hf_rect : rc2.f_rect = rfc.toSetup.fr.1)
    (hx1 : rc2.x1 = rfc.toSetup.ext.rc.emb.vEmb rfc.toSetup.prep.rect.x1)
    (hxR : rc2.xR = rfc.toSetup.ext.rc.emb.vEmb rfc.toSetup.prep.rect.xR)
    (hyR : rc2.yR = rfc.toSetup.ext.rc.emb.vEmb rfc.toSetup.prep.rect.yR)
    (hy1 : rc2.y1 = rfc.toSetup.ext.rc.emb.vEmb rfc.toSetup.prep.rect.y1)
    (hinX : rc2.inX = rfc.toSetup.prep.rect.inX.map rfc.toSetup.ext.rc.emb.vEmb)
    (hinY : rc2.inY = rfc.toSetup.prep.rect.inY.map rfc.toSetup.ext.rc.emb.vEmb)
    (hinR : rc2.inR = rfc.toSetup.prep.rect.inR.map rfc.toSetup.ext.rc.emb.vEmb)
    (hinL : rc2.inL = rfc.toSetup.prep.rect.inL.map rfc.toSetup.ext.rc.emb.vEmb)
    (hselAll : rc2.selAll = List.ofFn fun k : Fin (8 * idx.n) => (rfc.toSetup.ext.sel k).1)
    (hrails_S : ∀ k : Fin (8 * idx.n),
      rc2.rails_S.getD k.1 ⟨[], []⟩ = rfc.toSetup.ext.rc.emb.pushPath (rfc.toSetup.ext.st.rails k)) :
    let su := rfc.toSetup
    let sp := letterCrossSphereDet idx cr rc2 rf
    sp.Xb = su.Xb ∧ sp.Yb = su.Yb ∧ sp.inG1 = su.prep.inG1 ∧ sp.inG2 = su.prep.inG2 ∧
    sp.Ωc = su.Ωc ∧ sp.Λ = su.Λ ∧ sp.fa = su.fa.1 ∧
    sp.W1 =
      (let tr := tracePathDet su.pathW1 (lcIsNodeFn rfc.msA.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn sc.ext.rc.outerCells idx.S.graph.m) rf.chordA
       lcBuildChordPiece rfc.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2) ∧
    sp.W2 =
      (let tr := tracePathDet su.pathW2 (lcIsNodeFn rfc.msA.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn sc.ext.rc.outerCells idx.S.graph.m) rf.chordA
       lcBuildChordPiece rfc.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2) ∧
    sp.S1 =
      (let tr := tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails su.aS))
        (lcIsNodeFn rfc.msR.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn (liftRectCells sc.ext.rc rc.prep.rect) idx.S.graph.m) rf.chordR
       lcBuildChordPiece rfc.msR.M'.toNodeMap su.fr.1 su.Λ tr.1 tr.2) ∧
    sp.S2 =
      (let tr := tracePathDet (sc.ext.rc.emb.pushPath (sc.ext.st.rails su.bS)).reverse
        (lcIsNodeFn rfc.msR.M'.toNodeMap idx.S.graph.n)
        (lcEdgeCellFn (liftRectCells sc.ext.rc rc.prep.rect) idx.S.graph.m) rf.chordR
       lcBuildChordPiece rfc.msR.M'.toNodeMap su.fr.1 su.Λ tr.1 tr.2) ∧
    sp.D.length = 3 * idx.n + 2 ∧
    ∀ i : Fin (3 * idx.n + 2), sp.D.getD i.1 ⟨[], []⟩ = su.cyc.D ⟨i.1, by wr_omega⟩ := by
  intro su sp
  let L_Ω := cr.Ω_g.rotate (cr.Ω_g.idxOf cr.x0)
  let a0 := L_Ω.idxOf rc2.x1; let b0 := L_Ω.idxOf rc2.y1
  let Xb_d := [rc2.x1] ++ rc2.inX ++ [rc2.xR]; let Yb_d := [rc2.y1] ++ rc2.inY.reverse ++ [rc2.yR]
  let inG1_d := (L_Ω.drop (a0 + Xb_d.length)).take (b0 - (a0 + Xb_d.length))
  let inG2_d := (L_Ω.drop (b0 + Yb_d.length)) ++ (L_Ω.take a0)
  let Ωc_d := Xb_d ++ inG1_d ++ Yb_d ++ inG2_d
  let Λ_d := Xb_d ++ rc2.inR ++ Yb_d.reverse ++ rc2.inL
  let fa_d := if h : cr.hole_out < rf.M_A.F then
    (rf.M_A.faceStep^[cr.Ω_g.idxOf rc2.x1] ⟨cr.hole_out, h⟩).1 else 0
  have hXb_d : Xb_d = su.Xb := by
    simp only [Xb_d, LetterCrossSetup.Xb, hx1, hinX, hxR]; rfl
  have hYb_d : Yb_d = su.Yb := by
    simp only [Yb_d, LetterCrossSetup.Yb, hy1, hinY, hyR, List.map_reverse]; rfl
  have hrot' : su.ext.rc.Ω_g.rotate su.prep.shift =
      (su.ext.rc.emb.vEmb su.prep.rect.x1 ::
        (su.prep.rect.inX.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.xR])) ++
      su.prep.inG1 ++
      (su.ext.rc.emb.vEmb su.prep.rect.y1 ::
        (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.yR])) ++
      su.prep.inG2 := by
    simpa [List.append_assoc] using su.prep.hrot
  obtain ⟨hshift_mod, hinG1_eq, hinG2_eq⟩ :=
    rotate_split_from_inG2 su.ext.rc.hΩ_nd hrot' hx0_inG2
  have hXb_cons : su.Xb = su.ext.rc.emb.vEmb su.prep.rect.x1 ::
      (su.prep.rect.inX.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.xR]) := by simp [LetterCrossSetup.Xb]
  have hYb_cons : su.Yb = su.ext.rc.emb.vEmb su.prep.rect.y1 ::
      (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb su.prep.rect.yR]) := by simp [LetterCrossSetup.Yb]
  have hinG1_d : inG1_d = su.prep.inG1 := by
    dsimp only [inG1_d, a0, b0, L_Ω]; rw [hXb_d, hXb_cons, hΩ_g, hx1, hy1]; exact hinG1_eq
  have hinG2_d : inG2_d = su.prep.inG2 := by
    dsimp only [inG2_d, a0, b0, L_Ω]; rw [hYb_d, hYb_cons, hΩ_g, hx1, hy1]; exact hinG2_eq
  have hΩc_d : Ωc_d = su.Ωc := by dsimp only [Ωc_d]; rw [hXb_d, hinG1_d, hYb_d, hinG2_d, su.Ωc_eq]
  have hΛ_d : Λ_d = su.Λ := by dsimp only [Λ_d]; rw [hXb_d, hYb_d, hinR, hinL]; rfl
  have hfa_d : fa_d = su.fa.1 := by
    dsimp only [fa_d]
    have hhole_lt : cr.hole_out < rf.M_A.F := by
      rw [hhole_out, hM_A]; exact (letterHole su.ext.rc su.msA).2
    rw [dite_eq_left hhole_lt]
    have hfl : su.msA.M'.toMap.faceLength (letterHole su.ext.rc su.msA) = su.ext.rc.Ω_g.length := by
      have h := congrArg List.length (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.1
      simpa [NodeMap.faceLabs, Map.faceFlags] using h
    have hiter : su.msA.M'.toMap.faceStep^[su.prep.shift] (letterHole su.ext.rc su.msA) =
        su.msA.M'.toMap.faceStep^[su.ext.rc.Ω_g.idxOf (su.ext.rc.emb.vEmb su.prep.rect.x1)]
          (letterHole su.ext.rc su.msA) := by
      rw [← su.msA.M'.toMap.faceStep_iterate_mod_faceLength, hfl, hshift_mod]
    have hstep_eq : ∀ {M₁ M₂ : NodeMap} (hM : M₁ = M₂) {f1 f2 : ℕ} (hf : f1 = f2)
        (h1 : f1 < M₁.F) (h2 : f2 < M₂.F) (k : ℕ),
        (M₁.faceStep^[k] ⟨f1, h1⟩).1 = (M₂.faceStep^[k] ⟨f2, h2⟩).1 := by
      intro M₁ M₂ hM f1 f2 hf; subst hM; subst hf; intros; rfl
    rw [hΩ_g, hx1, hstep_eq hM_A hhole_out hhole_lt (letterHole su.ext.rc su.msA).2]
    exact congrArg Fin.val hiter.symm
  have hradX : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩) =
        su.radX k := by
    intro k
    have hsel : rc2.selAll.getD k.1 0 = (su.ext.sel k).1 := by
      rw [hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    have hlt : (su.ext.sel k).1 < idx.K := by
      have := (su.ext.sel k).2; have := hK; rw [letterCross_blocks] at this; wr_omega
    simp only [hsel, dite_eq_left hlt]; rfl
  have hradY : ∀ k : Fin (8 * idx.n),
      (let j := rc2.selAll.getD k.1 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩) =
        su.radY k := by
    intro k
    have hsel : rc2.selAll.getD k.1 0 = (su.ext.sel k).1 := by
      rw [hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    have hlt : idx.r + (su.ext.sel k).1 < idx.K := by
      have := (su.ext.sel k).2; have := hK; rw [letterCross_blocks] at this; wr_omega
    simp only [hsel, dite_eq_left hlt]; rfl
  have hbx : ∀ k : Fin (8 * idx.n),
      cr.bX0.getD (rc2.selAll.getD k.1 0) 0 = su.ext.bX0 (su.ext.sel k) := by
    intro k
    have hsel : rc2.selAll.getD k.1 0 = (su.ext.sel k).1 := by
      rw [hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    rw [hsel, hbX0_cr (su.ext.sel k)]
  have hby : ∀ k : Fin (8 * idx.n),
      cr.bY0.getD (rc2.selAll.getD k.1 0) 0 = su.ext.bY0 (su.ext.sel k) := by
    intro k
    have hsel : rc2.selAll.getD k.1 0 = (su.ext.sel k).1 := by
      rw [hselAll, List.getD_eq_getElem _ _ (by simp [k.2]), List.getElem_ofFn]
    rw [hsel, hbY0_cr (su.ext.sel k)]
  have hfX : ∀ k : Fin (8 * idx.n),
      bandCutDet (su.radX k) (markListMask idx.S.graph.n cr.Ω_g) = su.fX k := by
    intro k
    obtain ⟨hf, hfΩ, hpre, -, -⟩ := letterFirst_spec su.ext.rc su.hCyl (su.hX_orth (su.ext.sel k))
    refine bandCutDet_spec (S := {v | v ∈ su.ext.rc.Ω_g}) (fun j hj => ?_) hf hfΩ hpre
    rw [hΩ_g, List.getD_eq_getElem _ _ hj]
    exact markListMask_getD_eq_one_iff idx.S.graph.n su.ext.rc.Ω_g
      ((su.hX_orth (su.ext.sel k)).1.1.2.2.2.1 _ (List.getElem_mem hj))
  have hfY : ∀ k : Fin (8 * idx.n),
      bandCutDet (su.radY k) (markListMask idx.S.graph.n cr.Ω_g) = su.fY k := by
    intro k
    obtain ⟨hf, hfΩ, hpre, -, -⟩ := letterFirst_spec su.ext.rc su.hCyl (su.hY_orth (su.ext.sel k))
    refine bandCutDet_spec (S := {v | v ∈ su.ext.rc.Ω_g}) (fun j hj => ?_) hf hfΩ hpre
    rw [hΩ_g, List.getD_eq_getElem _ _ hj]
    exact markListMask_getD_eq_one_iff idx.S.graph.n su.ext.rc.Ω_g
      ((su.hY_orth (su.ext.sel k)).1.1.2.2.2.1 _ (List.getElem_mem hj))
  have hring : ∀ i : Fin (3 * idx.n + 3),
      (if h : cr.g + 1 + i.1 < idx.s then idx.C ⟨cr.g + 1 + i.1, h⟩ else ⟨[], []⟩) =
        idx.C (su.ring i) := by
    intro i
    have hlt : cr.g + 1 + i.1 < idx.s := by
      rw [hg_eq]; have := i.2; have := bandStep_g_room hn hc_room; wr_omega
    rw [dite_eq_left hlt]; congr 1; ext; dsimp only [LetterCrossSetup.ring]; wr_omega
  have hax : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (su.ring i)).verts) (su.radX k).verts =
        su.cyc.ax i k := fun i k =>
    su.cyc.ax_eq (fun k' r => (su.hX_orth (su.ext.sel k')).2 r)
      (fun k' => (su.hX_orth (su.ext.sel k')).1.1.2.2.1) i k
  have hay : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)),
      lastIdxInMask (markListMask idx.S.graph.n (idx.C (su.ring i)).verts) (su.radY k).verts =
        su.cyc.ay i k := fun i k =>
    su.cyc.ay_eq (fun k' r => (su.hY_orth (su.ext.sel k')).2 r)
      (fun k' => (su.hY_orth (su.ext.sel k')).1.1.2.2.1) i k
  have hmkArcs : ∀ i : Fin (3 * idx.n + 3),
      let rA := letterRailA hn i; let rB := letterRailB hn i
      let Ci := idx.C (su.ring i)
      let uA := (su.radX rA).verts.getD (su.cyc.ax i rA) 0
      let vA := (su.radY rA).verts.getD (su.cyc.ay i rA) 0
      let uB := (su.radX rB).verts.getD (su.cyc.ax i rB) 0
      let vB := (su.radY rB).verts.getD (su.cyc.ay i rB) 0
      (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA]) =
        (su.cyc.arcG i, su.cyc.arcW i) := fun i =>
    Prod.ext (su.cyc.arcG_eq i) (su.cyc.arcW_eq i)
  have haS : (2 + (3 * idx.n + 2)) = su.aS.1 := by simp [LetterCrossSetup.aS, letterRailA, letterEx]
  have hbS : (8 * idx.n - 3 - (3 * idx.n + 2)) = su.bS.1 := by
    simp [LetterCrossSetup.bS, letterRailB, letterEx]
  let radX_det (k : ℕ) : Path :=
    let j := rc2.selAll.getD k 0; if h : j < idx.K then idx.P ⟨j, h⟩ else ⟨[], []⟩
  let radY_det (k : ℕ) : Path :=
    let j := rc2.selAll.getD k 0; if h : idx.r + j < idx.K then idx.P ⟨idx.r + j, h⟩ else ⟨[], []⟩
  let ringAt_det (i : ℕ) : Cycle :=
    if h : cr.g + 1 + i < idx.s then idx.C ⟨cr.g + 1 + i, h⟩ else ⟨[], []⟩
  let ax_det (i k : ℕ) : ℕ := lastIdxInMask (markListMask idx.S.graph.n (ringAt_det i).verts) (radX_det k).verts
  let ay_det (i k : ℕ) : ℕ := lastIdxInMask (markListMask idx.S.graph.n (ringAt_det i).verts) (radY_det k).verts
  let mkArcs_det (i : ℕ) : Path × Path :=
    let rA := 2 + i; let rB := 8 * idx.n - 3 - i; let Ci := ringAt_det i
    let uA := (radX_det rA).verts.getD (ax_det i rA) 0; let vA := (radY_det rA).verts.getD (ay_det i rA) 0
    let uB := (radX_det rB).verts.getD (ax_det i rB) 0; let vB := (radY_det rB).verts.getD (ay_det i rB) 0
    (lcCycleArcAvoiding Ci uB vA [uA, vB], lcCycleArcAvoiding Ci vB uA [uB, vA])
  have hradX' : ∀ k : Fin (8 * idx.n), radX_det k.1 = su.radX k := hradX
  have hradY' : ∀ k : Fin (8 * idx.n), radY_det k.1 = su.radY k := hradY
  have hax_det : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)), ax_det i.1 k.1 = su.cyc.ax i k :=
    fun i k => by dsimp only [ax_det, ringAt_det, radX_det]; rw [hring i, hradX k]; exact hax i k
  have hay_det : ∀ (i : Fin (3 * idx.n + 3)) (k : Fin (8 * idx.n)), ay_det i.1 k.1 = su.cyc.ay i k :=
    fun i k => by dsimp only [ay_det, ringAt_det, radY_det]; rw [hring i, hradY k]; exact hay i k
  have hmkArcs_det : ∀ i : Fin (3 * idx.n + 3),
      mkArcs_det i.1 = (su.cyc.arcG i, su.cyc.arcW i) := fun i => by
    dsimp only [mkArcs_det]
    have hrA : 2 + i.1 = (letterRailA hn i).1 := rfl
    have hrB : 8 * idx.n - 3 - i.1 = (letterRailB hn i).1 := rfl
    have hring_d : ringAt_det i.1 = idx.C (su.ring i) := hring i
    rw [hrA, hrB, hring_d, hax_det i (letterRailA hn i), hay_det i (letterRailA hn i),
      hax_det i (letterRailB hn i), hay_det i (letterRailB hn i),
      hradX' (letterRailA hn i), hradY' (letterRailA hn i),
      hradX' (letterRailB hn i), hradY' (letterRailB hn i)]
    exact hmkArcs i
  obtain ⟨uXb, uYb, uinG1, uinG2, uΩc, uΛ, ufa, uW1, uW2, uS1, uS2, uD⟩ :=
    letterCrossSphereDet_front_unpack idx cr rc2 rf
  let ex_d := 3 * idx.n + 2; let aS_d := 2 + ex_d; let bS_d := 8 * idx.n - 3 - ex_d
  let pathW1_d : Path := (((radY_det aS_d).subpath (ay_det ex_d aS_d)
    (bandCutDet (radY_det aS_d) (markListMask idx.S.graph.n cr.Ω_g))).reverse.append
    (mkArcs_det ex_d).1.reverse).append ((radX_det bS_d).subpath (ax_det ex_d bS_d)
    (bandCutDet (radX_det bS_d) (markListMask idx.S.graph.n cr.Ω_g)))
  let pathW2_d : Path := (((radX_det aS_d).subpath (ax_det ex_d aS_d)
    (bandCutDet (radX_det aS_d) (markListMask idx.S.graph.n cr.Ω_g))).reverse.append
    (mkArcs_det ex_d).2.reverse).append ((radY_det bS_d).subpath (ay_det ex_d bS_d)
    (bandCutDet (radY_det bS_d) (markListMask idx.S.graph.n cr.Ω_g)))
  have hpathW1 : pathW1_d = su.pathW1 := by
    dsimp only [pathW1_d, aS_d, bS_d, ex_d]
    have hex : 3 * idx.n + 2 = (letterEx idx.n).1 := rfl
    rw [haS, hbS, hex, hax_det (letterEx idx.n) su.bS, hay_det (letterEx idx.n) su.aS,
      hmkArcs_det (letterEx idx.n), hradY' su.aS, hradX' su.bS, hfY su.aS, hfX su.bS]
    rfl
  have hpathW2 : pathW2_d = su.pathW2 := by
    dsimp only [pathW2_d, aS_d, bS_d, ex_d]
    have hex : 3 * idx.n + 2 = (letterEx idx.n).1 := rfl
    rw [haS, hbS, hex, hax_det (letterEx idx.n) su.aS, hay_det (letterEx idx.n) su.bS,
      hmkArcs_det (letterEx idx.n), hradX' su.aS, hradY' su.bS, hfX su.aS, hfY su.bS]
    rfl
  refine ⟨uXb.trans hXb_d, uYb.trans hYb_d, uinG1.trans hinG1_d, uinG2.trans hinG2_d,
    uΩc.trans hΩc_d, uΛ.trans hΛ_d, ufa.trans hfa_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uW1]; dsimp only
    let tr := tracePathDet pathW1_d (lcIsNodeFn rf.M_A idx.S.graph.n)
      (lcEdgeCellFn cr.outerCells idx.S.graph.m) rf.chordA
    change lcBuildChordPiece rf.M_A fa_d Ωc_d tr.1 tr.2 = _
    dsimp only [tr]; rw [hpathW1, hM_A, houterCells, hfa_d, hΩc_d]; rfl
  · rw [uW2]; dsimp only
    let tr := tracePathDet pathW2_d (lcIsNodeFn rf.M_A idx.S.graph.n)
      (lcEdgeCellFn cr.outerCells idx.S.graph.m) rf.chordA
    change lcBuildChordPiece rf.M_A fa_d Ωc_d tr.1 tr.2 = _
    dsimp only [tr]; rw [hpathW2, hM_A, houterCells, hfa_d, hΩc_d]; rfl
  · rw [uS1]; dsimp only
    let tr := tracePathDet (rc2.rails_S.getD aS_d ⟨[], []⟩) (lcIsNodeFn rf.M_R idx.S.graph.n)
      (lcEdgeCellFn rc2.rectCells idx.S.graph.m) rf.chordR
    change lcBuildChordPiece rf.M_R rc2.f_rect Λ_d tr.1 tr.2 = _
    dsimp only [tr, aS_d, ex_d]
    rw [haS, hrails_S su.aS, hM_R, hrectCells, hf_rect, hΛ_d]; rfl
  · rw [uS2]; dsimp only
    let tr := tracePathDet (rc2.rails_S.getD bS_d ⟨[], []⟩).reverse
      (lcIsNodeFn rf.M_R idx.S.graph.n) (lcEdgeCellFn rc2.rectCells idx.S.graph.m) rf.chordR
    change lcBuildChordPiece rf.M_R rc2.f_rect Λ_d tr.1 tr.2 = _
    dsimp only [tr, bS_d, ex_d]
    rw [hbS, hrails_S su.bS, hM_R, hrectCells, hf_rect, hΛ_d]; rfl
  · rw [uD]; exact (List.length_map _).trans List.length_range
  · intro i
    let i' : Fin (3 * idx.n + 3) := ⟨i.1, by wr_omega⟩
    rw [uD, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range]
    have hrA : 2 + i.1 = (letterRailA hn i').1 := rfl
    have hrB : 8 * idx.n - 3 - i.1 = (letterRailB hn i').1 := rfl
    have hi' : i.1 = i'.1 := rfl
    change spliceCycleDet [
      lcMidPath (radX_det (2 + i.1)) (ax_det i.1 (2 + i.1)) (cr.bX0.getD (rc2.selAll.getD (2 + i.1) 0) 0)
        (rc2.rails_S.getD (2 + i.1) ⟨[], []⟩) (radY_det (2 + i.1)) (ay_det i.1 (2 + i.1))
        (cr.bY0.getD (rc2.selAll.getD (2 + i.1) 0) 0),
      (mkArcs_det i.1).1.reverse,
      lcMidPath (radX_det (8 * idx.n - 3 - i.1)) (ax_det i.1 (8 * idx.n - 3 - i.1))
        (cr.bX0.getD (rc2.selAll.getD (8 * idx.n - 3 - i.1) 0) 0)
        (rc2.rails_S.getD (8 * idx.n - 3 - i.1) ⟨[], []⟩)
        (radY_det (8 * idx.n - 3 - i.1)) (ay_det i.1 (8 * idx.n - 3 - i.1))
        (cr.bY0.getD (rc2.selAll.getD (8 * idx.n - 3 - i.1) 0) 0),
      (mkArcs_det i.1).2] = su.cyc.D i'
    rw [hi', hrA, hrB, hmkArcs_det i', hradX' (letterRailA hn i'), hradY' (letterRailA hn i'),
      hradX' (letterRailB hn i'), hradY' (letterRailB hn i'),
      hax_det i' (letterRailA hn i'), hay_det i' (letterRailA hn i'),
      hax_det i' (letterRailB hn i'), hay_det i' (letterRailB hn i'),
      hbx (letterRailA hn i'), hby (letterRailA hn i'),
      hbx (letterRailB hn i'), hby (letterRailB hn i'),
      hrails_S (letterRailA hn i'), hrails_S (letterRailB hn i')]
    exact su.cyc.D_eq i'

/-- **Stage 4a certification (`letterCrossCycles_cert`):** certifies `Xb`, `Yb`, `inG1`, `inG2`,
`Ωc`, `Λ`, `fa`, `W1`, `S1`, `W2`, `S2`, and `D` of `letterCrossSphereDet` against `rfc.toSetup`. -/
theorem letterCrossCycles_cert (idx : Lemma107Idx) (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
    (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
    (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (sc : LetterCrossStripCert idx hn hs hc_room hK cc st)
    (rc : LetterCrossRectCert idx hn hs hc_room hK cc st sc)
    (rfc : LetterCrossRefineCert idx hn hs hc_room hK cc st sc rc) :
    LetterCrossCyclesCert idx hn hs hc_room hK cc st sc rc rfc := by
  let su := rfc.toSetup
  have hr0 : 0 < idx.r := Nat.lt_of_le_of_lt (Nat.zero_le _) (sc.ext.sel ⟨0, by wr_omega⟩).2
  -- 1. Show `(letterCrossCropDet idx).x0 ∈ su.prep.inG2`.
  have hx0_eq := crop_x0_eq idx hn hs hc_room hK cc st sc hr0
  have hx0_inG2 : (letterCrossCropDet idx).x0 ∈ su.prep.inG2 := by
    have hx0_Ω : (letterCrossCropDet idx).x0 ∈ su.ext.rc.Ω_g :=
      hx0_eq ▸ su.ext.hbX0_Ω ⟨0, hr0⟩
    have hx0_Ωc : (letterCrossCropDet idx).x0 ∈ su.Ωc := su.mem_Ωc.mpr hx0_Ω
    have hx0_C : (letterCrossCropDet idx).x0 ∈ (idx.C su.gR).verts := su.pre_C hx0_Ω
    wr_set x1 := su.cX ⟨1, by wr_omega⟩
    wr_set yR := su.cY ⟨8 * idx.n - 2, by wr_omega⟩
    have hx1_eq : x1 = su.ext.rc.emb.vEmb su.prep.rect.x1 := su.x1_eq.symm
    have hyR_eq : yR = su.ext.rc.emb.vEmb su.prep.rect.yR := su.yR_eq.symm
    have hsel1 : 0 < (su.ext.sel ⟨1, by wr_omega⟩).1 := by
      have h01 : su.ext.sel ⟨0, by wr_omega⟩ < su.ext.sel ⟨1, by wr_omega⟩ :=
        su.ext.hsel_mono (Fin.mk_lt_mk.mpr (by wr_omega))
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) h01
    have hx0_mem_rad : (letterCrossCropDet idx).x0 ∈
        (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) ⟨0, hr0⟩)).verts :=
      hx0_eq ▸ List.getElem_mem _
    have hx1_mem_rad : x1 ∈ (idx.P (letterBlkX (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩)
        (su.ext.sel ⟨1, by wr_omega⟩))).verts := List.getElem_mem _
    have hyR_mem_rad : yR ∈ (idx.P (letterBlkY (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩)
        (su.ext.sel ⟨8 * idx.n - 2, by wr_omega⟩))).verts := List.getElem_mem _
    have hLg1 : su.Lg.idxOf (letterCrossCropDet idx).x0 < su.Lg.idxOf x1 :=
      su.Lg_lt (t := 0) (t' := (su.ext.sel ⟨1, by wr_omega⟩).1) (by wr_omega) (by wr_omega) hsel1
        (by rw [letterAllRad_X (i := ⟨0, hr0⟩)]; exact hx0_mem_rad) hx0_C
        (by rw [letterAllRad_X (i := su.ext.sel ⟨1, by wr_omega⟩)]; exact hx1_mem_rad)
        (su.pre_C (su.cX_Ω _))
    have hLg2 : su.Lg.idxOf x1 < su.Lg.idxOf yR :=
      su.Lg_lt (t := (su.ext.sel ⟨1, by wr_omega⟩).1)
        (t' := idx.r + 0 + (su.ext.sel ⟨8 * idx.n - 2, by wr_omega⟩).1) (by wr_omega) (by wr_omega)
        (by wr_omega)
        (by rw [letterAllRad_X (i := su.ext.sel ⟨1, by wr_omega⟩)]; exact hx1_mem_rad)
        (su.pre_C (su.cX_Ω _))
        (by rw [letterAllRad_Y (i := su.ext.sel ⟨8 * idx.n - 2, by wr_omega⟩)]; exact hyR_mem_rad)
        (su.pre_C (su.cY_Ω _))
    have hcyc : CyclicSublist su.Ωc su.Lg :=
      (su.ext.rc.hΩ_cyc.to_rotate su.ext.rot_g).rotate su.prep.shift
    have hx1_Ωc : x1 ∈ su.Ωc := su.mem_Ωc.mpr (su.cX_Ω _)
    have hyR_Ωc : yR ∈ su.Ωc := su.mem_Ωc.mpr (su.cY_Ω _)
    have hnot_cb : ¬ CyclicBetween (su.Ωc.idxOf x1) (su.Ωc.idxOf yR)
        (su.Ωc.idxOf (letterCrossCropDet idx).x0) := by
      rw [CyclicSublist.cyclicBetween_iff su.Lg_nodup hcyc hx1_Ωc hyR_Ωc hx0_Ωc]
      unfold CyclicBetween
      rw [ite_eq_left hLg2]
      wr_omega
    have hΩc_split : su.Ωc = (su.Xb ++ su.prep.inG1 ++ su.Yb) ++ su.prep.inG2 := su.Ωc_eq
    have hx0_ne_x1 : (letterCrossCropDet idx).x0 ≠ x1 := fun h =>
      Set.disjoint_left.mp (su.disj_XX (i := ⟨0, hr0⟩) (j := su.ext.sel ⟨1, by wr_omega⟩)
        (fun he => by have := congrArg Fin.val he; dsimp at this; wr_omega))
        hx0_mem_rad (h ▸ hx1_mem_rad)
    have hx0_ne_yR : (letterCrossCropDet idx).x0 ≠ yR := fun h =>
      Set.disjoint_left.mp (su.disj_XY ⟨0, hr0⟩ (su.ext.sel ⟨8 * idx.n - 2, by wr_omega⟩))
        hx0_mem_rad (h ▸ hyR_mem_rad)
    have hidx_x1 : su.Ωc.idxOf x1 = 0 := by
      have : su.Ωc = x1 :: (su.inX' ++ [su.ext.rc.emb.vEmb su.prep.rect.xR] ++
          su.prep.inG1 ++ su.Yb ++ su.prep.inG2) := by
        rw [su.Ωc_eq]; simp [LetterCrossSetup.Xb, hx1_eq, List.append_assoc]
      rw [this, List.idxOf_cons_self]
    have hidx_yR : su.Ωc.idxOf yR = (su.Xb ++ su.prep.inG1 ++ su.Yb).length - 1 := by
      have hyR_last : su.Yb = ([su.ext.rc.emb.vEmb su.prep.rect.y1] ++
          su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb) ++ [yR] := by
        simp [LetterCrossSetup.Yb, hyR_eq]
      have hpre_eq : su.Xb ++ su.prep.inG1 ++ su.Yb =
          (su.Xb ++ su.prep.inG1 ++ [su.ext.rc.emb.vEmb su.prep.rect.y1] ++
            su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb) ++ [yR] := by
        rw [hyR_last]; simp [List.append_assoc]
      wr_set pre := su.Xb ++ su.prep.inG1 ++ [su.ext.rc.emb.vEmb su.prep.rect.y1] ++
        su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb
      have hΩc_yR : su.Ωc = pre ++ (yR :: su.prep.inG2) := by
        rw [su.Ωc_eq, hpre_eq]; simp [List.append_assoc]
      have hlt : pre.length < su.Ωc.length := by rw [hΩc_yR]; simp
      have hget : su.Ωc[pre.length]'hlt = yR := by
        have h := List.getElem_append_right (as := pre) (bs := yR :: su.prep.inG2)
          (i := pre.length) (h₁ := le_refl _) (h₂ := by rw [hΩc_yR] at hlt; exact hlt)
        simp [hΩc_yR]
      have h1 := List.Nodup.idxOf_getElem su.Ωc_nodup pre.length hlt
      rw [hget] at h1
      have hlen : (su.Xb ++ su.prep.inG1 ++ su.Yb).length = pre.length + 1 := by
        rw [hpre_eq]; simp
      wr_omega
    have hx1_lt_yR : su.Ωc.idxOf x1 < su.Ωc.idxOf yR := by
      rw [hidx_x1, hidx_yR]
      have : 2 ≤ su.Xb.length := by simp [LetterCrossSetup.Xb]
      have : 2 ≤ su.Yb.length := by simp [LetterCrossSetup.Yb]
      simp only [List.length_append]; wr_omega
    unfold CyclicBetween at hnot_cb
    rw [ite_eq_left hx1_lt_yR] at hnot_cb
    have hx0_pos : 0 < su.Ωc.idxOf (letterCrossCropDet idx).x0 := by
      by_contra h0
      have h0' : su.Ωc.idxOf (letterCrossCropDet idx).x0 = 0 := by wr_omega
      have hget0 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx0_Ωc)
      have hget1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx1_Ωc)
      exact hx0_ne_x1 (by rw [← hget0, ← hget1]; congr 1; exact h0'.trans hidx_x1.symm)
    have hx0_gt_yR : su.Ωc.idxOf yR < su.Ωc.idxOf (letterCrossCropDet idx).x0 := by
      have hne : su.Ωc.idxOf (letterCrossCropDet idx).x0 ≠ su.Ωc.idxOf yR := fun h => by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx0_Ωc)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hyR_Ωc)
        exact hx0_ne_yR (by rw [← h1, ← h2]; congr 1)
      wr_omega
    rw [hΩc_split, List.mem_append] at hx0_Ωc
    rcases hx0_Ωc with hpre | hin2
    · have hlt_pre : su.Ωc.idxOf (letterCrossCropDet idx).x0 < (su.Xb ++ su.prep.inG1 ++ su.Yb).length := by
        rw [hΩc_split, List.idxOf_append_of_mem hpre]
        exact List.idxOf_lt_length_of_mem hpre
      wr_omega
    · exact hin2
  -- 2. Invoke the FVar-parameterized front-end lemma.
  obtain ⟨hXb, hYb, hinG1, hinG2, hΩc, hΛ, hfa, hW1, hW2, hS1, hS2, hD_len, hD⟩ :=
    letterCrossSphereDet_front_of idx hn hs hc_room hK cc st sc rc rfc
      (letterCrossCropDet idx) (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))
      (by change (letterCrossCropDet idx).Ω_g = sc.ext.rc.Ω_g; rw [cc.hΩ_eq, sc.hrc])
      (by change (letterCrossCropDet idx).outerCells = sc.ext.rc.outerCells; rw [cc.houterCells_eq, sc.hrc])
      (by change (letterCrossCropDet idx).hole_out = sc.ext.rc.hole_out.1; rw [cc.hhole_out_eq, sc.hrc])
      cc.hg_eq
      (fun j => by change (letterCrossCropDet idx).bX0.getD j.1 0 = sc.ext.bX0 j; rw [cc.hbX0_eq j, sc.hbX0])
      (fun j => by change (letterCrossCropDet idx).bY0.getD j.1 0 = sc.ext.bY0 j; rw [cc.hbY0_eq j, sc.hbY0])
      hx0_inG2 rfc.hM_A rfc.hM_R rc.hrectCells rc.hf_rect
      rc.hx1 rc.hxR rc.hyR rc.hy1 rc.hinX rc.hinY rc.hinR rc.hinL sc.hselAll rc.hrails_S
  exact {
    hXb := hXb, hYb := hYb, hinG1 := hinG1, hinG2 := hinG2, hΩc := hΩc, hΛ := hΛ, hfa := hfa
    hW1 := hW1, hW2 := hW2, hS1 := hS1, hS2 := hS2, hD_len := hD_len, hD := hD
  }

end

end MinorDecomp
