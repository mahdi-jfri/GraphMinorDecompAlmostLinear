/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertRectCut
import MinorDecomp.Nest.BandAlgoPlanarCertBand
import MinorDecomp.Nest.Lemma107LetterHandleOrd
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The front of the handle sphere program, read on the pieces

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* cuts the closed inside of the extra level cycle of a handle
along eight chords. The program `letterHandleSphereDet` first reads the boundaries, the labels of
the hole and of the two caps, the hole face, and the eight chord pieces. Here we show that each of
these is the matching object of the pieces `lhSetup` of the run read from the programs, with the
rectangles the program computes.

1. *Refining all cells* (`letterRefineDet_meta`). For any map, the program's refinement has the
   map, the two faces and the chords of a refinement with the closed forms of
   `refineCellsListDet`. This holds for every kind of band.
2. *The refined maps of the handle* (`lhRfA_meta`, `lhRfR_meta`).
3. *The boundaries, the hole and the caps* (`lhSpD_Xb`, `lhSpD_Ωc`, `lhSpD_inG1`, …, `lhSpD_fa`).
4. *The eight pieces* (`lhSpD_W1`, …, `lhSpD_S2`). Each is the piece `lcBuildChordPiece` of the
   trace of the path of the chord in the pieces (`LetterHandleSetup.pathW1`, …, `pathS2`).
   The program's legs end where the radial paths first meet `Ω_g` (`lhLegXP_eq`), and its arcs are
   the arcs of the level cycles (`letterHandle_levelArcs`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-! ## 1. Refining all cells -/

/-- **The program refines all cells as a refinement with the closed forms does.** Take a
refinement `ms` of all cells `cs` of `M` whose map is `refineCellsListDet M cs` and whose faces
and chords have the closed forms of `refineCellsListDet_closed`. Then the program's map is the
map of `ms`, and its faces and chords are those of `ms` (planar's `lcRefineMeta_of_closed`): the
program refines the cells in turn (`refineOrdCellsDet_self`). This holds for every kind. -/
theorem letterRefineDet_meta {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩)
    (ms : MultiCellStep (letterBM M) cs)
    (hms : ms.M'.toNodeMap = refineCellsListDet M cs)
    (hcl : ∀ k : Fin cs.length,
      let M_k := refineCellsListDet M (cs.take k.1)
      (cs[k].ports.length = 2 → (ms.refs k).faceA.1 = M_k.F ∧ (ms.refs k).faceB.1 = M_k.F + 2) ∧
      (cs[k].ports.length = 3 → (ms.refs k).faceA.1 = M_k.F + 2) ∧
      (cs[k].ports.length ≠ 2 → cs[k].ports.length ≠ 3 → (ms.refs k).faceA.1 = cs[k].face) ∧
      (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
        ((ms.refs k).chord a b).1 =
          diskRefineChord (refineCellsListDet M cs) [cs[k]] (fun _ => M_k.F) 0 a b)) :
    (letterRefineDet M cs).M = ms.M'.toNodeMap ∧
    ∀ k : Fin cs.length,
      (letterRefineDet M cs).faceAs.getD k.1 0 = (ms.refs k).faceA.1 ∧
      (letterRefineDet M cs).faceBs.getD k.1 0 = (ms.refs k).faceB.1 ∧
      (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
        (letterRefineDet M cs).chord k.1 a b = ((ms.refs k).chord a b).1) := by
  have hM' : refineOrdCellsDet M cs cs.length = ms.M'.toNodeMap := by
    rw [refineOrdCellsDet_self, hms]
  refine ⟨hM', fun k => ?_⟩
  simp only [letterRefineDet, hM']
  exact lcRefineMeta_of_closed hM cs hcs hdist ms hms hcl k

/-! ## 2. The handle -/

section Handle

/-- The rectangles of the handle program. -/
noncomputable abbrev lhRcD (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    Fin 2 → LetterCrossRectDet :=
  letterHandleRectDet idx (letterHandleCropDet idx) st

/-- The refined annulus of the handle program. -/
noncomputable abbrev lhRfA (idx : Lemma107Idx) : LetterRefinedDet :=
  letterRefineDet (letterHandleCropDet idx).ring.M_out (letterHandleCropDet idx).ring.outerCells

/-- The refined rectangle of family `φ` of the handle program. -/
noncomputable abbrev lhRfR (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    LetterRefinedDet :=
  letterRefineDet (lhRcD idx st φ).M_rect (lhRcD idx st φ).rectCells

/-- The chords, the pasted sphere and the level cycles of the handle program
(`letterHandleDet`). -/
noncomputable abbrev lhSpD (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LetterHandleSphereDet :=
  letterHandleSphereDet idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}

/-- The pieces of the handle band of the run read from the programs, with the rectangles that
the program computes (`lhRectOfHit`). -/
noncomputable abbrev lhSetup (hrun : LetterHandleRunHit cc st run) :
    LetterHandleSetup idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) :=
  letterHandleSetupOfHit H run (lhRectOfHit hrun)

variable (hrun : LetterHandleRunHit cc st run)

/-- The rectangle of family `φ` of the program, read on the pieces (`lhRectOfHit_spec`, with the
rectangles of the pieces from `letterHandleSetupOfHit_prep_rect`). -/
theorem lhRcD_spec (φ : Fin 2) :
    let su := lhSetup hrun
    (lhRcD idx st φ).M_rect = rectMapLift su.ext.rc (su.prep.rect φ) ∧
      (lhRcD idx st φ).f_rect = (su.prep.rect φ).f_rect.1 ∧
      (lhRcD idx st φ).rectCells = liftRectCells su.ext.rc (su.prep.rect φ) ∧
      (lhRcD idx st φ).inX = (su.prep.rect φ).inX.map su.ext.rc.emb.vEmb ∧
      (lhRcD idx st φ).inY = (su.prep.rect φ).inY.map su.ext.rc.emb.vEmb ∧
      (lhRcD idx st φ).inR = (su.prep.rect φ).inR.map su.ext.rc.emb.vEmb ∧
      (lhRcD idx st φ).inL = (su.prep.rect φ).inL.map su.ext.rc.emb.vEmb ∧
      (lhRcD idx st φ).x1 = su.ext.rc.emb.vEmb (su.prep.rect φ).x1 ∧
      (lhRcD idx st φ).xR = su.ext.rc.emb.vEmb (su.prep.rect φ).xR ∧
      (lhRcD idx st φ).yR = su.ext.rc.emb.vEmb (su.prep.rect φ).yR ∧
      (lhRcD idx st φ).y1 = su.ext.rc.emb.vEmb (su.prep.rect φ).y1 := by
  intro su
  rw [show su.prep.rect φ = lhRectOfHit hrun φ from letterHandleSetupOfHit_prep_rect φ]
  exact lhRectOfHit_spec hrun φ

/-- The labels `Ω_g` of the program are those of the restriction of the pieces. -/
theorem lhCr_Ω_g : (letterHandleCropDet idx).ring.Ω_g = (lhSetup hrun).ext.rc.Ω_g := by
  rw [cc.hring, cc.ring.hΩ_eq, ← hrun.hrc]
  rfl

/-- The mask of `Ω_g` of the program. -/
theorem lhCr_omMask :
    (letterHandleCropDet idx).ring.omMask =
      markListMask idx.S.graph.n (lhSetup hrun).ext.rc.Ω_g := by
  rw [cc.hring, cc.ring.homMask_eq, ← hrun.hrc]
  rfl

/-- The outer annulus of the program is that of the restriction of the pieces. -/
theorem lhCr_M_out : (letterHandleCropDet idx).ring.M_out = (lhSetup hrun).ext.rc.M_out := by
  rw [cc.hring, cc.ring.hM_out_eq, ← hrun.hrc]
  rfl

/-- The cells of the outer annulus of the program are those of the restriction of the pieces. -/
theorem lhCr_outerCells :
    (letterHandleCropDet idx).ring.outerCells = (lhSetup hrun).ext.rc.outerCells := by
  rw [cc.hring, cc.ring.houterCells_eq, ← hrun.hrc]
  rfl

/-- The hole flag of the program is that of the restriction of the pieces. -/
theorem lhCr_hole_out :
    (letterHandleCropDet idx).ring.hole_out = (lhSetup hrun).ext.rc.hole_out.1 := by
  rw [cc.hring, cc.ring.hhole_out_eq, ← hrun.hrc]
  rfl

/-! ### The refined maps -/

/-- **The refined annulus of the program** has the map, the faces and the chords of the refined
annulus of the pieces (`letterRefineDet_meta`, with the closed forms of
`letterRefineAnnulus_det`, from which the pieces take their refined annulus). -/
theorem lhRfA_meta :
    let su := lhSetup hrun
    (lhRfA idx).M = su.msA.M'.toNodeMap ∧
    ∀ k : Fin su.ext.rc.outerCells.length,
      (lhRfA idx).faceAs.getD k.1 0 = (su.msA.refs k).faceA.1 ∧
      (lhRfA idx).faceBs.getD k.1 0 = (su.msA.refs k).faceB.1 ∧
      (∀ a ∈ su.ext.rc.outerCells[k].ports, ∀ b ∈ su.ext.rc.outerCells[k].ports, a ≠ b →
        (lhRfA idx).chord k.1 a b = ((su.msA.refs k).chord a b).1) := by
  intro su
  have h := (letterRefineAnnulus_det run.rc).choose_spec
  unfold lhRfA
  rw [lhCr_M_out hrun, lhCr_outerCells hrun]
  exact letterRefineDet_meta su.ext.rc.hM_out_valid su.ext.rc.outerCells
    (fun c hc' => let ⟨hnd, _, _, hf, happ, _, _⟩ := su.ext.rc.houterCells_props c hc'
      ⟨hnd, su.ext.rc.houterCells_ord c hc', hf, happ⟩)
    su.ext.rc.houterCells_disj su.msA h.1 fun k => h.2.2 k

/-- **The refined rectangle of family `φ` of the program** has the map, the faces and the chords
of the refined rectangle of the pieces (`letterRefineDet_meta`, with the closed forms of
`letterRefineRect_det`). -/
theorem lhRfR_meta (φ : Fin 2) :
    let su := lhSetup hrun
    (lhRfR idx st φ).M = (su.msR φ).M'.toNodeMap ∧
    ∀ k : Fin (liftRectCells su.ext.rc (su.prep.rect φ)).length,
      (lhRfR idx st φ).faceAs.getD k.1 0 = ((su.msR φ).refs k).faceA.1 ∧
      (lhRfR idx st φ).faceBs.getD k.1 0 = ((su.msR φ).refs k).faceB.1 ∧
      (∀ a ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports,
        ∀ b ∈ (liftRectCells su.ext.rc (su.prep.rect φ))[k].ports, a ≠ b →
        (lhRfR idx st φ).chord k.1 a b = (((su.msR φ).refs k).chord a b).1) := by
  intro su
  have h := (letterRefineRect_det run.rc (su.prep.rect φ)).choose_spec
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _⟩ :=
    rectMapLift_props su.ext.rc (su.prep.rect φ)
  unfold lhRfR
  rw [(lhRcD_spec hrun φ).1, (lhRcD_spec hrun φ).2.2.1]
  exact letterRefineDet_meta hMr_val (liftRectCells su.ext.rc (su.prep.rect φ))
    (fun c hc' => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc'; ⟨hnd, hle, hf, happ⟩)
    hcsr_disj (su.msR φ) h.1 fun k => h.2 k

/-! ### The boundaries, the hole and the caps -/

/-- The boundary `X` of family `φ` of the program is that of the pieces. -/
theorem lhSpD_Xb (φ : Fin 2) : (lhSpD idx st).Xb φ = (lhSetup hrun).Xb φ := by
  obtain ⟨-, -, -, hX, -, -, -, h1, hR, -, -⟩ := lhRcD_spec hrun φ
  change [(lhRcD idx st φ).x1] ++ (lhRcD idx st φ).inX ++ [(lhRcD idx st φ).xR] = _
  rw [h1, hX, hR]
  rfl

/-- The boundary `Y` of family `φ` of the program is that of the pieces. -/
theorem lhSpD_Yb (φ : Fin 2) : (lhSpD idx st).Yb φ = (lhSetup hrun).Yb φ := by
  obtain ⟨-, -, -, -, hY, -, -, -, -, hR, h1⟩ := lhRcD_spec hrun φ
  change [(lhRcD idx st φ).yR] ++ (lhRcD idx st φ).inY ++ [(lhRcD idx st φ).y1] = _
  rw [h1, hY, hR]
  rfl

/-- The labels of the cap of family `φ` of the program are those of the pieces. -/
theorem lhSpD_Λ (φ : Fin 2) : (lhSpD idx st).Λ φ = (lhSetup hrun).Λ φ := by
  obtain ⟨-, -, -, -, -, hR, hL, -, -, -, -⟩ := lhRcD_spec hrun φ
  change (lhSpD idx st).Xb φ ++ (lhRcD idx st φ).inR ++ (lhSpD idx st).Yb φ ++
    (lhRcD idx st φ).inL = _
  rw [lhSpD_Xb hrun, lhSpD_Yb hrun, hR, hL]
  rfl

/-- A turn of a list without repeats that starts at `x` turns it by the place of `x`. -/
private theorem rotate_mod_of_head {L : List ℕ} (hL : L.Nodup) {k x : ℕ} {rest : List ℕ}
    (h : L.rotate k = x :: rest) : k % L.length = L.idxOf x := by
  have hpos : 0 < L.length := by
    have := congrArg List.length h
    simp only [List.length_rotate, List.length_cons] at this
    wr_omega
  have h1 : (L.rotate k)[0]'(by simp only [List.length_rotate]; wr_omega) = x := by
    rw [List.getElem_of_eq h]
    rfl
  rw [List.getElem_rotate] at h1
  rw [← h1, hL.idxOf_getElem, Nat.zero_add]

/-- The turn of `Ω_g` in the pieces starts at the corner `x1` of the rectangle of `A`. -/
private theorem lh_hrot_cons :
    let su := lhSetup hrun
    su.ext.rc.Ω_g.rotate su.prep.shift = su.ext.rc.emb.vEmb (su.prep.rect 0).x1 ::
      ((su.prep.rect 0).inX.map su.ext.rc.emb.vEmb ++ [su.ext.rc.emb.vEmb (su.prep.rect 0).xR] ++
        su.prep.inG1 ++ su.Xb 1 ++ su.prep.inG2 ++ su.Yb 0 ++ su.prep.inG3 ++ su.Yb 1 ++
        su.prep.inG4) := by
  intro su
  rw [su.prep.hrot]
  simp only [LetterHandleSetup.Xb, LetterHandleSetup.Yb, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The program turns `Ω_g` by the place of the corner `x1` of `A`, which is the turn of the
pieces up to whole turns. -/
private theorem lh_shift :
    (letterHandleCropDet idx).ring.Ω_g.idxOf (lhRcD idx st 0).x1 =
      (lhSetup hrun).prep.shift % (lhSetup hrun).ext.rc.Ω_g.length := by
  rw [lhCr_Ω_g hrun, (lhRcD_spec hrun 0).2.2.2.2.2.2.2.1]
  exact (rotate_mod_of_head (lhSetup hrun).ext.rc.hΩ_nd (lh_hrot_cons hrun)).symm

/-- The labels of the hole of the program, turned to start at the boundary `X` of `A`, are those of
the pieces. -/
theorem lhSpD_Ωc : (lhSpD idx st).Ωc = (lhSetup hrun).Ωc := by
  change (letterHandleCropDet idx).ring.Ω_g.rotate
    ((letterHandleCropDet idx).ring.Ω_g.idxOf (lhRcD idx st 0).x1) = _
  rw [lh_shift hrun, lhCr_Ω_g hrun, List.rotate_mod]
  rfl

/-- The slice of `A ++ B ++ C` between the ends of `A` and of `B` is `B`. -/
private theorem lcSlice_of_eq {L A B C : List ℕ} (hL : L = A ++ B ++ C) {lo hi : ℕ}
    (hlo : lo = A.length) (hhi : hi = A.length + B.length) : lcSlice L lo hi = B := by
  unfold lcSlice
  rw [hL, hlo, hhi, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

/-- The first element of a boundary `X` of the pieces. -/
private theorem Xb_idx_head (φ : Fin 2) :
    ((lhSetup hrun).Xb φ).idxOf ((lhSetup hrun).ext.rc.emb.vEmb ((lhSetup hrun).prep.rect φ).x1)
      = 0 := by
  simp [LetterHandleSetup.Xb]

/-- The first element of a boundary `Y` of the pieces. -/
private theorem Yb_idx_head (φ : Fin 2) :
    ((lhSetup hrun).Yb φ).idxOf ((lhSetup hrun).ext.rc.emb.vEmb ((lhSetup hrun).prep.rect φ).yR)
      = 0 := by
  simp [LetterHandleSetup.Yb]

/-- The place of the boundary `X` of `B` in the hole of the program. -/
private theorem lh_pXB :
    (lhSpD idx st).Ωc.idxOf (lhRcD idx st 1).x1 =
      ((lhSetup hrun).Xb 0).length + (lhSetup hrun).prep.inG1.length := by
  rw [lhSpD_Ωc hrun, (lhRcD_spec hrun 1).2.2.2.2.2.2.2.1,
    (lhSetup hrun).Ωc_idx_X (φ := 1) (by simp [LetterHandleSetup.Xb]), Xb_idx_head hrun,
    (lhSetup hrun).offX_one, Nat.add_zero]

/-- The place of the boundary `Y` of `A` in the hole of the program. -/
private theorem lh_pYA :
    (lhSpD idx st).Ωc.idxOf (lhRcD idx st 0).yR =
      ((lhSetup hrun).Xb 0).length + (lhSetup hrun).prep.inG1.length +
        ((lhSetup hrun).Xb 1).length + (lhSetup hrun).prep.inG2.length := by
  rw [lhSpD_Ωc hrun, (lhRcD_spec hrun 0).2.2.2.2.2.2.2.2.2.1,
    (lhSetup hrun).Ωc_idx_Y (φ := 0) (by simp [LetterHandleSetup.Yb]), Yb_idx_head hrun,
    (lhSetup hrun).offY_zero, Nat.add_zero]

/-- The place of the boundary `Y` of `B` in the hole of the program. -/
private theorem lh_pYB :
    (lhSpD idx st).Ωc.idxOf (lhRcD idx st 1).yR =
      ((lhSetup hrun).Xb 0).length + (lhSetup hrun).prep.inG1.length +
        ((lhSetup hrun).Xb 1).length + (lhSetup hrun).prep.inG2.length +
        ((lhSetup hrun).Yb 0).length + (lhSetup hrun).prep.inG3.length := by
  rw [lhSpD_Ωc hrun, (lhRcD_spec hrun 1).2.2.2.2.2.2.2.2.2.1,
    (lhSetup hrun).Ωc_idx_Y (φ := 1) (by simp [LetterHandleSetup.Yb]), Yb_idx_head hrun,
    (lhSetup hrun).offY_one, Nat.add_zero]

/-- The first gap of the program, between the boundaries `X` of `A` and of `B`. -/
theorem lhSpD_inG1 : (lhSpD idx st).inG1 = (lhSetup hrun).prep.inG1 := by
  change lcSlice (lhSpD idx st).Ωc ((lhSpD idx st).Xb 0).length
    ((lhSpD idx st).Ωc.idxOf (lhRcD idx st 1).x1) = _
  rw [lh_pXB hrun, lhSpD_Xb hrun, lhSpD_Ωc hrun]
  exact lcSlice_of_eq (A := (lhSetup hrun).Xb 0) (C := (lhSetup hrun).Xb 1 ++
    (lhSetup hrun).prep.inG2 ++ (lhSetup hrun).Yb 0 ++ (lhSetup hrun).prep.inG3 ++
    (lhSetup hrun).Yb 1 ++ (lhSetup hrun).prep.inG4)
    (by rw [(lhSetup hrun).Ωc_eq]; simp only [List.append_assoc]) rfl rfl

/-- The second gap of the program, between the boundary `X` of `B` and the boundary `Y` of `A`. -/
theorem lhSpD_inG2 : (lhSpD idx st).inG2 = (lhSetup hrun).prep.inG2 := by
  change lcSlice (lhSpD idx st).Ωc ((lhSpD idx st).Ωc.idxOf (lhRcD idx st 1).x1 +
    ((lhSpD idx st).Xb 1).length) ((lhSpD idx st).Ωc.idxOf (lhRcD idx st 0).yR) = _
  rw [lh_pXB hrun, lh_pYA hrun, lhSpD_Xb hrun, lhSpD_Ωc hrun]
  exact lcSlice_of_eq (A := (lhSetup hrun).Xb 0 ++ (lhSetup hrun).prep.inG1 ++ (lhSetup hrun).Xb 1)
    (C := (lhSetup hrun).Yb 0 ++ (lhSetup hrun).prep.inG3 ++ (lhSetup hrun).Yb 1 ++
      (lhSetup hrun).prep.inG4)
    (by rw [(lhSetup hrun).Ωc_eq]; simp only [List.append_assoc])
    (by simp only [List.length_append]) (by simp only [List.length_append])

/-- The third gap of the program, between the boundaries `Y` of `A` and of `B`. -/
theorem lhSpD_inG3 : (lhSpD idx st).inG3 = (lhSetup hrun).prep.inG3 := by
  change lcSlice (lhSpD idx st).Ωc ((lhSpD idx st).Ωc.idxOf (lhRcD idx st 0).yR +
    ((lhSpD idx st).Yb 0).length) ((lhSpD idx st).Ωc.idxOf (lhRcD idx st 1).yR) = _
  rw [lh_pYA hrun, lh_pYB hrun, lhSpD_Yb hrun, lhSpD_Ωc hrun]
  exact lcSlice_of_eq (A := (lhSetup hrun).Xb 0 ++ (lhSetup hrun).prep.inG1 ++
      (lhSetup hrun).Xb 1 ++ (lhSetup hrun).prep.inG2 ++ (lhSetup hrun).Yb 0)
    (C := (lhSetup hrun).Yb 1 ++ (lhSetup hrun).prep.inG4)
    (by rw [(lhSetup hrun).Ωc_eq]; simp only [List.append_assoc])
    (by simp only [List.length_append]) (by simp only [List.length_append])

/-- The fourth gap, as the program computes it. -/
private theorem lhSphereDet_inG4 (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet) :
    (letterHandleSphereDet idx cr rc rfA rfR).inG4 =
      (letterHandleSphereDet idx cr rc rfA rfR).Ωc.drop
        ((letterHandleSphereDet idx cr rc rfA rfR).Ωc.idxOf (rc 1).yR +
          ((letterHandleSphereDet idx cr rc rfA rfR).Yb 1).length) :=
  rfl

/-- The fourth gap of the program, between the boundary `Y` of `B` and the boundary `X` of `A`. -/
theorem lhSpD_inG4 : (lhSpD idx st).inG4 = (lhSetup hrun).prep.inG4 := by
  rw [lhSphereDet_inG4, lh_pYB hrun, lhSpD_Yb hrun, lhSpD_Ωc hrun, (lhSetup hrun).Ωc_eq]
  exact List.drop_left' (by simp only [List.length_append])

/-- **The hole face of the program** is the hole face `fa` of the pieces: the program steps from
the hole flag of the restriction along the hole by the place of `x1`, and the pieces step by
`shift`. The two agree, since the hole has as many flags as `Ω_g` has labels
(`letterAnnulus_props`). -/
theorem lhSpD_fa : (lhSpD idx st).fa = (lhSetup hrun).fa.1 := by
  wr_set su := lhSetup hrun
  have hM_A : (lhRfA idx).M = su.msA.M'.toNodeMap := (lhRfA_meta hrun).1
  have hhole := lhCr_hole_out hrun
  have hhole_lt : (letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F := by
    rw [hhole, hM_A]; exact (letterHole su.ext.rc su.msA).2
  change (if h : (letterHandleCropDet idx).ring.hole_out < (lhRfA idx).M.F then
    ((lhRfA idx).M.faceStep^[(letterHandleCropDet idx).ring.Ω_g.idxOf (lhRcD idx st 0).x1]
      ⟨(letterHandleCropDet idx).ring.hole_out, h⟩).1 else 0) = _
  rw [dite_eq_left hhole_lt]
  have hfl : su.msA.M'.toMap.faceLength (letterHole su.ext.rc su.msA) = su.ext.rc.Ω_g.length := by
    have h := congrArg List.length (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.1
    simpa [NodeMap.faceLabs, Map.faceFlags] using h
  have hiter : su.msA.M'.toMap.faceStep^[su.prep.shift] (letterHole su.ext.rc su.msA) =
      su.msA.M'.toMap.faceStep^[su.prep.shift % su.ext.rc.Ω_g.length]
        (letterHole su.ext.rc su.msA) := by
    rw [← hfl, su.msA.M'.toMap.faceStep_iterate_mod_faceLength]
  have hstep_eq : ∀ {M₁ M₂ : NodeMap} (_ : M₁ = M₂) {f1 f2 : ℕ} (_ : f1 = f2)
      (h1 : f1 < M₁.F) (h2 : f2 < M₂.F) (k : ℕ),
      (M₁.faceStep^[k] ⟨f1, h1⟩).1 = (M₂.faceStep^[k] ⟨f2, h2⟩).1 := by
    intro M₁ M₂ hM f1 f2 hf; subst hM; subst hf; intros; rfl
  rw [lh_shift hrun, hstep_eq hM_A hhole hhole_lt (letterHole su.ext.rc su.msA).2]
  exact congrArg Fin.val hiter.symm

/-! ### The eight pieces -/

/-- A vertex of `N` is marked by `markListMask N ls` with a `1` exactly when it is in `ls`. -/
private theorem markListMask_getD_eq_one_iff (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 1 ↔ i ∈ ls := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp [h]

/-- **The program cuts the `X` radial path of path `k` where it first meets `Ω_g`**, as the pieces
do (`LetterHandleSetup.fX`): the radial path is orthogonal to the nest, so it meets `Ω_g`
(`letterFirst_spec`), and the program reads the first vertex marked in the mask of `Ω_g`
(`bandCutDet_spec`). -/
theorem lhSpD_fX (φ : Fin 2) (k : Fin (8 * idx.n)) :
    bandCutDet (lhRadXDet idx (lhRcD idx st) φ k.1) (letterHandleCropDet idx).ring.omMask =
      (lhSetup hrun).fX φ k := by
  wr_set su := lhSetup hrun
  rw [lhRadXDet_eq hrun, lhCr_omMask hrun]
  obtain ⟨hf, hfΩ, hpre, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hX_orth φ (su.ext.sel φ k))
  refine bandCutDet_spec (S := {v | v ∈ su.ext.rc.Ω_g}) (fun j hj => ?_) hf hfΩ hpre
  rw [List.getD_eq_getElem _ _ hj]
  exact markListMask_getD_eq_one_iff idx.S.graph.n su.ext.rc.Ω_g
    ((su.hX_orth φ (su.ext.sel φ k)).1.1.2.2.2.1 _ (List.getElem_mem hj))

/-- **The program cuts the `Y` radial path of path `k` where it first meets `Ω_g`**
(`LetterHandleSetup.fY`), as for `lhSpD_fX`. -/
theorem lhSpD_fY (φ : Fin 2) (k : Fin (8 * idx.n)) :
    bandCutDet (lhRadYDet idx (lhRcD idx st) φ k.1) (letterHandleCropDet idx).ring.omMask =
      (lhSetup hrun).fY φ k := by
  wr_set su := lhSetup hrun
  rw [lhRadYDet_eq hrun, lhCr_omMask hrun]
  obtain ⟨hf, hfΩ, hpre, -, -⟩ :=
    letterFirst_spec su.ext.rc su.hCyl (su.hY_orth φ (su.ext.sel φ k))
  refine bandCutDet_spec (S := {v | v ∈ su.ext.rc.Ω_g}) (fun j hj => ?_) hf hfΩ hpre
  rw [List.getD_eq_getElem _ _ hj]
  exact markListMask_getD_eq_one_iff idx.S.graph.n su.ext.rc.Ω_g
    ((su.hY_orth φ (su.ext.sel φ k)).1.1.2.2.2.1 _ (List.getElem_mem hj))

end Handle

/-- The leg of the `X` radial path of path `k` of the program: from its contact with the cycle of
the extra level to its first contact with `Ω_g`. -/
private noncomputable abbrev lhLegXP (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2)
    (k : ℕ) : Path :=
  (lhRadXDet idx (lhRcD idx st) φ k).subpath
    (lastIdxInMask (markListMask idx.S.graph.n
      (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
      (lhRadXDet idx (lhRcD idx st) φ k).verts)
    (bandCutDet (lhRadXDet idx (lhRcD idx st) φ k) (letterHandleCropDet idx).ring.omMask)

/-- The leg of the `Y` radial path of path `k` of the program. -/
private noncomputable abbrev lhLegYP (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2)
    (k : ℕ) : Path :=
  (lhRadYDet idx (lhRcD idx st) φ k).subpath
    (lastIdxInMask (markListMask idx.S.graph.n
      (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
      (lhRadYDet idx (lhRcD idx st) φ k).verts)
    (bandCutDet (lhRadYDet idx (lhRcD idx st) φ k) (letterHandleCropDet idx).ring.omMask)

/-- The four arcs of the extra level of the program. -/
private noncomputable abbrev lhArcsP (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    Path × Path × Path × Path :=
  lhLevelArcsDet idx.S.graph.n idx.n (lhRadXDet idx (lhRcD idx st)) (lhRadYDet idx (lhRcD idx st))
    (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)) (3 * idx.n + 2)

/-- The piece of the program of an annulus path, with the hole face `fa` and the labels `Ωc`. -/
private noncomputable abbrev lhPieceAP (idx : Lemma107Idx) (fa : ℕ) (Ωc : List ℕ) (P : Path) :
    LetterCrossChordDet :=
  let t := tracePathDet P (lcIsNodeFn (lhRfA idx).M idx.S.graph.n)
    (lcEdgeCellFn (letterHandleCropDet idx).ring.outerCells idx.S.graph.m) (lhRfA idx).chord
  lcBuildChordPiece (lhRfA idx).M fa Ωc t.1 t.2

/-- The piece of the program of a path of the rectangle of family `φ`. -/
private noncomputable abbrev lhPieceRP (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2)
    (Λ : List ℕ) (P : Path) : LetterCrossChordDet :=
  let t := tracePathDet P (lcIsNodeFn (lhRfR idx st φ).M idx.S.graph.n)
    (lcEdgeCellFn (lhRcD idx st φ).rectCells idx.S.graph.m) (lhRfR idx st φ).chord
  lcBuildChordPiece (lhRfR idx st φ).M (lhRcD idx st φ).f_rect Λ t.1 t.2

/-- The eight pieces of the program, as it computes them. -/
private theorem lhSpD_pieces_def (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    let sp := lhSpD idx st
    let aS := 2 + (3 * idx.n + 2); let bS := 8 * idx.n - 3 - (3 * idx.n + 2)
    sp.W1 = lhPieceAP idx sp.fa sp.Ωc (((lhLegXP idx st 1 aS).reverse.append
      (lhArcsP idx st).1.reverse).append (lhLegXP idx st 0 bS)) ∧
    sp.W2 = lhPieceAP idx sp.fa sp.Ωc (((lhLegYP idx st 0 bS).reverse.append
      (lhArcsP idx st).2.1.reverse).append (lhLegXP idx st 1 bS)) ∧
    sp.W3 = lhPieceAP idx sp.fa sp.Ωc (((lhLegYP idx st 1 bS).reverse.append
      (lhArcsP idx st).2.2.1.reverse).append (lhLegYP idx st 0 aS)) ∧
    sp.W4 = lhPieceAP idx sp.fa sp.Ωc (((lhLegXP idx st 0 aS).reverse.append
      (lhArcsP idx st).2.2.2.reverse).append (lhLegYP idx st 1 aS)) ∧
    (∀ φ, sp.S1 φ = lhPieceRP idx st φ (sp.Λ φ) (lhRailDet (lhRcD idx st) φ aS)) ∧
    (∀ φ, sp.S2 φ = lhPieceRP idx st φ (sp.Λ φ) (lhRailDet (lhRcD idx st) φ bS).reverse) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

section Pieces

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  (hrun : LetterHandleRunHit cc st run)

/-- The leg of an `X` radial path of the program is the leg of the pieces: the contact is that of
the level cycles (`letterHandle_contactX`), the cut is the first contact with `Ω_g` (`lhSpD_fX`),
and the radial path is that of the run (`lhRadXDet_eq`). -/
private theorem lhLegXP_eq (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhLegXP idx st φ k.1 = (lhSetup hrun).legX φ k := by
  have hc : lastIdxInMask (markListMask idx.S.graph.n
      (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
      (lhRadXDet idx (lhRcD idx st) φ k.1).verts = (lhSetup hrun).cyc.ax (letterEx idx.n) φ k :=
    letterHandle_contactX hrun (lhSetup hrun).cyc (letterEx idx.n) φ k
  unfold lhLegXP
  rw [hc, lhSpD_fX hrun, lhRadXDet_eq hrun]
  rfl

/-- The leg of a `Y` radial path of the program is the leg of the pieces. -/
private theorem lhLegYP_eq (φ : Fin 2) (k : Fin (8 * idx.n)) :
    lhLegYP idx st φ k.1 = (lhSetup hrun).legY φ k := by
  have hc : lastIdxInMask (markListMask idx.S.graph.n
      (lhRingAtDet idx (letterHandleCropDet idx) (3 * idx.n + 2)).verts)
      (lhRadYDet idx (lhRcD idx st) φ k.1).verts = (lhSetup hrun).cyc.ay (letterEx idx.n) φ k :=
    letterHandle_contactY hrun (lhSetup hrun).cyc (letterEx idx.n) φ k
  unfold lhLegYP
  rw [hc, lhSpD_fY hrun, lhRadYDet_eq hrun]
  rfl

/-- The arcs of the extra level of the program are those of the level cycles of the pieces. -/
private theorem lhArcsP_eq :
    lhArcsP idx st = ((lhSetup hrun).cyc.arc1 (letterEx idx.n),
      (lhSetup hrun).cyc.arc2 (letterEx idx.n), (lhSetup hrun).cyc.arc3 (letterEx idx.n),
      (lhSetup hrun).cyc.arc4 (letterEx idx.n)) :=
  letterHandle_levelArcs hrun (lhSetup hrun).cyc (letterEx idx.n)

/-- An annulus piece of the program, read on the pieces. -/
private theorem lhPieceAP_eq (P : Path) :
    let su := lhSetup hrun
    let tr := tracePathDet P (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) (lhRfA idx).chord
    lhPieceAP idx (lhSpD idx st).fa (lhSpD idx st).Ωc P =
      lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2 := by
  intro su tr
  unfold lhPieceAP
  rw [lhSpD_fa hrun, lhSpD_Ωc hrun, (lhRfA_meta hrun).1, lhCr_outerCells hrun]

/-- A rectangle piece of the program, read on the pieces. -/
private theorem lhPieceRP_eq (φ : Fin 2) (P : Path) :
    let su := lhSetup hrun
    let tr := tracePathDet P (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m) (lhRfR idx st φ).chord
    lhPieceRP idx st φ ((lhSpD idx st).Λ φ) P =
      lcBuildChordPiece (su.msR φ).M'.toNodeMap (su.fr φ).1 (su.Λ φ) tr.1 tr.2 := by
  intro su tr
  unfold lhPieceRP
  rw [lhSpD_Λ hrun, (lhRfR_meta hrun φ).1, (lhRcD_spec hrun φ).2.2.1, (lhRcD_spec hrun φ).2.1]
  rfl

/-- The path `a*` of the extra level, as the program writes it. -/
private theorem lhAS : 2 + (3 * idx.n + 2) = (lhSetup hrun).aS.1 := rfl

/-- The path `b*` of the extra level, as the program writes it. -/
private theorem lhBS : 8 * idx.n - 3 - (3 * idx.n + 2) = (lhSetup hrun).bS.1 := rfl

/-- **The chord `W1` of the program** is the piece of the trace of the path `W1` of the pieces in
the refined annulus. -/
theorem lhSpD_W1 :
    let su := lhSetup hrun
    let tr := tracePathDet su.pathW1 (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) (lhRfA idx).chord
    (lhSpD idx st).W1 = lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2 := by
  intro su tr
  rw [(lhSpD_pieces_def idx st).1, lhPieceAP_eq hrun, lhAS hrun, lhBS hrun,
    lhLegXP_eq hrun 1 su.aS, lhLegXP_eq hrun 0 su.bS, lhArcsP_eq hrun]
  rfl

/-- **The chord `W2` of the program** is the piece of the trace of the path `W2` of the pieces. -/
theorem lhSpD_W2 :
    let su := lhSetup hrun
    let tr := tracePathDet su.pathW2 (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) (lhRfA idx).chord
    (lhSpD idx st).W2 = lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2 := by
  intro su tr
  rw [(lhSpD_pieces_def idx st).2.1, lhPieceAP_eq hrun, lhBS hrun,
    lhLegYP_eq hrun 0 su.bS, lhLegXP_eq hrun 1 su.bS, lhArcsP_eq hrun]
  rfl

/-- **The chord `W3` of the program** is the piece of the trace of the path `W3` of the pieces. -/
theorem lhSpD_W3 :
    let su := lhSetup hrun
    let tr := tracePathDet su.pathW3 (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) (lhRfA idx).chord
    (lhSpD idx st).W3 = lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2 := by
  intro su tr
  rw [(lhSpD_pieces_def idx st).2.2.1, lhPieceAP_eq hrun, lhAS hrun, lhBS hrun,
    lhLegYP_eq hrun 1 su.bS, lhLegYP_eq hrun 0 su.aS, lhArcsP_eq hrun]
  rfl

/-- **The chord `W4` of the program** is the piece of the trace of the path `W4` of the pieces. -/
theorem lhSpD_W4 :
    let su := lhSetup hrun
    let tr := tracePathDet su.pathW4 (lcIsNodeFn su.msA.M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn su.ext.rc.outerCells idx.S.graph.m) (lhRfA idx).chord
    (lhSpD idx st).W4 = lcBuildChordPiece su.msA.M'.toNodeMap su.fa.1 su.Ωc tr.1 tr.2 := by
  intro su tr
  rw [(lhSpD_pieces_def idx st).2.2.2.1, lhPieceAP_eq hrun, lhAS hrun,
    lhLegXP_eq hrun 0 su.aS, lhLegYP_eq hrun 1 su.aS, lhArcsP_eq hrun]
  rfl

/-- **The chord `S1 φ` of the program** is the piece of the trace of path `a*` of family `φ` in
the refined rectangle (`lhRailDet_eq`). -/
theorem lhSpD_S1 (φ : Fin 2) :
    let su := lhSetup hrun
    let tr := tracePathDet (su.pathS1 φ) (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m) (lhRfR idx st φ).chord
    (lhSpD idx st).S1 φ =
      lcBuildChordPiece (su.msR φ).M'.toNodeMap (su.fr φ).1 (su.Λ φ) tr.1 tr.2 := by
  intro su tr
  rw [(lhSpD_pieces_def idx st).2.2.2.2.1 φ, lhAS hrun, lhRailDet_eq hrun φ su.aS,
    lhPieceRP_eq hrun]
  rfl

/-- **The chord `S2 φ` of the program** is the piece of the trace of path `b*` of family `φ`,
backwards. -/
theorem lhSpD_S2 (φ : Fin 2) :
    let su := lhSetup hrun
    let tr := tracePathDet (su.pathS2 φ) (lcIsNodeFn (su.msR φ).M'.toNodeMap idx.S.graph.n)
      (lcEdgeCellFn (liftRectCells su.ext.rc (su.prep.rect φ)) idx.S.graph.m) (lhRfR idx st φ).chord
    (lhSpD idx st).S2 φ =
      lcBuildChordPiece (su.msR φ).M'.toNodeMap (su.fr φ).1 (su.Λ φ) tr.1 tr.2 := by
  intro su tr
  rw [(lhSpD_pieces_def idx st).2.2.2.2.2 φ, lhBS hrun, lhRailDet_eq hrun φ su.bS,
    lhPieceRP_eq hrun]
  rfl

end Pieces

end

end MinorDecomp
