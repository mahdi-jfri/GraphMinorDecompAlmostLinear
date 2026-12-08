/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
public import MinorDecomp.Nest.BandAlgoLetterHandleCertRect
public import MinorDecomp.Nest.BandAlgoLetterHandleSides
public import MinorDecomp.Nest.Lemma107LetterHandleSetupEx
import MinorDecomp.Wram.FastArithHook

/-!
# The pieces of a handle band with the maps of the program

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, in the handle case, puts together the restricted graph with
its two strips, the two rectangles, the level cycles and three refined maps (`LetterHandleSetup`).
The planar `letterHandleSetup_of_run` shows that such pieces exist for a given run. The certificate
of the letter program needs pieces made of the objects the program computes. Here we build them
(`letterHandleSetupOfHit`) from

* a run, which in the certificate is the run read from the programs (`LetterHandleRunHit`),
* given rectangles of its two strips (the rectangles of the program, once they are certified),
* the refined annulus and rectangles with the maps of the program (`letterRefineAnnulus_det`,
  `letterRefineRect_det`).

The level cycles are some level cycles on these pieces (`letterHandleCycles_of_prep`). By
definition they are level cycles on the run (`LetterHandleRunCycles`), so the program computes
them (`letterHandleSphereDet_D`), and the choice does not matter.

The rectangles of these pieces are the given ones (`letterHandleSetupOfHit_prep_rect`).
-/

namespace MinorDecomp

@[expose] public section

variable {idx : Lemma107Idx} {H : LetterHandlePre idx}

/-- The linkage of a handle band has one path for each pair of radial paths. -/
theorem lh_L_length (H : LetterHandlePre idx) :
    idx.L.length = ((BandKind.letter .handle).pairs idx.r).length := by
  rw [H.hlink.2.1.1, bandRayPairs, List.length_map]

/-- The rectangles of a handle band for given rectangles of the strips of the run
(`letterHandle_prep_of_rect`, with the input of Lemma 10.7). -/
theorem lh_prep_exists (H : LetterHandlePre idx)
    (run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx))
    (rect : (φ : Fin 2) → RetainedRectData run.rc.S_g run.Z_g (8 * idx.n)
      (bandStep_8n_ge4 H.hn) (run.st φ)) :
    ∃ prep : LetterHandlePrep idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) run.toLetterHandleExtract,
      ∀ φ, prep.rect φ = rect φ :=
  letterHandle_prep_of_rect H.hCyl (fun _ _ => H.hP.1 _) (fun _ _ => H.hP.1 _)
    (letterHandle_all_disj H.hP (fun _ _ hab => hab) H.hgap H.hin) idx.L
    (fun t : Fin (letterHandleSel (lhBlk idx H.hK)).length =>
      idx.P (letterHandleSel (lhBlk idx H.hK))[t])
    (letterHandle_L_path (lh_L_length H) H.hlink)
    (fun φ => letterHandle_P_in_crop (lh_L_length H) H.hlink (fun _ _ hab => hab) φ)
    (letterHandle_P_disj H.hlink) run rect

/-- **The pieces of a handle band, for the run of the programs and given rectangles.** The
restricted graph and the strips are those of `run`, and the rectangles are `rect`
(`lh_prep_exists`). The level cycles are some level cycles on them (`letterHandleCycles_of_prep`).
The refined annulus and the refined rectangles have the maps of the program
(`letterRefineAnnulus_det`, `letterRefineRect_det`). -/
noncomputable def letterHandleSetupOfHit (H : LetterHandlePre idx)
    (run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx))
    (rect : (φ : Fin 2) → RetainedRectData run.rc.S_g run.Z_g (8 * idx.n)
      (bandStep_8n_ge4 H.hn) (run.st φ)) :
    LetterHandleSetup idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
      (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) :=
  let prep := (lh_prep_exists H run rect).choose
  { ext := run.toLetterHandleExtract
    prep := prep
    cyc := (letterHandleCycles_of_prep H.hS H.hCyl H.hn H.hc_room (lhPaths idx) (lhRadX idx H.hK)
      (lhRadY idx H.hK) (lhRadG idx) (fun _ _ => H.hP.1 _) (fun _ _ => H.hP.1 _)
      (fun _ => H.hP.1 _) (letterHandle_all_disj H.hP (fun _ _ hab => hab) H.hgap H.hin)
      (letterHandle_all_cyc H.hP (fun _ _ hab => hab) H.hgap H.hin) (letterHandle_P_disj H.hlink)
      run.toLetterHandleExtract prep).some
    msA := (letterRefineAnnulus_det run.rc).choose
    msR := fun φ => (letterRefineRect_det run.rc (prep.rect φ)).choose
    hS := H.hS
    hCyl := H.hCyl
    hX_orth := fun _ _ => H.hP.1 _
    hY_orth := fun _ _ => H.hP.1 _
    hG_orth := fun _ => H.hP.1 _
    hAll_disj := letterHandle_all_disj H.hP (fun _ _ hab => hab) H.hgap H.hin
    hP_disj := letterHandle_P_disj H.hlink
    hmsA_sides := (letterRefineAnnulus_det run.rc).choose_spec.2.1 }

variable {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  {rect : (φ : Fin 2) → RetainedRectData run.rc.S_g run.Z_g (8 * idx.n) (bandStep_8n_ge4 H.hn)
    (run.st φ)}

/-- The rectangles of the pieces are the given ones. -/
theorem letterHandleSetupOfHit_prep_rect (φ : Fin 2) :
    (letterHandleSetupOfHit H run rect).prep.rect φ = rect φ :=
  (lh_prep_exists H run rect).choose_spec φ

end

end MinorDecomp
