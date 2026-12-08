/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107PlanarContractAsm
public import MinorDecomp.Nest.BandAlgoPlanarCertMain
import MinorDecomp.Wram.FastArithHook

/-!
# From the Planar Picture Run Specification to `planarPictureSpec`

Defines the Word-RAM implementation specification `lemma107PlanarRunSpec w c` of the planar
picture entry (`bandPlanarPictureRun`) of Lemma 10.7 (`lem:band-step`, Section 10),
whose postcondition asserts that the emitted words equal `planarPictureWordsDet I st` for a strip
output `st` satisfying the exact strip hypothesis `PlanarStripPost` of
`planarPictureDet_certifies` (`Nest/BandAlgoPlanarCertMain.lean`).

Proves the bridge `lemma107PlanarRun_meets_pictureSpec`: any procedure meeting
`lemma107PlanarRunSpec w c` meets `planarPictureSpec w wallBandStepD c`, by
`planarPictureDet_certifies`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest

@[expose] public section

/-- Pure postcondition of the planar picture run program on `I`: there is a strip output `st`
meeting the exact hypothesis `PlanarStripPost` of `planarPictureDet_certifies` for some Stage 1
restriction certificate `cc` and remainder `rem`, such that `out` equals
`planarPictureWordsDet I st`. -/
noncomputable def lemma107PlanarRunPost (I : Lemma107PlanarInput) (out : List ℕ) : Prop :=
  ∃ (st : PlanarStripOut),
    (∃ (cc : PlanarCropCert I) (rem : ℕ),
      PlanarStripPost
        (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem) st) ∧
    out = planarPictureWordsDet I st

/-- Word-RAM specification of the planar picture run program for Lemma 10.7 (`lem:band-step`): the
precondition of `planarPictureSpec w wallBandStepD c`, and the postcondition of `planarPictureSpec`
with `lemma107PlanarRunPost I out` in place of `IsPlanarPictureAnswer wallBandStepD I out`. -/
noncomputable def lemma107PlanarRunSpec (w : ℕ) (c : ℕ × ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ) where
  pre := (planarPictureSpec w wallBandStepD c).pre
  post := fun (I, rem) args v =>
    ⨆ (inPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + planarPictureCost c I ∧
      lemma107PlanarRunPost I out⌝ *
    Assn.list inPtr I.enc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v rem

section PlanarCertify

attribute [local irreducible] Lemma107PlanarInput.enc Lemma107PlanarInput.Pre
  IsPlanarPictureAnswer planarPictureCost planarPictureWordsDet

/-- **From the planar run specification to `planarPictureSpec`.** Any procedure meeting
`lemma107PlanarRunSpec w c` meets `planarPictureSpec w wallBandStepD c`, by
`planarPictureDet_certifies`. -/
theorem lemma107PlanarRun_meets_pictureSpec {w : ℕ} {p : Program} {f : ℕ} {c : ℕ × ℕ → ℕ}
    (h : Meets w p f (lemma107PlanarRunSpec w c)) :
    Meets w p f (planarPictureSpec w wallBandStepD c) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun ⟨I, rem⟩ args => ?_⟩
  by_cases hpre : I.Pre wallBandStepD
  · refine (ht (I, rem) args).conseq (fun _ => Assn.le_mul_gc _) (fun o _ => ?_)
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [lemma107PlanarRunSpec, planarPictureSpec]
    refine iSup_le fun inPtr => iSup_le fun hp => iSup_le fun outPtr => iSup_le fun out => ?_
    refine le_iSup_of_le inPtr (le_iSup_of_le hp (le_iSup_of_le outPtr (le_iSup_of_le out ?_)))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hout1, hout2, hv, hpost⟩ => ?_
    obtain ⟨st, ⟨cc, srem, hst⟩, rfl⟩ := hpost
    exact Assn.le_pure_mul
      ⟨hargs, hout1, hout2, hv, planarPictureDet_certifies I hpre cc hst⟩ le_rfl
  · have hbot : (planarPictureSpec w wallBandStepD c).pre (I, rem) args ≤ ⊥ := by
      simp only [planarPictureSpec]
      refine iSup_le fun inPtr => iSup_le fun hp => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, hI, _⟩ => (hpre hI).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * (planarPictureSpec w wallBandStepD c).pre (I, rem) args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end PlanarCertify

end

end MinorDecomp
