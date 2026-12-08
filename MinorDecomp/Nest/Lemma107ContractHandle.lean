/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107ContractAsm
public import MinorDecomp.Nest.BandAlgoLetterHandleCertifies
import MinorDecomp.Wram.FastArithHook

/-!
# From the Handle Run Specification to `lemma107LetterSpec`

Bridges the Word-RAM implementation specification of the handle program (`lemma107HandleRunSpec`),
whose postcondition asserts that the emitted words equal `(letterHandleDet idx st).answerWords`
for a certified strip output `st`, to the contract-level letter specification
`lemma107LetterSpec w wallBandStepD c .handle`, via `letterHandleDet_certifies`
(`MinorDecomp/Nest/BandAlgoLetterHandleCertifies.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest

@[expose] public section

/-- Pure postcondition of the handle run program on `idx`: there is a strip output `st` meeting
the hypothesis of `letterHandleDet_certifies` (`BandAlgoLetterHandleCertifies.lean`) such that
`out` is the answer word list written for `letterHandleDet idx st`. -/
noncomputable def lemma107HandleRunPost (idx : Lemma107Idx) (out : List ℕ) : Prop :=
  ∃ (st : LetterHandleStripOut),
    (∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
      LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) ∧
    out = (letterHandleDet idx st).answerWords

/-- Word-RAM specification of the handle program for Lemma 10.7 (`lem:band-step`): the precondition
of `lemma107LetterSpec w wallBandStepD c .handle`, and the postcondition of `lemma107Spec` with
`lemma107HandleRunPost idx out` in place of `IsLemma107Answer wallBandStepD idx out`. -/
noncomputable def lemma107HandleRunSpec (w : ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma107Idx where
  pre := (lemma107LetterSpec w wallBandStepD c .handle).pre
  post := fun idx args v =>
    ⨆ (cylPtr : ℕ) (linkPtr : ℕ) (gapPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length, linkPtr,
        idx.linkEnc.length, gapPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + lemma107Cost c idx ∧
      lemma107HandleRunPost idx out⌝ *
    Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc * Assn.list gapPtr idx.gapEnc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

section Certify

attribute [local irreducible] Lemma107Idx.cylEnc Lemma107Idx.linkEnc Lemma107Idx.gapEnc
  Lemma107Pre IsLemma107Answer lemma107Cost letterHandleDet

/-- **From the handle run specification to the handle letter specification.** Any procedure
meeting `lemma107HandleRunSpec w c` meets `lemma107LetterSpec w wallBandStepD c .handle`, by
`letterHandleDet_certifies`. -/
theorem lemma107HandleRun_meets_letterSpec {w : ℕ} {p : Program} {f : ℕ} {c : ℕ × ℕ → ℕ}
    (h : Meets w p f (lemma107HandleRunSpec w c)) :
    Meets w p f (lemma107LetterSpec w wallBandStepD c .handle) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun idx args => ?_⟩
  by_cases hcond : idx.ℓ = .handle ∧ Lemma107Pre wallBandStepD idx
  · obtain ⟨hℓ, hpre⟩ := hcond
    refine (ht idx args).conseq (fun _ => Assn.le_mul_gc _) (fun o _ => ?_)
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [lemma107HandleRunSpec, lemma107LetterSpec, lemma107Spec]
    refine iSup_le fun cylPtr => iSup_le fun linkPtr => iSup_le fun gapPtr => iSup_le fun hp =>
      iSup_le fun outPtr => iSup_le fun out => ?_
    refine le_iSup_of_le cylPtr (le_iSup_of_le linkPtr (le_iSup_of_le gapPtr
      (le_iSup_of_le hp (le_iSup_of_le outPtr (le_iSup_of_le out ?_)))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hout1, hout2, hv, hpost⟩ => ?_
    obtain ⟨st, hst, rfl⟩ := hpost
    exact Assn.le_pure_mul
      ⟨hargs, hout1, hout2, hv, letterHandleDet_certifies idx hℓ hpre hst⟩ le_rfl
  · have hbot : (lemma107LetterSpec w wallBandStepD c .handle).pre idx args ≤ ⊥ := by
      simp only [lemma107LetterSpec]
      refine iSup_le fun cylPtr => iSup_le fun linkPtr => iSup_le fun gapPtr =>
        iSup_le fun hp => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, hℓ, hpre, _⟩ => (hcond ⟨hℓ, hpre⟩).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * (lemma107LetterSpec w wallBandStepD c .handle).pre idx args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end Certify

end

end MinorDecomp
