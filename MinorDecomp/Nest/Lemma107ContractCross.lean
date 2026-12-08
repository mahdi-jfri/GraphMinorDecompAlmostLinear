/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107ContractAsm
public import MinorDecomp.Nest.BandAlgoLetterCrossCertStrip
import MinorDecomp.Wram.FastArithHook

/-!
# From the Crosscap Run Specification to `lemma107LetterSpec`

Bridges the Word-RAM implementation specification of the crosscap program
(`lemma107CrossRunSpec`), whose postcondition asserts that the emitted words equal
`(letterCrossDet idx st).answerWords` for a certified strip output `st` satisfying
`LetterCrossStripValid`, to the contract-level letter specification
`lemma107LetterSpec w wallBandStepD c .crosscap`, given the crosscap pipeline certificate
`hcert` (the exact statement of `letterCrossDet_certifies`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest

@[expose] public section

/-- Pure postcondition of the crosscap run program on `idx`: there is a strip output `st`
meeting `LetterCrossStripValid` (`BandAlgoLetterCrossCertStrip.lean`) for some Stage 1 restriction
certificate `cc` such that `out` is the answer word list written for
`letterCrossDet idx st`. -/
noncomputable def lemma107CrossRunPost (idx : Lemma107Idx) (out : List ℕ) : Prop :=
  ∃ (st : LetterCrossStripOut),
    (∃ (hn : 10 ≤ idx.n) (hs : 0 < idx.s)
      (hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s)
      (hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K)
      (cc : LetterCrossCropCert idx hn hs hc_room hK),
      LetterCrossStripValid idx hn hs hc_room hK cc st) ∧
    out = (letterCrossDet idx st).answerWords

/-- Word-RAM specification of the crosscap program for Lemma 10.7 (`lem:band-step`): the
precondition of `lemma107LetterSpec w wallBandStepD c .crosscap`, and the postcondition of
`lemma107Spec` with `lemma107CrossRunPost idx out` in place of
`IsLemma107Answer wallBandStepD idx out`. -/
noncomputable def lemma107CrossRunSpec (w : ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma107Idx where
  pre := (lemma107LetterSpec w wallBandStepD c .crosscap).pre
  post := fun idx args v =>
    ⨆ (cylPtr : ℕ) (linkPtr : ℕ) (gapPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length, linkPtr,
        idx.linkEnc.length, gapPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + lemma107Cost c idx ∧
      lemma107CrossRunPost idx out⌝ *
    Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc * Assn.list gapPtr idx.gapEnc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

section CrossCertify

attribute [local irreducible] Lemma107Idx.cylEnc Lemma107Idx.linkEnc Lemma107Idx.gapEnc
  Lemma107Pre IsLemma107Answer lemma107Cost letterCrossDet

/-- **From the crosscap run specification to the crosscap letter specification.** Given the
crosscap pipeline certificate `hcert` (the exact signature of `letterCrossDet_certifies`), any
procedure meeting `lemma107CrossRunSpec w c` meets
`lemma107LetterSpec w wallBandStepD c .crosscap`. -/
theorem lemma107CrossRun_meets_letterSpec {w : ℕ} {p : Program} {f : ℕ} {c : ℕ × ℕ → ℕ}
    (hcert : ∀ (idx : Lemma107Idx) (_hℓ : idx.ℓ = .crosscap)
      (_hpre : Lemma107Pre wallBandStepD idx)
      {hn : 10 ≤ idx.n} {hs : 0 < idx.s}
      {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
      {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
      (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
      (_hValid : LetterCrossStripValid idx hn hs hc_room hK cc st),
      IsLemma107Answer wallBandStepD idx (letterCrossDet idx st).answerWords)
    (h : Meets w p f (lemma107CrossRunSpec w c)) :
    Meets w p f (lemma107LetterSpec w wallBandStepD c .crosscap) := by
  obtain ⟨body, hproc, ht⟩ := h
  refine ⟨body, hproc, fun idx args => ?_⟩
  by_cases hcond : idx.ℓ = .crosscap ∧ Lemma107Pre wallBandStepD idx
  · obtain ⟨hℓ, hpre⟩ := hcond
    refine (ht idx args).conseq (fun _ => Assn.le_mul_gc _) (fun o _ => ?_)
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [lemma107CrossRunSpec, lemma107LetterSpec, lemma107Spec]
    refine iSup_le fun cylPtr => iSup_le fun linkPtr => iSup_le fun gapPtr => iSup_le fun hp =>
      iSup_le fun outPtr => iSup_le fun out => ?_
    refine le_iSup_of_le cylPtr (le_iSup_of_le linkPtr (le_iSup_of_le gapPtr
      (le_iSup_of_le hp (le_iSup_of_le outPtr (le_iSup_of_le out ?_)))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hout1, hout2, hv, hpost⟩ => ?_
    obtain ⟨st, ⟨hn, hs, hc_room, hK, cc, hValid⟩, rfl⟩ := hpost
    exact Assn.le_pure_mul
      ⟨hargs, hout1, hout2, hv, hcert idx hℓ hpre cc st hValid⟩ le_rfl
  · have hbot : (lemma107LetterSpec w wallBandStepD c .crosscap).pre idx args ≤ ⊥ := by
      simp only [lemma107LetterSpec]
      refine iSup_le fun cylPtr => iSup_le fun linkPtr => iSup_le fun gapPtr =>
        iSup_le fun hp => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, hℓ, hpre, _⟩ => (hcond ⟨hℓ, hpre⟩).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * (lemma107LetterSpec w wallBandStepD c .crosscap).pre idx args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end CrossCertify

end

end MinorDecomp
