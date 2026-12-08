/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.Lemma107PlanarContractClose
public import MinorDecomp.Nest.BandAlgoPlanarModCrop
public import MinorDecomp.Nest.BandAlgoPlanarPictureMod
import MinorDecomp.Nest.L107ChildMod
import MinorDecomp.Nest.BandAlgoPlanarRunPackMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Discharging Stages (a), (f), the Picture Module, and the Children Module of
`Lemma107PlanarContract`

Plugs the verified Stage (a) module `lpRunCropMod` (`BandAlgoPlanarModCrop.lean`), the planar
picture module `bandPlanarPictureMod` (`BandAlgoPlanarPictureMod.lean`), the planar children
module `l107ChildMod` (`L107ChildMod.lean`), and the Stage (f) module `lpRunPackMod`
(`BandAlgoPlanarRunPackMod.lean`) into `lemma107PlanarContract_of_stage_modules`
(`Lemma107PlanarContractClose.lean`):

- `lpRunCropMod_stageA_meets`: verify that `lpRunCropMod` with entry
  `"lpRunCrop"` and computable constant `lpRunCropC` satisfies the exact Stage (a) hypotheses of
  `lemma107PlanarContract_of_stage_modules` whenever the picture module `mPic` places the four
  base modules Stage (a) calls (`lcGlueBaseMod`, `bandCropMod`, `bandLayersMod`, `bandRectMod`).
- `lemma107PlanarContract_of_stages_ef`: instantiates `mPic := bandPlanarPictureMod`, Stage (a)
  (`lpRunCropMod`), Stage (f) (`lpRunPackMod`), and `mCh := l107ChildMod`, leaving only the
  Stage (e) module (`lpRunMainSpheresHostSpec`) as a hypothesis.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wram

/-! ## 1. Transporting Base-Module Placements Across `idxBase` Agreement -/

private theorem lpStageA_idx_eq {idx idxBase : String → ℕ}
    (heq : ∀ s, s ∉ lpRunCropMod.names → s ≠ "lpRunCrop" → idx s = idxBase s)
    (s : String) (hs : s ∉ lpRunCropModNames) : idx s = idxBase s :=
  heq s (by rwa [lpRunCropMod_names]) (fun h => hs (by subst h; decide))

private theorem lpStageA_placed_lcGlueBaseMod {p : Program} {idx idxBase : String → ℕ}
    (hpl : lcGlueBaseMod.Placed p idxBase)
    (heq : ∀ s, s ∉ lpRunCropMod.names → s ≠ "lpRunCrop" → idx s = idxBase s) :
    lcGlueBaseMod.Placed p idx := by
  have hEq : ∀ s, s ∉ lpRunCropModNames → idx s = idxBase s := lpStageA_idx_eq heq
  intro n b hmem
  have h : p.procs[idxBase n]? = some (b idxBase) := hpl n b hmem
  simp only [lcGlueBaseMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simpa (disch := decide) only [hEq] using h

private theorem lpStageA_placed_bandCropMod {p : Program} {idx idxBase : String → ℕ}
    (hpl : bandCropMod.Placed p idxBase)
    (heq : ∀ s, s ∉ lpRunCropMod.names → s ≠ "lpRunCrop" → idx s = idxBase s) :
    bandCropMod.Placed p idx := by
  have hEq : ∀ s, s ∉ lpRunCropModNames → idx s = idxBase s := lpStageA_idx_eq heq
  intro n b hmem
  have h : p.procs[idxBase n]? = some (b idxBase) := hpl n b hmem
  simp only [bandCropMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simpa (disch := decide) only [hEq] using h

private theorem lpStageA_placed_bandLayersMod {p : Program} {idx idxBase : String → ℕ}
    (hpl : bandLayersMod.Placed p idxBase)
    (heq : ∀ s, s ∉ lpRunCropMod.names → s ≠ "lpRunCrop" → idx s = idxBase s) :
    bandLayersMod.Placed p idx := by
  have hEq : ∀ s, s ∉ lpRunCropModNames → idx s = idxBase s := lpStageA_idx_eq heq
  intro n b hmem
  have h : p.procs[idxBase n]? = some (b idxBase) := hpl n b hmem
  simp only [bandLayersMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simpa (disch := decide) only [hEq] using h

private theorem lpStageA_placed_bandRectMod {p : Program} {idx idxBase : String → ℕ}
    (hpl : bandRectMod.Placed p idxBase)
    (heq : ∀ s, s ∉ lpRunCropMod.names → s ≠ "lpRunCrop" → idx s = idxBase s) :
    bandRectMod.Placed p idx := by
  have hEq : ∀ s, s ∉ lpRunCropModNames → idx s = idxBase s := lpStageA_idx_eq heq
  intro n b hmem
  have h : p.procs[idxBase n]? = some (b idxBase) := hpl n b hmem
  simp only [bandRectMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simpa (disch := decide) only [hEq] using h

/-! ## 2. Stage (a) Hypothesis Package and `lemma107PlanarContract_of_stages_ef` -/

public section

/-- `lpRunCropMod` with entry `"lpRunCrop"` satisfies the exact Stage (a) `Meets` hypothesis of
`lemma107PlanarContract_of_stage_modules` whenever the picture module `mPic` places
`lcGlueBaseMod`, `bandCropMod`, `bandLayersMod`, and `bandRectMod`. -/
theorem lpRunCropMod_stageA_meets {mPic : Module String}
    (hPicBase : ∀ (p : Program) (idx : String → ℕ), mPic.Placed p idx →
      lcGlueBaseMod.Placed p idx ∧ bandCropMod.Placed p idx ∧
      bandLayersMod.Placed p idx ∧ bandRectMod.Placed p idx) :
    ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      lpRunCropMod.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ lpRunCropMod.names → s ≠ "lpRunCrop" → idx s = idxBase s) →
      Meets w p (idx "lpRunCrop")
        ((lpRunMainCropSpec w lpRunCropC).withCost fun x _ =>
          planarPictureCost lpRunCropC x.1) := by
  intro w p idx idxBase hplA hplPic heq
  obtain ⟨hGB, hBC, hBL, hBR⟩ := hPicBase p idxBase hplPic
  exact lpRunCropMod_meets hplA
    (lpStageA_placed_lcGlueBaseMod hGB heq)
    (lpStageA_placed_bandCropMod hBC heq)
    (lpStageA_placed_bandLayersMod hBL heq)
    (lpStageA_placed_bandRectMod hBR heq)

/-- **Planar Lemma 10.7 contract down to Stage (e) (`lemma107PlanarContract_of_stages_ef`).**

Instantiates `lemma107PlanarContract_of_stage_modules` with `bandPlanarPictureMod`,
`lpRunCropMod` (Stage (a)), `lpRunPackMod` (Stage (f)), and `l107ChildMod` (planar children),
leaving only the Stage (e) module (`lpRunMainSpheresHostSpec`) as a hypothesis. -/
theorem lemma107PlanarContract_of_stages_ef
    {C_sh : ℕ × ℕ → ℕ} (hCsh : Computable C_sh)
    {mE : Module String} {eE : String}
    (hENR : mE.NoRand) (hEND : mE.names.Nodup)
    (hEM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mE.Placed p idx → bandPlanarPictureMod.Placed p idxBase →
      (∀ s, s ∉ mE.names → s ≠ eE → idx s = idxBase s) →
      Meets w p (idx eE)
        ((lpRunMainSpheresHostSpec w C_sh).withCost fun x _ => planarPictureCost C_sh x.1)) :
    Lemma107PlanarContract lemma107Planar := by
  have hPicBase : ∀ (p : Program) (idx : String → ℕ), bandPlanarPictureMod.Placed p idx →
      lcGlueBaseMod.Placed p idx ∧ bandCropMod.Placed p idx ∧
      bandLayersMod.Placed p idx ∧ bandRectMod.Placed p idx := fun _ _ hpl =>
    ⟨bandPlanarPictureMod_sub_placed hpl (m := lcGlueBaseMod) (by first | mem_step | simp [lpFixedMods]),
     bandPlanarPictureMod_sub_placed hpl (m := bandCropMod) (by first | mem_step | simp [lpFixedMods]),
     bandPlanarPictureMod_sub_placed hpl (m := bandLayersMod) (by first | mem_step | simp [lpFixedMods]),
     bandPlanarPictureMod_sub_placed hpl (m := bandRectMod) (by first | mem_step | simp [lpFixedMods])⟩
  have hChNoCore : "l107ChildCylCore" ∉ l107ChildMod.names := by
    change "l107ChildCylCore" ∉ l107ChildMod.procs.map Prod.fst
    simp [l107ChildMod]
  exact lemma107PlanarContract_of_stage_modules
    lpRunCropC_computable hCsh
    bandPlanarPictureMod_noRand bandPlanarPictureMod_names_nodup bandPlanarPictureMod_entry_mem
    bandPlanarPictureMod_notMem_crop bandPlanarPictureMod_notMem_spheresHost
    bandPlanarPictureMod_notMem_pack
    (fun hA hE => bandPlanarPictureMod_meets_of_callees hA hE)
    lpRunCropMod_noRand lpRunCropMod_names_nodup (lpRunCropMod_stageA_meets hPicBase)
    hENR hEND hEM
    lpRunPackMod_noRand lpRunPackMod_names_nodup
    (fun _ _ _ _ hpl hPic hExt => lpRunPackMod_stageF_meets hpl hPic hExt)
    l107ChildCostConst_computable l107ChildMod_noRand l107ChildMod_names_nodup l107ChildMod_mem
    hChNoCore l107ChildMod_meets

end

end MinorDecomp
