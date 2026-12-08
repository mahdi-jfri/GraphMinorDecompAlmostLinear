/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainSpecs
public import MinorDecomp.Nest.Lemma107PlanarContractAsm
public import MinorDecomp.Nest.L107ChildCylCoreMod
public import MinorDecomp.Nest.Lemma107ContractClose
import MinorDecomp.Wram.FastArithHook

/-!
# Closing `Lemma107PlanarContract` from Stage Modules

Closes the external callees of the planar children module and planar picture module for **Lemma
10.7** in the planar case `AA^R` (`lem:band-step`, Section 10) using collision-free prefix renaming
(`l107CloseRenameEntry` and `l107PlanarRename3`), and assembles
`Lemma107PlanarContract lemma107Planar` through `lemma107PlanarContract_of_entries`:

1. `l107ChildClosedMod` and `l107ChildMod_closed`: closes `"l107ChildCylCore"` inside a planar
   children module `mCh` using the verified `l107ChildCylCoreMod`, isolating internal helpers of
   `mCh` under `"ch:"` and internal helpers of `l107ChildCylCoreMod` under `"cc:"`.
2. `bandPlanarPictureClosedMod` and `bandPlanarPictureMod_closed`: closes the three planar
   picture stage callees (`"lpRunCrop"`, `"lpRunSpheresHost"`, `"lpRunPack"`) inside a
   planar picture module `mPic` from arbitrary deterministic duplicate-free stage modules `mA`,
   `mE`, `mF` (Stages (a), (e), (f), specified in `BandAlgoPlanarRunMainSpecs.lean`), isolating
   internal helpers under `"pp:"`, `"pa:"`, `"pe:"`, `"pf:"`.
3. `lemma107PlanarContract_of_stage_modules`: combines `bandPlanarPictureMod_closed`,
   `l107ChildMod_closed`, and `lemma107PlanarContract_of_entries` to yield
   `Lemma107PlanarContract lemma107Planar` with no fixed entry names and no name-disjointness
   hypotheses between any of the supplied stage modules or `l107ChildCylCoreMod`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wram

/-! ## 1. Prefix-Isolation Renaming Helpers -/

@[expose] public section

/-- Rename a module's procedure names by fixing three external callee names `t₁, t₂, t₃` and
prefixing every other name with `pfx`. When none of `t₁, t₂, t₃` begins with `pfx`, this map is
injective and maps every name outside `{t₁, t₂, t₃}` into the namespace `pfx`. -/
def l107PlanarRename3 (t₁ t₂ t₃ pfx : String) (s : String) : String :=
  if s = t₁ ∨ s = t₂ ∨ s = t₃ then s else pfx ++ s

/-- Owned-only variant of `l107CloseRenameEntry` for planar picture stage modules: maps
`entry ↦ target`, prefixes every other procedure owned by the stage module (`s ∈ owned`) with
`pfx`, and forwards every external callee (`s ∉ owned ∧ s ≠ entry`) through
`l107PlanarRename3 "lpRunCrop" "lpRunSpheresHost" "lpRunPack" "pp:"` so the stage module can call
any procedure living in the picture module `mPic` directly by name. -/
def l107PlanarRenameOwned (owned : List String) (entry target pfx : String) (s : String) : String :=
  if s = entry then target
  else if s ∈ owned then pfx ++ s
  else l107PlanarRename3 "lpRunCrop" "lpRunSpheresHost" "lpRunPack" "pp:" s

end

private theorem l107Pl_renameOwned_self (owned : List String) (entry target pfx : String) :
    l107PlanarRenameOwned owned entry target pfx entry = target := by
  simp [l107PlanarRenameOwned]

private theorem l107Pl_renameOwned_ext {owned : List String} {entry target pfx s : String}
    (hnot : s ∉ owned) (hne : s ≠ entry) :
    l107PlanarRenameOwned owned entry target pfx s =
      l107PlanarRename3 "lpRunCrop" "lpRunSpheresHost" "lpRunPack" "pp:" s := by
  simp [l107PlanarRenameOwned, hnot, hne]

private theorem l107Pl_renameOwned_names_eq (m : Module String) (entry target pfx : String) :
    (renameModule (l107PlanarRenameOwned m.names entry target pfx) m).names =
      (renameModule (l107CloseRenameEntry entry target pfx) m).names := by
  rw [renameModule_names, renameModule_names]
  refine List.map_congr_left fun s hs => ?_
  simp [l107PlanarRenameOwned, l107CloseRenameEntry, hs]

private theorem l107Pl_prefix_inj (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem l107Pl_prefix_take (pfx s : String) :
    (pfx ++ s).toList.take pfx.toList.length = pfx.toList := by
  rw [String.toList_append]
  exact List.take_left' rfl

private theorem l107Pl_renameEntry_self (entry target pfx : String) :
    l107CloseRenameEntry entry target pfx entry = target := by
  simp [l107CloseRenameEntry]

private theorem l107Pl_renameEntry_inj {entry target pfx : String}
    (ht : target.toList.take pfx.toList.length ≠ pfx.toList) :
    Function.Injective (l107CloseRenameEntry entry target pfx) := by
  intro x y hxy
  by_cases hx : x = entry <;> by_cases hy : y = entry
  · exact hx.trans hy.symm
  · simp only [l107CloseRenameEntry, hx, hy, ↓reduceIte] at hxy
    exact absurd (hxy ▸ l107Pl_prefix_take pfx y) ht
  · simp only [l107CloseRenameEntry, hx, hy, ↓reduceIte] at hxy
    exact absurd (hxy.symm ▸ l107Pl_prefix_take pfx x) ht
  · simp only [l107CloseRenameEntry, hx, hy, ↓reduceIte] at hxy
    exact l107Pl_prefix_inj pfx hxy

private theorem l107Pl_renameEntry_mem {entry target pfx : String} {m : Module String} {y : String}
    (hy : y ∈ (renameModule (l107CloseRenameEntry entry target pfx) m).names) :
    y = target ∨ y.toList.take pfx.toList.length = pfx.toList := by
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  by_cases hs : s = entry
  · left; simp [l107CloseRenameEntry, hs]
  · right; simp [l107CloseRenameEntry, hs]

private theorem l107Pl_renameEntry_mem_of_not_mem {entry target pfx : String} {m : Module String}
    (hno : entry ∉ m.names) {y : String}
    (hy : y ∈ (renameModule (l107CloseRenameEntry entry target pfx) m).names) :
    y.toList.take pfx.toList.length = pfx.toList := by
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  have hne : s ≠ entry := fun h => hno (h ▸ hs)
  simp [l107CloseRenameEntry, hne]

private theorem l107Pl_renameEntry_disj
    {e₁ target₁ pfx₁ e₂ target₂ pfx₂ : String} {m₁ m₂ : Module String}
    (hlen₁ : pfx₁.toList.length = 3) (hlen₂ : pfx₂.toList.length = 3)
    (ht12 : target₁ ≠ target₂)
    (ht1p2 : target₁.toList.take 3 ≠ pfx₂.toList)
    (ht2p1 : target₂.toList.take 3 ≠ pfx₁.toList)
    (hp12 : pfx₁ ≠ pfx₂) :
    ∀ x ∈ (renameModule (l107CloseRenameEntry e₁ target₁ pfx₁) m₁).names,
      ∀ y ∈ (renameModule (l107CloseRenameEntry e₂ target₂ pfx₂) m₂).names, x ≠ y := by
  intro x hx y hy hxy
  subst hxy
  rcases l107Pl_renameEntry_mem hx with rfl | hx' <;>
    rcases l107Pl_renameEntry_mem hy with h | hy'
  · exact ht12 h
  · rw [hlen₂] at hy'; exact ht1p2 hy'
  · subst h; rw [hlen₁] at hx'; exact ht2p1 hx'
  · rw [hlen₁] at hx'; rw [hlen₂] at hy'
    exact hp12 (String.toList_inj.mp (hx'.symm.trans hy'))

private theorem l107Pl_rename3_inj {t₁ t₂ t₃ pfx : String}
    (h1 : t₁.toList.take pfx.toList.length ≠ pfx.toList)
    (h2 : t₂.toList.take pfx.toList.length ≠ pfx.toList)
    (h3 : t₃.toList.take pfx.toList.length ≠ pfx.toList) :
    Function.Injective (l107PlanarRename3 t₁ t₂ t₃ pfx) := by
  intro x y hxy
  by_cases hx : x = t₁ ∨ x = t₂ ∨ x = t₃ <;> by_cases hy : y = t₁ ∨ y = t₂ ∨ y = t₃
  · simp only [l107PlanarRename3, hx, hy, ↓reduceIte] at hxy; exact hxy
  · simp only [l107PlanarRename3, hx, hy, ↓reduceIte] at hxy
    rcases hx with rfl | rfl | rfl
    · exact absurd (hxy ▸ l107Pl_prefix_take pfx y) h1
    · exact absurd (hxy ▸ l107Pl_prefix_take pfx y) h2
    · exact absurd (hxy ▸ l107Pl_prefix_take pfx y) h3
  · simp only [l107PlanarRename3, hx, hy, ↓reduceIte] at hxy
    rcases hy with rfl | rfl | rfl
    · exact absurd (hxy.symm ▸ l107Pl_prefix_take pfx x) h1
    · exact absurd (hxy.symm ▸ l107Pl_prefix_take pfx x) h2
    · exact absurd (hxy.symm ▸ l107Pl_prefix_take pfx x) h3
  · simp only [l107PlanarRename3, hx, hy, ↓reduceIte] at hxy
    exact l107Pl_prefix_inj pfx hxy

private theorem l107Pl_rename3_mem_of_not_mem {t₁ t₂ t₃ pfx : String} {m : Module String}
    (h1 : t₁ ∉ m.names) (h2 : t₂ ∉ m.names) (h3 : t₃ ∉ m.names) {y : String}
    (hy : y ∈ (renameModule (l107PlanarRename3 t₁ t₂ t₃ pfx) m).names) :
    y.toList.take pfx.toList.length = pfx.toList := by
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  have hne : ¬ (s = t₁ ∨ s = t₂ ∨ s = t₃) := by
    rintro (rfl | rfl | rfl)
    · exact h1 hs
    · exact h2 hs
    · exact h3 hs
  simp [l107PlanarRename3, hne]

private theorem l107Pl_linkProcs_names (ms : List (Module String)) :
    (⟨linkProcs ms⟩ : Module String).names = (ms.map Module.names).flatten := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [Module.names, linkProcs, List.flatMap_cons, List.map_append,
      List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

private theorem l107Pl_linkProcs_noRand {ms : List (Module String)}
    (h : ∀ m ∈ ms, m.NoRand) :
    (⟨linkProcs ms⟩ : Module String).NoRand := by
  intro q hq idx
  simp only [linkProcs, List.mem_flatMap] at hq
  obtain ⟨m, hm, hqm⟩ := hq
  exact h m hm q hqm idx

private theorem l107Pl_linkProcs_placed {ms : List (Module String)}
    {p : Program} {idx : String → ℕ}
    (hpl : (⟨linkProcs ms⟩ : Module String).Placed p idx)
    {m : Module String} (hm : m ∈ ms) : m.Placed p idx := by
  intro n b hq
  exact hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private theorem l107Pl_nodup_flatten {gs : List (List String)}
    (h1 : ∀ g ∈ gs, g.Nodup)
    (h2 : gs.Pairwise fun g₁ g₂ => ∀ x ∈ g₁, ∀ y ∈ g₂, x ≠ y) :
    gs.flatten.Nodup := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatten_cons, List.nodup_append]
    simp only [List.pairwise_cons] at h2
    refine ⟨h1 g List.mem_cons_self, ih (fun g' hg' => h1 g' (List.mem_cons_of_mem _ hg')) h2.2, ?_⟩
    intro x hx y hy
    obtain ⟨g', hg', hy'⟩ := List.mem_flatten.mp hy
    exact h2.1 g' hg' x hx y hy'

/-! ## 2. Closing the Planar Children Module (`l107ChildMod_closed`) -/

@[expose] public section

/-- Deterministic module closing `"l107ChildCylCore"` inside a planar children module `mCh`
using the verified `l107ChildCylCoreMod`, isolating internal helpers of `mCh` under `"ch:"` and
internal helpers of `l107ChildCylCoreMod` under `"cc:"`. -/
def l107ChildClosedMod (mCh : Module String) : Module String :=
  ⟨linkProcs
    [renameModule (l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "ch:") mCh,
     renameModule (l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "cc:")
       l107ChildCylCoreMod]⟩

end

public section

theorem l107ChildClosedMod_noRand {mCh : Module String} (hChNR : mCh.NoRand) :
    (l107ChildClosedMod mCh).NoRand := by
  refine l107Pl_linkProcs_noRand ?_
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact renameModule_noRand _ hChNR
  · exact renameModule_noRand _ l107ChildCylCoreMod_noRand

theorem l107ChildClosedMod_names_nodup {mCh : Module String}
    (hChND : mCh.names.Nodup) (hChNoCore : "l107ChildCylCore" ∉ mCh.names) :
    (l107ChildClosedMod mCh).names.Nodup := by
  rw [l107ChildClosedMod, l107Pl_linkProcs_names]
  refine l107Pl_nodup_flatten ?_ ?_
  · intro g hg
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact renameModule_names_nodup (l107Pl_renameEntry_inj (by decide)) hChND
    · exact renameModule_names_nodup (l107Pl_renameEntry_inj (by decide))
        l107ChildCylCoreMod_names_nodup
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.Pairwise.nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq, false_implies, implies_true, and_true]
    intro x hx y hy hxy
    subst hxy
    have hx' : x.toList.take 3 = "ch:".toList :=
      l107Pl_renameEntry_mem_of_not_mem hChNoCore hx
    rcases l107Pl_renameEntry_mem hy with rfl | hy'
    · exact absurd hx' (by decide)
    · exact absurd (hx'.symm.trans hy') (by decide)

theorem l107ChildClosedMod_entry_mem {mCh : Module String} {eCh : String}
    (heCh : eCh ∈ mCh.names) (hChNoCore : "l107ChildCylCore" ∉ mCh.names) :
    "ch:" ++ eCh ∈ (l107ChildClosedMod mCh).names := by
  rw [l107ChildClosedMod, l107Pl_linkProcs_names]
  refine List.mem_flatten.mpr
    ⟨(renameModule (l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "ch:") mCh).names,
      by simp, ?_⟩
  rw [renameModule_names, List.mem_map]
  have hne : eCh ≠ "l107ChildCylCore" := fun h => hChNoCore (h ▸ heCh)
  exact ⟨eCh, heCh, by simp [l107CloseRenameEntry, hne]⟩

/-- **Closing the planar children module (`l107ChildMod_closed`).**

Given a deterministic, duplicate-free children module `mCh` with entry `eCh ∈ mCh.names`
and `"l107ChildCylCore" ∉ mCh.names` such that `eCh` meets `planarChildrenSpec w wallBandStepD cC`
in every placement of `mCh` in which `"l107ChildCylCore"` meets `l107ChildCylCoreSpec w`, links
`mCh` with `l107ChildCylCoreMod` to produce a closed deterministic, duplicate-free module `m` and
entry `e ∈ m.names` meeting `planarChildrenSpec w wallBandStepD cC` with no other hypothesis. No
name-disjointness between `mCh` and `l107ChildCylCoreMod` is required. -/
theorem l107ChildMod_closed
    {cC : ℕ × ℕ → ℕ}
    {mCh : Module String} {eCh : String}
    (hChNR : mCh.NoRand) (hChND : mCh.names.Nodup) (heCh : eCh ∈ mCh.names)
    (hChNoCore : "l107ChildCylCore" ∉ mCh.names)
    (hChM : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCh.Placed p idx →
      Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eCh) (planarChildrenSpec w wallBandStepD cC)) :
    ∃ (m : Module String) (e : String),
      m.NoRand ∧ m.names.Nodup ∧ e ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx e) (planarChildrenSpec w wallBandStepD cC) := by
  refine ⟨l107ChildClosedMod mCh, "ch:" ++ eCh,
    l107ChildClosedMod_noRand hChNR,
    l107ChildClosedMod_names_nodup hChND hChNoCore,
    l107ChildClosedMod_entry_mem heCh hChNoCore,
    fun w p idx hpl => ?_⟩
  have hplCh : mCh.Placed p
      (idx ∘ l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "ch:") :=
    placed_of_renameModule (l107Pl_linkProcs_placed hpl (by simp))
  have hplCore : l107ChildCylCoreMod.Placed p
      (idx ∘ l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "cc:") :=
    placed_of_renameModule (l107Pl_linkProcs_placed hpl (by simp))
  have hCore : Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) := by
    simpa only [Function.comp_apply, l107Pl_renameEntry_self] using
      l107ChildCylCoreMod_meets (w := w) hplCore
  have hne : eCh ≠ "l107ChildCylCore" := fun h => hChNoCore (h ▸ heCh)
  have hCall := hChM w p _ hplCh (by simpa only [Function.comp_apply, l107Pl_renameEntry_self] using hCore)
  simpa only [Function.comp_apply, l107CloseRenameEntry, hne, ↓reduceIte] using hCall

end

/-! ## 3. Closing the Planar Picture Module (`bandPlanarPictureMod_closed`) -/

@[expose] public section

/-- Deterministic module closing the three planar picture stages (`"lpRunCrop"`,
`"lpRunSpheresHost"`, `"lpRunPack"`) inside a planar picture module `mPic` from arbitrary
stage modules `mA`, `mE`, `mF`, isolating internal helpers under distinct 3-character prefixes
(`"pp:"`, `"pa:"`, `"pe:"`, `"pf:"`) while routing each stage module's external callees to `mPic`
via `l107PlanarRenameOwned`. -/
def bandPlanarPictureClosedMod
    (mPic : Module String)
    (mA : Module String) (eA : String)
    (mE : Module String) (eE : String)
    (mF : Module String) (eF : String) : Module String :=
  ⟨linkProcs
    [renameModule (l107PlanarRename3 "lpRunCrop" "lpRunSpheresHost" "lpRunPack" "pp:") mPic,
     renameModule (l107PlanarRenameOwned mA.names eA "lpRunCrop" "pa:") mA,
     renameModule (l107PlanarRenameOwned mE.names eE "lpRunSpheresHost" "pe:") mE,
     renameModule (l107PlanarRenameOwned mF.names eF "lpRunPack" "pf:") mF]⟩

end

public section

theorem bandPlanarPictureClosedMod_noRand
    {mPic mA mE mF : Module String} {eA eE eF : String}
    (hPicNR : mPic.NoRand) (hANR : mA.NoRand) (hENR : mE.NoRand) (hFNR : mF.NoRand) :
    (bandPlanarPictureClosedMod mPic mA eA mE eE mF eF).NoRand := by
  refine l107Pl_linkProcs_noRand ?_
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact renameModule_noRand _ hPicNR
  · exact renameModule_noRand _ hANR
  · exact renameModule_noRand _ hENR
  · exact renameModule_noRand _ hFNR

theorem bandPlanarPictureClosedMod_names_nodup
    {mPic mA mE mF : Module String} {eA eE eF : String}
    (hPicND : mPic.names.Nodup)
    (hNoA : "lpRunCrop" ∉ mPic.names)
    (hNoE : "lpRunSpheresHost" ∉ mPic.names)
    (hNoF : "lpRunPack" ∉ mPic.names)
    (hAND : mA.names.Nodup) (hEND : mE.names.Nodup) (hFND : mF.names.Nodup) :
    (bandPlanarPictureClosedMod mPic mA eA mE eE mF eF).names.Nodup := by
  rw [bandPlanarPictureClosedMod, l107Pl_linkProcs_names]
  simp only [List.map_cons, List.map_nil, l107Pl_renameOwned_names_eq]
  refine l107Pl_nodup_flatten ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact renameModule_names_nodup
        (l107Pl_rename3_inj (by decide) (by decide) (by decide)) hPicND
    · exact renameModule_names_nodup (l107Pl_renameEntry_inj (by decide)) hAND
    · exact renameModule_names_nodup (l107Pl_renameEntry_inj (by decide)) hEND
    · exact renameModule_names_nodup (l107Pl_renameEntry_inj (by decide)) hFND
  · simp only [List.pairwise_cons, List.Pairwise.nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy
      have hx' : x.toList.take 3 = "pp:".toList :=
        l107Pl_rename3_mem_of_not_mem hNoA hNoE hNoF hx
      rcases l107Pl_renameEntry_mem hy with rfl | hy'
      · exact absurd hx' (by decide)
      · exact absurd (hx'.symm.trans hy') (by decide)
    · intro x hx y hy hxy; subst hxy
      have hx' : x.toList.take 3 = "pp:".toList :=
        l107Pl_rename3_mem_of_not_mem hNoA hNoE hNoF hx
      rcases l107Pl_renameEntry_mem hy with rfl | hy'
      · exact absurd hx' (by decide)
      · exact absurd (hx'.symm.trans hy') (by decide)
    · intro x hx y hy hxy; subst hxy
      have hx' : x.toList.take 3 = "pp:".toList :=
        l107Pl_rename3_mem_of_not_mem hNoA hNoE hNoF hx
      rcases l107Pl_renameEntry_mem hy with rfl | hy'
      · exact absurd hx' (by decide)
      · exact absurd (hx'.symm.trans hy') (by decide)
    · refine l107Pl_renameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107Pl_renameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107Pl_renameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem bandPlanarPictureClosedMod_entry_mem
    {mPic mA mE mF : Module String} {ePic eA eE eF : String}
    (hePic : ePic ∈ mPic.names)
    (hNoA : "lpRunCrop" ∉ mPic.names)
    (hNoE : "lpRunSpheresHost" ∉ mPic.names)
    (hNoF : "lpRunPack" ∉ mPic.names) :
    "pp:" ++ ePic ∈ (bandPlanarPictureClosedMod mPic mA eA mE eE mF eF).names := by
  rw [bandPlanarPictureClosedMod, l107Pl_linkProcs_names]
  refine List.mem_flatten.mpr
    ⟨(renameModule (l107PlanarRename3 "lpRunCrop" "lpRunSpheresHost" "lpRunPack" "pp:") mPic).names,
      by simp, ?_⟩
  rw [renameModule_names, List.mem_map]
  have hne : ¬ (ePic = "lpRunCrop" ∨ ePic = "lpRunSpheresHost" ∨ ePic = "lpRunPack") := by
    rintro (rfl | rfl | rfl)
    · exact hNoA hePic
    · exact hNoE hePic
    · exact hNoF hePic
  exact ⟨ePic, hePic, by simp [l107PlanarRename3, hne]⟩

/-- **Closing the planar picture module (`bandPlanarPictureMod_closed`).**

Given a planar picture module `mPic` (such as `bandPlanarPictureMod` with
`bandPlanarPictureMod_meets_of_callees`) whose entry `ePic ∈ mPic.names` meets
`planarPictureSpec w wallBandStepD cP` whenever `"lpRunCrop"`, `"lpRunSpheresHost"`, and
`"lpRunPack"` meet Stages (a), (e), and (f) (`BandAlgoPlanarRunMainSpecs.lean`), together with
arbitrary deterministic duplicate-free stage modules `mA`, `mE`, `mF` for Stages (a), (e), (f),
produces a closed deterministic duplicate-free module `m`, entry `e ∈ m.names`, and computable
cost factor `cP` whose entry meets `planarPictureSpec w wallBandStepD cP` with no other
hypothesis. No fixed entry names and no name-disjointness hypotheses are required on `mA`, `mE`,
or `mF`; each stage module may call any procedure living in `mPic` (such as glue, `bandCropMod`,
`bandLayersMod`, `bandRectMod`, `bandPasteMod`, `arrayMod`) directly by name through the `idxBase`
agreement hypothesis. -/
theorem bandPlanarPictureMod_closed
    {C_crop C_sh : ℕ × ℕ → ℕ}
    (hCcrop : Computable C_crop) (hCsh : Computable C_sh)
    {mPic : Module String} {ePic : String}
    (hPicNR : mPic.NoRand) (hPicND : mPic.names.Nodup) (hePic : ePic ∈ mPic.names)
    (hNoA : "lpRunCrop" ∉ mPic.names)
    (hNoE : "lpRunSpheresHost" ∉ mPic.names)
    (hNoF : "lpRunPack" ∉ mPic.names)
    (hPicOpen : Computable C_crop → Computable C_sh →
      ∃ cP : ℕ × ℕ → ℕ, Computable cP ∧
        ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mPic.Placed p idx →
          Meets w p (idx "lpRunCrop")
            ((lpRunMainCropSpec w C_crop).withCost fun x _ => planarPictureCost C_crop x.1) →
          Meets w p (idx "lpRunSpheresHost")
            ((lpRunMainSpheresHostSpec w C_sh).withCost fun x _ => planarPictureCost C_sh x.1) →
          Meets w p (idx "lpRunPack")
            ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) →
          Meets w p (idx ePic) (planarPictureSpec w wallBandStepD cP))
    {mA mE mF : Module String} {eA eE eF : String}
    (hANR : mA.NoRand) (hAND : mA.names.Nodup)
    (hAM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mA.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ mA.names → s ≠ eA → idx s = idxBase s) →
      Meets w p (idx eA)
        ((lpRunMainCropSpec w C_crop).withCost fun x _ => planarPictureCost C_crop x.1))
    (hENR : mE.NoRand) (hEND : mE.names.Nodup)
    (hEM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mE.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ mE.names → s ≠ eE → idx s = idxBase s) →
      Meets w p (idx eE)
        ((lpRunMainSpheresHostSpec w C_sh).withCost fun x _ => planarPictureCost C_sh x.1))
    (hFNR : mF.NoRand) (hFND : mF.names.Nodup)
    (hFM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mF.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ mF.names → s ≠ eF → idx s = idxBase s) →
      Meets w p (idx eF)
        ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1)) :
    ∃ (cP : ℕ × ℕ → ℕ) (m : Module String) (e : String),
      Computable cP ∧ m.NoRand ∧ m.names.Nodup ∧ e ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx e) (planarPictureSpec w wallBandStepD cP) := by
  obtain ⟨cP, hcP, hPicM⟩ := hPicOpen hCcrop hCsh
  refine ⟨cP, bandPlanarPictureClosedMod mPic mA eA mE eE mF eF, "pp:" ++ ePic,
    hcP,
    bandPlanarPictureClosedMod_noRand hPicNR hANR hENR hFNR,
    bandPlanarPictureClosedMod_names_nodup hPicND hNoA hNoE hNoF hAND hEND hFND,
    bandPlanarPictureClosedMod_entry_mem hePic hNoA hNoE hNoF,
    fun w p idx hpl => ?_⟩
  let fPic := l107PlanarRename3 "lpRunCrop" "lpRunSpheresHost" "lpRunPack" "pp:"
  let idxBase := idx ∘ fPic
  have hplPic : mPic.Placed p idxBase :=
    placed_of_renameModule (l107Pl_linkProcs_placed hpl (by simp [fPic]))
  have hplA : mA.Placed p (idx ∘ l107PlanarRenameOwned mA.names eA "lpRunCrop" "pa:") :=
    placed_of_renameModule (l107Pl_linkProcs_placed hpl (by simp))
  have hplE : mE.Placed p (idx ∘ l107PlanarRenameOwned mE.names eE "lpRunSpheresHost" "pe:") :=
    placed_of_renameModule (l107Pl_linkProcs_placed hpl (by simp))
  have hplF : mF.Placed p (idx ∘ l107PlanarRenameOwned mF.names eF "lpRunPack" "pf:") :=
    placed_of_renameModule (l107Pl_linkProcs_placed hpl (by simp))
  have hA : Meets w p (idx "lpRunCrop")
      ((lpRunMainCropSpec w C_crop).withCost fun x _ => planarPictureCost C_crop x.1) := by
    simpa only [Function.comp_apply, l107Pl_renameOwned_self] using
      hAM w p _ idxBase hplA hplPic
        (fun s hs hne => by simp [idxBase, fPic, l107Pl_renameOwned_ext hs hne])
  have hE : Meets w p (idx "lpRunSpheresHost")
      ((lpRunMainSpheresHostSpec w C_sh).withCost fun x _ => planarPictureCost C_sh x.1) := by
    simpa only [Function.comp_apply, l107Pl_renameOwned_self] using
      hEM w p _ idxBase hplE hplPic
        (fun s hs hne => by simp [idxBase, fPic, l107Pl_renameOwned_ext hs hne])
  have hF : Meets w p (idx "lpRunPack")
      ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107Pl_renameOwned_self] using
      hFM w p _ idxBase hplF hplPic
        (fun s hs hne => by simp [idxBase, fPic, l107Pl_renameOwned_ext hs hne])
  have hfA : idxBase "lpRunCrop" = idx "lpRunCrop" := by
    simp [idxBase, fPic, l107PlanarRename3]
  have hfE : idxBase "lpRunSpheresHost" = idx "lpRunSpheresHost" := by
    simp [idxBase, fPic, l107PlanarRename3]
  have hfF : idxBase "lpRunPack" = idx "lpRunPack" := by
    simp [idxBase, fPic, l107PlanarRename3]
  have hne : ¬ (ePic = "lpRunCrop" ∨ ePic = "lpRunSpheresHost" ∨ ePic = "lpRunPack") := by
    rintro (rfl | rfl | rfl)
    · exact hNoA hePic
    · exact hNoE hePic
    · exact hNoF hePic
  have hfPic : idxBase ePic = idx ("pp:" ++ ePic) := by
    simp [idxBase, fPic, l107PlanarRename3, hne]
  have hCall := hPicM w p idxBase hplPic (hfA ▸ hA) (hfE ▸ hE) (hfF ▸ hF)
  rwa [hfPic] at hCall

/-! ## 4. Full `Lemma107PlanarContract` from the Planar Stage and Children Modules -/

/-- **Top-level assembly of `Lemma107PlanarContract lemma107Planar` from the planar stage modules
and the children module (`lemma107PlanarContract_of_stage_modules`).**

Closes the planar picture module (`mPic`) against arbitrary deterministic duplicate-free modules
`mA`, `mE`, `mF` for Stages (a), (e), (f) (`BandAlgoPlanarRunMainSpecs.lean`) via
`bandPlanarPictureMod_closed`, closes the planar children module (`mCh`) against the verified
`l107ChildCylCoreMod` via `l107ChildMod_closed`, and yields `Lemma107PlanarContract lemma107Planar`
through `lemma107PlanarContract_of_entries`. No fixed entry names and no name-disjointness
hypotheses between any of the supplied modules or `l107ChildCylCoreMod` are needed; each stage
module may call any procedure living in `mPic` directly by name through the `idxBase` agreement
hypothesis. -/
theorem lemma107PlanarContract_of_stage_modules
    {C_crop C_sh : ℕ × ℕ → ℕ}
    (hCcrop : Computable C_crop) (hCsh : Computable C_sh)
    {mPic : Module String} {ePic : String}
    (hPicNR : mPic.NoRand) (hPicND : mPic.names.Nodup) (hePic : ePic ∈ mPic.names)
    (hNoA : "lpRunCrop" ∉ mPic.names)
    (hNoE : "lpRunSpheresHost" ∉ mPic.names)
    (hNoF : "lpRunPack" ∉ mPic.names)
    (hPicOpen : Computable C_crop → Computable C_sh →
      ∃ cP : ℕ × ℕ → ℕ, Computable cP ∧
        ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mPic.Placed p idx →
          Meets w p (idx "lpRunCrop")
            ((lpRunMainCropSpec w C_crop).withCost fun x _ => planarPictureCost C_crop x.1) →
          Meets w p (idx "lpRunSpheresHost")
            ((lpRunMainSpheresHostSpec w C_sh).withCost fun x _ => planarPictureCost C_sh x.1) →
          Meets w p (idx "lpRunPack")
            ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) →
          Meets w p (idx ePic) (planarPictureSpec w wallBandStepD cP))
    {mA mE mF : Module String} {eA eE eF : String}
    (hANR : mA.NoRand) (hAND : mA.names.Nodup)
    (hAM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mA.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ mA.names → s ≠ eA → idx s = idxBase s) →
      Meets w p (idx eA)
        ((lpRunMainCropSpec w C_crop).withCost fun x _ => planarPictureCost C_crop x.1))
    (hENR : mE.NoRand) (hEND : mE.names.Nodup)
    (hEM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mE.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ mE.names → s ≠ eE → idx s = idxBase s) →
      Meets w p (idx eE)
        ((lpRunMainSpheresHostSpec w C_sh).withCost fun x _ => planarPictureCost C_sh x.1))
    (hFNR : mF.NoRand) (hFND : mF.names.Nodup)
    (hFM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mF.Placed p idx → mPic.Placed p idxBase →
      (∀ s, s ∉ mF.names → s ≠ eF → idx s = idxBase s) →
      Meets w p (idx eF)
        ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1))
    {cC : ℕ × ℕ → ℕ} (hcC : Computable cC)
    {mCh : Module String} {eCh : String}
    (hChNR : mCh.NoRand) (hChND : mCh.names.Nodup) (heCh : eCh ∈ mCh.names)
    (hChNoCore : "l107ChildCylCore" ∉ mCh.names)
    (hChM : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCh.Placed p idx →
      Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eCh) (planarChildrenSpec w wallBandStepD cC)) :
    Lemma107PlanarContract lemma107Planar := by
  obtain ⟨cP, mP, eP, hcP, hPNR, hPND, heP, hPM⟩ :=
    bandPlanarPictureMod_closed hCcrop hCsh
      hPicNR hPicND hePic hNoA hNoE hNoF hPicOpen
      hANR hAND hAM hENR hEND hEM hFNR hFND hFM
  obtain ⟨mC, eC, hCNR, hCND, heC, hCM⟩ :=
    l107ChildMod_closed hChNR hChND heCh hChNoCore hChM
  exact lemma107PlanarContract_of_entries hcP hcC hPNR hPND heP hPM hCNR hCND heC hCM

end

end MinorDecomp
