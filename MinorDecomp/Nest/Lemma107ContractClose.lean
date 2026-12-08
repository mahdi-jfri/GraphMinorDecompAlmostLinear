/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossMod
public import MinorDecomp.Nest.BandAlgoLetterHandleMod
public import MinorDecomp.Nest.Lemma107ContractAsm
import MinorDecomp.Nest.L107ChildCylCoreMod
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Closing the External Stage Callees of the Lemma 10.7 Letter Modules

Provides collision-free entry-preserving module renaming (`l107CloseRenameEntry`) and closes the
external stage callees of the top-level Lemma 10.7 letter modules using `l107ChildCylCoreMod`:

- `bandLetterCrossClosedMod` and `bandLetterCrossMod_closed`: closes the four external callees
  (`"lcRunSphere"`, `"lcRunHost"`, `"lcRunOut"`, `"l107ChildCylCore"`) of `bandLetterCrossMod`
  from arbitrary deterministic duplicate-free modules `mD`, `mE`, `mF` for Stages (d)–(f) and
  the verified `l107ChildCylCoreMod`, without requiring fixed entry names or name-disjointness.
- `bandLetterHandleClosedMod` and `bandLetterHandleMod_closed`: the handle counterpart closing
  (`"lhRunSphere"`, `"lhRunHost"`, `"lhRunOut"`, `"l107ChildCylCore"`) of `bandLetterHandleMod`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wram

/-! ## 1. Entry-Preserving Collision-Free Module Renaming -/

@[expose] public section

/-- Rename a module's procedure names by mapping `entry ↦ target` and prefixing every other
procedure name with `pfx`. When `target` does not begin with `pfx`, this map is injective, so
renaming preserves `names.Nodup` and isolates all internal helpers under `pfx` while routing
the entry procedure directly to the caller's expected name `target`. -/
def l107CloseRenameEntry (entry target pfx : String) (s : String) : String :=
  if s = entry then target else pfx ++ s

/-- Owned-only variant of `l107CloseRenameEntry`: maps `entry ↦ target`, prefixes every other
procedure owned by the module (`s ∈ owned`) with `pfx`, and leaves all external callee names
(`s ∉ owned ∧ s ≠ entry`) unchanged so the module can call procedures living in the host letter
module (`bandLetterCrossMod` / `bandLetterHandleMod`) directly by name. -/
def l107CloseRenameOwned (owned : List String) (entry target pfx : String) (s : String) : String :=
  if s = entry then target else if s ∈ owned then pfx ++ s else s

end

private theorem l107CloseRenameEntry_self (entry target pfx : String) :
    l107CloseRenameEntry entry target pfx entry = target := by
  simp [l107CloseRenameEntry]

private theorem l107CloseRenameOwned_self (owned : List String) (entry target pfx : String) :
    l107CloseRenameOwned owned entry target pfx entry = target := by
  simp [l107CloseRenameOwned]

private theorem l107CloseRenameOwned_ext {owned : List String} {entry target pfx s : String}
    (hnot : s ∉ owned) (hne : s ≠ entry) :
    l107CloseRenameOwned owned entry target pfx s = s := by
  simp [l107CloseRenameOwned, hnot, hne]

private theorem l107CloseRenameOwned_names_eq (m : Module String) (entry target pfx : String) :
    (renameModule (l107CloseRenameOwned m.names entry target pfx) m).names =
      (renameModule (l107CloseRenameEntry entry target pfx) m).names := by
  rw [renameModule_names, renameModule_names]
  refine List.map_congr_left fun s hs => ?_
  simp [l107CloseRenameOwned, l107CloseRenameEntry, hs]

private theorem l107Close_prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem l107Close_prefix_take (pfx s : String) :
    (pfx ++ s).toList.take pfx.toList.length = pfx.toList := by
  rw [String.toList_append]
  exact List.take_left' rfl

private theorem l107CloseRenameEntry_injective {entry target pfx : String}
    (ht : target.toList.take pfx.toList.length ≠ pfx.toList) :
    Function.Injective (l107CloseRenameEntry entry target pfx) := by
  intro x y hxy
  by_cases hx : x = entry <;> by_cases hy : y = entry
  · exact hx.trans hy.symm
  · simp only [l107CloseRenameEntry, hx, hy, ↓reduceIte] at hxy
    exact absurd (hxy ▸ l107Close_prefix_take pfx y) ht
  · simp only [l107CloseRenameEntry, hx, hy, ↓reduceIte] at hxy
    exact absurd (hxy.symm ▸ l107Close_prefix_take pfx x) ht
  · simp only [l107CloseRenameEntry, hx, hy, ↓reduceIte] at hxy
    exact l107Close_prefix_injective pfx hxy

private theorem l107CloseRenameEntry_mem {entry target pfx : String} {m : Module String} {y : String}
    (hy : y ∈ (renameModule (l107CloseRenameEntry entry target pfx) m).names) :
    y = target ∨ y.toList.take pfx.toList.length = pfx.toList := by
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  by_cases hs : s = entry
  · left; simp [l107CloseRenameEntry, hs]
  · right; simp [l107CloseRenameEntry, hs]

private theorem l107CloseRenameEntry_disj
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
  rcases l107CloseRenameEntry_mem hx with rfl | hx' <;>
    rcases l107CloseRenameEntry_mem hy with h | hy'
  · exact ht12 h
  · rw [hlen₂] at hy'
    exact ht1p2 hy'
  · subst h
    rw [hlen₁] at hx'
    exact ht2p1 hx'
  · rw [hlen₁] at hx'
    rw [hlen₂] at hy'
    exact hp12 (String.toList_inj.mp (hx'.symm.trans hy'))

private theorem l107Close_linkProcs_names (ms : List (Module String)) :
    (⟨linkProcs ms⟩ : Module String).names = (ms.map Module.names).flatten := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [Module.names, linkProcs, List.flatMap_cons, List.map_append,
      List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

private theorem l107Close_linkProcs_noRand {ms : List (Module String)}
    (h : ∀ m ∈ ms, m.NoRand) :
    (⟨linkProcs ms⟩ : Module String).NoRand := by
  intro q hq idx
  simp only [linkProcs, List.mem_flatMap] at hq
  obtain ⟨m, hm, hqm⟩ := hq
  exact h m hm q hqm idx

private theorem l107Close_linkProcs_placed {ms : List (Module String)}
    {p : Program} {idx : String → ℕ}
    (hpl : (⟨linkProcs ms⟩ : Module String).Placed p idx)
    {m : Module String} (hm : m ∈ ms) : m.Placed p idx := by
  intro n b hq
  exact hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private theorem l107Close_nodup_flatten {gs : List (List String)}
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

/-! ## 2. Closing the Crosscap Letter Module (`bandLetterCrossMod_closed`) -/

@[expose] public section

/-- Deterministic module closing all four external callees of `bandLetterCrossMod`
(`"lcRunSphere"`, `"lcRunHost"`, `"lcRunOut"`, `"l107ChildCylCore"`) by renaming each supplied
module's entry to the expected callee name and isolating its other procedures under a fresh
3-character prefix (`"xd:"`, `"xe:"`, `"xf:"`, `"xc:"`). -/
noncomputable def bandLetterCrossClosedMod
    (mD : Module String) (eD : String)
    (mE : Module String) (eE : String)
    (mF : Module String) (eF : String)
    (mCore : Module String) (eCore : String) : Module String :=
  ⟨linkProcs
    [bandLetterCrossMod,
     renameModule (l107CloseRenameOwned mD.names eD "lcRunSphere" "xd:") mD,
     renameModule (l107CloseRenameOwned mE.names eE "lcRunHost" "xe:") mE,
     renameModule (l107CloseRenameOwned mF.names eF "lcRunOut" "xf:") mF,
     renameModule (l107CloseRenameEntry eCore "l107ChildCylCore" "xc:") mCore]⟩

end

private def lcCloseFixedG1 : List String :=
  ["lcRunMainStageAB", "lcRunMainStageBC", "bandLetterCrossRun"] ++
    lcRunCropModNames ++ lcRunStripModNames ++
    lcRunRectModNames ++ lcRunRefineModNames ++
    ["letterChildCylMapW", "letterChildCylSphW", "letterChildCylPack", "letterChildCyl",
     "letterChildCylCross"]

private def lcCloseFixedG2 : List String := lcGlueBaseModNames
private def lcCloseFixedG3 : List String := lcGlueChordsModNames
private def lcCloseFixedG4 : List String := lcGlueHostModNames ++ arrayMod.names
private def lcCloseFixedG5 : List String := lcGlueStripRectModNames ++ bandStripRectMod.names
private def lcCloseFixedG6 : List String :=
  bandCropMod.names ++ bandLayersMod.names ++ bandPasteMod.names
private def lcCloseFixedG7 : List String := bandRectMod.names ++ bandLetterBuildMod.names

private def lcCloseFixedGroups : List (List String) :=
  [lcCloseFixedG1, lcCloseFixedG2, lcCloseFixedG3, lcCloseFixedG4,
   lcCloseFixedG5, lcCloseFixedG6, lcCloseFixedG7]

private theorem lcCloseFixed_names_eq (s : String) :
    (linkProcs (lcFixedMods s)).map Prod.fst = lcCloseFixedGroups.flatten := by
  simp only [lcFixedMods, lcCloseFixedGroups, lcCloseFixedG1, lcCloseFixedG2, lcCloseFixedG3,
    lcCloseFixedG4, lcCloseFixedG5, lcCloseFixedG6, lcCloseFixedG7, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.flatten_cons, List.flatten_nil, List.append_assoc]
  rfl

private theorem lcClose_bandLetterCrossMod_names :
    bandLetterCrossMod.names =
      lcCloseFixedGroups.flatten ++ (renameModule ("sc:" ++ ·) lcStripMod).names := by
  simp only [bandLetterCrossMod, Module.names, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append]
  rw [← lcCloseFixed_names_eq ("sc:" ++ lcStripEntry)]
  rfl

private theorem lcCloseFixed_avoids_targets_and_prefixes :
    ∀ g ∈ lcCloseFixedGroups, ∀ x ∈ g,
      x ≠ "lcRunSphere" ∧ x ≠ "lcRunHost" ∧ x ≠ "lcRunOut" ∧ x ≠ "l107ChildCylCore" ∧
      x.toList.take 3 ≠ "xd:".toList ∧ x.toList.take 3 ≠ "xe:".toList ∧
      x.toList.take 3 ≠ "xf:".toList ∧ x.toList.take 3 ≠ "xc:".toList := by
  have hall : ∀ x ∈ lcCloseFixedGroups.flatten,
      x ≠ "lcRunSphere" ∧ x ≠ "lcRunHost" ∧ x ≠ "lcRunOut" ∧ x ≠ "l107ChildCylCore" ∧
      x.toList.take 3 ≠ "xd:".toList ∧ x.toList.take 3 ≠ "xe:".toList ∧
      x.toList.take 3 ≠ "xf:".toList ∧ x.toList.take 3 ≠ "xc:".toList := by
    fast_names_avoids
  intro g hg x hx
  exact hall x (List.mem_flatten.mpr ⟨g, hg, hx⟩)

private theorem lcClose_cross_avoids (x : String) (hx : x ∈ bandLetterCrossMod.names) :
    x ≠ "lcRunSphere" ∧ x ≠ "lcRunHost" ∧ x ≠ "lcRunOut" ∧ x ≠ "l107ChildCylCore" ∧
    x.toList.take 3 ≠ "xd:".toList ∧ x.toList.take 3 ≠ "xe:".toList ∧
    x.toList.take 3 ≠ "xf:".toList ∧ x.toList.take 3 ≠ "xc:".toList := by
  rw [lcClose_bandLetterCrossMod_names, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
    exact lcCloseFixed_avoids_targets_and_prefixes g hg x hxg
  · rw [renameModule_names, List.mem_map] at hx
    obtain ⟨s, -, rfl⟩ := hx
    have htake : ("sc:" ++ s).toList.take 3 = "sc:".toList := l107Close_prefix_take "sc:" s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)

public section

theorem bandLetterCrossClosedMod_noRand
    {mD mE mF mCore : Module String} {eD eE eF eCore : String}
    (hDNR : mD.NoRand) (hENR : mE.NoRand) (hFNR : mF.NoRand) (hCoreNR : mCore.NoRand) :
    (bandLetterCrossClosedMod mD eD mE eE mF eF mCore eCore).NoRand := by
  refine l107Close_linkProcs_noRand ?_
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact bandLetterCrossMod_noRand
  · exact renameModule_noRand _ hDNR
  · exact renameModule_noRand _ hENR
  · exact renameModule_noRand _ hFNR
  · exact renameModule_noRand _ hCoreNR

theorem bandLetterCrossClosedMod_names_nodup
    {mD mE mF mCore : Module String} {eD eE eF eCore : String}
    (hDND : mD.names.Nodup) (hEND : mE.names.Nodup)
    (hFND : mF.names.Nodup) (hCoreND : mCore.names.Nodup) :
    (bandLetterCrossClosedMod mD eD mE eE mF eF mCore eCore).names.Nodup := by
  rw [bandLetterCrossClosedMod, l107Close_linkProcs_names]
  simp only [List.map_cons, List.map_nil, l107CloseRenameOwned_names_eq]
  refine l107Close_nodup_flatten ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact bandLetterCrossMod_names_nodup
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hDND
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hEND
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hFND
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hCoreND
  · simp only [List.pairwise_cons, List.Pairwise.nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lcClose_cross_avoids x hx).1 h
      · exact (lcClose_cross_avoids x hx).2.2.2.2.1 h
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lcClose_cross_avoids x hx).2.1 h
      · exact (lcClose_cross_avoids x hx).2.2.2.2.2.1 h
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lcClose_cross_avoids x hx).2.2.1 h
      · exact (lcClose_cross_avoids x hx).2.2.2.2.2.2.1 h
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lcClose_cross_avoids x hx).2.2.2.1 h
      · exact (lcClose_cross_avoids x hx).2.2.2.2.2.2.2 h
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem bandLetterCrossClosedMod_entry_mem
    (mD : Module String) (eD : String)
    (mE : Module String) (eE : String)
    (mF : Module String) (eF : String)
    (mCore : Module String) (eCore : String) :
    "bandLetterCrossRun" ∈ (bandLetterCrossClosedMod mD eD mE eE mF eF mCore eCore).names := by
  rw [bandLetterCrossClosedMod, l107Close_linkProcs_names]
  exact List.mem_flatten.mpr ⟨bandLetterCrossMod.names, by simp, bandLetterCrossMod_entry_mem⟩

/-- **Closing the crosscap letter module (`bandLetterCrossMod_closed`).**

Given arbitrary deterministic, duplicate-free modules `mD`, `mE`, and `mF` whose entries
`eD`, `eE`, and `eF` meet Stages (d), (e), and (f) of the crosscap band step, links them with
the verified `l107ChildCylCoreMod` to produce a closed deterministic, duplicate-free module `m`,
an entry `e ∈ m.names`, and a computable cost factor `c` whose entry meets
`lemma107LetterSpec w wallBandStepD c .crosscap` in every placement of `m`. No fixed entry names
and no name-disjointness hypotheses are required on `mD`, `mE`, or `mF`; each stage
module may call any procedure of `bandLetterCrossMod` (including glue, `bandLayersMod`,
`bandLetterBuildMod`, and `"letterChildCylCross"`) directly by name through the `idxBase`
agreement hypothesis. -/
theorem bandLetterCrossMod_closed
    {mD mE mF : Module String} {eD eE eF : String}
    (hDNR : mD.NoRand) (hDND : mD.names.Nodup)
    (hDM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mD.Placed p idx → bandLetterCrossMod.Placed p idxBase →
      (∀ s, s ∉ mD.names → s ≠ eD → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eD)
        ((lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1))
    (hENR : mE.NoRand) (hEND : mE.names.Nodup)
    (hEM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mE.Placed p idx → bandLetterCrossMod.Placed p idxBase →
      (∀ s, s ∉ mE.names → s ≠ eE → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eE)
        ((lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1))
    (hFNR : mF.NoRand) (hFND : mF.names.Nodup)
    (hFM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mF.Placed p idx → bandLetterCrossMod.Placed p idxBase →
      (∀ s, s ∉ mF.names → s ≠ eF → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eF)
        ((lcRunMainOutSpec w).withCost fun x _ => lcRunOutCost x.1 x.2.1)) :
    ∃ (c : ℕ × ℕ → ℕ) (m : Module String) (e : String),
      Computable c ∧ m.NoRand ∧ m.names.Nodup ∧ e ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx e) (lemma107LetterSpec w wallBandStepD c .crosscap) := by
  obtain ⟨cCross, hcCross, hCross⟩ := bandLetterCrossMod_meets_of_callees
  refine ⟨cCross,
    bandLetterCrossClosedMod mD eD mE eE mF eF l107ChildCylCoreMod "l107ChildCylCore",
    "bandLetterCrossRun",
    hcCross,
    bandLetterCrossClosedMod_noRand hDNR hENR hFNR l107ChildCylCoreMod_noRand,
    bandLetterCrossClosedMod_names_nodup hDND hEND hFND l107ChildCylCoreMod_names_nodup,
    bandLetterCrossClosedMod_entry_mem mD eD mE eE mF eF l107ChildCylCoreMod "l107ChildCylCore",
    fun w p idx hpl => ?_⟩
  have hplCross : bandLetterCrossMod.Placed p idx :=
    l107Close_linkProcs_placed hpl (by simp)
  have hplD : mD.Placed p (idx ∘ l107CloseRenameOwned mD.names eD "lcRunSphere" "xd:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hplE : mE.Placed p (idx ∘ l107CloseRenameOwned mE.names eE "lcRunHost" "xe:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hplF : mF.Placed p (idx ∘ l107CloseRenameOwned mF.names eF "lcRunOut" "xf:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hplCore : l107ChildCylCoreMod.Placed p
      (idx ∘ l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "xc:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hCore : Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) := by
    simpa only [Function.comp_apply, l107CloseRenameEntry_self] using
      l107ChildCylCoreMod_meets (w := w) hplCore
  have hD : Meets w p (idx "lcRunSphere")
      ((lcRunMainSphereSpec w).withCost fun x _ => lcRunSphereCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107CloseRenameOwned_self] using
      hDM w p _ idx hplD hplCross (fun s hs hne => by simp [l107CloseRenameOwned_ext hs hne]) hCore
  have hE : Meets w p (idx "lcRunHost")
      ((lcRunMainHostSpec w).withCost fun x _ => lcRunHostCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107CloseRenameOwned_self] using
      hEM w p _ idx hplE hplCross (fun s hs hne => by simp [l107CloseRenameOwned_ext hs hne]) hCore
  have hF : Meets w p (idx "lcRunOut")
      ((lcRunMainOutSpec w).withCost fun x _ => lcRunOutCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107CloseRenameOwned_self] using
      hFM w p _ idx hplF hplCross (fun s hs hne => by simp [l107CloseRenameOwned_ext hs hne]) hCore
  exact hCross w p idx hplCross hD hE hF hCore

end

/-! ## 3. Closing the Handle Letter Module (`bandLetterHandleMod_closed`) -/

@[expose] public section

/-- Deterministic module closing all four external callees of `bandLetterHandleMod`
(`"lhRunSphere"`, `"lhRunHost"`, `"lhRunOut"`, `"l107ChildCylCore"`) by renaming each supplied
module's entry to the expected callee name and isolating its other procedures under a fresh
3-character prefix (`"xd:"`, `"xe:"`, `"xf:"`, `"xc:"`). -/
noncomputable def bandLetterHandleClosedMod
    (mD : Module String) (eD : String)
    (mE : Module String) (eE : String)
    (mF : Module String) (eF : String)
    (mCore : Module String) (eCore : String) : Module String :=
  ⟨linkProcs
    [bandLetterHandleMod,
     renameModule (l107CloseRenameOwned mD.names eD "lhRunSphere" "xd:") mD,
     renameModule (l107CloseRenameOwned mE.names eE "lhRunHost" "xe:") mE,
     renameModule (l107CloseRenameOwned mF.names eF "lhRunOut" "xf:") mF,
     renameModule (l107CloseRenameEntry eCore "l107ChildCylCore" "xc:") mCore]⟩

end

private def lhCloseFixedG1 : List String :=
  ["lhRunMainStageAB", "lhRunMainStageB", "lhRunMainStageC", "bandLetterHandleRun"] ++
    lhRunCropModNames ++ lhRunStripModNames ++
    lhRunRectModNames ++ lhRunRefineModNames ++
    ["letterChildCylMapW", "letterChildCylSphW", "letterChildCylPack", "letterChildCyl",
     "letterChildCylHandle"]

private def lhCloseFixedG2 : List String := lcGlueBaseModNames
private def lhCloseFixedG3 : List String := lcGlueChordsModNames
private def lhCloseFixedG4 : List String := lcGlueHostModNames ++ lhGlueModNames ++ arrayMod.names
private def lhCloseFixedG5 : List String := lcGlueStripRectModNames ++ bandStripRectMod.names
private def lhCloseFixedG6 : List String :=
  bandCropMod.names ++ bandLayersMod.names ++ bandPasteMod.names
private def lhCloseFixedG7 : List String := bandRectMod.names ++ bandLetterBuildMod.names

private def lhCloseFixedGroups : List (List String) :=
  [lhCloseFixedG1, lhCloseFixedG2, lhCloseFixedG3, lhCloseFixedG4,
   lhCloseFixedG5, lhCloseFixedG6, lhCloseFixedG7]

private theorem lhCloseFixed_names_eq (s : String) :
    (linkProcs (lhFixedMods s)).map Prod.fst = lhCloseFixedGroups.flatten := by
  simp only [lhFixedMods, lhCloseFixedGroups, lhCloseFixedG1, lhCloseFixedG2, lhCloseFixedG3,
    lhCloseFixedG4, lhCloseFixedG5, lhCloseFixedG6, lhCloseFixedG7, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.flatten_cons, List.flatten_nil, List.append_assoc]
  rfl

private theorem lhClose_bandLetterHandleMod_names :
    bandLetterHandleMod.names =
      lhCloseFixedGroups.flatten ++ (renameModule ("sh:" ++ ·) lhStripMod).names := by
  simp only [bandLetterHandleMod, Module.names, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append]
  rw [← lhCloseFixed_names_eq ("sh:" ++ lhStripTwoEntry)]
  rfl

private theorem lhCloseFixed_avoids_targets_and_prefixes :
    ∀ g ∈ lhCloseFixedGroups, ∀ x ∈ g,
      x ≠ "lhRunSphere" ∧ x ≠ "lhRunHost" ∧ x ≠ "lhRunOut" ∧ x ≠ "l107ChildCylCore" ∧
      x.toList.take 3 ≠ "xd:".toList ∧ x.toList.take 3 ≠ "xe:".toList ∧
      x.toList.take 3 ≠ "xf:".toList ∧ x.toList.take 3 ≠ "xc:".toList := by
  have hall : ∀ x ∈ lhCloseFixedGroups.flatten,
      x ≠ "lhRunSphere" ∧ x ≠ "lhRunHost" ∧ x ≠ "lhRunOut" ∧ x ≠ "l107ChildCylCore" ∧
      x.toList.take 3 ≠ "xd:".toList ∧ x.toList.take 3 ≠ "xe:".toList ∧
      x.toList.take 3 ≠ "xf:".toList ∧ x.toList.take 3 ≠ "xc:".toList := by
    fast_names_avoids
  intro g hg x hx
  exact hall x (List.mem_flatten.mpr ⟨g, hg, hx⟩)

private theorem lhClose_handle_avoids (x : String) (hx : x ∈ bandLetterHandleMod.names) :
    x ≠ "lhRunSphere" ∧ x ≠ "lhRunHost" ∧ x ≠ "lhRunOut" ∧ x ≠ "l107ChildCylCore" ∧
    x.toList.take 3 ≠ "xd:".toList ∧ x.toList.take 3 ≠ "xe:".toList ∧
    x.toList.take 3 ≠ "xf:".toList ∧ x.toList.take 3 ≠ "xc:".toList := by
  rw [lhClose_bandLetterHandleMod_names, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
    exact lhCloseFixed_avoids_targets_and_prefixes g hg x hxg
  · rw [renameModule_names, List.mem_map] at hx
    obtain ⟨s, -, rfl⟩ := hx
    have htake : ("sh:" ++ s).toList.take 3 = "sh:".toList := l107Close_prefix_take "sh:" s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (h ▸ htake) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)
    · exact absurd (htake.symm.trans h) (by decide)

public section

theorem bandLetterHandleClosedMod_noRand
    {mD mE mF mCore : Module String} {eD eE eF eCore : String}
    (hDNR : mD.NoRand) (hENR : mE.NoRand) (hFNR : mF.NoRand) (hCoreNR : mCore.NoRand) :
    (bandLetterHandleClosedMod mD eD mE eE mF eF mCore eCore).NoRand := by
  refine l107Close_linkProcs_noRand ?_
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact bandLetterHandleMod_noRand
  · exact renameModule_noRand _ hDNR
  · exact renameModule_noRand _ hENR
  · exact renameModule_noRand _ hFNR
  · exact renameModule_noRand _ hCoreNR

theorem bandLetterHandleClosedMod_names_nodup
    {mD mE mF mCore : Module String} {eD eE eF eCore : String}
    (hDND : mD.names.Nodup) (hEND : mE.names.Nodup)
    (hFND : mF.names.Nodup) (hCoreND : mCore.names.Nodup) :
    (bandLetterHandleClosedMod mD eD mE eE mF eF mCore eCore).names.Nodup := by
  rw [bandLetterHandleClosedMod, l107Close_linkProcs_names]
  simp only [List.map_cons, List.map_nil, l107CloseRenameOwned_names_eq]
  refine l107Close_nodup_flatten ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact bandLetterHandleMod_names_nodup
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hDND
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hEND
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hFND
    · exact renameModule_names_nodup (l107CloseRenameEntry_injective (by decide)) hCoreND
  · simp only [List.pairwise_cons, List.Pairwise.nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lhClose_handle_avoids x hx).1 h
      · exact (lhClose_handle_avoids x hx).2.2.2.2.1 h
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lhClose_handle_avoids x hx).2.1 h
      · exact (lhClose_handle_avoids x hx).2.2.2.2.2.1 h
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lhClose_handle_avoids x hx).2.2.1 h
      · exact (lhClose_handle_avoids x hx).2.2.2.2.2.2.1 h
    · intro x hx y hy hxy; subst hxy
      rcases l107CloseRenameEntry_mem hy with h | h
      · exact (lhClose_handle_avoids x hx).2.2.2.1 h
      · exact (lhClose_handle_avoids x hx).2.2.2.2.2.2.2 h
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine l107CloseRenameEntry_disj ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem bandLetterHandleClosedMod_entry_mem
    (mD : Module String) (eD : String)
    (mE : Module String) (eE : String)
    (mF : Module String) (eF : String)
    (mCore : Module String) (eCore : String) :
    "bandLetterHandleRun" ∈ (bandLetterHandleClosedMod mD eD mE eE mF eF mCore eCore).names := by
  rw [bandLetterHandleClosedMod, l107Close_linkProcs_names]
  exact List.mem_flatten.mpr ⟨bandLetterHandleMod.names, by simp, bandLetterHandleMod_entry_mem⟩

/-- **Closing the handle letter module (`bandLetterHandleMod_closed`).**

Given arbitrary deterministic, duplicate-free modules `mD`, `mE`, and `mF` whose entries
`eD`, `eE`, and `eF` meet Stages (d), (e), and (f) of the handle band step, links them with
the verified `l107ChildCylCoreMod` to produce a closed deterministic, duplicate-free module `m`,
an entry `e ∈ m.names`, and a computable cost factor `c` whose entry meets
`lemma107LetterSpec w wallBandStepD c .handle` in every placement of `m`. No fixed entry names
and no name-disjointness hypotheses are required on `mD`, `mE`, or `mF`; each stage
module may call any procedure of `bandLetterHandleMod` directly by name through the `idxBase`
agreement hypothesis. -/
theorem bandLetterHandleMod_closed
    {mD mE mF : Module String} {eD eE eF : String}
    (hDNR : mD.NoRand) (hDND : mD.names.Nodup)
    (hDM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mD.Placed p idx → bandLetterHandleMod.Placed p idxBase →
      (∀ s, s ∉ mD.names → s ≠ eD → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eD)
        ((lhRunMainSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1))
    (hENR : mE.NoRand) (hEND : mE.names.Nodup)
    (hEM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mE.Placed p idx → bandLetterHandleMod.Placed p idxBase →
      (∀ s, s ∉ mE.names → s ≠ eE → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eE)
        ((lhRunMainHostSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1))
    (hFNR : mF.NoRand) (hFND : mF.names.Nodup)
    (hFM : ∀ (w : ℕ) (p : Program) (idx idxBase : String → ℕ),
      mF.Placed p idx → bandLetterHandleMod.Placed p idxBase →
      (∀ s, s ∉ mF.names → s ≠ eF → idx s = idxBase s) →
      Meets w p (idxBase "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx eF)
        ((lhRunMainOutSpec w).withCost fun x _ => lhRunOutCost x.1 x.2.1)) :
    ∃ (c : ℕ × ℕ → ℕ) (m : Module String) (e : String),
      Computable c ∧ m.NoRand ∧ m.names.Nodup ∧ e ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx e) (lemma107LetterSpec w wallBandStepD c .handle) := by
  obtain ⟨cHandle, hcHandle, hHandle⟩ := bandLetterHandleMod_meets_of_callees
  refine ⟨cHandle,
    bandLetterHandleClosedMod mD eD mE eE mF eF l107ChildCylCoreMod "l107ChildCylCore",
    "bandLetterHandleRun",
    hcHandle,
    bandLetterHandleClosedMod_noRand hDNR hENR hFNR l107ChildCylCoreMod_noRand,
    bandLetterHandleClosedMod_names_nodup hDND hEND hFND l107ChildCylCoreMod_names_nodup,
    bandLetterHandleClosedMod_entry_mem mD eD mE eE mF eF l107ChildCylCoreMod "l107ChildCylCore",
    fun w p idx hpl => ?_⟩
  have hplHandle : bandLetterHandleMod.Placed p idx :=
    l107Close_linkProcs_placed hpl (by simp)
  have hplD : mD.Placed p (idx ∘ l107CloseRenameOwned mD.names eD "lhRunSphere" "xd:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hplE : mE.Placed p (idx ∘ l107CloseRenameOwned mE.names eE "lhRunHost" "xe:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hplF : mF.Placed p (idx ∘ l107CloseRenameOwned mF.names eF "lhRunOut" "xf:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hplCore : l107ChildCylCoreMod.Placed p
      (idx ∘ l107CloseRenameEntry "l107ChildCylCore" "l107ChildCylCore" "xc:") :=
    placed_of_renameModule (l107Close_linkProcs_placed hpl (by simp))
  have hCore : Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) := by
    simpa only [Function.comp_apply, l107CloseRenameEntry_self] using
      l107ChildCylCoreMod_meets (w := w) hplCore
  have hD : Meets w p (idx "lhRunSphere")
      ((lhRunMainSphereSpec w).withCost fun x _ => lhRunSphereCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107CloseRenameOwned_self] using
      hDM w p _ idx hplD hplHandle (fun s hs hne => by simp [l107CloseRenameOwned_ext hs hne]) hCore
  have hE : Meets w p (idx "lhRunHost")
      ((lhRunMainHostSpec w).withCost fun x _ => lhRunHostCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107CloseRenameOwned_self] using
      hEM w p _ idx hplE hplHandle (fun s hs hne => by simp [l107CloseRenameOwned_ext hs hne]) hCore
  have hF : Meets w p (idx "lhRunOut")
      ((lhRunMainOutSpec w).withCost fun x _ => lhRunOutCost x.1 x.2.1) := by
    simpa only [Function.comp_apply, l107CloseRenameOwned_self] using
      hFM w p _ idx hplF hplHandle (fun s hs hne => by simp [l107CloseRenameOwned_ext hs hne]) hCore
  exact hHandle w p idx hplHandle hD hE hF hCore

end

end MinorDecomp
