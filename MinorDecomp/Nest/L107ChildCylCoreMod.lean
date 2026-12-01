module

public import MinorDecomp.Nest.L107ChildCylCoreMod1
public import MinorDecomp.Nest.L107ChildCylCoreMod2
public import MinorDecomp.Nest.L107ChildCylCoreMod3
public import MinorDecomp.Nest.L107ChildCylCoreMod4
public import MinorDecomp.Nest.L107ChildCylCoreMod5
public import MinorDecomp.Nest.L107ChildCylCoreMod6
import MinorDecomp.Nest.L107ChildCylCoreMeets

/-!
# Top-Level Child Cylinder Core Module (`l107ChildCylCoreMod`)

Assembles the deterministic linkable `WordRAM.Module String` `l107ChildCylCoreMod` for the
kind-generic, parts-only child cylinder core `l107ChildCylCore` (`l107ChildCylCoreSpec w`) by
linking the entry sub-module `l107ChildCylCoreEntryMod` (`"l107ChildCylCore"`) with the six
stage sub-modules `l107ChildCylCoreMod1`–`l107ChildCylCoreMod6` (74 procedures total, with
every shared helper owned once by its earliest stage under an `"l107c:"`-prefixed name).

Proves:
- `l107ChildCylCoreMod_names`
- `l107ChildCylCoreMod_names_nodup`
- `l107ChildCylCoreMod_noRand`
- `l107ChildCylCoreMod_sub_placed`
- `l107ChildCylCoreMod_meets` (discharging all six stages and all callees directly from placement,
  with no other hypotheses).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Module Definition -/

@[expose] public section

/-- Entry sub-module containing `"l107ChildCylCore"` calling Stages 1–6. -/
def l107ChildCylCoreEntryMod : Module String :=
  ⟨[("l107ChildCylCore", fun i => l107ChildCylCore
      (i "l107ChildCylStage1") (i "l107ChildCylStage2") (i "l107ChildCylStage3")
      (i "l107ChildCylStage4") (i "l107ChildCylStage5") (i "l107ChildCylStage6"))]⟩

/-- Ordered list of sub-modules linked into `l107ChildCylCoreMod`. -/
def l107ChildCylCoreSubMods : List (Module String) :=
  [l107ChildCylCoreEntryMod,
   l107ChildCylCoreMod1,
   l107ChildCylCoreMod2,
   l107ChildCylCoreMod3,
   l107ChildCylCoreMod4,
   l107ChildCylCoreMod5,
   l107ChildCylCoreMod6]

/-- **Top-level deterministic Word-RAM module for `l107ChildCylCore`**, linking the core entry
and all six stage sub-modules (74 distinct procedures, zero shared-name duplicates). -/
def l107ChildCylCoreMod : Module String :=
  ⟨linkProcs l107ChildCylCoreSubMods⟩

/-- Procedure names in `l107ChildCylCoreMod`, grouped by sub-module. -/
def l107ChildCylCoreModNameGroups : List (List String) :=
  [["l107ChildCylCore"],
   l107ChildCylCoreMod1Names,
   l107ChildCylCoreMod2Names,
   l107ChildCylCoreMod3Names,
   l107ChildCylCoreMod4Names,
   l107ChildCylCoreMod5Names,
   l107ChildCylCoreMod6Names]

end

/-! ## 2. Name Distinctness, Determinism, and Placement -/

private theorem l107c_nodup_flatten {gs : List (List String)}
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

private theorem l107c_groups_nodup :
    ∀ g ∈ l107ChildCylCoreModNameGroups, g.Nodup := by
  intro g hg
  simp only [l107ChildCylCoreModNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact l107ChildCylCoreMod1_names_nodup
  · exact l107ChildCylCoreMod2_names_nodup
  · exact l107ChildCylCoreMod3_names_nodup
  · exact l107ChildCylCoreMod4_names_nodup
  · exact l107ChildCylCoreMod5_names_nodup
  · exact l107ChildCylCoreMod6_names_nodup

private theorem l107c_disj_entry :
    ∀ g ∈ [l107ChildCylCoreMod1Names, l107ChildCylCoreMod2Names, l107ChildCylCoreMod3Names,
           l107ChildCylCoreMod4Names, l107ChildCylCoreMod5Names, l107ChildCylCoreMod6Names],
      ∀ x ∈ ["l107ChildCylCore"], ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem l107c_disj_m1 :
    ∀ g ∈ [l107ChildCylCoreMod2Names, l107ChildCylCoreMod3Names, l107ChildCylCoreMod4Names,
           l107ChildCylCoreMod5Names, l107ChildCylCoreMod6Names],
      ∀ x ∈ l107ChildCylCoreMod1Names, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem l107c_disj_m2 :
    ∀ g ∈ [l107ChildCylCoreMod3Names, l107ChildCylCoreMod4Names, l107ChildCylCoreMod5Names,
           l107ChildCylCoreMod6Names],
      ∀ x ∈ l107ChildCylCoreMod2Names, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

private theorem l107c_disj_m3 :
    ∀ g ∈ [l107ChildCylCoreMod4Names, l107ChildCylCoreMod5Names, l107ChildCylCoreMod6Names],
      ∀ x ∈ l107ChildCylCoreMod3Names, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> decide

private theorem l107c_disj_m4 :
    ∀ g ∈ [l107ChildCylCoreMod5Names, l107ChildCylCoreMod6Names],
      ∀ x ∈ l107ChildCylCoreMod4Names, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide

private theorem l107c_disj_m5 :
    ∀ x ∈ l107ChildCylCoreMod5Names, ∀ y ∈ l107ChildCylCoreMod6Names, x ≠ y := by
  decide

private theorem l107ChildCylCoreEntryMod_noRand : l107ChildCylCoreEntryMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public section

theorem l107ChildCylCoreMod_names :
    l107ChildCylCoreMod.names = l107ChildCylCoreModNameGroups.flatten := by
  simp only [l107ChildCylCoreMod, l107ChildCylCoreSubMods, l107ChildCylCoreModNameGroups,
    Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, List.flatten_cons, List.flatten_nil]
  rfl

theorem l107ChildCylCoreMod_names_nodup : l107ChildCylCoreMod.names.Nodup := by
  rw [l107ChildCylCoreMod_names]
  refine l107c_nodup_flatten l107c_groups_nodup ?_
  simp only [l107ChildCylCoreModNameGroups, List.pairwise_cons, List.Pairwise.nil, and_true]
  refine ⟨l107c_disj_entry, l107c_disj_m1, l107c_disj_m2, l107c_disj_m3, l107c_disj_m4, ?_, by simp⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  exact l107c_disj_m5

theorem l107ChildCylCoreMod_noRand : l107ChildCylCoreMod.NoRand := by
  intro q hq idx
  simp only [l107ChildCylCoreMod, l107ChildCylCoreSubMods, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hq
  rcases hq with h | h | h | h | h | h | h
  · exact l107ChildCylCoreEntryMod_noRand q h idx
  · exact l107ChildCylCoreMod1_noRand q h idx
  · exact l107ChildCylCoreMod2_noRand q h idx
  · exact l107ChildCylCoreMod3_noRand q h idx
  · exact l107ChildCylCoreMod4_noRand q h idx
  · exact l107ChildCylCoreMod5_noRand q h idx
  · exact l107ChildCylCoreMod6_noRand q h idx

/-- Any sub-module linked into `l107ChildCylCoreMod` is placed whenever `l107ChildCylCoreMod` is. -/
theorem l107ChildCylCoreMod_sub_placed {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod.Placed p idx) {m : Module String}
    (hm : m ∈ l107ChildCylCoreSubMods) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## 3. Top-Level Verification of `"l107ChildCylCore"` -/

/-- **Top-level verification of `l107ChildCylCoreMod`:** in every placement of
`l107ChildCylCoreMod`, the entry `"l107ChildCylCore"` meets `l107ChildCylCoreSpec w` with no other
hypotheses. -/
theorem l107ChildCylCoreMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l107ChildCylCoreMod.Placed p idx) :
    Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) := by
  have hE := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreEntryMod) (by simp [l107ChildCylCoreSubMods])
  have h1 := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreMod1) (by simp [l107ChildCylCoreSubMods])
  have h2 := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreMod2) (by simp [l107ChildCylCoreSubMods])
  have h3 := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreMod3) (by simp [l107ChildCylCoreSubMods])
  have h4 := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreMod4) (by simp [l107ChildCylCoreSubMods])
  have h5 := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreMod5) (by simp [l107ChildCylCoreSubMods])
  have h6 := l107ChildCylCoreMod_sub_placed hpl (m := l107ChildCylCoreMod6) (by simp [l107ChildCylCoreSubMods])
  exact l107ChildCylCore_meets
    (hE.get (n := "l107ChildCylCore") (by simp [l107ChildCylCoreEntryMod]; rfl))
    (l107ChildCylCoreMod1_meets h1)
    (l107ChildCylCoreMod2_meets h2)
    (l107ChildCylCoreMod3_meets h1 h3)
    (l107ChildCylCoreMod4_meets h1 h2 h4)
    (l107ChildCylCoreMod5_meets h1 h2 h5)
    (l107ChildCylCoreMod6_meets h1 h2 h5 h6)

end

end MinorDecomp
