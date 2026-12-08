module

public import MinorDecomp.Dyn.DynMSO2Params
import MinorDecomp.Wram.FastArithHook

/-!
# The one module of the dynamic MSO₂ structure

`DynMSO2Contract` (`Dyn/Contract.lean`) asks for one deterministic module that holds the five
operations and the threshold tester, with distinct names. This file builds it as `dynMSO2Mod`, in
the style of `l108DiskSplitMod` (`Nest/Lemma108Module.lean`). It has four parts.

* The module of the operations, `opsMod leanName evalName`. It calls the program of `[Lean]` by
  the name `leanName` and the program of the coefficient `C` of `[Lean]` by the name `evalName`.
* The module of `[Lean]` (`LeanContract`), with names that start with `lean_`.
* The program `prMod` of `C`, with names that start with `pr_`. It comes from
  `wram_of_computable` (`WramPartrec.lean`), since `C` is computable.
* The module of the threshold tester (`DynFitsPack`, `DynMSO2Params.lean`), with names that
  start with `fits_`.

The three parts with a prefix have distinct names, since their first letters differ. The module
of the operations must avoid the three prefixes (`DynMSO2NameFree`). The results used later are
`dynMSO2Mod_names_nodup`, `dynMSO2Mod_noRand`, the facts that each part is placed when the module
is (`dynMSO2Mod_placed`, `dynMSO2Mod_ops_placed`, `dynMSO2Mod_lean_placed`,
`dynMSO2Mod_pr_placed`, `dynMSO2Mod_fits_placed`), and `dynMSO2Mod_fits_meets`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

/-- The name by which the operations call the program of `[Lean]`. -/
def dynLeanName (leanEntry : String) : String := "lean_" ++ leanEntry

/-- The name by which the operations call the program of the coefficient `C` of `[Lean]`. -/
def dynEvalCName (prEntry : String) : String := "pr_" ++ prEntry

/-- **The module of the dynamic MSO₂ structure**: the operations `opsMod`, the module `leanMod` of
`[Lean]` with entry `leanEntry`, the program `prMod` of `C` with entry `prEntry`, and the module
`fitsMod` of the threshold tester, the last three with the prefixes `lean_`, `pr_` and `fits_`. -/
def dynMSO2Mod (opsMod : String → String → Module String) (leanMod : Module String)
    (leanEntry : String) (prMod : Module String) (prEntry : String) (fitsMod : Module String) :
    Module String :=
  ⟨linkProcs [opsMod (dynLeanName leanEntry) (dynEvalCName prEntry),
    renameModule ("lean_" ++ ·) leanMod, renameModule ("pr_" ++ ·) prMod,
    renameModule ("fits_" ++ ·) fitsMod]⟩

/-! ## Names -/

/-- A name of the module of the operations does not start with one of the three prefixes. -/
def DynMSO2NameFree (x : String) : Prop :=
  ¬ "lean_".toList <+: x.toList ∧ ¬ "pr_".toList <+: x.toList ∧ ¬ "fits_".toList <+: x.toList

instance (x : String) : Decidable (DynMSO2NameFree x) := by
  unfold DynMSO2NameFree; infer_instance

private theorem dyn_prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

/-- A name with the prefix `pfx` starts with `pfx`. -/
private theorem dyn_prefix_toList (pfx y : String) : pfx.toList <+: (pfx ++ y).toList := by
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem dynMSO2Mod_names (opsMod : String → String → Module String) (leanMod : Module String)
    (leanEntry : String) (prMod : Module String) (prEntry : String) (fitsMod : Module String) :
    (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).names =
      (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).names ++
        (leanMod.names.map ("lean_" ++ ·) ++ (prMod.names.map ("pr_" ++ ·) ++
          fitsMod.names.map ("fits_" ++ ·))) := by
  simp only [dynMSO2Mod, Module.names, linkProcs, renameModule, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.map_map]
  rfl

/-- Two names with different prefixes differ, since the prefixes differ in their first letter. -/
private theorem dyn_prefix_ne {p q : String} (hpq : p.toList.head? ≠ q.toList.head?)
    (hp : p.toList ≠ []) (hq : q.toList ≠ []) (y z : String) : p ++ y ≠ q ++ z := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp only [String.toList_append] at this
  rw [List.head?_append_of_ne_nil _ hp, List.head?_append_of_ne_nil _ hq] at this
  exact hpq this

/-- **The names of the module are distinct**, when the names of each part are distinct and the
names of the operations avoid the three prefixes. -/
theorem dynMSO2Mod_names_nodup {opsMod : String → String → Module String}
    {leanMod : Module String} {leanEntry : String} {prMod : Module String} {prEntry : String}
    {fitsMod : Module String}
    (hops : (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).names.Nodup)
    (hfree : ∀ x ∈ (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).names,
      DynMSO2NameFree x)
    (hl : leanMod.names.Nodup) (hp : prMod.names.Nodup) (hf : fitsMod.names.Nodup) :
    (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).names.Nodup := by
  rw [dynMSO2Mod_names]
  have h1 := hl.map (dyn_prefix_injective "lean_")
  have h2 := hp.map (dyn_prefix_injective "pr_")
  have h3 := hf.map (dyn_prefix_injective "fits_")
  have hlp := dyn_prefix_ne (p := "lean_") (q := "pr_") (by decide) (by decide) (by decide)
  have hlf := dyn_prefix_ne (p := "lean_") (q := "fits_") (by decide) (by decide) (by decide)
  have hpf := dyn_prefix_ne (p := "pr_") (q := "fits_") (by decide) (by decide) (by decide)
  refine List.nodup_append.mpr ⟨hops, List.nodup_append.mpr ⟨h1, List.nodup_append.mpr
    ⟨h2, h3, ?_⟩, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact hpf a b hxy
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hlp a b hxy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hlf a b hxy
  · intro x hx y hy hxy
    obtain ⟨hnl, hnp, hnf⟩ := hfree x hx
    subst hxy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hnl (dyn_prefix_toList _ _)
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hnp (dyn_prefix_toList _ _)
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hnf (dyn_prefix_toList _ _)

/-- A name of the operations is a name of the module. -/
theorem dynOpsName_mem {opsMod : String → String → Module String} (leanMod : Module String)
    {leanEntry : String} (prMod : Module String) {prEntry : String} (fitsMod : Module String)
    {x : String} (h : x ∈ (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).names) :
    x ∈ (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).names := by
  rw [dynMSO2Mod_names]
  exact List.mem_append_left _ h

/-- The entry `"fits_" ++ entry` of the tester is a name of the module. -/
theorem dynFitsName_mem (opsMod : String → String → Module String) (leanMod : Module String)
    (leanEntry : String) (prMod : Module String) (prEntry : String) {fitsMod : Module String}
    {entry : String} (h : entry ∈ fitsMod.names) :
    "fits_" ++ entry ∈ (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).names := by
  rw [dynMSO2Mod_names]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_map_of_mem h)))

/-! ## Determinism and placement -/

/-- **The module has no random steps**, when its parts have none. -/
theorem dynMSO2Mod_noRand {opsMod : String → String → Module String} {leanMod : Module String}
    {leanEntry : String} {prMod : Module String} {prEntry : String} {fitsMod : Module String}
    (hops : (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).NoRand)
    (hl : leanMod.NoRand) (hp : prMod.NoRand) (hf : fitsMod.NoRand) :
    (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).NoRand := by
  intro q hq idx
  simp only [dynMSO2Mod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hq
  rcases hq with h | h | h | h
  · exact hops q h idx
  · exact renameModule_noRand _ hl q h idx
  · exact renameModule_noRand _ hp q h idx
  · exact renameModule_noRand _ hf q h idx

section Placed

variable {opsMod : String → String → Module String} {leanMod : Module String}
  {leanEntry : String} {prMod : Module String} {prEntry : String} {fitsMod : Module String}
  {p : Program} {idx : String → ℕ}

/-- A part of the module is placed when the module is. -/
theorem dynMSO2Mod_placed
    (hpl : (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).Placed p idx)
    {m : Module String} (hm : m ∈ [opsMod (dynLeanName leanEntry) (dynEvalCName prEntry),
      renameModule ("lean_" ++ ·) leanMod, renameModule ("pr_" ++ ·) prMod,
      renameModule ("fits_" ++ ·) fitsMod]) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

theorem dynMSO2Mod_ops_placed
    (hpl : (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).Placed p idx) :
    (opsMod (dynLeanName leanEntry) (dynEvalCName prEntry)).Placed p idx :=
  dynMSO2Mod_placed hpl (by simp)

/-- The module of `[Lean]` is placed, under the names with the prefix `lean_`. -/
theorem dynMSO2Mod_lean_placed
    (hpl : (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).Placed p idx) :
    leanMod.Placed p (idx ∘ ("lean_" ++ ·)) :=
  placed_of_renameModule (dynMSO2Mod_placed hpl (by simp))

/-- The program of `C` is placed, under the names with the prefix `pr_`. -/
theorem dynMSO2Mod_pr_placed
    (hpl : (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).Placed p idx) :
    prMod.Placed p (idx ∘ ("pr_" ++ ·)) :=
  placed_of_renameModule (dynMSO2Mod_placed hpl (by simp))

/-- The module of the tester is placed, under the names with the prefix `fits_`. -/
theorem dynMSO2Mod_fits_placed
    (hpl : (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry fitsMod).Placed p idx) :
    fitsMod.Placed p (idx ∘ ("fits_" ++ ·)) :=
  placed_of_renameModule (dynMSO2Mod_placed hpl (by simp))

end Placed

/-- **The tester meets its spec in the module**: the entry `"fits_" ++ F.entry` meets
`dynFitsSpec w F.θ F.dFits F.T_f`, by `DynFitsPack.meets` for the placed module of the tester. -/
theorem dynMSO2Mod_fits_meets {θ₀ : ℕ × ℕ × List ℕ → ℕ} (F : DynFitsPack θ₀)
    {opsMod : String → String → Module String} {leanMod : Module String} {leanEntry : String}
    {prMod : Module String} {prEntry : String} {p : Program} {idx : String → ℕ} (w : ℕ)
    (hpl : (dynMSO2Mod opsMod leanMod leanEntry prMod prEntry F.m).Placed p idx) :
    Meets w p (idx ("fits_" ++ F.entry)) (dynFitsSpec w F.θ F.dFits F.T_f) :=
  F.meets w p _ (dynMSO2Mod_fits_placed hpl)

end MinorDecomp.Dyn
