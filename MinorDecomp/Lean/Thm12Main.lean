module

public import MinorDecomp.Lean.Thm12Link
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2 from Main Lemmas 4.4, 4.5, 4.7 and 4.8

Main Lemmas 4.2, 4.3, 4.6 and 4.9 are programs in this project. Main Lemmas 4.4, 4.5, 4.7 and
4.8 enter as the four contracts `MainLemma44 dwBound`, `MainLemma45`, `MainLemma47` and
`MainLemma48`: each gives a module, an entry and a constant. This file puts the four modules
next to the modules of `Thm12Mod.lean` and of Main Lemma 4.1, in one module `thm12Mod`.

The names of the module of Main Lemma 4.x get the prefix `"x:"` (so `"4:"`, `"5:"`, `"7:"`,
`"8:"`), so that they do not clash with each other or with the other names, which all start with
a letter.

* `thm12Mod_noRand` and `thm12Mod_names_nodup`: the module is deterministic and its names are
  distinct.
* `thm12Mod_meets`: the step `𝒜` and Theorem 1.2 in every program that places `thm12Mod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.SBDState

namespace MinorDecomp

/-- The modules of Theorem 1.2 that do not depend on Main Lemmas 4.4, 4.5, 4.7 and 4.8. -/
def thm12BaseMods : List (Module String) :=
  [niSparsifierMod, Wram.wramGraphMod, arrayMod, stackMod, adjMod, centroidMod, Flow.flowMod,
    hgOpsMod, connChipSeedMod, connChipDecompMod, lfMod, mosMod, shMod, ucMod, bodlRecMod,
    wsFindMod, alCutMod, lpMod, Flow.wcMod, slMod, rfMod, slLeanMod, ml49Mod, tdsMod, dwMod]

/-- **The module of Theorem 1.2.** It holds the modules `m44`, `m45`, `m47`, `m48` of Main
Lemmas 4.4, 4.5, 4.7, 4.8 (with prefixes `"4:"`, `"5:"`, `"7:"`, `"8:"`), the modules
`thm12BaseMods`, and the driver `thMod`, which calls the four entries `e44`, `e45`, `e47`, `e48`
and uses the four constants `c44`, `c45`, `c47`, `c48`. -/
def thm12Mod (c44 c45 c47 c48 : ℕ) (m44 m45 m47 m48 : Module String) (e44 e45 e47 e48 : String) :
    Module String :=
  ⟨linkProcs ([renameModule ("4:" ++ ·) m44, renameModule ("5:" ++ ·) m45,
    renameModule ("7:" ++ ·) m47, renameModule ("8:" ++ ·) m48] ++ thm12BaseMods ++
    [thMod c44 c45 c47 c48 ("4:" ++ e44) ("5:" ++ e45) ("7:" ++ e47) ("8:" ++ e48)])⟩

/-! ## The module has no random choice and no repeated name -/

private theorem noRand_of_linkProcs {ms : List (Module String)} (h : ∀ m ∈ ms, m.NoRand) :
    (⟨linkProcs ms⟩ : Module String).NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  exact h m hm q hqm idx

theorem thm12Mod_noRand {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String} (h44 : m44.NoRand) (h45 : m45.NoRand) (h47 : m47.NoRand)
    (h48 : m48.NoRand) : (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).NoRand := by
  refine noRand_of_linkProcs fun m hm => ?_
  simp only [thm12BaseMods, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact renameModule_noRand _ h44
  · exact renameModule_noRand _ h45
  · exact renameModule_noRand _ h47
  · exact renameModule_noRand _ h48
  · exact niSparsifierMod_noRand
  · exact Wram.wramGraphMod_noRand
  · unfold arrayMod; wram_no_rand
  · unfold stackMod; wram_no_rand
  · unfold adjMod; wram_no_rand
  · unfold centroidMod; wram_no_rand
  · exact Flow.flowMod_noRand
  · exact hgOpsMod_noRand
  · exact connChipSeedMod_noRand
  · exact connChipDecompMod_noRand
  · exact lfMod_noRand
  · exact mosMod_noRand
  · exact shMod_noRand
  · exact ucMod_noRand
  · exact bodlRecMod_noRand
  · unfold wsFindMod; wram_no_rand
  · exact alCutMod_noRand
  · exact lpMod_noRand
  · exact Flow.wcMod_noRand
  · exact slMod_noRand
  · exact rfMod_noRand
  · exact slLeanMod_noRand
  · exact ml49Mod_noRand
  · exact tdsMod_noRand
  · exact dwMod_noRand
  · exact thMod_noRand _ _ _ _ _ _ _ _

/-- The names of `thm12BaseMods` and of `thMod`; they do not depend on the parameters of
`thMod`. -/
def thm12BaseNames : List String :=
  linkNames thm12BaseMods ++ (thMod 0 0 0 0 "" "" "" "").names

set_option maxRecDepth 20000 in
private theorem thm12BaseNames_nodup : thm12BaseNames.Nodup := by
  fast_names_nodup

set_option maxRecDepth 20000 in
/-- Every name of `thm12BaseNames` starts with a letter, not with `4`, `5`, `7` or `8`. -/
private theorem thm12BaseNames_head :
    (thm12BaseNames.all fun s => s.toList.head?.all Char.isAlpha) = true := by
  fast_names_head_alpha

private theorem linkNames_nil : linkNames ([] : List (Module String)) = [] := rfl

private theorem linkNames_cons (m : Module String) (ms : List (Module String)) :
    linkNames (m :: ms) = m.names ++ linkNames ms := by
  simp [linkNames, linkProcs, Module.names]

private theorem linkNames_append (ms ms' : List (Module String)) :
    linkNames (ms ++ ms') = linkNames ms ++ linkNames ms' := by
  simp [linkNames, linkProcs]

private theorem names_mk (ms : List (Module String)) :
    (⟨linkProcs ms⟩ : Module String).names = linkNames ms := rfl

private theorem thm12Mod_names (c44 c45 c47 c48 : ℕ) (m44 m45 m47 m48 : Module String)
    (e44 e45 e47 e48 : String) :
    (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).names =
      m44.names.map ("4:" ++ ·) ++ (m45.names.map ("5:" ++ ·) ++ (m47.names.map ("7:" ++ ·) ++
        (m48.names.map ("8:" ++ ·) ++ thm12BaseNames))) := by
  have hth : (thMod c44 c45 c47 c48 ("4:" ++ e44) ("5:" ++ e45) ("7:" ++ e47)
      ("8:" ++ e48)).names = (thMod 0 0 0 0 "" "" "" "").names := rfl
  unfold thm12Mod thm12BaseNames
  rw [names_mk]
  simp only [linkNames_append, linkNames_cons, linkNames_nil, renameModule_names,
    List.append_assoc, List.append_nil, hth]

private theorem prefix_injective (pre : String) : Function.Injective (pre ++ ·) := by
  intro a b h
  have h1 : (pre ++ a).toList = (pre ++ b).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext (List.append_cancel_left h1)

private theorem nodup_append_of_head {l₁ l₂ : List String} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (P Q : Option Char → Prop) (hP : ∀ x ∈ l₁, P x.toList.head?)
    (hQ : ∀ x ∈ l₂, Q x.toList.head?) (hPQ : ∀ c, P c → Q c → False) : (l₁ ++ l₂).Nodup := by
  refine List.nodup_append.mpr ⟨h₁, h₂, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hPQ _ (hP x hx) (hQ x hy)

private theorem mem_prefix {pre : String} {c : Char} (hc : pre.toList.head? = some c)
    {l : List String} {x : String} (hx : x ∈ l.map (pre ++ ·)) : x.toList.head? = some c := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  simp [String.toList_append, List.head?_append, hc]

theorem thm12Mod_names_nodup {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String} (h44 : m44.names.Nodup) (h45 : m45.names.Nodup)
    (h47 : m47.names.Nodup) (h48 : m48.names.Nodup) :
    (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).names.Nodup := by
  rw [thm12Mod_names]
  have hb : ∀ x ∈ thm12BaseNames, x.toList.head?.all Char.isAlpha = true :=
    fun x hx => List.all_eq_true.mp thm12BaseNames_head x hx
  have e4 : ("4:" : String).toList.head? = some '4' := by decide
  have e5 : ("5:" : String).toList.head? = some '5' := by decide
  have e7 : ("7:" : String).toList.head? = some '7' := by decide
  have e8 : ("8:" : String).toList.head? = some '8' := by decide
  have n4 := h44.map (prefix_injective "4:")
  have n5 := h45.map (prefix_injective "5:")
  have n7 := h47.map (prefix_injective "7:")
  have n8 := h48.map (prefix_injective "8:")
  have t8 := nodup_append_of_head n8 thm12BaseNames_nodup (· = some '8')
    (fun c => c.all Char.isAlpha = true) (fun x hx => mem_prefix e8 hx)
    hb (by rintro c rfl h; exact absurd h (by decide))
  have t7 := nodup_append_of_head n7 t8 (· = some '7')
    (fun c => c = some '8' ∨ c.all Char.isAlpha = true) (fun x hx => mem_prefix e7 hx)
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (mem_prefix e8 h)
      · exact Or.inr (hb x h))
    (by rintro c rfl (h | h) <;> exact absurd h (by decide))
  have t5 := nodup_append_of_head n5 t7 (· = some '5')
    (fun c => c = some '7' ∨ c = some '8' ∨ c.all Char.isAlpha = true)
    (fun x hx => mem_prefix e5 hx)
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (mem_prefix e7 h)
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr (Or.inl (mem_prefix e8 h))
        · exact Or.inr (Or.inr (hb x h)))
    (by rintro c rfl (h | h | h) <;> exact absurd h (by decide))
  exact nodup_append_of_head n4 t5 (· = some '4')
    (fun c => c = some '5' ∨ c = some '7' ∨ c = some '8' ∨ c.all Char.isAlpha = true)
    (fun x hx => mem_prefix e4 hx)
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (mem_prefix e5 h)
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr (Or.inl (mem_prefix e7 h))
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr (Or.inr (Or.inl (mem_prefix e8 h)))
          · exact Or.inr (Or.inr (Or.inr (hb x h))))
    (by rintro c rfl (h | h | h | h) <;> exact absurd h (by decide))

/-- A name that starts with a letter and is not in `thm12BaseNames` is not a name of `thm12Mod`:
the other names start with `4`, `5`, `7` or `8`. -/
theorem thm12Mod_not_mem {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String} {s : String} (hs : s.toList.head?.all Char.isAlpha = true)
    (hb : s ∉ thm12BaseNames) :
    s ∉ (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).names := by
  rw [thm12Mod_names]
  have e4 : ("4:" : String).toList.head? = some '4' := by decide
  have e5 : ("5:" : String).toList.head? = some '5' := by decide
  have e7 : ("7:" : String).toList.head? = some '7' := by decide
  have e8 : ("8:" : String).toList.head? = some '8' := by decide
  simp only [List.mem_append, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, hb⟩
  · rw [mem_prefix e4 h] at hs; exact absurd hs (by decide)
  · rw [mem_prefix e5 h] at hs; exact absurd hs (by decide)
  · rw [mem_prefix e7 h] at hs; exact absurd hs (by decide)
  · rw [mem_prefix e8 h] at hs; exact absurd hs (by decide)

/-! ## The parts of the module are placed -/

/-- Each module of the list is placed when `thm12Mod` is placed. -/
theorem thm12Mod_placed {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String} {p : Program} {idx : String → ℕ}
    (h : (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).Placed p idx)
    {m : Module String}
    (hm : m ∈ [renameModule ("4:" ++ ·) m44, renameModule ("5:" ++ ·) m45,
      renameModule ("7:" ++ ·) m47, renameModule ("8:" ++ ·) m48] ++ thm12BaseMods ++
      [thMod c44 c45 c47 c48 ("4:" ++ e44) ("5:" ++ e45) ("7:" ++ e47) ("8:" ++ e48)]) :
    m.Placed p idx :=
  fun n b hq => h n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## The step `𝒜` and Theorem 1.2 -/

set_option maxHeartbeats 1000000 in
/-- **The step `𝒜` and Theorem 1.2 in every program that places `thm12Mod`**, for every rate
`RT` at least `thRT`. -/
theorem thm12Mod_meets {c44 c45 c47 c48 : ℕ} {m44 m45 m47 m48 : Module String}
    {e44 e45 e47 e48 : String}
    (H44 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m44.Placed p idx →
      Meets w p (idx e44) ((ml44Spec w dwBound c44).withCost fun x _ => ml44Bound c44 x))
    (H45 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m45.Placed p idx →
      Meets w p (idx e45) ((ml45Spec w c45).withCost fun x _ => ml45Bound c45 x))
    (H47 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m47.Placed p idx →
      Meets w p (idx e47) ((ml47Spec w c47).withCost fun x _ => ml47Bound c47 x))
    (H48 : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m48.Placed p idx →
      Meets w p (idx e48) ((ml48Spec w c48).withCost fun x _ => ml48Bound c48 x))
    {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (h : (thm12Mod c44 c45 c47 c48 m44 m45 m47 m48 e44 e45 e47 e48).Placed p idx)
    {RT : ℕ → ℕ} (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) :
    Meets w p (idx "imp") ((impSpec w RT).withCost fun x _ => RT x.k * impSize x.G x.T) ∧
    Meets w p (idx "ml41") ((ml41Spec w RT).withCost fun x _ => ml41Cost (RT x.k) x.k x.G) := by
  have p44 := placed_of_renameModule (thm12Mod_placed h (m := renameModule ("4:" ++ ·) m44)
    (by simp))
  have p45 := placed_of_renameModule (thm12Mod_placed h (m := renameModule ("5:" ++ ·) m45)
    (by simp))
  have p47 := placed_of_renameModule (thm12Mod_placed h (m := renameModule ("7:" ++ ·) m47)
    (by simp))
  have p48 := placed_of_renameModule (thm12Mod_placed h (m := renameModule ("8:" ++ ·) m48)
    (by simp))
  have q44 := H44 w p _ p44
  have q45 := H45 w p _ p45
  have q47 := H47 w p _ p47
  have q48 := H48 w p _ p48
  have hsp := thm12Mod_placed h (m := niSparsifierMod) (by first | mem_step | simp [thm12BaseMods])
  have hg := thm12Mod_placed h (m := Wram.wramGraphMod) (by first | mem_step | simp [thm12BaseMods])
  have harr := thm12Mod_placed h (m := arrayMod) (by first | mem_step | simp [thm12BaseMods])
  have hstk := thm12Mod_placed h (m := stackMod) (by first | mem_step | simp [thm12BaseMods])
  have hadj := thm12Mod_placed h (m := adjMod) (by first | mem_step | simp [thm12BaseMods])
  have hcen := thm12Mod_placed h (m := centroidMod) (by first | mem_step | simp [thm12BaseMods])
  have hfl := thm12Mod_placed h (m := Flow.flowMod) (by first | mem_step | simp [thm12BaseMods])
  have hhg := thm12Mod_placed h (m := hgOpsMod) (by first | mem_step | simp [thm12BaseMods])
  have hseed := thm12Mod_placed h (m := connChipSeedMod) (by first | mem_step | simp [thm12BaseMods])
  have hdec := thm12Mod_placed h (m := connChipDecompMod) (by first | mem_step | simp [thm12BaseMods])
  have hlf := thm12Mod_placed h (m := lfMod) (by first | mem_step | simp [thm12BaseMods])
  have hmo := thm12Mod_placed h (m := mosMod) (by first | mem_step | simp [thm12BaseMods])
  have hsh := thm12Mod_placed h (m := shMod) (by first | mem_step | simp [thm12BaseMods])
  have huc := thm12Mod_placed h (m := ucMod) (by first | mem_step | simp [thm12BaseMods])
  have hbr := thm12Mod_placed h (m := bodlRecMod) (by first | mem_step | simp [thm12BaseMods])
  have hws := thm12Mod_placed h (m := wsFindMod) (by first | mem_step | simp [thm12BaseMods])
  have hal := thm12Mod_placed h (m := alCutMod) (by first | mem_step | simp [thm12BaseMods])
  have hlp := thm12Mod_placed h (m := lpMod) (by first | mem_step | simp [thm12BaseMods])
  have hwc := thm12Mod_placed h (m := Flow.wcMod) (by first | mem_step | simp [thm12BaseMods])
  have hsl := thm12Mod_placed h (m := slMod) (by first | mem_step | simp [thm12BaseMods])
  have hrf := thm12Mod_placed h (m := rfMod) (by first | mem_step | simp [thm12BaseMods])
  have hsll := thm12Mod_placed h (m := slLeanMod) (by first | mem_step | simp [thm12BaseMods])
  have h49m := thm12Mod_placed h (m := ml49Mod) (by first | mem_step | simp [thm12BaseMods])
  have htds := thm12Mod_placed h (m := tdsMod) (by first | mem_step | simp [thm12BaseMods])
  have hdw := thm12Mod_placed h (m := dwMod) (by first | mem_step | simp [thm12BaseMods])
  have hth := thm12Mod_placed h
    (m := thMod c44 c45 c47 c48 ("4:" ++ e44) ("5:" ++ e45) ("7:" ++ e47) ("8:" ++ e48))
    (by simp)
  exact ⟨thImp_linked hw harr hstk hadj hg hcen hfl hhg hseed hdec hlf hmo hbr hws hal hlp hwc
      hsl hrf hsll h49m htds hdw hth q44 q45 q47 q48 hRT,
    ml41_linked hw hsp harr hstk hadj hg hcen hfl hhg hseed hdec hlf hmo hsh huc hbr hws hal hlp
      hwc hsl hrf hsll h49m htds hdw hth q44 q45 q47 q48 hRT⟩

end MinorDecomp
