module

public import MinorDecomp.Surface.SurfaceProg
public import MinorDecomp.Nest.Lemma102Algo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Lemma 10.1

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), as one deterministic module. It calls the programs of Lemma 13.1 (`Lemma131Contract`), Lemma
10.7 (`Lemma107Contract`), `m` of Lemma 10.8 (`DiskSplitContract`), Lemma 10.2
(`lemma102_contract`), the restriction test of Lemma 10.4 (`lemma104_contract`) and the paste into a
cell (`CellPasteContract`).

* `surfProgMod`: the procedures of the program, which call the other entries by name.
* `surfProgMod_meets`: the entry `"sp.main"` meets `lemma101Spec` when the entries it calls meet
  their specs.
* `lemma101Mod`: the procedures of the program linked with the modules of the contracts, each
  renamed with a prefix of two letters.
* `lemma101_program`: **the program of Lemma 10.1** from the contracts. Its entry `"sp.main"` meets
  `lemma101Spec`, and its entry `"sb:bounds"` computes `σ` and `Q`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## The procedures of the program -/

/-- The procedures of the program of Lemma 10.1. They call the entries of the other modules by
name: `l131N` (Lemma 13.1), `l107N` and `constN` (Lemma 10.7 and `D(p)`), `mN` (`m` of Lemma 10.8),
`fillN` (Lemma 10.2), `cropN` (the restriction test of Lemma 10.4) and `pasteN` (the paste into a
cell). They also call the sizes (`surfSizesMod`), the mesh order (`surfBoundsMod`, `meshOrderMod`)
and the array procedures (`arrayMod`). -/
def surfProgMod (l131N l107N constN mN fillN cropN pasteN : String) : Module String :=
  ⟨[("sp.main", fun i => surfMain (i constN) (i "sb:meshAt") (i "surf.sigma") (i l131N)
      (i "surf.sizeFrom") (i "sp.start")),
    ("sp.start", fun i => surfStart (i "sp.open") (i "sp.stage")),
    ("sp.open", fun i => surfOpen (i "copySlice") (i "sp.restrict") (i "sp.write")),
    ("sp.write", fun i => openWrite (i "copySlice") (i "copy")),
    ("sp.range", fun _ => writeRange),
    ("sp.parts", fun i => copyParts (i "copySlice")),
    ("sp.restrict", fun i => restrictCyl (i "sp.range") (i "sp.parts")),
    ("sp.stage", fun i => surfStage (i "surf.sizeFrom") (i "surf.pow") (i mN) (i "sp.try")),
    ("sp.try", fun i => surfTry (i "sp.letter") (i "sp.go") (i "sp.cross")),
    ("sp.cross", fun i => surfCross (i "sp.letter") (i "sp.go") (i "sp.fill")),
    ("sp.go", fun i => surfGo (i "sp.hit") (i "sp.stage")),
    ("sp.ends", fun _ => writeEnds),
    ("sp.del", fun _ => writeDel),
    ("sp.letter", fun i => letterTest (i "copySlice") (i "sp.ends") (i "sp.del") (i "mo:letter")
      (i cropN)),
    ("sp.map", fun _ => mapThrough),
    ("sp.asm", fun i => stageAssemble (i "sp.map") (i "copy")),
    ("sp.tail", fun i => hitTail (i "sp.restrict") (i "sp.asm")),
    ("sp.hit", fun i => surfHit (i "sp.range") (i l107N) (i "sp.map") (i pasteN) (i "sp.tail")),
    ("sp.out", fun i => writeOut (i "copy")),
    ("sp.fill", fun i => surfFill (i "sp.restrict") (i fillN) (i "sp.map") (i pasteN)
      (i "sp.out"))]⟩

/-- The procedures of Lemma 10.1 do not use `rand`. -/
theorem surfProgMod_noRand (l131N l107N constN mN fillN cropN pasteN : String) :
    (surfProgMod l131N l107N constN mN fillN cropN pasteN).NoRand := by
  unfold surfProgMod; wram_no_rand

/-- **The program of Lemma 10.1 from the entries it calls.** In a program that places the
procedures of Lemma 10.1, the sizes, the bounds and the six modules of the mesh order, where the
named entries meet the specs of Lemma 13.1, of `D(p)` and of Lemma 10.7, of `m` of Lemma 10.8, of
Lemma 10.2, of the restriction test and of the paste, the entry `"sp.main"` meets `lemma101Spec`. -/
theorem surfProgMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    {l131N l107N constN hN mN fillN cropN pasteN : String} {F : SurfFns} {T_D : ℕ → ℕ}
    {c1 : ℕ × ℕ → ℕ} {T_m' : ℕ × ℕ → ℕ} {T_RM' : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ F.m p B)
    (hm_div : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ F.m p B)
    (hFB : F.FB = fillMainBud F.m T_m' T_RM' T_cyl T_init T_prep T_split T_paste)
    (hpl : (surfProgMod l131N l107N constN mN fillN cropN pasteN).Placed P idx)
    (hsz : (surfSizesMod mN).Placed P idx)
    (hb : (surfBoundsMod constN hN).Placed P idx)
    (hmo : ∀ M ∈ meshOrderMods, M.Placed P idx)
    (hC1 : Meets w P (idx l131N) (lemma131Spec w c1))
    (hD : Meets w P (idx constN) (bandConstSpec w F.D T_D))
    (h107 : Meets w P (idx l107N) (lemma107Spec w F.D F.c107))
    (hm : Meets w P (idx mN) (mEntrySpec w F.m F.T_m))
    (hfill : Meets w P (idx fillN) (fillMainSpec w F.m T_m' T_RM' T_cyl T_init T_prep T_split
      T_paste (bankedRootRep F.m)))
    (hcrop : Meets w P (idx cropN) (cropTestSpec w F.T_RM))
    (hpaste : Meets w P (idx pasteN) (cellPasteSpec w F.cPaste)) :
    Meets w P (idx "sp.main") (lemma101Spec w F T_D c1) := by
  have hOrder := meshOrderMod_meets (w := w) (hmo _ (by first | mem_step | simp [meshOrderMods]))
    (hmo _ (by first | mem_step | simp [meshOrderMods])) (hmo _ (by first | mem_step | simp [meshOrderMods]))
    (hmo _ (by first | mem_step | simp [meshOrderMods])) (hmo _ (by first | mem_step | simp [meshOrderMods]))
    (hmo _ (by first | mem_step | simp [meshOrderMods]))
  have hAt := meshOrderAt_meets (hb.get (n := "sb:meshAt")
    (b := fun i => meshOrderAt (i "mo:order")) (by first | mem_step | simp [surfBoundsMod])) hOrder
  obtain ⟨-, hsize, hsig⟩ := surfSizesMod_meets hm_ge hsz hm
  have hpow := surfPow_meets (w := w)
    (hsz.get (n := "surf.pow") (b := fun i => surfPow (i "surf.pow")) (by first | mem_step | simp [surfSizesMod]))
  have harr : arrayMod.Placed P idx := hmo _ (by first | mem_step | simp [meshOrderMods])
  have hmom : meshOrderMod.Placed P idx := hmo _ (by first | mem_step | simp [meshOrderMods])
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hslice := WordRAM.Std.copySlice_meets (w := w)
    (arrayMod_get harr (n := "copySlice") (by first | mem_step | simp [arrayMod]))
  have hup := writeUpPairs_meets (w := w)
    (hmom.get (n := "mo:up") (b := fun _ => writeUpPairs) (by first | mem_step | simp [meshOrderMod]))
  have hdown := writeDownPairs_meets (w := w)
    (hmom.get (n := "mo:down") (b := fun _ => writeDownPairs) (by first | mem_step | simp [meshOrderMod]))
  have hpairs := writeLetterPairs_meets (hmom.get (n := "mo:letter")
    (b := fun i => writeLetterPairs (i "mo:up") (i "mo:down")) (by first | mem_step | simp [meshOrderMod])) hup hdown
  have hrange := writeRange_meets (w := w)
    (hpl.get (n := "sp.range") (b := fun _ => writeRange) (by first | mem_step | simp [surfProgMod]))
  have hparts := copyParts_meets (hpl.get (n := "sp.parts")
    (b := fun i => copyParts (i "copySlice")) (by first | mem_step | simp [surfProgMod])) hslice
  have hrestr := restrictCyl_meets (hpl.get (n := "sp.restrict")
    (b := fun i => restrictCyl (i "sp.range") (i "sp.parts")) (by first | mem_step | simp [surfProgMod]))
    hrange hparts
  have hends := writeEnds_meets (w := w)
    (hpl.get (n := "sp.ends") (b := fun _ => writeEnds) (by first | mem_step | simp [surfProgMod]))
  have hdel := writeDel_meets (w := w)
    (hpl.get (n := "sp.del") (b := fun _ => writeDel) (by first | mem_step | simp [surfProgMod]))
  have hlet := letterTest_meets (hpl.get (n := "sp.letter")
    (b := fun i => letterTest (i "copySlice") (i "sp.ends") (i "sp.del") (i "mo:letter")
      (i cropN)) (by first | mem_step | simp [surfProgMod])) hslice hends hdel hpairs hcrop
  have hmap := mapThrough_meets (w := w)
    (hpl.get (n := "sp.map") (b := fun _ => mapThrough) (by first | mem_step | simp [surfProgMod]))
  have hasm := stageAssemble_meets (hpl.get (n := "sp.asm")
    (b := fun i => stageAssemble (i "sp.map") (i "copy")) (by first | mem_step | simp [surfProgMod])) hmap hcopy
  have htail := hitTail_meets (hpl.get (n := "sp.tail")
    (b := fun i => hitTail (i "sp.restrict") (i "sp.asm")) (by first | mem_step | simp [surfProgMod])) hrestr hasm
  have hhit := surfHit_meets (hpl.get (n := "sp.hit")
    (b := fun i => surfHit (i "sp.range") (i l107N) (i "sp.map") (i pasteN) (i "sp.tail"))
    (by first | mem_step | simp [surfProgMod])) hrange h107 hmap hpaste htail
  have hout := writeOut_meets (hpl.get (n := "sp.out")
    (b := fun i => writeOut (i "copy")) (by first | mem_step | simp [surfProgMod])) hcopy
  have hfillS := surfFill_meets (hpl.get (n := "sp.fill")
    (b := fun i => surfFill (i "sp.restrict") (i fillN) (i "sp.map") (i pasteN) (i "sp.out"))
    (by first | mem_step | simp [surfProgMod])) hrestr hfill hmap hpaste hout
  rw [← hFB] at hfillS
  have hstage := surfStage_meets hm_ge hm_div (hpl.get (n := "sp.stage")
    (b := fun i => surfStage (i "surf.sizeFrom") (i "surf.pow") (i mN) (i "sp.try"))
    (by first | mem_step | simp [surfProgMod])) (hpl.get (n := "sp.try")
    (b := fun i => surfTry (i "sp.letter") (i "sp.go") (i "sp.cross")) (by first | mem_step | simp [surfProgMod]))
    (hpl.get (n := "sp.cross")
    (b := fun i => surfCross (i "sp.letter") (i "sp.go") (i "sp.fill")) (by first | mem_step | simp [surfProgMod]))
    (hpl.get (n := "sp.go") (b := fun i => surfGo (i "sp.hit") (i "sp.stage"))
      (by first | mem_step | simp [surfProgMod])) hsize hpow hm hlet hhit hfillS
  have hwrite := openWrite_meets (hpl.get (n := "sp.write")
    (b := fun i => openWrite (i "copySlice") (i "copy")) (by first | mem_step | simp [surfProgMod])) hslice hcopy
  have hopen := surfOpen_meets (hpl.get (n := "sp.open")
    (b := fun i => surfOpen (i "copySlice") (i "sp.restrict") (i "sp.write"))
    (by first | mem_step | simp [surfProgMod])) hslice hrestr hwrite
  have hstart := surfStart_meets (hpl.get (n := "sp.start")
    (b := fun i => surfStart (i "sp.open") (i "sp.stage")) (by first | mem_step | simp [surfProgMod])) hopen hstage
  exact surfMain_meets (hpl.get (n := "sp.main")
    (b := fun i => surfMain (i constN) (i "sb:meshAt") (i "surf.sigma") (i l131N)
      (i "surf.sizeFrom") (i "sp.start")) (by first | mem_step | simp [surfProgMod])) hD hAt hsig hC1 hsize hstart

/-! ## The module of Lemma 10.1 -/

/-- The modules of Lemma 10.1 with fixed names: the procedures of the program, the sizes, the
bounds and the mesh order. The entries of the other modules are named with the prefixes of
`lemma101Mods`: `C.` for Lemma 13.1, `K.` for Lemma 10.7, `D.` for Lemma 10.8, `L.` for Lemma 10.2,
`R.` for the restriction test and `P.` for the paste. -/
def lemma101Base (l131E hE l107E constE mE pasteE : String) : List (Module String) :=
  [surfProgMod ("C." ++ l131E) ("K." ++ l107E) ("K." ++ constE) ("D." ++ mE) ("L." ++ "fill.main")
      ("R." ++ "crop.cropTest") ("P." ++ pasteE),
    surfSizesMod ("D." ++ mE), surfBoundsMod ("K." ++ constE) ("C." ++ hE)] ++ meshOrderMods

/-- The modules of Lemma 10.1: the modules with fixed names (`lemma101Base`), and the modules of
Lemma 13.1, Lemma 10.7, Lemma 10.8, Lemma 10.2, the restriction test and the paste, renamed with the
prefixes `C.`, `K.`, `D.`, `L.`, `R.` and `P.`. -/
def lemma101Mods (l131Mod k107Mod splitMod l102Mod l104Mod pasteMod : Module String)
    (l131E hE l107E constE mE pasteE : String) : List (Module String) :=
  lemma101Base l131E hE l107E constE mE pasteE ++
    [renameModule ("C." ++ ·) l131Mod, renameModule ("K." ++ ·) k107Mod,
      renameModule ("D." ++ ·) splitMod, renameModule ("L." ++ ·) l102Mod,
      renameModule ("R." ++ ·) l104Mod, renameModule ("P." ++ ·) pasteMod]

/-- The program of Lemma 10.1 as one module (`lemma101Mods`, linked). -/
def lemma101Mod (l131Mod k107Mod splitMod l102Mod l104Mod pasteMod : Module String)
    (l131E hE l107E constE mE pasteE : String) : Module String :=
  ⟨linkProcs (lemma101Mods l131Mod k107Mod splitMod l102Mod l104Mod pasteMod l131E hE l107E constE mE
    pasteE)⟩

/-- The names of `lemma101Base` do not depend on the names of the entries it calls. -/
theorem lemma101Base_names (l131E hE l107E constE mE pasteE : String) :
    (linkProcs (lemma101Base l131E hE l107E constE mE pasteE)).map Prod.fst =
      (linkProcs (lemma101Base "" "" "" "" "" "")).map Prod.fst := by
  simp only [lemma101Base, linkProcs, List.cons_append, List.flatMap_cons, List.map_append,
    surfProgMod, surfSizesMod, surfBoundsMod, List.map_cons, List.map_nil]

private theorem lemma101Base_nodup :
    ((linkProcs (lemma101Base "" "" "" "" "" "")).map Prod.fst).Nodup := by
  fast_names_nodup

private theorem lemma101Base_no_pref :
    ∀ s ∈ (linkProcs (lemma101Base "" "" "" "" "" "")).map Prod.fst,
      ∀ q ∈ (["C.", "K.", "D.", "L.", "R.", "P."] : List String), s.toList.take 2 ≠ q.toList := by
  have hall : ∀ s ∈ (linkProcs (lemma101Base "" "" "" "" "" "")).map Prod.fst,
      s.toList.take 2 ≠ "C.".toList ∧ s.toList.take 2 ≠ "K.".toList ∧
      s.toList.take 2 ≠ "D.".toList ∧ s.toList.take 2 ≠ "L.".toList ∧
      s.toList.take 2 ≠ "R.".toList ∧ s.toList.take 2 ≠ "P.".toList := by
    fast_names_avoids
  intro s hs q hq
  have h := hall s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

private theorem pref_inj (q : String) : Function.Injective (q ++ ·) := by
  intro a b h
  have hl : (q ++ a).toList = (q ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem take_pref {q : String} (hq : q.toList.length = 2) (a : String) :
    (q ++ a).toList.take 2 = q.toList := by
  rw [String.toList_append, List.take_append_of_le_length (by wr_omega),
    List.take_of_length_le (by wr_omega)]

private theorem take_map_pref {q r : String} (hr : r.toList.length = 2)
    (h : r.toList ≠ q.toList) (A : List String) :
    ∀ s ∈ A.map (r ++ ·), s.toList.take 2 ≠ q.toList := by
  intro s hs
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
  rw [take_pref hr]
  exact h

private theorem nodup_map_pref {q : String} (hq : q.toList.length = 2) {A R : List String}
    (hA : A.Nodup) (hR : R.Nodup) (hRq : ∀ s ∈ R, s.toList.take 2 ≠ q.toList) :
    (A.map (q ++ ·) ++ R).Nodup := by
  refine List.nodup_append.mpr ⟨hA.map (pref_inj q), hR, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact hRq y hy (by rw [← hxy]; exact take_pref hq a)

/-- The names of `lemma101Mod`: the fixed names, then the names of the six modules with their
prefixes. -/
theorem lemma101Mod_names (l131Mod k107Mod splitMod l102Mod l104Mod pasteMod : Module String)
    (l131E hE l107E constE mE pasteE : String) :
    (lemma101Mod l131Mod k107Mod splitMod l102Mod l104Mod pasteMod l131E hE l107E constE mE
      pasteE).names =
      (linkProcs (lemma101Base "" "" "" "" "" "")).map Prod.fst ++
        (l131Mod.names.map ("C." ++ ·) ++ (k107Mod.names.map ("K." ++ ·) ++
        (splitMod.names.map ("D." ++ ·) ++ (l102Mod.names.map ("L." ++ ·) ++
        (l104Mod.names.map ("R." ++ ·) ++ pasteMod.names.map ("P." ++ ·)))))) := by
  rw [← lemma101Base_names l131E hE l107E constE mE pasteE]
  simp only [lemma101Mod, lemma101Mods, Module.names, linkProcs, List.flatMap_append,
    List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, renameModule,
    List.map_map]
  rfl

/-- The names of `lemma101Mod` are distinct when the names of the six modules are. -/
theorem lemma101Mod_names_nodup {l131Mod k107Mod splitMod l102Mod l104Mod pasteMod : Module String}
    (h1 : l131Mod.names.Nodup) (h2 : k107Mod.names.Nodup) (h3 : splitMod.names.Nodup)
    (h4 : l102Mod.names.Nodup) (h5 : l104Mod.names.Nodup) (h6 : pasteMod.names.Nodup)
    (l131E hE l107E constE mE pasteE : String) :
    (lemma101Mod l131Mod k107Mod splitMod l102Mod l104Mod pasteMod l131E hE l107E constE mE
      pasteE).names.Nodup := by
  rw [lemma101Mod_names]
  have hR := nodup_map_pref (q := "R.") (by decide) h5 (h6.map (pref_inj "P."))
    (take_map_pref (r := "P.") (q := "R.") (by decide) (by decide) _)
  have hL := nodup_map_pref (q := "L.") (by decide) h4 hR (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact take_map_pref (by decide) (by decide) _ s hs
    · exact take_map_pref (by decide) (by decide) _ s hs)
  have hD := nodup_map_pref (q := "D.") (by decide) h3 hL (by
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with hs | hs | hs
    all_goals exact take_map_pref (by decide) (by decide) _ s hs)
  have hK := nodup_map_pref (q := "K.") (by decide) h2 hD (by
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with hs | hs | hs | hs
    all_goals exact take_map_pref (by decide) (by decide) _ s hs)
  have hC := nodup_map_pref (q := "C.") (by decide) h1 hK (by
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with hs | hs | hs | hs | hs
    all_goals exact take_map_pref (by decide) (by decide) _ s hs)
  refine List.nodup_append.mpr ⟨lemma101Base_nodup, hC, fun x hx y hy hxy => ?_⟩
  have hb := lemma101Base_no_pref x hx
  simp only [List.mem_append, List.mem_map] at hy
  rcases hy with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ |
    ⟨a, _, rfl⟩
  · exact hb "C." (by simp) (by rw [hxy]; exact take_pref (by decide) a)
  · exact hb "K." (by simp) (by rw [hxy]; exact take_pref (by decide) a)
  · exact hb "D." (by simp) (by rw [hxy]; exact take_pref (by decide) a)
  · exact hb "L." (by simp) (by rw [hxy]; exact take_pref (by decide) a)
  · exact hb "R." (by simp) (by rw [hxy]; exact take_pref (by decide) a)
  · exact hb "P." (by simp) (by rw [hxy]; exact take_pref (by decide) a)

/-- `lemma101Mod` does not use `rand` when the six modules do not. -/
theorem lemma101Mod_noRand {l131Mod k107Mod splitMod l102Mod l104Mod pasteMod : Module String}
    (h1 : l131Mod.NoRand) (h2 : k107Mod.NoRand) (h3 : splitMod.NoRand) (h4 : l102Mod.NoRand)
    (h5 : l104Mod.NoRand) (h6 : pasteMod.NoRand) (l131E hE l107E constE mE pasteE : String) :
    (lemma101Mod l131Mod k107Mod splitMod l102Mod l104Mod pasteMod l131E hE l107E constE mE
      pasteE).NoRand := by
  intro q hq i
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  unfold lemma101Mods lemma101Base at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact surfProgMod_noRand _ _ _ _ _ _ _ q hqm i
      · exact surfSizesMod_noRand _ q hqm i
      · exact surfBoundsMod_noRand _ _ q hqm i
    · exact meshOrderBundle_noRand q (List.mem_flatMap.mpr ⟨m, hm, hqm⟩) i
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact renameModule_noRand _ h1 q hqm i
    · exact renameModule_noRand _ h2 q hqm i
    · exact renameModule_noRand _ h3 q hqm i
    · exact renameModule_noRand _ h4 q hqm i
    · exact renameModule_noRand _ h5 q hqm i
    · exact renameModule_noRand _ h6 q hqm i

/-- **The program of Lemma 10.1** (`lem:r5g-local`), from the programs of
Lemma 13.1 (`Lemma131Contract`), Lemma 10.7 (`Lemma107Contract`), Lemma 10.8 (`DiskSplitContract`),
Lemma 8.1 (`CylinderContract`), Lemma 14.1 (`RootedMinorContract`) and the paste into a cell
(`CellPasteContract`). There are functions `F` with `F.m = hSplitH.m` and `F.D = h107.D`, and one
deterministic module, whose entry `"sp.main"` meets `lemma101Spec` (time and memory `surfMainBud`)
and whose entry `"sb:bounds"` writes `σ` and the wall height `Q` of Lemma 10.1 (time and memory
`boundsCost`). The costs of the entries it calls are computable (`c1`, `T_Q`, `T_D`, `F.T_m`,
`F.c107`) or almost linear (`F.FB`, the time of the restriction test). -/
theorem lemma101_program (hC1 : Lemma131Contract) (h107 : Lemma107Hyp) (h107c : Lemma107Contract h107)
    (hSplitH : DiskSplitHyp) (hSplit : DiskSplitContract hSplitH) (hCyl : CylinderContract)
    (hRM : RootedMinorContract) (hPaste : CellPasteContract) :
    ∃ (F : SurfFns) (T_D : ℕ → ℕ) (c1 T_Q : ℕ × ℕ → ℕ) (mod : Module String),
      F.m = hSplitH.m ∧ F.D = h107.D ∧ Computable c1 ∧ Computable T_Q ∧ Computable T_D ∧
      Computable F.T_m ∧ Computable F.c107 ∧ AlmostLinear F.FB ∧
      AlmostLinear (lemma104Budget F.T_RM) ∧
      mod.NoRand ∧ mod.names.Nodup ∧ "sp.main" ∈ mod.names ∧ "sb:bounds" ∈ mod.names ∧
      ∀ (w : ℕ) (P : Program) (idx : String → ℕ), 6 < 2 ^ w → mod.Placed P idx →
        Meets w P (idx "sp.main") (lemma101Spec w F T_D c1) ∧
        Meets w P (idx "sb:bounds") (surfBoundsSpec w (boundSigma F.m F.D) (boundHeight F.m F.D)
          (fun code _ => boundsCost F.m F.T_m F.D T_D T_Q code)) := by
  obtain ⟨T_m', T_RM', T_cyl, T_init, T_prep, T_split, T_paste, _, l102Mod, _, hFBal, _, _,
    hl102nr, hl102nd, _, hl102m⟩ := lemma102_contract hRM hCyl hSplitH hSplit
  obtain ⟨T_RM, _, l104Mod, h104al, _, _, hl104nr, hl104nd, _, _, _, hl104m⟩ := lemma104_contract hRM
  obtain ⟨c1, T_Q, hc1c, hTQc, l131Mod, l131E, hE, hc1nr, hc1nd, _, _, hc1m⟩ := hC1
  obtain ⟨c107, T_D, hc107c, hTDc, k107Mod, l107E, constE, hk107nr, hk107nd, _, _, hk107m⟩ := h107c
  obtain ⟨T_m, _, _, _, _, _, _, hTmc, _, _, _, _, splitMod, mE, _, _, _, _, hspnr, hspnd, _, _,
    _, _, _, hspm⟩ := hSplit
  obtain ⟨cP, pasteMod, pasteE, hpnr, hpnd, _, hpm⟩ := hPaste
  refine ⟨⟨hSplitH.m, h107.D, T_m, T_RM,
    fillMainBud hSplitH.m T_m' T_RM' T_cyl T_init T_prep T_split T_paste, c107, cP⟩, T_D, c1, T_Q,
    lemma101Mod l131Mod k107Mod splitMod l102Mod l104Mod pasteMod l131E hE l107E constE mE pasteE, rfl,
    rfl, hc1c, hTQc, hTDc, hTmc, hc107c, hFBal, h104al,
    lemma101Mod_noRand hc1nr hk107nr hspnr hl102nr hl104nr hpnr _ _ _ _ _ _,
    lemma101Mod_names_nodup hc1nd hk107nd hspnd hl102nd hl104nd hpnd _ _ _ _ _ _,
    by rw [lemma101Mod_names]; exact List.mem_append_left _ (by decide),
    by rw [lemma101Mod_names]; exact List.mem_append_left _ (by decide), ?_⟩
  intro w P idx hw hpl
  have hsub : ∀ m ∈ lemma101Mods l131Mod k107Mod splitMod l102Mod l104Mod pasteMod l131E hE l107E constE
      mE pasteE, m.Placed P idx :=
    fun m hm n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have hbase : ∀ m ∈ lemma101Base l131E hE l107E constE mE pasteE, m.Placed P idx :=
    fun m hm => hsub m (List.mem_append_left _ hm)
  have hC1m := hc1m w P (idx ∘ ("C." ++ ·))
    (placed_of_renameModule (hsub _ (by first | mem_step | simp [lemma101Mods])))
  have h107m := hk107m w P (idx ∘ ("K." ++ ·))
    (placed_of_renameModule (hsub _ (by first | mem_step | simp [lemma101Mods])))
  have hmm := (hspm w P (idx ∘ ("D." ++ ·)) hw
    (placed_of_renameModule (hsub _ (by first | mem_step | simp [lemma101Mods])))).1
  have hfill := hl102m w P (idx ∘ ("L." ++ ·)) hw
    (placed_of_renameModule (hsub _ (by first | mem_step | simp [lemma101Mods])))
  have hcrop := (hl104m w P (idx ∘ ("R." ++ ·)) hw
    (placed_of_renameModule (hsub _ (by first | mem_step | simp [lemma101Mods])))).2.1
  have hpaste := hpm w P (idx ∘ ("P." ++ ·))
    (placed_of_renameModule (hsub _ (by first | mem_step | simp [lemma101Mods])))
  have hsz : (surfSizesMod ("D." ++ mE)).Placed P idx := hbase _ (by simp [lemma101Base])
  have hb : (surfBoundsMod ("K." ++ constE) ("C." ++ hE)).Placed P idx :=
    hbase _ (by simp [lemma101Base])
  have hmo : ∀ M ∈ meshOrderMods, M.Placed P idx :=
    fun M hM => hbase M (List.mem_append_right _ hM)
  refine ⟨surfProgMod_meets hSplitH.hm_ge hSplitH.hm_div32 rfl (hbase _ (by simp [lemma101Base]))
    hsz hb hmo hC1m.1 h107m.2 h107m.1 hmm hfill hcrop hpaste, ?_⟩
  exact surfBoundsMod_meets hSplitH.hm_ge hb hsz hmo hmm h107m.2 hC1m.2

end MinorDecomp
