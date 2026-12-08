module

public import MinorDecomp.Nest.Lemma108SplitMod
public import MinorDecomp.Nest.Lemma108PasteEntry
public import MinorDecomp.Nest.Lemma108ProgPrep
public import MinorDecomp.Nest.Lemma108Discharge
public import MinorDecomp.Drivers.BandConst
public import MinorDecomp.Drivers.Contracts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The program of Lemma 10.8 from the split step

`diskSplitContract_of_contracts` gives the program of Lemma 10.8 (`DiskSplitContract`) from the
program of Lemma 10.7 for the planar kind (`Lemma107PlanarContract`). The split step is
`l108SplitMod_meets` (`Lemma108SplitMod.lean`). The module has four parts.

* `l108StaticMod`: the entries of `m`, of the root state, `prepEntry` and `pasteEntry`, with the
  procedures they call (`Lemma108Prog.lean`, `Lemma108ProgPrep.lean`, `Lemma108PasteEntry.lean`).
* `cellPasteMod`: the paste into a cell of Lemma 10.1, which `pasteEntry` calls twice.
* the module of the constant `D` (`exists_bandConst_of_computable`), with names that start with
  `bc:`. The entry of `m` calls it.
* the module of the split step (`l108SplitMod`), with names that start with `sp:`. It contains
  the module of Lemma 10.7 that `h107` gives.

`cellPasteMod_meetsW` proves the paste into a cell, so it is no hypothesis.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The entries of `m`, of the root state, `prepEntry` and `pasteEntry`, and the procedures they
call. The entry of `m` calls the procedure `dName`, which computes `D`. The copies and the map
copy are those of `cellPasteMod`. -/
def l108StaticMod (dName : String) : Module String :=
  ⟨[("l108:m", fun i => l108M (i dName)),
    ("l108:init", fun i => l108Init (i "l108:copyAug")),
    ("l108:copyAug", fun _ => copyAugWords),
    ("l108:prep", fun i => l108Prep (i "l108:socGraph") (i "l108:maskRays") (i "l108:endsDel")),
    ("l108:socGraph", fun i => l108SocGraph (i "l108:slice")),
    ("l108:maskRays", fun i => l108MaskRays (i "l108:slice")),
    ("l108:slice", fun i => l108Slice (i "pc:copy")),
    ("l108:endsDel", fun i => l108EndsDel (i "l108:writeEnds") (i "l108:writeDel")),
    ("l108:writeEnds", fun _ => writeEnds),
    ("l108:writeDel", fun _ => writeDel),
    ("l108:paste", fun i => l108PasteE (i "pc:paste") (i "l108:pz") (i "l108:conv") (i "pc:copy")),
    ("l108:pz", fun i => l108PZ (i "pc:copy") (i "pc:mapcopy")),
    ("l108:conv", fun i => l108Conv (i "pc:copy"))]⟩

/-- The module of the program of Lemma 10.8: `l108StaticMod`, `cellPasteMod`, the module `dMod` of
`D` with the prefix `bc:`, and the module `splitMod` of the split step with the prefix `sp:`. -/
def l108DiskSplitMod (dMod splitMod : Module String) (dEntry : String) : Module String :=
  ⟨linkProcs [l108StaticMod ("bc:" ++ dEntry), cellPasteMod, renameModule ("bc:" ++ ·) dMod,
    renameModule ("sp:" ++ ·) splitMod]⟩

section Names

private theorem l108_prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

/-- The names of the fixed part. -/
def l108FixedNames : List String :=
  ["l108:m", "l108:init", "l108:copyAug", "l108:prep", "l108:socGraph", "l108:maskRays", "l108:slice",
    "l108:endsDel", "l108:writeEnds", "l108:writeDel", "l108:paste", "l108:pz", "l108:conv"] ++
    cellPasteMod.names

private theorem l108FixedNames_nodup : l108FixedNames.Nodup := by
  fast_names_nodup

private theorem l108FixedNames_head :
    ∀ y ∈ l108FixedNames, y.toList.head? = some 'l' ∨ y.toList.head? = some 'p' := by
  fast_names_head_in2

theorem l108DiskSplitMod_names (dMod splitMod : Module String) (dEntry : String) :
    (l108DiskSplitMod dMod splitMod dEntry).names =
      l108FixedNames ++ (dMod.names.map ("bc:" ++ ·) ++ splitMod.names.map ("sp:" ++ ·)) := by
  simp only [l108DiskSplitMod, l108FixedNames, Module.names, linkProcs, renameModule,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_map,
    List.append_assoc, l108StaticMod]
  rfl

theorem l108DiskSplitMod_names_nodup {dMod splitMod : Module String} (dEntry : String)
    (hd : dMod.names.Nodup) (hs : splitMod.names.Nodup) :
    (l108DiskSplitMod dMod splitMod dEntry).names.Nodup := by
  rw [l108DiskSplitMod_names]
  have h1 := hd.map (l108_prefix_injective "bc:")
  have h2 := hs.map (l108_prefix_injective "sp:")
  refine List.nodup_append.mpr ⟨l108FixedNames_nodup,
    List.nodup_append.mpr ⟨h1, h2, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    have := congrArg (fun s : String => s.toList.head?) hxy
    simp [String.toList_append] at this
  · intro x hx y hy hxy
    have hxh := l108FixedNames_head x hx
    rw [hxy] at hxh
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      simp [String.toList_append] at hxh
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      simp [String.toList_append] at hxh

end Names

theorem l108StaticMod_noRand (dName : String) : (l108StaticMod dName).NoRand := by
  unfold l108StaticMod; wram_no_rand

theorem l108DiskSplitMod_noRand {dMod splitMod : Module String} (dEntry : String)
    (hd : dMod.NoRand) (hs : splitMod.NoRand) : (l108DiskSplitMod dMod splitMod dEntry).NoRand := by
  intro q hq idx
  simp only [l108DiskSplitMod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hq
  rcases hq with h | h | h | h
  · exact l108StaticMod_noRand _ q h idx
  · exact cellPasteMod_noRand q h idx
  · exact renameModule_noRand _ hd q h idx
  · exact renameModule_noRand _ hs q h idx

/-- A part of the module is placed when the module is. -/
theorem l108DiskSplitMod_placed {dMod splitMod : Module String} {dEntry : String} {p : Program}
    {idx : String → ℕ} (hpl : (l108DiskSplitMod dMod splitMod dEntry).Placed p idx)
    {m : Module String} (hm : m ∈ [l108StaticMod ("bc:" ++ dEntry), cellPasteMod,
      renameModule ("bc:" ++ ·) dMod, renameModule ("sp:" ++ ·) splitMod]) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-- **The program of Lemma 10.8 from the program of Lemma 10.7.** The constant of Lemma 10.8 is
`m = lemma108M D` for the constant `D` of `hP`. The entries are `"l108:m"`, `"l108:init"`,
`"l108:prep"`, `"sp:s:split"` (the split step of `l108SplitMod`, as in `l108SplitMod_meets`)
and `"l108:paste"`. The time of the split is `l108TSplit c` for the cost `c` of `h107`. The paste
into a cell of Lemma 10.1 is proved (`cellPasteMod_meetsW`). -/
theorem diskSplitContract_of_contracts (hP : Lemma107KindHyp .planar)
    (h107 : Lemma107PlanarContract hP) :
    DiskSplitContract (diskSplitHyp_of_lemma107 hP) := by
  obtain ⟨c, T_D107, hc, -, m107, pic, ch, ce, hnr107, hnd107, -, -, -, h107m⟩ := h107
  have hsmem : "s:split" ∈ (l108SplitMod m107 pic ch).names := by
    rw [l108SplitMod_names]
    exact List.mem_append_left _ (by rw [l108SplitOwnMod_names]; decide)
  obtain ⟨T_D, hTD, dmod, dEntry, hdnr, hdnd, hdmem, hdmeets⟩ :=
    exists_bandConst_of_computable hP.D_comp
  refine ⟨lemma108Tm hP.D T_D, lemma108Tinit, lemma108Tprep, l108TSplit c, lemma108Tpaste, l108State,
    l108GlueRep, lemma108Tm_computable hP.D_comp hTD, lemma108Tinit_linear, lemma108Tprep_linear,
    l108TSplit_linear hc, lemma108Tpaste_linear, l108DiskSplitMod dmod (l108SplitMod m107 pic ch) dEntry,
    "l108:m", "l108:init", "l108:prep", "sp:s:split", "l108:paste",
    l108DiskSplitMod_noRand dEntry hdnr (l108SplitMod_noRand pic ch hnr107),
    l108DiskSplitMod_names_nodup dEntry hdnd (l108SplitMod_names_nodup pic ch hnd107),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l108DiskSplitMod_names]; simp [l108FixedNames]
  · rw [l108DiskSplitMod_names]; simp [l108FixedNames]
  · rw [l108DiskSplitMod_names]; simp [l108FixedNames]
  · rw [l108DiskSplitMod_names]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hsmem))
  · rw [l108DiskSplitMod_names]; simp [l108FixedNames]
  intro w p idx hw hpl
  have hst := l108DiskSplitMod_placed hpl (m := l108StaticMod ("bc:" ++ dEntry)) (by simp)
  have hpc := l108DiskSplitMod_placed hpl (m := cellPasteMod) (by simp)
  have hbc := placed_of_renameModule
    (l108DiskSplitMod_placed hpl (m := renameModule ("bc:" ++ ·) dmod) (by simp))
  have hsp := placed_of_renameModule
    (l108DiskSplitMod_placed hpl (m := renameModule ("sp:" ++ ·) (l108SplitMod m107 pic ch))
      (by simp))
  have hcopy := copySlice_meets (w := w)
    (hpc.get (n := "pc:copy") (b := fun _ => copySlice) (by first | mem_step | simp [cellPasteMod]))
  have hmapcopy := pcMapCopy_meets (w := w)
    (hpc.get (n := "pc:mapcopy") (b := fun _ => pcMapCopy) (by first | mem_step | simp [cellPasteMod]))
  have hslice := l108Slice_meets (hst.get (n := "l108:slice")
    (b := fun i => l108Slice (i "pc:copy")) (by first | mem_step | simp [l108StaticMod])) hcopy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact l108M_meets (hst.get (n := "l108:m") (b := fun i => l108M (i ("bc:" ++ dEntry)))
      (by first | mem_step | simp [l108StaticMod])) (hdmeets w p _ hbc)
  · exact l108Init_meets (hst.get (n := "l108:init") (b := fun i => l108Init (i "l108:copyAug"))
      (by first | mem_step | simp [l108StaticMod])) (copyAugWords_meets (by wr_omega)
        (hst.get (n := "l108:copyAug") (b := fun _ => copyAugWords) (by first | mem_step | simp [l108StaticMod])))
  · exact l108Prep_meets (hst.get (n := "l108:prep")
      (b := fun i => l108Prep (i "l108:socGraph") (i "l108:maskRays") (i "l108:endsDel"))
      (by first | mem_step | simp [l108StaticMod]))
      (l108SocGraph_meets (hst.get (n := "l108:socGraph") (b := fun i => l108SocGraph (i "l108:slice"))
        (by first | mem_step | simp [l108StaticMod])) hslice)
      (l108MaskRays_meets (hst.get (n := "l108:maskRays")
        (b := fun i => l108MaskRays (i "l108:slice")) (by first | mem_step | simp [l108StaticMod])) hslice)
      (l108EndsDel_meets (hst.get (n := "l108:endsDel")
        (b := fun i => l108EndsDel (i "l108:writeEnds") (i "l108:writeDel")) (by first | mem_step | simp [l108StaticMod]))
        (writeEnds_meets (hst.get (n := "l108:writeEnds") (b := fun _ => writeEnds)
          (by first | mem_step | simp [l108StaticMod])))
        (writeDel_meets (hst.get (n := "l108:writeDel") (b := fun _ => writeDel)
          (by first | mem_step | simp [l108StaticMod]))))
  · exact l108SplitMod_meets hw (fun p idx hpl => ⟨(h107m w p idx hpl).1, (h107m w p idx hpl).2.1⟩)
      hsp
  · exact l108PasteE_meets (hst.get (n := "l108:paste")
      (b := fun i => l108PasteE (i "pc:paste") (i "l108:pz") (i "l108:conv") (i "pc:copy"))
      (by first | mem_step | simp [l108StaticMod])) (cellPasteMod_meetsW hpc)
      (l108PZ_meets (hst.get (n := "l108:pz") (b := fun i => l108PZ (i "pc:copy") (i "pc:mapcopy"))
        (by first | mem_step | simp [l108StaticMod])) hcopy hmapcopy)
      (l108Conv_meets (hst.get (n := "l108:conv") (b := fun i => l108Conv (i "pc:copy"))
        (by first | mem_step | simp [l108StaticMod])) hcopy) hcopy

end

end MinorDecomp
