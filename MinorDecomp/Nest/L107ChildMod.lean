module

public import MinorDecomp.Nest.L107ChildMain
public import MinorDecomp.Nest.L107ChildCylWrap
public import MinorDecomp.Nest.Lemma108SepMask
public import WordRAM.Std.Array
public import WordRAM.Module
public import Mathlib.Computability.Partrec
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The module of the children step of Lemma 10.7 for the planar kind

`l107ChildMod` holds the entry `"l107ChildMain"` of the children step and every procedure that it
calls, except the core of the child cylinder: the entry calls the core by the name
`"l107ChildCylCore"`, and the module of the core is joined to this one later. The other names
start with `l107ch:`, so that they do not meet the names of the module of the core.

`l107ChildMod_meets` is the result: in every placement of the module in which the core meets its
spec `l107ChildCylCoreSpec`, the entry meets `planarChildrenSpec` with the constant
`l107ChildCostConst`, which is computable (`l107ChildCostConst_computable`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The module of the children step. The core of the child cylinder is called by the name
`"l107ChildCylCore"` and is not in the module. -/
def l107ChildMod : Module String :=
  ⟨[("l107ChildMain", fun i =>
      l107ChildMain (i "l107ch:open") (i "l107ch:free") (i "l107ch:pack")),
    ("l107ch:open", fun i =>
      l107ChildOpen (i "l107ch:masks") (i "l107ch:copySlice") (i "l107ch:cylWords")),
    ("l107ch:masks", fun i => l107ChildMasks (i "l107ch:partsOr3") (i "l107ch:markSlice")),
    ("l107ch:partsOr3", fun i => l108PartsOr3 (i "l107ch:or3")),
    ("l107ch:or3", fun _ => l108Or3),
    ("l107ch:markSlice", fun _ => l107MarkSlice),
    ("l107ch:cylWords", fun i => l107ChildCylWords (i "l107ChildCylCore")),
    ("l107ch:free", fun i => l107ChildFree (i "l107ch:masks") (i "l107ch:copySlice")
      (i "l107ch:holeV") (i "l107ch:holeE")),
    ("l107ch:holeV", fun i => l107BuildHoleV (i "l107ch:checkHole") (i "l107ch:fixupInv")),
    ("l107ch:holeE", fun i => l107BuildHoleE (i "l107ch:checkHole") (i "l107ch:fixupInv")),
    ("l107ch:checkHole", fun _ => l107CheckHole),
    ("l107ch:fixupInv", fun _ => l107FixupInv),
    ("l107ch:pack", fun i => l107ChildPack (i "l107ch:host") (i "l107ch:packA") (i "l107ch:packB")
      (i "l107ch:packHdr")),
    ("l107ch:host", fun i => l107ChildHost (i "l107ch:copySlice") (i "l107ch:hostFill")),
    ("l107ch:hostFill", fun i => l107ChildHostFillWords (i "l107ch:copy") (i "l107ch:holeMap")
      (i "l107ch:emitMap") (i "l107ch:emitCell")),
    ("l107ch:holeMap", fun _ => l107HostBuildHoleMap),
    ("l107ch:emitMap", fun i => l107HostEmitMapAndHdr (i "l107ch:copy")),
    ("l107ch:emitCell", fun i => l107HostEmitOneCell (i "l107ch:copy")),
    ("l107ch:packA", fun i => l107ChildPackA (i "l107ch:copySlice")),
    ("l107ch:packB", fun i => l107ChildPackB (i "l107ch:copySlice")),
    ("l107ch:packHdr", fun _ => l107ChildPackHdr),
    ("l107ch:copySlice", fun _ => copySlice),
    ("l107ch:copy", fun _ => copy)]⟩

end

public section

/-- The constant of the children step is computable. -/
theorem l107ChildCostConst_computable : Computable l107ChildCostConst :=
  (Primrec.nat_mul.comp (Primrec.const 1000000) (Primrec.succ.comp Primrec.snd)).to_comp

theorem l107ChildMod_noRand : l107ChildMod.NoRand := by
  unfold l107ChildMod; wram_no_rand

theorem l107ChildMod_names_nodup : l107ChildMod.names.Nodup := by
  fast_names_nodup

theorem l107ChildMod_mem : "l107ChildMain" ∈ l107ChildMod.names := by
  simp [l107ChildMod, Module.names]

/-- **The children step meets the children entry of `Lemma107PlanarContract`**: in every
placement of `l107ChildMod` in which the core of the child cylinder meets its spec, the entry
`"l107ChildMain"` meets `planarChildrenSpec` with the constant `l107ChildCostConst`. -/
theorem l107ChildMod_meets {D : ℕ → ℕ} :
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), l107ChildMod.Placed p idx →
      Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) →
      Meets w p (idx "l107ChildMain") (planarChildrenSpec w D l107ChildCostConst) := by
  intro w p idx hpl hcore
  have hcs := WordRAM.Std.copySlice_meets (w := w)
    (hpl.get (n := "l107ch:copySlice") (b := fun _ => copySlice) (by first | mem_step | simp [l107ChildMod]))
  have hcp := WordRAM.Std.copy_meets (w := w)
    (hpl.get (n := "l107ch:copy") (b := fun _ => copy) (by first | mem_step | simp [l107ChildMod]))
  have hor := l108Or3_meets (w := w)
    (hpl.get (n := "l107ch:or3") (b := fun _ => l108Or3) (by first | mem_step | simp [l107ChildMod]))
  have hpor := l108PartsOr3_meets (w := w)
    (hpl.get (n := "l107ch:partsOr3") (b := fun i => l108PartsOr3 (i "l107ch:or3"))
      (by first | mem_step | simp [l107ChildMod])) hor
  have hmk := l107MarkSlice_meets (w := w)
    (hpl.get (n := "l107ch:markSlice") (b := fun _ => l107MarkSlice) (by first | mem_step | simp [l107ChildMod]))
  have hmasks := l107ChildMasks_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:masks")
      (b := fun i => l107ChildMasks (i "l107ch:partsOr3") (i "l107ch:markSlice"))
      (by first | mem_step | simp [l107ChildMod])) hpor hmk
  have hwrap := l107ChildCylWords_meets (w := w)
    (hpl.get (n := "l107ch:cylWords") (b := fun i => l107ChildCylWords (i "l107ChildCylCore"))
      (by first | mem_step | simp [l107ChildMod])) hcore
  have hopen := l107ChildOpen_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:open")
      (b := fun i => l107ChildOpen (i "l107ch:masks") (i "l107ch:copySlice") (i "l107ch:cylWords"))
      (by first | mem_step | simp [l107ChildMod])) hmasks hcs hwrap
  have hchk := l107CheckHole_meets (w := w)
    (hpl.get (n := "l107ch:checkHole") (b := fun _ => l107CheckHole) (by first | mem_step | simp [l107ChildMod]))
  have hfix := l107FixupInv_meets (w := w)
    (hpl.get (n := "l107ch:fixupInv") (b := fun _ => l107FixupInv) (by first | mem_step | simp [l107ChildMod]))
  have hhv := l107BuildHoleV_meets (w := w)
    (hpl.get (n := "l107ch:holeV")
      (b := fun i => l107BuildHoleV (i "l107ch:checkHole") (i "l107ch:fixupInv"))
      (by first | mem_step | simp [l107ChildMod])) hchk hfix
  have hhe := l107BuildHoleE_meets (w := w)
    (hpl.get (n := "l107ch:holeE")
      (b := fun i => l107BuildHoleE (i "l107ch:checkHole") (i "l107ch:fixupInv"))
      (by first | mem_step | simp [l107ChildMod])) hchk hfix
  have hfree := l107ChildFree_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:free")
      (b := fun i => l107ChildFree (i "l107ch:masks") (i "l107ch:copySlice") (i "l107ch:holeV")
        (i "l107ch:holeE"))
      (by first | mem_step | simp [l107ChildMod])) hmasks hcs hhv hhe
  have hhm := l107HostBuildHoleMap_meets (w := w)
    (hpl.get (n := "l107ch:holeMap") (b := fun _ => l107HostBuildHoleMap) (by first | mem_step | simp [l107ChildMod]))
  have hem := l107HostEmitMapAndHdr_meets (w := w)
    (hpl.get (n := "l107ch:emitMap") (b := fun i => l107HostEmitMapAndHdr (i "l107ch:copy"))
      (by first | mem_step | simp [l107ChildMod])) hcp
  have hec := l107HostEmitOneCell_meets (w := w)
    (hpl.get (n := "l107ch:emitCell") (b := fun i => l107HostEmitOneCell (i "l107ch:copy"))
      (by first | mem_step | simp [l107ChildMod])) hcp
  have hfill := l107ChildHostFill_meets (w := w)
    (hpl.get (n := "l107ch:hostFill")
      (b := fun i => l107ChildHostFillWords (i "l107ch:copy") (i "l107ch:holeMap")
        (i "l107ch:emitMap") (i "l107ch:emitCell"))
      (by first | mem_step | simp [l107ChildMod])) hcp hhm hem hec
  have hhost := l107ChildHost_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:host")
      (b := fun i => l107ChildHost (i "l107ch:copySlice") (i "l107ch:hostFill"))
      (by first | mem_step | simp [l107ChildMod])) hcs hfill
  have hpa := l107ChildPackA_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:packA") (b := fun i => l107ChildPackA (i "l107ch:copySlice"))
      (by first | mem_step | simp [l107ChildMod])) hcs
  have hpb := l107ChildPackB_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:packB") (b := fun i => l107ChildPackB (i "l107ch:copySlice"))
      (by first | mem_step | simp [l107ChildMod])) hcs
  have hph := l107ChildPackHdr_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:packHdr") (b := fun _ => l107ChildPackHdr) (by first | mem_step | simp [l107ChildMod]))
  have hpack := l107ChildPack_meets (w := w) (D := D)
    (hpl.get (n := "l107ch:pack")
      (b := fun i => l107ChildPack (i "l107ch:host") (i "l107ch:packA") (i "l107ch:packB")
        (i "l107ch:packHdr"))
      (by first | mem_step | simp [l107ChildMod])) hhost hpa hpb hph
  exact l107ChildMain_meets
    (hpl.get (n := "l107ChildMain")
      (b := fun i => l107ChildMain (i "l107ch:open") (i "l107ch:free") (i "l107ch:pack"))
      (by first | mem_step | simp [l107ChildMod])) hopen hfree hpack

end

end MinorDecomp
