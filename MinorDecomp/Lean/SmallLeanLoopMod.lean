module

public import MinorDecomp.Lean.SmallLeanLoop
public import MinorDecomp.Lean.SmallLeanMod
public import MinorDecomp.Lean.SmallLeanRfMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Lemma 15.13

The module `slLeanMod` holds the three procedures of the loop of Korhonen's Lemma 15.13
(`lem:leanalgsmall`): the turn between two searches (`slRefine`), one round
(`slStep`) and the loop (`slLean`). `slLeanMod_meets` is the module theorem: in every program that
also places the modules of Lemma 15.22 (`slMod` with the modules it needs) and of the refinement
step (`rfMod`), `slLean` meets `slLeanSpec` with the cost `slLeanCost`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The procedures of the loop of Lemma 15.13. -/
def slLeanMod : WordRAM.Module String :=
  ⟨[("slRefine", fun idx => slRefine (idx "fill") (idx "copy") (idx "slCompl") (idx "slOr")
      (idx "rfStep")),
    ("slStep", fun idx => slStep (idx "slFind") (idx "slRefine")),
    ("slLean", fun idx => slLean (idx "slStep") (idx "fill"))]⟩

theorem slLeanMod_noRand : slLeanMod.NoRand := by
  unfold slLeanMod
  wram_no_rand

/-- **Korhonen, Lemma 15.13**, in every program that places `slLeanMod` with `slMod` (and the
modules that `slMod_meets` needs) and `rfMod`. -/
theorem slLeanMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hws : wsFindMod.Placed p idx) (hal : alCutMod.Placed p idx) (hlp : lpMod.Placed p idx)
    (hwc : Flow.wcMod.Placed p idx) (hsl : slMod.Placed p idx) (hrf : rfMod.Placed p idx)
    (hp : slLeanMod.Placed p idx) :
    Meets w p (idx "slLean") ((slLeanSpec w).withCost fun x _ =>
      slLeanCost x.G.n x.G.m x.s x.k) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hor := slOr_meets (w := w) (hsl.get (n := "slOr") (b := fun _ => slOr) (by first | mem_step | simp [slMod]))
  have hcm := slCompl_meets (w := w)
    (hsl.get (n := "slCompl") (b := fun _ => slCompl) (by first | mem_step | simp [slMod]))
  have hfd := slMod_meets hw harr hstk hinc hfl hws hal hlp hwc hsl
  have hst := rfMod_meets (w := w) hrf
  have hre := slRefine_meets
    (hp.get (n := "slRefine") (b := fun idx => slRefine (idx "fill") (idx "copy") (idx "slCompl")
      (idx "slOr") (idx "rfStep")) (by first | mem_step | simp [slLeanMod])) hfill hcopy hcm hor hst
  have hsp := slStep_meets
    (hp.get (n := "slStep") (b := fun idx => slStep (idx "slFind") (idx "slRefine"))
      (by first | mem_step | simp [slLeanMod])) hfd hre
  exact slLean_meets
    (hp.get (n := "slLean") (b := fun idx => slLean (idx "slStep") (idx "fill"))
      (by first | mem_step | simp [slLeanMod])) hsp hfill

end MinorDecomp
