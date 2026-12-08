module

public import MinorDecomp.Lean.UnbrLeanTop
public import MinorDecomp.Lean.SmallLeanLoopMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Main Lemma 4.9

`ml49Mod` holds the procedures of Main Lemma 4.9 (`lem:main4`; its proof follows Lemma 15.13): the
run of Lemma 15.13 on one graph with its output (`mlRun` and its
helpers), the leaves of the large case (`mlPrep`, `mlLeafG` with its helpers, `mlLeafRun`,
`mlLeaves`), the root bag (`mlRootOut`), the two cases (`mlBigCore`, `mlBig`, `mlSmall`), the
capped power (`mlCap`) and the driver `ml49`.

`ml49Mod_meets` is the module theorem: in every program that also places the modules of
Lemma 15.12 (`lpMod`) and Lemma 15.13 (`slLeanMod`) with the modules they need, `ml49` meets
`ml49Spec` with the cost `ml49Cost`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The procedures of Main Lemma 4.9. -/
def ml49Mod : WordRAM.Module String :=
  ⟨[("mlBagOut", fun _ => mlBagOut),
    ("mlBagsOut", fun idx => mlBagsOut (idx "mlBagOut")),
    ("mlEdgeRow", fun _ => mlEdgeRow),
    ("mlEdgesOut", fun idx => mlEdgesOut (idx "mlEdgeRow")),
    ("mlRootTest", fun _ => mlRootTest),
    ("mlRootOf", fun idx => mlRootOf (idx "mlRootTest")),
    ("mlRun", fun idx => mlRun (idx "incBuild") (idx "fill") (idx "slLean") (idx "mlBagsOut")
      (idx "mlEdgesOut") (idx "mlRootOf")),
    ("mlHas", fun _ => mlHas),
    ("mlTestP", fun idx => mlTestP (idx "mlHas")),
    ("mlLeafRow", fun idx => mlLeafRow (idx "mlTestP")),
    ("mlLeafG", fun idx => mlLeafG (idx "mlLeafRow")),
    ("mlPrep", fun _ => mlPrep),
    ("mlLeafRun", fun idx => mlLeafRun (idx "mlPrep") (idx "mlLeafG") (idx "mlRun") (idx "fill")),
    ("mlLeaves", fun idx => mlLeaves (idx "mlLeafRun")),
    ("mlRootOut", fun _ => mlRootOut),
    ("mlCap", fun _ => mlCap),
    ("mlBigCore", fun idx => mlBigCore (idx "lpMain") (idx "mlRootOut") (idx "mlLeaves")),
    ("mlBig", fun idx => mlBig (idx "incBuild") (idx "mlBigCore")),
    ("mlSmall", fun idx => mlSmall (idx "mlRun")),
    ("ml49", fun idx => ml49 (idx "mlCap") (idx "mlBig") (idx "mlSmall"))]⟩

theorem ml49Mod_noRand : ml49Mod.NoRand := by
  unfold ml49Mod
  wram_no_rand

/-- **Korhonen, Main Lemma 4.9**, in every program that places `ml49Mod` with `slLeanMod` (and the
modules that `slLeanMod_meets` needs). -/
theorem ml49Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hws : wsFindMod.Placed p idx) (hal : alCutMod.Placed p idx) (hlp : lpMod.Placed p idx)
    (hwc : Flow.wcMod.Placed p idx) (hsl : slMod.Placed p idx) (hrf : rfMod.Placed p idx)
    (hsll : slLeanMod.Placed p idx) (hp : ml49Mod.Placed p idx) :
    Meets w p (idx "ml49") ((ml49Spec w).withCost fun x _ =>
      ml49Cost x.G.n x.G.m x.s x.k) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hibd : Meets w p (idx "incBuild")
      ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m) :=
    incBuild_meets hw
      (hinc.get (n := "incBuild")
        (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
        (by first | mem_step | simp [Wram.incMod]))
      (incCount_meets hw (hinc.get (n := "incCount") (b := fun _ => incCount)
        (by first | mem_step | simp [Wram.incMod])))
      (prefixSums_meets (arrayMod_get harr (n := "prefixSums") (by first | mem_step | simp [arrayMod])))
      (incFill_meets hw (hinc.get (n := "incFill") (b := fun _ => incFill)
        (by first | mem_step | simp [Wram.incMod])))
  have hslean := slLeanMod_meets hw harr hstk hinc hfl hws hal hlp hwc hsl hrf hsll
  have hlpm := lpMod_meets hw harr hstk hinc hfl hws hal hlp
  have hbo1 := mlBagOut_meets (w := w)
    (hp.get (n := "mlBagOut") (b := fun _ => mlBagOut) (by first | mem_step | simp [ml49Mod]))
  have hbo := mlBagsOut_meets
    (hp.get (n := "mlBagsOut") (b := fun idx => mlBagsOut (idx "mlBagOut")) (by first | mem_step | simp [ml49Mod]))
    hbo1
  have her := mlEdgeRow_meets (w := w)
    (hp.get (n := "mlEdgeRow") (b := fun _ => mlEdgeRow) (by first | mem_step | simp [ml49Mod]))
  have heo := mlEdgesOut_meets
    (hp.get (n := "mlEdgesOut") (b := fun idx => mlEdgesOut (idx "mlEdgeRow"))
      (by first | mem_step | simp [ml49Mod])) her
  have hrt1 := mlRootTest_meets (w := w)
    (hp.get (n := "mlRootTest") (b := fun _ => mlRootTest) (by first | mem_step | simp [ml49Mod]))
  have hro := mlRootOf_meets
    (hp.get (n := "mlRootOf") (b := fun idx => mlRootOf (idx "mlRootTest")) (by first | mem_step | simp [ml49Mod]))
    hrt1
  have hrun := mlRun_meets
    (hp.get (n := "mlRun") (b := fun idx => mlRun (idx "incBuild") (idx "fill") (idx "slLean")
      (idx "mlBagsOut") (idx "mlEdgesOut") (idx "mlRootOf")) (by first | mem_step | simp [ml49Mod]))
    hibd hfill hslean hbo heo hro
  have hhas := mlHas_meets (w := w)
    (hp.get (n := "mlHas") (b := fun _ => mlHas) (by first | mem_step | simp [ml49Mod]))
  have htp := mlTestP_meets
    (hp.get (n := "mlTestP") (b := fun idx => mlTestP (idx "mlHas")) (by first | mem_step | simp [ml49Mod])) hhas
  have hrow := mlLeafRow_meets
    (hp.get (n := "mlLeafRow") (b := fun idx => mlLeafRow (idx "mlTestP")) (by first | mem_step | simp [ml49Mod]))
    htp
  have hlg := mlLeafG_meets
    (hp.get (n := "mlLeafG") (b := fun idx => mlLeafG (idx "mlLeafRow")) (by first | mem_step | simp [ml49Mod])) hrow
  have hpr := mlPrep_meets (w := w)
    (hp.get (n := "mlPrep") (b := fun _ => mlPrep) (by first | mem_step | simp [ml49Mod]))
  have hlr := mlLeafRun_meets
    (hp.get (n := "mlLeafRun") (b := fun idx => mlLeafRun (idx "mlPrep") (idx "mlLeafG")
      (idx "mlRun") (idx "fill")) (by first | mem_step | simp [ml49Mod])) hpr hlg hrun hfill
  have hlvs := mlLeaves_meets
    (hp.get (n := "mlLeaves") (b := fun idx => mlLeaves (idx "mlLeafRun")) (by first | mem_step | simp [ml49Mod])) hlr
  have hrto := mlRootOut_meets (w := w)
    (hp.get (n := "mlRootOut") (b := fun _ => mlRootOut) (by first | mem_step | simp [ml49Mod]))
  have hcap := mlCap_meets (w := w)
    (hp.get (n := "mlCap") (b := fun _ => mlCap) (by first | mem_step | simp [ml49Mod]))
  have hcore := mlBigCore_meets
    (hp.get (n := "mlBigCore") (b := fun idx => mlBigCore (idx "lpMain") (idx "mlRootOut")
      (idx "mlLeaves")) (by first | mem_step | simp [ml49Mod])) hlpm hrto hlvs
  have hbig := mlBig_meets
    (hp.get (n := "mlBig") (b := fun idx => mlBig (idx "incBuild") (idx "mlBigCore"))
      (by first | mem_step | simp [ml49Mod])) hibd hcore
  have hsmall := mlSmall_meets
    (hp.get (n := "mlSmall") (b := fun idx => mlSmall (idx "mlRun")) (by first | mem_step | simp [ml49Mod])) hrun
  exact ml49_meets
    (hp.get (n := "ml49") (b := fun idx => ml49 (idx "mlCap") (idx "mlBig") (idx "mlSmall"))
      (by first | mem_step | simp [ml49Mod])) hcap hbig hsmall

end MinorDecomp
