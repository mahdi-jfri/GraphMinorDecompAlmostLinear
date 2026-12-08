module

public import MinorDecomp.Lean.SmallLeanRfStep
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of the refinement step (Lemma 15.13)

The module `rfMod` holds the procedures of one refinement step of Korhonen's Lemma 15.13: the tests
of the bags of the pre-refinement (`rfPull`, `rfHalf`, `rfMem`), the marks of a bag (`rfRow`), the
kept nodes (`rfKeep`, `rfKeptAll`), the parent scan (`rfOnPath`, `rfAnc`, `rfDepth`, `rfParOf`), the
order of the nodes (`rfOrdLayer`, `rfOrd`), the new bags (`rfBags`), the new distance matrix
(`rfDistRow`, `rfDist`) and the step `rfStep`. It needs no other module. `rfMod_meets` is the module
theorem.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The procedures of one refinement step. -/
def rfMod : WordRAM.Module String :=
  ⟨[("rfPull", fun _ => rfPull),
    ("rfHalf", fun idx => rfHalf (idx "rfPull")),
    ("rfMem", fun idx => rfMem (idx "rfHalf")),
    ("rfRow", fun idx => rfRow (idx "rfMem")),
    ("rfKeep", fun idx => rfKeep (idx "rfMem")),
    ("rfKeptAll", fun idx => rfKeptAll (idx "rfKeep")),
    ("rfDepth", fun _ => rfDepth),
    ("rfOnPath", fun _ => rfOnPath),
    ("rfAnc", fun idx => rfAnc (idx "rfOnPath")),
    ("rfParOf", fun idx => rfParOf (idx "rfAnc") (idx "rfDepth")),
    ("rfOrdLayer", fun idx => rfOrdLayer (idx "rfDepth")),
    ("rfOrd", fun idx => rfOrd (idx "rfOrdLayer")),
    ("rfBags", fun idx => rfBags (idx "rfRow")),
    ("rfDistRow", fun _ => rfDistRow),
    ("rfDist", fun idx => rfDist (idx "rfParOf") (idx "rfDistRow")),
    ("rfStep", fun idx => rfStep (idx "rfKeptAll") (idx "rfOrd") (idx "rfBags") (idx "rfDist"))]⟩

theorem rfMod_noRand : rfMod.NoRand := by
  unfold rfMod
  wram_no_rand

/-- **One refinement step of Lemma 15.13**, in every program that places `rfMod`. -/
theorem rfMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : rfMod.Placed p idx) :
    Meets w p (idx "rfStep") ((rfStepSpec w).withCost fun x _ => rfStepCost x.G.n x.D.k) := by
  have hpl := rfPull_meets (w := w) (hp.get (n := "rfPull") (b := fun _ => rfPull) (by first | mem_step | simp [rfMod]))
  have hhf := rfHalf_meets
    (hp.get (n := "rfHalf") (b := fun idx => rfHalf (idx "rfPull")) (by first | mem_step | simp [rfMod])) hpl
  have hmm := rfMem_meets
    (hp.get (n := "rfMem") (b := fun idx => rfMem (idx "rfHalf")) (by first | mem_step | simp [rfMod])) hhf
  have hrw := rfRow_meets
    (hp.get (n := "rfRow") (b := fun idx => rfRow (idx "rfMem")) (by first | mem_step | simp [rfMod])) hmm
  have hkp := rfKeep_meets
    (hp.get (n := "rfKeep") (b := fun idx => rfKeep (idx "rfMem")) (by first | mem_step | simp [rfMod])) hmm
  have hka := rfKeptAll_meets
    (hp.get (n := "rfKeptAll") (b := fun idx => rfKeptAll (idx "rfKeep")) (by first | mem_step | simp [rfMod])) hkp
  have hdp := rfDepth_meets (w := w)
    (hp.get (n := "rfDepth") (b := fun _ => rfDepth) (by first | mem_step | simp [rfMod]))
  have hop := rfOnPath_meets (w := w)
    (hp.get (n := "rfOnPath") (b := fun _ => rfOnPath) (by first | mem_step | simp [rfMod]))
  have han := rfAnc_meets
    (hp.get (n := "rfAnc") (b := fun idx => rfAnc (idx "rfOnPath")) (by first | mem_step | simp [rfMod])) hop
  have hpo := rfParOf_meets
    (hp.get (n := "rfParOf") (b := fun idx => rfParOf (idx "rfAnc") (idx "rfDepth"))
      (by first | mem_step | simp [rfMod])) han hdp
  have hly := rfOrdLayer_meets
    (hp.get (n := "rfOrdLayer") (b := fun idx => rfOrdLayer (idx "rfDepth")) (by first | mem_step | simp [rfMod])) hdp
  have hro := rfOrd_meets
    (hp.get (n := "rfOrd") (b := fun idx => rfOrd (idx "rfOrdLayer")) (by first | mem_step | simp [rfMod])) hly
  have hbg := rfBags_meets
    (hp.get (n := "rfBags") (b := fun idx => rfBags (idx "rfRow")) (by first | mem_step | simp [rfMod])) hrw
  have hdr := rfDistRow_meets (w := w)
    (hp.get (n := "rfDistRow") (b := fun _ => rfDistRow) (by first | mem_step | simp [rfMod]))
  have hds := rfDist_meets
    (hp.get (n := "rfDist") (b := fun idx => rfDist (idx "rfParOf") (idx "rfDistRow"))
      (by first | mem_step | simp [rfMod])) hpo hdr
  exact rfStep_meets
    (hp.get (n := "rfStep")
      (b := fun idx => rfStep (idx "rfKeptAll") (idx "rfOrd") (idx "rfBags") (idx "rfDist"))
      (by first | mem_step | simp [rfMod])) hka hro hbg hds

end MinorDecomp
