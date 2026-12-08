module

public import MinorDecomp.Lean.BodlMatchTop
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Lemma 5.8

`mosMod` holds the procedures of Lemma 5.8 (`lem:matchorsimpl`): the greedy matching
(`mmGreedy`), the graph `G★` (`gsCol`, `gsRow`, `gsTris`, `gsOldE`, `gsBuild`), the marking pass
(`mkSetP`, `mkIncs`, `mkRowP`, `mkPass`), the output (`mosOut`), the second case (`mosStar`) and
the driver `mos`. The sparsifier is `niSparsifier` of `niSparsifierMod` (Lemma 3.7).

`mosMod_meets` is the module theorem: in every program that also places `niSparsifierMod`,
`wramGraphMod` and `arrayMod`, `mos` meets Lemma 5.8 with the cost `mosCost`, which is
`O(k |E(G)| + |V(G)|)` by `length_gsTri_le`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The procedures of Lemma 5.8. -/
def mosMod : WordRAM.Module String :=
  ⟨[("mmGreedy", fun _ => mmGreedy),
    ("gsCol", fun _ => gsCol),
    ("gsRow", fun idx => gsRow (idx "gsCol")),
    ("gsTris", fun idx => gsTris (idx "gsRow")),
    ("gsOldE", fun _ => gsOldE),
    ("gsBuild", fun idx => gsBuild (idx "gsTris") (idx "gsOldE")),
    ("mkSetP", fun _ => mkSetP),
    ("mkIncs", fun _ => mkIncs),
    ("mkRowP", fun idx => mkRowP (idx "mkSetP") (idx "mkIncs")),
    ("mkPass", fun idx => mkPass (idx "mkRowP")),
    ("mosOut", fun _ => mosOut),
    ("mosStar", fun idx => mosStar (idx "gsBuild") (idx "incBuild") (idx "niSparsifier")
      (idx "mkPass") (idx "mosOut")),
    ("mos", fun idx => mos (idx "incBuild") (idx "mmGreedy") (idx "mosStar"))]⟩

theorem mosMod_noRand : mosMod.NoRand := by
  unfold mosMod
  wram_no_rand

/-- **Korhonen, Lemma 5.8**, in every program that places `mosMod` with `niSparsifierMod`,
`wramGraphMod` and `arrayMod`. -/
theorem mosMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hsp : niSparsifierMod.Placed p idx) (hg : wramGraphMod.Placed p idx)
    (ha : arrayMod.Placed p idx) (hp : mosMod.Placed p idx) :
    Meets w p (idx "mos") ((mosSpec w).withCost fun x _ => mosCost x.1 x.2) := by
  have hincP := wramGraphMod_placed_inc hg
  have hshP := wramGraphMod_placed_simpleShadow hg
  have hc := hincP.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])
  have hpre := arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod])
  have hfill := hincP.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])
  have hincB := hincP.get (n := "incBuild")
    (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
    (by first | mem_step | simp [incMod])
  have hinc := incBuild_meets hw hincB (incCount_meets hw hc) (prefixSums_meets hpre)
    (incFill_meets hw hfill)
  have hscS := hshP.get (n := "shadowScan") (b := fun _ => shadowScan) (by first | mem_step | simp [simpleShadowMod])
  have hshB := hshP.get (n := "simpleShadow")
    (b := fun idx => simpleShadow (idx "shadowScan")) (by first | mem_step | simp [simpleShadowMod])
  have hinit := hsp.get (n := "niInit") (b := fun _ => niInit) (by first | mem_step | simp [niSparsifierMod])
  have hmove := hsp.get (n := "niMoveBucket") (b := fun _ => niMoveBucket)
    (by first | mem_step | simp [niSparsifierMod])
  have hscan := hsp.get (n := "niScan") (b := fun idx => niScan (idx "niMoveBucket"))
    (by first | mem_step | simp [niSparsifierMod])
  have hmain := hsp.get (n := "niMain") (b := fun idx => niMain (idx "niInit") (idx "niScan"))
    (by first | mem_step | simp [niSparsifierMod])
  have htop := hsp.get (n := "niSparsifier")
    (b := fun idx => niSparsifier (idx "incBuild") (idx "simpleShadow") (idx "niMain"))
    (by first | mem_step | simp [niSparsifierMod])
  have hspar := niSparsifier_meets hw htop hinc (simpleShadow_meets hw hshB (shadowScan_meets hw hscS))
    (niMain_meets hw hmain (niInit_meets hw hinit) (niScan_meets hw hscan (niMoveBucket_meets hw hmove)))
  have hmm := mmGreedy_meets (w := w) (hp.get (n := "mmGreedy") (b := fun _ => mmGreedy)
    (by first | mem_step | simp [mosMod]))
  have hcol := gsCol_meets (w := w) (hp.get (n := "gsCol") (b := fun _ => gsCol) (by first | mem_step | simp [mosMod]))
  have hrow := gsRow_meets (hp.get (n := "gsRow") (b := fun idx => gsRow (idx "gsCol"))
    (by first | mem_step | simp [mosMod])) hcol
  have htris := gsTris_meets (hp.get (n := "gsTris") (b := fun idx => gsTris (idx "gsRow"))
    (by first | mem_step | simp [mosMod])) hrow
  have hold := gsOldE_meets (w := w) (hp.get (n := "gsOldE") (b := fun _ => gsOldE)
    (by first | mem_step | simp [mosMod]))
  have hgsb := gsBuild_meets (hp.get (n := "gsBuild")
    (b := fun idx => gsBuild (idx "gsTris") (idx "gsOldE")) (by first | mem_step | simp [mosMod])) htris hold
  have hset := mkSetP_meets (w := w) (hp.get (n := "mkSetP") (b := fun _ => mkSetP)
    (by first | mem_step | simp [mosMod]))
  have hincs := mkIncs_meets (w := w) (hp.get (n := "mkIncs") (b := fun _ => mkIncs)
    (by first | mem_step | simp [mosMod]))
  have hmrow := mkRowP_meets (hp.get (n := "mkRowP")
    (b := fun idx => mkRowP (idx "mkSetP") (idx "mkIncs")) (by first | mem_step | simp [mosMod])) hset hincs
  have hpass := mkPass_meets (hp.get (n := "mkPass") (b := fun idx => mkPass (idx "mkRowP"))
    (by first | mem_step | simp [mosMod])) hmrow
  have hout := mosOut_meets (w := w) (hp.get (n := "mosOut") (b := fun _ => mosOut)
    (by first | mem_step | simp [mosMod]))
  have hstar := mosStar_meets (hp.get (n := "mosStar")
    (b := fun idx => mosStar (idx "gsBuild") (idx "incBuild") (idx "niSparsifier")
      (idx "mkPass") (idx "mosOut")) (by first | mem_step | simp [mosMod])) hgsb hinc hspar hpass hout
  exact mos_meets (hp.get (n := "mos")
    (b := fun idx => mos (idx "incBuild") (idx "mmGreedy") (idx "mosStar")) (by first | mem_step | simp [mosMod]))
    hinc hmm hstar

end MinorDecomp
