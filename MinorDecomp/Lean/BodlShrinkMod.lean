module

public import MinorDecomp.Lean.BodlShrink
public import MinorDecomp.Lean.BodlLiftMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Lemma 5.11

`shMod` holds the procedures of Lemma 5.11 (`lem:leantdreducetotalsize`): the test of
one bag (`shNecRow`), a bag without repeats (`shBag`), the numbering (`shRid`), the two writers
(`shBags`, `shEdges`) and the driver `shrink`. The driver loads the decomposition with `tdLoad`
and `tdBagArr` of `lfMod`.

`shMod_meets` is the module theorem: in every program that also places `lfMod`, `arrayMod`,
`Wram.incMod` and `centroidMod`, `shrink` meets Lemma 5.11 in time `O(‖D‖ + |V(G)|)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The procedures of Lemma 5.11. -/
def shMod : WordRAM.Module String :=
  ⟨[("shNecRow", fun _ => shNecRow),
    ("shBag", fun _ => shBag),
    ("shRid", fun idx => shRid (idx "shNecRow")),
    ("shBags", fun idx => shBags (idx "shBag")),
    ("shEdges", fun _ => shEdges),
    ("shrink", fun idx => shrink (idx "tdLoad") (idx "tdBagArr") (idx "shRid") (idx "shBags")
      (idx "shEdges"))]⟩

theorem shMod_noRand : shMod.NoRand := by
  unfold shMod
  wram_no_rand

/-- **Korhonen, Lemma 5.11**, in every program that places `shMod` with `lfMod`, `arrayMod`,
`Wram.incMod` and `centroidMod`. -/
theorem shMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hinc : Wram.incMod.Placed p idx)
    (hcen : centroidMod.Placed p idx) (hlf : lfMod.Placed p idx) (hp : shMod.Placed p idx) :
    Meets w p (idx "shrink") ((shrinkSpec w).withCost fun x _ => shrinkCost x.D x.G.n) := by
  obtain ⟨hba, htdl⟩ := lfMod_load_meets hw harr hinc hcen hlf
  have hrow := shNecRow_meets (w := w)
    (hp.get (n := "shNecRow") (b := fun _ => shNecRow) (by first | mem_step | simp [shMod]))
  have hbag := shBag_meets (w := w)
    (hp.get (n := "shBag") (b := fun _ => shBag) (by first | mem_step | simp [shMod]))
  have hrid := shRid_meets
    (hp.get (n := "shRid") (b := fun idx => shRid (idx "shNecRow")) (by first | mem_step | simp [shMod])) hrow
  have hbags := shBags_meets
    (hp.get (n := "shBags") (b := fun idx => shBags (idx "shBag")) (by first | mem_step | simp [shMod])) hbag
  have hed := shEdges_meets (w := w)
    (hp.get (n := "shEdges") (b := fun _ => shEdges) (by first | mem_step | simp [shMod]))
  exact shrink_meets
    (hp.get (n := "shrink")
      (b := fun idx => shrink (idx "tdLoad") (idx "tdBagArr") (idx "shRid") (idx "shBags")
        (idx "shEdges"))
      (by first | mem_step | simp [shMod])) htdl hba hrid hbags hed

end MinorDecomp
