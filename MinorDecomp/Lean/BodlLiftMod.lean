module

public import MinorDecomp.Lean.BodlSmallLift
public import MinorDecomp.Lean.BodlBigLift
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Lemmas 5.4 and 5.5

`lfMod` holds the procedures of Lemmas 5.4 and 5.5 (`lem:bodlputbacksimplsmalldeg` and
`lem:bodlputbacksimplbigdeg`): the data structure of Lemma 3.16 (`cliqInitRow`, `cliqInit`,
`cliqQuery`), the loading of `D` and the queries (`tdBagArr`, `tdLoad`, `lfMapNb`, `lfQueries`,
`lfPrep`), the bags (`lfBag`, `lfBags`), the writer and the driver of Lemma 5.4 (`smLeaves`,
`smEdges`, `smOut`, `smLift`) and those of Lemma 5.5 (`bgPairs`, `tdSkip`, `bgOut`, `bgLift`).

`lfMod_meets` is the module theorem: in every program that also places `arrayMod`, `Wram.incMod`
and `centroidMod`, `smLift` meets Lemma 5.4 and `bgLift` meets Lemma 5.5, both in linear time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The procedures of Lemmas 5.4 and 5.5. -/
def lfMod : WordRAM.Module String :=
  ⟨[("cliqInitRow", fun _ => cliqInitRow),
    ("cliqInit", fun idx => cliqInit (idx "centroidBfs") (idx "fill") (idx "cliqInitRow")),
    ("cliqQuery", fun _ => cliqQuery),
    ("lfMapNb", fun _ => lfMapNb),
    ("lfQueries", fun idx => lfQueries (idx "cliqQuery")),
    ("tdBagArr", fun idx => tdBagArr (idx "copy")),
    ("tdLoad", fun idx => tdLoad (idx "tdBagArr") (idx "copy") (idx "incBuild") (idx "cliqInit")),
    ("lfPrep", fun idx => lfPrep (idx "incBuild") (idx "lfMapNb") (idx "tdLoad") (idx "lfQueries")),
    ("lfBag", fun _ => lfBag),
    ("lfBags", fun idx => lfBags (idx "lfBag")),
    ("smLeaves", fun idx => smLeaves (idx "copy")),
    ("smEdges", fun _ => smEdges),
    ("smOut", fun idx => smOut (idx "lfBags") (idx "smLeaves") (idx "copy") (idx "smEdges")),
    ("smLift", fun idx => smLift (idx "lfPrep") (idx "smOut")),
    ("bgPairs", fun _ => bgPairs),
    ("tdSkip", fun _ => tdSkip),
    ("bgOut", fun idx => bgOut (idx "lfBags") (idx "copy") (idx "bgPairs") (idx "incBuild")
      (idx "tdSkip")),
    ("bgLift", fun idx => bgLift (idx "lfPrep") (idx "bgOut"))]⟩

theorem lfMod_noRand : lfMod.NoRand := by
  unfold lfMod
  wram_no_rand

/-- The loading of a decomposition (`tdBagArr` and `tdLoad`) in every program that places `lfMod`
with `arrayMod`, `Wram.incMod` and `centroidMod`. Lemma 5.11 uses it too. -/
theorem lfMod_load_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hinc : Wram.incMod.Placed p idx)
    (hcen : centroidMod.Placed p idx) (hp : lfMod.Placed p idx) :
    Meets w p (idx "tdBagArr") ((tdBagArrSpec w).withCost fun x _ =>
      60 * (encLists x.1).length + 30) ∧
    Meets w p (idx "tdLoad") ((tdLoadSpec w).withCost fun x _ => tdLoadCost x.2 x.1.n) := by
  have hcp := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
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
  have hbfs := centroidBfs_meets (w := w)
    (hcen.get (n := "centroidBfs") (b := fun idx => centroidBfs (idx "centroidBfsScan"))
      (by first | mem_step | simp [centroidMod]))
    (centroidBfsScan_meets (hcen.get (n := "centroidBfsScan") (b := fun _ => centroidBfsScan)
      (by first | mem_step | simp [centroidMod])))
  have hrow := cliqInitRow_meets (w := w)
    (hp.get (n := "cliqInitRow") (b := fun _ => cliqInitRow) (by first | mem_step | simp [lfMod]))
  have hcini := cliqInit_meets
    (hp.get (n := "cliqInit")
      (b := fun idx => cliqInit (idx "centroidBfs") (idx "fill") (idx "cliqInitRow"))
      (by first | mem_step | simp [lfMod])) hbfs hfill hrow
  have hba := tdBagArr_meets
    (hp.get (n := "tdBagArr") (b := fun idx => tdBagArr (idx "copy")) (by first | mem_step | simp [lfMod])) hcp
  exact ⟨hba, tdLoad_meets
    (hp.get (n := "tdLoad")
      (b := fun idx => tdLoad (idx "tdBagArr") (idx "copy") (idx "incBuild") (idx "cliqInit"))
      (by first | mem_step | simp [lfMod])) hba hcp hibd hcini⟩

/-- **Korhonen, Lemmas 5.4 and 5.5**, in every program that places `lfMod` with `arrayMod`,
`Wram.incMod` and `centroidMod`. -/
theorem lfMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hinc : Wram.incMod.Placed p idx)
    (hcen : centroidMod.Placed p idx) (hp : lfMod.Placed p idx) :
    Meets w p (idx "smLift") ((smLiftSpec w).withCost fun x _ =>
      smLiftCost x.G x.D x.G'.n x.Il.length) ∧
    Meets w p (idx "bgLift") ((bgLiftSpec w).withCost fun x _ =>
      bgLiftCost x.G x.D x.G'.n x.Il.length) := by
  have hcp := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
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
  have hbfs := centroidBfs_meets (w := w)
    (hcen.get (n := "centroidBfs") (b := fun idx => centroidBfs (idx "centroidBfsScan"))
      (by first | mem_step | simp [centroidMod]))
    (centroidBfsScan_meets (hcen.get (n := "centroidBfsScan") (b := fun _ => centroidBfsScan)
      (by first | mem_step | simp [centroidMod])))
  have hrow := cliqInitRow_meets (w := w)
    (hp.get (n := "cliqInitRow") (b := fun _ => cliqInitRow) (by first | mem_step | simp [lfMod]))
  have hcini := cliqInit_meets
    (hp.get (n := "cliqInit")
      (b := fun idx => cliqInit (idx "centroidBfs") (idx "fill") (idx "cliqInitRow"))
      (by first | mem_step | simp [lfMod])) hbfs hfill hrow
  have hcq := cliqQuery_meets (w := w)
    (hp.get (n := "cliqQuery") (b := fun _ => cliqQuery) (by first | mem_step | simp [lfMod]))
  have hmnb := lfMapNb_meets (w := w)
    (hp.get (n := "lfMapNb") (b := fun _ => lfMapNb) (by first | mem_step | simp [lfMod]))
  have hqry := lfQueries_meets
    (hp.get (n := "lfQueries") (b := fun idx => lfQueries (idx "cliqQuery")) (by first | mem_step | simp [lfMod]))
    hcq
  have hba := tdBagArr_meets
    (hp.get (n := "tdBagArr") (b := fun idx => tdBagArr (idx "copy")) (by first | mem_step | simp [lfMod])) hcp
  have htdl := tdLoad_meets
    (hp.get (n := "tdLoad")
      (b := fun idx => tdLoad (idx "tdBagArr") (idx "copy") (idx "incBuild") (idx "cliqInit"))
      (by first | mem_step | simp [lfMod])) hba hcp hibd hcini
  have hprep := lfPrep_meets
    (hp.get (n := "lfPrep")
      (b := fun idx => lfPrep (idx "incBuild") (idx "lfMapNb") (idx "tdLoad") (idx "lfQueries"))
      (by first | mem_step | simp [lfMod])) hibd hmnb htdl hqry
  have hbg := lfBag_meets (w := w)
    (hp.get (n := "lfBag") (b := fun _ => lfBag) (by first | mem_step | simp [lfMod]))
  have hbgs := lfBags_meets
    (hp.get (n := "lfBags") (b := fun idx => lfBags (idx "lfBag")) (by first | mem_step | simp [lfMod])) hbg
  have hlv := smLeaves_meets
    (hp.get (n := "smLeaves") (b := fun idx => smLeaves (idx "copy")) (by first | mem_step | simp [lfMod])) hcp
  have hed := smEdges_meets (w := w)
    (hp.get (n := "smEdges") (b := fun _ => smEdges) (by first | mem_step | simp [lfMod]))
  have hso := smOut_meets
    (hp.get (n := "smOut")
      (b := fun idx => smOut (idx "lfBags") (idx "smLeaves") (idx "copy") (idx "smEdges"))
      (by first | mem_step | simp [lfMod])) hbgs hlv hcp hed
  have hpr := bgPairs_meets (w := w)
    (hp.get (n := "bgPairs") (b := fun _ => bgPairs) (by first | mem_step | simp [lfMod]))
  have hsk := tdSkip_meets (w := w)
    (hp.get (n := "tdSkip") (b := fun _ => tdSkip) (by first | mem_step | simp [lfMod]))
  have hbo := bgOut_meets
    (hp.get (n := "bgOut")
      (b := fun idx => bgOut (idx "lfBags") (idx "copy") (idx "bgPairs") (idx "incBuild")
        (idx "tdSkip"))
      (by first | mem_step | simp [lfMod])) hbgs hcp hpr hibd hsk
  exact ⟨smLift_meets
      (hp.get (n := "smLift") (b := fun idx => smLift (idx "lfPrep") (idx "smOut"))
        (by first | mem_step | simp [lfMod])) hprep hso,
    bgLift_meets
      (hp.get (n := "bgLift") (b := fun idx => bgLift (idx "lfPrep") (idx "bgOut"))
        (by first | mem_step | simp [lfMod])) hprep hbo⟩

end MinorDecomp
