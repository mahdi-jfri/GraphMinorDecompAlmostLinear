module

public import MinorDecomp.Lean.SmallLeanFind
public import MinorDecomp.Lean.UnbrLeanMain
public import MinorDecomp.Lean.UnbrLeanCut
public import MinorDecomp.Lean.UnbrLeanEnum
public import MinorDecomp.Flow.WeightedCutMod
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The module of Lemma 15.22

The module `slMod` holds the procedures of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`),
the search for a minimal non-`k`-lean-witness: the test of a big bag (`slBig`), the tests of two
small bags (`slSmall`), the loops over the pairs and the distances (`slPair`, `slRow`, `slLayer`,
`slFind`), and the minimalization (`slMin`). `slMod_meets` is the module theorem: in every program
that also places the flow procedures, `wsFind` (Lemma 15.17), the numbering of `alCut` (Lemma
15.18), `lpMarkS` and the weighted cut, `slFind` meets `slFindSpec` with the cost `slFindCost`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The procedures of Lemma 15.22. -/
def slMod : WordRAM.Module String :=
  ⟨[("slBagList", fun _ => slBagList),
    ("slInter", fun _ => slInter),
    ("slAlphaP", fun idx => slAlphaP (idx "slInter")),
    ("slMarkX", fun _ => slMarkX),
    ("slMn", fun _ => slMn),
    ("slSide", fun idx => slSide (idx "lpMarkS")),
    ("slLeaf", fun idx => slLeaf (idx "slMarkX") (idx "slMn") (idx "disjointPaths") (idx "fill")
      (idx "slSide")),
    ("slSel", fun _ => slSel),
    ("slRec", fun idx => slRec (idx "slRec") (idx "slLeaf") (idx "slSel")),
    ("slSmall", fun idx => slSmall (idx "slBagList") (idx "slAlphaP") (idx "slRec")),
    ("slCopyBag", fun _ => slCopyBag),
    ("slMarkRange", fun _ => slMarkRange),
    ("slNbrMarks", fun idx => slNbrMarks (idx "alNum") (idx "slMarkRange") (idx "alClear")),
    ("slBig", fun idx => slBig (idx "slCopyBag") (idx "wsFind") (idx "slNbrMarks") (idx "fill")),
    ("slPair", fun idx => slPair (idx "slBagList") (idx "slBig") (idx "slSmall")),
    ("slRow", fun idx => slRow (idx "slPair")),
    ("slLayer", fun idx => slLayer (idx "slRow")),
    ("slWtt", fun _ => slWtt),
    ("slWtv", fun idx => slWtv (idx "slWtt")),
    ("slWts", fun idx => slWts (idx "slWtv")),
    ("slAnd", fun _ => slAnd),
    ("slAndB", fun _ => slAndB),
    ("slOr", fun _ => slOr),
    ("slCompl", fun _ => slCompl),
    ("slMin", fun idx => slMin (idx "slAnd") (idx "slAndB") (idx "slWts") (idx "wcCut")
      (idx "fill") (idx "slCompl") (idx "disjointPaths") (idx "slSide") (idx "slOr")),
    ("slFind", fun idx => slFind (idx "slLayer") (idx "slMin"))]⟩

theorem slMod_noRand : slMod.NoRand := by
  unfold slMod
  wram_no_rand

/-- **Korhonen, Lemma 15.22**, in every program that places `slMod` with `arrayMod`, `stackMod`,
`Wram.incMod`, `Flow.flowMod`, `wsFindMod`, `alCutMod`, `lpMod` and `Flow.wcMod`. -/
theorem slMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : Wram.incMod.Placed p idx) (hfl : Flow.flowMod.Placed p idx)
    (hws : wsFindMod.Placed p idx) (hal : alCutMod.Placed p idx) (hlp : lpMod.Placed p idx)
    (hwc : Flow.wcMod.Placed p idx) (hp : slMod.Placed p idx) :
    Meets w p (idx "slFind") ((slFindSpec w).withCost fun x _ =>
      slFindCost x.G.n x.G.m x.D.k x.s x.k) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hqnew := queueNew_meets (w := w)
    (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by first | mem_step | simp [stackMod]))
  have henq := enqueue_meets (w := w)
    (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by first | mem_step | simp [stackMod]))
  have hdeq := dequeue_meets (w := w)
    (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by first | mem_step | simp [stackMod]))
  have hqsz := queueSize_meets (w := w)
    (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by first | mem_step | simp [stackMod]))
  have hscan := Flow.flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (b := fun idx => Flow.flowBfsScanOut (idx "enqueue"))
      (by first | mem_step | simp [Flow.flowMod])) henq
  have hbfs := Flow.flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound")
      (b := fun idx => Flow.flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue")
        (idx "queueSize") (idx "flowBfsScanOut")) (by first | mem_step | simp [Flow.flowMod]))
    hfill henq hdeq hqsz hscan
  have hrem := Flow.flowAugRemove_meets (w := w)
    (hfl.get (n := "flowAugRemove") (b := fun _ => Flow.flowAugRemove) (by first | mem_step | simp [Flow.flowMod]))
  have hadd := Flow.flowAugAdd_meets (w := w)
    (hfl.get (n := "flowAugAdd") (b := fun _ => Flow.flowAugAdd) (by first | mem_step | simp [Flow.flowMod]))
  have hwo := Flow.flowWriteOnePath_meets (w := w)
    (hfl.get (n := "flowWriteOnePath") (b := fun _ => Flow.flowWriteOnePath)
      (by first | mem_step | simp [Flow.flowMod]))
  have hwP := Flow.flowWritePaths_meets (w := w)
    (hfl.get (n := "flowWritePaths") (b := fun idx => Flow.flowWritePaths (idx "flowWriteOnePath"))
      (by first | mem_step | simp [Flow.flowMod])) hwo
  have hwS := Flow.flowWriteSep_meets (w := w)
    (hfl.get (n := "flowWriteSep") (b := fun _ => Flow.flowWriteSep) (by first | mem_step | simp [Flow.flowMod]))
  have hdp := Flow.disjointPaths_meets
    (hfl.get (n := "disjointPaths")
      (b := fun idx => Flow.disjointPaths (idx "fill") (idx "queueNew") (idx "flowBfsRound")
        (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths") (idx "flowWriteSep"))
      (by first | mem_step | simp [Flow.flowMod]))
    hfill hqnew hbfs hrem hadd hwP hwS
  have hnn := alNumNbr_meets (w := w)
    (hal.get (n := "alNumNbr") (b := fun _ => alNumNbr) (by first | mem_step | simp [alCutMod]))
  have hnum := alNum_meets
    (hal.get (n := "alNum") (b := fun idx => alNum (idx "alNumNbr")) (by first | mem_step | simp [alCutMod])) hnn
  have hcl := alClear_meets (w := w)
    (hal.get (n := "alClear") (b := fun _ => alClear) (by first | mem_step | simp [alCutMod]))
  have hmks := lpMarkS_meets (w := w)
    (hlp.get (n := "lpMarkS") (b := fun _ => lpMarkS) (by first | mem_step | simp [lpMod]))
  have hfind := wsFindMod_meets (w := w) hws
  have hcut := Flow.wcMod_meets hw harr hstk hinc hfl hwc
  have hbl := slBagList_meets (w := w)
    (hp.get (n := "slBagList") (b := fun _ => slBagList) (by first | mem_step | simp [slMod]))
  have hit := slInter_meets (w := w)
    (hp.get (n := "slInter") (b := fun _ => slInter) (by first | mem_step | simp [slMod]))
  have hal' := slAlphaP_meets
    (hp.get (n := "slAlphaP") (b := fun idx => slAlphaP (idx "slInter")) (by first | mem_step | simp [slMod])) hit
  have hmx := slMarkX_meets (w := w)
    (hp.get (n := "slMarkX") (b := fun _ => slMarkX) (by first | mem_step | simp [slMod]))
  have hmn := slMn_meets (w := w) (hp.get (n := "slMn") (b := fun _ => slMn) (by first | mem_step | simp [slMod]))
  have hsd := slSide_meets
    (hp.get (n := "slSide") (b := fun idx => slSide (idx "lpMarkS")) (by first | mem_step | simp [slMod])) hmks
  have hlf := slLeaf_meets
    (hp.get (n := "slLeaf") (b := fun idx => slLeaf (idx "slMarkX") (idx "slMn")
      (idx "disjointPaths") (idx "fill") (idx "slSide")) (by first | mem_step | simp [slMod])) hmx hmn hdp hfill hsd
  have hsel := slSel_meets (w := w)
    (hp.get (n := "slSel") (b := fun _ => slSel) (by first | mem_step | simp [slMod]))
  have hrec := slRec_meets
    (hp.get (n := "slRec") (b := fun idx => slRec (idx "slRec") (idx "slLeaf") (idx "slSel"))
      (by first | mem_step | simp [slMod])) hlf hsel
  have hsm := slSmall_meets
    (hp.get (n := "slSmall") (b := fun idx => slSmall (idx "slBagList") (idx "slAlphaP")
      (idx "slRec")) (by first | mem_step | simp [slMod])) hbl hal' hrec
  have hcp := slCopyBag_meets (w := w)
    (hp.get (n := "slCopyBag") (b := fun _ => slCopyBag) (by first | mem_step | simp [slMod]))
  have hmr := slMarkRange_meets (w := w)
    (hp.get (n := "slMarkRange") (b := fun _ => slMarkRange) (by first | mem_step | simp [slMod]))
  have hnm := slNbrMarks_meets
    (hp.get (n := "slNbrMarks") (b := fun idx => slNbrMarks (idx "alNum") (idx "slMarkRange")
      (idx "alClear")) (by first | mem_step | simp [slMod])) hnum hmr hcl
  have hbig := slBig_meets
    (hp.get (n := "slBig") (b := fun idx => slBig (idx "slCopyBag") (idx "wsFind")
      (idx "slNbrMarks") (idx "fill")) (by first | mem_step | simp [slMod])) hcp hfind hnm hfill
  have hpr := slPair_meets
    (hp.get (n := "slPair") (b := fun idx => slPair (idx "slBagList") (idx "slBig")
      (idx "slSmall")) (by first | mem_step | simp [slMod])) hbl hbig hsm
  have hrw := slRow_meets
    (hp.get (n := "slRow") (b := fun idx => slRow (idx "slPair")) (by first | mem_step | simp [slMod])) hpr
  have hly := slLayer_meets
    (hp.get (n := "slLayer") (b := fun idx => slLayer (idx "slRow")) (by first | mem_step | simp [slMod])) hrw
  have htt := slWtt_meets (w := w)
    (hp.get (n := "slWtt") (b := fun _ => slWtt) (by first | mem_step | simp [slMod]))
  have htv := slWtv_meets
    (hp.get (n := "slWtv") (b := fun idx => slWtv (idx "slWtt")) (by first | mem_step | simp [slMod])) htt
  have hwt := slWts_meets
    (hp.get (n := "slWts") (b := fun idx => slWts (idx "slWtv")) (by first | mem_step | simp [slMod])) htv
  have han := slAnd_meets (w := w)
    (hp.get (n := "slAnd") (b := fun _ => slAnd) (by first | mem_step | simp [slMod]))
  have hanb := slAndB_meets (w := w)
    (hp.get (n := "slAndB") (b := fun _ => slAndB) (by first | mem_step | simp [slMod]))
  have hor := slOr_meets (w := w) (hp.get (n := "slOr") (b := fun _ => slOr) (by first | mem_step | simp [slMod]))
  have hcm := slCompl_meets (w := w)
    (hp.get (n := "slCompl") (b := fun _ => slCompl) (by first | mem_step | simp [slMod]))
  have hmin := slMin_meets
    (hp.get (n := "slMin") (b := fun idx => slMin (idx "slAnd") (idx "slAndB") (idx "slWts")
      (idx "wcCut") (idx "fill") (idx "slCompl") (idx "disjointPaths") (idx "slSide")
      (idx "slOr")) (by first | mem_step | simp [slMod])) han hanb hwt hcut hfill hcm hdp hsd hor
  exact slFind_meets
    (hp.get (n := "slFind") (b := fun idx => slFind (idx "slLayer") (idx "slMin"))
      (by first | mem_step | simp [slMod])) hly hmin

end MinorDecomp
