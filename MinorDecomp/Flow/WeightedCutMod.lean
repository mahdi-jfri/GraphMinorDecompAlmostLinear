module

public import MinorDecomp.Flow.WeightedCut

/-!
# The module of the vertex-weighted minimum cut

The module `wcMod` holds the procedures of `wcCut` (`WeightedCut.lean`), the weighted minimum cut
on small graphs that Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`)
uses to make a witness minimal. `wcMod_meets` is the module theorem.

The cost bound `wcCutCost_le` is `1500 · (N + 1) · (N + m' + m + n + 1)`, with `N = ∑_v w(v)` the
number of copies and `m'` the number of edges of the blow-up. This is polynomial in `‖G‖` and in
the weights, which is what the proof of Lemma 15.22 needs.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## The cost bound -/

/-- The cost of `wcEmit` is at most `40 m' + (60 N + 80) m + 30`. -/
lemma wcEmitCost_le {G : Graph} (hG : G.IsValid) (wl : List ℕ) :
    wcEmitCost G wl ≤ 40 * (wcEdges G (wcW wl)).length +
      (60 * wcOff (wcW wl) G.n + 80) * G.m + 30 := by
  have key : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e.1 < G.n ∧ e.2 < G.n) →
      (L.map (wcEdgeCost wl)).sum ≤ 40 * (L.flatMap (wcEdgeE wl)).length +
        (60 * wcOff (wcW wl) G.n + 80) * L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons e L ih =>
      obtain ⟨h1, -⟩ := hL e (List.mem_cons_self ..)
      have := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
      have hw1 := wcW_le_wcOff (wcW wl) h1
      have hc : wcEdgeCost wl e = 40 * (wcEdgeE wl e).length + 60 * wcW wl e.1 + 80 := by
        rw [wcEdgeCost, wcEdgeRowsCost, wcEdgeE, length_wcRowsE]; ring
      rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
        List.length_cons, hc]
      wr_nlinarith
  unfold wcEmitCost
  rw [wcEdges_eq]
  have := key G.edges fun e he => hG e he
  have hm : G.m = G.edges.length := rfl
  rw [hm]
  wr_omega

/-- The cost of `wcCut` is `O((N + 1) · (N + m' + m + n + 1))`, with `N` copies and `m'` edges
in the blow-up. -/
theorem wcCutCost_le (x : WcCutArg) (out : List ℕ) (hG : x.G.IsValid) :
    wcCutCost x out ≤ 1500 * (wcOff (wcW x.wl) x.G.n + 1) *
      (wcOff (wcW x.wl) x.G.n + (wcEdges x.G (wcW x.wl)).length + x.G.m + x.G.n + 1) := by
  obtain ⟨G, wl, X₁, X₂, T⟩ := x
  simp only at hG ⊢
  have he := wcEmitCost_le hG wl
  unfold wcCutCost Wram.incBuildCost disjointPathsCost
  simp only
  generalize wcOff (wcW wl) G.n = N at *
  generalize (wcEdges G (wcW wl)).length = m' at *
  generalize wcEmitCost G wl = c at *
  split_ifs <;> wr_nlinarith

/-! ## The module -/

/-- The procedures of the weighted minimum cut. -/
def wcMod : WordRAM.Module String :=
  ⟨[("wcRow", fun _ => wcRow),
    ("wcEdgeRows", fun idx => wcEdgeRows (idx "wcRow")),
    ("wcEmit", fun idx => wcEmit (idx "wcEdgeRows")),
    ("wcPrefix", fun _ => wcPrefix),
    ("wcCopyRow", fun _ => wcCopyRow),
    ("wcMarks", fun idx => wcMarks (idx "wcCopyRow")),
    ("wcCount", fun _ => wcCount),
    ("wcPick", fun _ => wcPick),
    ("wcCut", fun idx => wcCut (idx "wcPrefix") (idx "wcEmit") (idx "incBuild") (idx "wcMarks")
      (idx "disjointPaths") (idx "wcCount") (idx "wcPick"))]⟩

theorem wcMod_noRand : wcMod.NoRand := by
  unfold wcMod
  wram_no_rand

/-- The weighted minimum cut for Korhonen's Lemma 15.22, in every program that places `wcMod`
with `arrayMod`, `stackMod`, `Wram.incMod` and `flowMod`. -/
theorem wcMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hinc : Wram.incMod.Placed p idx) (hfl : flowMod.Placed p idx)
    (hp : wcMod.Placed p idx) :
    Meets w p (idx "wcCut") ((wcCutSpec w).withCost wcCutCost) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (by simp [arrayMod]))
  have hqnew := queueNew_meets (w := w)
    (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by simp [stackMod]))
  have henq := enqueue_meets (w := w)
    (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by simp [stackMod]))
  have hdeq := dequeue_meets (w := w)
    (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by simp [stackMod]))
  have hqsz := queueSize_meets (w := w)
    (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by simp [stackMod]))
  have hscan := flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (b := fun idx => flowBfsScanOut (idx "enqueue"))
      (by simp [flowMod])) henq
  have hbfs := flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound")
      (b := fun idx => flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue")
        (idx "queueSize") (idx "flowBfsScanOut")) (by simp [flowMod]))
    hfill henq hdeq hqsz hscan
  have hrem := flowAugRemove_meets (w := w)
    (hfl.get (n := "flowAugRemove") (b := fun _ => flowAugRemove) (by simp [flowMod]))
  have hadd := flowAugAdd_meets (w := w)
    (hfl.get (n := "flowAugAdd") (b := fun _ => flowAugAdd) (by simp [flowMod]))
  have hwo := flowWriteOnePath_meets (w := w)
    (hfl.get (n := "flowWriteOnePath") (b := fun _ => flowWriteOnePath) (by simp [flowMod]))
  have hwP := flowWritePaths_meets (w := w)
    (hfl.get (n := "flowWritePaths") (b := fun idx => flowWritePaths (idx "flowWriteOnePath"))
      (by simp [flowMod])) hwo
  have hwS := flowWriteSep_meets (w := w)
    (hfl.get (n := "flowWriteSep") (b := fun _ => flowWriteSep) (by simp [flowMod]))
  have hdp := disjointPaths_meets
    (hfl.get (n := "disjointPaths")
      (b := fun idx => disjointPaths (idx "fill") (idx "queueNew") (idx "flowBfsRound")
        (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths") (idx "flowWriteSep"))
      (by simp [flowMod]))
    hfill hqnew hbfs hrem hadd hwP hwS
  have hcnt := Wram.incCount_meets hw
    (hinc.get (n := "incCount") (b := fun _ => Wram.incCount) (by simp [Wram.incMod]))
  have hifl := Wram.incFill_meets hw
    (hinc.get (n := "incFill") (b := fun _ => Wram.incFill) (by simp [Wram.incMod]))
  have hib := Wram.incBuild_meets hw
    (hinc.get (n := "incBuild")
      (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
      (by simp [Wram.incMod])) hcnt hpre hifl
  have hrow := wcRow_meets (w := w)
    (hp.get (n := "wcRow") (b := fun _ => wcRow) (by simp [wcMod]))
  have hrows := wcEdgeRows_meets
    (hp.get (n := "wcEdgeRows") (b := fun idx => wcEdgeRows (idx "wcRow")) (by simp [wcMod])) hrow
  have hemit := wcEmit_meets
    (hp.get (n := "wcEmit") (b := fun idx => wcEmit (idx "wcEdgeRows")) (by simp [wcMod])) hrows
  have hpf := wcPrefix_meets (w := w)
    (hp.get (n := "wcPrefix") (b := fun _ => wcPrefix) (by simp [wcMod]))
  have hcr := wcCopyRow_meets (w := w)
    (hp.get (n := "wcCopyRow") (b := fun _ => wcCopyRow) (by simp [wcMod]))
  have hmk := wcMarks_meets
    (hp.get (n := "wcMarks") (b := fun idx => wcMarks (idx "wcCopyRow")) (by simp [wcMod])) hcr
  have hct := wcCount_meets (w := w)
    (hp.get (n := "wcCount") (b := fun _ => wcCount) (by simp [wcMod]))
  have hpk := wcPick_meets (w := w)
    (hp.get (n := "wcPick") (b := fun _ => wcPick) (by simp [wcMod]))
  exact wcCut_meets
    (hp.get (n := "wcCut") (b := fun idx => wcCut (idx "wcPrefix") (idx "wcEmit") (idx "incBuild")
      (idx "wcMarks") (idx "disjointPaths") (idx "wcCount") (idx "wcPick")) (by simp [wcMod]))
    hpf hemit hib hmk hdp hct hpk

end MinorDecomp.Flow
