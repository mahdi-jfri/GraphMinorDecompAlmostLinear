module

public import MinorDecomp.Flow.WeightedCut
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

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
  have hdp := flowMod_meets (w := w) harr hstk hfl
  have hib := Wram.incMod_incBuild_meets hw harr hinc
  have hrow := wcRow_meets (w := w) (get_proc hp "wcRow")
  have hrows := wcEdgeRows_meets (get_proc hp "wcEdgeRows") hrow
  have hemit := wcEmit_meets (get_proc hp "wcEmit") hrows
  have hpf := wcPrefix_meets (w := w) (get_proc hp "wcPrefix")
  have hcr := wcCopyRow_meets (w := w) (get_proc hp "wcCopyRow")
  have hmk := wcMarks_meets (get_proc hp "wcMarks") hcr
  have hct := wcCount_meets (w := w) (get_proc hp "wcCount")
  have hpk := wcPick_meets (w := w) (get_proc hp "wcPick")
  exact wcCut_meets (get_proc hp "wcCut") hpf hemit hib hmk hdp hct hpk

end MinorDecomp.Flow
