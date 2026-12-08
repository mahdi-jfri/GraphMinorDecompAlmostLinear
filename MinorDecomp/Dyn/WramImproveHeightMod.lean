module

public import MinorDecomp.Dyn.WramImproveHeight
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Word-RAM Module for `dynImproveHeight` (`[Dyn2023, §6, Lemma 6.1]`)

Packages `"dynImproveHeight"` together with its internal helper procedures (excluding the external
callees `"dynShrink"`, `"refRefine"`, and the leaf primitives `"hiLongestPath"` and `"hiFilterPush"`
from `heightImproveMod`) into the deterministic Word-RAM module `improveHeightMod`.

Main exports:
* `improveHeightMod`: deterministic `Module String` exporting `"dynImproveHeight"` and its 7
  dedicated helpers;
* `improveHeightMod_noRand`;
* `improveHeightMod_meetsO`: uniform-constant verification theorem (`∃ K₀` before
  `∀ {ws} {prog} {idx} {C} {C'}`) producing `dynImproveHeightSpec ws C C' K` for every `K ≥ K₀`
  from placed `improveHeightMod` and `heightImproveMod` plus callee specifications for `"dynShrink"`
  and `"refRefine"`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

/-- Deterministic Word-RAM module for `[Dyn2023, §6, Lemma 6.1]`: exports `"dynImproveHeight"` and
its dedicated unbalanced-prefix and refinement-wrapper helpers. External callees are `"dynShrink"`
(`shrinkDriverMod`), `"refRefine"` (`refineDriverMod`), and `"hiLongestPath"` / `"hiFilterPush"`
(`heightImproveMod`). -/
def improveHeightMod : Module String :=
  ⟨[
    ("dynImproveFindSeqLen", fun _ => dynFindSeqLen),
    ("dynImproveFillSeqs", fun _ => dynImproveFillSeqs),
    ("dynImproveReverse", fun _ => dynImproveReverse),
    ("dynImproveUnbalStep", fun i => hiGetUnbalStep (i "hiLongestPath") (i "hiFilterPush")),
    ("dynImproveUnbalLoop", fun i => hiGetUnbalLoop (i "dynImproveUnbalStep")),
    ("dynImproveUnbalPrefix", fun i => dynImproveUnbalPrefix (i "dynImproveFindSeqLen")
      (i "dynImproveFillSeqs") (i "dynImproveUnbalLoop") (i "dynImproveReverse")),
    ("dynImproveUnbalRefine", fun i => dynImproveUnbalRefine (i "dynImproveUnbalPrefix")
      (i "refRefine")),
    ("dynImproveHeight", fun i => dynImproveHeight (i "dynShrink")
      (i "dynImproveUnbalRefine"))
  ]⟩

theorem improveHeightMod_noRand : improveHeightMod.NoRand := by
  unfold improveHeightMod
  wram_no_rand

/-- **Uniform-constant verification of `improveHeightMod`** (`[Dyn2023, §6, Lemma 6.1]`): given
callee cost constants `Ksh` for `"dynShrink"` and `Kref` for `"refRefine"`, there exists a single
program-independent threshold `K₀` (depending only on `Ksh` and `Kref`, quantified before `ws`,
`prog`, `idx`, `C`, `C'`) such that in every program placing `improveHeightMod` and
`heightImproveMod` with verified `"dynShrink"` and `"refRefine"` callees, `"dynImproveHeight"` meets
`dynImproveHeightSpec ws C C' K` with cost `K * d.credits` for every `K ≥ K₀`. -/
theorem improveHeightMod_meetsO (Ksh Kref : ℕ) :
    ∃ K₀ : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ} {C : ℕ → ℕ} {C' : ℕ},
      improveHeightMod.Placed prog idx →
      heightImproveMod.Placed prog idx →
      Meets ws prog (idx "dynShrink")
        ((dynShrinkSpec ws C C').withCost fun d _ =>
          Ksh * ((d.s.n + 1) * dynShrinkCostConst d.M d.k d.numColors d.φ)) →
      Meets ws prog (idx "refRefine")
        ((refRefineSpec ws C C' Kref).withCost fun d _ => Kref * d.credits) →
      ∀ K ≥ K₀, Meets ws prog (idx "dynImproveHeight")
        ((dynImproveHeightSpec ws C C' K).withCost fun d _ => K * d.credits) := by
  refine ⟨max (4 * Kref + 2100) (Ksh + 300), ?_⟩
  intro ws prog idx C C' him hhi hshr href K hK
  have hpFind := him "dynImproveFindSeqLen" (fun _ => dynFindSeqLen) (by first | mem_step | simp [improveHeightMod])
  have hpFill := him "dynImproveFillSeqs" (fun _ => dynImproveFillSeqs) (by first | mem_step | simp [improveHeightMod])
  have hpRev := him "dynImproveReverse" (fun _ => dynImproveReverse) (by first | mem_step | simp [improveHeightMod])
  have hpStep := him "dynImproveUnbalStep"
    (fun i => hiGetUnbalStep (i "hiLongestPath") (i "hiFilterPush")) (by first | mem_step | simp [improveHeightMod])
  have hpLoop := him "dynImproveUnbalLoop"
    (fun i => hiGetUnbalLoop (i "dynImproveUnbalStep")) (by first | mem_step | simp [improveHeightMod])
  have hpPref := him "dynImproveUnbalPrefix"
    (fun i => dynImproveUnbalPrefix (i "dynImproveFindSeqLen") (i "dynImproveFillSeqs")
      (i "dynImproveUnbalLoop") (i "dynImproveReverse")) (by first | mem_step | simp [improveHeightMod])
  have hpURef := him "dynImproveUnbalRefine"
    (fun i => dynImproveUnbalRefine (i "dynImproveUnbalPrefix") (i "refRefine"))
    (by first | mem_step | simp [improveHeightMod])
  have hpMain := him "dynImproveHeight"
    (fun i => dynImproveHeight (i "dynShrink") (i "dynImproveUnbalRefine"))
    (by first | mem_step | simp [improveHeightMod])
  have hpLP := hhi "hiLongestPath" (fun _ => hiLongestPath) (by first | mem_step | simp [heightImproveMod])
  have hpFP := hhi "hiFilterPush" (fun _ => hiFilterPush) (by first | mem_step | simp [heightImproveMod])
  have hFindM := dynFindSeqLen_meets (ws := ws) hpFind
  have hFillM := dynImproveFillSeqs_meets (ws := ws) hpFill
  have hRevM := dynImproveReverse_meets (ws := ws) hpRev
  have hFPM := hiFilterPush_meets (ws := ws) hpFP
  have hPrefM : ∀ Live : ℕ → Prop,
      Meets ws prog (idx "dynImproveUnbalPrefix")
        ((dynImproveUnbalPrefixSpec ws Live).withCost fun u _ =>
          130 * heightSeqLen u.heightC u.shrinkT + 520 * u.canonState.outW.length + 450) :=
    fun Live =>
      dynImproveUnbalPrefix_meets hpPref hFindM hFillM
        (dynImproveUnbalLoop_meets hpLoop
          (dynImproveUnbalStep_meets hpStep
            (dynImproveLongestPath_meets (ws := ws) (Live := Live) hpLP) hFPM))
        hRevM
  have hURefM : ∀ K' ≥ 4 * Kref + 2100,
      Meets ws prog (idx "dynImproveUnbalRefine")
        ((dynImproveUnbalRefineSpec ws C C' K' 200).withCost fun d _ =>
          K' * (d.unit * tdPotential (leanDynWidth d.k) d.D.toRootedTD)) :=
    fun K' hK' => dynImproveUnbalRefine_meets hpURef hPrefM href (by wr_omega)
  exact dynImproveHeight_meets hpMain hshr hURefM K hK

end MinorDecomp.Dyn
