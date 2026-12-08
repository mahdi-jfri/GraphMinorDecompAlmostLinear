module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimProg
public import MinorDecomp.Wall.StripCutsCrosscapJeStages
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Crosscap spec for `flatJumpElim` and `flatJumpElimCoreMod`

Proves that the existing Word-RAM procedure `flatJumpElim` and module `flatJumpElimCoreMod`
(from `FlatTransAlgoJumpElimProg.lean`) satisfy the crosscap two-pass jump-elimination
specification `ccStripJumpElimCompactSpec` without modification.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Compact crosscap specification of `flatJumpElim` using the opaque `CcFlatJePre` and
`CcFlatJeFinalPost` structures. -/
def ccStripJumpElimCompactSpec (w : ℕ) : Spec CcFlatJumpElimInput where
  pre := fun x =>
    (flatJumpElimCompactCoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.p x.w' (CcFlatJePre x) (CcFlatJeFinalPost x)).pre ()
  post := fun x =>
    (flatJumpElimCompactCoreSpec w x.S.graph x.P x.X (x.C ⟨0, x.hs⟩).verts x.M_CI0
      (Transaction.encode ⟨List.ofFn x.D.pO⟩) x.p x.w' (CcFlatJePre x) (CcFlatJeFinalPost x)).post ()

private lemma ccFlatJePre_bounds {x : CcFlatJumpElimInput} (h : CcFlatJePre x) :
    5 ≤ x.p ∧ 2 ≤ x.w' ∧ 97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length :=
  ⟨h.holds.2.2.2.1, h.holds.2.2.2.2.1, h.holds.2.2.2.2.2.2.1⟩

theorem ccStripJumpElim_compact_meets {w : ℕ} {prog : Program} {f stage1P stage2P : ℕ}
    (hp : prog.procs[f]? = some (flatJumpElim stage1P stage2P))
    (hstage1 : Meets w prog stage1P ((ccStripJumpElimStage1Spec w).withCost fun x _ =>
      flatJumpElimStage1Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length))
    (hstage2 : Meets w prog stage2P ((ccStripJumpElimStage2Spec w).withCost fun x _ =>
      flatJumpElimStage2Cost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.w')) :
    Meets w prog f ((ccStripJumpElimCompactSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w') := by
  refine ⟨_, hp, fun x args => flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatJumpElim_compact_meets_core hp
      (flatJe_meets_unit_of x (fun _ => le_rfl) (fun _ _ => le_rfl) hstage1)
      (fun next1 mask1 => flatJe_meets_unit_of ⟨x, next1, mask1⟩ (fun _ => le_rfl) (fun _ _ => le_rfl) hstage2)
      ccFlatJePre_bounds)⟩

/-- The existing `flatJumpElimCoreMod` also meets `ccStripJumpElimCompactSpec` for crosscap
transactions without modification. -/
theorem ccStripJumpElimCoreMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hpCore : flatJumpElimCoreMod.Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx) :
    Meets w prog (idx "flat_jump_elim") ((ccStripJumpElimCompactSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w') := by
  by_cases hw1 : 1 < 2 ^ w
  · have W := flatJumpElimCoreMod_wired hw1 hpCore hpWram hpArr
    have hPrep := ccStripPrepareInnerLabels_meets (get_proc W.hpTop "flat_je_prepare")
      W.hMarkRing W.hOrient W.hPrepRing W.hReadWit W.hAlign W.hBuild
    have hStage1 := ccStripJumpElimStage1_meets (get_proc W.hpTop "flat_je_stage1")
      hPrep W.hForestPass W.hDiff W.hSurv W.hRemap
    have hStage2 := ccStripJumpElimStage2_meets (get_proc W.hpTop "flat_je_stage2")
      W.hForestPass W.hUnion W.hDiff W.hPass3 W.hExtract
    exact ccStripJumpElim_compact_meets (get_proc W.hpTop "flat_jump_elim") hStage1 hStage2
  · have hproc := get_proc (flatJumpElimCoreMod_placed_top hpCore) "flat_jump_elim"
    sep_enter ⟨⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩, p, w', M_CI0⟩ with
      _ _ _ _ _ _ _ _ _ _ hw3
    wr_omega

end

end MinorDecomp.Wall
