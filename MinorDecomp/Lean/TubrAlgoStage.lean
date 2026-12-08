module

public import MinorDecomp.Lean.TubrAlgoStageMath
public import MinorDecomp.Lean.TubrAlgoMod

import MinorDecomp.Wram.FastNames
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage Wrapper and Module Contract for Korhonen's Main Lemma 4.7

Wraps `tubrMain` (`MinorDecomp.Lean.TubrAlgoMain`) into the stage calling convention
`[descP, k, s, capN, sc, R]` of `MinorDecomp.Lean.MainLemmaSpecs` (`ml47Spec` / `ml47Bound` /
`MainLemma47`) with uniform constant `tubrStageC = 64`.

## Architecture

- **`tubrStage`**: computes `slot := R >>> 6` (`= R / 64`), calls `tubrMain` with `r = 2`,
  bump-pointer tank `sc + 48 * slot`, and 48 disjoint uniform scratch slots `sc + j * slot`
  (`0 ≤ j ≤ 47`), and returns `0`.
- **`tubrStageMod`**: one self-contained `Module String` combining `arrayMod`, `tubrExtMod`,
  `tubrMod`, and `"tubrStage"`, proved deterministic (`tubrStageMod_noRand`) and duplicate-free
  (`tubrStageMod_names_nodup`).
- **`tubrStageMod_meets`**: proves `tubrStage` meets `ml47Spec w 64` in time `ml47Bound 64 x` in
  every program placing `tubrStageMod`.
- **`mainLemma47`**: proves the `MainLemma47` contract unconditionally.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph SBDState MinorDecomp.Wram.FastNames

/-! ## The stage wrapper procedure `tubrStage` -/

/-- Stage wrapper for **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**:
slices the scratch tank `[sc, sc + R)` into 48 uniform slots of size `R / 64` plus a bump-pointer
tank of size `15 * (R / 64)` at `sc + 48 * (R / 64)`, calls `tubrMain` with `r = 2`, and returns
`0`. -/
wram_def tubrStage (tubrMainP : ℕ) (descP, k, s, capN, sc, R) {
  slot := R >>> 6
  u := tubrMainP(descP, k, 2, sc + 48 * slot, sc, slot)
  return 0
}

/-! ## Verification of `tubrStage` against `ml47Spec` -/

local instance {sc slot capV mE k} : Affine (tubrMainScr sc slot capV mE k) :=
  ⟨tubrMainScr_noDebt sc slot capV mE k⟩

set_option maxHeartbeats 400000 in
/-- Verification of `tubrStage` against `ml47Spec w 64` in time `ml47Bound 64 x`. -/
theorem tubrStage_meets {w : ℕ} {p : Program} {f tubrMainP : ℕ}
    (hp : p.procs[f]? = some (tubrStage tubrMainP))
    (hMain : Meets w p tubrMainP ((tubrMainSpec w).withCost fun I _ =>
      tubrMainCost I.G.edges.card I.k I.r)) :
    Meets w p f ((ml47Spec w tubrStageC).withCost fun x _ => ml47Bound tubrStageC x) := by
  sep_enter x with hk h3 hPre hAd hUni hCap hBM hR hscR
  have hOk : (tubrStageMainIn x sc).Ok w :=
    tubrStageMainIn_ok hk hPre hAd hCap hBM hR hscR
  have hCost : tubrMainCost x.G.edges.card x.k 2 + 1000 ≤ ml47Bound tubrStageC x :=
    tubrMainCost_add_le_ml47Bound x hk
  wr_set sl := tubrStageSlot x.R
  have hshr : x.R >>> 6 = sl := by
    simp only [sl, tubrStageSlot, Nat.shiftRight_eq_div_pow]
  have hsl64 : sc + 64 * sl < 2 ^ w := by
    have : 64 * sl ≤ x.R := by dsimp [sl, tubrStageSlot]; wr_omega
    wr_omega
  have h100w : 100 < 2 ^ w := by have := hOk.wTank; wr_omega
  sep_apply (tank_split_tubrMain x sc hk hR)
  clear h3 hPre hAd hUni hCap hBM hR hscR
  sep_step
  rw [hshr] at hslot; subst hslot
  sep_step from (tubrStageMainIn x sc)
  · have hDone : TubrDone x.G x.k S' := by assumption
    have hAd1 : x.L.AddrsOk S' w := by assumption
    have hPool : MainPoolInv (tubrStageMainIn x sc) (3 * x.k) S' u := by assumption
    have ⟨hPost, hRes⟩ := tubrStage_post_ok hk hDone hAd1 hPool
    sep_run
    dsimp only [tubrStageMainIn]; wr_omega

/-! ## Self-contained module `tubrStageMod` and `MainLemma47` contract -/

/-- The single self-contained Word-RAM module for **Korhonen, Main Lemma 4.7**:
combines `arrayMod`, `tubrExtMod`, `tubrMod`, and `"tubrStage"`. -/
def tubrStageMod : Module String :=
  ⟨linkProcs [arrayMod, tubrExtMod, tubrMod,
    ⟨[("tubrStage", fun idx => tubrStage (idx "tubrMain"))]⟩]⟩

private lemma arrayMod_noRand : arrayMod.NoRand := by
  unfold arrayMod
  wram_no_rand

private lemma tubrStageOnly_noRand :
    (⟨[("tubrStage", fun idx => tubrStage (idx "tubrMain"))]⟩ : Module String).NoRand := by
  wram_no_rand

/-- Every procedure in `tubrStageMod` is deterministic (`NoRand`). -/
theorem tubrStageMod_noRand : tubrStageMod.NoRand := by
  intro q hq idx
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact arrayMod_noRand q hqm idx
  · exact tubrExtMod_noRand q hqm idx
  · exact tubrMod_noRand q hqm idx
  · exact tubrStageOnly_noRand q hqm idx

/-- All procedure names in `tubrStageMod` are distinct. -/
theorem tubrStageMod_names_nodup : tubrStageMod.names.Nodup := by
  fast_names_nodup

/-- `"tubrStage"` is an entry of `tubrStageMod`. -/
theorem tubrStage_mem_names : "tubrStage" ∈ tubrStageMod.names := by
  fast_names_mem

private lemma placed_of_linkProcs {ι : Type} {ms : List (Module ι)} {m : Module ι}
    {p : Program} {idx : ι → ℕ}
    (hp : (⟨linkProcs ms⟩ : Module ι).Placed p idx) (hm : m ∈ ms) : m.Placed p idx :=
  fun n b hq => hp n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-- In every program placing `tubrStageMod`, `"tubrStage"` meets `ml47Spec w 64` in time
`ml47Bound 64 x`. -/
theorem tubrStageMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : tubrStageMod.Placed p idx) :
    Meets w p (idx "tubrStage") ((ml47Spec w tubrStageC).withCost fun x _ => ml47Bound tubrStageC x) := by
  have harr : arrayMod.Placed p idx := placed_of_linkProcs hp (by simp)
  have hext : tubrExtMod.Placed p idx := placed_of_linkProcs hp (by simp)
  have hmod : tubrMod.Placed p idx := placed_of_linkProcs hp (by simp)
  have hst : (⟨[("tubrStage", fun idx => tubrStage (idx "tubrMain"))]⟩ : Module String).Placed p idx :=
    placed_of_linkProcs hp (by simp)
  have hMain := tubrMod_meets (w := w) harr hext hmod
  exact tubrStage_meets
    (hst.get (n := "tubrStage") (b := fun idx => tubrStage (idx "tubrMain")) (by simp)) hMain

/-- **Korhonen, Main Lemma 4.7 (`MainLemma47`)**: unconditionally proved with uniform constant
`tubrStageC = 64`, self-contained deterministic module `tubrStageMod`, and entry `"tubrStage"`. -/
theorem mainLemma47 : MainLemma47 :=
  ⟨tubrStageC, tubrStageMod, "tubrStage", tubrStageMod_noRand, tubrStageMod_names_nodup,
    tubrStage_mem_names, fun _ _ _ hp => tubrStageMod_meets hp⟩

end MinorDecomp
