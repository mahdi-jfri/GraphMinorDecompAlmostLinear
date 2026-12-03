module

public import MinorDecomp.Lean.TubrAlgoStageMath
public import MinorDecomp.Lean.TubrAlgoMod

import WordRAM.Sep.Tactic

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

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph SBDState

/-! ## The stage wrapper procedure `tubrStage` -/

/-- Stage wrapper for **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**:
slices the scratch tank `[sc, sc + R)` into 48 uniform slots of size `R / 64` plus a bump-pointer
tank of size `15 * (R / 64)` at `sc + 48 * (R / 64)`, calls `tubrMain` with `r = 2`, and returns
`0`. -/
wram_def tubrStage (tubrMainP : ℕ) (descP, k, s, capN, sc, R) {
  slot := R >>> 6
  u := tubrMainP(descP, k, 2, sc + 48 * slot,
    sc, sc + 1 * slot, sc + 2 * slot, sc + 3 * slot, sc + 4 * slot, sc + 5 * slot, sc + 6 * slot,
    sc + 8 * slot, sc + 9 * slot, sc + 10 * slot, sc + 11 * slot, sc + 12 * slot, sc + 13 * slot,
    sc + 14 * slot, sc + 15 * slot, sc + 16 * slot, sc + 7 * slot, sc + 17 * slot, sc + 18 * slot,
    sc + 19 * slot, sc + 20 * slot, sc + 21 * slot, sc + 22 * slot, sc + 23 * slot,
    sc + 24 * slot, sc + 25 * slot, sc + 26 * slot, sc + 27 * slot, sc + 28 * slot, sc + 29 * slot,
    sc + 30 * slot, sc + 31 * slot, sc + 32 * slot, sc + 33 * slot,
    sc + 34 * slot, sc + 35 * slot, sc + 36 * slot, sc + 37 * slot, sc + 38 * slot, sc + 39 * slot,
    sc + 40 * slot,
    sc + 41 * slot, sc + 42 * slot, sc + 43 * slot, sc + 44 * slot, sc + 45 * slot, sc + 46 * slot,
    sc + 47 * slot)
  return 0
}

/-! ## Verification of `tubrStage` against `ml47Spec` -/

local instance {qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
    iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
    keysP pVertsP pOffP pEdgesP mPosP
    ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
    nodeOutP gBdOutP tcP moP ohP o2P om2P
    cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP capV_S mE k
    q l2a edgeIds lvBuf nodeMap qBuf
    iBuf xBuf vOut bdOut cb mb qb out
    keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
    nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS
    a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1} :
    Affine (tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP
      ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P
      cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP capV_S mE k
      q l2a edgeIds lvBuf nodeMap qBuf
      iBuf xBuf vOut bdOut cb mb qb out
      keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
      nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS
      a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1) :=
  ⟨Assn.le_gc_iff.mp (tubrMainScrAssn_le_gc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)⟩

set_option maxHeartbeats 1600000 in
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
  have hU_sl : (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1) ≤ sl :=
    stageU_le_slot x hk hR
  have hcapN : x.S.capN ≤ sl := by
    have : x.S.capSum + 1 ≤ sl := by dsimp [sl, tubrStageSlot, tubrStageC] at hR ⊢; wr_omega
    have : x.S.capN ≤ x.S.capSum := by unfold SBDState.capSum; wr_omega
    wr_omega
  have hcapV : x.S.hg.capV ≤ sl := by
    have : x.S.capSum + 1 ≤ sl := by dsimp [sl, tubrStageSlot, tubrStageC] at hR ⊢; wr_omega
    have : x.S.hg.capV ≤ x.S.capSum := by unfold SBDState.capSum; wr_omega
    wr_omega
  have h12mE : 12 * x.G.edges.card ≤ sl := by
    have hmE := x.G.edges_card_le_size
    have h1 : 12 * x.G.edges.card ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1) := by
      have hsq : 4 ≤ (x.k + 1) ^ 2 := by wr_nlinarith only [hk]
      have h12 : 12 ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := by
        calc 12 ≤ 2 ^ 4 := by decide
          _ ≤ (x.k + 1) ^ 4 := Nat.pow_le_pow_left (by wr_omega) 4
          _ ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
      exact Nat.mul_le_mul h12 (by wr_omega)
    wr_omega
  have h3mE : 3 * x.G.edges.card ≤ sl := by wr_omega
  have hiBufL : (tubrStageMainIn x sc).iBuf.length ≤ sl := by
    have h1 : (tubrStageMainIn x sc).iBuf.length ≤
        max 2 x.k * (tubrStageMainIn x sc).iBuf.length :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    have h2 : max 2 x.k * (tubrStageMainIn x sc).iBuf.length ≤ (tubrStageMainIn x sc).vOut.length :=
      hOk.hvO_lc
    have h3 : (tubrStageMainIn x sc).vOut.length = sl := List.length_replicate
    wr_omega
  have hch2 : chipH x.k + 1 + 1 ≤ sl := by
    have h1 := chipH_add_two_le_pow hk
    have hsq : 4 ≤ (x.k + 1) ^ 2 := by wr_nlinarith only [hk]
    have h2 : (x.k + 1) ^ (2 * (x.k + 1)) ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) :=
      Nat.pow_le_pow_right (by wr_omega) (by wr_nlinarith only [hk])
    have h3 : (x.k + 1) ^ (60 * (x.k + 1) ^ 2) ≤
        (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1) :=
      Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hsl4 : 4 ≤ sl := by
    have h1 : 4 ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := by
      have hsq : 4 ≤ (x.k + 1) ^ 2 := by wr_nlinarith only [hk]
      calc 4 = 2 ^ 2 := by decide
        _ ≤ (x.k + 1) ^ 2 := Nat.pow_le_pow_left (by wr_omega) 2
        _ ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have h2 : 4 ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by wr_omega))
    wr_omega
  -- Split `Assn.tank sc x.R` before stepping into the call
  sep_apply (tank_split_tubrMain x sc hk hR)
  -- Clear heavy preconditions not needed by `sep_step`
  clear h3 hPre hAd hUni hCap hBM hR hscR hU_sl
  -- Step 1: `slot := R >>> 6`
  sep_step
  rw [hshr] at hslot; subst hslot
  -- Step 2: `u := tubrMainP(...)`
  sep_step from (tubrStageMainIn x sc)
  · have hDone : TubrDone x.G x.k S' := by assumption
    have hAd1 : x.L.AddrsOk S' w := by assumption
    have hPool : MainPoolInv (tubrStageMainIn x sc) (3 * x.k) S' u := by assumption
    have ⟨hPost, hRes⟩ := tubrStage_post_ok hk hDone hAd1 hPool
    sep_run
    dsimp only [tubrStageMainIn]; wr_omega
  all_goals
    simp only [tubrStageMainIn, List.length_replicate]
    dsimp only [sl] at *
    wr_omega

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
theorem tubrStageMod_names_nodup : tubrStageMod.names.Nodup :=
  nodup_of_check (by decide)

/-- `"tubrStage"` is an entry of `tubrStageMod`. -/
theorem tubrStage_mem_names : "tubrStage" ∈ tubrStageMod.names := by
  decide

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
