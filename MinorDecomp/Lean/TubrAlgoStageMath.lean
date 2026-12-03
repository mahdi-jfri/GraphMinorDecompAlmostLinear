module

public import MinorDecomp.Lean.TubrAlgoMain
public import MinorDecomp.Lean.MainLemmaSpecs

/-!
# Pure Arithmetic, Invariant Bridge, and Tank Splitting for the Main Lemma 4.7 Stage

Supports `MinorDecomp.Lean.TubrAlgoStage`, which wraps `tubrMain` (Korhonen, Main Lemma 4.7,
`the:highlevel:tunbrtounbr`) into the `MainLemma47` stage contract (`ml47Spec` / `ml47Bound` from
`MinorDecomp.Lean.MainLemmaSpecs`) with uniform constant `tubrStageC = 64`.

Given the stage scratch tank `Assn.tank sc R` with `ml47Bound 64 x + 64 * (x.S.capSum + 1) ≤ R`
and `sc + R < 2 ^ w`, the stage slices the tank into 48 uniform slots of size `sl = R / 64` at
`sc, sc + sl, …, sc + 47 * sl` for the 48 scratch buffers of `tubrMain`, and gives `tubrMain` the
remaining bump-pointer tank of size `15 * sl` at `sc + 48 * sl` (leaving at least `sl ≥ 100` words
of headroom below `sc + R < 2 ^ w`).

Main results in this file:
- `six_chipH_le_ml47S`: `6 * chipH k ≤ ml47S 64 k` (`k^{O(k)}` torso unbreakability bound).
- `tubrMainCost_add_le_ml47Bound`: `tubrMainCost |E(G)| k 2 + 1000 ≤ ml47Bound 64 x`.
- `tubrStageMainIn_ok`: constructs `TubrMainIn.Ok w` from the stage preconditions and `x.G.IsNormal`.
- `tubrStage_post_ok`: converts `TubrDone`, `AddrsOk`, and `MainPoolInv` to `ML47Post` and `DwRes`.
- `tank_split_tubrMain` / `tubrMainScrAssn_le_gc`: separation-logic tank slicing and disposal.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph SBDState

/-! ## Uniform stage constant, slot size, and `TubrMainIn` construction -/

/-- Uniform constant `c = 64` for `MainLemma47` (`ml47S 64 k` and `ml47Bound 64 x`). -/
def tubrStageC : ℕ := 64

/-- Uniform scratch-buffer slot size `R / 64` (`R >>> 6`). -/
def tubrStageSlot (R : ℕ) : ℕ := R / 64

/-- Construct the `TubrMainIn` input bundle from a `StageIn` and scratch base address `sc`,
assigning `q` length `x.S.capN`, `iBuf` length `2 * T + 1`, `mb` length `4`, all remaining
scratch arrays length `R / 64`, and bump-pointer tank `[sc + 48 * sl, sc + 63 * sl)`. -/
def tubrStageMainIn (x : StageIn) (sc : ℕ) : TubrMainIn :=
  let sl := tubrStageSlot x.R
  let T := tubrEnumT (chipH x.k) (max 2 x.k)
  { G := x.G
    L := x.L
    S0 := x.S
    k := x.k
    r := 2
    hPtr := sc + 48 * sl
    tankRem := 15 * sl
    q := List.replicate x.S.capN 0
    l2a := List.replicate sl 0
    edgeIds := List.replicate sl 0
    lvBuf := List.replicate sl 0
    nodeMap := List.replicate sl 0
    qBuf := List.replicate sl 0
    iBuf := List.replicate (2 * T + 1) 0
    xBuf := List.replicate sl 0
    vOut := List.replicate sl 0
    bdOut := List.replicate sl 0
    cb := List.replicate sl 0
    mb := List.replicate 4 0
    qb := List.replicate sl 0
    out := List.replicate sl 0
    keys := List.replicate sl 0
    pVerts := List.replicate sl 0
    pOff := List.replicate sl 0
    pEdges := List.replicate sl 0
    ord := List.replicate sl 0
    tmp := List.replicate sl 0
    cnt := List.replicate sl 0
    vList := List.replicate sl 0
    accBuf := List.replicate sl 0
    off := List.replicate sl 0
    edges := List.replicate sl 0
    elig := List.replicate sl 0
    nodeOut := List.replicate sl 0
    gBdOut := List.replicate sl 0
    touched := List.replicate sl 0
    mapOut := List.replicate sl 0
    cBuf := List.replicate sl 0
    h0ToS := List.replicate sl 0
    qArr := List.replicate sl 0
    cBufS := List.replicate sl 0
    vOutS := List.replicate sl 0
    bdOutS := List.replicate sl 0 }

/-! ## Pure hypergraph and exponential domination lemmas -/

/-- Every vertex degree in a valid `HGState` is at most the number of active hyperedges. -/
lemma HGState.Valid.vDeg_le_numEdges {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    S.vDeg.getD v 0 ≤ S.numEdges := by
  rw [hV.vDeg_eq_card_incEdges hv, hV.numEdges_eq]
  exact Finset.card_filter_le _ _

/-- The number of hyperedges is at most the hypergraph size `‖G‖`. -/
lemma HGraph.edges_card_le_size (G : HGraph ℕ ℕ) : G.edges.card ≤ G.size := by
  unfold HGraph.size; wr_omega

/-- Helper: `2 ≤ k + 1` and `4 ≤ (k + 1) ^ 2` for `k ≥ 1`. -/
private lemma four_le_sq_succ {k : ℕ} (hk : 1 ≤ k) : 4 ≤ (k + 1) ^ 2 := by
  wr_nlinarith

/-- Helper: `(k + 1) ^ a ≤ (k + 1) ^ b` for `a ≤ b`. -/
private lemma pow_succ_mono {k a b : ℕ} (hab : a ≤ b) : (k + 1) ^ a ≤ (k + 1) ^ b :=
  Nat.pow_le_pow_right (by wr_omega) hab

lemma chipS_le_pow {k : ℕ} (hk : 1 ≤ k) : chipS k ≤ (k + 1) ^ (2 * k) := by
  unfold chipS
  simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
  calc k ^ (2 * k - 1) ≤ (k + 1) ^ (2 * k - 1) := Nat.pow_le_pow_left (by wr_omega) _
    _ ≤ (k + 1) ^ (2 * k) := pow_succ_mono (by wr_omega)

lemma chipH_le_pow {k : ℕ} (hk : 1 ≤ k) : chipH k ≤ (k + 1) ^ (2 * k + 1) := by
  unfold chipH chipU
  simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
  calc 2 * k ^ (2 * k) ≤ (k + 1) * (k + 1) ^ (2 * k) :=
        Nat.mul_le_mul (by wr_omega) (Nat.pow_le_pow_left (by wr_omega) _)
    _ = (k + 1) ^ (2 * k + 1) := by rw [pow_succ, mul_comm]

lemma chipH_add_two_le_pow {k : ℕ} (hk : 1 ≤ k) : chipH k + 2 ≤ (k + 1) ^ (2 * (k + 1)) := by
  have h1 := chipH_le_pow hk
  have h2 : 2 ≤ (k + 1) ^ (2 * k + 1) := by
    calc 2 ≤ (k + 1) ^ 1 := by simp; wr_omega
      _ ≤ (k + 1) ^ (2 * k + 1) := pow_succ_mono (by wr_omega)
  calc chipH k + 2 ≤ (k + 1) ^ (2 * k + 1) + (k + 1) ^ (2 * k + 1) := by wr_omega
    _ = 2 * (k + 1) ^ (2 * k + 1) := by ring
    _ ≤ (k + 1) * (k + 1) ^ (2 * k + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    _ = (k + 1) ^ (2 * (k + 1)) := by ring

/-- `6 * chipH k ≤ ml47S 64 k` for all `k ≥ 1`. -/
lemma six_chipH_le_ml47S {k : ℕ} (hk : 1 ≤ k) : 6 * chipH k ≤ ml47S tubrStageC k := by
  unfold ml47S tubrStageC
  have h6 : 6 ≤ (k + 1) ^ 3 := by
    calc 6 ≤ 2 ^ 3 := by decide
      _ ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by wr_omega) 3
  calc 6 * chipH k ≤ (k + 1) ^ 3 * (k + 1) ^ (2 * k + 1) :=
        Nat.mul_le_mul h6 (chipH_le_pow hk)
    _ = (k + 1) ^ (2 * k + 4) := by rw [← pow_add]; congr 1; wr_omega
    _ ≤ (k + 1) ^ (64 * (k + 1)) := pow_succ_mono (by wr_omega)

lemma tubrEnumEdgeBound_le_pow {k : ℕ} (hk : 1 ≤ k) :
    tubrEnumEdgeBound (chipH k) k ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := by
  unfold tubrEnumEdgeBound
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have h1 : (chipH k + 2) ^ (k + 1) ≤ (k + 1) ^ (2 * (k + 1) ^ 2) := by
    calc (chipH k + 2) ^ (k + 1)
        ≤ ((k + 1) ^ (2 * (k + 1))) ^ (k + 1) := Nat.pow_le_pow_left (chipH_add_two_le_pow hk) _
      _ = (k + 1) ^ (2 * (k + 1) ^ 2) := by rw [← pow_mul]; congr 1; ring
  calc 2 * (chipH k + 2) ^ (k + 1)
      ≤ (k + 1) ^ 1 * (k + 1) ^ (2 * (k + 1) ^ 2) := Nat.mul_le_mul (by simp; wr_omega) h1
    _ = (k + 1) ^ (1 + 2 * (k + 1) ^ 2) := (pow_add _ _ _).symm
    _ ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)

lemma tubrEnumT_le_pow {k : ℕ} (hk : 1 ≤ k) :
    tubrEnumT (chipH k) (max 2 k) ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := by
  unfold tubrEnumT
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have hr : max 2 k ≤ k + 1 := by wr_omega
  have h1 : (chipH k + 1) ^ max 2 k ≤ (k + 1) ^ (2 * (k + 1) ^ 2) := by
    calc (chipH k + 1) ^ max 2 k
        ≤ (chipH k + 2) ^ (k + 1) :=
          (Nat.pow_le_pow_left (by wr_omega) _).trans (Nat.pow_le_pow_right (by wr_omega) hr)
      _ ≤ ((k + 1) ^ (2 * (k + 1))) ^ (k + 1) := Nat.pow_le_pow_left (chipH_add_two_le_pow hk) _
      _ = (k + 1) ^ (2 * (k + 1) ^ 2) := by rw [← pow_mul]; congr 1; ring
  have h3 : 3 ≤ (k + 1) ^ 2 := by wr_omega
  calc 3 * (chipH k + 1) ^ max 2 k
      ≤ (k + 1) ^ 2 * (k + 1) ^ (2 * (k + 1) ^ 2) := Nat.mul_le_mul h3 h1
    _ = (k + 1) ^ (2 + 2 * (k + 1) ^ 2) := (pow_add _ _ _).symm
    _ ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)

lemma tubrMainFactor_le_pow {k : ℕ} (hk : 1 ≤ k) :
    10 ^ 7 * tubrMainFactor k 2 ≤ (k + 1) ^ (30 * (k + 1) ^ 2) := by
  unfold tubrMainFactor
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have hexp : 2 * k + 4 * max 2 k + 6 ≤ 12 * (k + 1) := by wr_omega
  have h1 : (chipH k + 2) ^ (2 * k + 4 * max 2 k + 6) ≤ (k + 1) ^ (24 * (k + 1) ^ 2) := by
    calc (chipH k + 2) ^ (2 * k + 4 * max 2 k + 6)
        ≤ (chipH k + 2) ^ (12 * (k + 1)) := Nat.pow_le_pow_right (by wr_omega) hexp
      _ ≤ ((k + 1) ^ (2 * (k + 1))) ^ (12 * (k + 1)) :=
          Nat.pow_le_pow_left (chipH_add_two_le_pow hk) _
      _ = (k + 1) ^ (24 * (k + 1) ^ 2) := by rw [← pow_mul]; congr 1; ring
  have h10 : 10 ^ 7 ≤ (k + 1) ^ (6 * (k + 1) ^ 2) := by
    calc 10 ^ 7 ≤ 2 ^ 24 := by decide
      _ ≤ (k + 1) ^ 24 := Nat.pow_le_pow_left (by wr_omega) 24
      _ ≤ (k + 1) ^ (6 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  calc 10 ^ 7 * (chipH k + 2) ^ (2 * k + 4 * max 2 k + 6)
      ≤ (k + 1) ^ (6 * (k + 1) ^ 2) * (k + 1) ^ (24 * (k + 1) ^ 2) := Nat.mul_le_mul h10 h1
    _ = (k + 1) ^ (30 * (k + 1) ^ 2) := by rw [← pow_add]; congr 1; ring

/-- The total running time of `tubrStage` (`tubrMainCost |E(G)| k 2 + 1000`) is bounded by
`ml47Bound 64 x`. -/
lemma tubrMainCost_add_le_ml47Bound (x : StageIn) (hk : 1 ≤ x.k) :
    tubrMainCost x.G.edges.card x.k 2 + 1000 ≤ ml47Bound tubrStageC x := by
  unfold ml47Bound tubrStageC
  have hsq : 4 ≤ (x.k + 1) ^ 2 := four_le_sq_succ hk
  have hE : x.G.edges.card + 1 ≤ x.G.size + 1 := Nat.add_le_add_right x.G.edges_card_le_size 1
  have hF := tubrMainFactor_le_pow hk
  have hC : tubrMainCost x.G.edges.card x.k 2 ≤
      (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * (x.G.size + 1) := by
    calc tubrMainCost x.G.edges.card x.k 2
        ≤ 10 ^ 7 * tubrMainFactor x.k 2 * (x.G.edges.card + 1) := tubrMainCost_le_factor
      _ ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * (x.G.size + 1) := Nat.mul_le_mul hF hE
  have h1000 : 1000 ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * (x.G.size + 1) := by
    calc 1000 ≤ 2 ^ 10 := by decide
      _ ≤ (x.k + 1) ^ 10 := Nat.pow_le_pow_left (by wr_omega) 10
      _ ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) := pow_succ_mono (by wr_omega)
      _ = (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * 1 := (mul_one _).symm
      _ ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * (x.G.size + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  calc tubrMainCost x.G.edges.card x.k 2 + 1000
      ≤ 2 * ((x.k + 1) ^ (30 * (x.k + 1) ^ 2) * (x.G.size + 1)) := by wr_omega
    _ = (2 * (x.k + 1) ^ (30 * (x.k + 1) ^ 2)) * (x.G.size + 1) := by ring
    _ ≤ ((x.k + 1) ^ 1 * (x.k + 1) ^ (30 * (x.k + 1) ^ 2)) * (x.G.size + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp; wr_omega))
    _ = (x.k + 1) ^ (1 + 30 * (x.k + 1) ^ 2) * (x.G.size + 1) := by rw [← pow_add]
    _ ≤ (x.k + 1) ^ (64 * (x.k + 1) ^ 2) * (x.G.size + 1) :=
        Nat.mul_le_mul_right _ (pow_succ_mono (by wr_omega))

/-- Uniform slot lower bound `U = (k + 1)^{60 (k + 1)^2} (‖G‖ + 1) ≤ R / 64`. -/
lemma stageU_le_slot (x : StageIn) (hk : 1 ≤ x.k)
    (hR : ml47Bound tubrStageC x + tubrStageC * (x.S.capSum + 1) ≤ x.R) :
    (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1) ≤ tubrStageSlot x.R := by
  unfold tubrStageSlot ml47Bound tubrStageC at *
  have hsq : 4 ≤ (x.k + 1) ^ 2 := four_le_sq_succ hk
  have h64 : 64 ≤ (x.k + 1) ^ (4 * (x.k + 1) ^ 2) := by
    calc 64 = 2 ^ 6 := by decide
      _ ≤ (x.k + 1) ^ 6 := Nat.pow_le_pow_left (by wr_omega) 6
      _ ≤ (x.k + 1) ^ (4 * (x.k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  have hmul : 64 * ((x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1)) ≤ x.R := by
    calc 64 * ((x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1))
        = (64 * (x.k + 1) ^ (60 * (x.k + 1) ^ 2)) * (x.G.size + 1) := by ring
      _ ≤ ((x.k + 1) ^ (4 * (x.k + 1) ^ 2) * (x.k + 1) ^ (60 * (x.k + 1) ^ 2)) * (x.G.size + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)
      _ = (x.k + 1) ^ (64 * (x.k + 1) ^ 2) * (x.G.size + 1) := by
          rw [← pow_add]; congr 2; ring
      _ ≤ x.R := by wr_omega
  wr_omega

/-- Auxiliary: `10 ^ 5 * (k + 1) ^ 2 * (‖G‖ + 1) ≤ (k + 1) ^ (20 * (k + 1) ^ 2) * (‖G‖ + 1)`. -/
private lemma poly_le_stageU {k s : ℕ} (hk : 1 ≤ k) :
    10 ^ 5 * (k + 1) ^ 2 * (s + 1) ≤ (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := by
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have h1 : 10 ^ 5 ≤ (k + 1) ^ 17 := by
    calc 10 ^ 5 ≤ 2 ^ 17 := by decide
      _ ≤ (k + 1) ^ 17 := Nat.pow_le_pow_left (by wr_omega) 17
  have h2 : 10 ^ 5 * (k + 1) ^ 2 ≤ (k + 1) ^ (60 * (k + 1) ^ 2) := by
    calc 10 ^ 5 * (k + 1) ^ 2 ≤ (k + 1) ^ 17 * (k + 1) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = (k + 1) ^ 19 := (pow_add _ _ _).symm
      _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  exact Nat.mul_le_mul_right _ h2

/-- Auxiliary: `3 * (‖G‖ + 1) * B * (T + 1) ≤ U`. -/
private lemma prod_BT_le_stageU {k s : ℕ} (hk : 1 ≤ k) :
    3 * (s + 1) * tubrEnumEdgeBound (chipH k) k * (tubrEnumT (chipH k) (max 2 k) + 1) ≤
      (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := by
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have hB := tubrEnumEdgeBound_le_pow hk
  have hT := tubrEnumT_le_pow hk
  have hT1 : tubrEnumT (chipH k) (max 2 k) + 1 ≤ 2 * (k + 1) ^ (3 * (k + 1) ^ 2) := by
    have h1 : 1 ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := Nat.one_le_pow _ _ (by wr_omega)
    wr_omega
  have h6 : 6 ≤ (k + 1) ^ 3 := by
    calc 6 ≤ 2 ^ 3 := by decide
      _ ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by wr_omega) 3
  have hcoeff : 3 * tubrEnumEdgeBound (chipH k) k * (tubrEnumT (chipH k) (max 2 k) + 1) ≤
      (k + 1) ^ (60 * (k + 1) ^ 2) := by
    calc 3 * tubrEnumEdgeBound (chipH k) k * (tubrEnumT (chipH k) (max 2 k) + 1)
        ≤ 3 * (k + 1) ^ (3 * (k + 1) ^ 2) * (2 * (k + 1) ^ (3 * (k + 1) ^ 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hB) hT1
      _ = 6 * ((k + 1) ^ (3 * (k + 1) ^ 2) * (k + 1) ^ (3 * (k + 1) ^ 2)) := by ring
      _ ≤ (k + 1) ^ 3 * (k + 1) ^ (6 * (k + 1) ^ 2) := by
          rw [← pow_add, show 3 * (k + 1) ^ 2 + 3 * (k + 1) ^ 2 = 6 * (k + 1) ^ 2 by ring]
          exact Nat.mul_le_mul_right _ h6
      _ = (k + 1) ^ (3 + 6 * (k + 1) ^ 2) := (pow_add _ _ _).symm
      _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  calc 3 * (s + 1) * tubrEnumEdgeBound (chipH k) k * (tubrEnumT (chipH k) (max 2 k) + 1)
      = (3 * tubrEnumEdgeBound (chipH k) k * (tubrEnumT (chipH k) (max 2 k) + 1)) * (s + 1) := by ring
    _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := Nat.mul_le_mul_right _ hcoeff

/-- Auxiliary: `3 * (‖G‖ + 1) * B * k ≤ U`. -/
private lemma prod_Bk_le_stageU {k s : ℕ} (hk : 1 ≤ k) :
    3 * (s + 1) * tubrEnumEdgeBound (chipH k) k * k ≤
      (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := by
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have hB := tubrEnumEdgeBound_le_pow hk
  have h3k : 3 * k ≤ (k + 1) ^ 3 := by
    have : 3 ≤ (k + 1) ^ 2 := by wr_omega
    calc 3 * k ≤ (k + 1) ^ 2 * (k + 1) := Nat.mul_le_mul this (by wr_omega)
      _ = (k + 1) ^ 3 := by ring
  have hcoeff : 3 * tubrEnumEdgeBound (chipH k) k * k ≤ (k + 1) ^ (60 * (k + 1) ^ 2) := by
    calc 3 * tubrEnumEdgeBound (chipH k) k * k
        = (3 * k) * tubrEnumEdgeBound (chipH k) k := by ring
      _ ≤ (k + 1) ^ 3 * (k + 1) ^ (3 * (k + 1) ^ 2) := Nat.mul_le_mul h3k hB
      _ = (k + 1) ^ (3 + 3 * (k + 1) ^ 2) := (pow_add _ _ _).symm
      _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  calc 3 * (s + 1) * tubrEnumEdgeBound (chipH k) k * k
      = (3 * tubrEnumEdgeBound (chipH k) k * k) * (s + 1) := by ring
    _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := Nat.mul_le_mul_right _ hcoeff

/-- Auxiliary: `chipS k + max 2 k * (2 * T + 1) + 100 ≤ U`. -/
private lemma chipS_T_le_stageU {k s : ℕ} (hk : 1 ≤ k) :
    chipS k + max 2 k * (2 * tubrEnumT (chipH k) (max 2 k) + 1) + 100 ≤
      (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := by
  have hsq : 4 ≤ (k + 1) ^ 2 := four_le_sq_succ hk
  have hS : chipS k ≤ (k + 1) ^ (3 * (k + 1) ^ 2) :=
    (chipS_le_pow hk).trans (pow_succ_mono (by wr_nlinarith))
  have hT := tubrEnumT_le_pow hk
  have h1 : 1 ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := Nat.one_le_pow _ _ (by wr_omega)
  have h100 : 100 ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := by
    calc 100 ≤ 2 ^ 7 := by decide
      _ ≤ (k + 1) ^ 7 := Nat.pow_le_pow_left (by wr_omega) 7
      _ ≤ (k + 1) ^ (3 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  have h2T : 2 * tubrEnumT (chipH k) (max 2 k) + 1 ≤ 3 * (k + 1) ^ (3 * (k + 1) ^ 2) := by wr_omega
  have hr : max 2 k ≤ k + 1 := by wr_omega
  have h3r : 3 * max 2 k ≤ (k + 1) ^ 3 := by
    have : 3 ≤ (k + 1) ^ 2 := by wr_omega
    calc 3 * max 2 k ≤ (k + 1) ^ 2 * (k + 1) := Nat.mul_le_mul this hr
      _ = (k + 1) ^ 3 := by ring
  have hmid : max 2 k * (2 * tubrEnumT (chipH k) (max 2 k) + 1) ≤ (k + 1) ^ (4 * (k + 1) ^ 2) := by
    calc max 2 k * (2 * tubrEnumT (chipH k) (max 2 k) + 1)
        ≤ max 2 k * (3 * (k + 1) ^ (3 * (k + 1) ^ 2)) := Nat.mul_le_mul_left _ h2T
      _ = (3 * max 2 k) * (k + 1) ^ (3 * (k + 1) ^ 2) := by ring
      _ ≤ (k + 1) ^ 3 * (k + 1) ^ (3 * (k + 1) ^ 2) := Nat.mul_le_mul_right _ h3r
      _ = (k + 1) ^ (3 + 3 * (k + 1) ^ 2) := (pow_add _ _ _).symm
      _ ≤ (k + 1) ^ (4 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  have hle4 : (k + 1) ^ (3 * (k + 1) ^ 2) ≤ (k + 1) ^ (4 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  have hsum : chipS k + max 2 k * (2 * tubrEnumT (chipH k) (max 2 k) + 1) + 100 ≤
      (k + 1) ^ (60 * (k + 1) ^ 2) := by
    calc chipS k + max 2 k * (2 * tubrEnumT (chipH k) (max 2 k) + 1) + 100
        ≤ 3 * (k + 1) ^ (4 * (k + 1) ^ 2) := by wr_omega
      _ ≤ (k + 1) ^ 2 * (k + 1) ^ (4 * (k + 1) ^ 2) := Nat.mul_le_mul_right _ (by wr_omega)
      _ = (k + 1) ^ (2 + 4 * (k + 1) ^ 2) := (pow_add _ _ _).symm
      _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) := pow_succ_mono (by wr_omega)
  calc chipS k + max 2 k * (2 * tubrEnumT (chipH k) (max 2 k) + 1) + 100
      ≤ (k + 1) ^ (60 * (k + 1) ^ 2) * 1 := by simpa using hsum
    _ ≤ (k + 1) ^ (60 * (k + 1) ^ 2) * (s + 1) := Nat.mul_le_mul_left _ (by wr_omega)

/-! ## `TubrMainIn.Ok` builder and postcondition bridge -/

/-- Build `TubrMainIn.Ok w` for `tubrStageMainIn x sc` from the stage preconditions. -/
lemma tubrStageMainIn_ok {w : ℕ} {x : StageIn} {sc : ℕ}
    (hk : 1 ≤ x.k) (hPre : ML47Pre x.G x.k x.S)
    (hAd : x.L.AddrsOk x.S w) (hCap : DwCaps w x.S x.M)
    (hBM : ml47Bound tubrStageC x ≤ x.M)
    (hR : ml47Bound tubrStageC x + tubrStageC * (x.S.capSum + 1) ≤ x.R)
    (hscR : sc + x.R < 2 ^ w) :
    (tubrStageMainIn x sc).Ok w := by
  wr_set sl := tubrStageSlot x.R
  wr_set mE := x.G.edges.card
  wr_set T := tubrEnumT (chipH x.k) (max 2 x.k)
  wr_set B := tubrEnumEdgeBound (chipH x.k) x.k
  wr_set U := (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1)
  have hU_sl : U ≤ sl := stageU_le_slot x hk hR
  have hsl_64 : 64 * sl ≤ x.R := by dsimp [sl, tubrStageSlot]; wr_omega
  have hR_w : x.R < 2 ^ w := by wr_omega
  have hcap_sl : x.S.capSum + 1 ≤ sl := by
    dsimp [sl, tubrStageSlot, tubrStageC] at hR ⊢; wr_omega
  have hcap_sum : x.S.capN + x.S.capTE + x.S.capA + x.S.hg.capV + x.S.hg.capE + x.S.hg.capI =
      x.S.capSum := rfl
  have hU_M : U ≤ x.M := by
    have h1 : U ≤ ml47Bound tubrStageC x := by
      unfold ml47Bound tubrStageC
      exact Nat.mul_le_mul_right _ (pow_succ_mono (by wr_omega))
    wr_omega
  have hmE_le : mE ≤ x.G.size := x.G.edges_card_le_size
  have hpoly : 10 ^ 5 * (x.k + 1) ^ 2 * (x.G.size + 1) ≤ U := poly_le_stageU hk
  have hBT : 3 * (x.G.size + 1) * B * (T + 1) ≤ U := prod_BT_le_stageU hk
  have hBk : 3 * (x.G.size + 1) * B * x.k ≤ U := prod_Bk_le_stageU hk
  have hST : chipS x.k + max 2 x.k * (2 * T + 1) + 100 ≤ U := chipS_T_le_stageU hk
  have hBT_mE : 3 * mE * B * T ≤ U := by
    calc 3 * mE * B * T ≤ 3 * (x.G.size + 1) * B * (T + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by wr_omega))) (by wr_omega)
      _ ≤ U := hBT
  have hBk_mE : 3 * mE * B * x.k ≤ U := by
    calc 3 * mE * B * x.k ≤ 3 * (x.G.size + 1) * B * x.k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by wr_omega)))
      _ ≤ U := hBk
  have hB_ge1 : 1 ≤ B := by
    dsimp [B, tubrEnumEdgeBound]
    have := Nat.one_le_pow (x.k + 1) (chipH x.k + 2) (by wr_omega); wr_omega
  have hT_ge1 : 1 ≤ T := by
    dsimp [T, tubrEnumT]
    have := Nat.one_le_pow (max 2 x.k) (chipH x.k + 1) (by wr_omega); wr_omega
  have hB_T1 : B * (T + 1) ≤ U := by
    calc B * (T + 1) = 1 * B * (T + 1) := by ring
      _ ≤ 3 * (x.G.size + 1) * B * (T + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by wr_omega))
      _ ≤ U := hBT
  have h3mEB : 3 * mE * B ≤ U := (Nat.le_mul_of_pos_right _ hk).trans hBk_mE
  have h3mEB1 : 3 * mE * B + 1 ≤ U := by
    have h1 : 1 ≤ 3 * (x.G.size + 1) * B := by wr_nlinarith only [hB_ge1]
    have h3 : 3 * mE * B ≤ 3 * (x.G.size + 1) * B * T := by
      calc 3 * mE * B ≤ 3 * mE * B * T := Nat.le_mul_of_pos_right _ hT_ge1
        _ ≤ 3 * (x.G.size + 1) * B * T :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by wr_omega)))
    have h4 : 3 * (x.G.size + 1) * B * (T + 1) =
        3 * (x.G.size + 1) * B * T + 3 * (x.G.size + 1) * B := by ring
    have h2 : 3 * mE * B + 1 ≤ 3 * (x.G.size + 1) * B * (T + 1) := by wr_omega
    exact h2.trans hBT
  wr_set P := (x.k + 1) ^ 2 * (x.G.size + 1)
  have hP_pos : 1 ≤ P := Nat.mul_pos (by wr_nlinarith only [hk]) (by wr_omega)
  have hpolyP : 10 ^ 5 * P ≤ U := by
    have : 10 ^ 5 * P = 10 ^ 5 * (x.k + 1) ^ 2 * (x.G.size + 1) := by dsimp [P]; ring
    wr_omega
  have hmE_P : mE ≤ P := by
    calc mE = 1 * mE := (one_mul _).symm
      _ ≤ (x.k + 1) ^ 2 * (x.G.size + 1) := Nat.mul_le_mul (by wr_nlinarith only [hk]) (by wr_omega)
  have hkmE_P : x.k * mE ≤ P := Nat.mul_le_mul (by wr_nlinarith only [hk]) (by wr_omega)
  have hkkmE_P : x.k * x.k * mE ≤ P := Nat.mul_le_mul (by wr_nlinarith only [hk]) (by wr_omega)
  have hrmE_P : (max 2 x.k + 1) * mE ≤ P := by
    have hmr : max 2 x.k + 1 ≤ (x.k + 1) ^ 2 := by
      have : max 2 x.k ≤ x.k + 1 := by wr_omega
      wr_nlinarith only [hk, this]
    exact Nat.mul_le_mul hmr (by wr_omega)
  have hkrmE_P : x.k * ((max 2 x.k + 1) * mE) ≤ 2 * P := by
    have h0 : x.k * (max 2 x.k + 1) ≤ 2 * (x.k + 1) ^ 2 := by
      have : max 2 x.k + 1 ≤ 2 * (x.k + 1) := by wr_omega
      wr_nlinarith only [hk, this]
    calc x.k * ((max 2 x.k + 1) * mE) = (x.k * (max 2 x.k + 1)) * mE := by ring
      _ ≤ (2 * (x.k + 1) ^ 2) * (x.G.size + 1) := Nat.mul_le_mul h0 (by wr_omega)
      _ = 2 * P := by dsimp [P]; ring
  have hlin1 : 3 * x.k * (450 * (max 2 x.k + 1) * mE + 750 * x.k * mE) + 100 ≤ U := by
    have hEq : 3 * x.k * (450 * (max 2 x.k + 1) * mE + 750 * x.k * mE) =
        1350 * (x.k * ((max 2 x.k + 1) * mE)) + 2250 * (x.k * x.k * mE) := by ring
    wr_omega
  have hlin2 : 3 * x.k * (18 * x.k * mE + 3 * (max 2 x.k + 1) * mE) + 10 ≤ U := by
    have hEq : 3 * x.k * (18 * x.k * mE + 3 * (max 2 x.k + 1) * mE) =
        54 * (x.k * x.k * mE) + 9 * (x.k * ((max 2 x.k + 1) * mE)) := by ring
    wr_omega
  have hlin3 : 3 * x.k * (9 * (max 2 x.k + 1) * mE + 6 * x.k * mE) ≤ U := by
    have hEq : 3 * x.k * (9 * (max 2 x.k + 1) * mE + 6 * x.k * mE) =
        27 * (x.k * ((max 2 x.k + 1) * mE)) + 18 * (x.k * x.k * mE) := by ring
    wr_omega
  have hlin4 : 18 * (max 2 x.k + 1) * mE + 18 * mE * x.k + 20 ≤ U := by
    have hEq : 18 * (max 2 x.k + 1) * mE + 18 * mE * x.k =
        18 * ((max 2 x.k + 1) * mE) + 18 * (x.k * mE) := by ring
    wr_omega
  have hlin5 : 81 * x.k * mE + 10 ≤ U := by
    have hEq : 81 * x.k * mE = 81 * (x.k * mE) := by ring
    wr_omega
  have hlin6 : 27 * x.k * x.k * mE ≤ U := by
    have hEq : 27 * x.k * x.k * mE = 27 * (x.k * x.k * mE) := by ring
    wr_omega
  have hlin7 : 27 * x.k * mE ≤ U := by
    have hEq : 27 * x.k * mE = 27 * (x.k * mE) := by ring
    wr_omega
  have hlin8 : 54 * x.k * mE + 10 ≤ U := by
    have hEq : 54 * x.k * mE = 54 * (x.k * mE) := by ring
    wr_omega
  have hlin9 : 9 * (max 2 x.k + 1) * mE + 1 ≤ U := by
    have hEq : 9 * (max 2 x.k + 1) * mE = 9 * ((max 2 x.k + 1) * mE) := by ring
    wr_omega
  have hlin10 : 6 * (max 2 x.k + 1) * mE + 6 * mE * x.k + 10 ≤ U := by
    have hEq : 6 * (max 2 x.k + 1) * mE + 6 * mE * x.k =
        6 * ((max 2 x.k + 1) * mE) + 6 * (x.k * mE) := by ring
    wr_omega
  have hlin11 : 3 * (max 2 x.k + 1) * mE + 3 * mE * x.k ≤ U := by
    have hEq : 3 * (max 2 x.k + 1) * mE + 3 * mE * x.k =
        3 * ((max 2 x.k + 1) * mE) + 3 * (x.k * mE) := by ring
    wr_omega
  have hlin12 : 3 * (max 2 x.k + 1) * mE ≤ U := by
    have hEq : 3 * (max 2 x.k + 1) * mE = 3 * ((max 2 x.k + 1) * mE) := by ring
    wr_omega
  have hlin13 : 450 * (max 2 x.k + 1) * mE + 750 * x.k * mE + 100 ≤ U := by
    have hEq : 450 * (max 2 x.k + 1) * mE + 750 * x.k * mE =
        450 * ((max 2 x.k + 1) * mE) + 750 * (x.k * mE) := by ring
    wr_omega
  have hlin14 : x.k ≤ U := by
    have : x.k ≤ P := by
      calc x.k ≤ (x.k + 1) ^ 2 := by wr_nlinarith only [hk]
        _ = (x.k + 1) ^ 2 * 1 := (mul_one _).symm
        _ ≤ P := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have h6mE1 : 6 * mE + 1 ≤ U := by wr_omega
  have h6h : 6 * chipH x.k + 10 ≤ U := by
    have hsq : 4 ≤ (x.k + 1) ^ 2 := four_le_sq_succ hk
    have h1 : 6 * chipH x.k ≤ (x.k + 1) ^ (4 * (x.k + 1)) := by
      have h6 : 6 ≤ (x.k + 1) ^ 3 := by
        calc 6 ≤ 2 ^ 3 := by decide
          _ ≤ (x.k + 1) ^ 3 := Nat.pow_le_pow_left (by wr_omega) 3
      calc 6 * chipH x.k ≤ (x.k + 1) ^ 3 * (x.k + 1) ^ (2 * x.k + 1) :=
            Nat.mul_le_mul h6 (chipH_le_pow hk)
        _ = (x.k + 1) ^ (2 * x.k + 4) := by rw [← pow_add]; congr 1; wr_omega
        _ ≤ (x.k + 1) ^ (4 * (x.k + 1)) := pow_succ_mono (by wr_omega)
    have h2 : (x.k + 1) ^ (4 * (x.k + 1)) ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) :=
      pow_succ_mono (by wr_nlinarith only [hk])
    have h3 : (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * 2 ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := by
      calc (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * 2
          ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) * (x.k + 1) := Nat.mul_le_mul_left _ (by wr_omega)
        _ = (x.k + 1) ^ (30 * (x.k + 1) ^ 2 + 1) := (pow_succ _ _).symm
        _ ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := pow_succ_mono (by wr_omega)
    have h4 : 10 ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) := by
      calc 10 ≤ 2 ^ 4 := by decide
        _ ≤ (x.k + 1) ^ 4 := Nat.pow_le_pow_left (by wr_omega) 4
        _ ≤ (x.k + 1) ^ (30 * (x.k + 1) ^ 2) := pow_succ_mono (by wr_omega)
    have h5 : 6 * chipH x.k + 10 ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) := by wr_omega
    calc 6 * chipH x.k + 10 ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * 1 := by simpa using h5
      _ ≤ U := Nat.mul_le_mul_left _ (by wr_omega)
  have hch_ge2 : 2 ≤ chipH x.k := by
    unfold chipH chipU
    simp only [show x.k ≠ 0 by wr_omega, ↓reduceIte]
    have := Nat.one_le_pow (2 * x.k) x.k hk; wr_omega
  have hHGV : x.S.hg.Valid := by
    obtain ⟨_, _, _, hVA, _, _⟩ := hPre
    exact hVA.valid.hg_valid
  have h2T1_le : 2 * T + 1 ≤ max 2 x.k * (2 * T + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hrET_le : max 2 x.k * T ≤ max 2 x.k * (2 * T + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  -- Direct word-size and buffer-length bounds without heavy `omega` contexts
  have hU_lt : U + 10 < 2 ^ w := by
    have : U ≤ sl := hU_sl
    have : 100 ≤ U := by wr_omega
    wr_omega
  have h2U_lt : 2 * U < 2 ^ w := by
    have : U ≤ sl := hU_sl
    wr_omega
  have hT1_U : T + 1 ≤ U := by wr_omega
  have hmax2T_U : max 2 T ≤ U := by wr_omega
  have hr2T_U : max 2 x.k * (2 * T + 1) ≤ U := by wr_omega
  have hvl_U : chipS x.k + max 2 x.k * T ≤ U := by wr_omega
  have hmo_U : max (3 * mE) (max 2 T) ≤ U := Nat.max_le.mpr ⟨by wr_omega, hmax2T_U⟩
  have h100_sl : 100 ≤ sl := by wr_omega
  have hwTank_p : sc + 48 * sl + 15 * sl + 100 < 2 ^ w := by wr_omega
  have hwN_p : x.S.capN + 2 < 2 ^ w := by wr_omega
  have hwTE_p : 2 * (x.S.capTE + 2) < 2 ^ w := by wr_omega
  have hwA_p : x.S.capA + 2 < 2 ^ w := by wr_omega
  have hwV_p : x.S.hg.capV + 2 < 2 ^ w := by wr_omega
  have hwE_p : x.S.hg.capE + 2 < 2 ^ w := by wr_omega
  have hwI_p : x.S.hg.capI + 2 < 2 ^ w := by wr_omega
  have hwOut_p : sl + 2 < 2 ^ w := by wr_omega
  have h3mE_U : 3 * mE ≤ U := by wr_omega
  have h3mE1_U : 3 * mE + 1 ≤ U := by wr_omega
  have h6mE_U : 6 * mE ≤ U := by wr_omega
  refine {
    hk := hk
    hnorm := hPre.2.2.1
    hmult := hPre.1
    hrk := hPre.2.1
    hr3 := by dsimp [tubrStageMainIn]; wr_omega
    hPre := hPre.2.2.2
    hAd := hAd
    capN := (Nat.add_le_add_left (hlin7.trans hU_M) _).trans hCap.nCap
    capTE := (Nat.add_le_add_left (hlin7.trans hU_M) _).trans hCap.teCap
    capA := (Nat.add_le_add_left (hlin6.trans hU_M) _).trans hCap.aCap
    capV := (Nat.add_le_add_left (hlin3.trans hU_M) _).trans hCap.vCap
    capE := (Nat.add_le_add_left ((Nat.le_trans (Nat.le_add_right _ 10) hlin5).trans hU_M) _).trans hCap.eCap
    capI := (Nat.add_le_add_left ((Nat.le_trans (Nat.le_add_right _ 10) hlin2).trans hU_M) _).trans hCap.iCap
    tank := (Nat.le_trans (Nat.le_add_right _ 100) hlin1).trans (hU_sl.trans (Nat.le_mul_of_pos_left sl (by decide)))
    hqL := List.length_replicate
    hl2aL := (hlin12.trans hU_sl).trans_eq List.length_replicate.symm
    heiL := (h3mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    hlvL := (hlin12.trans hU_sl).trans_eq List.length_replicate.symm
    hnmL := (h6mE1.trans hU_sl).trans_eq List.length_replicate.symm
    hqbL := (h6mE1.trans hU_sl).trans_eq List.length_replicate.symm
    hiBufL := List.length_replicate.symm.le
    hxBufL := (hlin14.trans hU_sl).trans_eq List.length_replicate.symm
    hvO_lc := by
      simp only [tubrStageMainIn, List.length_replicate]
      exact hr2T_U.trans hU_sl
    hbO_lc := by
      simp only [tubrStageMainIn, List.length_replicate]
      exact hr2T_U.trans hU_sl
    hvO_sf := (hlin12.trans hU_sl).trans_eq List.length_replicate.symm
    hbO_sf := (hlin12.trans hU_sl).trans_eq List.length_replicate.symm
    hcbL := (hT1_U.trans hU_sl).trans_eq List.length_replicate.symm
    hmbL := List.length_replicate
    hqLcL := (hT1_U.trans hU_sl).trans_eq List.length_replicate.symm
    houtL := (hB_T1.trans hU_sl).trans_eq List.length_replicate.symm
    hkeysL := (hBk_mE.trans hU_sl).trans_eq List.length_replicate.symm
    hpvL := (h3mEB.trans hU_sl).trans_eq List.length_replicate.symm
    hpoffL := (h3mEB1.trans hU_sl).trans_eq List.length_replicate.symm
    hpeL := (hBT_mE.trans hU_sl).trans_eq List.length_replicate.symm
    hordL := (h3mEB.trans hU_sl).trans_eq List.length_replicate.symm
    htmpL := (h3mEB.trans hU_sl).trans_eq List.length_replicate.symm
    hcntL := (hlin9.trans hU_sl).trans_eq List.length_replicate.symm
    hvlL := (hvl_U.trans hU_sl).trans_eq List.length_replicate.symm
    haccL := (h3mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    hoffL := (h3mE1_U.trans hU_sl).trans_eq List.length_replicate.symm
    hedgesL := (h3mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    heligL := (h3mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    hnoL := (h3mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    hgbdL := (hlin11.trans hU_sl).trans_eq List.length_replicate.symm
    htcL := ((Nat.le_trans (Nat.le_add_right _ 10) hlin10).trans hU_sl).trans_eq List.length_replicate.symm
    hmoL := (hmo_U.trans hU_sl).trans_eq List.length_replicate.symm
    hcBufL := (hmax2T_U.trans hU_sl).trans_eq List.length_replicate.symm
    hh0ToSL := (h6mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    hqArrL := (h6mE_U.trans hU_sl).trans_eq List.length_replicate.symm
    hcBufSL := (hmax2T_U.trans hU_sl).trans_eq List.length_replicate.symm
    hvOSL := (hlin11.trans hU_sl).trans_eq List.length_replicate.symm
    hbOSL := (hlin11.trans hU_sl).trans_eq List.length_replicate.symm
    wTank := hwTank_p
    wN := hwN_p
    wTE := hwTE_p
    wA := hwA_p
    wV := hwV_p
    wE := hwE_p
    wI := hwI_p
    wNum := by
      have h1 : x.S.hg.numEdges + 54 * x.k * mE + 10 ≤ x.S.hg.numEdges + x.M + 4 := by
        have := hlin8.trans hU_M; wr_omega
      exact lt_of_le_of_lt h1 hCap.wNum
    wTot := lt_of_le_of_lt (Nat.add_le_add_left (hlin2.trans hU_M) _)
      (by have := hCap.wTot; exact this)
    wDeg := by
      intro lv hlv
      have hdeg := hHGV.vDeg_le_numEdges hlv
      have h1 : x.S.hg.vDeg.getD lv 0 + 81 * x.k * mE + 10 ≤ x.S.hg.numEdges + x.M + 4 := by
        have := hlin5.trans hU_M; wr_omega
      exact lt_of_le_of_lt h1 hCap.wNum
    wH6 := lt_of_le_of_lt h6h (lt_trans (Nat.lt_add_of_pos_right (by decide)) hU_lt)
    wTankSz := lt_of_le_of_lt hlin13 (lt_trans (Nat.lt_add_of_pos_right (by decide)) hU_lt)
    wSZ := lt_of_le_of_lt hlin4 (lt_trans (Nat.lt_add_of_pos_right (by decide)) hU_lt)
    wIBuf := by
      simp only [tubrStageMainIn, List.length_replicate]
      exact lt_of_le_of_lt (Nat.add_le_add_right (h2T1_le.trans hr2T_U) 2)
        (lt_of_le_of_lt (Nat.add_le_add_left (by decide) U) hU_lt)
    wOut := by
      simp only [tubrStageMainIn, List.length_replicate]
      exact hwOut_p
    wRT := lt_of_le_of_lt (Nat.add_le_add_right hvl_U 2)
      (lt_of_le_of_lt (Nat.add_le_add_left (by decide) U) hU_lt)
    wM := lt_of_le_of_lt (Nat.add_le_add_right h3mEB 2)
      (lt_of_le_of_lt (Nat.add_le_add_left (by decide) U) hU_lt)
    wMk := lt_of_le_of_lt (Nat.add_le_add_right hBk_mE 2)
      (lt_of_le_of_lt (Nat.add_le_add_left (by decide) U) hU_lt)
    wP := lt_of_le_of_lt (Nat.add_le_add_right hBT_mE 2)
      (lt_of_le_of_lt (Nat.add_le_add_left (by decide) U) hU_lt)
    wDS := by
      have h1 : max 2 T + 6 * (max 2 x.k + 1) * mE + 6 * mE * x.k + 10 ≤ 2 * U := by
        have : max 2 T ≤ U := hmax2T_U
        have : 6 * (max 2 x.k + 1) * mE + 6 * mE * x.k + 10 ≤ U := hlin10
        wr_omega
      exact lt_of_le_of_lt h1 h2U_lt
    w28 := lt_trans (by decide : 28 < 100) (lt_of_le_of_lt h100_sl (by wr_omega)) }

/-- Convert the postcondition of `tubrMainSpec` (`TubrDone`, `AddrsOk`, `MainPoolInv`) into the
stage postcondition (`ML47Post` with bound `ml47S 64 k` and `DwRes` with bound `ml47Bound 64 x`). -/
lemma tubrStage_post_ok {w : ℕ} {x : StageIn} {sc hPtr' : ℕ} {S' : SBDState}
    (hk : 1 ≤ x.k) (hDone : TubrDone x.G x.k S') (hAd' : x.L.AddrsOk S' w)
    (hPool : MainPoolInv (tubrStageMainIn x sc) (3 * x.k) S' hPtr') :
    ML47Post x.G x.k (ml47S tubrStageC x.k) S' ∧ DwRes x.L w x.S (ml47Bound tubrStageC x) S' := by
  have hPost : ML47Post x.G x.k (ml47S tubrStageC x.k) S' := by
    obtain ⟨hVA, hDWL, hUnbr⟩ := hDone
    refine ⟨hVA, hDWL, fun t ht => ?_⟩
    exact (hUnbr t ht).mono (six_chipH_le_ml47S hk) le_rfl (Subset.refl _)
  have hRes : DwRes x.L w x.S (ml47Bound tubrStageC x) S' := by
    wr_set B := ml47Bound tubrStageC x
    wr_set P := (x.k + 1) ^ 2 * (x.G.size + 1)
    have hmE_le : x.G.edges.card ≤ x.G.size := x.G.edges_card_le_size
    have hU_le : (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1) ≤ B := by
      unfold B ml47Bound tubrStageC
      exact Nat.mul_le_mul_right _ (pow_succ_mono (by wr_omega))
    have hpolyP : 10 ^ 5 * P ≤ B := by
      have h1 : 10 ^ 5 * P = 10 ^ 5 * (x.k + 1) ^ 2 * (x.G.size + 1) := by dsimp [P]; ring
      have h2 := (poly_le_stageU (s := x.G.size) hk).trans hU_le
      wr_omega
    have hkmE_P : x.k * x.G.edges.card ≤ P := Nat.mul_le_mul (by wr_nlinarith only [hk]) (by wr_omega)
    have hkkmE_P : x.k * x.k * x.G.edges.card ≤ P := Nat.mul_le_mul (by wr_nlinarith only [hk]) (by wr_omega)
    have hkrmE_P : x.k * ((max 2 x.k + 1) * x.G.edges.card) ≤ 2 * P := by
      have h0 : x.k * (max 2 x.k + 1) ≤ 2 * (x.k + 1) ^ 2 := by
        have : max 2 x.k + 1 ≤ 2 * (x.k + 1) := by wr_omega
        wr_nlinarith only [hk, this]
      calc x.k * ((max 2 x.k + 1) * x.G.edges.card) = (x.k * (max 2 x.k + 1)) * x.G.edges.card := by ring
        _ ≤ (2 * (x.k + 1) ^ 2) * (x.G.size + 1) := Nat.mul_le_mul h0 (by wr_omega)
        _ = 2 * P := by dsimp [P]; ring
    have hcap := hPool.caps
    have h1 : 3 * x.k * (9 * x.G.edges.card) ≤ B := by
      have : 3 * x.k * (9 * x.G.edges.card) = 27 * (x.k * x.G.edges.card) := by ring
      wr_omega
    have h2 : 3 * x.k * (9 * x.k * x.G.edges.card) ≤ B := by
      have : 3 * x.k * (9 * x.k * x.G.edges.card) = 27 * (x.k * x.k * x.G.edges.card) := by ring
      wr_omega
    have h3 : 3 * x.k * (9 * (max 2 x.k + 1) * x.G.edges.card + 6 * x.k * x.G.edges.card) ≤ B := by
      have : 3 * x.k * (9 * (max 2 x.k + 1) * x.G.edges.card + 6 * x.k * x.G.edges.card) =
          27 * (x.k * ((max 2 x.k + 1) * x.G.edges.card)) + 18 * (x.k * x.k * x.G.edges.card) := by ring
      wr_omega
    have h4 : 3 * x.k * (27 * x.G.edges.card) ≤ B := by
      have : 3 * x.k * (27 * x.G.edges.card) = 81 * (x.k * x.G.edges.card) := by ring
      wr_omega
    have h5 : 3 * x.k * (18 * x.k * x.G.edges.card + 3 * (max 2 x.k + 1) * x.G.edges.card) ≤ B := by
      have : 3 * x.k * (18 * x.k * x.G.edges.card + 3 * (max 2 x.k + 1) * x.G.edges.card) =
          54 * (x.k * x.k * x.G.edges.card) + 9 * (x.k * ((max 2 x.k + 1) * x.G.edges.card)) := by ring
      wr_omega
    have h6 : 3 * x.k * (18 * x.G.edges.card) ≤ B := by
      have : 3 * x.k * (18 * x.G.edges.card) = 54 * (x.k * x.G.edges.card) := by ring
      wr_omega
    have hN := hPool.nodeNext; have hTE := hPool.teNext; have hA := hPool.adhNext
    have hV := hPool.vNext; have hE := hPool.edgeNext; have hI := hPool.incNext
    have hNum := hPool.numEdges; have hTot := hPool.totalInc
    dsimp [tubrStageMainIn] at hcap hN hTE hA hV hE hI hNum hTot
    exact ⟨hAd', hcap.2.1, hcap.2.2.1, hcap.2.2.2.2.1, hcap.2.2.2.2.2.1, hcap.2.2.2.2.2.2,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hcap.1⟩
  exact ⟨hPost, hRes⟩

/-! ## Separation-logic tank slicing and scratch disposal -/

/-- Exact splitting of `Assn.tank` into two adjacent tanks. -/
lemma tank_split_add (h a b : ℕ) :
    Assn.tank h (a + b) = Assn.tank h a * Assn.tank (h + a) b := by
  simp only [Assn.tank, Assn.free_add', Nat.cast_add, Assn.credits_add]
  ac_rfl

/-- Extract a zero-initialized array of length `m ≤ n` from a tank of size `n`, discarding the
remaining cells and credits into `Assn.gc`. -/
lemma tank_to_list {h n m : ℕ} (hnm : m ≤ n) :
    Assn.tank h n ≤ Assn.list h (List.replicate m 0) * Assn.gc := by
  have hEq : n = m + (n - m) := by wr_omega
  rw [hEq]
  calc Assn.tank h (m + (n - m))
      ≤ Assn.list h (List.replicate m 0) * Assn.tank (h + m) (n - m) * Assn.gc :=
        Assn.tank_take h m (n - m)
    _ = Assn.list h (List.replicate m 0) * (Assn.tank (h + m) (n - m) * Assn.gc) := by
        rw [mul_assoc]
    _ ≤ Assn.list h (List.replicate m 0) * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl ((Assn.noDebt_tank _ _).mul Assn.noDebt_gc)

/-- Extract 1 zero word from a tank of size `n ≥ 1`. -/
private lemma tank_to_one {h n : ℕ} (hn : 1 ≤ n) :
    Assn.tank h n ≤ (h ↦ 0) * Assn.gc := by
  have h1 := tank_to_list (h := h) hn
  simpa [List.replicate, Assn.list] using h1

/-- Extract 2 zero words from a tank of size `n ≥ 2`. -/
private lemma tank_to_two {h n : ℕ} (hn : 2 ≤ n) :
    Assn.tank h n ≤ ((h ↦ 0) * (h + 1 ↦ 0)) * Assn.gc := by
  have h1 := tank_to_list (h := h) hn
  simpa [List.replicate, Assn.list, mul_assoc] using h1

/-- Extract 3 zero words from a tank of size `n ≥ 3`. -/
private lemma tank_to_three {h n : ℕ} (hn : 3 ≤ n) :
    Assn.tank h n ≤ (((h ↦ 0) * (h + 1 ↦ 0)) * (h + 2 ↦ 0)) * Assn.gc := by
  have h1 := tank_to_list (h := h) hn
  simpa [List.replicate, Assn.list, mul_assoc, Nat.add_assoc] using h1

/-- Left-associated induction step for peeling one slot off a tank. -/
private lemma tank_peel_right {h m sl : ℕ} {P Q : Assn}
    (hP : Assn.tank h m ≤ P * Assn.gc)
    (hQ : Assn.tank (h + m) sl ≤ Q * Assn.gc) :
    Assn.tank h (m + sl) ≤ (P * Q) * Assn.gc := by
  rw [tank_split_add]
  calc Assn.tank h m * Assn.tank (h + m) sl
      ≤ (P * Assn.gc) * (Q * Assn.gc) := Assn.mul_le_mul_of_le hP hQ
    _ = (P * Q) * (Assn.gc * Assn.gc) := by ac_rfl
    _ ≤ (P * Q) * Assn.gc := Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_gc.mul Assn.noDebt_gc)

/-- Peel a 2-word cell pair while keeping left-associativity `((P * (a ↦ 0)) * (a + 1 ↦ 0))`. -/
private lemma tank_peel_two {h m sl : ℕ} {P : Assn} (hsl : 2 ≤ sl)
    (hP : Assn.tank h m ≤ P * Assn.gc) :
    Assn.tank h (m + sl) ≤ ((P * (h + m ↦ 0)) * (h + m + 1 ↦ 0)) * Assn.gc := by
  have h1 := tank_peel_right hP (tank_to_two (h := h + m) hsl)
  simpa only [mul_assoc] using h1

/-- Peel a 3-word cell triple while keeping left-associativity. -/
private lemma tank_peel_three {h m sl : ℕ} {P : Assn} (hsl : 3 ≤ sl)
    (hP : Assn.tank h m ≤ P * Assn.gc) :
    Assn.tank h (m + sl) ≤ (((P * (h + m ↦ 0)) * (h + m + 1 ↦ 0)) * (h + m + 2 ↦ 0)) * Assn.gc := by
  have h1 := tank_peel_right hP (tank_to_three (h := h + m) hsl)
  simpa only [mul_assoc] using h1

/-- Slice the stage scratch tank `Assn.tank sc x.R` into the bump-pointer tank
`Assn.tank (sc + 48 * sl) (15 * sl)` plus `tubrMainScrAssn` on the 48 uniform slots
`sc, sc + sl, …, sc + 47 * sl` (with `emP` placed in slot 7 and `iP .. qLcP` in slots 8..16 so
that the factors of `tubrMainScrAssn` match slots `0, 1, …, 47` in order). -/
lemma tank_split_tubrMain (x : StageIn) (sc : ℕ) (hk : 1 ≤ x.k)
    (hR : ml47Bound tubrStageC x + tubrStageC * (x.S.capSum + 1) ≤ x.R) :
    let sl := tubrStageSlot x.R
    let I := tubrStageMainIn x sc
    Assn.tank sc x.R ≤
      Assn.tank I.hPtr I.tankRem *
      tubrMainScrAssn
        sc (sc + 1 * sl) (sc + 2 * sl) (sc + 3 * sl) (sc + 4 * sl) (sc + 5 * sl) (sc + 6 * sl)
        (sc + 8 * sl) (sc + 9 * sl) (sc + 10 * sl) (sc + 11 * sl) (sc + 12 * sl) (sc + 13 * sl)
        (sc + 14 * sl) (sc + 15 * sl) (sc + 16 * sl) (sc + 7 * sl) (sc + 17 * sl) (sc + 18 * sl)
        (sc + 19 * sl) (sc + 20 * sl) (sc + 21 * sl) (sc + 22 * sl) (sc + 23 * sl)
        (sc + 24 * sl) (sc + 25 * sl) (sc + 26 * sl) (sc + 27 * sl) (sc + 28 * sl) (sc + 29 * sl)
        (sc + 30 * sl) (sc + 31 * sl) (sc + 32 * sl) (sc + 33 * sl)
        (sc + 34 * sl) (sc + 35 * sl) (sc + 36 * sl) (sc + 37 * sl) (sc + 38 * sl) (sc + 39 * sl)
        (sc + 40 * sl)
        (sc + 41 * sl) (sc + 42 * sl) (sc + 43 * sl) (sc + 44 * sl) (sc + 45 * sl) (sc + 46 * sl)
        (sc + 47 * sl)
        I.S0.hg.capV I.G.edges.card I.k
        I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
        I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out
        I.keys I.pVerts I.pOff I.pEdges I.ord I.tmp I.cnt I.vList I.accBuf I.off I.edges I.elig
        I.nodeOut I.gBdOut I.touched I.mapOut I.cBuf I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 *
      Assn.gc := by
  intro sl I
  wr_set U := (x.k + 1) ^ (60 * (x.k + 1) ^ 2) * (x.G.size + 1)
  have hU_sl : U ≤ sl := stageU_le_slot x hk hR
  have hsl_64 : 64 * sl ≤ x.R := by dsimp [sl, tubrStageSlot]; wr_omega
  have hcap_sl : x.S.capSum + 1 ≤ sl := by
    dsimp [sl, tubrStageSlot, tubrStageC] at hR ⊢; wr_omega
  have hcap_sum : x.S.capN + x.S.capTE + x.S.capA + x.S.hg.capV + x.S.hg.capE + x.S.hg.capI =
      x.S.capSum := rfl
  have hmE_le : x.G.edges.card ≤ x.G.size := x.G.edges_card_le_size
  have hpoly : 10 ^ 5 * (x.k + 1) ^ 2 * (x.G.size + 1) ≤ U := poly_le_stageU hk
  have hST : chipS x.k + max 2 x.k * (2 * tubrEnumT (chipH x.k) (max 2 x.k) + 1) + 100 ≤ U :=
    chipS_T_le_stageU hk
  have hcapN : x.S.capN ≤ sl := by wr_omega
  have hcapV : x.S.hg.capV ≤ sl := by wr_omega
  have h12mE : 12 * x.G.edges.card ≤ sl := by
    have : 12 * x.G.edges.card ≤ 10 ^ 5 * (x.k + 1) ^ 2 * (x.G.size + 1) :=
      Nat.mul_le_mul (by wr_nlinarith only [hk]) (by wr_omega)
    wr_omega
  have h3mE : 3 * x.G.edges.card ≤ sl := by wr_omega
  have hiBuf : 2 * tubrEnumT (chipH x.k) (max 2 x.k) + 1 ≤ sl := by
    have : 2 * tubrEnumT (chipH x.k) (max 2 x.k) + 1 ≤
        max 2 x.k * (2 * tubrEnumT (chipH x.k) (max 2 x.k) + 1) :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hch2 : chipH x.k + 1 + 1 ≤ sl := by
    have hsq : 4 ≤ (x.k + 1) ^ 2 := four_le_sq_succ hk
    have h1 := chipH_add_two_le_pow hk
    have h2 : (x.k + 1) ^ (2 * (x.k + 1)) ≤ (x.k + 1) ^ (60 * (x.k + 1) ^ 2) :=
      pow_succ_mono (by wr_nlinarith only [hk])
    have h3 : (x.k + 1) ^ (60 * (x.k + 1) ^ 2) ≤ U := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_omega
  have hsl4 : 4 ≤ sl := by wr_omega
  have hsl3 : 3 ≤ sl := by wr_omega
  have hsl2 : 2 ≤ sl := by wr_omega
  have hsl1 : 1 ≤ sl := by wr_omega
  -- Peel slots 0 through 47 sequentially into left-associated `tubrMainScrAssn`
  have s0 : Assn.tank sc (1 * sl) ≤ Assn.list sc I.q * Assn.gc := by
    simpa only [one_mul, I, tubrStageMainIn] using tank_to_list (h := sc) hcapN
  have s1 : Assn.tank sc (2 * sl) ≤
      (Assn.list sc I.q * Assn.list (sc + 1 * sl) I.l2a) * Assn.gc := by
    rw [show 2 * sl = 1 * sl + sl by ring]
    exact tank_peel_right s0 (tank_to_list (h := sc + 1 * sl) le_rfl)
  have s2 : Assn.tank sc (3 * sl) ≤
      (Assn.list sc I.q * Assn.list (sc + 1 * sl) I.l2a * Assn.list (sc + 2 * sl) I.edgeIds) *
        Assn.gc := by
    rw [show 3 * sl = 2 * sl + sl by ring]
    exact tank_peel_right s1 (tank_to_list (h := sc + 2 * sl) le_rfl)
  have s3 := tank_peel_right s2 (tank_to_list (h := sc + 3 * sl) (m := sl) le_rfl)
  rw [show 3 * sl + sl = 4 * sl by ring] at s3
  have s4 := tank_peel_right s3 (tank_to_list (h := sc + 4 * sl) hcapV)
  rw [show 4 * sl + sl = 5 * sl by ring] at s4
  have s5 := tank_peel_right s4 (tank_to_list (h := sc + 5 * sl) (m := sl) le_rfl)
  rw [show 5 * sl + sl = 6 * sl by ring] at s5
  have s6 := tank_peel_right s5 (tank_to_list (h := sc + 6 * sl) (m := sl) le_rfl)
  rw [show 6 * sl + sl = 7 * sl by ring] at s6
  have s7 := tank_peel_right s6 (tank_to_list (h := sc + 7 * sl) h12mE)
  rw [show 7 * sl + sl = 8 * sl by ring] at s7
  have s8 := tank_peel_right s7 (tank_to_list (h := sc + 8 * sl) hiBuf)
  rw [show 8 * sl + sl = 9 * sl by ring] at s8
  have s9 := tank_peel_right s8 (tank_to_list (h := sc + 9 * sl) (m := sl) le_rfl)
  rw [show 9 * sl + sl = 10 * sl by ring] at s9
  have s10 := tank_peel_right s9 (tank_to_list (h := sc + 10 * sl) (m := sl) le_rfl)
  rw [show 10 * sl + sl = 11 * sl by ring] at s10
  have s11 := tank_peel_right s10 (tank_to_list (h := sc + 11 * sl) (m := sl) le_rfl)
  rw [show 11 * sl + sl = 12 * sl by ring] at s11
  have s12 := tank_peel_two hsl2 s11
  rw [show 12 * sl + sl = 13 * sl by ring] at s12
  have s13 := tank_peel_right s12 (tank_to_list (h := sc + 13 * sl) (m := sl) le_rfl)
  rw [show 13 * sl + sl = 14 * sl by ring] at s13
  have s14 := tank_peel_right s13 (tank_to_list (h := sc + 14 * sl) hch2)
  rw [show 14 * sl + sl = 15 * sl by ring] at s14
  have s15 := tank_peel_right s14 (tank_to_list (h := sc + 15 * sl) hsl4)
  rw [show 15 * sl + sl = 16 * sl by ring] at s15
  have s16 := tank_peel_right s15 (tank_to_list (h := sc + 16 * sl) (m := sl) le_rfl)
  rw [show 16 * sl + sl = 17 * sl by ring] at s16
  have s17 := tank_peel_right s16 (tank_to_list (h := sc + 17 * sl) (m := sl) le_rfl)
  rw [show 17 * sl + sl = 18 * sl by ring] at s17
  have s18 := tank_peel_right s17 (tank_to_one (h := sc + 18 * sl) hsl1)
  rw [show 18 * sl + sl = 19 * sl by ring] at s18
  have s19 := tank_peel_right s18 (tank_to_list (h := sc + 19 * sl) (m := sl) le_rfl)
  rw [show 19 * sl + sl = 20 * sl by ring] at s19
  have s20 := tank_peel_right s19 (tank_to_list (h := sc + 20 * sl) (m := sl) le_rfl)
  rw [show 20 * sl + sl = 21 * sl by ring] at s20
  have s21 := tank_peel_right s20 (tank_to_list (h := sc + 21 * sl) (m := sl) le_rfl)
  rw [show 21 * sl + sl = 22 * sl by ring] at s21
  have s22 := tank_peel_right s21 (tank_to_list (h := sc + 22 * sl) (m := sl) le_rfl)
  rw [show 22 * sl + sl = 23 * sl by ring] at s22
  have s23 := tank_peel_two hsl2 s22
  rw [show 23 * sl + sl = 24 * sl by ring] at s23
  have s24 := tank_peel_right s23 (tank_to_list (h := sc + 24 * sl) (m := sl) le_rfl)
  rw [show 24 * sl + sl = 25 * sl by ring] at s24
  have s25 := tank_peel_right s24 (tank_to_list (h := sc + 25 * sl) (m := sl) le_rfl)
  rw [show 25 * sl + sl = 26 * sl by ring] at s25
  have s26 := tank_peel_right s25 (tank_to_list (h := sc + 26 * sl) (m := sl) le_rfl)
  rw [show 26 * sl + sl = 27 * sl by ring] at s26
  have s27 := tank_peel_right s26 (tank_to_list (h := sc + 27 * sl) h3mE)
  rw [show 27 * sl + sl = 28 * sl by ring] at s27
  have s28 := tank_peel_right s27 (tank_to_list (h := sc + 28 * sl) (m := sl) le_rfl)
  rw [show 28 * sl + sl = 29 * sl by ring] at s28
  have s29 := tank_peel_right s28 (tank_to_list (h := sc + 29 * sl) (m := sl) le_rfl)
  rw [show 29 * sl + sl = 30 * sl by ring] at s29
  have s30 := tank_peel_right s29 (tank_to_list (h := sc + 30 * sl) (m := sl) le_rfl)
  rw [show 30 * sl + sl = 31 * sl by ring] at s30
  have s31 := tank_peel_right s30 (tank_to_list (h := sc + 31 * sl) (m := sl) le_rfl)
  rw [show 31 * sl + sl = 32 * sl by ring] at s31
  have s32 := tank_peel_two hsl2 s31
  rw [show 32 * sl + sl = 33 * sl by ring] at s32
  have s33 := tank_peel_right s32 (tank_to_list (h := sc + 33 * sl) (m := sl) le_rfl)
  rw [show 33 * sl + sl = 34 * sl by ring] at s33
  have s34 := tank_peel_right s33 (tank_to_list (h := sc + 34 * sl) (m := sl) le_rfl)
  rw [show 34 * sl + sl = 35 * sl by ring] at s34
  have s35 := tank_peel_right s34 (tank_to_list (h := sc + 35 * sl) (m := sl) le_rfl)
  rw [show 35 * sl + sl = 36 * sl by ring] at s35
  have s36 := tank_peel_right s35 (tank_to_list (h := sc + 36 * sl) (m := sl) le_rfl)
  rw [show 36 * sl + sl = 37 * sl by ring] at s36
  have s37 := tank_peel_right s36 (tank_to_list (h := sc + 37 * sl) (m := sl) le_rfl)
  rw [show 37 * sl + sl = 38 * sl by ring] at s37
  have s38 := tank_peel_two hsl2 s37
  rw [show 38 * sl + sl = 39 * sl by ring] at s38
  have s39 := tank_peel_two hsl2 s38
  rw [show 39 * sl + sl = 40 * sl by ring] at s39
  have s40 := tank_peel_two hsl2 s39
  rw [show 40 * sl + sl = 41 * sl by ring] at s40
  have s41 := tank_peel_right s40 (tank_to_list (h := sc + 41 * sl) (m := sl) le_rfl)
  rw [show 41 * sl + sl = 42 * sl by ring] at s41
  have s42 := tank_peel_three hsl3 s41
  rw [show 42 * sl + sl = 43 * sl by ring] at s42
  have s43 := tank_peel_right s42 (tank_to_list (h := sc + 43 * sl) (m := sl) le_rfl)
  rw [show 43 * sl + sl = 44 * sl by ring] at s43
  have s44 := tank_peel_right s43 (tank_to_list (h := sc + 44 * sl) (m := sl) le_rfl)
  rw [show 44 * sl + sl = 45 * sl by ring] at s44
  have s45 := tank_peel_right s44 (tank_to_list (h := sc + 45 * sl) (m := sl) le_rfl)
  rw [show 45 * sl + sl = 46 * sl by ring] at s45
  have s46 := tank_peel_right s45 (tank_to_list (h := sc + 46 * sl) (m := sl) le_rfl)
  rw [show 46 * sl + sl = 47 * sl by ring] at s46
  have s47 := tank_peel_right s46 (tank_to_list (h := sc + 47 * sl) (m := sl) le_rfl)
  rw [show 47 * sl + sl = 48 * sl by ring] at s47
  -- Now split `x.R = 48 * sl + 15 * sl + (x.R - 63 * sl)`
  have hRsplit : x.R = 48 * sl + (15 * sl + (x.R - 63 * sl)) := by wr_omega
  conv_lhs => rw [hRsplit, tank_split_add, tank_split_add]
  have hscr : Assn.tank sc (48 * sl) ≤
      tubrMainScrAssn
        sc (sc + 1 * sl) (sc + 2 * sl) (sc + 3 * sl) (sc + 4 * sl) (sc + 5 * sl) (sc + 6 * sl)
        (sc + 8 * sl) (sc + 9 * sl) (sc + 10 * sl) (sc + 11 * sl) (sc + 12 * sl) (sc + 13 * sl)
        (sc + 14 * sl) (sc + 15 * sl) (sc + 16 * sl) (sc + 7 * sl) (sc + 17 * sl) (sc + 18 * sl)
        (sc + 19 * sl) (sc + 20 * sl) (sc + 21 * sl) (sc + 22 * sl) (sc + 23 * sl)
        (sc + 24 * sl) (sc + 25 * sl) (sc + 26 * sl) (sc + 27 * sl) (sc + 28 * sl) (sc + 29 * sl)
        (sc + 30 * sl) (sc + 31 * sl) (sc + 32 * sl) (sc + 33 * sl)
        (sc + 34 * sl) (sc + 35 * sl) (sc + 36 * sl) (sc + 37 * sl) (sc + 38 * sl) (sc + 39 * sl)
        (sc + 40 * sl)
        (sc + 41 * sl) (sc + 42 * sl) (sc + 43 * sl) (sc + 44 * sl) (sc + 45 * sl) (sc + 46 * sl)
        (sc + 47 * sl)
        I.S0.hg.capV I.G.edges.card I.k
        I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
        I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out
        I.keys I.pVerts I.pOff I.pEdges I.ord I.tmp I.cnt I.vList I.accBuf I.off I.edges I.elig
        I.nodeOut I.gBdOut I.touched I.mapOut I.cBuf I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 *
      Assn.gc := by
    exact s47
  calc Assn.tank sc (48 * sl) * (Assn.tank (sc + 48 * sl) (15 * sl) *
          Assn.tank (sc + 48 * sl + 15 * sl) (x.R - 63 * sl))
      ≤ (tubrMainScrAssn
          sc (sc + 1 * sl) (sc + 2 * sl) (sc + 3 * sl) (sc + 4 * sl) (sc + 5 * sl) (sc + 6 * sl)
          (sc + 8 * sl) (sc + 9 * sl) (sc + 10 * sl) (sc + 11 * sl) (sc + 12 * sl) (sc + 13 * sl)
          (sc + 14 * sl) (sc + 15 * sl) (sc + 16 * sl) (sc + 7 * sl) (sc + 17 * sl) (sc + 18 * sl)
          (sc + 19 * sl) (sc + 20 * sl) (sc + 21 * sl) (sc + 22 * sl) (sc + 23 * sl)
          (sc + 24 * sl) (sc + 25 * sl) (sc + 26 * sl) (sc + 27 * sl) (sc + 28 * sl) (sc + 29 * sl)
          (sc + 30 * sl) (sc + 31 * sl) (sc + 32 * sl) (sc + 33 * sl)
          (sc + 34 * sl) (sc + 35 * sl) (sc + 36 * sl) (sc + 37 * sl) (sc + 38 * sl) (sc + 39 * sl)
          (sc + 40 * sl)
          (sc + 41 * sl) (sc + 42 * sl) (sc + 43 * sl) (sc + 44 * sl) (sc + 45 * sl) (sc + 46 * sl)
          (sc + 47 * sl)
          x.S.hg.capV x.G.edges.card x.k
          I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
          I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out
          I.keys I.pVerts I.pOff I.pEdges I.ord I.tmp I.cnt I.vList I.accBuf I.off I.edges I.elig
          I.nodeOut I.gBdOut I.touched I.mapOut I.cBuf I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS
          0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 * Assn.gc) *
        (Assn.tank I.hPtr I.tankRem * Assn.gc) :=
        Assn.mul_le_mul_of_le hscr
          (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_tank _ _))
    _ = Assn.tank I.hPtr I.tankRem *
        tubrMainScrAssn
          sc (sc + 1 * sl) (sc + 2 * sl) (sc + 3 * sl) (sc + 4 * sl) (sc + 5 * sl) (sc + 6 * sl)
          (sc + 8 * sl) (sc + 9 * sl) (sc + 10 * sl) (sc + 11 * sl) (sc + 12 * sl) (sc + 13 * sl)
          (sc + 14 * sl) (sc + 15 * sl) (sc + 16 * sl) (sc + 7 * sl) (sc + 17 * sl) (sc + 18 * sl)
          (sc + 19 * sl) (sc + 20 * sl) (sc + 21 * sl) (sc + 22 * sl) (sc + 23 * sl)
          (sc + 24 * sl) (sc + 25 * sl) (sc + 26 * sl) (sc + 27 * sl) (sc + 28 * sl) (sc + 29 * sl)
          (sc + 30 * sl) (sc + 31 * sl) (sc + 32 * sl) (sc + 33 * sl)
          (sc + 34 * sl) (sc + 35 * sl) (sc + 36 * sl) (sc + 37 * sl) (sc + 38 * sl) (sc + 39 * sl)
          (sc + 40 * sl)
          (sc + 41 * sl) (sc + 42 * sl) (sc + 43 * sl) (sc + 44 * sl) (sc + 45 * sl) (sc + 46 * sl)
          (sc + 47 * sl)
          x.S.hg.capV x.G.edges.card x.k
          I.q I.l2a I.edgeIds I.lvBuf I.nodeMap I.qBuf
          I.iBuf I.xBuf I.vOut I.bdOut I.cb I.mb I.qb I.out
          I.keys I.pVerts I.pOff I.pEdges I.ord I.tmp I.cnt I.vList I.accBuf I.off I.edges I.elig
          I.nodeOut I.gBdOut I.touched I.mapOut I.cBuf I.h0ToS I.qArr I.cBufS I.vOutS I.bdOutS
          0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 * (Assn.gc * Assn.gc) := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_gc.mul Assn.noDebt_gc)

/-- All scratch arrays and scalar cells of `tubrMainScrAssn` have no credit debt and can be
discarded into `Assn.gc` after `tubrMain` returns. -/
lemma tubrMainScrAssn_le_gc
    (qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
     iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
     keysP pVertsP pOffP pEdgesP mPosP
     ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
     nodeOutP gBdOutP tcP moP ohP o2P om2P
     cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP : ℕ)
    (capV_S mE k : ℕ)
    (q l2a edgeIds lvBuf nodeMap qBuf
     iBuf xBuf vOut bdOut cb mb qb out
     keys pVerts pOff pEdges
     ord tmp cnt vList accBuf off edges elig
     nodeOut gBdOut touched mapOut
     cBuf h0ToS qArr cBufS vOutS bdOutS : List ℕ)
    (a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ) :
    tubrMainScrAssn qP l2aP edgeIdsP lvBufP gMarkBufP nodeMapP qBufP
      iP xP vOutP bdOutP hdrP cP cntLcP mP qLcP emP outP posP
      keysP pVertsP pOffP pEdgesP mPosP
      ordP tmpP cntP usedP vListP accBufP offP edgesP npP eligP
      nodeOutP gBdOutP tcP moP ohP o2P om2P
      cBufP resP h0ToSP qArrP cBufSP vOutSP bdOutSP capV_S mE k
      q l2a edgeIds lvBuf nodeMap qBuf
      iBuf xBuf vOut bdOut cb mb qb out
      keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges elig
      nodeOut gBdOut touched mapOut cBuf h0ToS qArr cBufS vOutS bdOutS
      a0 a1 z m0 m1 n0 n1 r0 r1 r2 b0 b1 c0 c1 d0 d1 ≤ Assn.gc := by
  refine Assn.NoDebt.le_gc ?_
  unfold tubrMainScrAssn
  repeat (first | apply Assn.NoDebt.mul | apply Assn.noDebt_list | apply Assn.noDebt_pointsTo)

end MinorDecomp
