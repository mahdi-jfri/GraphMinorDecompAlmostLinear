module

public import MinorDecomp.Lean.TubrAlgoPhaseMult
public import MinorDecomp.Lean.TubrAlgoPhaseSmall
public import MinorDecomp.Lean.TubrAlgoPhaseBig
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`) — Main Driver (`tubrMain`)

Implements and verifies the top-level deterministic Word-RAM algorithm for **Korhonen,
Main Lemma 4.7**:

Given a normal, multiplicity-`1` hypergraph `G` with `rank(G) ≤ r ≤ 3 · chipH k` (in particular
any simple graph with `rank(G) ≤ 2`), `k ≥ 1`, and a stored superbranch decomposition `S0` of `G`
whose internal separations have order `< k` and are doubly well-linked and whose internal torsos
are `k`-tangle-unbreakable (`TubrPre G k S0`), `tubrMain` runs `i = 1, …, k`, executing in each
iteration Phases A (`tubrPhaseMult`), B (`tubrPhaseSmall`), and C (`tubrPhaseBig`).

Scratch memory is a uniform 48-slot array `[sc, sc + 48 * slot)` hidden behind the two opaque
assertions `tubrSweepScr sc slot capV` and `tubrWorkAssn sc slot mE k`, so `tubrMain` takes only
6 register arguments `(sbdDescP, k, r, hPtr, sc, slot)` and calls all three sweeps directly with
zero adapter wrappers.

Running time: `tubrMainCost |E(G)| k r = k^{O(k(k + r))} · (|E(G)| + 1)` (and `k^{O(k²)} · (|E(G)| + 1)`
for `rank(G) ≤ 2`), parameter-free with fixed word size.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

/-! ## Helper `tubrMax` and main procedure `tubrMain` (Korhonen, Main Lemma 4.7) -/

/-- Runtime `max a b` helper. -/
wram_def tubrMax (a, b) {
  if a < b {
    return b
  } else {
    return a
  }
}

def tubrMaxSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun p args => ⌜args = [p.1, p.2] ∧ 1 < 2 ^ w⌝
  post := fun p args r => ⌜args = [p.1, p.2] ∧ r = max p.1 p.2⌝

theorem tubrMax_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tubrMax) :
    Meets w p f ((tubrMaxSpec w).withCost fun _ _ => 20) := by
  sep_enter ⟨a, b⟩ with h1W
  sep_step
  · sep_run
  · sep_run

/-- **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**: refines `sbdDescP` from
`k`-tangle-unbreakable torsos to `(6 · chipH k, k)`-unbreakable torsos in `k` iterations of
Phases A (`tubrPhaseMult`), B (`tubrPhaseSmall`), and C (`tubrPhaseBig`), returning the updated
tank bump pointer `hPtr`. All scratch slots live inside `[sc, sc + 48 * slot)`. -/
wram_def tubrMain (maxP chipSP chipHP phaseMultP phaseSmallP phaseBigP : ℕ)
    (sbdDescP, k, r, hPtr, sc, slot) {
  hK := chipHP(k)
  rEff := maxP(r, k)
  k1 := k + 1
  i := 1
  while i < k1 {
    hPtr := phaseMultP(sbdDescP, k, i, 0, 0, hK, rEff, hPtr, sc, slot)
    sI := chipSP(i)
    hI := chipHP(i)
    hPtr := phaseSmallP(sbdDescP, k, i, sI, hI, hK, rEff, hPtr, sc, slot)
    hPtr := phaseBigP(sbdDescP, k, i, 0, hI, hK, rEff, hPtr, sc, slot)
    i := i + 1
  }
  return hPtr
}

/-! ## Cost, scratch assertion, and specification -/

/-- Per-iteration cost bound for `tubrMain`: `k^{O(k(k + r))} · (|E(G)| + 1)`. -/
def tubrMainIterCost (mE k r : ℕ) : ℕ :=
  tubrPhaseMultCost mE k r + tubrPhaseSmallCost mE k k r + tubrPhaseBigCost mE k k r + 100 * k + 300

/-- Explicit deterministic time bound for **Korhonen, Main Lemma 4.7** (`tubrMain`):
`k^{O(k(k + r))} · (|E(G)| + 1)` (and `k^{O(k²)} · (|E(G)| + 1)` when `r ≤ 2`). -/
def tubrMainCost (mE k r : ℕ) : ℕ :=
  k * tubrMainIterCost mE k r + 100 * k + 300

/-- Unified 48-slot scratch assertion for `tubrMainSpec`: sweep scratch (`tubrSweepScr`, slots
`0, 4..8`) alongside shared phase work scratch (`tubrWorkAssn`, slots `1..3, 9..47`). -/
def tubrMainScr (sc slot capV mE k : ℕ) : Assn :=
  tubrSweepScr sc slot capV * tubrWorkAssn sc slot mE k

lemma tubrMainScr_noDebt (sc slot capV mE k : ℕ) :
    Assn.NoDebt (tubrMainScr sc slot capV mE k) :=
  ((Assn.noDebt_list _ _).mul (Assn.noDebt_block _ _)).mul (tubrWorkAssn_noDebt sc slot mE k)

/-- Input bundle for `tubrMainSpec`. -/
structure TubrMainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  k : ℕ
  r : ℕ
  hPtr : ℕ
  tankRem : ℕ
  sc : ℕ
  slot : ℕ

/-- Preconditions for **Korhonen, Main Lemma 4.7** (`tubrMainSpec`). -/
structure TubrMainIn.Ok (w : ℕ) (I : TubrMainIn) : Prop where
  hk : 1 ≤ I.k
  hnorm : I.G.IsNormal
  hmult : I.G.multiplicity ≤ 1
  hrk : I.G.rank ≤ I.r
  hr3 : I.r ≤ 3 * chipH I.k
  hPre : TubrPre I.G I.k I.S0
  hAd : I.L.AddrsOk I.S0 w
  capN : I.S0.nodeNext + 27 * I.k * I.G.edges.card ≤ I.S0.capN
  capTE : I.S0.teNext + 27 * I.k * I.G.edges.card ≤ I.S0.capTE
  capA : I.S0.adhNext + 27 * I.k * I.k * I.G.edges.card ≤ I.S0.capA
  capV : I.S0.vNext + 3 * I.k * (9 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.k * I.G.edges.card) ≤ I.S0.hg.capV
  capE : I.S0.hg.edgeNext + 81 * I.k * I.G.edges.card ≤ I.S0.hg.capE
  capI : I.S0.hg.incNext + 3 * I.k * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card) ≤ I.S0.hg.capI
  tank : 3 * I.k * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card) ≤ I.tankRem
  -- 48-slot uniform scratch capacity bounds (`slot` dominates every single buffer)
  h17 : 17 ≤ I.slot
  hcapN_sl : I.S0.capN ≤ I.slot
  hcapV_sl : I.S0.hg.capV ≤ I.slot
  hiLen_sl : 2 * tubrEnumT (chipH I.k) (max I.r I.k) + 1 ≤ I.slot
  hvO_lc : max I.r I.k * (2 * tubrEnumT (chipH I.k) (max I.r I.k) + 1) ≤ I.slot
  hxBufL : I.k ≤ I.slot
  hnmL : 6 * I.G.edges.card + 1 ≤ I.slot
  houtL : tubrEnumEdgeBound (chipH I.k) I.k * (tubrEnumT (chipH I.k) (max I.r I.k) + 1) ≤ I.slot
  hkeysL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * I.k ≤ I.slot
  hpoffL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k + 1 ≤ I.slot
  hpeL : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) (max I.r I.k) ≤ I.slot
  hcntL : 9 * (max I.r I.k + 1) * I.G.edges.card + 1 ≤ I.slot
  hvlL : chipS I.k + max I.r I.k * tubrEnumT (chipH I.k) (max I.r I.k) ≤ I.slot
  htcL : 6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k ≤ I.slot
  hmoL : max (3 * I.G.edges.card) (max 2 (tubrEnumT (chipH I.k) (max I.r I.k))) ≤ I.slot
  -- Word-size bounds
  wSc : I.sc + 48 * I.slot < 2 ^ w
  wTank : I.hPtr + I.tankRem + 100 < 2 ^ w
  wN : I.S0.capN + 2 < 2 ^ w
  wTE : 2 * (I.S0.capTE + 2) < 2 ^ w
  wA : I.S0.capA + 2 < 2 ^ w
  wV : I.S0.hg.capV + 2 < 2 ^ w
  wE : I.S0.hg.capE + 2 < 2 ^ w
  wI : I.S0.hg.capI + 2 < 2 ^ w
  wNum : I.S0.hg.numEdges + 54 * I.k * I.G.edges.card + 10 < 2 ^ w
  wTot : I.S0.hg.totalInc + 3 * I.k * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card) + 10 < 2 ^ w
  wDeg : ∀ lv < I.S0.hg.capV, I.S0.hg.vDeg.getD lv 0 + 81 * I.k * I.G.edges.card + 10 < 2 ^ w
  wH6 : 6 * chipH I.k + 10 < 2 ^ w
  wTankSz : 450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card + 100 < 2 ^ w
  wSZ : 18 * (max I.r I.k + 1) * I.G.edges.card + 18 * I.G.edges.card * I.k + 20 < 2 ^ w
  wIBuf : 2 * tubrEnumT (chipH I.k) (max I.r I.k) + 1 + 2 < 2 ^ w
  wOut : I.slot + 2 < 2 ^ w
  wRT : chipS I.k + max I.r I.k * tubrEnumT (chipH I.k) (max I.r I.k) + 2 < 2 ^ w
  wM : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k + 2 < 2 ^ w
  wMk : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * I.k + 2 < 2 ^ w
  wP : 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) (max I.r I.k) + 2 < 2 ^ w
  wDS : max 2 (tubrEnumT (chipH I.k) (max I.r I.k)) +
    6 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k + 10 < 2 ^ w
  w28 : 28 < 2 ^ w

/-- State pool invariant after `s` sweeps (`0 ≤ s ≤ 3 * k`): `SC` has grown by at most `s` times
the uniform per-sweep budget `TubrSweepPoolPost`. -/
structure MainPoolInv (I : TubrMainIn) (s : ℕ) (SC : SBDState) (hPtrC : ℕ) : Prop where
  hs : s ≤ 3 * I.k
  caps : SC.capN = I.S0.capN ∧ SC.capTE = I.S0.capTE ∧ SC.capA = I.S0.capA ∧
    SC.capVG = I.S0.capVG ∧ SC.hg.capV = I.S0.hg.capV ∧ SC.hg.capE = I.S0.hg.capE ∧
    SC.hg.capI = I.S0.hg.capI
  nodeNext : SC.nodeNext ≤ I.S0.nodeNext + s * (9 * I.G.edges.card)
  teNext : SC.teNext ≤ I.S0.teNext + s * (9 * I.G.edges.card)
  adhNext : SC.adhNext ≤ I.S0.adhNext + s * (9 * I.k * I.G.edges.card)
  vNext : SC.vNext ≤ I.S0.vNext + s * (9 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.k * I.G.edges.card)
  edgeNext : SC.hg.edgeNext ≤ I.S0.hg.edgeNext + s * (27 * I.G.edges.card)
  incNext : SC.hg.incNext ≤ I.S0.hg.incNext + s * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card)
  numEdges : SC.hg.numEdges ≤ I.S0.hg.numEdges + s * (18 * I.G.edges.card)
  totalInc : SC.hg.totalInc ≤ I.S0.hg.totalInc + s * (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card)
  vDeg : ∀ lv < I.S0.hg.capV, SC.hg.vDeg.getD lv 0 ≤ I.S0.hg.vDeg.getD lv 0 + s * (27 * I.G.edges.card)
  hPtr_ge : I.hPtr ≤ hPtrC
  hPtr_le : hPtrC ≤ I.hPtr + s * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card)

/-- Specification of **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**. -/
def tubrMainSpec (w : ℕ) : Spec TubrMainIn where
  pre := fun I args =>
    ⌜args = [I.L.descP, I.k, I.r, I.hPtr, I.sc, I.slot] ∧ I.Ok w⌝ *
      sbdAssn I.L I.S0 * Assn.tank I.hPtr I.tankRem *
      tubrMainScr I.sc I.slot I.S0.hg.capV I.G.edges.card I.k
  post := fun I args hPtr' =>
    ⨆ (S' : SBDState),
      ⌜args = [I.L.descP, I.k, I.r, I.hPtr, I.sc, I.slot] ∧
        TubrDone I.G I.k S' ∧
        I.L.AddrsOk S' w ∧
        MainPoolInv I (3 * I.k) S' hPtr' ∧
        I.hPtr ≤ hPtr' ∧
        hPtr' ≤ I.hPtr + 3 * I.k * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card)⌝ *
      sbdAssn I.L S' * Assn.tank hPtr' (I.tankRem - (hPtr' - I.hPtr)) *
      tubrMainScr I.sc I.slot I.S0.hg.capV I.G.edges.card I.k * Assn.gc

/-! ## Cost monotonicity and sweep-budget chaining helpers -/

private lemma tubrEnumEdgeBound_mono {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrEnumEdgeBound (chipH i) i ≤ tubrEnumEdgeBound (chipH k) k := by
  have hH := chipH_mono hi hik
  unfold tubrEnumEdgeBound
  exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (by wr_omega) _).trans
    (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))

private lemma tubrEnumT_mono {i k r : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrEnumT (chipH i) r ≤ tubrEnumT (chipH k) r := by
  have hH := chipH_mono hi hik
  unfold tubrEnumT
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by wr_omega) _)

private lemma tubrPhaseSmallCost_mono {mE i k r : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrPhaseSmallCost mE i k r ≤ tubrPhaseSmallCost mE k k r := by
  unfold tubrPhaseSmallCost tubrPhaseSmallUnit
  dsimp only
  have hH := chipH_mono hi hik
  have hB := tubrEnumEdgeBound_mono hi hik
  have hT := tubrEnumT_mono (r := max r k) hi hik
  have hlc : lcChipBound 1 0 (chipH i) (i - 1) (max r k) 3 ≤
      lcChipBound 1 0 (chipH k) (k - 1) (max r k) 3 := by
    unfold lcChipBound
    have hp : (chipH i + 2) ^ ((i - 1 + 1 - 0) + max r k + 2) ≤
        (chipH k + 2) ^ ((k - 1 + 1 - 0) + max r k + 2) :=
      (Nat.pow_le_pow_left (by wr_omega) _).trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right ((max r k + 1) ^ 2) (Nat.mul_le_mul_left (3 + 1) hp))
      (show i - 1 + 1 ≤ k - 1 + 1 by wr_omega)
    exact Nat.add_le_add_left h1 _
  have hflt : tubrFilterStepCost i (max r k) (tubrEnumT (chipH i) (max r k)) ≤
      tubrFilterStepCost k (max r k) (tubrEnumT (chipH k) (max r k)) := by
    unfold tubrFilterStepCost
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 60 hik) hik
    have h2 := Nat.mul_le_mul_left (700 * (max r k + 1)) hT
    wr_linarith
  have henum : tubrEnumStepCost (chipH i) i (max r k) ≤ tubrEnumStepCost (chipH k) k (max r k) := by
    unfold tubrEnumStepCost
    have h1 := Nat.mul_le_mul_left 30000 hlc
    have h2 := Nat.mul_le_mul hflt hB
    wr_linarith
  have hpack : tubrPackRunStepCost (max r k) (tubrEnumT (chipH i) (max r k)) ≤
      tubrPackRunStepCost (max r k) (tubrEnumT (chipH k) (max r k)) := by
    unfold tubrPackRunStepCost
    have := Nat.mul_le_mul_left (160 * max r k + 300) hT; wr_linarith
  have hm1 : (150 * tubrEnumEdgeBound (chipH i) i + 600) * (i + 1) ≤
      (150 * tubrEnumEdgeBound (chipH k) k + 600) * (k + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 150 hB) 600) (Nat.add_le_add_right hik 1)
  have hm2 : (tubrPackRunStepCost (max r k) (tubrEnumT (chipH i) (max r k)) + 90 * i + 400) *
      tubrEnumEdgeBound (chipH i) i ≤
      (tubrPackRunStepCost (max r k) (tubrEnumT (chipH k) (max r k)) + 90 * k + 400) *
      tubrEnumEdgeBound (chipH k) k :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hpack (Nat.mul_le_mul_left 90 hik)) 400) hB
  have hunit : tubrEnumStepCost (chipH i) i (max r k) +
      (150 * tubrEnumEdgeBound (chipH i) i + 600) * (i + 1) +
      (tubrPackRunStepCost (max r k) (tubrEnumT (chipH i) (max r k)) + 90 * i + 400) *
        tubrEnumEdgeBound (chipH i) i + 2200 * (max r k + 1) + 25000 ≤
      tubrEnumStepCost (chipH k) k (max r k) +
      (150 * tubrEnumEdgeBound (chipH k) k + 600) * (k + 1) +
      (tubrPackRunStepCost (max r k) (tubrEnumT (chipH k) (max r k)) + 90 * k + 400) *
        tubrEnumEdgeBound (chipH k) k + 2200 * (max r k + 1) + 25000 := by wr_linarith
  wr_linarith [Nat.mul_le_mul_right (3 * (max r k + 1) * mE) hunit]

private lemma tubrPhaseBigCost_mono {mE i k r : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    tubrPhaseBigCost mE i k r ≤ tubrPhaseBigCost mE k k r := by
  have hH := chipH_mono hi hik
  have hB := tubrEnumEdgeBound_mono hi hik
  have hT := tubrEnumT_mono (r := max r k) hi hik
  have hlc : lcChipBound 1 0 (chipH i) (i - 1) (max r k) 3 ≤
      lcChipBound 1 0 (chipH k) (k - 1) (max r k) 3 := by
    unfold lcChipBound
    have hp : (chipH i + 2) ^ ((i - 1 + 1 - 0) + max r k + 2) ≤
        (chipH k + 2) ^ ((k - 1 + 1 - 0) + max r k + 2) :=
      (Nat.pow_le_pow_left (by wr_omega) _).trans (Nat.pow_le_pow_right (by wr_omega) (by wr_omega))
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right ((max r k + 1) ^ 2) (Nat.mul_le_mul_left (3 + 1) hp))
      (show i - 1 + 1 ≤ k - 1 + 1 by wr_omega)
    exact Nat.add_le_add_left h1 _
  have hsc : tubrBigScanStepCost (max r k) (tubrEnumT (chipH i) (max r k)) ≤
      tubrBigScanStepCost (max r k) (tubrEnumT (chipH k) (max r k)) := by
    unfold tubrBigScanStepCost
    have := Nat.mul_le_mul_left (700 * (max r k + 1)) hT; wr_linarith
  have h1 := Nat.mul_le_mul_left 30000 hlc
  have h2 := Nat.mul_le_mul hsc hB
  have hunit : tubrPhaseBigUnit i k r ≤ tubrPhaseBigUnit k k r := by
    unfold tubrPhaseBigUnit tubrBigStepCost tubrBigFindCost; wr_linarith
  unfold tubrPhaseBigCost
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hunit) _) _

private lemma mainPoolInv_step {I : TubrMainIn} {s hPtrC hPtr' : ℕ} {SC S' : SBDState}
    (hp : MainPoolInv I s SC hPtrC) (hs1 : s + 1 ≤ 3 * I.k)
    (hP : TubrSweepPoolPost I.G I.k I.r SC S' hPtrC hPtr') :
    MainPoolInv I (s + 1) S' hPtr' := by
  have hm : ∀ a : ℕ, s * a + a = (s + 1) * a := fun a => by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨hs1,
    ⟨hP.caps.1.trans hp.caps.1, hP.caps.2.1.trans hp.caps.2.1, hP.caps.2.2.1.trans hp.caps.2.2.1,
     hP.caps.2.2.2.1.trans hp.caps.2.2.2.1, hP.caps.2.2.2.2.1.trans hp.caps.2.2.2.2.1,
     hP.caps.2.2.2.2.2.1.trans hp.caps.2.2.2.2.2.1, hP.caps.2.2.2.2.2.2.trans hp.caps.2.2.2.2.2.2⟩,
    by have := hP.nodeNext_le; have := hp.nodeNext; rw [← hm]; wr_omega,
    by have := hP.teNext_le; have := hp.teNext; rw [← hm]; wr_omega,
    by have := hP.adhNext_le; have := hp.adhNext; rw [← hm]; wr_omega,
    by have := hP.vNext_le; have := hp.vNext; rw [← hm]; wr_omega,
    by have := hP.edgeNext_le; have := hp.edgeNext; rw [← hm]; wr_omega,
    by have := hP.incNext_le; have := hp.incNext; rw [← hm]; wr_omega,
    by have := hP.numEdges_le; have := hp.numEdges; rw [← hm]; wr_omega,
    by have := hP.totalInc_le; have := hp.totalInc; rw [← hm]; wr_omega,
    fun lv hlv => by
      have := hP.vDeg_le lv (hp.caps.2.2.2.2.1.symm ▸ hlv)
      have := hp.vDeg lv hlv; rw [← hm]; wr_omega,
    hp.hPtr_ge.trans hP.hPtr_ge,
    by have := hP.hPtr_le; have := hp.hPtr_le; rw [← hm]; wr_omega⟩

private lemma mainPoolInv_to_sweepCaps {w : ℕ} {I : TubrMainIn} {s hPtrC : ℕ} {SC : SBDState}
    (hOk : I.Ok w) (hp : MainPoolInv I s SC hPtrC) (hs1 : s + 1 ≤ 3 * I.k) :
    TubrSweepCaps I.G I.k I.r w SC hPtrC (I.tankRem - (hPtrC - I.hPtr)) := by
  have hm : ∀ a : ℕ, s * a + a ≤ 3 * I.k * a := fun a => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right a hs1
  have h27 : 3 * I.k * (9 * I.G.edges.card) = 27 * I.k * I.G.edges.card := by ring
  have h27k : 3 * I.k * (9 * I.k * I.G.edges.card) = 27 * I.k * I.k * I.G.edges.card := by ring
  have h81 : 3 * I.k * (27 * I.G.edges.card) = 81 * I.k * I.G.edges.card := by ring
  have h54 : 3 * I.k * (18 * I.G.edges.card) = 54 * I.k * I.G.edges.card := by ring
  refine ⟨by rw [hp.caps.1]; have := hp.nodeNext; have := hOk.capN; have := hm (9 * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.1]; have := hp.teNext; have := hOk.capTE; have := hm (9 * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.1]; have := hp.adhNext; have := hOk.capA; have := hm (9 * I.k * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.2.2.1]; have := hp.vNext; have := hOk.capV
       have := hm (9 * (max I.r I.k + 1) * I.G.edges.card + 6 * I.k * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.2.2.2.1]; have := hp.edgeNext; have := hOk.capE; have := hm (27 * I.G.edges.card); wr_omega,
    by rw [hp.caps.2.2.2.2.2.2]; have := hp.incNext; have := hOk.capI
       have := hm (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card); wr_omega,
    by have := hp.hPtr_ge; have := hp.hPtr_le; have := hOk.tank
       have := hm (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card); wr_omega,
    by have := hp.hPtr_ge; have := hp.hPtr_le; have := hOk.tank; have := hOk.wTank
       have := hm (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card); wr_omega,
    by rw [hp.caps.1]; exact hOk.wN,
    by rw [hp.caps.2.1]; exact hOk.wTE,
    by rw [hp.caps.2.2.1]; exact hOk.wA,
    by rw [hp.caps.2.2.2.2.1]; exact hOk.wV,
    by rw [hp.caps.2.2.2.2.2.1]; exact hOk.wE,
    by rw [hp.caps.2.2.2.2.2.2]; exact hOk.wI,
    by have := hp.numEdges; have := hOk.wNum; have := hm (18 * I.G.edges.card); wr_omega,
    by have := hp.totalInc; have := hOk.wTot
       have := hm (18 * I.k * I.G.edges.card + 3 * (max I.r I.k + 1) * I.G.edges.card); wr_omega,
    fun lv hlv => by
      have := hp.vDeg lv (hp.caps.2.2.2.2.1 ▸ hlv); have := hOk.wDeg lv (hp.caps.2.2.2.2.1 ▸ hlv)
      have := hm (27 * I.G.edges.card); wr_omega,
    hOk.wH6, hOk.wTankSz⟩

private lemma mainOk_to_sweepOk {w : ℕ} {I : TubrMainIn} {s i hPtrC : ℕ} {SC : SBDState}
    {P_old : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    {extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hOk : I.Ok w) (hi1 : 1 ≤ i) (hik : i ≤ I.k) (hs1 : s + 1 ≤ 3 * I.k)
    (hPre : TubrSweepPost (P_old I.k i) I.G I.k SC) (hAd : I.L.AddrsOk SC w)
    (hp : MainPoolInv I s SC hPtrC) (hextra : extraPre I.G I.k i I.r I.sc I.slot) :
    ({ G := I.G, L := I.L, S0 := SC, k := I.k, i := i, r := I.r,
       hPtr := hPtrC, tankRem := I.tankRem - (hPtrC - I.hPtr), sc := I.sc, slot := I.slot } :
      TubrSweepIn).Ok w P_old extraPre := by
  have h3m_sl : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.slot := by
    have : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ 6 * (max I.r I.k + 1) * I.G.edges.card := by
      have : 6 * (max I.r I.k + 1) * I.G.edges.card = 2 * (3 * (max I.r I.k + 1) * I.G.edges.card) := by ring
      wr_omega
    have := hOk.htcL; wr_omega
  have hwSz : 12 * (max I.r I.k + 1) * I.G.edges.card + 10 < 2 ^ w := by
    have : 12 * (max I.r I.k + 1) * I.G.edges.card ≤ 18 * (max I.r I.k + 1) * I.G.edges.card :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have := hOk.wSZ; wr_omega
  exact ⟨hOk.hk, hi1, hik, hOk.hnorm, hOk.hmult, hOk.hrk, hOk.hr3,
    hPre, hAd, mainPoolInv_to_sweepCaps hOk hp hs1,
    hp.caps.1 ▸ hOk.hcapN_sl, hp.caps.2.2.2.2.1 ▸ hOk.hcapV_sl,
    h3m_sl, hOk.hnmL, hOk.wSc, hwSz, hOk.w28, hextra⟩

private lemma mainOk_multExtra {w : ℕ} {I : TubrMainIn} {i : ℕ} (hOk : I.Ok w) :
    TubrMultExtra w I.G I.k i I.r I.sc I.slot := by
  have hB1 : 1 ≤ tubrEnumEdgeBound (chipH I.k) I.k := by
    unfold tubrEnumEdgeBound; have := Nat.one_le_pow (I.k + 1) (chipH I.k + 2) (by wr_omega); wr_omega
  have h3m_le : 3 * I.G.edges.card * I.k ≤ 3 * I.G.edges.card * tubrEnumEdgeBound (chipH I.k) I.k * I.k :=
    Nat.mul_le_mul_right I.k (Nat.le_mul_of_pos_right _ hB1)
  have h3m1_le : 3 * (max I.r I.k + 1) * I.G.edges.card + 1 ≤ I.slot := by
    have : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ 9 * (max I.r I.k + 1) * I.G.edges.card :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have := hOk.hcntL; wr_omega
  refine ⟨by have := hOk.h17; wr_omega,
    h3m_le.trans hOk.hkeysL,
    by have := hOk.htcL; wr_omega,
    h3m1_le,
    lt_of_le_of_lt (Nat.add_le_add_right h3m_le 2) hOk.wMk⟩

private lemma mainOk_smallExtra {w : ℕ} {I : TubrMainIn} {i : ℕ} (hOk : I.Ok w) :
    TubrSmallExtra w I.G I.k i I.r I.sc I.slot :=
  ⟨hOk.h17, hOk.hiLen_sl, hOk.hvO_lc, hOk.hxBufL, hOk.houtL, hOk.hkeysL, hOk.hpoffL, hOk.hpeL,
   hOk.hcntL, hOk.hvlL, by have := hOk.htcL; wr_omega,
   hOk.wIBuf, hOk.wOut, hOk.wRT, hOk.wM, hOk.wMk, hOk.wP⟩

private lemma mainOk_bigExtra {w : ℕ} {I : TubrMainIn} {i : ℕ} (hOk : I.Ok w) :
    TubrBigExtra w I.G I.k i I.r I.sc I.slot :=
  ⟨by have := hOk.h17; wr_omega, hOk.hiLen_sl, hOk.hvO_lc, hOk.hxBufL, hOk.houtL,
   (le_max_right _ _).trans hOk.hmoL, hOk.htcL, hOk.wSZ, hOk.wIBuf, hOk.wOut,
   by have := hOk.wRT; wr_omega, hOk.wDS⟩

private lemma stageInv_to_sweepPost {G : HGraph ℕ ℕ} {k i : ℕ} {S : SBDState}
    (hi1 : 1 ≤ i) (h : TubrStageInv G k (i - 1) S) :
    TubrSweepPost (StageTorsoOK k i) G k S := by
  obtain ⟨hVA, hseps, htorsos⟩ := h
  refine ⟨hVA, hseps, fun t ht => ?_⟩
  rcases htorsos t ht with hle | ⟨htunb, hno⟩
  · exact Or.inl hle
  · exact Or.inr ⟨htunb, fun p hp1 hpi => hno p hp1 (by wr_omega)⟩

private lemma bigPost_to_stageInv {G : HGraph ℕ ℕ} {k i : ℕ} {S : SBDState}
    (h : TubrSweepPost (BigTorsoOK k i) G k S) : TubrStageInv G k i S := h

/-! ## Main theorem: `tubrMain_meets` (Korhonen, Main Lemma 4.7) -/

/-- Wrapper preventing `sep_while` from splitting `SInv.fact`. -/
private structure MainLoopWrap (P : Prop) : Prop where
  val : P

set_option maxHeartbeats 600000 in
/-- **Korhonen, Main Lemma 4.7 (`the:highlevel:tunbrtounbr`)**: `tubrMain` satisfies `tubrMainSpec`
in deterministic time `tubrMainCost |E(G)| k r = k^{O(k(k + r))} · (|E(G)| + 1)`. -/
theorem tubrMain_meets {w : ℕ} {p : Program}
    {f maxP chipSP chipHP phaseMultP phaseSmallP phaseBigP : ℕ}
    (hp : p.procs[f]? = some (tubrMain maxP chipSP chipHP phaseMultP phaseSmallP phaseBigP))
    (hMax : Meets w p maxP ((tubrMaxSpec w).withCost fun _ _ => 20))
    (hCS : Meets w p chipSP ((tubrChipSSpec w).withCost fun k _ => 40 * k + 50))
    (hCH : Meets w p chipHP ((tubrChipHSpec w).withCost fun k _ => 40 * k + 60))
    (hPM : Meets w p phaseMultP ((tubrPhaseSweepSpec w StageTorsoOK MultTorsoOK
      tubrWorkAssn (TubrMultExtra w) (fun _ => 0) (fun _ => 0)).withCost fun I _ =>
        tubrPhaseMultCost I.G.edges.card I.k I.r))
    (hPS : Meets w p phaseSmallP ((tubrPhaseSweepSpec w MultTorsoOK SmallTorsoOK
      tubrWorkAssn (TubrSmallExtra w) chipS chipH).withCost fun I _ =>
        tubrPhaseSmallCost I.G.edges.card I.i I.k I.r))
    (hPB : Meets w p phaseBigP ((tubrPhaseSweepSpec w SmallTorsoOK BigTorsoOK
      tubrWorkAssn (TubrBigExtra w) (fun _ => 0) chipH).withCost fun I _ =>
        tubrPhaseBigCost I.G.edges.card I.i I.k I.r)) :
    Meets w p f ((tubrMainSpec w).withCost fun I _ =>
      tubrMainCost I.G.edges.card I.k I.r) := by
  sep_enter I with hOk
  unfold tubrMainScr
  have h1W : 1 < 2 ^ w := by have := hOk.w28; wr_omega
  have hchW : chipH I.k < 2 ^ w := by have := hOk.wH6; wr_omega
  have hk_le_ch : I.k ≤ 6 * chipH I.k := (chipH_bounds hOk.hk).2
  have hk1 := hOk.hk
  have h2kW : 2 * I.k < 2 ^ w := by
    have h1 : I.k ≤ chipH I.k := by
      unfold chipH chipU; simp only [show I.k ≠ 0 by wr_omega, ↓reduceIte]
      have hpow : I.k ≤ I.k ^ (2 * I.k) :=
        calc I.k = I.k ^ 1 := (pow_one I.k).symm
          _ ≤ I.k ^ (2 * I.k) := Nat.pow_le_pow_right hOk.hk (by wr_omega)
      wr_omega
    have := hOk.wH6; wr_omega
  have hk1W : I.k + 1 < 2 ^ w := by wr_omega
  sep_step from I.k -- hK := chipHP(k)
  subst hhK
  sep_step from (I.r, I.k) -- rEff := maxP(r, k)
  subst hrEff
  sep_step -- k1 := k + 1
  sep_step -- i := 1
  -- Main `while i < k1` loop: 3-component logical state `(i, SC, hPtrC)` + 4 opaque heap atoms!
  sep_while (fun (st : (ℕ × SBDState × ℕ) × (ℕ × ℕ)) =>
    let i := st.1.1; let SC := st.1.2.1; let hPtrC := st.1.2.2
    (⟨[I.L.descP, I.k, I.r, hPtrC, I.sc, I.slot,
       chipH I.k, max I.r I.k, I.k + 1, i, st.2.1, st.2.2],
      MainLoopWrap (1 ≤ i ∧ i ≤ I.k + 1 ∧ TubrStageInv I.G I.k (i - 1) SC ∧
        I.L.AddrsOk SC w ∧ MainPoolInv I (3 * (i - 1)) SC hPtrC),
      (I.k + 1 - i) * tubrMainIterCost I.G.edges.card I.k I.r + 30,
      [sbdAssn I.L SC, Assn.tank hPtrC (I.tankRem - (hPtrC - I.hPtr)),
       tubrSweepScr I.sc I.slot I.S0.hg.capV,
       tubrWorkAssn I.sc I.slot I.G.edges.card I.k]⟩ : SInv))
    (fun st => I.k + 1 - st.1.1)
    from ((1, I.S0, I.hPtr), (0, 0))
    with ⟨⟨i, SC, hPtrC⟩, ⟨sIL, hIL⟩⟩
  · -- Loop body (`1 ≤ i ≤ k`)
    obtain ⟨hi1, hi_le, hStage, hAdC, hPool⟩ := hinv.val
    have hik : i ≤ I.k := by wr_omega
    have h0W : 0 < 2 ^ w := by wr_omega
    -- Step 1: Phase A (`tubrPhaseMult`)
    let pmIn : TubrSweepIn := ⟨I.G, I.L, SC, I.k, i, I.r, hPtrC, I.tankRem - (hPtrC - I.hPtr), I.sc, I.slot⟩
    have hpmOk : pmIn.Ok w StageTorsoOK (TubrMultExtra w) :=
      mainOk_to_sweepOk hOk hi1 hik (by wr_omega) (stageInv_to_sweepPost hi1 hStage) hAdC hPool
        (mainOk_multExtra hOk)
    sep_apply (congrArg (tubrSweepScr I.sc I.slot) hPool.caps.2.2.2.2.1.symm)
    sep_step from pmIn
    dsimp only [pmIn]
    wr_set S1 := S'; wr_set hPtr1 := hPtr
    have hAfterM : TubrSweepPost (MultTorsoOK I.k i) I.G I.k S1 := by assumption
    have hPoolP1 : TubrSweepPoolPost I.G I.k I.r SC S1 hPtrC hPtr1 := by assumption
    have hAd1 : I.L.AddrsOk S1 w := by assumption
    have hPool1 : MainPoolInv I (3 * (i - 1) + 1) S1 hPtr1 := mainPoolInv_step hPool (by wr_omega) hPoolP1
    have htk1 : I.tankRem - (hPtrC - I.hPtr) - (hPtr1 - hPtrC) = I.tankRem - (hPtr1 - I.hPtr) := by
      have := hPool.hPtr_ge; have := hPoolP1.hPtr_ge; wr_omega
    sep_apply (congrArg (Assn.tank hPtr1) htk1)
    sep_apply (congrArg (tubrSweepScr I.sc I.slot) (hPool.caps.2.2.2.2.1.trans hPool1.caps.2.2.2.2.1.symm))
    -- Step 2: `sI := chipS i`, `hI := chipH i`
    have hcsI_w : chipS i < 2 ^ w := by
      have hcs_m : chipS i ≤ chipS I.k := by
        unfold chipS; simp only [show i ≠ 0 by wr_omega, show I.k ≠ 0 by wr_omega, ↓reduceIte]
        exact (Nat.pow_le_pow_left hik _).trans (Nat.pow_le_pow_right hOk.hk (by wr_omega))
      have := hOk.wRT; wr_omega
    have hchI_w : chipH i < 2 ^ w := lt_of_le_of_lt (chipH_mono hi1 hik) hchW
    have h2i_w : 2 * i < 2 ^ w := by wr_omega
    sep_step from i
    sep_step from i
    -- Step 3: Phase B (`tubrPhaseSmall`)
    let psIn : TubrSweepIn := ⟨I.G, I.L, S1, I.k, i, I.r, hPtr1, I.tankRem - (hPtr1 - I.hPtr), I.sc, I.slot⟩
    have hpsOk : psIn.Ok w MultTorsoOK (TubrSmallExtra w) :=
      mainOk_to_sweepOk hOk hi1 hik (by wr_omega) hAfterM hAd1 hPool1 (mainOk_smallExtra hOk)
    sep_step from psIn
    dsimp only [psIn]
    wr_set S2 := S'_1; wr_set hPtr2 := hPtr_1
    have hAfterS : TubrSweepPost (SmallTorsoOK I.k i) I.G I.k S2 := by assumption
    have hPoolP2 : TubrSweepPoolPost I.G I.k I.r S1 S2 hPtr1 hPtr2 := by assumption
    have hAd2 : I.L.AddrsOk S2 w := by assumption
    have hPool2 : MainPoolInv I (3 * (i - 1) + 2) S2 hPtr2 := mainPoolInv_step hPool1 (by wr_omega) hPoolP2
    have htk2 : I.tankRem - (hPtr1 - I.hPtr) - (hPtr2 - hPtr1) = I.tankRem - (hPtr2 - I.hPtr) := by
      have := hPool1.hPtr_ge; have := hPoolP2.hPtr_ge; wr_omega
    sep_apply (congrArg (Assn.tank hPtr2) htk2)
    sep_apply (congrArg (tubrSweepScr I.sc I.slot) (hPool1.caps.2.2.2.2.1.trans hPool2.caps.2.2.2.2.1.symm))
    -- Step 4: Phase C (`tubrPhaseBig`)
    let pbIn : TubrSweepIn := ⟨I.G, I.L, S2, I.k, i, I.r, hPtr2, I.tankRem - (hPtr2 - I.hPtr), I.sc, I.slot⟩
    have hpbOk : pbIn.Ok w SmallTorsoOK (TubrBigExtra w) :=
      mainOk_to_sweepOk hOk hi1 hik (by wr_omega) hAfterS hAd2 hPool2 (mainOk_bigExtra hOk)
    sep_step from pbIn
    dsimp only [pbIn]
    wr_set S3 := S'_2; wr_set hPtr3 := hPtr_2
    have hStage3 : TubrStageInv I.G I.k i S3 := bigPost_to_stageInv (by assumption)
    have hPoolP3 : TubrSweepPoolPost I.G I.k I.r S2 S3 hPtr2 hPtr3 := by assumption
    have hAd3 : I.L.AddrsOk S3 w := by assumption
    have hPool3 : MainPoolInv I (3 * (i + 1 - 1)) S3 hPtr3 := by
      have hp3 := mainPoolInv_step hPool2 (by wr_omega) hPoolP3
      rwa [show 3 * (i - 1) + 2 + 1 = 3 * (i + 1 - 1) by wr_omega] at hp3
    have htk3 : I.tankRem - (hPtr2 - I.hPtr) - (hPtr3 - hPtr2) = I.tankRem - (hPtr3 - I.hPtr) := by
      have := hPool2.hPtr_ge; have := hPoolP3.hPtr_ge; wr_omega
    sep_apply (congrArg (Assn.tank hPtr3) htk3)
    sep_apply (congrArg (tubrSweepScr I.sc I.slot) hPool2.caps.2.2.2.2.1)
    have hi1W : i + 1 < 2 ^ w := by wr_omega
    sep_step -- i := i + 1
    · have hsm := tubrPhaseSmallCost_mono (mE := I.G.edges.card) (r := I.r) hi1 hik
      have hbg := tubrPhaseBigCost_mono (mE := I.G.edges.card) (r := I.r) hi1 hik
      have hiter : tubrMainIterCost I.G.edges.card I.k I.r =
          tubrPhaseMultCost I.G.edges.card I.k I.r +
          tubrPhaseSmallCost I.G.edges.card I.k I.k I.r +
          tubrPhaseBigCost I.G.edges.card I.k I.k I.r + 100 * I.k + 300 := rfl
      have h1 : (I.k + 1 - i : ℕ) = (I.k + 1 - (i + 1) : ℕ) + 1 := by wr_omega
      have hmulZ : ((I.k + 1 - i : ℕ) : ℤ) * (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) =
          ((I.k + 1 - (i + 1) : ℕ) : ℤ) * (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) +
          (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) := by
        rw [h1]; push_cast; ring
      have hiterZ : (tubrMainIterCost I.G.edges.card I.k I.r : ℤ) =
          (tubrPhaseMultCost I.G.edges.card I.k I.r : ℤ) +
          (tubrPhaseSmallCost I.G.edges.card I.k I.k I.r : ℤ) +
          (tubrPhaseBigCost I.G.edges.card I.k I.k I.r : ℤ) + 100 * (I.k : ℤ) + 300 := by
        exact_mod_cast hiter
      have hsmZ : (tubrPhaseSmallCost I.G.edges.card i I.k I.r : ℤ) ≤
          (tubrPhaseSmallCost I.G.edges.card I.k I.k I.r : ℤ) := by exact_mod_cast hsm
      have hbgZ : (tubrPhaseBigCost I.G.edges.card i I.k I.r : ℤ) ≤
          (tubrPhaseBigCost I.G.edges.card I.k I.k I.r : ℤ) := by exact_mod_cast hbg
      have hikZ : (i : ℤ) ≤ (I.k : ℤ) := by exact_mod_cast hik
      push_cast
      wr_linarith
    · exact ⟨⟨by wr_omega, by wr_omega, by simpa using hStage3, hAd3, hPool3⟩⟩
  · -- Loop exit (`i = k + 1`): apply `tubrStageK_to_done`!
    obtain ⟨hi1, hi_le, hStage, hAdC, hPool⟩ := hinv.val
    have hik1 : i = I.k + 1 := by wr_omega
    subst hik1
    have hDone : TubrDone I.G I.k SC := tubrStageK_to_done hOk.hk (by simpa using hStage)
    have hPoolDone : MainPoolInv I (3 * I.k) SC hPtrC := by simpa using hPool
    have hhPtr_ge := hPool.hPtr_ge
    have hhPtr_le : hPtrC ≤ I.hPtr + 3 * I.k * (450 * (max I.r I.k + 1) * I.G.edges.card + 750 * I.k * I.G.edges.card) := by
      simpa using hPool.hPtr_le
    sep_apply (show tubrSweepScr I.sc I.slot I.S0.hg.capV * tubrWorkAssn I.sc I.slot I.G.edges.card I.k =
        tubrMainScr I.sc I.slot I.S0.hg.capV I.G.edges.card I.k from rfl)
    sep_run
  · unfold tubrMainCost; push_cast; wr_linarith
  · exact ⟨⟨le_rfl, by have := hOk.hk; wr_omega, tubrPre_to_stage0 hOk.hPre, hOk.hAd,
      ⟨Nat.zero_le _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
       by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
       fun _ _ => by simp, le_rfl, by simp⟩⟩⟩

/-! ## Asymptotic `k^{O(k(k + r))} · (|E(G)| + 1)` bound (`MeetsO`) -/

/-- Closed-form `k^{O(k(k + r))}` factor bounding `tubrMainCost mE k r / (mE + 1)`.
Since `chipH k = 2 · k^{2k}`, `(chipH k + 2)^{2k + 4 max r k + 6} = k^{O(k(k + r))}`
(and `k^{O(k²)}` for `r ≤ 2`). -/
def tubrMainFactor (k r : ℕ) : ℕ :=
  (chipH k + 2) ^ (2 * k + 4 * max r k + 6)

/-- Explicit constant domination: `tubrMainCost mE k r ≤ 10 ^ 7 * tubrMainFactor k r * (mE + 1)`. -/
theorem tubrMainCost_le_factor {mE k r : ℕ} :
    tubrMainCost mE k r ≤ 10 ^ 7 * tubrMainFactor k r * (mE + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold tubrMainCost tubrMainFactor
    have h1 : 1 ≤ (chipH 0 + 2) ^ (2 * 0 + 4 * max r 0 + 6) := Nat.one_le_pow _ _ (by wr_omega)
    have h2 : 10 ^ 7 * 1 * 1 ≤ 10 ^ 7 * (chipH 0 + 2) ^ (2 * 0 + 4 * max r 0 + 6) * (mE + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.succ_pos mE)
    wr_omega
  wr_set h := chipH k
  wr_set rE := max r k
  have hh2 : 2 ≤ h := by
    dsimp only [h]; unfold chipH chipU; simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
    have := Nat.one_le_pow (2 * k) k hk; wr_omega
  have hkh : k ≤ h + 2 := by
    have h1 : k ≤ k ^ (2 * k) := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ (2 * k) := Nat.pow_le_pow_right hk (by wr_omega)
    dsimp only [h]; unfold chipH chipU; simp only [show k ≠ 0 by wr_omega, ↓reduceIte]; wr_omega
  have hpow_ge1 : ∀ e, 1 ≤ (h + 2) ^ e := fun e => Nat.one_le_pow e (h + 2) (by wr_omega)
  have hpow_mono : ∀ {a b}, a ≤ b → (h + 2) ^ a ≤ (h + 2) ^ b := fun hab =>
    Nat.pow_le_pow_right (by wr_omega) hab
  have hrE_le : rE + 1 ≤ (h + 2) ^ rE := by
    have hpow : ∀ n, n + 1 ≤ 4 ^ n := fun n => by
      induction n with | zero => simp | succ n ih => rw [pow_succ]; wr_omega
    exact (hpow rE).trans (Nat.pow_le_pow_left (by wr_omega) rE)
  have hB_le : tubrEnumEdgeBound h k ≤ 2 * (h + 2) ^ (k + 1) := le_rfl
  have hT_le : tubrEnumT h rE ≤ 3 * (h + 2) ^ rE :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by wr_omega) rE)
  wr_set U := (h + 2) ^ (k + 3 * rE + 4)
  have hU1 : 1 ≤ U := hpow_ge1 _
  have hlc_le : lcChipBound 1 0 h (k - 1) rE 3 ≤ 6 * U := by
    unfold lcChipBound
    have hexp : (k - 1 + 1 - 0) + rE + 2 = k + rE + 2 := by wr_omega
    rw [hexp]
    have h1 : (1 + 1) * (rE + 1) ≤ 2 * U := by
      calc (1 + 1) * (rE + 1) ≤ 2 * (h + 2) ^ rE := Nat.mul_le_mul_left 2 hrE_le
        _ ≤ 2 * U := Nat.mul_le_mul_left 2 (hpow_mono (by wr_omega))
    have h2 : (rE + 1) ^ 2 * (k - 1 + 1) ≤ (h + 2) ^ (2 * rE + 1) := by
      have ha : (rE + 1) ^ 2 ≤ ((h + 2) ^ rE) ^ 2 := Nat.pow_le_pow_left hrE_le 2
      have hb : ((h + 2) ^ rE) ^ 2 = (h + 2) ^ (2 * rE) := by rw [← pow_mul, Nat.mul_comm]
      have hc : k - 1 + 1 ≤ h + 2 := by wr_omega
      calc (rE + 1) ^ 2 * (k - 1 + 1)
          ≤ (h + 2) ^ (2 * rE) * (h + 2) := Nat.mul_le_mul (hb ▸ ha) hc
        _ = (h + 2) ^ (2 * rE + 1) := (pow_succ _ _).symm
    have h3 : (3 + 1) * (h + 2) ^ (k + rE + 2) * (rE + 1) ^ 2 * (k - 1 + 1) ≤ 4 * U := by
      calc (3 + 1) * (h + 2) ^ (k + rE + 2) * (rE + 1) ^ 2 * (k - 1 + 1)
          = 4 * ((h + 2) ^ (k + rE + 2) * ((rE + 1) ^ 2 * (k - 1 + 1))) := by clear_value *; ring1
        _ ≤ 4 * ((h + 2) ^ (k + rE + 2) * (h + 2) ^ (2 * rE + 1)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ h2)
        _ = 4 * (h + 2) ^ (k + 3 * rE + 3) := by rw [← pow_add]; congr 2; wr_omega
        _ ≤ 4 * U := Nat.mul_le_mul_left 4 (hpow_mono (by wr_omega))
    wr_omega
  have hk2_le : k * k ≤ (h + 2) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul hkh hkh
  have hrT_le : (rE + 1) * tubrEnumT h rE ≤ 3 * (h + 2) ^ (2 * rE) := by
    calc (rE + 1) * tubrEnumT h rE
        ≤ (h + 2) ^ rE * (3 * (h + 2) ^ rE) := Nat.mul_le_mul hrE_le hT_le
      _ = 3 * ((h + 2) ^ rE * (h + 2) ^ rE) := by clear_value *; ring1
      _ = 3 * (h + 2) ^ (2 * rE) := by rw [← pow_add, Nat.two_mul]
  have hfltB_le : tubrFilterStepCost k rE (tubrEnumT h rE) * tubrEnumEdgeBound h k ≤ 8000 * U := by
    have hflt : tubrFilterStepCost k rE (tubrEnumT h rE) ≤ 4000 * (h + 2) ^ (2 * rE + 2) := by
      unfold tubrFilterStepCost
      have h1 : 60 * k * k ≤ 60 * (h + 2) ^ (2 * rE + 2) := by
        calc 60 * k * k = 60 * (k * k) := by clear_value *; ring1
          _ ≤ 60 * (h + 2) ^ 2 := Nat.mul_le_mul_left 60 hk2_le
          _ ≤ 60 * (h + 2) ^ (2 * rE + 2) := Nat.mul_le_mul_left 60 (hpow_mono (by wr_omega))
      have h2 : 150 * k ≤ 150 * (h + 2) ^ (2 * rE + 2) := by
        calc 150 * k ≤ 150 * (h + 2) ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_left 150 hkh
          _ ≤ 150 * (h + 2) ^ (2 * rE + 2) := Nat.mul_le_mul_left 150 (hpow_mono (by wr_omega))
      have h3 : 700 * (rE + 1) * tubrEnumT h rE ≤ 2100 * (h + 2) ^ (2 * rE + 2) := by
        calc 700 * (rE + 1) * tubrEnumT h rE = 700 * ((rE + 1) * tubrEnumT h rE) := by clear_value *; ring1
          _ ≤ 700 * (3 * (h + 2) ^ (2 * rE)) := Nat.mul_le_mul_left 700 hrT_le
          _ = 2100 * (h + 2) ^ (2 * rE) := by clear_value *; ring1
          _ ≤ 2100 * (h + 2) ^ (2 * rE + 2) := Nat.mul_le_mul_left 2100 (hpow_mono (by wr_omega))
      have h4 := hpow_ge1 (2 * rE + 2)
      wr_omega
    calc tubrFilterStepCost k rE (tubrEnumT h rE) * tubrEnumEdgeBound h k
        ≤ (4000 * (h + 2) ^ (2 * rE + 2)) * (2 * (h + 2) ^ (k + 1)) := Nat.mul_le_mul hflt hB_le
      _ = 8000 * ((h + 2) ^ (2 * rE + 2) * (h + 2) ^ (k + 1)) := by clear_value *; ring1
      _ = 8000 * (h + 2) ^ (k + 2 * rE + 3) := by rw [← pow_add]; congr 2; wr_omega
      _ ≤ 8000 * U := Nat.mul_le_mul_left 8000 (hpow_mono (by wr_omega))
  have hpackB_le : (tubrPackRunStepCost rE (tubrEnumT h rE) + 90 * k + 400) * tubrEnumEdgeBound h k ≤ 5000 * U := by
    have hp1 : tubrPackRunStepCost rE (tubrEnumT h rE) + 90 * k + 400 ≤ 2500 * (h + 2) ^ (2 * rE + 1) := by
      unfold tubrPackRunStepCost
      have ha : (160 * rE + 300) * tubrEnumT h rE ≤ 900 * (h + 2) ^ (2 * rE + 1) := by
        calc (160 * rE + 300) * tubrEnumT h rE
            ≤ (300 * (rE + 1)) * tubrEnumT h rE := Nat.mul_le_mul_right _ (by wr_omega)
          _ = 300 * ((rE + 1) * tubrEnumT h rE) := by clear_value *; ring1
          _ ≤ 300 * (3 * (h + 2) ^ (2 * rE)) := Nat.mul_le_mul_left 300 hrT_le
          _ = 900 * (h + 2) ^ (2 * rE) := by clear_value *; ring1
          _ ≤ 900 * (h + 2) ^ (2 * rE + 1) := Nat.mul_le_mul_left 900 (hpow_mono (by wr_omega))
      have hb : 90 * k ≤ 90 * (h + 2) ^ (2 * rE + 1) := by
        calc 90 * k ≤ 90 * (h + 2) ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_left 90 hkh
          _ ≤ 90 * (h + 2) ^ (2 * rE + 1) := Nat.mul_le_mul_left 90 (hpow_mono (by wr_omega))
      have hc := hpow_ge1 (2 * rE + 1)
      wr_omega
    calc (tubrPackRunStepCost rE (tubrEnumT h rE) + 90 * k + 400) * tubrEnumEdgeBound h k
        ≤ (2500 * (h + 2) ^ (2 * rE + 1)) * (2 * (h + 2) ^ (k + 1)) := Nat.mul_le_mul hp1 hB_le
      _ = 5000 * ((h + 2) ^ (2 * rE + 1) * (h + 2) ^ (k + 1)) := by clear_value *; ring1
      _ = 5000 * (h + 2) ^ (k + 2 * rE + 2) := by rw [← pow_add]; congr 2; wr_omega
      _ ≤ 5000 * U := Nat.mul_le_mul_left 5000 (hpow_mono (by wr_omega))
  have hscB_le : tubrBigScanStepCost rE (tubrEnumT h rE) * tubrEnumEdgeBound h k ≤ 8000 * U := by
    have hsc : tubrBigScanStepCost rE (tubrEnumT h rE) ≤ 4000 * (h + 2) ^ (2 * rE) := by
      unfold tubrBigScanStepCost
      have ha : 700 * (rE + 1) * tubrEnumT h rE ≤ 2100 * (h + 2) ^ (2 * rE) := by
        calc 700 * (rE + 1) * tubrEnumT h rE = 700 * ((rE + 1) * tubrEnumT h rE) := by clear_value *; ring1
          _ ≤ 700 * (3 * (h + 2) ^ (2 * rE)) := Nat.mul_le_mul_left 700 hrT_le
          _ = 2100 * (h + 2) ^ (2 * rE) := by clear_value *; ring1
      have hb := hpow_ge1 (2 * rE)
      wr_omega
    calc tubrBigScanStepCost rE (tubrEnumT h rE) * tubrEnumEdgeBound h k
        ≤ (4000 * (h + 2) ^ (2 * rE)) * (2 * (h + 2) ^ (k + 1)) := Nat.mul_le_mul hsc hB_le
      _ = 8000 * ((h + 2) ^ (2 * rE) * (h + 2) ^ (k + 1)) := by clear_value *; ring1
      _ = 8000 * (h + 2) ^ (k + 2 * rE + 1) := by rw [← pow_add]; congr 2; wr_omega
      _ ≤ 8000 * U := Nat.mul_le_mul_left 8000 (hpow_mono (by wr_omega))
  have hB1_le : (150 * tubrEnumEdgeBound h k + 600) * (k + 1) ≤ 2000 * U := by
    have h1 : 150 * tubrEnumEdgeBound h k + 600 ≤ 900 * (h + 2) ^ (k + 1) := by
      have := hpow_ge1 (k + 1); wr_omega
    have h2 : k + 1 ≤ 2 * (h + 2) := by wr_omega
    calc (150 * tubrEnumEdgeBound h k + 600) * (k + 1)
        ≤ (900 * (h + 2) ^ (k + 1)) * (2 * (h + 2)) := Nat.mul_le_mul h1 h2
      _ = 1800 * ((h + 2) ^ (k + 1) * (h + 2)) := by clear_value *; ring1
      _ = 1800 * (h + 2) ^ (k + 2) := by rw [← pow_succ]
      _ ≤ 2000 * U := Nat.mul_le_mul (by wr_omega) (hpow_mono (by wr_omega))
  have hrE_U : rE + 1 ≤ U := hrE_le.trans (hpow_mono (by wr_omega))
  have hk_U : k ≤ U := hkh.trans (by simpa only [pow_one] using hpow_mono (show 1 ≤ k + 3 * rE + 4 by wr_omega))
  have hk2_U : k * k ≤ U := hk2_le.trans (hpow_mono (by wr_omega))
  have hMultU : tubrPhaseMultUnit k r ≤ 30000 * U := by
    unfold tubrPhaseMultUnit; dsimp only [rE] at hrE_U hk_U hk2_U ⊢; wr_linarith
  have hSmallU : tubrPhaseSmallUnit k k r ≤ 230000 * U := by
    unfold tubrPhaseSmallUnit tubrEnumStepCost
    dsimp only [h, rE] at hlc_le hfltB_le hB1_le hpackB_le hrE_U hk_U ⊢
    wr_linarith
  have hBigU : tubrPhaseBigUnit k k r ≤ 620000 * U := by
    unfold tubrPhaseBigUnit tubrBigStepCost tubrBigFindCost
    dsimp only [h, rE] at hlc_le hscB_le hrE_U hk_U ⊢
    wr_linarith
  have h3rE_U : U * (3 * (rE + 1)) ≤ 3 * (h + 2) ^ (k + 4 * rE + 4) := by
    calc U * (3 * (rE + 1)) = 3 * (U * (rE + 1)) := by clear_value *; ring1
      _ ≤ 3 * ((h + 2) ^ (k + 3 * rE + 4) * (h + 2) ^ rE) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left U hrE_le)
      _ = 3 * (h + 2) ^ (k + 4 * rE + 4) := by rw [← pow_add]; congr 2; wr_omega
  have hIter : tubrMainIterCost mE k r ≤ 3 * 10 ^ 6 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
    unfold tubrMainIterCost tubrPhaseMultCost tubrPhaseSmallCost tubrPhaseBigCost
    wr_set S := tubrPhaseMultUnit k r + tubrPhaseSmallUnit k k r + tubrPhaseBigUnit k k r
    have hS : S ≤ 880000 * U := by dsimp only [S]; wr_linarith
    have hsum : tubrPhaseMultUnit k r * (3 * (rE + 1) * mE) +
        tubrPhaseSmallUnit k k r * (3 * (rE + 1) * mE) +
        tubrPhaseBigUnit k k r * (3 * (rE + 1) * mE) = S * (3 * (rE + 1) * mE) := by
      dsimp only [S]; ring
    have hmain : S * (3 * (rE + 1) * mE) ≤ 2640000 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
      calc S * (3 * (rE + 1) * mE)
          ≤ (880000 * U) * (3 * (rE + 1) * mE) := Nat.mul_le_mul_right _ hS
        _ = 880000 * (U * (3 * (rE + 1))) * mE := by clear_value *; ring1
        _ ≤ 880000 * (3 * (h + 2) ^ (k + 4 * rE + 4)) * (mE + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 880000 h3rE_U) (Nat.le_succ mE)
        _ = 2640000 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by clear_value *; ring1
    have hP1 : 1 ≤ (h + 2) ^ (k + 4 * rE + 4) := hpow_ge1 _
    have hkP : k ≤ (h + 2) ^ (k + 4 * rE + 4) :=
      hkh.trans (by simpa only [pow_one] using hpow_mono (show 1 ≤ k + 4 * rE + 4 by wr_omega))
    have hrem : 3600 * mE + 100 * k + 1800 ≤ 6000 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
      have ha : 3600 * mE + 1800 ≤ 3600 * (mE + 1) := by wr_linarith
      have hb : 3600 * (mE + 1) ≤ 3600 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
        calc 3600 * (mE + 1) = 3600 * 1 * (mE + 1) := by clear_value *; ring1
          _ ≤ 3600 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3600 hP1)
      have hc : 100 * k ≤ 100 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) := by
        calc 100 * k = 100 * k * 1 := by clear_value *; ring1
          _ ≤ 100 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 100 hkP) (Nat.succ_pos mE)
      wr_linarith
    dsimp only [rE] at hsum hmain hrem ⊢
    wr_linarith
  unfold tubrMainCost tubrMainFactor
  have hF1 : (h + 2) ^ (k + 4 * rE + 4) * (h + 2) ≤ (h + 2) ^ (2 * k + 4 * rE + 6) := by
    rw [← pow_succ]; exact hpow_mono (by wr_omega)
  have hmul : k * tubrMainIterCost mE k r ≤ 3 * 10 ^ 6 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) := by
    calc k * tubrMainIterCost mE k r
        ≤ (h + 2) * (3 * 10 ^ 6 * (h + 2) ^ (k + 4 * rE + 4) * (mE + 1)) := Nat.mul_le_mul hkh hIter
      _ = 3 * 10 ^ 6 * ((h + 2) ^ (k + 4 * rE + 4) * (h + 2)) * (mE + 1) := by clear_value *; ring1
      _ ≤ 3 * 10 ^ 6 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF1)
  have htail : 100 * k + 300 ≤ 400 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) := by
    have hkF : k ≤ (h + 2) ^ (2 * k + 4 * rE + 6) :=
      hkh.trans (by simpa only [pow_one] using hpow_mono (show 1 ≤ 2 * k + 4 * rE + 6 by wr_omega))
    have h1F := hpow_ge1 (2 * k + 4 * rE + 6)
    calc 100 * k + 300 ≤ 400 * (h + 2) ^ (2 * k + 4 * rE + 6) := by wr_linarith
      _ = 400 * (h + 2) ^ (2 * k + 4 * rE + 6) * 1 := by clear_value *; ring1
      _ ≤ 400 * (h + 2) ^ (2 * k + 4 * rE + 6) * (mE + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  dsimp only [h, rE] at hmul htail ⊢
  wr_linarith

end MinorDecomp
