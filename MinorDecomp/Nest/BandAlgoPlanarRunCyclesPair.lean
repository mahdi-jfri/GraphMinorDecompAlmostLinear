/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesGather
public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesOpen
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Two Level Cycles of a Level (`lpRunCyclesPair`)

After `lpRunCyclesGather` the block of level `i` holds the cycle, its mask, and the paths and the
records of the right path `kR = 8n - 3 - i` and the left path `kL = 2 + i`
(`lpRunCycGathered`). `lpRunCyclesPair` reads the four contact vertices from the two records and
calls `lpRunCyclesOpen` twice:

1. opening `0`: the arc of the cycle from the right `X` radial path to the right `Y` radial path,
   avoiding the left contacts, then the right middle path reversed (scratch at slot `17`);
2. opening `1`: the arc from the left `Y` radial path to the left `X` radial path, avoiding the
   right contacts, then the left middle path (scratch at slot `22`).

The inputs of the two calls are `LpRunCycIn.side0` and `LpRunCycIn.side1`; their cycles and traces
are `cycD` and `cycΓ` (`LpRunCycIn.side0_D`, `LpRunCycIn.side0_gam`, …).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Build the two level cycles of level `i` and their traces from the gathered block at `b`. -/
wram_def lpRunCyclesPair (openP : ℕ)
    (pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
      isNodeP, edgeCellP, chordP, L, i, b, cap) {
  uXR := mem[b + 3 * cap + 6 * cap + 2]
  uYR := mem[b + 3 * cap + 6 * cap + 3]
  uXL := mem[b + 10 * cap + 6 * cap + 2]
  uYL := mem[b + 10 * cap + 6 * cap + 3]
  o1 := openP(b, b + cap, L, uXR, uYR, uXL, uYL, b + 3 * cap + 6 * cap,
    b + 3 * cap, b + 3 * cap + cap, b + 3 * cap + 4 * cap, b + 3 * cap + 5 * cap,
    b + 3 * cap + 2 * cap, b + 3 * cap + 3 * cap, 1,
    pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, i, isNodeP, edgeCellP, chordP, b + 17 * cap, cap)
  o2 := openP(b, b + cap, L, uYL, uXL, uXR, uYR, b + 10 * cap + 6 * cap,
    b + 10 * cap, b + 10 * cap + cap, b + 10 * cap + 4 * cap, b + 10 * cap + 5 * cap,
    b + 10 * cap + 2 * cap, b + 10 * cap + 3 * cap, 0,
    pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O, i, isNodeP, edgeCellP, chordP, b + 22 * cap, cap)
  return 0
}

namespace LpRunCycIn

variable (x : LpRunCycIn)

/-- The input of `lpRunCyclesSide` for opening `0` at level `i`. -/
def side0 (i : ℕ) (Vs Es Gs : List (List ℕ)) (capV capE capG cap : ℕ) : LpRunCycSideIn :=
  ⟨x.ring i, x.uX i (8 * x.n - 3 - i), x.uY i (8 * x.n - 3 - i), x.uX i (2 + i), x.uY i (2 + i),
    x.ray (x.jX (8 * x.n - 3 - i)), x.cX i (8 * x.n - 3 - i), x.bX (8 * x.n - 3 - i),
    x.rails.getD (8 * x.n - 3 - i) ⟨[], []⟩, x.ray (x.jY (8 * x.n - 3 - i)),
    x.cY i (8 * x.n - 3 - i), x.bY (8 * x.n - 3 - i), 1, Vs, Es, Gs, capV, capE, capG, x.nLev,
    x.isNode, x.edgeCell, x.chTab, cap⟩

/-- The input of `lpRunCyclesSide` for opening `1` at level `i`. -/
def side1 (i : ℕ) (Vs Es Gs : List (List ℕ)) (capV capE capG cap : ℕ) : LpRunCycSideIn :=
  ⟨x.ring i, x.uY i (2 + i), x.uX i (2 + i), x.uX i (8 * x.n - 3 - i), x.uY i (8 * x.n - 3 - i),
    x.ray (x.jX (2 + i)), x.cX i (2 + i), x.bX (2 + i), x.rails.getD (2 + i) ⟨[], []⟩,
    x.ray (x.jY (2 + i)), x.cY i (2 + i), x.bY (2 + i), 0, Vs, Es, Gs, capV, capE, capG, x.nLev,
    x.isNode, x.edgeCell, x.chTab, cap⟩

theorem side0_D (i : ℕ) (Vs Es Gs : List (List ℕ)) (capV capE capG cap : ℕ) :
    (x.side0 i Vs Es Gs capV capE capG cap).D = x.cycD 0 i := rfl

theorem side1_D (i : ℕ) (Vs Es Gs : List (List ℕ)) (capV capE capG cap : ℕ) :
    (x.side1 i Vs Es Gs capV capE capG cap).D = x.cycD 1 i := rfl

theorem side0_gam (i : ℕ) (Vs Es Gs : List (List ℕ)) (capV capE capG cap : ℕ) :
    (x.side0 i Vs Es Gs capV capE capG cap).gam = x.cycΓ 0 i := rfl

theorem side1_gam (i : ℕ) (Vs Es Gs : List (List ℕ)) (capV capE capG cap : ℕ) :
    (x.side1 i Vs Es Gs capV capE capG cap).gam = x.cycΓ 1 i := rfl

end LpRunCycIn

/-- Input of `lpRunCyclesLevel`: the data, the level, the lists already in the six tables and
the sizes. -/
structure LpRunCycLevelIn where
  x : LpRunCycIn
  i : ℕ
  V1 : List (List ℕ)
  E1 : List (List ℕ)
  G1 : List (List ℕ)
  V2 : List (List ℕ)
  E2 : List (List ℕ)
  G2 : List (List ℕ)
  capV : ℕ
  capE : ℕ
  capG : ℕ
  cap : ℕ

namespace LpRunCycLevelIn

variable (y : LpRunCycLevelIn)

/-- The input of the first call of `lpRunCyclesOpen`. -/
def q0 : LpRunCycSideIn := y.x.side0 y.i y.V1 y.E1 y.G1 y.capV y.capE y.capG y.cap

/-- The input of the second call of `lpRunCyclesOpen`. -/
def q1 : LpRunCycSideIn := y.x.side1 y.i y.V2 y.E2 y.G2 y.capV y.capE y.capG y.cap

end LpRunCycLevelIn

/-- The CSR tables of the two openings with the lists `V1`, …, `G2`. -/
def lpRunCycCsr6 (nLev capV capE capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2
    pG2O : ℕ) (V1 E1 G1 V2 E2 G2 : List (List ℕ)) : Assn :=
  lpCsrTab pD1V pD1VO capV nLev V1 * lpCsrTab pD1E pD1EO capE nLev E1 *
  lpCsrTab pG1 pG1O capG nLev G1 *
  lpCsrTab pD2V pD2VO capV nLev V2 * lpCsrTab pD2E pD2EO capE nLev E2 *
  lpCsrTab pG2 pG2O capG nLev G2

/-- The trace tables in the form of the data. -/
def lpRunCycTabs3 (x : LpRunCycIn) (isNodeP edgeCellP chordP : ℕ) : Assn :=
  Assn.list isNodeP x.isNode * Assn.list edgeCellP x.edgeCell * Assn.list chordP x.chTab

/-- The pointers of `lpRunCyclesPair` fit in a word. -/
def LpRunCycPairFits (y : LpRunCycLevelIn) (w : ℕ) (pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
    pD2E pD2EO pG2 pG2O isNodeP edgeCellP chordP b : ℕ) : Prop :=
  isNodeP + y.x.isNode.length < 2 ^ w ∧ edgeCellP + y.x.edgeCell.length < 2 ^ w ∧
  chordP + y.x.chTab.length < 2 ^ w ∧
  pD1V + y.capV < 2 ^ w ∧ pD1E + y.capE < 2 ^ w ∧ pG1 + y.capG < 2 ^ w ∧
  pD2V + y.capV < 2 ^ w ∧ pD2E + y.capE < 2 ^ w ∧ pG2 + y.capG < 2 ^ w ∧
  pD1VO + y.x.nLev + 1 < 2 ^ w ∧ pD1EO + y.x.nLev + 1 < 2 ^ w ∧ pG1O + y.x.nLev + 1 < 2 ^ w ∧
  pD2VO + y.x.nLev + 1 < 2 ^ w ∧ pD2EO + y.x.nLev + 1 < 2 ^ w ∧ pG2O + y.x.nLev + 1 < 2 ^ w ∧
  b + 27 * y.cap < 2 ^ w ∧ 2 * y.cap + 2 < 2 ^ w ∧ 10 < 2 ^ w ∧ y.x.gn ≤ y.cap

/-- Spec of `lpRunCyclesPair`. -/
def lpRunCyclesPairSpec (w : ℕ) : Spec LpRunCycLevelIn where
  pre := fun y args =>
    ⨆ (pD1V : ℕ) (pD1VO : ℕ) (pD1E : ℕ) (pD1EO : ℕ) (pG1 : ℕ) (pG1O : ℕ) (pD2V : ℕ) (pD2VO : ℕ)
      (pD2E : ℕ) (pD2EO : ℕ) (pG2 : ℕ) (pG2O : ℕ) (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ)
      (b : ℕ),
      ⌜args = [pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
          isNodeP, edgeCellP, chordP, (y.x.ring y.i).verts.length, y.i, b, y.cap] ∧
        y.V1.length = y.i ∧ y.V2.length = y.i ∧ y.q0.Ok ∧ y.q1.Ok ∧
        y.x.RailRaysOk y.i (8 * y.x.n - 3 - y.i) y.cap ∧ y.x.RailRaysOk y.i (2 + y.i) y.cap ∧
        (∀ v ∈ (y.x.ring y.i).verts, v < y.x.gn) ∧
        LpRunCycPairFits y w pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
          isNodeP edgeCellP chordP b⌝ *
      lpRunCycGathered y.x y.i b y.cap *
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O
        y.V1 y.E1 y.G1 y.V2 y.E2 y.G2 *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP * Assn.free (b + 17 * y.cap) (10 * y.cap)
  post := fun y args ret =>
    ⨆ (pD1V : ℕ) (pD1VO : ℕ) (pD1E : ℕ) (pD1EO : ℕ) (pG1 : ℕ) (pG1O : ℕ) (pD2V : ℕ) (pD2VO : ℕ)
      (pD2E : ℕ) (pD2EO : ℕ) (pG2 : ℕ) (pG2O : ℕ) (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ)
      (b : ℕ),
      ⌜args = [pD1V, pD1VO, pD1E, pD1EO, pG1, pG1O, pD2V, pD2VO, pD2E, pD2EO, pG2, pG2O,
          isNodeP, edgeCellP, chordP, (y.x.ring y.i).verts.length, y.i, b, y.cap] ∧ ret = 0⌝ *
      lpRunCycCsr6 y.x.nLev y.capV y.capE y.capG pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO
        pD2E pD2EO pG2 pG2O
        (y.V1 ++ [(y.x.cycD 0 y.i).verts]) (y.E1 ++ [(y.x.cycD 0 y.i).edges])
        (y.G1 ++ [y.x.cycΓ 0 y.i]) (y.V2 ++ [(y.x.cycD 1 y.i).verts])
        (y.E2 ++ [(y.x.cycD 1 y.i).edges]) (y.G2 ++ [y.x.cycΓ 1 y.i]) *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP

/-- Time of `lpRunCyclesPair`. -/
def lpRunCyclesPairCost (cap : ℕ) : ℕ := 4800 * cap + 3000

end

private theorem lpRunCycPair_fits0 {w : ℕ} (y : LpRunCycLevelIn) (pD1V pD1VO pD1E pD1EO pG1 pG1O
    pD2V pD2VO pD2E pD2EO pG2 pG2O isNodeP edgeCellP chordP b : ℕ)
    (hrr0 : y.x.RailRaysOk y.i (8 * y.x.n - 3 - y.i) y.cap)
    (hrr1 : y.x.RailRaysOk y.i (2 + y.i) y.cap)
    (hv : ∀ v ∈ (y.x.ring y.i).verts, v < y.x.gn) (hs : y.q0.Ok)
    (hfit : LpRunCycPairFits y w pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
      isNodeP edgeCellP chordP b) :
    LpRunCycSideFits y.q0 w b (b + y.cap) (b + 3 * y.cap) (b + 3 * y.cap + y.cap)
      (b + 3 * y.cap + 4 * y.cap) (b + 3 * y.cap + 5 * y.cap) (b + 3 * y.cap + 2 * y.cap)
      (b + 3 * y.cap + 3 * y.cap) pD1V pD1VO pD1E pD1EO pG1 pG1O isNodeP edgeCellP chordP
      (b + 17 * y.cap) (b + 17 * y.cap + y.q0.cap) (b + 17 * y.cap + 2 * y.q0.cap)
      (b + 17 * y.cap + 3 * y.q0.cap) (b + 17 * y.cap + 4 * y.q0.cap) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hb, h2c, h10w, hgn⟩ :=
    hfit
  obtain ⟨-, ⟨-, -, huC, hvC⟩, -, -, -, -, ⟨hc1, -, -⟩, -, -⟩ := hs
  have hXv := hrr0.hX.2; have hXe := hrr0.hX.1.2.1
  have hYv := hrr0.hY.2; have hYe := hrr0.hY.1.2.1
  have hMv := hrr0.hrail.2.1; have hMe := hrr0.hrail.2.2
  have ha0 := hrr1.hX.1.2.2.2.2.2; have ha1 := hrr1.hY.1.2.2.2.2.2
  unfold LpRunCycSideFits
  simp only [LpRunCycLevelIn.q0, LpRunCycIn.side0] at huC hvC hc1 ⊢
  simp only [LpRunCycIn.uX, LpRunCycIn.uY, LpRunCycIn.cX, LpRunCycIn.cY] at huC hvC ⊢
  have hu := hv _ huC; have hv' := hv _ hvC; have ha0' := hv _ ha0; have ha1' := hv _ ha1
  and_intros <;> wr_omega

private theorem lpRunCycPair_fits1 {w : ℕ} (y : LpRunCycLevelIn) (pD1V pD1VO pD1E pD1EO pG1 pG1O
    pD2V pD2VO pD2E pD2EO pG2 pG2O isNodeP edgeCellP chordP b : ℕ)
    (hrr0 : y.x.RailRaysOk y.i (8 * y.x.n - 3 - y.i) y.cap)
    (hrr1 : y.x.RailRaysOk y.i (2 + y.i) y.cap)
    (hv : ∀ v ∈ (y.x.ring y.i).verts, v < y.x.gn) (hs : y.q1.Ok)
    (hfit : LpRunCycPairFits y w pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
      isNodeP edgeCellP chordP b) :
    LpRunCycSideFits y.q1 w b (b + y.cap) (b + 10 * y.cap) (b + 10 * y.cap + y.cap)
      (b + 10 * y.cap + 4 * y.cap) (b + 10 * y.cap + 5 * y.cap) (b + 10 * y.cap + 2 * y.cap)
      (b + 10 * y.cap + 3 * y.cap) pD2V pD2VO pD2E pD2EO pG2 pG2O isNodeP edgeCellP chordP
      (b + 22 * y.cap) (b + 22 * y.cap + y.q1.cap) (b + 22 * y.cap + 2 * y.q1.cap)
      (b + 22 * y.cap + 3 * y.q1.cap) (b + 22 * y.cap + 4 * y.q1.cap) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hb, h2c, h10w, hgn⟩ :=
    hfit
  obtain ⟨-, ⟨-, -, huC, hvC⟩, -, -, -, -, ⟨hc1, -, -⟩, -, -⟩ := hs
  have hXv := hrr1.hX.2; have hXe := hrr1.hX.1.2.1
  have hYv := hrr1.hY.2; have hYe := hrr1.hY.1.2.1
  have hMv := hrr1.hrail.2.1; have hMe := hrr1.hrail.2.2
  have ha0 := hrr0.hX.1.2.2.2.2.2; have ha1 := hrr0.hY.1.2.2.2.2.2
  unfold LpRunCycSideFits
  simp only [LpRunCycLevelIn.q1, LpRunCycIn.side1] at huC hvC hc1 ⊢
  simp only [LpRunCycIn.uX, LpRunCycIn.uY, LpRunCycIn.cX, LpRunCycIn.cY] at huC hvC ⊢
  have hu := hv _ huC; have hv' := hv _ hvC; have ha0' := hv _ ha0; have ha1' := hv _ ha1
  and_intros <;> wr_omega

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesPair_meets {w : ℕ} {p : Program} {fn openP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesPair openP))
    (ho : Meets w p openP ((lpRunCyclesOpenSpec w).withCost fun y _ =>
      lpRunCyclesOpenCost y.q.C.verts.length y.q.lmd)) :
    Meets w p fn ((lpRunCyclesPairSpec w).withCost fun y _ => lpRunCyclesPairCost y.cap) := by
  sep_enter y with hl1 hl2 hs0 hs1 hrr0 hrr1 hring hfit
  have hF0 := lpRunCycPair_fits0 y pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
    isNodeP edgeCellP chordP b hrr0 hrr1 hring hs0 hfit
  have hF1 := lpRunCycPair_fits1 y pD1V pD1VO pD1E pD1EO pG1 pG1O pD2V pD2VO pD2E pD2EO pG2 pG2O
    isNodeP edgeCellP chordP b hrr0 hrr1 hring hs1 hfit
  have hcap7 := hrr0.hcap
  dsimp only [lpRunCyclesPairCost, lpRunCyclesOpenCost] at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -, h10w, hgn⟩ := id hfit
  simp only [lpRunCycGathered, lpRunCycCsr6]
  have hq0V : y.q0.Vs.length = y.i := hl1
  have hq1V : y.q1.Vs.length = y.i := hl2
  have hc0 : y.q0.C.verts.length + y.q0.lmd ≤ y.cap := hs0.hcap.2.2
  have hc1 : y.q1.C.verts.length + y.q1.lmd ≤ y.cap := hs1.hcap.2.2
  sep_apply (show lpCsrTab pD1V pD1VO y.capV y.x.nLev y.V1 *
      lpCsrTab pD1E pD1EO y.capE y.x.nLev y.E1 * lpCsrTab pG1 pG1O y.capG y.x.nLev y.G1 =
      lpRunCycQCsr y.q0 pD1V pD1VO pD1E pD1EO pG1 pG1O y.V1 y.E1 y.G1 from rfl)
  sep_apply (show lpCsrTab pD2V pD2VO y.capV y.x.nLev y.V2 *
      lpCsrTab pD2E pD2EO y.capE y.x.nLev y.E2 * lpCsrTab pG2 pG2O y.capG y.x.nLev y.G2 =
      lpRunCycQCsr y.q1 pD2V pD2VO pD2E pD2EO pG2 pG2O y.V2 y.E2 y.G2 from rfl)
  sep_apply (show lpRunCycTabs3 y.x isNodeP edgeCellP chordP =
      lpRunCycQTabs y.q0 isNodeP edgeCellP chordP from rfl)
  sep_apply (show Assn.list b (y.x.ring y.i).verts = Assn.list b y.q0.C.verts from rfl)
  sep_apply (show Assn.list (b + y.cap) (y.x.ring y.i).edges =
      Assn.list (b + y.cap) y.q0.C.edges from rfl)
  sep_apply (show lpRunCycRRPaths y.x (8 * y.x.n - 3 - y.i) (b + 3 * y.cap) y.cap =
      lpRunCycQPaths y.q0 (b + 3 * y.cap) (b + 3 * y.cap + y.cap) (b + 3 * y.cap + 4 * y.cap)
        (b + 3 * y.cap + 5 * y.cap) (b + 3 * y.cap + 2 * y.cap) (b + 3 * y.cap + 3 * y.cap)
      from rfl)
  sep_apply (show Assn.free (b + 17 * y.cap) (10 * y.cap) =
      Assn.free (b + 17 * y.cap) (5 * y.cap) * Assn.free (b + 22 * y.cap) (5 * y.cap) by
    rw [show 10 * y.cap = 5 * y.cap + 5 * y.cap by ring, Assn.free_add',
      show b + 17 * y.cap + 5 * y.cap = b + 22 * y.cap by ring])
  have hRL : (y.x.railRec y.i (8 * y.x.n - 3 - y.i)).length = 7 := rfl
  have hLL : (y.x.railRec y.i (2 + y.i)).length = 7 := rfl
  sep_step
  rw [show (y.x.railRec y.i (8 * y.x.n - 3 - y.i))[2] = y.q0.u from rfl] at huXR; subst huXR
  sep_step
  rw [show (y.x.railRec y.i (8 * y.x.n - 3 - y.i))[3] = y.q0.v from rfl] at huYR; subst huYR
  sep_step
  rw [show (y.x.railRec y.i (2 + y.i))[2] = y.q0.a0 from rfl] at huXL; subst huXL
  sep_step
  rw [show (y.x.railRec y.i (2 + y.i))[3] = y.q0.a1 from rfl] at huYL; subst huYL
  sep_apply (show Assn.list (b + 3 * y.cap + 6 * y.cap) (y.x.railRec y.i (8 * y.x.n - 3 - y.i)) =
      Assn.list (b + 3 * y.cap + 6 * y.cap)
        (LpRunCycOpenIn.recW ⟨y.q0, y.q0.u, y.q0.v⟩) from rfl)
  sep_apply (show Assn.free (b + 17 * y.cap) (5 * y.cap) =
      Assn.free (b + 17 * y.cap) (5 * y.q0.cap) from rfl)
  sep_step from (⟨y.q0, y.q0.u, y.q0.v⟩ : LpRunCycOpenIn)
  sep_apply (show Assn.list b y.q0.C.verts = Assn.list b y.q1.C.verts from rfl)
  sep_apply (show Assn.list (b + y.cap) y.q0.C.edges = Assn.list (b + y.cap) y.q1.C.edges
    from rfl)
  sep_apply (show lpRunCycQTabs y.q0 isNodeP edgeCellP chordP =
      lpRunCycQTabs y.q1 isNodeP edgeCellP chordP from rfl)
  sep_apply (show lpRunCycRRPaths y.x (2 + y.i) (b + 10 * y.cap) y.cap =
      lpRunCycQPaths y.q1 (b + 10 * y.cap) (b + 10 * y.cap + y.cap)
        (b + 10 * y.cap + 4 * y.cap) (b + 10 * y.cap + 5 * y.cap) (b + 10 * y.cap + 2 * y.cap)
        (b + 10 * y.cap + 3 * y.cap) from rfl)
  sep_apply (show Assn.list (b + 10 * y.cap + 6 * y.cap) (y.x.railRec y.i (2 + y.i)) =
      Assn.list (b + 10 * y.cap + 6 * y.cap)
        (LpRunCycOpenIn.recW ⟨y.q1, y.q1.v, y.q1.u⟩) from rfl)
  sep_apply (show Assn.free (b + 22 * y.cap) (5 * y.cap) =
      Assn.free (b + 22 * y.cap) (5 * y.q1.cap) from rfl)
  sep_step from (⟨y.q1, y.q1.v, y.q1.u⟩ : LpRunCycOpenIn)
  sep_apply (show lpRunCycQCsr y.q0 pD1V pD1VO pD1E pD1EO pG1 pG1O (y.V1 ++ [y.q0.D.verts])
      (y.E1 ++ [y.q0.D.edges]) (y.G1 ++ [y.q0.gam]) =
      lpCsrTab pD1V pD1VO y.capV y.x.nLev (y.V1 ++ [(y.x.cycD 0 y.i).verts]) *
      lpCsrTab pD1E pD1EO y.capE y.x.nLev (y.E1 ++ [(y.x.cycD 0 y.i).edges]) *
      lpCsrTab pG1 pG1O y.capG y.x.nLev (y.G1 ++ [y.x.cycΓ 0 y.i]) from rfl)
  sep_apply (show lpRunCycQCsr y.q1 pD2V pD2VO pD2E pD2EO pG2 pG2O (y.V2 ++ [y.q1.D.verts])
      (y.E2 ++ [y.q1.D.edges]) (y.G2 ++ [y.q1.gam]) =
      lpCsrTab pD2V pD2VO y.capV y.x.nLev (y.V2 ++ [(y.x.cycD 1 y.i).verts]) *
      lpCsrTab pD2E pD2EO y.capE y.x.nLev (y.E2 ++ [(y.x.cycD 1 y.i).edges]) *
      lpCsrTab pG2 pG2O y.capG y.x.nLev (y.G2 ++ [y.x.cycΓ 1 y.i]) from rfl)
  sep_apply (show lpRunCycQTabs y.q1 isNodeP edgeCellP chordP =
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP from rfl)
  sep_run
  all_goals simp only [lpRunCycCsr6, lpRunCycQPaths]
  all_goals sep_entail

end MinorDecomp
