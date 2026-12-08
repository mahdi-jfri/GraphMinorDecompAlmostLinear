module

public import MinorDecomp.Folio.LiftAlgoWitness
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Single-Witness Lifting Wrapper (`LiftAlgoSingle`, Lemma 14.2)

Composes `liftWitnessPhase1Prog` and `liftWitnessPhase2Prog` over a single contiguous scratch
buffer `workBuf` via two low-atom wrappers (`liftOneWitnessP1WrapProg` and
`liftOneWitnessP2WrapProg`), proving:
1. `liftUsedPiecesLoopCost_le`: exact linear upper bound on the used-piece loop cost.
2. `liftOneWitnessProg` / `liftOneWitness_meets`: lifts one witness `W_J` of `R_J` in `(J, X_J)`
   to a valid witness `W_G` of `R_J` in `(G, X_G)` using strictly ONE local read per used piece
   and ZERO reads on unused pieces.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Cost upper bound and 3-chunk scratch buffer layout -/

lemma liftOnePieceCostBound_split (gl : GlueLayout) (trLen jnLen i : ℕ) :
    liftOnePieceCostBound gl trLen jnLen i =
      liftOnePieceCostBound gl 0 0 i +
      135 * trLen +
      (295 + 50 * (gl.maxRepN * gl.maxRepN)) * jnLen := by
  unfold liftOnePieceCostBound liftOnePieceP1Cost liftOnePieceP1PrepCost liftOnePieceP1ExtPairsCost
    extractLocalEdgePairsCost extractLocalJoinPairsCost liftOnePieceP1RunExtCost
    extractLocalRowDecompCost liftOnePieceP2JoinsCost applyLocalJoinsCost findEdgeIdxCost
  have hmul : jnLen * (50 * (gl.maxRepN * gl.maxRepN) + 40 + 70) =
      (110 + 50 * (gl.maxRepN * gl.maxRepN)) * jnLen := by ring
  have hmul2 : (295 + 50 * (gl.maxRepN * gl.maxRepN)) * jnLen =
      185 * jnLen + (110 + 50 * (gl.maxRepN * gl.maxRepN)) * jnLen := by ring
  wr_omega

private lemma sum_map_le_sum_range {c : ℕ} (f : ℕ → ℕ) {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ i ∈ xs, i < c) :
    (xs.map f).sum ≤ ((List.range c).map f).sum := by
  have h1 : (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by rw [← List.sum_toFinset _ hnd]
  have h2 : ((List.range c).map f).sum = ∑ i ∈ Finset.range c, f i := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))

private lemma sum_range_length_eq_start (f : ℕ → List ℕ) (c : ℕ) :
    ((List.range c).map fun i => (f i).length).sum = start f c := by
  induction c with
  | zero => simp [start]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, start_succ]

theorem liftUsedPiecesLoopCost_le {gl : GlueLayout} {trFn jnFn : ℕ → List ℕ} {usedList : List ℕ}
    (hnd : usedList.Nodup) (hlt : ∀ i ∈ usedList, i < gl.c) :
    liftUsedPiecesLoopCost gl trFn jnFn usedList ≤
      ((List.range gl.c).map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum +
      135 * start trFn gl.c +
      (295 + 50 * (gl.maxRepN * gl.maxRepN)) * start jnFn gl.c + 60 := by
  unfold liftUsedPiecesLoopCost
  wr_set Kjn := 295 + 50 * (gl.maxRepN * gl.maxRepN)
  have hdecomp : ∀ xs : List ℕ,
      (xs.map fun i => liftOnePieceCostBound gl (trFn i).length (jnFn i).length i + 60).sum =
      (xs.map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum +
      135 * (xs.map fun i => (trFn i).length).sum +
      Kjn * (xs.map fun i => (jnFn i).length).sum := fun xs => by
    induction xs with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [liftOnePieceCostBound_split gl (trFn x).length (jnFn x).length x, ih]
      have hm1 : 135 * ((trFn x).length + (t.map fun i => (trFn i).length).sum) =
          135 * (trFn x).length + 135 * (t.map fun i => (trFn i).length).sum := Nat.mul_add ..
      have hm2 : (295 + 50 * (gl.maxRepN * gl.maxRepN)) * ((jnFn x).length + (t.map fun i => (jnFn i).length).sum) =
          (295 + 50 * (gl.maxRepN * gl.maxRepN)) * (jnFn x).length +
          (295 + 50 * (gl.maxRepN * gl.maxRepN)) * (t.map fun i => (jnFn i).length).sum := Nat.mul_add ..
      dsimp only [Kjn] at ih ⊢
      wr_omega
  rw [hdecomp]
  have h1 := sum_map_le_sum_range (fun i => liftOnePieceCostBound gl 0 0 i + 60) hnd hlt
  have h2 := sum_map_le_sum_range (fun i => (trFn i).length) hnd hlt
  have h3 := sum_map_le_sum_range (fun i => (jnFn i).length) hnd hlt
  rw [sum_range_length_eq_start] at h2 h3
  have hm2 := Nat.mul_le_mul_left 135 h2
  have hm3 := Nat.mul_le_mul_left Kjn h3
  wr_omega

/-- Chunk A of Phase 1 scratch: `gBrOf`, `seenV`, `usedMark`, `usedList`, `cntCell`. -/
def liftWorkA (jN gN c : ℕ) : ℕ := jN + gN + c + c + 1
/-- Chunk B of Phase 1 scratch: `bPairs`, `bLenCell`, `ePairs`, `eLenCell`, `trPairs`, `trLenCell`, `jnPairs`, `jnLenCell`. -/
def liftWorkB (gN rM_J trCap eCap : ℕ) : ℕ := 2 * gN + 1 + 2 * eCap + 1 + 2 * trCap + 1 + 2 * rM_J + 1
/-- Chunk C of Phase 1 scratch: `lJoin`, `trOff`, `jnOff`. -/
def liftWorkC (c rM_J trCap : ℕ) : ℕ := rM_J + (c + 1 + trCap) + (c + 1 + rM_J)

/-- Phase 1 scratch prefix size inside `workBuf`. -/
def liftWorkP1Size (jN gN c rM_J trCap eCap : ℕ) : ℕ :=
  liftWorkA jN gN c + liftWorkB gN rM_J trCap eCap + liftWorkC c rM_J trCap

/-- Phase 2 tail scratch size inside `workBuf`. -/
def liftWorkP2Size (gN rN_J trCap jnCap eCap maxA maxRepN wLocCap : ℕ) : ℕ :=
  (rN_J + 1 + gN) + (rN_J + 1 + eCap) + gN +
  pieceP1BufSize maxA maxRepN trCap jnCap + pieceP2BufSize maxA maxRepN wLocCap +
  trimBranchTreeScratch gN eCap

/-- Total scratch size of `liftOneWitnessProg`. -/
def liftOneWitnessWorkSize (jN gN c rN_J rM_J trCap jnCap eCap maxA maxRepN wLocCap : ℕ) : ℕ :=
  liftWorkP1Size jN gN c rM_J trCap eCap +
  liftWorkP2Size gN rN_J trCap jnCap eCap maxA maxRepN wLocCap

lemma liftOneWitnessWorkSize_mono {jN gN c rN₁ rN₂ rM₁ rM₂ trCap jnCap eCap maxA maxRepN wLocCap : ℕ}
    (hrN : rN₁ ≤ rN₂) (hrM : rM₁ ≤ rM₂) :
    liftOneWitnessWorkSize jN gN c rN₁ rM₁ trCap jnCap eCap maxA maxRepN wLocCap ≤
    liftOneWitnessWorkSize jN gN c rN₂ rM₂ trCap jnCap eCap maxA maxRepN wLocCap := by
  unfold liftOneWitnessWorkSize liftWorkP1Size liftWorkA liftWorkB liftWorkC liftWorkP2Size; wr_omega

private lemma split_chunkA {a p1 p2 p3 p4 jN gN c : ℕ}
    (h1 : p1 = a + jN) (h2 : p2 = p1 + gN) (h3 : p3 = p2 + c) (h4 : p4 = p3 + c) :
    Assn.block a (liftWorkA jN gN c) =
      Assn.block a jN * Assn.block p1 gN * Assn.block p2 c * Assn.block p3 c * Assn.block p4 1 := by
  subst h4 h3 h2 h1; unfold liftWorkA; simp only [Assn.block_add, ← Nat.add_assoc]

private lemma split_chunkB {b p1 p2 p3 p4 p5 p6 p7 gN rM_J trCap eCap : ℕ}
    (h1 : p1 = b + 2 * gN) (h2 : p2 = p1 + 1) (h3 : p3 = p2 + 2 * eCap) (h4 : p4 = p3 + 1)
    (h5 : p5 = p4 + 2 * trCap) (h6 : p6 = p5 + 1) (h7 : p7 = p6 + 2 * rM_J) :
    Assn.block b (liftWorkB gN rM_J trCap eCap) =
      Assn.block b (2 * gN) * Assn.block p1 1 * Assn.block p2 (2 * eCap) * Assn.block p3 1 *
      Assn.block p4 (2 * trCap) * Assn.block p5 1 * Assn.block p6 (2 * rM_J) * Assn.block p7 1 := by
  subst h7 h6 h5 h4 h3 h2 h1; unfold liftWorkB; simp only [Assn.block_add, ← Nat.add_assoc]

private lemma split_chunkC {p p1 p2 c rM_J trCap : ℕ}
    (h1 : p1 = p + rM_J) (h2 : p2 = p1 + (c + 1 + trCap)) :
    Assn.block p (liftWorkC c rM_J trCap) =
      Assn.block p rM_J * Assn.block p1 (c + 1 + trCap) * Assn.block p2 (c + 1 + rM_J) := by
  subst h2 h1; unfold liftWorkC; wr_set s1 := c + 1 + trCap; wr_set s2 := c + 1 + rM_J
  simp only [Assn.block_add, ← Nat.add_assoc]

private lemma split_chunkP2 {p p1 p2 p3 p4 p5 gN rN_J trCap jnCap eCap maxA maxRepN wLocCap : ℕ}
    (h1 : p1 = p + rN_J + 1 + gN) (h2 : p2 = p1 + rN_J + 1 + eCap) (h3 : p3 = p2 + gN)
    (h4 : p4 = p3 + pieceP1BufSize maxA maxRepN trCap jnCap)
    (h5 : p5 = p4 + pieceP2BufSize maxA maxRepN wLocCap) :
    Assn.block p (liftWorkP2Size gN rN_J trCap jnCap eCap maxA maxRepN wLocCap) =
      Assn.block p (rN_J + 1 + gN) * Assn.block p1 (rN_J + 1 + eCap) * Assn.block p2 gN *
      Assn.block p3 (pieceP1BufSize maxA maxRepN trCap jnCap) *
      Assn.block p4 (pieceP2BufSize maxA maxRepN wLocCap) *
      Assn.block p5 (trimBranchTreeScratch gN eCap) := by
  have h1' : p1 = p + (rN_J + 1 + gN) := by wr_omega
  have h2' : p2 = p1 + (rN_J + 1 + eCap) := by wr_omega
  subst h5 h4 h3 h2' h1'; unfold liftWorkP2Size
  wr_set s0 := rN_J + 1 + gN; wr_set s1 := rN_J + 1 + eCap
  wr_set s3 := pieceP1BufSize maxA maxRepN trCap jnCap; wr_set s4 := pieceP2BufSize maxA maxRepN wLocCap
  wr_set s5 := trimBranchTreeScratch gN eCap
  simp only [Assn.block_add, ← Nat.add_assoc]

private lemma adj_repack_blk {offPtr n cap : ℕ} {f : ℕ → List ℕ} (hle : start f n ≤ cap) :
    Assn.adj offPtr (offPtr + n + 1) n f *
    Assn.block (offPtr + n + 1 + start f n) (cap - start f n) ≤
    Assn.block offPtr (n + 1 + cap) := by
  have h1 : Assn.adj offPtr (offPtr + n + 1) n f ≤ Assn.block offPtr (n + 1 + start f n) := by
    calc Assn.adj offPtr (offPtr + n + 1) n f
        = Assn.list offPtr (offsets n f) * Assn.list (offPtr + n + 1) (targets n f) := rfl
      _ ≤ Assn.block offPtr (n + 1) * Assn.block (offPtr + n + 1) (start f n) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets n f)) (Assn.list_le_block (length_targets n f))
      _ = Assn.block offPtr (n + 1 + start f n) := by
          rw [show offPtr + n + 1 = offPtr + (n + 1) by wr_omega, ← Assn.block_add]
  calc _ ≤ Assn.block offPtr (n + 1 + start f n) * Assn.block (offPtr + n + 1 + start f n) (cap - start f n) :=
        Assn.mul_le_mul_of_le h1 le_rfl
    _ = Assn.block offPtr (n + 1 + cap) := by
        rw [show offPtr + n + 1 + start f n = offPtr + (n + 1 + start f n) by wr_omega,
            ← Assn.block_add, show n + 1 + start f n + (cap - start f n) = n + 1 + cap by wr_omega]

/-- Three small bundled chunk assertions handed from Phase 1 to Phase 2 (6–7 atoms each). -/
def p1OutA (a jN gN c : ℕ) (gBrOf seenV usedList : List ℕ) : Assn :=
  Assn.list a gBrOf * Assn.list (a + jN) seenV * Assn.block (a + jN + gN) c *
  Assn.list (a + jN + gN + c) usedList *
  Assn.block (a + jN + gN + c + usedList.length) (c - usedList.length) *
  ((a + jN + gN + c + c) ↦ usedList.length)

def p1OutB (b gN rM_J trCap eCap : ℕ) (bPairs ePairs : List (ℕ × ℕ)) : Assn :=
  let bLenCell := b + 2 * gN
  let ePairsPtr := bLenCell + 1
  let eLenCell := ePairsPtr + 2 * eCap
  let trPairsPtr := eLenCell + 1
  Assn.list b (edgeCells bPairs) *
  Assn.block (b + 2 * bPairs.length) (2 * gN - 2 * bPairs.length) *
  (bLenCell ↦ bPairs.length) *
  Assn.list ePairsPtr (edgeCells ePairs) *
  Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
  (eLenCell ↦ ePairs.length) *
  Assn.block trPairsPtr (2 * trCap + 1 + 2 * rM_J + 1)

def p1OutC (p c rM_J trCap : ℕ) (lJoin : List ℕ) (trFn jnFn : ℕ → List ℕ) : Assn :=
  let trOffPtr := p + rM_J
  let jnOffPtr := trOffPtr + (c + 1 + trCap)
  Assn.list p lJoin *
  Assn.adj trOffPtr (trOffPtr + c + 1) c trFn *
  Assn.block (trOffPtr + c + 1 + start trFn c) (trCap - start trFn c) *
  Assn.adj jnOffPtr (jnOffPtr + c + 1) c jnFn *
  Assn.block (jnOffPtr + c + 1 + start jnFn c) (rM_J - start jnFn c)

/-! ## Section 2: `liftOneWitnessP1WrapProg` (Phase 1 over 3 chunks A, B, C) -/

wram_def liftOneWitnessP1WrapProg (phase1P : ℕ)
    (wJPtr, rN_J, rM_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
     bufA, bufB, bufC, trCap, eCap) {
  seenVPtr := bufA + jN
  usedMarkPtr := seenVPtr + gN
  usedListPtr := usedMarkPtr + c
  cntCell := usedListPtr + c
  bLenCell := bufB + gN + gN
  ePairsPtr := bLenCell + 1
  eLenCell := ePairsPtr + eCap + eCap
  trPairsPtr := eLenCell + 1
  trLenCell := trPairsPtr + trCap + trCap
  jnPairsPtr := trLenCell + 1
  jnLenCell := jnPairsPtr + rM_J + rM_J
  trOffPtr := bufC + rM_J
  jnOffPtr := trOffPtr + c + 1 + trCap
  jPtr := phase1P(wJPtr, rN_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
    bufA, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
    bufB, bLenCell, ePairsPtr, eLenCell,
    trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, bufC,
    trOffPtr, jnOffPtr)
  return jPtr
}

def LiftP1WrapPre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (trCap eCap wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr bufA bufB bufC : ℕ) : Prop :=
  R_J.IsValid X_J.length ∧ W_J.IsValid gl.CG.J X_J R_J ∧
  (encLists W_J.branchTrees).length ≤ trCap ∧ (encLists W_J.branchTrees).length ≤ eCap ∧
  wJPtr + W_J.encode.length < 2 ^ w ∧
  uPtr + gl.uList.length < 2 ^ w ∧ vOwnerPtr + gl.CG.J.n < 2 ^ w ∧
  eSupPtr + gl.CG.J.m < 2 ^ w ∧ eOrigPtr + gl.CG.J.m < 2 ^ w ∧
  bufA + liftWorkA gl.CG.J.n gl.G.n gl.c < 2 ^ w ∧
  bufB + liftWorkB gl.G.n R_J.graph.m trCap eCap < 2 ^ w ∧
  bufC + liftWorkC gl.c R_J.graph.m trCap < 2 ^ w ∧
  2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 2 < 2 ^ w ∧ 2 * trCap + 2 < 2 ^ w ∧
  2 * R_J.graph.m + 2 < 2 ^ w ∧ gl.c + 1 + trCap + 2 < 2 ^ w ∧
  gl.c + 1 + R_J.graph.m + 2 < 2 ^ w ∧ gl.CG.J.n + 2 < 2 ^ w ∧ gl.CG.J.m + 2 < 2 ^ w ∧
  W_J.encode.length + 2 < 2 ^ w ∧ R_J.graph.n + 2 < 2 ^ w

def liftOneWitnessP1WrapSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, trCap, eCap) args =>
    ⨆ (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (bufA : ℕ) (bufB : ℕ) (bufC : ℕ),
    ⌜args = [wJPtr, R_J.graph.n, R_J.graph.m, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, bufA, bufB, bufC, trCap, eCap] ∧
      LiftP1WrapPre w gl X_J R_J W_J trCap eCap wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr bufA bufB bufC⌝ *
    Assn.list wJPtr W_J.encode * Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
    Assn.block bufA (liftWorkA gl.CG.J.n gl.G.n gl.c) *
    Assn.block bufB (liftWorkB gl.G.n R_J.graph.m trCap eCap) *
    Assn.block bufC (liftWorkC gl.c R_J.graph.m trCap)
  post := fun (gl, X_J, R_J, W_J, trCap, eCap) args jPtr =>
    ⨆ (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (bufA : ℕ) (bufB : ℕ) (bufC : ℕ)
      (gBrOf : List ℕ) (trFn : ℕ → List ℕ) (jnFn : ℕ → List ℕ) (usedList : List ℕ)
      (seenV : List ℕ) (bPairs : List (ℕ × ℕ)) (ePairs : List (ℕ × ℕ)) (lJoin : List ℕ),
    ⌜args = [wJPtr, R_J.graph.n, R_J.graph.m, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, bufA, bufB, bufC, trCap, eCap] ∧
      jPtr = wJPtr + (encLists W_J.branches).length + (encLists W_J.branchTrees).length ∧
      LiftPhase1Post gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin⌝ *
    Assn.list wJPtr W_J.encode * Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
    p1OutA bufA gl.CG.J.n gl.G.n gl.c gBrOf seenV usedList *
    p1OutB bufB gl.G.n R_J.graph.m trCap eCap bPairs ePairs *
    p1OutC bufC gl.c R_J.graph.m trCap lJoin trFn jnFn

def liftOneWitnessP1WrapCost (gl : GlueLayout) (R_J : ConcreteRow) (W_J : RowWitness) : ℕ :=
  liftWitnessPhase1Cost gl R_J W_J + 120

theorem liftOneWitnessP1Wrap_meets {w : ℕ} {prog : Program} {f phase1P : ℕ}
    (hp : prog.procs[f]? = some (liftOneWitnessP1WrapProg phase1P))
    (hp1 : Meets w prog phase1P ((liftWitnessPhase1Spec w).withCost fun x _ =>
      liftWitnessPhase1Cost x.1 x.2.2.1 x.2.2.2.1)) :
    Meets w prog f ((liftOneWitnessP1WrapSpec w).withCost fun x _ =>
      liftOneWitnessP1WrapCost x.1 x.2.2.1 x.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, trCap, eCap⟩ with hpre
  rcases hpre with ⟨hRJ, hWJ, htrCap, heCap, hwJW, huW, hvoW, hesW, heoW, hWA, hWB, hWC,
    h2gW, h2eW, h2tW, h2mW, hctW, hcmW, hjN2W, hjM2W, hwJ2W, hrN2W⟩
  unfold liftWorkA at hWA; unfold liftWorkB at hWB; unfold liftWorkC at hWC
  sep_step; sep_step; sep_step; sep_step -- seenV, usedMark, usedList, cnt
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- bLen, ePairs, eLen, trPairs, trLen, jnPairs, jnLen
  sep_step; sep_step -- trOff, jnOff
  have ha1 : seenVPtr = bufA + gl.CG.J.n := ‹seenVPtr = _›
  have ha2 : usedMarkPtr = seenVPtr + gl.G.n := ‹usedMarkPtr = _›
  have ha3 : usedListPtr = usedMarkPtr + gl.c := ‹usedListPtr = _›
  have ha4 : cntCell = usedListPtr + gl.c := ‹cntCell = _›
  have hb1 : bLenCell = bufB + 2 * gl.G.n := by wr_omega
  have hb3 : eLenCell = (bLenCell + 1) + 2 * eCap := by wr_omega
  have hb5 : trLenCell = (eLenCell + 1) + 2 * trCap := by wr_omega
  have hb7 : jnLenCell = (trLenCell + 1) + 2 * R_J.graph.m := by wr_omega
  have hc1 : trOffPtr = bufC + R_J.graph.m := ‹trOffPtr = _›
  have hc2 : jnOffPtr = trOffPtr + (gl.c + 1 + trCap) := by wr_omega
  sep_apply (split_chunkA ha1 ha2 ha3 ha4)
  sep_apply (split_chunkB hb1 rfl hb3 rfl hb5 rfl hb7)
  sep_apply (split_chunkC hc1 hc2)
  have hp1Pre : LiftPhase1Pre w gl X_J R_J W_J eCap trCap
      wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr bufA seenVPtr usedMarkPtr usedListPtr cntCell
      bufB bLenCell (bLenCell + 1) eLenCell (eLenCell + 1) trLenCell (trLenCell + 1) jnLenCell
      bufC trOffPtr jnOffPtr :=
    ⟨⟨hRJ, hWJ, heCap, htrCap, hwJW, huW, hvoW, hesW, heoW,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      h2gW, h2eW, h2tW, h2mW, by wr_omega, hjN2W, hjM2W, hwJ2W, hrN2W⟩,
     by wr_omega, hctW, by wr_omega, hcmW⟩
  sep_step from (gl, X_J, R_J, W_J, eCap, trCap) -- phase1P
  have hpackA : Assn.list bufA gBrOf * Assn.list seenVPtr seenV * Assn.block usedMarkPtr gl.c *
      Assn.list usedListPtr usedList * Assn.block (usedListPtr + usedList.length) (gl.c - usedList.length) *
      (cntCell ↦ usedList.length) = p1OutA bufA gl.CG.J.n gl.G.n gl.c gBrOf seenV usedList := by
    subst ha4 ha3 ha2 ha1; rfl
  have hpackB_tail : Assn.block (eLenCell + 1) (2 * trCap) * Assn.block trLenCell 1 *
      Assn.block (trLenCell + 1) (2 * R_J.graph.m) * Assn.block jnLenCell 1 =
      Assn.block (eLenCell + 1) (2 * trCap + 1 + 2 * R_J.graph.m + 1) := by
    subst hb7 hb5; simp only [Assn.block_add, ← Nat.add_assoc]
  sep_apply hpackB_tail
  have hpackB : Assn.list bufB (edgeCells bPairs) *
      Assn.block (bufB + 2 * bPairs.length) (2 * gl.G.n - 2 * bPairs.length) * (bLenCell ↦ bPairs.length) *
      Assn.list (bLenCell + 1) (edgeCells ePairs) *
      Assn.block (bLenCell + 1 + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) * (eLenCell ↦ ePairs.length) *
      Assn.block (eLenCell + 1) (2 * trCap + 1 + 2 * R_J.graph.m + 1) =
      p1OutB bufB gl.G.n R_J.graph.m trCap eCap bPairs ePairs := by
    subst hb3 hb1; rfl
  have hpackC : Assn.list bufC lJoin *
      Assn.adj trOffPtr (trOffPtr + gl.c + 1) gl.c trFn *
      Assn.block (trOffPtr + gl.c + 1 + start trFn gl.c) (trCap - start trFn gl.c) *
      Assn.adj jnOffPtr (jnOffPtr + gl.c + 1) gl.c jnFn *
      Assn.block (jnOffPtr + gl.c + 1 + start jnFn gl.c) (R_J.graph.m - start jnFn gl.c) =
      p1OutC bufC gl.c R_J.graph.m trCap lJoin trFn jnFn := by
    subst hc2 hc1; rfl
  sep_apply hpackA
  sep_apply hpackB
  sep_apply hpackC
  unfold liftOneWitnessP1WrapCost
  sep_step -- return jPtr

/-! ## Section 3: `liftOneWitnessP2WrapProg` (Phase 2 over chunks A, B, C, P2) -/

wram_def liftOneWitnessP2WrapProg (phase2P : ℕ)
    (gPtr, jPtr, rN_J, rM_J, jN, gN, c, eLocUPtr, eLocVPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     outPtr, bufA, bufB, bufC, p2WorkBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz) {
  bLenCell := bufB + gN + gN
  eLenCell := bLenCell + 1 + eCap + eCap
  jnOffPtr := bufC + rM_J + c + 1 + trCap
  eOffPtr := p2WorkBuf + rN_J + 1 + gN
  p1Buf := eOffPtr + rN_J + 1 + eCap + gN
  endP := phase2P(gPtr, gN, rN_J, rM_J, bufA + jN + gN + c + c, bufA + jN + gN + c, bufA, jPtr, eLocUPtr, eLocVPtr,
    bufC + rM_J, bufC + rM_J + c + 1, jnOffPtr, jnOffPtr + c + 1,
    portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
    origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
    bufA + jN, bufB, bLenCell, bLenCell + 1, eLenCell, bufC,
    p1Buf, p1Buf + p1Sz, trCap, jnCap, maxA, maxRepN, wLocCap,
    p2WorkBuf, eOffPtr, eOffPtr + rN_J + 1 + eCap, outPtr, p1Buf + p1Sz + p2Sz)
  return endP
}

def LiftP2WrapPre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ) (usedList seenV : List ℕ)
    (bPairs ePairs : List (ℕ × ℕ)) (lJoin : List ℕ)
    (trCap jnCap eCap outCap gPtr jPtr eLocUPtr eLocVPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     outPtr bufA bufB bufC p2WorkBuf : ℕ) : Prop :=
  (∀ v ∈ X_J, v < gl.uList.length) ∧
  R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
  LiftPhase1Post gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin ∧
  (encLists W_J.branchTrees).length ≤ trCap ∧ R_J.graph.m ≤ jnCap ∧
  (encLists W_J.branchTrees).length + start gl.tblFn gl.c ≤ eCap ∧
  2 * (1 + R_J.graph.n + gl.G.n) + (1 + R_J.graph.m) ≤ outCap ∧
  (∀ fi : Fin gl.c, (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
    (gl.entries fi).length + 2 < 2 ^ w) ∧
  gPtr + gl.G.encode.length < 2 ^ w ∧ jPtr + (encList W_J.joinEdges).length < 2 ^ w ∧
  eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
  portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
  repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
  origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
  origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
  tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
  outPtr + outCap < 2 ^ w ∧
  bufA + liftWorkA gl.CG.J.n gl.G.n gl.c < 2 ^ w ∧
  bufB + liftWorkB gl.G.n R_J.graph.m trCap eCap < 2 ^ w ∧
  bufC + liftWorkC gl.c R_J.graph.m trCap < 2 ^ w ∧
  p2WorkBuf + liftWorkP2Size gl.G.n R_J.graph.n trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w ∧
  2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧ gl.G.m * 2 + 4 < 2 ^ w ∧
  2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 4 < 2 ^ w ∧ 2 * trCap + 4 < 2 ^ w ∧
  2 * jnCap + 4 < 2 ^ w ∧ R_J.graph.n + 1 + gl.G.n + 2 < 2 ^ w ∧
  R_J.graph.n + 1 + eCap + 2 < 2 ^ w ∧ gl.CG.J.n + 2 < 2 ^ w ∧
  gl.c + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w

def liftOneWitnessP2WrapSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × List ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, seenV, bPairs, ePairs, lJoin,
              trCap, jnCap, eCap, outCap) args =>
    ⨆ (gPtr : ℕ) (jPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (outPtr : ℕ) (bufA : ℕ) (bufB : ℕ) (bufC : ℕ) (p2WorkBuf : ℕ),
    ⌜args = [gPtr, jPtr, R_J.graph.n, R_J.graph.m, gl.CG.J.n, gl.G.n, gl.c, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        outPtr, bufA, bufB, bufC, p2WorkBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap] ∧
      LiftP2WrapPre w gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin
        trCap jnCap eCap outCap gPtr jPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        outPtr bufA bufB bufC p2WorkBuf⌝ *
    Assn.list gPtr gl.G.encode * Assn.list jPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.block outPtr outCap *
    p1OutA bufA gl.CG.J.n gl.G.n gl.c gBrOf seenV usedList *
    p1OutB bufB gl.G.n R_J.graph.m trCap eCap bPairs ePairs *
    p1OutC bufC gl.c R_J.graph.m trCap lJoin trFn jnFn *
    Assn.block p2WorkBuf (liftWorkP2Size gl.G.n R_J.graph.n trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, X_J, R_J, W_J, _gBrOf, _trFn, _jnFn, _usedList, _seenV, _bPairs, _ePairs, _lJoin,
               trCap, jnCap, eCap, outCap) args endP =>
    ⨆ (gPtr : ℕ) (jPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (outPtr : ℕ) (bufA : ℕ) (bufB : ℕ) (bufC : ℕ)
      (p2WorkBuf : ℕ) (W_G : RowWitness),
    ⌜args = [gPtr, jPtr, R_J.graph.n, R_J.graph.m, gl.CG.J.n, gl.G.n, gl.c, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        outPtr, bufA, bufB, bufC, p2WorkBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap] ∧
      endP = outPtr + W_G.encode.length ∧
      W_G.encode.length ≤ outCap ∧
      W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J⌝ *
    Assn.list gPtr gl.G.encode * Assn.list jPtr (encList W_J.joinEdges) *
    Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list outPtr W_G.encode *
    Assn.block (outPtr + W_G.encode.length) (outCap - W_G.encode.length) *
    Assn.block bufA (liftWorkA gl.CG.J.n gl.G.n gl.c) *
    Assn.block bufB (liftWorkB gl.G.n R_J.graph.m trCap eCap) *
    Assn.block bufC (liftWorkC gl.c R_J.graph.m trCap) *
    Assn.block p2WorkBuf (liftWorkP2Size gl.G.n R_J.graph.n trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)

def liftOneWitnessP2WrapCost (gl : GlueLayout) (R_J : ConcreteRow) (W_J : RowWitness) (eCap : ℕ) : ℕ :=
  ((List.range gl.c).map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum +
  135 * (encLists W_J.branchTrees).length +
  (295 + 50 * (gl.maxRepN * gl.maxRepN)) * R_J.graph.m + 60 +
  liftWitnessPhase2EmitCost gl.G.n R_J.graph.n R_J.graph.m gl.G.n eCap + 300

private lemma mk_p2_pre {w : ℕ} {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    {gBrOf : List ℕ} {trFn jnFn : ℕ → List ℕ} {usedList seenV : List ℕ}
    {bPairs ePairs : List (ℕ × ℕ)} {lJoin : List ℕ}
    {trCap jnCap eCap outCap gPtr jPtr eLocUPtr eLocVPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     outPtr bufA bufB bufC p2WorkBuf
     seenVPtr usedListPtr cntCell bLenCell eLenCell trOffPtr jnOffPtr
     eOffPtr vIdxPtr p1Buf p2Buf trimScr : ℕ}
    (hpre : LiftP2WrapPre w gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin
      trCap jnCap eCap outCap gPtr jPtr eLocUPtr eLocVPtr
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
      outPtr bufA bufB bufC p2WorkBuf)
    (ha1 : seenVPtr = bufA + gl.CG.J.n) (ha3 : usedListPtr = seenVPtr + gl.G.n + gl.c)
    (ha4 : cntCell = usedListPtr + gl.c) (hb1 : bLenCell = bufB + 2 * gl.G.n)
    (hb3 : eLenCell = (bLenCell + 1) + 2 * eCap) (hc1 : trOffPtr = bufC + R_J.graph.m)
    (hc2 : jnOffPtr = trOffPtr + (gl.c + 1 + trCap))
    (hp1_eq : eOffPtr = p2WorkBuf + R_J.graph.n + 1 + gl.G.n)
    (hp2_eq : vIdxPtr = eOffPtr + R_J.graph.n + 1 + eCap)
    (hp3_eq : p1Buf = vIdxPtr + gl.G.n)
    (hp4_eq : p2Buf = p1Buf + pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap)
    (hp5_eq : trimScr = p2Buf + pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap) :
    LiftPhase2Pre w gl X_J R_J W_J gBrOf trFn jnFn usedList trCap jnCap eCap outCap
      seenV bPairs ePairs lJoin
      gPtr cntCell usedListPtr bufA jPtr eLocUPtr eLocVPtr
      trOffPtr (trOffPtr + gl.c + 1) jnOffPtr (jnOffPtr + gl.c + 1)
      portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
      seenVPtr bufB bLenCell (bLenCell + 1) eLenCell bufC p1Buf p2Buf
      p2WorkBuf eOffPtr vIdxPtr outPtr trimScr := by
  rcases hpre with ⟨hXJ_lt, hRJ, hRJ_det, hWJ, hP1, htrCap, hjnCap, heCapTot, houtCap, hEntW,
    hgW, hjPW, heluW, helvW, hpoW, hpdW, hrnW, hrpoW, hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW,
    houtW, hWA, hWB, hWC, hW2, h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW, hrnbW, hrneW, hjN2W, hc2W, hwCapW⟩
  unfold liftWorkA at hWA; unfold liftWorkB at hWB; unfold liftWorkC at hWC; unfold liftWorkP2Size at hW2
  have hP1' := hP1
  obtain ⟨hSc, huNd, huLt, _, hseen0, _, _, he0_len, _, hlj0_len, _, hstTr, hstJn, hFnLe⟩ := hP1'
  have hused_tbl_le : (usedList.map fun i => (gl.tblFn i).length).sum ≤ start gl.tblFn gl.c := by
    have := sum_map_le_sum_range (fun i => (gl.tblFn i).length) huNd huLt
    rwa [sum_range_length_eq_start] at this
  have hused_len_le : usedList.length ≤ gl.c := by
    have hsub : usedList.toFinset ⊆ Finset.range gl.c := fun i hi => Finset.mem_range.mpr (huLt i (List.mem_toFinset.mp hi))
    have hc := Finset.card_le_card hsub; rwa [List.toFinset_card_of_nodup huNd, Finset.card_range] at hc
  exact ⟨⟨huNd, huLt, hXJ_lt, hRJ, hRJ_det, hWJ, hSc,
    fun i _ => ⟨le_trans (hFnLe i).1 htrCap, le_trans (hFnLe i).2 hjnCap⟩,
    hseen0, by wr_omega, hlj0_len, hEntW, by wr_omega, by wr_omega, by wr_omega, hjPW, heluW, helvW,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, hpoW, hpdW, hrnW, hrpoW, hovoW, hovdW, hoeoW, hoedW,
    htbloW, htbldW, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    h2nnW, hjN2W, by wr_omega, h2gW, by wr_omega, h2trW, h2jnW, hwCapW⟩,
   hP1, houtCap, hgW, by wr_omega, by wr_omega, by wr_omega, by wr_omega, houtW, by wr_omega,
   hgmW, hrnbW, hrneW, by wr_omega, h2eW⟩

theorem liftOneWitnessP2Wrap_meets {w : ℕ} {prog : Program} {f phase2P : ℕ}
    (hp : prog.procs[f]? = some (liftOneWitnessP2WrapProg phase2P))
    (hp2 : Meets w prog phase2P ((liftWitnessPhase2Spec w).withCost fun x _ =>
      liftWitnessPhase2Cost x.1 x.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1)) :
    Meets w prog f ((liftOneWitnessP2WrapSpec w).withCost fun x _ =>
      liftOneWitnessP2WrapCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, seenV, bPairs, ePairs, lJoin,
             trCap, jnCap, eCap, outCap⟩ with hpre
  have hpre' := hpre
  rcases hpre' with ⟨_, _, _, _, hP1, htrCap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hWA, hWB, hWC, hW2, _⟩
  unfold liftWorkA at hWA; unfold liftWorkB at hWB; unfold liftWorkC at hWC; unfold liftWorkP2Size at hW2
  sep_step; sep_step; sep_step; sep_step; sep_step -- bLen, eLen, jnOff, eOff, p1Buf
  have hb1 : bLenCell = bufB + 2 * gl.G.n := by wr_omega
  have hb3 : eLenCell = (bLenCell + 1) + 2 * eCap := by wr_omega
  have hc2 : jnOffPtr = (bufC + R_J.graph.m) + (gl.c + 1 + trCap) := by wr_omega
  have hp1_eq : eOffPtr = p2WorkBuf + R_J.graph.n + 1 + gl.G.n := ‹eOffPtr = _›
  have hp3_eq : p1Buf = eOffPtr + R_J.graph.n + 1 + eCap + gl.G.n := ‹p1Buf = _›
  have hunA : p1OutA bufA gl.CG.J.n gl.G.n gl.c gBrOf seenV usedList =
      Assn.list bufA gBrOf * Assn.list (bufA + gl.CG.J.n) seenV * Assn.block (bufA + gl.CG.J.n + gl.G.n) gl.c *
      Assn.list (bufA + gl.CG.J.n + gl.G.n + gl.c) usedList *
      Assn.block (bufA + gl.CG.J.n + gl.G.n + gl.c + usedList.length) (gl.c - usedList.length) *
      ((bufA + gl.CG.J.n + gl.G.n + gl.c + gl.c) ↦ usedList.length) := rfl
  have hunB : p1OutB bufB gl.G.n R_J.graph.m trCap eCap bPairs ePairs =
      Assn.list bufB (edgeCells bPairs) * Assn.block (bufB + 2 * bPairs.length) (2 * gl.G.n - 2 * bPairs.length) *
      (bLenCell ↦ bPairs.length) * Assn.list (bLenCell + 1) (edgeCells ePairs) *
      Assn.block (bLenCell + 1 + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
      (eLenCell ↦ ePairs.length) * Assn.block (eLenCell + 1) (2 * trCap + 1 + 2 * R_J.graph.m + 1) := by
    subst hb3 hb1; rfl
  have hunC : p1OutC bufC gl.c R_J.graph.m trCap lJoin trFn jnFn =
      Assn.list bufC lJoin * Assn.adj (bufC + R_J.graph.m) ((bufC + R_J.graph.m) + gl.c + 1) gl.c trFn *
      Assn.block ((bufC + R_J.graph.m) + gl.c + 1 + start trFn gl.c) (trCap - start trFn gl.c) *
      Assn.adj jnOffPtr (jnOffPtr + gl.c + 1) gl.c jnFn *
      Assn.block (jnOffPtr + gl.c + 1 + start jnFn gl.c) (R_J.graph.m - start jnFn gl.c) := by
    subst hc2; rfl
  sep_apply hunA; sep_apply hunB; sep_apply hunC
  sep_apply (split_chunkP2 hp1_eq rfl hp3_eq rfl rfl)
  have hp2Pre := mk_p2_pre hpre rfl rfl rfl hb1 hb3 rfl hc2 hp1_eq rfl hp3_eq rfl rfl
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, trCap, jnCap, eCap, outCap,
                 seenV, bPairs, ePairs, lJoin) -- phase2P
  obtain ⟨hSc, huNd, huLt, _, _, _, _, _, _, _, _, hstTr, hstJn, _⟩ := hP1
  have hused_len_le : usedList.length ≤ gl.c := by
    have hsub : usedList.toFinset ⊆ Finset.range gl.c := fun i hi => Finset.mem_range.mpr (huLt i (List.mem_toFinset.mp hi))
    have hc := Finset.card_le_card hsub; rwa [List.toFinset_card_of_nodup huNd, Finset.card_range] at hc
  sep_apply (show Assn.list bufA gBrOf ≤ Assn.block bufA gl.CG.J.n from Assn.list_le_block hSc.gBrOf_len)
  sep_apply (show Assn.list (bufA + gl.CG.J.n + gl.G.n + gl.c) usedList *
      Assn.block (bufA + gl.CG.J.n + gl.G.n + gl.c + usedList.length) (gl.c - usedList.length) ≤
      Assn.block (bufA + gl.CG.J.n + gl.G.n + gl.c) gl.c by
    calc _ ≤ Assn.block (bufA + gl.CG.J.n + gl.G.n + gl.c) usedList.length *
              Assn.block (bufA + gl.CG.J.n + gl.G.n + gl.c + usedList.length) (gl.c - usedList.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' hused_len_le])
  sep_apply (adj_repack_blk (offPtr := bufC + R_J.graph.m) (n := gl.c) (cap := trCap) (f := trFn) (by wr_omega))
  sep_apply (adj_repack_blk (offPtr := jnOffPtr) (n := gl.c) (cap := R_J.graph.m) (f := jnFn) hstJn)
  sep_apply (split_chunkA (a := bufA) (jN := gl.CG.J.n) (gN := gl.G.n) (c := gl.c) rfl rfl rfl rfl).symm
  have hmergeB : Assn.block bufB (2 * gl.G.n) * Assn.block bLenCell 1 *
      Assn.block (bLenCell + 1) (2 * eCap) * Assn.block eLenCell 1 *
      Assn.block (eLenCell + 1) (2 * trCap + 1 + 2 * R_J.graph.m + 1) =
      Assn.block bufB (liftWorkB gl.G.n R_J.graph.m trCap eCap) := by
    rw [show liftWorkB gl.G.n R_J.graph.m trCap eCap =
        2 * gl.G.n + 1 + 2 * eCap + 1 + (2 * trCap + 1 + 2 * R_J.graph.m + 1) by unfold liftWorkB; wr_omega]
    subst hb3 hb1; wr_set sT := 2 * trCap + 1 + 2 * R_J.graph.m + 1
    simp only [Assn.block_add, ← Nat.add_assoc]
  sep_apply hmergeB
  sep_apply (split_chunkC (p := bufC) (c := gl.c) (rM_J := R_J.graph.m) (trCap := trCap) rfl hc2).symm
  sep_apply (split_chunkP2 hp1_eq rfl hp3_eq rfl rfl).symm
  have hloop_le := liftUsedPiecesLoopCost_le (gl := gl) (trFn := trFn) (jnFn := jnFn) huNd huLt
  have htr_mul := Nat.mul_le_mul_left 135 hstTr
  have hjn_mul := Nat.mul_le_mul_left (295 + 50 * (gl.maxRepN * gl.maxRepN)) hstJn
  have hp2_cost_le : liftWitnessPhase2Cost gl R_J trFn jnFn usedList eCap ≤
      ((List.range gl.c).map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum +
      135 * (encLists W_J.branchTrees).length +
      (295 + 50 * (gl.maxRepN * gl.maxRepN)) * R_J.graph.m + 60 +
      liftWitnessPhase2EmitCost gl.G.n R_J.graph.n R_J.graph.m gl.G.n eCap + 100 := by
    unfold liftWitnessPhase2Cost; wr_omega
  unfold liftOneWitnessP2WrapCost
  sep_step -- return endP

/-! ## Section 4: `liftOneWitnessProg` (thin 6-line composition!) -/

wram_def liftOneWitnessProg (p1WrapP p2WrapP : ℕ)
    (gPtr, wJPtr, rN_J, rM_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
     portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
     origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
     outPtr, workBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz, szA, szB, szC) {
  bufB := workBuf + szA
  bufC := bufB + szB
  p2WorkBuf := bufC + szC
  jPtr := p1WrapP(wJPtr, rN_J, rM_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
    workBuf, bufB, bufC, trCap, eCap)
  endP := p2WrapP(gPtr, jPtr, rN_J, rM_J, jN, gN, c, eLocUPtr, eLocVPtr,
    portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
    origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
    outPtr, workBuf, bufB, bufC, p2WorkBuf, trCap, jnCap, eCap, maxA, maxRepN, wLocCap, p1Sz, p2Sz)
  return endP
}

def LiftOneWitnessPre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (trCap jnCap eCap outCap : ℕ)
    (gPtr wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
     portsOffPtr portsDataPtr repNPtr repPrivOffPtr
     origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
     outPtr workBuf : ℕ) : Prop :=
  (∀ v ∈ X_J, v < gl.uList.length) ∧
  R_J.IsValid X_J.length ∧ R_J.detail ≤ gl.d ∧ W_J.IsValid gl.CG.J X_J R_J ∧
  (encLists W_J.branchTrees).length ≤ trCap ∧ R_J.graph.m ≤ jnCap ∧
  (encLists W_J.branchTrees).length + start gl.tblFn gl.c ≤ eCap ∧
  2 * (1 + R_J.graph.n + gl.G.n) + (1 + R_J.graph.m) ≤ outCap ∧
  (∀ fi : Fin gl.c, (∀ e ∈ gl.entries fi, e.1.graph.n + 2 < 2 ^ w ∧ e.1.graph.m + 2 < 2 ^ w) ∧
    (gl.entries fi).length + 2 < 2 ^ w) ∧
  gPtr + gl.G.encode.length < 2 ^ w ∧ wJPtr + W_J.encode.length < 2 ^ w ∧
  uPtr + gl.uList.length < 2 ^ w ∧ vOwnerPtr + gl.CG.J.n < 2 ^ w ∧
  eSupPtr + gl.CG.J.m < 2 ^ w ∧ eOrigPtr + gl.CG.J.m < 2 ^ w ∧
  eLocUPtr + gl.CG.J.m < 2 ^ w ∧ eLocVPtr + gl.CG.J.m < 2 ^ w ∧
  portsOffPtr + (gl.c + 1) < 2 ^ w ∧ portsDataPtr + start gl.portsFn gl.c < 2 ^ w ∧
  repNPtr + gl.c < 2 ^ w ∧ repPrivOffPtr + gl.c < 2 ^ w ∧
  origVOffPtr + (gl.c + 1) < 2 ^ w ∧ origVDataPtr + start gl.origVFn gl.c < 2 ^ w ∧
  origEOffPtr + (gl.c + 1) < 2 ^ w ∧ origEDataPtr + start gl.origEFn gl.c < 2 ^ w ∧
  tblOffPtr + (gl.c + 1) < 2 ^ w ∧ tblDataPtr + start gl.tblFn gl.c < 2 ^ w ∧
  outPtr + outCap < 2 ^ w ∧
  workBuf + liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m
    trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap < 2 ^ w ∧
  2 * gl.maxRepN * gl.maxRepN + 4 < 2 ^ w ∧
  gl.G.m * 2 + 4 < 2 ^ w ∧ 2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 4 < 2 ^ w ∧
  2 * trCap + 4 < 2 ^ w ∧ 2 * jnCap + 4 < 2 ^ w ∧
  gl.c + 1 + trCap + 2 < 2 ^ w ∧ gl.c + 1 + R_J.graph.m + 2 < 2 ^ w ∧
  R_J.graph.n + 1 + gl.G.n + 2 < 2 ^ w ∧ R_J.graph.n + 1 + eCap + 2 < 2 ^ w ∧
  gl.CG.J.n + 2 < 2 ^ w ∧ gl.CG.J.m + 2 < 2 ^ w ∧
  W_J.encode.length + 2 < 2 ^ w ∧ gl.wLocCap + 2 < 2 ^ w

def liftOneWitnessSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, trCap, jnCap, eCap, outCap) args =>
    ⨆ (gPtr : ℕ) (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (outPtr : ℕ) (workBuf : ℕ),
    ⌜args = [gPtr, wJPtr, R_J.graph.n, R_J.graph.m, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        outPtr, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c,
        liftWorkB gl.G.n R_J.graph.m trCap eCap,
        liftWorkC gl.c R_J.graph.m trCap] ∧
      LiftOneWitnessPre w gl X_J R_J W_J trCap jnCap eCap outCap
        gPtr wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr eLocUPtr eLocVPtr
        portsOffPtr portsDataPtr repNPtr repPrivOffPtr
        origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
        outPtr workBuf⌝ *
    Assn.list gPtr gl.G.encode * Assn.list wJPtr W_J.encode *
    Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
    Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.block outPtr outCap *
    Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)
  post := fun (gl, X_J, R_J, W_J, trCap, jnCap, eCap, outCap) args endP =>
    ⨆ (gPtr : ℕ) (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (eLocUPtr : ℕ) (eLocVPtr : ℕ)
      (portsOffPtr : ℕ) (portsDataPtr : ℕ) (repNPtr : ℕ) (repPrivOffPtr : ℕ)
      (origVOffPtr : ℕ) (origVDataPtr : ℕ) (origEOffPtr : ℕ) (origEDataPtr : ℕ)
      (tblOffPtr : ℕ) (tblDataPtr : ℕ) (outPtr : ℕ) (workBuf : ℕ) (W_G : RowWitness),
    ⌜args = [gPtr, wJPtr, R_J.graph.n, R_J.graph.m, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr, eLocUPtr, eLocVPtr,
        portsOffPtr, portsDataPtr, repNPtr, repPrivOffPtr,
        origVOffPtr, origVDataPtr, origEOffPtr, origEDataPtr, tblOffPtr, tblDataPtr,
        outPtr, workBuf, trCap, jnCap, eCap, gl.maxA, gl.maxRepN, gl.wLocCap,
        pieceP1BufSize gl.maxA gl.maxRepN trCap jnCap,
        pieceP2BufSize gl.maxA gl.maxRepN gl.wLocCap,
        liftWorkA gl.CG.J.n gl.G.n gl.c,
        liftWorkB gl.G.n R_J.graph.m trCap eCap,
        liftWorkC gl.c R_J.graph.m trCap] ∧
      endP = outPtr + W_G.encode.length ∧
      W_G.encode.length ≤ outCap ∧
      W_G.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) R_J⌝ *
    Assn.list gPtr gl.G.encode * Assn.list wJPtr W_J.encode *
    Assn.list uPtr gl.uList * Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup * Assn.list eOrigPtr gl.eOrig *
    Assn.list eLocUPtr gl.eLocU * Assn.list eLocVPtr gl.eLocV *
    Assn.adj portsOffPtr portsDataPtr gl.c gl.portsFn *
    Assn.list repNPtr gl.repN * Assn.list repPrivOffPtr gl.repPrivOff *
    Assn.adj origVOffPtr origVDataPtr gl.c gl.origVFn *
    Assn.adj origEOffPtr origEDataPtr gl.c gl.origEFn *
    Assn.adj tblOffPtr tblDataPtr gl.c gl.tblFn *
    Assn.list outPtr W_G.encode *
    Assn.block (outPtr + W_G.encode.length) (outCap - W_G.encode.length) *
    Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap)

def liftOneWitnessCost (gl : GlueLayout) (R_J : ConcreteRow) (W_J : RowWitness) (eCap : ℕ) : ℕ :=
  liftOneWitnessP1WrapCost gl R_J W_J + liftOneWitnessP2WrapCost gl R_J W_J eCap + 80

theorem liftOneWitness_meets {w : ℕ} {prog : Program} {f p1WrapP p2WrapP : ℕ}
    (hp : prog.procs[f]? = some (liftOneWitnessProg p1WrapP p2WrapP))
    (hp1 : Meets w prog p1WrapP ((liftOneWitnessP1WrapSpec w).withCost fun x _ =>
      liftOneWitnessP1WrapCost x.1 x.2.2.1 x.2.2.2.1))
    (hp2 : Meets w prog p2WrapP ((liftOneWitnessP2WrapSpec w).withCost fun x _ =>
      liftOneWitnessP2WrapCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) :
    Meets w prog f ((liftOneWitnessSpec w).withCost fun x _ =>
      liftOneWitnessCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, trCap, jnCap, eCap, outCap⟩ with hpre
  rcases hpre with ⟨hXJ_lt, hRJ, hRJ_det, hWJ, htrCap, hjnCap, heCapTot, houtCap, hEntW,
    hgW, hwJW, huW, hvoW, hesW, heoW, heluW, helvW, hpoW, hpdW, hrnW, hrpoW,
    hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW, houtW, hworkW,
    h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW, hctW, hcmW, hrnbW, hrneW, hjN2W, hjM2W, hwJ2W, hwCapW⟩
  unfold liftOneWitnessWorkSize liftWorkP1Size at hworkW
  sep_step; sep_step; sep_step -- bufB, bufC, p2WorkBuf
  have hB : bufB = workBuf + liftWorkA gl.CG.J.n gl.G.n gl.c := ‹bufB = _›
  have hC : bufC = bufB + liftWorkB gl.G.n R_J.graph.m trCap eCap := ‹bufC = _›
  have hP2 : p2WorkBuf = bufC + liftWorkC gl.c R_J.graph.m trCap := ‹p2WorkBuf = _›
  have hsplit4 : Assn.block workBuf (liftOneWitnessWorkSize gl.CG.J.n gl.G.n gl.c R_J.graph.n R_J.graph.m
      trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap) =
      Assn.block workBuf (liftWorkA gl.CG.J.n gl.G.n gl.c) *
      Assn.block bufB (liftWorkB gl.G.n R_J.graph.m trCap eCap) *
      Assn.block bufC (liftWorkC gl.c R_J.graph.m trCap) *
      Assn.block p2WorkBuf (liftWorkP2Size gl.G.n R_J.graph.n trCap jnCap eCap gl.maxA gl.maxRepN gl.wLocCap) := by
    subst hP2 hC hB; unfold liftOneWitnessWorkSize liftWorkP1Size
    simp only [Assn.block_add, ← Nat.add_assoc]
  sep_apply hsplit4
  have hp1Pre : LiftP1WrapPre w gl X_J R_J W_J trCap eCap wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr workBuf bufB bufC :=
    ⟨hRJ, hWJ, htrCap, by wr_omega, hwJW, huW, hvoW, hesW, heoW, by wr_omega, by wr_omega, by wr_omega,
     h2gW, by wr_omega, by wr_omega, by wr_omega, hctW, hcmW, hjN2W, hjM2W, hwJ2W, by wr_omega⟩
  sep_step from (gl, X_J, R_J, W_J, trCap, eCap) -- p1WrapP
  have hwJ_enc_len : W_J.encode.length =
      (encLists W_J.branches).length + (encLists W_J.branchTrees).length + (encList W_J.joinEdges).length := by
    simp [RowWitness.encode]; wr_omega
  have hwJ_pref_split : Assn.list wJPtr W_J.encode =
      Assn.list wJPtr (encLists W_J.branches ++ encLists W_J.branchTrees) *
      Assn.list (wJPtr + (encLists W_J.branches).length + (encLists W_J.branchTrees).length) (encList W_J.joinEdges) := by
    unfold RowWitness.encode; rw [Assn.list_append, List.length_append, Nat.add_assoc]
  sep_apply hwJ_pref_split
  have hP1 := ‹LiftPhase1Post gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin›
  have hp2Pre : LiftP2WrapPre w gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin
      trCap jnCap eCap outCap gPtr (wJPtr + (encLists W_J.branches).length + (encLists W_J.branchTrees).length)
      eLocUPtr eLocVPtr portsOffPtr portsDataPtr repNPtr repPrivOffPtr
      origVOffPtr origVDataPtr origEOffPtr origEDataPtr tblOffPtr tblDataPtr
      outPtr workBuf bufB bufC p2WorkBuf :=
    ⟨hXJ_lt, hRJ, hRJ_det, hWJ, hP1, htrCap, hjnCap, heCapTot, houtCap, hEntW, hgW, by wr_omega,
     heluW, helvW, hpoW, hpdW, hrnW, hrpoW, hovoW, hovdW, hoeoW, hoedW, htbloW, htbldW,
     houtW, by wr_omega, by wr_omega, by wr_omega, by wr_omega, h2nnW, hgmW, h2gW, h2eW, h2trW, h2jnW,
     hrnbW, hrneW, hjN2W, by wr_omega, hwCapW⟩
  sep_step from (gl, X_J, R_J, W_J, gBrOf, trFn, jnFn, usedList, seenV, bPairs, ePairs, lJoin,
                 trCap, jnCap, eCap, outCap) -- p2WrapP
  sep_apply hwJ_pref_split.symm
  sep_apply hsplit4.symm
  unfold liftOneWitnessCost
  sep_step -- return endP

end MinorDecomp
