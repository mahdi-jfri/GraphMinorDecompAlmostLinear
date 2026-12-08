module

public import MinorDecomp.Drivers.GrowDriver
public import MinorDecomp.Drivers.GrowRootSetup
public import MinorDecomp.Drivers.GrowOutputWrite
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level Grow forest runner (Section 2 & Lemma 5.2)

Given a non-planar target `H`, an `H`-minor-free simple graph `G`, and the adhesion bound
`R = R(H)` from `Split`, `runGrowForest` computes the connected components of `G` (via
`growRootSetup`), runs the recursive `grow` procedure on each component with empty boundary
and parent `0`, joins their subtrees into a single tree decomposition, and serializes the
tagged decomposition answer `1 :: D.encode` via `writeGrowOutput`.

The empty graph `G.n = 0` is handled directly by emitting the trivial one-bag decomposition
`[1, 1, 0, 0, 1, 0]`.

Output size satisfies TWO complementary bounds:
1. **Space-based bound (independent of the drawing factor `L`)**:
   `words.length ≤ 6 + 2 * growForestHeapBudget R splitSpaceCoeff G`, so the serialized answer
   and all intermediate buffers fit in fixed polynomial space when `splitSpaceCoeff` is bounded
   by a fixed polynomial in `G.size`.
2. **Linear output bound (for Theorem 2.1)**:
   `words.length ≤ growOutputCoeff R L * (G.size + 1)`, so both the serialization time and
   the final answer size are linear in `G.size + 1` with a computable target-only constant.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram
open scoped BigOperators

/-! ## Empty-graph decomposition validity -/

/-- Trivial one-bag decomposition for an empty graph (`G.n = 0`). -/
def emptyDecomposition : Decomposition :=
  ⟨⟨[[]], []⟩, [none]⟩

theorem emptyDecomposition_valid {H G : Graph} {β : ℕ}
    (hG : G.IsSimple) (hGn : G.n = 0) (hno : ¬ H.HasMinor G) :
    IsDecompositionAnswer H G β [1, 1, 0, 0, 1, 0] := by
  refine Or.inr ⟨hno, emptyDecomposition, ?_, rfl⟩
  have htree : emptyDecomposition.td.tree.IsTree := by
    have : Nonempty (Fin emptyDecomposition.td.k) := ⟨⟨0, by decide⟩⟩
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · have huv : u = v := Fin.ext (by
        have hu := u.isLt; have hv := v.isLt
        change u.val < 1 at hu; change v.val < 1 at hv; wr_omega)
      subst huv
      exact SimpleGraph.Reachable.refl _
    · intro u p
      cases p with
      | nil => exact fun h => h.ne_nil rfl
      | cons h _ =>
        obtain ⟨_, _, he, _⟩ := h
        exact (List.not_mem_nil he).elim
  refine ⟨⟨fun _ h => (List.not_mem_nil h).elim, by simp [emptyDecomposition],
    htree, fun _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · intro t v hv
    have ht : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    simp [emptyDecomposition, TreeDecomp.bag, ht] at hv
  · intro v hv; wr_omega
  · intro e he
    have hlt := (hG.1 e he).1
    wr_omega
  · intro v hv; wr_omega
  · intro t s hadj
    obtain ⟨_, _, he, _⟩ := hadj
    exact (List.not_mem_nil he).elim
  · intro t
    have ht : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    simp [emptyDecomposition, TreeDecomp.bag, ht]

/-! ## Heap budget, workspace, and time bounds for `runGrowForest` -/

/-- Heap words allocated to the recursive `grow` calls across all components of `G`. -/
def growForestHeapBudget (R splitSpaceCoeff : ℕ) (G : Graph) : ℕ :=
  growSpaceCoeff R splitSpaceCoeff * G.size * (growCreditRank (G.n * (3 * R)) + 1)

/-- Total heap words required by `runGrowForest` from its heap pointer `h`. -/
def growForestSpace (R splitSpaceCoeff : ℕ) (G : Graph) : ℕ :=
  16 * G.n + 12 * G.m + 3 * growForestHeapBudget R splitSpaceCoeff G + 40

/-- Total step budget for `runGrowForest` (linear in `G.size` times the logarithmic rank
factor and `splitTimeCoeff`, with a linear output-copy term depending on `R` and `L`). -/
def growForestTime (R L splitTimeCoeff : ℕ) (G : Graph) : ℕ :=
  growTimeCoeff R splitTimeCoeff * G.size * (growCreditRank (G.n * (3 * R)) + 1) +
    (178 * (6 * R + 1) + 217 * growOutputCoeff R L + 2500) * (G.size + 1) + 2000

/-! ## Procedure and module -/

/-- Run `Grow` across all connected components of `G` and write the tagged decomposition
answer `1 :: D.encode`. Stores `(outPtr, outLen)` at `(h, h + 1)` and returns `outPtr + outLen`. -/
wram_def runGrowForest (rootSetupP openFrameP traverseAtP writeOutP : ℕ) (a, alen, g, R, h) {
  n := mem[g]
  m := mem[g + 1]
  if n {
    cfg := h + 2
    state := h + 5
    hrs := h + 11
    mem[cfg] := a
    mem[cfg + 1] := alen
    mem[cfg + 2] := R
    mem[state + 2] := state + 5
    count := rootSetupP(g, hrs)
    mask := hrs + 3 + n
    cp := mask + n + (n + 1 + (m + m) + (m + m))
    next := mask + (11 * n + 9 * m + 7)
    ctx := openFrameP(next, n, m, cfg, state, 0)
    tmp := traverseAtP(n, m, cp, g + 2, next, count, hrs + 3, next + n, ctx)
    hEnd := mem[state]
    outLen := writeOutP(state, hEnd, hEnd + 3)
    mem[h] := hEnd + 3
    mem[h + 1] := outLen
    return hEnd + 3 + outLen
  } else {
    out := h + 2
    mem[out] := 1
    mem[out + 1] := 1
    mem[out + 2] := 0
    mem[out + 3] := 0
    mem[out + 4] := 1
    mem[out + 5] := 0
    mem[h] := out
    mem[h + 1] := 6
    return out + 6
  }
}

/-- Specification of the top-level `Grow` forest runner. -/
def runGrowForestSpec (w : ℕ) (R β L : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ)
    (splitSpaceCoeff splitTimeCoeff : ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, r) args => ⨆ (a : ℕ) (g : ℕ) (h : ℕ),
    let rH := R H.encode
    let space := growForestSpace rH splitSpaceCoeff G
    let time := growForestTime rH (L H.encode) splitTimeCoeff G
    ⌜args = [a, H.encode.length, g, rH, h] ∧
      H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ G.IsSimple ∧ ¬ H.HasMinor G ∧
      5 < 2 ^ w ∧ 4 * rH < 2 ^ w ∧ G.n * (10 * rH) < 2 ^ w ∧
      a + H.encode.length < 2 ^ w ∧ g + G.encode.length < 2 ^ w ∧
      h + space + r < 2 ^ w ∧
      (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * rH + 1) * (u + m) →
        T H.encode n ≤ splitSpaceCoeff * (u + m)) ∧
      (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * rH + 1) * (u + m) →
        T H.encode n ≤ splitTimeCoeff * (u + m))⌝ *
    Assn.list a H.encode * Assn.list g G.encode * Assn.free h (space + r) *
    $ (time : ℤ)
  post := fun (H, G, r) args v => ⨆ (a : ℕ) (g : ℕ) (h : ℕ) (out : ℕ) (words : List ℕ),
    let rH := R H.encode
    let space := growForestSpace rH splitSpaceCoeff G
    ⌜args = [a, H.encode.length, g, rH, h] ∧
      h + 2 ≤ out ∧ v = out + words.length ∧ v ≤ h + space ∧
      words.length ≤ 6 + 2 * growForestHeapBudget rH splitSpaceCoeff G ∧
      words.length ≤ growOutputCoeff rH (L H.encode) * (G.size + 1) ∧
      IsDecompositionAnswer H G (max (6 * rH) (β H.encode)) words⌝ *
    Assn.list a H.encode * Assn.list g G.encode *
    (h ↦ out) * (h + 1 ↦ words.length) *
    Assn.block (h + 2) (out - (h + 2)) * Assn.list out words *
    Assn.free v r

/-- Top-level `Grow` forest module (root setup, serialization, and runner). -/
def growForestModule : Module String :=
  ⟨[("growForest", fun i => runGrowForest (i "growForest.rootSetup") (i "grow.openFrame")
      (i "grow.traverseAt") (i "growForest.writeOutput")),
    ("growForest.rootSetup", fun i => growRootSetup (i "growForest.range") (i "grow.setup")),
    ("growForest.range", fun _ => ordInitRange),
    ("growForest.writeOutput", fun i => writeGrowOutput (i "growForest.copyOutput")),
    ("growForest.copyOutput", fun i => copyGrowOutput (i "growForest.copySavedNode")),
    ("growForest.copySavedNode", fun i => copyGrowSavedNode (i "copy"))]⟩

/-- All modules required for `runGrowForest` (with `splitEntry` supplied by `Split`). -/
def growForestModules (splitEntry : String) : List (Module String) :=
  growForestModule :: growProcedureModules splitEntry

theorem growForestModule_noRand : growForestModule.NoRand := by
  unfold growForestModule
  wram_no_rand

theorem growForestModules_noRand (splitEntry : String) :
    ∀ m ∈ growForestModules splitEntry, m.NoRand := by
  intro m hm
  simp only [growForestModules, growProcedureModules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact growForestModule_noRand
  · exact growProcedureModule_noRand splitEntry
  · exact growTraversalModule_noRand
  · exact growChildModule_noRand
  · exact growNodeModule_noRand
  · exact growDrawingModule_noRand
  · unfold incMod; wram_no_rand
  · unfold compOffMod; wram_no_rand
  · unfold adjMod; wram_no_rand
  · unfold arrayMod; wram_no_rand

theorem growForestModules_names (splitEntry : String) :
    linkNames (growForestModules splitEntry) =
      growForestModule.names ++
      ["grow", "grow.splitSetup", "grow.split", "grow.weights", "grow.setup",
        "grow.mark", "grow.markList", "grow.buckets", "grow.bucket",
        "grow.vertexPairs", "grow.edgePairs", "grow.emit", "grow.saveRecord",
        "grow.appendRecord", "grow.openFrame", "grow.scan", "grow.traverseAt"] ++
      growTraversalModule.names ++ growChildModule.names ++ growNodeModule.names ++
      growDrawingModule.names ++ incMod.names ++ compOffMod.names ++ adjMod.names ++
      arrayMod.names := by
  simp only [growForestModules, growProcedureModules, linkNames, linkProcs_cons, linkProcs_nil,
    List.append_nil, List.map_append, List.append_assoc]
  rfl

/-! ## Helper lemmas -/

private theorem growCreditRank_mono {a b : ℕ} (h : a ≤ b) :
    growCreditRank a ≤ growCreditRank b :=
  Nat.log_mono_right (Nat.pow_le_pow_left h 3)

private theorem root_component_sum_le {G : Graph} {L : List ℕ} {N : ℕ → List ℕ}
    {count R coeff : ℕ} (hG : G.IsValid)
    (hcomp : Wram.IsCompOff G (∅ : Set ℕ) count L N) :
    ((List.range count).map fun c =>
      coeff * ((pieceVerts L G.n count c).length + (bucketPieceGraph G L N count c).m) *
        (growCreditRank ((pieceVerts L G.n count c).length * (3 * R)) + 1)).sum ≤
      coeff * G.size * (growCreditRank (G.n * (3 * R)) + 1) := by
  let rankMax := growCreditRank (G.n * (3 * R)) + 1
  let mass c := (pieceVerts L G.n count c).length + (bucketPieceGraph G L N count c).m
  have hcomp' : Wram.IsCompOff G (↑(∅ : Finset ℕ) : Set ℕ) count L N := by
    simpa only [Finset.coe_empty] using hcomp
  have hmass : ((List.range count).map mass).sum ≤ (Finset.range G.n).card + G.m :=
    grow_bucket_private_edge_sum_le hG hcomp' (by simp)
  rw [Finset.card_range] at hmass
  have hstep : ∀ cs : List ℕ, (∀ c ∈ cs, c < count) →
      (cs.map fun c => coeff * mass c *
        (growCreditRank ((pieceVerts L G.n count c).length * (3 * R)) + 1)).sum ≤
      coeff * (cs.map mass).sum * rankMax := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc : c < count := hcs c (by simp)
      have hu_le : (pieceVerts L G.n count c).length ≤ G.n := by
        have hnd := pieceVerts_nodup L G.n count hc
        have hsub : (pieceVerts L G.n count c).toFinset ⊆ Finset.range G.n := fun v hv =>
          Finset.mem_range.mpr ((mem_pieceVerts_iff L G.n count hc).mp (List.mem_toFinset.mp hv)).1
        have hcard := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
      have hr : growCreditRank ((pieceVerts L G.n count c).length * (3 * R)) + 1 ≤ rankMax :=
        Nat.succ_le_succ (growCreditRank_mono (Nat.mul_le_mul_right (3 * R) hu_le))
      have h1 := Nat.mul_le_mul_left (coeff * mass c) hr
      have h2 := ih (fun j hj => hcs j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mul_add coeff (mass c), Nat.add_mul]
      exact Nat.add_le_add h1 h2
  calc _ ≤ coeff * ((List.range count).map mass).sum * rankMax :=
        hstep (List.range count) (fun _ hc => List.mem_range.mp hc)
    _ ≤ coeff * G.size * rankMax :=
        Nat.mul_le_mul_right rankMax (Nat.mul_le_mul_left coeff hmass)

private theorem growSavedDecomposition_words_len_le (xs : List GrowSavedNode) :
    (1 :: (growSavedDecomposition xs).encode).length ≤
      4 + 2 * ((growSavedCounts xs).nodes + (growSavedCounts xs).bags +
        (growSavedCounts xs).drawings) := by
  rw [growSavedDecomposition_words xs]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hE : (growEdgeStream 0 xs).length = 2 * (xs.length - 1) := by
    rw [growEdgeStream_eq, WordRAM.Std.length_edgeCells, growSavedTreeEdges_length]; wr_omega
  have hB : (growBagStream xs).length = (growSavedCounts xs).bags := growBagStream_length xs
  have hD : (growDrawingStream xs).length = (growSavedCounts xs).drawings := growDrawingStream_length xs
  have hN : xs.length = (growSavedCounts xs).nodes := rfl
  wr_omega

private theorem growBagStream_ge_length (xs : List GrowSavedNode) :
    xs.length ≤ (growBagStream xs).length := by
  induction xs with
  | nil => simp [growBagStream]
  | cons x xs ih =>
    simp only [growBagStream, List.flatMap_cons, List.length_append, List.length_cons, encList] at ih ⊢
    wr_omega

private theorem graph_encode_split (G : Graph) (g : ℕ) :
    Assn.list g G.encode = (g ↦ G.n) * (g + 1 ↦ G.m) * Assn.list (g + 2) (edgeCells G.edges) := by
  simp only [Graph.encode, encPairs, edgeCells, Assn.list_cons, Graph.m, mul_assoc]

private theorem free_six_eq (a : ℕ) :
    Assn.free a 6 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) * (a + 5 ↦ 0) := by
  simp [Assn.free_succ, mul_assoc]

private theorem list_three_eq_forest (a x y z : ℕ) :
    Assn.list a [x, y, z] = (a ↦ x) * (a + 1 ↦ y) * (a + 2 ↦ z) := by
  simp [Assn.list_cons, mul_assoc]

/-! ## Linking helper theorems -/

private theorem growForest_rootSetup_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {splitEntry : String}
    (hw : 1 < 2 ^ w) (hmods : ∀ m ∈ growForestModules splitEntry, m.Placed p idx) :
    Meets w p (idx "growForest.rootSetup") ((growRootSetupSpec w).withCost fun J _ =>
      growNodeSetupCost J [] [] + 25 * J.n + 130) := by
  have hf := hmods growForestModule (by first | mem_step | simp [growForestModules])
  have hg := hmods (growProcedureModule splitEntry) (by first | mem_step | simp [growForestModules, growProcedureModules])
  have ha := hmods arrayMod (by first | mem_step | simp [growForestModules, growProcedureModules])
  have hi := hmods incMod (by first | mem_step | simp [growForestModules, growProcedureModules])
  have had := hmods adjMod (by first | mem_step | simp [growForestModules, growProcedureModules])
  have hco := hmods compOffMod (by first | mem_step | simp [growForestModules, growProcedureModules])
  have hinc : Meets w p (idx "incBuild") ((incBuildSpec w).withCost fun t _ => incBuildCost t.1.n t.1.m) :=
    incBuild_meets hw
      (hi "incBuild" (fun i => incBuild (i "incCount") (i "prefixSums") (i "incFill")) (by first | mem_step | simp [incMod]))
      (incCount_meets hw (hi "incCount" (fun _ => incCount) (by first | mem_step | simp [incMod])))
      (prefixSums_meets (ha "prefixSums" (fun _ => prefixSums) (by first | mem_step | simp [arrayMod])))
      (incFill_meets hw (hi "incFill" (fun _ => incFill) (by first | mem_step | simp [incMod])))
  have hadj : Meets w p (idx "adjBuild") ((adjBuildSpec w).withCost fun t _ => adjBuildCost t.1 t.2.1.length) :=
    adjBuild_meets
      (had "adjBuild" (fun i => adjBuild (i "adjCount") (i "prefixSums") (i "adjFill")) (by first | mem_step | simp [adjMod]))
      (adjCount_meets hw (had "adjCount" (fun _ => adjCount) (by first | mem_step | simp [adjMod])))
      (prefixSums_meets (ha "prefixSums" (fun _ => prefixSums) (by first | mem_step | simp [arrayMod])))
      (adjFill_meets hw (had "adjFill" (fun _ => adjFill) (by first | mem_step | simp [adjMod])))
  have hcompOff : Meets w p (idx "compOff") ((compOffSpec w).withCost fun t _ => compOffCost t.1.n t.1.m) := by
    have hs := compOffScan_meets hw (hco "compOffScan" (fun _ => compOffScan) (by first | mem_step | simp [compOffMod]))
    have hb := compOffBfs_meets hw
      (hco "compOffBfs" (fun i => compOffBfs (i "compOffScan")) (by first | mem_step | simp [compOffMod])) hs
    have hl := compOffLoop_meets hw
      (hco "compOffLoop" (fun i => compOffLoop (i "compOffBfs")) (by first | mem_step | simp [compOffMod])) hb
    exact compOff_meets hw
      (hco "compOff" (fun i => compOff (i "compOffLoop")) (by first | mem_step | simp [compOffMod])) hl
  have hv := emitVertPairs_meets (w := w)
    (hg "grow.vertexPairs" (fun _ => emitVertPairs) (by first | mem_step | simp [growProcedureModule]))
  have he := emitEdgePairs_meets (w := w)
    (hg "grow.edgePairs" (fun _ => emitEdgePairs) (by first | mem_step | simp [growProcedureModule]))
  have hbucket := compactBucket_meets
    (hg "grow.bucket" (fun i => compactBucket (i "grow.vertexPairs") (i "grow.edgePairs") (i "adjBuild"))
      (by first | mem_step | simp [growProcedureModule])) hv he hadj
  have hb := growBuckets_meets
    (hg "grow.buckets" (fun i => growBuckets (i "compOff") (i "grow.bucket"))
      (by first | mem_step | simp [growProcedureModule])) hcompOff hbucket
  have hm := markGrowCentre_meets (w := w)
    (hg "grow.mark" (fun i => markGrowCentre (i "grow.markList")) (by first | mem_step | simp [growProcedureModule]))
    (hg "grow.markList" (fun _ => ordMarkList) (by first | mem_step | simp [growProcedureModule]))
  have hsetup := growNodeSetup_meets
    (hg "grow.setup" (fun i => growNodeSetup (i "grow.mark") (i "incBuild") (i "grow.buckets"))
      (by first | mem_step | simp [growProcedureModule])) hm hinc hb
  exact growRootSetup_meets
    (hf "growForest.rootSetup" (fun i => growRootSetup (i "growForest.range") (i "grow.setup"))
      (by first | mem_step | simp [growForestModule]))
    (hf "growForest.range" (fun _ => ordInitRange) (by first | mem_step | simp [growForestModule]))
    hsetup

private theorem growForest_writeOutput_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {splitEntry : String}
    (hmods : ∀ m ∈ growForestModules splitEntry, m.Placed p idx) :
    Meets w p (idx "growForest.writeOutput") ((writeGrowOutputSpec w).withCost fun xs _ =>
      17 * ((growBagStream xs).length + (growDrawingStream xs).length) + 200 * xs.length + 220) := by
  have hf := hmods growForestModule (by first | mem_step | simp [growForestModules])
  have ha := hmods arrayMod (by first | mem_step | simp [growForestModules, growProcedureModules])
  have hcopyNode := copyGrowSavedNode_meets (w := w)
    (hf "growForest.copySavedNode" (fun i => copyGrowSavedNode (i "copy")) (by first | mem_step | simp [growForestModule]))
    (ha "copy" (fun _ => WordRAM.Std.copy) (by first | mem_step | simp [arrayMod]))
  have hcopyOut := copyGrowOutput_meets
    (hf "growForest.copyOutput" (fun i => copyGrowOutput (i "growForest.copySavedNode"))
      (by first | mem_step | simp [growForestModule])) hcopyNode
  exact writeGrowOutput_meets
    (hf "growForest.writeOutput" (fun i => writeGrowOutput (i "growForest.copyOutput"))
      (by first | mem_step | simp [growForestModule])) hcopyOut

/-! ## Main verification of `runGrowForest` -/

set_option maxHeartbeats 800000 in
/-- The linked top-level `Grow` forest runner satisfies `runGrowForestSpec`. -/
theorem runGrowForest_meets {w : ℕ} {p : Program} {idx : String → ℕ} {splitEntry : String}
    {R β L : List ℕ → ℕ} {T : List ℕ → ℕ → ℕ}
    {splitSpaceCoeff splitTimeCoeff : ℕ}
    (hRpos : ∀ target, 0 < R target)
    (hmods : ∀ m ∈ growForestModules splitEntry, m.Placed p idx)
    (hsplitSpec : Meets w p (idx splitEntry) (splitSpec w R β L T)) :
    Meets w p (idx "growForest") (runGrowForestSpec w R β L T splitSpaceCoeff splitTimeCoeff) := by
  have hprocMods : ∀ m ∈ growProcedureModules splitEntry, m.Placed p idx := fun m hm =>
    hmods m (List.mem_cons_of_mem _ hm)
  have hf := hmods growForestModule (by first | mem_step | simp [growForestModules])
  have hg := hmods (growProcedureModule splitEntry) (by first | mem_step | simp [growForestModules, growProcedureModules])
  have hrun : p.procs[idx "growForest"]? =
      some (runGrowForest (idx "growForest.rootSetup") (idx "grow.openFrame")
        (idx "grow.traverseAt") (idx "growForest.writeOutput")) :=
    hf "growForest" (fun i => runGrowForest (i "growForest.rootSetup") (i "grow.openFrame")
      (i "grow.traverseAt") (i "growForest.writeOutput")) (by first | mem_step | simp [growForestModule])
  have hopen := openGrowFrame_meets (w := w)
    (hg "grow.openFrame" (fun _ => openGrowFrame) (by first | mem_step | simp [growProcedureModule]))
  have hwrite := growForest_writeOutput_meets (w := w) hmods
  -- Enter `runGrowForestSpec`.
  sep_enter ⟨H, G, r⟩ with hH hnonplan hG hnoMinor hw hRFit hWFit haFit hgFit hSpaceFit hsplitSpace hsplitTime
  have hroot := growForest_rootSetup_meets (w := w) (by wr_omega) hmods
  have hrHpos : 0 < R H.encode := hRpos H.encode
  have hGnFit : G.n + 1 < 2 ^ w := by
    have : 16 * G.n + 40 ≤ growForestSpace (R H.encode) splitSpaceCoeff G := by
      unfold growForestSpace; wr_omega
    wr_omega
  have hGenc_len : G.encode.length = 2 + (G.m + G.m) := by rw [graph_encode_length]; wr_omega
  sep_apply graph_encode_split G g
  sep_step
  sep_step
  sep_apply (graph_encode_split G g).symm
  sep_step
  · -- Branch 1: `0 < G.n`.
    have hGn_pos : 0 < G.n := Nat.pos_of_ne_zero hcond
    let heapBud := growForestHeapBudget (R H.encode) splitSpaceCoeff G
    let space := growForestSpace (R H.encode) splitSpaceCoeff G
    let cap := growChildBufferCapacity G.n G.m
    let cfgPtr := h + 2
    let statePtr := h + 5
    let hrsPtr := h + 11
    let maskPtr := hrsPtr + 3 + G.n
    let cpPtr := maskPtr + G.n + growNodeIncSpace G
    let nextPtr := maskPtr + growNodeSetupSpace G
    let ctxPtr := nextPtr + G.n + cap
    let basePtr := ctxPtr + 3
    let avail0 := (3 * heapBud + 7) + r
    let endPtr := basePtr + avail0
    have hsetup_eq : growNodeSetupSpace G = 11 * G.n + 9 * G.m + 7 := growNodeSetupSpace_eq G
    have hbase_le : basePtr + (3 * heapBud + 7) ≤ h + space := by
      dsimp only [basePtr, ctxPtr, nextPtr, maskPtr, hrsPtr, space, cap,
        growForestSpace, growChildBufferCapacity]
      rw [hsetup_eq]
      wr_omega
    have hend_le : endPtr ≤ h + space + r := by
      dsimp only [endPtr, avail0]; wr_omega
    have hendFit : endPtr < 2 ^ w := by wr_omega
    have hstateFit : statePtr + 5 < 2 ^ w := by dsimp only [statePtr]; wr_omega
    have hspace_split : space + r =
        2 + (3 + (6 + (3 + (G.n + (growNodeSetupTank G + (bucketSpace G.n G.m G.n +
          (G.n + (cap + (3 + avail0)) + (h + space + r - endPtr)))))))) := by
      dsimp only [endPtr, avail0, basePtr, ctxPtr, nextPtr, maskPtr, hrsPtr, space, cap,
        growForestSpace, growChildBufferCapacity]
      have ht : growNodeSetupTank G + bucketSpace G.n G.m G.n = 11 * G.n + 9 * G.m + 7 :=
        hsetup_eq
      wr_omega
    sep_apply (congrArg (Assn.free h) hspace_split)
    sep_apply Assn.free_add' h 2 _
    sep_apply (show Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) by simp [Assn.free_succ])
    sep_apply Assn.free_add' (h + 2) 3 _
    sep_apply (show Assn.free (h + 2) 3 = (cfgPtr ↦ 0) * (cfgPtr + 1 ↦ 0) * (cfgPtr + 2 ↦ 0) by
      dsimp only [cfgPtr]; simp [Assn.free_succ, mul_assoc])
    sep_apply Assn.free_add' (h + 2 + 3) 6 _
    sep_apply (show Assn.free (h + 2 + 3) 6 =
        (statePtr ↦ 0) * (statePtr + 1 ↦ 0) * (statePtr + 2 ↦ 0) *
        (statePtr + 3 ↦ 0) * (statePtr + 4 ↦ 0) * (statePtr + 5 ↦ 0) by
      dsimp only [statePtr]; exact free_six_eq (h + 5))
    sep_apply Assn.free_add' (h + 2 + 3 + 6) 3 _
    sep_apply (show Assn.free (h + 2 + 3 + 6) 3 = Assn.list hrsPtr (splitWords [] [] none) by
      dsimp only [hrsPtr, splitWords, encList, encPairs]; simp [Assn.free_succ, Assn.list_cons])
    sep_apply Assn.free_add' (h + 2 + 3 + 6 + 3) G.n _
    sep_apply (show Assn.free (h + 2 + 3 + 6 + 3) G.n = Assn.list (hrsPtr + 3) (List.replicate G.n 0) from rfl)
    sep_apply Assn.free_add' (h + 2 + 3 + 6 + 3 + G.n) (growNodeSetupTank G) _
    sep_apply Assn.free_add' (h + 2 + 3 + 6 + 3 + G.n + growNodeSetupTank G) (bucketSpace G.n G.m G.n) _
    sep_apply Assn.free_add' (h + 2 + 3 + 6 + 3 + G.n + growNodeSetupTank G + bucketSpace G.n G.m G.n)
      (G.n + (cap + (3 + avail0))) (h + space + r - endPtr)
    -- Write `cfg` and `state + 2`.
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    -- Call `growForest.rootSetup(g, hrs)`.
    have htank_eq : h + 2 + 3 + 6 + 3 + G.n = maskPtr := by wr_omega
    have hnext_addr : h + 2 + 3 + 6 + 3 + G.n + growNodeSetupTank G + bucketSpace G.n G.m G.n = nextPtr := by
      dsimp only [nextPtr, maskPtr, hrsPtr, growNodeSetupSpace]; wr_omega
    rw [htank_eq, hnext_addr]
    -- Pull `growNodeSetupTank G` credits from time budget into `Assn.tank`.
    apply SE.pull_free_to_tank (a := maskPtr) (n := growNodeSetupTank G)
    have hGvalid := hG.1
    have hroot_fit : maskPtr + growNodeSetupSpace G < 2 ^ w := by
      dsimp only [nextPtr] at *; wr_omega
    sep_step from G with hcomp hDeadRoot_nd hDeadRoot_le
    -- Compute `mask`, `cp`, `next`, and call `openGrowFrame`.
    sep_step
    sep_step
    sep_step
    have hcp_eq : cp = cpPtr := by dsimp only [cpPtr, maskPtr, hrsPtr, growNodeIncSpace]; wr_omega
    have hnext_eq : next = nextPtr := by dsimp only [nextPtr, maskPtr, hrsPtr]; rw [hsetup_eq]; wr_omega
    rw [hcp_eq, hnext_eq]
    have hopen_fit : nextPtr + G.n + cap + 3 < 2 ^ w := by
      change basePtr < 2 ^ w
      wr_omega
    sep_step from (G.n, G.m, avail0)
    have hctx_eq : ctx = ctxPtr := by dsimp only [ctxPtr]; wr_omega
    rw [hctx_eq]
    -- Build `grow_meets` and `growScanChild_meets` for all root components.
    let childGraph : ℕ → Graph := fun c => bucketPieceGraph G L_1 N count c
    let childLabels : ℕ → List ℕ := fun c =>
      (N c ++ pieceVerts L_1 G.n count c).map fun v => (List.range G.n).getD v 0
    let childB : ℕ → ℕ := fun c => (N c).length
    let childU : ℕ → ℕ := fun c => (pieceVerts L_1 G.n count c).length
    let childSpace : ℕ → ℕ := fun c =>
      growRecSpaceNeed (R H.encode) splitSpaceCoeff (childGraph c) (childB c) (childU c)
    let childTime : ℕ → ℕ := fun c =>
      growRecTimeNeed (R H.encode) splitTimeCoeff (childGraph c) (childB c) (childU c)
    let maxRank : ℕ := growCreditRank (G.n * (3 * R H.encode)) + 1
    have hgrow : Meets w p (idx "grow")
        (growRecSpec w H G R β L splitSpaceCoeff splitTimeCoeff a cfgPtr statePtr basePtr endPtr) :=
      grow_meets hH hnonplan hG hrHpos hw haFit hstateFit hendFit hGnFit hRFit hWFit
        hsplitSpace hsplitTime hprocMods hsplitSpec
    have hgrowBelow : Meets w p (idx "grow")
        ((growRecSpec w H G R β L splitSpaceCoeff splitTimeCoeff a cfgPtr statePtr basePtr endPtr).below
          (fun x _ => growCreditRank (x.u * (3 * R H.encode + x.b))) maxRank) :=
      hgrow.conseq (fun _ _ => Assn.pure_mul_le.mpr fun _ => Assn.le_mul_gc _)
        (fun _ _ _ => Assn.le_mul_gc _)
    have hchild_valid : ∀ c < count,
        GrowCallValid H G (R H.encode) (childGraph c) (childLabels c) (childB c) (childU c) ∧
        growCreditRank (childU c * (3 * R H.encode + childB c)) < maxRank := by
      intro c hc
      obtain ⟨hNc_nil, hval_c, _, _⟩ := growCallValid_of_root_comp (R := R H.encode) hH.1 hG hnoMinor hcomp hc
      have hb0 : childB c = 0 := by simp [childB, hNc_nil]
      have hu_le : childU c ≤ G.n := by
        have h1 := hval_c.n_le
        rw [hval_c.n_eq] at h1
        dsimp only [childU]
        wr_omega
      have hrank_lt : growCreditRank (childU c * (3 * R H.encode + childB c)) < maxRank := by
        rw [hb0, Nat.add_zero]
        exact Nat.lt_succ_of_le (growCreditRank_mono (Nat.mul_le_mul_right _ hu_le))
      exact ⟨hval_c, hrank_lt⟩
    have hspace_sum : ((List.range count).map childSpace).sum ≤ avail0 := by
      have hmap : (List.range count).map childSpace =
          (List.range count).map fun c =>
            growSpaceCoeff (R H.encode) splitSpaceCoeff *
              ((pieceVerts L_1 G.n count c).length + (bucketPieceGraph G L_1 N count c).m) *
              (growCreditRank ((pieceVerts L_1 G.n count c).length * (3 * R H.encode)) + 1) := by
        refine List.map_congr_left fun c hc => ?_
        have hlt := List.mem_range.mp hc
        have hNc_nil := (growCallValid_of_root_comp (R := R H.encode) hH.1 hG hnoMinor hcomp hlt).1
        simp [childSpace, childGraph, childB, childU, growRecSpaceNeed, hNc_nil]
      rw [hmap]
      have hsum := root_component_sum_le (R := R H.encode) (coeff := growSpaceCoeff (R H.encode) splitSpaceCoeff)
        hG.1 hcomp
      change _ ≤ heapBud at hsum
      dsimp only [avail0]; wr_omega
    have hgrowProc : p.procs[idx "grow"]? =
        some (grow (idx "grow.splitSetup") (idx "grow.emit") (idx "grow.scan")) :=
      hg "grow" (fun i => grow (i "grow.splitSetup") (i "grow.emit") (i "grow.scan"))
        (by first | mem_step | simp [growProcedureModule])
    have hchild_meets := growScanChild_meets (w := w) (p := p) (f := idx "grow")
      (H := H) (G := G) (R := R) (β := β) (L := L)
      (splitSpaceCoeff := splitSpaceCoeff) (splitTimeCoeff := splitTimeCoeff)
      (aPtr := a) (cfgPtr := cfgPtr) (statePtr := statePtr)
      (basePtr := basePtr) (endPtr := endPtr)
      (count := count) (parentIdx := 0) (cFrame := ctxPtr)
      (hBase := basePtr) (reserve := avail0) (prefixBase := [])
      (childGraph := childGraph) (childLabels := childLabels) (childB := childB) (childU := childU)
      (N := maxRank)
      hgrowProc hgrowBelow (by dsimp only [basePtr] at *; wr_omega) (by wr_omega)
      hchild_valid hspace_sum
    have htrav_mod := growTraversalModule_meets (capacity := cap)
      (hmods growTraversalModule (by first | mem_step | simp [growForestModules, growProcedureModules]))
      (hmods growChildModule (by first | mem_step | simp [growForestModules, growProcedureModules]))
      (hmods growDrawingModule (by first | mem_step | simp [growForestModules, growProcedureModules]))
      hchild_meets
    have htravAt := traverseGrowAt_meets
      (hg "grow.traverseAt" (fun i => traverseGrowAt (i "growTraversal"))
        (by first | mem_step | simp [growProcedureModule])) htrav_mod
    -- Pack `cfg`, initial `growStateAssn`, and `growScanCursor` at `0`.
    sep_apply (list_three_eq_forest cfgPtr a H.encode.length (R H.encode)).symm
    have hinv0 : growStateInv basePtr endPtr [] basePtr avail0 :=
      ⟨le_rfl, le_rfl, by simp [growSavedCounts], fun _ h => (List.not_mem_nil h).elim⟩
    sep_apply (show (statePtr ↦ basePtr) * (statePtr + 1 ↦ 0) * (statePtr + 2 ↦ statePtr + 5) *
        (statePtr + 3 ↦ 0) * (statePtr + 4 ↦ 0) * (statePtr + 5 ↦ 0) * Assn.free basePtr avail0 ≤
        growStateAssn statePtr basePtr endPtr [] basePtr avail0 by
      unfold growStateAssn growOutputCounters growSavedPrefix growSavedLast growSavedCounts
      simp only [List.length_nil, List.map_nil, List.sum_nil, mul_one]
      conv_rhs => rw [mul_assoc, mul_assoc, mul_assoc]
      exact Assn.le_pure_mul hinv0 (le_of_eq (by ac_rfl)))
    sep_apply (growScanCursor_zero (H := H) (G := G) (R := R) (β := β) (L := L)
      (splitSpaceCoeff := splitSpaceCoeff) (aPtr := a) (cfgPtr := cfgPtr)
      (statePtr := statePtr) (basePtr := basePtr) (endPtr := endPtr)
      (parentIdx := 0) (cFrame := ctxPtr) (hBase := basePtr) (reserve := avail0)
      (inputPtr := nextPtr + G.n) (prefixBase := [])
      (childGraph := childGraph) (childLabels := childLabels)
      (childB := childB) (childU := childU))
    -- Call `traverseAtP(n, m, cp, g + 2, next, count, hrs + 3, next + n, ctx)`.
    sep_apply graph_encode_split G g
    have hcomp_fin : Wram.IsCompOff G (↑(∅ : Finset ℕ) : Set ℕ) count L_1 N := by
      simpa only [Finset.coe_empty] using hcomp
    have hcp_space : cpPtr + growCompSpace G.n G.m + bucketSpace G.n G.m G.n < 2 ^ w := by
      have : cpPtr + growCompSpace G.n G.m + bucketSpace G.n G.m G.n = nextPtr := by
        dsimp only [cpPtr, nextPtr, growNodeSetupSpace, growNodeSetupTank]; wr_omega
      wr_omega
    have hcap_bound : ∀ c < count,
        growChildInputWords (N c).length (pieceVerts L_1 G.n count c).length
          (pieceEdgeIds G L_1 count c).length ≤ cap :=
      fun c hc => growChildInputWords_le_capacity hcomp_fin hc
    have hready_root : ∀ c < count,
        c < count ∧ (bucketPieceGraph G L_1 N count c,
          (N c ++ pieceVerts L_1 G.n count c).map (fun v => (List.range G.n).getD v 0),
          (N c).length, (pieceVerts L_1 G.n count c).length) =
          (childGraph c, childLabels c, childB c, childU c) := fun c hc => ⟨hc, rfl⟩
    have hlabels_fit : hrsPtr + 3 + (List.range G.n).length < 2 ^ w := by
      rw [List.length_range]; dsimp only [hrsPtr]; wr_omega
    have hcap_fit : nextPtr + G.n + cap < 2 ^ w := by
      dsimp only [ctxPtr, basePtr] at *; wr_omega
    sep_step from (G, (∅ : Finset ℕ), L_1, N, count, List.replicate G.n 0, List.range G.n) with _ hlidScan
    sep_apply (graph_encode_split G g).symm
    -- Unpack `growScanCursor` at `count`.
    sep_apply (show growScanCursor H G R β L splitSpaceCoeff a cfgPtr statePtr basePtr endPtr
        0 ctxPtr basePtr avail0 [] childGraph childLabels childB childU count (nextPtr + G.n) tmp =
        ⨆ (subs : ℕ → List GrowSavedNode) (hCur : ℕ) (availCur : ℕ) (DeadScan : Assn),
          ⌜tmp = ctxPtr ∧ basePtr ≤ hCur ∧
            avail0 - ((List.range count).map childSpace).sum ≤ availCur ∧
            (∀ i < count, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
              (([] : List GrowSavedNode).length + childOffset subs i) 0
              (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs i)) ∧
            DeadScan.NoDebt ∧
            DeadScan * growSavedBlocks (concatChildren subs count) ≤
              Assn.block basePtr (hCur - basePtr)⌝ *
          Assn.list a H.encode *
          Assn.list cfgPtr [a, H.encode.length, R H.encode] *
          Assn.list ctxPtr [cfgPtr, statePtr, 0] *
          growStateAssn statePtr basePtr endPtr ([] ++ concatChildren subs count) hCur availCur *
          growDead DeadScan from rfl)
    have hsubs_all : ∀ i < count, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
        (([] : List GrowSavedNode).length + childOffset subs i) 0
        (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs i) := by
      assumption
    have havailCur_ge : avail0 - ((List.range count).map childSpace).sum ≤ availCur := by assumption
    have hDeadScan_nd : DeadScan.NoDebt := by assumption
    have hDeadScan_le : DeadScan * growSavedBlocks (concatChildren subs count) ≤
        Assn.block basePtr (hCur - basePtr) := by assumption
    let xs := concatChildren subs count
    sep_apply (show growStateAssn statePtr basePtr endPtr xs hCur availCur =
        ⌜growStateInv basePtr endPtr xs hCur availCur⌝ *
        (statePtr ↦ hCur) *
        growOutputCounters statePtr (growSavedLast (statePtr + 5) xs) (growSavedCounts xs) *
        growSavedPrefix (statePtr + 5) xs *
        (growSavedLast (statePtr + 5) xs ↦ 0) *
        Assn.free hCur availCur from rfl)
    sep_step
    -- Derive semantic validity and both output length bounds via `growForest_valid` and `growStateInv`.
    have hstateInvEnd : growStateInv basePtr endPtr xs hCur availCur := by assumption
    have hsum_childSpace_le : ((List.range count).map childSpace).sum ≤ heapBud := by
      have hmap : (List.range count).map childSpace =
          (List.range count).map fun c =>
            growSpaceCoeff (R H.encode) splitSpaceCoeff *
              ((pieceVerts L_1 G.n count c).length + (bucketPieceGraph G L_1 N count c).m) *
              (growCreditRank ((pieceVerts L_1 G.n count c).length * (3 * R H.encode)) + 1) := by
        refine List.map_congr_left fun c hc => ?_
        have hlt := List.mem_range.mp hc
        have hNc_nil := (growCallValid_of_root_comp (R := R H.encode) hH.1 hG hnoMinor hcomp hlt).1
        simp [childSpace, childGraph, childB, childU, growRecSpaceNeed, hNc_nil]
      rw [hmap]
      exact root_component_sum_le (R := R H.encode) (coeff := growSpaceCoeff (R H.encode) splitSpaceCoeff)
        hG.1 hcomp
    have hused_le : hCur - basePtr ≤ heapBud := by
      have h1 := hstateInvEnd.2.1
      dsimp only [endPtr, avail0] at h1 havailCur_ge
      wr_omega
    let words := 1 :: (growSavedDecomposition xs).encode
    have hwords_space_le : words.length ≤ 4 + 2 * heapBud := by
      have h1 : words.length ≤ 4 + 2 * ((growSavedCounts xs).nodes + (growSavedCounts xs).bags +
          (growSavedCounts xs).drawings) := growSavedDecomposition_words_len_le xs
      have h2 := hstateInvEnd.2.2.1
      wr_omega
    have hwords_avail : 3 + words.length + r ≤ availCur := by
      dsimp only [avail0] at havailCur_ge
      wr_omega
    have hforest_valid : IsDecompositionAnswer H G (max (6 * R H.encode) (β H.encode)) words ∧
        words.length ≤ growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) := by
      obtain ⟨hcnt_pos, hC_sub, hC_cov, hC_disj, hC_cl⟩ :=
        growRoot_components_partition hG hGn_pos hcomp
      refine growForest_valid (H := H) (G := G) (R := R H.encode) (β := β H.encode)
        (L := L H.encode) (count := count) (C := fun c => (pieceVerts L_1 G.n count c).toFinset)
        (subs := subs) hG.1 hGn_pos hnoMinor hcnt_pos hC_sub hC_cov hC_disj hC_cl ?_
      intro c hc
      obtain ⟨_, _, hUeq, hXeq⟩ := growCallValid_of_root_comp (R := R H.encode) hH.1 hG hnoMinor hcomp hc
      have hsc := hsubs_all c hc
      simp only [List.length_nil, Nat.zero_add] at hsc
      rw [hUeq, hXeq] at hsc
      exact hsc
    -- Split `Assn.free hCur availCur` for `writeGrowOutput(state, hEnd, hEnd + 3)` and trailing `r`.
    have havail_split : availCur = 3 + (words.length + (r + (availCur - (3 + words.length + r)))) := by wr_omega
    sep_apply (congrArg (Assn.free hCur) havail_split)
    sep_apply Assn.free_add' hCur 3 (words.length + (r + (availCur - (3 + words.length + r))))
    sep_apply Assn.free_add' (hCur + 3) words.length (r + (availCur - (3 + words.length + r)))
    sep_apply Assn.free_add' (hCur + 3 + words.length) r (availCur - (3 + words.length + r))
    sep_apply (show Assn.free (hCur + 3) words.length =
        Assn.free (hCur + 3) ((growSavedDecomposition xs).encode.length + 1) from rfl)
    have hcur_fit : hCur + 2 < 2 ^ w := by have := hstateInvEnd.2.1; wr_omega
    have hout_fit : hCur + 3 + words.length < 2 ^ w := by have := hstateInvEnd.2.1; wr_omega
    have hrecs_fit : ∀ x ∈ xs,
        x.address + 5 + (encList x.bag).length < 2 ^ w ∧
        x.drawingAddress + (splitDrawingWords x.drawing).length < 2 ^ w := by
      intro x hx
      obtain ⟨h1, h2⟩ := hstateInvEnd.2.2.2 x hx
      have := hstateInvEnd.2.1
      exact ⟨by wr_omega, by wr_omega⟩
    sep_step from xs
    sep_step
    sep_step
    -- Merge all prefix workspace cells `[h + 2, hCur + 3)` into `Assn.block (h + 2) (hCur + 3 - (h + 2))`.
    have hbase_le_hCur : basePtr ≤ hCur := hstateInvEnd.1
    have hcfg_st_blk : Assn.list cfgPtr [a, H.encode.length, R H.encode] *
        (statePtr ↦ hCur) * Assn.block (statePtr + 1) 5 ≤ Assn.block (h + 2) 9 := by
      have h1 : Assn.list cfgPtr [a, H.encode.length, R H.encode] ≤ Assn.block (h + 2) 3 :=
        Assn.list_le_block rfl
      have h2 : (statePtr ↦ hCur) ≤ Assn.block (h + 5) 1 := pt_le_block _ _
      calc _ ≤ Assn.block (h + 2) 3 * Assn.block (h + 5) 1 * Assn.block (statePtr + 1) 5 := by gcongr
        _ = Assn.block (h + 2) 9 := by
            rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
    have hroot_blk : growDead Dead * Assn.list (hrsPtr + 3) (List.range G.n) *
        growBucketArrays cpPtr G count L_1 N ≤
        Assn.block hrsPtr (3 + G.n + growNodeSetupSpace G) := hDeadRoot_le
    have hframe_blk : Assn.list nextPtr lid * Assn.free (nextPtr + G.n) cap *
        Assn.list ctxPtr [cfgPtr, statePtr, 0] ≤ Assn.block nextPtr (basePtr - nextPtr) := by
      have h1 : Assn.list nextPtr lid ≤ Assn.block nextPtr G.n := Assn.list_le_block hlidScan
      have h2 : Assn.free (nextPtr + G.n) cap ≤ Assn.block (nextPtr + G.n) cap :=
        free_le_block _ _
      have h3 : Assn.list ctxPtr [cfgPtr, statePtr, 0] ≤ Assn.block ctxPtr 3 :=
        Assn.list_le_block rfl
      calc _ ≤ Assn.block nextPtr G.n * Assn.block (nextPtr + G.n) cap * Assn.block ctxPtr 3 := by gcongr
        _ = Assn.block nextPtr (basePtr - nextPtr) := by
            rw [block_merge_eq rfl, block_merge_eq (by dsimp only [ctxPtr]; wr_omega)]
            exact congrArg (Assn.block nextPtr) (by dsimp only [basePtr, ctxPtr]; wr_omega)
    have hscan_blk : growDead DeadScan * growSavedBlocks xs ≤ Assn.block basePtr (hCur - basePtr) :=
      hDeadScan_le
    sep_apply hcfg_st_blk
    sep_apply hroot_blk
    sep_apply hframe_blk
    sep_apply hscan_blk
    sep_apply (show Assn.block (h + 2) 9 * Assn.block hrsPtr (3 + G.n + growNodeSetupSpace G) *
        Assn.block nextPtr (basePtr - nextPtr) * Assn.block basePtr (hCur - basePtr) *
        Assn.block hCur 3 = Assn.block (h + 2) (hCur + 3 - (h + 2)) by
      have h1 : h + 2 + 9 = hrsPtr := rfl
      have h2 : h + 2 + (9 + (3 + G.n + growNodeSetupSpace G)) = nextPtr := by
        dsimp only [nextPtr, maskPtr, hrsPtr]; wr_omega
      have h3 : h + 2 + (9 + (3 + G.n + growNodeSetupSpace G) + (basePtr - nextPtr)) = basePtr := by
        dsimp only [basePtr, ctxPtr, nextPtr, maskPtr, hrsPtr]; wr_omega
      have h4 : h + 2 + (9 + (3 + G.n + growNodeSetupSpace G) + (basePtr - nextPtr) +
          (hCur - basePtr)) = hCur := by
        dsimp only [basePtr, ctxPtr, nextPtr, maskPtr, hrsPtr] at hbase_le_hCur ⊢; wr_omega
      rw [block_merge_eq h1, block_merge_eq h2, block_merge_eq h3, block_merge_eq h4]
      exact congrArg (Assn.block (h + 2)) (by wr_omega))
    -- Discharge time credits and dropped scratch.
    have htime_ok :
        (growNodeSetupTank G) +
        (growNodeSetupCost G [] [] + 25 * G.n + 130) +
        70 +
        (((List.range count).map fun c =>
            growVisitCost (fun x =>
              growRecTimeNeed (R H.encode) splitTimeCoeff x.1 x.2.2.1 x.2.2.2) G L_1 N count c
              (List.range G.n)).sum + 30 * count + 160) +
        (17 * ((growBagStream xs).length + (growDrawingStream xs).length) + 200 * xs.length + 220) +
        300 ≤
        growForestTime (R H.encode) (L H.encode) splitTimeCoeff G := by
      have htank : growNodeSetupTank G = 6 * G.n + 6 * G.m + 3 := by
        unfold growNodeSetupTank growNodeIncSpace growCompSpace; wr_omega
      have hrootC : growNodeSetupCost G [] [] = 511 * G.n + 523 * G.m + 1191 := by
        unfold growNodeSetupCost incBuildCost growBucketsCost compOffCost growCompSpace bucketCost adjBuildCost
        simp; wr_omega
      have hbd_root : ∀ v (hv : v < G.n ∧ v ∉ (∅ : Finset ℕ)),
          (G.openNbr (G.compOff ∅ v hv)).card ≤ 6 * R H.encode := by
        intro v hv
        have hempty : G.openNbr (G.compOff ∅ v hv) = ∅ := by
          ext u
          simp only [Graph.openNbr, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
            iff_false, not_and]
          intro hu huC
          rintro ⟨z, hzC, hadj⟩
          apply huC
          obtain ⟨_, hr⟩ := Graph.mem_compOff_iff.mp hzC
          exact Graph.mem_compOff_iff.mpr ⟨⟨hu, Finset.notMem_empty _⟩,
            hr.trans (SimpleGraph.Adj.reachable hadj)⟩
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      have hscan_ov := grow_scan_overhead_le hG.1 hcomp_fin hbd_root childTime
      have hvisit_eq : ((List.range count).map fun c =>
          growVisitCost (fun x =>
            growRecTimeNeed (R H.encode) splitTimeCoeff x.1 x.2.2.1 x.2.2.2) G L_1 N count c
            (List.range G.n)) =
          ((List.range count).map fun c =>
            let uc := (pieceVerts L_1 G.n count c).length
            let bc := (N c).length
            let mc := (pieceEdgeIds G L_1 count c).length
            136 * (bc + uc) + 80 * mc + 1560 + 14 * growChildInputWords bc uc mc + childTime c) := by
        refine List.map_congr_left fun c _ => rfl
      have hchild_time_sum : ((List.range count).map childTime).sum ≤
          growTimeCoeff (R H.encode) splitTimeCoeff * G.size *
            (growCreditRank (G.n * (3 * R H.encode)) + 1) := by
        have hmap : (List.range count).map childTime =
            (List.range count).map fun c =>
              growTimeCoeff (R H.encode) splitTimeCoeff *
                ((pieceVerts L_1 G.n count c).length + (bucketPieceGraph G L_1 N count c).m) *
                (growCreditRank ((pieceVerts L_1 G.n count c).length * (3 * R H.encode)) + 1) := by
          refine List.map_congr_left fun c hc => ?_
          have hlt := List.mem_range.mp hc
          have hNc_nil := (growCallValid_of_root_comp (R := R H.encode) hH.1 hG hnoMinor hcomp hlt).1
          simp [childTime, childGraph, childB, childU, growRecTimeNeed, hNc_nil]
        rw [hmap]
        exact root_component_sum_le (R := R H.encode) (coeff := growTimeCoeff (R H.encode) splitTimeCoeff)
          hG.1 hcomp
      have hwrite_le : 17 * ((growBagStream xs).length + (growDrawingStream xs).length) +
          200 * xs.length ≤ 217 * words.length := by
        have h1 : (growBagStream xs).length + (growDrawingStream xs).length ≤ words.length := by
          dsimp only [words]
          rw [growSavedDecomposition_words xs]
          simp only [List.length_append, List.length_cons, List.length_nil]
          wr_omega
        have h2 := growBagStream_ge_length xs
        wr_omega
      have hwrite_lin : 217 * words.length ≤
          217 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 217 hforest_valid.2
      rw [hvisit_eq, htank, hrootC]
      unfold growForestTime Graph.size at *
      wr_nlinarith only [hscan_ov, hchild_time_sum, hwrite_le, hwrite_lin]
    have hout_ge : h + 2 ≤ hCur + 3 := by dsimp only [basePtr, ctxPtr, nextPtr, maskPtr, hrsPtr] at *; wr_omega
    have hend_out : hCur + 3 + words.length ≤ h + space := by
      wr_omega
    have hwords_space_le' : words.length ≤ 6 + 2 * heapBud := by wr_omega
    have hfv_ans := hforest_valid.1
    have hfv_len := hforest_valid.2
    have houtLen_eq : outLen = words.length := by assumption
    have hret_fit : hCur + 3 + outLen < 2 ^ w := by wr_omega
    rw [houtLen_eq]
    sep_run
    have ht := Int.ofNat_le.mpr htime_ok
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_ofNat] at ht
    rw [Nat.cast_ofNat]
    wr_linarith only [ht]
  · -- Branch 2: `G.n = 0`.
    have hGn0 : G.n = 0 := hcond
    let space := growForestSpace (R H.encode) splitSpaceCoeff G
    have hspace_ge8 : 8 ≤ space := by unfold space growForestSpace; wr_omega
    have hsplit : space + r = 2 + (6 + (r + (space - 8))) := by wr_omega
    sep_apply (congrArg (Assn.free h) hsplit)
    sep_apply Assn.free_add' h 2 _
    sep_apply (show Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) by simp [Assn.free_succ])
    sep_apply Assn.free_add' (h + 2) 6 _
    sep_apply free_six_eq (h + 2)
    sep_apply Assn.free_add' (h + 2 + 6) r (space - 8)
    iterate 9 sep_step
    sep_apply (show (h + 2 ↦ 1) * (h + 2 + 1 ↦ 1) * (h + 2 + 2 ↦ 0) *
        (h + 2 + 3 ↦ 0) * (h + 2 + 4 ↦ 1) * (h + 2 + 5 ↦ 0) =
        Assn.list (h + 2) [1, 1, 0, 0, 1, 0] by
      simp [Assn.list_cons, mul_assoc])
    have hans0 : IsDecompositionAnswer H G (max (6 * R H.encode) (β H.encode)) [1, 1, 0, 0, 1, 0] :=
      emptyDecomposition_valid hG hGn0 hnoMinor
    have hlen_lin0 : ([1, 1, 0, 0, 1, 0] : List ℕ).length ≤
        growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) := by
      unfold growOutputCoeff
      have : 10 ≤ (L H.encode + 1) * (36 * R H.encode * R H.encode + 6 * R H.encode + 6) + 10 :=
        Nat.le_add_left _ _
      have : 1 ≤ G.size + 1 := Nat.succ_pos _
      simp only [List.length_cons, List.length_nil]
      wr_nlinarith
    have htime0 : 200 ≤ growForestTime (R H.encode) (L H.encode) splitTimeCoeff G := by
      unfold growForestTime; wr_omega
    sep_apply (show (h + 1 ↦ 6) = (h + 1 ↦ ([1, 1, 0, 0, 1, 0] : List ℕ).length) from rfl)
    sep_run
    simp only [Nat.sub_self, Assn.block_zero, one_mul]
    sep_entail

end MinorDecomp
