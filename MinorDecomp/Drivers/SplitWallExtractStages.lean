module

public import MinorDecomp.Drivers.SplitWallExtractEmit
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Wall-extraction stages 3 & 4 (`SplitWallExtractStages`)

Defines `wallExtractSpace`, `extractWall`, `extractWallSpec`, `rowWitness_encLists_branches_le`,
and verifies the back half (`extractWall_stage3` and `extractWall_stage4`) of `extractWall_meets`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Scratch space (in words) required by `extractWall`. -/
def wallExtractSpace (n Q : ℕ) : ℕ :=
  23 * n + 47 * Q * Q + 4

/-- Full deterministic Word-RAM wall-subdivision extractor (Lemma 5.1).
Reads `J` at `jPtr`, `Q`, and `W_row` at `wrPtr`, writes `W.encode` into `wOutP` (capacity
`wallOutCap J.n Q`), uses `wallExtractSpace J.n Q` words of scratch at `h` (restored to
`Assn.block h (wallExtractSpace J.n Q)`), and returns `W.encode.length`. -/
wram_def extractWall (fillP scanBP scanTP fillHP fillVP procAllP emitWP : ℕ)
    (jPtr, Q, wrPtr, wOutP, h) {
  n := mem[jPtr]
  g := Q + Q
  g2 := g * g
  nWall := 2 * Q * Q
  maxE := 3 * Q * Q
  bPtrs := h
  tPtrs := bPtrs + g2
  boP := tPtrs + g2
  cntP := boP + n
  eP := cntP + nWall
  sdP := eP + 3 * nWall
  cP := sdP + 3 * nWall
  joinIdsP := cP + 3 * nWall
  medP := joinIdsP + maxE
  a1OffP := medP + nWall
  a1LenP := a1OffP + maxE
  a2OffP := a1LenP + maxE
  a2LenP := a2OffP + maxE
  poolP := a2LenP + maxE
  locIdP := poolP + 6 * n
  gLocP := locIdP + n
  bfsBase := gLocP + 2 + 2 * n
  curP := bfsBase + 8 * n
  incTank0 := curP + 2
  tmp := fillP(boP, n, g2)
  tStart := scanBP(wrPtr, g2, nWall, bPtrs, boP)
  jStart := scanTP(tStart, g2, tPtrs)
  joinPtr := jStart + 1
  k := fillHP(Q, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP)
  numE := fillVP(Q, k, jPtr, joinPtr, boP, cntP, eP, sdP, cP, joinIdsP)
  mem[curP] := 0
  mem[curP + 1] := incTank0
  tmp := procAllP(nWall, jPtr, bPtrs, tPtrs, cntP, eP, sdP, cP, medP,
                  a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP)
  wLen := emitWP(Q, numE, medP, joinIdsP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP)
  return wLen
}

/-- Input bundle for `extractWall`. -/
structure ExtractWallInput where
  J : Graph
  Z : List ℕ
  R : ConcreteRow
  W_row : RowWitness
  Q : ℕ
  r : ℕ

/-- Specification of `extractWall`. -/
def extractWallSpec (w : ℕ) : Spec ExtractWallInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (wrPtr : ℕ) (wOutP : ℕ) (h : ℕ),
      let sp := wallExtractSpace s.J.n s.Q
      ⌜args = [jPtr, s.Q, wrPtr, wOutP, h] ∧
        s.J.IsSimple ∧ 2 ≤ s.Q ∧ s.R.graph = grid (2 * s.Q) (2 * s.Q) ∧
        (∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ []) ∧
        s.W_row.IsValid s.J s.Z s.R ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        wrPtr + s.W_row.encode.length < 2 ^ w ∧
        wOutP + wallOutCap s.J.n s.Q < 2 ^ w ∧
        h + sp + s.r < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list wrPtr s.W_row.encode *
      Assn.block wOutP (wallOutCap s.J.n s.Q) *
      Assn.free h (sp + s.r)
  post := fun s args wLen =>
    ⨆ (jPtr : ℕ) (wrPtr : ℕ) (wOutP : ℕ) (h : ℕ) (W : LabelledWall),
      let sp := wallExtractSpace s.J.n s.Q
      ⌜args = [jPtr, s.Q, wrPtr, wOutP, h] ∧
        wLen = W.encode.length ∧ W.encode.length ≤ wallOutCap s.J.n s.Q ∧
        ∃ Col : Fin (2 * s.Q - 2) → Finset ℕ,
          W.IsWall s.J s.Q ∧
          (∀ i₁ < s.Q, ∀ i₂ < s.Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂) ∧
          (∀ i < s.Q, s.J.IsConnectedSet (W.rowVerts i)) ∧
          (∀ j : Fin (2 * s.Q - 2), Col j ⊆ Finset.range s.J.n ∧ s.J.IsConnectedSet (Col j : Set ℕ)) ∧
          (∀ j₁ j₂ : Fin (2 * s.Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
          (∀ j : Fin (2 * s.Q - 2), ∃ z ∈ s.Z.toFinset, z ∈ Col j) ∧
          (∀ j : Fin (2 * s.Q - 2), ∀ i < s.Q, ∃ v ∈ Col j, v ∈ W.rowVerts i)⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list wrPtr s.W_row.encode *
      Assn.list wOutP W.encode *
      Assn.block (wOutP + W.encode.length) (wallOutCap s.J.n s.Q - W.encode.length) *
      Assn.block h sp *
      Assn.free (h + sp) s.r

/-- Upper bound on `(encLists W_row.branches).length` for a `grid (2*Q) (2*Q)` witness. -/
lemma rowWitness_encLists_branches_le {J : Graph} {Z : List ℕ} {Q : ℕ}
    {R : ConcreteRow} (hRg : R.graph = grid (2 * Q) (2 * Q))
    {W_row : RowWitness} (hW : W_row.IsValid J Z R) :
    (encLists W_row.branches).length ≤ J.n + 4 * Q * Q + 1 := by
  have hRn : R.graph.n = 4 * Q * Q := by rw [hRg]; simp [grid]; ring
  have hlen : W_row.branches.length = 4 * Q * Q := by rw [hW.1, hRn]
  have hsum : (W_row.branches.map List.length).sum ≤ J.n := by
    have h1 : (W_row.branches.map List.length).sum =
        ∑ u ∈ Finset.range R.graph.n, (W_row.branches.getD u []).length := by
      have haux : ∀ (ls : List (List ℕ)), (ls.map List.length).sum =
          ∑ u ∈ Finset.range ls.length, (ls.getD u []).length := by
        intro ls; induction ls with
        | nil => simp
        | cons a xs ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
          simp [add_comm]
      rw [haux, hW.1]
    rw [h1]; exact rowWitness_sum_branches_le hW (le_refl _)
  have henc : ∀ ls : List (List ℕ), (encLists ls).length = 1 + ls.length + (ls.map List.length).sum := by
    intro ls; simp only [encLists, List.length_cons, List.length_flatMap]
    induction ls with
    | nil => simp
    | cons a xs ih => simp [encList]; wr_omega
  rw [henc, hlen]; wr_omega

abbrev extractWallNames : List String :=
  ["jPtr", "Q", "wrPtr", "wOutP", "h", "n", "g", "g2", "nWall", "maxE",
   "bPtrs", "tPtrs", "boP", "cntP", "eP", "sdP", "cP", "joinIdsP", "medP",
   "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "locIdP", "gLocP", "bfsBase",
   "curP", "incTank0", "tmp", "tStart", "jStart", "joinPtr", "k", "numE", "wLen"]

private lemma we_edge_slot_ok' {J : Graph} {W_row : RowWitness} {Q : ℕ}
    {st : WeIncState} {c1Of c2Of : ℕ → ℕ} {meds : List ℕ}
    {arms : WeArmTables} {poolPos : ℕ}
    (hall : ∀ u < 2 * Q * Q, BranchSlotOk J W_row Q u st c1Of c2Of (meds.getD u 0) arms poolPos)
    (k : Fin (elemWallEdgePairs Q).length) :
    let u := (elemWallEdgePairs Q)[k].1
    let v := (elemWallEdgePairs Q)[k].2
    let arm1 := decodePoolArm arms.pool (arms.a1Off.getD k.1 0) (arms.a1Len.getD k.1 0)
    let arm2 := decodePoolArm arms.pool (arms.a2Off.getD k.1 0) (arms.a2Len.getD k.1 0)
    (1 ≤ arms.a1Len.getD k.1 0 ∧ arms.a1Off.getD k.1 0 + arms.a1Len.getD k.1 0 + (arms.a1Len.getD k.1 0 - 1) ≤ poolPos ∧
      arm1.IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      arm1.first = meds.getD u 0 ∧ arm1.last = c1Of k.1 ∧
      ∀ x ∈ arm1.verts, x ∈ (W_row.branches.getD u []).toFinset) ∧
    (1 ≤ arms.a2Len.getD k.1 0 ∧ arms.a2Off.getD k.1 0 + arms.a2Len.getD k.1 0 + (arms.a2Len.getD k.1 0 - 1) ≤ poolPos ∧
      arm2.IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      arm2.first = meds.getD v 0 ∧ arm2.last = c2Of k.1 ∧
      ∀ x ∈ arm2.verts, x ∈ (W_row.branches.getD v []).toFinset) := by
  have huv_lt := elemWallEdgePairs_lt_2QQ k
  have huv_ne : (elemWallEdgePairs Q)[k].1 ≠ (elemWallEdgePairs Q)[k].2 :=
    ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem k.2))
  have hk_getD : (elemWallEdgePairs Q).getD k.1 (0, 0) = (elemWallEdgePairs Q)[k] := we_getD_lt k.2
  constructor
  · have hmem : k.1 ∈ weIncList Q (elemWallEdgePairs Q).length (elemWallEdgePairs Q)[k].1 := by
      unfold weIncList; rw [List.mem_filter]
      exact ⟨List.mem_range.mpr k.2, by rw [hk_getD]; simp⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    have hok := (hall _ huv_lt.1).2.1 r hr
    dsimp only at hok; rw [hget, hk_getD] at hok; simpa only [↓reduceIte] using hok
  · have hmem : k.1 ∈ weIncList Q (elemWallEdgePairs Q).length (elemWallEdgePairs Q)[k].2 := by
      unfold weIncList; rw [List.mem_filter]
      exact ⟨List.mem_range.mpr k.2, by rw [hk_getD]; simp⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    have hok := (hall _ huv_lt.2).2.1 r hr
    dsimp only at hok; rw [hget, hk_getD] at hok; simpa only [huv_ne, ↓reduceIte] using hok

private lemma we_merge19 (p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : ℕ) :
    Assn.block p a1 * Assn.block (p + a1) a2 * Assn.block (p + a1 + a2) a3 *
    Assn.block (p + a1 + a2 + a3) a4 * Assn.block (p + a1 + a2 + a3 + a4) a5 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5) a6 * Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6) a7 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7) a8 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) a9 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) a10 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10) a11 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) a12 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12) a13 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13) a14 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14) a15 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15) a16 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16) a17 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17) a18 *
    Assn.block (p + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18) a19 ≤
    Assn.block p (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19) := by
  exact le_of_eq (by simp only [Assn.block_add, ← Nat.add_assoc])

/-- Pure correctness bridge from `WallEdgeRecInv` + `BranchSlotOk` to the `LabelledWall` witness. -/
private lemma extractWall_math {s : ExtractWallInput} {st : WeIncState}
    {joinIds meds a1Off a1Len a2Off a2Len pool : List ℕ} {c1Of c2Of : ℕ → ℕ} {poolPos : ℕ}
    (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hRtop : ∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ [])
    (hW : s.W_row.IsValid s.J s.Z s.R)
    (hinvV : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length st joinIds c1Of c2Of)
    (hall_slot : ∀ u < 2 * s.Q * s.Q,
      BranchSlotOk s.J s.W_row s.Q u st c1Of c2Of (meds.getD u 0)
        ⟨a1Off, a1Len, a2Off, a2Len, pool⟩ poolPos) :
    let Q := s.Q
    let medOf : Fin (2 * Q * Q) → ℕ := fun u => meds.getD u.1 0
    let joinId : Fin (elemWallEdgePairs Q).length → ℕ := fun k => joinIds.getD k.1 0
    let arm1 : Fin (elemWallEdgePairs Q).length → Path := fun k =>
      decodePoolArm pool (a1Off.getD k.1 0) (a1Len.getD k.1 0)
    let arm2 : Fin (elemWallEdgePairs Q).length → Path := fun k =>
      decodePoolArm pool (a2Off.getD k.1 0) (a2Len.getD k.1 0)
    let W := wallOfBranchArms Q medOf joinId arm1 arm2
    ∃ Col : Fin (2 * Q - 2) → Finset ℕ,
      W.IsWall s.J Q ∧
      (∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂) ∧
      (∀ i < Q, s.J.IsConnectedSet (W.rowVerts i)) ∧
      (∀ j : Fin (2 * Q - 2), Col j ⊆ Finset.range s.J.n ∧ s.J.IsConnectedSet (Col j : Set ℕ)) ∧
      (∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
      (∀ j : Fin (2 * Q - 2), ∃ z ∈ s.Z.toFinset, z ∈ Col j) ∧
      (∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i) := by
  intro Q medOf joinId arm1 arm2 W
  wr_set c1F : Fin (elemWallEdgePairs Q).length → ℕ := fun k => c1Of k.1
  wr_set c2F : Fin (elemWallEdgePairs Q).length → ℕ := fun k => c2Of k.1
  exact wall_of_branch_arms hQ hRg hRtop hW medOf joinId c1F c2F arm1 arm2
    (fun k => (hinvV.2.2.2.2.2.2.2.2 k.1 k.2).choose)
    (fun k => (hinvV.2.2.2.2.2.2.2.2 k.1 k.2).choose_spec.2.2.2.2)
    (fun u => (hall_slot u.1 u.2).1)
    (fun k => let h := (we_edge_slot_ok' hall_slot k).1; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (fun k => let h := (we_edge_slot_ok' hall_slot k).2; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (fun k₁ k₂ b₁ b₂ hne hep v hv1 hv2 => by
      wr_set u : ℕ := if b₁ then (elemWallEdgePairs Q)[k₁].2 else (elemWallEdgePairs Q)[k₁].1
      have hu_lt : u < 2 * Q * Q := by
        dsimp [u]; cases b₁; exact (elemWallEdgePairs_lt_2QQ k₁).1; exact (elemWallEdgePairs_lt_2QQ k₁).2
      have hmem1 : k₁.1 ∈ weIncList Q (elemWallEdgePairs Q).length u := by
        unfold weIncList; rw [List.mem_filter]
        refine ⟨List.mem_range.mpr k₁.2, ?_⟩
        rw [we_getD_lt k₁.2]; cases b₁ <;> simp [u, Q]
      have hmem2 : k₂.1 ∈ weIncList Q (elemWallEdgePairs Q).length u := by
        unfold weIncList; rw [List.mem_filter]
        refine ⟨List.mem_range.mpr k₂.2, ?_⟩
        rw [we_getD_lt k₂.2]; cases b₂ <;> simp only [u, hep, Bool.false_eq_true, ↓reduceIte] at * <;> simp
      obtain ⟨r₁, hr₁, hget1⟩ := List.mem_iff_getElem.mp hmem1
      obtain ⟨r₂, hr₂, hget2⟩ := List.mem_iff_getElem.mp hmem2
      have hrne : r₁ ≠ r₂ := fun h => hne (Fin.ext (by subst h; rw [← hget1, ← hget2]))
      have hdisj := (hall_slot u hu_lt).2.2 r₁ hr₁ r₂ hr₂ hrne v
      dsimp only at hdisj
      rw [hget1, hget2, we_getD_lt k₁.2, we_getD_lt k₂.2] at hdisj
      have hne1 : (elemWallEdgePairs Q)[k₁].1 ≠ (elemWallEdgePairs Q)[k₁].2 :=
        ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem k₁.2))
      have hne2 : (elemWallEdgePairs Q)[k₂].1 ≠ (elemWallEdgePairs Q)[k₂].2 :=
        ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem k₂.2))
      have hv1' : v ∈ (decodePoolArm pool
          (if (elemWallEdgePairs Q)[k₁].1 = u then a1Off.getD k₁.1 0 else a2Off.getD k₁.1 0)
          (if (elemWallEdgePairs Q)[k₁].1 = u then a1Len.getD k₁.1 0 else a2Len.getD k₁.1 0)).verts := by
        cases b₁ <;> simp only [u, Bool.false_eq_true, ↓reduceIte] at hv1 ⊢
        · exact hv1
        · rwa [ite_eq_right hne1, ite_eq_right hne1]
      have hv2' : v ∈ (decodePoolArm pool
          (if (elemWallEdgePairs Q)[k₂].1 = u then a1Off.getD k₂.1 0 else a2Off.getD k₂.1 0)
          (if (elemWallEdgePairs Q)[k₂].1 = u then a1Len.getD k₂.1 0 else a2Len.getD k₂.1 0)).verts := by
        cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hep hv2 ⊢
        · rw [ite_eq_left hep.symm, ite_eq_left hep.symm]; exact hv2
        · have hne2' : (elemWallEdgePairs Q)[k₂].1 ≠ u := by dsimp only [Q] at hne2 ⊢; rw [hep]; exact hne2
          rwa [ite_eq_right hne2', ite_eq_right hne2']
      exact hdisj hv1' hv2')

/-- Stage 4 of `extractWall_meets`: emits the wall (`emitWP`), collapses all 19 scratch blocks
back into `Assn.block h sp`, and returns `wLen`. -/
lemma extractWall_stage4 {w : ℕ} {p : Program} {emitWP Kinc : ℕ}
    (hemitW : Meets w p emitWP ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120))
    {s : ExtractWallInput} {jPtr wrPtr wOutP h tmp poolPos' : ℕ} {budget : ℤ}
    {boOut incCnt incE incSide incC joinIds meds' a1Off' a1Len' a2Off' a2Len' pool' : List ℕ}
    {c1Of c2Of : ℕ → ℕ}
    (hJ : s.J.IsSimple) (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hRtop : ∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ []) (hW : s.W_row.IsValid s.J s.Z s.R)
    (hboOutL : boOut.length = s.J.n)
    (hinvV : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length
      ⟨incCnt, incE, incSide, incC⟩ joinIds c1Of c2Of)
    (hmeds'L : meds'.length = 2 * s.Q * s.Q)
    (ha1O'L : a1Off'.length = 3 * s.Q * s.Q) (ha1L'L : a1Len'.length = 3 * s.Q * s.Q)
    (ha2O'L : a2Off'.length = 3 * s.Q * s.Q) (ha2L'L : a2Len'.length = 3 * s.Q * s.Q)
    (hpool'L : pool'.length = 6 * s.J.n) (hpPos'Le : poolPos' ≤ 6 * s.J.n)
    (hall_slot : ∀ u < 2 * s.Q * s.Q,
      BranchSlotOk s.J s.W_row s.Q u ⟨incCnt, incE, incSide, incC⟩ c1Of c2Of (meds'.getD u 0)
        ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos')
    (hcapF : wallOutCap s.J.n s.Q < 2 ^ w) (h6nF : 6 * s.J.n < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hbud : (300 * ↑s.J.n + 1250 * ↑(s.Q * s.Q) + 150 : ℤ) ≤ budget) :
    let n := s.J.n; let Q := s.Q; let g := 2 * Q; let g2 := 4 * Q * Q
    let nWall := 2 * Q * Q; let maxE := 3 * Q * Q; let gLocSz := 2 + 2 * n
    let incSz := 5 * n + nWall; let sp := wallExtractSpace n Q
    let bPtrs := h; let tPtrs := bPtrs + g2; let boP := tPtrs + g2
    let cntP := boP + n; let eP := cntP + nWall; let sdP := eP + 3 * nWall
    let cP := sdP + 3 * nWall; let joinIdsP := cP + 3 * nWall; let medP := joinIdsP + maxE
    let a1OffP := medP + nWall; let a1LenP := a1OffP + maxE; let a2OffP := a1LenP + maxE
    let a2LenP := a2OffP + maxE; let poolP := a2LenP + maxE; let locIdP := poolP + 6 * n
    let gLocP := locIdP + n; let bfsBase := gLocP + gLocSz; let curP := bfsBase + 8 * n
    let incTank0 := curP + 2
    let tStart := wrPtr + (encLists s.W_row.branches).length
    let jStart := tStart + (encLists s.W_row.branchTrees).length
    SE w p extractWallNames
      [jPtr, Q, wrPtr, wOutP, h, n, g, g2, nWall, maxE,
       bPtrs, tPtrs, boP, cntP, eP, sdP, cP, joinIdsP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase,
       curP, incTank0, tmp, tStart, jStart, jStart + 1,
       (elemWallHorizEdges Q).length, (elemWallEdgePairs Q).length, 0]
      budget
      [Assn.list jPtr s.J.encode, Assn.list wrPtr s.W_row.encode,
       Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r,
       Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
       Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees)),
       Assn.list boP boOut, Assn.list cntP incCnt, Assn.list eP incE,
       Assn.list sdP incSide, Assn.list cP incC, Assn.list joinIdsP joinIds,
       Assn.list medP meds', Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
       Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool',
       Assn.list locIdP (List.replicate n 0), Assn.block gLocP gLocSz,
       Assn.block bfsBase (8 * n), Assn.block curP 2, Assn.block incTank0 incSz]
      (Stmt.call 35 emitWP
         [Expr.reg 1, Expr.reg 34, Expr.reg 18, Expr.reg 17, Expr.reg 19, Expr.reg 20,
          Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 3] ;;
       Stmt.ret (Expr.reg 35))
      (fun o _ =>
        ((extractWallSpec w).withCost fun s _ =>
          (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200).post s
          [jPtr, s.Q, wrPtr, wOutP, h] o.value) := by
  intro n Q g g2 nWall maxE gLocSz incSz sp bPtrs tPtrs boP cntP eP sdP cP joinIdsP
    medP a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0 tStart jStart
  have hRn : s.R.graph.n = g2 := by rw [hRg]; simp [grid, g2, Q]; ring
  have hbL : s.W_row.branches.length = g2 := by rw [hW.1, hRn]
  have htL : s.W_row.branchTrees.length = g2 := by rw [hW.2.1, hRn]
  have hsp_eq : sp = g2 + g2 + n + nWall + 3 * nWall + 3 * nWall + 3 * nWall + maxE +
      nWall + maxE + maxE + maxE + maxE + 6 * n + n + gLocSz + 8 * n + 2 + incSz := by
    unfold sp wallExtractSpace g2 nWall maxE gLocSz incSz; ring
  have hW_math := extractWall_math hQ hRg hRtop hW hinvV hall_slot
  dsimp only [extractWallNames]
  sep_step from (⟨s.J, s.Z, s.R, s.W_row, Q, ⟨incCnt, incE, incSide, incC⟩,
     joinIds, c1Of, c2Of, meds', ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩, poolPos'⟩ : WeEmitWallInput)
    with hWcap
  sep_apply Assn.list_le_block (l := (List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches))
    (by simp [hbL])
  sep_apply Assn.list_le_block (l := (List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees))
    (by simp [htL])
  sep_apply Assn.list_le_block hboOutL
  sep_apply Assn.list_le_block hinvV.2.1
  sep_apply Assn.list_le_block hinvV.2.2.1
  sep_apply Assn.list_le_block hinvV.2.2.2.1
  sep_apply Assn.list_le_block hinvV.2.2.2.2.1
  sep_apply Assn.list_le_block hinvV.2.2.2.2.2.1
  sep_apply Assn.list_le_block hmeds'L
  sep_apply Assn.list_le_block ha1O'L
  sep_apply Assn.list_le_block ha1L'L
  sep_apply Assn.list_le_block ha2O'L
  sep_apply Assn.list_le_block ha2L'L
  sep_apply Assn.list_le_block hpool'L
  sep_apply Assn.list_le_block (l := List.replicate n 0) List.length_replicate
  sep_apply we_merge19 h g2 g2 n nWall (3 * nWall) (3 * nWall) (3 * nWall) maxE
    nWall maxE maxE maxE maxE (6 * n) n gLocSz (8 * n) 2 incSz
  rw [← hsp_eq]
  sep_run
  dsimp only [Q] at *; clear * - hbud; wr_omega

private lemma ew_prod_20 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 : Assn} :
    [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20].prod =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private lemma ew_prod_21 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 : Assn} :
    [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21].prod =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 * A21 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private lemma ew_pure_20 {P : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 : Assn} :
    ⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 =
    ⌜P⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20) := by
  simp only [mul_assoc]

private lemma ew_pure_21 {P : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 : Assn} :
    ⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 * A21 =
    ⌜P⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 * A21) := by
  simp only [mul_assoc]

private lemma ew_se_of_prod_eq {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : Hs₁.prod = Hs₂.prod) (hse : SE w p names l c Hs₂ s Q) :
    SE w p names l c Hs₁ s Q := by
  unfold SE at *; rwa [h]

private lemma ew_chunk_procAll {A1 A2 A3 A4 A5 A6 A7 A8 A9 : List Assn} :
    (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8 ++ A9).prod =
    ((A2 ++ A4 ++ A6 ++ A8).prod :: (A1 ++ A3 ++ A5 ++ A7 ++ A9)).prod := by
  simp only [List.prod_cons, List.prod_append]; ac_rfl

private lemma ew_unchunk_to_stage4 {A2 A6 A8 U1 U3 U4 U5 : List Assn} {wB wT wJ1 wJ2 wEnc : Assn}
    (hw : wEnc = wB * wT * wJ1 * wJ2) :
    ((A2 ++ [wJ1, wJ2] ++ A6 ++ A8).prod :: (U1 ++ [wB, wT] ++ U3 ++ U4 ++ U5)).prod =
    (U1 ++ [wEnc] ++ A2 ++ U3 ++ A6 ++ U4 ++ A8 ++ U5).prod := by
  rw [hw]; simp only [List.prod_cons, List.prod_append]; ac_rfl

/-- Stage 3 of `extractWall_meets`: runs `procAllP` via direct `SE.call_seq`, restores
`W_row.encode`, and hands off to `extractWall_stage4`. -/
lemma extractWall_stage3 {w : ℕ} {p : Program} {procAllP emitWP Kinc : ℕ}
    (hprocAll : Meets w p procAllP ((weProcessAllBranchesSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120))
    (hemitW : Meets w p emitWP ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120))
    {s : ExtractWallInput} {jPtr wrPtr wOutP h tmp : ℕ} {budget : ℤ}
    {boOut incCnt incE incSide incC joinIds : List ℕ} {c1Of c2Of : ℕ → ℕ}
    (hJ : s.J.IsSimple) (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hRtop : ∀ c < 2 * s.Q, s.R.labels.getD c [] ≠ []) (hW : s.W_row.IsValid s.J s.Z s.R)
    (hboOutL : boOut.length = s.J.n)
    (hinvV : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length
      ⟨incCnt, incE, incSide, incC⟩ joinIds c1Of c2Of)
    (hjFit : jPtr + s.J.encode.length < 2 ^ w) (hspFit : h + wallExtractSpace s.J.n s.Q + s.r < 2 ^ w)
    (hcapF : wallOutCap s.J.n s.Q < 2 ^ w) (h6nF : 6 * s.J.n < 2 ^ w)
    (h8Q : 8 * s.Q * s.Q < 2 ^ w) (hn1F : s.J.n + 1 < 2 ^ w)
    (hbud : ((2 * Kinc + 1800) * s.J.n + (4 * Kinc + 7250) * (s.Q * s.Q) + 320 : ℤ) ≤ budget) :
    let n := s.J.n; let Q := s.Q; let g := 2 * Q; let g2 := 4 * Q * Q
    let nWall := 2 * Q * Q; let maxE := 3 * Q * Q; let gLocSz := 2 + 2 * n
    let incSz := 5 * n + nWall; let sp := wallExtractSpace n Q
    let bPtrs := h; let tPtrs := bPtrs + g2; let boP := tPtrs + g2
    let cntP := boP + n; let eP := cntP + nWall; let sdP := eP + 3 * nWall
    let cP := sdP + 3 * nWall; let joinIdsP := cP + 3 * nWall; let medP := joinIdsP + maxE
    let a1OffP := medP + nWall; let a1LenP := a1OffP + maxE; let a2OffP := a1LenP + maxE
    let a2LenP := a2OffP + maxE; let poolP := a2LenP + maxE; let locIdP := poolP + 6 * n
    let gLocP := locIdP + n; let bfsBase := gLocP + gLocSz; let curP := bfsBase + 8 * n
    let incTank0 := curP + 2
    let tStart := wrPtr + (encLists s.W_row.branches).length
    let jStart := tStart + (encLists s.W_row.branchTrees).length
    SE w p extractWallNames
      [jPtr, Q, wrPtr, wOutP, h, n, g, g2, nWall, maxE,
       bPtrs, tPtrs, boP, cntP, eP, sdP, cP, joinIdsP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase,
       curP, incTank0, tmp, tStart, jStart, jStart + 1,
       (elemWallHorizEdges Q).length, (elemWallEdgePairs Q).length, 0]
      budget
      [Assn.list jPtr s.J.encode,
       Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r,
       Assn.list wrPtr (encLists s.W_row.branches),
       Assn.list tStart (encLists s.W_row.branchTrees),
       jStart ↦ s.W_row.joinEdges.length, Assn.list (jStart + 1) s.W_row.joinEdges,
       Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
       Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees)),
       Assn.list boP boOut,
       Assn.list cntP incCnt, Assn.list eP incE, Assn.list sdP incSide, Assn.list cP incC,
       Assn.list joinIdsP joinIds,
       Assn.list medP (List.replicate nWall 0),
       Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
       Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
       Assn.list poolP (List.replicate (6 * n) 0),
       Assn.list locIdP (List.replicate n 0),
       Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
       curP ↦ 0, curP + 1 ↦ incTank0, Assn.tank incTank0 incSz]
      (Stmt.call 29 procAllP
         [Expr.reg 8, Expr.reg 0, Expr.reg 10, Expr.reg 11, Expr.reg 13, Expr.reg 14,
          Expr.reg 15, Expr.reg 16, Expr.reg 18, Expr.reg 19, Expr.reg 20, Expr.reg 21,
          Expr.reg 22, Expr.reg 23, Expr.reg 24, Expr.reg 25, Expr.reg 26, Expr.reg 27] ;;
       Stmt.call 35 emitWP
         [Expr.reg 1, Expr.reg 34, Expr.reg 18, Expr.reg 17, Expr.reg 19, Expr.reg 20,
          Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 3] ;;
       Stmt.ret (Expr.reg 35))
      (fun o _ =>
        ((extractWallSpec w).withCost fun s _ =>
          (2 * Kinc + 2000) * s.J.n + (4 * Kinc + 11000) * (s.Q * s.Q) + 1200).post s
          [jPtr, s.Q, wrPtr, wOutP, h] o.value) := by
  intro n Q g g2 nWall maxE gLocSz incSz sp bPtrs tPtrs boP cntP eP sdP cP joinIdsP
    medP a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0 tStart jStart
  wr_set arms0 : WeArmTables :=
    ⟨List.replicate maxE 0, List.replicate maxE 0,
     List.replicate maxE 0, List.replicate maxE 0, List.replicate (6 * n) 0⟩
  wr_set paIn : WeProcessAllInput :=
    ⟨s.J, s.Z, s.R, s.W_row, Q, ⟨incCnt, incE, incSide, incC⟩, joinIds, c1Of, c2Of,
     List.replicate nWall 0, arms0, wrPtr, tStart, incTank0⟩
  wr_set cost : ℤ := ↑((2 * Kinc + 1500) * n + (4 * Kinc + 6000) * (Q * Q) + 120)
  have hinc_eq : incTank0 + (5 * n + 2 * Q * Q) = h + sp := by
    dsimp only [incTank0, curP, bfsBase, gLocP, gLocSz, locIdP, poolP, a2LenP, a2OffP, a1LenP,
      a1OffP, medP, joinIdsP, cP, sdP, eP, cntP, boP, tPtrs, bPtrs, g2, nWall, maxE, sp,
      wallExtractSpace, n, Q]; ring
  have hspF : h + sp < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hspFit
  have hincFit : incTank0 + (5 * n + 2 * Q * Q) < 2 ^ w := hinc_eq.symm ▸ hspF
  have hbfsFit : bfsBase + 8 * n < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) hincFit
  have hgFit : gLocP + (2 + 2 * n) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbfsFit
  wr_set F : Assn := ([Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r] ++
    [jStart ↦ s.W_row.joinEdges.length, Assn.list (jStart + 1) s.W_row.joinEdges] ++
    [Assn.list boP boOut] ++ [Assn.list joinIdsP joinIds]).prod
  refine ew_se_of_prod_eq
    (ew_chunk_procAll
      (A1 := [Assn.list jPtr s.J.encode])
      (A2 := [Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r])
      (A3 := [Assn.list wrPtr (encLists s.W_row.branches), Assn.list tStart (encLists s.W_row.branchTrees)])
      (A4 := [jStart ↦ s.W_row.joinEdges.length, Assn.list (jStart + 1) s.W_row.joinEdges])
      (A5 := [Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
              Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees))])
      (A6 := [Assn.list boP boOut])
      (A7 := [Assn.list cntP incCnt, Assn.list eP incE, Assn.list sdP incSide, Assn.list cP incC])
      (A8 := [Assn.list joinIdsP joinIds])
      (A9 := [Assn.list medP (List.replicate nWall 0),
              Assn.list a1OffP (List.replicate maxE 0), Assn.list a1LenP (List.replicate maxE 0),
              Assn.list a2OffP (List.replicate maxE 0), Assn.list a2LenP (List.replicate maxE 0),
              Assn.list poolP (List.replicate (6 * n) 0), Assn.list locIdP (List.replicate n 0),
              Assn.block gLocP gLocSz, Assn.block bfsBase (8 * n),
              curP ↦ 0, curP + 1 ↦ incTank0, Assn.tank incTank0 incSz])) ?_
  refine SE.call_seq hprocAll paIn
    (vs := [nWall, jPtr, bPtrs, tPtrs, cntP, eP, sdP, cP, medP,
            a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP])
    (c₁ := budget - cost) (Hs₁ := [F]) (n := 20) ?_ ?_ (by simp) (by rfl) ?_
  · exact EvalsArgs.cons (EvalsTo.reg 8) (EvalsArgs.cons (EvalsTo.reg 0) (EvalsArgs.cons (EvalsTo.reg 10)
      (EvalsArgs.cons (EvalsTo.reg 11) (EvalsArgs.cons (EvalsTo.reg 13) (EvalsArgs.cons (EvalsTo.reg 14)
      (EvalsArgs.cons (EvalsTo.reg 15) (EvalsArgs.cons (EvalsTo.reg 16) (EvalsArgs.cons (EvalsTo.reg 18)
      (EvalsArgs.cons (EvalsTo.reg 19) (EvalsArgs.cons (EvalsTo.reg 20) (EvalsArgs.cons (EvalsTo.reg 21)
      (EvalsArgs.cons (EvalsTo.reg 22) (EvalsArgs.cons (EvalsTo.reg 23) (EvalsArgs.cons (EvalsTo.reg 24)
      (EvalsArgs.cons (EvalsTo.reg 25) (EvalsArgs.cons (EvalsTo.reg 26) (EvalsArgs.cons (EvalsTo.reg 27)
      EvalsArgs.nil)))))))))))))))))
  · intro h0 c0 hpre
    simp only [List.cons_append, List.nil_append] at hpre
    rw [List.prod_cons, ew_prod_21] at hpre
    have hsplit : ∀ (P : Assn), $ budget * (F * P) = (P * $ cost) * ($ (budget - cost) * [F].prod) := fun P => by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      have hcr : $ budget = $ cost * $ (budget - cost) := by
        rw [← Assn.credits_add]; congr 1; ring
      rw [hcr]; ac_rfl
    change ($ budget * (F * _)) h0 c0 at hpre
    rw [hsplit] at hpre
    refine Assn.mul_le_mul_of_le ?_ le_rfl h0 c0 hpre
    intro h1 c1 h1ok
    refine Assn.mul_le_mul_of_le ?_ le_rfl h1 c1 h1ok
    intro h2 c2 h2ok
    simp only [weProcessAllBranchesSpec, Assn.iSup_apply]
    refine ⟨jPtr, bPtrs, tPtrs, cntP, eP, sdP, cP, medP,
      a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, ?_⟩
    rw [ew_pure_21]
    exact Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hJ, hQ, hRg, hW, hinvV, by simp [paIn, nWall], by simp [paIn, arms0, maxE],
        by simp [paIn, arms0, maxE], by simp [paIn, arms0, maxE], by simp [paIn, arms0, maxE],
        by simp [paIn, arms0, n], hjFit, hgFit, hbfsFit, hincFit, h6nF, h8Q, hn1F⟩, h2ok⟩
  · intro retv st ω h₀ hf c₀ hpre hd hin hok hw
    obtain ⟨hreg, hH⟩ := Assn.pure_credits_apply.mp hpre
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hH
    obtain ⟨hF, hP, crF, crP, hdFP, rfl, hcEq, hFok, hPok⟩ := hH
    simp only [Spec.withCost, weProcessAllBranchesSpec, Assn.iSup_apply] at hPok
    obtain ⟨jP', bP', tP', iCntP', iEP', iSP', iCP', mP', a1OP', a1LP', a2OP', a2LP',
      plP', lP', gP', bfP', crP', meds', a1Off', a1Len', a2Off', a2Len', pool', poolPos', hPok⟩ := hPok
    rw [ew_pure_20] at hPok
    obtain ⟨⟨hargs_eq, hret0, hmeds'L, ha1O'L, ha1L'L, ha2O'L, ha2L'L, hpool'L, hpPos'Le, hall_slot⟩, hPat⟩ :=
      Assn.pure_mul_apply.mp hPok
    simp only [List.cons.injEq, and_true] at hargs_eq
    rcases hargs_eq with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hret0
    have hbud4 : (300 * ↑s.J.n + 1250 * ↑(s.Q * s.Q) + 150 : ℤ) ≤ budget - cost - 20 := by
      dsimp only [cost, n, Q]; clear * - hbud; push_cast at hbud ⊢; wr_linarith
    have hst4 := ew_se_of_prod_eq
      (ew_unchunk_to_stage4
        (A2 := [Assn.block wOutP (wallOutCap n Q), Assn.free (h + sp) s.r])
        (A6 := [Assn.list boP boOut])
        (A8 := [Assn.list joinIdsP joinIds])
        (U1 := [Assn.list jPtr s.J.encode])
        (U3 := [Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff wrPtr s.W_row.branches)),
                Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees))])
        (U4 := [Assn.list cntP incCnt, Assn.list eP incE, Assn.list sdP incSide, Assn.list cP incC])
        (U5 := [Assn.list medP meds', Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
                Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool',
                Assn.list locIdP (List.replicate n 0), Assn.block gLocP gLocSz,
                Assn.block bfsBase (8 * n), Assn.block curP 2, Assn.block incTank0 incSz])
        (we_rowWitness_encode_split wrPtr s.W_row))
      (extractWall_stage4 (Kinc := Kinc) (tmp := 0) (budget := budget - cost - 20)
        hemitW hJ hQ hRg hRtop hW hboOutL hinvV hmeds'L ha1O'L ha1L'L ha2O'L ha2L'L hpool'L hpPos'Le
        hall_slot hcapF h6nF h8Q hbud4)
    refine hst4 st ω (hF.union hP) hf c₀ ?_ hd hin hok hw
    refine Assn.pure_credits_apply.mpr ⟨hreg, ?_⟩
    simp only [List.cons_append, List.nil_append]
    rw [List.prod_cons, ew_prod_20]
    exact ⟨hF, hP, crF, crP, hdFP, rfl, hcEq, hFok, hPat⟩

end MinorDecomp
