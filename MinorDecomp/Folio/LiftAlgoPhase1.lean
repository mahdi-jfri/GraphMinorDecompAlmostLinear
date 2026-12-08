module

public import MinorDecomp.Folio.LiftAlgoUsedLoop
public import WordRAM.Std.Adjacency
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Witness Lifting Phase 1 (`LiftAlgoPhase1`, Lemma 14.2)

Implements and verifies Phase 1 of lifting a single witness `W_J` from `J` to `G` for **Lemma 14.2**
(Section 14):
1. `buildCSRFromBlockProg`: zeroes a block and runs `WordRAM.Std.adjBuild` to construct a CSR
   adjacency array `Assn.adj offPtr (offPtr + n + 1) n (adjOf pairs)` in linear time.
2. `liftPhase1InitProg`: initializes `gBrOf`, `seenV`, `usedMark`, and the 5 length counters.
3. `liftPhase1ScanProg`: runs `liftPhase1InitProg` and scans `W_J.branches`, `W_J.branchTrees`,
   and `W_J.joinEdges`.
4. `liftWitnessPhase1Prog`: runs `liftPhase1ScanProg` and builds CSR arrays for `trPairs` and
   `jnPairs`, establishing `ScannedWitnessData`, `usedList.Nodup`, and unused-piece completeness.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `buildCSRFromBlockProg` -/

wram_def buildCSRFromBlockProg (fillP adjBuildP : ℕ) (pairsPtr, n, m, offPtr) {
  x := fillP(offPtr, n + 1 + m, 0)
  y := adjBuildP(pairsPtr, n, m, offPtr)
  return 0
}

def buildCSRFromBlockSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × ℕ) where
  pre := fun (n, pairs, cap) args =>
    ⨆ (pairsPtr : ℕ) (offPtr : ℕ),
    ⌜args = [pairsPtr, n, pairs.length, offPtr] ∧
      pairs.length ≤ cap ∧
      (∀ x ∈ pairs, x.1 < n) ∧
      offPtr + n + 1 + cap < 2 ^ w ∧
      n + 1 + cap + 2 < 2 ^ w⌝ *
    Assn.list pairsPtr (edgeCells pairs) *
    Assn.block offPtr (n + 1 + cap)
  post := fun (n, pairs, cap) args res =>
    ⨆ (pairsPtr : ℕ) (offPtr : ℕ),
    ⌜args = [pairsPtr, n, pairs.length, offPtr] ∧ res = 0⌝ *
    Assn.list pairsPtr (edgeCells pairs) *
    Assn.adj offPtr (offPtr + n + 1) n (adjOf pairs) *
    Assn.block (offPtr + n + 1 + pairs.length) (cap - pairs.length)

def buildCSRFromBlockCost (n m : ℕ) : ℕ :=
  15 * (n + 1 + m) + adjBuildCost n m + 40

theorem buildCSRFromBlock_meets {w : ℕ} {prog : Program} {f fillP adjBuildP : ℕ}
    (hp : prog.procs[f]? = some (buildCSRFromBlockProg fillP adjBuildP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hadj : Meets w prog adjBuildP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w prog f ((buildCSRFromBlockSpec w).withCost fun x _ => buildCSRFromBlockCost x.1 x.2.1.length) := by
  sep_enter ⟨n, pairs, cap⟩ with hle hlt hoffW hnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hsplit : Assn.block offPtr (n + 1 + cap) =
      Assn.block offPtr (n + 1 + pairs.length) *
      Assn.block (offPtr + n + 1 + pairs.length) (cap - pairs.length) := by
    rw [show n + 1 + cap = (n + 1 + pairs.length) + (cap - pairs.length) by wr_omega, Assn.block_add,
        show offPtr + (n + 1 + pairs.length) = offPtr + n + 1 + pairs.length by wr_omega]
  sep_apply hsplit
  refine se_unpack_block
    (pre := [Assn.list pairsPtr (edgeCells pairs)])
    (post := [Assn.block (offPtr + n + 1 + pairs.length) (cap - pairs.length)])
    fun xs hxs => ?_
  simp only [List.cons_append, List.nil_append]
  have hxs_len : xs.length = n + 1 + pairs.length := hxs
  sep_step from (xs, 0) -- fillP
  rw [hxs_len]
  sep_apply (show Assn.list offPtr (List.replicate (n + 1 + pairs.length) 0) =
      Assn.tank offPtr (n + 1 + pairs.length + 0) * $ (-((n + 1 + pairs.length : ℕ) : ℤ)) by
    simp only [Assn.tank, Assn.free, Nat.add_zero, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_step from (n, pairs, 0) -- adjBuildP
  sep_apply (show Assn.tank (offPtr + (n + 1 + pairs.length)) 0 = 1 by simp [Assn.tank, Assn.free])
  unfold buildCSRFromBlockCost
  sep_step -- return 0

/-! ## Section 2: Pure Phase 1 mathematical bridges -/

lemma seenBPairsValid_nil (gn : ℕ) : SeenBPairsValid gn (List.replicate gn 0) [] :=
  ⟨List.length_replicate, List.nodup_nil, fun _ hp => by simp at hp,
   fun v hv => by rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; simp⟩

lemma usedStateValid_nil (c : ℕ) : UsedStateValid c (List.replicate c 0) [] :=
  ⟨List.length_replicate, List.nodup_nil, fun _ hi => by simp at hi,
   fun i hi => by rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]; simp⟩

lemma start_adjOf_eq (E : List (ℕ × ℕ)) {n : ℕ} (hE : ∀ p ∈ E, p.1 < n) :
    start (adjOf E) n = E.length := by
  have haux : ∀ k, start (adjOf E) k = (E.filter fun p => p.1 < k).length := fun k => by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [start_succ, ih]
      simp only [adjOf, List.length_map]
      have hpart : ∀ xs : List (ℕ × ℕ),
          (xs.filter fun p => p.1 < k).length + (xs.filter fun p => p.1 = k).length =
          (xs.filter fun p => p.1 < k + 1).length := fun xs => by
        induction xs with
        | nil => simp
        | cons x t iht =>
          simp only [List.filter_cons]
          by_cases h1 : x.1 < k
          · have h2 : ¬(x.1 = k) := by wr_omega
            have h3 : x.1 < k + 1 := by wr_omega
            simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3,
              ↓reduceIte, Bool.false_eq_true, List.length_cons]
            wr_omega
          · by_cases h2 : x.1 = k
            · have h3 : x.1 < k + 1 := by wr_omega
              simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3,
                ↓reduceIte, Bool.false_eq_true, List.length_cons]
              wr_omega
            · have h3 : ¬(x.1 < k + 1) := by wr_omega
              simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
                Bool.false_eq_true, ↓reduceIte]
              wr_omega
      exact hpart E
  rw [haux n]
  have hfilt : (E.filter fun p => p.1 < n) = E :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true (hE p hp)
  rw [hfilt]

lemma length_adjOf_le (E : List (ℕ × ℕ)) (i : ℕ) : (adjOf E i).length ≤ E.length := by
  simp only [adjOf, List.length_map]
  exact List.length_filter_le _ _

/-- Pure post-condition of Phase 1 (`liftWitnessPhase1Prog`). -/
def LiftPhase1Post (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (gBrOf : List ℕ) (trFn jnFn : ℕ → List ℕ) (usedList : List ℕ)
    (seenV : List ℕ) (bPairs ePairs : List (ℕ × ℕ)) (lJoin : List ℕ) : Prop :=
  ScannedWitnessData gl X_J R_J W_J gBrOf trFn jnFn ∧
  usedList.Nodup ∧ (∀ i ∈ usedList, i < gl.c) ∧
  (∀ fi : Fin gl.c, fi.1 ∉ usedList → gl.CG.PieceUnused W_J R_J fi) ∧
  SeenBPairsValid gl.G.n seenV bPairs ∧
  (∀ p ∈ bPairs, ∃ u < R_J.graph.n, ∃ v ∈ W_J.branches.getD u [], v < gl.uList.length ∧ p = (u, gl.uList.getD v 0)) ∧
  (∀ u < R_J.graph.n, ∀ v ∈ W_J.branches.getD u [], v < gl.uList.length → gl.uList.getD v 0 ∈ bPairs.map Prod.snd) ∧
  ePairs.length ≤ (encLists W_J.branchTrees).length ∧
  (∀ p, p ∈ ePairs ↔ ∃ u < R_J.graph.n, ∃ eid ∈ W_J.branchTrees.getD u [], gl.CG.eSup eid = 0 ∧ p = (u, gl.CG.eOrigId eid)) ∧
  lJoin.length = R_J.graph.m ∧
  (∀ j < R_J.graph.m, gl.CG.eSup (W_J.joinEdges.getD j 0) = 0 → lJoin.getD j 0 = gl.CG.eOrigId (W_J.joinEdges.getD j 0)) ∧
  start trFn gl.c ≤ (encLists W_J.branchTrees).length ∧
  start jnFn gl.c ≤ R_J.graph.m ∧
  (∀ i, (trFn i).length ≤ (encLists W_J.branchTrees).length ∧ (jnFn i).length ≤ R_J.graph.m)

private lemma phase1_scanned_valid {gl : GlueLayout} {X_J : List ℕ} {R_J : ConcreteRow} {W_J : RowWitness}
    (hWJ : W_J.IsValid gl.CG.J X_J R_J)
    {lJoinInit : List ℕ} (hljInit : lJoinInit.length = W_J.joinEdges.length) :
    let resV := scanAllVertsFold gl.uList.length gl.uList gl.vOwner W_J.branches W_J.branches.length
      (List.replicate gl.CG.J.n R_J.graph.n, List.replicate gl.G.n 0, List.replicate gl.c 0, [], [])
    let resT := scanAllTreesFold gl.eSup gl.eOrig W_J.branchTrees W_J.branchTrees.length
      (resV.2.2.1, resV.2.2.2.1, [], [])
    let resJ := scanJoinsFold gl.eSup gl.eOrig W_J.joinEdges W_J.joinEdges.length
      (resT.1, resT.2.1, lJoinInit, [])
    resJ.1.length = gl.c ∧
    (∀ p ∈ resT.2.2.2, p.1 < gl.c) ∧
    (∀ p ∈ resJ.2.2.2, p.1 < gl.c) ∧
    resT.2.2.2.length ≤ (encLists W_J.branchTrees).length ∧
    resJ.2.2.2.length ≤ R_J.graph.m ∧
    LiftPhase1Post gl X_J R_J W_J resV.1 (adjOf resT.2.2.2) (adjOf resJ.2.2.2)
      resJ.2.1 resV.2.1 resV.2.2.2.2 resT.2.2.1 resJ.2.2.1 := by
  intro resV resT resJ
  have hbr_len : W_J.branches.length = R_J.graph.n := hWJ.1
  have htr_len : W_J.branchTrees.length = R_J.graph.n := hWJ.2.1
  have hje_len : W_J.joinEdges.length = R_J.graph.m := hWJ.2.2.1
  have hvOwn : ∀ v < gl.CG.J.n, gl.uList.length ≤ v → 0 < gl.vOwner.getD v 0 ∧ gl.vOwner.getD v 0 - 1 < gl.c := by
    intro v hv hge
    rw [gl.vOwner_eq v hv]
    obtain ⟨hi, heq, _⟩ := gl.CG.vOwner_priv v hv hge
    wr_omega
  have hbr_lt : ∀ u < W_J.branches.length, ∀ v ∈ W_J.branches.getD u [], v < gl.CG.J.n := fun u hu v hv =>
    (hWJ.2.2.2.1 u (by wr_omega)).2.1 v (List.mem_toFinset.mpr hv)
  have hbr_disj : ∀ u₁ < W_J.branches.length, ∀ u₂ < W_J.branches.length, u₁ ≠ u₂ →
      Disjoint (W_J.branches.getD u₁ []).toFinset (W_J.branches.getD u₂ []).toFinset :=
    fun u₁ hu₁ u₂ hu₂ hne => hWJ.2.2.2.2.1 u₁ (by wr_omega) u₂ (by wr_omega) hne
  have htr_lt : ∀ u < W_J.branchTrees.length, ∀ eid ∈ W_J.branchTrees.getD u [], eid < gl.CG.J.m :=
    fun u hu eid heid => ((hWJ.2.2.2.1 u (by wr_omega)).2.2.2.2.1 eid heid).1
  have hje_lt : ∀ eid ∈ W_J.joinEdges, eid < gl.CG.J.m := fun eid heid => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heid
    have h1 := (hWJ.2.2.2.2.2 ⟨j, by wr_omega⟩).1
    rwa [List.getD_eq_getElem _ _ hj] at h1
  have hsLt : ∀ eid < gl.CG.J.m, gl.eSup.getD eid 0 ≠ 0 → gl.eSup.getD eid 0 - 1 < gl.c := by
    intro eid heid hne
    rw [gl.eSup_eq eid heid] at hne ⊢
    exact (gl.CG.eSup_piece eid heid hne).1
  obtain ⟨hv1, hv2, hv3, hv4, hv5, _, hv7, hv8, hv9⟩ :=
    scanAllVertsFold_preserves (uList := gl.uList) (vOwner := gl.vOwner) (branches := W_J.branches)
      rfl gl.CG.hu_lt gl.vOwner_len hvOwn hbr_lt hbr_disj List.length_replicate
      (seenBPairsValid_nil gl.G.n) (usedStateValid_nil gl.c) W_J.branches.length le_rfl
  obtain ⟨ht1, ht2, ht3, ht4⟩ :=
    scanAllTreesFold_preserves (eSup := gl.eSup) (eOrig := gl.eOrig) (trees := W_J.branchTrees)
      (ePairs := []) (trPairs := []) gl.eSup_len hsLt htr_lt hv3 W_J.branchTrees.length le_rfl
  obtain ⟨hj1, hj2, hj3, hj4, hj5⟩ :=
    scanJoinsFold_preserves (eSup := gl.eSup) (eOrig := gl.eOrig) (je := W_J.joinEdges)
      (jnPairs := []) gl.eSup_len hsLt hje_lt hljInit ht1 W_J.joinEdges.length le_rfl
  have htrP_lt : ∀ p ∈ resT.2.2.2, p.1 < gl.c := by
    intro p hp; rw [ht3, List.nil_append] at hp
    obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hp
    obtain ⟨eid, heid, rfl⟩ := List.mem_map.mp hmu
    obtain ⟨heid_m, hne⟩ := List.mem_filter.mp heid
    exact hsLt eid (htr_lt u (List.mem_range.mp hu) eid heid_m) (bne_iff_ne.mp hne)
  have hjnP_lt : ∀ p ∈ resJ.2.2.2, p.1 < gl.c := by
    intro p hp; rw [hj4, List.nil_append] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hj_r, hne⟩ := List.mem_filter.mp hj
    have hj_lt : j < W_J.joinEdges.length := List.mem_range.mp hj_r
    have heid_lt : W_J.joinEdges.getD j 0 < gl.CG.J.m := by
      rw [List.getD_eq_getElem _ _ hj_lt]; exact hje_lt _ (List.getElem_mem hj_lt)
    exact hsLt _ heid_lt (bne_iff_ne.mp hne)
  have htr_sum_le : ((List.range W_J.branchTrees.length).map fun u => (W_J.branchTrees.getD u []).length).sum ≤
      (encLists W_J.branchTrees).length := by
    have hmap : ((List.range W_J.branchTrees.length).map fun u => (W_J.branchTrees.getD u []).length) =
        W_J.branchTrees.map List.length := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    rw [hmap]
    have := encLists_sum_len_le W_J.branchTrees W_J.branchTrees.length
    rwa [List.take_length] at this
  have hfilt_flatMap_le : ∀ (P : ℕ → Bool) (f : ℕ → ℕ → ℕ × ℕ),
      ((List.range W_J.branchTrees.length).flatMap fun u =>
        ((W_J.branchTrees.getD u []).filter P).map (f u)).length ≤ (encLists W_J.branchTrees).length := by
    intro P f
    rw [List.length_flatMap]
    refine le_trans ?_ htr_sum_le
    have hle : ∀ xs : List ℕ, (xs.map fun u => (((W_J.branchTrees.getD u []).filter P).map (f u)).length).sum ≤
        (xs.map fun u => (W_J.branchTrees.getD u []).length).sum := fun xs => by
      induction xs with
      | nil => simp
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.length_map]
        exact Nat.add_le_add (List.length_filter_le P _) ih
    exact hle _
  have heP_len : resT.2.2.1.length ≤ (encLists W_J.branchTrees).length := by
    rw [ht2, List.nil_append]; exact hfilt_flatMap_le _ _
  have htrP_len : resT.2.2.2.length ≤ (encLists W_J.branchTrees).length := by
    rw [ht3, List.nil_append]; exact hfilt_flatMap_le _ _
  have hjnP_len : resJ.2.2.2.length ≤ R_J.graph.m := by
    rw [hj4, List.nil_append, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp [hje_len])
  have hSc : ScannedWitnessData gl X_J R_J W_J resV.1 (adjOf resT.2.2.2) (adjOf resJ.2.2.2) := by
    refine ⟨hv1, fun u hu v hv => hv4 u (by wr_omega) v hv, fun v hv hout => ?_, fun fi eid => ?_, fun fi j => ?_, fun fi => ?_⟩
    · rw [hv5 v hv (fun u hu => hout u (by wr_omega)), List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    · simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hmem, ha⟩, hb⟩
        dsimp only at ha hb
        rw [ht3, List.nil_append] at hmem
        obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hmem
        obtain ⟨e, he, hEq⟩ := List.mem_map.mp hmu
        obtain ⟨he_in, hne⟩ := List.mem_filter.mp he
        have heq1 : gl.eSup.getD e 0 - 1 = fi.1 := (Prod.mk.inj hEq).1.trans ha
        have heq2 : e = eid := (Prod.mk.inj hEq).2.trans hb
        rw [heq2] at he_in heq1 hne
        have he_lt := htr_lt u (List.mem_range.mp hu) eid he_in
        rw [gl.eSup_eq eid he_lt] at heq1 hne
        have hnz := bne_iff_ne.mp hne
        exact ⟨u, by have := List.mem_range.mp hu; wr_omega, he_in, by wr_omega⟩
      · rintro ⟨u, hu, heid_in, hsup⟩
        have he_lt := htr_lt u (by wr_omega) eid heid_in
        refine ⟨(fi.1, eid), ⟨?_, rfl⟩, rfl⟩
        rw [ht3, List.nil_append]
        refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr (by wr_omega),
          List.mem_map.mpr ⟨eid, List.mem_filter.mpr ⟨heid_in, ?_⟩, ?_⟩⟩
        · rw [gl.eSup_eq eid he_lt, hsup]; simp
        · rw [gl.eSup_eq eid he_lt, hsup]; simp
    · simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hmem, ha⟩, hb⟩
        dsimp only at ha hb
        rw [hj4, List.nil_append] at hmem
        obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hmem
        obtain ⟨hk_r, hne⟩ := List.mem_filter.mp hk
        have heq1 : gl.eSup.getD (W_J.joinEdges.getD k 0) 0 - 1 = fi.1 := (Prod.mk.inj hEq).1.trans ha
        have heq2 : k = j := (Prod.mk.inj hEq).2.trans hb
        rw [heq2] at hk_r heq1 hne
        have hj_lt : j < W_J.joinEdges.length := List.mem_range.mp hk_r
        have he_lt : W_J.joinEdges.getD j 0 < gl.CG.J.m := by
          rw [List.getD_eq_getElem _ _ hj_lt]; exact hje_lt _ (List.getElem_mem hj_lt)
        rw [gl.eSup_eq _ he_lt] at heq1 hne
        have hnz := bne_iff_ne.mp hne
        exact ⟨by wr_omega, by wr_omega⟩
      · rintro ⟨hj_lt, hsup⟩
        have he_lt : W_J.joinEdges.getD j 0 < gl.CG.J.m := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hje_lt _ (List.getElem_mem (by wr_omega))
        refine ⟨(fi.1, j), ⟨?_, rfl⟩, rfl⟩
        rw [hj4, List.nil_append]
        refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by wr_omega), ?_⟩, ?_⟩
        · rw [gl.eSup_eq _ he_lt, hsup]; simp
        · rw [gl.eSup_eq _ he_lt, hsup]; simp
    · rw [adjOf, hj4, List.nil_append, List.filter_map, List.map_map]
      have hcomp : (Prod.snd ∘ fun j => (gl.eSup.getD (W_J.joinEdges.getD j 0) 0 - 1, j)) = id := rfl
      rw [hcomp, List.map_id]
      exact (List.nodup_range.filter _).filter _
  have hUnused : ∀ fi : Fin gl.c, fi.1 ∉ resJ.2.1 → gl.CG.PieceUnused W_J R_J fi := by
    intro fi hnot
    refine ⟨?_, ?_, ?_⟩
    · intro w hw_ge hw_lt u hu hmem
      have hv_in : gl.CG.repEmb fi w ∈ W_J.branches.getD u [] := List.mem_toFinset.mp hmem
      have hv_lt : gl.CG.repEmb fi w < gl.CG.J.n := gl.CG.repEmb_lt fi w hw_lt
      have hv_ge : gl.uList.length ≤ gl.CG.repEmb fi w := gl.CG.repEmb_priv fi w hw_lt hw_ge
      obtain ⟨hi', heq', hloc_ge, hloc_lt, hemb⟩ := gl.CG.vOwner_priv _ hv_lt hv_ge
      have hfi_eq : (⟨gl.CG.vOwner (gl.CG.repEmb fi w) - 1, hi'⟩ : Fin gl.c) = fi := by
        by_contra hne
        exact gl.CG.repEmb_priv_disj _ fi hne _ hloc_lt hloc_ge w hw_lt hw_ge hemb
      have hown : fi.1 = gl.vOwner.getD (gl.CG.repEmb fi w) 0 - 1 := by
        rw [gl.vOwner_eq _ hv_lt]; exact (congrArg Fin.val hfi_eq).symm
      have hin1 : fi.1 ∈ resV.2.2.2.1 := (hv9 fi.1).mpr (Or.inr ⟨u, by wr_omega, _, hv_in, hv_ge, hown⟩)
      have hin2 : fi.1 ∈ resT.2.1 := (ht4 fi.1).mpr (Or.inl hin1)
      exact hnot ((hj5 fi.1).mpr (Or.inl hin2))
    · intro u hu eid heid hsup
      have he_lt := htr_lt u (by wr_omega) eid heid
      have hin2 : fi.1 ∈ resT.2.1 := (ht4 fi.1).mpr (Or.inr ⟨u, by wr_omega, eid, heid,
        by rw [gl.eSup_eq eid he_lt, hsup]; wr_omega, by rw [gl.eSup_eq eid he_lt, hsup]; wr_omega⟩)
      exact hnot ((hj5 fi.1).mpr (Or.inl hin2))
    · intro j hsup
      have he_lt : W_J.joinEdges.getD j.1 0 < gl.CG.J.m := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hje_lt _ (List.getElem_mem (by wr_omega))
      exact hnot ((hj5 fi.1).mpr (Or.inr ⟨j.1, by wr_omega,
        by rw [gl.eSup_eq _ he_lt, hsup]; wr_omega, by rw [gl.eSup_eq _ he_lt, hsup]; wr_omega⟩))
  refine ⟨hj1.1, htrP_lt, hjnP_lt, htrP_len, hjnP_len, hSc, hj1.2.1, hj1.2.2.1, hUnused, hv2, ?_, ?_,
    heP_len, ?_, by rw [hj2, hje_len], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hv7 p hp with h0 | ⟨u, hu, v, hv, hvu, rfl⟩
    · simp at h0
    · exact ⟨u, by wr_omega, v, hv, hvu, rfl⟩
  · intro u hu v hv hvu; exact hv8 u (by wr_omega) v hv hvu
  · intro p; rw [ht2, List.nil_append, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, hmu⟩
      obtain ⟨eid, heid, rfl⟩ := List.mem_map.mp hmu
      obtain ⟨heid_in, h0⟩ := List.mem_filter.mp heid
      have he_lt := htr_lt u (List.mem_range.mp hu) eid heid_in
      have hsup0 : gl.CG.eSup eid = 0 := by have := beq_iff_eq.mp h0; rwa [gl.eSup_eq eid he_lt] at this
      exact ⟨u, by have := List.mem_range.mp hu; wr_omega, eid, heid_in, hsup0, by rw [gl.eOrig_eq eid he_lt hsup0]⟩
    · rintro ⟨u, hu, eid, heid_in, hsup0, rfl⟩
      have he_lt := htr_lt u (by wr_omega) eid heid_in
      refine ⟨u, List.mem_range.mpr (by wr_omega), List.mem_map.mpr ⟨eid, List.mem_filter.mpr ⟨heid_in, ?_⟩, ?_⟩⟩
      · rw [gl.eSup_eq eid he_lt, hsup0]; rfl
      · rw [gl.eOrig_eq eid he_lt hsup0]
  · intro j hj hsup0
    have he_lt : W_J.joinEdges.getD j 0 < gl.CG.J.m := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hje_lt _ (List.getElem_mem (by wr_omega))
    have h0 : gl.eSup.getD (W_J.joinEdges.getD j 0) 0 = 0 := by rw [gl.eSup_eq _ he_lt, hsup0]
    rw [hj3 j (by wr_omega) h0, gl.eOrig_eq _ he_lt hsup0]
  · rw [start_adjOf_eq _ htrP_lt]; exact htrP_len
  · rw [start_adjOf_eq _ hjnP_lt]; exact hjnP_len
  · intro i; exact ⟨le_trans (length_adjOf_le _ i) htrP_len, le_trans (length_adjOf_le _ i) hjnP_len⟩

/-! ## Section 3: `liftPhase1InitProg` (zero/fill arrays & counters) -/

wram_def liftPhase1InitProg (fillP : ℕ)
    (rN_J, jN, gN, c, gBrOfPtr, seenVPtr, usedMarkPtr, cntCell, bLenCell, eLenCell, trLenCell, jnLenCell) {
  x := fillP(gBrOfPtr, jN, rN_J)
  x := fillP(seenVPtr, gN, 0)
  x := fillP(usedMarkPtr, c, 0)
  mem[cntCell] := 0
  mem[bLenCell] := 0
  mem[eLenCell] := 0
  mem[trLenCell] := 0
  mem[jnLenCell] := 0
  return 0
}

def liftPhase1InitSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (rN_J, jN, gN, c) args =>
    ⨆ (gBrOfPtr : ℕ) (seenVPtr : ℕ) (usedMarkPtr : ℕ)
      (cntCell : ℕ) (bLenCell : ℕ) (eLenCell : ℕ) (trLenCell : ℕ) (jnLenCell : ℕ),
    ⌜args = [rN_J, jN, gN, c, gBrOfPtr, seenVPtr, usedMarkPtr,
        cntCell, bLenCell, eLenCell, trLenCell, jnLenCell] ∧
      1 < 2 ^ w ∧ rN_J < 2 ^ w ∧ jN < 2 ^ w ∧ gN < 2 ^ w ∧ c < 2 ^ w ∧
      gBrOfPtr + jN < 2 ^ w ∧ seenVPtr + gN < 2 ^ w ∧ usedMarkPtr + c < 2 ^ w ∧
      cntCell + 1 < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
      trLenCell + 1 < 2 ^ w ∧ jnLenCell + 1 < 2 ^ w⌝ *
    Assn.block gBrOfPtr jN *
    Assn.block seenVPtr gN *
    Assn.block usedMarkPtr c *
    Assn.block cntCell 1 *
    Assn.block bLenCell 1 *
    Assn.block eLenCell 1 *
    Assn.block trLenCell 1 *
    Assn.block jnLenCell 1
  post := fun (rN_J, jN, gN, c) args res =>
    ⨆ (gBrOfPtr : ℕ) (seenVPtr : ℕ) (usedMarkPtr : ℕ)
      (cntCell : ℕ) (bLenCell : ℕ) (eLenCell : ℕ) (trLenCell : ℕ) (jnLenCell : ℕ),
    ⌜args = [rN_J, jN, gN, c, gBrOfPtr, seenVPtr, usedMarkPtr,
        cntCell, bLenCell, eLenCell, trLenCell, jnLenCell] ∧ res = 0⌝ *
    Assn.list gBrOfPtr (List.replicate jN rN_J) *
    Assn.list seenVPtr (List.replicate gN 0) *
    Assn.list usedMarkPtr (List.replicate c 0) *
    (cntCell ↦ 0) * (bLenCell ↦ 0) * (eLenCell ↦ 0) * (trLenCell ↦ 0) * (jnLenCell ↦ 0)

def liftPhase1InitCost (jN gN c : ℕ) : ℕ :=
  14 * jN + 14 * gN + 14 * c + 80

theorem liftPhase1Init_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (liftPhase1InitProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((liftPhase1InitSpec w).withCost fun x _ => liftPhase1InitCost x.2.1 x.2.2.1 x.2.2.2) := by
  sep_enter ⟨rN_J, jN, gN, c⟩ with hw1 hrW hjW hgW hcW hgBW hsW humW hc1 hb1 he1 ht1 hjn1
  refine se_unpack_block (pre := [])
    (post := [Assn.block seenVPtr gN, Assn.block usedMarkPtr c, Assn.block cntCell 1,
      Assn.block bLenCell 1, Assn.block eLenCell 1, Assn.block trLenCell 1, Assn.block jnLenCell 1])
    fun l1 hl1 => ?_
  simp only [List.nil_append]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1])
    (post := [Assn.block usedMarkPtr c, Assn.block cntCell 1,
      Assn.block bLenCell 1, Assn.block eLenCell 1, Assn.block trLenCell 1, Assn.block jnLenCell 1])
    fun l2 hl2 => ?_
  simp only [List.cons_append, List.nil_append]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1, Assn.list seenVPtr l2])
    (post := [Assn.block cntCell 1, Assn.block bLenCell 1, Assn.block eLenCell 1,
      Assn.block trLenCell 1, Assn.block jnLenCell 1])
    fun l3 hl3 => ?_
  simp only [List.cons_append, List.nil_append]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1, Assn.list seenVPtr l2, Assn.list usedMarkPtr l3])
    (post := [Assn.block bLenCell 1, Assn.block eLenCell 1, Assn.block trLenCell 1, Assn.block jnLenCell 1])
    fun c1 hc1 => ?_
  rcases c1 with _ | ⟨v1, _ | _⟩ <;> simp at hc1
  simp only [List.cons_append, List.nil_append, Assn.list_singleton]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1, Assn.list seenVPtr l2, Assn.list usedMarkPtr l3, cntCell ↦ v1])
    (post := [Assn.block eLenCell 1, Assn.block trLenCell 1, Assn.block jnLenCell 1])
    fun c2 hc2 => ?_
  rcases c2 with _ | ⟨v2, _ | _⟩ <;> simp at hc2
  simp only [List.cons_append, List.nil_append, Assn.list_singleton]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1, Assn.list seenVPtr l2, Assn.list usedMarkPtr l3,
      cntCell ↦ v1, bLenCell ↦ v2])
    (post := [Assn.block trLenCell 1, Assn.block jnLenCell 1])
    fun c3 hc3 => ?_
  rcases c3 with _ | ⟨v3, _ | _⟩ <;> simp at hc3
  simp only [List.cons_append, List.nil_append, Assn.list_singleton]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1, Assn.list seenVPtr l2, Assn.list usedMarkPtr l3,
      cntCell ↦ v1, bLenCell ↦ v2, eLenCell ↦ v3])
    (post := [Assn.block jnLenCell 1])
    fun c4 hc4 => ?_
  rcases c4 with _ | ⟨v4, _ | _⟩ <;> simp at hc4
  simp only [List.cons_append, List.nil_append, Assn.list_singleton]
  refine se_unpack_block (pre := [Assn.list gBrOfPtr l1, Assn.list seenVPtr l2, Assn.list usedMarkPtr l3,
      cntCell ↦ v1, bLenCell ↦ v2, eLenCell ↦ v3, trLenCell ↦ v4])
    (post := [])
    fun c5 hc5 => ?_
  rcases c5 with _ | ⟨v5, _ | _⟩ <;> simp at hc5
  simp only [List.cons_append, List.nil_append, Assn.list_singleton]
  sep_step from (l1, rN_J)
  sep_step from (l2, 0)
  sep_step from (l3, 0)
  rw [hl1, hl2, hl3]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  unfold liftPhase1InitCost
  sep_step

/-! ## Section 4: `liftPhase1ScanProg` and `liftWitnessPhase1Prog` -/

wram_def liftPhase1ScanProg (initP scanVP scanTP scanJP : ℕ)
    (wJPtr, rN_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
     gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
     bPairsPtr, bLenCell, ePairsPtr, eLenCell,
     trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr) {
  x := initP(rN_J, jN, gN, c, gBrOfPtr, seenVPtr, usedMarkPtr,
    cntCell, bLenCell, eLenCell, trLenCell, jnLenCell)
  tAllPtr := scanVP(wJPtr, uN, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
    usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell)
  jPtr := scanTP(tAllPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
    ePairsPtr, eLenCell, trPairsPtr, trLenCell)
  x := scanJP(jPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
    lJoinPtr, jnPairsPtr, jnLenCell)
  return jPtr
}

def LiftPhase1ScanPre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (eCap trCap : ℕ)
    (wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr gBrOfPtr seenVPtr usedMarkPtr usedListPtr cntCell
     bPairsPtr bLenCell ePairsPtr eLenCell trPairsPtr trLenCell jnPairsPtr jnLenCell lJoinPtr : ℕ) : Prop :=
  R_J.IsValid X_J.length ∧ W_J.IsValid gl.CG.J X_J R_J ∧
  (encLists W_J.branchTrees).length ≤ eCap ∧
  (encLists W_J.branchTrees).length ≤ trCap ∧
  wJPtr + W_J.encode.length < 2 ^ w ∧
  uPtr + gl.uList.length < 2 ^ w ∧
  vOwnerPtr + gl.CG.J.n < 2 ^ w ∧
  eSupPtr + gl.CG.J.m < 2 ^ w ∧ eOrigPtr + gl.CG.J.m < 2 ^ w ∧
  gBrOfPtr + gl.CG.J.n < 2 ^ w ∧ seenVPtr + gl.G.n < 2 ^ w ∧
  usedMarkPtr + gl.c < 2 ^ w ∧ usedListPtr + gl.c < 2 ^ w ∧ cntCell + 1 < 2 ^ w ∧
  bPairsPtr + 2 * gl.G.n < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
  ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
  trPairsPtr + 2 * trCap < 2 ^ w ∧ trLenCell + 1 < 2 ^ w ∧
  jnPairsPtr + 2 * R_J.graph.m < 2 ^ w ∧ jnLenCell + 1 < 2 ^ w ∧
  lJoinPtr + R_J.graph.m < 2 ^ w ∧
  2 * gl.G.n + 2 < 2 ^ w ∧ 2 * eCap + 2 < 2 ^ w ∧ 2 * trCap + 2 < 2 ^ w ∧
  2 * R_J.graph.m + 2 < 2 ^ w ∧ gl.c + 2 < 2 ^ w ∧ gl.CG.J.n + 2 < 2 ^ w ∧
  gl.CG.J.m + 2 < 2 ^ w ∧ W_J.encode.length + 2 < 2 ^ w ∧ R_J.graph.n + 2 < 2 ^ w

def liftPhase1ScanSpec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, eCap, trCap) args =>
    ⨆ (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (gBrOfPtr : ℕ) (seenVPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ)
      (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (trPairsPtr : ℕ) (trLenCell : ℕ) (jnPairsPtr : ℕ) (jnLenCell : ℕ) (lJoinPtr : ℕ),
    ⌜args = [wJPtr, R_J.graph.n, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
        gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
        bPairsPtr, bLenCell, ePairsPtr, eLenCell,
        trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr] ∧
      LiftPhase1ScanPre w gl X_J R_J W_J eCap trCap
        wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr gBrOfPtr seenVPtr usedMarkPtr usedListPtr cntCell
        bPairsPtr bLenCell ePairsPtr eLenCell trPairsPtr trLenCell jnPairsPtr jnLenCell lJoinPtr⌝ *
    Assn.list wJPtr W_J.encode *
    Assn.list uPtr gl.uList *
    Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup *
    Assn.list eOrigPtr gl.eOrig *
    Assn.block gBrOfPtr gl.CG.J.n *
    Assn.block seenVPtr gl.G.n *
    Assn.block usedMarkPtr gl.c *
    Assn.block usedListPtr gl.c *
    Assn.block cntCell 1 *
    Assn.block bPairsPtr (2 * gl.G.n) *
    Assn.block bLenCell 1 *
    Assn.block ePairsPtr (2 * eCap) *
    Assn.block eLenCell 1 *
    Assn.block trPairsPtr (2 * trCap) *
    Assn.block trLenCell 1 *
    Assn.block jnPairsPtr (2 * R_J.graph.m) *
    Assn.block jnLenCell 1 *
    Assn.block lJoinPtr R_J.graph.m
  post := fun (gl, _X_J, R_J, W_J, eCap, trCap) args jPtr =>
    ⨆ (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (gBrOfPtr : ℕ) (seenVPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ)
      (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (trPairsPtr : ℕ) (trLenCell : ℕ) (jnPairsPtr : ℕ) (jnLenCell : ℕ) (lJoinPtr : ℕ)
      (lJoinInit : List ℕ),
    let resV := scanAllVertsFold gl.uList.length gl.uList gl.vOwner W_J.branches W_J.branches.length
      (List.replicate gl.CG.J.n R_J.graph.n, List.replicate gl.G.n 0, List.replicate gl.c 0, [], [])
    let resT := scanAllTreesFold gl.eSup gl.eOrig W_J.branchTrees W_J.branchTrees.length
      (resV.2.2.1, resV.2.2.2.1, [], [])
    let resJ := scanJoinsFold gl.eSup gl.eOrig W_J.joinEdges W_J.joinEdges.length
      (resT.1, resT.2.1, lJoinInit, [])
    ⌜args = [wJPtr, R_J.graph.n, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
        gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
        bPairsPtr, bLenCell, ePairsPtr, eLenCell,
        trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr] ∧
      jPtr = wJPtr + (encLists W_J.branches).length + (encLists W_J.branchTrees).length ∧
      lJoinInit.length = W_J.joinEdges.length⌝ *
    Assn.list wJPtr W_J.encode *
    Assn.list uPtr gl.uList *
    Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup *
    Assn.list eOrigPtr gl.eOrig *
    Assn.list gBrOfPtr resV.1 *
    Assn.list seenVPtr resV.2.1 *
    Assn.list usedMarkPtr resJ.1 *
    Assn.list usedListPtr resJ.2.1 *
    Assn.block (usedListPtr + resJ.2.1.length) (gl.c - resJ.2.1.length) *
    (cntCell ↦ resJ.2.1.length) *
    Assn.list bPairsPtr (edgeCells resV.2.2.2.2) *
    Assn.block (bPairsPtr + 2 * resV.2.2.2.2.length) (2 * gl.G.n - 2 * resV.2.2.2.2.length) *
    (bLenCell ↦ resV.2.2.2.2.length) *
    Assn.list ePairsPtr (edgeCells resT.2.2.1) *
    Assn.block (ePairsPtr + 2 * resT.2.2.1.length) (2 * eCap - 2 * resT.2.2.1.length) *
    (eLenCell ↦ resT.2.2.1.length) *
    Assn.list trPairsPtr (edgeCells resT.2.2.2) *
    Assn.block (trPairsPtr + 2 * resT.2.2.2.length) (2 * trCap - 2 * resT.2.2.2.length) *
    (trLenCell ↦ resT.2.2.2.length) *
    Assn.list jnPairsPtr (edgeCells resJ.2.2.2) *
    Assn.block (jnPairsPtr + 2 * resJ.2.2.2.length) (2 * R_J.graph.m - 2 * resJ.2.2.2.length) *
    (jnLenCell ↦ resJ.2.2.2.length) *
    Assn.list lJoinPtr resJ.2.2.1

def liftPhase1ScanCost (gl : GlueLayout) (W_J : RowWitness) : ℕ :=
  liftPhase1InitCost gl.CG.J.n gl.G.n gl.c +
  scanAllBranchVertsCost W_J.branches + scanAllBranchTreesCost W_J.branchTrees +
  scanJoinEdgesCost W_J.joinEdges.length + 100

theorem liftPhase1Scan_meets {w : ℕ} {prog : Program} {f initP scanVP scanTP scanJP : ℕ}
    (hp : prog.procs[f]? = some (liftPhase1ScanProg initP scanVP scanTP scanJP))
    (hinit : Meets w prog initP ((liftPhase1InitSpec w).withCost fun x _ => liftPhase1InitCost x.2.1 x.2.2.1 x.2.2.2))
    (hscanV : Meets w prog scanVP ((scanAllBranchVertsSpec w).withCost fun x _ => scanAllBranchVertsCost x.2.2.2.2.2.1))
    (hscanT : Meets w prog scanTP ((scanAllBranchTreesSpec w).withCost fun x _ => scanAllBranchTreesCost x.2.2.2.2.2.2.1))
    (hscanJ : Meets w prog scanJP ((scanJoinEdgesSpec w).withCost fun x _ => scanJoinEdgesCost x.2.2.2.2.1.length)) :
    Meets w prog f ((liftPhase1ScanSpec w).withCost fun x _ => liftPhase1ScanCost x.1 x.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, eCap, trCap⟩ with hpre
  rcases hpre with ⟨hRJ, hWJ, heCap, htrCap, hwJW, huW, hvoW, hesW, heoW, hgW, hsW, humW, hulW, hcW,
    hbpW, hblW, hepW, helW, htpW, htlW, hjpW, hjlW, hljW, h2gW, h2eW, h2tW, h2mW, hc2W, hjN2W, hjM2W,
    hwJ2W, hrN2W⟩
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hbr_len : W_J.branches.length = R_J.graph.n := hWJ.1
  have htr_len : W_J.branchTrees.length = R_J.graph.n := hWJ.2.1
  have hje_len : W_J.joinEdges.length = R_J.graph.m := hWJ.2.2.1
  have hwJ_enc_len : W_J.encode.length =
      (encLists W_J.branches).length + (encLists W_J.branchTrees).length + (encList W_J.joinEdges).length := by
    simp [RowWitness.encode]; wr_omega
  sep_step from (R_J.graph.n, gl.CG.J.n, gl.G.n, gl.c) -- initP
  have hwJ_split : Assn.list wJPtr W_J.encode =
      Assn.list wJPtr (encLists W_J.branches) *
      Assn.list (wJPtr + (encLists W_J.branches).length) (encLists W_J.branchTrees) *
      Assn.list (wJPtr + (encLists W_J.branches).length + (encLists W_J.branchTrees).length) (encList W_J.joinEdges) := by
    unfold RowWitness.encode
    rw [Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
  sep_apply hwJ_split
  sep_apply (show Assn.block usedListPtr gl.c =
      Assn.list usedListPtr ([] : List ℕ) * Assn.block (usedListPtr + ([] : List ℕ).length) (gl.c - ([] : List ℕ).length) by
    simp [Assn.list_nil])
  sep_apply (show Assn.block bPairsPtr (2 * gl.G.n) =
      Assn.list bPairsPtr (edgeCells []) * Assn.block (bPairsPtr + 2 * ([] : List (ℕ × ℕ)).length) (2 * gl.G.n - 2 * ([] : List (ℕ × ℕ)).length) by
    simp [edgeCells, Assn.list_nil])
  sep_apply (show Assn.block ePairsPtr (2 * eCap) =
      Assn.list ePairsPtr (edgeCells []) * Assn.block (ePairsPtr + 2 * ([] : List (ℕ × ℕ)).length) (2 * eCap - 2 * ([] : List (ℕ × ℕ)).length) by
    simp [edgeCells, Assn.list_nil])
  sep_apply (show Assn.block trPairsPtr (2 * trCap) =
      Assn.list trPairsPtr (edgeCells []) * Assn.block (trPairsPtr + 2 * ([] : List (ℕ × ℕ)).length) (2 * trCap - 2 * ([] : List (ℕ × ℕ)).length) by
    simp [edgeCells, Assn.list_nil])
  sep_apply (show (cntCell ↦ 0) = (cntCell ↦ ([] : List ℕ).length) from rfl)
  sep_apply (show (bLenCell ↦ 0) = (bLenCell ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  sep_apply (show (eLenCell ↦ 0) = (eLenCell ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  sep_apply (show (trLenCell ↦ 0) = (trLenCell ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  have hvOwn : ∀ v < gl.CG.J.n, gl.uList.length ≤ v → 0 < gl.vOwner.getD v 0 ∧ gl.vOwner.getD v 0 - 1 < gl.c := by
    intro v hv hge; rw [gl.vOwner_eq v hv]; obtain ⟨hi, heq, _⟩ := gl.CG.vOwner_priv v hv hge; wr_omega
  have hbr_lt : ∀ u < W_J.branches.length, ∀ v ∈ W_J.branches.getD u [], v < gl.CG.J.n :=
    fun u hu v hv => (hWJ.2.2.2.1 u (by wr_omega)).2.1 v (List.mem_toFinset.mpr hv)
  have hbr_disj : ∀ u₁ < W_J.branches.length, ∀ u₂ < W_J.branches.length, u₁ ≠ u₂ →
      Disjoint (W_J.branches.getD u₁ []).toFinset (W_J.branches.getD u₂ []).toFinset :=
    fun u₁ hu₁ u₂ hu₂ hne => hWJ.2.2.2.2.1 u₁ (by wr_omega) u₂ (by wr_omega) hne
  have hseen0 := seenBPairsValid_nil gl.G.n
  have hused0 := usedStateValid_nil gl.c
  have hhu_lt := gl.CG.hu_lt
  have hvo_len := gl.vOwner_len
  sep_step from (gl.G.n, gl.CG.J.n, gl.c, gl.uList, gl.vOwner, W_J.branches,
                 List.replicate gl.CG.J.n R_J.graph.n, List.replicate gl.G.n 0, List.replicate gl.c 0, [], []) -- scanVP
  wr_set resV := scanAllVertsFold gl.uList.length gl.uList gl.vOwner W_J.branches W_J.branches.length
    (List.replicate gl.CG.J.n R_J.graph.n, List.replicate gl.G.n 0, List.replicate gl.c 0, [], [])
  have hresV_used : UsedStateValid gl.c resV.2.2.1 resV.2.2.2.1 :=
    (scanAllVertsFold_preserves rfl hhu_lt hvo_len hvOwn hbr_lt hbr_disj List.length_replicate hseen0 hused0
      W_J.branches.length le_rfl).2.2.1
  have hsLt : ∀ eid < gl.CG.J.m, gl.eSup.getD eid 0 ≠ 0 → gl.eSup.getD eid 0 - 1 < gl.c := by
    intro eid heid hne; rw [gl.eSup_eq eid heid] at hne ⊢; exact (gl.CG.eSup_piece eid heid hne).1
  have htr_lt : ∀ u < W_J.branchTrees.length, ∀ eid ∈ W_J.branchTrees.getD u [], eid < gl.CG.J.m :=
    fun u hu eid heid => ((hWJ.2.2.2.1 u (by wr_omega)).2.2.2.2.1 eid heid).1
  have hes_len := gl.eSup_len
  have heo_len := gl.eOrig_len
  sep_step from (gl.c, gl.CG.J.m, eCap, trCap, gl.eSup, gl.eOrig, W_J.branchTrees,
                 resV.2.2.1, resV.2.2.2.1, [], []) -- scanTP
  wr_set resT := scanAllTreesFold gl.eSup gl.eOrig W_J.branchTrees W_J.branchTrees.length
    (resV.2.2.1, resV.2.2.2.1, [], [])
  have hresT_used : UsedStateValid gl.c resT.1 resT.2.1 :=
    (scanAllTreesFold_preserves hes_len hsLt htr_lt hresV_used W_J.branchTrees.length le_rfl).1
  have hje_lt : ∀ eid ∈ W_J.joinEdges, eid < gl.CG.J.m := fun eid heid => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heid
    have h1 := (hWJ.2.2.2.2.2 ⟨j, by wr_omega⟩).1; rwa [List.getD_eq_getElem _ _ hj] at h1
  sep_apply (show Assn.block lJoinPtr R_J.graph.m = Assn.block lJoinPtr W_J.joinEdges.length by rw [hje_len])
  sep_apply (show Assn.block jnPairsPtr (2 * R_J.graph.m) = Assn.block jnPairsPtr (2 * W_J.joinEdges.length) by rw [hje_len])
  sep_step from (gl.c, gl.CG.J.m, gl.eSup, gl.eOrig, W_J.joinEdges, resT.1, resT.2.1) -- scanJP
  wr_set resJ := scanJoinsFold gl.eSup gl.eOrig W_J.joinEdges W_J.joinEdges.length (resT.1, resT.2.1, lJoin0, [])
  sep_apply (show Assn.block (jnPairsPtr + 2 * resJ.2.2.2.length) (2 * W_J.joinEdges.length - 2 * resJ.2.2.2.length) =
      Assn.block (jnPairsPtr + 2 * resJ.2.2.2.length) (2 * R_J.graph.m - 2 * resJ.2.2.2.length) by rw [hje_len])
  sep_apply hwJ_split.symm
  unfold liftPhase1ScanCost
  sep_step -- return jPtr

wram_def liftWitnessPhase1Prog (scanP buildCSRP : ℕ)
    (wJPtr, rN_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
     gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
     bPairsPtr, bLenCell, ePairsPtr, eLenCell,
     trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr,
     trOffPtr, jnOffPtr) {
  jPtr := scanP(wJPtr, rN_J, jN, gN, c, uN, uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
    gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
    bPairsPtr, bLenCell, ePairsPtr, eLenCell,
    trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr)
  trLen := mem[trLenCell]
  jnLen := mem[jnLenCell]
  x := buildCSRP(trPairsPtr, c, trLen, trOffPtr)
  x := buildCSRP(jnPairsPtr, c, jnLen, jnOffPtr)
  return jPtr
}

def LiftPhase1Pre (w : ℕ) (gl : GlueLayout) (X_J : List ℕ) (R_J : ConcreteRow) (W_J : RowWitness)
    (eCap trCap : ℕ)
    (wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr gBrOfPtr seenVPtr usedMarkPtr usedListPtr cntCell
     bPairsPtr bLenCell ePairsPtr eLenCell trPairsPtr trLenCell jnPairsPtr jnLenCell lJoinPtr
     trOffPtr jnOffPtr : ℕ) : Prop :=
  LiftPhase1ScanPre w gl X_J R_J W_J eCap trCap
    wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr gBrOfPtr seenVPtr usedMarkPtr usedListPtr cntCell
    bPairsPtr bLenCell ePairsPtr eLenCell trPairsPtr trLenCell jnPairsPtr jnLenCell lJoinPtr ∧
  trOffPtr + gl.c + 1 + trCap < 2 ^ w ∧ gl.c + 1 + trCap + 2 < 2 ^ w ∧
  jnOffPtr + gl.c + 1 + R_J.graph.m < 2 ^ w ∧ gl.c + 1 + R_J.graph.m + 2 < 2 ^ w

def liftWitnessPhase1Spec (w : ℕ) :
    Spec (GlueLayout × List ℕ × ConcreteRow × RowWitness × ℕ × ℕ) where
  pre := fun (gl, X_J, R_J, W_J, eCap, trCap) args =>
    ⨆ (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (gBrOfPtr : ℕ) (seenVPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ)
      (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (trPairsPtr : ℕ) (trLenCell : ℕ) (jnPairsPtr : ℕ) (jnLenCell : ℕ) (lJoinPtr : ℕ)
      (trOffPtr : ℕ) (jnOffPtr : ℕ),
    ⌜args = [wJPtr, R_J.graph.n, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
        gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
        bPairsPtr, bLenCell, ePairsPtr, eLenCell,
        trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr,
        trOffPtr, jnOffPtr] ∧
      LiftPhase1Pre w gl X_J R_J W_J eCap trCap
        wJPtr uPtr vOwnerPtr eSupPtr eOrigPtr gBrOfPtr seenVPtr usedMarkPtr usedListPtr cntCell
        bPairsPtr bLenCell ePairsPtr eLenCell trPairsPtr trLenCell jnPairsPtr jnLenCell lJoinPtr
        trOffPtr jnOffPtr⌝ *
    Assn.list wJPtr W_J.encode *
    Assn.list uPtr gl.uList *
    Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup *
    Assn.list eOrigPtr gl.eOrig *
    Assn.block gBrOfPtr gl.CG.J.n *
    Assn.block seenVPtr gl.G.n *
    Assn.block usedMarkPtr gl.c *
    Assn.block usedListPtr gl.c *
    Assn.block cntCell 1 *
    Assn.block bPairsPtr (2 * gl.G.n) *
    Assn.block bLenCell 1 *
    Assn.block ePairsPtr (2 * eCap) *
    Assn.block eLenCell 1 *
    Assn.block trPairsPtr (2 * trCap) *
    Assn.block trLenCell 1 *
    Assn.block jnPairsPtr (2 * R_J.graph.m) *
    Assn.block jnLenCell 1 *
    Assn.block lJoinPtr R_J.graph.m *
    Assn.block trOffPtr (gl.c + 1 + trCap) *
    Assn.block jnOffPtr (gl.c + 1 + R_J.graph.m)
  post := fun (gl, X_J, R_J, W_J, eCap, trCap) args jPtr =>
    ⨆ (wJPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ)
      (gBrOfPtr : ℕ) (seenVPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ)
      (bPairsPtr : ℕ) (bLenCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ)
      (trPairsPtr : ℕ) (trLenCell : ℕ) (jnPairsPtr : ℕ) (jnLenCell : ℕ) (lJoinPtr : ℕ)
      (trOffPtr : ℕ) (jnOffPtr : ℕ)
      (gBrOf : List ℕ) (trFn : ℕ → List ℕ) (jnFn : ℕ → List ℕ) (usedList : List ℕ)
      (seenV : List ℕ) (bPairs : List (ℕ × ℕ)) (ePairs : List (ℕ × ℕ)) (lJoin : List ℕ),
    ⌜args = [wJPtr, R_J.graph.n, gl.CG.J.n, gl.G.n, gl.c, gl.uList.length,
        uPtr, vOwnerPtr, eSupPtr, eOrigPtr,
        gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell,
        bPairsPtr, bLenCell, ePairsPtr, eLenCell,
        trPairsPtr, trLenCell, jnPairsPtr, jnLenCell, lJoinPtr,
        trOffPtr, jnOffPtr] ∧
      jPtr = wJPtr + (encLists W_J.branches).length + (encLists W_J.branchTrees).length ∧
      LiftPhase1Post gl X_J R_J W_J gBrOf trFn jnFn usedList seenV bPairs ePairs lJoin⌝ *
    Assn.list wJPtr W_J.encode *
    Assn.list uPtr gl.uList *
    Assn.list vOwnerPtr gl.vOwner *
    Assn.list eSupPtr gl.eSup *
    Assn.list eOrigPtr gl.eOrig *
    Assn.list gBrOfPtr gBrOf *
    Assn.list seenVPtr seenV *
    Assn.block usedMarkPtr gl.c *
    Assn.list usedListPtr usedList *
    Assn.block (usedListPtr + usedList.length) (gl.c - usedList.length) *
    (cntCell ↦ usedList.length) *
    Assn.list bPairsPtr (edgeCells bPairs) *
    Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gl.G.n - 2 * bPairs.length) *
    (bLenCell ↦ bPairs.length) *
    Assn.list ePairsPtr (edgeCells ePairs) *
    Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
    (eLenCell ↦ ePairs.length) *
    Assn.block trPairsPtr (2 * trCap) *
    Assn.block trLenCell 1 *
    Assn.block jnPairsPtr (2 * R_J.graph.m) *
    Assn.block jnLenCell 1 *
    Assn.list lJoinPtr lJoin *
    Assn.adj trOffPtr (trOffPtr + gl.c + 1) gl.c trFn *
    Assn.block (trOffPtr + gl.c + 1 + start trFn gl.c) (trCap - start trFn gl.c) *
    Assn.adj jnOffPtr (jnOffPtr + gl.c + 1) gl.c jnFn *
    Assn.block (jnOffPtr + gl.c + 1 + start jnFn gl.c) (R_J.graph.m - start jnFn gl.c)

def liftWitnessPhase1Cost (gl : GlueLayout) (R_J : ConcreteRow) (W_J : RowWitness) : ℕ :=
  liftPhase1ScanCost gl W_J +
  buildCSRFromBlockCost gl.c (encLists W_J.branchTrees).length +
  buildCSRFromBlockCost gl.c R_J.graph.m + 100

theorem liftWitnessPhase1_meets {w : ℕ} {prog : Program} {f scanP buildCSRP : ℕ}
    (hp : prog.procs[f]? = some (liftWitnessPhase1Prog scanP buildCSRP))
    (hscan : Meets w prog scanP ((liftPhase1ScanSpec w).withCost fun x _ => liftPhase1ScanCost x.1 x.2.2.2.1))
    (hcsr : Meets w prog buildCSRP ((buildCSRFromBlockSpec w).withCost fun x _ => buildCSRFromBlockCost x.1 x.2.1.length)) :
    Meets w prog f ((liftWitnessPhase1Spec w).withCost fun x _ => liftWitnessPhase1Cost x.1 x.2.2.1 x.2.2.2.1) := by
  sep_enter ⟨gl, X_J, R_J, W_J, eCap, trCap⟩ with hpre
  rcases hpre with ⟨hscanPre, htrOffW, htrOff2W, hjnOffW, hjnOff2W⟩
  have hWJ := hscanPre.2.1
  have htrCap := hscanPre.2.2.2.1
  sep_step from (gl, X_J, R_J, W_J, eCap, trCap) -- jPtr := scanP(...)
  wr_set resV := scanAllVertsFold gl.uList.length gl.uList gl.vOwner W_J.branches W_J.branches.length
    (List.replicate gl.CG.J.n R_J.graph.n, List.replicate gl.G.n 0, List.replicate gl.c 0, [], [])
  wr_set resT := scanAllTreesFold gl.eSup gl.eOrig W_J.branchTrees W_J.branchTrees.length
    (resV.2.2.1, resV.2.2.2.1, [], [])
  wr_set resJ := scanJoinsFold gl.eSup gl.eOrig W_J.joinEdges W_J.joinEdges.length
    (resT.1, resT.2.1, lJoinInit, [])
  obtain ⟨hum_len, htrP_lt, hjnP_lt, htrP_len, hjnP_len, hpost⟩ :=
    phase1_scanned_valid hWJ ‹lJoinInit.length = W_J.joinEdges.length›
  have htr_le_enc : resT.2.2.2.length ≤ (encLists W_J.branchTrees).length := htrP_len
  have hjn_le_m : resJ.2.2.2.length ≤ R_J.graph.m := hjnP_len
  have hstart_tr : start (adjOf resT.2.2.2) gl.c = resT.2.2.2.length := start_adjOf_eq _ htrP_lt
  have hstart_jn : start (adjOf resJ.2.2.2) gl.c = resJ.2.2.2.length := start_adjOf_eq _ hjnP_lt
  sep_step -- trLen := mem[trLenCell]
  sep_step -- jnLen := mem[jnLenCell]
  sep_step from (gl.c, resT.2.2.2, trCap) -- buildCSRP tr
  sep_step from (gl.c, resJ.2.2.2, R_J.graph.m) -- buildCSRP jn
  have hrepack_um : Assn.list usedMarkPtr resJ.1 ≤ Assn.block usedMarkPtr gl.c :=
    Assn.list_le_block hum_len
  have hrepack_tr : Assn.list trPairsPtr (edgeCells resT.2.2.2) *
      Assn.block (trPairsPtr + 2 * resT.2.2.2.length) (2 * trCap - 2 * resT.2.2.2.length) ≤
      Assn.block trPairsPtr (2 * trCap) := by
    calc _ ≤ Assn.block trPairsPtr (2 * resT.2.2.2.length) *
              Assn.block (trPairsPtr + 2 * resT.2.2.2.length) (2 * trCap - 2 * resT.2.2.2.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (by rw [length_edgeCells]; wr_omega)) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by wr_omega)]
  have hrepack_jn : Assn.list jnPairsPtr (edgeCells resJ.2.2.2) *
      Assn.block (jnPairsPtr + 2 * resJ.2.2.2.length) (2 * R_J.graph.m - 2 * resJ.2.2.2.length) ≤
      Assn.block jnPairsPtr (2 * R_J.graph.m) := by
    calc _ ≤ Assn.block jnPairsPtr (2 * resJ.2.2.2.length) *
              Assn.block (jnPairsPtr + 2 * resJ.2.2.2.length) (2 * R_J.graph.m - 2 * resJ.2.2.2.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (by rw [length_edgeCells]; wr_omega)) le_rfl
      _ = _ := by rw [← Assn.block_add, Nat.add_sub_cancel' (by wr_omega)]
  have hrepack_tl : (trLenCell ↦ resT.2.2.2.length) ≤ Assn.block trLenCell 1 := by
    rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
  have hrepack_jl : (jnLenCell ↦ resJ.2.2.2.length) ≤ Assn.block jnLenCell 1 := by
    rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
  sep_apply hrepack_um
  sep_apply hrepack_tr
  sep_apply hrepack_jn
  sep_apply hrepack_tl
  sep_apply hrepack_jl
  sep_apply (show Assn.block (trOffPtr + gl.c + 1 + resT.2.2.2.length) (trCap - resT.2.2.2.length) =
      Assn.block (trOffPtr + gl.c + 1 + start (adjOf resT.2.2.2) gl.c) (trCap - start (adjOf resT.2.2.2) gl.c) by
    rw [hstart_tr])
  sep_apply (show Assn.block (jnOffPtr + gl.c + 1 + resJ.2.2.2.length) (R_J.graph.m - resJ.2.2.2.length) =
      Assn.block (jnOffPtr + gl.c + 1 + start (adjOf resJ.2.2.2) gl.c) (R_J.graph.m - start (adjOf resJ.2.2.2) gl.c) by
    rw [hstart_jn])
  have hcost_tr : buildCSRFromBlockCost gl.c resT.2.2.2.length ≤
      buildCSRFromBlockCost gl.c (encLists W_J.branchTrees).length := by
    unfold buildCSRFromBlockCost adjBuildCost; wr_omega
  have hcost_jn : buildCSRFromBlockCost gl.c resJ.2.2.2.length ≤
      buildCSRFromBlockCost gl.c R_J.graph.m := by
    unfold buildCSRFromBlockCost adjBuildCost; wr_omega
  unfold liftWitnessPhase1Cost
  sep_step -- return jPtr

end MinorDecomp
