module

public import MinorDecomp.Mso.WramAutomata
public import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Cost and scratch-layout bounds for `BagQuery`

This file proves the bounds used by the `BagQuery` module (Section 2; Section 11) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026). Given a fixed MSO₂ query `φ : Formula lv le 0 0 nV nE` and treewidth bound `k : ℕ`, the
tree-automaton compiler (`queryDTA k φ`) produces a deterministic bottom-up tree automaton with
computable state count `queryNumStates k φ`. The file gives:
1. the explicit computable running-time multiplier `bagQueryConst φ k` and the cost bound
   `bagQuery_cost_le`;
2. bounds on the scratch memory of the binary-tree encoder `buildTree` (`buildTreeMem_le_space`)
   and of the witness (`witnessBound_lt_space`);
3. helpers that split and repack the scratch layout (`buildTreeOutAssn_split`,
   `buildTreeOutAssn_repack_le_block`) and the output assertion on a miss or a hit
   (`bagQueryOutAssn_miss`, `bagQueryOutAssn_hit`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## 1. Computable space and time constants -/

/-- Explicit computable running-time multiplier of `BagQuery`: it finishes in at most
`bagQueryConst φ k * bagQueryInputSize L D` Word-RAM steps. -/
def bagQueryConst {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) (k : ℕ) : ℕ :=
  let σ := treeAlphabetSize k lv le
  let Q := queryNumStates k φ
  let total := 2 ^ (nV + nE) * Q * Q
  (400 * k + 5000) + 10 * (σ * total + Q) + 500 * total + 70 * Q + 110 * (nV + nE) + 2000

theorem bagQueryInputSize_pos (L : LabelledGraph) (D : TreeDecomp) :
    1 ≤ bagQueryInputSize L D := by
  unfold bagQueryInputSize; wr_omega

theorem buildTreeMem_le_space {lv le nV nE : ℕ} (_φ : Formula lv le 0 0 nV nE) (k : ℕ)
    (L : LabelledGraph) (D : TreeDecomp) :
    buildTreeMem k L.graph.n L.graph.m D.k ≤ (45 + 2 * k) * bagQueryInputSize L D := by
  unfold buildTreeMem bagQueryInputSize decompSize
  wr_set S := L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1
  have h1 : 43 * D.k + 18 * L.graph.n + 15 * L.graph.m + 2 * k + 10 ≤ 45 * S + 2 * k := by wr_omega
  have h2 : 2 * k ≤ (2 * k) * S := Nat.le_mul_of_pos_right (2 * k) (by wr_omega)
  have h3 : (45 + 2 * k) * S = 45 * S + (2 * k) * S := Nat.add_mul ..
  wr_omega

theorem witnessBound_lt_space {lv le nV nE : ℕ} (_φ : Formula lv le 0 0 nV nE) (_k : ℕ)
    (L : LabelledGraph) (D : TreeDecomp) :
    witnessBound nV nE L.graph.n L.graph.m < (nV + nE + 10) * bagQueryInputSize L D := by
  unfold witnessBound bagQueryInputSize decompSize
  wr_set S := L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1
  have h1 : nV * (L.graph.n + 1) ≤ nV * S := Nat.mul_le_mul_left nV (by wr_omega)
  have h2 : nE * (L.graph.m + 1) ≤ nE * S := Nat.mul_le_mul_left nE (by wr_omega)
  have h3 : (nV + nE + 10) * S = nV * S + nE * S + 10 * S := by ring
  have h4 : nV * (L.graph.n + 1) = nV * L.graph.n + nV := by ring
  have h5 : nE * (L.graph.m + 1) = nE * L.graph.m + nE := by ring
  wr_omega

theorem bagQuery_cost_le {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) (k : ℕ)
    (L : LabelledGraph) (D : TreeDecomp) {nT : ℕ}
    (hnT : nT < 2 * D.k + L.graph.n + L.graph.m) :
    let σ := treeAlphabetSize k lv le
    let Q := queryNumStates k φ
    let total := 2 ^ (nV + nE) * Q * Q
    buildTreeCost k L D +
      (10 * (σ * total + Q) + 10) +
      ((90 * total + 140) * nT + 60) +
      (70 * Q + 40) +
      ((130 * total + 150) * nT + 60) +
      decodeSetsCost nV nE L.graph.n L.graph.m +
      300 ≤
      bagQueryConst φ k * bagQueryInputSize L D := by
  dsimp only
  wr_set S := bagQueryInputSize L D
  wr_set σ := treeAlphabetSize k lv le
  wr_set Q := queryNumStates k φ
  wr_set total := 2 ^ (nV + nE) * Q * Q
  have hS : 1 ≤ S := bagQueryInputSize_pos L D
  have hnT_le : nT ≤ 2 * S := by unfold S bagQueryInputSize decompSize; wr_omega
  have hbt : buildTreeCost k L D = (400 * k + 5000) * S := rfl
  have htbl : 10 * (σ * total + Q) ≤ 10 * (σ * total + Q) * S := Nat.le_mul_of_pos_right _ hS
  have hdp_rec : (90 * total + 140) * nT + (130 * total + 150) * nT ≤ (500 * total + 600) * S := by
    have hsum : (90 * total + 140) * nT + (130 * total + 150) * nT = (220 * total + 290) * nT := by ring
    rw [hsum]
    calc (220 * total + 290) * nT ≤ (220 * total + 290) * (2 * S) := Nat.mul_le_mul_left _ hnT_le
      _ = (440 * total + 580) * S := by ring
      _ ≤ (500 * total + 600) * S := Nat.mul_le_mul_right S (by wr_omega)
  have hfind : 70 * Q ≤ 70 * Q * S := Nat.le_mul_of_pos_right _ hS
  have hdec : decodeSetsCost nV nE L.graph.n L.graph.m ≤ 110 * (nV + nE) * S + 100 := by
    unfold decodeSetsCost
    have hn : 80 * L.graph.n + 110 ≤ 110 * S := by unfold S bagQueryInputSize decompSize; wr_omega
    have hm : 80 * L.graph.m + 110 ≤ 110 * S := by unfold S bagQueryInputSize decompSize; wr_omega
    have h1 : nV * (80 * L.graph.n + 110) ≤ nV * (110 * S) := Nat.mul_le_mul_left nV hn
    have h2 : nE * (80 * L.graph.m + 110) ≤ nE * (110 * S) := Nat.mul_le_mul_left nE hm
    have h3 : nV * (110 * S) + nE * (110 * S) = 110 * (nV + nE) * S := by ring
    wr_omega
  have hconst_exp : bagQueryConst φ k * S =
      (400 * k + 5000) * S + 10 * (σ * total + Q) * S + 500 * total * S +
      70 * Q * S + 110 * (nV + nE) * S + 2000 * S := by
    unfold bagQueryConst; ring
  have hdp_split : (500 * total + 600) * S = 500 * total * S + 600 * S := Nat.add_mul ..
  wr_omega

/-! ## 2. Scratch layout and output repack helpers -/

/-- The untouched scratch regions inside `buildTreeOutAssn` (the unused tails of `tLabel`,
`tLeft`, `tRight` and the prefix/suffix around `tOrder`). Bundled into one definition so
`sep_step` never splits or scans them. -/
def buildTreeUnused (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) (hp nT : ℕ) : Assn :=
  let maxNodes := 2 * D.k + L.graph.n + L.graph.m
  Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) *
  Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) *
  Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) *
  Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (9 * nT + 1) *
  Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)
    (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1))

theorem buildTreeOutAssn_split (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) (hp nT : ℕ)
    (vertNode edgeNode tLabel tLeft tRight tOrder : List ℕ) :
    let maxNodes := 2 * D.k + L.graph.n + L.graph.m
    buildTreeOutAssn k L D hp nT vertNode edgeNode tLabel tLeft tRight tOrder ≤
      Assn.list hp vertNode *
      Assn.list (hp + L.graph.n) edgeNode *
      Assn.list (hp + L.graph.n + L.graph.m) tLabel *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
      Assn.list (hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1) tOrder *
      buildTreeUnused k L D hp nT * Assn.gc := by
  dsimp only [buildTreeOutAssn, buildTreeUnused]
  exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl))

theorem buildTreeOutAssn_repack_le_block (k : ℕ) (L : LabelledGraph) (D : TreeDecomp)
    (hp nT : ℕ) (hnT : nT < 2 * D.k + L.graph.n + L.graph.m)
    {vertNode edgeNode tLabel tLeft tRight tOrder : List ℕ}
    (hvn : vertNode.length = L.graph.n) (hen : edgeNode.length = L.graph.m)
    (htl : tLabel.length = nT) (hl : tLeft.length = nT) (hr : tRight.length = nT)
    (ho : tOrder.length = nT) :
    let maxNodes := 2 * D.k + L.graph.n + L.graph.m
    Assn.list hp vertNode *
      Assn.list (hp + L.graph.n) edgeNode *
      Assn.list (hp + L.graph.n + L.graph.m) tLabel *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
      Assn.list (hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1) tOrder *
      buildTreeUnused k L D hp nT ≤
      Assn.block hp (buildTreeMem k L.graph.n L.graph.m D.k) * Assn.gc := by
  dsimp only
  have heq :
      Assn.list hp vertNode *
        Assn.list (hp + L.graph.n) edgeNode *
        Assn.list (hp + L.graph.n + L.graph.m) tLabel *
        Assn.list (hp + L.graph.n + L.graph.m + (2 * D.k + L.graph.n + L.graph.m)) tLeft *
        Assn.list (hp + L.graph.n + L.graph.m + 2 * (2 * D.k + L.graph.n + L.graph.m)) tRight *
        Assn.list (hp + L.graph.n + L.graph.m + 3 * (2 * D.k + L.graph.n + L.graph.m) + 9 * nT + 1) tOrder *
        buildTreeUnused k L D hp nT =
      buildTreeOutAssn k L D hp nT vertNode edgeNode tLabel tLeft tRight tOrder := by
    dsimp only [buildTreeOutAssn, buildTreeUnused]; ac_rfl
  rw [heq]
  exact buildTreeOutAssn_le_block hnT hvn hen htl hl hr ho

theorem bagQueryOutAssn_miss {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE)
    (outAddr : ℕ) (L : LabelledGraph) (hmiss : ¬ ∃ A : Assignment nV nE, φ.Satisfies L A) :
    Assn.free outAddr (witnessBound nV nE L.graph.n L.graph.m) ≤
      bagQueryOutAssn φ outAddr L 0 * Assn.gc := by
  unfold bagQueryOutAssn
  have h1 : Assn.free outAddr (witnessBound nV nE L.graph.n L.graph.m) ≤
      ⌜0 = 0 ∧ ¬ ∃ A : Assignment nV nE, φ.Satisfies L A⌝ *
        Assn.block outAddr (witnessBound nV nE L.graph.n L.graph.m) :=
    Assn.le_pure_mul ⟨rfl, hmiss⟩ (Assn.free_le_block _ _)
  exact (le_trans h1 le_sup_left).trans (Assn.le_mul_gc _)

theorem bagQueryOutAssn_hit {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE)
    (outAddr : ℕ) (L : LabelledGraph) (A : Assignment nV nE)
    (vLists eLists : List (List ℕ))
    (hsat : φ.Satisfies L A) (hwit : IsWitnessLists A vLists eLists) :
    Assn.list outAddr (encodeWitness vLists eLists) *
      Assn.free (outAddr + (encodeWitness vLists eLists).length)
        (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vLists eLists).length) ≤
      bagQueryOutAssn φ outAddr L 1 * Assn.gc := by
  unfold bagQueryOutAssn
  have h1 : Assn.list outAddr (encodeWitness vLists eLists) *
      Assn.free (outAddr + (encodeWitness vLists eLists).length)
        (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vLists eLists).length) ≤
      ⌜1 = 1 ∧ φ.Satisfies L A ∧ IsWitnessLists A vLists eLists⌝ *
      Assn.list outAddr (encodeWitness vLists eLists) *
      Assn.block (outAddr + (encodeWitness vLists eLists).length)
        (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vLists eLists).length) := by
    rw [mul_assoc]
    exact Assn.le_pure_mul ⟨rfl, hsat, hwit⟩ (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _))
  have h2 : ⌜1 = 1 ∧ φ.Satisfies L A ∧ IsWitnessLists A vLists eLists⌝ *
      Assn.list outAddr (encodeWitness vLists eLists) *
      Assn.block (outAddr + (encodeWitness vLists eLists).length)
        (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vLists eLists).length) ≤
      ⨆ A' : Assignment nV nE, ⨆ vL : List (List ℕ), ⨆ eL : List (List ℕ),
        ⌜1 = 1 ∧ φ.Satisfies L A' ∧ IsWitnessLists A' vL eL⌝ *
        Assn.list outAddr (encodeWitness vL eL) *
        Assn.block (outAddr + (encodeWitness vL eL).length)
          (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vL eL).length) :=
    le_trans (le_iSup (fun eL =>
      ⌜1 = 1 ∧ φ.Satisfies L A ∧ IsWitnessLists A vLists eL⌝ *
      Assn.list outAddr (encodeWitness vLists eL) *
      Assn.block (outAddr + (encodeWitness vLists eL).length)
        (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vLists eL).length)) eLists)
      (le_trans (le_iSup (fun vL => ⨆ eL,
        ⌜1 = 1 ∧ φ.Satisfies L A ∧ IsWitnessLists A vL eL⌝ *
        Assn.list outAddr (encodeWitness vL eL) *
        Assn.block (outAddr + (encodeWitness vL eL).length)
          (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vL eL).length)) vLists)
        (le_iSup (fun A' => ⨆ vL, ⨆ eL,
          ⌜1 = 1 ∧ φ.Satisfies L A' ∧ IsWitnessLists A' vL eL⌝ *
          Assn.list outAddr (encodeWitness vL eL) *
          Assn.block (outAddr + (encodeWitness vL eL).length)
            (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vL eL).length)) A))
  exact (le_trans (le_trans h1 h2) le_sup_right).trans (Assn.le_mul_gc _)


end MinorDecomp.Mso

end
