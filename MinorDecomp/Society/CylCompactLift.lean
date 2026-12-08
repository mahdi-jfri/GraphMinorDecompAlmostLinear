module

public import MinorDecomp.Society.CompactAlgo
public import MinorDecomp.Society.CylLiftArrays
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Augmented component replacement with `LiftInputData` arrays for Lemma 8.1 (`Cylinder`)

This file extends the replacement pipeline of Lemma 8.4 (`CompactAlgo.lean`, `CompactAlgoLoop.lean`)
so that, running on a relabeled valid society `(G_π, Ω')` whose `k`-linked bag `R` is already
`Finset.range nR`, it produces both:
1. The reduced graph `J` together with `Nonempty (CompactionWitness G_π Ω'.toFinset k M J)`, and
2. All flat arrays (`portsList`, `ownerVG`, `ownerVJ`, `ownerEG`, `ownerEJ`, `baseJtoG`) and a
   10-word `LiftPtrs` header at `hdrPtr` ready for Lemma 8.7 (`Lift`, `liftSpec`) at `s = k - 1`,
   leaving the input intact and all allocated scratch collapsible into `Assn.block hp (v - hp)`.

Procedures (all deterministic, independent of `k` and `M`):
* `cylWrite10`: writes a 10-word `LiftPtrs` header into `Assn.free dst 10`.
* `cylCompactLoop`: wraps `compactOneComp` with two `cylFillVal` calls to fill `ownerVJ` and
  `ownerEJ` on the fly.
* `cylCompactPhase1`: builds `cylPrefixMarks nR n`, incidence arrays, `C_R = G_π[R]` (keeping
  `origE` live for `baseJtoG`), `embR`, and `Wram.compOff`.
* `cylCompactEmitLift`: finishes `J.n, J.m`, emits `portsList`, `ownerVG`, `ownerEG`, `baseJtoG`,
  and writes the 10-word `LiftPtrs` header.
* `cylCompactOnRelab`: composes the above stages in `O(sumBudget + (M^2 + k^2 + 1) * (G_π.size + 1))`
  time and space.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Section 1: 10-word header writer `cylWrite10` -/

/-- Write 10 words `[v0..v9]` into `dst..dst+9`. -/
wram_def cylWrite10 (dst, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9) {
  mem[dst] := v0
  mem[dst + 1] := v1
  mem[dst + 2] := v2
  mem[dst + 3] := v3
  mem[dst + 4] := v4
  mem[dst + 5] := v5
  mem[dst + 6] := v6
  mem[dst + 7] := v7
  mem[dst + 8] := v8
  mem[dst + 9] := v9
  return 0
}

def cylWrite10Spec (w : ℕ) : Spec (List ℕ) where
  pre := fun vs args => ⨆ dst : ℕ,
    ⌜vs.length = 10 ∧
      args = [dst, vs.getD 0 0, vs.getD 1 0, vs.getD 2 0, vs.getD 3 0, vs.getD 4 0,
              vs.getD 5 0, vs.getD 6 0, vs.getD 7 0, vs.getD 8 0, vs.getD 9 0] ∧
      dst + 10 < 2 ^ w ∧ (∀ v ∈ vs, v < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
    Assn.free dst 10
  post := fun vs args v => ⨆ dst : ℕ,
    ⌜vs.length = 10 ∧
      args = [dst, vs.getD 0 0, vs.getD 1 0, vs.getD 2 0, vs.getD 3 0, vs.getD 4 0,
              vs.getD 5 0, vs.getD 6 0, vs.getD 7 0, vs.getD 8 0, vs.getD 9 0] ∧
      v = 0⌝ *
    Assn.list dst vs

theorem cylWrite10_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylWrite10) :
    Meets w p f ((cylWrite10Spec w).withCost fun _ _ => 80) := by
  sep_enter vs with hlen hdst hlt hw1
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at *
  sep_apply (show Assn.free dst 10 =
      (dst ↦ 0) * (dst + 1 ↦ 0) * (dst + 2 ↦ 0) * (dst + 3 ↦ 0) * (dst + 4 ↦ 0) *
      (dst + 5 ↦ 0) * (dst + 6 ↦ 0) * (dst + 7 ↦ 0) * (dst + 8 ↦ 0) * (dst + 9 ↦ 0) by
    change Assn.list dst [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = _
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (dst ↦ v0) * (dst + 1 ↦ v1) * (dst + 2 ↦ v2) * (dst + 3 ↦ v3) * (dst + 4 ↦ v4) *
      (dst + 5 ↦ v5) * (dst + 6 ↦ v6) * (dst + 7 ↦ v7) * (dst + 8 ↦ v8) * (dst + 9 ↦ v9) =
      Assn.list dst [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl)
  sep_run

/-! ## Section 2: `cylCompactOneStep` and `cylCompactLoop` (recording `ownerVJ` and `ownerEJ`) -/

/-- One iteration of the augmented replacement loop: run `compactOneComp` on component `c`
and fill the new vertex/edge ranges in `ovjPtr` (`cylOwnerVJ`) and `oejPtr` (`cylOwnerEJ`). -/
wram_def cylCompactOneStep (oneP fillP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, ovjPtr, oejPtr, c) {
  oldN := mem[stPtr]
  oldM := mem[stPtr + 1]
  d := oneP(e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c)
  newN := mem[stPtr]
  newM := mem[stPtr + 1]
  d := fillP(ovjPtr, oldN, newN, c + 1)
  d := fillP(oejPtr, oldM, newM, c + 1)
  return 0
}

def cylCompactOneStepSpec (w k : ℕ) (m : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ ×
      List (ℕ × ℕ) × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, R, numC, L, N, lid, embRList, c, es, ovj, oej, capV, capE, curN, hp, r) args =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (ovjPtr : ℕ) (oejPtr : ℕ),
    let M := compactOrderBound m k
    let P := bucketPieceGraph G L N numC c
    let T_max := rmMaxBudget T_rm k
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, ovjPtr, oejPtr, c] ∧
      G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
      4 ≤ k ∧ c < numC ∧ (N c).length < k ∧
      lid.length = G.n ∧ (∀ x ∈ N c, x < embRList.length) ∧
      ovj.length = curN ∧ oej.length = es.length ∧
      curN + M ≤ capV ∧ ovjPtr + capV < 2 ^ w ∧
      es.length + M * M ≤ capE ∧ oejPtr + capE < 2 ^ w ∧
      capE < 2 ^ w ∧ curN + M < 2 ^ w ∧ G.n < 2 ^ w ∧ 2 * k < 2 ^ w ∧
      c + 1 < 2 ^ w ∧ hp + oneCompSpace T_max M k P.size + r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid * Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells es)) *
    (stPtr ↦ curN) * (stPtr + 1 ↦ es.length) * (stPtr + 2 ↦ hp) *
    Assn.list ovjPtr (Wram.padList capV ovj) *
    Assn.list oejPtr (Wram.padList capE oej) *
    Assn.free hp (oneCompSpace T_max M k P.size + r) *
    $ ((oneCompCost T_max M k P.size + 25 * M + 25 * (M * M) + 120 : ℕ) : ℤ)
  post := fun (G, _R, numC, L, N, _lid, embRList, c, es, ovj, oej, capV, capE, curN, hp, r) args v =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (ovjPtr : ℕ) (oejPtr : ℕ)
      (H : Graph) (lid' : List ℕ) (hpEnd : ℕ),
    let M := compactOrderBound m k
    let P := bucketPieceGraph G L N numC c
    let T_max := rmMaxBudget T_rm k
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c curN H
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, ovjPtr, oejPtr, c] ∧
      v = 0 ∧ lid'.length = G.n ∧
      GoodCompRep m G L N numC k c H ∧
      hp ≤ hpEnd ∧ hpEnd ≤ hp + oneCompSpace T_max M k P.size⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' * Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells (es ++ mapped))) *
    (stPtr ↦ curN + (H.n - (N c).length)) * (stPtr + 1 ↦ (es ++ mapped).length) * (stPtr + 2 ↦ hpEnd) *
    Assn.list ovjPtr (Wram.padList capV (ovj ++ List.replicate (H.n - (N c).length) (c + 1))) *
    Assn.list oejPtr (Wram.padList capE (oej ++ List.replicate H.m (c + 1))) *
    Assn.block hp (hpEnd - hp) * Assn.free hpEnd r

theorem cylCompactOneStep_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f oneP fillP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactOneStep oneP fillP))
    (hone : Meets w p oneP (compactOneCompSpec w k m T_rm))
    (hfill : Meets w p fillP ((cylFillValSpec w).withCost fun x _ => 25 * (x.2.2.1 - x.2.1) + 20)) :
    Meets w p f (cylCompactOneStepSpec w k m T_rm) := by
  sep_enter ⟨G, R, numC, L, N, lid, embRList, c, es, ovj, oej, capV, capE, curN, hp, r⟩ with
    hG hComp hk4 hc hNlt hlid hNemb hovj_len hoej_len hcapV hovjFit hcapE hoejFit hcapEFit
    hcurNFit hGnFit h2kFit hc1Fit hhpFit hw2
  sep_step -- oldN := mem[stPtr]
  sep_step -- oldM := mem[stPtr + 1]
  sep_step from (G, R, numC, L, N, lid, embRList, c, es, capE, curN, hp, r)
    with hlid' hGood hhp_lo hhp_hi -- d := oneP(...)
  sep_step -- newN := mem[stPtr]
  sep_step -- newM := mem[stPtr + 1]
  have hHn_le : H.n ≤ compactOrderBound m k := hGood.2.2.1
  have hHm_le : H.m ≤ compactOrderBound m k * compactOrderBound m k :=
    le_trans (isSimple_m_le_sq hGood.1) (Nat.mul_le_mul hHn_le hHn_le)
  have hmap_len : (mapRepEdges N (fun x => embRList.getD x 0) c curN H).length = H.m := by
    simp [mapRepEdges, Graph.m]
  have hpadV_len : (Wram.padList capV ovj).length = capV := Wram.length_padList (by wr_omega)
  have hpadE_len : (Wram.padList capE oej).length = capE := Wram.length_padList (by wr_omega)
  sep_step from (Wram.padList capV ovj, curN, curN + (H.n - (N c).length), c + 1)
  sep_step from (Wram.padList capE oej, es.length,
      (es ++ mapRepEdges N (fun x => embRList.getD x 0) c curN H).length, c + 1)
  have hovj_eq : fillRange (Wram.padList capV ovj) curN (curN + (H.n - (N c).length)) (c + 1) =
      Wram.padList capV (ovj ++ List.replicate (H.n - (N c).length) (c + 1)) := by
    rw [← hovj_len, fillRange_padList_append (by wr_omega)]
  have hoej_eq : fillRange (Wram.padList capE oej) es.length
        (es ++ mapRepEdges N (fun x => embRList.getD x 0) c curN H).length (c + 1) =
      Wram.padList capE (oej ++ List.replicate H.m (c + 1)) := by
    rw [List.length_append, hmap_len, ← hoej_len, fillRange_padList_append (by wr_omega)]
  sep_apply (congrArg (Assn.list ovjPtr) hovj_eq)
  sep_apply (congrArg (Assn.list oejPtr) hoej_eq)
  sep_step -- return 0
  all_goals (try rw [List.length_append, hmap_len]; wr_omega)

/-- Replacement loop over `c = 0, …, numC - 1` wrapping `cylCompactOneStep`. -/
wram_def cylCompactLoop (stepP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, ovjPtr, oejPtr, numC) {
  for c in 0 .. numC {
    d := stepP(e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, ovjPtr, oejPtr, c)
    d := 0
  }
  return 0
}

def cylCompactLoopSpec (w k : ℕ) (m : ℕ → ℕ) (M : ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, C_R, R, numC, L, N, lid, embRList, capV, capE, hp0, r) args =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (ovjPtr : ℕ) (oejPtr : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let ct0 := loopRemCost T_max M k G L N numC 0
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, ovjPtr, oejPtr, numC] ∧
      G.IsValid ∧ C_R.n ≤ G.n ∧ C_R.m ≤ G.m ∧
      Wram.IsCompOff G (R : Set ℕ) numC L N ∧
      4 ≤ k ∧ (∀ c < numC, (N c).length < k) ∧
      lid.length = G.n ∧ (∀ c < numC, ∀ x ∈ N c, x < embRList.length) ∧
      G.n + numC * M ≤ capV ∧ ovjPtr + capV < 2 ^ w ∧
      G.m + numC * (M * M) ≤ capE ∧ oejPtr + capE < 2 ^ w ∧
      capE < 2 ^ w ∧ G.n + numC * M < 2 ^ w ∧ 2 * k < 2 ^ w ∧
      numC + 1 < 2 ^ w ∧ hp0 + sp0 + r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid * Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells C_R.edges)) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hp0) *
    Assn.free ovjPtr capV * Assn.free oejPtr capE *
    Assn.free hp0 (sp0 + r) *
    $ ((ct0 + (25 * M + 25 * (M * M) + 180) * numC + 40 : ℕ) : ℤ)
  post := fun (G, C_R, _R, numC, L, N, _lid, embRList, capV, capE, hp0, r) args v =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (ovjPtr : ℕ) (oejPtr : ℕ)
      (H_rep : ℕ → Graph) (lid' : List ℕ) (hpEnd : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let embRfn := fun x => embRList.getD x 0
    let J := compactGraph C_R numC N embRfn H_rep
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, ovjPtr, oejPtr, numC] ∧
      v = 0 ∧ lid'.length = G.n ∧
      (∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)) ∧
      hp0 ≤ hpEnd ∧ hpEnd ≤ hp0 + sp0⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' * Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
    (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) *
    Assn.list ovjPtr (Wram.padList capV (cylOwnerVJ C_R.n numC N H_rep)) *
    Assn.list oejPtr (Wram.padList capE (cylOwnerEJ C_R.m numC H_rep)) *
    Assn.block hp0 (hpEnd - hp0) * Assn.free hpEnd r

private lemma privOff_congr_lt' {H₁ H₂ : ℕ → Graph} {N : ℕ → List ℕ} {base c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : privOff H₁ N base c = privOff H₂ N base c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    simp only [privOff, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma compactEdgesPrefix_congr_lt' {C_R : Graph} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H₁ H₂ : ℕ → Graph} {c : ℕ} (h : ∀ i < c, H₁ i = H₂ i) :
    compactEdgesPrefix C_R N embR H₁ c = compactEdgesPrefix C_R N embR H₂ c := by
  unfold compactEdgesPrefix
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hic : i < c := List.mem_range.mp hi
  rw [privOff_congr_lt' (fun j hj => h j (lt_trans hj hic)), h i hic]

private lemma cylOwnerVJ_congr_lt {baseN c : ℕ} {N : ℕ → List ℕ} {H₁ H₂ : ℕ → Graph}
    (h : ∀ i < c, H₁ i = H₂ i) :
    cylOwnerVJ baseN c N H₁ = cylOwnerVJ baseN c N H₂ := by
  unfold cylOwnerVJ; congr 1
  refine List.flatMap_congr fun i hi => ?_
  rw [h i (List.mem_range.mp hi)]

private lemma cylOwnerEJ_congr_lt {baseM c : ℕ} {H₁ H₂ : ℕ → Graph}
    (h : ∀ i < c, H₁ i = H₂ i) :
    cylOwnerEJ baseM c H₁ = cylOwnerEJ baseM c H₂ := by
  unfold cylOwnerEJ; congr 1
  refine List.flatMap_congr fun i hi => ?_
  rw [h i (List.mem_range.mp hi)]

private lemma cylOwnerVJ_succ (baseN c : ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) :
    cylOwnerVJ baseN (c + 1) N H_rep =
      cylOwnerVJ baseN c N H_rep ++ List.replicate ((H_rep c).n - (N c).length) (c + 1) := by
  unfold cylOwnerVJ
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private lemma cylOwnerEJ_succ (baseM c : ℕ) (H_rep : ℕ → Graph) :
    cylOwnerEJ baseM (c + 1) H_rep =
      cylOwnerEJ baseM c H_rep ++ List.replicate (H_rep c).m (c + 1) := by
  unfold cylOwnerEJ
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

theorem cylCompactLoop_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f stepP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactLoop stepP))
    (hstep : Meets w p stepP (cylCompactOneStepSpec w k m T_rm)) :
    Meets w p f (cylCompactLoopSpec w k m (compactOrderBound m k) T_rm) := by
  sep_enter ⟨G, C_R, R, numC, L, N, lid, embRList, capV, capE, hp0, r⟩ with
    hG hCRn hCRm hComp hk4 hNlt_k hlid_len hNlt_emb hcapV hovjFit hcapE hoejFit hcapEFit
    hGnM_fit h2kFit hncFit hhp0Fit hw2
  wr_set M := compactOrderBound m k
  wr_set T_max := rmMaxBudget T_rm k
  wr_set embRfn := fun x => embRList.getD x 0
  wr_set sp0 := loopRemSpace T_max M k G L N numC 0
  have h0_edge : C_R.edges = compactEdgesPrefix C_R N embRfn (fun _ => Graph.mk 0 []) 0 :=
    (compactEdgesPrefix_zero C_R N embRfn _).symm
  have h0_n : C_R.n = privOff (fun _ => Graph.mk 0 []) N C_R.n 0 := rfl
  have h0_m : C_R.m = (compactEdgesPrefix C_R N embRfn (fun _ => Graph.mk 0 []) 0).length := by
    simp [compactEdgesPrefix_zero, Graph.m]
  have h0_ovj : Assn.free ovjPtr capV =
      Assn.list ovjPtr (Wram.padList capV (cylOwnerVJ C_R.n 0 N (fun _ => Graph.mk 0 []))) := by
    unfold Assn.free Wram.padList cylOwnerVJ
    simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.length_replicate,
      ← List.replicate_add]
    exact congrArg (Assn.list ovjPtr) (congrArg (fun t => List.replicate t 0) (by wr_omega))
  have h0_oej : Assn.free oejPtr capE =
      Assn.list oejPtr (Wram.padList capE (cylOwnerEJ C_R.m 0 (fun _ => Graph.mk 0 []))) := by
    unfold Assn.free Wram.padList cylOwnerEJ
    simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.length_replicate,
      ← List.replicate_add]
    exact congrArg (Assn.list oejPtr) (congrArg (fun t => List.replicate t 0) (by wr_omega))
  sep_apply (congrArg (fun es => Assn.list outE (Wram.padList (capE + capE) (edgeCells es))) h0_edge)
  sep_apply (congrArg (fun n => stPtr ↦ n) h0_n)
  sep_apply (congrArg (fun m => stPtr + 1 ↦ m) h0_m)
  sep_apply h0_ovj
  sep_apply h0_oej
  sep_apply (show Assn.free hp0 (sp0 + r) = Assn.block hp0 (hp0 - hp0) * Assn.free hp0 (sp0 + r) by simp)
  have hcr_entry : (25 * M + 25 * (M * M) + 160) * numC + (numC - 0) * 9 + 8 + 15 ≤
      (25 * M + 25 * (M * M) + 180) * numC + 40 := by
    have : (25 * M + 25 * (M * M) + 180) * numC = (25 * M + 25 * (M * M) + 160) * numC + 20 * numC := by ring
    wr_omega
  sep_for (fun c (st : (ℕ → Graph) × List ℕ × ℕ) =>
    ⟨[e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, ovjPtr, oejPtr, numC, c, 0],
      c ≤ numC ∧ st.2.1.length = G.n ∧ hp0 ≤ st.2.2 ∧
        st.2.2 + loopRemSpace T_max M k G L N numC c ≤ hp0 + sp0 ∧
        (∀ i < c, GoodCompRep m G L N numC k i (st.1 i)),
      loopRemCost T_max M k G L N numC c + (25 * M + 25 * (M * M) + 160) * (numC - c) + 15,
      [Assn.list e (edgeCells G.edges),
       Assn.adj noff nlist numC N,
       Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)),
       Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)),
       Assn.list lidPtr st.2.1,
       Assn.list embR embRList,
       Assn.list outE (Wram.padList (capE + capE) (edgeCells (compactEdgesPrefix C_R N embRfn st.1 c))),
       stPtr ↦ privOff st.1 N C_R.n c,
       stPtr + 1 ↦ (compactEdgesPrefix C_R N embRfn st.1 c).length,
       stPtr + 2 ↦ st.2.2,
       Assn.list ovjPtr (Wram.padList capV (cylOwnerVJ C_R.n c N st.1)),
       Assn.list oejPtr (Wram.padList capE (cylOwnerEJ C_R.m c st.1)),
       Assn.block hp0 (st.2.2 - hp0),
       Assn.free st.2.2 (loopRemSpace T_max M k G L N numC c + r)]⟩)
    with ⟨H_rep, lidCur, hpCur⟩
  · have hsp_succ := loopRemSpace_succ T_max M k G L N hhi
    have hct_succ := loopRemCost_succ T_max M k G L N hhi
    have hpriv_le := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := M) (c := c)
      (fun i hi => (hinv_4 i hi).2.2.1)
    have hedge_le := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := embRfn) (H_rep := H_rep)
      (M := M) (c := c) (fun i hi => ⟨(hinv_4 i hi).1, (hinv_4 i hi).2.2.1⟩)
    have hcurN_le : privOff H_rep N C_R.n c + M < 2 ^ w := by
      have h2 : (c + 1) * M ≤ numC * M := Nat.mul_le_mul_right M hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hcurM_le : (compactEdgesPrefix C_R N embRfn H_rep c).length + M * M ≤ capE := by
      have h2 : (c + 1) * (M * M) ≤ numC * (M * M) := Nat.mul_le_mul_right (M * M) hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hcurN_capV : privOff H_rep N C_R.n c + M ≤ capV := by
      have h2 : (c + 1) * M ≤ numC * M := Nat.mul_le_mul_right M hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hNlt_c : (N c).length < k := hNlt_k c hhi
    have hNemb_c : ∀ x ∈ N c, x < embRList.length := hNlt_emb c hhi
    have hGnFit : G.n < 2 ^ w := by wr_omega
    have hhpCur_fit : hpCur + oneCompSpace T_max M k (bucketPieceGraph G L N numC c).size +
        (loopRemSpace T_max M k G L N numC (c + 1) + r) < 2 ^ w := by wr_omega
    have hsp_assoc : loopRemSpace T_max M k G L N numC c + r =
        oneCompSpace T_max M k (bucketPieceGraph G L N numC c).size +
          (loopRemSpace T_max M k G L N numC (c + 1) + r) := by wr_omega
    have hovj_len : (cylOwnerVJ C_R.n c N H_rep).length = privOff H_rep N C_R.n c :=
      length_cylOwnerVJ C_R.n c N H_rep
    have hoej_len : (cylOwnerEJ C_R.m c H_rep).length = (compactEdgesPrefix C_R N embRfn H_rep c).length := by
      rw [length_cylOwnerEJ, cylEdgeOff_eq_length]
    sep_apply (congrArg (Assn.free hpCur) hsp_assoc)
    sep_step from (G, R, numC, L, N, lidCur, embRList, c,
        compactEdgesPrefix C_R N embRfn H_rep c,
        cylOwnerVJ C_R.n c N H_rep, cylOwnerEJ C_R.m c H_rep,
        capV, capE, privOff H_rep N C_R.n c, hpCur,
        loopRemSpace T_max M k G L N numC (c + 1) + r)
      with hlidNext hGood_c hhpNext_lo hhpNext_hi
    let H_next : ℕ → Graph := fun i => if i = c then H else H_rep i
    have hcongr_lt : ∀ i < c, H_next i = H_rep i := fun i hi => by simp [H_next, Nat.ne_of_lt hi]
    have hpriv_succ : privOff H_rep N C_R.n c + (H.n - (N c).length) =
        privOff H_next N C_R.n (c + 1) := by
      simp only [privOff, privOff_congr_lt' hcongr_lt, H_next, ↓reduceIte]
    have hedge_succ : compactEdgesPrefix C_R N embRfn H_rep c ++
        mapRepEdges N embRfn c (privOff H_rep N C_R.n c) H =
        compactEdgesPrefix C_R N embRfn H_next (c + 1) := by
      rw [compactEdgesPrefix_succ, compactEdgesPrefix_congr_lt' hcongr_lt,
          privOff_congr_lt' hcongr_lt]
      simp [H_next]
    have hovj_succ : cylOwnerVJ C_R.n c N H_rep ++ List.replicate (H.n - (N c).length) (c + 1) =
        cylOwnerVJ C_R.n (c + 1) N H_next := by
      rw [cylOwnerVJ_succ, cylOwnerVJ_congr_lt hcongr_lt]; simp [H_next]
    have hoej_succ : cylOwnerEJ C_R.m c H_rep ++ List.replicate H.m (c + 1) =
        cylOwnerEJ C_R.m (c + 1) H_next := by
      rw [cylOwnerEJ_succ, cylOwnerEJ_congr_lt hcongr_lt]; simp [H_next]
    have hblk_merge : Assn.block hp0 (hpCur - hp0) * Assn.block hpCur (hpEnd - hpCur) =
        Assn.block hp0 (hpEnd - hp0) := by
      rw [block_merge_eq (by wr_omega)]
      exact congrArg (Assn.block hp0) (by wr_omega)
    have hGood_next : ∀ i < c + 1, GoodCompRep m G L N numC k i (H_next i) := fun i hi => by
      by_cases hic : i < c
      · simp only [H_next, Nat.ne_of_lt hic, ↓reduceIte]; exact hinv_4 i hic
      · have hEq : i = c := by wr_omega
        subst hEq; simp only [H_next, ↓reduceIte]; exact hGood_c
    have hmul_step : (25 * M + 25 * (M * M) + 160) * (numC - c) =
        (25 * M + 25 * (M * M) + 160) * (numC - (c + 1)) + (25 * M + 25 * (M * M) + 160) := by
      have hsub : numC - c = (numC - (c + 1)) + 1 := by wr_omega
      rw [hsub, Nat.mul_add, Nat.mul_one]
    have hmul_z : ((25 * M + 25 * (M * M) + 160 : ℕ) : ℤ) * ((numC : ℤ) - (c : ℤ)) =
        ((25 * M + 25 * (M * M) + 160 : ℕ) : ℤ) * ((numC : ℤ) - ((c + 1 : ℕ) : ℤ)) +
        ((25 * M + 25 * (M * M) + 160 : ℕ) : ℤ) := by push_cast; ring
    sep_apply (congrArg (fun n => stPtr ↦ n) hpriv_succ)
    sep_apply (congrArg (fun es => Assn.list outE (Wram.padList (capE + capE) (edgeCells es))) hedge_succ)
    sep_apply (congrArg (fun es => stPtr + 1 ↦ es.length) hedge_succ)
    sep_apply (congrArg (fun xs => Assn.list ovjPtr (Wram.padList capV xs)) hovj_succ)
    sep_apply (congrArg (fun xs => Assn.list oejPtr (Wram.padList capE xs)) hoej_succ)
    sep_apply hblk_merge
    sep_step -- d := 0
    · dsimp only [T_max, M] at hct_succ hmul_z ⊢
      push_cast at hmul_z ⊢; wr_linarith only [hct_succ, hmul_z]
    all_goals (dsimp only [T_max, M] at hsp_succ hinv_3 ⊢; wr_omega)
  · rw [loopRemSpace_end, Nat.add_zero] at hinv_3
    rw [loopRemSpace_end, Nat.zero_add, loopRemCost_end]
    sep_apply (show (stPtr ↦ privOff H_rep N C_R.n numC) =
      (stPtr ↦ (compactGraph C_R numC N embRfn H_rep).n) from rfl)
    sep_apply (show (stPtr + 1 ↦ (compactEdgesPrefix C_R N embRfn H_rep numC).length) =
      (stPtr + 1 ↦ (compactGraph C_R numC N embRfn H_rep).m) from rfl)
    sep_step

/-! ## Section 3: Phase 1 (`cylCompactPhase1`) keeping `origE` live -/

/-- Phase 1 of augmented replacement on relabeled `G_π` with `R = Finset.range nR`:
builds `cylPrefixMarks nR n`, incidence arrays, `C_R = G_π[R]` (retaining `origE`), `embR`,
and `Wram.compOff`. Returns `numC`. -/
wram_def cylCompactPhase1 (markP incP indP embP offP : ℕ) (g, n, m, nR, h1) {
  d0 := markP(nR, n, h1)
  hInc := h1 + n
  hInd := incP(g, hInc)
  hEmb := indP(g, h1, hInd)
  crN := mem[hInd]
  ov := hInd + 2 + m + m
  d1 := embP(ov, crN, hEmb)
  hOff := hEmb + n
  numC := offP(hInc, hInc + n + 1, n, h1, hOff)
  return numC
}

def cylPhase1Space (n m : ℕ) : ℕ :=
  n + (n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) + n +
    (n + (n + 1) + (m + m) + n + n + 1)

def cylPhase1Cost (n m : ℕ) : ℕ :=
  (n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) +
    (n + (n + 1) + (m + m) + n + n + 1) +
  (45 * n + 50) + Wram.incBuildCost n m + Wram.inducedSubgraphCost n m +
    (40 * n + 20) + Wram.compOffCost n m + 120

/-- Scratch blocks of `cylCompactPhase1` (everything except `C_R`, `origE`, `embR`, `L`, `N`). -/
def cylPhase1ScrAssn (h1 n m crM origELen numC startN : ℕ) : Assn :=
  let hInc := h1 + n
  let hInd := hInc + (n + 1 + (m + m) + (m + m))
  let hEmb := hInd + (1 + 1 + (m + m) + n + m + n)
  let hOff := hEmb + n
  Assn.block h1 n *
  Assn.block hInc (n + 1 + (m + m) + (m + m)) *
  Assn.block (hInd + 2 + (crM + crM)) (m + m - (crM + crM)) *
  Assn.block (hInd + 2 + (m + m)) n *
  Assn.block (hInd + 2 + (m + m) + n + origELen) (m - origELen) *
  Assn.block (hInd + 2 + (m + m) + n + m) n *
  Assn.block (hOff + n + (numC + 1)) (n - numC) *
  Assn.block (hOff + n + n + 1 + startN) (m + m - startN) *
  Assn.block (hOff + n + n + 1 + (m + m)) (n + n + 1)

theorem cylPhase1_collapse {h1 n m numC : ℕ} {C_R : Graph} {origE embR L : List ℕ}
    {N : ℕ → List ℕ}
    (hCRm : C_R.m ≤ m) (hOE : origE.length ≤ m) (hemb : embR.length = n)
    (hL : L.length = n) (hnc : numC ≤ n) (hstart : start N numC ≤ m + m) :
    let hInc := h1 + n
    let hInd := hInc + (n + 1 + (m + m) + (m + m))
    let hEmb := hInd + (1 + 1 + (m + m) + n + m + n)
    let hOff := hEmb + n
    cylPhase1ScrAssn h1 n m C_R.m origE.length numC (start N numC) *
    (hInd ↦ C_R.n) * (hInd + 1 ↦ C_R.m) * Assn.list (hInd + 2) (edgeCells C_R.edges) *
    Assn.list (hInd + 2 + (m + m) + n) origE *
    Assn.list hEmb embR *
    Assn.list hOff L * Assn.adj (hOff + n) (hOff + n + n + 1) numC N ≤
      Assn.block h1 (cylPhase1Space n m) := by
  intro hInc hInd hEmb hOff
  unfold cylPhase1ScrAssn cylPhase1Space
  dsimp only [hInc, hInd, hEmb, hOff]
  have hInd_blk : (hInd ↦ C_R.n) * (hInd + 1 ↦ C_R.m) * Assn.list (hInd + 2) (edgeCells C_R.edges) *
      Assn.block (hInd + 2 + (C_R.m + C_R.m)) (m + m - (C_R.m + C_R.m)) *
      Assn.block (hInd + 2 + (m + m)) n *
      Assn.list (hInd + 2 + (m + m) + n) origE *
      Assn.block (hInd + 2 + (m + m) + n + origE.length) (m - origE.length) *
      Assn.block (hInd + 2 + (m + m) + n + m) n ≤
      Assn.block hInd (1 + 1 + (m + m) + n + m + n) := by
    calc _ ≤ Assn.block hInd 1 * Assn.block (hInd + 1) 1 * Assn.block (hInd + 2) (C_R.m + C_R.m) *
              Assn.block (hInd + 2 + (C_R.m + C_R.m)) (m + m - (C_R.m + C_R.m)) *
              Assn.block (hInd + 2 + (m + m)) n *
              Assn.block (hInd + 2 + (m + m) + n) origE.length *
              Assn.block (hInd + 2 + (m + m) + n + origE.length) (m - origE.length) *
              Assn.block (hInd + 2 + (m + m) + n + m) n := by
            gcongr
            · exact pt_le_block _ _
            · exact pt_le_block _ _
            · exact Assn.list_le_block (length_edgeCells C_R.edges)
            · exact Assn.list_le_block rfl
      _ = Assn.block hInd (1 + 1 + (m + m) + n + m + n) := by
            rw [block_merge_eq rfl, block_merge_eq rfl, block_merge_eq (by wr_omega),
              block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
              block_merge_eq (by wr_omega)]
            exact congrArg (Assn.block hInd) (by wr_omega)
  have hOff_blk : Assn.list hOff L * Assn.adj (hOff + n) (hOff + n + n + 1) numC N *
      Assn.block (hOff + n + (numC + 1)) (n - numC) *
      Assn.block (hOff + n + n + 1 + start N numC) (m + m - start N numC) *
      Assn.block (hOff + n + n + 1 + (m + m)) (n + n + 1) ≤
      Assn.block hOff (n + (n + 1) + (m + m) + n + n + 1) := by
    let Gd : Graph := ⟨n, List.replicate m (0, 0)⟩
    have hGn : Gd.n = n := rfl
    have hGm : Gd.m = m := by simp [Gd, Graph.m]
    have h1 := compOffParts_le_block (h := hOff) (G := Gd) hL hnc (by rw [hGm]; exact hstart)
    rw [hGn, hGm] at h1
    refine le_trans (Assn.mul_le_mul_of_le h1 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block hOff) (by wr_omega))
  have hre : cylPhase1ScrAssn h1 n m C_R.m origE.length numC (start N numC) *
      (hInd ↦ C_R.n) * (hInd + 1 ↦ C_R.m) * Assn.list (hInd + 2) (edgeCells C_R.edges) *
      Assn.list (hInd + 2 + (m + m) + n) origE *
      Assn.list hEmb embR *
      Assn.list hOff L * Assn.adj (hOff + n) (hOff + n + n + 1) numC N =
      Assn.block h1 n * Assn.block hInc (n + 1 + (m + m) + (m + m)) *
      ((hInd ↦ C_R.n) * (hInd + 1 ↦ C_R.m) * Assn.list (hInd + 2) (edgeCells C_R.edges) *
        Assn.block (hInd + 2 + (C_R.m + C_R.m)) (m + m - (C_R.m + C_R.m)) *
        Assn.block (hInd + 2 + (m + m)) n *
        Assn.list (hInd + 2 + (m + m) + n) origE *
        Assn.block (hInd + 2 + (m + m) + n + origE.length) (m - origE.length) *
        Assn.block (hInd + 2 + (m + m) + n + m) n) *
      Assn.list hEmb embR *
      (Assn.list hOff L * Assn.adj (hOff + n) (hOff + n + n + 1) numC N *
        Assn.block (hOff + n + (numC + 1)) (n - numC) *
        Assn.block (hOff + n + n + 1 + start N numC) (m + m - start N numC) *
        Assn.block (hOff + n + n + 1 + (m + m)) (n + n + 1)) := by
    unfold cylPhase1ScrAssn; dsimp only [hInc, hInd, hEmb, hOff]; ac_rfl
  calc _ = _ := hre
    _ ≤ Assn.block h1 n * Assn.block hInc (n + 1 + (m + m) + (m + m)) *
            Assn.block hInd (1 + 1 + (m + m) + n + m + n) *
            Assn.block hEmb n *
            Assn.block hOff (n + (n + 1) + (m + m) + n + n + 1) := by
          gcongr; exact Assn.list_le_block hemb
    _ = Assn.block h1 (cylPhase1Space n m) := by
          unfold cylPhase1Space
          rw [block_merge_eq rfl,
              block_merge_eq (by dsimp only [hInc, hInd]; wr_omega),
              block_merge_eq (by dsimp only [hInc, hInd, hEmb]; wr_omega),
              block_merge_eq (by dsimp only [hInc, hInd, hEmb, hOff]; wr_omega)]

def cylCompactPhase1Spec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, nR, h1) args => ⨆ g : ℕ,
    ⌜args = [g, G.n, G.m, nR, h1] ∧ G.IsValid ∧ nR ≤ G.n ∧
      g + G.encode.length < 2 ^ w ∧
      h1 + cylPhase1Space G.n G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list g G.encode *
    Assn.free h1 (cylPhase1Space G.n G.m) *
    $ (cylPhase1Cost G.n G.m : ℤ)
  post := fun (G, nR, h1) args numC => ⨆ (g : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let M_R := cylPrefixMarks nR G.n
    let C_R := Wram.inducedGraph G M_R
    let origE := Wram.inducedOrigE G M_R
    let embRList := embRListStep (List.range nR) G.n nR
    let hInc := h1 + G.n
    let hInd := hInc + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let hEmb := hInd + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let hOff := hEmb + G.n
    ⌜args = [g, G.n, G.m, nR, h1] ∧
      Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N ∧
      start N numC ≤ G.m + G.m⌝ *
    Assn.list g G.encode *
    cylPhase1ScrAssn h1 G.n G.m C_R.m origE.length numC (start N numC) *
    (hInd ↦ C_R.n) * (hInd + 1 ↦ C_R.m) * Assn.list (hInd + 2) (edgeCells C_R.edges) *
    Assn.list (hInd + 2 + (G.m + G.m) + G.n) origE *
    Assn.list hEmb embRList *
    Assn.list hOff L * Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N

theorem cylCompactPhase1_meets {w : ℕ} {p : Program} {f markP incP indP embP offP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactPhase1 markP incP indP embP offP))
    (hmark : Meets w p markP ((cylMarkPrefixSpec w).withCost fun x _ => 45 * x.2 + 50))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hind : Meets w p indP ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hemb : Meets w p embP ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hcompOff : Meets w p offP ((Wram.compOffSpec w).withCost fun x _ => Wram.compOffCost x.1.n x.1.m)) :
    Meets w p f (cylCompactPhase1Spec w) := by
  sep_enter ⟨G, nR, h1⟩ with hG hnR hgFit hh1Fit hw2
  have hg2 : g + 1 + 1 < 2 ^ w := by have := graph_encode_length G; wr_omega
  wr_set M_R := cylPrefixMarks nR G.n
  wr_set C_R := Wram.inducedGraph G M_R
  wr_set origV := Wram.inducedOrigV G M_R
  wr_set origE := Wram.inducedOrigE G M_R
  have hMR_len : M_R.length = G.n := length_cylPrefixMarks hnR
  have hMR_set : Wram.markSet M_R = (Finset.range nR : Set ℕ) := markSet_cylPrefixMarks hnR
  have hOV_eq : origV = List.range nR := inducedOrigV_cylPrefixMarks hnR
  have hCR_n : C_R.n = nR := inducedGraph_cylPrefixMarks_n hnR
  have hCR_m_le : C_R.m ≤ G.m := by
    change (Wram.subGraph G _ _).m ≤ G.m; rw [Wram.subGraph_m]; exact Wram.subOrigE_length_le G _
  have hOE_le : origE.length ≤ G.m := Wram.subOrigE_length_le G _
  let u_m := G.n
  let u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  let u_emb := G.n
  let u_off := G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1
  have hsp : cylPhase1Space G.n G.m = u_m + (u_inc + (u_ind + (u_emb + u_off))) := by
    unfold cylPhase1Space; dsimp only [u_m, u_inc, u_ind, u_emb, u_off]; wr_omega
  sep_apply (congrArg (Assn.free h1) hsp)
  sep_apply free_split h1 u_m (u_inc + (u_ind + (u_emb + u_off)))
  sep_apply free_split (h1 + u_m) u_inc (u_ind + (u_emb + u_off))
  sep_apply free_split (h1 + u_m + u_inc) u_ind (u_emb + u_off)
  sep_apply free_split (h1 + u_m + u_inc + u_ind) u_emb u_off
  -- Step 1: `d0 := markP(nR, n, h1)`
  sep_step from (nR, G.n)
  sep_step -- hInc := h1 + n
  -- Step 2: `hInd := incP(g, hInc)`
  sep_apply (congrArg (fun a => Assn.free a u_inc) hhInc.symm)
  apply SE.pull_free_to_tank (a := hInc) (n := u_inc)
  sep_apply (show Assn.tank hInc u_inc = Assn.tank hInc (u_inc + 0) by simp)
  sep_step from (G, 0)
  have hhInd_eq : hInd = h1 + u_m + u_inc := by simp only [u_m, u_inc]; wr_omega
  -- Step 3: `hEmb := indP(g, h1, hInd)`
  sep_apply (congrArg (fun a => Assn.free a u_ind) hhInd_eq.symm)
  apply SE.pull_free_to_tank (a := hInd) (n := u_ind)
  sep_apply (show Assn.tank hInd u_ind = Assn.tank hInd (u_ind + 0) by simp)
  sep_step from (G, M_R, 0)
  have hhEmb_eq : hEmb = h1 + u_m + u_inc + u_ind := by simp only [u_ind]; wr_omega
  unfold Wram.subGraphAssn
  sep_apply Wram.list_encode_eq hInd C_R
  sep_step -- crN := mem[hInd]
  sep_step -- ov := hInd + 2 + m + m
  have hov_addr : ov = hInd + 1 + 1 + (G.m + G.m) := by wr_omega
  -- Step 4: `d1 := embP(ov, crN, hEmb)`
  sep_apply (show Assn.free (h1 + u_m + u_inc + u_ind) u_emb = Assn.list hEmb (List.replicate G.n 0) by
    rw [← hhEmb_eq]; rfl)
  sep_apply (congrArg (fun a => Assn.list a origV) hov_addr.symm)
  have hov_len : origV.length = C_R.n := by rw [hOV_eq, List.length_range, hCR_n]
  have hov_lt : ∀ i < origV.length, origV.getD i 0 < G.n := fun i hi => by
    rw [hOV_eq] at hi ⊢; rw [List.getD_eq_getElem _ _ hi, List.getElem_range]; simp at hi; wr_omega
  sep_step from (origV, G.n)
  sep_step -- hOff := hEmb + n
  have hhOff_eq : hOff = h1 + u_m + u_inc + u_ind + u_emb := by simp only [u_emb]; wr_omega
  -- Step 5: `numC := offP(...)`
  sep_apply Wram.incAssn_eq hInc (hInc + G.n + 1) (hInc + G.n + 1 + (G.m + G.m)) G
  sep_apply (congrArg (fun a => Assn.free a u_off) hhOff_eq.symm)
  apply SE.pull_free_to_tank (a := hOff) (n := u_off)
  unfold Wram.compOffSpec Wram.compOffAssn at hcompOff
  sep_step from (G, M_R, 0) with hComp hstartN
  -- Collapse scratch into `cylPhase1ScrAssn`.
  sep_apply (Wram.incAssn_eq hInc (hInc + G.n + 1) (hInc + G.n + 1 + (G.m + G.m)) G).symm
  sep_apply incAssn_le_block hG
  sep_apply (congrArg (fun a => Assn.list a origV) hov_addr)
  have hov_blk : Assn.list (hInd + 1 + 1 + (G.m + G.m)) origV *
      Assn.block (hInd + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) ≤
      Assn.block (hInd + 2 + (G.m + G.m)) G.n := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block _) (by wr_omega))
  sep_apply hov_blk
  sep_apply (Assn.list_le_block hMR_len : Assn.list h1 M_R ≤ Assn.block h1 G.n)
  have hscr_eq : Assn.block h1 G.n * Assn.block hInc u_inc *
      Assn.block (hInd + 1 + 1 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
      Assn.block (hInd + 2 + (G.m + G.m)) G.n *
      Assn.block (hInd + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
      Assn.block (hInd + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n *
      Assn.block (hOff + G.n + (numC + 1)) (G.n - numC) *
      Assn.block (hOff + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
      Assn.block (hOff + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) =
      cylPhase1ScrAssn h1 G.n G.m C_R.m origE.length numC (start N numC) := by
    unfold cylPhase1ScrAssn
    have ha1 : hInd + 1 + 1 + (C_R.m + C_R.m) = hInd + 2 + (C_R.m + C_R.m) := by wr_omega
    have ha2 : hInd + 1 + 1 + (G.m + G.m) + G.n + origE.length = hInd + 2 + (G.m + G.m) + G.n + origE.length := by wr_omega
    have ha3 : hInd + 1 + 1 + (G.m + G.m) + G.n + G.m = hInd + 2 + (G.m + G.m) + G.n + G.m := by wr_omega
    rw [ha1, ha2, ha3]
    simp only [hhInc, hhInd_eq, hhOff_eq, u_m, u_inc, u_ind, u_emb]
  have hcr : u_inc + u_ind + u_off + (45 * G.n + 50) + Wram.incBuildCost G.n G.m +
      Wram.inducedSubgraphCost G.n G.m + (40 * origV.length + 20) + Wram.compOffCost G.n G.m + 100 ≤
      cylPhase1Cost G.n G.m := by
    unfold cylPhase1Cost; dsimp only [u_inc, u_ind, u_off]; wr_omega
  sep_apply hscr_eq
  sep_apply (show Assn.tank (hInc + u_inc) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (show Assn.tank (hInd + u_ind) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (show Assn.tank (hOff + u_off) 0 = 1 by simp [Assn.tank, Assn.free])
  have hhInd_c : hInd = h1 + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by wr_omega
  have hhEmb_c : hEmb = h1 + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := by wr_omega
  have hhOff_c : hOff = h1 + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n := by wr_omega
  sep_apply (congrArg (fun a => (a ↦ C_R.n)) hhInd_c)
  sep_apply (congrArg (fun a => (a + 1 ↦ C_R.m)) hhInd_c)
  sep_apply (congrArg (fun a => Assn.list (a + 2) (edgeCells C_R.edges)) hhInd_c)
  sep_apply (congrArg (fun a => Assn.list a origE) (show hInd + 1 + 1 + (G.m + G.m) + G.n =
      h1 + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + 2 + (G.m + G.m) + G.n by wr_omega))
  sep_apply (congrArg (fun a => Assn.list a (embRListStep origV G.n origV.length)) hhEmb_c)
  sep_apply (show Assn.list (h1 + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)) (embRListStep origV G.n origV.length) =
      Assn.list (h1 + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)) (embRListStep (List.range nR) G.n nR) by
    rw [hOV_eq, List.length_range])
  sep_apply (congrArg (fun a => Assn.list a L) hhOff_c)
  sep_apply (congrArg (fun a => Assn.adj (a + G.n) (a + G.n + G.n + 1) numC N) hhOff_c)
  rw [hMR_set] at hComp
  sep_step -- return numC

/-! ## Section 4: `cylCompactEmitLift` (emitting `portsList`, `ownerVG`, `ownerEG`, `baseJtoG`, `LiftPtrs`) -/

/-- Finalize `J.n, J.m` at `stPtr + 3`, emit `portsList`, `ownerVG`, `ownerEG`, and `baseJtoG`
starting at `hpEnd`, write the 10-word `LiftPtrs` header `[gPtr, jPtr, omPtr, portsPtr, ovgPtr,
ovjPtr, oegPtr, oejPtr, basePtr, 0]` at `hdrPtr`, and return the final heap pointer. -/
wram_def cylCompactEmitLift (copyP emitPortsP emitOVGP emitOEGP w10P : ℕ)
    (gPtr, n, m, crM, origEPtr, stPtr, hOff, numC, omPtr, ovjPtr, oejPtr, hdrPtr) {
  jN := mem[stPtr]
  jM := mem[stPtr + 1]
  hpEnd := mem[stPtr + 2]
  jPtr := stPtr + 3
  mem[jPtr] := jN
  mem[jPtr + 1] := jM
  portsPtr := hpEnd
  pLen := emitPortsP(hOff + n, hOff + n + n + 1, numC, portsPtr)
  ovgPtr := portsPtr + pLen
  d1 := emitOVGP(hOff, n, numC, ovgPtr)
  oegPtr := ovgPtr + n
  d2 := emitOEGP(gPtr + 2, m, hOff, numC, oegPtr)
  basePtr := oegPtr + m
  d3 := copyP(origEPtr, basePtr, crM)
  endHp := basePtr + jM
  d4 := w10P(hdrPtr, gPtr, jPtr, omPtr, portsPtr, ovgPtr, ovjPtr, oegPtr, oejPtr, basePtr, 0)
  return endHp
}

def cylEmitLiftSpace (n m numC startN jM : ℕ) : ℕ :=
  (1 + numC + startN) + n + m + jM

def cylEmitLiftCost (n m crM numC startN : ℕ) : ℕ :=
  (100 * numC + 45 * startN + 60) + (45 * n + 25) + (85 * m + 25) +
    (17 * crM + 10) + 80 + 180

def cylCompactEmitLiftSpec (w : ℕ) :
    Spec (Graph × Graph × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (G, J, numC, L, N, origE, hpEnd, r) args =>
    ⨆ (gPtr : ℕ) (origEPtr : ℕ) (stPtr : ℕ) (hOff : ℕ) (omPtr : ℕ)
      (ovjPtr : ℕ) (oejPtr : ℕ) (hdrPtr : ℕ),
    let sp := cylEmitLiftSpace G.n G.m numC (start N numC) J.m
    ⌜args = [gPtr, G.n, G.m, origE.length, origEPtr, stPtr, hOff, numC, omPtr, ovjPtr, oejPtr, hdrPtr] ∧
      G.IsValid ∧ L.length = G.n ∧ numC ≤ G.n ∧ origE.length ≤ J.m ∧
      gPtr + G.encode.length < 2 ^ w ∧ origEPtr + origE.length < 2 ^ w ∧
      stPtr + 5 < 2 ^ w ∧ hOff + G.n + G.n + 1 + start N numC < 2 ^ w ∧
      omPtr < 2 ^ w ∧ ovjPtr < 2 ^ w ∧ oejPtr < 2 ^ w ∧
      hdrPtr + 10 < 2 ^ w ∧ J.n < 2 ^ w ∧ numC + 1 < 2 ^ w ∧
      hpEnd + sp + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list origEPtr origE *
    (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) *
    (stPtr + 3 ↦ 0) * (stPtr + 4 ↦ 0) *
    Assn.list hOff L * Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    Assn.free hdrPtr 10 *
    Assn.free hpEnd (sp + r) *
    $ (cylEmitLiftCost G.n G.m origE.length numC (start N numC) : ℤ)
  post := fun (G, J, numC, L, N, origE, hpEnd, r) args v =>
    ⨆ (gPtr : ℕ) (origEPtr : ℕ) (stPtr : ℕ) (hOff : ℕ) (omPtr : ℕ)
      (ovjPtr : ℕ) (oejPtr : ℕ) (hdrPtr : ℕ),
    let pLen := 1 + numC + start N numC
    let portsPtr := hpEnd
    let ovgPtr := portsPtr + pLen
    let oegPtr := ovgPtr + G.n
    let basePtr := oegPtr + G.m
    let endHp := basePtr + J.m
    let ptrs : LiftPtrs := ⟨gPtr, stPtr + 3, omPtr, portsPtr, ovgPtr, ovjPtr, oegPtr, oejPtr, basePtr, 0⟩
    ⌜args = [gPtr, G.n, G.m, origE.length, origEPtr, stPtr, hOff, numC, omPtr, ovjPtr, oejPtr, hdrPtr] ∧
      v = endHp⌝ *
    Assn.list gPtr G.encode *
    Assn.list origEPtr origE *
    Assn.block stPtr 3 *
    (stPtr + 3 ↦ J.n) * (stPtr + 4 ↦ J.m) *
    Assn.list hOff L * Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    Assn.list hdrPtr ptrs.toList *
    Assn.list portsPtr (encLists (cylPortsList numC N)) *
    Assn.list ovgPtr (cylOwnerVG L numC) *
    Assn.list oegPtr (cylOwnerEG G L numC) *
    Assn.list basePtr (cylBaseJtoG origE J.m) *
    Assn.free endHp r

theorem cylCompactEmitLift_meets {w : ℕ} {p : Program}
    {f copyP emitPortsP emitOVGP emitOEGP w10P : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactEmitLift copyP emitPortsP emitOVGP emitOEGP w10P))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hports : Meets w p emitPortsP ((cylEmitPortsListSpec w).withCost fun x _ => 100 * x.1 + 45 * start x.2 x.1 + 60))
    (hovg : Meets w p emitOVGP ((cylEmitOwnerVGSpec w).withCost fun x _ => 45 * x.1.length + 25))
    (hoeg : Meets w p emitOEGP ((cylEmitOwnerEGSpec w).withCost fun x _ => 85 * x.1.m + 25))
    (hw10 : Meets w p w10P ((cylWrite10Spec w).withCost fun _ _ => 80)) :
    Meets w p f (cylCompactEmitLiftSpec w) := by
  sep_enter ⟨G, J, numC, L, N, origE, hpEnd, r⟩ with
    hG hLlen hnumC_le hoe_le hgFit hoeFit hstFit hoffFit homFit hovjFit hoejFit hhdrFit hJnFit hncFit hhpFit hw1
  wr_set pLen := 1 + numC + start N numC
  have hhpFit' : hpEnd + pLen + G.n + G.m + J.m + r < 2 ^ w := by
    unfold cylEmitLiftSpace at hhpFit; dsimp only [pLen]; wr_omega
  have hsp_eq : cylEmitLiftSpace G.n G.m numC (start N numC) J.m + r =
      pLen + (G.n + (G.m + (origE.length + ((J.m - origE.length) + r)))) := by
    unfold cylEmitLiftSpace; dsimp only [pLen]; wr_omega
  sep_apply (congrArg (Assn.free hpEnd) hsp_eq)
  sep_apply free_split hpEnd pLen _
  sep_apply free_split (hpEnd + pLen) G.n _
  sep_apply free_split (hpEnd + pLen + G.n) G.m _
  sep_apply free_split (hpEnd + pLen + G.n + G.m) origE.length _
  sep_apply free_split (hpEnd + pLen + G.n + G.m + origE.length) (J.m - origE.length) r
  sep_step -- jN
  sep_step -- jM
  sep_step -- hpEnd
  sep_step -- jPtr
  sep_step -- mem[jPtr] := jN
  sep_step -- mem[jPtr + 1] := jM
  sep_step -- portsPtr := hpEnd
  sep_step from (numC, N) -- pLen := emitPortsP(...)
  have hpLen_eq : pLen_1 = pLen := hpLen_1
  subst hpLen_eq
  sep_step -- ovgPtr := portsPtr + pLen
  sep_step from (L, numC) -- d1 := emitOVGP(...)
  sep_step -- oegPtr := ovgPtr + n
  sep_apply Wram.list_encode_eq gPtr G
  have hge_fit : gPtr + 2 + G.m + G.m < 2 ^ w := by have := graph_encode_length G; wr_omega
  sep_step from (G, L, numC) -- d2 := emitOEGP(...)
  sep_apply (Wram.list_encode_eq gPtr G).symm
  sep_step -- basePtr := oegPtr + m
  sep_apply (show Assn.free (hpEnd + pLen + G.n + G.m) origE.length =
      Assn.list (hpEnd + pLen + G.n + G.m) (List.replicate origE.length 0) from rfl)
  sep_step from (origE, List.replicate origE.length 0) -- d3 := copyP(...)
  sep_apply (show Assn.list (hpEnd + pLen + G.n + G.m) origE *
      Assn.free (hpEnd + pLen + G.n + G.m + origE.length) (J.m - origE.length) =
      Assn.list (hpEnd + pLen + G.n + G.m) (cylBaseJtoG origE J.m) by
    unfold cylBaseJtoG Wram.padList Assn.free
    exact (Assn.list_append _ origE (List.replicate (J.m - origE.length) 0)).symm)
  sep_step -- endHp := basePtr + jM
  let ptrs : LiftPtrs := ⟨gPtr, stPtr + 3, omPtr, hpEnd, hpEnd + pLen, ovjPtr,
    hpEnd + pLen + G.n, oejPtr, hpEnd + pLen + G.n + G.m, 0⟩
  have hptrs_6 : oegPtr = ptrs.toList.getD 6 0 := by simp [ptrs, LiftPtrs.toList]; wr_omega
  have hptrs_8 : basePtr = ptrs.toList.getD 8 0 := by simp [ptrs, LiftPtrs.toList]; wr_omega
  have hptrs_all : ∀ v ∈ ptrs.toList, v < 2 ^ w := by
    simp only [ptrs, LiftPtrs.toList, List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> wr_omega
  sep_step from (ptrs.toList) -- d4 := w10P(...)
  have hst_blk : (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) ≤ Assn.block stPtr 3 := by
    calc _ ≤ Assn.block stPtr 1 * Assn.block (stPtr + 1) 1 * Assn.block (stPtr + 2) 1 := by
            gcongr <;> exact pt_le_block _ _
      _ = Assn.block stPtr 3 := by rw [block_merge_eq rfl, block_merge_eq rfl]
  sep_apply hst_blk
  have hfree_end : Assn.free (hpEnd + pLen + G.n + G.m + origE.length + (J.m - origE.length)) r =
      Assn.free (hpEnd + pLen + G.n + G.m + J.m) r := congrArg (fun a => Assn.free a r) (by wr_omega)
  sep_apply hfree_end
  sep_step -- return endHp
  · unfold cylEmitLiftCost; wr_omega

/-! ## Section 5: `cylCompactInit`, `cylCompactRunLoop`, `cylCompactPhase2`, and `cylCompactOnRelab` -/

/-- Phase 2a: bucket vertices/edges, initialize output buffer and set `mem[stPtr + 2] := hpLoop0`,
returning `stPtr`. -/
wram_def cylCompactInit (bucketP initOutP : ℕ)
    (e, n, m, crN, crM, crE, hOff, numC, hBk, m2) {
  h9 := bucketP(e, n, m, hOff, numC, hBk)
  stPtr := h9 + n
  nm2 := n * m2
  capV := n + nm2
  capE := m + nm2
  ovjPtr := stPtr + 5 + capE + capE
  oejPtr := ovjPtr + capV
  hp0 := initOutP(n, m, crN, crM, crE, stPtr, m2)
  mem[stPtr + 2] := oejPtr + capE
  return stPtr
}

/-- Phase 2b: invoke `cylCompactLoop` on the initialized buckets and output/ownership buffers. -/
wram_def cylCompactRunLoop (loopP : ℕ)
    (e, n, m, embR, hOff, numC, hBk, stPtr, ovjPtr, oejPtr) {
  n2 := n + n
  m2g := m + m
  h6 := hBk + n2
  h8 := h6 + numC + 2 + n + m2g
  h9 := h8 + numC + 2 + m
  d := loopP(e, hOff + n, hOff + n2 + 1, h6, h6 + numC + 2, h8, h8 + numC + 2,
             h9, embR, stPtr + 5, stPtr, ovjPtr, oejPtr, numC)
  return 0
}

/-- Phase 2 of augmented replacement: run `cylCompactInit` and `cylCompactRunLoop`, returning
`stPtr`. -/
wram_def cylCompactPhase2 (initP runLoopP : ℕ)
    (e, n, m, crN, crM, crE, embR, hOff, numC, hBk, m2) {
  stPtr := initP(e, n, m, crN, crM, crE, hOff, numC, hBk, m2)
  nm2 := n * m2
  capV := n + nm2
  capE := m + nm2
  ovjPtr := stPtr + 5 + capE + capE
  oejPtr := ovjPtr + capV
  d := runLoopP(e, n, m, embR, hOff, numC, hBk, stPtr, ovjPtr, oejPtr)
  return stPtr
}

def cylPhase2Space (M n m numC sp0 : ℕ) : ℕ :=
  let capV := n + n * (M * M)
  let capE := m + n * (M * M)
  bucketSpace n m numC + n + 3 + (2 + (capE + capE)) + capV + capE + sp0

def cylPhase2Cost (M n m crM numC ct0 : ℕ) : ℕ :=
  bucketCost n m numC + (17 * (crM + crM) + 80) +
    (ct0 + (25 * M + 25 * (M * M) + 180) * numC + 40) + 280

/-- Bundled bucket output assertion produced by `cylCompactInit` and consumed by `cylCompactRunLoop`. -/
def cylBucketOutAssn (hBk numC : ℕ) (G : Graph) (L : List ℕ) : Assn :=
  let h6 := hBk + (G.n + G.n)
  let h8 := h6 + (numC + 1 + 1 + G.n) + (G.m + G.m)
  Assn.block hBk (G.n + G.n) *
  Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
  Assn.block (hBk + (G.n + G.n) + (numC + 1 + 1 + G.n)) (G.m + G.m) *
  Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC))

/-- Bundled output/scratch heap of `cylCompactPhase2` (excluding the 5-word header at `stPtr`). -/
def cylPhase2OutAssn (hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd capV capE : ℕ)
    (J : Graph) (ovj oej : List ℕ) : Assn :=
  Assn.block hBk (stPtr - hBk) *
  Assn.list (stPtr + 3 + 2) (edgeCells J.edges) *
  Assn.block (stPtr + 3 + 2 + (J.m + J.m)) (capE + capE - (J.m + J.m)) *
  Assn.list ovjPtr ovj *
  Assn.block (ovjPtr + J.n) (capV - J.n) *
  Assn.list oejPtr oej *
  Assn.block (oejPtr + J.m) (capE - J.m) *
  Assn.block hpLoop0 (hpEnd - hpLoop0)

/-- Bundled live lift arrays (`portsList`, `ownerVG`, `ownerVJ`, `ownerEG`, `ownerEJ`, `baseJtoG`). -/
def cylLiftLiveAssn (hpEnd pLen gN gM ovjPtr oejPtr : ℕ)
    (ports : List (List ℕ)) (ovg ovj oeg oej base : List ℕ) : Assn :=
  Assn.list hpEnd (encLists ports) *
  Assn.list (hpEnd + pLen) ovg *
  Assn.list ovjPtr ovj *
  Assn.list (hpEnd + pLen + gN) oeg *
  Assn.list oejPtr oej *
  Assn.list (hpEnd + pLen + gN + gM) base

def cylCompactInitSpec (w M : ℕ) :
    Spec (Graph × Graph × ℕ × List ℕ × ℕ) where
  pre := fun (G, C_R, numC, L, hBk) args =>
    ⨆ (e : ℕ) (crE : ℕ) (hOff : ℕ),
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let initSp := bucketSpace G.n G.m numC + G.n + 3 + (2 + (capE + capE))
    ⌜args = [e, G.n, G.m, C_R.n, C_R.m, crE, hOff, numC, hBk, M * M] ∧
      G.IsValid ∧ C_R.m ≤ G.m ∧ L.length = G.n ∧ numC ≤ G.n ∧
      M * M < 2 ^ w ∧ 2 < 2 ^ w ∧
      hBk + initSp + capV + capE < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.list hOff L *
    Assn.free hBk initSp *
    $ ((bucketCost G.n G.m numC + (17 * (C_R.m + C_R.m) + 80) + 100 : ℕ) : ℤ)
  post := fun (G, C_R, numC, L, hBk) args stPtr =>
    ⨆ (e : ℕ) (crE : ℕ) (hOff : ℕ),
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let ovjPtr := stPtr + 3 + (2 + (capE + capE))
    let oejPtr := ovjPtr + capV
    let hpLoop0 := oejPtr + capE
    ⌜args = [e, G.n, G.m, C_R.n, C_R.m, crE, hOff, numC, hBk, M * M] ∧
      stPtr = hBk + bucketSpace G.n G.m numC + G.n⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.list hOff L *
    cylBucketOutAssn hBk numC G L *
    Assn.list (hBk + bucketSpace G.n G.m numC) (List.replicate G.n 0) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hpLoop0) *
    (stPtr + 3 ↦ 0) * (stPtr + 4 ↦ 0) *
    Assn.list (stPtr + 3 + 2) (Wram.padList (capE + capE) (edgeCells C_R.edges))

def cylCompactRunLoopSpec (w k : ℕ) (m : ℕ → ℕ) (M : ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × ℕ × ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, C_R, nR, numC, L, N, hBk, stPtr, ovjPtr, oejPtr, r) args =>
    ⨆ (e : ℕ) (embR : ℕ) (hOff : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let ct0 := loopRemCost T_max M k G L N numC 0
    let embRList := embRListStep (List.range nR) G.n nR
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let hpLoop0 := oejPtr + capE
    ⌜args = [e, G.n, G.m, embR, hOff, numC, hBk, stPtr, ovjPtr, oejPtr] ∧
      4 ≤ k ∧ G.IsValid ∧ nR ≤ G.n ∧ C_R.n = nR ∧ C_R.m ≤ G.m ∧
      Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N ∧
      (∀ c < numC, (N c).length < k) ∧
      stPtr = hBk + bucketSpace G.n G.m numC + G.n ∧
      ovjPtr = stPtr + 3 + (2 + (capE + capE)) ∧
      oejPtr = ovjPtr + capV ∧
      2 * k < 2 ^ w ∧ 2 < 2 ^ w ∧
      hOff + G.n + G.n + 1 < 2 ^ w ∧
      hpLoop0 + sp0 + r < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list embR embRList *
    Assn.list hOff L *
    Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    cylBucketOutAssn hBk numC G L *
    Assn.list (hBk + bucketSpace G.n G.m numC) (List.replicate G.n 0) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hpLoop0) *
    Assn.list (stPtr + 3 + 2) (Wram.padList (capE + capE) (edgeCells C_R.edges)) *
    Assn.free ovjPtr capV * Assn.free oejPtr capE *
    Assn.free hpLoop0 (sp0 + r) *
    $ ((ct0 + (25 * M + 25 * (M * M) + 180) * numC + 120 : ℕ) : ℤ)
  post := fun (G, C_R, nR, numC, L, N, hBk, stPtr, ovjPtr, oejPtr, r) args _ =>
    ⨆ (e : ℕ) (embR : ℕ) (hOff : ℕ) (H_rep : ℕ → Graph) (hpEnd : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let embRList := embRListStep (List.range nR) G.n nR
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let hpLoop0 := oejPtr + capE
    let J := compactGraph C_R numC N id H_rep
    ⌜args = [e, G.n, G.m, embR, hOff, numC, hBk, stPtr, ovjPtr, oejPtr] ∧
      hpLoop0 ≤ hpEnd ∧ hpEnd ≤ hpLoop0 + sp0 ∧
      J.n ≤ G.n + G.n * M ∧ J.n ≤ capV ∧ J.m ≤ capE ∧
      ∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list embR embRList *
    Assn.list hOff L *
    Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) *
    cylPhase2OutAssn hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd capV capE J
      (cylOwnerVJ C_R.n numC N H_rep) (cylOwnerEJ C_R.m numC H_rep) *
    Assn.free hpEnd r

def cylCompactPhase2Spec (w k : ℕ) (m : ℕ → ℕ) (M : ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × ℕ × ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (G, C_R, nR, numC, L, N, hBk, r) args =>
    ⨆ (e : ℕ) (crE : ℕ) (embR : ℕ) (hOff : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let ct0 := loopRemCost T_max M k G L N numC 0
    let embRList := embRListStep (List.range nR) G.n nR
    ⌜args = [e, G.n, G.m, C_R.n, C_R.m, crE, embR, hOff, numC, hBk, M * M] ∧
      4 ≤ k ∧ G.IsValid ∧ nR ≤ G.n ∧ C_R.n = nR ∧ C_R.m ≤ G.m ∧
      Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N ∧
      (∀ c < numC, (N c).length < k) ∧
      2 * k < 2 ^ w ∧ M * M < 2 ^ w ∧ 2 < 2 ^ w ∧
      hOff + G.n + G.n + 1 < 2 ^ w ∧
      hBk + cylPhase2Space M G.n G.m numC sp0 + r < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.list embR embRList *
    Assn.list hOff L *
    Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    Assn.free hBk (cylPhase2Space M G.n G.m numC sp0 + r) *
    $ (cylPhase2Cost M G.n G.m C_R.m numC ct0 : ℤ)
  post := fun (G, C_R, nR, numC, L, N, hBk, r) args stPtr =>
    ⨆ (e : ℕ) (crE : ℕ) (embR : ℕ) (hOff : ℕ) (H_rep : ℕ → Graph)
      (ovjPtr : ℕ) (oejPtr : ℕ) (hpLoop0 : ℕ) (hpEnd : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let embRList := embRListStep (List.range nR) G.n nR
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let J := compactGraph C_R numC N id H_rep
    ⌜args = [e, G.n, G.m, C_R.n, C_R.m, crE, embR, hOff, numC, hBk, M * M] ∧
      stPtr = hBk + bucketSpace G.n G.m numC + G.n ∧
      ovjPtr = stPtr + 3 + (2 + (capE + capE)) ∧
      oejPtr = ovjPtr + capV ∧
      hpLoop0 = oejPtr + capE ∧
      hpLoop0 ≤ hpEnd ∧ hpEnd ≤ hpLoop0 + sp0 ∧
      J.n ≤ G.n + G.n * M ∧ J.n ≤ capV ∧ J.m ≤ capE ∧
      ∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.list embR embRList *
    Assn.list hOff L *
    Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) *
    (stPtr + 3 ↦ 0) * (stPtr + 4 ↦ 0) *
    cylPhase2OutAssn hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd capV capE J
      (cylOwnerVJ C_R.n numC N H_rep) (cylOwnerEJ C_R.m numC H_rep) *
    Assn.free hpEnd r

/-- Phase 2 + Lift-emission: run `cylCompactPhase2` and `cylCompactEmitLift`, returning `endHp`. -/
wram_def cylCompactPhase23 (ph2P emitLiftP : ℕ)
    (gPtr, n, m, crN, crM, crE, origEPtr, hEmb, hOff, numC, omPtr, hdrPtr, hBk, m2) {
  stPtr := ph2P(gPtr + 2, n, m, crN, crM, crE, hEmb, hOff, numC, hBk, m2)
  nm2 := n * m2
  capV := n + nm2
  capE := m + nm2
  ovjPtr := stPtr + 5 + capE + capE
  oejPtr := ovjPtr + capV
  endHp := emitLiftP(gPtr, n, m, crM, origEPtr, stPtr, hOff, numC, omPtr, ovjPtr, oejPtr, hdrPtr)
  return endHp
}

def cylPhase23ScrAssn (hBk stPtr jEncLen ovjPtr capV jN oejPtr capE jM hpLoop0 hpEnd : ℕ) : Assn :=
  Assn.block hBk (stPtr + 3 - hBk) *
  Assn.block (stPtr + 3 + jEncLen) (ovjPtr - (stPtr + 3 + jEncLen)) *
  Assn.block (ovjPtr + jN) (capV - jN) *
  Assn.block (oejPtr + jM) (capE - jM) *
  Assn.block hpLoop0 (hpEnd - hpLoop0)

def cylCompactPhase23Spec (w k : ℕ) (m : ℕ → ℕ) (M : ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (G, C_R, nR, numC, L, N, origE, hBk, r) args =>
    ⨆ (gPtr : ℕ) (crE : ℕ) (origEPtr : ℕ) (hEmb : ℕ) (hOff : ℕ) (omPtr : ℕ) (hdrPtr : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let ct0 := loopRemCost T_max M k G L N numC 0
    let embRList := embRListStep (List.range nR) G.n nR
    let capE := G.m + G.n * (M * M)
    let u_ph2 := cylPhase2Space M G.n G.m numC sp0
    let u_emitMax := cylEmitLiftSpace G.n G.m numC (start N numC) capE
    ⌜args = [gPtr, G.n, G.m, C_R.n, C_R.m, crE, origEPtr, hEmb, hOff, numC, omPtr, hdrPtr, hBk, M * M] ∧
      4 ≤ k ∧ G.IsValid ∧ nR ≤ G.n ∧ C_R.n = nR ∧ C_R.m ≤ G.m ∧ origE.length = C_R.m ∧
      Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N ∧
      (∀ c < numC, (N c).length < k) ∧
      gPtr + G.encode.length < 2 ^ w ∧
      origEPtr + origE.length < 2 ^ w ∧
      hOff + G.n + G.n + 1 + start N numC < 2 ^ w ∧
      omPtr < 2 ^ w ∧ hdrPtr + 10 < 2 ^ w ∧
      2 * k < 2 ^ w ∧ M * M < 2 ^ w ∧ 2 < 2 ^ w ∧
      hBk + (u_ph2 + u_emitMax) + r < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.list origEPtr origE *
    Assn.list hEmb embRList *
    Assn.list hOff L *
    Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    Assn.free hdrPtr 10 *
    Assn.free hBk ((u_ph2 + u_emitMax) + r) *
    $ ((cylPhase2Cost M G.n G.m C_R.m numC ct0 +
        cylEmitLiftCost G.n G.m C_R.m numC (start N numC) + 100 : ℕ) : ℤ)
  post := fun (G, C_R, nR, numC, L, N, origE, hBk, r) args v =>
    ⨆ (gPtr : ℕ) (crE : ℕ) (origEPtr : ℕ) (hEmb : ℕ) (hOff : ℕ) (omPtr : ℕ) (hdrPtr : ℕ)
      (H_rep : ℕ → Graph) (stPtr : ℕ) (ovjPtr : ℕ) (oejPtr : ℕ) (hpLoop0 : ℕ) (hpEnd : ℕ),
    let T_max := rmMaxBudget T_rm k
    let sp0 := loopRemSpace T_max M k G L N numC 0
    let embRList := embRListStep (List.range nR) G.n nR
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let J := compactGraph C_R numC N id H_rep
    let pLen := 1 + numC + start N numC
    let ptrs : LiftPtrs := ⟨gPtr, stPtr + 3, omPtr, hpEnd, hpEnd + pLen, ovjPtr,
      hpEnd + pLen + G.n, oejPtr, hpEnd + pLen + G.n + G.m, 0⟩
    ⌜args = [gPtr, G.n, G.m, C_R.n, C_R.m, crE, origEPtr, hEmb, hOff, numC, omPtr, hdrPtr, hBk, M * M] ∧
      stPtr = hBk + bucketSpace G.n G.m numC + G.n ∧
      ovjPtr = stPtr + 3 + (2 + (capE + capE)) ∧
      oejPtr = ovjPtr + capV ∧
      hpLoop0 = oejPtr + capE ∧
      hpLoop0 ≤ hpEnd ∧ hpEnd ≤ hpLoop0 + sp0 ∧
      J.n ≤ G.n + G.n * M ∧ J.n ≤ capV ∧ J.m ≤ capE ∧ origE.length ≤ J.m ∧
      v = hpEnd + pLen + G.n + G.m + J.m ∧
      ∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)⌝ *
    Assn.list gPtr G.encode *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.list origEPtr origE *
    Assn.list hEmb embRList *
    Assn.list hOff L *
    Assn.adj (hOff + G.n) (hOff + G.n + G.n + 1) numC N *
    Assn.list hdrPtr ptrs.toList *
    cylPhase23ScrAssn hBk stPtr J.encode.length ovjPtr capV J.n oejPtr capE J.m hpLoop0 hpEnd *
    Assn.list (stPtr + 3) J.encode *
    cylLiftLiveAssn hpEnd pLen G.n G.m ovjPtr oejPtr
      (cylPortsList numC N) (cylOwnerVG L numC) (cylOwnerVJ C_R.n numC N H_rep)
      (cylOwnerEG G L numC) (cylOwnerEJ C_R.m numC H_rep) (cylBaseJtoG origE J.m) *
    Assn.free v r

/-- Run augmented replacement on relabeled `(G_π, Ω')` with `R = Finset.range nR` (`nR ≤ G_π.n`),
returning the final heap pointer `endHp` and storing the 10-word `LiftPtrs` header at `hdrPtr`. -/
wram_def cylCompactOnRelab (ph1P ph23P : ℕ)
    (gPtr, omPtr, nR, m2, hdrPtr, hp) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  numC := ph1P(gPtr, n, m, nR, hp)
  n2 := n + n
  m2g := m + m
  hInd := hp + n2 + 1 + m2g + m2g
  hEmb := hInd + 2 + m2g + n2 + m
  hOff := hEmb + n
  hBk := hOff + n2 + n2 + m2g + 2
  crN := mem[hInd]
  crM := mem[hInd + 1]
  endHp := ph23P(gPtr, n, m, crN, crM, hInd + 2, hInd + 2 + m2g + n, hEmb, hOff, numC, omPtr, hdrPtr, hBk, m2)
  return endHp
}

/-- Combined `AlmostLinear` space and time budget for `cylCompactOnRelab` given `m`, `T_rm`, `k`, `N`. -/
noncomputable def cylCompactOnRelabBudget (m : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) (k N : ℕ) : ℕ :=
  let M := compactOrderBound m k
  sumBudget (rmMaxBudget T_rm k) k N +
  (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (N + 1)

theorem cylCompactOnRelabBudget_almostLinear {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    (hm : Computable m) (hT : AlmostLinear T_rm) :
    AlmostLinear (cylCompactOnRelabBudget m T_rm) := by
  have hsum : AlmostLinear (fun k N => sumBudget (rmMaxBudget T_rm k) k N) :=
    sumBudget_almostLinear (rmMaxBudget_almostLinear hT) Computable.id
  have hM : Computable (compactOrderBound m) := computable_compactOrderBound hm
  have hM2 : Computable (fun k => compactOrderBound m k * compactOrderBound m k) :=
    Primrec.nat_mul.to_comp.comp hM hM
  have hk2 : Computable (fun k : ℕ => k * k) := Primrec.nat_mul.to_comp.comp Computable.id Computable.id
  have hadd : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable (fun k => f k + g k) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hcoeff : Computable (fun k => 800 * (compactOrderBound m k * compactOrderBound m k) +
      700 * compactOrderBound m k + 200 * (k * k) + 900 * k + 4500) :=
    hadd (hadd (hadd (hadd
      (Primrec.nat_mul.to_comp.comp (Computable.const 800) hM2)
      (Primrec.nat_mul.to_comp.comp (Computable.const 700) hM))
      (Primrec.nat_mul.to_comp.comp (Computable.const 200) hk2))
      (Primrec.nat_mul.to_comp.comp (Computable.const 900) Computable.id))
      (Computable.const 4500)
  have hlin : AlmostLinear (fun k N =>
      (800 * (compactOrderBound m k * compactOrderBound m k) +
        700 * compactOrderBound m k + 200 * (k * k) + 900 * k + 4500) * (N + 1)) := by
    refine AlmostLinear.of_le (fun k N => ?_) (AlmostLinear.linear hcoeff hcoeff)
    rw [Nat.mul_add, Nat.mul_one]
  refine AlmostLinear.of_le (fun k N => ?_) (AlmostLinear.add hsum hlin)
  unfold cylCompactOnRelabBudget; dsimp only
  have h1 : 800 * compactOrderBound m k * compactOrderBound m k =
      800 * (compactOrderBound m k * compactOrderBound m k) := by ring
  have h2 : 200 * k * k = 200 * (k * k) := by ring
  rw [h1, h2]

/-- Opaque scratch assertion for `cylCompactOnRelab` (everything in `[hp, endHp)` except `J.encode`
and the 6 live `LiftInputData` arrays). -/
def cylCompactScrAssn (hp hBk stPtr jEncLen ovjPtr capV jN oejPtr capE jM hpLoop0 hpEnd : ℕ) : Assn :=
  Assn.block hp (hBk - hp) *
  Assn.block hBk (stPtr + 3 - hBk) *
  Assn.block (stPtr + 3 + jEncLen) (ovjPtr - (stPtr + 3 + jEncLen)) *
  Assn.block (ovjPtr + jN) (capV - jN) *
  Assn.block (oejPtr + jM) (capE - jM) *
  Assn.block hpLoop0 (hpEnd - hpLoop0)

/-- All live arrays + scratch allocated by `cylCompactOnRelab` inside `[hp, endHp)` collapse
into a single `Assn.block hp (endHp - hp)`. -/
theorem cylCompactScr_collapse {hp hBk stPtr ovjPtr capV oejPtr capE hpLoop0 hpEnd endHp : ℕ}
    {G J : Graph} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} {origE : List ℕ}
    {ovj oej : List ℕ}
    (h1 : hp ≤ hBk) (h2 : hBk ≤ stPtr + 3)
    (h3 : stPtr + 3 + J.encode.length ≤ ovjPtr)
    (h4 : ovjPtr + capV = oejPtr) (h5 : oejPtr + capE = hpLoop0)
    (h6 : hpLoop0 ≤ hpEnd)
    (hovj_len : ovj.length = J.n) (hJn_le : J.n ≤ capV)
    (hoej_len : oej.length = J.m) (hJm_le : J.m ≤ capE)
    (hL_len : L.length = G.n) (hoe_le : origE.length ≤ J.m)
    (hend : endHp = hpEnd + (1 + numC + start N numC) + G.n + G.m + J.m) :
    let pLen := 1 + numC + start N numC
    cylCompactScrAssn hp hBk stPtr J.encode.length ovjPtr capV J.n oejPtr capE J.m hpLoop0 hpEnd *
    Assn.list (stPtr + 3) J.encode *
    cylLiftLiveAssn hpEnd pLen G.n G.m ovjPtr oejPtr
      (cylPortsList numC N) (cylOwnerVG L numC) ovj (cylOwnerEG G L numC) oej (cylBaseJtoG origE J.m) ≤
      Assn.block hp (endHp - hp) := by
  intro pLen
  unfold cylCompactScrAssn cylLiftLiveAssn
  have hpLen_eq : (encLists (cylPortsList numC N)).length = pLen := length_cylPortsList_enc numC N
  have hovg_len : (cylOwnerVG L numC).length = G.n := by simp [cylOwnerVG, hL_len]
  have hoeg_len : (cylOwnerEG G L numC).length = G.m := by simp [cylOwnerEG]
  have hbase_len : (cylBaseJtoG origE J.m).length = J.m := Wram.length_padList hoe_le
  calc _ = Assn.block hp (hBk - hp) * Assn.block hBk (stPtr + 3 - hBk) *
            Assn.list (stPtr + 3) J.encode *
            Assn.block (stPtr + 3 + J.encode.length) (ovjPtr - (stPtr + 3 + J.encode.length)) *
            Assn.list ovjPtr ovj * Assn.block (ovjPtr + J.n) (capV - J.n) *
            Assn.list oejPtr oej * Assn.block (oejPtr + J.m) (capE - J.m) *
            Assn.block hpLoop0 (hpEnd - hpLoop0) *
            Assn.list hpEnd (encLists (cylPortsList numC N)) *
            Assn.list (hpEnd + pLen) (cylOwnerVG L numC) *
            Assn.list (hpEnd + pLen + G.n) (cylOwnerEG G L numC) *
            Assn.list (hpEnd + pLen + G.n + G.m) (cylBaseJtoG origE J.m) := by ac_rfl
    _ ≤ Assn.block hp (hBk - hp) * Assn.block hBk (stPtr + 3 - hBk) *
            Assn.block (stPtr + 3) J.encode.length *
            Assn.block (stPtr + 3 + J.encode.length) (ovjPtr - (stPtr + 3 + J.encode.length)) *
            Assn.block ovjPtr J.n * Assn.block (ovjPtr + J.n) (capV - J.n) *
            Assn.block oejPtr J.m * Assn.block (oejPtr + J.m) (capE - J.m) *
            Assn.block hpLoop0 (hpEnd - hpLoop0) *
            Assn.block hpEnd pLen *
            Assn.block (hpEnd + pLen) G.n *
            Assn.block (hpEnd + pLen + G.n) G.m *
            Assn.block (hpEnd + pLen + G.n + G.m) J.m := by
          gcongr
          · exact Assn.list_le_block rfl
          · exact Assn.list_le_block hovj_len
          · exact Assn.list_le_block hoej_len
          · exact Assn.list_le_block hpLen_eq
          · exact Assn.list_le_block hovg_len
          · exact Assn.list_le_block hoeg_len
          · exact Assn.list_le_block hbase_len
    _ = Assn.block hp (endHp - hp) := by
          rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block hp) (by wr_omega)

/-- Bundled pure properties produced by `cylCompactOnRelab` for `(G, Ω, nR)`. -/
structure CylCompactProps (m : ℕ → ℕ) (k M nR : ℕ) (G : Graph) (Ω : List ℕ) (J : Graph)
    (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) : Prop where
  jEq : J = compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep
  jValid : J.IsValid
  crN : (Wram.inducedGraph G (cylPrefixMarks nR G.n)).n = nR
  jN_le : J.n ≤ G.n + G.n * M
  jM_le : J.m ≤ G.m + G.n * (M * M)
  numC_le : numC ≤ G.n
  lLen : L.length = G.n
  origE_le : (Wram.inducedOrigE G (cylPrefixMarks nR G.n)).length ≤ J.m
  nLt_k : ∀ c < numC, (N c).length < k
  startN_le : start N numC ≤ G.m + G.m
  compOff : Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N
  goodAll : ∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)
  witness : Nonempty (CompactionWitness G Ω.toFinset k M J)
  assemblies :
    let C_R := Wram.inducedGraph G (cylPrefixMarks nR G.n)
    let origE := Wram.inducedOrigE G (cylPrefixMarks nR G.n)
    ∃ (ports : Fin numC → Finset ℕ) (P_G P_J : ∀ i : Fin numC, Piece (ports i))
      (A_G : EdgeAssembly G C_R (Finset.range nR) ports P_G)
      (A_J : EdgeAssembly J C_R (Finset.range nR) ports P_J),
      (∀ i, ports i = (N i.1).toFinset) ∧
      (∀ i, (P_G i).terminalFolio = (P_J i).terminalFolio) ∧
      (∀ i, (P_J i).IsCompactPiece) ∧
      (∀ s d R_J,
        (LiftInputData.mk G J C_R Ω (Finset.range nR) numC s d ports (cylPortsList numC N)
          P_G P_J A_G A_J (cylOwnerVG L numC) (cylOwnerVJ C_R.n numC N H_rep)
          (cylOwnerEG G L numC) (cylOwnerEJ C_R.m numC H_rep)
          (cylBaseJtoG origE J.m) R_J).ArraysValid)

def cylCompactOnRelabSpec (w : ℕ) (m : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × Graph × List ℕ × ℕ × ℕ) where
  pre := fun (k, G, Ω, nR, r) args => ⨆ (gPtr : ℕ) (omPtr : ℕ) (hdrPtr : ℕ) (hp : ℕ),
    let M := compactOrderBound m k
    let Ttot := cylCompactOnRelabBudget m T_rm k G.size
    ⌜args = [gPtr, omPtr, nR, M * M, hdrPtr, hp] ∧
      4 ≤ k ∧ (Society.mk G Ω).IsValid ∧ nR ≤ G.n ∧
      IsLinkedBag G Ω.toFinset (Finset.range nR) k ∧
      gPtr + G.encode.length < 2 ^ w ∧
      omPtr + (encList Ω).length < 2 ^ w ∧
      hdrPtr + 10 < 2 ^ w ∧
      hp + Ttot + r < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.free hdrPtr 10 *
    Assn.free hp (Ttot + r) *
    $ (Ttot : ℤ)
  post := fun (k, G, Ω, nR, r) args v =>
    ⨆ (gPtr : ℕ) (omPtr : ℕ) (hdrPtr : ℕ) (hp : ℕ)
      (J : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph)
      (hBk : ℕ) (stPtr : ℕ) (ovjPtr : ℕ) (oejPtr : ℕ) (hpLoop0 : ℕ) (hpEnd : ℕ),
    let M := compactOrderBound m k
    let C_R := Wram.inducedGraph G (cylPrefixMarks nR G.n)
    let origE := Wram.inducedOrigE G (cylPrefixMarks nR G.n)
    let capV := G.n + G.n * (M * M)
    let capE := G.m + G.n * (M * M)
    let pLen := 1 + numC + start N numC
    let ptrs : LiftPtrs := ⟨gPtr, stPtr + 3, omPtr, hpEnd, hpEnd + pLen, ovjPtr,
      hpEnd + pLen + G.n, oejPtr, hpEnd + pLen + G.n + G.m, 0⟩
    ⌜args = [gPtr, omPtr, nR, M * M, hdrPtr, hp] ∧
      CylCompactProps m k M nR G Ω J numC L N H_rep ∧
      J.n ≤ capV ∧ J.m ≤ capE ∧
      hp ≤ hBk ∧ hBk ≤ stPtr + 3 ∧ stPtr + 3 + J.encode.length ≤ ovjPtr ∧
      ovjPtr + capV = oejPtr ∧ oejPtr + capE = hpLoop0 ∧ hpLoop0 ≤ hpEnd ∧
      v = hpEnd + pLen + G.n + G.m + J.m ∧
      v ≤ hp + cylCompactOnRelabBudget m T_rm k G.size⌝ *
    Assn.list gPtr G.encode *
    Assn.list hdrPtr ptrs.toList *
    cylCompactScrAssn hp hBk stPtr J.encode.length ovjPtr capV J.n oejPtr capE J.m hpLoop0 hpEnd *
    Assn.list (stPtr + 3) J.encode *
    cylLiftLiveAssn hpEnd pLen G.n G.m ovjPtr oejPtr
      (cylPortsList numC N) (cylOwnerVG L numC) (cylOwnerVJ C_R.n numC N H_rep)
      (cylOwnerEG G L numC) (cylOwnerEJ C_R.m numC H_rep) (cylBaseJtoG origE J.m) *
    Assn.free v r

private lemma cylPhase2_to_ph23 {hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd capV capE pLen gN gM : ℕ}
    {J : Graph} {ports : List (List ℕ)} {ovg ovj oeg oej base : List ℕ}
    (hst : hBk ≤ stPtr)
    (hovj : ovjPtr = stPtr + 3 + (2 + (capE + capE))) :
    Assn.block stPtr 3 *
    (stPtr + 3 ↦ J.n) * (stPtr + 4 ↦ J.m) *
    cylPhase2OutAssn hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd capV capE J ovj oej *
    Assn.list hpEnd (encLists ports) *
    Assn.list (hpEnd + pLen) ovg *
    Assn.list (hpEnd + pLen + gN) oeg *
    Assn.list (hpEnd + pLen + gN + gM) base =
    cylPhase23ScrAssn hBk stPtr J.encode.length ovjPtr capV J.n oejPtr capE J.m hpLoop0 hpEnd *
    Assn.list (stPtr + 3) J.encode *
    cylLiftLiveAssn hpEnd pLen gN gM ovjPtr oejPtr ports ovg ovj oeg oej base := by
  unfold cylPhase2OutAssn cylPhase23ScrAssn cylLiftLiveAssn
  have hJenc_len : J.encode.length = 2 + (J.m + J.m) := by rw [graph_encode_length J]; wr_omega
  have hJenc : (stPtr + 3 ↦ J.n) * (stPtr + 4 ↦ J.m) * Assn.list (stPtr + 3 + 2) (edgeCells J.edges) =
      Assn.list (stPtr + 3) J.encode := by rw [Wram.list_encode_eq (stPtr + 3) J]
  have hbk_st : Assn.block hBk (stPtr - hBk) * Assn.block stPtr 3 = Assn.block hBk (stPtr + 3 - hBk) := by
    rw [block_merge_eq (by wr_omega)]; exact congrArg (Assn.block hBk) (by wr_omega)
  have hgap : Assn.block (stPtr + 3 + 2 + (J.m + J.m)) (capE + capE - (J.m + J.m)) =
      Assn.block (stPtr + 3 + J.encode.length) (ovjPtr - (stPtr + 3 + J.encode.length)) := by
    congr 1 <;> wr_omega
  rw [← hgap, ← hJenc, ← hbk_st]
  ac_rfl

private lemma cylPhase23_to_scr {hp hBk stPtr jEncLen ovjPtr capV jN oejPtr capE jM hpLoop0 hpEnd : ℕ} :
    Assn.block hp (hBk - hp) *
    cylPhase23ScrAssn hBk stPtr jEncLen ovjPtr capV jN oejPtr capE jM hpLoop0 hpEnd =
    cylCompactScrAssn hp hBk stPtr jEncLen ovjPtr capV jN oejPtr capE jM hpLoop0 hpEnd := by
  unfold cylPhase23ScrAssn cylCompactScrAssn; ac_rfl

private lemma cylCompactOnRelab_space_le {M k n m numC startN sp0 sumBudget_val : ℕ}
    (hnumC : numC ≤ n) (hstartN : startN ≤ m + m)
    (hsp0 : sp0 ≤ sumBudget_val + (trimSpace M + 5 * k + 2) * (n + m)) :
    let capV := n + n * (M * M)
    let capE := m + n * (M * M)
    cylPhase1Space n m + bucketSpace n m numC + n + 3 + (2 + (capE + capE)) +
      capV + capE + sp0 + cylEmitLiftSpace n m numC startN capE ≤
      sumBudget_val + (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (n + m + 1) := by
  dsimp only [cylPhase1Space, bucketSpace, cylEmitLiftSpace]
  have htrim : trimSpace M = 8 * (M * M) + 8 * M + 10 := by unfold trimSpace; ring
  have h800 : 800 * M * M = 800 * (M * M) := by ring
  have h200 : 200 * k * k = 200 * (k * k) := by ring
  rw [htrim] at hsp0
  rw [h800, h200]
  generalize M * M = M2 at hsp0 ⊢
  generalize k * k = k2
  wr_nlinarith

private lemma cylCompactOnRelab_cost_le {M k n m crM numC startN ct0 sumBudget_val : ℕ}
    (hcrM : crM ≤ m) (hnumC : numC ≤ n) (hstartN : startN ≤ m + m)
    (hct0 : ct0 ≤ sumBudget_val + (trimCost M + 130 * k * k + 600 * k + 450) * (n + m)) :
    cylPhase1Cost n m + bucketCost n m numC + (17 * (crM + crM) + 80) +
      (ct0 + (25 * M + 25 * (M * M) + 180) * numC + 40) +
      cylEmitLiftCost n m crM numC startN + 520 ≤
      sumBudget_val + (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (n + m + 1) := by
  dsimp only [cylPhase1Cost, bucketCost, cylEmitLiftCost, Wram.incBuildCost,
    Wram.inducedSubgraphCost, Wram.compOffCost, adjBuildCost]
  have htrim : trimCost M = 550 * (M * M) + 450 * M + 650 := by unfold trimCost; ring
  have h130 : 130 * k * k = 130 * (k * k) := by ring
  have h800 : 800 * M * M = 800 * (M * M) := by ring
  have h200 : 200 * k * k = 200 * (k * k) := by ring
  rw [htrim, h130] at hct0
  rw [h800, h200]
  generalize M * M = M2 at hct0 ⊢
  generalize k * k = k2 at hct0 ⊢
  wr_nlinarith

private lemma embRListStep_range_getD {nR n x : ℕ} (hnR : nR ≤ n) (hx : x < nR) :
    (embRListStep (List.range nR) n nR).getD x 0 = x := by
  have hnd : (List.range nR).Nodup := List.nodup_range
  have hlt : ∀ i < (List.range nR).length, (List.range nR).getD i 0 < n := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi, List.getElem_range]; simp at hi; wr_omega
  have hget := embRListStep_getD_of_nodup hnd hlt (r := nR) (by simp) hx
  rw [List.getD_eq_getElem (List.range nR) 0 (by rw [List.length_range]; exact hx), List.getElem_range] at hget
  exact hget

private lemma compOff_port_len_lt_k' {G : Graph} {Ω R : Finset ℕ} {k numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hLinked : IsLinkedBag G Ω R k) (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N) :
    ∀ c < numC, (N c).length < k := fun c hc => by
  obtain ⟨w, hw_lt, hwR, hLw⟩ := hComp.2.2.2.2.2.1 c hc
  have hsub : (N c).toFinset ⊆ omittedCompNbrs G R w := fun p hp => by
    obtain ⟨_, hpR, u, hu_lt, huR, hLu, hadj⟩ :=
      ((hComp.2.2.2.2.2.2.2 c hc).2 p).mp (List.mem_toFinset.mp hp)
    rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwR⟩]
    exact ⟨hpR, u, ⟨hu_lt, huR⟩,
      (hComp.2.2.2.2.1 w hw_lt hwR u hu_lt huR).mp (hLw.trans hLu.symm), hadj⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1] at hcard
  exact lt_of_le_of_lt hcard (hLinked.2.2.1 w hw_lt hwR)

private lemma cylCompactOnRelab_witness {m : ℕ → ℕ} {k nR numC : ℕ} {G : Graph} {Ω : List ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    (hG : G.IsValid) (hnR : nR ≤ G.n)
    (hLinked : IsLinkedBag G Ω.toFinset (Finset.range nR) k)
    (hComp : Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N)
    (hGoodAll : ∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)) :
    Nonempty (CompactionWitness G Ω.toFinset k (compactOrderBound m k)
      (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep)) := by
  wr_set M_R := cylPrefixMarks nR G.n
  wr_set C_R := Wram.inducedGraph G M_R
  have hJ_sub : compactGraph C_R numC N id H_rep =
      compactGraph C_R numC N (Wram.subNewId (Wram.markPred M_R)) H_rep := by
    unfold compactGraph compactEdgesPrefix; congr 1; congr 1
    refine List.flatMap_congr fun c hc => ?_
    have hc' : c < numC := List.mem_range.mp hc
    unfold mapRepEdges; refine List.map_congr_left fun e _ => ?_
    have hmv : ∀ v, mapRepVert N id c (privOff H_rep N C_R.n c) v =
        mapRepVert N (Wram.subNewId (Wram.markPred M_R)) c (privOff H_rep N C_R.n c) v := fun v => by
      unfold mapRepVert; split_ifs with hlt
      · have hmem : (N c).getD v 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        have hxR : (N c).getD v 0 < nR := Finset.mem_range.mp (((hComp.2.2.2.2.2.2.2 c hc').2 _).mp hmem).2.1
        exact (subNewId_cylPrefixMarks hnR (le_of_lt hxR)).symm
      · rfl
    rw [hmv e.1, hmv e.2]
  rw [hJ_sub]
  exact compactGraph_witness hG (length_cylPrefixMarks hnR) (markSet_cylPrefixMarks hnR) hLinked hComp
    (fun c hc => (hGoodAll c hc).1) (fun c hc => (hGoodAll c hc).2.1)
    (fun c hc => (hGoodAll c hc).2.2.1) (fun c hc => (hGoodAll c hc).2.2.2.1)
    (fun c hc => (hGoodAll c hc).2.2.2.2)

private lemma cylCompact_embR_congr {G C_R : Graph} {nR numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    {H_rep : ℕ → Graph} (hnR : nR ≤ G.n)
    (hComp : Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N) :
    compactGraph C_R numC N (fun x => (embRListStep (List.range nR) G.n nR).getD x 0) H_rep =
      compactGraph C_R numC N id H_rep := by
  have hemb_id : ∀ c < numC, ∀ x ∈ N c, (embRListStep (List.range nR) G.n nR).getD x 0 = x := fun c hc x hx =>
    embRListStep_range_getD hnR (Finset.mem_range.mp (((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx).2.1)
  unfold compactGraph compactEdgesPrefix; congr 1; congr 1
  refine List.flatMap_congr fun c hc => ?_
  have hc' : c < numC := List.mem_range.mp hc
  unfold mapRepEdges; refine List.map_congr_left fun e _ => ?_
  have hmv : ∀ v, mapRepVert N (fun x => (embRListStep (List.range nR) G.n nR).getD x 0) c
        (privOff H_rep N C_R.n c) v =
      mapRepVert N id c (privOff H_rep N C_R.n c) v := fun v => by
    unfold mapRepVert; split_ifs with hlt
    · exact hemb_id c hc' _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
    · rfl
  rw [hmv e.1, hmv e.2]

private lemma cylPhase2_merge_bk {hBk h6 h8 h9 stPtr numC : ℕ} {G : Graph} {L lid' : List ℕ}
    (hlid : lid'.length = G.n) (hL : L.length = G.n)
    (hh6 : h6 = hBk + (G.n + G.n))
    (hh8 : h8 = hBk + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m))
    (hh9 : h9 = hBk + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) + (numC + 1 + 1 + G.m))
    (hst : stPtr = h9 + G.n) :
    Assn.block hBk (G.n + G.n) *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.block (hBk + (G.n + G.n) + (numC + 1 + 1 + G.n)) (G.m + G.m) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list h9 lid' ≤ Assn.block hBk (stPtr - hBk) := by
  have _ := hL
  have hvp_keys : ∀ x ∈ vertPairs L G.n numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; dsimp only; split_ifs <;> wr_omega
  have hep_keys : ∀ x ∈ edgePairs G L numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; dsimp only [edgeOwner]; split_ifs <;> wr_omega
  have ha1 : Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) ≤
      Assn.block h6 (numC + 1 + 1 + G.n) :=
    adj_le_block (by wr_omega) (by rw [start_adjOf_eq hvp_keys]; simp [vertPairs])
  have ha2 : Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) ≤
      Assn.block h8 (numC + 1 + 1 + G.m) :=
    adj_le_block (by wr_omega) (by rw [start_adjOf_eq hep_keys]; simp [edgePairs])
  calc _ ≤ Assn.block hBk (G.n + G.n) * Assn.block h6 (numC + 1 + 1 + G.n) *
            Assn.block (hBk + (G.n + G.n) + (numC + 1 + 1 + G.n)) (G.m + G.m) *
            Assn.block h8 (numC + 1 + 1 + G.m) *
            Assn.block h9 G.n := by gcongr; exact Assn.list_le_block hlid
    _ = Assn.block hBk (stPtr - hBk) := by
          rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block hBk) (by wr_omega)

private lemma cylPhase2_pack_out {hBk stPtr ovjPtr oejPtr hpEnd capV capE : ℕ}
    {J : Graph} {ovj oej : List ℕ}
    (hJn : ovj.length = J.n) (hJm : oej.length = J.m)
    (hJn_le : J.n ≤ capV) (hJm_le : J.m ≤ capE) :
    Assn.block hBk (stPtr - hBk) *
    Assn.list (stPtr + 3 + 2) (Wram.padList (capE + capE) (edgeCells J.edges)) *
    Assn.list ovjPtr (Wram.padList capV ovj) *
    Assn.list oejPtr (Wram.padList capE oej) *
    Assn.block (oejPtr + capE) (hpEnd - (oejPtr + capE)) ≤
    cylPhase2OutAssn hBk stPtr ovjPtr oejPtr (oejPtr + capE) hpEnd capV capE J ovj oej := by
  have h1 : Assn.list (stPtr + 3 + 2) (Wram.padList (capE + capE) (edgeCells J.edges)) ≤
      Assn.list (stPtr + 3 + 2) (edgeCells J.edges) *
        Assn.block (stPtr + 3 + 2 + (J.m + J.m)) (capE + capE - (J.m + J.m)) := by
    have hle := Wram.list_padList_le (stPtr + 3 + 2) (capE + capE) (xs := edgeCells J.edges)
      (by rw [length_edgeCells]; change J.m + J.m ≤ capE + capE; wr_omega)
    rwa [length_edgeCells] at hle
  have h2 : Assn.list ovjPtr (Wram.padList capV ovj) ≤
      Assn.list ovjPtr ovj * Assn.block (ovjPtr + J.n) (capV - J.n) := by
    have hle := Wram.list_padList_le ovjPtr capV (xs := ovj) (by wr_omega)
    rwa [hJn] at hle
  have h3 : Assn.list oejPtr (Wram.padList capE oej) ≤
      Assn.list oejPtr oej * Assn.block (oejPtr + J.m) (capE - J.m) := by
    have hle := Wram.list_padList_le oejPtr capE (xs := oej) (by wr_omega)
    rwa [hJm] at hle
  calc _ ≤ Assn.block hBk (stPtr - hBk) *
            (Assn.list (stPtr + 3 + 2) (edgeCells J.edges) *
              Assn.block (stPtr + 3 + 2 + (J.m + J.m)) (capE + capE - (J.m + J.m))) *
            (Assn.list ovjPtr ovj * Assn.block (ovjPtr + J.n) (capV - J.n)) *
            (Assn.list oejPtr oej * Assn.block (oejPtr + J.m) (capE - J.m)) *
            Assn.block (oejPtr + capE) (hpEnd - (oejPtr + capE)) := by gcongr
    _ = cylPhase2OutAssn hBk stPtr ovjPtr oejPtr (oejPtr + capE) hpEnd capV capE J ovj oej := by
          unfold cylPhase2OutAssn; ac_rfl

private lemma free_split4_init (a n1 n2 n3 n4 : ℕ) :
    Assn.free a (n1 + n2 + n3 + n4) =
      Assn.free a n1 * Assn.free (a + n1) n2 * Assn.free (a + n1 + n2) n3 *
        Assn.free (a + n1 + n2 + n3) n4 := by
  have h : n1 + n2 + n3 + n4 = n1 + (n2 + (n3 + n4)) := by wr_omega
  rw [h, free_split, free_split, free_split]
  simp only [mul_assoc, Nat.add_assoc]

theorem cylCompactInit_meets {w M : ℕ} {p : Program} {f bucketP initOutP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactInit bucketP initOutP))
    (hbucket : Meets w p bucketP (compactBucketSpec w))
    (hinit : Meets w p initOutP (compactInitOutSpec w M)) :
    Meets w p f (cylCompactInitSpec w M) := by
  sep_enter ⟨G, C_R, numC, L, hBk⟩ with hG hCRm hLlen hnumC hM2 hw2 hfit
  let capV := G.n + G.n * (M * M)
  let capE := G.m + G.n * (M * M)
  let u_bk := bucketSpace G.n G.m numC
  let u_out := 2 + (capE + capE)
  sep_apply free_split4_init hBk u_bk G.n 3 u_out
  sep_step from (G, L, numC, hBk) -- h9 := bucketP(...)
  have hh9_eq : h9 = hBk + u_bk := by simp only [u_bk, bucketSpace]; wr_linarith only [hh9]
  sep_step -- stPtr := h9 + n
  have hst_eq : stPtr = hBk + u_bk + G.n := by wr_linarith only [hstPtr, hh9_eq]
  have hnm2_lt : G.n * (M * M) < 2 ^ w := by wr_omega
  sep_step -- nm2 := n * m2
  sep_step -- capV := n + nm2
  sep_step -- capE := m + nm2
  sep_step -- ovjPtr := stPtr + 5 + capE + capE
  have hovj_eq : ovjPtr = stPtr + 3 + u_out := by dsimp only [u_out, capE]; wr_linarith only [hovjPtr, hcapE_1, hnm2]
  sep_step -- oejPtr := ovjPtr + capV
  sep_apply (congrArg (fun a => Assn.free a 3) hst_eq.symm)
  sep_apply (congrArg (fun a => Assn.free a u_out) (show hBk + u_bk + G.n + 3 = stPtr + 3 by wr_linarith only [hst_eq]))
  sep_step from (G, C_R, stPtr) -- hp0 := initOutP(...)
  sep_step -- mem[stPtr + 2] := oejPtr + capE
  sep_apply (show Assn.free (hBk + u_bk) G.n = Assn.list (hBk + u_bk) (List.replicate G.n 0) from rfl)
  have hbk_fold : Assn.block hBk (G.n + G.n) *
      Assn.adj (hBk + (G.n + G.n)) (hBk + (G.n + G.n) + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
      Assn.block (hBk + (G.n + G.n) + (numC + 1 + 1 + G.n)) (G.m + G.m) *
      Assn.adj (hBk + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m))
        (hBk + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) + numC + 2)
        (numC + 1) (adjOf (edgePairs G L numC)) =
      cylBucketOutAssn hBk numC G L := rfl
  sep_apply hbk_fold
  have hlp0_eq : ovjPtr + capV + capE = stPtr + 3 + (2 + (capE + capE)) + capV + capE := by
    dsimp only [u_out] at hovj_eq; wr_linarith only [hovj_eq]
  sep_apply (congrArg (fun a => stPtr + 2 ↦ a) hlp0_eq)
  sep_step -- return stPtr

theorem cylCompactRunLoop_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f loopP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactRunLoop loopP))
    (hloop : Meets w p loopP (cylCompactLoopSpec w k m (compactOrderBound m k) T_rm)) :
    Meets w p f (cylCompactRunLoopSpec w k m (compactOrderBound m k) T_rm) := by
  sep_enter ⟨G, C_R, nR, numC, L, N, hBk, stPtr, ovjPtr, oejPtr, r⟩ with
    hk4 hG hnR hCR_n hCR_m_le hComp hNlt_k hst_eq hovj_eq hoej_eq h2kFit hw2 hoffFit hfit
  have hM3 : 3 ≤ compactOrderBound m k := three_le_compactOrderBound m k
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hL_len : L.length = G.n := hComp.1
  generalize hM_def : compactOrderBound m k = M at hM3 hovj_eq hoej_eq hfit hloop ⊢
  have hGood_le : ∀ {c H}, GoodCompRep m G L N numC k c H → H.n ≤ M := fun h => hM_def ▸ h.2.2.1
  clear hM_def
  wr_set T_max := rmMaxBudget T_rm k
  generalize hemb_def : embRListStep (List.range nR) G.n nR = embRList
  have hemb_len : embRList.length = G.n := by rw [← hemb_def]; exact length_embRListStep _ G.n nR
  let capV := G.n + G.n * (M * M)
  let capE := G.m + G.n * (M * M)
  wr_set sp0 := loopRemSpace T_max M k G L N numC 0
  have hfit_all : hBk + bucketSpace G.n G.m numC + G.n + 3 + (2 + (capE + capE)) + capV + capE + sp0 + r < 2 ^ w := by
    dsimp only [capV, capE]; wr_linarith only [hst_eq, hovj_eq, hoej_eq, hfit]
  have hfit_lin : hBk + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) + (numC + 1 + 1 + G.m) +
      G.n + 3 + (2 + (capE + capE)) + capV + capE + sp0 + r < 2 ^ w := by
    unfold bucketSpace at hfit_all; wr_linarith only [hfit_all]
  sep_step -- n2 := n + n
  sep_step -- m2g := m + m
  sep_step -- h6 := hBk + n2
  sep_step -- h8 := h6 + numC + 2 + n + m2g
  sep_step -- h9 := h8 + numC + 2 + m
  have hh8_eq : h8 = hBk + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) := by
    wr_linarith only [hh8, hn2, hm2g]
  have hh9_eq : h9 = hBk + bucketSpace G.n G.m numC := by
    unfold bucketSpace; wr_linarith only [hh9, hh8_eq]
  unfold cylBucketOutAssn
  sep_apply (congrArg (fun a => Assn.adj a (a + numC + 2) (numC + 1) (adjOf (edgePairs G L numC))) hh8_eq.symm)
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G.n 0)) hh9_eq.symm)
  sep_apply (congrArg (fun a => Assn.adj (hOff + G.n) (hOff + a + 1) numC N)
    (show G.n + G.n = n2 by wr_linarith only [hn2]))
  have hN_emb : ∀ c < numC, ∀ x ∈ N c, x < embRList.length := fun c hc x hx => by
    rw [hemb_len]; exact (((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx).1
  have hcapV_ge : G.n + numC * M ≤ capV := by
    have h1 : numC * M ≤ G.n * (M * M) := Nat.mul_le_mul hnumC_le (Nat.le_mul_of_pos_right M (by wr_linarith only [hM3]))
    dsimp only [capV]; wr_linarith only [h1]
  have hcapE_ge : G.m + numC * (M * M) ≤ capE := by
    have h1 : numC * (M * M) ≤ G.n * (M * M) := Nat.mul_le_mul_right _ hnumC_le
    dsimp only [capE]; wr_linarith only [h1]
  have hGnM_lt : G.n + numC * M < 2 ^ w := by wr_linarith only [hcapV_ge, hfit_all]
  have hnc1_lt : numC + 1 < 2 ^ w := by wr_linarith only [hnumC_le, hw2, hfit_all]
  have hovj_fit : ovjPtr + capV < 2 ^ w := by dsimp only [capV, capE] at hfit ⊢; wr_omega
  have hoej_fit : oejPtr + capE < 2 ^ w := by dsimp only [capE] at hfit ⊢; wr_omega
  have hcapE_fit : capE < 2 ^ w := by dsimp only [capE] at hfit ⊢; wr_omega
  have hhp0_fit : oejPtr + capE + sp0 + r < 2 ^ w := hfit
  have hoff_n2_fit : hOff + n2 + 1 < 2 ^ w := by wr_linarith only [hoffFit, hn2]
  sep_step from (G, C_R, Finset.range nR, numC, L, N, List.replicate G.n 0, embRList,
      capV, capE, oejPtr + capE, r)
    with hlidEnd hGoodAll hhpEnd_lo hhpEnd_hi
  have hJ_congr : compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep =
      compactGraph C_R numC N id H_rep := by
    rw [← hemb_def]; exact cylCompact_embR_congr hnR hComp
  generalize hJ_def : compactGraph C_R numC N id H_rep = J
  rw [hJ_def] at hJ_congr
  sep_apply (congrArg (fun g0 : Graph => Assn.list (stPtr + 3 + 2) (Wram.padList (capE + capE) (edgeCells g0.edges))) hJ_congr)
  sep_apply (congrArg (fun g0 : Graph => (stPtr ↦ g0.n)) hJ_congr)
  sep_apply (congrArg (fun g0 : Graph => (stPtr + 1 ↦ g0.m)) hJ_congr)
  have hJn_eq : J.n = privOff H_rep N C_R.n numC := by rw [← hJ_def]; rfl
  have hJm_eq : J.m = (compactEdgesPrefix C_R N id H_rep numC).length := by rw [← hJ_def]; rfl
  have hJn_le_M : J.n ≤ G.n + G.n * M := by
    have h1 := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := M) (c := numC)
      (fun i hi => hGood_le (hGoodAll i hi))
    have h2 : numC * M ≤ G.n * M := Nat.mul_le_mul_right M hnumC_le
    wr_linarith only [hJn_eq, h1, h2, hCR_n, hnR]
  have hJm_le_capE : J.m ≤ capE := by
    have h1 := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := id) (H_rep := H_rep)
      (M := M) (c := numC) (fun i hi => ⟨(hGoodAll i hi).1, hGood_le (hGoodAll i hi)⟩)
    wr_linarith only [hJm_eq, h1, hCR_m_le, hcapE_ge]
  have hJn_le_capV : J.n ≤ capV := by
    have h1 : G.n * M ≤ G.n * (M * M) := Nat.mul_le_mul_left G.n (Nat.le_mul_of_pos_right M (by wr_linarith only [hM3]))
    dsimp only [capV]; wr_linarith only [hJn_le_M, h1]
  have hovj_len : (cylOwnerVJ C_R.n numC N H_rep).length = J.n := by rw [length_cylOwnerVJ, hJn_eq]
  have hoej_len : (cylOwnerEJ C_R.m numC H_rep).length = J.m := by
    rw [length_cylOwnerEJ, ← cylEdgeOff_eq_length C_R N id H_rep numC, hJm_eq]
  sep_apply cylPhase2_merge_bk hlidEnd hL_len rfl hh8_eq (by unfold bucketSpace at hh9_eq; wr_linarith only [hh9_eq])
    (by wr_linarith only [hst_eq, hh9_eq])
  sep_apply cylPhase2_pack_out hovj_len hoej_len hJn_le_capV hJm_le_capE
  sep_apply (congrArg (fun a => Assn.adj (hOff + G.n) (hOff + a + 1) numC N)
    (show n2 = G.n + G.n by wr_linarith only [hn2]))
  dsimp only [T_max] at *
  sep_step -- return 0
  · rw [← hJ_def] at hJn_le_M hJn_le_capV hJm_le_capE ⊢
    rw [← hemb_def]
    sep_exists e, embR, hOff, H_rep, hpEnd

theorem cylCompactPhase2_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f initP runLoopP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactPhase2 initP runLoopP))
    (hinit : Meets w p initP (cylCompactInitSpec w (compactOrderBound m k)))
    (hrun : Meets w p runLoopP (cylCompactRunLoopSpec w k m (compactOrderBound m k) T_rm)) :
    Meets w p f (cylCompactPhase2Spec w k m (compactOrderBound m k) T_rm) := by
  sep_enter ⟨G, C_R, nR, numC, L, N, hBk, r⟩ with
    hk4 hG hnR hCR_n hCR_m_le hComp hNlt_k h2kFit hM2_lt hw2 hoffFit hhBkFit
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hL_len : L.length = G.n := hComp.1
  generalize hM_def : compactOrderBound m k = M at hM2_lt hhBkFit hinit hrun ⊢
  clear hM_def
  wr_set T_max := rmMaxBudget T_rm k
  let capV := G.n + G.n * (M * M)
  let capE := G.m + G.n * (M * M)
  let sp0 := loopRemSpace T_max M k G L N numC 0
  let initSp := bucketSpace G.n G.m numC + G.n + 3 + (2 + (capE + capE))
  have hsp_split : cylPhase2Space M G.n G.m numC sp0 + r = initSp + (capV + (capE + (sp0 + r))) := by
    simp only [cylPhase2Space, initSp, capV, capE]; ring
  have hinit_fit : hBk + initSp + capV + capE < 2 ^ w := by wr_linarith only [hsp_split, hhBkFit]
  sep_apply (congrArg (Assn.free hBk) hsp_split)
  sep_apply free_split hBk initSp _
  sep_apply free_split (hBk + initSp) capV _
  sep_apply free_split (hBk + initSp + capV) capE (sp0 + r)
  sep_step from (G, C_R, numC, L, hBk) with hst_eq -- stPtr := initP(...)
  have hnm2_lt : G.n * (M * M) < 2 ^ w := by
    dsimp only [capV] at hsp_split; wr_linarith only [hsp_split, hhBkFit]
  sep_step -- nm2 := n * m2
  sep_step -- capV := n + nm2
  sep_step -- capE := m + nm2
  sep_step -- ovjPtr := stPtr + 5 + capE + capE
  have hovj_eq : ovjPtr = stPtr + 3 + (2 + (capE + capE)) := by dsimp only [capE]; wr_linarith only [hovjPtr, hcapE_1, hnm2]
  sep_step -- oejPtr := ovjPtr + capV
  have hinit_ovj : hBk + initSp = ovjPtr := by
    dsimp only [initSp, capE] at hovj_eq ⊢; wr_linarith only [hst_eq, hovj_eq]
  sep_apply (congrArg (fun a => Assn.free a capV) hinit_ovj)
  sep_apply (congrArg (fun a => Assn.free a capE) (show hBk + initSp + capV = ovjPtr + capV by wr_linarith only [hinit_ovj]))
  sep_apply (congrArg (fun a => Assn.free a (sp0 + r))
    (show hBk + initSp + capV + capE = ovjPtr + capV + capE by wr_linarith only [hinit_ovj]))
  sep_apply (congrArg (fun a => stPtr + 2 ↦ a) (show stPtr + 3 + (2 + (capE + capE)) + capV + capE =
    ovjPtr + capV + capE by wr_linarith only [hovj_eq]))
  have hrun_fit : ovjPtr + capV + (G.m + G.n * (M * M)) + loopRemSpace (rmMaxBudget T_rm k) M k G L N numC 0 + r < 2 ^ w := by
    dsimp only [capV, capE, sp0, T_max] at hsp_split hhBkFit ⊢
    wr_linarith only [hinit_ovj, hsp_split, hhBkFit]
  sep_step from (G, C_R, nR, numC, L, N, hBk, stPtr, ovjPtr, ovjPtr + capV, r)
    with harg_oej hhpEnd_lo hhpEnd_hi hJn_le_M hJn_le_capV hJm_le_capE hGoodAll
  sep_step -- return stPtr
  · unfold cylPhase2Cost; dsimp only [T_max] at *; push_cast; wr_linarith

theorem cylCompactPhase23_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f ph2P emitLiftP : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactPhase23 ph2P emitLiftP))
    (hph2 : Meets w p ph2P (cylCompactPhase2Spec w k m (compactOrderBound m k) T_rm))
    (hemit : Meets w p emitLiftP (cylCompactEmitLiftSpec w)) :
    Meets w p f (cylCompactPhase23Spec w k m (compactOrderBound m k) T_rm) := by
  sep_enter ⟨G, C_R, nR, numC, L, N, origE, hBk, r⟩ with
    hk4 hG hnR hCR_n hCR_m_le hOE_len hComp hNlt_k hgFit hoeFit hoffFit homFit hhdrFit h2kFit hM2_lt hw2 hfit
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hL_len : L.length = G.n := hComp.1
  generalize hM_def : compactOrderBound m k = M at hM2_lt hfit hph2 ⊢
  clear hM_def
  wr_set T_max := rmMaxBudget T_rm k
  let capV := G.n + G.n * (M * M)
  let capE := G.m + G.n * (M * M)
  let sp0 := loopRemSpace T_max M k G L N numC 0
  let u_ph2 := cylPhase2Space M G.n G.m numC sp0
  let u_emitMax := cylEmitLiftSpace G.n G.m numC (start N numC) capE
  have hsp_assoc : (u_ph2 + u_emitMax) + r = u_ph2 + (u_emitMax + r) := by ring
  have hph2_fit : hBk + cylPhase2Space M G.n G.m numC sp0 + (u_emitMax + r) < 2 ^ w := by
    dsimp only [u_emitMax, capE, sp0, T_max]; wr_linarith only [hfit]
  have hoff_fit0 : hOff + G.n + G.n + 1 < 2 ^ w := by wr_linarith only [hoffFit]
  have hg2 : gPtr + 2 < 2 ^ w := by have := graph_encode_length G; wr_linarith only [hgFit, this]
  sep_apply (congrArg (Assn.free hBk) hsp_assoc)
  sep_apply Wram.list_encode_eq gPtr G
  sep_step from (G, C_R, nR, numC, L, N, hBk, u_emitMax + r)
    with hoej_ph2 hlp0_ph2 hhpEnd_lo hhpEnd_hi hJn_le_M hJn_le_capV hJm_le_capE hGoodAll hovj_ph2' hst_ph2
  have hovj_ph2 : ovjPtr = stPtr + 3 + (2 + (capE + capE)) := by
    dsimp only [capE]; wr_linarith only [hovj_ph2', hst_ph2]
  sep_apply (Wram.list_encode_eq gPtr G).symm
  have hph2_fit_all : hBk + bucketSpace G.n G.m numC + G.n + 3 + (2 + (capE + capE)) + capV + capE + sp0 +
      u_emitMax + r < 2 ^ w := by
    unfold cylPhase2Space at hph2_fit; dsimp only [capV, capE]; wr_linarith only [hph2_fit]
  have hcapV_lt : capV < 2 ^ w := by wr_linarith only [hph2_fit_all]
  have hcapE_lt : capE < 2 ^ w := by wr_linarith only [hph2_fit_all]
  have hnm2_lt : G.n * (M * M) < 2 ^ w := by
    have h0 : G.n * (M * M) ≤ capV := Nat.le_add_left _ _
    wr_linarith only [h0, hcapV_lt]
  sep_step -- nm2 := n * m2
  sep_step -- capV := n + nm2
  sep_step -- capE := m + nm2
  have hovj1_lt : stPtr + 5 + capE_1 + capE_1 < 2 ^ w := by
    have hce : capE_1 = capE := by dsimp only [capE]; wr_linarith only [hcapE_1, hnm2]
    wr_linarith only [hst_ph2, hce, hph2_fit_all]
  sep_step -- ovjPtr := stPtr + 5 + capE + capE
  have hovj_eq : ovjPtr = ovjPtr_1 := by
    dsimp only [capE] at hovj_ph2; wr_linarith only [hovj_ph2, hovjPtr_1, hcapE_1, hnm2]
  have hoej1_lt : ovjPtr_1 + capV_1 < 2 ^ w := by
    have hcv : capV_1 = capV := by dsimp only [capV]; wr_linarith only [hcapV_1, hnm2]
    have hce : capE = G.m + G.n * (M * M) := rfl
    wr_linarith only [hovj_eq, hovj_ph2, hst_ph2, hcv, hce, hph2_fit_all]
  sep_step -- oejPtr := ovjPtr + capV
  generalize hJ_def : compactGraph C_R numC N id H_rep = J
  rw [hJ_def] at hJn_le_M hJn_le_capV hJm_le_capE
  subst hovj_eq
  have hOE_le_Jm : origE.length ≤ J.m := by
    rw [hOE_len, ← hJ_def]; change C_R.m ≤ (compactEdgesPrefix C_R N id H_rep numC).length
    rw [cylEdgeOff_eq_length]; exact cylEdgeOff_mono C_R H_rep (Nat.zero_le _)
  have hu_emit_le : cylEmitLiftSpace G.n G.m numC (start N numC) J.m ≤ u_emitMax := by
    dsimp only [u_emitMax, cylEmitLiftSpace, capE]; wr_linarith only [hJm_le_capE]
  have hrem_emit : u_emitMax + r =
      cylEmitLiftSpace G.n G.m numC (start N numC) J.m +
        ((u_emitMax - cylEmitLiftSpace G.n G.m numC (start N numC) J.m) + r) := by
    have := Nat.add_sub_of_le hu_emit_le; wr_linarith only [this]
  sep_apply (congrArg (Assn.free hpEnd) hrem_emit)
  have hst5_fit : stPtr + 5 < 2 ^ w := by wr_linarith only [hst_ph2, hph2_fit_all]
  have hovj_lt' : ovjPtr < 2 ^ w := by
    have hce : capE = G.m + G.n * (M * M) := rfl
    wr_linarith only [hovj_ph2, hst_ph2, hce, hph2_fit_all]
  have hoej_lt' : oejPtr < 2 ^ w := by
    have hcv : capV = G.n + G.n * (M * M) := rfl
    have hce : capE = G.m + G.n * (M * M) := rfl
    wr_linarith only [hoej_ph2, hovj_ph2, hst_ph2, hcv, hce, hph2_fit_all]
  have hJn_lt' : J.n < 2 ^ w := by dsimp only [capV] at hcapV_lt; wr_linarith only [hJn_le_capV, hcapV_lt]
  have hnc1_lt' : numC + 1 < 2 ^ w := by wr_linarith only [hnumC_le, hoffFit]
  have hhp_emit_fit : hpEnd + cylEmitLiftSpace G.n G.m numC (start N numC) J.m +
      ((u_emitMax - cylEmitLiftSpace G.n G.m numC (start N numC) J.m) + r) < 2 ^ w := by
    have hcv : capV = G.n + G.n * (M * M) := rfl
    have hce : capE = G.m + G.n * (M * M) := rfl
    have hsp0_eq : sp0 = loopRemSpace (rmMaxBudget T_rm k) M k G L N numC 0 := rfl
    wr_linarith only [hrem_emit, hhpEnd_hi, hlp0_ph2, hoej_ph2, hovj_ph2, hst_ph2, hcv, hce, hsp0_eq, hph2_fit_all]
  have hw1 : 1 < 2 ^ w := by wr_linarith only [hw2]
  sep_step from (G, J, numC, L, N, origE, hpEnd,
      (u_emitMax - cylEmitLiftSpace G.n G.m numC (start N numC) J.m) + r)
  have hoej_eq1 : ovjPtr + capV_1 = oejPtr := by wr_linarith only [hoej_ph2, hcapV_1, hnm2]
  sep_apply (congrArg (fun a => Assn.list hdrPtr (LiftPtrs.mk gPtr (stPtr + 3) omPtr hpEnd
      (hpEnd + (1 + numC + start N numC)) ovjPtr (hpEnd + (1 + numC + start N numC) + G.n) a
      (hpEnd + (1 + numC + start N numC) + G.n + G.m) 0).toList) hoej_eq1)
  sep_apply cylPhase2_to_ph23 (hBk := hBk) (stPtr := stPtr) (ovjPtr := ovjPtr)
    (oejPtr := oejPtr) (hpLoop0 := hpLoop0) (hpEnd := hpEnd) (capV := capV) (capE := capE)
    (pLen := 1 + numC + start N numC) (gN := G.n) (gM := G.m) (J := J)
    (ports := cylPortsList numC N) (ovg := cylOwnerVG L numC) (ovj := cylOwnerVJ C_R.n numC N H_rep)
    (oeg := cylOwnerEG G L numC) (oej := cylOwnerEJ C_R.m numC H_rep) (base := cylBaseJtoG origE J.m)
    (by wr_linarith only [hst_ph2]) hovj_ph2
  let endHp := hpEnd + (1 + numC + start N numC) + G.n + G.m + J.m
  have hfree_gc : Assn.free endHp ((u_emitMax - cylEmitLiftSpace G.n G.m numC (start N numC) J.m) + r) ≤
      Assn.free endHp r * Assn.gc := by
    rw [show (u_emitMax - cylEmitLiftSpace G.n G.m numC (start N numC) J.m) + r =
        r + (u_emitMax - cylEmitLiftSpace G.n G.m numC (start N numC) J.m) by ring,
      free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hfree_gc
  subst hlp0_ph2
  rw [← hJ_def] at hJn_le_M hJn_le_capV hJm_le_capE hOE_le_Jm ⊢
  dsimp only [T_max] at *
  sep_step -- return endHp
  · rw [hOE_len]; push_cast; wr_linarith

private lemma cylPhase1_rew_ptrs {a1 b1 a2 b2 a3 b3 gN gM numC : ℕ} {C_R : Graph}
    {origE embR L : List ℕ} {N : ℕ → List ℕ}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    (a1 ↦ C_R.n) * (a1 + 1 ↦ C_R.m) * Assn.list (a1 + 2) (edgeCells C_R.edges) *
    Assn.list (a1 + 2 + (gM + gM) + gN) origE *
    Assn.list a2 embR * Assn.list a3 L * Assn.adj (a3 + gN) (a3 + gN + gN + 1) numC N =
    (b1 ↦ C_R.n) * (b1 + 1 ↦ C_R.m) * Assn.list (b1 + 2) (edgeCells C_R.edges) *
    Assn.list (b1 + 2 + (gM + gM) + gN) origE *
    Assn.list b2 embR * Assn.list b3 L * Assn.adj (b3 + gN) (b3 + gN + gN + 1) numC N := by
  subst h1 h2 h3; rfl

private lemma mk_cylCompactProps {m : ℕ → ℕ} {k M nR : ℕ} {G : Graph} {Ω : List ℕ}
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    (hG : G.IsValid) (hnR : nR ≤ G.n) (hComp : Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N)
    (hGoodAll : ∀ c < numC, GoodCompRep m G L N numC k c (H_rep c))
    (hJn_le_M : (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep).n ≤ G.n + G.n * M)
    (hJm_le_capE : (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep).m ≤ G.m + G.n * (M * M))
    (hOE_le : (Wram.inducedOrigE G (cylPrefixMarks nR G.n)).length ≤
      (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep).m)
    (hNlt_k : ∀ c < numC, (N c).length < k)
    (hstartN : start N numC ≤ G.m + G.m)
    (hWit : Nonempty (CompactionWitness G Ω.toFinset k M
      (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep))) :
    CylCompactProps m k M nR G Ω
      (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep) numC L N H_rep := by
  have hEdgeAssm := edgeAssemblies_of_compactGraph hG hnR hComp
    (fun c hc => (hGoodAll c hc).1) (fun c hc => (hGoodAll c hc).2.1)
    (fun c hc => (hGoodAll c hc).2.2.2.1) (fun c hc => (hGoodAll c hc).2.2.2.2)
  obtain ⟨ports, P_G, P_J, A_G, A_J, hp1, hp2, hp3, hp4⟩ := hEdgeAssm.2.2
  exact ⟨rfl, hEdgeAssm.1, hEdgeAssm.2.1, hJn_le_M, hJm_le_capE,
    hComp.2.1, hComp.1, hOE_le, hNlt_k, hstartN, hComp, hGoodAll, hWit,
    ⟨ports, P_G, P_J, A_G, A_J, hp1, hp2, hp3, fun s d R_J => hp4 Ω s d R_J⟩⟩

theorem cylCompactOnRelab_meets {w : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_rm)
    {p : Program} {f ph1P ph23P : ℕ}
    (hp_proc : p.procs[f]? = some (cylCompactOnRelab ph1P ph23P))
    (hph1 : Meets w p ph1P (cylCompactPhase1Spec w))
    (hph23 : ∀ k, Meets w p ph23P (cylCompactPhase23Spec w k m (compactOrderBound m k) T_rm)) :
    Meets w p f (cylCompactOnRelabSpec w m T_rm) := by
  sep_enter ⟨k, G, Ω, nR, r⟩ with hk4 hSG hnR hLinked hgFit homFit hhdrFit hhpFit
  dsimp only [cylCompactOnRelabSpec]
  have hG : G.IsValid := hSG.1
  have hph23_k := hph23 k
  have hM3 : 3 ≤ compactOrderBound m k := three_le_compactOrderBound m k
  generalize hTtot_def : cylCompactOnRelabBudget m T_rm k G.size = Ttot at hhpFit ⊢
  wr_set T_max := rmMaxBudget T_rm k
  have hTtot_eq0 : Ttot =
      sumBudget T_max k G.size +
        (800 * compactOrderBound m k * compactOrderBound m k + 700 * compactOrderBound m k +
          200 * k * k + 900 * k + 4500) * (G.size + 1) := by
    rw [← hTtot_def]; simp only [cylCompactOnRelabBudget, T_max]
  clear hTtot_def
  generalize hM_def : compactOrderBound m k = M at hM3 hph23_k hTtot_eq0 ⊢
  have hWit_of_good : ∀ (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph),
      Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N →
      (∀ c < numC, GoodCompRep m G L N numC k c (H_rep c)) →
      Nonempty (CompactionWitness G Ω.toFinset k M
        (compactGraph (Wram.inducedGraph G (cylPrefixMarks nR G.n)) numC N id H_rep)) :=
    fun _ _ _ _ hC hG' => hM_def ▸ cylCompactOnRelab_witness hG hnR hLinked hC hG'
  clear hM_def
  have hGsz : G.size = G.n + G.m := rfl
  have hT_ge : (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (G.size + 1) ≤ Ttot := by
    rw [hTtot_eq0]; exact Nat.le_add_left _ _
  have hM2_lt : M * M < 2 ^ w := by
    have h0 : M * M ≤ 800 * M * M := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    have h1 : M * M ≤ 800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500 :=
      le_trans h0 (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    have h2 : M * M * 1 ≤ (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (G.size + 1) :=
      Nat.mul_le_mul h1 (Nat.succ_pos _)
    rw [Nat.mul_one] at h2; wr_linarith only [h2, hT_ge, hhpFit]
  have hw2 : 2 < 2 ^ w := by
    have h1 : 4500 * 1 ≤ (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (G.size + 1) :=
      Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.succ_pos _)
    rw [Nat.mul_one] at h1; wr_linarith only [h1, hT_ge, hhpFit]
  have h2k_lt : 2 * k < 2 ^ w := by
    have h0 : 900 * k ≤ 800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500 :=
      le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have h1 : 900 * k * 1 ≤ (800 * M * M + 700 * M + 200 * k * k + 900 * k + 4500) * (G.size + 1) :=
      Nat.mul_le_mul h0 (Nat.succ_pos _)
    rw [Nat.mul_one] at h1; wr_linarith only [h1, hT_ge, hhpFit]
  have hph1_le : cylPhase1Space G.n G.m ≤ Ttot := by
    have h1 : cylPhase1Space G.n G.m ≤ 4500 * (G.size + 1) := by unfold cylPhase1Space; rw [hGsz]; wr_linarith
    have h2 : 4500 * (G.size + 1) ≤ Ttot := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) hT_ge
    wr_linarith only [h1, h2]
  have hph1_pre_fit : hp + cylPhase1Space G.n G.m < 2 ^ w := by wr_linarith only [hph1_le, hhpFit]
  sep_apply Wram.list_encode_eq gPtr G
  sep_step -- n := mem[gPtr]
  sep_step -- m := mem[gPtr + 1]
  sep_apply (Wram.list_encode_eq gPtr G).symm
  have hsp1_eq : Ttot + r = cylPhase1Space G.n G.m + ((Ttot - cylPhase1Space G.n G.m) + r) := by
    have := Nat.add_sub_of_le hph1_le; wr_linarith only [this]
  sep_apply (congrArg (Assn.free hp) hsp1_eq)
  sep_apply free_split hp (cylPhase1Space G.n G.m) _
  sep_step from (G, nR, hp) with hComp hstartN -- numC := ph1P(...)
  generalize hCR_def : Wram.inducedGraph G (cylPrefixMarks nR G.n) = C_R
  generalize hOE_def : Wram.inducedOrigE G (cylPrefixMarks nR G.n) = origE
  generalize hemb_def : embRListStep (List.range nR) G.n nR = embRList
  have hCR_n : C_R.n = nR := by rw [← hCR_def]; exact inducedGraph_cylPrefixMarks_n hnR
  have hCR_m_le : C_R.m ≤ G.m := by
    rw [← hCR_def]; change (Wram.subGraph G _ _).m ≤ G.m; rw [Wram.subGraph_m]; exact Wram.subOrigE_length_le G _
  have hOE_len : origE.length = C_R.m := by
    rw [← hCR_def, ← hOE_def]; change (Wram.subOrigE G _).length = (Wram.subGraph G _ _).m; rw [Wram.subGraph_m]
  have hemb_len : embRList.length = G.n := by rw [← hemb_def]; exact length_embRListStep _ G.n nR
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hL_len : L.length = G.n := hComp.1
  have hNlt_k : ∀ c < numC, (N c).length < k := compOff_port_len_lt_k' hLinked hComp
  have hph1_fit : hp + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n +
      (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) < 2 ^ w := by
    unfold cylPhase1Space at hph1_le; wr_linarith only [hph1_le, hhpFit]
  sep_step -- n2 := n + n
  sep_step -- m2g := m + m
  have hhInd_lt : hp + n2 + 1 + m2g + m2g < 2 ^ w := by wr_linarith only [hn2, hm2g, hph1_fit]
  sep_step -- hInd
  have hhInd_eq : hInd = hp + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
    wr_linarith only [hhInd, hn2, hm2g]
  have hhEmb_lt : hInd + 2 + m2g + n2 + G.m < 2 ^ w := by wr_linarith only [hhInd_eq, hn2, hm2g, hph1_fit]
  sep_step -- hEmb
  have hhEmb_eq : hEmb = hp + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := by wr_linarith only [hhEmb, hhInd_eq, hn2, hm2g]
  have hhOff_lt : hEmb + G.n < 2 ^ w := by wr_linarith only [hhEmb_eq, hph1_fit]
  sep_step -- hOff
  have hhOff_eq : hOff = hp + G.n + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n := by wr_linarith only [hhOff, hhEmb_eq]
  have hhBk_lt : hOff + n2 + n2 + m2g + 2 < 2 ^ w := by wr_linarith only [hhOff_eq, hn2, hm2g, hph1_fit]
  sep_step -- hBk
  have hhBk_eq : hBk = hp + cylPhase1Space G.n G.m := by
    unfold cylPhase1Space; wr_linarith only [hhBk, hhOff_eq, hn2, hm2g]
  sep_apply cylPhase1_rew_ptrs (C_R := C_R) (origE := origE) (embR := embRList) (L := L) (N := N)
    hhInd_eq.symm hhEmb_eq.symm hhOff_eq.symm
  sep_step; sep_step -- crN, crM
  let capV := G.n + G.n * (M * M)
  let capE := G.m + G.n * (M * M)
  wr_set sp0 := loopRemSpace T_max M k G L N numC 0
  wr_set ct0 := loopRemCost T_max M k G L N numC 0
  have hsp0_le : sp0 ≤ sumBudget T_max k G.size + (trimSpace M + 5 * k + 2) * G.size :=
    loopRemSpace_zero_le hT hk4 hComp hNlt_k
  have hct0_le : ct0 ≤ sumBudget T_max k G.size + (trimCost M + 130 * k * k + 600 * k + 450) * G.size :=
    loopRemCost_zero_le hT hk4 hComp hNlt_k
  have htot_sp' : cylPhase1Space G.n G.m + cylPhase2Space M G.n G.m numC sp0 +
      cylEmitLiftSpace G.n G.m numC (start N numC) capE ≤ Ttot := by
    rw [hTtot_eq0, hGsz]; unfold cylPhase2Space
    have hle := cylCompactOnRelab_space_le (M := M) (k := k) (n := G.n) (m := G.m)
      (numC := numC) (startN := start N numC) (sp0 := sp0) (sumBudget_val := sumBudget T_max k G.size)
      hnumC_le hstartN hsp0_le
    dsimp only [capE]; rw [hGsz] at hle; wr_linarith only [hle]
  have htot_ct' : cylPhase1Cost G.n G.m + (cylPhase2Cost M G.n G.m C_R.m numC ct0 +
      cylEmitLiftCost G.n G.m C_R.m numC (start N numC) + 100) + 120 ≤ Ttot := by
    rw [hTtot_eq0, hGsz]; unfold cylPhase2Cost
    have hle := cylCompactOnRelab_cost_le (M := M) (k := k) (n := G.n) (m := G.m)
      (crM := C_R.m) (numC := numC) (startN := start N numC) (ct0 := ct0)
      (sumBudget_val := sumBudget T_max k G.size) hCR_m_le hnumC_le hstartN hct0_le
    rw [hGsz] at hle; wr_linarith only [hle]
  clear hTtot_eq0 hT_ge
  let u_ph2 := cylPhase2Space M G.n G.m numC sp0
  let u_emitMax := cylEmitLiftSpace G.n G.m numC (start N numC) capE
  let tailSp := Ttot - cylPhase1Space G.n G.m - u_ph2 - u_emitMax
  have hrem_split : (Ttot - cylPhase1Space G.n G.m) + r = (u_ph2 + u_emitMax) + (tailSp + r) := by
    have h1 := Nat.add_sub_of_le hph1_le
    have h2 : u_ph2 + u_emitMax ≤ Ttot - cylPhase1Space G.n G.m := by
      dsimp only [u_ph2, u_emitMax]; wr_linarith only [h1, htot_sp']
    have h3 : Ttot - cylPhase1Space G.n G.m - u_ph2 - u_emitMax =
        Ttot - cylPhase1Space G.n G.m - (u_ph2 + u_emitMax) := Nat.sub_sub _ _ _
    have h4 := Nat.add_sub_of_le h2
    dsimp only [tailSp]; wr_linarith only [h3, h4]
  have hph23_fit : hBk + (cylPhase2Space M G.n G.m numC (loopRemSpace (rmMaxBudget T_rm k) M k G L N numC 0) +
      cylEmitLiftSpace G.n G.m numC (start N numC) (G.m + G.n * (M * M))) + (tailSp + r) < 2 ^ w := by
    have h1 := Nat.add_sub_of_le hph1_le
    dsimp only [u_ph2, u_emitMax, capE, sp0, T_max] at hrem_split
    wr_linarith only [hhBk_eq, h1, hrem_split, hhpFit]
  have hhInd2_lt : hInd + 2 < 2 ^ w := by wr_linarith only [hhInd_eq, hph1_fit]
  have hhInd2mn_lt : hInd + 2 + m2g + G.n < 2 ^ w := by wr_linarith only [hhInd_eq, hm2g, hph1_fit]
  have hoe_fit : hInd + 2 + m2g + G.n + origE.length < 2 ^ w := by
    wr_linarith only [hhInd_eq, hm2g, hOE_len, hCR_m_le, hph1_fit]
  have hoff_fit : hOff + G.n + G.n + 1 + start N numC < 2 ^ w := by
    wr_linarith only [hhOff_eq, hstartN, hph1_fit]
  have hom_lt : omPtr < 2 ^ w := by wr_linarith only [homFit]
  sep_apply (congrArg (fun a => Assn.free a ((Ttot - cylPhase1Space G.n G.m) + r)) hhBk_eq.symm)
  sep_apply (congrArg (Assn.free hBk) hrem_split)
  sep_apply (congrArg (fun a => Assn.list (hInd + 2 + a + G.n) origE) (show G.m + G.m = m2g by wr_linarith only [hm2g]))
  dsimp only [u_ph2, u_emitMax, capE, sp0, T_max]
  sep_step from (G, C_R, nR, numC, L, N, origE, hBk, tailSp + r)
    with hst_ph2 hovj_ph2 hoej_ph2 hlp0_ph2 hhpEnd_lo hhpEnd_hi hJn_le_M hJn_le_capV hJm_le_capE hOE_le_Jm hGoodAll hend_eq
  sep_apply (congrArg (fun a => Assn.list (hInd + 2 + a + G.n) origE) (show m2g = G.m + G.m by wr_linarith only [hm2g]))
  sep_apply cylPhase1_rew_ptrs (C_R := C_R) (origE := origE) (embR := embRList) (L := L) (N := N)
    hhInd_eq hhEmb_eq hhOff_eq
  sep_apply cylPhase1_collapse hCR_m_le (by wr_linarith only [hOE_len, hCR_m_le]) hemb_len hL_len hnumC_le hstartN
  sep_apply (congrArg (Assn.block hp) (show cylPhase1Space G.n G.m = hBk - hp by
    exact (Nat.eq_sub_of_add_eq (by wr_linarith only [hhBk_eq]))))
  generalize hJ_def : compactGraph C_R numC N id H_rep = J
  rw [hJ_def] at hJn_le_M hJn_le_capV hJm_le_capE hOE_le_Jm hend_eq
  sep_apply cylPhase23_to_scr (hp := hp) (hBk := hBk) (stPtr := stPtr) (jEncLen := J.encode.length)
    (ovjPtr := ovjPtr) (capV := capV) (jN := J.n) (oejPtr := oejPtr) (capE := capE)
    (jM := J.m) (hpLoop0 := hpLoop0) (hpEnd := hpEnd)
  have hfree_gc : Assn.free endHp (tailSp + r) ≤ Assn.free endHp r * Assn.gc := by
    rw [show tailSp + r = r + tailSp by ring, free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hfree_gc
  have hJenc_len : J.encode.length = 2 + (J.m + J.m) := by rw [graph_encode_length J]; ring
  have hend_le : endHp ≤ hp + Ttot := by
    have h1 : endHp ≤ hp + cylPhase1Space G.n G.m + u_ph2 + u_emitMax := by
      dsimp only [u_ph2, u_emitMax, cylPhase2Space, cylEmitLiftSpace, capV, capE, sp0, T_max]
      wr_linarith only [hend_eq, hhBk_eq, hst_ph2, hovj_ph2, hoej_ph2, hlp0_ph2, hhpEnd_hi, hJm_le_capE]
    wr_linarith only [h1, htot_sp']
  have hProps : CylCompactProps m k M nR G Ω J numC L N H_rep := by
    rw [← hJ_def, ← hCR_def] at hJn_le_M hJm_le_capE ⊢
    rw [← hOE_def, ← hJ_def, ← hCR_def] at hOE_le_Jm
    exact mk_cylCompactProps hG hnR hComp hGoodAll hJn_le_M hJm_le_capE hOE_le_Jm hNlt_k hstartN
      (hWit_of_good numC L N H_rep hComp hGoodAll)
  have hst_ge : hBk ≤ stPtr + 3 := by wr_linarith only [hst_ph2]
  have hovj_ge : stPtr + 3 + J.encode.length ≤ ovjPtr := by
    wr_linarith only [hovj_ph2, hJenc_len, hJm_le_capE]
  have hBk_ge : hp ≤ hBk := by wr_linarith only [hhBk_eq]
  have hoej_sym : ovjPtr + (G.n + G.n * (M * M)) = oejPtr := hoej_ph2.symm
  have hlp0_sym : oejPtr + (G.m + G.n * (M * M)) = hpLoop0 := hlp0_ph2.symm
  rw [← hCR_def] at htot_ct' ⊢
  rw [← hOE_def]
  dsimp only [T_max, ct0] at htot_ct' ⊢
  sep_step -- return endHp

end

end MinorDecomp
