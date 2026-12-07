/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexFits
public import MinorDecomp.Folio.FolioApexCompBuild
public import MinorDecomp.Folio.FolioApexOrderAlgo
public import MinorDecomp.Folio.FolioApexSweepAlgo
public import MinorDecomp.Folio.FolioApexExitAlgo
public import MinorDecomp.Folio.FolioApexExpandAlgo
public import MinorDecomp.Folio.FolioApexGlueAlgo
public import MinorDecomp.Dyn.Contract
public import MinorDecomp.Mso.Contract
public import WordRAM.Module
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Data.Nat.Size

/-!
# Top-Level Verified Word-RAM Module for the apex-or-folio step of Lemma 14.1
(`folioApexContract_of_contracts`)

This file assembles and verifies the complete, parameter-free deterministic Word-RAM program
of **the apex-or-folio step of Lemma 14.1** (using
Lemma 11.4 `par:suffix-quotient`):

1. **`folioApexEmitListDoubling` & `folioApexEmitAllParams`:** computes
   `kDyn = folioApexWidth p a d`, emits `(folioApexFormula p a d).encode`, and emits
   `(apexGridBagFormula p).encode` at run time via doubling-cap evaluation of the compiled
   `Nat.Partrec.Code` bytecodes (`folioApexParamEmitMod`).
2. **`folioApexRunOneComp`:** for a single component `C_i` of `G - X`, builds the induced subgraph
   `H_i ≅ G_simp[X ∪ C_i]` (`folioApexBuildCompGraph`), constructs its incidence arrays
   (`incBuild`), computes the BFS exposure order and `lastNbr1` table (`folioApexPrepareSweep`),
   runs the dynamic MSO₂ suffix-quotient sweep (`folioApexSweepLoop`), and branches on `hitY == 1`
   (`folioApexMarkerExit`) versus completion (`folioApexCompFinish`).
3. **`folioApexCompLoop`, `folioApexPackTds`, and `folioApexMainEntry`:** preprocesses `G` globally
   (`folioApexPrepGlobal`), sweeps all components `C_0, …, C_{r-1}` with immediate exit on any
   marker hit, and on completion packs the component tree decompositions `D_0, …, D_{r-1}`
   contiguously and glues them into `(U, D)` (`folioApexGlueAnswer`), meeting `folioApexSpec`.
4. **`folioApexMod` & `folioApexContract_of_contracts`:** links all sub-modules with
   `folioApexFitsMod` (`folioApexBoundEntry`, `folioApexFitsEntry`) into one deterministic
   `Module String` and proves
   `DynMSO2Contract → WidthTestContract → BagQueryContract → FolioApexContract`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram
open MinorDecomp.Dyn MinorDecomp.Mso
open MinorDecomp.FolioApexMso MinorDecomp.FolioApexCodeEval MinorDecomp.FolioApexComputable
open MinorDecomp.FolioApexOrder MinorDecomp.FolioApexSweep MinorDecomp.FolioApexExit
open MinorDecomp.FolioApexExpand MinorDecomp.FolioApexGlue MinorDecomp.FolioApexCompBuild MinorDecomp.FolioApexFits

@[expose] public section

namespace FolioApexModule

/-! ## Section 1: Pure helper lemmas (blocks, `tdBlocksAssn`, component sums, and budget domination) -/

private lemma free_le_block_m (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate ..)

private lemma pt_le_block1_m (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  rw [← Assn.list_singleton]; exact Assn.list_le_block rfl

private lemma block_merge_m {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h := Assn.block_add a (b - a) (c - b)
  rw [Nat.add_sub_of_le h1, show (b - a) + (c - b) = c - a by wr_omega] at h
  exact h.symm

private lemma block_merge_len_m {a b k : ℕ} (hab : a ≤ b) :
    Assn.block a (b - a) * Assn.block b k = Assn.block a (b + k - a) := by
  have h := Assn.block_add a (b - a) k
  rw [Nat.add_sub_of_le hab] at h
  rw [← h]; congr 1; wr_omega

private lemma folioApexMinBase_bounds_m :
    2000 ≤ folioApexMinBase ∧
    (codeArr folioApexWidthCode).length + (codeArr folioApexDynLenCode).length + (codeArr folioApexDynWordCode).length +
      (codeArr folioApexBagLenCode).length + (codeArr folioApexBagWordCode).length + 10 ≤ folioApexMinBase ∧
    (∀ v ∈ codeArr folioApexWidthCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexDynLenCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexDynWordCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexBagLenCode, v ≤ folioApexMinBase) ∧
    (∀ v ∈ codeArr folioApexBagWordCode, v ≤ folioApexMinBase) := by
  unfold folioApexMinBase
  refine ⟨le_max_left _ _,
    le_trans (le_max_left _ _) (le_max_right _ _),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))),
    fun v hv => le_trans (mem_le_listMax hv) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))⟩

/-- Pull `Assn.free a n` out of an arbitrary conjunction of heap atoms (used to build `Assn.tank`
for `incBuild`). -/
private class PullFreeM (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : PullFreeM a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : PullFreeM a n Hs Hs'] :
    PullFreeM a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private lemma se_pull_free_to_tank_m {w : ℕ} {P : Program} {ns : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : PullFreeM a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w P ns l (c - (n : ℤ)) (Assn.tank a (n + 0) :: Hs') s Q) :
    SE w P ns l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a (n + 0) :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Nat.add_zero, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private lemma tank_zero_eq_one_m (a : ℕ) : Assn.tank a 0 = 1 := by
  simp [Assn.tank, Assn.free]

private lemma incAssn_le_adj_block_m {h : ℕ} {G : Graph} (hG : G.IsValid) :
    incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
    Assn.adj h (h + G.n + 1) G.n (incNbrList G) *
    Assn.block (h + G.n + 1 + (G.m + G.m)) (G.m + G.m) := by
  rw [incAssn_eq_lists, ← adj_eq]
  have heid : (targets G.n (incEidList G)).length = G.m + G.m := by
    rw [length_targets, start_incEidList_eq, start_incNbrList_eq hG]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block heid)

private lemma adj_le_block_m {o nb n : ℕ} {f : ℕ → List ℕ} (hnb : nb = o + n + 1) :
    Assn.adj o nb n f ≤ Assn.block o (n + 1 + start f n) := by
  rw [← adj_eq]
  calc Assn.list o (offsets n f) * Assn.list nb (targets n f)
      ≤ Assn.block o (n + 1) * Assn.block nb (start f n) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets ..))
          (Assn.list_le_block (length_targets ..))
    _ = Assn.block o (n + 1 + start f n) := by
        rw [hnb, show o + n + 1 = o + (n + 1) by wr_omega, ← Assn.block_add]

/-! ### Contiguous block chain `tdBlocksAssn` for live component tree decompositions -/

/-- Memory assertion for `[lo, hi)` holding a sequence of live byte-encoded lists `(p_i, xs_i)`
separated by contiguous scratch blocks. -/
def tdBlocksAssn : ℕ → List (ℕ × List ℕ) → ℕ → Assn
  | lo, [], hi => Assn.block lo (hi - lo)
  | lo, (p, xs) :: rest, hi =>
      Assn.block lo (p - lo) * Assn.list p xs * tdBlocksAssn (p + xs.length) rest hi

/-- Monotonicity invariant for `tdBlocksAssn lo pairs hi`. -/
def TdBlocksOk : ℕ → List (ℕ × List ℕ) → ℕ → Prop
  | lo, [], hi => lo ≤ hi
  | lo, (p, xs) :: rest, hi => lo ≤ p ∧ TdBlocksOk (p + xs.length) rest hi

private lemma tdBlocksOk_le {lo hi : ℕ} {pairs : List (ℕ × List ℕ)}
    (hok : TdBlocksOk lo pairs hi) : lo ≤ hi := by
  induction pairs generalizing lo with
  | nil => exact hok
  | cons hd tl ih =>
    rcases hd with ⟨p, xs⟩
    have h1 := ih hok.2
    have h0 := hok.1
    wr_omega

private lemma tdBlocksOk_snoc {lo hi p hi' : ℕ} {pairs : List (ℕ × List ℕ)} {xs : List ℕ}
    (hok : TdBlocksOk lo pairs hi) (h1 : hi ≤ p) (h2 : p + xs.length ≤ hi') :
    TdBlocksOk lo (pairs ++ [(p, xs)]) hi' := by
  induction pairs generalizing lo with
  | nil => exact ⟨le_trans hok h1, h2⟩
  | cons hd tl ih =>
    rcases hd with ⟨q, ys⟩
    exact ⟨hok.1, ih hok.2⟩

private lemma tdBlocksAssn_snoc {lo hi p hi' : ℕ} {pairs : List (ℕ × List ℕ)} {xs : List ℕ}
    (hok : TdBlocksOk lo pairs hi) (h1 : hi ≤ p) (h2 : p + xs.length ≤ hi') :
    tdBlocksAssn lo pairs hi * Assn.block hi (p - hi) * Assn.list p xs *
      Assn.block (p + xs.length) (hi' - (p + xs.length)) =
    tdBlocksAssn lo (pairs ++ [(p, xs)]) hi' := by
  induction pairs generalizing lo with
  | nil =>
    simp only [tdBlocksAssn, List.nil_append]
    rw [block_merge_m hok h1]
  | cons hd tl ih =>
    rcases hd with ⟨q, ys⟩
    simp only [tdBlocksAssn, List.cons_append]
    have hih := ih hok.2
    calc Assn.block lo (q - lo) * Assn.list q ys * tdBlocksAssn (q + ys.length) tl hi *
          Assn.block hi (p - hi) * Assn.list p xs *
          Assn.block (p + xs.length) (hi' - (p + xs.length))
        = Assn.block lo (q - lo) * Assn.list q ys *
          (tdBlocksAssn (q + ys.length) tl hi * Assn.block hi (p - hi) * Assn.list p xs *
            Assn.block (p + xs.length) (hi' - (p + xs.length))) := by ac_rfl
      _ = Assn.block lo (q - lo) * Assn.list q ys *
          tdBlocksAssn (q + ys.length) (tl ++ [(p, xs)]) hi' := by rw [hih]

private lemma tdBlocksAssn_le_block {lo hi : ℕ} {pairs : List (ℕ × List ℕ)}
    (hok : TdBlocksOk lo pairs hi) :
    tdBlocksAssn lo pairs hi ≤ Assn.block lo (hi - lo) := by
  induction pairs generalizing lo with
  | nil => exact le_rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, xs⟩
    have hhi := tdBlocksOk_le hok.2
    have htail := ih hok.2
    simp only [tdBlocksAssn]
    refine (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (le_refl (Assn.block lo (p - lo))) (Assn.list_le_block (a := p) (l := xs) rfl))
      htail).trans (le_of_eq ?_)
    rw [block_merge_len_m hok.1, block_merge_m (by have := hok.1; wr_omega) hhi]

private def tdBlocksHole : ℕ → List (ℕ × List ℕ) → ℕ → ℕ → Assn
  | lo, [], _, hi => Assn.block lo (hi - lo)
  | lo, (p, xs) :: rest, 0, hi => Assn.block lo (p - lo) * tdBlocksAssn (p + xs.length) rest hi
  | lo, (p, xs) :: rest, i + 1, hi =>
      Assn.block lo (p - lo) * Assn.list p xs * tdBlocksHole (p + xs.length) rest i hi

private lemma tdBlocksAssn_split_at {lo hi : ℕ} {pairs : List (ℕ × List ℕ)}
    {i : ℕ} (hi_lt : i < pairs.length) (hok : TdBlocksOk lo pairs hi) :
    let pr := pairs[i]'hi_lt
    pr.1 + pr.2.length ≤ hi ∧
    tdBlocksAssn lo pairs hi = Assn.list pr.1 pr.2 * tdBlocksHole lo pairs i hi := by
  induction pairs generalizing lo i with
  | nil => simp at hi_lt
  | cons hd tl ih =>
    rcases hd with ⟨p, xs⟩
    cases i with
    | zero =>
      refine ⟨tdBlocksOk_le hok.2, ?_⟩
      simp only [tdBlocksAssn, tdBlocksHole]; ac_rfl
    | succ j =>
      have hj : j < tl.length := by simpa using hi_lt
      obtain ⟨hbound, hQ⟩ := ih hj hok.2
      refine ⟨hbound, ?_⟩
      simp only [List.getElem_cons_succ, tdBlocksAssn, tdBlocksHole, hQ]; ac_rfl

/-! ### Monotonicity of `dynAmortizedCost`, component sums, and budget domination -/

private lemma dynAmortizedCost_mono_m {c n1 n2 : ℕ} (h : n1 ≤ n2) :
    dynAmortizedCost c n1 ≤ dynAmortizedCost c n2 := by
  unfold dynAmortizedCost
  apply Nat.ceil_mono
  unfold dynBoundReal dynLog
  have h1 : (2 : ℝ) ≤ 2 * ((n1 : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1; wr_linarith
  have h12 : 2 * ((n1 : ℝ) + 1) ≤ 2 * ((n2 : ℝ) + 1) := by
    have : (n1 : ℝ) ≤ (n2 : ℝ) := Nat.cast_le.mpr h; wr_linarith
  have hlog : Real.logb 2 (2 * ((n1 : ℝ) + 1)) ≤ Real.logb 2 (2 * ((n2 : ℝ) + 1)) :=
    Real.logb_le_logb_of_le (by norm_num) (by wr_linarith) h12
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (2 * ((n1 : ℝ) + 1)) := by
    have h2 : Real.logb 2 2 ≤ Real.logb 2 (2 * ((n1 : ℝ) + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h2
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 (2 * ((n2 : ℝ) + 1)) := le_trans hlog1 hlog
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hsq : Real.sqrt (Real.logb 2 (2 * ((n1 : ℝ) + 1))) ≤
      Real.sqrt (Real.logb 2 (2 * ((n2 : ℝ) + 1))) := Real.sqrt_le_sqrt hlog
  have hll : Real.logb 2 (2 + Real.logb 2 (2 * ((n1 : ℝ) + 1))) ≤
      Real.logb 2 (2 + Real.logb 2 (2 * ((n2 : ℝ) + 1))) :=
    Real.logb_le_logb_of_le (by norm_num) (by wr_linarith) (by wr_linarith)
  have hll0 : 0 ≤ Real.logb 2 (2 + Real.logb 2 (2 * ((n1 : ℝ) + 1))) :=
    Real.logb_nonneg (by norm_num) (by wr_linarith)
  have hcsq0 : 0 ≤ (c : ℝ) * Real.sqrt (Real.logb 2 (2 * ((n1 : ℝ) + 1))) := by positivity
  have hcsq : (c : ℝ) * Real.sqrt (Real.logb 2 (2 * ((n1 : ℝ) + 1))) ≤
      (c : ℝ) * Real.sqrt (Real.logb 2 (2 * ((n2 : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg c)
  exact mul_le_mul hcsq hll hll0 (le_trans hcsq0 hcsq)

private lemma td_encode_bounds (D : TreeDecomp) :
    D.k + 2 * D.treeEdges.length + 2 ≤ D.encode.length ∧
    (D.bags.map fun b => b.length + 1).sum + 2 * D.treeEdges.length + 2 = D.encode.length := by
  unfold TreeDecomp.encode encLists encPairs
  have h1 : (D.bags.flatMap encList).length = (D.bags.map fun b => b.length + 1).sum := by
    induction D.bags with
    | nil => simp
    | cons b bs ih => simp [encList, ih]; wr_omega
  have h2 : (D.treeEdges.flatMap fun e => [e.1, e.2]).length = 2 * D.treeEdges.length := by
    induction D.treeEdges with
    | nil => simp
    | cons e es ih => simp [ih]; wr_omega
  have h3 : D.bags.length ≤ (D.bags.map fun b => b.length + 1).sum := by
    induction D.bags with
    | nil => simp
    | cons b bs ih => simp; wr_omega
  have hlen : (D.bags.length :: D.bags.flatMap encList ++
      (D.treeEdges.length :: D.treeEdges.flatMap fun e => [e.1, e.2])).length =
      1 + (D.bags.flatMap encList).length + 1 + (D.treeEdges.flatMap fun e => [e.1, e.2]).length := by
    simp; wr_omega
  unfold TreeDecomp.k
  wr_omega

private lemma totalBagWords_le_comp_sum (X : List ℕ) (Ds : List TreeDecomp) :
    let totEnc := (Ds.map fun D => D.encode.length).sum
    totalBagWords X Ds ≤ (X.length + 1) * totEnc + X.length + 2 ∧
    sumCompKVal Ds ≤ totEnc ∧
    2 * sumCompEVal Ds ≤ totEnc ∧
    start (fun i => (Ds.getD i ⟨[], []⟩).encode) Ds.length = totEnc := by
  have hstart : start (fun i => (Ds.getD i ⟨[], []⟩).encode) Ds.length =
      (Ds.map fun D => D.encode.length).sum := by
    have hgen : ∀ k ≤ Ds.length,
        start (fun i => (Ds.getD i ⟨[], []⟩).encode) k =
        ((Ds.take k).map fun D => D.encode.length).sum := by
      intro k
      induction k with
      | zero => intro _; simp [start]
      | succ k ih =>
        intro hk
        rw [start_succ, ih (by wr_omega), List.take_add_one,
          List.getElem?_eq_getElem (by wr_omega), Option.toList_some, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton,
          List.getD_eq_getElem _ _ (by wr_omega)]
    simpa using hgen Ds.length le_rfl
  have hK : sumCompKVal Ds ≤ (Ds.map fun D => D.encode.length).sum := by
    clear hstart
    unfold sumCompKVal
    induction Ds with
    | nil => simp
    | cons D rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have := (td_encode_bounds D).1; wr_omega
  have hE : 2 * sumCompEVal Ds ≤ (Ds.map fun D => D.encode.length).sum := by
    clear hstart hK
    unfold sumCompEVal
    induction Ds with
    | nil => simp
    | cons D rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have := (td_encode_bounds D).1; wr_omega
  have hB : totalBagWords X Ds ≤ (X.length + 1) * (Ds.map fun D => D.encode.length).sum + X.length + 2 := by
    clear hstart hK hE
    unfold totalBagWords glueTreeDecomps encLists
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hcomp : ∀ D : TreeDecomp,
        ((D.bags.map (X ++ ·)).flatMap encList).length ≤ (X.length + 1) * D.encode.length := by
      intro D
      have hsub : ((D.bags.map (X ++ ·)).flatMap encList).length =
          D.k * X.length + (D.bags.map fun b => b.length + 1).sum := by
        unfold TreeDecomp.k
        induction D.bags with
        | nil => simp
        | cons b bs ih =>
          simp only [List.map_cons, List.flatMap_cons, encList, List.length_append, List.length_cons,
            List.sum_cons, ih]
          rw [Nat.add_mul, Nat.one_mul]; wr_omega
      obtain ⟨hbd1, hbd2⟩ := td_encode_bounds D
      have hmul : D.k * X.length ≤ D.encode.length * X.length :=
        Nat.mul_le_mul_right X.length (by wr_omega)
      wr_nlinarith
    have hsum : ((Ds.flatMap fun D => D.bags.map (X ++ ·)).flatMap encList).length ≤
        (X.length + 1) * (Ds.map fun D => D.encode.length).sum := by
      induction Ds with
      | nil => simp
      | cons D rest ih =>
        simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.map_cons,
          List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add (hcomp D) ih
    have hXlen : (encList X).length = X.length + 1 := by simp [encList]
    wr_omega
  exact ⟨hB, hK, hE, hstart⟩

/-- Upper bound on the workspace of a single component `i` (normal finish branch, excluding
`folioApexMarkerExit`). -/
noncomputable def folioApexCompFinSpace (c₀ : ℕ) (C_wt : ℕ → ℕ) (a kDyn mX ciLen degSum : ℕ) : ℕ :=
  let n₀ := a + ciLen
  let mCap := mX + degSum
  4 + folioApexBuildCompSpace a ciLen mX degSum + (n₀ + 1 + 4 * mCap) + 5 * n₀ +
    folioApexSweepSpace c₀ n₀ mCap + folioApexCompFinishSpace C_wt n₀ mCap kDyn

/-- Upper bound on the time-credit budget of a single component `i` (normal finish branch). -/
noncomputable def folioApexCompFinCost (c₀ : ℕ) (C_wt : ℕ → ℕ) (a kDyn mX ciLen degSum : ℕ) : ℕ :=
  let n₀ := a + ciLen
  let mCap := mX + degSum
  folioApexBuildCompCost a ciLen mX degSum + (n₀ + 1 + 4 * mCap) + incBuildCost n₀ mCap +
    (150 * (2 * mCap) + 420 * n₀ + 340) + folioApexSweepCost c₀ n₀ mCap +
    folioApexCompFinishCost C_wt n₀ mCap kDyn + 400

/-- Upper bound on the workspace of `folioApexMarkerExit` for any component of `G` with apex set of
size `a`. -/
noncomputable def folioApexMarkSpaceMax (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (N a p kDyn : ℕ) : ℕ :=
  folioApexMarkerExitSpace C_wt C_bq N (a + N) (a * a + N) p kDyn

/-- Upper bound on the time-credit budget of `folioApexMarkerExit` for any component of `G`. -/
noncomputable def folioApexMarkCostMax (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ)
    (N a p kDyn : ℕ) : ℕ :=
  folioApexMarkerExitCost C_wt C_bq N N (a + N) (a * a + N) p kDyn

/-- Total space needed for components `k .. r - 1` (assuming no marker hit). -/
noncomputable def folioApexSuffixCompSpace {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn k : ℕ) : ℕ :=
  ((List.range (gd.comps.length - k)).map fun j =>
    let C := gd.comps.getD (k + j) []
    folioApexCompFinSpace c₀ C_wt X.length kDyn gd.xEdges.length C.length (compDegSum gd.G_simp C)).sum

/-- Total time credits needed for components `k .. r - 1` (assuming no marker hit). -/
noncomputable def folioApexSuffixCompCost {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn k : ℕ) : ℕ :=
  ((List.range (gd.comps.length - k)).map fun j =>
    let C := gd.comps.getD (k + j) []
    folioApexCompFinCost c₀ C_wt X.length kDyn gd.xEdges.length C.length (compDegSum gd.G_simp C) + 120).sum

private lemma sum_range_shift_m {f : ℕ → ℕ} {r k : ℕ} (hk : k < r) :
    ((List.range (r - k)).map fun j => f (k + j)).sum =
    f k + ((List.range (r - (k + 1))).map fun j => f (k + 1 + j)).sum := by
  rw [show r - k = (r - (k + 1)) + 1 by wr_omega,
    List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero, List.map_map]
  refine congrArg (fun x : ℕ => f k + x) (congrArg List.sum (List.map_congr_left fun j _ => ?_))
  dsimp only [Function.comp_apply]
  rw [show k + (j + 1) = k + 1 + j by wr_omega]

private lemma folioApexSuffixCompSpace_step {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn k : ℕ) (hk : k < gd.comps.length) :
    folioApexSuffixCompSpace gd c₀ C_wt kDyn k =
      folioApexCompFinSpace c₀ C_wt X.length kDyn gd.xEdges.length (gd.comps.getD k []).length
        (compDegSum gd.G_simp (gd.comps.getD k [])) +
      folioApexSuffixCompSpace gd c₀ C_wt kDyn (k + 1) :=
  sum_range_shift_m
    (f := fun idx => folioApexCompFinSpace c₀ C_wt X.length kDyn gd.xEdges.length
      (gd.comps.getD idx []).length (compDegSum gd.G_simp (gd.comps.getD idx []))) hk

private lemma folioApexSuffixCompCost_step {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn k : ℕ) (hk : k < gd.comps.length) :
    folioApexSuffixCompCost gd c₀ C_wt kDyn k =
      folioApexCompFinCost c₀ C_wt X.length kDyn gd.xEdges.length (gd.comps.getD k []).length
        (compDegSum gd.G_simp (gd.comps.getD k [])) + 120 +
      folioApexSuffixCompCost gd c₀ C_wt kDyn (k + 1) :=
  sum_range_shift_m
    (f := fun idx => folioApexCompFinCost c₀ C_wt X.length kDyn gd.xEdges.length
      (gd.comps.getD idx []).length (compDegSum gd.G_simp (gd.comps.getD idx [])) + 120) hk

private lemma folioApexSuffixCompSpace_nil {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn : ℕ) :
    folioApexSuffixCompSpace gd c₀ C_wt kDyn gd.comps.length = 0 := by
  simp [folioApexSuffixCompSpace]

private lemma folioApexMarkerExitSpace_mono_nm {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {Gn1 Gn2 n1 n2 m1 m2 p kDyn : ℕ}
    (hGn : Gn1 ≤ Gn2) (hn : n1 ≤ n2) (hm : m1 ≤ m2) :
    folioApexMarkerExitSpace C_wt C_bq Gn1 n1 m1 p kDyn ≤
    folioApexMarkerExitSpace C_wt C_bq Gn2 n2 m2 p kDyn := by
  unfold folioApexMarkerExitSpace folioApexExtractQuotSpace witnessBound
  dsimp only
  have h1 : C_wt kDyn * (2 * n1 + m1 + 2) ≤ C_wt kDyn * (2 * n2 + m2 + 2) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) *
      (2 * n1 + m1 + C_wt kDyn * (2 * n1 + m1 + 2) + 2) ≤
      C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) *
      (2 * n2 + m2 + C_wt kDyn * (2 * n2 + m2 + 2) + 2) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : (p * p + 1) * (n1 + 1 + 1) ≤ (p * p + 1) * (n2 + 1 + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h3' : (p * p + 1) * (n1 + 1) ≤ (p * p + 1) * (n2 + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

private lemma folioApexMarkerExitCost_mono_nm {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {Gn1 Gn2 Gm1 Gm2 n1 n2 m1 m2 p kDyn : ℕ}
    (hGn : Gn1 ≤ Gn2) (hGm : Gm1 ≤ Gm2) (hn : n1 ≤ n2) (hm : m1 ≤ m2) :
    folioApexMarkerExitCost C_wt C_bq Gn1 Gm1 n1 m1 p kDyn ≤
    folioApexMarkerExitCost C_wt C_bq Gn2 Gm2 n2 m2 p kDyn := by
  unfold folioApexMarkerExitCost
  dsimp only
  have h1 : C_wt kDyn * (2 * n1 + m1 + 2) ≤ C_wt kDyn * (2 * n2 + m2 + 2) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) *
      (2 * n1 + m1 + C_wt kDyn * (2 * n1 + m1 + 2) + 2) ≤
      C_bq (widthTestBound kDyn, (apexGridBagFormula p).encode) *
      (2 * n2 + m2 + C_wt kDyn * (2 * n2 + m2 + 2) + 2) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

private lemma folioApexSweepSpace_mono_m {c₀ n₀ m1 m2 : ℕ} (hm : m1 ≤ m2) :
    folioApexSweepSpace c₀ n₀ m1 ≤ folioApexSweepSpace c₀ n₀ m2 := by
  unfold folioApexSweepSpace dynTotalSpace folioApexSweepMaxOps
  have h1 : (4 * m1 + 9 * n₀ + 2) * (dynAmortizedCost c₀ (n₀ + 1) + c₀ + 1) ≤
      (4 * m2 + 9 * n₀ + 2) * (dynAmortizedCost c₀ (n₀ + 1) + c₀ + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private lemma folioApexSweepCost_mono_m {c₀ n₀ m1 m2 : ℕ} (hm : m1 ≤ m2) :
    folioApexSweepCost c₀ n₀ m1 ≤ folioApexSweepCost c₀ n₀ m2 := by
  unfold folioApexSweepCost folioApexSweepMaxOps
  have h1 : (4 * m1 + 9 * n₀ + 2) * (dynAmortizedCost c₀ (n₀ + 1) + c₀ + 150) ≤
      (4 * m2 + 9 * n₀ + 2) * (dynAmortizedCost c₀ (n₀ + 1) + c₀ + 150) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private lemma folioApexCompFinishSpace_mono_m {C_wt : ℕ → ℕ} {n₀ m1 m2 kDyn : ℕ} (hm : m1 ≤ m2) :
    folioApexCompFinishSpace C_wt n₀ m1 kDyn ≤ folioApexCompFinishSpace C_wt n₀ m2 kDyn := by
  unfold folioApexCompFinishSpace folioApexExtractCompSpace
  have h1 : C_wt kDyn * (n₀ + m1 + 1) ≤ C_wt kDyn * (n₀ + m2 + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

private lemma folioApexCompFinishCost_mono_m {C_wt : ℕ → ℕ} {n₀ m1 m2 kDyn : ℕ} (hm : m1 ≤ m2) :
    folioApexCompFinishCost C_wt n₀ m1 kDyn ≤ folioApexCompFinishCost C_wt n₀ m2 kDyn := by
  unfold folioApexCompFinishCost
  have h1 : C_wt kDyn * (n₀ + m1 + 1) ≤ C_wt kDyn * (n₀ + m2 + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

private lemma sum_range_add_m {r : ℕ} {f g : ℕ → ℕ} :
    ((List.range r).map fun i => f i + g i).sum =
    ((List.range r).map f).sum + ((List.range r).map g).sum := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ, ih]; wr_omega

private lemma sum_range_const_m {r c : ℕ} :
    ((List.range r).map fun _ => c).sum = r * c := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ, ih, Nat.succ_mul]

private lemma sum_range_mul_left_m {r c : ℕ} {f : ℕ → ℕ} :
    ((List.range r).map fun i => c * f i).sum = c * ((List.range r).map f).sum := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ, ih, Nat.mul_add]

private lemma sum_range_mul_right_m {r c : ℕ} {f : ℕ → ℕ} :
    ((List.range r).map fun i => f i * c).sum = ((List.range r).map f).sum * c := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ, ih, Nat.add_mul]

private lemma sum_range_le_m {r : ℕ} {f g : ℕ → ℕ} (h : ∀ i < r, f i ≤ g i) :
    ((List.range r).map f).sum ≤ ((List.range r).map g).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    exact Nat.add_le_add (ih fun i hi => h i (by wr_omega)) (h r (by wr_omega))

/-- Summed component space and cost bounds against the components of `folioApexBudget`. -/
private lemma folioApexSuffixComp_bounds {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn : ℕ) :
    let N := G.size
    let a := X.length
    let sumScale := a * a + a + 4
    let nMax := a + N
    let dynStep := dynAmortizedCost c₀ (nMax + 1) + c₀ + 150
    let sweepTot := 4 * (c₀ * (sumScale * N + 2) + (4 * sumScale * N + 8) * dynStep)
    let compWtTot := C_wt kDyn * (sumScale * N + 2)
    folioApexSuffixCompSpace gd c₀ C_wt kDyn 0 ≤
      sweepTot + 2 * compWtTot + 100 * (sumScale * N + 1) ∧
    folioApexSuffixCompCost gd c₀ C_wt kDyn 0 ≤
      sweepTot + 85 * compWtTot + 2000 * (sumScale * N + 1) ∧
    ((List.range gd.comps.length).map fun i =>
      let C := gd.comps.getD i []
      C_wt kDyn * ((a + C.length) + (gd.xEdges.length + compDegSum gd.G_simp C) + 1)).sum ≤
      compWtTot := by
  intro N a sumScale nMax dynStep sweepTot compWtTot
  wr_set r := gd.comps.length
  have hr_le : r ≤ N := gd.hComps_r.trans (by unfold N Graph.size; wr_omega)
  have hsumC : ((List.range r).map fun i => (gd.comps.getD i []).length).sum ≤ N := by
    have h1 := gd.sum_comp_len_le
    have h2 : (compVertsList gd.comps).length =
        ((List.range r).map fun i => (gd.comps.getD i []).length).sum := by
      rw [compVertsList_eq_targets, length_targets]; unfold start; rfl
    have : G.n ≤ N := by unfold N Graph.size; wr_omega
    wr_omega
  have hsumD : ((List.range r).map fun i => compDegSum gd.G_simp (gd.comps.getD i [])).sum ≤ 2 * N := by
    have h1 := gd.sum_compDegSum_le
    have h2 : G.m ≤ N := by unfold N Graph.size; wr_omega
    have h3 : gd.G_simp.m ≤ G.m := gd.hSimp_m
    dsimp only [r]; wr_omega
  have hmX_aa : gd.xEdges.length ≤ a * a := gd.hxEdges_le_aa
  have hC_le_N : ∀ i < r, (gd.comps.getD i []).length ≤ N := fun i hi => by
    have hmem : (gd.comps.getD i []).length ≤ ((List.range r).map fun j => (gd.comps.getD j []).length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    wr_omega
  have hdyn_le : ∀ i < r, dynAmortizedCost c₀ (a + (gd.comps.getD i []).length + 1) + c₀ + 150 ≤ dynStep :=
    fun i hi => by
      have h1 := dynAmortizedCost_mono_m (c := c₀) (show a + (gd.comps.getD i []).length + 1 ≤ nMax + 1 by
        have := hC_le_N i hi; dsimp only [nMax]; wr_omega)
      dsimp only [dynStep]; wr_omega
  have hsum_n : ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum ≤ (a + 1) * N := by
    rw [sum_range_add_m, sum_range_const_m]
    have : r * a ≤ N * a := Nat.mul_le_mul_right a hr_le
    wr_nlinarith
  have hsum_m : ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum ≤
      (a * a + 2) * N := by
    rw [sum_range_add_m, sum_range_const_m]
    have h1 : r * gd.xEdges.length ≤ N * (a * a) := Nat.mul_le_mul hr_le hmX_aa
    wr_nlinarith
  have hsum_nm1 : ((List.range r).map fun i =>
      (a + (gd.comps.getD i []).length) + (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1).sum ≤
      sumScale * N := by
    have hsplit : ((List.range r).map fun i =>
        (a + (gd.comps.getD i []).length) + (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1).sum =
        ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum +
        ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum +
        ((List.range r).map fun _ => 1).sum := by
      rw [← sum_range_add_m, ← sum_range_add_m]
    rw [hsplit, sum_range_const_m]
    dsimp only [sumScale]; wr_nlinarith
  have hsum_n2 : ((List.range r).map fun i => a + (gd.comps.getD i []).length + 2).sum ≤ sumScale * N := by
    rw [sum_range_add_m, sum_range_const_m]
    dsimp only [sumScale]; wr_nlinarith
  have hsum_ops : ((List.range r).map fun i =>
      folioApexSweepMaxOps (a + (gd.comps.getD i []).length) (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i []))).sum ≤
      16 * sumScale * N := by
    calc ((List.range r).map fun i =>
            folioApexSweepMaxOps (a + (gd.comps.getD i []).length) (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i []))).sum
        = ((List.range r).map fun i =>
            4 * (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) +
              9 * (a + (gd.comps.getD i []).length) + 2).sum := by
            rfl
      _ = 4 * ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum +
          9 * ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum + r * 2 := by
            rw [sum_range_add_m, sum_range_add_m, sum_range_mul_left_m, sum_range_mul_left_m, sum_range_const_m]
      _ ≤ 4 * ((a * a + 2) * N) + 9 * ((a + 1) * N) + N * 2 := by
            have := Nat.mul_le_mul_left 4 hsum_m
            have := Nat.mul_le_mul_left 9 hsum_n
            wr_omega
      _ ≤ 16 * sumScale * N := by dsimp only [sumScale]; wr_nlinarith
  have hwt_sum : ((List.range r).map fun i =>
      C_wt kDyn * ((a + (gd.comps.getD i []).length) +
        (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)).sum ≤ compWtTot := by
    rw [sum_range_mul_left_m]
    exact Nat.mul_le_mul_left (C_wt kDyn) (by wr_omega)
  have hsw_c0 : c₀ * ((List.range r).map fun i => a + (gd.comps.getD i []).length + 2).sum ≤
      4 * (c₀ * (sumScale * N + 2)) := by
    have h1 := Nat.mul_le_mul_left c₀ hsum_n2
    have h2 : c₀ * (sumScale * N) ≤ c₀ * (sumScale * N + 2) := Nat.mul_le_mul_left c₀ (by wr_omega)
    wr_omega
  have hsw_ops : ((List.range r).map fun i =>
      folioApexSweepMaxOps (a + (gd.comps.getD i []).length) (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i []))).sum *
        dynStep ≤ 4 * ((4 * sumScale * N + 8) * dynStep) := by
    have := Nat.mul_le_mul_right dynStep hsum_ops
    wr_nlinarith
  have hsp : folioApexSuffixCompSpace gd c₀ C_wt kDyn 0 ≤ sweepTot + 2 * compWtTot + 100 * (sumScale * N + 1) := by
    unfold folioApexSuffixCompSpace
    simp only [Nat.sub_zero, Nat.zero_add]
    have hpt : ∀ i < r,
        folioApexCompFinSpace c₀ C_wt a kDyn gd.xEdges.length (gd.comps.getD i []).length
          (compDegSum gd.G_simp (gd.comps.getD i [])) ≤
        c₀ * (a + (gd.comps.getD i []).length + 2) +
        folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
          (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) * dynStep +
        2 * (C_wt kDyn * ((a + (gd.comps.getD i []).length) +
          (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)) +
        (14 * (a + (gd.comps.getD i []).length) +
          8 * (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 25) := fun i hi => by
      unfold folioApexCompFinSpace folioApexBuildCompSpace folioApexSweepSpace dynTotalSpace folioApexCompFinishSpace folioApexExtractCompSpace
      dsimp only
      have hdm := hdyn_le i hi
      have hmul : folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) *
            (dynAmortizedCost c₀ (a + (gd.comps.getD i []).length + 1) + c₀ + 1) ≤
          folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) * dynStep :=
        Nat.mul_le_mul_left _ (by wr_omega)
      have hc0_eq : a + (gd.comps.getD i []).length + 1 + 1 = a + (gd.comps.getD i []).length + 2 := by wr_omega
      rw [hc0_eq]; wr_omega
    calc ((List.range r).map fun i =>
            folioApexCompFinSpace c₀ C_wt a kDyn gd.xEdges.length (gd.comps.getD i []).length
              (compDegSum gd.G_simp (gd.comps.getD i []))).sum
        ≤ ((List.range r).map fun i =>
            c₀ * (a + (gd.comps.getD i []).length + 2) +
            folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
              (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) * dynStep +
            2 * (C_wt kDyn * ((a + (gd.comps.getD i []).length) +
              (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)) +
            (14 * (a + (gd.comps.getD i []).length) +
              8 * (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 25)).sum :=
          sum_range_le_m hpt
      _ = c₀ * ((List.range r).map fun i => a + (gd.comps.getD i []).length + 2).sum +
          ((List.range r).map fun i => folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i []))).sum * dynStep +
          2 * ((List.range r).map fun i => C_wt kDyn * ((a + (gd.comps.getD i []).length) +
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)).sum +
          (14 * ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum +
            8 * ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum +
            r * 25) := by
          rw [sum_range_add_m, sum_range_add_m, sum_range_add_m, sum_range_add_m, sum_range_add_m,
            sum_range_mul_left_m, sum_range_mul_right_m, sum_range_mul_left_m,
            sum_range_mul_left_m, sum_range_mul_left_m, sum_range_const_m]
          simp only [sum_range_mul_left_m]
      _ ≤ sweepTot + 2 * compWtTot + 100 * (sumScale * N + 1) := by
          have hlin : 14 * ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum +
              8 * ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum +
              r * 25 ≤ 100 * (sumScale * N + 1) := by
            have := Nat.mul_le_mul_left 14 hsum_n
            have := Nat.mul_le_mul_left 8 hsum_m
            dsimp only [sumScale]; wr_nlinarith
          dsimp only [sweepTot]; wr_omega
  have hct : folioApexSuffixCompCost gd c₀ C_wt kDyn 0 ≤ sweepTot + 85 * compWtTot + 2000 * (sumScale * N + 1) := by
    unfold folioApexSuffixCompCost
    simp only [Nat.sub_zero, Nat.zero_add]
    have hpt : ∀ i < r,
        folioApexCompFinCost c₀ C_wt a kDyn gd.xEdges.length (gd.comps.getD i []).length
          (compDegSum gd.G_simp (gd.comps.getD i [])) + 120 ≤
        c₀ * (a + (gd.comps.getD i []).length + 2) +
        folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
          (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) * dynStep +
        85 * (C_wt kDyn * ((a + (gd.comps.getD i []).length) +
          (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)) +
        (1500 * (a + (gd.comps.getD i []).length) +
          1450 * (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 2500) := fun i hi => by
      unfold folioApexCompFinCost folioApexBuildCompCost incBuildCost folioApexSweepCost folioApexCompFinishCost
      dsimp only
      have hdm := hdyn_le i hi
      have hmul : folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) *
            (dynAmortizedCost c₀ (a + (gd.comps.getD i []).length + 1) + c₀ + 150) ≤
          folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) * dynStep :=
        Nat.mul_le_mul_left _ hdm
      wr_omega
    calc ((List.range r).map fun i =>
            folioApexCompFinCost c₀ C_wt a kDyn gd.xEdges.length (gd.comps.getD i []).length
              (compDegSum gd.G_simp (gd.comps.getD i [])) + 120).sum
        ≤ ((List.range r).map fun i =>
            c₀ * (a + (gd.comps.getD i []).length + 2) +
            folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
              (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) * dynStep +
            85 * (C_wt kDyn * ((a + (gd.comps.getD i []).length) +
              (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)) +
            (1500 * (a + (gd.comps.getD i []).length) +
              1450 * (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 2500)).sum :=
          sum_range_le_m hpt
      _ = c₀ * ((List.range r).map fun i => a + (gd.comps.getD i []).length + 2).sum +
          ((List.range r).map fun i => folioApexSweepMaxOps (a + (gd.comps.getD i []).length)
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i []))).sum * dynStep +
          85 * ((List.range r).map fun i => C_wt kDyn * ((a + (gd.comps.getD i []).length) +
            (gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])) + 1)).sum +
          (1500 * ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum +
            1450 * ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum +
            r * 2500) := by
          rw [sum_range_add_m, sum_range_add_m, sum_range_add_m, sum_range_add_m, sum_range_add_m,
            sum_range_mul_left_m, sum_range_mul_right_m, sum_range_mul_left_m,
            sum_range_mul_left_m, sum_range_mul_left_m, sum_range_const_m]
          simp only [sum_range_mul_left_m]
      _ ≤ sweepTot + 85 * compWtTot + 2000 * (sumScale * N + 1) := by
          have hlin : 1500 * ((List.range r).map fun i => a + (gd.comps.getD i []).length).sum +
              1450 * ((List.range r).map fun i => gd.xEdges.length + compDegSum gd.G_simp (gd.comps.getD i [])).sum +
              r * 2500 ≤ 2000 * (sumScale * N + 1) := by
            have := Nat.mul_le_mul_left 1500 hsum_n
            have := Nat.mul_le_mul_left 1450 hsum_m
            dsimp only [sumScale]; wr_nlinarith
          dsimp only [sweepTot]; wr_omega
  exact ⟨hsp, hct, hwt_sum⟩

/-! ## Section 2: Parameter & formula emission (`folioApexEmitListDoubling`,
`folioApexEmitAllParams`) -/

/-- Doubling-cap list emitter returning the exact runtime scratch end pointer: repeatedly invokes
`emitCodeListCapped` with `cap = 1, 2, 4, …` until it succeeds, writes `(outBuf, L)` at `(h, h+1)`,
and returns `outBuf + cap + 3 + 5 * cap`. -/
wram_def folioApexEmitListDoubling (emitCapP : ℕ) (lenProgPtr, wordProgPtr, x, h) {
  cap := 1
  done := 0
  outBuf := h + 2
  L := 0
  while done == 0 {
    buf := outBuf + cap
    res := emitCapP(lenProgPtr, wordProgPtr, x, cap, outBuf, buf)
    if res {
      L := res - 1
      done := 1
    } else {
      cap := 2 * cap
    }
  }
  mem[h] := outBuf
  mem[h + 1] := L
  return outBuf + cap + 3 + 5 * cap
}

/-- Workspace (in words) of `folioApexEmitListDoubling`. -/
noncomputable def folioApexEmitListDoublingSpace
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (x : ℕ) : ℕ :=
  5 + 12 * max 1 (minListCap cLen cWord hLen hWord x)

/-- Specification of `folioApexEmitListDoubling`. -/
noncomputable def folioApexEmitListDoublingSpec (w : ℕ)
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) :
    Spec (ℕ × ℕ) where
  pre := fun (x, r) args => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (h : ℕ),
    let sp := folioApexEmitListDoublingSpace cLen cWord hLen hWord x
    ⌜args = [lenPtr, wordPtr, x, h] ∧
      lenPtr + (codeArr cLen).length < 2 ^ w ∧
      wordPtr + (codeArr cWord).length < 2 ^ w ∧
      h + sp + r < 2 ^ w ∧
      x < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list lenPtr (codeArr cLen) *
    Assn.list wordPtr (codeArr cWord) *
    Assn.free h (sp + r) *
    $ (emitCodeListDoublingCost cLen cWord hLen hWord x : ℤ)
  post := fun (x, r) args ret => ⨆ (lenPtr : ℕ) (wordPtr : ℕ) (h : ℕ),
    let sp := folioApexEmitListDoublingSpace cLen cWord hLen hWord x
    let L := (fList x).length
    ⌜args = [lenPtr, wordPtr, x, h] ∧
      h + 2 + L ≤ ret ∧ ret ≤ h + sp⌝ *
    Assn.list lenPtr (codeArr cLen) *
    Assn.list wordPtr (codeArr cWord) *
    (h ↦ h + 2) * (h + 1 ↦ L) *
    Assn.list (h + 2) (fList x) *
    Assn.block (h + 2 + L) (ret - (h + 2 + L)) *
    Assn.free ret r

private lemma evalStepCost_mono_m {a b : ℕ} (h : a ≤ b) : evalStepCost a ≤ evalStepCost b := by
  unfold evalStepCost
  have := Nat.size_le_size h; wr_omega

private lemma evalStepCost_ge_360 {K : ℕ} (hK : 2 ≤ K) : 360 ≤ evalStepCost K := by
  unfold evalStepCost
  have hs : 2 ≤ Nat.size K := by
    by_contra hlt; push Not at hlt
    have h1 : K < 2 ^ Nat.size K := Nat.lt_size_self K
    have h2 : 2 ^ Nat.size K ≤ 2 ^ 1 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    wr_omega
  wr_omega

set_option maxHeartbeats 800000 in
theorem folioApexEmitListDoubling_meets {w : ℕ} {prog : Program} {f emitCapP : ℕ}
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0))
    (hp : prog.procs[f]? = some (folioApexEmitListDoubling emitCapP))
    (hEmit : Meets w prog emitCapP (emitCodeListCappedSpec w cLen cWord hLen hWord)) :
    Meets w prog f (folioApexEmitListDoublingSpec w cLen cWord hLen hWord) := by
  sep_enter ⟨x, r⟩ with hlenP hwordP hhP hxP hw8
  wr_set mcap := minListCap cLen cWord hLen hWord x
  wr_set K := 2 * max 1 mcap
  wr_set sp := folioApexEmitListDoublingSpace cLen cWord hLen hWord x
  wr_set L := (fList x).length
  have hK2 : 2 ≤ K := by dsimp [K]; wr_omega
  have hsp_eq : sp = 5 + 6 * K := by dsimp [sp, folioApexEmitListDoublingSpace, K]; wr_omega
  have hK_fit : K + 1 < 2 ^ w := by wr_omega
  have hL_le_mcap : L ≤ mcap := le_trans (le_max_right _ _) (le_max_left _ _)
  have hES_ge : 360 ≤ evalStepCost K := evalStepCost_ge_360 hK2
  have hcost_def : emitCodeListDoublingCost cLen cWord hLen hWord x =
      (L + 1) * (4 * K * (evalStepCost K + 120) + 520) + 120 := by
    unfold emitCodeListDoublingCost evalCodeDoublingCost; dsimp only [K, L, mcap]
  have hinit_cred :
      (1 - ((0 : ℕ) : ℤ)) * ((L : ℤ) + 1) * (2 * (2 * (K : ℤ) - (1 : ℕ)) * ((evalStepCost K : ℤ) + 120) + 200) + 80 + 40 ≤
      (emitCodeListDoublingCost cLen cWord hLen hWord x : ℤ) := by
    have hnat : (L + 1) * (2 * (2 * K - 1) * (evalStepCost K + 120) + 200) + 120 ≤
        (L + 1) * (4 * K * (evalStepCost K + 120) + 520) + 120 := by
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_left (L + 1)
      have h1 : 2 * (2 * K - 1) ≤ 4 * K := by wr_omega
      have h2 := Nat.mul_le_mul_right (evalStepCost K + 120) h1
      wr_omega
    have hz1 : 2 * (2 * (K : ℤ) - (1 : ℕ)) = ((2 * (2 * K - 1) : ℕ) : ℤ) := by wr_omega
    rw [hcost_def]; simp only [Nat.cast_zero, sub_zero, one_mul]
    rw [hz1]
    have hz : (((L + 1) * (2 * (2 * K - 1) * (evalStepCost K + 120) + 200) + 120 : ℕ) : ℤ) ≤
        (((L + 1) * (4 * K * (evalStepCost K + 120) + 520) + 120 : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hz ⊢; wr_linarith
  have hsplit0 : sp + r = 2 + (9 + (sp - 11 + r)) := by wr_omega
  rw [hsplit0]
  sep_apply Assn.free_add' h 2 (9 + (sp - 11 + r))
  sep_apply Assn.free_add' (h + 2) 9 (sp - 11 + r)
  sep_apply free_le_block_m (h + 2) 9
  sep_step; sep_step; sep_step; sep_step -- cap, done, outBuf, L
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[lenPtr, wordPtr, x, h, st.1, st.2.1, h + 2, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      1 ≤ st.1 ∧ st.1 ≤ K ∧ (st.2.1 = 0 ∨ st.2.1 = 1) ∧
        (st.2.1 = 1 → st.2.2.1 = L ∧ L ≤ st.1),
      (1 - (st.2.1 : ℤ)) * ((L : ℤ) + 1) *
        (2 * (2 * (K : ℤ) - (st.1 : ℤ)) * ((evalStepCost K : ℤ) + 120) + 200) + 80,
      [Assn.list lenPtr (codeArr cLen),
       Assn.list wordPtr (codeArr cWord),
       Assn.free h 2,
       if st.2.1 = 1 then
         Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (6 * st.1 + 3 - L)
       else
         Assn.block (h + 2) (6 * st.1 + 3),
       Assn.free (h + 5 + 6 * st.1) (sp - (5 + 6 * st.1) + r)]⟩ : SInv))
    (fun st => (1 - st.2.1) * (K + 1 - st.1) + (1 - st.2.1))
    from (1, 0, 0, 0, 0) with ⟨cap, done, Lv, buf_t, res_t⟩
  · have hdone0 : done = 0 := by wr_omega
    have hite0 : (if done = 1 then
        Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (6 * cap + 3 - L)
      else Assn.block (h + 2) (6 * cap + 3)) = Assn.block (h + 2) (6 * cap + 3) :=
      ite_eq_right (by wr_omega)
    sep_apply hite0
    have hsp_cap : Assn.block (h + 2) (6 * cap + 3) =
        Assn.block (h + 2) cap * Assn.block (h + 2 + cap) (3 + 5 * cap) := by
      rw [← Assn.block_add]; congr 1; wr_omega
    sep_apply hsp_cap
    have hcap_fit : cap + 1 < 2 ^ w := by wr_omega
    have hbuf_fit : (h + 2 + cap) + 3 + 5 * cap < 2 ^ w := by wr_omega
    have hout_fit : h + 2 + cap < 2 ^ w := by wr_omega
    sep_step -- buf := outBuf + cap
    subst hbuf
    have hcost_step : emitCodeListCappedCost L cap + 80 ≤ (L + 1) * (2 * cap * (evalStepCost K + 120)) := by
      unfold emitCodeListCappedCost evalCodeCappedCost
      have h1 := evalStepCost_mono_m hinv_1
      have h2 : cap * (evalStepCost cap + 75) + 120 + 160 ≤ cap * (evalStepCost K + 75) + 280 := by
        have := Nat.mul_le_mul_left cap (by wr_omega : evalStepCost cap + 75 ≤ evalStepCost K + 75); wr_omega
      have h3 : 200 ≤ (L + 1) * 200 := Nat.le_mul_of_pos_left 200 (by wr_omega)
      have h4 : (L + 1) * (cap * (evalStepCost K + 75) + 280) + 200 ≤
          (L + 1) * (cap * (evalStepCost K + 75) + 480) := by wr_nlinarith
      have h5 : cap * (evalStepCost K + 75) + 480 ≤ 2 * cap * (evalStepCost K + 120) := by wr_nlinarith
      have h6 : (L + 1) * (cap * (evalStepCost K + 75) + 480) ≤
          (L + 1) * (2 * cap * (evalStepCost K + 120)) := Nat.mul_le_mul_left (L + 1) h5
      have h7 : (L + 1) * (cap * (evalStepCost cap + 75) + 120 + 160) ≤
          (L + 1) * (cap * (evalStepCost K + 75) + 280) := Nat.mul_le_mul_left (L + 1) h2
      wr_linarith only [h4, h6, h7]
    sep_step from (x, cap) -- res := emitCapP(...)
    sep_step -- if res
    · have hok : mcap ≤ cap := by
        by_contra hlt; rw [ite_eq_right hlt] at hres; exact hcond_1 hres
      have hres_eq : res = L + 1 := hres.trans (ite_eq_left hok)
      have hite_ok : (if mcap ≤ cap then
          Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (cap - L)
        else Assn.block (h + 2) cap) =
          Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (cap - L) :=
        ite_eq_left hok
      sep_apply hite_ok
      have hL_le_cap : L ≤ cap := hL_le_mcap.trans hok
      have hmerge_ok : Assn.block (h + 2 + L) (cap - L) * Assn.block (h + 2 + cap) (3 + 5 * cap) =
          Assn.block (h + 2 + L) (6 * cap + 3 - L) := by
        have h1 := Assn.block_add (h + 2 + L) (cap - L) (3 + 5 * cap)
        rw [show h + 2 + L + (cap - L) = h + 2 + cap by wr_omega] at h1
        rw [← h1]; congr 1; wr_omega
      sep_apply hmerge_ok
      sep_step -- L := res - 1
      rw [hres_eq, Nat.add_sub_cancel]
      sep_step -- done := 1
      · rw [hdone0]
        simp only [Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, one_mul, zero_mul, ↓reduceIte]
        have h1 : 2 * cap ≤ 2 * (2 * K - cap) := by wr_omega
        have h2 : (L + 1) * (2 * cap * (evalStepCost K + 120)) ≤
            (L + 1) * (2 * (2 * K - cap) * (evalStepCost K + 120) + 200) := by
          apply Nat.mul_le_mul_left (L + 1)
          have := Nat.mul_le_mul_right (evalStepCost K + 120) h1; wr_omega
        have hz : (((L + 1) * (2 * (2 * K - cap) * (evalStepCost K + 120) + 200) : ℕ) : ℤ) =
            ((L : ℤ) + 1) * (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 200) := by
          have hsub : ((2 * K - cap : ℕ) : ℤ) = 2 * (K : ℤ) - (cap : ℤ) := by wr_omega
          push_cast; rw [hsub]
        have h3 : (emitCodeListCappedCost L cap : ℤ) + 80 ≤
            (((L + 1) * (2 * (2 * K - cap) * (evalStepCost K + 120) + 200) : ℕ) : ℤ) := by
          exact_mod_cast hcost_step.trans h2
        try sep_entail
        dsimp only [L] at hz h3 ⊢; wr_linarith only [hz, h3]
    · have hnot : ¬ mcap ≤ cap := by
        intro hle; rw [ite_eq_left hle] at hres; wr_omega
      have hite_fail : (if mcap ≤ cap then
          Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (cap - L)
        else Assn.block (h + 2) cap) = Assn.block (h + 2) cap := ite_eq_right hnot
      sep_apply hite_fail
      sep_apply hsp_cap.symm
      have h2cap_le : 2 * cap ≤ K := by dsimp [K]; wr_omega
      have hgrow : sp - (5 + 6 * cap) + r = 6 * cap + (sp - (5 + 6 * (2 * cap)) + r) := by wr_omega
      rw [hgrow]
      sep_apply Assn.free_add' (h + 5 + 6 * cap) (6 * cap) (sp - (5 + 6 * (2 * cap)) + r)
      sep_apply free_le_block_m (h + 5 + 6 * cap) (6 * cap)
      have hcomb : Assn.block (h + 2) (6 * cap + 3) * Assn.block (h + 5 + 6 * cap) (6 * cap) =
          Assn.block (h + 2) (6 * (2 * cap) + 3) := by
        rw [show h + 5 + 6 * cap = (h + 2) + (6 * cap + 3) by wr_omega, ← Assn.block_add]
        congr 1; wr_omega
      sep_apply hcomb
      sep_step -- cap := 2 * cap
      · rw [hdone0]
        simp only [Nat.cast_zero, sub_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hdiff : ((L : ℤ) + 1) * (2 * (2 * (K : ℤ) - (cap : ℤ)) * ((evalStepCost K : ℤ) + 120) + 200) -
            ((L : ℤ) + 1) * (2 * (2 * (K : ℤ) - (2 * (cap : ℤ))) * ((evalStepCost K : ℤ) + 120) + 200) =
            (((L + 1) * (2 * cap * (evalStepCost K + 120)) : ℕ) : ℤ) := by
          push_cast; ring
        have h3 : (emitCodeListCappedCost L cap : ℤ) + 80 ≤
            (((L + 1) * (2 * cap * (evalStepCost K + 120)) : ℕ) : ℤ) := by exact_mod_cast hcost_step
        try sep_entail
        dsimp only [L] at hdiff h3 ⊢; wr_linarith only [hdiff, h3]
  · have hdone1 : done = 1 := by wr_omega
    obtain ⟨hLv, hLcap⟩ := hinv_3 hdone1
    subst hLv
    have hite1 : (if done = 1 then
        Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (6 * cap + 3 - L)
      else Assn.block (h + 2) (6 * cap + 3)) =
        Assn.list (h + 2) (fList x) * Assn.block (h + 2 + L) (6 * cap + 3 - L) :=
      ite_eq_left hdone1
    sep_apply hite1
    have h2sp : Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) := by simp [Assn.free, Assn.list]
    sep_apply h2sp
    rw [show sp - (5 + 6 * cap) + r = r + (sp - (5 + 6 * cap)) by wr_omega]
    sep_apply Assn.free_add' (h + 5 + 6 * cap) r (sp - (5 + 6 * cap))
    have hret_eq : h + 2 + cap + 3 + 5 * cap = h + 5 + 6 * cap := by wr_omega
    have hblk_eq : 6 * cap + 3 - L = (h + 5 + 6 * cap) - (h + 2 + L) := by wr_omega
    sep_step; sep_step -- mem[h], mem[h + 1]
    rw [hblk_eq]
    sep_run
  · simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, show (6 : ℕ) + 3 = 9 by rfl]
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_linarith only [hinit_cred]))

/-- Top-level runtime parameter & MSO₂-formula emitter of the apex-or-folio step of Lemma 14.1:
computes `kDyn = folioApexWidth p a d`, emits `(folioApexFormula p a d).encode` and
`(apexGridBagFormula p).encode`, writes the 5-word header `(kDyn, phiDynAddr, phiDynLen,
phiBagAddr, phiBagLen)` at `h .. h + 4`, and returns the end pointer. -/
wram_def folioApexEmitAllParams
    (pPair pLoadW pEvalDbl pLoadDL pLoadDW pLoadBL pLoadBW pEmitDbl : ℕ)
    (p, a, d, h) {
  ad := pPair(a, d)
  pad := pPair(p, ad)
  progW := h + 5
  lenW := pLoadW(progW)
  resW := progW + lenW
  endW := pEvalDbl(progW, pad, resW)
  kDyn := mem[resW]
  progDL := endW
  lenDL := pLoadDL(progDL)
  progDW := progDL + lenDL
  lenDW := pLoadDW(progDW)
  endD := pEmitDbl(progDL, progDW, pad, progDW + lenDW)
  phiDynAddr := mem[progDW + lenDW]
  phiDynLen := mem[progDW + lenDW + 1]
  progBL := endD
  lenBL := pLoadBL(progBL)
  progBW := progBL + lenBL
  lenBW := pLoadBW(progBW)
  endB := pEmitDbl(progBL, progBW, p, progBW + lenBW)
  phiBagAddr := mem[progBW + lenBW]
  phiBagLen := mem[progBW + lenBW + 1]
  mem[h] := kDyn
  mem[h + 1] := phiDynAddr
  mem[h + 2] := phiDynLen
  mem[h + 3] := phiBagAddr
  mem[h + 4] := phiBagLen
  return endB
}

/-- Specification of `folioApexEmitAllParams` using the `folioApexParamOverhead (p, a, d)` space &
time budget. -/
noncomputable def folioApexEmitAllParamsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, a, d, rem) args => ⨆ h : ℕ,
    let ov := folioApexParamOverhead (p, a, d)
    ⌜args = [p, a, d, h] ∧ h + ov + rem < 2 ^ w⌝ *
    Assn.free h (ov + rem) *
    $ (ov : ℤ)
  post := fun (p, a, d, rem) args ret =>
    ⨆ (h : ℕ) (phiDynAddr : ℕ) (phiBagAddr : ℕ),
    let kDyn := folioApexWidth p a d
    let φD := (folioApexFormula p a d).encode
    let φB := (apexGridBagFormula p).encode
    let ov := folioApexParamOverhead (p, a, d)
    ⌜args = [p, a, d, h] ∧
      h + 5 ≤ phiDynAddr ∧ phiDynAddr + φD.length ≤ phiBagAddr ∧
      phiBagAddr + φB.length ≤ ret ∧ ret ≤ h + ov⌝ *
    (h ↦ kDyn) * (h + 1 ↦ phiDynAddr) * (h + 2 ↦ φD.length) *
    (h + 3 ↦ phiBagAddr) * (h + 4 ↦ φB.length) *
    Assn.block (h + 5) (phiDynAddr - (h + 5)) *
    Assn.list phiDynAddr φD *
    Assn.block (phiDynAddr + φD.length) (phiBagAddr - (phiDynAddr + φD.length)) *
    Assn.list phiBagAddr φB *
    Assn.block (phiBagAddr + φB.length) (ret - (phiBagAddr + φB.length)) *
    Assn.free ret rem

/-- Fold all live arrays and headers emitted by `folioApexEmitAllParams` into one contiguous
`Assn.block`. -/
private lemma folioApexEmitAllParams_post_le_block {p a d h phiDynAddr phiBagAddr ret : ℕ}
    (h1 : h + 5 ≤ phiDynAddr)
    (h2 : phiDynAddr + (folioApexFormula p a d).encode.length ≤ phiBagAddr)
    (h3 : phiBagAddr + (apexGridBagFormula p).encode.length ≤ ret) :
    (h ↦ folioApexWidth p a d) * (h + 1 ↦ phiDynAddr) *
    (h + 2 ↦ (folioApexFormula p a d).encode.length) *
    (h + 3 ↦ phiBagAddr) * (h + 4 ↦ (apexGridBagFormula p).encode.length) *
    Assn.block (h + 5) (phiDynAddr - (h + 5)) *
    Assn.list phiDynAddr (folioApexFormula p a d).encode *
    Assn.block (phiDynAddr + (folioApexFormula p a d).encode.length)
      (phiBagAddr - (phiDynAddr + (folioApexFormula p a d).encode.length)) *
    Assn.list phiBagAddr (apexGridBagFormula p).encode *
    Assn.block (phiBagAddr + (apexGridBagFormula p).encode.length)
      (ret - (phiBagAddr + (apexGridBagFormula p).encode.length)) ≤
    Assn.block h (ret - h) := by
  wr_set φD := (folioApexFormula p a d).encode
  wr_set φB := (apexGridBagFormula p).encode
  have h5 : (h ↦ folioApexWidth p a d) * (h + 1 ↦ phiDynAddr) * (h + 2 ↦ φD.length) *
      (h + 3 ↦ phiBagAddr) * (h + 4 ↦ φB.length) ≤ Assn.block h 5 := by
    have hL : Assn.list h [folioApexWidth p a d, phiDynAddr, φD.length, phiBagAddr, φB.length] =
        (h ↦ folioApexWidth p a d) * (h + 1 ↦ phiDynAddr) * (h + 2 ↦ φD.length) *
        (h + 3 ↦ phiBagAddr) * (h + 4 ↦ φB.length) := by simp [Assn.list, mul_assoc]
    rw [← hL]; exact Assn.list_le_block rfl
  have hstep :
      (h ↦ folioApexWidth p a d) * (h + 1 ↦ phiDynAddr) * (h + 2 ↦ φD.length) *
      (h + 3 ↦ phiBagAddr) * (h + 4 ↦ φB.length) *
      Assn.block (h + 5) (phiDynAddr - (h + 5)) * Assn.list phiDynAddr φD *
      Assn.block (phiDynAddr + φD.length) (phiBagAddr - (phiDynAddr + φD.length)) *
      Assn.list phiBagAddr φB *
      Assn.block (phiBagAddr + φB.length) (ret - (phiBagAddr + φB.length)) ≤
      Assn.block h 5 * Assn.block (h + 5) (phiDynAddr - (h + 5)) *
      Assn.block phiDynAddr φD.length *
      Assn.block (phiDynAddr + φD.length) (phiBagAddr - (phiDynAddr + φD.length)) *
      Assn.block phiBagAddr φB.length *
      Assn.block (phiBagAddr + φB.length) (ret - (phiBagAddr + φB.length)) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h5 le_rfl)
        (Assn.list_le_block rfl)) le_rfl) (Assn.list_le_block rfl)) le_rfl
  refine hstep.trans (le_of_eq ?_)
  have m1 : Assn.block h 5 * Assn.block (h + 5) (phiDynAddr - (h + 5)) =
      Assn.block h (phiDynAddr - h) := by rw [← Assn.block_add]; congr 1; wr_omega
  rw [m1, block_merge_len_m (by wr_omega), block_merge_m (by wr_omega) h2,
    block_merge_len_m (by wr_omega), block_merge_m (by wr_omega) h3]

private lemma emitListSpace_le_sp_ct
    (cLen cWord : Nat.Partrec.Code) {fList : ℕ → List ℕ}
    (hLen : ∀ x, cLen.eval x = Part.some (fList x).length)
    (hWord : ∀ z, cWord.eval z = Part.some ((fList z.unpair.1).getD z.unpair.2 0)) (x : ℕ) :
    folioApexEmitListDoublingSpace cLen cWord hLen hWord x ≤
      emitCodeListDoublingSpace cLen cWord hLen hWord x +
      emitCodeListDoublingCost cLen cWord hLen hWord x := by
  unfold folioApexEmitListDoublingSpace emitCodeListDoublingSpace emitCodeListDoublingCost
    evalCodeDoublingSpace evalCodeDoublingCost
  wr_set m := max 1 (minListCap cLen cWord hLen hWord x)
  have hm1 : 1 ≤ m := le_max_left _ _
  have h1 : 1 ≤ (fList x).length + 1 := by wr_omega
  have h2 : 4 * (2 * m) * 120 + 400 ≤ 4 * (2 * m) * (evalStepCost (2 * m) + 120) + 400 := by
    have := Nat.mul_le_mul_left (4 * (2 * m)) (by wr_omega : 120 ≤ evalStepCost (2 * m) + 120)
    wr_omega
  have h3 : 4 * (2 * m) * 120 + 400 ≤
      ((fList x).length + 1) * (4 * (2 * m) * (evalStepCost (2 * m) + 120) + 400 + 120) + 120 := by
    have := Nat.le_mul_of_pos_left (4 * (2 * m) * (evalStepCost (2 * m) + 120) + 400 + 120) h1
    wr_omega
  wr_omega

set_option maxHeartbeats 1000000 in
theorem folioApexEmitAllParams_meets {w : ℕ} {prog : Program}
    {f pPair pLoadW pEvalDbl pLoadDL pLoadDW pLoadBL pLoadBW pEmitDbl : ℕ}
    (hp : prog.procs[f]? = some (folioApexEmitAllParams pPair pLoadW pEvalDbl pLoadDL pLoadDW pLoadBL pLoadBW pEmitDbl))
    (hPair : Meets w prog pPair (wramPairSpec w))
    (hLoadW : Meets w prog pLoadW (writeConstListSpec w (codeArr folioApexWidthCode)))
    (hEvalDbl : Meets w prog pEvalDbl (evalCodeDoublingSpec w folioApexWidthCode folioApexWidthCode_eval))
    (hLoadDL : Meets w prog pLoadDL (writeConstListSpec w (codeArr folioApexDynLenCode)))
    (hLoadDW : Meets w prog pLoadDW (writeConstListSpec w (codeArr folioApexDynWordCode)))
    (hLoadBL : Meets w prog pLoadBL (writeConstListSpec w (codeArr folioApexBagLenCode)))
    (hLoadBW : Meets w prog pLoadBW (writeConstListSpec w (codeArr folioApexBagWordCode)))
    (hEmitDyn : Meets w prog pEmitDbl
      (folioApexEmitListDoublingSpec w folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval))
    (hEmitBag : Meets w prog pEmitDbl
      (folioApexEmitListDoublingSpec w folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval)) :
    Meets w prog f (folioApexEmitAllParamsSpec w) := by
  sep_enter ⟨p, a, d, rem⟩ with hhF
  have hmb := folioApexMinBase_bounds_m
  wr_set pad := encodeTriple p a d
  wr_set mW := folioApexWidthMinCap p a d
  wr_set spW := evalCodeDoublingSpace mW
  wr_set spD := folioApexEmitListDoublingSpace folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval pad
  wr_set spB := folioApexEmitListDoublingSpace folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p
  wr_set cW := codeArr folioApexWidthCode
  wr_set cDL := codeArr folioApexDynLenCode
  wr_set cDW := codeArr folioApexDynWordCode
  wr_set cBL := codeArr folioApexBagLenCode
  wr_set cBW := codeArr folioApexBagWordCode
  wr_set ov := folioApexParamOverhead (p, a, d)
  have hspD_le := emitListSpace_le_sp_ct folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval pad
  have hspB_le := emitListSpace_le_sp_ct folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval p
  have hsp_tot : 5 + cW.length + spW + cDL.length + cDW.length + spD + cBL.length + cBW.length + spB ≤ ov := by
    unfold ov folioApexParamOverhead; dsimp only [pad, mW, spW, spD, spB, cW, cDL, cDW, cBL, cBW] at *
    wr_omega
  have hw8 : 8 < 2 ^ w := by dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hpairAD_le : Nat.pair a d ≤ pad := Nat.right_le_pair p (Nat.pair a d)
  have hpad_w : Nat.pair p (Nat.pair a d) < 2 ^ w := by
    dsimp only [ov, folioApexParamOverhead] at hhF; change pad < 2 ^ w; dsimp only [pad] at *; wr_omega
  have hp_w : p < 2 ^ w := by dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hcW_w : ∀ v ∈ cW, v < 2 ^ w := fun v hv => by have := hmb.2.2.1 v hv; dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hcDL_w : ∀ v ∈ cDL, v < 2 ^ w := fun v hv => by have := hmb.2.2.2.1 v hv; dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hcDW_w : ∀ v ∈ cDW, v < 2 ^ w := fun v hv => by have := hmb.2.2.2.2.1 v hv; dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hcBL_w : ∀ v ∈ cBL, v < 2 ^ w := fun v hv => by have := hmb.2.2.2.2.2.1 v hv; dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hcBW_w : ∀ v ∈ cBW, v < 2 ^ w := fun v hv => by have := hmb.2.2.2.2.2.2 v hv; dsimp only [ov, folioApexParamOverhead] at hhF; wr_omega
  have hfnW : folioApexWidthFn pad = folioApexWidth p a d := by simp [folioApexWidthFn, pad, decodeTriple_encodeTriple]
  have hfnD : folioApexDynCodeFn pad = (folioApexFormula p a d).encode := by
    unfold folioApexDynCodeFn; dsimp only [pad]; rw [decodeTriple_encodeTriple]
  have hfnB : folioApexBagCodeFn p = (apexGridBagFormula p).encode := rfl
  -- Split `5`, `cW.length`, `spW + tail1`:
  wr_set tail1 := cDL.length + cDW.length + spD + cBL.length + cBW.length + spB +
    (ov - (5 + cW.length + spW + cDL.length + cDW.length + spD + cBL.length + cBW.length + spB)) + rem
  rw [show ov + rem = 5 + (cW.length + (spW + tail1)) by dsimp only [tail1]; wr_omega]
  sep_apply Assn.free_add' h 5 (cW.length + (spW + tail1))
  sep_apply Assn.free_add' (h + 5) cW.length (spW + tail1)
  sep_step from (a, d)
  sep_step from (p, Nat.pair a d)
  sep_step -- progW := h + 5
  sep_step from (h + 5) -- lenW := pLoadW(progW)
  sep_step -- resW := progW + lenW
  have hspW_def : spW = evalCodeDoublingSpace (minCodeCap folioApexWidthCode folioApexWidthCode_eval pad) := rfl
  rw [hspW_def]
  sep_step from (pad, tail1) -- endW := pEvalDbl(progW, pad, resW)
  sep_step -- kDyn := mem[resW]
  rw [hfnW]
  -- Split `cDL.length`, `cDW.length`, `spD + tail2` from `Assn.free endW tail1`:
  wr_set tail2 := cBL.length + cBW.length + spB +
    (ov - (5 + cW.length + spW + cDL.length + cDW.length + spD + cBL.length + cBW.length + spB)) + rem
  rw [show tail1 = cDL.length + (cDW.length + (spD + tail2)) by dsimp only [tail1, tail2]; wr_omega]
  sep_apply Assn.free_add' endW cDL.length (cDW.length + (spD + tail2))
  sep_apply Assn.free_add' (endW + cDL.length) cDW.length (spD + tail2)
  sep_step -- progDL := endW
  sep_step from endW -- lenDL := pLoadDL(progDL)
  sep_step -- progDW := progDL + lenDL
  subst hprogDW
  sep_step from (endW + cDL.length) -- lenDW := pLoadDW(progDW)
  -- Hide `hEmitBag` during the first `pEmitDbl` call so `sep_step` unambiguously picks `hEmitDyn`:
  have hBagBox : Unit → Meets w prog pEmitDbl
      (folioApexEmitListDoublingSpec w folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval) :=
    fun () => hEmitBag
  clear hEmitBag
  sep_step from (pad, tail2) -- endD := pEmitDbl(progDL, progDW, pad, progDW + lenDW)
  clear hEmitDyn
  have hEmitBag := hBagBox ()
  sep_step -- phiDynAddr
  sep_step -- phiDynLen
  rw [hfnD] at hphiDynLen ⊢
  subst hphiDynAddr hphiDynLen
  -- Split `cBL.length`, `cBW.length`, `spB + tail3` from `Assn.free endD tail2`:
  wr_set tail3 :=
    (ov - (5 + cW.length + spW + cDL.length + cDW.length + spD + cBL.length + cBW.length + spB)) + rem
  rw [show tail2 = cBL.length + (cBW.length + (spB + tail3)) by dsimp only [tail2, tail3]; wr_omega]
  sep_apply Assn.free_add' endD cBL.length (cBW.length + (spB + tail3))
  sep_apply Assn.free_add' (endD + cBL.length) cBW.length (spB + tail3)
  sep_step -- progBL := endD
  sep_step from endD -- lenBL := pLoadBL(progBL)
  sep_step -- progBW := progBL + lenBL
  subst hprogBW
  sep_step from (endD + cBL.length) -- lenBW := pLoadBW(progBW)
  sep_step from (p, tail3) -- endB := pEmitDbl(progBL, progBW, p, progBW + lenBW)
  sep_step -- phiBagAddr
  sep_step -- phiBagLen
  rw [hfnB] at hphiBagLen ⊢
  subst hphiBagAddr hphiBagLen
  -- Write the 5 header cells at `h .. h + 4`:
  have h5sp : Assn.free h 5 = (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) := by
    simp [Assn.free, Assn.list, mul_assoc]
  sep_apply h5sp
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Split `rem` from `tail3` at `endB`:
  rw [show tail3 = rem + (ov - (5 + cW.length + spW + cDL.length + cDW.length + spD +
      cBL.length + cBW.length + spB)) by dsimp only [tail3]; wr_omega]
  sep_apply Assn.free_add' endB rem _
  -- Fold all intermediate bytecode arrays and headers into the 3 contiguous gap blocks:
  wr_set φD := (folioApexFormula p a d).encode
  wr_set φB := (apexGridBagFormula p).encode
  wr_set pD := endW + cDL.length + cDW.length + 2
  wr_set pB := endD + cBL.length + cBW.length + 2
  sep_apply Assn.list_le_block (a := h + 5) (l := cW) rfl
  sep_apply pt_le_block1_m (h + 5 + cW.length) (folioApexWidth p a d)
  sep_apply Assn.list_le_block (a := endW) (l := cDL) rfl
  sep_apply Assn.list_le_block (a := endW + cDL.length) (l := cDW) rfl
  sep_apply pt_le_block1_m (endW + cDL.length + cDW.length) pD
  sep_apply pt_le_block1_m (endW + cDL.length + cDW.length + 1) φD.length
  sep_apply Assn.list_le_block (a := endD) (l := cBL) rfl
  sep_apply Assn.list_le_block (a := endD + cBL.length) (l := cBW) rfl
  sep_apply pt_le_block1_m (endD + cBL.length + cBW.length) pB
  sep_apply pt_le_block1_m (endD + cBL.length + cBW.length + 1) φB.length
  have hg1 : Assn.block (h + 5) cW.length * Assn.block (h + 5 + cW.length) 1 *
      Assn.block (h + 5 + cW.length + 1) (endW - (h + 5 + cW.length + 1)) *
      Assn.block endW cDL.length * Assn.block (endW + cDL.length) cDW.length *
      Assn.block (endW + cDL.length + cDW.length) 1 *
      Assn.block (endW + cDL.length + cDW.length + 1) 1 =
      Assn.block (h + 5) (pD - (h + 5)) := by
    have m1 : Assn.block (h + 5) cW.length * Assn.block (h + 5 + cW.length) 1 =
        Assn.block (h + 5) (h + 5 + cW.length + 1 - (h + 5)) := by rw [← Assn.block_add]; congr 1; wr_omega
    rw [m1, block_merge_m (by wr_omega) (by wr_omega),
      block_merge_len_m (by wr_omega),
      show endW + cDL.length - (h + 5) = (endW + cDL.length) - (h + 5) from rfl,
      block_merge_len_m (by wr_omega),
      block_merge_len_m (by wr_omega),
      block_merge_len_m (by wr_omega)]
  have hfnD_len : (folioApexDynCodeFn pad).length = φD.length := by rw [hfnD]
  have hg2 : Assn.block (pD + φD.length) (endD - (pD + φD.length)) *
      Assn.block endD cBL.length * Assn.block (endD + cBL.length) cBW.length *
      Assn.block (endD + cBL.length + cBW.length) 1 *
      Assn.block (endD + cBL.length + cBW.length + 1) 1 =
      Assn.block (pD + φD.length) (pB - (pD + φD.length)) := by
    rw [block_merge_len_m (by dsimp only [pD]; wr_omega),
      block_merge_len_m (by dsimp only [pD]; wr_omega),
      block_merge_len_m (by dsimp only [pD]; wr_omega),
      block_merge_len_m (by dsimp only [pD]; wr_omega)]
  sep_apply hg1
  sep_apply hg2
  have hpD_le_pB : pD + (folioApexFormula p a d).encode.length ≤ pB := by dsimp only [pD, pB, φD] at *; wr_omega
  have hfnB_len : (folioApexBagCodeFn p).length = (apexGridBagFormula p).encode.length := by rw [hfnB]
  have hpB_le_endB : pB + (apexGridBagFormula p).encode.length ≤ endB := by dsimp only [pB] at *; wr_omega
  sep_step -- return endB
  all_goals
    try dsimp only [ov, folioApexParamOverhead, folioApexWidthMinCap, encodeTriple, pad, mW, spW, spD, spB, cW, cDL, cDW, cBL, cBW] at *
    try wr_omega

/-! ## Section 3: Single-component execution (`folioApexRunOneComp`) -/

/-- Execute the apex-or-folio step of Lemma 14.1 on one connected component `C_i` of `G - X`:
builds `H_i ≅ G_simp[X ∪ C_i]`, constructs incidence arrays, prepares the BFS exposure order
and `lastNbr1`, runs the dynamic MSO₂ sweep, and branches on `hitY == 1` (`folioApexMarkerExit`)
versus completion (`folioApexCompFinish`). Writes a 4-word header at `h .. h + 3` and returns the
new heap pointer. -/
wram_def folioApexRunOneComp
    (pBuildC pInc pPrepSw pSweep pMarkEx pCompFin : ℕ)
    (gPtr, xPtr, a, p, pp, gp, ciStart, ciLen, uDst, h) {
  kDyn := mem[pp]
  phiDynAddr := mem[pp + 1]
  phiDynLen := mem[pp + 2]
  phiBagAddr := mem[pp + 3]
  phiBagLen := mem[pp + 4]
  inXG := mem[gp]
  xIdxP := mem[gp + 1]
  oSG := mem[gp + 2]
  nbSG := mem[gp + 3]
  xEdgesP := mem[gp + 4]
  mX := mem[gp + 5]
  compVP := mem[gp + 7]
  locIdP := mem[gp + 9]
  hp1 := pBuildC(xPtr, a, oSG, nbSG, inXG, xIdxP, xEdgesP, mX, compVP, ciStart, ciLen, locIdP, h + 4)
  n0 := mem[h + 4]
  m0 := mem[h + 4 + 1]
  origVP := mem[h + 4 + 2]
  inXiP := mem[h + 4 + 3]
  xLocP := mem[h + 4 + 4]
  hAddr := mem[h + 4 + 5]
  hp2 := pInc(hAddr, hp1)
  oS := hp1
  nbS := hp1 + n0 + 1
  c := pPrepSw(oS, nbS, inXiP, n0, a, hp2)
  expOrdP := hp2 + n0 + n0
  lnP := hp2 + n0 + n0 + n0 + n0
  hp3 := hp2 + n0 + n0 + n0 + n0 + n0
  hp4 := pSweep(oS, nbS, inXiP, xLocP, expOrdP, lnP, n0, a, c, kDyn, phiDynAddr, phiDynLen, hp3)
  hitY := mem[hp3]
  t := mem[hp3 + 1]
  aliveP := hp3 + 2
  expP := hp3 + 2 + n0
  hasYP := hp3 + 2 + n0 + n0
  if hitY == 1 {
    endM := pMarkEx(gPtr, oS, nbS, inXiP, expOrdP, origVP, expP, hasYP, n0, m0, t, c, p, kDyn, phiBagAddr, phiBagLen, hp4)
    outPtr := mem[hp4]
    outLen := mem[hp4 + 1]
    mem[h] := 1
    mem[h + 1] := outPtr
    mem[h + 2] := outLen
    mem[h + 3] := 0
    return endM
  } else {
    endF := pCompFin(oS, nbS, aliveP, inXiP, origVP, n0, m0, kDyn, uDst, hp4)
    uLen := mem[hp4]
    tdOut := mem[hp4 + 1]
    tdLen := mem[hp4 + 2]
    mem[h] := 0
    mem[h + 1] := uLen
    mem[h + 2] := tdOut
    mem[h + 3] := tdLen
    return endF
  }
}

/-- Argument bundle for `folioApexRunOneComp`. -/
structure FolioApexRunOneCompArg where
  G : Graph
  X : List ℕ
  gd : FolioApexGlobalData G X
  p : ℕ
  d : ℕ
  i : ℕ
  hi : i < gd.comps.length
  phiDynAddr : ℕ
  phiBagAddr : ℕ
  inXP : ℕ
  xIdxP : ℕ
  oSG : ℕ
  nbSG : ℕ
  xEdgesP : ℕ
  compVP : ℕ
  locIdP : ℕ
  uRem : ℕ
  rem : ℕ

/-- Contiguous header + formula arrays held read-only across all components. -/
def folioApexParamRO (p a d pp phiDynAddr phiBagAddr : ℕ) : Assn :=
  (pp ↦ folioApexWidth p a d) * (pp + 1 ↦ phiDynAddr) *
  (pp + 2 ↦ (folioApexFormula p a d).encode.length) *
  (pp + 3 ↦ phiBagAddr) * (pp + 4 ↦ (apexGridBagFormula p).encode.length) *
  Assn.list phiDynAddr (folioApexFormula p a d).encode *
  Assn.list phiBagAddr (apexGridBagFormula p).encode

/-- Contiguous read-only global graph structures (plus reusable `locIdP`) held across all components. -/
def folioApexGlobalRO {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP : ℕ) : Assn :=
  (gp ↦ inXP) * (gp + 1 ↦ xIdxP) * (gp + 2 ↦ oSG) * (gp + 3 ↦ nbSG) *
  (gp + 4 ↦ xEdgesP) * (gp + 5 ↦ gd.xEdges.length) *
  (gp + 7 ↦ compVP) * (gp + 9 ↦ locIdP) *
  Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
  Assn.list inXP gd.inX_G *
  Assn.list xIdxP gd.xIdx *
  Assn.list xEdgesP (edgeCells gd.xEdges) *
  Assn.list compVP (padList G.n (compVertsList gd.comps)) *
  Assn.block locIdP G.n

/-- Specification of `folioApexRunOneComp` on component `arg.i`:
given workspace `finSp + markSpMax + arg.rem` and credits `finCt + markCtMax`, runs the full build,
incidence, ordering, dynamic sweep, and exit pipeline on component `C_i`. On a marker hit (`hitY = 1`),
returns a certified `(apexGrid p)`-minor model off `X`; on normal completion (`hitY = 0`), returns a
certified component tree decomposition `(U_i, D_i)` and refunds both the `markSpMax` workspace reserve
and the `markCtMax` credit reserve to the caller. -/
noncomputable def folioApexRunOneCompSpec (w : ℕ) (c_dyn : ℕ × ℕ × List ℕ → ℕ)
    (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ) : Spec FolioApexRunOneCompArg where
  pre := fun arg args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (pp : ℕ) (gp : ℕ) (uDst : ℕ) (h : ℕ),
    let C := arg.gd.comps.getD arg.i []
    let ciStart := start (fun k => arg.gd.comps.getD k []) arg.i
    let degSum := compDegSum arg.gd.G_simp C
    let kDyn := folioApexWidth arg.p arg.X.length arg.d
    let c₀ := c_dyn (kDyn, arg.X.length + 1, (folioApexFormula arg.p arg.X.length arg.d).encode)
    let finSp := folioApexCompFinSpace c₀ C_wt arg.X.length kDyn arg.gd.xEdges.length C.length degSum
    let markSp := folioApexMarkSpaceMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    let finCt := folioApexCompFinCost c₀ C_wt arg.X.length kDyn arg.gd.xEdges.length C.length degSum
    let markCt := folioApexMarkCostMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    ⌜args = [gPtr, xPtr, arg.X.length, arg.p, pp, gp, ciStart, C.length, uDst, h] ∧
      2 ≤ arg.p ∧ 10 < 2 ^ w ∧
      2 * arg.G.m + 1 < 2 ^ w ∧ arg.G.n < 2 ^ w ∧
      3 * arg.p * arg.p + 4 < 2 ^ w ∧
      widthTestBound kDyn < 2 ^ w ∧
      gPtr + arg.G.encode.length < 2 ^ w ∧
      xPtr + arg.X.length < 2 ^ w ∧
      pp + 5 < 2 ^ w ∧
      arg.phiDynAddr + (folioApexFormula arg.p arg.X.length arg.d).encode.length < 2 ^ w ∧
      arg.phiBagAddr + (apexGridBagFormula arg.p).encode.length < 2 ^ w ∧
      gp + 10 < 2 ^ w ∧
      arg.oSG + arg.G.n + 1 < 2 ^ w ∧ arg.nbSG + start (incNbrList arg.gd.G_simp) arg.G.n < 2 ^ w ∧
      arg.inXP + arg.G.n < 2 ^ w ∧ arg.xIdxP + arg.G.n < 2 ^ w ∧
      arg.xEdgesP + 2 * arg.gd.xEdges.length < 2 ^ w ∧
      arg.compVP + arg.G.n < 2 ^ w ∧ arg.locIdP + arg.G.n < 2 ^ w ∧
      uDst + C.length + arg.uRem < 2 ^ w ∧
      h + finSp + markSp + arg.rem < 2 ^ w⌝ *
    Assn.list gPtr arg.G.encode *
    Assn.list xPtr arg.X *
    folioApexParamRO arg.p arg.X.length arg.d pp arg.phiDynAddr arg.phiBagAddr *
    folioApexGlobalRO arg.gd gp arg.inXP arg.xIdxP arg.oSG arg.nbSG arg.xEdgesP arg.compVP arg.locIdP *
    Assn.free uDst (C.length + arg.uRem) *
    Assn.free h (finSp + markSp + arg.rem) *
    $ ((finCt + markCt : ℕ) : ℤ)
  post := fun arg args ret =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (pp : ℕ) (gp : ℕ) (uDst : ℕ) (h : ℕ)
      (hitY : ℕ) (outPtr : ℕ) (M : MinorModel) (tdOut : ℕ) (U_i : List ℕ) (D_i : TreeDecomp),
    let C := arg.gd.comps.getD arg.i []
    let ciStart := start (fun k => arg.gd.comps.getD k []) arg.i
    let degSum := compDegSum arg.gd.G_simp C
    let kDyn := folioApexWidth arg.p arg.X.length arg.d
    let c₀ := c_dyn (kDyn, arg.X.length + 1, (folioApexFormula arg.p arg.X.length arg.d).encode)
    let finSp := folioApexCompFinSpace c₀ C_wt arg.X.length kDyn arg.gd.xEdges.length C.length degSum
    let markSp := folioApexMarkSpaceMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    let markCt := folioApexMarkCostMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    let n₀ := arg.X.length + C.length
    let mCap := arg.gd.xEdges.length + degSum
    let out := 1 :: M.encode
    ⌜args = [gPtr, xPtr, arg.X.length, arg.p, pp, gp, ciStart, C.length, uDst, h] ∧
      (hitY = 0 ∨ hitY = 1) ∧
      (hitY = 1 →
        h + 4 ≤ outPtr ∧ outPtr + out.length = ret ∧ ret ≤ h + finSp + markSp ∧
        M.IsModel (apexGrid arg.p) arg.G ∧
        ∀ x < (apexGrid arg.p).n, Disjoint (M.branchSet x) (arg.X.toFinset : Set ℕ)) ∧
      (hitY = 0 →
        h + 4 ≤ tdOut ∧ tdOut + D_i.encode.length = ret ∧ ret ≤ h + finSp ∧
        U_i.length ≤ C.length ∧
        D_i.encode.length ≤ C_wt kDyn * (n₀ + mCap + 1) ∧
        U_i ≠ [] ∧ U_i.Nodup ∧ (∀ v ∈ U_i, v ∈ C) ∧
        D_i.IsInducedTreeDecomp arg.G U_i.toFinset ∧
        D_i.WidthAtMost (3 * kDyn + 2) ∧
        (∀ e ∈ D_i.treeEdges, e.1 < D_i.k ∧ e.2 < D_i.k) ∧
        folioOn arg.G (arg.X.toFinset ∪ U_i.toFinset) arg.X.toFinset arg.d =
          folioOn arg.G (arg.X.toFinset ∪ C.toFinset) arg.X.toFinset arg.d)⌝ *
    Assn.list gPtr arg.G.encode *
    Assn.list xPtr arg.X *
    folioApexParamRO arg.p arg.X.length arg.d pp arg.phiDynAddr arg.phiBagAddr *
    folioApexGlobalRO arg.gd gp arg.inXP arg.xIdxP arg.oSG arg.nbSG arg.xEdgesP arg.compVP arg.locIdP *
    (if hitY = 1 then
        Assn.free uDst (C.length + arg.uRem) *
        (h ↦ 1) * (h + 1 ↦ outPtr) * (h + 2 ↦ out.length) * (h + 3 ↦ 0) *
        Assn.block (h + 4) (outPtr - (h + 4)) *
        Assn.list outPtr out *
        Assn.free ret arg.rem
    else
        Assn.list uDst U_i *
        Assn.free (uDst + U_i.length) (C.length - U_i.length + arg.uRem) *
        (h ↦ 0) * (h + 1 ↦ U_i.length) * (h + 2 ↦ tdOut) * (h + 3 ↦ D_i.encode.length) *
        Assn.block (h + 4) (tdOut - (h + 4)) *
        Assn.list tdOut D_i.encode *
        Assn.free ret (markSp + arg.rem) *
        $ (markCt : ℤ))

/-- Standalone folding lemma for `folioApexBuildCompGraph`'s workspace block. -/
private lemma folioApexFoldBuild_m (h n0 m0 a mCap sp : ℕ) (origV inX xLoc enc : List ℕ)
    (horig : origV.length = n0) (hinX : inX.length = n0) (hxLoc : xLoc.length = a)
    (henc : enc.length = 2 + 2 * m0) (hm : m0 ≤ mCap)
    (hsp : sp = 6 + n0 + n0 + a + (2 + 2 * mCap)) :
    (h ↦ n0) * (h + 1 ↦ m0) * (h + 2 ↦ h + 6) *
    (h + 3 ↦ h + 6 + n0) * (h + 4 ↦ h + 6 + n0 + n0) *
    (h + 5 ↦ h + 6 + n0 + n0 + a) *
    Assn.list (h + 6) origV *
    Assn.list (h + 6 + n0) inX *
    Assn.list (h + 6 + n0 + n0) xLoc *
    Assn.list (h + 6 + n0 + n0 + a) enc *
    Assn.block (h + 6 + n0 + n0 + a + enc.length) (2 + 2 * mCap - enc.length) ≤
    Assn.block h sp := by
  have h6 : (h ↦ n0) * (h + 1 ↦ m0) * (h + 2 ↦ h + 6) *
      (h + 3 ↦ h + 6 + n0) * (h + 4 ↦ h + 6 + n0 + n0) *
      (h + 5 ↦ h + 6 + n0 + n0 + a) ≤ Assn.block h 6 := by
    have hL : Assn.list h [n0, m0, h + 6, h + 6 + n0, h + 6 + n0 + n0, h + 6 + n0 + n0 + a] =
        (h ↦ n0) * (h + 1 ↦ m0) * (h + 2 ↦ h + 6) *
        (h + 3 ↦ h + 6 + n0) * (h + 4 ↦ h + 6 + n0 + n0) *
        (h + 5 ↦ h + 6 + n0 + n0 + a) := by simp [Assn.list, mul_assoc]
    rw [← hL]; exact Assn.list_le_block rfl
  have hstep :
      (h ↦ n0) * (h + 1 ↦ m0) * (h + 2 ↦ h + 6) *
      (h + 3 ↦ h + 6 + n0) * (h + 4 ↦ h + 6 + n0 + n0) *
      (h + 5 ↦ h + 6 + n0 + n0 + a) *
      Assn.list (h + 6) origV *
      Assn.list (h + 6 + n0) inX *
      Assn.list (h + 6 + n0 + n0) xLoc *
      Assn.list (h + 6 + n0 + n0 + a) enc *
      Assn.block (h + 6 + n0 + n0 + a + enc.length) (2 + 2 * mCap - enc.length) ≤
      Assn.block h 6 * Assn.block (h + 6) n0 *
      Assn.block (h + 6 + n0) n0 *
      Assn.block (h + 6 + n0 + n0) a *
      Assn.block (h + 6 + n0 + n0 + a) enc.length *
      Assn.block (h + 6 + n0 + n0 + a + enc.length) (2 + 2 * mCap - enc.length) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h6
        (Assn.list_le_block horig)) (Assn.list_le_block hinX))
      (Assn.list_le_block hxLoc)) (Assn.list_le_block rfl)) le_rfl
  refine hstep.trans (le_of_eq ?_)
  rw [← Assn.block_add,
    show h + 6 + n0 = h + (6 + n0) by wr_omega, ← Assn.block_add,
    show h + (6 + n0) + n0 = h + (6 + n0 + n0) by wr_omega, ← Assn.block_add,
    show h + (6 + n0 + n0) + a = h + (6 + n0 + n0 + a) by wr_omega, ← Assn.block_add,
    show h + (6 + n0 + n0 + a) + enc.length = h + (6 + n0 + n0 + a + enc.length) by wr_omega,
    ← Assn.block_add]
  congr 1; wr_omega

/-- Standalone folding lemma for `folioApexPrepareSweep`'s five `n₀`-word blocks. -/
private lemma folioApexFoldOrd_m (hp2 n0 : ℕ) :
    Assn.block hp2 n0 * Assn.block (hp2 + n0) n0 *
    Assn.block (hp2 + 2 * n0) n0 * Assn.block (hp2 + 3 * n0) n0 *
    Assn.block (hp2 + 4 * n0) n0 = Assn.block hp2 (5 * n0) := by
  rw [← Assn.block_add,
    show hp2 + 2 * n0 = hp2 + (n0 + n0) by wr_omega, ← Assn.block_add,
    show hp2 + 3 * n0 = hp2 + (n0 + n0 + n0) by wr_omega, ← Assn.block_add,
    show hp2 + 4 * n0 = hp2 + (n0 + n0 + n0 + n0) by wr_omega, ← Assn.block_add]
  congr 1; wr_omega

/-- Standalone folding lemma for the marker-hit branch of `folioApexRunOneComp`. -/
private lemma folioApexFoldAll_hit_m (h spB sInc hp2 n0 hp4 outPtr v0 v1 : ℕ)
    (hhp2 : hp2 = h + spB + sInc)
    (hhp4 : hp2 + 5 * n0 + 2 + 3 * n0 ≤ hp4)
    (hout : hp4 + 2 ≤ outPtr) :
    Assn.block h spB * Assn.block (h + spB) sInc *
    Assn.block hp2 (5 * n0) *
    Assn.block (hp2 + 5 * n0) 1 * Assn.block (hp2 + 5 * n0 + 1) 1 *
    Assn.block (hp2 + 5 * n0 + 2) n0 *
    Assn.block (hp2 + 5 * n0 + 2 + n0) n0 *
    Assn.block (hp2 + 5 * n0 + 2 + 2 * n0) n0 *
    Assn.block (hp2 + 5 * n0 + 2 + 3 * n0) (hp4 - (hp2 + 5 * n0 + 2 + 3 * n0)) *
    (hp4 ↦ v0) * (hp4 + 1 ↦ v1) *
    Assn.block (hp4 + 2) (outPtr - (hp4 + 2)) ≤
    Assn.block h (outPtr - h) := by
  have hle :
      Assn.block h spB * Assn.block (h + spB) sInc *
      Assn.block hp2 (5 * n0) *
      Assn.block (hp2 + 5 * n0) 1 * Assn.block (hp2 + 5 * n0 + 1) 1 *
      Assn.block (hp2 + 5 * n0 + 2) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 2 * n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 3 * n0) (hp4 - (hp2 + 5 * n0 + 2 + 3 * n0)) *
      (hp4 ↦ v0) * (hp4 + 1 ↦ v1) *
      Assn.block (hp4 + 2) (outPtr - (hp4 + 2)) ≤
      Assn.block h spB * Assn.block (h + spB) sInc *
      Assn.block hp2 (5 * n0) *
      Assn.block (hp2 + 5 * n0) 1 * Assn.block (hp2 + 5 * n0 + 1) 1 *
      Assn.block (hp2 + 5 * n0 + 2) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 2 * n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 3 * n0) (hp4 - (hp2 + 5 * n0 + 2 + 3 * n0)) *
      Assn.block hp4 1 * Assn.block (hp4 + 1) 1 *
      Assn.block (hp4 + 2) (outPtr - (hp4 + 2)) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
      (pt_le_block1_m hp4 v0)) (pt_le_block1_m (hp4 + 1) v1)) le_rfl
  refine hle.trans (le_of_eq ?_)
  have m0 : Assn.block h spB * Assn.block (h + spB) sInc = Assn.block h (hp2 - h) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  rw [m0, block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    show hp2 + 5 * n0 + 1 + 1 = hp2 + 5 * n0 + 2 by wr_omega,
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    show hp2 + 5 * n0 + 2 + n0 + n0 = hp2 + 5 * n0 + 2 + 2 * n0 by wr_omega,
    block_merge_len_m (by wr_omega),
    show hp2 + 5 * n0 + 2 + 2 * n0 + n0 = hp2 + 5 * n0 + 2 + 3 * n0 by wr_omega,
    block_merge_m (by wr_omega) (by wr_omega),
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    show hp4 + 1 + 1 = hp4 + 2 by wr_omega,
    block_merge_m (by wr_omega) (by wr_omega)]

/-- Standalone folding lemma for the completion branch of `folioApexRunOneComp`. -/
private lemma folioApexFoldAll_fin_m (h spB sInc hp2 n0 hp4 tdOut v0 v1 v2 : ℕ)
    (hhp2 : hp2 = h + spB + sInc)
    (hhp4 : hp2 + 5 * n0 + 2 + 3 * n0 ≤ hp4)
    (htd : hp4 + 3 ≤ tdOut) :
    Assn.block h spB * Assn.block (h + spB) sInc *
    Assn.block hp2 (5 * n0) *
    Assn.block (hp2 + 5 * n0) 1 * Assn.block (hp2 + 5 * n0 + 1) 1 *
    Assn.block (hp2 + 5 * n0 + 2) n0 *
    Assn.block (hp2 + 5 * n0 + 2 + n0) n0 *
    Assn.block (hp2 + 5 * n0 + 2 + 2 * n0) n0 *
    Assn.block (hp2 + 5 * n0 + 2 + 3 * n0) (hp4 - (hp2 + 5 * n0 + 2 + 3 * n0)) *
    (hp4 ↦ v0) * (hp4 + 1 ↦ v1) * (hp4 + 2 ↦ v2) *
    Assn.block (hp4 + 3) (tdOut - (hp4 + 3)) ≤
    Assn.block h (tdOut - h) := by
  have hle :
      Assn.block h spB * Assn.block (h + spB) sInc *
      Assn.block hp2 (5 * n0) *
      Assn.block (hp2 + 5 * n0) 1 * Assn.block (hp2 + 5 * n0 + 1) 1 *
      Assn.block (hp2 + 5 * n0 + 2) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 2 * n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 3 * n0) (hp4 - (hp2 + 5 * n0 + 2 + 3 * n0)) *
      (hp4 ↦ v0) * (hp4 + 1 ↦ v1) * (hp4 + 2 ↦ v2) *
      Assn.block (hp4 + 3) (tdOut - (hp4 + 3)) ≤
      Assn.block h spB * Assn.block (h + spB) sInc *
      Assn.block hp2 (5 * n0) *
      Assn.block (hp2 + 5 * n0) 1 * Assn.block (hp2 + 5 * n0 + 1) 1 *
      Assn.block (hp2 + 5 * n0 + 2) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 2 * n0) n0 *
      Assn.block (hp2 + 5 * n0 + 2 + 3 * n0) (hp4 - (hp2 + 5 * n0 + 2 + 3 * n0)) *
      Assn.block hp4 1 * Assn.block (hp4 + 1) 1 * Assn.block (hp4 + 2) 1 *
      Assn.block (hp4 + 3) (tdOut - (hp4 + 3)) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
      (pt_le_block1_m hp4 v0)) (pt_le_block1_m (hp4 + 1) v1)) (pt_le_block1_m (hp4 + 2) v2)) le_rfl
  refine hle.trans (le_of_eq ?_)
  have m0 : Assn.block h spB * Assn.block (h + spB) sInc = Assn.block h (hp2 - h) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  rw [m0, block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    show hp2 + 5 * n0 + 1 + 1 = hp2 + 5 * n0 + 2 by wr_omega,
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    show hp2 + 5 * n0 + 2 + n0 + n0 = hp2 + 5 * n0 + 2 + 2 * n0 by wr_omega,
    block_merge_len_m (by wr_omega),
    show hp2 + 5 * n0 + 2 + 2 * n0 + n0 = hp2 + 5 * n0 + 2 + 3 * n0 by wr_omega,
    block_merge_m (by wr_omega) (by wr_omega),
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    block_merge_len_m (by wr_omega),
    show hp4 + 1 + 1 + 1 = hp4 + 3 by wr_omega,
    block_merge_m (by wr_omega) (by wr_omega)]

set_option maxHeartbeats 6000000 in
theorem folioApexRunOneComp_meets {w : ℕ} {c_dyn : ℕ × ℕ × List ℕ → ℕ}
    {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {prog : Program} {f pBuildC pInc pPrepSw pSweep pMarkEx pCompFin : ℕ}
    (hp : prog.procs[f]? = some (folioApexRunOneComp pBuildC pInc pPrepSw pSweep pMarkEx pCompFin))
    (hBuildC : 1 < 2 ^ w → Meets w prog pBuildC (folioApexBuildCompGraphSpec w))
    (hInc : 1 < 2 ^ w → Meets w prog pInc ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hPrepSw : Meets w prog pPrepSw (folioApexPrepareSweepSpec w))
    (hSweep : ∀ ctx : FolioApexCompCtx,
      Meets w prog pSweep (folioApexSweepLoopSpec w ctx
        (c_dyn (ctx.kDyn, ctx.a + 1, (folioApexFormula ctx.p ctx.a ctx.d).encode))))
    (hMarkEx : Meets w prog pMarkEx (folioApexMarkerExitSpec w C_wt C_bq))
    (hCompFin : Meets w prog pCompFin (folioApexCompFinishSpec w C_wt)) :
    Meets w prog f (folioApexRunOneCompSpec w c_dyn C_wt C_bq) := by
  sep_enter arg with hp2_p h10 h2m hGn h3p hkbq hgF hxF hppF hphiDF hphiBF hgpF
    hoSF hnbSF hinXF hxiXF hxeXF hcvXF hlocXF huDstF hhF
  wr_set G := arg.G
  wr_set X := arg.X
  wr_set gd := arg.gd
  wr_set phiDynAddr := arg.phiDynAddr
  wr_set phiBagAddr := arg.phiBagAddr
  wr_set inXP := arg.inXP
  wr_set xIdxP := arg.xIdxP
  wr_set oSG := arg.oSG
  wr_set nbSG := arg.nbSG
  wr_set xEdgesP := arg.xEdgesP
  wr_set compVP := arg.compVP
  wr_set locIdP := arg.locIdP
  wr_set C := gd.comps.getD arg.i []
  wr_set ciStart := start (fun k => gd.comps.getD k []) arg.i
  wr_set degSum := compDegSum gd.G_simp C
  wr_set kDyn := folioApexWidth arg.p X.length arg.d
  wr_set c₀ := c_dyn (kDyn, X.length + 1, (folioApexFormula arg.p X.length arg.d).encode)
  wr_set n₀ := X.length + C.length
  wr_set mCap := gd.xEdges.length + degSum
  wr_set spB := folioApexBuildCompSpace X.length C.length gd.xEdges.length degSum
  wr_set finSp := folioApexCompFinSpace c₀ C_wt X.length kDyn gd.xEdges.length C.length degSum
  wr_set markSp := folioApexMarkSpaceMax C_wt C_bq G.size X.length arg.p kDyn
  wr_set finCt := folioApexCompFinCost c₀ C_wt X.length kDyn gd.xEdges.length C.length degSum
  wr_set markCt := folioApexMarkCostMax C_wt C_bq G.size X.length arg.p kDyn
  have hInc' := hInc (by wr_omega)
  have hBuildC' := hBuildC (by wr_omega)
  clear hInc hBuildC
  have hC_le_Gn : C.length ≤ G.n := by
    have h1 := gd.sum_comp_len_le
    have h2 : C.length ≤ (compVertsList gd.comps).length := by
      rw [compVertsList_eq_targets, length_targets]; unfold start
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨arg.i, List.mem_range.mpr arg.hi, rfl⟩)
    dsimp only [G, C] at h1 h2 ⊢; wr_omega
  have hGn_le_sz : G.n ≤ G.size := by unfold Graph.size; wr_omega
  have hGm_le_sz : G.m ≤ G.size := by unfold Graph.size; wr_omega
  -- Unfold `folioApexParamRO` and `folioApexGlobalRO` to read headers:
  sep_apply (show folioApexParamRO arg.p X.length arg.d pp phiDynAddr phiBagAddr =
      (pp ↦ kDyn) * (pp + 1 ↦ phiDynAddr) *
      (pp + 2 ↦ (folioApexFormula arg.p X.length arg.d).encode.length) *
      (pp + 3 ↦ phiBagAddr) * (pp + 4 ↦ (apexGridBagFormula arg.p).encode.length) *
      Assn.list phiDynAddr (folioApexFormula arg.p X.length arg.d).encode *
      Assn.list phiBagAddr (apexGridBagFormula arg.p).encode from rfl)
  sep_apply (show folioApexGlobalRO gd gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP =
      (gp ↦ inXP) * (gp + 1 ↦ xIdxP) * (gp + 2 ↦ oSG) * (gp + 3 ↦ nbSG) *
      (gp + 4 ↦ xEdgesP) * (gp + 5 ↦ gd.xEdges.length) *
      (gp + 7 ↦ compVP) * (gp + 9 ↦ locIdP) *
      Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
      Assn.list inXP gd.inX_G * Assn.list xIdxP gd.xIdx *
      Assn.list xEdgesP (edgeCells gd.xEdges) *
      Assn.list compVP (padList G.n (compVertsList gd.comps)) *
      Assn.block locIdP G.n from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step -- pp headers
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- gp headers
  -- Split `4 + spB` from `finSp + markSp + arg.rem`:
  wr_set rem1 := finSp - (4 + spB) + markSp + arg.rem
  have hsp_ge1 : 4 + spB ≤ finSp := by dsimp only [finSp, folioApexCompFinSpace, spB]; wr_omega
  rw [show finSp + markSp + arg.rem = 4 + (spB + rem1) by dsimp only [rem1]; wr_omega]
  sep_apply Assn.free_add' h 4 (spB + rem1)
  -- 1. Call `folioApexBuildCompGraph`:
  have hbuild_fit : h + 4 + folioApexBuildCompSpace X.length (gd.comps.getD arg.i []).length gd.xEdges.length
      (compDegSum gd.G_simp (gd.comps.getD arg.i [])) + rem1 < 2 ^ w := by
    dsimp only [rem1, spB, C, degSum] at hsp_ge1 ⊢; wr_omega
  sep_step from ⟨G, X, gd, arg.i, arg.hi, rem1⟩
  wr_set loc := setLocIds X.length C loc0 C.length
  wr_set H := folioApexCompGraph gd.G_simp X.length gd.inX_G gd.xIdx loc gd.xEdges C
  wr_set origV := X ++ C
  wr_set inX_i := List.replicate X.length 1 ++ List.replicate C.length 0
  wr_set xLoc_i := List.range X.length
  have hHn : H.n = n₀ := by assumption
  have hHm_cap : H.m ≤ mCap := by assumption
  have hHm_G : H.m ≤ G.m := by assumption
  have hHSimple : H.IsSimple := by assumption
  have hHVal : H.IsValid := hHSimple.1
  have hloc0_len : loc0.length = G.n := by assumption
  have hhp1_eq : hp1 = h + 4 + spB := by assumption
  subst hhp1_eq
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- read build header
  try subst horigVP
  try subst hinXiP
  try subst hxLocP
  try subst hhAddr
  -- 2. Call `incBuild` on `H`:
  wr_set sInc := H.n + 1 + (H.m + H.m) + (H.m + H.m)
  have hsInc_le : sInc ≤ n₀ + 1 + 4 * mCap := by dsimp only [sInc]; wr_omega
  wr_set rem2 := finSp - (4 + spB + sInc) + markSp + arg.rem
  have hsp_ge2 : 4 + spB + sInc ≤ finSp := by dsimp only [finSp, folioApexCompFinSpace, spB, n₀, mCap] at hsInc_le ⊢; wr_omega
  rw [show rem1 = sInc + rem2 by dsimp only [rem1, rem2]; wr_omega]
  sep_apply Assn.free_add' (h + 4 + spB) sInc rem2
  apply se_pull_free_to_tank_m (a := h + 4 + spB) (n := sInc)
  have hhAddr_lt : h + 4 + 6 + H.n + H.n + X.length + 1 + 1 < 2 ^ w := by
    dsimp only [spB, folioApexBuildCompSpace] at hsp_ge1; wr_omega
  have hinc_lt : (h + 4 + spB) + H.n + 1 + (H.m + H.m) + (H.m + H.m) < 2 ^ w := by
    have : 4 + spB + (H.n + 1 + (H.m + H.m) + (H.m + H.m)) ≤ finSp := hsp_ge2
    wr_omega
  sep_step from (H, 0) -- hp2 := pInc(hAddr, hp1)
  sep_apply tank_zero_eq_one_m (h + 4 + spB + sInc)
  sep_apply incAssn_le_adj_block_m (h := h + 4 + spB) hHVal
  sep_step; sep_step -- oS, nbS
  subst hoS hnbS
  -- 3. Call `folioApexPrepareSweep` on `(H, inX_i, X.length)`:
  have hhp2_eq : hp2 = h + 4 + spB + sInc := by dsimp only [sInc]; wr_omega
  wr_set rem3 := finSp - (4 + spB + sInc + 5 * n₀) + markSp + arg.rem
  have hsp_ge3 : 4 + spB + sInc + 5 * n₀ ≤ finSp := by
    dsimp only [finSp, folioApexCompFinSpace, spB, n₀, mCap] at hsInc_le ⊢; wr_omega
  rw [show rem2 = 5 * H.n + rem3 by dsimp only [rem2, rem3]; wr_omega]
  have hC_pos : 0 < C.length := gd.hComps_nonempty arg.i arg.hi
  have hinXi_len : inX_i.length = H.n := by simp [inX_i, hHn, n₀]
  have hy_lt : X.length < H.n := by wr_omega
  have hy_inX : inX_i.getD X.length 0 = 0 := by
    dsimp only [inX_i]
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.sub_self,
      List.getD_eq_getElem _ 0 (by simp [hC_pos]), List.getElem_replicate]
  have hstartH : start (incNbrList H) H.n = 2 * H.m := by
    rw [start_incNbrList_eq hHVal]; wr_omega
  sep_step from (H, inX_i, X.length, rem3) -- c := pPrepSw(...)
  -- Construct `FolioApexCompCtx` & `FolioApexCompEmbed`:
  have hBfs_ok : IsBfsDiscovery H (inXSet inX_i) X.length disc := by assumption
  have hExpPos_ok : IsExpPos (X.length + C.length) (mkExpOrd disc) expPos := by
    have h : IsExpPos H.n (mkExpOrd disc) expPos := by assumption
    rwa [hHn] at h
  obtain ⟨ctx, hctxH, hctxInX, hctxXLoc, hctxDisc, hctxExpPos, hctxP, hctxD, hctxY,
      hctxA, hctxC, hEmbed, hDiscC⟩ :=
    folioApexCompCtx_of_prepare gd arg.hi hloc0_len hp2_p hBfs_ok hExpPos_ok
  have hctx_n0 : ctx.n₀ = H.n := by unfold FolioApexCompCtx.n₀; rw [hctxH]
  have hctx_m0 : ctx.m₀ = H.m := by unfold FolioApexCompCtx.m₀; rw [hctxH]
  have hctx_kDyn : ctx.kDyn = kDyn := by unfold FolioApexCompCtx.kDyn; rw [hctxP, hctxA, hctxD]
  have hdisc_c : disc.length = ctx.c := by unfold FolioApexCompCtx.c; rw [hctxDisc]
  sep_step; sep_step; sep_step -- expOrdP, lnP, hp3
  rw [show hp2 + H.n + H.n = hp2 + 2 * H.n by wr_omega] at hexpOrdP
  rw [show hp2 + H.n + H.n + H.n + H.n = hp2 + 4 * H.n by wr_omega] at hlnP
  rw [show hp2 + H.n + H.n + H.n + H.n + H.n = hp2 + 5 * H.n by wr_omega] at hhp3
  subst hexpOrdP hlnP hhp3
  subst hphiDynLen hphiBagLen
  -- 4. Call `folioApexSweepLoop` on `ctx`:
  have hSweepCtx := hSweep ctx
  clear hSweep
  wr_set swSp := folioApexSweepSpace c₀ H.n H.m
  have hswSp_le : swSp ≤ folioApexSweepSpace c₀ n₀ mCap := by
    dsimp only [swSp]; rw [hHn]; exact folioApexSweepSpace_mono_m hHm_cap
  have hswCt_le : folioApexSweepCost c₀ H.n H.m ≤ folioApexSweepCost c₀ n₀ mCap := by
    rw [hHn]; exact folioApexSweepCost_mono_m hHm_cap
  wr_set rem4 := finSp - (4 + spB + sInc + 5 * n₀ + swSp) + markSp + arg.rem
  have hsp_ge4 : 4 + spB + sInc + 5 * n₀ + swSp ≤ finSp := by
    dsimp only [finSp, folioApexCompFinSpace, spB, n₀, mCap] at hsInc_le hswSp_le ⊢; wr_omega
  rw [show rem3 = swSp + rem4 by dsimp only [rem3, rem4]; wr_omega]
  have hsw_c0 : c_dyn (ctx.kDyn, ctx.a + 1, (folioApexFormula ctx.p ctx.a ctx.d).encode) = c₀ := by
    rw [hctx_kDyn, hctxA, hctxP, hctxD]
  have hswSp_ctx : folioApexSweepSpace (c_dyn (ctx.kDyn, ctx.a + 1, (folioApexFormula ctx.p ctx.a ctx.d).encode))
      ctx.n₀ ctx.m₀ = swSp := by
    dsimp only [swSp]; rw [hsw_c0, hctx_n0, hctx_m0]
  have hswCt_ctx : folioApexSweepCost (c_dyn (ctx.kDyn, ctx.a + 1, (folioApexFormula ctx.p ctx.a ctx.d).encode))
      ctx.n₀ ctx.m₀ = folioApexSweepCost c₀ H.n H.m := by
    rw [hsw_c0, hctx_n0, hctx_m0]
  have hnbS_ctx : h + 4 + spB + ctx.n₀ + 1 + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w := by
    rw [hctxH, hctx_n0, hstartH]; wr_omega
  have hphiD_ctx : phiDynAddr + (folioApexFormula ctx.p ctx.a ctx.d).encode.length < 2 ^ w := by
    rw [hctxP, hctxA, hctxD]; exact hphiDF
  dsimp only [swSp, c₀, X]
  rw [show xLoc_i = ctx.xLocal from hctxXLoc.symm,
    show inX_i = ctx.inX from hctxInX.symm,
    ← hctx_n0, ← hctx_m0,
    show H = ctx.H from hctxH.symm,
    ← hctxDisc, ← hctxExpPos,
    ← hctxA, ← hctxP, ← hctxD, ← hctx_kDyn]
  sep_step from rem4 -- hp4 := pSweep(...)
  have hsw_inv : FolioApexSweepInv ctx t alive exposed hasY s := by assumption
  have hsw_disj :
      (hitY = 1 ∧ t < ctx.c - 1 ∧ HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p) ∨
      (hitY = 0 ∧ t = ctx.c - 1) := by assumption
  have hhp4_le : hp4 ≤ h + 4 + spB + sInc + 5 * n₀ + swSp := by
    have h1 : hp4 ≤ hp2 + 5 * ctx.n₀ + folioApexSweepSpace (c_dyn (ctx.kDyn, ctx.a + 1, (folioApexFormula ctx.p ctx.a ctx.d).encode))
        ctx.n₀ ctx.m₀ := by assumption
    rw [hswSp_ctx] at h1
    wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step -- hitY, t, aliveP, expP, hasYP
  -- Branch on `hitY == 1`:
  sep_step -- if hitY == 1
  · -- Marker-hit branch: call `folioApexMarkerExit`
    have hhit1 : hitY = 1 := hcond
    rcases hsw_disj with ⟨_, ht_lt, hApex⟩ | ⟨h0, _⟩
    · wr_set mkSp := folioApexMarkerExitSpace C_wt C_bq G.n ctx.n₀ ctx.m₀ ctx.p ctx.kDyn
      have hmkSp_le : mkSp ≤ markSp := by
        dsimp only [mkSp, markSp, folioApexMarkSpaceMax]; rw [hctx_n0, hctx_m0, hctxP, hctx_kDyn, hHn]
        exact folioApexMarkerExitSpace_mono_nm hGn_le_sz (by dsimp only [n₀]; wr_omega) (by wr_omega)
      have hmkCt_le : folioApexMarkerExitCost C_wt C_bq G.n G.m ctx.n₀ ctx.m₀ ctx.p ctx.kDyn ≤ markCt := by
        dsimp only [markCt, folioApexMarkCostMax]; rw [hctx_n0, hctx_m0, hctxP, hctx_kDyn, hHn]
        exact folioApexMarkerExitCost_mono_nm hGn_le_sz hGm_le_sz (by dsimp only [n₀]; wr_omega) (by wr_omega)
      have hrem4_ge : mkSp + arg.rem ≤ rem4 := by dsimp only [rem4]; wr_omega
      have h3p_ctx : 3 * ctx.p * ctx.p + 4 < 2 ^ w := by rw [hctxP]; exact h3p
      have hkbq_ctx : widthTestBound ctx.kDyn < 2 ^ w := by rw [hctx_kDyn]; exact hkbq
      have hphiB_ctx : phiBagAddr + (apexGridBagFormula ctx.p).encode.length < 2 ^ w := by rw [hctxP]; exact hphiBF
      have hmk_fit : hp4 + folioApexMarkerExitSpace C_wt C_bq G.n ctx.n₀ ctx.m₀ ctx.p ctx.kDyn +
          (arg.rem + (rem4 - (mkSp + arg.rem))) < 2 ^ w := by
        dsimp only [rem4, mkSp] at hhp4_le hrem4_ge ⊢; wr_omega
      rw [show rem4 = mkSp + (arg.rem + (rem4 - (mkSp + arg.rem))) by wr_omega]
      dsimp only [mkSp]
      sep_step from ⟨G, X, ctx, origV, t, alive, exposed, hasY, s, arg.rem + (rem4 - (mkSp + arg.rem))⟩
      sep_step; sep_step -- outPtr, outLen
      subst houtLen
      have h4sp : Assn.free h 4 = (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) := by
        simp [Assn.free, Assn.list, mul_assoc]
      sep_apply h4sp
      sep_step; sep_step; sep_step; sep_step -- write header (1, outPtr, outLen, 0)
      sep_apply Assn.free_add' endM arg.rem (rem4 - (mkSp + arg.rem))
      -- Repack `folioApexParamRO` and `folioApexGlobalRO` first to keep `own` small and avoid formula `isDefEq`!
      sep_apply (show (pp ↦ ctx.kDyn) * (pp + 1 ↦ phiDynAddr) *
          (pp + 2 ↦ (folioApexFormula ctx.p ctx.a ctx.d).encode.length) *
          (pp + 3 ↦ phiBagAddr) * (pp + 4 ↦ (apexGridBagFormula ctx.p).encode.length) *
          Assn.list phiDynAddr (folioApexFormula ctx.p ctx.a ctx.d).encode *
          Assn.list phiBagAddr (apexGridBagFormula ctx.p).encode =
          folioApexParamRO arg.p arg.X.length arg.d pp phiDynAddr phiBagAddr by
        rw [hctx_kDyn, hctxP, hctxA, hctxD]; rfl)
      sep_apply (show (gp ↦ inXP) * (gp + 1 ↦ xIdxP) * (gp + 2 ↦ oSG) * (gp + 3 ↦ nbSG) *
          (gp + 4 ↦ xEdgesP) * (gp + 5 ↦ gd.xEdges.length) *
          (gp + 7 ↦ compVP) * (gp + 9 ↦ locIdP) *
          Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
          Assn.list inXP gd.inX_G * Assn.list xIdxP gd.xIdx *
          Assn.list xEdgesP (edgeCells gd.xEdges) *
          Assn.list compVP (padList G.n (compVertsList gd.comps)) *
          Assn.block locIdP G.n =
          folioApexGlobalRO gd gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP from rfl)
      -- Fold all internal component arrays between `h + 4` and `outPtr`:
      have horigL : origV.length = ctx.n₀ := by simp [origV, hctx_n0, hHn, n₀]
      have hxlocL : ctx.xLocal.length = ctx.a := by rw [hctxXLoc, hctxA]; simp
      have hspB_eq : spB = 6 + ctx.n₀ + ctx.n₀ + ctx.a + (2 + 2 * (gd.xEdges.length + degSum)) := by
        rw [hctx_n0, hctxA, hHn]; dsimp only [spB, folioApexBuildCompSpace, n₀, X, C, degSum]; wr_omega
      have hctx_mCap : ctx.m₀ ≤ gd.xEdges.length + degSum := by
        rw [hctx_m0]; exact hHm_cap
      sep_apply folioApexFoldBuild_m (h + 4) ctx.n₀ ctx.m₀ ctx.a (gd.xEdges.length + degSum) spB
        origV ctx.inX ctx.xLocal ctx.H.encode horigL ctx.hInX_len hxlocL (graph_encode_length ctx.H)
        hctx_mCap hspB_eq
      sep_apply adj_le_block_m (o := h + 4 + spB) (nb := h + 4 + spB + ctx.n₀ + 1) (n := ctx.n₀) (f := incNbrList ctx.H) rfl
      have hfold_inc :
          Assn.block (h + 4 + spB) (ctx.n₀ + 1 + start (incNbrList ctx.H) ctx.n₀) *
          Assn.block (h + 4 + spB + ctx.n₀ + 1 + (ctx.m₀ + ctx.m₀)) (ctx.m₀ + ctx.m₀) =
          Assn.block (h + 4 + spB) sInc := by
        have hs : start (incNbrList ctx.H) ctx.n₀ = ctx.m₀ + ctx.m₀ := by
          rw [hctxH, hctx_n0, hctx_m0, hstartH]; wr_omega
        rw [hs, show h + 4 + spB + ctx.n₀ + 1 + (ctx.m₀ + ctx.m₀) =
            (h + 4 + spB) + (ctx.n₀ + 1 + (ctx.m₀ + ctx.m₀)) by wr_omega, ← Assn.block_add]
        congr 1; dsimp only [sInc]; wr_omega
      sep_apply hfold_inc
      have hdiscL : (padList ctx.n₀ ctx.disc).length = ctx.n₀ :=
        length_padList (by exact length_le_of_nodup ctx.hBfs.nodup (fun v hv => (ctx.hBfs.mem_valid v hv).1))
      have hexpOL : (padList ctx.n₀ (mkExpOrd ctx.disc)).length = ctx.n₀ :=
        length_padList (by simp [mkExpOrd]; exact length_le_of_nodup ctx.hBfs.nodup (fun v hv => (ctx.hBfs.mem_valid v hv).1))
      have hlnL : (lastNbr1Table ctx.H ctx.expPos ctx.c).length = ctx.n₀ := by simp [lastNbr1Table, FolioApexCompCtx.n₀]
      sep_apply Assn.list_le_block (a := hp2 + ctx.n₀) hdiscL
      sep_apply Assn.list_le_block (a := hp2 + 2 * ctx.n₀) hexpOL
      sep_apply Assn.list_le_block (a := hp2 + 3 * ctx.n₀) (show ctx.expPos.length = ctx.n₀ from ctx.hExpPos.1)
      sep_apply Assn.list_le_block (a := hp2 + 4 * ctx.n₀) hlnL
      sep_apply folioApexFoldOrd_m hp2 ctx.n₀
      sep_apply pt_le_block1_m (hp2 + 5 * ctx.n₀) 1
      sep_apply pt_le_block1_m (hp2 + 5 * ctx.n₀ + 1) t
      sep_apply Assn.list_le_block (a := hp2 + 5 * ctx.n₀ + 2) hsw_inv.alive_len
      sep_apply Assn.list_le_block (a := hp2 + 5 * ctx.n₀ + 2 + ctx.n₀) hsw_inv.exposed_len
      sep_apply Assn.list_le_block (a := hp2 + 5 * ctx.n₀ + 2 + 2 * ctx.n₀) hsw_inv.hasY_len
      sep_apply folioApexFoldAll_hit_m (h + 4) spB sInc hp2 ctx.n₀ hp4 outPtr outPtr (1 :: M.encode).length
        hhp2_eq (by wr_omega) (by assumption)
      have hMod_arg : M.IsModel (apexGrid arg.p) arg.G := by rw [← hctxP]; assumption
      have hDisj_arg : ∀ x < (apexGrid arg.p).n, Disjoint (M.branchSet x) (arg.X.toFinset : Set ℕ) := by
        rw [← hctxP]; assumption
      have hincCt_ctx : incBuildCost ctx.n₀ ctx.m₀ ≤ incBuildCost n₀ mCap := by
        rw [hctx_n0, hctx_m0, hHn]; unfold incBuildCost; wr_omega
      have hs_inc_H : start (incNbrList ctx.H) ctx.n₀ = 2 * H.m := by rw [hctxH, hctx_n0, hstartH]
      have hbc_ctx : folioApexBuildCompCost ctx.a (gd.comps.getD arg.i []).length gd.xEdges.length
          (compDegSum gd.G_simp (gd.comps.getD arg.i [])) =
          folioApexBuildCompCost X.length C.length gd.xEdges.length degSum := by rw [hctxA]
      have hendM_le : endM ≤ h + finSp + markSp := by
        dsimp only [rem4, mkSp] at hrem4_ge hmkSp_le ⊢; wr_omega
      clear hPrepSw hMarkEx hCompFin hBuildC' hInc' hSweepCtx
      sep_step -- return endM
      sep_exists gPtr, xPtr, pp, gp, uDst, h, 1, outPtr, M, 0, ([] : List ℕ), (⟨[], []⟩ : TreeDecomp)
      all_goals
        try (intro h0; exact absurd h0 (by decide))
        try (intro _; refine ⟨by wr_omega, by wr_omega, hendM_le, hMod_arg, hDisj_arg⟩)
        try assumption
        try (simp only [↓reduceIte]; sep_entail; try wr_omega)
        try (rw [hbc_ctx, hs_inc_H, hswCt_ctx]; dsimp only [finCt, markCt, folioApexCompFinCost, sInc, n₀, mCap, G, X, C, degSum, kDyn, c₀] at *; wr_omega)
        try wr_omega
    · wr_omega
  · -- Completion branch (`hitY = 0`): call `folioApexCompFinish`, refund `markSp` and `markCt`
    have hhit0 : hitY = 0 := by rcases hsw_disj with ⟨h1, _⟩ | ⟨h0, _⟩; exact absurd h1 hcond; exact h0
    rcases hsw_disj with ⟨h1, _⟩ | ⟨_, ht_last⟩
    · exact absurd h1 hcond
    · subst ht_last
      wr_set cfSp := folioApexCompFinishSpace C_wt ctx.n₀ ctx.m₀ ctx.kDyn
      have hcfSp_le : cfSp ≤ folioApexCompFinishSpace C_wt n₀ mCap kDyn := by
        dsimp only [cfSp]; rw [hctx_n0, hctx_m0, hctx_kDyn, hHn]
        exact folioApexCompFinishSpace_mono_m hHm_cap
      have hcfCt_le : folioApexCompFinishCost C_wt ctx.n₀ ctx.m₀ ctx.kDyn ≤
          folioApexCompFinishCost C_wt n₀ mCap kDyn := by
        rw [hctx_n0, hctx_m0, hctx_kDyn, hHn]
        exact folioApexCompFinishCost_mono_m hHm_cap
      have hfin_rem : cfSp + (markSp + arg.rem) ≤ rem4 := by
        have : 4 + spB + sInc + 5 * n₀ + swSp + cfSp ≤ finSp := by
          dsimp only [finSp, folioApexCompFinSpace, spB, n₀, mCap] at hsInc_le hswSp_le hcfSp_le ⊢; wr_omega
        dsimp only [rem4]; wr_omega
      have huDst_ctx : uDst + ctx.c + arg.uRem < 2 ^ w := by rw [hctxC]; exact huDstF
      have hcf_fit : hp4 + folioApexCompFinishSpace C_wt ctx.n₀ ctx.m₀ ctx.kDyn +
          ((markSp + arg.rem) + (rem4 - (cfSp + (markSp + arg.rem)))) < 2 ^ w := by
        dsimp only [rem4, cfSp] at hhp4_le hfin_rem ⊢; wr_omega
      rw [show rem4 = cfSp + ((markSp + arg.rem) + (rem4 - (cfSp + (markSp + arg.rem)))) by wr_omega,
        ← hctxC]
      dsimp only [cfSp]
      sep_step from ⟨G, X, ctx, origV, alive, exposed, hasY, s, arg.uRem,
        (markSp + arg.rem) + (rem4 - (cfSp + (markSp + arg.rem)))⟩
      have hfol_disc :
          folioOn G (X.toFinset ∪ (folioApexCompU origV ctx alive).toFinset) X.toFinset ctx.d =
          folioOn G (X.toFinset ∪ (ctx.disc.map fun w => origV.getD w 0).toFinset) X.toFinset ctx.d := by
        assumption
      rw [hctxC]
      sep_step; sep_step; sep_step -- uLen, tdOut, tdLen
      subst huLen htdLen
      have h4sp : Assn.free h 4 = (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) := by
        simp [Assn.free, Assn.list, mul_assoc]
      sep_apply h4sp
      sep_step; sep_step; sep_step; sep_step -- write header (0, uLen, tdOut, tdLen)
      sep_apply Assn.free_add' endF (markSp + arg.rem) _
      -- Repack `folioApexParamRO` and `folioApexGlobalRO` first to keep `own` small and avoid formula `isDefEq`!
      sep_apply (show (pp ↦ ctx.kDyn) * (pp + 1 ↦ phiDynAddr) *
          (pp + 2 ↦ (folioApexFormula ctx.p ctx.a ctx.d).encode.length) *
          (pp + 3 ↦ phiBagAddr) * (pp + 4 ↦ (apexGridBagFormula ctx.p).encode.length) *
          Assn.list phiDynAddr (folioApexFormula ctx.p ctx.a ctx.d).encode *
          Assn.list phiBagAddr (apexGridBagFormula ctx.p).encode =
          folioApexParamRO arg.p arg.X.length arg.d pp phiDynAddr phiBagAddr by
        rw [hctx_kDyn, hctxP, hctxA, hctxD]; rfl)
      sep_apply (show (gp ↦ inXP) * (gp + 1 ↦ xIdxP) * (gp + 2 ↦ oSG) * (gp + 3 ↦ nbSG) *
          (gp + 4 ↦ xEdgesP) * (gp + 5 ↦ gd.xEdges.length) *
          (gp + 7 ↦ compVP) * (gp + 9 ↦ locIdP) *
          Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
          Assn.list inXP gd.inX_G * Assn.list xIdxP gd.xIdx *
          Assn.list xEdgesP (edgeCells gd.xEdges) *
          Assn.list compVP (padList G.n (compVertsList gd.comps)) *
          Assn.block locIdP G.n =
          folioApexGlobalRO gd gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP from rfl)
      -- Certify `U_i ≠ []` and `∀ v ∈ U_i, v ∈ C`:
      wr_set U_i := folioApexCompU origV ctx alive
      have hUi_ne : U_i ≠ [] := by
        have hy := cVerts_nonempty_final hsw_inv
        intro hnil
        have hlen0 : U_i.length = 0 := by rw [hnil]; rfl
        simp only [U_i, folioApexCompU, List.length_map] at hlen0
        have := List.length_pos_of_mem hy; wr_omega
      have hUi_sub : ∀ v ∈ U_i, v ∈ C := fun v hv => by
        simp only [U_i, folioApexCompU, List.mem_map] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        have hm := (cVerts_mem_iff hsw_inv u).mp hu
        have hud : u ∈ ctx.disc := by
          rw [← List.mem_toFinset, ctx.hCovers, Finset.mem_filter, Finset.mem_range]
          exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1,
            (Finset.mem_sdiff.mp hm).2⟩
        have hmem : origV.getD u 0 ∈ (ctx.disc.map fun w => origV.getD w 0).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hud, rfl⟩)
        rw [hDiscC, List.mem_toFinset] at hmem
        exact hmem
      have hfol_C : folioOn G (X.toFinset ∪ U_i.toFinset) X.toFinset arg.d =
          folioOn G (X.toFinset ∪ C.toFinset) X.toFinset arg.d := by
        rw [← hDiscC, ← hctxD]; exact hfol_disc
      -- Fold all internal arrays between `h + 4` and `tdOut`:
      have horigL : origV.length = ctx.n₀ := by simp [origV, hctx_n0, hHn, n₀]
      have hxlocL : ctx.xLocal.length = ctx.a := by rw [hctxXLoc, hctxA]; simp
      have hspB_eq : spB = 6 + ctx.n₀ + ctx.n₀ + ctx.a + (2 + 2 * (gd.xEdges.length + degSum)) := by
        rw [hctx_n0, hctxA, hHn]; dsimp only [spB, folioApexBuildCompSpace, n₀, X, C, degSum]; wr_omega
      have hctx_mCap : ctx.m₀ ≤ gd.xEdges.length + degSum := by
        rw [hctx_m0]; exact hHm_cap
      sep_apply folioApexFoldBuild_m (h + 4) ctx.n₀ ctx.m₀ ctx.a (gd.xEdges.length + degSum) spB
        origV ctx.inX ctx.xLocal ctx.H.encode horigL ctx.hInX_len hxlocL (graph_encode_length ctx.H)
        hctx_mCap hspB_eq
      sep_apply adj_le_block_m (o := h + 4 + spB) (nb := h + 4 + spB + ctx.n₀ + 1) (n := ctx.n₀) (f := incNbrList ctx.H) rfl
      have hfold_inc :
          Assn.block (h + 4 + spB) (ctx.n₀ + 1 + start (incNbrList ctx.H) ctx.n₀) *
          Assn.block (h + 4 + spB + ctx.n₀ + 1 + (ctx.m₀ + ctx.m₀)) (ctx.m₀ + ctx.m₀) =
          Assn.block (h + 4 + spB) sInc := by
        have hs : start (incNbrList ctx.H) ctx.n₀ = ctx.m₀ + ctx.m₀ := by
          rw [hctxH, hctx_n0, hctx_m0, hstartH]; wr_omega
        rw [hs, show h + 4 + spB + ctx.n₀ + 1 + (ctx.m₀ + ctx.m₀) =
            (h + 4 + spB) + (ctx.n₀ + 1 + (ctx.m₀ + ctx.m₀)) by wr_omega, ← Assn.block_add]
        congr 1; dsimp only [sInc]; wr_omega
      sep_apply hfold_inc
      have hdiscL : (padList ctx.n₀ ctx.disc).length = ctx.n₀ :=
        length_padList (by exact length_le_of_nodup ctx.hBfs.nodup (fun v hv => (ctx.hBfs.mem_valid v hv).1))
      have hexpOL : (padList ctx.n₀ (mkExpOrd ctx.disc)).length = ctx.n₀ :=
        length_padList (by simp [mkExpOrd]; exact length_le_of_nodup ctx.hBfs.nodup (fun v hv => (ctx.hBfs.mem_valid v hv).1))
      have hlnL : (lastNbr1Table ctx.H ctx.expPos ctx.c).length = ctx.n₀ := by simp [lastNbr1Table, FolioApexCompCtx.n₀]
      sep_apply Assn.list_le_block (a := hp2 + ctx.n₀) hdiscL
      sep_apply Assn.list_le_block (a := hp2 + 2 * ctx.n₀) hexpOL
      sep_apply Assn.list_le_block (a := hp2 + 3 * ctx.n₀) (show ctx.expPos.length = ctx.n₀ from ctx.hExpPos.1)
      sep_apply Assn.list_le_block (a := hp2 + 4 * ctx.n₀) hlnL
      sep_apply folioApexFoldOrd_m hp2 ctx.n₀
      sep_apply pt_le_block1_m (hp2 + 5 * ctx.n₀) 0
      sep_apply pt_le_block1_m (hp2 + 5 * ctx.n₀ + 1) (ctx.c - 1)
      sep_apply Assn.list_le_block (a := hp2 + 5 * ctx.n₀ + 2) hsw_inv.alive_len
      sep_apply Assn.list_le_block (a := hp2 + 5 * ctx.n₀ + 2 + ctx.n₀) hsw_inv.exposed_len
      sep_apply Assn.list_le_block (a := hp2 + 5 * ctx.n₀ + 2 + 2 * ctx.n₀) hsw_inv.hasY_len
      sep_apply folioApexFoldAll_fin_m (h + 4) spB sInc hp2 ctx.n₀ hp4 tdOut U_i.length tdOut D_i.encode.length
        hhp2_eq (by wr_omega) (by assumption)
      have hwt_mono : C_wt kDyn * (ctx.n₀ + ctx.m₀ + 1) ≤ C_wt kDyn * (n₀ + mCap + 1) :=
        Nat.mul_le_mul_left _ (by wr_omega)
      have hDi_enc_cap : D_i.encode.length ≤ C_wt kDyn * (n₀ + mCap + 1) := by
        have h1 : D_i.encode.length ≤ C_wt ctx.kDyn * (ctx.n₀ + ctx.m₀ + 1) := by assumption
        rw [hctx_kDyn] at h1; exact h1.trans hwt_mono
      have hDi_wid_k : D_i.WidthAtMost (3 * kDyn + 2) := by
        rw [← hctx_kDyn]; assumption
      have hUi_len_C : U_i.length ≤ C.length := by
        have h1 : U_i.length ≤ ctx.c := by assumption
        wr_omega
      have hincCt_ctx : incBuildCost ctx.n₀ ctx.m₀ ≤ incBuildCost n₀ mCap := by
        rw [hctx_n0, hctx_m0, hHn]; unfold incBuildCost; wr_omega
      have hs_inc_H : start (incNbrList ctx.H) ctx.n₀ = 2 * H.m := by rw [hctxH, hctx_n0, hstartH]
      have hbc_ctx : folioApexBuildCompCost ctx.a (gd.comps.getD arg.i []).length gd.xEdges.length
          (compDegSum gd.G_simp (gd.comps.getD arg.i [])) =
          folioApexBuildCompCost X.length C.length gd.xEdges.length degSum := by rw [hctxA]
      have hendF_le : endF ≤ h + finSp := by
        dsimp only [rem4, cfSp] at hfin_rem hcfSp_le ⊢; wr_omega
      clear hPrepSw hMarkEx hCompFin hBuildC' hInc' hSweepCtx
      sep_step -- return endF
      sep_exists gPtr, xPtr, pp, gp, uDst, h, 0, 0, (⟨[], []⟩ : MinorModel), tdOut, U_i, D_i
      all_goals
        try (intro h1; exact absurd h1 (by decide))
        try (intro _; refine ⟨by wr_omega, by wr_omega, hendF_le,
          hUi_len_C, hDi_enc_cap, hUi_ne, by assumption, hUi_sub, by assumption, hDi_wid_k, by assumption, hfol_C⟩)
        try assumption
        try (simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; sep_entail; try wr_omega)
        try (rw [hbc_ctx, hs_inc_H, hswCt_ctx]; dsimp only [finCt, markCt, folioApexCompFinCost, sInc, n₀, mCap, G, X, C, degSum, kDyn, c₀] at *; wr_omega)
        try wr_omega

/-! ## Section 4: Multi-component sweep loop (`folioApexCompLoop`) -/

/-- Sweep all `r` connected components `C_0, …, C_{r-1}` of `G - X`, stopping immediately if any
component hits a marker (`hitY = 1`), otherwise collecting `(uOff, uData)` and `(tdPtrArr, tdLenArr)`.
Writes `(found, ansPtr, ansLen)` at `resHdr .. resHdr + 2` and returns the final heap pointer. -/
wram_def folioApexCompLoop (pRunOne : ℕ)
    (gPtr, xPtr, a, p, pp, gp, compOffP, r, uOff, uData, tdPtrArr, tdLenArr, curHp, resHdr) {
  mem[uOff] := 0
  uCur := 0
  found := 0
  ansPtr := 0
  ansLen := 0
  i := 0
  while i < r {
    ciStart := mem[compOffP + i]
    ciEnd := mem[compOffP + i + 1]
    ciLen := ciEnd - ciStart
    nextHp := pRunOne(gPtr, xPtr, a, p, pp, gp, ciStart, ciLen, uData + uCur, curHp)
    hitY := mem[curHp]
    if hitY == 1 {
      ansPtr := mem[curHp + 1]
      ansLen := mem[curHp + 2]
      curHp := nextHp
      found := 1
      i := r
    } else {
      uLen := mem[curHp + 1]
      tdOut := mem[curHp + 2]
      tdLen := mem[curHp + 3]
      uCur := uCur + uLen
      mem[uOff + i + 1] := uCur
      mem[tdPtrArr + i] := tdOut
      mem[tdLenArr + i] := tdLen
      curHp := nextHp
      i := i + 1
    }
  }
  mem[resHdr] := found
  mem[resHdr + 1] := ansPtr
  mem[resHdr + 2] := ansLen
  return curHp
}

/-- Argument bundle for `folioApexCompLoop`. -/
structure FolioApexCompLoopArg where
  G : Graph
  X : List ℕ
  gd : FolioApexGlobalData G X
  p : ℕ
  d : ℕ
  phiDynAddr : ℕ
  phiBagAddr : ℕ
  inXP : ℕ
  xIdxP : ℕ
  oSG : ℕ
  nbSG : ℕ
  xEdgesP : ℕ
  compVP : ℕ
  locIdP : ℕ
  rem : ℕ

/-- Certified component-wise completion results collected by `folioApexCompLoop` up to component
`i`. -/
structure FolioApexCompCollected (G : Graph) (X : List ℕ) (gd : FolioApexGlobalData G X)
    (C_wt : ℕ → ℕ) (p d i : ℕ) (Us : List (List ℕ)) (Ds : List TreeDecomp) : Prop where
  lenU : Us.length = i
  lenD : Ds.length = i
  hi_le : i ≤ gd.comps.length
  u_len : ∀ j (hj : j < i), (Us[j]'(lenU ▸ hj)).length ≤ (gd.comps.getD j []).length
  u_ne : ∀ j (hj : j < i), Us[j]'(lenU ▸ hj) ≠ []
  u_nd : ∀ j (hj : j < i), (Us[j]'(lenU ▸ hj)).Nodup
  u_sub : ∀ j (hj : j < i), ∀ v ∈ Us[j]'(lenU ▸ hj), v ∈ gd.comps.getD j []
  d_ind : ∀ j (hj : j < i), (Ds[j]'(lenD ▸ hj)).IsInducedTreeDecomp G (Us[j]'(lenU ▸ hj)).toFinset
  d_wid : ∀ j (hj : j < i), (Ds[j]'(lenD ▸ hj)).WidthAtMost (3 * folioApexWidth p X.length d + 2)
  d_te : ∀ j (hj : j < i), ∀ e ∈ (Ds[j]'(lenD ▸ hj)).treeEdges,
    e.1 < (Ds[j]'(lenD ▸ hj)).k ∧ e.2 < (Ds[j]'(lenD ▸ hj)).k
  d_fol : ∀ j (hj : j < i),
    folioOn G (X.toFinset ∪ (Us[j]'(lenU ▸ hj)).toFinset) X.toFinset d =
      folioOn G (X.toFinset ∪ (gd.comps.getD j []).toFinset) X.toFinset d
  d_enc : ∀ j (hj : j < i),
    let C := gd.comps.getD j []
    (Ds[j]'(lenD ▸ hj)).encode.length ≤
      C_wt (folioApexWidth p X.length d) * ((X.length + C.length) + (gd.xEdges.length + compDegSum gd.G_simp C) + 1)

private lemma folioApexCompCollected_uCur_le {G : Graph} {X : List ℕ} {gd : FolioApexGlobalData G X}
    {C_wt : ℕ → ℕ} {p d i : ℕ} {Us : List (List ℕ)} {Ds : List TreeDecomp}
    (hc : FolioApexCompCollected G X gd C_wt p d i Us Ds) :
    start (fun j => Us.getD j []) i ≤ start (fun j => gd.comps.getD j []) i := by
  have hgen : ∀ k ≤ i, start (fun j => Us.getD j []) k ≤ start (fun j => gd.comps.getD j []) k := by
    intro k
    induction k with
    | zero => intro _; simp [start]
    | succ k ih =>
      intro hk
      rw [start_succ, start_succ, List.getD_eq_getElem _ [] (by have := hc.lenU; wr_omega)]
      exact Nat.add_le_add (ih (by wr_omega)) (hc.u_len k (by wr_omega))
  exact hgen i le_rfl

private lemma folioApexCompCollected_enc_sum_le {G : Graph} {X : List ℕ} {gd : FolioApexGlobalData G X}
    {C_wt : ℕ → ℕ} {p d : ℕ} {Us : List (List ℕ)} {Ds : List TreeDecomp}
    (hc : FolioApexCompCollected G X gd C_wt p d gd.comps.length Us Ds) :
    (Ds.map fun D => D.encode.length).sum ≤
      ((List.range gd.comps.length).map fun j =>
        let C := gd.comps.getD j []
        C_wt (folioApexWidth p X.length d) * ((X.length + C.length) + (gd.xEdges.length + compDegSum gd.G_simp C) + 1)).sum := by
  have heq : (Ds.map fun D => D.encode.length).sum =
      ((List.range gd.comps.length).map fun j => (Ds.getD j ⟨[], []⟩).encode.length).sum := by
    have hgen : ∀ k ≤ Ds.length, ((Ds.take k).map fun D => D.encode.length).sum =
        ((List.range k).map fun j => (Ds.getD j ⟨[], []⟩).encode.length).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.getD_eq_getElem _ _ (by wr_omega), ih (by wr_omega)]
    rw [← hc.lenD]; simpa using hgen Ds.length le_rfl
  rw [heq]
  refine sum_range_le_m fun j hj => ?_
  rw [List.getD_eq_getElem _ _ (by rw [hc.lenD]; exact hj)]
  exact hc.d_enc j hj

/-- Specification of `folioApexCompLoop`. -/
noncomputable def folioApexCompLoopSpec (w : ℕ) (c_dyn : ℕ × ℕ × List ℕ → ℕ)
    (C_wt : ℕ → ℕ) (C_bq : ℕ × List ℕ → ℕ) : Spec FolioApexCompLoopArg where
  pre := fun arg args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (pp : ℕ) (gp : ℕ) (compOffP : ℕ)
      (uOff : ℕ) (uData : ℕ) (tdPtrArr : ℕ) (tdLenArr : ℕ) (loopStart : ℕ) (resHdr : ℕ),
    let r := arg.gd.comps.length
    let kDyn := folioApexWidth arg.p arg.X.length arg.d
    let c₀ := c_dyn (kDyn, arg.X.length + 1, (folioApexFormula arg.p arg.X.length arg.d).encode)
    let totSp := folioApexSuffixCompSpace arg.gd c₀ C_wt kDyn 0
    let totCt := folioApexSuffixCompCost arg.gd c₀ C_wt kDyn 0
    let markSp := folioApexMarkSpaceMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    let markCt := folioApexMarkCostMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    ⌜args = [gPtr, xPtr, arg.X.length, arg.p, pp, gp, compOffP, r, uOff, uData,
        tdPtrArr, tdLenArr, loopStart, resHdr] ∧
      2 ≤ arg.p ∧ 10 < 2 ^ w ∧
      2 * arg.G.m + 1 < 2 ^ w ∧ arg.G.n < 2 ^ w ∧
      3 * arg.p * arg.p + 4 < 2 ^ w ∧
      widthTestBound kDyn < 2 ^ w ∧
      gPtr + arg.G.encode.length < 2 ^ w ∧
      xPtr + arg.X.length < 2 ^ w ∧
      pp + 5 < 2 ^ w ∧
      arg.phiDynAddr + (folioApexFormula arg.p arg.X.length arg.d).encode.length < 2 ^ w ∧
      arg.phiBagAddr + (apexGridBagFormula arg.p).encode.length < 2 ^ w ∧
      gp + 10 < 2 ^ w ∧
      arg.oSG + arg.G.n + 1 < 2 ^ w ∧ arg.nbSG + start (incNbrList arg.gd.G_simp) arg.G.n < 2 ^ w ∧
      arg.inXP + arg.G.n < 2 ^ w ∧ arg.xIdxP + arg.G.n < 2 ^ w ∧
      arg.xEdgesP + 2 * arg.gd.xEdges.length < 2 ^ w ∧
      compOffP + arg.G.n + 1 < 2 ^ w ∧
      arg.compVP + arg.G.n < 2 ^ w ∧ arg.locIdP + arg.G.n < 2 ^ w ∧
      uOff + r + 1 < 2 ^ w ∧ uData + arg.G.n < 2 ^ w ∧
      tdPtrArr + r < 2 ^ w ∧ tdLenArr + r < 2 ^ w ∧
      resHdr + 3 < 2 ^ w ∧
      loopStart + totSp + markSp + arg.rem < 2 ^ w⌝ *
    Assn.list gPtr arg.G.encode *
    Assn.list xPtr arg.X *
    folioApexParamRO arg.p arg.X.length arg.d pp arg.phiDynAddr arg.phiBagAddr *
    folioApexGlobalRO arg.gd gp arg.inXP arg.xIdxP arg.oSG arg.nbSG arg.xEdgesP arg.compVP arg.locIdP *
    Assn.list compOffP (padList (arg.G.n + 1) (compOffList arg.gd.comps)) *
    Assn.free uOff (r + 1) *
    Assn.free uData arg.G.n *
    Assn.free tdPtrArr r *
    Assn.free tdLenArr r *
    Assn.free resHdr 3 *
    Assn.free loopStart (totSp + markSp + arg.rem) *
    $ ((totCt + markCt + 200 : ℕ) : ℤ)
  post := fun arg args ret =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (pp : ℕ) (gp : ℕ) (compOffP : ℕ)
      (uOff : ℕ) (uData : ℕ) (tdPtrArr : ℕ) (tdLenArr : ℕ) (loopStart : ℕ) (resHdr : ℕ)
      (found : ℕ) (ansPtr : ℕ) (M : MinorModel)
      (Us : List (List ℕ)) (Ds : List TreeDecomp) (tdPtrs : List ℕ),
    let r := arg.gd.comps.length
    let kDyn := folioApexWidth arg.p arg.X.length arg.d
    let c₀ := c_dyn (kDyn, arg.X.length + 1, (folioApexFormula arg.p arg.X.length arg.d).encode)
    let totSp := folioApexSuffixCompSpace arg.gd c₀ C_wt kDyn 0
    let markSp := folioApexMarkSpaceMax C_wt C_bq arg.G.size arg.X.length arg.p kDyn
    let out := 1 :: M.encode
    let uFn (j : ℕ) : List ℕ := Us.getD j []
    ⌜args = [gPtr, xPtr, arg.X.length, arg.p, pp, gp, compOffP, r, uOff, uData,
        tdPtrArr, tdLenArr, loopStart, resHdr] ∧
      (found = 0 ∨ found = 1) ∧
      (found = 1 →
        loopStart ≤ ansPtr ∧ ansPtr + out.length = ret ∧ ret ≤ loopStart + totSp + markSp ∧
        M.IsModel (apexGrid arg.p) arg.G ∧
        ∀ x < (apexGrid arg.p).n, Disjoint (M.branchSet x) (arg.X.toFinset : Set ℕ)) ∧
      (found = 0 →
        loopStart ≤ ret ∧ ret ≤ loopStart + totSp ∧
        tdPtrs.length = r ∧
        start uFn r ≤ arg.G.n ∧
        TdBlocksOk loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) ret ∧
        FolioApexCompCollected arg.G arg.X arg.gd C_wt arg.p arg.d r Us Ds)⌝ *
    Assn.list gPtr arg.G.encode *
    Assn.list xPtr arg.X *
    folioApexParamRO arg.p arg.X.length arg.d pp arg.phiDynAddr arg.phiBagAddr *
    folioApexGlobalRO arg.gd gp arg.inXP arg.xIdxP arg.oSG arg.nbSG arg.xEdgesP arg.compVP arg.locIdP *
    Assn.list compOffP (padList (arg.G.n + 1) (compOffList arg.gd.comps)) *
    (if found = 1 then
        Assn.block uOff (r + 1) * Assn.block uData arg.G.n *
        Assn.block tdPtrArr r * Assn.block tdLenArr r *
        (resHdr ↦ 1) * (resHdr + 1 ↦ ansPtr) * (resHdr + 2 ↦ out.length) *
        Assn.block loopStart (ansPtr - loopStart) *
        Assn.list ansPtr out *
        Assn.free ret arg.rem
    else
        Assn.adj uOff uData r uFn *
        Assn.block (uData + start uFn r) (arg.G.n - start uFn r) *
        Assn.list tdPtrArr tdPtrs *
        Assn.list tdLenArr (Ds.map fun D => D.encode.length) *
        (resHdr ↦ 0) * (resHdr + 1 ↦ 0) * (resHdr + 2 ↦ 0) *
        tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) ret *
        Assn.free ret (markSp + arg.rem))

private lemma list_set_pad_gen_m {α : Type*} (xs : List α) (k : ℕ) (z v : α) (hk : 0 < k) :
    (xs ++ List.replicate k z).set xs.length v = (xs ++ [v]) ++ List.replicate (k - 1) z := by
  rw [List.set_append, ite_eq_right (lt_irrefl _), Nat.sub_self,
    show k = (k - 1) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero, List.append_assoc]
  rfl

private lemma offsets_snoc_m (Us : List (List ℕ)) (U : List ℕ) :
    offsets (Us.length + 1) (fun j => (Us ++ [U]).getD j []) =
    offsets Us.length (fun j => Us.getD j []) ++ [start (fun j => Us.getD j []) Us.length + U.length] := by
  have hpref : offsets Us.length (fun j => (Us ++ [U]).getD j []) =
      offsets Us.length (fun j => Us.getD j []) := by
    unfold offsets
    refine List.map_congr_left fun k hk => ?_
    have hk' : k ≤ Us.length := by simp at hk; wr_omega
    have hgen : ∀ m ≤ Us.length, start (fun j => (Us ++ [U]).getD j []) m =
        start (fun j => Us.getD j []) m := by
      intro m; induction m with
      | zero => intro _; simp [start]
      | succ m ih =>
        intro hm; rw [start_succ, start_succ, ih (by wr_omega), List.getD_append _ _ _ _ (by wr_omega)]
    exact hgen k hk'
  have hlast : start (fun j => (Us ++ [U]).getD j []) (Us.length + 1) =
      start (fun j => Us.getD j []) Us.length + U.length := by
    rw [start_succ]
    have h1 : start (fun j => (Us ++ [U]).getD j []) Us.length = start (fun j => Us.getD j []) Us.length := by
      have := congrArg (fun l => l.getD Us.length 0) hpref
      rwa [offsets_getD _ le_rfl, offsets_getD _ le_rfl] at this
    rw [h1, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  unfold offsets at hpref ⊢
  rw [List.range_succ, List.map_append, List.map_singleton, hpref, hlast]

private lemma targets_snoc_m (Us : List (List ℕ)) (U : List ℕ) :
    targets (Us.length + 1) (fun j => (Us ++ [U]).getD j []) =
    targets Us.length (fun j => Us.getD j []) ++ U := by
  rw [targets_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  congr 1
  have hgen : ∀ m ≤ Us.length, targets m (fun j => (Us ++ [U]).getD j []) =
      targets m (fun j => Us.getD j []) := by
    intro m; induction m with
    | zero => intro _; simp [targets]
    | succ m ih =>
      intro hm; rw [targets_succ, targets_succ, ih (by wr_omega), List.getD_append _ _ _ _ (by wr_omega)]
  exact hgen Us.length le_rfl

/-- Combined loop-body memory assertion for `folioApexCompLoop` (parameterized by every loop ghost).
-/
private noncomputable def folioApexLoopStateAssn {G : Graph} {X : List ℕ} (gd : FolioApexGlobalData G X)
    (c₀ : ℕ) (C_wt : ℕ → ℕ) (kDyn markSp rem uOff uData tdPtrArr tdLenArr loopStart : ℕ)
    (found i ansPtr curHp uCur : ℕ)
    (Us : List (List ℕ)) (Ds : List TreeDecomp) (tdPtrs : List ℕ) (M : MinorModel) : Assn :=
  let r := gd.comps.length
  if found = 0 then
    Assn.list uOff (offsets i (fun j => Us.getD j []) ++ List.replicate (r - i) 0) *
    Assn.list uData (targets i (fun j => Us.getD j [])) *
    Assn.free (uData + uCur) (G.n - uCur) *
    Assn.list tdPtrArr (tdPtrs ++ List.replicate (r - i) 0) *
    Assn.list tdLenArr ((Ds.map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - i) 0) *
    tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) curHp *
    Assn.free curHp (folioApexSuffixCompSpace gd c₀ C_wt kDyn i + markSp + rem)
  else
    Assn.block uOff (r + 1) * Assn.block uData G.n *
    Assn.block tdPtrArr r * Assn.block tdLenArr r *
    Assn.block loopStart (ansPtr - loopStart) *
    Assn.list ansPtr (1 :: M.encode) *
    Assn.free curHp rem

set_option maxHeartbeats 1500000 in
theorem folioApexCompLoop_meets {w : ℕ} {c_dyn : ℕ × ℕ × List ℕ → ℕ}
    {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {prog : Program} {f pRunOne : ℕ}
    (hp : prog.procs[f]? = some (folioApexCompLoop pRunOne))
    (hRunOne : Meets w prog pRunOne (folioApexRunOneCompSpec w c_dyn C_wt C_bq)) :
    Meets w prog f (folioApexCompLoopSpec w c_dyn C_wt C_bq) := by
  sep_enter arg with hp2 h10 h2m hGn h3p hkbq hgF hxF hppF hphiDF hphiBF hgpF
    hoSF hnbSF hinXF hxiXF hxeXF hcoF hcvXF hlocXF huOffF huDataF htdPF htdLF hresF hloopF
  wr_set G := arg.G
  wr_set X := arg.X
  wr_set gd := arg.gd
  wr_set phiDynAddr := arg.phiDynAddr
  wr_set phiBagAddr := arg.phiBagAddr
  wr_set inXP := arg.inXP
  wr_set xIdxP := arg.xIdxP
  wr_set oSG := arg.oSG
  wr_set nbSG := arg.nbSG
  wr_set xEdgesP := arg.xEdgesP
  wr_set compVP := arg.compVP
  wr_set locIdP := arg.locIdP
  wr_set r := gd.comps.length
  wr_set kDyn := folioApexWidth arg.p X.length arg.d
  wr_set c₀ := c_dyn (kDyn, X.length + 1, (folioApexFormula arg.p X.length arg.d).encode)
  wr_set totSp := folioApexSuffixCompSpace gd c₀ C_wt kDyn 0
  wr_set totCt := folioApexSuffixCompCost gd c₀ C_wt kDyn 0
  wr_set markSp := folioApexMarkSpaceMax C_wt C_bq G.size X.length arg.p kDyn
  wr_set markCt := folioApexMarkCostMax C_wt C_bq G.size X.length arg.p kDyn
  have hr_le_Gn : r ≤ G.n := gd.hComps_r
  have hco_pad_len : (padList (G.n + 1) (compOffList gd.comps)).length = G.n + 1 :=
    length_padList (by rw [compOffList_length]; wr_omega)
  have hco_get : ∀ k ≤ r,
      (padList (G.n + 1) (compOffList gd.comps)).getD k 0 = start (fun j => gd.comps.getD j []) k := by
    intro k hk
    unfold padList
    rw [List.getD_append _ _ _ _ (by rw [compOffList_length]; wr_omega)]
    exact compOffList_getD hk
  -- Initialize `uOff[0] := 0`:
  sep_step -- mem[uOff] := 0
  have huOff0 : Assn.list uOff ((List.replicate (r + 1) 0).set 0 0) =
      Assn.list uOff (offsets 0 (fun j => ([] : List (List ℕ)).getD j []) ++ List.replicate r 0) := by
    simp [offsets, start, List.replicate_succ]
  rw [huOff0]
  sep_step; sep_step; sep_step; sep_step; sep_step -- uCur, found, ansPtr, ansLen, i
  have hinit_atom :
      Assn.list uOff (offsets 0 (fun j => ([] : List (List ℕ)).getD j []) ++ List.replicate r 0) *
      Assn.free uData G.n * Assn.free tdPtrArr r * Assn.free tdLenArr r *
      Assn.free loopStart (totSp + markSp + arg.rem) =
      folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
        0 0 0 loopStart 0 [] [] [] ⟨[], []⟩ := by
    simp only [folioApexLoopStateAssn, ↓reduceIte, targets, List.range_zero, List.flatMap_nil, Assn.list_nil,
      Assn.free, List.nil_append, List.zip_nil_left, tdBlocksAssn, Nat.sub_self, Assn.block_zero,
      List.map_nil, Nat.add_zero, Nat.sub_zero, mul_one]
    rfl
  sep_apply hinit_atom
  have hcol0 : FolioApexCompCollected G X gd C_wt arg.p arg.d 0 [] [] :=
    ⟨rfl, rfl, Nat.zero_le _, fun _ h => by wr_omega, fun _ h => by wr_omega, fun _ h => by wr_omega,
     fun _ h => by wr_omega, fun _ h => by wr_omega, fun _ h => by wr_omega, fun _ h => by wr_omega,
     fun _ h => by wr_omega, fun _ h => by wr_omega⟩
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List TreeDecomp × List ℕ × MinorModel ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (i, found, ansPtr, ansLen, curHp, uCur0, Us, Ds, tdPtrs, M0,
      ciStart_t, ciEnd_t, ciLen_t, nextHp_t, hitY_t, uLen_t, tdOut_t, tdLen_t) := st
    (⟨[gPtr, xPtr, X.length, arg.p, pp, gp, compOffP, r, uOff, uData, tdPtrArr, tdLenArr,
       curHp, resHdr, uCur0, found, ansPtr, ansLen, i,
       ciStart_t, ciEnd_t, ciLen_t, nextHp_t, hitY_t, uLen_t, tdOut_t, tdLen_t],
      i ≤ r ∧ (found = 0 ∨ found = 1) ∧
      (found = 0 →
        ansPtr = 0 ∧ ansLen = 0 ∧
        tdPtrs.length = i ∧
        uCur0 = start (fun j => Us.getD j []) i ∧
        uCur0 ≤ G.n ∧
        loopStart ≤ curHp ∧
        curHp + folioApexSuffixCompSpace gd c₀ C_wt kDyn i ≤ loopStart + totSp ∧
        TdBlocksOk loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) curHp ∧
        FolioApexCompCollected G X gd C_wt arg.p arg.d i Us Ds) ∧
      (found = 1 →
        i = r ∧
        loopStart ≤ ansPtr ∧
        ansPtr + (1 :: M0.encode).length = curHp ∧
        ansLen = (1 :: M0.encode).length ∧
        curHp ≤ loopStart + totSp + markSp ∧
        M0.IsModel (apexGrid arg.p) G ∧
        ∀ x < (apexGrid arg.p).n, Disjoint (M0.branchSet x) (X.toFinset : Set ℕ)),
      if found = 0 then
        ((folioApexSuffixCompCost gd c₀ C_wt kDyn i + markCt + 120 : ℕ) : ℤ)
      else (80 : ℤ),
      [Assn.list gPtr G.encode,
       Assn.list xPtr X,
       folioApexParamRO arg.p X.length arg.d pp phiDynAddr phiBagAddr,
       folioApexGlobalRO gd gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP,
       Assn.list compOffP (padList (G.n + 1) (compOffList gd.comps)),
       Assn.free resHdr 3,
       folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
         found i ansPtr curHp uCur0 Us Ds tdPtrs M0]⟩ : SInv))
    (fun st => r - st.1)
    from (0, 0, 0, 0, loopStart, 0, [], [], [], ⟨[], []⟩, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨i, found, ansPtr, ansLen, curHp, uCur0, Us, Ds, tdPtrs, M0,
      ciStart_t, ciEnd_t, ciLen_t, nextHp_t, hitY_t, uLen_t, tdOut_t, tdLen_t⟩
  · -- Loop body (`i < r`, so `found = 0`!):
    have hfound0 : found = 0 := by
      rcases hinv_1 with h0 | h1; exact h0
      have := (hinv_3 h1).1; wr_omega
    obtain ⟨hans0, hansL0, htdpL, huCur_eq, huCur_le, hlp_le, hsp_le, htdOk, hcol⟩ := hinv_2 hfound0
    sep_apply (show folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
          found i ansPtr curHp uCur0 Us Ds tdPtrs M0 =
        Assn.list uOff (offsets i (fun j => Us.getD j []) ++ List.replicate (r - i) 0) *
        Assn.list uData (targets i (fun j => Us.getD j [])) *
        Assn.free (uData + uCur0) (G.n - uCur0) *
        Assn.list tdPtrArr (tdPtrs ++ List.replicate (r - i) 0) *
        Assn.list tdLenArr ((Ds.map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - i) 0) *
        tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) curHp *
        Assn.free curHp (folioApexSuffixCompSpace gd c₀ C_wt kDyn i + markSp + arg.rem) by
      unfold folioApexLoopStateAssn; rw [ite_eq_left hfound0])
    wr_set C := gd.comps.getD i []
    wr_set ciStart := start (fun j => gd.comps.getD j []) i
    have hco0 : (padList (G.n + 1) (compOffList gd.comps))[i]'(by wr_omega) = ciStart := by
      rw [← List.getD_eq_getElem _ 0, hco_get i (by wr_omega)]
    have hco1 : (padList (G.n + 1) (compOffList gd.comps))[i + 1]'(by wr_omega) = ciStart + C.length := by
      rw [← List.getD_eq_getElem _ 0, hco_get (i + 1) (by wr_omega), start_succ]
    sep_step; sep_step -- ciStart, ciEnd
    rw [hco0] at hciStart_1; rw [hco1] at hciEnd; subst hciStart_1 hciEnd
    sep_step -- ciLen := ciEnd - ciStart
    rw [Nat.add_sub_cancel_left] at hciLen; subst hciLen
    have hci_end_le : ciStart + C.length ≤ G.n := by
      have h1 := gd.sum_comp_len_le
      have h2 : start (fun j => gd.comps.getD j []) (i + 1) ≤ start (fun j => gd.comps.getD j []) r :=
        start_mono _ (by wr_omega)
      rw [compVertsList_eq_targets, length_targets] at h1
      rw [start_succ] at h2
      dsimp only [G, r, C, ciStart] at h1 h2 ⊢; wr_omega
    have huCur_le_ci : uCur0 ≤ ciStart := huCur_eq ▸ folioApexCompCollected_uCur_le hcol
    have hGn_split : G.n - uCur0 = C.length + (G.n - uCur0 - C.length) := by wr_omega
    rw [hGn_split]
    -- Split `folioApexSuffixCompSpace ... i` into `finSp_i + folioApexSuffixCompSpace ... (i + 1)`:
    wr_set degSum := compDegSum gd.G_simp C
    wr_set finSp := folioApexCompFinSpace c₀ C_wt X.length kDyn gd.xEdges.length C.length degSum
    wr_set finCt := folioApexCompFinCost c₀ C_wt X.length kDyn gd.xEdges.length C.length degSum
    have hsp_step := folioApexSuffixCompSpace_step gd c₀ C_wt kDyn i hcond
    have hct_step := folioApexSuffixCompCost_step gd c₀ C_wt kDyn i hcond
    rw [show folioApexSuffixCompSpace gd c₀ C_wt kDyn i + markSp + arg.rem =
        finSp + markSp + (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem) by
      dsimp only [finSp, X, C, degSum]; rw [hsp_step]; wr_omega]
    -- Call `folioApexRunOneComp`:
    have huData_fit : uData + uCur0 + (gd.comps.getD i []).length + (G.n - uCur0 - C.length) < 2 ^ w := by
      dsimp only [C] at *; wr_omega
    have hcurHp_fit : curHp +
        folioApexCompFinSpace (c_dyn (folioApexWidth arg.p X.length arg.d, X.length + 1,
          (folioApexFormula arg.p X.length arg.d).encode)) C_wt X.length
          (folioApexWidth arg.p X.length arg.d) gd.xEdges.length (gd.comps.getD i []).length
          (compDegSum gd.G_simp (gd.comps.getD i [])) +
        folioApexMarkSpaceMax C_wt C_bq G.size X.length arg.p (folioApexWidth arg.p X.length arg.d) +
        (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem) < 2 ^ w := by
      dsimp only [c₀, kDyn, markSp, X] at hsp_le hsp_step hloopF ⊢; wr_omega
    sep_step from ⟨G, X, gd, arg.p, arg.d, i, hcond, phiDynAddr, phiBagAddr,
      inXP, xIdxP, oSG, nbSG, xEdgesP, compVP, locIdP,
      G.n - uCur0 - C.length,
      folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem⟩
    -- Branch on `hitY`:
    have hhit_cases : hitY = 0 ∨ hitY = 1 := by assumption
    have hhit1_imp : hitY = 1 →
        curHp + 4 ≤ outPtr ∧ outPtr + (1 :: M.encode).length = nextHp ∧
        nextHp ≤ curHp + finSp + markSp ∧
        M.IsModel (apexGrid arg.p) G ∧
        ∀ x < (apexGrid arg.p).n, Disjoint (M.branchSet x) (X.toFinset : Set ℕ) := by assumption
    have hhit0_imp : hitY = 0 →
        curHp + 4 ≤ tdOut ∧ tdOut + D_i.encode.length = nextHp ∧ nextHp ≤ curHp + finSp ∧
        U_i.length ≤ C.length ∧
        D_i.encode.length ≤ C_wt kDyn * (X.length + C.length + (gd.xEdges.length + degSum) + 1) ∧
        U_i ≠ [] ∧ U_i.Nodup ∧ (∀ v ∈ U_i, v ∈ C) ∧
        D_i.IsInducedTreeDecomp G U_i.toFinset ∧
        D_i.WidthAtMost (3 * kDyn + 2) ∧
        (∀ e ∈ D_i.treeEdges, e.1 < D_i.k ∧ e.2 < D_i.k) ∧
        folioOn G (X.toFinset ∪ U_i.toFinset) X.toFinset arg.d =
          folioOn G (X.toFinset ∪ C.toFinset) X.toFinset arg.d := by assumption
    rcases hhit_cases with rfl | rfl
    · -- `hitY = 0`: unpack `else` branch of `folioApexRunOneCompSpec.post`:
      obtain ⟨htd_ge, htd_end, htd_le, hUi_len, hDi_enc, hUi_ne, hUi_nd, hUi_sub,
        hDi_ind, hDi_wid, hDi_te, hDi_fol⟩ := hhit0_imp rfl
      have hite_fin : (if (0 : ℕ) = 1 then
          Assn.free (uData + uCur0) (C.length + (G.n - uCur0 - C.length)) *
          (curHp ↦ 1) * (curHp + 1 ↦ outPtr) * (curHp + 2 ↦ (1 :: M.encode).length) * (curHp + 3 ↦ 0) *
          Assn.block (curHp + 4) (outPtr - (curHp + 4)) *
          Assn.list outPtr (1 :: M.encode) *
          Assn.free nextHp (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem)
        else
          Assn.list (uData + uCur0) U_i *
          Assn.free (uData + uCur0 + U_i.length) (C.length - U_i.length + (G.n - uCur0 - C.length)) *
          (curHp ↦ 0) * (curHp + 1 ↦ U_i.length) * (curHp + 2 ↦ tdOut) * (curHp + 3 ↦ D_i.encode.length) *
          Assn.block (curHp + 4) (tdOut - (curHp + 4)) *
          Assn.list tdOut D_i.encode *
          Assn.free nextHp (markSp + (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem)) *
          $ (markCt : ℤ)) =
          Assn.list (uData + uCur0) U_i *
          Assn.free (uData + uCur0 + U_i.length) (C.length - U_i.length + (G.n - uCur0 - C.length)) *
          (curHp ↦ 0) * (curHp + 1 ↦ U_i.length) * (curHp + 2 ↦ tdOut) * (curHp + 3 ↦ D_i.encode.length) *
          Assn.block (curHp + 4) (tdOut - (curHp + 4)) *
          Assn.list tdOut D_i.encode *
          Assn.free nextHp (markSp + (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem)) *
          $ (markCt : ℤ) := ite_eq_right (by decide)
      sep_apply hite_fin
      sep_step -- hitY := mem[curHp]
      sep_step -- if hitY == 1 (true branch pruned)
      sep_step; sep_step; sep_step -- uLen, tdOut, tdLen
      sep_step -- uCur := uCur + uLen
      subst huCur htdLen
      have huOff_len : (offsets i (fun j => Us.getD j []) ++ List.replicate (r - i) 0).length = r + 1 := by
        simp [length_offsets]; wr_omega
      have htdp_len : (tdPtrs ++ List.replicate (r - i) 0).length = r := by simp [htdpL]; wr_omega
      have htdl_len : ((Ds.map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - i) 0).length = r := by
        simp [hcol.lenD]; wr_omega
      sep_step; sep_step; sep_step -- store uOff[i+1], tdPtrArr[i], tdLenArr[i]
      sep_step -- curHp := nextHp
      -- Advance all arrays and `tdBlocksAssn` BEFORE final `i := i + 1`!
      have huOff_set : (offsets i (fun j => Us.getD j []) ++ List.replicate (r - i) 0).set (i + 1)
          (uCur0 + U_i.length) =
          offsets (i + 1) (fun j => (Us ++ [U_i]).getD j []) ++ List.replicate (r - (i + 1)) 0 := by
        have hl : (offsets i (fun j => Us.getD j [])).length = i + 1 := length_offsets ..
        conv_lhs => rw [← hl, list_set_pad_gen_m _ (r - i) 0 (uCur0 + U_i.length) (by wr_omega)]
        rw [show r - i - 1 = r - (i + 1) by wr_omega, huCur_eq]
        congr 1; rw [← hcol.lenU]; exact (offsets_snoc_m Us U_i).symm
      have htdp_set : (tdPtrs ++ List.replicate (r - i) 0).set i tdOut =
          (tdPtrs ++ [tdOut]) ++ List.replicate (r - (i + 1)) 0 := by
        have h1 : (tdPtrs ++ List.replicate (r - i) 0).set i tdOut =
            (tdPtrs ++ List.replicate (r - i) 0).set tdPtrs.length tdOut := by rw [htdpL]
        rw [h1, list_set_pad_gen_m tdPtrs (r - i) 0 tdOut (by wr_omega),
          show r - i - 1 = r - (i + 1) by wr_omega]
      have htdl_set : ((Ds.map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - i) 0).set i D_i.encode.length =
          ((Ds ++ [D_i]).map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - (i + 1)) 0 := by
        have hl : (Ds.map fun (D : TreeDecomp) => D.encode.length).length = i := by simp [hcol.lenD]
        have h1 : ((Ds.map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - i) 0).set i D_i.encode.length =
            ((Ds.map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - i) 0).set
              (Ds.map fun (D : TreeDecomp) => D.encode.length).length D_i.encode.length := by rw [hl]
        rw [h1, list_set_pad_gen_m (Ds.map fun (D : TreeDecomp) => D.encode.length) (r - i) 0 D_i.encode.length (by wr_omega),
          show r - i - 1 = r - (i + 1) by wr_omega]
        simp [List.map_append]
      have huData_comb :
          Assn.list uData (targets i (fun j => Us.getD j [])) *
          Assn.list (uData + uCur0) U_i =
          Assn.list uData (targets (i + 1) (fun j => (Us ++ [U_i]).getD j [])) := by
        rw [huCur_eq, ← length_targets, ← Assn.list_append]
        congr 1; rw [← hcol.lenU]; exact (targets_snoc_m Us U_i).symm
      have hhdr4 : (curHp ↦ 0) * (curHp + 1 ↦ U_i.length) * (curHp + 2 ↦ tdOut) *
          (curHp + 3 ↦ D_i.encode.length) * Assn.block (curHp + 4) (tdOut - (curHp + 4)) ≤
          Assn.block curHp (tdOut - curHp) := by
        have h4 : (curHp ↦ 0) * (curHp + 1 ↦ U_i.length) * (curHp + 2 ↦ tdOut) *
            (curHp + 3 ↦ D_i.encode.length) ≤ Assn.block curHp 4 := by
          have hL : Assn.list curHp [0, U_i.length, tdOut, D_i.encode.length] =
              (curHp ↦ 0) * (curHp + 1 ↦ U_i.length) * (curHp + 2 ↦ tdOut) *
              (curHp + 3 ↦ D_i.encode.length) := by
            simp [Assn.list, mul_assoc]
          rw [← hL]; exact Assn.list_le_block rfl
        refine (Assn.mul_le_mul_of_le h4 le_rfl).trans (le_of_eq ?_)
        rw [← Assn.block_add]; congr 1; wr_omega
      have hzip_snoc :
          List.zip (tdPtrs ++ [tdOut]) ((Ds ++ [D_i]).map TreeDecomp.encode) =
          List.zip tdPtrs (Ds.map TreeDecomp.encode) ++ [(tdOut, D_i.encode)] := by
        rw [List.map_append, List.map_singleton, List.zip_append (by simp [htdpL, hcol.lenD])]
        rfl
      have htd_adv :
          tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) curHp *
          Assn.block curHp (tdOut - curHp) * Assn.list tdOut D_i.encode =
          tdBlocksAssn loopStart (List.zip (tdPtrs ++ [tdOut]) ((Ds ++ [D_i]).map TreeDecomp.encode)) nextHp := by
        have h1 := tdBlocksAssn_snoc htdOk (by wr_omega : curHp ≤ tdOut) (by wr_omega : tdOut + D_i.encode.length ≤ nextHp)
        rw [show nextHp - (tdOut + D_i.encode.length) = 0 by wr_omega, Assn.block_zero, mul_one,
          ← hzip_snoc] at h1
        exact h1
      have hcol_next : FolioApexCompCollected G X gd C_wt arg.p arg.d (i + 1) (Us ++ [U_i]) (Ds ++ [D_i]) := by
        refine ⟨by simp [hcol.lenU], by simp [hcol.lenD], by wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · simp only [List.getElem_append_left (by rw [hcol.lenU]; exact hlt),
              List.getElem_append_left (by rw [hcol.lenD]; exact hlt)]
            first | exact hcol.u_len j hlt | exact hcol.u_ne j hlt | exact hcol.u_nd j hlt
                  | exact hcol.u_sub j hlt | exact hcol.d_ind j hlt | exact hcol.d_wid j hlt
                  | exact hcol.d_te j hlt | exact hcol.d_fol j hlt | exact hcol.d_enc j hlt
          · simp only [List.getElem_append_right (by rw [hcol.lenU]),
              List.getElem_append_right (by rw [hcol.lenD]),
              show j - Us.length = 0 by rw [hcol.lenU]; wr_omega,
              show j - Ds.length = 0 by rw [hcol.lenD]; wr_omega]
            first | assumption | exact hUi_len | exact hUi_ne | exact hUi_nd | exact hUi_sub
                  | exact hDi_ind | exact hDi_wid | exact hDi_te | exact hDi_fol | exact hDi_enc
      rw [huOff_set, htdp_set, htdl_set,
        show uData + uCur0 + U_i.length = uData + (uCur0 + U_i.length) by wr_omega,
        show C.length - U_i.length + (G.n - uCur0 - C.length) = G.n - (uCur0 + U_i.length) by wr_omega,
        show markSp + (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem) =
          folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + markSp + arg.rem by wr_omega]
      sep_apply huData_comb
      sep_apply hhdr4
      sep_apply htd_adv
      sep_apply (show Assn.list uOff (offsets (i + 1) (fun j => (Us ++ [U_i]).getD j []) ++ List.replicate (r - (i + 1)) 0) *
          Assn.list uData (targets (i + 1) (fun j => (Us ++ [U_i]).getD j [])) *
          Assn.free (uData + (uCur0 + U_i.length)) (G.n - (uCur0 + U_i.length)) *
          Assn.list tdPtrArr ((tdPtrs ++ [tdOut]) ++ List.replicate (r - (i + 1)) 0) *
          Assn.list tdLenArr (((Ds ++ [D_i]).map fun (D : TreeDecomp) => D.encode.length) ++ List.replicate (r - (i + 1)) 0) *
          tdBlocksAssn loopStart (List.zip (tdPtrs ++ [tdOut]) ((Ds ++ [D_i]).map TreeDecomp.encode)) nextHp *
          Assn.free nextHp (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + markSp + arg.rem) =
          folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
            found (i + 1) ansPtr nextHp (uCur0 + U_i.length) (Us ++ [U_i]) (Ds ++ [D_i]) (tdPtrs ++ [tdOut]) M0 by
        unfold folioApexLoopStateAssn; rw [ite_eq_left hfound0])
      have huCur_next : uCur0 + U_i.length = start (fun j => (Us ++ [U_i]).getD j []) (i + 1) := by
        rw [← length_targets, ← hcol.lenU, targets_snoc_m, List.length_append, length_targets, hcol.lenU, huCur_eq]
      have hsp_next : nextHp + folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) ≤ loopStart + totSp := by
        dsimp only [finSp, X, C, degSum] at htd_le; wr_omega
      sep_step -- i := i + 1 (closes loop body directly!)
      all_goals
        try assumption
        try (rw [ite_eq_left hfound0, hct_step]; dsimp only [finCt, c₀, kDyn, markCt, X, C, degSum] at hct_step ⊢; wr_omega)
        try (intro _; exact ⟨hans0, hansL0, by simp [htdpL], huCur_next,
          by wr_omega, by wr_omega, hsp_next,
          by rw [hzip_snoc]; exact tdBlocksOk_snoc htdOk (by wr_omega) (by wr_omega), hcol_next⟩)
        try (intro h1; wr_omega)
        try wr_omega
    · -- `hitY = 1`: fold everything into `folioApexLoopStateAssn ... 1 ...` and set
      -- `found := 1, i := r`!
      obtain ⟨hout_ge, hout_end, hout_le, hMod, hDisj⟩ := hhit1_imp rfl
      have hite_hit : (if (1 : ℕ) = 1 then
          Assn.free (uData + uCur0) (C.length + (G.n - uCur0 - C.length)) *
          (curHp ↦ 1) * (curHp + 1 ↦ outPtr) * (curHp + 2 ↦ (1 :: M.encode).length) * (curHp + 3 ↦ 0) *
          Assn.block (curHp + 4) (outPtr - (curHp + 4)) *
          Assn.list outPtr (1 :: M.encode) *
          Assn.free nextHp (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem)
        else
          Assn.list (uData + uCur0) U_i *
          Assn.free (uData + uCur0 + U_i.length) (C.length - U_i.length + (G.n - uCur0 - C.length)) *
          (curHp ↦ 0) * (curHp + 1 ↦ U_i.length) * (curHp + 2 ↦ tdOut) * (curHp + 3 ↦ D_i.encode.length) *
          Assn.block (curHp + 4) (tdOut - (curHp + 4)) *
          Assn.list tdOut D_i.encode *
          Assn.free nextHp (markSp + (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem)) *
          $ (markCt : ℤ)) =
          Assn.free (uData + uCur0) (C.length + (G.n - uCur0 - C.length)) *
          (curHp ↦ 1) * (curHp + 1 ↦ outPtr) * (curHp + 2 ↦ (1 :: M.encode).length) * (curHp + 3 ↦ 0) *
          Assn.block (curHp + 4) (outPtr - (curHp + 4)) *
          Assn.list outPtr (1 :: M.encode) *
          Assn.free nextHp (folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem) := ite_eq_left rfl
      sep_apply hite_hit
      sep_step -- hitY := mem[curHp]
      sep_step -- if hitY == 1 (else branch pruned)
      sep_step; sep_step -- ansPtr, ansLen
      sep_step; sep_step -- curHp := nextHp, found := 1
      -- Fold arrays + `tdBlocksAssn` + `[curHp, outPtr)` into `folioApexLoopStateAssn` BEFORE
      -- `i := r`:
      sep_apply Assn.list_le_block (a := uOff) (n := r + 1) (by simp [length_offsets]; wr_omega)
      sep_apply Assn.list_le_block (a := uData) (n := uCur0) (by rw [length_targets, huCur_eq])
      sep_apply free_le_block_m (uData + uCur0) (C.length + (G.n - uCur0 - C.length))
      have huD_blk : Assn.block uData uCur0 *
          Assn.block (uData + uCur0) (C.length + (G.n - uCur0 - C.length)) =
          Assn.block uData G.n := by rw [← Assn.block_add]; congr 1; wr_omega
      sep_apply huD_blk
      sep_apply Assn.list_le_block (a := tdPtrArr) (n := r) (by simp [htdpL]; wr_omega)
      sep_apply Assn.list_le_block (a := tdLenArr) (n := r) (by simp [hcol.lenD]; wr_omega)
      sep_apply tdBlocksAssn_le_block htdOk
      have hhdr4 : (curHp ↦ 1) * (curHp + 1 ↦ outPtr) * (curHp + 2 ↦ (1 :: M.encode).length) *
          (curHp + 3 ↦ 0) * Assn.block (curHp + 4) (outPtr - (curHp + 4)) ≤
          Assn.block curHp (outPtr - curHp) := by
        have h4 : (curHp ↦ 1) * (curHp + 1 ↦ outPtr) * (curHp + 2 ↦ (1 :: M.encode).length) *
            (curHp + 3 ↦ 0) ≤ Assn.block curHp 4 := by
          have hL : Assn.list curHp [1, outPtr, (1 :: M.encode).length, 0] =
              (curHp ↦ 1) * (curHp + 1 ↦ outPtr) * (curHp + 2 ↦ (1 :: M.encode).length) *
              (curHp + 3 ↦ 0) := by
            simp [Assn.list, mul_assoc]
          rw [← hL]; exact Assn.list_le_block rfl
        refine (Assn.mul_le_mul_of_le h4 le_rfl).trans (le_of_eq ?_)
        rw [← Assn.block_add]; congr 1; wr_omega
      sep_apply hhdr4
      sep_apply block_merge_m hlp_le (by wr_omega : curHp ≤ outPtr)
      rw [show folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) + arg.rem =
          arg.rem + folioApexSuffixCompSpace gd c₀ C_wt kDyn (i + 1) by wr_omega]
      sep_apply Assn.free_add' nextHp arg.rem _
      sep_apply (show Assn.block uOff (r + 1) * Assn.block uData G.n *
          Assn.block tdPtrArr r * Assn.block tdLenArr r *
          Assn.block loopStart (outPtr - loopStart) *
          Assn.list outPtr (1 :: M.encode) *
          Assn.free nextHp arg.rem =
          folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
            1 r outPtr nextHp uCur0 Us Ds tdPtrs M by
        unfold folioApexLoopStateAssn; rw [ite_eq_right (by decide)])
      sep_step -- i := r (closes loop body directly!)
      all_goals
        try assumption
        try (intro h0; exact absurd h0 (by decide))
        try (intro _; exact ⟨rfl, by wr_omega, by wr_omega, by wr_omega, by dsimp only [finSp, X, C, degSum] at hout_le; wr_omega, hMod, hDisj⟩)
        try (rw [ite_eq_left hfound0, hct_step]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; dsimp only [finCt, c₀, kDyn, markCt, X, C, degSum] at hct_step ⊢; wr_omega)
        try wr_omega
  · -- Loop exited (`i = r`): write `resHdr` and return `curHp`!
    have hi_eq : i = r := by wr_omega
    have h3sp : Assn.free resHdr 3 = (resHdr ↦ 0) * (resHdr + 1 ↦ 0) * (resHdr + 2 ↦ 0) := by
      simp [Assn.free, Assn.list, mul_assoc]
    sep_apply h3sp
    sep_step; sep_step; sep_step -- write resHdr[0..2]
    rcases hinv_1 with hf0 | hf1
    · -- Completion (`found = 0`):
      obtain ⟨hans0, hansL0, htdpL, huCur_eq, huCur_le, hlp_le, hsp_le, htdOk, hcol⟩ := hinv_2 hf0
      rw [hi_eq] at htdpL huCur_eq hsp_le hcol
      rw [folioApexSuffixCompSpace_nil, Nat.add_zero] at hsp_le
      sep_apply (show folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
            found i ansPtr curHp uCur0 Us Ds tdPtrs M0 =
          Assn.list uOff (offsets r (fun j => Us.getD j [])) *
          Assn.list uData (targets r (fun j => Us.getD j [])) *
          Assn.free (uData + uCur0) (G.n - uCur0) *
          Assn.list tdPtrArr tdPtrs *
          Assn.list tdLenArr (Ds.map fun (D : TreeDecomp) => D.encode.length) *
          tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) curHp *
          Assn.free curHp (markSp + arg.rem) by
        unfold folioApexLoopStateAssn; rw [ite_eq_left hf0, hi_eq]; dsimp only [r]
        simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
        rw [folioApexSuffixCompSpace_nil, Nat.zero_add])
      sep_apply adj_eq uOff uData r (fun j => Us.getD j [])
      sep_apply free_le_block_m (uData + uCur0) (G.n - uCur0)
      rw [huCur_eq, hf0, hans0, hansL0]
      sep_step -- return curHp
      sep_exists gPtr, xPtr, pp, gp, compOffP, uOff, uData, tdPtrArr, tdLenArr, loopStart, resHdr,
        0, 0, (⟨[], []⟩ : MinorModel), Us, Ds, tdPtrs
      all_goals
        try (intro h1; exact absurd h1 (by decide))
        try (intro _; exact ⟨hlp_le, hsp_le, htdpL, by rw [← huCur_eq]; exact huCur_le, htdOk, hcol⟩)
        try assumption
        try (dsimp only [r, G, X, markSp]; simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; sep_entail; try wr_omega)
        try wr_omega
    · -- Marker hit (`found = 1`):
      obtain ⟨_, hlp_le, hout_end, hansLen_eq, hsp_le, hMod, hDisj⟩ := hinv_3 hf1
      sep_apply (show folioApexLoopStateAssn gd c₀ C_wt kDyn markSp arg.rem uOff uData tdPtrArr tdLenArr loopStart
            found i ansPtr curHp uCur0 Us Ds tdPtrs M0 =
          Assn.block uOff (r + 1) * Assn.block uData G.n *
          Assn.block tdPtrArr r * Assn.block tdLenArr r *
          Assn.block loopStart (ansPtr - loopStart) *
          Assn.list ansPtr (1 :: M0.encode) *
          Assn.free curHp arg.rem by
        unfold folioApexLoopStateAssn; rw [ite_eq_right (by wr_omega)])
      rw [hansLen_eq, hf1]
      sep_step -- return curHp
      sep_exists gPtr, xPtr, pp, gp, compOffP, uOff, uData, tdPtrArr, tdLenArr, loopStart, resHdr,
        1, ansPtr, M0, ([] : List (List ℕ)), ([] : List TreeDecomp), ([] : List ℕ)
      all_goals
        try (intro h0; exact absurd h0 (by decide))
        try (intro _; exact ⟨hlp_le, hout_end, hsp_le, hMod, hDisj⟩)
        try assumption
        try (dsimp only [r, G, X, markSp]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; sep_entail; try wr_omega)
        try wr_omega
  · intro _
    exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, le_rfl, by dsimp only [totSp]; wr_omega, le_rfl, hcol0⟩

/-! ## Section 5: Contiguous packing of component tree decompositions (`folioApexPackTds`) -/

/-- Copy all `r` live component tree-decomposition encodings `tdPtrArr[i][0 .. tdLenArr[i] - 1]`
contiguously into `dEnc`, building the offset table `dOff[0 .. r]` and returning `dEnc + totalLen`. -/
wram_def folioApexPackTds (pCopy : ℕ) (tdPtrArr, tdLenArr, r, dOff, dEnc) {
  cur := 0
  mem[dOff] := 0
  for i in 0 .. r {
    src := mem[tdPtrArr + i]
    len := mem[tdLenArr + i]
    _e := pCopy(src, len, dEnc + cur)
    cur := cur + len
    mem[dOff + i + 1] := cur
  }
  return dEnc + cur
}

/-- Specification of `folioApexPackTds`. -/
def folioApexPackTdsSpec (w : ℕ) : Spec (List TreeDecomp × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ds, tdPtrs, loopStart, tdHi, rem) args =>
    ⨆ (tdPtrArr : ℕ) (tdLenArr : ℕ) (dOff : ℕ) (dEnc : ℕ),
    let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
    let tot := start dFn Ds.length
    ⌜args = [tdPtrArr, tdLenArr, Ds.length, dOff, dEnc] ∧
      10 < 2 ^ w ∧
      tdPtrs.length = Ds.length ∧
      TdBlocksOk loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) tdHi ∧
      tdHi < 2 ^ w ∧
      tdPtrArr + Ds.length < 2 ^ w ∧ tdLenArr + Ds.length < 2 ^ w ∧
      dOff + Ds.length + 1 < 2 ^ w ∧ dEnc + tot + rem < 2 ^ w⌝ *
    Assn.list tdPtrArr tdPtrs *
    Assn.list tdLenArr (Ds.map fun D => D.encode.length) *
    tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) tdHi *
    Assn.free dOff (Ds.length + 1) *
    Assn.free dEnc (tot + rem) *
    $ ((35 * tot + 105 * Ds.length + 50 : ℕ) : ℤ)
  post := fun (Ds, tdPtrs, loopStart, tdHi, rem) args ret =>
    ⨆ (tdPtrArr : ℕ) (tdLenArr : ℕ) (dOff : ℕ) (dEnc : ℕ),
    let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
    let tot := start dFn Ds.length
    ⌜args = [tdPtrArr, tdLenArr, Ds.length, dOff, dEnc] ∧ ret = dEnc + tot⌝ *
    Assn.list tdPtrArr tdPtrs *
    Assn.list tdLenArr (Ds.map fun D => D.encode.length) *
    tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) tdHi *
    Assn.adj dOff dEnc Ds.length dFn *
    Assn.free ret rem

theorem folioApexPackTds_meets {w : ℕ} {prog : Program} {f pCopy : ℕ}
    (hp : prog.procs[f]? = some (folioApexPackTds pCopy))
    (hCopy : Meets w prog pCopy (folioApexCopyWordsSpec w)) :
    Meets w prog f (folioApexPackTdsSpec w) := by
  sep_enter ⟨Ds, tdPtrs, loopStart, tdHi, rem⟩ with h10 hptL htdOk htdHi htdPF htdLF hdOffF hdEncF
  let dFn (i : ℕ) : List ℕ := (Ds.getD i ⟨[], []⟩).encode
  wr_set tot := start dFn Ds.length
  wr_set pairs := List.zip tdPtrs (Ds.map TreeDecomp.encode)
  have hpairsL : pairs.length = Ds.length := by simp [pairs, hptL]
  sep_step -- cur := 0
  sep_step -- mem[dOff] := 0
  have hdOff0 : Assn.list dOff ((List.replicate (Ds.length + 1) 0).set 0 0) =
      Assn.list dOff (offsets 0 dFn ++ List.replicate Ds.length 0) := by
    simp [offsets, start, List.replicate_succ]
  rw [hdOff0]
  have hdEnc0 : Assn.free dEnc (tot + rem) =
      Assn.list dEnc (targets 0 dFn) * Assn.free (dEnc + start dFn 0) (tot - start dFn 0 + rem) := by
    simp [targets, start]
  sep_apply hdEnc0
  sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
    ⟨[tdPtrArr, tdLenArr, Ds.length, dOff, dEnc, start dFn i, i, tmp.1, tmp.2.1, tmp.2.2],
     i ≤ Ds.length,
     35 * (tot - start dFn i) + 95 * (Ds.length - i) + 25,
     [Assn.list tdPtrArr tdPtrs,
      Assn.list tdLenArr (Ds.map fun D => D.encode.length),
      tdBlocksAssn loopStart pairs tdHi,
      Assn.list dOff (offsets i dFn ++ List.replicate (Ds.length - i) 0),
      Assn.list dEnc (targets i dFn),
      Assn.free (dEnc + start dFn i) (tot - start dFn i + rem)]⟩)
    with ⟨src_t, len_t, e_t⟩
  · have hsu := start_succ dFn i
    have hsn := start_mono dFn (show i + 1 ≤ Ds.length by wr_omega)
    have hlen_off : (offsets i dFn ++ List.replicate (Ds.length - i) 0).length = Ds.length + 1 := by
      simp [length_offsets]; wr_omega
    have hdl_len : (Ds.map fun D => D.encode.length).length = Ds.length := by simp
    sep_step -- src := mem[tdPtrArr + i]
    sep_step -- len := mem[tdLenArr + i]
    have hdl_eq : (Ds.map fun D => D.encode.length)[i]'(by wr_omega) = (dFn i).length := by
      simp [dFn, List.getElem?_eq_getElem hhi]
    rw [hdl_eq] at hlen; subst hlen
    -- Split `(tdPtrs[i], dFn i)` out of `tdBlocksAssn`:
    have hip : i < pairs.length := by wr_omega
    obtain ⟨hpr_hi, hQ⟩ := tdBlocksAssn_split_at hip htdOk
    have hpr_eq : pairs[i]'hip = (tdPtrs[i]'(by wr_omega), dFn i) := by
      simp [pairs, dFn, List.getElem?_eq_getElem hhi]
    rw [hpr_eq] at hpr_hi hQ
    sep_apply hQ
    rw [show tot - start dFn i + rem = (dFn i).length + (tot - start dFn (i + 1) + rem) by wr_omega]
    sep_apply Assn.free_add' (dEnc + start dFn i) (dFn i).length (tot - start dFn (i + 1) + rem)
    sep_step from (dFn i, dEnc + start dFn i) -- _e := pCopy(...)
    sep_apply hQ.symm
    have htarg_next : Assn.list dEnc (targets i dFn) * Assn.list (dEnc + start dFn i) (dFn i) =
        Assn.list dEnc (targets (i + 1) dFn) := by
      rw [targets_succ, Assn.list_append, length_targets]
    sep_apply htarg_next
    sep_step -- cur := cur + len
    sep_step -- mem[dOff + i + 1] := cur
    have hoff_next : (offsets i dFn ++ List.replicate (Ds.length - i) 0).set (i + 1) (start dFn i + (dFn i).length) =
        offsets (i + 1) dFn ++ List.replicate (Ds.length - (i + 1)) 0 := by
      have hl : (offsets i dFn).length = i + 1 := length_offsets ..
      conv_lhs => rw [← hl, list_set_pad_gen_m _ (Ds.length - i) 0 _ (by wr_omega)]
      rw [show Ds.length - i - 1 = Ds.length - (i + 1) by wr_omega]
      congr 1
      conv_rhs => unfold offsets; rw [List.range_succ, List.map_append, List.map_singleton, hsu]
      rfl
    subst hcur
    rw [hoff_next]
  · simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_apply adj_eq dOff dEnc Ds.length dFn
    sep_run

/-! ## Section 6: Top-level apex-or-folio entry procedure (`folioApexMainEntry`) -/

/-- Top-level deterministic Word-RAM procedure of **the apex-or-folio step of Lemma 14.1**:
given `[p, d, g, xPtr, a, hp]`, emits the runtime parameters and MSO₂ query formulas
(`folioApexEmitAllParams`), preprocesses `G` and partitions `G - X` into connected components
(`folioApexPrepGlobal`), runs the suffix-quotient sweep on all components (`folioApexCompLoop`), and
either returns the marker-hit `(apexGrid p)`-minor model off `X` immediately or packs and glues all
component tree decompositions into `(U, D)` (`folioApexPackTds` + `folioApexGlueAnswer`). -/
wram_def folioApexMainEntry (pEmitAll pPrepG pCompLoop pPackTds pGlue : ℕ)
    (p, d, g, xPtr, a, hp) {
  n := mem[g]
  pp := hp + 2
  gp := pEmitAll(p, a, d, pp)
  arrBase := pPrepG(g, xPtr, a, gp)
  compOffP := mem[gp + 6]
  r := mem[gp + 8]
  resHdr := arrBase
  uOff := resHdr + 3
  uData := uOff + r + 1
  tdPtrArr := uData + n
  tdLenArr := tdPtrArr + r
  dOff := tdLenArr + r
  loopStart := dOff + r + 1
  loopEnd := pCompLoop(g, xPtr, a, p, pp, gp, compOffP, r, uOff, uData, tdPtrArr, tdLenArr, loopStart, resHdr)
  found := mem[resHdr]
  if found == 1 {
    ansPtr := mem[resHdr + 1]
    ansLen := mem[resHdr + 2]
    mem[hp] := ansPtr
    mem[hp + 1] := ansLen
    return loopEnd
  } else {
    dEncEnd := pPackTds(tdPtrArr, tdLenArr, r, dOff, loopEnd)
    ePosP := dEncEnd
    out := ePosP + r
    endGlue := pGlue(xPtr, a, uOff, uData, dOff, loopEnd, r, ePosP, out)
    mem[hp] := out
    mem[hp + 1] := endGlue - out
    return endGlue
  }
}

/-- Standalone arithmetic bounds for `folioApexGlueOutLen` and `folioApexGlueCost`, factored out of
`folioApexMainEntry_meets` to keep `nlinarith` on a minimal context. -/
private lemma folioApexGlue_bounds_m (X : List ℕ) (Us : List (List ℕ)) (Ds : List TreeDecomp)
    (Gn N r compWtTot : ℕ)
    (hGn_le_N : Gn ≤ N) (hX_le_Gn : X.length ≤ Gn) (hr_le_Gn : r ≤ Gn)
    (hlenU : Us.length = r) (hlenD : Ds.length = r)
    (huStart : start (fun j => Us.getD j []) r ≤ Gn)
    (hEncSum : (Ds.map fun D => D.encode.length).sum ≤ compWtTot) :
    folioApexGlueOutLen X Us Ds ≤ (X.length + 2) * compWtTot + 6 * N + 10 ∧
    folioApexGlueCost X Us Ds ≤ (X.length + 2) * (100 * compWtTot + 500 * (N + X.length + 2)) := by
  obtain ⟨hBagB, hK_le, hE_le, hStartD⟩ := totalBagWords_le_comp_sum X Ds
  have hflU : Us.flatten.length ≤ Gn := by
    have h1 : targets Us.length (fun j => Us.getD j []) = Us.flatten := by
      have hgen : ∀ k ≤ Us.length, targets k (fun j => Us.getD j []) = (Us.take k).flatten := by
        intro k; induction k with
        | zero => intro _; simp [targets]
        | succ k ih =>
          intro hk
          rw [targets_succ, ih (by wr_omega), List.take_add_one,
            List.getElem?_eq_getElem (by wr_omega), Option.toList_some, List.flatten_append,
            List.flatten_singleton, List.getD_eq_getElem _ [] (by wr_omega)]
      simpa using hgen Us.length le_rfl
    have h2 : Us.flatten.length = start (fun j => Us.getD j []) Us.length := by
      rw [← length_targets, h1]
    rw [h2, hlenU]; exact huStart
  have hmulB : (X.length + 1) * (Ds.map fun D => D.encode.length).sum ≤ (X.length + 1) * compWtTot :=
    Nat.mul_le_mul_left (X.length + 1) hEncSum
  have hBag : totalBagWords X Ds ≤ (X.length + 1) * compWtTot + X.length + 2 := by wr_omega
  have hTE_len : (glueTreeDecomps X Ds).treeEdges.length = Ds.length + sumCompEVal Ds := by
    unfold glueTreeDecomps sumCompEVal
    dsimp only
    have hgen : ∀ k ≤ Ds.length,
        ((List.range k).flatMap fun i =>
          let off := compBagOffset Ds i
          (0, off) :: ((Ds.getD i ⟨[], []⟩).treeEdges.map fun e => (e.1 + off, e.2 + off))).length =
        k + ((Ds.take k).map fun D => D.treeEdges.length).sum := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          List.length_cons, List.length_map, ih (by wr_omega),
          List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.getD_eq_getElem _ _ (by wr_omega)]
        wr_omega
    simpa using hgen Ds.length le_rfl
  have hOut : folioApexGlueOutLen X Us Ds ≤ (X.length + 2) * compWtTot + 6 * N + 10 := by
    unfold folioApexGlueOutLen TreeDecomp.encode
    have h1 : (0 :: encList (glueU X Us) ++
        (encLists (glueTreeDecomps X Ds).bags ++ encPairs (glueTreeDecomps X Ds).treeEdges)).length =
        1 + (encList (glueU X Us)).length + totalBagWords X Ds +
          (encPairs (glueTreeDecomps X Ds).treeEdges).length := by
      simp [totalBagWords]; wr_omega
    have h2 : (encList (glueU X Us)).length = 1 + X.length + Us.flatten.length := by
      simp [encList, glueU]; wr_omega
    have h3 : (encPairs (glueTreeDecomps X Ds).treeEdges).length =
        1 + 2 * (glueTreeDecomps X Ds).treeEdges.length := by
      unfold encPairs
      have hfl : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun e => [e.1, e.2]).length = 2 * ps.length := by
        intro ps; induction ps with
        | nil => simp
        | cons p rest ih => simp [ih]; wr_omega
      simp [hfl]; wr_omega
    have h4 : (X.length + 1) * compWtTot + compWtTot = (X.length + 2) * compWtTot := by ring
    wr_omega
  have hCt : folioApexGlueCost X Us Ds ≤ (X.length + 2) * (100 * compWtTot + 500 * (N + X.length + 2)) := by
    dsimp only [folioApexGlueCost]
    have hquad : 50 * ((X.length + 1) * compWtTot + X.length + 2) + 90 * compWtTot + 35 * compWtTot +
        10 * compWtTot + 45 * (X.length + Gn) + 280 * r + 500 ≤
        (X.length + 2) * (100 * compWtTot + 500 * (N + X.length + 2)) := by wr_nlinarith
    wr_omega
  exact ⟨hOut, hCt⟩

set_option maxHeartbeats 3000000 in
theorem folioApexMainEntry_meets {w : ℕ} {c_dyn : ℕ × ℕ × List ℕ → ℕ}
    {C_wt : ℕ → ℕ} {C_bq : ℕ × List ℕ → ℕ}
    {prog : Program} {f pEmitAll pPrepG pCompLoop pPackTds pGlue : ℕ}
    (hp : prog.procs[f]? = some (folioApexMainEntry pEmitAll pPrepG pCompLoop pPackTds pGlue))
    (hEmitAll : Meets w prog pEmitAll (folioApexEmitAllParamsSpec w))
    (hPrepG : 1 < 2 ^ w → Meets w prog pPrepG (folioApexPrepGlobalSpec w))
    (hCompLoop : Meets w prog pCompLoop (folioApexCompLoopSpec w c_dyn C_wt C_bq))
    (hPackTds : Meets w prog pPackTds (folioApexPackTdsSpec w))
    (hGlue : Meets w prog pGlue (folioApexGlueAnswerSpec w)) :
    Meets w prog f (folioApexSpec w folioApexWidthBound (folioApexBudget c_dyn C_wt C_bq)) := by
  sep_enter ⟨G, X, d, p, rem⟩ with hp2 hG hX_nd hX_lt hgF hxF hhpF
  have hmb := folioApexMinBase_bounds_m
  wr_set a := X.length
  wr_set N := G.size
  wr_set kDyn := folioApexWidth p a d
  wr_set c₀ := c_dyn (kDyn, a + 1, (folioApexFormula p a d).encode)
  wr_set sumScale := a * a + a + 4
  wr_set nMax := a + N
  wr_set mMax := a * a + N
  wr_set dynStep := dynAmortizedCost c₀ (nMax + 1) + c₀ + 150
  wr_set sweepTot := 4 * (c₀ * (sumScale * N + 2) + (4 * sumScale * N + 8) * dynStep)
  wr_set compWtTot := C_wt kDyn * (sumScale * N + 2)
  wr_set glueTot := (a + 2) * (100 * compWtTot + 500 * (N + a + 2))
  wr_set markSp := folioApexMarkSpaceMax C_wt C_bq N a p kDyn
  wr_set markCt := folioApexMarkCostMax C_wt C_bq N a p kDyn
  wr_set linTot := 4000 * (sumScale * N + a * a + p * p + 2) + 200 * compWtTot + 20000
  wr_set ov := folioApexParamOverhead (p, a, d)
  wr_set T := folioApexBudget c_dyn C_wt C_bq (p, a, d) N
  have hT_eq : T = ov + sweepTot + glueTot + (markSp + markCt) + linTot := rfl
  have hGn_le_N : G.n ≤ N := by unfold N Graph.size; wr_omega
  have hGm_le_N : G.m ≤ N := by unfold N Graph.size; wr_omega
  have ha_le_Gn : a ≤ G.n := by
    have hsub : X.toFinset ⊆ Finset.range G.n := fun v hv =>
      Finset.mem_range.mpr (hX_lt v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hX_nd, Finset.card_range] at hcard
    exact hcard
  have hsz_eq : N = G.n + G.m := rfl
  have hN_le_ss : 4 * N ≤ sumScale * N := by dsimp only [sumScale]; wr_nlinarith
  have h10 : 10 < 2 ^ w := by dsimp only [ov, folioApexParamOverhead] at hT_eq; wr_omega
  have hPrepG' := hPrepG (by wr_omega)
  clear hPrepG
  have h2m : 2 * G.m + 1 < 2 ^ w := by dsimp only [linTot] at hT_eq; wr_omega
  have hGn_w : G.n < 2 ^ w := by dsimp only [linTot] at hT_eq; wr_omega
  have h3p : 3 * p * p + 4 < 2 ^ w := by
    have : 3 * p * p = 3 * (p * p) := by ring
    dsimp only [linTot] at hT_eq; wr_omega
  have hkbq : widthTestBound kDyn < 2 ^ w := by
    change folioApexKBq (p, a, d) < 2 ^ w; dsimp only [ov, folioApexParamOverhead] at hT_eq; wr_omega
  -- Read `n := mem[g]`:
  sep_apply list_encode_eq g G
  sep_step -- n := mem[g]
  sep_apply (list_encode_eq g G).symm
  sep_step -- pp := hp + 2
  -- 1. Call `folioApexEmitAllParams(p, a, d, hp + 2)`:
  wr_set rem1 := T - (2 + ov) + rem
  have hT_ge1 : 2 + ov ≤ T := by dsimp only [linTot] at hT_eq; wr_omega
  rw [show T + rem = 2 + (ov + rem1) by dsimp only [rem1]; wr_omega]
  sep_apply Assn.free_add' hp_1 2 (ov + rem1)
  sep_step from (p, a, d, rem1) -- gp := pEmitAll(p, a, d, pp)
  -- 2. Call `folioApexPrepGlobal(g, xPtr, a, gp)`:
  wr_set spPrep := folioApexPrepGlobalSpace G.n G.m
  have hspPrep_le : spPrep ≤ 13 * N + 16 := by dsimp only [spPrep, folioApexPrepGlobalSpace]; wr_omega
  wr_set rem2 := T - (2 + ov + spPrep) + rem
  have hT_ge2 : 2 + ov + spPrep ≤ T := by dsimp only [linTot] at hT_eq; wr_omega
  rw [show rem1 = spPrep + rem2 by dsimp only [rem1, rem2]; wr_omega]
  sep_step from (G, X, rem2) -- arrBase := pPrepG(g, xPtr, a, gp)
  wr_set r := gd.comps.length
  have hr_le_Gn : r ≤ G.n := gd.hComps_r
  sep_step; sep_step -- compOffP, r
  -- Allocate `resHdr (3)`, `uOff (r+1)`, `uData (G.n)`, `tdPtrArr (r)`, `tdLenArr (r)`, `dOff (r+1)`:
  wr_set arrSz := 3 + (r + 1) + G.n + r + r + (r + 1)
  have harrSz_le : arrSz ≤ 5 * N + 5 := by dsimp only [arrSz]; wr_omega
  obtain ⟨hLoopSp, hLoopCt, hWtSum⟩ := folioApexSuffixComp_bounds gd c₀ C_wt kDyn
  wr_set totSp := folioApexSuffixCompSpace gd c₀ C_wt kDyn 0
  wr_set totCt := folioApexSuffixCompCost gd c₀ C_wt kDyn 0
  wr_set postSp := 2 * compWtTot + glueTot + 100 * N + 100
  have hT_ge3 : 2 + ov + spPrep + arrSz + totSp + markSp + postSp ≤ T := by
    have hloop_sp' : totSp ≤ sweepTot + 2 * compWtTot + 100 * (sumScale * N + 1) := hLoopSp
    have : 2 + spPrep + arrSz + 100 * (sumScale * N + 1) + 100 * N + 100 ≤
        4000 * (sumScale * N + a * a + p * p + 2) + 20000 := by wr_omega
    dsimp only [linTot, postSp] at hT_eq ⊢; wr_omega
  wr_set rem3 := T - (2 + ov + spPrep + arrSz + totSp + markSp) + rem
  have hrem2_eq : rem2 = 3 + ((r + 1) + (G.n + (r + (r + ((r + 1) + (totSp + markSp + rem3)))))) := by
    dsimp only [rem2, rem3, arrSz]; wr_omega
  rw [hrem2_eq]
  sep_apply Assn.free_add' arrBase 3 _
  sep_apply Assn.free_add' (arrBase + 3) (r + 1) _
  sep_apply Assn.free_add' (arrBase + 3 + (r + 1)) G.n _
  sep_apply Assn.free_add' (arrBase + 3 + (r + 1) + G.n) r _
  sep_apply Assn.free_add' (arrBase + 3 + (r + 1) + G.n + r) r _
  sep_apply Assn.free_add' (arrBase + 3 + (r + 1) + G.n + r + r) (r + 1) (totSp + markSp + rem3)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- resHdr .. loopStart
  -- Pack `folioApexParamRO` and `folioApexGlobalRO`:
  sep_apply (show (hp_1 + 2 ↦ kDyn) * (hp_1 + 2 + 1 ↦ phiDynAddr) *
      (hp_1 + 2 + 2 ↦ (folioApexFormula p a d).encode.length) *
      (hp_1 + 2 + 3 ↦ phiBagAddr) * (hp_1 + 2 + 4 ↦ (apexGridBagFormula p).encode.length) *
      Assn.list phiDynAddr (folioApexFormula p a d).encode *
      Assn.list phiBagAddr (apexGridBagFormula p).encode =
      folioApexParamRO p a d (hp_1 + 2) phiDynAddr phiBagAddr from rfl)
  sep_apply (show (gp ↦ inXP) * (gp + 1 ↦ xIdxP) * (gp + 2 ↦ oSG) * (gp + 3 ↦ nbSG) *
      (gp + 4 ↦ xEdgesP) * (gp + 5 ↦ gd.xEdges.length) *
      (gp + 7 ↦ compVP) * (gp + 9 ↦ locIdP) *
      Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
      Assn.list inXP gd.inX_G * Assn.list xIdxP gd.xIdx *
      Assn.list xEdgesP (edgeCells gd.xEdges) *
      Assn.list compVP (padList G.n (compVertsList gd.comps)) *
      Assn.block locIdP G.n =
      folioApexGlobalRO gd gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP from rfl)
  -- 3. Call `folioApexCompLoop`:
  have hloopStart_eq : loopStart = arrBase + arrSz := by dsimp only [arrSz]; wr_omega
  have hphiDF_w : phiDynAddr + (folioApexFormula p a d).encode.length < 2 ^ w := by wr_omega
  have hphiBF_w : phiBagAddr + (apexGridBagFormula p).encode.length < 2 ^ w := by wr_omega
  have hoSF_w : oSG + G.n + 1 < 2 ^ w := by wr_omega
  have hnbSF_w : nbSG + start (incNbrList gd.G_simp) G.n < 2 ^ w := by wr_omega
  have hinXF_w : inXP + G.n < 2 ^ w := by wr_omega
  have hxiXF_w : xIdxP + G.n < 2 ^ w := by wr_omega
  have hxeXF_w : xEdgesP + 2 * gd.xEdges.length < 2 ^ w := by wr_omega
  have hcoF_w : compOffP + G.n + 1 < 2 ^ w := by wr_omega
  have hcvF_w : compVP + G.n < 2 ^ w := by wr_omega
  have hlocF_w : locIdP + G.n < 2 ^ w := by wr_omega
  have huOffF_w : arrBase + 3 + r + 1 < 2 ^ w := by dsimp only [arrSz] at hT_ge3; wr_omega
  have huDataF_w : uData + G.n < 2 ^ w := by dsimp only [arrSz] at hT_ge3; wr_omega
  have htdPF_w : tdPtrArr + r < 2 ^ w := by dsimp only [arrSz] at hT_ge3; wr_omega
  have htdLF_w : tdPtrArr + r + r < 2 ^ w := by dsimp only [arrSz] at hT_ge3; wr_omega
  have hresF_w : arrBase + 3 < 2 ^ w := by dsimp only [arrSz] at hT_ge3; wr_omega
  have hloopF_w : loopStart + totSp + markSp + rem3 < 2 ^ w := by
    dsimp only [rem3]; wr_omega
  sep_step from ⟨G, X, gd, p, d, phiDynAddr, phiBagAddr, inXP, xIdxP, oSG, nbSG, xEdgesP, compVP, locIdP, rem3⟩
  -- Unpack `folioApexParamRO` and `folioApexGlobalRO` back so we can fold everything into
  -- `Assn.block (hp + 2) ...`:
  sep_apply (show folioApexParamRO p a d (hp_1 + 2) phiDynAddr phiBagAddr =
      (hp_1 + 2 ↦ kDyn) * (hp_1 + 2 + 1 ↦ phiDynAddr) *
      (hp_1 + 2 + 2 ↦ (folioApexFormula p a d).encode.length) *
      (hp_1 + 2 + 3 ↦ phiBagAddr) * (hp_1 + 2 + 4 ↦ (apexGridBagFormula p).encode.length) *
      Assn.list phiDynAddr (folioApexFormula p a d).encode *
      Assn.list phiBagAddr (apexGridBagFormula p).encode from rfl)
  sep_apply (show folioApexGlobalRO gd gp inXP xIdxP oSG nbSG xEdgesP compVP locIdP =
      (gp ↦ inXP) * (gp + 1 ↦ xIdxP) * (gp + 2 ↦ oSG) * (gp + 3 ↦ nbSG) *
      (gp + 4 ↦ xEdgesP) * (gp + 5 ↦ gd.xEdges.length) *
      (gp + 7 ↦ compVP) * (gp + 9 ↦ locIdP) *
      Assn.adj oSG nbSG G.n (incNbrList gd.G_simp) *
      Assn.list inXP gd.inX_G * Assn.list xIdxP gd.xIdx *
      Assn.list xEdgesP (edgeCells gd.xEdges) *
      Assn.list compVP (padList G.n (compVertsList gd.comps)) *
      Assn.block locIdP G.n from rfl)
  -- Fold `folioApexEmitAllParams` and `folioApexPrepGlobal` immediately into
  -- `Assn.block (hp_1 + 2) (arrBase - (hp_1 + 2))`!
  sep_apply folioApexEmitAllParams_post_le_block (h := hp_1 + 2) (ret := gp) (by wr_omega) (by wr_omega) (by wr_omega)
  sep_apply folioApexPrepGlobal_post_le_block gd (h := gp) (ret := arrBase)
    (by wr_omega) (by assumption) (by wr_omega) (by assumption) (by assumption)
    (by wr_omega) (by assumption) (by assumption) (by assumption)
  sep_apply block_merge_m (a := hp_1 + 2) (b := gp) (c := arrBase) (by wr_omega) (by wr_omega)
  -- Branch on `found`:
  have hfound_cases : found = 0 ∨ found = 1 := by assumption
  have hfound1_imp : found = 1 →
      loopStart ≤ ansPtr ∧ ansPtr + (1 :: M.encode).length = loopEnd ∧
      loopEnd ≤ loopStart + totSp + markSp ∧
      M.IsModel (apexGrid p) G ∧
      ∀ x < (apexGrid p).n, Disjoint (M.branchSet x) (X.toFinset : Set ℕ) := by assumption
  have hfound0_imp : found = 0 →
      loopStart ≤ loopEnd ∧ loopEnd ≤ loopStart + totSp ∧
      tdPtrs.length = r ∧
      start (fun j => Us.getD j []) r ≤ G.n ∧
      TdBlocksOk loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) loopEnd ∧
      FolioApexCompCollected G X gd C_wt p d r Us Ds := by assumption
  clear hEmitAll hPrepG' hCompLoop hphiDF_w hphiBF_w hoSF_w hnbSF_w hinXF_w hxiXF_w hxeXF_w
    hcoF_w hcvF_w hlocF_w huOffF_w huDataF_w htdPF_w htdLF_w hresF_w hloopF_w hmb
  rcases hfound_cases with rfl | rfl
  · -- Completion (`found = 0`): pack TDs and glue!
    obtain ⟨hloop_ge, hloop_le, htdPtrsL, huStart_le, htdOk_f, hcol_f⟩ := hfound0_imp rfl
    have hite_c0 : (if (0 : ℕ) = 1 then
        Assn.block (arrBase + 3) (r + 1) * Assn.block uData G.n *
        Assn.block tdPtrArr r * Assn.block (tdPtrArr + r) r *
        (arrBase ↦ 1) * (arrBase + 1 ↦ ansPtr) * (arrBase + 2 ↦ (1 :: M.encode).length) *
        Assn.block loopStart (ansPtr - loopStart) *
        Assn.list ansPtr (1 :: M.encode) *
        Assn.free loopEnd rem3
      else
        Assn.adj (arrBase + 3) uData r (fun j => Us.getD j []) *
        Assn.block (uData + start (fun j => Us.getD j []) r) (G.n - start (fun j => Us.getD j []) r) *
        Assn.list tdPtrArr tdPtrs *
        Assn.list (tdPtrArr + r) (Ds.map fun D => D.encode.length) *
        (arrBase ↦ 0) * (arrBase + 1 ↦ 0) * (arrBase + 2 ↦ 0) *
        tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) loopEnd *
        Assn.free loopEnd (markSp + rem3)) =
        Assn.adj (arrBase + 3) uData r (fun j => Us.getD j []) *
        Assn.block (uData + start (fun j => Us.getD j []) r) (G.n - start (fun j => Us.getD j []) r) *
        Assn.list tdPtrArr tdPtrs *
        Assn.list (tdPtrArr + r) (Ds.map fun D => D.encode.length) *
        (arrBase ↦ 0) * (arrBase + 1 ↦ 0) * (arrBase + 2 ↦ 0) *
        tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) loopEnd *
        Assn.free loopEnd (markSp + rem3) := ite_eq_right (by decide)
    sep_apply hite_c0
    sep_step -- found := mem[resHdr]
    sep_step -- if found == 1 (true branch pruned)
    wr_set dFn : ℕ → List ℕ := fun i => (Ds.getD i ⟨[], []⟩).encode
    wr_set uFn : ℕ → List ℕ := fun i => Us.getD i []
    obtain ⟨hBagB, hK_le, hE_le, hStartD⟩ := totalBagWords_le_comp_sum X Ds
    have hEncSum_le : (Ds.map fun D => D.encode.length).sum ≤ compWtTot :=
      (folioApexCompCollected_enc_sum_le hcol_f).trans hWtSum
    have hStartD_le : start dFn r ≤ compWtTot := by
      have := hcol_f.lenD; rw [← this, hStartD]; exact hEncSum_le
    obtain ⟨hOutLen_le, hGlueCt_le⟩ :=
      folioApexGlue_bounds_m X Us Ds G.n N r compWtTot hGn_le_N ha_le_Gn hr_le_Gn hcol_f.lenU hcol_f.lenD huStart_le hEncSum_le
    have h1_pack : start dFn r + r + folioApexGlueOutLen X Us Ds ≤ postSp := by
      have h2 : (X.length + 2) * compWtTot ≤ glueTot := by
        dsimp only [glueTot, a]; exact Nat.mul_le_mul_left (X.length + 2) (by wr_omega)
      dsimp only [postSp]; wr_omega
    have hrem_pack : start dFn r + r + folioApexGlueOutLen X Us Ds + rem ≤ markSp + rem3 := by
      dsimp only [rem3]; wr_omega
    wr_set rem4 := markSp + rem3 - (start dFn r + r + folioApexGlueOutLen X Us Ds)
    rw [show markSp + rem3 = start dFn r + (r + (folioApexGlueOutLen X Us Ds + (rem + (rem4 - rem)))) by
      dsimp only [rem4]; wr_omega]
    -- 4. Call `folioApexPackTds`:
    have hDsL : Ds.length = r := hcol_f.lenD
    have hpack_fit : loopEnd + start (fun i => (Ds.getD i ⟨[], []⟩).encode) Ds.length +
        (Ds.length + (folioApexGlueOutLen X Us Ds + (rem + (rem4 - rem)))) < 2 ^ w := by
      have hsEq : start (fun i => (Ds.getD i ⟨[], []⟩).encode) Ds.length = start dFn r := by rw [hDsL]
      dsimp only [rem4, rem3] at *; wr_omega
    rw [← hDsL]
    dsimp only [dFn]
    sep_step from (Ds, tdPtrs, loopStart, loopEnd, Ds.length + (folioApexGlueOutLen X Us Ds + (rem + (rem4 - rem))))
    subst hdEncEnd
    sep_apply Assn.free_add' (loopEnd + start (fun i => (Ds.getD i ⟨[], []⟩).encode) Ds.length) Ds.length
      (folioApexGlueOutLen X Us Ds + (rem + (rem4 - rem)))
    sep_step -- ePosP
    sep_step -- out
    subst hePosP hout
    -- 5. Call `folioApexGlueAnswer`:
    have hUsL : Us.length = Ds.length := by rw [hcol_f.lenU, hcol_f.lenD]
    have hK_w : 1 + sumCompKVal Ds < 2 ^ w := by dsimp only [linTot] at hT_eq; wr_omega
    have hE_w : Ds.length + sumCompEVal Ds < 2 ^ w := by dsimp only [linTot] at hT_eq; wr_omega
    have hte_ok : ∀ i (hi : i < Ds.length), ∀ e ∈ Ds[i]'hi |>.treeEdges, e.1 < (Ds[i]'hi).k ∧ e.2 < (Ds[i]'hi).k :=
      fun i hi => hcol_f.d_te i (hDsL ▸ hi)
    have hglue_fit : loopEnd + start (fun i => (Ds.getD i ⟨[], []⟩).encode) Us.length + Us.length +
        folioApexGlueOutLen X Us Ds + (rem + (rem4 - rem)) < 2 ^ w := by
      rw [hUsL]; wr_omega
    have huData_fit : uData + start (fun i => Us.getD i []) Us.length < 2 ^ w := by
      have : start (fun i => Us.getD i []) Us.length = start uFn r := by rw [hUsL, hDsL]
      wr_omega
    rw [← hUsL]
    sep_step from (X, Us, Ds, rem + (rem4 - rem))
    -- Write `(out, endGlue - out)` at `(hp, hp + 1)` and return `endGlue`:
    have h2sp : Assn.free hp_1 2 = (hp_1 ↦ 0) * (hp_1 + 1 ↦ 0) := by simp [Assn.free, Assn.list]
    sep_apply h2sp
    sep_step; sep_step -- mem[hp] := out; mem[hp + 1] := endGlue - out
    sep_apply Assn.free_add' endGlue rem (rem4 - rem)
    rw [hUsL, hDsL]
    -- Fold everything in `[arrBase, out)` into `Assn.block (hp_1 + 2) (out - (hp_1 + 2))`:
    have hres3 : (arrBase ↦ 0) * (arrBase + 1 ↦ 0) * (arrBase + 2 ↦ 0) ≤ Assn.block arrBase 3 := by
      have hL : Assn.list arrBase [0, 0, 0] = (arrBase ↦ 0) * (arrBase + 1 ↦ 0) * (arrBase + 2 ↦ 0) := by
        simp [Assn.list, mul_assoc]
      rw [← hL]; exact Assn.list_le_block rfl
    sep_apply hres3
    sep_apply adj_le_block_m (o := arrBase + 3) (nb := uData) (n := r) (f := uFn) (by wr_omega)
    sep_apply Assn.list_le_block (a := tdPtrArr) (l := tdPtrs) (n := r) htdPtrsL
    sep_apply Assn.list_le_block (a := tdPtrArr + r)
      (l := Ds.map fun D => D.encode.length) (n := r) (by simp [hDsL])
    sep_apply tdBlocksAssn_le_block htdOk_f
    sep_apply (adj_eq dOff loopEnd r dFn).symm
    sep_apply Assn.list_le_block (a := dOff) (n := r + 1) (by rw [length_offsets])
    sep_apply Assn.list_le_block (a := loopEnd) (n := start dFn r) (by rw [length_targets])
    have hfold_fin :
        Assn.block (hp_1 + 2) (arrBase - (hp_1 + 2)) *
        Assn.block arrBase 3 *
        Assn.block (arrBase + 3) (r + 1 + start uFn r) *
        Assn.block (uData + start uFn r) (G.n - start uFn r) *
        Assn.block tdPtrArr r *
        Assn.block (tdPtrArr + r) r *
        Assn.block dOff (r + 1) *
        Assn.block loopStart (loopEnd - loopStart) *
        Assn.block loopEnd (start dFn r) *
        Assn.block (loopEnd + start dFn r) r =
        Assn.block (hp_1 + 2) (loopEnd + start dFn r + r - (hp_1 + 2)) := by
      rw [block_merge_len_m (by wr_omega),
        block_merge_len_m (by wr_omega),
        show arrBase + 3 + (r + 1 + start uFn r) = uData + start uFn r by wr_omega,
        block_merge_len_m (by wr_omega),
        show uData + start uFn r + (G.n - start uFn r) = tdPtrArr by wr_omega,
        block_merge_len_m (by wr_omega),
        block_merge_len_m (by wr_omega),
        show tdPtrArr + r + r = dOff by wr_omega,
        block_merge_len_m (by wr_omega),
        show dOff + (r + 1) = loopStart by wr_omega,
        block_merge_m (by wr_omega) (by wr_omega),
        block_merge_len_m (by wr_omega),
        block_merge_len_m (by wr_omega)]
    sep_apply hfold_fin
    -- Pre-prove credit bound and pure answer before `return`:
    have hprep_ct : folioApexPrepGlobalCost G.n G.m a ≤ 2000 * N + 2000 := by
      unfold folioApexPrepGlobalCost; wr_omega
    have htot_ct_ok : ov + folioApexPrepGlobalCost G.n G.m a + (totCt + markCt + 200) +
        (35 * start dFn Ds.length + 105 * Ds.length + 50) + folioApexGlueCost X Us Ds + 200 ≤ T := by
      have hlin_c : 2000 * N + 2000 + 2000 * (sumScale * N + 1) + 35 * compWtTot +
          105 * N + 50 + 200 + 200 + 85 * compWtTot ≤ linTot := by
        dsimp only [linTot]; wr_omega
      have hct1 : totCt ≤ sweepTot + 85 * compWtTot + 2000 * (sumScale * N + 1) := hLoopCt
      have hgl : folioApexGlueCost X Us Ds ≤ glueTot := hGlueCt_le
      rw [hDsL]; wr_omega
    have hC_len : gd.comps.length = Us.length := hcol_f.lenU.symm
    have hD_len : Ds.length = Us.length := by rw [hcol_f.lenD, hcol_f.lenU]
    have hans : IsFolioApexAnswer folioApexWidthBound G X d p
        (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode) := by
      refine glueTreeDecomps_isAnswer (Cs := gd.comps) (w_comp := 3 * kDyn + 2)
        hG hX_nd hX_lt (by unfold folioApexWidthBound; dsimp only [kDyn, a]; wr_omega)
        hC_len hD_len
        (fun i hi v hv => (gd.hComps_mem i hi v (by rwa [List.getD_eq_getElem _ [] hi])).1)
        (fun i hi v hv => (gd.hComps_mem i hi v (by rwa [List.getD_eq_getElem _ [] hi])).2)
        (fun i hi j hj hij v hvi hvj =>
          Finset.disjoint_left.mp (gd.hComps_disj i hi j hj hij)
            (List.mem_toFinset.mpr (by rwa [List.getD_eq_getElem _ [] hi]))
            (List.mem_toFinset.mpr (by rwa [List.getD_eq_getElem _ [] hj])))
        (fun v hv => by
          by_cases hvX : v ∈ X
          · exact Or.inl hvX
          · obtain ⟨i, hi, hvi⟩ := gd.hComps_cover v hv hvX
            exact Or.inr ⟨i, hi, by rwa [List.getD_eq_getElem _ [] hi] at hvi⟩)
        (fun i hi j hj hij u hu v hv hadj => by
          have hv_mem := gd.hComps_mem j hj v (by rwa [List.getD_eq_getElem _ [] hj])
          have hv_in_i := gd.hComps_closed i hi u (by rwa [List.getD_eq_getElem _ [] hi])
            v hv_mem.1 hv_mem.2 hadj
          exact Finset.disjoint_left.mp (gd.hComps_disj i hi j hj hij)
            (List.mem_toFinset.mpr hv_in_i)
            (List.mem_toFinset.mpr (by rwa [List.getD_eq_getElem _ [] hj])))
        (fun i hi v hv => by
          have := hcol_f.u_sub i (hcol_f.lenU ▸ hi) v hv
          rwa [List.getD_eq_getElem _ [] (hC_len.symm ▸ hi)] at this)
        (fun i hi => hcol_f.u_ne i (hcol_f.lenU ▸ hi))
        (fun i hi => hcol_f.u_nd i (hcol_f.lenU ▸ hi))
        (fun i hi => by
          have := hcol_f.d_fol i (hcol_f.lenU ▸ hi)
          rwa [List.getD_eq_getElem _ [] (hC_len.symm ▸ hi)] at this)
        (fun i hi => ⟨hcol_f.d_ind i (hcol_f.lenD ▸ hi), hcol_f.d_wid i (hcol_f.lenD ▸ hi)⟩)
    have hloop_le' : loopEnd ≤ loopStart + totSp := hloop_le
    have hOut_ge : hp_1 + 2 ≤ loopEnd + start dFn r + r := by wr_omega
    have hOut_end : loopEnd + start dFn r + r + (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length = endGlue := by
      rw [hUsL, hDsL] at hendGlue; dsimp only [dFn] at *; wr_omega
    have hEnd_le : endGlue ≤ hp_1 + T := by
      have : (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length = folioApexGlueOutLen X Us Ds := rfl
      dsimp only [rem4, rem3] at *; wr_omega
    sep_apply (show Assn.list (loopEnd + start dFn r + r) (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode) =
        Assn.list (loopEnd + start dFn r + r) (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode) *
        Assn.block (loopEnd + start dFn r + r + (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length)
          (endGlue - (loopEnd + start dFn r + r + (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length)) by
      rw [show endGlue - (loopEnd + start dFn r + r + (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length) = 0 by wr_omega,
        Assn.block_zero, mul_one])
    rw [show endGlue - (loopEnd + start (fun i => (Ds.getD i ⟨[], []⟩).encode) r + r) =
        (0 :: encList (glueU X Us) ++ (glueTreeDecomps X Ds).encode).length by
      dsimp only [dFn] at hOut_end; wr_omega]
    rw [hDsL] at htot_ct_ok
    clear hPackTds hGlue hWtSum hLoopSp hLoopCt hGlueCt_le hBagB hK_le hE_le hStartD hEncSum_le
      hStartD_le hOutLen_le hrem_pack h1_pack hprep_ct hcol_f htdOk_f hfound1_imp hfound0_imp
    sep_step -- return endGlue
    all_goals
      try assumption
      try exact hans
      try (dsimp only [dFn] at hOut_end ⊢; wr_omega)
      try (dsimp only [ov, totCt, markCt, c₀, kDyn, N, a, dFn] at htot_ct_ok ⊢; wr_omega)
      try wr_omega
  · -- Marker hit (`found = 1`):
    obtain ⟨hans_ge, hans_end, hloop_le, hMod_f, hDisj_f⟩ := hfound1_imp rfl
    have hloop_le' : loopEnd ≤ loopStart + totSp + markSp := hloop_le
    have hite_c1 : (if (1 : ℕ) = 1 then
        Assn.block (arrBase + 3) (r + 1) * Assn.block uData G.n *
        Assn.block tdPtrArr r * Assn.block (tdPtrArr + r) r *
        (arrBase ↦ 1) * (arrBase + 1 ↦ ansPtr) * (arrBase + 2 ↦ (1 :: M.encode).length) *
        Assn.block loopStart (ansPtr - loopStart) *
        Assn.list ansPtr (1 :: M.encode) *
        Assn.free loopEnd rem3
      else
        Assn.adj (arrBase + 3) uData r (fun j => Us.getD j []) *
        Assn.block (uData + start (fun j => Us.getD j []) r) (G.n - start (fun j => Us.getD j []) r) *
        Assn.list tdPtrArr tdPtrs *
        Assn.list (tdPtrArr + r) (Ds.map fun D => D.encode.length) *
        (arrBase ↦ 0) * (arrBase + 1 ↦ 0) * (arrBase + 2 ↦ 0) *
        tdBlocksAssn loopStart (List.zip tdPtrs (Ds.map TreeDecomp.encode)) loopEnd *
        Assn.free loopEnd (markSp + rem3)) =
        Assn.block (arrBase + 3) (r + 1) * Assn.block uData G.n *
        Assn.block tdPtrArr r * Assn.block (tdPtrArr + r) r *
        (arrBase ↦ 1) * (arrBase + 1 ↦ ansPtr) * (arrBase + 2 ↦ (1 :: M.encode).length) *
        Assn.block loopStart (ansPtr - loopStart) *
        Assn.list ansPtr (1 :: M.encode) *
        Assn.free loopEnd rem3 := ite_eq_left rfl
    sep_apply hite_c1
    sep_step -- found := mem[resHdr]
    sep_step -- if found == 1 (else branch pruned)
    sep_step; sep_step -- ansPtr, ansLen
    subst hansLen
    have h2sp : Assn.free hp_1 2 = (hp_1 ↦ 0) * (hp_1 + 1 ↦ 0) := by simp [Assn.free, Assn.list]
    sep_apply h2sp
    sep_step; sep_step -- mem[hp], mem[hp + 1]
    rw [show rem3 = rem + (T - (2 + ov + spPrep + arrSz + totSp + markSp)) by dsimp only [rem3]; wr_omega]
    sep_apply Assn.free_add' loopEnd rem _
    have hres3 : (arrBase ↦ 1) * (arrBase + 1 ↦ ansPtr) * (arrBase + 2 ↦ (1 :: M.encode).length) ≤
        Assn.block arrBase 3 := by
      have hL : Assn.list arrBase [1, ansPtr, (1 :: M.encode).length] =
          (arrBase ↦ 1) * (arrBase + 1 ↦ ansPtr) * (arrBase + 2 ↦ (1 :: M.encode).length) := by
        simp [Assn.list, mul_assoc]
      rw [← hL]; exact Assn.list_le_block rfl
    sep_apply hres3
    sep_apply free_le_block_m dOff (r + 1)
    clear hPackTds hGlue hWtSum hLoopSp hfound1_imp hfound0_imp
    have hfold_hit :
        Assn.block (hp_1 + 2) (arrBase - (hp_1 + 2)) *
        Assn.block arrBase 3 * Assn.block (arrBase + 3) (r + 1) *
        Assn.block uData G.n *
        Assn.block tdPtrArr r *
        Assn.block (tdPtrArr + r) r *
        Assn.block dOff (r + 1) *
        Assn.block loopStart (ansPtr - loopStart) =
        Assn.block (hp_1 + 2) (ansPtr - (hp_1 + 2)) := by
      rw [block_merge_len_m (by wr_omega),
        block_merge_len_m (by wr_omega),
        show arrBase + 3 + (r + 1) = uData by wr_omega,
        block_merge_len_m (by wr_omega),
        show uData + G.n = tdPtrArr by wr_omega,
        block_merge_len_m (by wr_omega),
        block_merge_len_m (by wr_omega),
        show tdPtrArr + r + r = dOff by wr_omega,
        block_merge_len_m (by wr_omega),
        show dOff + (r + 1) = loopStart by wr_omega,
        block_merge_m (by wr_omega) (by wr_omega)]
    sep_apply hfold_hit
    have hprep_ct : folioApexPrepGlobalCost G.n G.m a ≤ 2000 * N + 2000 := by
      unfold folioApexPrepGlobalCost; wr_omega
    have htot_ct_ok : ov + folioApexPrepGlobalCost G.n G.m a + (totCt + markCt + 200) + 200 ≤ T := by
      have hlin_c : 2000 * N + 2000 + 2000 * (sumScale * N + 1) + 85 * compWtTot + 400 ≤ linTot := by
        dsimp only [linTot]; wr_omega
      have hct1 : totCt ≤ sweepTot + 85 * compWtTot + 2000 * (sumScale * N + 1) := hLoopCt
      wr_omega
    have hans : IsFolioApexAnswer folioApexWidthBound G X d p (1 :: M.encode) :=
      Or.inr ⟨M, rfl, hMod_f, hDisj_f⟩
    have hOut_ge : hp_1 + 2 ≤ ansPtr := by wr_omega
    have hEnd_le : loopEnd ≤ hp_1 + T := by wr_omega
    sep_apply (show Assn.list ansPtr (1 :: M.encode) =
        Assn.list ansPtr (1 :: M.encode) *
        Assn.block (ansPtr + (1 :: M.encode).length) (loopEnd - (ansPtr + (1 :: M.encode).length)) by
      rw [show loopEnd - (ansPtr + (1 :: M.encode).length) = 0 by wr_omega, Assn.block_zero, mul_one])
    clear hLoopCt hprep_ct
    sep_step -- return loopEnd
    all_goals
      try assumption
      try exact hans
      try (dsimp only [ov, totCt, markCt, c₀, kDyn, N, a] at htot_ct_ok ⊢; wr_omega)
      try wr_omega

/-! ## Section 7: Linked deterministic module `folioApexMod` and `folioApexContract_of_contracts` -/

/-- Standard graph preprocessing sub-module (`arrayMod ++ incMod ++ simpleShadowMod`). -/
def folioApexStdMod : Module String :=
  ⟨arrayMod.procs ++ incMod.procs ++ simpleShadowMod.procs⟩

private theorem folioApexStdMod_noRand : folioApexStdMod.NoRand := by
  intro q hq idx
  simp only [folioApexStdMod, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · simp only [arrayMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_no_rand
  · exact incMod_noRand q hq idx
  · exact simpleShadowMod_noRand q hq idx

private theorem folioApexStdMod_names_nodup : folioApexStdMod.names.Nodup := by
  simp only [folioApexStdMod, Module.names, arrayMod, incMod, simpleShadowMod,
    List.append_assoc, List.map_append, List.map_cons, List.map_nil]
  decide

/-- Driver sub-module exporting `"folioApexMainEntry"` and its five internal helpers. -/
def folioApexDriverMod : Module String :=
  ⟨[("folioApexEmitListDoubling", fun idx => folioApexEmitListDoubling (idx "em:folioApexEmitCodeListCapped")),
    ("folioApexEmitAllParams", fun idx =>
      folioApexEmitAllParams (idx "em:folioApexWramPair") (idx "em:folioApexLoadWidthCode") (idx "em:folioApexEvalCodeDoubling")
        (idx "em:folioApexLoadDynLenCode") (idx "em:folioApexLoadDynWordCode")
        (idx "em:folioApexLoadBagLenCode") (idx "em:folioApexLoadBagWordCode") (idx "folioApexEmitListDoubling")),
    ("folioApexRunOneComp", fun idx =>
      folioApexRunOneComp (idx "folioApexBuildCompGraph") (idx "st:incBuild") (idx "or:folioApexPrepareSweep")
        (idx "folioApexSweepLoop") (idx "folioApexMarkerExit") (idx "folioApexCompFinish")),
    ("folioApexCompLoop", fun idx => folioApexCompLoop (idx "folioApexRunOneComp")),
    ("folioApexPackTds", fun idx => folioApexPackTds (idx "gl:folioApexCopyWords")),
    ("folioApexMainEntry", fun idx =>
      folioApexMainEntry (idx "folioApexEmitAllParams") (idx "folioApexPrepGlobal")
        (idx "folioApexCompLoop") (idx "folioApexPackTds") (idx "gl:folioApexGlueAnswer"))]⟩

private theorem folioApexDriverMod_noRand : folioApexDriverMod.NoRand := by
  unfold folioApexDriverMod; wram_no_rand

/-- Complete linked deterministic Word-RAM module of **the apex-or-folio step of Lemma 14.1**,
parameterized by the implementations of `DynMSO2Contract`, `WidthTestContract`, and
`BagQueryContract`. -/
noncomputable def folioApexMod
    (m_dyn : Module String) (dynInit dynAdd dynDel dynFlip dynQuery dynFits : String)
    (m_wt : Module String) (wtEntry wtFits : String)
    (m_bq : Module String) (bqEntry bqFits : String) : Module String :=
  ⟨folioApexDriverMod.procs ++
    (folioApexFitsMod "em:folioApexWramPair" "em:folioApexWramPairCapped" "em:folioApexLoadWidthCode"
      "em:folioApexLoadDynLenCode" "em:folioApexLoadDynWordCode" "em:folioApexLoadBagLenCode" "em:folioApexLoadBagWordCode"
      "em:folioApexEvalCodeCapped" "em:folioApexEvalCodeDoubling" "em:folioApexEmitCodeListCapped"
      ("dyn:" ++ dynFits) ("wt:" ++ wtFits) ("bq:" ++ bqFits)).procs ++
    (folioApexSweepMod ("dyn:" ++ dynInit) ("dyn:" ++ dynAdd) ("dyn:" ++ dynDel)
      ("dyn:" ++ dynFlip) ("dyn:" ++ dynQuery)).procs ++
    (folioApexExitMod ("wt:" ++ wtEntry) ("bq:" ++ bqEntry) "ex:folioApexExpandApexModel").procs ++
    (folioApexCompBuildMod "st:incBuild" "st:simpleShadow").procs ++
    (renameModule ("dyn:" ++ ·) m_dyn).procs ++
    (renameModule ("wt:" ++ ·) m_wt).procs ++
    (renameModule ("bq:" ++ ·) m_bq).procs ++
    (renameModule ("st:" ++ ·) folioApexStdMod).procs ++
    (renameModule ("em:" ++ ·) folioApexParamEmitMod).procs ++
    (renameModule ("or:" ++ ·) folioApexOrderMod).procs ++
    (renameModule ("ex:" ++ ·) folioApexExpandMod).procs ++
    (renameModule ("gl:" ++ ·) folioApexGlueMod).procs⟩

private theorem folioApexMod_noRand
    {m_dyn m_wt m_bq : Module String}
    (hdyn : m_dyn.NoRand) (hwt : m_wt.NoRand) (hbq : m_bq.NoRand)
    (dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits : String) :
    (folioApexMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits).NoRand := by
  intro q hq idx
  simp only [folioApexMod, List.mem_append] at hq
  rcases hq with (((((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq
  · exact folioApexDriverMod_noRand q hq idx
  · exact folioApexFitsMod_noRand _ _ _ _ _ _ _ _ _ _ _ _ _ q hq idx
  · exact folioApexSweepMod_noRand _ _ _ _ _ q hq idx
  · exact folioApexExitMod_noRand _ _ _ q hq idx
  · exact folioApexCompBuildMod_noRand _ _ q hq idx
  · exact renameModule_noRand _ hdyn q hq idx
  · exact renameModule_noRand _ hwt q hq idx
  · exact renameModule_noRand _ hbq q hq idx
  · exact renameModule_noRand _ folioApexStdMod_noRand q hq idx
  · exact renameModule_noRand _ folioApexParamEmitMod_noRand q hq idx
  · exact renameModule_noRand _ folioApexOrderMod_noRand q hq idx
  · exact renameModule_noRand _ folioApexExpandMod_noRand q hq idx
  · exact renameModule_noRand _ folioApexGlueMod_noRand q hq idx

private theorem prefix_ne_of_first_two_m {p1 p2 : String}
    (h : p1.toList.take 2 ≠ p2.toList.take 2) (h1 : 2 ≤ p1.toList.length) (h2 : 2 ≤ p2.toList.length)
    (a b : String) : p1 ++ a ≠ p2 ++ b := by
  intro heq
  have hl := congrArg (fun s => s.toList.take 2) heq
  rw [String.toList_append, String.toList_append, List.take_append_of_le_length h1,
      List.take_append_of_le_length h2] at hl
  exact h hl

private theorem no_colon_ne_prefix_m {x pfx : String}
    (hx : ':' ∉ x.toList) (hp : ':' ∈ pfx.toList) (b : String) : x ≠ pfx ++ b := by
  intro heq
  apply hx
  rw [heq, String.toList_append]
  exact List.mem_append_left _ hp

private theorem prefix_injective_m (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro a b h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  have heq := List.append_cancel_left hl
  exact String.toList_injective heq

private theorem prefix_disjoint_m {p1 p2 : String} (h : ∀ a b, p1 ++ a ≠ p2 ++ b)
    {m1 m2 : Module String} :
    ∀ x ∈ (renameModule (p1 ++ ·) m1).names, ∀ y ∈ (renameModule (p2 ++ ·) m2).names, x ≠ y := by
  intro x hx y hy
  rw [renameModule_names] at hx hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact h a b

private theorem folioApexMod_names_nodup
    {m_dyn m_wt m_bq : Module String}
    (hdyn : m_dyn.names.Nodup) (hwt : m_wt.names.Nodup) (hbq : m_bq.names.Nodup)
    (dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits : String) :
    (folioApexMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits).names.Nodup := by
  let topNames : List String :=
    ["folioApexEmitListDoubling", "folioApexEmitAllParams", "folioApexRunOneComp", "folioApexCompLoop", "folioApexPackTds",
     "folioApexMainEntry", "folioApexBoundEntry", "folioApexFitsEntry",
     "folioApexInitXEdgesVert", "folioApexSweepInit", "folioApexSweepDelete", "folioApexSweepExpose", "folioApexSweepLoop",
     "folioApexExtractQuotVert", "folioApexExtractQuotient", "folioApexUnpackTd", "folioApexUnpackWitness", "folioApexBuildSuffixU",
     "folioApexMarkerQuotQuery", "folioApexMarkerExit", "folioApexExtractCompVert", "folioApexExtractCompRes",
     "folioApexMapTdBags", "folioApexCompFinish",
     "folioApexBuildInX", "folioApexExtractXEdges", "folioApexCompBfsScan", "folioApexCompBfsRun", "folioApexFindComps",
     "folioApexPrepGlobal", "folioApexCompDegSum", "folioApexCompAddVertEdges", "folioApexBuildCompGraph"]
  have htop_nd : topNames.Nodup := by decide
  have htop_nc : ∀ s ∈ topNames, ':' ∉ s.toList := by decide
  have hdisj_top : ∀ (pfx : String) (_ : ':' ∈ pfx.toList) (m : Module String),
      ∀ x ∈ topNames, ∀ y ∈ (renameModule (pfx ++ ·) m).names, x ≠ y := by
    intro pfx hp m x hx y hy
    rw [renameModule_names] at hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact no_colon_ne_prefix_m (htop_nc x hx) hp b
  have hdisj_pfx : ∀ (p1 p2 : String) (_ : p1.toList.take 2 ≠ p2.toList.take 2)
      (_ : 2 ≤ p1.toList.length) (_ : 2 ≤ p2.toList.length) (m1 m2 : Module String),
      ∀ x ∈ (renameModule (p1 ++ ·) m1).names, ∀ y ∈ (renameModule (p2 ++ ·) m2).names, x ≠ y := by
    intro p1 p2 hne h1 h2 m1 m2
    exact prefix_disjoint_m (prefix_ne_of_first_two_m hne h1 h2)
  have hmap_eq : (folioApexMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits).names =
      topNames ++
      (renameModule ("dyn:" ++ ·) m_dyn).names ++
      (renameModule ("wt:" ++ ·) m_wt).names ++
      (renameModule ("bq:" ++ ·) m_bq).names ++
      (renameModule ("st:" ++ ·) folioApexStdMod).names ++
      (renameModule ("em:" ++ ·) folioApexParamEmitMod).names ++
      (renameModule ("or:" ++ ·) folioApexOrderMod).names ++
      (renameModule ("ex:" ++ ·) folioApexExpandMod).names ++
      (renameModule ("gl:" ++ ·) folioApexGlueMod).names := by
    simp [folioApexMod, Module.names, folioApexDriverMod, folioApexFitsMod, folioApexSweepMod, folioApexExitMod, folioApexCompBuildMod,
      topNames, List.append_assoc]
  rw [hmap_eq]
  have hnd1 := renameModule_names_nodup (prefix_injective_m "dyn:") hdyn
  have hnd2 := renameModule_names_nodup (prefix_injective_m "wt:") hwt
  have hnd3 := renameModule_names_nodup (prefix_injective_m "bq:") hbq
  have hnd4 := renameModule_names_nodup (prefix_injective_m "st:") folioApexStdMod_names_nodup
  have hnd5 := renameModule_names_nodup (prefix_injective_m "em:") folioApexParamEmitMod_names_nodup
  have hnd6 := renameModule_names_nodup (prefix_injective_m "or:") folioApexOrderMod_names_nodup
  have hnd7 := renameModule_names_nodup (prefix_injective_m "ex:") folioApexExpandMod_names_nodup
  have hnd8 := renameModule_names_nodup (prefix_injective_m "gl:") folioApexGlueMod_names_nodup
  repeat rw [List.nodup_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨htop_nd, hnd1, hdisj_top "dyn:" (by decide) _⟩,
      hnd2, fun x hx y hy => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hdisj_top "wt:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "wt:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hnd3, fun x hx y hy => by
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hdisj_top "bq:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "bq:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "bq:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hnd4, fun x hx y hy => by
        simp only [List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact hdisj_top "st:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "st:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "st:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "bq:" "st:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hnd5, fun x hx y hy => by
        simp only [List.mem_append] at hx
        rcases hx with (((hx | hx) | hx) | hx) | hx
        · exact hdisj_top "em:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "em:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "em:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "bq:" "em:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "st:" "em:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hnd6, fun x hx y hy => by
        simp only [List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · exact hdisj_top "or:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "or:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "or:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "bq:" "or:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "st:" "or:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "em:" "or:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hnd7, fun x hx y hy => by
        simp only [List.mem_append] at hx
        rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
        · exact hdisj_top "ex:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "ex:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "ex:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "bq:" "ex:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "st:" "ex:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "em:" "ex:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "or:" "ex:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩,
      hnd8, fun x hx y hy => by
        simp only [List.mem_append] at hx
        rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
        · exact hdisj_top "gl:" (by decide) _ x hx y hy
        · exact hdisj_pfx "dyn:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "wt:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "bq:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "st:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "em:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "or:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy
        · exact hdisj_pfx "ex:" "gl:" (by decide) (by decide) (by decide) _ _ x hx y hy⟩

end FolioApexModule

/-- **The apex-or-folio step of Lemma 14.1 (Folio preservation with a fixed apex set, Section 14;
Lemma 11.4):** given the module contracts of the dynamic bounded-treewidth
MSO₂ structure (`DynMSO2Contract`), the linear-time width test (`WidthTestContract`), and the
bounded-width MSO₂ witness query (`BagQueryContract`), constructs one deterministic Word-RAM
module satisfying `FolioApexContract`. -/
public theorem folioApexContract_of_contracts :
    Dyn.DynMSO2Contract → WidthTestContract → Mso.BagQueryContract → FolioApexContract := by
  rintro hDynC hWtC hBqC
  obtain ⟨c_dyn, θ_dyn, e_dyn, d_dyn, _, T_dyn, hc_dyn, hθ_dyn, hT_dyn, _, hbd_dyn,
    m_dyn, dynInit, dynAdd, dynDel, dynFlip, dynQuery, dynFits,
    hnr_dyn, hnd_dyn, _, _, _, _, _, _, hmeets_dyn⟩ := hDynC
  obtain ⟨C_wt, θ_wt, e_wt, d_wt, _, T_wt, hC_wt, hθ_wt, hT_wt, _, hbd_wt,
    m_wt, wtEntry, wtFits, hnr_wt, hnd_wt, _, _, hmeets_wt⟩ := hWtC
  obtain ⟨C_bq, θ_bq, e_bq, d_bq, _, T_bq, hC_bq, hθ_bq, hT_bq, _, hbd_bq,
    m_bq, bqEntry, bqFits, hnr_bq, hnd_bq, _, _, hmeets_bq⟩ := hBqC
  refine ⟨folioApexBudget c_dyn C_wt C_bq,
    folioApexWidthBound,
    folioApexBoundTime,
    folioApexThreshold θ_dyn θ_wt θ_bq,
    folioApexBudgetExp e_dyn e_wt e_bq,
    folioApexFitsDegree d_dyn d_wt d_bq,
    folioApexFitsCost T_dyn T_wt T_bq,
    folioApexBudget_almostLinear hc_dyn hC_wt hC_bq,
    folioApexWidthBound_computable,
    folioApexBoundTime_computable,
    folioApexThreshold_computable hθ_dyn hθ_wt hθ_bq,
    folioApexFitsCost_almostLinear hT_dyn hT_wt hT_bq,
    folioApexBudget_le_pow hbd_dyn hbd_wt hbd_bq,
    FolioApexModule.folioApexMod m_dyn dynInit dynAdd dynDel dynFlip dynQuery dynFits
      m_wt wtEntry wtFits m_bq bqEntry bqFits,
    "folioApexMainEntry", "folioApexBoundEntry", "folioApexFitsEntry",
    FolioApexModule.folioApexMod_noRand hnr_dyn hnr_wt hnr_bq
      dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits,
    FolioApexModule.folioApexMod_names_nodup hnd_dyn hnd_wt hnd_bq
      dynInit dynAdd dynDel dynFlip dynQuery dynFits wtEntry wtFits bqEntry bqFits,
    ?_, ?_, ?_, ?_⟩
  · simp [FolioApexModule.folioApexMod, FolioApexModule.folioApexDriverMod, Module.names]
  · simp [FolioApexModule.folioApexMod, folioApexFitsMod, Module.names]
  · simp [FolioApexModule.folioApexMod, folioApexFitsMod, Module.names]
  · intro w P idx hPl
    -- Extract `Placed` for every constituent module
    have hPl_drv : FolioApexModule.folioApexDriverMod.Placed P idx :=
      fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb])
    have hPl_fits : (folioApexFitsMod "em:folioApexWramPair" "em:folioApexWramPairCapped" "em:folioApexLoadWidthCode"
        "em:folioApexLoadDynLenCode" "em:folioApexLoadDynWordCode" "em:folioApexLoadBagLenCode" "em:folioApexLoadBagWordCode"
        "em:folioApexEvalCodeCapped" "em:folioApexEvalCodeDoubling" "em:folioApexEmitCodeListCapped"
        ("dyn:" ++ dynFits) ("wt:" ++ wtFits) ("bq:" ++ bqFits)).Placed P idx :=
      fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb])
    have hPl_sw : (folioApexSweepMod ("dyn:" ++ dynInit) ("dyn:" ++ dynAdd) ("dyn:" ++ dynDel)
        ("dyn:" ++ dynFlip) ("dyn:" ++ dynQuery)).Placed P idx :=
      fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb])
    have hPl_xt : (folioApexExitMod ("wt:" ++ wtEntry) ("bq:" ++ bqEntry) "ex:folioApexExpandApexModel").Placed P idx :=
      fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb])
    have hPl_cb : (folioApexCompBuildMod "st:incBuild" "st:simpleShadow").Placed P idx :=
      fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb])
    have hPl_dyn : m_dyn.Placed P (idx ∘ ("dyn:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_wt : m_wt.Placed P (idx ∘ ("wt:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_bq : m_bq.Placed P (idx ∘ ("bq:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_st : FolioApexModule.folioApexStdMod.Placed P (idx ∘ ("st:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_em : folioApexParamEmitMod.Placed P (idx ∘ ("em:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_or : folioApexOrderMod.Placed P (idx ∘ ("or:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_ex : folioApexExpandMod.Placed P (idx ∘ ("ex:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    have hPl_gl : folioApexGlueMod.Placed P (idx ∘ ("gl:" ++ ·)) :=
      placed_of_renameModule (fun n b hb => hPl n b (by simp [FolioApexModule.folioApexMod, hb]))
    -- Unpack contract specs
    obtain ⟨hDyn_ops, hDyn_fits⟩ := hmeets_dyn w P (idx ∘ ("dyn:" ++ ·)) hPl_dyn
    obtain ⟨hWt_entry, hWt_fits⟩ := hmeets_wt w P (idx ∘ ("wt:" ++ ·)) hPl_wt
    obtain ⟨hBq_entry, hBq_fits⟩ := hmeets_bq w P (idx ∘ ("bq:" ++ ·)) hPl_bq
    -- Unpack standard, parameter-emitter, order, expand, glue, exit, sweep, comp-build specs
    have hPl_arr : arrayMod.Placed P (idx ∘ ("st:" ++ ·)) :=
      fun n b hb => hPl_st n b (by simp [FolioApexModule.folioApexStdMod, hb])
    have hPl_inc : incMod.Placed P (idx ∘ ("st:" ++ ·)) :=
      fun n b hb => hPl_st n b (by simp [FolioApexModule.folioApexStdMod, hb])
    have hPl_sh : simpleShadowMod.Placed P (idx ∘ ("st:" ++ ·)) :=
      fun n b hb => hPl_st n b (by simp [FolioApexModule.folioApexStdMod, hb])
    have hInc : 1 < 2 ^ w → Meets w P (idx "st:incBuild")
        ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m) := fun hw =>
      incBuild_meets hw
        (hPl_inc.get (n := "incBuild") (b := fun j => incBuild (j "incCount") (j "prefixSums") (j "incFill"))
          (by simp [incMod]))
        (incCount_meets hw (hPl_inc.get (n := "incCount") (b := fun _ => incCount) (by simp [incMod])))
        (prefixSums_meets (arrayMod_get hPl_arr (by simp [arrayMod])))
        (incFill_meets hw (hPl_inc.get (n := "incFill") (b := fun _ => incFill) (by simp [incMod])))
    have hShad : 1 < 2 ^ w → Meets w P (idx "st:simpleShadow")
        ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m) := fun hw =>
      simpleShadow_meets hw
        (hPl_sh.get (n := "simpleShadow") (b := fun j => simpleShadow (j "shadowScan"))
          (by simp [simpleShadowMod]))
        (shadowScan_meets hw (hPl_sh.get (n := "shadowScan") (b := fun _ => shadowScan)
          (by simp [simpleShadowMod])))
    obtain ⟨hPairCap, hPair, hEvalCap, hLoadW, hLoadDL, hLoadDW, hLoadBL, hLoadBW,
        hEvalDblW, _, hEmitCapD, hEmitCapB, _, _⟩ := folioApexParamEmitMod_meets (w := w) hPl_em
    have hPrepSw := folioApexOrderMod_meets (w := w) hPl_or
    have hExp := folioApexExpandMod_meets (w := w) hPl_ex
    have hGlue := folioApexGlueMod_meets (w := w) hPl_gl
    have hCopy := folioApexCopyWords_meets (w := w)
      (hPl_gl.get (n := "folioApexCopyWords") (b := fun _ => folioApexCopyWords) (by simp [folioApexGlueMod]))
    obtain ⟨hMarkEx, hCompFin⟩ := folioApexExitMod_meets (w := w) hPl_xt hWt_entry
      (fun p => hBq_entry _ _ _ _ (apexGridBagFormula p)) hExp
    have hSweep : ∀ ctx : FolioApexCompCtx,
        Meets w P (idx "folioApexSweepLoop") (folioApexSweepLoopSpec w ctx
          (c_dyn (ctx.kDyn, ctx.a + 1, (folioApexFormula ctx.p ctx.a ctx.d).encode))) := fun ctx => by
      obtain ⟨Rep, _, hRepBlk, hI, hA, hD, hF, hQ⟩ :=
        hDyn_ops ctx.kDyn (ctx.a + 1) (folioApexFormula ctx.p ctx.a ctx.d)
          (folioApexFormula_isOneFreeVertex ctx.p ctx.a ctx.d)
      exact folioApexSweepMod_meets hPl_sw hRepBlk hI hA hD hF hQ
    -- Assemble `folioApexPrepGlobal` & `folioApexBuildCompGraph` (under `1 < 2 ^ w`):
    have hPrepG : 1 < 2 ^ w → Meets w P (idx "folioApexPrepGlobal") (folioApexPrepGlobalSpec w) := fun hw1 =>
      (folioApexCompBuildMod_meets hPl_cb (hInc hw1) (hShad hw1)).1
    have hBuildC : 1 < 2 ^ w → Meets w P (idx "folioApexBuildCompGraph") (folioApexBuildCompGraphSpec w) := fun hw1 =>
      (folioApexCompBuildMod_meets hPl_cb (hInc hw1) (hShad hw1)).2
    -- Assemble the 6 driver procedures:
    have hEmitListD := FolioApexModule.folioApexEmitListDoubling_meets (w := w)
      folioApexDynLenCode folioApexDynWordCode folioApexDynLenCode_eval folioApexDynWordCode_eval
      (hPl_drv.get (n := "folioApexEmitListDoubling") (b := fun j => FolioApexModule.folioApexEmitListDoubling (j "em:folioApexEmitCodeListCapped"))
        (by simp [FolioApexModule.folioApexDriverMod])) hEmitCapD
    have hEmitListB := FolioApexModule.folioApexEmitListDoubling_meets (w := w)
      folioApexBagLenCode folioApexBagWordCode folioApexBagLenCode_eval folioApexBagWordCode_eval
      (hPl_drv.get (n := "folioApexEmitListDoubling") (b := fun j => FolioApexModule.folioApexEmitListDoubling (j "em:folioApexEmitCodeListCapped"))
        (by simp [FolioApexModule.folioApexDriverMod])) hEmitCapB
    have hEmitAll := FolioApexModule.folioApexEmitAllParams_meets (w := w)
      (hPl_drv.get (n := "folioApexEmitAllParams") (b := fun j =>
        FolioApexModule.folioApexEmitAllParams (j "em:folioApexWramPair") (j "em:folioApexLoadWidthCode") (j "em:folioApexEvalCodeDoubling")
          (j "em:folioApexLoadDynLenCode") (j "em:folioApexLoadDynWordCode")
          (j "em:folioApexLoadBagLenCode") (j "em:folioApexLoadBagWordCode") (j "folioApexEmitListDoubling"))
        (by simp [FolioApexModule.folioApexDriverMod]))
      hPair hLoadW hEvalDblW hLoadDL hLoadDW hLoadBL hLoadBW hEmitListD hEmitListB
    have hRunOne := FolioApexModule.folioApexRunOneComp_meets (w := w)
      (hPl_drv.get (n := "folioApexRunOneComp") (b := fun j =>
        FolioApexModule.folioApexRunOneComp (j "folioApexBuildCompGraph") (j "st:incBuild") (j "or:folioApexPrepareSweep")
          (j "folioApexSweepLoop") (j "folioApexMarkerExit") (j "folioApexCompFinish"))
        (by simp [FolioApexModule.folioApexDriverMod]))
      hBuildC hInc hPrepSw hSweep hMarkEx hCompFin
    have hCompLoop := FolioApexModule.folioApexCompLoop_meets (w := w)
      (hPl_drv.get (n := "folioApexCompLoop") (b := fun j => FolioApexModule.folioApexCompLoop (j "folioApexRunOneComp"))
        (by simp [FolioApexModule.folioApexDriverMod])) hRunOne
    have hPackTds := FolioApexModule.folioApexPackTds_meets (w := w)
      (hPl_drv.get (n := "folioApexPackTds") (b := fun j => FolioApexModule.folioApexPackTds (j "gl:folioApexCopyWords"))
        (by simp [FolioApexModule.folioApexDriverMod])) hCopy
    have hMain := FolioApexModule.folioApexMainEntry_meets (w := w)
      (hPl_drv.get (n := "folioApexMainEntry") (b := fun j =>
        FolioApexModule.folioApexMainEntry (j "folioApexEmitAllParams") (j "folioApexPrepGlobal")
          (j "folioApexCompLoop") (j "folioApexPackTds") (j "gl:folioApexGlueAnswer"))
        (by simp [FolioApexModule.folioApexDriverMod]))
      hEmitAll hPrepG hCompLoop hPackTds hGlue
    -- Assemble `folioApexBoundEntry` and `folioApexFitsEntry`:
    have hBound := folioApexBoundEntry_meets (w := w)
      (hPl_fits.get (n := "folioApexBoundEntry") (b := fun j =>
        folioApexBoundEntry (j "em:folioApexWramPair") (j "em:folioApexLoadWidthCode") (j "em:folioApexEvalCodeDoubling"))
        (by simp [folioApexFitsMod]))
      hPair hLoadW hEvalDblW
    have hFits := folioApexFitsEntry_meets (w := w)
      (hPl_fits.get (n := "folioApexFitsEntry") (b := fun j =>
        folioApexFitsEntry (j "em:folioApexWramPairCapped") (j "em:folioApexLoadWidthCode")
          (j "em:folioApexLoadDynLenCode") (j "em:folioApexLoadDynWordCode")
          (j "em:folioApexLoadBagLenCode") (j "em:folioApexLoadBagWordCode")
          (j "em:folioApexEvalCodeCapped") (j "em:folioApexEmitCodeListCapped")
          (j ("dyn:" ++ dynFits)) (j ("wt:" ++ wtFits)) (j ("bq:" ++ bqFits)) folioApexMinBase)
        (by simp [folioApexFitsMod]))
      hPairCap hLoadW hLoadDL hLoadDW hLoadBL hLoadBW hEvalCap hEmitCapD hEmitCapB
      hDyn_fits hWt_fits hBq_fits
    exact ⟨hMain, hBound, hFits⟩

end

end MinorDecomp
