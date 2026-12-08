module

public import MinorDecomp.Folio.RootedMinorRecFullMath
public import MinorDecomp.Folio.RootedMinorCliqueAlgo
public import MinorDecomp.Folio.RootedMinorRecValAlgo
public import MinorDecomp.Folio.LiftAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 14.1 Model-Mode Recursion Parts (`RootedMinorRecFullParts`)

Provides the base-case and preparation Word-RAM sub-procedures for the full model-mode
recursion of **Lemma 14.1 (`RootedMinor`)**:

1. `compactPhase1FullSpec` / `compactPhase1Full_meets`: stronger specification of the existing
   `compactPhase1` procedure preserving `Wram.inducedOrigV G M_1` and `Wram.inducedOrigE G M_1`
   (needed zero-copy by Lemma 14.2 lifting).
2. `rmFullBaseProg` / `rmFullBase_meets`: base case `a = 0`, calling `rmSolveRowsOrCliqueProg`
   with `h = max 2 d`, `groupSize = 1`, `g = h`.
3. `rmFullWriteArrsProg` / `rmFullWriteArrs_meets`: writes the 22-word `RmModArrs` pointer
   table at `arrs` and the 6-word state block `stPtr[0..5]`.
4. `rmFullPrep1Prog` / `rmFullPrep1_meets`: runs `compactPhase1` (full spec) and `compactBucket`,
   preserving `origV` and `origE`.
5. `rmFullPrep2Prog` / `rmFullPrep2_meets`: allocates all model-mode arrays on the bump heap,
   copies `C_R.edges → outE` and `origE → eOrig`, and initializes `RmModArrs` and `stPtr`.
6. `rmFullPrepProg` / `rmFullPrep_meets` and `rmFullPrep_collapse_block`: combines prep1,
   `buildNamedX`, and prep2, and collapses the entire `[h1, hp0)` region after lifting.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 0: Small separation-logic helpers -/

private lemma free_split_rf (a n m : ℕ) :
    Assn.free a (n + m) = Assn.free a n * Assn.free (a + n) m := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_split4_rf (a n1 n2 n3 n4 : ℕ) :
    Assn.free a (n1 + n2 + n3 + n4) =
      Assn.free a n1 * Assn.free (a + n1) n2 * Assn.free (a + n1 + n2) n3 *
        Assn.free (a + n1 + n2 + n3) n4 := by
  have h1 : n1 + n2 + n3 + n4 = n1 + (n2 + (n3 + n4)) := by wr_omega
  rw [h1, free_split_rf, free_split_rf, free_split_rf]
  simp only [mul_assoc, Nat.add_assoc]

private lemma block_merge_rf {a n m b : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma pt_le_block_rf (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using Assn.list_le_block (a := a) (l := [v]) rfl

private lemma free_two_rf (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate_succ]

/-! ## Section 1: Stronger spec of `compactPhase1` preserving `origV` and `origE` -/

/-- Stronger specification of `compactPhase1` preserving `Wram.inducedOrigV G M_1` and
`Wram.inducedOrigE G M_1` at `h2 + 2 + 2*G.m` and `h2 + 2 + 2*G.m + G.n`. -/
def compactPhase1FullSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, M_1, h1) args => ⨆ (g : ℕ) (mPtr : ℕ),
    let C_R := Wram.inducedGraph G M_1
    ⌜args = [g, G.n, G.m, mPtr, h1] ∧
      G.IsValid ∧ M_1.length = G.n ∧
      g + G.encode.length < 2 ^ w ∧
      h1 + phase1Space G.n G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list g G.encode *
    Assn.list mPtr M_1 *
    Assn.free h1 (phase1Space G.n G.m) *
    $ (phase1Cost G.n G.m C_R.n : ℤ)
  post := fun (G, M_1, h1) args v => ⨆ (g : ℕ) (mPtr : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let origE := Wram.inducedOrigE G M_1
    let embRList := embRListStep origV G.n C_R.n
    let u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
    let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
    let h2 := h1 + u_inc
    let h3 := h2 + u_ind
    let h4 := h3 + G.n
    ⌜args = [g, G.n, G.m, mPtr, h1] ∧
      Wram.IsCompOff G (Wram.markSet M_1) v L N ∧
      start N v ≤ G.m + G.m⌝ *
    Assn.list g G.encode *
    Assn.list mPtr M_1 *
    Assn.block h1 u_inc *
    (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
    Assn.list (h2 + 2) (edgeCells C_R.edges) *
    Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
    Assn.list (h2 + 2 + (G.m + G.m)) origV *
    Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
    Assn.list (h2 + 2 + (G.m + G.m) + G.n) origE *
    Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
    Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n *
    Assn.list h3 embRList *
    Assn.list h4 L *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) v N *
    Assn.block (h4 + G.n + (v + 1)) (G.n - v) *
    Assn.block (h4 + G.n + G.n + 1 + start N v) (G.m + G.m - start N v) *
    Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)

theorem compactPhase1Full_meets {w : ℕ} {p : Program} {f incP indP embP compOffP : ℕ}
    (hp_proc : p.procs[f]? = some (compactPhase1 incP indP embP compOffP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hind : Meets w p indP ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hemb : Meets w p embP ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hcompOff : Meets w p compOffP ((Wram.compOffSpec w).withCost fun x _ => Wram.compOffCost x.1.n x.1.m)) :
    Meets w p f (compactPhase1FullSpec w) := by
  sep_enter ⟨G, M_1, h1⟩ with hG hM_len hgFit hh1Fit hw2
  have hg2 : g + 1 + 1 < 2 ^ w := by
    have := graph_encode_length G; wr_linarith only [this, hgFit]
  let u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  let u_emb := G.n
  let u_off := G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1
  have hsp : phase1Space G.n G.m = u_inc + u_ind + u_emb + u_off := rfl
  sep_apply (congrArg (Assn.free h1) hsp)
  sep_apply free_split4_rf h1 u_inc u_ind u_emb u_off
  apply SE.pull_free_to_tank (a := h1) (n := u_inc)
  sep_apply (show Assn.tank h1 u_inc = Assn.tank h1 (u_inc + 0) by simp)
  sep_step from (G, 0) -- h2 := incP(g, h1)
  have hh2_eq : h2 = h1 + u_inc := by simp only [u_inc]; wr_linarith only [hh2]
  sep_apply (congrArg (fun a => Assn.free a u_ind) hh2_eq.symm)
  apply SE.pull_free_to_tank (a := h2) (n := u_ind)
  sep_apply (show Assn.tank h2 u_ind = Assn.tank h2 (u_ind + 0) by simp)
  sep_step from (G, M_1, 0) -- h3 := indP(g, mPtr, h2)
  have hh3_eq : h3 = h2 + u_ind := by simp only [u_ind]; wr_linarith only [hh3]
  generalize hCR_def : Wram.inducedGraph G M_1 = C_R
  generalize hov_def : Wram.inducedOrigV G M_1 = origV
  generalize hoe_def : Wram.inducedOrigE G M_1 = origE
  have hCR_n_le : C_R.n ≤ G.n := hCR_def ▸ Wram.subOrigV_length_le G.n _
  have hov_len : origV.length = C_R.n := by rw [← hov_def, ← hCR_def]; rfl
  have hov_lt : ∀ v ∈ origV, v < G.n := fun v hv =>
    (Wram.mem_subOrigV_iff.mp (hov_def ▸ hv)).1
  have hov_lt_idx : ∀ i < origV.length, origV.getD i 0 < G.n := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hov_lt _ (List.getElem_mem hi)
  unfold Wram.subGraphAssn
  sep_apply Wram.list_encode_eq h2 C_R
  sep_step -- crN := mem[h2]
  sep_step -- ov := h2 + 2 + m + m
  have hov_addr : ov = h2 + 1 + 1 + (G.m + G.m) := by wr_linarith only [hov]
  sep_apply (show Assn.free (h1 + u_inc + u_ind) u_emb = Assn.list h3 (List.replicate G.n 0) by
    rw [hh3_eq, hh2_eq]; rfl)
  sep_apply (congrArg (fun a => Assn.list a origV) hov_addr.symm)
  sep_step from (origV, G.n) -- d1 := embP(ov, crN, h3)
  sep_apply (congrArg (fun a => Assn.list a origV) hov_addr)
  sep_step -- h4 := h3 + n
  have hh4_eq : h4 = h1 + u_inc + u_ind + u_emb := by
    simp only [u_emb]; wr_linarith only [hh4, hh3_eq, hh2_eq]
  sep_apply Wram.incAssn_eq h1 (h1 + G.n + 1) (h1 + G.n + 1 + (G.m + G.m)) G
  sep_apply (congrArg (fun a => Assn.free a u_off) hh4_eq.symm)
  apply SE.pull_free_to_tank (a := h4) (n := u_off)
  unfold Wram.compOffSpec Wram.compOffAssn at hcompOff
  sep_step from (G, M_1, 0) with hComp hstartN -- numC := compOffP(...)
  sep_apply (Wram.incAssn_eq h1 (h1 + G.n + 1) (h1 + G.n + 1 + (G.m + G.m)) G).symm
  sep_apply incAssn_le_block hG
  have hcr_ok : (u_inc : ℤ) + (u_ind : ℤ) + (u_off : ℤ) +
      (Wram.incBuildCost G.n G.m : ℤ) + (Wram.inducedSubgraphCost G.n G.m : ℤ) +
      ((40 * origV.length + 20 : ℕ) : ℤ) + (Wram.compOffCost G.n G.m : ℤ) + 60 ≤
      (phase1Cost G.n G.m C_R.n : ℤ) := by
    rw [hov_len]; unfold phase1Cost; dsimp only [u_inc, u_ind, u_off]; push_cast; wr_linarith
  have hstart_le : start N numC ≤ G.m + G.m := by wr_omega
  have hh3_full : h3 = h1 + u_inc + u_ind := by wr_linarith only [hh2_eq, hh3_eq]
  sep_apply (congrArg (fun a => (a ↦ C_R.n)) hh2_eq)
  sep_apply (congrArg (fun a => (a + 1 ↦ C_R.m)) hh2_eq)
  sep_apply (congrArg (fun a => Assn.list (a + 2) (edgeCells C_R.edges)) hh2_eq)
  sep_apply (congrArg (fun a => Assn.block (a + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m))) hh2_eq)
  sep_apply (congrArg (fun a => Assn.list (a + 2 + (G.m + G.m)) origV) hh2_eq)
  sep_apply (congrArg (fun a => Assn.block (a + 2 + (G.m + G.m) + origV.length) (G.n - origV.length)) hh2_eq)
  sep_apply (congrArg (fun a => Assn.list (a + 2 + (G.m + G.m) + G.n) origE) hh2_eq)
  sep_apply (congrArg (fun a => Assn.block (a + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length)) hh2_eq)
  sep_apply (congrArg (fun a => Assn.block (a + 2 + (G.m + G.m) + G.n + G.m) G.n) hh2_eq)
  sep_apply (congrArg (fun a => Assn.list a (embRListStep origV G.n origV.length)) hh3_full)
  sep_apply (congrArg (fun a => Assn.list a L) hh4_eq)
  sep_apply (congrArg (fun a => Assn.adj (a + G.n) (a + G.n + G.n + 1) numC N) hh4_eq)
  sep_apply (congrArg (fun a => Assn.block (a + G.n + (numC + 1)) (G.n - numC)) hh4_eq)
  sep_apply (congrArg (fun a => Assn.block (a + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) hh4_eq)
  sep_apply (congrArg (fun a => Assn.block (a + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)) hh4_eq)
  sep_step -- return numC
  · rw [hov_len, hov_def, hCR_def]
  · rw [hCR_def, hov_def, hoe_def, hov_len]
    dsimp only [u_inc, u_ind] at hcr_ok ⊢
    sep_entail

/-! ## Section 2: Base case `a = 0` (`rmFullBaseProg`) -/

/-- Base case (`a = 0`) of model-mode `RootedMinor`: runs `rmSolveRowsOrCliqueProg` with
`h = max 2 d`, `groupSize = 1`, `g = h`, returning `v`. -/
wram_def rmFullBaseProg (max2P solveP : ℕ) (d, g, xPtr, hp) {
  h := max2P(2, d)
  v := solveP(g, 0, xPtr, d, h, 1, h, hp)
  return v
}

def rmFullBaseSpec (w : ℕ) (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ)
    (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec (ℕ × Graph × ℕ) where
  pre := fun (d, G, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
    ⌜args = [d, g, xPtr, hp] ∧
      G.IsValid ∧ g + G.encode.length < 2 ^ w ∧
      xPtr < 2 ^ w ∧ hp + T_full (0, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr ([] : List ℕ) *
    Assn.free hp (T_full (0, d) G.size + r) * $ ((T_full (0, d) G.size - 20 : ℕ) : ℤ)
  post := fun (d, G, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ)
      (entries : List (ConcreteRow × RowWitness)),
    let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
    ⌜args = [d, g, xPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + (encodeFolioTable entries).length ≤ v ∧
      v ≤ hp + T_full (0, d) G.size ∧
      ∃ hnd : ([] : List ℕ).Nodup, IsFolioTable G [] hnd d entries⌝ *
    Assn.list g G.encode * Assn.list xPtr ([] : List ℕ) *
    (hp ↦ outPtr) * (hp + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr (encodeFolioTable entries) *
    Assn.block (outPtr + (encodeFolioTable entries).length) (v - (outPtr + (encodeFolioTable entries).length)) *
    Assn.free v r

theorem rmFullBase_meets {w : ℕ} {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {prog : Program} {fIdx max2P solveP : ℕ}
    (hproc : prog.procs[fIdx]? = some (rmFullBaseProg max2P solveP))
    (hmax2 : Meets w prog max2P ((rmMax2Spec w).withCost fun _ _ => 30))
    (hsolve : Meets w prog solveP ((rmSolveRowsOrCliqueSpec w T_roc C_gf).withCost fun x _ =>
      rmSolveRowsOrCliqueCost T_roc C_gf x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.1.n x.1.size)) :
    Meets w prog fIdx (rmFullBaseSpec w f C_gf T_eb T_tc tLb C_roc) := by
  sep_enter ⟨d, G, r⟩ with hG hgW hxW hhpW
  wr_set T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
  wr_set h0 := max 2 d
  have hbase := rmFullRecBudget_base_ge (f := f) (C_gf := C_gf) (T_eb := T_eb)
    (T_tc := T_tc) (tLb := tLb) hroc_al d G.size
  wr_set locC := rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d)
  wr_set tR := T_roc (h0, 0, d) G.size
  have hT_ge : locC * (G.size + 1) + 125 * tR ≤ T_full (0, d) G.size := hbase
  have hloc_le_T : locC * (G.size + 1) ≤ T_full (0, d) G.size := le_trans (Nat.le_add_right _ _) hT_ge
  have hloc_ge_self : locC ≤ locC * (G.size + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hlocW : locC < 2 ^ w := by wr_omega
  have hloc_ge_parts :
      50000 ≤ locC ∧
      rmFullJScale f 0 d * (rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) +
        rmCliqueCostConst C_gf 0 d (rmFullHMax f 0 d) (rmFullHMax f 0 d)) + 50000 ≤ locC ∧
      200 * (rmFullHMax f 0 d * rmFullHMax f 0 d) + 50000 ≤ locC ∧
      gfNumRowsBound 0 d + 2 ^ ((0 + d) * (0 + d)) + 50000 ≤ locC ∧
      gfRowTblBound 0 d + 50000 ≤ locC ∧
      500 * ((0 + d) * (0 + d)) + 500 * (0 + d) + 50000 ≤ locC := by
    dsimp only [locC]; simp only [rmFullLocalLinConst]
    generalize (2 ^ ((0 + d) * (0 + d))) = pow2
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  have htRW : tR + 2 < 2 ^ w := by wr_omega
  have hh0_le : h0 ≤ rmFullHMax f 0 d := by
    simp only [h0, rmFullHMax, Nat.zero_add, mul_zero, max_eq_left (Nat.zero_le 1), mul_one]; wr_omega
  have hGn_le : G.n ≤ G.size := by unfold Graph.size; wr_omega
  have hGm_le : G.m ≤ G.size := by unfold Graph.size; wr_omega
  have hJS_ge : 1 ≤ rmFullJScale f 0 d := by unfold rmFullJScale; wr_omega
  have hct_sp : cliqueToTableSpace C_gf 0 d h0 G.n G.size ≤
      rmCliqueSpaceConst C_gf 0 d h0 * (G.size + 1) :=
    cliqueToTableSpace_le_const C_gf 0 d h0 G.n G.size hGn_le
  have hct_ct : cliqueToTableCost C_gf 0 d h0 h0 G.n G.size tR ≤
      rmCliqueCostConst C_gf 0 d h0 h0 * (G.size + 1) + 120 * tR :=
    cliqueToTableCost_le_const C_gf 0 d h0 h0 G.n G.size tR hGn_le
  have hcs_le_max : rmCliqueSpaceConst C_gf 0 d h0 ≤ rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) := by
    unfold rmCliqueSpaceConst; dsimp only; gcongr
  have hcc_le_max : rmCliqueCostConst C_gf 0 d h0 h0 ≤
      rmCliqueCostConst C_gf 0 d (rmFullHMax f 0 d) (rmFullHMax f 0 d) := by
    unfold rmCliqueCostConst; dsimp only; gcongr
  have hcs_add_le_loc : rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) + 500 ≤ locC := by
    have h2 : rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) ≤
        rmFullJScale f 0 d * (rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) +
          rmCliqueCostConst C_gf 0 d (rmFullHMax f 0 d) (rmFullHMax f 0 d)) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hJS_ge)
    wr_linarith only [h2, hloc_ge_parts.2.1]
  have hcc_add_le_loc : rmCliqueCostConst C_gf 0 d (rmFullHMax f 0 d) (rmFullHMax f 0 d) + 500 ≤ locC := by
    have h2 : rmCliqueCostConst C_gf 0 d (rmFullHMax f 0 d) (rmFullHMax f 0 d) ≤
        rmFullJScale f 0 d * (rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) +
          rmCliqueCostConst C_gf 0 d (rmFullHMax f 0 d) (rmFullHMax f 0 d)) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hJS_ge)
    wr_linarith only [h2, hloc_ge_parts.2.1]
  have hsp_le : rmSolveRowsOrCliqueSpace T_roc C_gf 0 d h0 h0 G.n G.size ≤ T_full (0, d) G.size := by
    unfold rmSolveRowsOrCliqueSpace
    have hmul : (rmCliqueSpaceConst C_gf 0 d h0 + 2) * (G.size + 1) ≤ locC * (G.size + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : 2 ≤ 2 * (G.size + 1) := by wr_omega
    have hdist : (rmCliqueSpaceConst C_gf 0 d h0 + 2) * (G.size + 1) =
        rmCliqueSpaceConst C_gf 0 d h0 * (G.size + 1) + 2 * (G.size + 1) := by ring
    dsimp only [tR] at hT_ge
    wr_linarith only [hct_sp, hmul, h2, hdist, hT_ge]
  have hct_le : rmSolveRowsOrCliqueCost T_roc C_gf 0 d h0 h0 G.n G.size + 80 ≤ T_full (0, d) G.size - 20 := by
    unfold rmSolveRowsOrCliqueCost
    have h200 : 220 ≤ 500 * (G.size + 1) := by wr_omega
    have hmul : (rmCliqueCostConst C_gf 0 d h0 h0 + 500) * (G.size + 1) ≤ locC * (G.size + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have hdist : (rmCliqueCostConst C_gf 0 d h0 h0 + 500) * (G.size + 1) =
        rmCliqueCostConst C_gf 0 d h0 h0 * (G.size + 1) + 500 * (G.size + 1) := by ring
    dsimp only [tR] at hct_ct hT_ge
    wr_omega
  have hw_bds : h0 * h0 + 4 < 2 ^ w ∧ 2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
      2 * (0 + d) * (0 + d) + 4 * (0 + d) + 10 < 2 ^ w ∧
      (allCanonicalRowSpecs 0 d).length + 2 ^ ((0 + d) * (0 + d)) + 2 < 2 ^ w ∧
      (rowTable 0 d).length + 2 < 2 ^ w ∧
      C_gf (0, d) * (G.size + 1) + 2 < 2 ^ w ∧ d < 2 ^ w ∧ 2 < 2 ^ w := by
    have h1 := allCanonicalRowSpecs_length_le_bound 0 d
    have h2 := rowTable_length_le_bound 0 d
    have hh0sq : h0 * h0 ≤ rmFullHMax f 0 d * rmFullHMax f 0 d := Nat.mul_le_mul hh0_le hh0_le
    have hCgf_le : C_gf (0, d) ≤ rmCliqueSpaceConst C_gf 0 d (rmFullHMax f 0 d) := by
      unfold rmCliqueSpaceConst; dsimp only; wr_omega
    have hCgf_loc : C_gf (0, d) + 2 ≤ locC := by wr_omega
    have hCgf_mul : C_gf (0, d) * (G.size + 1) + 2 ≤ locC * (G.size + 1) := by
      have hm := Nat.mul_le_mul_right (G.size + 1) hCgf_loc
      have hd : (C_gf (0, d) + 2) * (G.size + 1) = C_gf (0, d) * (G.size + 1) + 2 * (G.size + 1) := by ring
      wr_omega
    have hGn_T : 2 * G.size + 4 ≤ locC * (G.size + 1) := by
      have hm := Nat.mul_le_mul_right (G.size + 1) hloc_ge_parts.1; wr_omega
    have h2d : 2 * (0 + d) * (0 + d) = 2 * ((0 + d) * (0 + d)) := by ring
    wr_omega
  rcases hw_bds with ⟨hh0sqW, h2mW, hGnW, hd2W, hnrW, hrtW, hCgfW, hdW, hw2⟩
  sep_step from (2, d) -- h := max2P(2, d)
  wr_set slack := T_full (0, d) G.size - rmSolveRowsOrCliqueSpace T_roc C_gf 0 d h0 h0 G.n G.size
  have hsp_rem : T_full (0, d) G.size + r =
      rmSolveRowsOrCliqueSpace T_roc C_gf ([] : List ℕ).length d h0 h0 G.n G.size + (slack + r) := by
    dsimp only [slack]; simp only [List.length_nil]; wr_omega
  sep_apply (congrArg (Assn.free hp) hsp_rem)
  have hpre_solve : RmSolveRowsOrCliquePre w T_roc C_gf G [] d h0 1 h0 (slack + r) g xPtr hp :=
    ⟨by dsimp only [h0]; wr_omega, hG, List.nodup_nil, (fun _ h => nomatch h),
      le_rfl, by wr_omega, by simp only [List.length_nil]; dsimp only [h0]; wr_omega,
      (fun M hM => isWellLinkedClique_base0 hM),
      hgW, by simpa using hxW, by dsimp only [slack]; simp only [List.length_nil]; wr_omega,
      htRW, hh0sqW, hh0sqW, h2mW, hGnW,
      by simpa using hd2W, by simpa using hnrW, by simpa using hrtW, by simpa using hCgfW⟩
  sep_step from (G, ([] : List ℕ), d, h0, 1, h0, slack + r)
    with hout_lo hout_hi hv_le hft -- v := solveP(...)
  sep_apply (show Assn.free v (slack + r) = Assn.free v r * Assn.free (v + r) slack by
    rw [Nat.add_comm slack r, free_split_rf])
  sep_apply (show Assn.free (v + r) slack ≤ Assn.gc from (Assn.noDebt_list _ _).le_gc)
  have hv_le_T : v ≤ hp + T_full (0, d) G.size := by wr_omega
  sep_step -- return v

/-! ## Section 3: Writing `RmModArrs` (22 words) and `stPtr[0..5]` (6 words) -/

/-- Writes the first 11 words of `RmModArrs` (`e..stPtr`) at `arrs[0..10]`. -/
wram_def rmFullWriteArrs1Prog
    (arrs, e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr) {
  mem[arrs] := e
  mem[arrs + 1] := noff
  mem[arrs + 2] := nlist
  mem[arrs + 3] := voff
  mem[arrs + 4] := vlist
  mem[arrs + 5] := eoff
  mem[arrs + 6] := elist
  mem[arrs + 7] := lid
  mem[arrs + 8] := embR
  mem[arrs + 9] := outE
  mem[arrs + 10] := stPtr
  return 0
}

structure RmFullWriteArrs1Args where
  arrs : ℕ
  A : RmModArrs

def rmFullWriteArrs1Spec (w : ℕ) : Spec RmFullWriteArrs1Args where
  pre := fun x args =>
    let A := x.A
    ⌜args = [x.arrs, A.e, A.noff, A.nlist, A.voff, A.vlist, A.eoff, A.elist, A.lid, A.embR,
        A.outE, A.stPtr] ∧ x.arrs + 11 < 2 ^ w ∧ 11 < 2 ^ w⌝ *
    Assn.free x.arrs 11
  post := fun x args res =>
    let A := x.A
    ⌜args = [x.arrs, A.e, A.noff, A.nlist, A.voff, A.vlist, A.eoff, A.elist, A.lid, A.embR,
        A.outE, A.stPtr] ∧ res = 0⌝ *
    Assn.list x.arrs [A.e, A.noff, A.nlist, A.voff, A.vlist, A.eoff, A.elist, A.lid, A.embR,
        A.outE, A.stPtr]

theorem rmFullWriteArrs1_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some rmFullWriteArrs1Prog) :
    Meets w prog f ((rmFullWriteArrs1Spec w).withCost fun _ _ => 100) := by
  sep_enter x with harrsW hw11
  sep_apply (show Assn.free x.arrs 11 =
      (x.arrs ↦ 0) * (x.arrs + 1 ↦ 0) * (x.arrs + 2 ↦ 0) * (x.arrs + 3 ↦ 0) *
      (x.arrs + 4 ↦ 0) * (x.arrs + 5 ↦ 0) * (x.arrs + 6 ↦ 0) * (x.arrs + 7 ↦ 0) *
      (x.arrs + 8 ↦ 0) * (x.arrs + 9 ↦ 0) * (x.arrs + 10 ↦ 0) by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (x.arrs ↦ x.A.e) * (x.arrs + 1 ↦ x.A.noff) * (x.arrs + 2 ↦ x.A.nlist) *
      (x.arrs + 3 ↦ x.A.voff) * (x.arrs + 4 ↦ x.A.vlist) * (x.arrs + 5 ↦ x.A.eoff) *
      (x.arrs + 6 ↦ x.A.elist) * (x.arrs + 7 ↦ x.A.lid) * (x.arrs + 8 ↦ x.A.embR) *
      (x.arrs + 9 ↦ x.A.outE) * (x.arrs + 10 ↦ x.A.stPtr) =
      Assn.list x.arrs [x.A.e, x.A.noff, x.A.nlist, x.A.voff, x.A.vlist, x.A.eoff, x.A.elist,
        x.A.lid, x.A.embR, x.A.outE, x.A.stPtr] by
    simp [Assn.list, mul_assoc])
  sep_step

/-- Computes the bump-allocated array pointers `vOwner..tblData` and `hp0`, writes `arrs[11..21]`
and `stPtr[0..5]`, and returns `hp0`. -/
wram_def rmFullWriteArrs2Prog
    (arrs, stPtr, outE, capV, capE, numC, portsCap, origVCap, tblCap, crN, crM) {
  p := outE + capE + capE
  mem[arrs + 11] := p
  p := p + capV
  mem[arrs + 12] := p
  p := p + capE + capE
  mem[arrs + 13] := p
  p := p + capE
  mem[arrs + 14] := p
  p := p + capE
  mem[arrs + 15] := p
  p := p + numC
  mem[arrs + 16] := p
  p := p + numC
  mem[arrs + 17] := p
  p := p + portsCap
  mem[arrs + 18] := p
  p := p + numC + 1
  mem[arrs + 19] := p
  p := p + origVCap
  mem[arrs + 20] := p
  p := p + numC + 1
  mem[arrs + 21] := p
  hp0 := p + tblCap
  mem[stPtr] := crN
  mem[stPtr + 1] := crM
  mem[stPtr + 2] := hp0
  mem[stPtr + 3] := 0
  mem[stPtr + 4] := 0
  mem[stPtr + 5] := 0
  return hp0
}

structure RmFullWriteArrs2Args where
  arrs : ℕ
  A : RmModArrs
  capV : ℕ
  capE : ℕ
  numC : ℕ
  portsCap : ℕ
  origVCap : ℕ
  tblCap : ℕ
  crN : ℕ
  crM : ℕ
  hp0 : ℕ

def rmFullWriteArrs2Spec (w : ℕ) : Spec RmFullWriteArrs2Args where
  pre := fun x args =>
    let A := x.A
    ⌜args = [x.arrs, A.stPtr, A.outE, x.capV, x.capE, x.numC, x.portsCap, x.origVCap, x.tblCap,
        x.crN, x.crM] ∧
      A.vOwner = A.outE + (x.capE + x.capE) ∧ A.eSup = A.vOwner + x.capV ∧
      A.eLocU = A.eSup + x.capE + x.capE ∧ A.eLocV = A.eLocU + x.capE ∧
      A.repN = A.eLocV + x.capE ∧ A.repPrivOff = A.repN + x.numC ∧
      A.portsData = A.repPrivOff + x.numC ∧ A.origVOff = A.portsData + x.portsCap ∧
      A.origVData = A.origVOff + (x.numC + 1) ∧ A.tblOff = A.origVData + x.origVCap ∧
      A.tblData = A.tblOff + (x.numC + 1) ∧ A.tblData + x.tblCap = x.hp0 ∧
      x.arrs + 22 < 2 ^ w ∧ A.stPtr + 6 < 2 ^ w ∧ x.hp0 < 2 ^ w ∧ 22 < 2 ^ w⌝ *
    Assn.free (x.arrs + 11) 11 * Assn.free A.stPtr 6
  post := fun x args res =>
    let A := x.A
    ⌜args = [x.arrs, A.stPtr, A.outE, x.capV, x.capE, x.numC, x.portsCap, x.origVCap, x.tblCap,
        x.crN, x.crM] ∧ res = x.hp0⌝ *
    Assn.list (x.arrs + 11) [A.vOwner, A.eSup, A.eLocU, A.eLocV, A.repN, A.repPrivOff, A.portsData,
        A.origVOff, A.origVData, A.tblOff, A.tblData] *
    (A.stPtr ↦ x.crN) * (A.stPtr + 1 ↦ x.crM) * (A.stPtr + 2 ↦ x.hp0) *
    (A.stPtr + 3 ↦ 0) * (A.stPtr + 4 ↦ 0) * (A.stPtr + 5 ↦ 0)

theorem rmFullWriteArrs2_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some rmFullWriteArrs2Prog) :
    Meets w prog f ((rmFullWriteArrs2Spec w).withCost fun _ _ => 200) := by
  sep_enter x with hvO heS heU heV hrN hrPO hpD hoVO hoVD htO htD hhp0 harrsW hstW hhpW hw22
  rcases x with ⟨arrs, A, capV, capE, numC, portsCap, origVCap, tblCap, crN, crM, hp0⟩
  dsimp only at hvO heS heU heV hrN hrPO hpD hoVO hoVD htO htD hhp0 harrsW hstW hhpW hw22 ⊢
  sep_apply (show Assn.free A.stPtr 6 =
      (A.stPtr ↦ 0) * (A.stPtr + 1 ↦ 0) * (A.stPtr + 2 ↦ 0) *
      (A.stPtr + 3 ↦ 0) * (A.stPtr + 4 ↦ 0) * (A.stPtr + 5 ↦ 0) by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc])
  sep_apply (show Assn.free (arrs + 11) 11 =
      (arrs + 11 ↦ 0) * (arrs + 12 ↦ 0) * (arrs + 13 ↦ 0) * (arrs + 14 ↦ 0) *
      (arrs + 15 ↦ 0) * (arrs + 16 ↦ 0) * (arrs + 17 ↦ 0) * (arrs + 18 ↦ 0) *
      (arrs + 19 ↦ 0) * (arrs + 20 ↦ 0) * (arrs + 21 ↦ 0) by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc,
      show ∀ k, arrs + 11 + k = arrs + (11 + k) by wr_omega])
  sep_step; sep_step -- vOwner
  sep_step; sep_step -- eSup
  sep_step; sep_step -- eLocU
  sep_step; sep_step -- eLocV
  sep_step; sep_step -- repN
  sep_step; sep_step -- repPrivOff
  sep_step; sep_step -- portsData
  sep_step; sep_step -- origVOff
  sep_step; sep_step -- origVData
  sep_step; sep_step -- tblOff
  sep_step; sep_step -- tblData
  sep_step -- hp0
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- stPtr[0..5]
  have hvals : p = A.vOwner ∧ p + capV = A.eSup ∧ p_1 = A.eLocU ∧ p_1 + capE = A.eLocV ∧
      p_2 = A.repN ∧ p_2 + numC = A.repPrivOff ∧
      p_3 = A.portsData ∧ p_3 + portsCap = A.origVOff ∧
      p_4 = A.origVData ∧ p_4 + origVCap = A.tblOff ∧ p_5 = A.tblData ∧
      p_5 + tblCap = hp0 := by
    refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  sep_apply (show (arrs + 11 ↦ p) * (arrs + 12 ↦ p + capV) * (arrs + 13 ↦ p_1) *
      (arrs + 14 ↦ p_1 + capE) * (arrs + 15 ↦ p_2) *
      (arrs + 16 ↦ p_2 + numC) * (arrs + 17 ↦ p_3) *
      (arrs + 18 ↦ p_3 + portsCap) * (arrs + 19 ↦ p_4) *
      (arrs + 20 ↦ p_4 + origVCap) * (arrs + 21 ↦ p_5) =
      Assn.list (arrs + 11) [A.vOwner, A.eSup, A.eLocU, A.eLocV, A.repN, A.repPrivOff, A.portsData,
        A.origVOff, A.origVData, A.tblOff, A.tblData] by
    rw [hvals.2.1, hvals.1, hvals.2.2.2.1, hvals.2.2.1, hvals.2.2.2.2.2.1, hvals.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.1]
    simp [Assn.list, mul_assoc, show ∀ k, arrs + 11 + k = arrs + (11 + k) by wr_omega])
  sep_apply (congrArg (fun v => (A.stPtr + 2 ↦ v)) hvals.2.2.2.2.2.2.2.2.2.2.2)
  sep_step -- return hp0

/-! ## Section 4: Prep layout definitions & `rmFullPrep1Prog`, `rmFullPrep2Prog`, `rmFullPrepProg` -/

/-- Exact space used by `rmFullPrepProg` from `h1` to `hp0` (given `numC`, `portsCap`, `origVCap`,
`tblCap`). -/
def rmFullPrepSpace (eB n m a numC portsCap origVCap tblCap : ℕ) : ℕ :=
  let capV := n + n * eB
  let capE := m + n * (eB * eB)
  22 + phase1Space n m + bucketSpace n m numC + a + n + 6 + 2 +
  (capE + capE) + capV + capE + capE + capE + capE +
  numC + numC + portsCap + (numC + 1) + origVCap + (numC + 1) + tblCap

/-- Upper bound on `rmFullPrepSpace` independent of `numC`, `portsCap`, `origVCap`. -/
def rmFullPrepSpaceMax (eB n m a tblCap : ℕ) : ℕ :=
  rmFullPrepSpace eB n m a n (m + m) (m + m + n) tblCap

theorem rmFullPrepSpace_le_max {eB n m a numC portsCap origVCap tblCap : ℕ}
    (hnumC : numC ≤ n) (hports : portsCap ≤ m + m) (horigV : origVCap ≤ m + m + n) :
    rmFullPrepSpace eB n m a numC portsCap origVCap tblCap ≤
      rmFullPrepSpaceMax eB n m a tblCap := by
  unfold rmFullPrepSpaceMax rmFullPrepSpace bucketSpace; dsimp only; wr_omega

/-- Computes the canonical `RmModArrs` pointer table at base `h1` for graph `(G.n, G.m)` and
parameters `(a, eB, numC, portsCap, origVCap, tblCap)`. -/
def mkRmFullArrs (g h1 n m a eB numC portsCap origVCap : ℕ) : RmModArrs :=
  let b1 := h1 + 22
  let h2 := b1 + (n + 1 + (m + m) + (m + m))
  let h3 := h2 + (1 + 1 + (m + m) + n + m + n)
  let h4 := h3 + n
  let h5 := b1 + phase1Space n m
  let h6 := h5 + (n + n)
  let h7 := h6 + (numC + 1 + 1 + n)
  let h8 := h7 + (m + m)
  let h9 := h5 + bucketSpace n m numC
  let lidPtr := h9 + a
  let stPtr := lidPtr + n
  let outE := stPtr + 8
  let capV := n + n * eB
  let capE := m + n * (eB * eB)
  let vOwner := outE + (capE + capE)
  let eSup := vOwner + capV
  let eOrig := eSup + capE
  let eLocU := eOrig + capE
  let eLocV := eLocU + capE
  let repN := eLocV + capE
  let repPrivOff := repN + numC
  let portsData := repPrivOff + numC
  let origVOff := portsData + portsCap
  let origVData := origVOff + (numC + 1)
  let tblOff := origVData + origVCap
  let tblData := tblOff + (numC + 1)
  { e := g + 2
    noff := h4 + n
    nlist := h4 + n + n + 1
    voff := h6
    vlist := h6 + numC + 2
    eoff := h8
    elist := h8 + numC + 2
    lid := lidPtr
    embR := h3
    outE := outE
    stPtr := stPtr
    vOwner := vOwner
    eSup := eSup
    eLocU := eLocU
    eLocV := eLocV
    repN := repN
    repPrivOff := repPrivOff
    portsData := portsData
    origVOff := origVOff
    origVData := origVData
    tblOff := tblOff
    tblData := tblData }

/-- Dead scratch blocks from `compactPhase1` + `compactBucket` inside `[h1 + 22, h9)`,
excluding `h2` (which keeps `uPtr = h2 + 2 + 2*G.m` live for lifting!), `embR` (`h3`),
and the 3 live adjacency lists (`N`, `V`, `E`). -/
def rmFullPrepDeadNoH2 (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  let b1 := h1 + 22
  let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  let h5 := b1 + phase1Space G.n G.m
  let h6 := h5 + (G.n + G.n)
  let h7 := h6 + (numC + 1 + 1 + G.n)
  Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
  Assn.list h4 L *
  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
  Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
  Assn.block h5 (G.n + G.n) *
  Assn.block h7 (G.m + G.m)

/-- Bundled `h2` induced-subgraph region after `rmFullPrep2Prog`: `C_R.edges` and `origE` are
collapsed into blocks, while `uPtr = h2 + 2 + 2*G.m` holds `Assn.list uPtr origV` live! -/
def rmFullH2WithOrigV (h2 : ℕ) (G : Graph) (origV : List ℕ) : Assn :=
  Assn.block h2 (2 + (G.m + G.m)) *
  Assn.list (h2 + 2 + (G.m + G.m)) origV *
  Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length + G.m + G.n)

private lemma rmFullH2WithOrigV_le_block {h2 : ℕ} {G : Graph} {origV : List ℕ}
    (hov : origV.length ≤ G.n) :
    rmFullH2WithOrigV h2 G origV ≤ Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := by
  unfold rmFullH2WithOrigV
  calc _ ≤ Assn.block h2 (2 + (G.m + G.m)) *
            Assn.block (h2 + 2 + (G.m + G.m)) origV.length *
            Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length + G.m + G.n) := by
          gcongr; exact Assn.list_le_block rfl
    _ = Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := by
          rw [block_merge_rf (by wr_omega), block_merge_rf (by wr_omega)]
          congr 1; wr_omega

/-- Opaque bundle of the 4 Phase-1 blocks untouched by `compactBucket`. -/
private def rmFullP1Keep (h1 : ℕ) (G : Graph) (numC : ℕ) (N : ℕ → List ℕ) : Assn :=
  let b1 := h1 + 22
  let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
  Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
  Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N

/-- Opaque bundle of the `h2` induced-subgraph atoms untouched by `compactBucket`. -/
def rmFullH2Raw (h2 : ℕ) (G C_R : Graph) (origV origE : List ℕ) : Assn :=
  (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
  Assn.list (h2 + 2) (edgeCells C_R.edges) *
  Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
  Assn.list (h2 + 2 + (G.m + G.m)) origV *
  Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
  Assn.list (h2 + 2 + (G.m + G.m) + G.n) origE *
  Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
  Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n

private lemma rmFullH2Raw_collapse_edges {h2 : ℕ} {G C_R : Graph} {origV origE : List ℕ}
    (hCRm : C_R.m ≤ G.m) (hov : origV.length ≤ G.n) (hoe : origE.length ≤ G.m) :
    rmFullH2Raw h2 G C_R origV origE ≤ rmFullH2WithOrigV h2 G origV := by
  unfold rmFullH2Raw rmFullH2WithOrigV
  have hcrE : (edgeCells C_R.edges).length = C_R.m + C_R.m := by
    rw [length_edgeCells]; unfold Graph.m; wr_omega
  have hfront : (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
      Assn.list (h2 + 2) (edgeCells C_R.edges) *
      Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) ≤
      Assn.block h2 (2 + (G.m + G.m)) := by
    calc _ ≤ Assn.block h2 1 * Assn.block (h2 + 1) 1 * Assn.block (h2 + 2) (C_R.m + C_R.m) *
              Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) := by
            gcongr
            · exact pt_le_block_rf _ _
            · exact pt_le_block_rf _ _
            · exact Assn.list_le_block hcrE
      _ = Assn.block h2 (2 + (G.m + G.m)) := by
            rw [block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega)]
            congr 1; wr_omega
  have hback : Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
      Assn.list (h2 + 2 + (G.m + G.m) + G.n) origE *
      Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
      Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n ≤
      Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length + G.m + G.n) := by
    calc _ ≤ Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
              Assn.block (h2 + 2 + (G.m + G.m) + G.n) origE.length *
              Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
              Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n := by
            gcongr; exact Assn.list_le_block rfl
      _ = Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length + G.m + G.n) := by
            rw [block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega)]
            congr 1; wr_omega
  have hreord :
      (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
      Assn.list (h2 + 2) (edgeCells C_R.edges) *
      Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
      Assn.list (h2 + 2 + (G.m + G.m)) origV *
      Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
      Assn.list (h2 + 2 + (G.m + G.m) + G.n) origE *
      Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
      Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n =
      ((h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
        Assn.list (h2 + 2) (edgeCells C_R.edges) *
        Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m))) *
      Assn.list (h2 + 2 + (G.m + G.m)) origV *
      (Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
        Assn.list (h2 + 2 + (G.m + G.m) + G.n) origE *
        Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
        Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n) := by ac_rfl
  rw [hreord]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hfront le_rfl) hback

private lemma rmFullPrepAdjs_combine (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) :
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    rmFullP1Keep h1 G numC N * Assn.list h4 L *
      Assn.block h5 (G.n + G.n) *
      Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
      Assn.block h7 (G.m + G.m) *
      Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) =
    rmFullPrepDeadNoH2 h1 G numC L N *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
      Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) := by
  unfold rmFullP1Keep rmFullPrepDeadNoH2; dsimp only; ac_rfl

/-- Part 1 of `rmFullPrepProg`: runs `compactPhase1` (preserving `origV` and `origE`) and
`compactBucket`, returning `numC`. -/
wram_def rmFullPrep1Prog (phase1P bucketP : ℕ) (g, mPtr, h1) {
  n := mem[g]
  m := mem[g + 1]
  b1 := h1 + 22
  numC := phase1P(g, n, m, mPtr, b1)
  h2 := b1 + n + 4 * m + 1
  h3 := h2 + 2 * n + 3 * m + 2
  h4 := h3 + n
  h5 := h4 + 4 * n + 2 * m + 2
  h9 := bucketP(g + 2, n, m, h4, numC, h5)
  return numC
}

def rmFullPrep1Spec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, M_1, h1, r) args => ⨆ (g : ℕ) (mPtr : ℕ),
    ⌜args = [g, mPtr, h1] ∧
      G.IsValid ∧ M_1.length = G.n ∧
      g + G.encode.length < 2 ^ w ∧
      h1 + 22 + phase1Space G.n G.m + bucketSpace G.n G.m G.n + r < 2 ^ w ∧
      2 < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list mPtr M_1 *
    Assn.free (h1 + 22) (phase1Space G.n G.m + bucketSpace G.n G.m G.n + r) *
    $ ((phase1Cost G.n G.m G.n + bucketCost G.n G.m G.n + 80 : ℕ) : ℤ)
  post := fun (G, M_1, h1, r) args numC =>
    ⨆ (g : ℕ) (mPtr : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let origE := Wram.inducedOrigE G M_1
    let embRList := embRListStep origV G.n C_R.n
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
    let h3 := h2 + u_ind
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    ⌜args = [g, mPtr, h1] ∧
      Wram.IsCompOff G (Wram.markSet M_1) numC L N ∧
      start N numC ≤ G.m + G.m⌝ *
    Assn.list g G.encode * Assn.list mPtr M_1 *
    rmFullPrepDeadNoH2 h1 G numC L N *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    rmFullH2Raw h2 G C_R origV origE *
    Assn.list h3 embRList *
    Assn.free h9 (bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC + r)

theorem rmFullPrep1_meets {w : ℕ} {prog : Program} {f phase1P bucketP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullPrep1Prog phase1P bucketP))
    (hph1 : Meets w prog phase1P (compactPhase1FullSpec w))
    (hbuck : Meets w prog bucketP (compactBucketSpec w)) :
    Meets w prog f (rmFullPrep1Spec w) := by
  sep_enter ⟨G, M_1, h1, r⟩ with hG hM1len hgW hh1W hw2
  have hh_lin : h1 + 22 + 10 * G.n + 10 * G.m + 8 < 2 ^ w := by
    unfold phase1Space bucketSpace at hh1W; wr_omega
  have hg2 : g + 2 < 2 ^ w := by have := graph_encode_length G; wr_omega
  sep_apply Wram.list_encode_eq g G
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (Wram.list_encode_eq g G).symm
  sep_step -- b1 := h1 + 22
  sep_apply free_split_rf (h1 + 22) (phase1Space G.n G.m) (bucketSpace G.n G.m G.n + r)
  sep_step from (G, M_1, h1 + 22) with hComp hstart -- numC := phase1P(...)
  dsimp only [rmFullPrep1Spec]
  generalize hCR_def : Wram.inducedGraph G M_1 = C_R
  generalize hov_def : Wram.inducedOrigV G M_1 = origV
  generalize hoe_def : Wram.inducedOrigE G M_1 = origE
  generalize hemb_def : embRListStep origV G.n C_R.n = embRList
  have hCR_n : C_R.n ≤ G.n := by
    rw [← hCR_def]
    simp only [Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hph1_ct : phase1Cost G.n G.m C_R.n ≤ phase1Cost G.n G.m G.n := by
    unfold phase1Cost; wr_omega
  have hL_len : L.length = G.n := hComp.1
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hbuck_sp_le : bucketSpace G.n G.m numC ≤ bucketSpace G.n G.m G.n := by
    unfold bucketSpace; wr_omega
  wr_set u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  wr_set h2_0 := h1 + 22 + u_inc
  wr_set h3_0 := h2_0 + u_ind
  wr_set h4_0 := h3_0 + G.n
  wr_set h5_0 := h1 + 22 + phase1Space G.n G.m
  have hp1_keep : Assn.block (h1 + 22) u_inc *
      Assn.block (h4_0 + G.n + (numC + 1)) (G.n - numC) *
      Assn.block (h4_0 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
      Assn.block (h4_0 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
      Assn.adj (h4_0 + G.n) (h4_0 + G.n + G.n + 1) numC N =
      rmFullP1Keep h1 G numC N := rfl
  have hh2_raw : (h2_0 ↦ C_R.n) * (h2_0 + 1 ↦ C_R.m) *
      Assn.list (h2_0 + 2) (edgeCells C_R.edges) *
      Assn.block (h2_0 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
      Assn.list (h2_0 + 2 + (G.m + G.m)) origV *
      Assn.block (h2_0 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
      Assn.list (h2_0 + 2 + (G.m + G.m) + G.n) origE *
      Assn.block (h2_0 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
      Assn.block (h2_0 + 2 + (G.m + G.m) + G.n + G.m) G.n =
      rmFullH2Raw h2_0 G C_R origV origE := rfl
  sep_apply hp1_keep
  sep_apply hh2_raw
  sep_step -- h2
  sep_step -- h3
  sep_step -- h4
  sep_step -- h5
  have hh2_eq : h2 = h2_0 := by dsimp only [h2_0, u_inc] at *; wr_omega
  have hh3_eq : h3 = h3_0 := by dsimp only [h3_0, h2_0, u_inc, u_ind] at *; wr_omega
  have hh4_eq : h4 = h4_0 := by dsimp only [h4_0, h3_0, h2_0, u_inc, u_ind] at *; wr_omega
  have hh5_eq : h5 = h5_0 := by dsimp only [h5_0, h4_0, h3_0, h2_0, phase1Space, u_inc, u_ind] at *; wr_omega
  subst hh2_eq; subst hh3_eq; subst hh4_eq; subst hh5_eq
  have hrem_eq : bucketSpace G.n G.m G.n + r =
      bucketSpace G.n G.m numC + (bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC + r) := by wr_omega
  sep_apply (congrArg (Assn.free h5_0) hrem_eq)
  sep_apply free_split_rf h5_0 (bucketSpace G.n G.m numC) _
  have hGenc : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
    simp [Graph.encode, Graph.m, encPairs, edgeCells]
  sep_apply (show Assn.list g G.encode = Assn.list g [G.n, G.m] * Assn.list (g + 2) (edgeCells G.edges) by
    rw [hGenc, Assn.list_append]; rfl)
  sep_step from (G, L, numC, h5_0) -- h9 := bucketP(...)
  subst hh9
  sep_apply (show Assn.list g [G.n, G.m] * Assn.list (g + 2) (edgeCells G.edges) = Assn.list g G.encode by
    rw [hGenc, Assn.list_append]; rfl)
  sep_apply (rmFullPrepAdjs_combine h1 G numC L N)
  have hbuck_le : bucketCost G.n G.m numC ≤ bucketCost G.n G.m G.n := by
    unfold bucketCost adjBuildCost; wr_omega
  sep_step -- return numC

/-- Copies `C_R.edges → outE` and `origE → eOrig` inside `rmFullPrep2Prog`. -/
wram_def rmFullPrep2DoCopiesProg (copyP : ℕ) (h2, n, m, crM, outE, eOrig) {
  d1 := copyP(h2 + 2, outE, crM + crM)
  d2 := copyP(h2 + 2 + m + m + n, eOrig, crM)
  return 0
}

/-- First half of `rmFullPrep2Prog`: reads `crN, crM, portsCap, vSum`, writes `RmModArrs` and
`stPtr[0..5]`, and returns `hp0`. -/
wram_def rmFullPrep2AProg (write1P write2P : ℕ)
    (g, h1, numC, n, m, eB, tblCap, h2, h3, h4, h6, h8, lidPtr, stPtr, outE) {
  crN := mem[h2]
  crM := mem[h2 + 1]
  noff := h4 + n
  portsCap := mem[noff + numC]
  vSum := mem[h6 + numC]
  capV := n + n * eB
  capE := m + n * (eB * eB)
  d1 := write1P(h1, g + 2, noff, noff + n + 1, h6, h6 + numC + 2, h8, h8 + numC + 2,
    lidPtr, h3, outE, stPtr)
  hp0 := write2P(h1, stPtr, outE, capV, capE, numC, portsCap, portsCap + vSum, tblCap, crN, crM)
  return hp0
}

/-- Part 2 of `rmFullPrepProg`: runs `rmFullPrep2AProg` and `rmFullPrep2DoCopiesProg`,
returning `hp0`. -/
wram_def rmFullPrep2Prog (prep2AP doCopiesP : ℕ)
    (g, h1, numC, n, m, eB, tblCap, h2, h3, h4, h6, h8, lidPtr, stPtr, outE) {
  hp0 := prep2AP(g, h1, numC, n, m, eB, tblCap, h2, h3, h4, h6, h8, lidPtr, stPtr, outE)
  crM := mem[h2 + 1]
  eSup := mem[h1 + 12]
  capE := m + n * (eB * eB)
  d2 := doCopiesP(h2, n, m, crM, outE, eSup + capE)
  return hp0
}

structure RmFullPrep2Args where
  g : ℕ
  G : Graph
  C_R : Graph
  origV : List ℕ
  origE : List ℕ
  eB : ℕ
  a : ℕ
  numC : ℕ
  tblCap : ℕ
  h1 : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  r : ℕ

/-- Bundled initial zero-filled arrays from `stPtr + 6` to `hp0` (after copying `C_R.edges` and `origE`). -/
def rmFullPrep2InitState (A : RmModArrs) (C_R : Graph) (origE : List ℕ)
    (numC capV capE portsCap origVCap tblCap hp0 : ℕ) : Assn :=
  (A.stPtr + 6 ↦ 0) * (A.stPtr + 7 ↦ 0) *
  Assn.list (A.eSup + capE) (Wram.padList capE origE) *
  rmModLoopStateMem A numC capV capE portsCap origVCap tblCap C_R.edges hp0 0
    (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
    [] [] [] [] [] [] []

def rmFullPrep2Spec (w : ℕ) : Spec RmFullPrep2Args where
  pre := fun x args =>
    let G := x.G; let C_R := x.C_R; let eB := x.eB; let a := x.a
    let numC := x.numC; let tblCap := x.tblCap; let h1 := x.h1; let L := x.L; let N := x.N
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let outE := stPtr + 8
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let sp := rmFullPrepSpace eB G.n G.m a numC portsCap origVCap tblCap
    ⌜args = [x.g, h1, numC, G.n, G.m, eB, tblCap, h2, h3, h4, h6, h8, lidPtr, stPtr, outE] ∧
      C_R.n ≤ G.n ∧ C_R.m ≤ G.m ∧ x.origV.length = C_R.n ∧ x.origE.length = C_R.m ∧
      numC ≤ G.n ∧ x.g + 2 < 2 ^ w ∧
      h1 + sp + x.r < 2 ^ w ∧ eB * eB < 2 ^ w ∧ 22 < 2 ^ w⌝ *
    Assn.free h1 22 *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
    rmFullH2Raw h2 G C_R x.origV x.origE *
    Assn.free stPtr (sp - (stPtr - h1) + x.r) *
    $ ((51 * G.m + 560 : ℕ) : ℤ)
  post := fun x args hp0 =>
    let G := x.G; let C_R := x.C_R; let eB := x.eB; let a := x.a
    let numC := x.numC; let tblCap := x.tblCap; let h1 := x.h1; let L := x.L; let N := x.N
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let outE := stPtr + 8
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capV := G.n + G.n * eB
    let capE := G.m + G.n * (eB * eB)
    let A := mkRmFullArrs x.g h1 G.n G.m a eB numC portsCap origVCap
    let sp := rmFullPrepSpace eB G.n G.m a numC portsCap origVCap tblCap
    ⌜args = [x.g, h1, numC, G.n, G.m, eB, tblCap, h2, h3, h4, h6, h8, lidPtr, stPtr, outE] ∧
      hp0 = h1 + sp⌝ *
    Assn.list h1 A.toList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
    rmFullH2WithOrigV h2 G x.origV *
    rmFullPrep2InitState A C_R x.origE numC capV capE portsCap origVCap tblCap hp0 *
    Assn.free hp0 x.r

private lemma start_append_eq (N V : ℕ → List ℕ) (k : ℕ) :
    start (fun i => N i ++ V i) k = start N k + start V k := by
  induction k with
  | zero => simp [start]
  | succ k ih => simp only [start_succ, List.length_append, ih]; wr_omega

private lemma padList_replicate_zero (cap k : ℕ) (h : k ≤ cap) :
    Wram.padList cap (List.replicate k 0) = List.replicate cap 0 := by
  unfold Wram.padList
  rw [List.length_replicate, ← List.replicate_add]
  congr 1; wr_omega

private lemma padList_nil_zero (cap : ℕ) :
    Wram.padList cap [] = List.replicate cap 0 := by
  simp [Wram.padList]

private lemma free_split2_at {a n m b : ℕ} (hb : b = a + n) :
    Assn.free a (n + m) = Assn.free a n * Assn.free b m := by
  subst hb; exact free_split_rf a n m

private lemma free_split7_at {p0 p1 p2 p3 p4 p5 p6 n0 n1 n2 n3 n4 n5 n6 : ℕ}
    (h1 : p1 = p0 + n0) (h2 : p2 = p1 + n1) (h3 : p3 = p2 + n2)
    (h4 : p4 = p3 + n3) (h5 : p5 = p4 + n4) (h6 : p6 = p5 + n5) :
    Assn.free p0 (n0 + (n1 + (n2 + (n3 + (n4 + (n5 + n6)))))) =
      Assn.free p0 n0 * Assn.free p1 n1 * Assn.free p2 n2 * Assn.free p3 n3 *
      Assn.free p4 n4 * Assn.free p5 n5 * Assn.free p6 n6 := by
  subst h1 h2 h3 h4 h5 h6
  rw [free_split_rf, free_split_rf, free_split_rf, free_split_rf, free_split_rf, free_split_rf]
  simp only [mul_assoc, Nat.add_assoc]

private lemma rmFullPrep2_bundle_eq (A : RmModArrs) (C_R : Graph) (origE : List ℕ)
    (numC capV0 capE0 portsCap0 origVCap0 tblCap hp0 : ℕ)
    (hcapV_ge : C_R.n ≤ capV0) (hcapE_ge : C_R.m ≤ capE0)
    (heOrig : A.eSup + capE0 = A.eSup + capE0)
    (hvOwner_eSup : A.eSup = A.vOwner + capV0)
    (heLocU_V : A.eLocV = A.eLocU + capE0)
    (hrepN : A.repN = A.eLocV + capE0)
    (hrepPrivOff : A.repPrivOff = A.repN + numC)
    (hportsData : A.portsData = A.repPrivOff + numC)
    (horigVOff : A.origVOff = A.portsData + portsCap0)
    (horigVData : A.origVData = A.origVOff + (numC + 1))
    (htblOff : A.tblOff = A.origVData + origVCap0)
    (htblData : A.tblData = A.tblOff + (numC + 1)) :
    (A.stPtr + 6 ↦ 0) * (A.stPtr + 6 + 1 ↦ 0) *
    Assn.list (A.eSup + capE0) (Wram.padList capE0 origE) *
    Assn.list A.outE (Wram.padList (capE0 + capE0) (edgeCells C_R.edges)) *
    (A.stPtr ↦ C_R.n) * (A.stPtr + 1 ↦ C_R.m) * (A.stPtr + 2 ↦ hp0) *
    (A.stPtr + 3 ↦ 0) * (A.stPtr + 4 ↦ 0) * (A.stPtr + 5 ↦ 0) *
    Assn.free A.vOwner (capV0 + capE0) *
    Assn.free A.eLocU (capE0 + capE0 + numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap) =
    rmFullPrep2InitState A C_R origE numC capV0 capE0 portsCap0 origVCap0 tblCap hp0 := by
  have _ := heOrig
  rw [free_split2_at hvOwner_eSup]
  have hrest :
      Assn.free A.eLocU (capE0 + capE0 + numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap) =
      Assn.free A.eLocU capE0 * Assn.free A.eLocV capE0 *
      Assn.free A.repN numC * Assn.free A.repPrivOff numC *
      Assn.free A.portsData portsCap0 * Assn.free A.origVOff (numC + 1) *
      Assn.free A.origVData origVCap0 * Assn.free A.tblOff (numC + 1) *
      Assn.free A.tblData tblCap := by
    have hs : capE0 + capE0 + numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap =
        capE0 + (capE0 + (numC + (numC + (portsCap0 + ((numC + 1) + (origVCap0 + ((numC + 1) + tblCap))))))) := by
      wr_omega
    rw [hs, free_split2_at heLocU_V, free_split2_at hrepN, free_split2_at hrepPrivOff,
        free_split2_at hportsData, free_split2_at horigVOff, free_split2_at horigVData,
        free_split2_at htblOff, free_split2_at htblData]
    simp only [mul_assoc]
  rw [hrest]
  unfold rmFullPrep2InitState rmModLoopStateMem
  simp only [padList_replicate_zero _ _ hcapV_ge, padList_replicate_zero _ _ hcapE_ge,
    padList_nil_zero, List.length_replicate, List.length_nil, Assn.free,
    show A.stPtr + 6 + 1 = A.stPtr + 7 by wr_omega, mul_assoc]
  rfl

def rmFullH2Tail (h2 : ℕ) (G C_R : Graph) (origV origE : List ℕ) : Assn :=
  Assn.list (h2 + 2) (edgeCells C_R.edges) *
  Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
  Assn.list (h2 + 2 + (G.m + G.m)) origV *
  Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
  Assn.list (h2 + 2 + (G.m + G.m) + G.n) origE *
  Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
  Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n

private lemma rmFullH2Raw_split_head (h2 : ℕ) (G C_R : Graph) (origV origE : List ℕ) :
    rmFullH2Raw h2 G C_R origV origE =
      (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) * rmFullH2Tail h2 G C_R origV origE := by
  unfold rmFullH2Raw rmFullH2Tail; simp only [mul_assoc]

private def rmFullH2Rest (h2 : ℕ) (G C_R : Graph) (origV origE : List ℕ) : Assn :=
  Assn.block (h2 + 2 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
  Assn.list (h2 + 2 + (G.m + G.m)) origV *
  Assn.block (h2 + 2 + (G.m + G.m) + origV.length) (G.n - origV.length) *
  Assn.block (h2 + 2 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
  Assn.block (h2 + 2 + (G.m + G.m) + G.n + G.m) G.n

private lemma rmFullH2Tail_split_copies (h2 : ℕ) (G C_R : Graph) (origV origE : List ℕ) :
    rmFullH2Tail h2 G C_R origV origE =
      Assn.list (h2 + 2) (edgeCells C_R.edges) *
      Assn.list (h2 + 2 + G.m + G.m + G.n) origE *
      rmFullH2Rest h2 G C_R origV origE := by
  unfold rmFullH2Tail rmFullH2Rest
  rw [show h2 + 2 + G.m + G.m + G.n = h2 + 2 + (G.m + G.m) + G.n by wr_omega]
  ac_rfl

private lemma rmFullH2_rejoin_collapse {h2 : ℕ} {G C_R : Graph} {origV origE : List ℕ}
    (hCRm : C_R.m ≤ G.m) (hov : origV.length ≤ G.n) (hoe : origE.length ≤ G.m) :
    (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
    Assn.list (h2 + 2) (edgeCells C_R.edges) *
    Assn.list (h2 + 2 + G.m + G.m + G.n) origE *
    rmFullH2Rest h2 G C_R origV origE ≤ rmFullH2WithOrigV h2 G origV := by
  have heq : (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
      Assn.list (h2 + 2) (edgeCells C_R.edges) *
      Assn.list (h2 + 2 + G.m + G.m + G.n) origE *
      rmFullH2Rest h2 G C_R origV origE =
      rmFullH2Raw h2 G C_R origV origE := by
    rw [rmFullH2Raw_split_head, rmFullH2Tail_split_copies]; ac_rfl
  rw [heq]; exact rmFullH2Raw_collapse_edges hCRm hov hoe

structure RmFullDoCopiesArgs where
  G : Graph
  C_R : Graph
  origV : List ℕ
  origE : List ℕ
  capE : ℕ
  h2 : ℕ
  outE : ℕ
  eOrig : ℕ

def rmFullPrep2DoCopiesSpec (w : ℕ) : Spec RmFullDoCopiesArgs where
  pre := fun x args =>
    ⌜args = [x.h2, x.G.n, x.G.m, x.C_R.m, x.outE, x.eOrig] ∧
      x.C_R.m ≤ x.G.m ∧ x.C_R.m ≤ x.capE ∧
      x.origV.length ≤ x.G.n ∧ x.origE.length = x.C_R.m ∧
      x.h2 + 2 + (x.G.m + x.G.m) + x.G.n + x.G.m < 2 ^ w ∧
      x.outE + (x.capE + x.capE) < 2 ^ w ∧
      x.eOrig + x.capE < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    (x.h2 ↦ x.C_R.n) * (x.h2 + 1 ↦ x.C_R.m) * rmFullH2Tail x.h2 x.G x.C_R x.origV x.origE *
    Assn.free x.outE (x.capE + x.capE) * Assn.free x.eOrig x.capE *
    $ ((51 * x.G.m + 80 : ℕ) : ℤ)
  post := fun x args res =>
    ⌜args = [x.h2, x.G.n, x.G.m, x.C_R.m, x.outE, x.eOrig] ∧ res = 0⌝ *
    rmFullH2WithOrigV x.h2 x.G x.origV *
    Assn.list x.outE (Wram.padList (x.capE + x.capE) (edgeCells x.C_R.edges)) *
    Assn.list x.eOrig (Wram.padList x.capE x.origE)

theorem rmFullPrep2DoCopies_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullPrep2DoCopiesProg copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f (rmFullPrep2DoCopiesSpec w) := by
  sep_enter x with hCRm hcapE hovLen hoeLen hh2W houtEW heOrigW hw2
  rcases x with ⟨G, C_R, origV, origE, capE, h2, outE, eOrig⟩
  dsimp only at hCRm hcapE hovLen hoeLen hh2W houtEW heOrigW hw2 ⊢
  sep_apply rmFullH2Tail_split_copies h2 G C_R origV origE
  have hcrE_len : (edgeCells C_R.edges).length = C_R.m + C_R.m := by
    rw [length_edgeCells]; unfold Graph.m; wr_omega
  sep_apply (show Assn.free outE (capE + capE) =
      Assn.list outE (List.replicate (C_R.m + C_R.m) 0) *
      Assn.list (outE + (C_R.m + C_R.m)) (List.replicate (capE + capE - (C_R.m + C_R.m)) 0) by
    rw [show capE + capE = (C_R.m + C_R.m) + (capE + capE - (C_R.m + C_R.m)) by wr_omega, free_split_rf]
    simp only [Assn.free, Nat.add_sub_cancel_left])
  sep_step from (edgeCells C_R.edges, List.replicate (C_R.m + C_R.m) 0) -- d1 := copyP(...)
  sep_apply (show Assn.list outE (edgeCells C_R.edges) *
      Assn.list (outE + (C_R.m + C_R.m)) (List.replicate (capE + capE - (C_R.m + C_R.m)) 0) =
      Assn.list outE (Wram.padList (capE + capE) (edgeCells C_R.edges)) by
    unfold Wram.padList; rw [Assn.list_append, hcrE_len])
  sep_apply (show Assn.free eOrig capE =
      Assn.list eOrig (List.replicate C_R.m 0) *
      Assn.list (eOrig + C_R.m) (List.replicate (capE - C_R.m) 0) by
    rw [show capE = C_R.m + (capE - C_R.m) by wr_omega, free_split_rf]
    simp only [Assn.free, Nat.add_sub_cancel_left])
  sep_step from (origE, List.replicate C_R.m 0) -- d2 := copyP(...)
  sep_apply (show Assn.list eOrig origE *
      Assn.list (eOrig + C_R.m) (List.replicate (capE - C_R.m) 0) =
      Assn.list eOrig (Wram.padList capE origE) by
    unfold Wram.padList; rw [Assn.list_append, hoeLen])
  sep_apply rmFullH2_rejoin_collapse hCRm hovLen (by wr_omega)
  sep_step -- return 0

structure RmFullPrep2CoreArgs where
  g : ℕ
  G : Graph
  C_R : Graph
  origV : List ℕ
  origE : List ℕ
  eB : ℕ
  numC : ℕ
  tblCap : ℕ
  h1 : ℕ
  h2 : ℕ
  h3 : ℕ
  h4 : ℕ
  h6 : ℕ
  h8 : ℕ
  lidPtr : ℕ
  stPtr : ℕ
  outE : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  hp0 : ℕ
  A : RmModArrs
  r : ℕ

def RmFullPrep2APre (w : ℕ) (x : RmFullPrep2CoreArgs) : Prop :=
  let G := x.G; let eB := x.eB; let numC := x.numC; let A := x.A
  let V := adjOf (vertPairs x.L G.n numC)
  let portsCap := start x.N numC
  let origVCap := start (fun k => x.N k ++ V k) numC
  let capV := G.n + G.n * eB
  let capE := G.m + G.n * (eB * eB)
  numC ≤ G.n ∧ x.g + 2 < 2 ^ w ∧ x.h1 + 22 < 2 ^ w ∧
  x.h2 + 2 < 2 ^ w ∧ x.h4 + G.n + G.n + 1 < 2 ^ w ∧
  x.h6 + numC + 2 < 2 ^ w ∧ x.h8 + numC + 2 < 2 ^ w ∧
  x.stPtr + 6 < 2 ^ w ∧ x.hp0 + x.r < 2 ^ w ∧
  eB * eB < 2 ^ w ∧ G.n * eB < 2 ^ w ∧ G.n * (eB * eB) < 2 ^ w ∧
  capV < 2 ^ w ∧ capE < 2 ^ w ∧ origVCap < 2 ^ w ∧ 22 < 2 ^ w ∧
  A.e = x.g + 2 ∧ A.noff = x.h4 + G.n ∧ A.nlist = x.h4 + G.n + G.n + 1 ∧
  A.voff = x.h6 ∧ A.vlist = x.h6 + numC + 2 ∧ A.eoff = x.h8 ∧ A.elist = x.h8 + numC + 2 ∧
  A.lid = x.lidPtr ∧ A.embR = x.h3 ∧ A.outE = x.outE ∧ A.stPtr = x.stPtr ∧
  A.vOwner = A.outE + (capE + capE) ∧ A.eSup = A.vOwner + capV ∧
  A.eLocU = A.eSup + capE + capE ∧ A.eLocV = A.eLocU + capE ∧
  A.repN = A.eLocV + capE ∧ A.repPrivOff = A.repN + numC ∧
  A.portsData = A.repPrivOff + numC ∧ A.origVOff = A.portsData + portsCap ∧
  A.origVData = A.origVOff + (numC + 1) ∧ A.tblOff = A.origVData + origVCap ∧
  A.tblData = A.tblOff + (numC + 1) ∧ A.tblData + x.tblCap = x.hp0

def rmFullPrep2ASpec (w : ℕ) : Spec RmFullPrep2CoreArgs where
  pre := fun x args =>
    let G := x.G; let C_R := x.C_R; let numC := x.numC
    let V := adjOf (vertPairs x.L G.n numC)
    ⌜args = [x.g, x.h1, numC, G.n, G.m, x.eB, x.tblCap, x.h2, x.h3, x.h4, x.h6, x.h8,
        x.lidPtr, x.stPtr, x.outE] ∧ RmFullPrep2APre w x⌝ *
    Assn.free x.h1 22 *
    Assn.adj (x.h4 + G.n) (x.h4 + G.n + G.n + 1) numC x.N *
    Assn.adj x.h6 (x.h6 + numC + 2) (numC + 1) V *
    (x.h2 ↦ C_R.n) * (x.h2 + 1 ↦ C_R.m) *
    Assn.free x.stPtr 6 *
    $ (420 : ℤ)
  post := fun x args hp0 =>
    let G := x.G; let C_R := x.C_R; let numC := x.numC
    let V := adjOf (vertPairs x.L G.n numC)
    ⌜args = [x.g, x.h1, numC, G.n, G.m, x.eB, x.tblCap, x.h2, x.h3, x.h4, x.h6, x.h8,
        x.lidPtr, x.stPtr, x.outE] ∧ hp0 = x.hp0⌝ *
    Assn.list x.h1 x.A.toList *
    Assn.adj (x.h4 + G.n) (x.h4 + G.n + G.n + 1) numC x.N *
    Assn.adj x.h6 (x.h6 + numC + 2) (numC + 1) V *
    (x.h2 ↦ C_R.n) * (x.h2 + 1 ↦ C_R.m) *
    (x.stPtr ↦ C_R.n) * (x.stPtr + 1 ↦ C_R.m) * (x.stPtr + 2 ↦ x.hp0) *
    (x.stPtr + 3 ↦ 0) * (x.stPtr + 4 ↦ 0) * (x.stPtr + 5 ↦ 0)

theorem rmFullPrep2A_meets {w : ℕ} {prog : Program} {f write1P write2P : ℕ}
    (hproc : prog.procs[f]? = some (rmFullPrep2AProg write1P write2P))
    (hwrite1 : Meets w prog write1P ((rmFullWriteArrs1Spec w).withCost fun _ _ => 100))
    (hwrite2 : Meets w prog write2P ((rmFullWriteArrs2Spec w).withCost fun _ _ => 200)) :
    Meets w prog f (rmFullPrep2ASpec w) := by
  sep_enter x with hpre
  rcases x with ⟨g, G, C_R, origV, origE, eB, numC, tblCap, h1, h2, h3, h4, h6, h8, lidPtr, stPtr, outE, L, N, hp0, A, r⟩
  rcases hpre with ⟨hnumC, hg2W, hh1W, hh2W, hh4W, hh6W, hh8W, hstW, hhp0W, heB2W, hneBW, hneB2W,
    hcapVW, hcapEW, horigVW, hw22,
    hAe, hAnoff, hAnlist, hAvoff, hAvlist, hAeoff, hAelist, hAlid, hAembR, hAoutE, hAstPtr,
    hAvOwner, hAeSup, hAeLocU, hAeLocV, hArepN, hArepPriv, hAportsData, hAorigVOff, hAorigVData,
    hAtblOff, hAtblData, hAhp0⟩
  dsimp only [rmFullPrep2ASpec] at *
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set portsCap0 := start N numC
  wr_set origVCap0 := start (fun k => N k ++ V k) numC
  wr_set capV0 := G.n + G.n * eB
  wr_set capE0 := G.m + G.n * (eB * eB)
  have hnoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hvoff_len : (offsets (numC + 1) V).length = numC + 2 := length_offsets (numC + 1) V
  sep_apply (adj_eq (h4 + G.n) (h4 + G.n + G.n + 1) numC N).symm
  sep_apply (adj_eq h6 (h6 + numC + 2) (numC + 1) V).symm
  sep_step -- crN := mem[h2]
  sep_step -- crM := mem[h2 + 1]
  sep_step -- noff := h4 + n
  subst hnoff
  sep_step -- portsCap := mem[noff + numC]
  have hpc_eq : portsCap = portsCap0 := by
    rw [hportsCap]; simp [offsets, List.getElem_map, List.getElem_range, portsCap0]
  subst hpc_eq
  sep_step -- vSum := mem[h6 + numC]
  have hvs_eq : vSum = start V numC := by
    rw [hvSum]; simp [offsets, List.getElem_map, List.getElem_range]
  subst hvs_eq
  sep_apply adj_eq (h4 + G.n) (h4 + G.n + G.n + 1) numC N
  sep_apply adj_eq h6 (h6 + numC + 2) (numC + 1) V
  sep_step -- capV
  sep_step -- capE
  have hcv_eq : capV = capV0 := hcapV
  have hce_eq : capE = capE0 := hcapE
  subst hcv_eq; subst hce_eq
  have hovc_sum : portsCap0 + start V numC = origVCap0 := by
    dsimp only [origVCap0, portsCap0]; rw [start_append_eq]
  sep_apply (show Assn.free h1 22 = Assn.free h1 11 * Assn.free (h1 + 11) 11 from free_split_rf h1 11 11)
  sep_step from (⟨h1, A⟩ : RmFullWriteArrs1Args) -- d1 := write1P(...)
  sep_apply (congrArg (fun p => Assn.free p 6) hAstPtr.symm)
  sep_step from (⟨h1, A, capV0, capE0, numC, portsCap0, origVCap0, tblCap, C_R.n, C_R.m, hp0⟩ :
      RmFullWriteArrs2Args) -- hp0 := write2P(...)
  sep_apply (show Assn.list h1 [A.e, A.noff, A.nlist, A.voff, A.vlist, A.eoff, A.elist, A.lid, A.embR,
      A.outE, A.stPtr] * Assn.list (h1 + 11) [A.vOwner, A.eSup, A.eLocU, A.eLocV, A.repN,
      A.repPrivOff, A.portsData, A.origVOff, A.origVData, A.tblOff, A.tblData] =
      Assn.list h1 A.toList by
    rw [show A.toList = [A.e, A.noff, A.nlist, A.voff, A.vlist, A.eoff, A.elist, A.lid, A.embR,
        A.outE, A.stPtr] ++ [A.vOwner, A.eSup, A.eLocU, A.eLocV, A.repN, A.repPrivOff, A.portsData,
        A.origVOff, A.origVData, A.tblOff, A.tblData] from rfl, Assn.list_append]; rfl)
  sep_apply (congrArg (fun p => (p ↦ C_R.n) * (p + 1 ↦ C_R.m) * (p + 2 ↦ hp0) *
      (p + 3 ↦ 0) * (p + 4 ↦ 0) * (p + 5 ↦ 0)) hAstPtr)
  sep_step -- return hp0

private def rmFullPrep2CoreSpec (w : ℕ) : Spec RmFullPrep2CoreArgs where
  pre := fun x args =>
    let G := x.G; let C_R := x.C_R; let eB := x.eB; let numC := x.numC
    let V := adjOf (vertPairs x.L G.n numC)
    ⌜args = [x.g, x.h1, numC, G.n, G.m, eB, x.tblCap, x.h2, x.h3, x.h4, x.h6, x.h8,
        x.lidPtr, x.stPtr, x.outE] ∧
      C_R.n ≤ G.n ∧ C_R.m ≤ G.m ∧ x.origV.length = C_R.n ∧ x.origE.length = C_R.m ∧
      x.h2 + 2 + (G.m + G.m) + G.n + G.m < 2 ^ w ∧
      x.outE = x.stPtr + 8 ∧
      RmFullPrep2APre w x⌝ *
    Assn.free x.h1 22 *
    Assn.adj (x.h4 + G.n) (x.h4 + G.n + G.n + 1) numC x.N *
    Assn.adj x.h6 (x.h6 + numC + 2) (numC + 1) V *
    rmFullH2Raw x.h2 G C_R x.origV x.origE *
    Assn.free x.stPtr (x.hp0 - x.stPtr + x.r) *
    $ ((51 * G.m + 560 : ℕ) : ℤ)
  post := fun x args hp0 =>
    let G := x.G; let C_R := x.C_R; let eB := x.eB; let numC := x.numC
    let V := adjOf (vertPairs x.L G.n numC)
    let portsCap := start x.N numC
    let origVCap := start (fun k => x.N k ++ V k) numC
    let capV := G.n + G.n * eB
    let capE := G.m + G.n * (eB * eB)
    ⌜args = [x.g, x.h1, numC, G.n, G.m, eB, x.tblCap, x.h2, x.h3, x.h4, x.h6, x.h8,
        x.lidPtr, x.stPtr, x.outE] ∧ hp0 = x.hp0⌝ *
    Assn.list x.h1 x.A.toList *
    Assn.adj (x.h4 + G.n) (x.h4 + G.n + G.n + 1) numC x.N *
    Assn.adj x.h6 (x.h6 + numC + 2) (numC + 1) V *
    rmFullH2WithOrigV x.h2 G x.origV *
    rmFullPrep2InitState x.A C_R x.origE numC capV capE portsCap origVCap x.tblCap x.hp0 *
    Assn.free x.hp0 x.r

private theorem rmFullPrep2Core_meets {w : ℕ} {prog : Program} {f prep2AP doCopiesP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullPrep2Prog prep2AP doCopiesP))
    (hprep2A : Meets w prog prep2AP (rmFullPrep2ASpec w))
    (hdoCopies : Meets w prog doCopiesP (rmFullPrep2DoCopiesSpec w)) :
    Meets w prog f (rmFullPrep2CoreSpec w) := by
  sep_enter x with hCRn hCRm hovLen hoeLen hh2W houtE8 hpreA
  rcases x with ⟨g, G, C_R, origV, origE, eB, numC, tblCap, h1, h2, h3, h4, h6, h8, lidPtr, stPtr, outE, L, N, hp0, A, r⟩
  dsimp only [rmFullPrep2CoreSpec] at *
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set portsCap0 := start N numC
  wr_set origVCap0 := start (fun k => N k ++ V k) numC
  wr_set capV0 := G.n + G.n * eB
  wr_set capE0 := G.m + G.n * (eB * eB)
  wr_set restSz := capE0 + capE0 + numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap
  have hpreA_copy := hpreA
  dsimp only [RmFullPrep2APre] at hpreA
  rcases hpreA with ⟨_hnumC, _hg2W, hh1W, hh2_2W, _hh4W, _hh6W, _hh8W, _hstW, hhp0W, heB2W, _hneBW, hneB2W,
    _hcapVW, hcapEW, _horigVW, hw22,
    _hAe, _hAnoff, _hAnlist, _hAvoff, _hAvlist, _hAeoff, _hAelist, _hAlid, _hAembR, hA_outE, hA_stPtr,
    hAvOwner, hAeSup, hAeLocU, hAeLocV, hArepN, hArepPriv, hAportsData, hAorigVOff, hAorigVData,
    hAtblOff, hAtblData, hAhp0⟩
  have htail_len : hp0 - stPtr =
      6 + 2 + (capE0 + capE0) + capV0 + capE0 + capE0 + capE0 + capE0 +
      numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap := by
    have hsum : hp0 = stPtr + (6 + 2 + (capE0 + capE0) + capV0 + capE0 + capE0 + capE0 + capE0 +
        numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap) := by
      dsimp only [capV0, capE0, portsCap0, origVCap0, V]
      wr_linarith only [houtE8, hA_outE, hAvOwner, hAeSup, hAeLocU, hAeLocV, hArepN, hArepPriv,
        hAportsData, hAorigVOff, hAorigVData, hAtblOff, hAtblData, hAhp0]
    wr_omega
  have hfree_split :
      Assn.free stPtr (hp0 - stPtr + r) =
      Assn.free stPtr 6 * Assn.free (stPtr + 6) 2 *
      Assn.free outE (capE0 + capE0) * Assn.free A.vOwner (capV0 + capE0) *
      Assn.free (A.eSup + capE0) capE0 * Assn.free A.eLocU restSz * Assn.free hp0 r := by
    rw [htail_len]
    have hs : 6 + 2 + (capE0 + capE0) + capV0 + capE0 + capE0 + capE0 + capE0 +
        numC + numC + portsCap0 + (numC + 1) + origVCap0 + (numC + 1) + tblCap + r =
        6 + (2 + ((capE0 + capE0) + ((capV0 + capE0) + (capE0 + (restSz + r))))) := by
      dsimp only [restSz]; ring
    rw [hs]
    exact free_split7_at rfl (by wr_omega)
      (by dsimp only [capE0]; wr_linarith only [hA_outE, hAvOwner])
      (by dsimp only [capV0, capE0]; wr_linarith only [hAeSup])
      (by dsimp only [capE0]; wr_linarith only [hAeLocU])
      (by dsimp only [restSz, capE0, portsCap0, origVCap0, V]; wr_linarith only [hAeLocV, hArepN,
            hArepPriv, hAportsData, hAorigVOff, hAorigVData, hAtblOff, hAtblData, hAhp0])
  have houtE_capE_W : outE + (capE0 + capE0) < 2 ^ w := by
    have : outE + (capE0 + capE0) ≤ hp0 := by
      rw [← hAhp0, hAtblData, hAtblOff, hAorigVData, hAorigVOff, hAportsData, hArepPriv, hArepN,
        hAeLocV, hAeLocU, hAeSup, hAvOwner, hA_outE]
      dsimp only [capE0]; wr_omega
    wr_linarith only [this, hhp0W]
  have heOrig_lt : A.eSup + capE0 + capE0 < 2 ^ w := by
    have : A.eSup + capE0 + capE0 ≤ hp0 := by
      rw [← hAhp0, hAtblData, hAtblOff, hAorigVData, hAorigVOff, hAportsData, hArepPriv, hArepN,
        hAeLocV, hAeLocU]
      dsimp only [capE0]; wr_omega
    wr_linarith only [this, hhp0W]
  sep_apply hfree_split
  sep_apply rmFullH2Raw_split_head h2 G C_R origV origE
  sep_step from (⟨g, G, C_R, origV, origE, eB, numC, tblCap, h1, h2, h3, h4, h6, h8,
      lidPtr, stPtr, outE, L, N, hp0, A, r⟩ : RmFullPrep2CoreArgs) -- hp0 := prep2AP(...)
  sep_step -- crM := mem[h2 + 1]
  have hAlen : A.toList.length = 22 := A.toList_length
  sep_step -- eSup := mem[h1 + 12]
  have heSup_eq : eSup = A.eSup := by rw [heSup]; simp [RmModArrs.toList]
  subst heSup_eq
  sep_step -- capE := m + n * (eB * eB)
  have hce_eq : capE = capE0 := hcapE
  subst hce_eq
  have hcapE_ge : C_R.m ≤ capE0 := by dsimp only [capE0]; wr_omega
  have hcapV_ge : C_R.n ≤ capV0 := by dsimp only [capV0]; wr_omega
  sep_step from (⟨G, C_R, origV, origE, capE0, h2, outE, A.eSup + capE0⟩ : RmFullDoCopiesArgs) -- d2 := doCopiesP(...)
  sep_apply free_two_rf (stPtr + 6)
  sep_apply (congrArg (fun p => Assn.list p (Wram.padList (capE0 + capE0) (edgeCells C_R.edges))) hA_outE.symm)
  sep_apply (congrArg (fun p => (p ↦ C_R.n) * (p + 1 ↦ C_R.m) * (p + 2 ↦ hp0) *
      (p + 3 ↦ 0) * (p + 4 ↦ 0) * (p + 5 ↦ 0)) hA_stPtr.symm)
  sep_apply (congrArg (fun p => (p + 6 ↦ 0) * (p + 6 + 1 ↦ 0)) hA_stPtr.symm)
  sep_apply (rmFullPrep2_bundle_eq A C_R origE numC capV0 capE0 portsCap0 origVCap0 tblCap hp0
    hcapV_ge hcapE_ge rfl hAeSup hAeLocV hArepN hArepPriv hAportsData hAorigVOff hAorigVData hAtblOff hAtblData)
  sep_step -- return hp0

private lemma rmFullPrep2_mkCorePre {w : ℕ} (x : RmFullPrep2Args)
    (hnumC : x.numC ≤ x.G.n) (hg2W : x.g + 2 < 2 ^ w)
    (hhpW : x.h1 + rmFullPrepSpace x.eB x.G.n x.G.m x.a x.numC (start x.N x.numC)
      (start (fun k => x.N k ++ adjOf (vertPairs x.L x.G.n x.numC) k) x.numC) x.tblCap + x.r < 2 ^ w)
    (heB2W : x.eB * x.eB < 2 ^ w) (hw22 : 22 < 2 ^ w) :
    let G := x.G; let eB := x.eB; let a := x.a; let numC := x.numC; let h1 := x.h1
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let outE := stPtr + 8
    let V := adjOf (vertPairs x.L G.n numC)
    let portsCap := start x.N numC
    let origVCap := start (fun k => x.N k ++ V k) numC
    let sp := rmFullPrepSpace eB G.n G.m a numC portsCap origVCap x.tblCap
    let A := mkRmFullArrs x.g h1 G.n G.m a eB numC portsCap origVCap
    h2 + 2 + (G.m + G.m) + G.n + G.m < 2 ^ w ∧
    RmFullPrep2APre w ⟨x.g, G, x.C_R, x.origV, x.origE, eB, numC, x.tblCap,
      h1, h2, h3, h4, h6, h8, lidPtr, stPtr, outE, x.L, x.N, h1 + sp, A, x.r⟩ := by
  dsimp only [RmFullPrep2APre, mkRmFullArrs, rmFullPrepSpace, phase1Space, bucketSpace] at hhpW ⊢
  refine ⟨by wr_omega, hnumC, hg2W, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hhpW,
    heB2W, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hw22,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, by wr_omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by wr_omega⟩

theorem rmFullPrep2_meets {w : ℕ} {prog : Program} {f prep2AP doCopiesP : ℕ}
    (hproc : prog.procs[f]? = some (rmFullPrep2Prog prep2AP doCopiesP))
    (hprep2A : Meets w prog prep2AP (rmFullPrep2ASpec w))
    (hdoCopies : Meets w prog doCopiesP (rmFullPrep2DoCopiesSpec w)) :
    Meets w prog f (rmFullPrep2Spec w) := by
  have hcore := rmFullPrep2Core_meets hproc hprep2A hdoCopies
  refine ⟨rmFullPrep2Prog prep2AP doCopiesP, hproc, fun x args => ?_⟩
  let G := x.G; let eB := x.eB; let a := x.a; let numC := x.numC; let h1 := x.h1
  let b1 := h1 + 22
  let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  let h5 := b1 + phase1Space G.n G.m
  let h6 := h5 + (G.n + G.n)
  let h7 := h6 + (numC + 1 + 1 + G.n)
  let h8 := h7 + (G.m + G.m)
  let h9 := h5 + bucketSpace G.n G.m numC
  let lidPtr := h9 + a
  let stPtr := lidPtr + G.n
  let outE := stPtr + 8
  let V := adjOf (vertPairs x.L G.n numC)
  let portsCap := start x.N numC
  let origVCap := start (fun k => x.N k ++ V k) numC
  let sp := rmFullPrepSpace eB G.n G.m a numC portsCap origVCap x.tblCap
  let A := mkRmFullArrs x.g h1 G.n G.m a eB numC portsCap origVCap
  let xc : RmFullPrep2CoreArgs := ⟨x.g, G, x.C_R, x.origV, x.origE, eB, numC, x.tblCap,
    h1, h2, h3, h4, h6, h8, lidPtr, stPtr, outE, x.L, x.N, h1 + sp, A, x.r⟩
  have hsub_eq : h1 + sp - stPtr = sp - (stPtr - h1) := by
    have : h1 ≤ stPtr := by dsimp only [stPtr, lidPtr, h9, h5, b1]; wr_omega
    wr_omega
  refine ((hcore.tri hproc xc args).mono_pre ?_).mono_post ?_
  · intro ρ
    apply Assn.mul_le_mul_of_le le_rfl
    dsimp only [rmFullPrep2Spec, rmFullPrep2CoreSpec, xc]
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hCRn, hCRm, hovLen, hoeLen, hnumC, hg2W, hhpW, heB2W, hw22⟩ => ?_
    obtain ⟨hh2W, hpreA⟩ := rmFullPrep2_mkCorePre x hnumC hg2W hhpW heB2W hw22
    refine Assn.le_pure_mul ⟨hargs, hCRn, hCRm, hovLen, hoeLen, hh2W, rfl, hpreA⟩ ?_
    rw [hsub_eq]
  · intro v ρ
    dsimp only [rmFullPrep2Spec, rmFullPrep2CoreSpec, xc]
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hhp0⟩ => ?_
    refine Assn.le_pure_mul ⟨hargs, hhp0⟩ ?_
    rw [hhp0]

/-- Full model-mode preparation procedure: runs `rmFullPrep1Prog`, `buildNamedXProg`, and
`rmFullPrep2Prog`, returning `hp0`. -/
wram_def rmFullPrepProg (prep1P buildXP prep2P : ℕ) (g, xPtr, a, mPtr, h1, eB, tblCap) {
  n := mem[g]
  m := mem[g + 1]
  b1 := h1 + 22
  numC := prep1P(g, mPtr, h1)
  h2 := b1 + n + 4 * m + 1
  h3 := h2 + 2 * n + 3 * m + 2
  h4 := h3 + n
  h5 := h4 + 4 * n + 2 * m + 2
  h6 := h5 + 2 * n
  h7 := h6 + numC + n + 2
  h8 := h7 + 2 * m
  h9 := h8 + numC + m + 2
  d1 := buildXP(xPtr, a, h3, h9)
  lidPtr := h9 + a
  stPtr := lidPtr + n
  outE := stPtr + 8
  hp0 := prep2P(g, h1, numC, n, m, eB, tblCap, h2, h3, h4, h6, h8, lidPtr, stPtr, outE)
  return hp0
}

def rmFullPrepCost (n m a : ℕ) : ℕ :=
  phase1Cost n m n + bucketCost n m n + buildNamedXCost a + 51 * m + 810

def rmFullPrepSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, X, M_1, h1, eB, tblCap, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (mPtr : ℕ),
    ⌜args = [g, xPtr, X.length, mPtr, h1, eB, tblCap] ∧
      G.IsValid ∧ M_1.length = G.n ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      h1 + rmFullPrepSpaceMax eB G.n G.m X.length tblCap + r < 2 ^ w ∧
      X.length + 2 < 2 ^ w ∧ eB * eB < 2 ^ w ∧ 22 < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X * Assn.list mPtr M_1 *
    Assn.free h1 (rmFullPrepSpaceMax eB G.n G.m X.length tblCap + r) *
    $ (rmFullPrepCost G.n G.m X.length : ℤ)
  post := fun (G, X, M_1, h1, eB, tblCap, r) args hp0 =>
    ⨆ (g : ℕ) (xPtr : ℕ) (mPtr : ℕ) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_R := Wram.inducedGraph G M_1
    let origV := Wram.inducedOrigV G M_1
    let origE := Wram.inducedOrigE G M_1
    let embRList := embRListStep origV G.n C_R.n
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capV := G.n + G.n * eB
    let capE := G.m + G.n * (eB * eB)
    let A := mkRmFullArrs g h1 G.n G.m X.length eB numC portsCap origVCap
    let sp := rmFullPrepSpace eB G.n G.m X.length numC portsCap origVCap tblCap
    ⌜args = [g, xPtr, X.length, mPtr, h1, eB, tblCap] ∧
      hp0 = h1 + sp ∧
      Wram.IsCompOff G (Wram.markSet M_1) numC L N ∧
      start N numC ≤ G.m + G.m ∧
      origVCap ≤ G.m + G.m + G.n ∧
      sp ≤ rmFullPrepSpaceMax eB G.n G.m X.length tblCap⌝ *
    Assn.list g G.encode * Assn.list xPtr X * Assn.list mPtr M_1 *
    Assn.list h1 A.toList *
    rmFullPrepDeadNoH2 h1 G numC L N *
    rmFullH2WithOrigV h2 G origV *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list h9 (X.map fun v => embRList.getD v 0) *
    Assn.list A.lid (List.replicate G.n 0) *
    rmFullPrep2InitState A C_R origE numC capV capE portsCap origVCap tblCap hp0 *
    Assn.free hp0 (rmFullPrepSpaceMax eB G.n G.m X.length tblCap - sp + r)

theorem rmFullPrep_meets {w : ℕ} {prog : Program} {f prep1P buildXP prep2P : ℕ}
    (hproc : prog.procs[f]? = some (rmFullPrepProg prep1P buildXP prep2P))
    (hprep1 : Meets w prog prep1P (rmFullPrep1Spec w))
    (hbuildX : Meets w prog buildXP ((buildNamedXSpec w).withCost fun x _ => buildNamedXCost x.1.length))
    (hprep2 : Meets w prog prep2P (rmFullPrep2Spec w)) :
    Meets w prog f (rmFullPrepSpec w) := by
  sep_enter ⟨G, X, M_1, h1, eB, tblCap, r⟩ with hG hM1len hXlt hgW hxW hh1W haW heB2W hw22
  have hh_lin : h1 + 22 + 14 * G.n + 14 * G.m + X.length + 15 < 2 ^ w := by
    have hh1W' := hh1W
    simp only [rmFullPrepSpaceMax, rmFullPrepSpace, phase1Space, bucketSpace] at hh1W'; wr_omega
  have hg2 : g + 2 < 2 ^ w := by have := graph_encode_length G; wr_omega
  wr_set spMax := rmFullPrepSpaceMax eB G.n G.m X.length tblCap
  wr_set tailMax := spMax - (22 + phase1Space G.n G.m + bucketSpace G.n G.m G.n)
  have hspMax_ge : 22 + phase1Space G.n G.m + bucketSpace G.n G.m G.n ≤ spMax := by
    unfold spMax rmFullPrepSpaceMax rmFullPrepSpace; dsimp only; wr_omega
  sep_apply Wram.list_encode_eq g G
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (Wram.list_encode_eq g G).symm
  sep_step -- b1 := h1 + 22
  have hsplit1 : spMax + r = 22 + (phase1Space G.n G.m + bucketSpace G.n G.m G.n + (tailMax + r)) := by
    dsimp only [tailMax]; wr_omega
  sep_apply (congrArg (Assn.free h1) hsplit1)
  sep_apply free_split_rf h1 22 _
  sep_step from (G, M_1, h1, tailMax + r) with hComp hstart -- numC := prep1P(g, mPtr, h1)
  dsimp only [rmFullPrepSpec]
  generalize hCR_def : Wram.inducedGraph G M_1 = C_R
  generalize hov_def : Wram.inducedOrigV G M_1 = origV
  generalize hoe_def : Wram.inducedOrigE G M_1 = origE
  generalize hemb_def : embRListStep origV G.n C_R.n = embRList
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hCRn : C_R.n ≤ G.n := by
    rw [← hCR_def]
    simp only [Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hCRm : C_R.m ≤ G.m := by
    rw [← hCR_def, Wram.inducedGraph, Wram.subGraph_m]; exact Wram.subOrigE_length_le G _
  have hovLen : origV.length = C_R.n := by rw [← hov_def, ← hCR_def]; rfl
  have hoeLen : origE.length = C_R.m := by
    rw [← hoe_def, ← hCR_def]
    simp only [Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, Wram.inducedOrigE, List.length_map]
  have hemb_len : embRList.length = G.n := by rw [← hemb_def]; exact length_embRListStep _ _ _
  have hVsum : start (adjOf (vertPairs L G.n numC)) (numC + 1) = G.n := by
    have h2' := start_adjOf_eq (E := vertPairs L G.n numC) (n := numC + 1)
      (fun p hp => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp; dsimp only; split_ifs <;> wr_omega)
    have hlen : (vertPairs L G.n numC).length = G.n := by simp [vertPairs]
    wr_omega
  have hVsum_c : start (adjOf (vertPairs L G.n numC)) numC ≤ G.n := by
    have h1' := start_mono (adjOf (vertPairs L G.n numC)) (show numC ≤ numC + 1 by wr_omega); wr_omega
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set portsCap := start N numC
  wr_set origVCap := start (fun k => N k ++ V k) numC
  have horigVCap_le : origVCap ≤ G.m + G.m + G.n := by
    dsimp only [origVCap]; rw [start_append_eq]; wr_omega
  wr_set sp := rmFullPrepSpace eB G.n G.m X.length numC portsCap origVCap tblCap
  have hsp_le_max : sp ≤ spMax := rmFullPrepSpace_le_max hnumC_le hstart horigVCap_le
  wr_set u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  wr_set h2_0 := h1 + 22 + u_inc
  wr_set h3_0 := h2_0 + u_ind
  wr_set h4_0 := h3_0 + G.n
  wr_set h5_0 := h1 + 22 + phase1Space G.n G.m
  wr_set h6_0 := h5_0 + (G.n + G.n)
  wr_set h7_0 := h6_0 + (numC + 1 + 1 + G.n)
  wr_set h8_0 := h7_0 + (G.m + G.m)
  wr_set h9_0 := h5_0 + bucketSpace G.n G.m numC
  sep_step -- h2
  sep_step -- h3
  sep_step -- h4
  sep_step -- h5
  sep_step -- h6
  sep_step -- h7
  sep_step -- h8
  sep_step -- h9
  have hh2_eq : h2 = h2_0 := by dsimp only [h2_0, u_inc] at *; wr_omega
  have hh3_eq : h3 = h3_0 := by dsimp only [h3_0, h2_0, u_inc, u_ind] at *; wr_omega
  have hh4_eq : h4 = h4_0 := by dsimp only [h4_0, h3_0, h2_0, u_inc, u_ind] at *; wr_omega
  have hh5_eq : h5 = h5_0 := by dsimp only [h5_0, h4_0, h3_0, h2_0, phase1Space, u_inc, u_ind] at *; wr_omega
  have hh6_eq : h6 = h6_0 := by dsimp only [h6_0] at *; wr_omega
  have hh7_eq : h7 = h7_0 := by dsimp only [h7_0] at *; wr_omega
  have hh8_eq : h8 = h8_0 := by dsimp only [h8_0] at *; wr_omega
  have hh9_eq : h9 = h9_0 := by dsimp only [h9_0, h8_0, h7_0, h6_0, bucketSpace] at *; wr_omega
  subst hh2_eq; subst hh3_eq; subst hh4_eq; subst hh5_eq; subst hh6_eq; subst hh7_eq; subst hh8_eq; subst hh9_eq
  wr_set stPtr0 := h9_0 + X.length + G.n
  have hfree_h9 : bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC + (tailMax + r) =
      X.length + (G.n + (sp - (stPtr0 - h1) + (spMax - sp + r))) := by
    have hbuck_le : bucketSpace G.n G.m numC ≤ bucketSpace G.n G.m G.n := by
      unfold bucketSpace; wr_omega
    have hst_off : stPtr0 - h1 = 22 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n := by
      dsimp only [stPtr0, h9_0, h5_0]; wr_omega
    have hsp_ge : stPtr0 - h1 ≤ sp := by rw [hst_off]; unfold sp rmFullPrepSpace; dsimp only; wr_omega
    dsimp only [tailMax]
    wr_omega
  sep_apply (congrArg (Assn.free h9_0) hfree_h9)
  sep_apply free_split_rf h9_0 X.length _
  sep_apply free_split_rf (h9_0 + X.length) G.n _
  sep_apply (show Assn.free h9_0 X.length ≤ Assn.block h9_0 X.length from
    Assn.list_le_block List.length_replicate)
  sep_step from (X, embRList) -- d1 := buildXP(xPtr, a, h3, h9)
  sep_step -- lidPtr := h9 + a
  sep_step -- stPtr := lidPtr + n
  have hst_8W : stPtr + 8 < 2 ^ w := by
    have h1' : stPtr + 8 ≤ h1 + spMax := by
      dsimp only [spMax, h9_0, h5_0]
      simp only [rmFullPrepSpaceMax, rmFullPrepSpace, phase1Space, bucketSpace] at *
      wr_omega
    wr_omega
  sep_step -- outE := stPtr + 8
  have hst_eq : stPtr = stPtr0 := by dsimp only [stPtr0]; wr_omega
  sep_apply (congrArg (fun p => Assn.free p (sp - (stPtr0 - h1) + (spMax - sp + r))) hst_eq.symm)
  have hh1_sp_W : h1 + sp + (spMax - sp + r) < 2 ^ w := by wr_omega
  sep_step from (⟨g, G, C_R, origV, origE, eB, X.length, numC, tblCap, h1, L, N, spMax - sp + r⟩ : RmFullPrep2Args)
    -- hp0 := prep2P(...)
  sep_apply (show Assn.free (h9_0 + X.length) G.n =
      Assn.list (mkRmFullArrs g h1 G.n G.m X.length eB numC portsCap origVCap).lid (List.replicate G.n 0) from rfl)
  have hcr_ok : (phase1Cost G.n G.m G.n + bucketCost G.n G.m G.n + 80) +
      buildNamedXCost X.length + (51 * G.m + 560) + 160 ≤ rmFullPrepCost G.n G.m X.length := by
    unfold rmFullPrepCost; wr_omega
  sep_step -- return hp0

/-! ## Section 5: Collapsing `[h1, hp0)` after `liftFolioTableProg` finishes -/

private lemma start_map_eq_rf (N : ℕ → List ℕ) (f : ℕ → ℕ) (k : ℕ) :
    start (fun i => (N i).map f) k = start N k := by
  induction k with
  | zero => simp [start]
  | succ k ih => simp [start_succ, ih]

/-- Collapses ALL memory in `[h1, hp0)` after `rmModLoopProg`, `rmSolveRowsOrCliqueProg`, and
`liftFolioTableProg` finish into a single `Assn.block h1 (hp0 - h1)`. -/
theorem rmFullPrep_collapse_block {g h1 eB a numC tblCap : ℕ} {G C_R : Graph}
    {L origV origE embRList lid' X_J : List ℕ} {N : ℕ → List ℕ}
    {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)} {hpEnd eMax : ℕ}
    (hL : L.length = G.n) (hnumC : numC ≤ G.n) (hstart : start N numC ≤ G.m + G.m)
    (hov : origV.length ≤ G.n) (hemb : embRList.length = G.n) (hlid : lid'.length = G.n)
    (hXJ : X_J.length = a) (hCRm : C_R.m ≤ G.m) (hoe : origE.length = C_R.m)
    (hJn_le : (compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep).n ≤ G.n + G.n * eB)
    (hJm_le : (compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep).m ≤ G.m + G.n * (eB * eB))
    (htbl_le : (tblDataPrefix entries numC).length ≤ tblCap) :
    let V := adjOf (vertPairs L G.n numC)
    let portsCap := start N numC
    let origVCap := start (fun k => N k ++ V k) numC
    let capV := G.n + G.n * eB
    let capE := G.m + G.n * (eB * eB)
    let A := mkRmFullArrs g h1 G.n G.m a eB numC portsCap origVCap
    let hp0 := h1 + rmFullPrepSpace eB G.n G.m a numC portsCap origVCap tblCap
    let J := compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep
    let b1 := h1 + 22
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    Assn.list h1 A.toList *
    rmFullPrepDeadNoH2 h1 G numC L N *
    rmFullH2WithOrigV h2 G origV *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list h9 X_J *
    Assn.list A.lid lid' *
    Assn.list (A.eSup + capE) (Wram.padList capE origE) *
    (A.stPtr + 6 ↦ J.n) * (A.stPtr + 7 ↦ J.m) *
    rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax ≤
    Assn.block h1 (hp0 - h1) := by
  intro V portsCap origVCap capV capE A hp0 J b1 h2 h3 h4 h5 h6 h7 h8 h9
  have hVsum : start V (numC + 1) = G.n := by
    dsimp only [V]
    have h2' := start_adjOf_eq (E := vertPairs L G.n numC) (n := numC + 1)
      (fun p hp => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp; dsimp only; split_ifs <;> wr_omega)
    have hlen : (vertPairs L G.n numC).length = G.n := by simp [vertPairs]
    wr_omega
  have hEsum : start (adjOf (edgePairs G L numC)) (numC + 1) = G.m := by
    have h2' := start_adjOf_eq (E := edgePairs G L numC) (n := numC + 1)
      (fun p hp => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; dsimp only [edgeOwner]; split_ifs <;> wr_omega)
    have hlen : (edgePairs G L numC).length = G.m := by simp [edgePairs, Graph.m]
    wr_omega
  -- Part A: `[h1, h9)`
  have hpartA :
      Assn.list h1 A.toList * rmFullPrepDeadNoH2 h1 G numC L N * rmFullH2WithOrigV h2 G origV *
      Assn.list h3 embRList *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
      Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) ≤
      Assn.block h1 (22 + phase1Space G.n G.m + bucketSpace G.n G.m numC) := by
    have hN_blk : Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
        Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
        Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) ≤
        Assn.block (h4 + G.n) ((G.n + 1) + (G.m + G.m)) := by
      rw [← adj_eq]
      have h1' : Assn.list (h4 + G.n) (offsets numC N) *
          Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) ≤ Assn.block (h4 + G.n) (G.n + 1) := by
        calc _ ≤ Assn.block (h4 + G.n) (numC + 1) * Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) := by
                gcongr; exact Assn.list_le_block (length_offsets numC N)
          _ = Assn.block (h4 + G.n) (G.n + 1) := by rw [block_merge_rf (by wr_omega)]; congr 1; wr_omega
      have h2' : Assn.list (h4 + G.n + G.n + 1) (targets numC N) *
          Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) ≤
          Assn.block (h4 + G.n + G.n + 1) (G.m + G.m) := by
        calc _ ≤ Assn.block (h4 + G.n + G.n + 1) (start N numC) *
                  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) := by
                gcongr; exact Assn.list_le_block (length_targets numC N)
          _ = Assn.block (h4 + G.n + G.n + 1) (G.m + G.m) := by rw [block_merge_rf (by wr_omega)]; congr 1; wr_omega
      calc _ = (Assn.list (h4 + G.n) (offsets numC N) * Assn.block (h4 + G.n + (numC + 1)) (G.n - numC)) *
                (Assn.list (h4 + G.n + G.n + 1) (targets numC N) *
                  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) := by ac_rfl
        _ ≤ Assn.block (h4 + G.n) (G.n + 1) * Assn.block (h4 + G.n + G.n + 1) (G.m + G.m) :=
            Assn.mul_le_mul_of_le h1' h2'
        _ = Assn.block (h4 + G.n) ((G.n + 1) + (G.m + G.m)) := block_merge_rf (by wr_omega)
    have hV_blk : Assn.adj h6 (h6 + numC + 2) (numC + 1) V ≤ Assn.block h6 (numC + 1 + 1 + G.n) := by
      rw [← adj_eq]
      calc _ ≤ Assn.block h6 (numC + 2) * Assn.block (h6 + numC + 2) G.n := by
              gcongr
              · exact Assn.list_le_block (length_offsets _ _)
              · exact Assn.list_le_block (by rw [length_targets, hVsum])
        _ = Assn.block h6 (numC + 1 + 1 + G.n) := block_merge_rf (by wr_omega)
    have hE_blk : Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) ≤
        Assn.block h8 (numC + 1 + 1 + G.m) := by
      rw [← adj_eq]
      calc _ ≤ Assn.block h8 (numC + 2) * Assn.block (h8 + numC + 2) G.m := by
              gcongr
              · exact Assn.list_le_block (length_offsets _ _)
              · exact Assn.list_le_block (by rw [length_targets, hEsum])
        _ = Assn.block h8 (numC + 1 + 1 + G.m) := block_merge_rf (by wr_omega)
    have hreordA :
        Assn.list h1 A.toList * rmFullPrepDeadNoH2 h1 G numC L N * rmFullH2WithOrigV h2 G origV *
        Assn.list h3 embRList *
        Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
        Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
        Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) =
        Assn.list h1 A.toList *
        Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
        rmFullH2WithOrigV h2 G origV *
        Assn.list h3 embRList *
        Assn.list h4 L *
        (Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
          Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
          Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) *
        Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
        Assn.block h5 (G.n + G.n) *
        Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
        Assn.block h7 (G.m + G.m) *
        Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) := by
      unfold rmFullPrepDeadNoH2
      dsimp only [b1, h2, h3, h4, h5, h6, h7, h8]
      ac_rfl
    calc _ = _ := hreordA
      _ ≤ Assn.block h1 22 *
            Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
            Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) *
            Assn.block h3 G.n *
            Assn.block h4 G.n *
            Assn.block (h4 + G.n) ((G.n + 1) + (G.m + G.m)) *
            Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
            Assn.block h5 (G.n + G.n) *
            Assn.block h6 (numC + 1 + 1 + G.n) *
            Assn.block h7 (G.m + G.m) *
            Assn.block h8 (numC + 1 + 1 + G.m) := by
          gcongr
          · exact Assn.list_le_block A.toList_length
          · exact rmFullH2WithOrigV_le_block hov
          · exact Assn.list_le_block hemb
          · exact Assn.list_le_block hL
      _ = Assn.block h1 (22 + phase1Space G.n G.m + bucketSpace G.n G.m numC) := by
          rw [block_merge_rf rfl,
              block_merge_rf (by dsimp only [h2, b1]; wr_omega),
              block_merge_rf (by dsimp only [h3, h2, b1]; wr_omega),
              block_merge_rf (by dsimp only [h4, h3, h2, b1]; wr_omega),
              block_merge_rf (by dsimp only [h4, h3, h2, b1]; wr_omega),
              block_merge_rf (by dsimp only [h4, h3, h2, b1]; wr_omega),
              block_merge_rf (by dsimp only [h5, h4, h3, h2, b1, phase1Space]; wr_omega),
              block_merge_rf (by dsimp only [h6, h5, b1, phase1Space]; wr_omega),
              block_merge_rf (by dsimp only [h7, h6, h5, b1, phase1Space]; wr_omega),
              block_merge_rf (by dsimp only [h8, h7, h6, h5, b1, phase1Space]; wr_omega)]
          congr 1; unfold phase1Space bucketSpace; wr_omega
  -- Part B: `[h9, hp0)`
  have hpartB :
      Assn.list h9 X_J * Assn.list A.lid lid' *
      Assn.list (A.eSup + capE) (Wram.padList capE origE) *
      (A.stPtr + 6 ↦ J.n) * (A.stPtr + 7 ↦ J.m) *
      rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax ≤
      Assn.block h9 (a + G.n + 6 + 2 + (capE + capE) + capV + capE + capE + capE + capE +
        numC + numC + portsCap + (numC + 1) + origVCap + (numC + 1) + tblCap) := by
    have hst8 : (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) * (A.stPtr + 2 ↦ hpEnd) * (A.stPtr + 3 ↦ eMax) *
        (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entries numC).length) *
        (A.stPtr + 6 ↦ J.n) * (A.stPtr + 7 ↦ J.m) ≤ Assn.block A.stPtr 8 := by
      calc _ ≤ Assn.block A.stPtr 1 * Assn.block (A.stPtr + 1) 1 * Assn.block (A.stPtr + 2) 1 *
                Assn.block (A.stPtr + 3) 1 * Assn.block (A.stPtr + 4) 1 * Assn.block (A.stPtr + 5) 1 *
                Assn.block (A.stPtr + 6) 1 * Assn.block (A.stPtr + 7) 1 := by
              gcongr <;> exact pt_le_block_rf _ _
        _ = Assn.block A.stPtr 8 := by
              repeat rw [block_merge_rf (by wr_omega)]
    have hcrE_len : (edgeCells J.edges).length ≤ capE + capE := by
      rw [length_edgeCells]; change J.m + J.m ≤ capE + capE; dsimp only [J]; wr_omega
    have hvo_len : (vOwnerPrefix C_R N H_rep numC).length ≤ capV := by
      rw [vOwnerPrefix_length]; exact hJn_le
    have heS_len : (eSupPrefix C_R H_rep numC).length ≤ capE := by
      rw [eSupPrefix_length, ← compactGraph_m C_R numC N (fun x => embRList.getD x 0) H_rep]; exact hJm_le
    have heO_len : origE.length ≤ capE := by dsimp only [capE]; wr_omega
    have heU_len : (eLocUPrefix C_R H_rep numC).length ≤ capE := by
      rw [eLocUPrefix_length, ← compactGraph_m C_R numC N (fun x => embRList.getD x 0) H_rep]; exact hJm_le
    have heV_len : (eLocVPrefix C_R H_rep numC).length ≤ capE := by
      rw [eLocVPrefix_length, ← compactGraph_m C_R numC N (fun x => embRList.getD x 0) H_rep]; exact hJm_le
    have hrn_len : (repNPrefix H_rep numC).length = numC := by simp [repNPrefix]
    have hrpo_len : (repPrivOffPrefix C_R N H_rep numC).length = numC := by simp [repPrivOffPrefix]
    have hpd_len : (portsPrefix N (fun x => embRList.getD x 0) numC).length = portsCap := by
      unfold portsPrefix; rw [length_targets, start_map_eq_rf]
    have hovo_len : (offsets numC (fun k => N k ++ V k)).length = numC + 1 := length_offsets _ _
    have hovd_len : (origVDataPrefix G L N numC numC).length = origVCap := by
      unfold origVDataPrefix; rw [length_targets]
    have hto_len : (offsets numC (fun k => encodeFolioTable (entries k))).length = numC + 1 :=
      length_offsets _ _
    unfold rmModLoopPostStateMem
    dsimp only
    calc _ = Assn.list h9 X_J * Assn.list A.lid lid' *
              ((A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) * (A.stPtr + 2 ↦ hpEnd) * (A.stPtr + 3 ↦ eMax) *
                (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entries numC).length) *
                (A.stPtr + 6 ↦ J.n) * (A.stPtr + 7 ↦ J.m)) *
              Assn.list A.outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
              Assn.list A.vOwner (Wram.padList capV (vOwnerPrefix C_R N H_rep numC)) *
              Assn.list A.eSup (Wram.padList capE (eSupPrefix C_R H_rep numC)) *
              Assn.list (A.eSup + capE) (Wram.padList capE origE) *
              Assn.list A.eLocU (Wram.padList capE (eLocUPrefix C_R H_rep numC)) *
              Assn.list A.eLocV (Wram.padList capE (eLocVPrefix C_R H_rep numC)) *
              Assn.list A.repN (repNPrefix H_rep numC) *
              Assn.list A.repPrivOff (repPrivOffPrefix C_R N H_rep numC) *
              Assn.list A.portsData (portsPrefix N (fun x => embRList.getD x 0) numC) *
              Assn.list A.origVOff (offsets numC (fun k => N k ++ V k)) *
              Assn.list A.origVData (origVDataPrefix G L N numC numC) *
              Assn.list A.tblOff (offsets numC (fun k => encodeFolioTable (entries k))) *
              Assn.list A.tblData (Wram.padList tblCap (tblDataPrefix entries numC)) := by ac_rfl
      _ ≤ Assn.block h9 a * Assn.block A.lid G.n * Assn.block A.stPtr 8 *
            Assn.block A.outE (capE + capE) * Assn.block A.vOwner capV *
            Assn.block A.eSup capE * Assn.block (A.eSup + capE) capE *
            Assn.block A.eLocU capE * Assn.block A.eLocV capE *
            Assn.block A.repN numC * Assn.block A.repPrivOff numC *
            Assn.block A.portsData portsCap * Assn.block A.origVOff (numC + 1) *
            Assn.block A.origVData origVCap * Assn.block A.tblOff (numC + 1) *
            Assn.block A.tblData tblCap := by
          gcongr
          · exact Assn.list_le_block hXJ
          · exact Assn.list_le_block hlid
          · exact Assn.list_le_block (Wram.length_padList hcrE_len)
          · exact Assn.list_le_block (Wram.length_padList hvo_len)
          · exact Assn.list_le_block (Wram.length_padList heS_len)
          · exact Assn.list_le_block (Wram.length_padList heO_len)
          · exact Assn.list_le_block (Wram.length_padList heU_len)
          · exact Assn.list_le_block (Wram.length_padList heV_len)
          · exact Assn.list_le_block hrn_len
          · exact Assn.list_le_block hrpo_len
          · exact Assn.list_le_block hpd_len
          · exact Assn.list_le_block hovo_len
          · exact Assn.list_le_block hovd_len
          · exact Assn.list_le_block hto_len
          · exact Assn.list_le_block (Wram.length_padList htbl_le)
      _ = Assn.block h9 (a + G.n + 6 + 2 + (capE + capE) + capV + capE + capE + capE + capE +
            numC + numC + portsCap + (numC + 1) + origVCap + (numC + 1) + tblCap) := by
          have haddrs :
              A.lid = h9 + a ∧
              A.stPtr = h9 + a + G.n ∧
              A.outE = A.stPtr + 8 ∧
              A.vOwner = A.outE + (capE + capE) ∧
              A.eSup = A.vOwner + capV ∧
              A.eLocU = A.eSup + capE + capE ∧
              A.eLocV = A.eLocU + capE ∧
              A.repN = A.eLocV + capE ∧
              A.repPrivOff = A.repN + numC ∧
              A.portsData = A.repPrivOff + numC ∧
              A.origVOff = A.portsData + portsCap ∧
              A.origVData = A.origVOff + (numC + 1) ∧
              A.tblOff = A.origVData + origVCap ∧
              A.tblData = A.tblOff + (numC + 1) := by
            dsimp only [A, mkRmFullArrs, h9, h5, b1, capV, capE]
            refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
              by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
          rw [block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega),
              block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega),
              block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega),
              block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega),
              block_merge_rf (by wr_omega), block_merge_rf (by wr_omega), block_merge_rf (by wr_omega)]
  calc _ = (Assn.list h1 A.toList * rmFullPrepDeadNoH2 h1 G numC L N * rmFullH2WithOrigV h2 G origV *
              Assn.list h3 embRList *
              Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
              Assn.adj h6 (h6 + numC + 2) (numC + 1) V *
              Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC))) *
            (Assn.list h9 X_J * Assn.list A.lid lid' *
              Assn.list (A.eSup + capE) (Wram.padList capE origE) *
              (A.stPtr + 6 ↦ J.n) * (A.stPtr + 7 ↦ J.m) *
              rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax) := by
          ac_rfl
    _ ≤ Assn.block h1 (22 + phase1Space G.n G.m + bucketSpace G.n G.m numC) *
          Assn.block h9 (a + G.n + 6 + 2 + (capE + capE) + capV + capE + capE + capE + capE +
            numC + numC + portsCap + (numC + 1) + origVCap + (numC + 1) + tblCap) :=
        Assn.mul_le_mul_of_le hpartA hpartB
    _ = Assn.block h1 (hp0 - h1) := by
        rw [block_merge_rf (by dsimp only [h9, h5, b1]; wr_omega)]
        congr 1; dsimp only [hp0, rmFullPrepSpace, capV, capE]; wr_omega

end MinorDecomp
