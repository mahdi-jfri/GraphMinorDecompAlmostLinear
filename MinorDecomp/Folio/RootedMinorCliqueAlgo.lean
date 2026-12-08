module

public import MinorDecomp.Folio.CliqueGroupBranchesAlgo
public import MinorDecomp.Folio.GenericToTableAlgo
public import MinorDecomp.Folio.GenericFolioAlgo
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Clique-to-Table & Rows-or-Clique Dispatcher (`RootedMinorCliqueAlgo`)

Provides reusable bump-allocator procedures for Lemma 14.1 (used in both the base case `a = 0`
and the recursive step `a ≥ 1`):

1. `cliqueRunGfProg`: runs `groupCliqueProg` (`CliqueGroupBranchesAlgo`) + `genericFolio`
   (`GenericFolioAlgo`, `[KPS, Lemma 8.1]`) and writes `(outPtr, out.length)` at `hp, hp + 1`.
2. `cliquePackTblProg`: runs `gfGenRowTable` + `genericToTableProg` (`GenericToTableAlgo`) to
   deduplicate the generic-folio stream into `encodeFolioTable entries`.
3. `runGenericCliqueToTableProg`: composes `cliqueRunGfProg` and `cliquePackTblProg`.
4. `rmSolveRowsOrCliqueProg`: invokes `RowsOrCliqueContract.modelEntry` on `(J, X, d, h)` and
   dispatches on the returned tag (`0` = folio table directly, `1` = `K_h`-model passed through
   `runGenericCliqueToTableProg`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private lemma pure_eq_one' {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  simp [h]

private lemma free_le_gc (a n : ℕ) : Assn.free a n ≤ Assn.gc :=
  (Assn.noDebt_list a (List.replicate n 0)).le_gc

private lemma pts2_le_block (a x y : ℕ) : (a ↦ x) * (a + 1 ↦ y) ≤ Assn.block a 2 :=
  le_trans (Assn.mul_le_mul_of_le (pt_le_block a x) (pt_le_block (a + 1) y))
    (le_of_eq (block_merge_eq (a := a) (n := 1) (m := 1) rfl))

private lemma genericToTableCost_mono_out {a d gn out₁ out₂ : ℕ} (h : out₁ ≤ out₂) :
    genericToTableCost a d gn out₁ ≤ genericToTableCost a d gn out₂ := by
  unfold genericToTableCost; dsimp only; wr_omega

private lemma completeGraph_m_le_sq (g : ℕ) : (completeGraph g).m ≤ g * g := by
  unfold completeGraph Graph.m
  rw [List.length_flatMap]
  have hgo : ∀ k ≤ g, ((List.range k).map fun i =>
      ((List.range g).filterMap fun j => if i < j then some (i, j) else none).length).sum ≤ k * g := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hle : ((List.range g).filterMap fun j => if k < j then some (k, j) else none).length ≤ g :=
        le_trans (List.length_filterMap_le _ _) List.length_range.le
      have := ih (by wr_omega)
      have hmul : (k + 1) * g = k * g + g := Nat.add_mul k 1 g ▸ by simp
      wr_omega
  exact hgo g le_rfl

private lemma minorModelAssn_le_blocks {brOff brVerts clEdges g jN : ℕ} {M' : MinorModel}
    (hstart : start (fun i => M'.branch.getD i []) g ≤ jN)
    (heLen : M'.edge.length = (completeGraph g).m) :
    minorModelAssn brOff brVerts clEdges g M' *
      Assn.block (brVerts + start (fun i => M'.branch.getD i []) g)
        (jN - start (fun i => M'.branch.getD i []) g) ≤
      Assn.block brOff (g + 1) * Assn.block brVerts jN * Assn.block clEdges (completeGraph g).m := by
  unfold minorModelAssn
  have h1 : Assn.list brOff (offsets g fun i => M'.branch.getD i []) ≤ Assn.block brOff (g + 1) :=
    Assn.list_le_block (length_offsets g _)
  have h2 : Assn.list brVerts (targets g fun i => M'.branch.getD i []) *
      Assn.block (brVerts + start (fun i => M'.branch.getD i []) g)
        (jN - start (fun i => M'.branch.getD i []) g) ≤ Assn.block brVerts jN := by
    calc _ ≤ Assn.block brVerts (start (fun i => M'.branch.getD i []) g) *
            Assn.block (brVerts + start (fun i => M'.branch.getD i []) g)
              (jN - start (fun i => M'.branch.getD i []) g) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_targets g _)) le_rfl
      _ = Assn.block brVerts jN := by
          rw [block_merge_eq rfl]; congr 1; wr_omega
  have h3 : Assn.list clEdges M'.edge ≤ Assn.block clEdges (completeGraph g).m :=
    Assn.list_le_block heLen
  calc Assn.list brOff (offsets g fun i => M'.branch.getD i []) *
        Assn.list brVerts (targets g fun i => M'.branch.getD i []) *
        Assn.list clEdges M'.edge *
        Assn.block (brVerts + start (fun i => M'.branch.getD i []) g)
          (jN - start (fun i => M'.branch.getD i []) g)
      = Assn.list brOff (offsets g fun i => M'.branch.getD i []) *
        (Assn.list brVerts (targets g fun i => M'.branch.getD i []) *
          Assn.block (brVerts + start (fun i => M'.branch.getD i []) g)
            (jN - start (fun i => M'.branch.getD i []) g)) *
        Assn.list clEdges M'.edge := by ac_rfl
    _ ≤ Assn.block brOff (g + 1) * Assn.block brVerts jN * Assn.block clEdges (completeGraph g).m :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3

/-! ## Section 1: `cliqueRunGfProg` (group clique + `genericFolio`) -/

def cliqueRunGfSpace (C_gf : ℕ × ℕ → ℕ) (a d g gn jSize : ℕ) : ℕ :=
  2 + (g + 1) + (gn + 1) + g * g + gn + 1 + C_gf (a, d) * (jSize + 1)

def cliqueRunGfCost (C_gf : ℕ × ℕ → ℕ) (a d h g gn jSize mEncLen : ℕ) : ℕ :=
  groupCliqueCost gn h g mEncLen + C_gf (a, d) * (jSize + 1) + 160

wram_def cliqueRunGfProg (groupP genFolioP : ℕ)
    (gPtr, a, xPtr, d, h, groupSize, g, mPtr, hp) {
  gn := mem[gPtr]
  brOff := hp + 2
  brVerts := brOff + g + 1
  clEdges := brVerts + gn + 1
  seenBuf := clEdges + g * g
  posCell := seenBuf + gn
  mG := groupP(h, groupSize, g, gn, mPtr, brOff, brVerts, clEdges, seenBuf, posCell)
  gfHp := posCell + 1
  v1 := genFolioP(a, d, gPtr, xPtr, brOff, brVerts, clEdges, g, gfHp)
  genPtr := mem[gfHp]
  genLen := mem[gfHp + 1]
  mem[hp] := genPtr
  mem[hp + 1] := genLen
  return v1
}

def CliqueRunGfPre (w : ℕ) (C_gf : ℕ × ℕ → ℕ)
    (J : Graph) (X : List ℕ) (d h groupSize g : ℕ) (M : MinorModel) (r : ℕ)
    (gPtr xPtr mPtr hp : ℕ) : Prop :=
  J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧
  1 ≤ groupSize ∧ g * groupSize ≤ h ∧ 3 * X.length + d ≤ g ∧
  M.IsModel (completeGraph h) J ∧
  IsWellLinkedClique J X.toFinset g (groupCliqueModel h groupSize g M) ∧
  gPtr + J.encode.length < 2 ^ w ∧
  xPtr + X.length < 2 ^ w ∧
  mPtr + M.encode.length < 2 ^ w ∧
  hp + cliqueRunGfSpace C_gf X.length d g J.n J.size + r < 2 ^ w ∧
  M.encode.length + 2 < 2 ^ w ∧
  h * h + 4 < 2 ^ w ∧
  g * g + 4 < 2 ^ w

def cliqueRunGfSpec (w : ℕ) (C_gf : ℕ × ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ × ℕ × MinorModel × ℕ) where
  pre := fun (J, X, d, h, groupSize, g, M, r) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (mPtr : ℕ) (hp : ℕ),
    ⌜args = [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] ∧
      CliqueRunGfPre w C_gf J X d h groupSize g M r gPtr xPtr mPtr hp⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.list mPtr M.encode *
    Assn.free hp (cliqueRunGfSpace C_gf X.length d g J.n J.size + r)
  post := fun (J, X, d, h, groupSize, g, M, r) args v1 =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (mPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v1 ∧
      v1 ≤ hp + cliqueRunGfSpace C_gf X.length d g J.n J.size ∧
      out.length ≤ C_gf (X.length, d) * (J.size + 1) ∧
      IsGenericFolioOutput J X.toFinset d out⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.list mPtr M.encode *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v1 - (outPtr + out.length)) *
    Assn.free v1 r

private lemma free_split_clique_prefix (hp g gn gfBud rem : ℕ) :
    Assn.free hp (2 + (g + 1) + (gn + 1) + g * g + gn + 1 + gfBud + rem) =
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      Assn.free (hp + 2) (g + 1) *
      Assn.free (hp + 2 + g + 1) gn *
      Assn.free (hp + 2 + g + 1 + gn) 1 *
      Assn.free (hp + 2 + g + 1 + gn + 1) (completeGraph g).m *
      Assn.free (hp + 2 + g + 1 + gn + 1 + (completeGraph g).m) (g * g - (completeGraph g).m) *
      Assn.free (hp + 2 + g + 1 + gn + 1 + g * g) gn *
      Assn.free (hp + 2 + g + 1 + gn + 1 + g * g + gn) 1 *
      Assn.free (hp + 2 + g + 1 + gn + 1 + g * g + gn + 1) (gfBud + rem) := by
  have hm := completeGraph_m_le_sq g
  rw [show 2 + (g + 1) + (gn + 1) + g * g + gn + 1 + gfBud + rem =
      2 + ((g + 1) + (gn + (1 + ((completeGraph g).m + ((g * g - (completeGraph g).m) +
        (gn + (1 + (gfBud + rem)))))))) by wr_omega]
  repeat rw [free_split]
  have h0 : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
    simp [Assn.free, Assn.list, List.replicate_succ]
  have h1 : hp + 2 + (g + 1) = hp + 2 + g + 1 := by wr_omega
  have h2 : hp + 2 + g + 1 + gn + 1 + (completeGraph g).m + (g * g - (completeGraph g).m) =
      hp + 2 + g + 1 + gn + 1 + g * g := by wr_omega
  rw [h0]; simp only [h1, h2, mul_assoc]

theorem cliqueRunGf_meets {w : ℕ} {C_gf : ℕ × ℕ → ℕ}
    {prog : Program} {f groupP genFolioP : ℕ}
    (hproc : prog.procs[f]? = some (cliqueRunGfProg groupP genFolioP))
    (hgrp : Meets w prog groupP ((groupCliqueSpec w).withCost fun x _ =>
      groupCliqueCost x.1.n x.2.1 x.2.2.2.1 x.2.2.2.2.encode.length))
    (hgf : Meets w prog genFolioP (genericFolioSpec w C_gf)) :
    Meets w prog f ((cliqueRunGfSpec w C_gf).withCost fun x _ =>
      cliqueRunGfCost C_gf x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1
        x.1.n x.1.size x.2.2.2.2.2.2.1.encode.length) := by
  sep_enter ⟨J, X, d, h, groupSize, g, M, r⟩ with hpre
  wr_set gfBud := C_gf (X.length, d) * (J.size + 1)
  have hhpW : hp + (2 + (g + 1) + (J.n + 1) + g * g + J.n + 1 + gfBud) + r < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hgW : gPtr + J.encode.length < 2 ^ w := hpre.2.2.2.2.2.2.2.2.1
  have hJ_enc_pos : 0 < J.encode.length := by simp [Graph.encode]
  have hmG_le : (completeGraph g).m ≤ g * g := completeGraph_m_le_sq g
  have hgrp_aux : J.IsValid ∧ 1 ≤ groupSize ∧ g * groupSize ≤ h ∧ M.IsModel (completeGraph h) J ∧
      mPtr + M.encode.length < 2 ^ w ∧ M.encode.length + 2 < 2 ^ w ∧ h * h + 4 < 2 ^ w ∧ g * g + 4 < 2 ^ w :=
    ⟨hpre.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  unfold cliqueRunGfSpace
  sep_apply (free_split_clique_prefix hp g J.n gfBud r)
  sep_apply (free_le_block (hp + 2) (g + 1))
  sep_apply (free_le_block (hp + 2 + g + 1) J.n)
  sep_apply (free_le_block (hp + 2 + g + 1 + J.n) 1)
  sep_apply (free_le_block (hp + 2 + g + 1 + J.n + 1) (completeGraph g).m)
  sep_apply (free_le_block (hp + 2 + g + 1 + J.n + 1 + (completeGraph g).m) (g * g - (completeGraph g).m))
  sep_apply (free_le_block (hp + 2 + g + 1 + J.n + 1 + g * g) J.n)
  sep_apply (free_le_block (hp + 2 + g + 1 + J.n + 1 + g * g + J.n) 1)
  sep_step -- gn
  have hgn_eq : gn = J.n := by rw [‹gn = _›]; rfl
  subst hgn_eq
  sep_step -- brOff
  sep_step -- brVerts
  sep_step -- clEdges
  sep_step -- seenBuf
  sep_step -- posCell
  have hbrV : brVerts = hp + 2 + g + 1 := by wr_omega
  have hclE : clEdges = hp + 2 + g + 1 + J.n + 1 := by wr_omega
  have hsnB : seenBuf = hp + 2 + g + 1 + J.n + 1 + g * g := by wr_omega
  have hpsC : posCell = hp + 2 + g + 1 + J.n + 1 + g * g + J.n := by wr_omega
  subst hpsC; subst hsnB; subst hclE; subst hbrV
  rcases hgrp_aux with ⟨hJ, hgs1, hga, hM, hmW, hmLenW, hh2W, hg2W⟩
  sep_step from (J, h, groupSize, g, M) -- mG := groupP(...)
  clear hmW hmLenW hh2W
  wr_set M' := dedupGroupModel J.n h groupSize g M
  have hM'_nd : ∀ q < g, (M'.branch.getD q []).Nodup := dedupGroupModel_nodup hga hM
  have hM'_wl : IsWellLinkedClique J X.toFinset g M' :=
    isWellLinkedClique_of_branchSet_eq
      (by simp [M', dedupGroupModel, groupCliqueModel])
      (dedupGroupModel_branchSet hga hM)
      rfl hpre.2.2.2.2.2.2.2.1
  have hM'_edge_len : M'.edge.length = (completeGraph g).m := hM'_wl.1.2.1
  sep_step -- gfHp
  have hgf_aux : X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧ 3 * X.length + d ≤ g ∧
      xPtr + X.length < 2 ^ w :=
    ⟨hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.1⟩
  clear hpre
  rcases hgf_aux with ⟨hX_nd, hX_lt, h3ad, hxW⟩
  sep_step from ⟨X.length, d, J, X, g, M', r⟩ -- v1 := genFolioP(...)
  sep_step -- genPtr := mem[gfHp]
  sep_step -- genLen := mem[gfHp + 1]
  sep_step -- mem[hp] := genPtr
  sep_step -- mem[hp + 1] := genLen
  -- Merge prefix scratch + minorModelAssn + gfHp header into `Assn.block (hp + 2) (outPtr - (hp + 2))`
  sep_apply (minorModelAssn_le_blocks ‹start _ g ≤ J.n› hM'_edge_len)
  wr_set gfHp0 := hp + 2 + g + 1 + J.n + 1 + g * g + J.n + 1
  have hpre1 : Assn.block (hp + 2) (g + 1) * Assn.block (hp + 2 + g + 1) J.n *
      Assn.block (hp + 2 + g + 1 + J.n) 1 *
      Assn.block (hp + 2 + g + 1 + J.n + 1) (completeGraph g).m *
      Assn.block (hp + 2 + g + 1 + J.n + 1 + (completeGraph g).m) (g * g - (completeGraph g).m) =
      Assn.block (hp + 2) ((g + 1) + J.n + 1 + g * g) := by
    rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
      block_merge_eq (by wr_omega)]
    congr 1; wr_omega
  sep_apply hpre1
  have hpre2 : Assn.block (hp + 2) ((g + 1) + J.n + 1 + g * g) *
      Assn.block (hp + 2 + g + 1 + J.n + 1 + g * g) J.n *
      Assn.block (hp + 2 + g + 1 + J.n + 1 + g * g + J.n) 1 *
      (gfHp0 ↦ outPtr) * (gfHp0 + 1 ↦ out.length) *
      Assn.block (gfHp0 + 2) (outPtr - (gfHp0 + 2)) ≤
      Assn.block (hp + 2) (outPtr - (hp + 2)) := by
    have hgfh : (gfHp0 ↦ outPtr) * (gfHp0 + 1 ↦ out.length) ≤ Assn.block gfHp0 2 :=
      pts2_le_block gfHp0 outPtr out.length
    calc _ = Assn.block (hp + 2) ((g + 1) + J.n + 1 + g * g) *
              Assn.block (hp + 2 + g + 1 + J.n + 1 + g * g) J.n *
              Assn.block (hp + 2 + g + 1 + J.n + 1 + g * g + J.n) 1 *
              ((gfHp0 ↦ outPtr) * (gfHp0 + 1 ↦ out.length)) *
              Assn.block (gfHp0 + 2) (outPtr - (gfHp0 + 2)) := by ac_rfl
      _ ≤ Assn.block (hp + 2) ((g + 1) + J.n + 1 + g * g) *
            Assn.block (hp + 2 + g + 1 + J.n + 1 + g * g) J.n *
            Assn.block (hp + 2 + g + 1 + J.n + 1 + g * g + J.n) 1 *
            Assn.block gfHp0 2 *
            Assn.block (gfHp0 + 2) (outPtr - (gfHp0 + 2)) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hgfh) le_rfl
      _ = Assn.block (hp + 2) (outPtr - (hp + 2)) := by
          rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by dsimp only [gfHp0]; wr_omega),
            block_merge_eq (by dsimp only [gfHp0]; wr_omega)]
          congr 1; dsimp only [gfHp0]; wr_omega
  sep_apply hpre2
  have hcr : (groupCliqueCost J.n h g M.encode.length : ℤ) + (gfBud : ℤ) + 120 ≤
      (cliqueRunGfCost C_gf X.length d h g J.n J.size M.encode.length : ℤ) := by
    unfold cliqueRunGfCost; dsimp only [gfBud]; push_cast; wr_omega
  refine SE.ret (EvalsTo.reg 17) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ mPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ out) le_rfl)
  have hv1_le : v1 ≤ hp + cliqueRunGfSpace C_gf X.length d g J.n J.size := by
    unfold cliqueRunGfSpace; dsimp only [gfHp0, gfBud] at *; wr_omega
  have hout_le : out.length ≤ C_gf (X.length, d) * (J.size + 1) := by
    dsimp only [gfHp0, gfBud] at *; wr_omega
  have hret_pure : [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] =
      [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v1 ∧
      v1 ≤ hp + cliqueRunGfSpace C_gf X.length d g J.n J.size ∧
      out.length ≤ C_gf (X.length, d) * (J.size + 1) ∧
      IsGenericFolioOutput J X.toFinset d out :=
    ⟨rfl, by dsimp only [gfHp0] at *; wr_omega, by wr_omega, hv1_le, hout_le, ‹IsGenericFolioOutput J X.toFinset d out›⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list gPtr J.encode = _A0
  generalize Assn.list xPtr X = _A1
  generalize Assn.list mPtr M.encode = _A2
  generalize (hp ↦ outPtr) = _A3
  generalize (hp + 1 ↦ out.length) = _A4
  generalize Assn.block (hp + 2) (outPtr - (hp + 2)) = _A5
  generalize Assn.list outPtr out = _A6
  generalize Assn.block (outPtr + out.length) (v1 - (outPtr + out.length)) = _A7
  generalize Assn.free v1 r = _A8
  exact le_of_eq (by ac_rfl)

/-! ## Section 2: `cliqueGenTblProg` and `cliquePackTblProg` (`gfGenRowTable` + `genericToTableProg`) -/

def cliqueGenTblSpace (a d : ℕ) : ℕ :=
  gfRowGenScratch a d + (rowTable a d).length

def cliqueGenTblCost (a d : ℕ) : ℕ :=
  gfGenRowTableCost a d + 80

wram_def cliqueGenTblProg (genTblP : ℕ) (a, d, hp, v1) {
  K := a + d
  K2 := K * K
  genScrSz := 3 * K2 + 2 * K + a + 4
  rowTblPtr := v1 + genScrSz
  x := genTblP(a, d, rowTblPtr, v1, hp)
  rowTblLen := mem[hp]
  return rowTblPtr + rowTblLen
}

def cliqueGenTblSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, d) args => ⨆ (hp : ℕ) (v1 : ℕ),
    ⌜args = [a, d, hp, v1] ∧
      hp + 2 < 2 ^ w ∧
      v1 + cliqueGenTblSpace a d < 2 ^ w ∧
      2 * (a + d) * (a + d) + 4 * (a + d) + 10 < 2 ^ w ∧
      (allCanonicalRowSpecs a d).length + 2 ^ ((a + d) * (a + d)) + 2 < 2 ^ w ∧
      (rowTable a d).length + 2 < 2 ^ w⌝ *
    Assn.block hp 2 *
    Assn.free v1 (cliqueGenTblSpace a d)
  post := fun (a, d) args res => ⨆ (hp : ℕ) (v1 : ℕ),
    ⌜args = [a, d, hp, v1] ∧ res = v1 + cliqueGenTblSpace a d⌝ *
    Assn.list hp [(rowTable a d).length, (allCanonicalRowSpecs a d).length] *
    Assn.block v1 (cliqueGenTblSpace a d)

theorem cliqueGenTbl_meets {w : ℕ} {prog : Program} {f genTblP : ℕ}
    (hproc : prog.procs[f]? = some (cliqueGenTblProg genTblP))
    (hgt : Meets w prog genTblP ((gfGenRowTableSpec w).withCost fun x _ => gfGenRowTableCost x.1 x.2)) :
    Meets w prog f ((cliqueGenTblSpec w).withCost fun x _ => cliqueGenTblCost x.1 x.2) := by
  sep_enter ⟨a, d⟩ with hhp2W hv1W hK2W hnrW hrtW
  wr_set K := a + d
  wr_set genScrSz := gfRowGenScratch a d
  wr_set rowTblLen := (rowTable a d).length
  have hsp : cliqueGenTblSpace a d = genScrSz + rowTblLen := rfl
  have hK2_lt : K * K < 2 ^ w := by
    have h1 : K * K ≤ 2 * K * K := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
    dsimp only [K] at h1 hK2W ⊢; wr_omega
  have hK2W' : (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w := by
    have : (a + d) * (a + d) * 2 = 2 * (a + d) * (a + d) := by ring
    dsimp only [K] at hK2W; wr_omega
  have hgsz_eq0 : 3 * (K * K) + 2 * K + a + 4 = genScrSz := by
    unfold genScrSz gfRowGenScratch; dsimp only [K]; ring
  have h3K2W : 3 * (K * K) + 2 * K + a + 4 < 2 ^ w := by rw [hgsz_eq0]; dsimp only [cliqueGenTblSpace] at hv1W; wr_omega
  rw [hsp]
  sep_apply (free_split v1 genScrSz rowTblLen)
  sep_step -- K
  sep_step -- K2
  have hK2_eq : K2 = K * K := ‹K2 = _›
  subst hK2_eq
  sep_step -- genScrSz
  have hgsz_eq : genScrSz_1 = genScrSz := by rw [‹genScrSz_1 = _›]; exact hgsz_eq0
  subst hgsz_eq
  sep_step -- rowTblPtr
  sep_step from (a, d) -- genTblP
  sep_step -- rowTblLen
  have hrtl_eq : rowTblLen_1 = rowTblLen := by rw [‹rowTblLen_1 = _›]; rfl
  subst hrtl_eq
  sep_apply (show Assn.block v1 genScrSz * Assn.list (v1 + genScrSz) (rowTable a d) ≤
      Assn.block v1 (cliqueGenTblSpace a d) by
    calc _ ≤ Assn.block v1 genScrSz * Assn.block (v1 + genScrSz) rowTblLen :=
          Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)
      _ = Assn.block v1 (cliqueGenTblSpace a d) := block_merge_eq rfl)
  have hcr : (gfGenRowTableCost a d : ℤ) + 60 ≤ (cliqueGenTblCost a d : ℤ) := by
    unfold cliqueGenTblCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.add (EvalsTo.reg 7) (EvalsTo.reg 9)
    (by simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero]; wr_omega)) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ v1) le_rfl)
  have hret_pure : [a, d, hp, v1] = [a, d, hp, v1] ∧ v1 + genScrSz + rowTblLen = v1 + cliqueGenTblSpace a d :=
    ⟨rfl, by rw [hsp, Nat.add_assoc]⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list hp [rowTblLen, (allCanonicalRowSpecs a d).length] = _G0
  generalize Assn.block v1 (cliqueGenTblSpace a d) = _G1
  exact le_of_eq (by ac_rfl)

wram_def packToTblScrSzProg (a, d, gn) {
  K := a + d
  K2 := K * K
  return 2 * gn + 4 * K2 + 5 * K + 4 * a + 5
}

def packToTblScrSzSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, d, gn) args =>
    ⌜args = [a, d, gn] ∧ genericToTableScratch a d gn < 2 ^ w⌝
  post := fun (a, d, gn) args res =>
    ⌜args = [a, d, gn] ∧ res = genericToTableScratch a d gn⌝

theorem packToTblScrSz_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some packToTblScrSzProg) :
    Meets w prog f ((packToTblScrSzSpec w).withCost fun _ _ => 40) := by
  sep_enter ⟨a, d, gn⟩ with hW
  have heq : 2 * gn + 4 * ((a + d) * (a + d)) + 5 * (a + d) + 4 * a + 5 = genericToTableScratch a d gn := by
    unfold genericToTableScratch rowIsoScratch; ring
  have hW' : 2 * gn + 4 * ((a + d) * (a + d)) + 5 * (a + d) + 4 * a + 5 < 2 ^ w := by rw [heq]; exact hW
  sep_step -- K
  sep_step -- K2
  sep_step -- return

wram_def packOutCapProg (a, d, numChunks, genLen) {
  K := a + d
  K2 := K * K
  rowBufLen := 2 * K2 + 2 * K + a + 3
  return 1 + numChunks * rowBufLen + genLen
}

def packOutCapSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, d, genLen) args =>
    ⌜args = [a, d, (allCanonicalRowSpecs a d).length, genLen] ∧
      genericToTableOutCap a d genLen < 2 ^ w ∧
      2 * (a + d) * (a + d) + 4 * (a + d) + 10 < 2 ^ w⌝
  post := fun (a, d, genLen) args res =>
    ⌜args = [a, d, (allCanonicalRowSpecs a d).length, genLen] ∧
      res = genericToTableOutCap a d genLen⌝

theorem packOutCap_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some packOutCapProg) :
    Meets w prog f ((packOutCapSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨a, d, genLen⟩ with hW hK2W
  have hK2_lt : (a + d) * (a + d) < 2 ^ w := by
    have h1 : (a + d) * (a + d) ≤ 2 * (a + d) * (a + d) := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hoc : 1 + (allCanonicalRowSpecs a d).length * (2 * ((a + d) * (a + d)) + 2 * (a + d) + a + 3) + genLen =
      genericToTableOutCap a d genLen := by
    unfold genericToTableOutCap; dsimp only; congr 2; congr 1; ring
  have hW' : 1 + (allCanonicalRowSpecs a d).length * (2 * ((a + d) * (a + d)) + 2 * (a + d) + a + 3) + genLen < 2 ^ w := by
    rw [hoc]; exact hW
  have hrbW : 2 * ((a + d) * (a + d)) + 2 * (a + d) + a + 3 < 2 ^ w := by
    have : 2 * ((a + d) * (a + d)) = 2 * (a + d) * (a + d) := by ring
    wr_omega
  sep_step -- K
  sep_step -- K2
  have hK2_eq : K2 = (a + d) * (a + d) := ‹K2 = _›
  subst hK2_eq
  sep_step -- rowBufLen
  sep_step -- return

def cliquePackTblSpace (a d gn outBud : ℕ) : ℕ :=
  cliqueGenTblSpace a d +
  genericToTableScratch a d gn + genericToTableOutCap a d outBud

def cliquePackTblCost (a d gn outBud : ℕ) : ℕ :=
  cliqueGenTblCost a d + genericToTableCost a d gn outBud + 280

wram_def cliquePackTblProg (genTblSubP scrSzP outCapP toTblP : ℕ)
    (gPtr, a, xPtr, d, genPtr, genLen, hp, v1) {
  toTblScr := genTblSubP(a, d, hp, v1)
  numChunks := mem[hp + 1]
  gn := mem[gPtr]
  toTblScrSz := scrSzP(a, d, gn)
  tblOut := toTblScr + toTblScrSz
  outCap := outCapP(a, d, numChunks, genLen)
  tblEnd := toTblP(gPtr, a, xPtr, d, numChunks, genPtr, tblOut, toTblScr)
  mem[hp] := tblOut
  mem[hp + 1] := tblEnd - tblOut
  return tblOut + outCap
}

def CliquePackTblPre (w : ℕ) (J : Graph) (X : List ℕ) (d : ℕ) (out : List ℕ) (outBud r : ℕ)
    (gPtr xPtr genPtr hp v1 : ℕ) : Prop :=
  J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧
  out.length ≤ outBud ∧ IsGenericFolioOutput J X.toFinset d out ∧
  gPtr + J.encode.length < 2 ^ w ∧
  xPtr + X.length < 2 ^ w ∧
  genPtr + out.length < 2 ^ w ∧
  hp + 2 < 2 ^ w ∧
  v1 + cliquePackTblSpace X.length d J.n outBud + r < 2 ^ w ∧
  2 * J.m + 4 < 2 ^ w ∧ J.n + 2 < 2 ^ w ∧
  2 * (X.length + d) * (X.length + d) + 4 * (X.length + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs X.length d).length + 2 ^ ((X.length + d) * (X.length + d)) + 2 < 2 ^ w ∧
  (rowTable X.length d).length + 2 < 2 ^ w ∧
  outBud + 2 < 2 ^ w

def cliquePackTblSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (J, X, d, out, outBud, r) args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (genPtr : ℕ) (hp : ℕ) (v1 : ℕ),
    ⌜args = [gPtr, X.length, xPtr, d, genPtr, out.length, hp, v1] ∧
      CliquePackTblPre w J X d out outBud r gPtr xPtr genPtr hp v1⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.list genPtr out *
    Assn.block hp 2 *
    Assn.free v1 (cliquePackTblSpace X.length d J.n outBud + r)
  post := fun (J, X, d, out, outBud, r) args v2 =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (genPtr : ℕ) (hp : ℕ) (v1 : ℕ) (tblOut : ℕ)
      (entries : List (ConcreteRow × RowWitness)),
    ⌜args = [gPtr, X.length, xPtr, d, genPtr, out.length, hp, v1] ∧
      v1 ≤ tblOut ∧ tblOut + (encodeFolioTable entries).length ≤ v2 ∧
      v2 ≤ v1 + cliquePackTblSpace X.length d J.n outBud ∧
      ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.list genPtr out *
    (hp ↦ tblOut) * (hp + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block v1 (tblOut - v1) *
    Assn.list tblOut (encodeFolioTable entries) *
    Assn.block (tblOut + (encodeFolioTable entries).length)
      (v2 - (tblOut + (encodeFolioTable entries).length)) *
    Assn.free v2 r

private lemma free_split_pack2 (v1 gtSp toTblScrSz outCap rem : ℕ) :
    Assn.free v1 (gtSp + toTblScrSz + outCap + rem) =
      Assn.free v1 gtSp *
      Assn.free (v1 + gtSp) toTblScrSz *
      Assn.free (v1 + gtSp + toTblScrSz) outCap *
      Assn.free (v1 + gtSp + toTblScrSz + outCap) rem := by
  rw [show gtSp + toTblScrSz + outCap + rem = gtSp + (toTblScrSz + (outCap + rem)) by wr_omega]
  repeat rw [free_split]
  simp only [mul_assoc]

theorem cliquePackTbl_meets {w : ℕ} {prog : Program} {f genTblSubP scrSzP outCapP toTblP : ℕ}
    (hproc : prog.procs[f]? = some (cliquePackTblProg genTblSubP scrSzP outCapP toTblP))
    (hgt : Meets w prog genTblSubP ((cliqueGenTblSpec w).withCost fun x _ => cliqueGenTblCost x.1 x.2))
    (hss : Meets w prog scrSzP ((packToTblScrSzSpec w).withCost fun _ _ => 40))
    (hoc : Meets w prog outCapP ((packOutCapSpec w).withCost fun _ _ => 60))
    (htt : Meets w prog toTblP ((genericToTableSpec w).withCost fun x _ =>
      genericToTableCost x.2.1.length x.2.2.1 x.1.n x.2.2.2.length)) :
    Meets w prog f ((cliquePackTblSpec w).withCost fun x _ =>
      cliquePackTblCost x.2.1.length x.2.2.1 x.1.n x.2.2.2.2.1) := by
  sep_enter ⟨J, X, d, out, outBud, r⟩ with hpre
  wr_set gtSp := cliqueGenTblSpace X.length d
  wr_set numChunks := (allCanonicalRowSpecs X.length d).length
  wr_set toTblScrSz := genericToTableScratch X.length d J.n
  wr_set outCapMax := genericToTableOutCap X.length d outBud
  wr_set outCap := genericToTableOutCap X.length d out.length
  wr_set leftover := (outCapMax - outCap) + r
  have hout_le_bud : out.length ≤ outBud := hpre.2.2.2.1
  have hcap_le : outCap ≤ outCapMax := by unfold outCap outCapMax genericToTableOutCap; dsimp only; wr_omega
  have hsp_eq : cliquePackTblSpace X.length d J.n outBud + r =
      gtSp + toTblScrSz + outCap + leftover := by
    unfold cliquePackTblSpace; dsimp only [gtSp, toTblScrSz, outCapMax, leftover]; wr_omega
  have hv1W : v1 + gtSp + toTblScrSz + outCap + leftover < 2 ^ w := by
    have := hpre.2.2.2.2.2.2.2.2.2.1; rw [Nat.add_assoc, hsp_eq] at this; wr_omega
  have hgW : gPtr + J.encode.length < 2 ^ w := hpre.2.2.2.2.2.1
  have hJ_enc_pos : 0 < J.encode.length := by simp [Graph.encode]
  have hK2W : 2 * (X.length + d) * (X.length + d) + 4 * (X.length + d) + 10 < 2 ^ w :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgt_aux : hp + 2 < 2 ^ w ∧ v1 + gtSp < 2 ^ w ∧
      numChunks + 2 ^ ((X.length + d) * (X.length + d)) + 2 < 2 ^ w ∧ (rowTable X.length d).length + 2 < 2 ^ w :=
    ⟨hpre.2.2.2.2.2.2.2.2.1, by wr_omega,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have htt_aux : J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧ IsGenericFolioOutput J X.toFinset d out ∧
      xPtr + X.length < 2 ^ w ∧ genPtr + out.length < 2 ^ w ∧
      2 * J.m + 4 < 2 ^ w ∧ J.n + 2 < 2 ^ w ∧ outBud + 2 < 2 ^ w :=
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1,
     hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  clear hpre
  rw [hsp_eq]; clear hsp_eq
  sep_apply (free_split_pack2 v1 gtSp toTblScrSz outCap leftover)
  sep_apply (free_le_block (v1 + gtSp) toTblScrSz)
  sep_apply (free_le_block (v1 + gtSp + toTblScrSz) outCap)
  rcases hgt_aux with ⟨hhp2W, hv1gtW, hnrW, hrtW⟩
  sep_step from (X.length, d) -- toTblScr := genTblSubP(...)
  clear hv1gtW hrtW
  have hts_eq : toTblScr = v1 + gtSp := ‹toTblScr = _›
  subst hts_eq
  sep_step -- numChunks := mem[hp + 1]
  have hnc_eq : numChunks_1 = numChunks := by rw [‹numChunks_1 = _›]; rfl
  subst hnc_eq
  sep_step -- gn := mem[gPtr]
  have hgn_eq : gn = J.n := by rw [‹gn = _›]; rfl
  subst hgn_eq
  sep_step from (X.length, d, J.n) -- toTblScrSz := scrSzP(...)
  have httsz_eq : toTblScrSz_1 = toTblScrSz := ‹toTblScrSz_1 = _›
  subst httsz_eq
  sep_step -- tblOut
  have hto_eq : tblOut = v1 + gtSp + toTblScrSz := ‹tblOut = _›
  subst hto_eq
  sep_step from (X.length, d, out.length) -- outCap := outCapP(...)
  have hoc_eq : outCap_1 = outCap := ‹outCap_1 = _›
  subst hoc_eq
  rcases htt_aux with ⟨hJ, hX_nd, hX_lt, hgfOut, hxW, hgenW, h2mW, hgnW, hbudW⟩
  sep_step from (J, X, d, out) -- tblEnd := toTblP(...)
  clear hgfOut hxW hgenW h2mW hgnW hnrW hbudW hK2W
  sep_step -- mem[hp] := tblOut
  sep_step -- mem[hp + 1] := tblEnd - tblOut
  wr_set tblOutA := v1 + gtSp + toTblScrSz
  have hhdr : Assn.list hp (([(rowTable X.length d).length, numChunks].set 0 tblOutA).set 1
      (tblOutA + (encodeFolioTable entries).length - tblOutA)) =
      (hp ↦ tblOutA) * (hp + 1 ↦ (encodeFolioTable entries).length) := by
    rw [Nat.add_sub_cancel_left]; simp [Assn.list]
  sep_apply hhdr
  sep_apply (show Assn.free (tblOutA + outCap) leftover =
      Assn.free (tblOutA + outCap) r * Assn.free (tblOutA + outCap + r) (outCapMax - outCap) by
    unfold leftover; rw [Nat.add_comm (outCapMax - outCap) r, free_split])
  sep_apply (free_le_gc (tblOutA + outCap + r) (outCapMax - outCap))
  sep_apply (show Assn.block v1 gtSp * Assn.block (v1 + gtSp) toTblScrSz =
      Assn.block v1 (tblOutA - v1) by
    rw [block_merge_eq rfl]; congr 1; dsimp only [tblOutA]; wr_omega)
  have hcost_mono := genericToTableCost_mono_out (a := X.length) (d := d) (gn := J.n) hout_le_bud
  have hcr : (cliqueGenTblCost X.length d : ℤ) + 40 + 60 + (genericToTableCost X.length d J.n out.length : ℤ) + 120 ≤
      (cliquePackTblCost X.length d J.n outBud : ℤ) := by
    unfold cliquePackTblCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.add (EvalsTo.reg 12) (EvalsTo.reg 13)
    (by simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero]; wr_omega)) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ genPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ v1) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblOutA) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
  have hv2_le : tblOutA + outCap ≤ v1 + cliquePackTblSpace X.length d J.n outBud := by
    unfold cliquePackTblSpace; dsimp only [tblOutA, gtSp, toTblScrSz, outCapMax] at *; wr_omega
  have hret_pure : [gPtr, X.length, xPtr, d, genPtr, out.length, hp, v1] =
      [gPtr, X.length, xPtr, d, genPtr, out.length, hp, v1] ∧
      v1 ≤ tblOutA ∧ tblOutA + (encodeFolioTable entries).length ≤ tblOutA + outCap ∧
      tblOutA + outCap ≤ v1 + cliquePackTblSpace X.length d J.n outBud ∧
      ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries :=
    ⟨rfl, by dsimp only [tblOutA]; wr_omega, by wr_omega, hv2_le, ‹∃ hnd : X.Nodup, IsFolioTable J X hnd d entries›⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [show tblOutA + outCap - (tblOutA + (encodeFolioTable entries).length) =
      genericToTableOutCap X.length d out.length - (encodeFolioTable entries).length by
    dsimp only [outCap]; wr_omega]
  generalize Assn.list gPtr J.encode = _B0
  generalize Assn.list xPtr X = _B1
  generalize Assn.list genPtr out = _B2
  generalize (hp ↦ tblOutA) = _B3
  generalize (hp + 1 ↦ (encodeFolioTable entries).length) = _B4
  generalize Assn.block v1 (tblOutA - v1) = _B5
  generalize Assn.list tblOutA (encodeFolioTable entries) = _B6
  generalize Assn.block (tblOutA + (encodeFolioTable entries).length)
    (genericToTableOutCap X.length d out.length - (encodeFolioTable entries).length) = _B7
  generalize Assn.free (tblOutA + outCap) r = _B8
  exact le_of_eq (by ac_rfl)

/-! ## Section 3: `runGenericCliqueToTableProg` (composition) -/

def cliqueToTableSpace (C_gf : ℕ × ℕ → ℕ) (a d g gn jSize : ℕ) : ℕ :=
  cliqueRunGfSpace C_gf a d g gn jSize +
  cliquePackTblSpace a d gn (C_gf (a, d) * (jSize + 1))

def cliqueToTableCost (C_gf : ℕ × ℕ → ℕ) (a d h g gn jSize mEncLen : ℕ) : ℕ :=
  cliqueRunGfCost C_gf a d h g gn jSize mEncLen +
  cliquePackTblCost a d gn (C_gf (a, d) * (jSize + 1)) + 80

wram_def runGenericCliqueToTableProg (runGfP packTblP : ℕ)
    (gPtr, a, xPtr, d, h, groupSize, g, mPtr, hp) {
  v1 := runGfP(gPtr, a, xPtr, d, h, groupSize, g, mPtr, hp)
  genPtr := mem[hp]
  genLen := mem[hp + 1]
  v2 := packTblP(gPtr, a, xPtr, d, genPtr, genLen, hp, v1)
  return v2
}

def CliqueToTablePre (w : ℕ) (C_gf : ℕ × ℕ → ℕ)
    (J : Graph) (X : List ℕ) (d h groupSize g : ℕ) (M : MinorModel) (r : ℕ)
    (gPtr xPtr mPtr hp : ℕ) : Prop :=
  J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧
  1 ≤ groupSize ∧ g * groupSize ≤ h ∧ 3 * X.length + d ≤ g ∧
  M.IsModel (completeGraph h) J ∧
  IsWellLinkedClique J X.toFinset g (groupCliqueModel h groupSize g M) ∧
  gPtr + J.encode.length < 2 ^ w ∧
  xPtr + X.length < 2 ^ w ∧
  mPtr + M.encode.length < 2 ^ w ∧
  hp + cliqueToTableSpace C_gf X.length d g J.n J.size + r < 2 ^ w ∧
  M.encode.length + 2 < 2 ^ w ∧
  h * h + 4 < 2 ^ w ∧
  g * g + 4 < 2 ^ w ∧
  2 * J.m + 4 < 2 ^ w ∧ J.n + 2 < 2 ^ w ∧
  2 * (X.length + d) * (X.length + d) + 4 * (X.length + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs X.length d).length + 2 ^ ((X.length + d) * (X.length + d)) + 2 < 2 ^ w ∧
  (rowTable X.length d).length + 2 < 2 ^ w ∧
  C_gf (X.length, d) * (J.size + 1) + 2 < 2 ^ w

def cliqueToTableSpec (w : ℕ) (C_gf : ℕ × ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ × ℕ × MinorModel × ℕ) where
  pre := fun (J, X, d, h, groupSize, g, M, r) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (mPtr : ℕ) (hp : ℕ),
    ⌜args = [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] ∧
      CliqueToTablePre w C_gf J X d h groupSize g M r gPtr xPtr mPtr hp⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.list mPtr M.encode *
    Assn.free hp (cliqueToTableSpace C_gf X.length d g J.n J.size + r)
  post := fun (J, X, d, h, groupSize, g, M, r) args v =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (mPtr : ℕ) (hp : ℕ) (tblOut : ℕ)
      (entries : List (ConcreteRow × RowWitness)),
    ⌜args = [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] ∧
      hp + 2 ≤ tblOut ∧ tblOut + (encodeFolioTable entries).length ≤ v ∧
      v ≤ hp + cliqueToTableSpace C_gf X.length d g J.n J.size ∧
      ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.list mPtr M.encode *
    (hp ↦ tblOut) * (hp + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block (hp + 2) (tblOut - (hp + 2)) *
    Assn.list tblOut (encodeFolioTable entries) *
    Assn.block (tblOut + (encodeFolioTable entries).length)
      (v - (tblOut + (encodeFolioTable entries).length)) *
    Assn.free v r

theorem runGenericCliqueToTable_meets {w : ℕ} {C_gf : ℕ × ℕ → ℕ}
    {prog : Program} {f runGfP packTblP : ℕ}
    (hproc : prog.procs[f]? = some (runGenericCliqueToTableProg runGfP packTblP))
    (hrgf : Meets w prog runGfP ((cliqueRunGfSpec w C_gf).withCost fun x _ =>
      cliqueRunGfCost C_gf x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1
        x.1.n x.1.size x.2.2.2.2.2.2.1.encode.length))
    (hpack : Meets w prog packTblP ((cliquePackTblSpec w).withCost fun x _ =>
      cliquePackTblCost x.2.1.length x.2.2.1 x.1.n x.2.2.2.2.1)) :
    Meets w prog f ((cliqueToTableSpec w C_gf).withCost fun x _ =>
      cliqueToTableCost C_gf x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1
        x.1.n x.1.size x.2.2.2.2.2.2.1.encode.length) := by
  sep_enter ⟨J, X, d, h, groupSize, g, M, r⟩ with hpre
  wr_set rgfSp := cliqueRunGfSpace C_gf X.length d g J.n J.size
  wr_set pkSp := cliquePackTblSpace X.length d J.n (C_gf (X.length, d) * (J.size + 1))
  have hsp_eq : cliqueToTableSpace C_gf X.length d g J.n J.size + r = rgfSp + (pkSp + r) := by
    unfold cliqueToTableSpace; dsimp only [rgfSp, pkSp]; wr_omega
  have hhpW : hp + rgfSp + pkSp + r < 2 ^ w := by
    have := hpre.2.2.2.2.2.2.2.2.2.2.2.1; rw [Nat.add_assoc, hsp_eq] at this; wr_omega
  have hrgf_pre : CliqueRunGfPre w C_gf J X d h groupSize g M (pkSp + r) gPtr xPtr mPtr hp :=
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.1, by change hp + rgfSp + (pkSp + r) < 2 ^ w; wr_omega,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rw [hsp_eq]
  sep_step from (J, X, d, h, groupSize, g, M, pkSp + r) -- v1 := runGfP(...)
  clear hrgf_pre
  sep_step -- genPtr := mem[hp]
  sep_step -- genLen := mem[hp + 1]
  sep_apply (pts2_le_block hp outPtr out.length)
  have hpack_pre : CliquePackTblPre w J X d out (C_gf (X.length, d) * (J.size + 1)) r gPtr xPtr outPtr hp v1 :=
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, ‹out.length ≤ _›, ‹IsGenericFolioOutput J X.toFinset d out›,
     hpre.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.1, by wr_omega, by wr_omega,
     by change v1 + pkSp + r < 2 ^ w; wr_omega,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  clear hpre
  sep_step from (J, X, d, out, C_gf (X.length, d) * (J.size + 1), r) -- v2 := packTblP(...)
  clear hpack_pre
  have hmerge : Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (v1 - (outPtr + out.length)) *
      Assn.block v1 (tblOut - v1) ≤
      Assn.block (hp + 2) (tblOut - (hp + 2)) := by
    calc _ ≤ Assn.block (hp + 2) (outPtr - (hp + 2)) *
              Assn.block outPtr out.length *
              Assn.block (outPtr + out.length) (v1 - (outPtr + out.length)) *
              Assn.block v1 (tblOut - v1) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)) le_rfl) le_rfl
      _ = Assn.block (hp + 2) (tblOut - (hp + 2)) := by
            rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
            congr 1; wr_omega
  sep_apply hmerge
  have hcr : (cliqueRunGfCost C_gf X.length d h g J.n J.size M.encode.length : ℤ) +
      (cliquePackTblCost X.length d J.n (C_gf (X.length, d) * (J.size + 1)) : ℤ) + 60 ≤
      (cliqueToTableCost C_gf X.length d h g J.n J.size M.encode.length : ℤ) := by
    unfold cliqueToTableCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.reg 12) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ mPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblOut) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
  have hv2_le : v2 ≤ hp + cliqueToTableSpace C_gf X.length d g J.n J.size := by
    unfold cliqueToTableSpace; dsimp only [rgfSp, pkSp] at *; wr_omega
  have hret_pure : [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] =
      [gPtr, X.length, xPtr, d, h, groupSize, g, mPtr, hp] ∧
      hp + 2 ≤ tblOut ∧ tblOut + (encodeFolioTable entries).length ≤ v2 ∧
      v2 ≤ hp + cliqueToTableSpace C_gf X.length d g J.n J.size ∧
      ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries :=
    ⟨rfl, by wr_omega, by wr_omega, hv2_le, ‹∃ hnd : X.Nodup, IsFolioTable J X hnd d entries›⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list gPtr J.encode = _C0
  generalize Assn.list xPtr X = _C1
  generalize Assn.list mPtr M.encode = _C2
  generalize (hp ↦ tblOut) = _C3
  generalize (hp + 1 ↦ (encodeFolioTable entries).length) = _C4
  generalize Assn.block (hp + 2) (tblOut - (hp + 2)) = _C5
  generalize Assn.list tblOut (encodeFolioTable entries) = _C6
  generalize Assn.block (tblOut + (encodeFolioTable entries).length)
    (v2 - (tblOut + (encodeFolioTable entries).length)) = _C7
  generalize Assn.free v2 r = _C8
  exact le_of_eq (by ac_rfl)

/-! ## Section 4: `rmSolveRowsOrCliqueProg` (dispatches rows-or-clique tag 0 vs tag 1) -/

def rmSolveRowsOrCliqueSpace (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (C_gf : ℕ × ℕ → ℕ)
    (a d h g gn jSize : ℕ) : ℕ :=
  2 + T_roc (h, a, d) jSize + cliqueToTableSpace C_gf a d g gn jSize

def rmSolveRowsOrCliqueCost (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (C_gf : ℕ × ℕ → ℕ)
    (a d h g gn jSize : ℕ) : ℕ :=
  T_roc (h, a, d) jSize +
  cliqueToTableCost C_gf a d h g gn jSize (T_roc (h, a, d) jSize) + 120

private lemma cliqueToTableCost_mono_mEnc {C_gf : ℕ × ℕ → ℕ} {a d h g gn jSize m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    cliqueToTableCost C_gf a d h g gn jSize m₁ ≤ cliqueToTableCost C_gf a d h g gn jSize m₂ := by
  unfold cliqueToTableCost cliqueRunGfCost groupCliqueCost groupCliqueBranchesCost; wr_omega

wram_def rmSolveRowsOrCliqueProg (rocModelP cliqueToTblP : ℕ)
    (gPtr, a, xPtr, d, h, groupSize, g, hp) {
  rocHp := hp + 2
  v1 := rocModelP(h, d, gPtr, xPtr, a, rocHp)
  rocOut := mem[rocHp]
  rocLen := mem[rocHp + 1]
  tag := mem[rocOut]
  if tag == 0 {
    mem[hp] := rocOut + 1
    mem[hp + 1] := rocLen - 1
    return v1
  } else {
    mPtr := rocOut + 1
    v2 := cliqueToTblP(gPtr, a, xPtr, d, h, groupSize, g, mPtr, v1)
    tblOut := mem[v1]
    tblLen := mem[v1 + 1]
    mem[hp] := tblOut
    mem[hp + 1] := tblLen
    return v2
  }
}

def RmSolveRowsOrCliquePre (w : ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (C_gf : ℕ × ℕ → ℕ)
    (J : Graph) (X : List ℕ) (d h groupSize g r : ℕ)
    (gPtr xPtr hp : ℕ) : Prop :=
  2 ≤ h ∧ J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧
  1 ≤ groupSize ∧ g * groupSize ≤ h ∧ 3 * X.length + d ≤ g ∧
  (∀ M : MinorModel, M.IsModel (completeGraph h) J →
    IsWellLinkedClique J X.toFinset g (groupCliqueModel h groupSize g M)) ∧
  gPtr + J.encode.length < 2 ^ w ∧
  xPtr + X.length < 2 ^ w ∧
  hp + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size + r < 2 ^ w ∧
  T_roc (h, X.length, d) J.size + 2 < 2 ^ w ∧
  h * h + 4 < 2 ^ w ∧ g * g + 4 < 2 ^ w ∧
  2 * J.m + 4 < 2 ^ w ∧ J.n + 2 < 2 ^ w ∧
  2 * (X.length + d) * (X.length + d) + 4 * (X.length + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs X.length d).length + 2 ^ ((X.length + d) * (X.length + d)) + 2 < 2 ^ w ∧
  (rowTable X.length d).length + 2 < 2 ^ w ∧
  C_gf (X.length, d) * (J.size + 1) + 2 < 2 ^ w

def rmSolveRowsOrCliqueSpec (w : ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (C_gf : ℕ × ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (J, X, d, h, groupSize, g, r) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [gPtr, X.length, xPtr, d, h, groupSize, g, hp] ∧
      RmSolveRowsOrCliquePre w T_roc C_gf J X d h groupSize g r gPtr xPtr hp⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    Assn.free hp (rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size + r)
  post := fun (J, X, d, h, groupSize, g, r) args v =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (hp : ℕ) (tblOut : ℕ)
      (entries : List (ConcreteRow × RowWitness)),
    ⌜args = [gPtr, X.length, xPtr, d, h, groupSize, g, hp] ∧
      hp + 2 ≤ tblOut ∧ tblOut + (encodeFolioTable entries).length ≤ v ∧
      v ≤ hp + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size ∧
      ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries⌝ *
    Assn.list gPtr J.encode *
    Assn.list xPtr X *
    (hp ↦ tblOut) * (hp + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block (hp + 2) (tblOut - (hp + 2)) *
    Assn.list tblOut (encodeFolioTable entries) *
    Assn.block (tblOut + (encodeFolioTable entries).length)
      (v - (tblOut + (encodeFolioTable entries).length)) *
    Assn.free v r

theorem rmSolveRowsOrClique_meets {w : ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ} {C_gf : ℕ × ℕ → ℕ}
    {prog : Program} {f rocModelP cliqueToTblP : ℕ}
    (hproc : prog.procs[f]? = some (rmSolveRowsOrCliqueProg rocModelP cliqueToTblP))
    (hroc : Meets w prog rocModelP (rowsOrCliqueSpec w T_roc))
    (hct : Meets w prog cliqueToTblP ((cliqueToTableSpec w C_gf).withCost fun x _ =>
      cliqueToTableCost C_gf x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1
        x.1.n x.1.size x.2.2.2.2.2.2.1.encode.length)) :
    Meets w prog f ((rmSolveRowsOrCliqueSpec w T_roc C_gf).withCost fun x _ =>
      rmSolveRowsOrCliqueCost T_roc C_gf x.2.1.length x.2.2.1 x.2.2.2.1
        x.2.2.2.2.2.1 x.1.n x.1.size) := by
  sep_enter ⟨J, X, d, h, groupSize, g, r⟩ with hpre
  wr_set tR := T_roc (h, X.length, d) J.size
  wr_set ctSp := cliqueToTableSpace C_gf X.length d g J.n J.size
  have hsp_eq : rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size + r =
      2 + (tR + (ctSp + r)) := by
    unfold rmSolveRowsOrCliqueSpace; dsimp only [tR, ctSp]; wr_omega
  have hhpW : hp + 2 + tR + ctSp + r < 2 ^ w := by
    have := hpre.2.2.2.2.2.2.2.2.2.2.1; rw [Nat.add_assoc, hsp_eq] at this; wr_omega
  have hroc_aux : 2 ≤ h ∧ J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < J.n) ∧
      gPtr + J.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w :=
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.1⟩
  rcases hroc_aux with ⟨hh2, hJ, hX_nd, hX_lt, hgW, hxW⟩
  rw [hsp_eq]
  sep_apply (free_split hp 2 (tR + (ctSp + r)))
  sep_apply (show Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) by
    simp [Assn.free, Assn.list, List.replicate_succ])
  sep_step -- rocHp := hp + 2
  sep_step from (J, X, d, h, ctSp + r) -- v1 := rocModelP(...)
  sep_step -- rocOut := mem[rocHp]
  sep_step -- rocLen := mem[rocHp + 1]
  rcases ‹IsRowsOrCliqueAnswer J X d h out› with
    ⟨entries, hnd', hout_eq, hft⟩ | ⟨M, hout_eq, hM⟩
  · subst hout_eq
    have hout1W : outPtr + 1 < 2 ^ w := by
      have : 1 ≤ (0 :: encodeFolioTable entries).length := Nat.succ_le_succ (Nat.zero_le _)
      dsimp only [tR] at hhpW; wr_omega
    clear hpre
    sep_step -- tag := mem[rocOut]
    have htag_eq : tag = 0 := by rw [‹tag = _›]; rfl
    subst htag_eq
    sep_step -- if tag == 0 (then)
    sep_step -- mem[hp] := rocOut + 1
    sep_step -- mem[hp + 1] := rocLen - 1
    sep_apply (show Assn.list outPtr (0 :: encodeFolioTable entries) =
        (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeFolioTable entries) from rfl)
    sep_apply (show (hp + 2 ↦ outPtr) * (hp + 2 + 1 ↦ (0 :: encodeFolioTable entries).length) *
        Assn.block (hp + 2 + 2) (outPtr - (hp + 2 + 2)) * (outPtr ↦ 0) ≤
        Assn.block (hp + 2) (outPtr + 1 - (hp + 2)) by
      have h12 : (hp + 2 ↦ outPtr) * (hp + 2 + 1 ↦ (0 :: encodeFolioTable entries).length) ≤
          Assn.block (hp + 2) 2 :=
        pts2_le_block (hp + 2) outPtr _
      calc _ ≤ Assn.block (hp + 2) 2 * Assn.block (hp + 2 + 2) (outPtr - (hp + 2 + 2)) *
              Assn.block outPtr 1 :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h12 le_rfl) (pt_le_block outPtr 0)
        _ = Assn.block (hp + 2) (outPtr + 1 - (hp + 2)) := by
            rw [block_merge_eq rfl, block_merge_eq (by wr_omega)]; congr 1; wr_omega)
    sep_apply (show Assn.free v1 (ctSp + r) = Assn.free v1 r * Assn.free (v1 + r) ctSp by
      rw [Nat.add_comm ctSp r, free_split])
    sep_apply (free_le_gc (v1 + r) ctSp)
    have hlen_sub : (0 :: encodeFolioTable entries).length - 1 = (encodeFolioTable entries).length := by simp
    have hadd_eq : outPtr + (0 :: encodeFolioTable entries).length =
        outPtr + 1 + (encodeFolioTable entries).length := by simp; wr_omega
    sep_apply (show (hp + 1 ↦ (0 :: encodeFolioTable entries).length - 1) =
        (hp + 1 ↦ (encodeFolioTable entries).length) by rw [hlen_sub])
    sep_apply (show Assn.block (outPtr + (0 :: encodeFolioTable entries).length)
          (v1 - (outPtr + (0 :: encodeFolioTable entries).length)) =
        Assn.block (outPtr + 1 + (encodeFolioTable entries).length)
          (v1 - (outPtr + 1 + (encodeFolioTable entries).length)) by rw [hadd_eq])
    have hcr : (tR : ℤ) + 90 ≤ (rmSolveRowsOrCliqueCost T_roc C_gf X.length d h g J.n J.size : ℤ) := by
      unfold rmSolveRowsOrCliqueCost; dsimp only [tR]; push_cast; wr_omega
    refine SE.ret (EvalsTo.reg 9) rfl rfl ?_
    simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (outPtr + 1)) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
    have hv1_le : v1 ≤ hp + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size := by
      unfold rmSolveRowsOrCliqueSpace; dsimp only [tR, ctSp] at *; wr_omega
    have hret_pure : [gPtr, X.length, xPtr, d, h, groupSize, g, hp] =
        [gPtr, X.length, xPtr, d, h, groupSize, g, hp] ∧
        hp + 2 ≤ outPtr + 1 ∧ outPtr + 1 + (encodeFolioTable entries).length ≤ v1 ∧
        v1 ≤ hp + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size ∧
        ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries :=
      ⟨rfl, by wr_omega, by wr_omega, hv1_le, ⟨hnd', hft⟩⟩
    rw [pure_eq_one' hret_pure, one_mul]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
    rw [mul_comm Assn.gc]
    apply Assn.mul_le_mul_of_le _ le_rfl
    simp only [List.prod_cons, List.prod_nil, mul_one]
    generalize Assn.list gPtr J.encode = _A0
    generalize Assn.list xPtr X = _A1
    generalize (hp ↦ outPtr + 1) = _A2
    generalize (hp + 1 ↦ (encodeFolioTable entries).length) = _A3
    generalize Assn.block (hp + 2) (outPtr + 1 - (hp + 2)) = _A4
    generalize Assn.list (outPtr + 1) (encodeFolioTable entries) = _A5
    generalize Assn.block (outPtr + 1 + (encodeFolioTable entries).length)
      (v1 - (outPtr + 1 + (encodeFolioTable entries).length)) = _A6
    generalize Assn.free v1 r = _A7
    exact le_of_eq (by ac_rfl)
  · subst hout_eq
    have hout1W : outPtr + 1 < 2 ^ w := by
      have : 1 ≤ (1 :: M.encode).length := Nat.succ_le_succ (Nat.zero_le _)
      dsimp only [tR] at hhpW; wr_omega
    sep_step -- tag := mem[rocOut]
    have htag_eq : tag = 1 := by rw [‹tag = _›]; rfl
    subst htag_eq
    sep_step -- if tag == 0 (else)
    sep_step -- mPtr := rocOut + 1
    sep_apply (show Assn.list outPtr (1 :: M.encode) =
        (outPtr ↦ 1) * Assn.list (outPtr + 1) M.encode from rfl)
    have h1M_len : (1 :: M.encode).length = M.encode.length + 1 := rfl
    have hM_len_le : M.encode.length ≤ tR := by dsimp only [tR]; wr_omega
    have hv1_le_roc : v1 ≤ hp + 2 + tR := by dsimp only [tR]; wr_omega
    have hct_pre : CliqueToTablePre w C_gf J X d h groupSize g M r gPtr xPtr (outPtr + 1) v1 :=
      ⟨hJ, hX_nd, hX_lt, hpre.2.2.2.2.1, hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1, hM,
       hpre.2.2.2.2.2.2.2.1 M hM, hgW, hxW, by wr_omega, by change v1 + ctSp + r < 2 ^ w; wr_omega,
       by have := hpre.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [tR] at hM_len_le; wr_omega,
       hpre.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    clear hpre
    sep_step from (J, X, d, h, groupSize, g, M, r) -- v2 := cliqueToTblP(...)
    clear hct_pre
    sep_step -- tblOut := mem[v1]
    sep_step -- tblLen := mem[v1 + 1]
    have htl_eq : tblLen = (encodeFolioTable entries).length := ‹tblLen = _›
    subst htl_eq
    sep_step -- mem[hp] := tblOut
    sep_step -- mem[hp + 1] := tblLen
    -- Merge rocHp output + M.encode + v1 header into `[hp + 2, tblOut)`
    sep_apply (show (outPtr ↦ 1) * Assn.list (outPtr + 1) M.encode =
        Assn.list outPtr (1 :: M.encode) from rfl)
    sep_apply (headerOut_le_block (a := hp + 2) (outPtr := outPtr) (v := v1)
      (xs := 1 :: M.encode) (by wr_omega) (by wr_omega))
    sep_apply (show Assn.block (hp + 2) (v1 - (hp + 2)) *
        (v1 ↦ tblOut) * (v1 + 1 ↦ (encodeFolioTable entries).length) *
        Assn.block (v1 + 2) (tblOut - (v1 + 2)) ≤
        Assn.block (hp + 2) (tblOut - (hp + 2)) by
      have hv12 : (v1 ↦ tblOut) * (v1 + 1 ↦ (encodeFolioTable entries).length) ≤ Assn.block v1 2 :=
        pts2_le_block v1 tblOut _
      calc _ = Assn.block (hp + 2) (v1 - (hp + 2)) *
                ((v1 ↦ tblOut) * (v1 + 1 ↦ (encodeFolioTable entries).length)) *
                Assn.block (v1 + 2) (tblOut - (v1 + 2)) := by ac_rfl
        _ ≤ Assn.block (hp + 2) (v1 - (hp + 2)) * Assn.block v1 2 *
              Assn.block (v1 + 2) (tblOut - (v1 + 2)) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hv12) le_rfl
        _ = Assn.block (hp + 2) (tblOut - (hp + 2)) := by
            rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]; congr 1; wr_omega)
    have hct_mono := cliqueToTableCost_mono_mEnc (C_gf := C_gf) (a := X.length) (d := d) (h := h)
      (g := g) (gn := J.n) (jSize := J.size) hM_len_le
    have hcr : (tR : ℤ) + (cliqueToTableCost C_gf X.length d h g J.n J.size M.encode.length : ℤ) + 100 ≤
        (rmSolveRowsOrCliqueCost T_roc C_gf X.length d h g J.n J.size : ℤ) := by
      unfold rmSolveRowsOrCliqueCost; dsimp only [tR] at hct_mono ⊢; push_cast; wr_omega
    refine SE.ret (EvalsTo.reg 14) rfl rfl ?_
    simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblOut) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
    have hv2_le : v2 ≤ hp + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size := by
      unfold rmSolveRowsOrCliqueSpace; dsimp only [tR, ctSp] at *; wr_omega
    have hret_pure : [gPtr, X.length, xPtr, d, h, groupSize, g, hp] =
        [gPtr, X.length, xPtr, d, h, groupSize, g, hp] ∧
        hp + 2 ≤ tblOut ∧ tblOut + (encodeFolioTable entries).length ≤ v2 ∧
        v2 ≤ hp + rmSolveRowsOrCliqueSpace T_roc C_gf X.length d h g J.n J.size ∧
        ∃ hnd : X.Nodup, IsFolioTable J X hnd d entries :=
      ⟨rfl, by wr_omega, by wr_omega, hv2_le, ‹∃ hnd : X.Nodup, IsFolioTable J X hnd d entries›⟩
    rw [pure_eq_one' hret_pure, one_mul]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
    rw [mul_comm Assn.gc]
    apply Assn.mul_le_mul_of_le _ le_rfl
    simp only [List.prod_cons, List.prod_nil, mul_one]
    generalize Assn.list gPtr J.encode = _B0
    generalize Assn.list xPtr X = _B1
    generalize (hp ↦ tblOut) = _B2
    generalize (hp + 1 ↦ (encodeFolioTable entries).length) = _B3
    generalize Assn.block (hp + 2) (tblOut - (hp + 2)) = _B4
    generalize Assn.list tblOut (encodeFolioTable entries) = _B5
    generalize Assn.block (tblOut + (encodeFolioTable entries).length)
      (v2 - (tblOut + (encodeFolioTable entries).length)) = _B6
    generalize Assn.free v2 r = _B7
    exact le_of_eq (by ac_rfl)

/-! ## Section 5: Linkable module -/

/-- Deterministic linkable module for clique-to-table and rows-or-clique model-mode dispatch. -/
def rmCliqueMod (rocModelName genFolioName : String) : Module String := ⟨[
  ("rm_cliqueRunGf", fun idx => cliqueRunGfProg (idx "rm_groupClique") (idx genFolioName)),
  ("rm_cliqueGenTbl", fun idx => cliqueGenTblProg (idx "gfGenRowTable")),
  ("rm_packToTblScrSz", fun _ => packToTblScrSzProg),
  ("rm_packOutCap", fun _ => packOutCapProg),
  ("rm_cliquePackTbl", fun idx => cliquePackTblProg (idx "rm_cliqueGenTbl") (idx "rm_packToTblScrSz") (idx "rm_packOutCap") (idx "rm_genericToTable")),
  ("rm_runGenericCliqueToTable", fun idx => runGenericCliqueToTableProg
    (idx "rm_cliqueRunGf") (idx "rm_cliquePackTbl")),
  ("rm_solveRowsOrClique", fun idx => rmSolveRowsOrCliqueProg
    (idx rocModelName) (idx "rm_runGenericCliqueToTable"))
]⟩

theorem rmCliqueMod_noRand (rocModelName genFolioName : String) :
    (rmCliqueMod rocModelName genFolioName).NoRand := by
  unfold rmCliqueMod; wram_no_rand

end MinorDecomp
