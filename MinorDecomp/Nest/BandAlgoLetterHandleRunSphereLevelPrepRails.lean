/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 7b: Verification of `lhRunSphPrepRails`

Proves `lhRunSphPrepRails_meets`, verifying that
`lhRunSphPrepRails` extracts the 4 paths
`[rails0[2+i], rails0[8n-3-i], rails1[2+i], rails1[8n-3-i]]` of level `i` tightly into `pBuf` in
linear time `lhRunSphPrepRailsCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma lhRunSph_free_peel_rails (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma lhRunSphPrepRails_el (x : LhRunSphPrepRailsInput)
    (hEL : ∀ k < 4, ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).edges.length + 1 =
      ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).verts.length) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    (x.rails0.getD a ⟨[], []⟩).edges.length + 1 = (x.rails0.getD a ⟨[], []⟩).verts.length ∧
    (x.rails0.getD b ⟨[], []⟩).edges.length + 1 = (x.rails0.getD b ⟨[], []⟩).verts.length ∧
    (x.rails1.getD a ⟨[], []⟩).edges.length + 1 = (x.rails1.getD a ⟨[], []⟩).verts.length ∧
    (x.rails1.getD b ⟨[], []⟩).edges.length + 1 = (x.rails1.getD b ⟨[], []⟩).verts.length :=
  ⟨hEL 0 (by wr_omega), hEL 1 (by wr_omega), hEL 2 (by wr_omega), hEL 3 (by wr_omega)⟩

private lemma lhRunSphPrepRails_used_eq (x : LhRunSphPrepRailsInput) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    let r0 := x.rails0.getD a ⟨[], []⟩; let r1 := x.rails0.getD b ⟨[], []⟩
    let r2 := x.rails1.getD a ⟨[], []⟩; let r3 := x.rails1.getD b ⟨[], []⟩
    lhRunSphPrepRailOff (lhRunSphPrepRailsList x) 4 =
      (r0.verts.length + r0.edges.length) + (r1.verts.length + r1.edges.length) +
      (r2.verts.length + r2.edges.length) + (r3.verts.length + r3.edges.length) := by
  simp only [lhRunSphPrepRailOff, lhRunSphPrepRailsList, List.take, List.map,
    List.sum_cons, List.sum_nil]
  wr_omega

private lemma lhRunSphPrepRails_vptrs_eq (x : LhRunSphPrepRailsInput) (pBuf : ℕ)
    (hEL : ∀ k < 4, ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).edges.length + 1 =
      ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).verts.length) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    let r0 := x.rails0.getD a ⟨[], []⟩; let r1 := x.rails0.getD b ⟨[], []⟩
    let r2 := x.rails1.getD a ⟨[], []⟩
    [pBuf, pBuf + 2 * r0.edges.length + 1,
     pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1,
     pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1 + 2 * r2.edges.length + 1] =
    lhRunSphPrepRailVPtrs (lhRunSphPrepRailsList x) pBuf := by
  obtain ⟨h0, h1, h2, _⟩ := lhRunSphPrepRails_el x hEL
  simp only [lhRunSphPrepRailVPtrs, lhRunSphPrepRailOff, lhRunSphPrepRailsList,
    List.range, List.range.loop, List.map, List.take, List.sum_cons, List.sum_nil,
    List.cons.injEq, and_true]
  exact ⟨by wr_omega, by wr_omega, by wr_omega⟩

private lemma lhRunSphPrepRails_eptrs_eq (x : LhRunSphPrepRailsInput) (pBuf : ℕ)
    (hEL : ∀ k < 4, ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).edges.length + 1 =
      ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).verts.length) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    let r0 := x.rails0.getD a ⟨[], []⟩; let r1 := x.rails0.getD b ⟨[], []⟩
    let r2 := x.rails1.getD a ⟨[], []⟩; let r3 := x.rails1.getD b ⟨[], []⟩
    [pBuf + r0.edges.length + 1,
     pBuf + 2 * r0.edges.length + 1 + r1.edges.length + 1,
     pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1 + r2.edges.length + 1,
     pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1 + 2 * r2.edges.length + 1 + r3.edges.length + 1] =
    lhRunSphPrepRailEPtrs (lhRunSphPrepRailsList x) pBuf := by
  obtain ⟨h0, h1, h2, h3⟩ := lhRunSphPrepRails_el x hEL
  simp only [List.getD] at h0 h1 h2 h3
  simp only [lhRunSphPrepRailEPtrs, lhRunSphPrepRailOff, lhRunSphPrepRailsList,
    List.range, List.range.loop, List.map, List.take, List.sum_cons, List.sum_nil, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.cons.injEq, and_true]
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma lhRunSphPrepRails_lens_eq (x : LhRunSphPrepRailsInput) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    [(x.rails0.getD a ⟨[], []⟩).edges.length, (x.rails0.getD b ⟨[], []⟩).edges.length,
     (x.rails1.getD a ⟨[], []⟩).edges.length, (x.rails1.getD b ⟨[], []⟩).edges.length] =
    (lhRunSphPrepRailsList x).map fun P => P.edges.length := rfl

private lemma lhRunSphPrepRails_arrV_eq (x : LhRunSphPrepRailsInput) (pBuf : ℕ)
    (hEL : ∀ k < 4, ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).edges.length + 1 =
      ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).verts.length) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    let r0 := x.rails0.getD a ⟨[], []⟩; let r1 := x.rails0.getD b ⟨[], []⟩
    let r2 := x.rails1.getD a ⟨[], []⟩; let r3 := x.rails1.getD b ⟨[], []⟩
    Assn.list pBuf r0.verts *
      Assn.list (pBuf + 2 * r0.edges.length + 1) r1.verts *
      Assn.list (pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1) r2.verts *
      Assn.list (pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1 + 2 * r2.edges.length + 1) r3.verts =
    lhRunListArrAssn (lhRunSphPrepRailVPtrs (lhRunSphPrepRailsList x) pBuf)
      ((lhRunSphPrepRailsList x).map Path.verts) := by
  have hemp : Assn.emp = (1 : Assn) := rfl
  rw [← lhRunSphPrepRails_vptrs_eq x pBuf hEL]
  dsimp only [lhRunListArrAssn, lhRunSphPrepRailsList, List.map]
  simp only [hemp, mul_one]; ac_rfl

private lemma lhRunSphPrepRails_arrE_eq (x : LhRunSphPrepRailsInput) (pBuf : ℕ)
    (hEL : ∀ k < 4, ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).edges.length + 1 =
      ((lhRunSphPrepRailsList x).getD k ⟨[], []⟩).verts.length) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    let r0 := x.rails0.getD a ⟨[], []⟩; let r1 := x.rails0.getD b ⟨[], []⟩
    let r2 := x.rails1.getD a ⟨[], []⟩; let r3 := x.rails1.getD b ⟨[], []⟩
    Assn.list (pBuf + r0.verts.length) r0.edges *
      Assn.list (pBuf + 2 * r0.edges.length + 1 + r1.verts.length) r1.edges *
      Assn.list (pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1 + r2.verts.length) r2.edges *
      Assn.list (pBuf + 2 * r0.edges.length + 1 + 2 * r1.edges.length + 1 + 2 * r2.edges.length + 1 + r3.verts.length) r3.edges =
    lhRunListArrAssn (lhRunSphPrepRailEPtrs (lhRunSphPrepRailsList x) pBuf)
      ((lhRunSphPrepRailsList x).map Path.edges) := by
  obtain ⟨h0, h1, h2, h3⟩ := lhRunSphPrepRails_el x hEL
  have hemp : Assn.emp = (1 : Assn) := rfl
  rw [← lhRunSphPrepRails_eptrs_eq x pBuf hEL]
  dsimp only [lhRunListArrAssn, lhRunSphPrepRailsList, List.map]
  simp only [hemp, mul_one]
  rw [show pBuf + (x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length =
        pBuf + (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 by wr_omega,
      show pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length =
        pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 by wr_omega,
      show pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
          (x.rails1.getD (2 + x.i) ⟨[], []⟩).verts.length =
        pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
          (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 by wr_omega,
      show pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
          2 * (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          (x.rails1.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length =
        pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
          2 * (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
          (x.rails1.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 by wr_omega]
  ac_rfl

private lemma lhRunSphPrepRails_cost_sum (x : LhRunSphPrepRailsInput) :
    let a := 2 + x.i; let b := 8 * x.n - 3 - x.i
    lhRunSphPrepRailsCost x =
      130 * ((x.rails0.getD a ⟨[], []⟩).edges.length +
             (x.rails0.getD b ⟨[], []⟩).edges.length +
             (x.rails1.getD a ⟨[], []⟩).edges.length +
             (x.rails1.getD b ⟨[], []⟩).edges.length) + 1800 := by
  simp only [lhRunSphPrepRailsCost, lhRunSphPrepRailsList, List.map, List.sum_cons, List.sum_nil]
  wr_omega

private lemma lhRun_set4 (v0 v1 v2 v3 : ℕ) :
    (((([0, 0, 0, 0].set 0 v0).set 1 v1).set 2 v2).set 3 v3) = [v0, v1, v2, v3] := rfl

section PrepRailsProof

attribute [local irreducible] lhRunTxOffsList Transaction.encode lhRunListArrAssn
  lhRunSphPrepRailsList lhRunSphPrepRailOff lhRunSphPrepRailVPtrs lhRunSphPrepRailEPtrs

/-- Verification of `lhRunSphPrepRails`. -/
public theorem lhRunSphPrepRails_meets {w : ℕ} {p : Program} {fn copyTxP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphPrepRails copyTxP))
    (hTx : Meets w p copyTxP ((lhRunCopyTxPathSpec w).withCost fun x _ =>
      lhRunCopyTxPathCost (x.paths.getD x.k ⟨[], []⟩).edges.length)) :
    Meets w p fn ((lhRunSphPrepRailsSpec w).withCost fun x _ => lhRunSphPrepRailsCost x) := by
  sep_enter x with hVal
  obtain ⟨ha0, hb0, ha1, hb1, hEL, hCap, hpR0, hpR1, hpO0, hpO1, hpOut, hpBuf, hn, hw1⟩ := hVal
  obtain ⟨hEL0, hEL1, hEL2, hEL3⟩ := lhRunSphPrepRails_el x hEL
  have hUsedEq := lhRunSphPrepRails_used_eq x
  have hCostEq := lhRunSphPrepRails_cost_sum x
  dsimp only at hEL0 hEL1 hEL2 hEL3 hUsedEq hCostEq
  sep_apply (show Assn.free pOut 12 =
      Assn.list pOut [0, 0, 0, 0] * Assn.list (pOut + 4) [0, 0, 0, 0] *
      Assn.list (pOut + 8) [0, 0, 0, 0] by
    rw [show (12 : ℕ) = 4 + (4 + 4) by wr_omega, lhRunSph_free_peel_rails pOut 4,
      lhRunSph_free_peel_rails (pOut + 4) 4, ← mul_assoc]; rfl)
  iterate 3 sep_step
  subst_vars
  -- Call 0
  sep_step from (⟨x.rails0, 2 + x.i, x.cap⟩ : LhRunCopyTxPathInput)
  iterate 4 sep_step
  subst_vars
  sep_apply (show Assn.free (pBuf + ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length))
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length)) =
    Assn.free (pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1)
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length)) by congr 1; wr_omega)
  -- Call 1
  sep_step from (⟨x.rails0, 8 * x.n - 3 - x.i,
    x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
      (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length)⟩ : LhRunCopyTxPathInput)
  iterate 4 sep_step
  subst_vars
  sep_apply (show Assn.free (pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
        ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
         (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length))
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
       ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length)) =
    Assn.free (pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
        2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1)
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
       ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length)) by congr 1; wr_omega)
  -- Call 2
  sep_step from (⟨x.rails1, 2 + x.i,
    x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
      (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
    ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
      (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length)⟩ : LhRunCopyTxPathInput)
  iterate 4 sep_step
  subst_vars
  sep_apply (show Assn.free (pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
        2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
        ((x.rails1.getD (2 + x.i) ⟨[], []⟩).verts.length +
         (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length))
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
       ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length) -
       ((x.rails1.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length)) =
    Assn.free (pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
        2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
        2 * (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length + 1)
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
       ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length) -
       ((x.rails1.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length)) by congr 1; wr_omega)
  -- Call 3
  sep_step from (⟨x.rails1, 8 * x.n - 3 - x.i,
    x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
      (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
    ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
      (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length) -
    ((x.rails1.getD (2 + x.i) ⟨[], []⟩).verts.length +
      (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length)⟩ : LhRunCopyTxPathInput)
  iterate 4 sep_step
  subst_vars
  sep_apply congrArg (Assn.list pOut)
    ((lhRun_set4 _ _ _ _).trans (lhRunSphPrepRails_vptrs_eq x pBuf hEL))
  sep_apply congrArg (Assn.list (pOut + 4))
    ((lhRun_set4 _ _ _ _).trans (lhRunSphPrepRails_eptrs_eq x pBuf hEL))
  sep_apply congrArg (Assn.list (pOut + 8))
    ((lhRun_set4 _ _ _ _).trans (lhRunSphPrepRails_lens_eq x))
  sep_apply lhRunSphPrepRails_arrV_eq x pBuf hEL
  sep_apply lhRunSphPrepRails_arrE_eq x pBuf hEL
  sep_apply (show Assn.free (pBuf + 2 * (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
        2 * (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length + 1 +
        2 * (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length + 1 +
        ((x.rails1.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
         (x.rails1.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length))
      (x.cap - ((x.rails0.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (2 + x.i) ⟨[], []⟩).edges.length) -
       ((x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
        (x.rails0.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length) -
       ((x.rails1.getD (2 + x.i) ⟨[], []⟩).verts.length +
        (x.rails1.getD (2 + x.i) ⟨[], []⟩).edges.length) -
       ((x.rails1.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).verts.length +
        (x.rails1.getD (8 * x.n - 3 - x.i) ⟨[], []⟩).edges.length)) =
    Assn.free (pBuf + lhRunSphPrepRailOff (lhRunSphPrepRailsList x) 4)
      (x.cap - lhRunSphPrepRailOff (lhRunSphPrepRailsList x) 4) by
    rw [hUsedEq]; congr 1 <;> wr_omega)
  sep_step
  dsimp only [lhRunCopyTxPathCost] at *; wr_omega

end PrepRailsProof

end MinorDecomp
