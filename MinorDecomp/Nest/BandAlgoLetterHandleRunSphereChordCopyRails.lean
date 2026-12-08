/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordCopyRail1
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1e: Four Extra-Level Paths Copier (`lhRunSphChordCopyRails`)

4-call helper calling `lhRunSphChordCopyRail1` four times to copy
`rails0[aS]`, `rails0[bS].reverse`, `rails1[aS]`, and `rails1[bS].reverse` tightly into a
contiguous buffer `pBuf`, writing `[pV, lenV, pE]` for all 4 paths into `pOut12[0..11]` and
returning `pBuf + used` with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordCopyRails`. -/
structure LhRunSphChordCopyRailsInput where
  rails0 : List Path
  rails1 : List Path
  aS : ℕ
  bS : ℕ
  cap : ℕ

/-- The 4 extracted extra-level paths
`(rails0[aS], rails0[bS].reverse, rails1[aS], rails1[bS].reverse)`. -/
def lhRunSphChordRails4 (x : LhRunSphChordCopyRailsInput) : Path × Path × Path × Path :=
  (x.rails0.getD x.aS ⟨[], []⟩,
   (x.rails0.getD x.bS ⟨[], []⟩).reverse,
   x.rails1.getD x.aS ⟨[], []⟩,
   (x.rails1.getD x.bS ⟨[], []⟩).reverse)

/-- Words consumed in `pBuf` by the 4 copied paths. -/
def lhRunSphChordRailsUsed (x : LhRunSphChordCopyRailsInput) : ℕ :=
  let (r0, r1, r2, r3) := lhRunSphChordRails4 x
  (r0.verts.length + r0.edges.length) + (r1.verts.length + r1.edges.length) +
  (r2.verts.length + r2.edges.length) + (r3.verts.length + r3.edges.length)

/-- The 12-word metadata `[pV0, lv0, pE0, pV1, lv1, pE1, pV2, lv2, pE2, pV3, lv3, pE3]` written at `pOut12`. -/
def lhRunSphChordRailsMeta12 (x : LhRunSphChordCopyRailsInput) (pBuf : ℕ) : List ℕ :=
  let (r0, r1, r2, r3) := lhRunSphChordRails4 x
  let p0 := pBuf
  let p1 := p0 + (r0.verts.length + r0.edges.length)
  let p2 := p1 + (r1.verts.length + r1.edges.length)
  let p3 := p2 + (r2.verts.length + r2.edges.length)
  [p0, r0.verts.length, p0 + r0.verts.length,
   p1, r1.verts.length, p1 + r1.verts.length,
   p2, r2.verts.length, p2 + r2.verts.length,
   p3, r3.verts.length, p3 + r3.verts.length]

/-- Heap assertion for the 4 tightly copied paths at `pBuf`. -/
def lhRunSphChordRailsAssn (x : LhRunSphChordCopyRailsInput) (pBuf : ℕ) : Assn :=
  let (r0, r1, r2, r3) := lhRunSphChordRails4 x
  let p0 := pBuf
  let p1 := p0 + (r0.verts.length + r0.edges.length)
  let p2 := p1 + (r1.verts.length + r1.edges.length)
  let p3 := p2 + (r2.verts.length + r2.edges.length)
  Assn.list p0 r0.verts * Assn.list (p0 + r0.verts.length) r0.edges *
  Assn.list p1 r1.verts * Assn.list (p1 + r1.verts.length) r1.edges *
  Assn.list p2 r2.verts * Assn.list (p2 + r2.verts.length) r2.edges *
  Assn.list p3 r3.verts * Assn.list (p3 + r3.verts.length) r3.edges

/-- Linear cost bound for `lhRunSphChordCopyRails`. -/
def lhRunSphChordCopyRailsCost (x : LhRunSphChordCopyRailsInput) : ℕ :=
  let (r0, r1, r2, r3) := lhRunSphChordRails4 x
  lhRunSphChordCopyRail1Cost x.aS r0.verts.length +
  lhRunSphChordCopyRail1Cost x.bS r1.verts.length +
  lhRunSphChordCopyRail1Cost x.aS r2.verts.length +
  lhRunSphChordCopyRail1Cost x.bS r3.verts.length + 300

/-- Precondition bundle for `lhRunSphChordCopyRails`. -/
structure LhRunSphChordCopyRailsValid (w : ℕ) (x : LhRunSphChordCopyRailsInput)
    (pRails0 pRails1 pOut12 pBuf : ℕ) : Prop where
  ha0 : x.aS < x.rails0.length
  hb0 : x.bS < x.rails0.length
  ha1 : x.aS < x.rails1.length
  hb1 : x.bS < x.rails1.length
  hE0 : (x.rails0.getD x.aS ⟨[], []⟩).edges.length + 1 = (x.rails0.getD x.aS ⟨[], []⟩).verts.length
  hE1 : (x.rails0.getD x.bS ⟨[], []⟩).edges.length + 1 = (x.rails0.getD x.bS ⟨[], []⟩).verts.length
  hE2 : (x.rails1.getD x.aS ⟨[], []⟩).edges.length + 1 = (x.rails1.getD x.aS ⟨[], []⟩).verts.length
  hE3 : (x.rails1.getD x.bS ⟨[], []⟩).edges.length + 1 = (x.rails1.getD x.bS ⟨[], []⟩).verts.length
  hCap : lhRunSphChordRailsUsed x ≤ x.cap
  hpRails0 : pRails0 + (Transaction.mk x.rails0).encode.length < 2 ^ w
  hpRails1 : pRails1 + (Transaction.mk x.rails1).encode.length < 2 ^ w
  hpOut12 : pOut12 + 12 < 2 ^ w
  hpBuf : pBuf + x.cap < 2 ^ w
  hw2 : 2 < 2 ^ w

/-- Copy the 4 extra-level paths tightly into `pBuf`, writing `[pV, lenV, pE]` for each to
`pOut12[0..11]` and returning `pBuf + used`. -/
wram_def lhRunSphChordCopyRails (copyRail1P : ℕ) (pRails0, pRails1, aS, bS, pOut12, pBuf) {
  l0 := copyRail1P(pRails0, aS, 0, pBuf)
  mem[pOut12 + 0] := pBuf
  mem[pOut12 + 1] := l0
  mem[pOut12 + 2] := pBuf + l0
  pos1 := pBuf + l0 + (l0 - 1)
  l1 := copyRail1P(pRails0, bS, 1, pos1)
  mem[pOut12 + 3] := pos1
  mem[pOut12 + 4] := l1
  mem[pOut12 + 5] := pos1 + l1
  pos2 := pos1 + l1 + (l1 - 1)
  l2 := copyRail1P(pRails1, aS, 0, pos2)
  mem[pOut12 + 6] := pos2
  mem[pOut12 + 7] := l2
  mem[pOut12 + 8] := pos2 + l2
  pos3 := pos2 + l2 + (l2 - 1)
  l3 := copyRail1P(pRails1, bS, 1, pos3)
  mem[pOut12 + 9] := pos3
  mem[pOut12 + 10] := l3
  mem[pOut12 + 11] := pos3 + l3
  pos4 := pos3 + l3 + (l3 - 1)
  return pos4
}

/-- Specification of `lhRunSphChordCopyRails`. -/
def lhRunSphChordCopyRailsSpec (w : ℕ) : Spec LhRunSphChordCopyRailsInput where
  pre := fun x args =>
    ⨆ (pRails0 : ℕ) (pRails1 : ℕ) (pOut12 : ℕ) (pBuf : ℕ),
      ⌜args = [pRails0, pRails1, x.aS, x.bS, pOut12, pBuf] ∧
        LhRunSphChordCopyRailsValid w x pRails0 pRails1 pOut12 pBuf⌝ *
      Assn.list pRails0 (Transaction.mk x.rails0).encode *
      Assn.list pRails1 (Transaction.mk x.rails1).encode *
      Assn.free pOut12 12 *
      Assn.free pBuf x.cap
  post := fun x args ret =>
    ⨆ (pRails0 : ℕ) (pRails1 : ℕ) (pOut12 : ℕ) (pBuf : ℕ),
      let used := lhRunSphChordRailsUsed x
      ⌜args = [pRails0, pRails1, x.aS, x.bS, pOut12, pBuf] ∧ ret = pBuf + used⌝ *
      Assn.list pRails0 (Transaction.mk x.rails0).encode *
      Assn.list pRails1 (Transaction.mk x.rails1).encode *
      Assn.list pOut12 (lhRunSphChordRailsMeta12 x pBuf) *
      lhRunSphChordRailsAssn x pBuf *
      Assn.free (pBuf + used) (x.cap - used)

end

private lemma free12_split_cr (p : ℕ) :
    Assn.free p 12 =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) *
      ((p + 3) ↦ 0) * ((p + 4) ↦ 0) * ((p + 5) ↦ 0) *
      ((p + 6) ↦ 0) * ((p + 7) ↦ 0) * ((p + 8) ↦ 0) *
      ((p + 9) ↦ 0) * ((p + 10) ↦ 0) * ((p + 11) ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc,
    Nat.add_assoc]

private lemma list12_join_cr (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) *
      ((p + 3) ↦ a3) * ((p + 4) ↦ a4) * ((p + 5) ↦ a5) *
      ((p + 6) ↦ a6) * ((p + 7) ↦ a7) * ((p + 8) ↦ a8) *
      ((p + 9) ↦ a9) * ((p + 10) ↦ a10) * ((p + 11) ↦ a11) =
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

public section

/-- Collapse the 4 copied paths and trailing free space back into `Assn.block pBuf x.cap`. -/
lemma lhRunSphChordRailsAssn_le_block (x : LhRunSphChordCopyRailsInput) (pBuf : ℕ)
    (hCap : lhRunSphChordRailsUsed x ≤ x.cap) :
    lhRunSphChordRailsAssn x pBuf *
      Assn.free (pBuf + lhRunSphChordRailsUsed x) (x.cap - lhRunSphChordRailsUsed x) ≤
    Assn.block pBuf x.cap := by
  unfold lhRunSphChordRailsUsed lhRunSphChordRails4 at hCap
  unfold lhRunSphChordRailsAssn lhRunSphChordRailsUsed lhRunSphChordRails4
  dsimp only at hCap ⊢
  wr_set r0 := x.rails0.getD x.aS ⟨[], []⟩
  wr_set r1 := (x.rails0.getD x.bS ⟨[], []⟩).reverse
  wr_set r2 := x.rails1.getD x.aS ⟨[], []⟩
  wr_set r3 := (x.rails1.getD x.bS ⟨[], []⟩).reverse
  wr_set u0 := r0.verts.length + r0.edges.length
  wr_set u1 := r1.verts.length + r1.edges.length
  wr_set u2 := r2.verts.length + r2.edges.length
  wr_set u3 := r3.verts.length + r3.edges.length
  have hb0 : Assn.list pBuf r0.verts * Assn.list (pBuf + r0.verts.length) r0.edges ≤
      Assn.block pBuf u0 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add pBuf r0.verts.length r0.edges.length).symm)
  have hb1 : Assn.list (pBuf + u0) r1.verts * Assn.list (pBuf + u0 + r1.verts.length) r1.edges ≤
      Assn.block (pBuf + u0) u1 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add (pBuf + u0) r1.verts.length r1.edges.length).symm)
  have hb2 : Assn.list (pBuf + u0 + u1) r2.verts *
      Assn.list (pBuf + u0 + u1 + r2.verts.length) r2.edges ≤
      Assn.block (pBuf + u0 + u1) u2 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add (pBuf + u0 + u1) r2.verts.length r2.edges.length).symm)
  have hb3 : Assn.list (pBuf + u0 + u1 + u2) r3.verts *
      Assn.list (pBuf + u0 + u1 + u2 + r3.verts.length) r3.edges ≤
      Assn.block (pBuf + u0 + u1 + u2) u3 :=
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)).trans
      (le_of_eq (Assn.block_add (pBuf + u0 + u1 + u2) r3.verts.length r3.edges.length).symm)
  have hbf : Assn.free (pBuf + (u0 + u1 + u2 + u3)) (x.cap - (u0 + u1 + u2 + u3)) ≤
      Assn.block (pBuf + (u0 + u1 + u2 + u3)) (x.cap - (u0 + u1 + u2 + u3)) :=
    Assn.free_le_block _ _
  calc _ = (Assn.list pBuf r0.verts * Assn.list (pBuf + r0.verts.length) r0.edges) *
           (Assn.list (pBuf + u0) r1.verts * Assn.list (pBuf + u0 + r1.verts.length) r1.edges) *
           (Assn.list (pBuf + u0 + u1) r2.verts *
             Assn.list (pBuf + u0 + u1 + r2.verts.length) r2.edges) *
           (Assn.list (pBuf + u0 + u1 + u2) r3.verts *
             Assn.list (pBuf + u0 + u1 + u2 + r3.verts.length) r3.edges) *
           Assn.free (pBuf + (u0 + u1 + u2 + u3)) (x.cap - (u0 + u1 + u2 + u3)) := by ac_rfl
    _ ≤ Assn.block pBuf u0 * Assn.block (pBuf + u0) u1 * Assn.block (pBuf + u0 + u1) u2 *
        Assn.block (pBuf + u0 + u1 + u2) u3 *
        Assn.block (pBuf + (u0 + u1 + u2 + u3)) (x.cap - (u0 + u1 + u2 + u3)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le hb0 hb1) hb2) hb3) hbf
    _ = Assn.block pBuf x.cap := by
      rw [← Assn.block_add pBuf u0 u1, Nat.add_assoc pBuf u0 u1,
        ← Assn.block_add pBuf (u0 + u1) u2, Nat.add_assoc pBuf (u0 + u1) u2,
        ← Assn.block_add pBuf (u0 + u1 + u2) u3,
        ← Assn.block_add pBuf (u0 + u1 + u2 + u3) (x.cap - (u0 + u1 + u2 + u3)),
        Nat.add_sub_of_le hCap]

set_option maxHeartbeats 1200000 in
/-- Correctness and linear cost of `lhRunSphChordCopyRails`. -/
theorem lhRunSphChordCopyRails_meets {w : ℕ} {p : Program} {fn copyRail1P : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordCopyRails copyRail1P))
    (h1 : Meets w p copyRail1P ((lhRunSphChordCopyRail1Spec w).withCost fun x _ =>
      lhRunSphChordCopyRail1Cost x.k (x.paths.getD x.k ⟨[], []⟩).verts.length)) :
    Meets w p fn ((lhRunSphChordCopyRailsSpec w).withCost fun x _ =>
      lhRunSphChordCopyRailsCost x) := by
  sep_enter x with hV
  rcases x with ⟨rails0, rails1, aS, bS, cap⟩
  rcases hV with ⟨ha0, hb0, ha1, hb1, hE0, hE1, hE2, hE3, hCap, hpR0, hpR1, hpO, hpB, hw2⟩
  dsimp only [lhRunSphChordCopyRailsCost, lhRunSphChordRailsUsed, lhRunSphChordRails4] at *
  wr_set r0 := rails0.getD aS ⟨[], []⟩ with hr0
  wr_set r1 := (rails0.getD bS ⟨[], []⟩).reverse with hr1
  wr_set r2 := rails1.getD aS ⟨[], []⟩ with hr2
  wr_set r3 := (rails1.getD bS ⟨[], []⟩).reverse with hr3
  have hr1V : r1.verts.length = (rails0.getD bS ⟨[], []⟩).verts.length := List.length_reverse
  have hr1E : r1.edges.length = (rails0.getD bS ⟨[], []⟩).edges.length := List.length_reverse
  have hr3V : r3.verts.length = (rails1.getD bS ⟨[], []⟩).verts.length := List.length_reverse
  have hr3E : r3.edges.length = (rails1.getD bS ⟨[], []⟩).edges.length := List.length_reverse
  wr_set u0 := r0.verts.length + r0.edges.length
  wr_set u1 := r1.verts.length + r1.edges.length
  wr_set u2 := r2.verts.length + r2.edges.length
  wr_set u3 := r3.verts.length + r3.edges.length
  sep_apply free12_split_cr pOut12
  -- Call 1: rails0[aS], rev = 0
  sep_step from (⟨rails0, aS, 0, cap⟩ : LhRunSphChordCopyRail1Input)
  dsimp only [lhRunSphChordCopyRail1Out] at *
  simp only [↓reduceIte, ← hr0] at *
  rw [hl0]
  sep_step; sep_step; sep_step; sep_step
  have hpos1 : pos1 = pBuf + u0 := by wr_omega
  rw [hpos1]
  -- Call 2: rails0[bS], rev = 1
  sep_step from (⟨rails0, bS, 1, cap - u0⟩ : LhRunSphChordCopyRail1Input)
  dsimp only [lhRunSphChordCopyRail1Out] at *
  simp only [one_ne_zero, ↓reduceIte, ← hr1] at *
  rw [hl1]
  sep_step; sep_step; sep_step; sep_step
  have hpos2 : pos2 = pBuf + u0 + u1 := by wr_omega
  rw [hpos2]
  -- Call 3: rails1[aS], rev = 0
  sep_step from (⟨rails1, aS, 0, cap - u0 - u1⟩ : LhRunSphChordCopyRail1Input)
  dsimp only [lhRunSphChordCopyRail1Out] at *
  simp only [↓reduceIte, ← hr2] at *
  rw [hl2]
  sep_step; sep_step; sep_step; sep_step
  have hpos3 : pos3 = pBuf + u0 + u1 + u2 := by wr_omega
  rw [hpos3]
  -- Call 4: rails1[bS], rev = 1
  sep_step from (⟨rails1, bS, 1, cap - u0 - u1 - u2⟩ : LhRunSphChordCopyRail1Input)
  dsimp only [lhRunSphChordCopyRail1Out] at *
  simp only [one_ne_zero, ↓reduceIte, ← hr3] at *
  rw [hl3]
  sep_step; sep_step; sep_step; sep_step
  sep_apply list12_join_cr pOut12 pBuf r0.verts.length (pBuf + r0.verts.length)
    (pBuf + u0) r1.verts.length (pBuf + u0 + r1.verts.length)
    (pBuf + u0 + u1) r2.verts.length (pBuf + u0 + u1 + r2.verts.length)
    (pBuf + u0 + u1 + u2) r3.verts.length (pBuf + u0 + u1 + u2 + r3.verts.length)
  have hfreeEq : Assn.free (pBuf + u0 + u1 + u2 + u3) (cap - u0 - u1 - u2 - u3) =
      Assn.free (pBuf + (u0 + u1 + u2 + u3)) (cap - (u0 + u1 + u2 + u3)) := by
    congr 1 <;> wr_omega
  sep_apply hfreeEq
  refine SE.ret (v := pBuf + (u0 + u1 + u2 + u3)) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists pRails0, pRails1, pOut12, pBuf
  dsimp only [lhRunSphChordRailsMeta12, lhRunSphChordRailsAssn, lhRunSphChordRailsUsed,
    lhRunSphChordRails4]
  sep_entail
  all_goals dsimp only [lhRunSphChordCopyRail1Cost, u0, u1, u2, u3, r0, r2] at *
  all_goals wr_omega

end

end MinorDecomp
