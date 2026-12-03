/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Skel
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Glue procedures of the band programs: handle cycle-8 inner & radial edges

Builds the 8 inner edge lists (`lhRing8InnerEdgeList`) and 8 radial edge lists
(`lhRing8RadialEdgeList`) of `letterHandleSkelDet` into the shared flat buffer `(pFlat, pOff)` in
linear time using `lcCopySlice`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

/-! ## 1. Offset helpers -/

public section

/-- Offset suffix starting from base `b` for a list of lists: `[b + l0, b + l0 + l1, ...]`. -/
@[expose] def lhEdgeOffsAfter (b : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | e :: es => (b + e.length) :: lhEdgeOffsAfter (b + e.length) es

theorem lhEdgeOffsAfter_append (b : ℕ) (xs ys : List (List ℕ)) :
    lhEdgeOffsAfter b (xs ++ ys) =
      lhEdgeOffsAfter b xs ++ lhEdgeOffsAfter (b + xs.flatten.length) ys := by
  induction xs generalizing b with
  | nil => simp [lhEdgeOffsAfter]
  | cons x xs ih =>
    simp only [List.cons_append, lhEdgeOffsAfter, List.flatten_cons, List.length_append,
      ← Nat.add_assoc, ih]

theorem csrListOffs_eq_zero_cons_after (xs : List (List ℕ)) :
    csrListOffs xs = 0 :: lhEdgeOffsAfter 0 xs := by
  have hgen : ∀ (b : ℕ) (ys : List (List ℕ)),
      lhEdgeOffsAfter b ys =
        List.ofFn fun i : Fin ys.length => b + (ys.take i.1).flatten.length + ys[i.1].length := by
    intro b ys
    induction ys generalizing b with
    | nil => simp [lhEdgeOffsAfter]
    | cons y ys ih =>
      simp only [lhEdgeOffsAfter, List.length_cons, List.ofFn_succ, Fin.val_zero, List.take_zero,
        List.flatten_nil, List.length_nil, Nat.add_zero, List.getElem_cons_zero]
      congr 1
      rw [ih (b + y.length)]
      apply List.ext_getElem <;> simp
      intro i hi
      simp only [Nat.add_assoc]
  rw [hgen 0 xs]
  simp [csrListOffs, List.length_flatten]

theorem lhRing8Edges_csrOffs (x : HandleRing8Input) :
    let I := lhRing8InnerEdgeList x
    let O0 := lhRing8Outer03List x
    let O1 := lhRing8Outer47List x
    let R := lhRing8RadialEdgeList x
    csrListOffs (lhRing8Edges x) =
      (0 :: lhEdgeOffsAfter 0 I) ++
      lhEdgeOffsAfter I.flatten.length O0 ++
      lhEdgeOffsAfter (I.flatten.length + O0.flatten.length) O1 ++
      lhEdgeOffsAfter (I.flatten.length + O0.flatten.length + O1.flatten.length) R := by
  dsimp only [lhRing8Edges]
  rw [csrListOffs_eq_zero_cons_after, lhEdgeOffsAfter_append, lhEdgeOffsAfter_append,
    lhEdgeOffsAfter_append]
  simp only [List.length_append, List.flatten_append, Nat.zero_add, List.cons_append,
    List.append_assoc, Nat.add_assoc]

end

/-! ## 2. `lhRing8InnerEdges`: 8 inner edges + 9 offsets -/

@[expose] public section

/-- Write `lhRing8InnerEdgeList x` (`inG1, inL1.reverse, inG4, inL0.reverse, inG3, inR1.reverse,
inG2, inR0.reverse`) at `(pFlat, 0)` and the 9 offsets `0 :: lhEdgeOffsAfter 0 (lhRing8InnerEdgeList x)`
at `pOff9`. Returns the total length `(lhRing8InnerEdgeList x).flatten.length`. -/
wram_def lhRing8InnerEdges (copySlice : ℕ) (pInPtrs, pInLens, pFlat, pOff9) {
  p0 := mem[pInPtrs + 0]; l0 := mem[pInLens + 0]
  p1 := mem[pInPtrs + 1]; l1 := mem[pInLens + 1]
  p2 := mem[pInPtrs + 2]; l2 := mem[pInLens + 2]
  p3 := mem[pInPtrs + 3]; l3 := mem[pInLens + 3]
  p4 := mem[pInPtrs + 4]; l4 := mem[pInLens + 4]
  p5 := mem[pInPtrs + 5]; l5 := mem[pInLens + 5]
  p6 := mem[pInPtrs + 6]; l6 := mem[pInLens + 6]
  p7 := mem[pInPtrs + 7]; l7 := mem[pInLens + 7]
  mem[pOff9 + 0] := 0
  pos := 0
  d := copySlice(p0, 0, l0, pFlat, pos, 0); pos := pos + d; mem[pOff9 + 1] := pos
  d := copySlice(p1, 0, l1, pFlat, pos, 1); pos := pos + d; mem[pOff9 + 2] := pos
  d := copySlice(p2, 0, l2, pFlat, pos, 0); pos := pos + d; mem[pOff9 + 3] := pos
  d := copySlice(p3, 0, l3, pFlat, pos, 1); pos := pos + d; mem[pOff9 + 4] := pos
  d := copySlice(p4, 0, l4, pFlat, pos, 0); pos := pos + d; mem[pOff9 + 5] := pos
  d := copySlice(p5, 0, l5, pFlat, pos, 1); pos := pos + d; mem[pOff9 + 6] := pos
  d := copySlice(p6, 0, l6, pFlat, pos, 0); pos := pos + d; mem[pOff9 + 7] := pos
  d := copySlice(p7, 0, l7, pFlat, pos, 1); pos := pos + d; mem[pOff9 + 8] := pos
  return pos
}

/-- Input of `lhRing8InnerEdges` (keeping the 8 source-table pointers tied across pre and post). -/
structure Ring8InnerInput where
  x : HandleRing8Input
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  p7 : ℕ

/-- Specification of `lhRing8InnerEdges`. -/
def lhRing8InnerEdgesSpec (w : ℕ) : Spec Ring8InnerInput where
  pre := fun inp args =>
    let x := inp.x
    let I := lhRing8InnerEdgeList x
    let lens := [x.inG1.length, (x.rc 1).inL.length, x.inG4.length, (x.rc 0).inL.length,
      x.inG3.length, (x.rc 1).inR.length, x.inG2.length, (x.rc 0).inR.length]
    ⨆ (pInPtrs : ℕ) (pInLens : ℕ) (pFlat : ℕ) (pOff9 : ℕ),
      ⌜args = [pInPtrs, pInLens, pFlat, pOff9] ∧
        I.flatten.length ≤ x.capFlat ∧
        pInPtrs + 8 < 2 ^ w ∧ pInLens + 8 < 2 ^ w ∧
        inp.p0 + x.inG1.length < 2 ^ w ∧ inp.p1 + (x.rc 1).inL.length < 2 ^ w ∧
        inp.p2 + x.inG4.length < 2 ^ w ∧ inp.p3 + (x.rc 0).inL.length < 2 ^ w ∧
        inp.p4 + x.inG3.length < 2 ^ w ∧ inp.p5 + (x.rc 1).inR.length < 2 ^ w ∧
        inp.p6 + x.inG2.length < 2 ^ w ∧ inp.p7 + (x.rc 0).inR.length < 2 ^ w ∧
        pFlat + x.capFlat < 2 ^ w ∧ pOff9 + 9 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
      Assn.list pInPtrs [inp.p0, inp.p1, inp.p2, inp.p3, inp.p4, inp.p5, inp.p6, inp.p7] *
      Assn.list pInLens lens *
      Assn.list inp.p0 x.inG1 * Assn.list inp.p1 (x.rc 1).inL *
      Assn.list inp.p2 x.inG4 * Assn.list inp.p3 (x.rc 0).inL *
      Assn.list inp.p4 x.inG3 * Assn.list inp.p5 (x.rc 1).inR *
      Assn.list inp.p6 x.inG2 * Assn.list inp.p7 (x.rc 0).inR *
      Assn.free pFlat x.capFlat * Assn.free pOff9 9
  post := fun inp args ret =>
    let x := inp.x
    let I := lhRing8InnerEdgeList x
    let lens := [x.inG1.length, (x.rc 1).inL.length, x.inG4.length, (x.rc 0).inL.length,
      x.inG3.length, (x.rc 1).inR.length, x.inG2.length, (x.rc 0).inR.length]
    ⨆ (pInPtrs : ℕ) (pInLens : ℕ) (pFlat : ℕ) (pOff9 : ℕ),
      ⌜args = [pInPtrs, pInLens, pFlat, pOff9] ∧ ret = I.flatten.length⌝ *
      Assn.list pInPtrs [inp.p0, inp.p1, inp.p2, inp.p3, inp.p4, inp.p5, inp.p6, inp.p7] *
      Assn.list pInLens lens *
      Assn.list inp.p0 x.inG1 * Assn.list inp.p1 (x.rc 1).inL *
      Assn.list inp.p2 x.inG4 * Assn.list inp.p3 (x.rc 0).inL *
      Assn.list inp.p4 x.inG3 * Assn.list inp.p5 (x.rc 1).inR *
      Assn.list inp.p6 x.inG2 * Assn.list inp.p7 (x.rc 0).inR *
      Assn.list pFlat (I.flatten ++ List.replicate (x.capFlat - I.flatten.length) 0) *
      Assn.list pOff9 (0 :: lhEdgeOffsAfter 0 I)

/-- Cost of `lhRing8InnerEdges`: linear in `(lhRing8InnerEdgeList x).flatten.length`. -/
def lhRing8InnerEdgesCost (x : HandleRing8Input) : ℕ :=
  60 * (lhRing8InnerEdgeList x).flatten.length + 900

end

private lemma list_set9_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    (((((((((List.replicate 9 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set
      5 a5).set 6 a6).set 7 a7).set 8 a8 = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := rfl

private lemma list_set8_eq (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    ((((((((List.replicate 8 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set
      5 a5).set 6 a6).set 7 a7 = [a0, a1, a2, a3, a4, a5, a6, a7] := rfl

private lemma lcSlice_full (l : List ℕ) : lcSlice l 0 l.length = l := by
  simp [lcSlice]

set_option maxHeartbeats 8000000 in
public theorem lhRing8InnerEdges_meets {w : ℕ} {p : Program} {fn copySlice : ℕ}
    (hp : p.procs[fn]? = some (lhRing8InnerEdges copySlice))
    (hcs : Meets w p copySlice ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi)) :
    Meets w p fn ((lhRing8InnerEdgesSpec w).withCost fun inp _ => lhRing8InnerEdgesCost inp.x) := by
  sep_enter inp with hcap hpP hpL hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hpF hpO hw
  rcases inp with ⟨x, p0, p1, p2, p3, p4, p5, p6, p7⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8InnerEdgesCost, lhRing8InnerEdgeList] at *
  wr_set e0 := inG1; wr_set e1 := (rc 1).inL.reverse; wr_set e2 := inG4; wr_set e3 := (rc 0).inL.reverse
  wr_set e4 := inG3; wr_set e5 := (rc 1).inR.reverse; wr_set e6 := inG2; wr_set e7 := (rc 0).inR.reverse
  have hflL : [e0, e1, e2, e3, e4, e5, e6, e7].flatten.length =
      e0.length + e1.length + e2.length + e3.length +
      e4.length + e5.length + e6.length + e7.length := by simp; wr_omega
  have he0L : inG1.length = e0.length := rfl
  have he1L : e1.length = (rc 1).inL.length := by simp [e1]
  have he2L : inG4.length = e2.length := rfl
  have he3L : e3.length = (rc 0).inL.length := by simp [e3]
  have he4L : inG3.length = e4.length := rfl
  have he5L : e5.length = (rc 1).inR.length := by simp [e5]
  have he6L : inG2.length = e6.length := rfl
  have he7L : e7.length = (rc 0).inR.length := by simp [e7]
  sep_step; subst p0_1; sep_step; subst l0
  sep_step; subst p1_1; sep_step; subst l1
  sep_step; subst p2_1; sep_step; subst l2
  sep_step; subst p3_1; sep_step; subst l3
  sep_step; subst p4_1; sep_step; subst l4
  sep_step; subst p5_1; sep_step; subst l5
  sep_step; subst p6_1; sep_step; subst l6
  sep_step; subst p7_1; sep_step; subst l7
  sep_apply (show Assn.free pFlat capFlat = Assn.list pFlat (List.replicate capFlat 0) from rfl)
  sep_apply (show Assn.free pOff9 9 = Assn.list pOff9 (List.replicate 9 0) from rfl)
  sep_step; sep_step
  -- e0
  sep_step from (⟨inG1, 0, inG1.length, List.replicate capFlat 0, 0, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte, lcSlice_full, List.take_zero, List.nil_append, Nat.zero_add,
    Nat.sub_zero, List.drop_replicate]
  have hd0 : d = e0.length := by simpa [e0] using hd
  subst hd0; clear hd
  sep_step; sep_step
  -- e1
  sep_step from (⟨(rc 1).inL, 0, (rc 1).inL.length, e0 ++ List.replicate (capFlat - e0.length) 0,
    e0.length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix e0 e1 e0.length (rc 1).inL.length _ rfl he1L]
  have hd1 : d = e1.length := by simpa [he1L] using hd
  subst hd1; clear hd
  sep_step; sep_step
  -- e2
  sep_step from (⟨inG4, 0, inG4.length,
    (e0 ++ e1) ++ List.replicate (capFlat - e0.length - (rc 1).inL.length) 0,
    (e0 ++ e1).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix (e0 ++ e1) e2 (e0 ++ e1).length e2.length _ rfl rfl]
  have hd2 : d = e2.length := by simpa [e2] using hd
  subst hd2; clear hd
  sep_step; sep_step
  -- e3
  sep_step from (⟨(rc 0).inL, 0, (rc 0).inL.length,
    (e0 ++ e1 ++ e2) ++ List.replicate (capFlat - e0.length - (rc 1).inL.length - e2.length) 0,
    (e0 ++ e1 ++ e2).length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix (e0 ++ e1 ++ e2) e3 (e0 ++ e1 ++ e2).length (rc 0).inL.length _ rfl he3L]
  have hd3 : d = e3.length := by simpa [he3L] using hd
  subst hd3; clear hd
  sep_step; sep_step
  -- e4
  sep_step from (⟨inG3, 0, inG3.length,
    (e0 ++ e1 ++ e2 ++ e3) ++ List.replicate
      (capFlat - e0.length - (rc 1).inL.length - e2.length - (rc 0).inL.length) 0,
    (e0 ++ e1 ++ e2 ++ e3).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix (e0 ++ e1 ++ e2 ++ e3) e4 (e0 ++ e1 ++ e2 ++ e3).length e4.length _ rfl rfl]
  have hd4 : d = e4.length := by simpa [e4] using hd
  subst hd4; clear hd
  sep_step; sep_step
  -- e5
  sep_step from (⟨(rc 1).inR, 0, (rc 1).inR.length,
    (e0 ++ e1 ++ e2 ++ e3 ++ e4) ++ List.replicate
      (capFlat - e0.length - (rc 1).inL.length - e2.length - (rc 0).inL.length - e4.length) 0,
    (e0 ++ e1 ++ e2 ++ e3 ++ e4).length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix (e0 ++ e1 ++ e2 ++ e3 ++ e4) e5
    (e0 ++ e1 ++ e2 ++ e3 ++ e4).length (rc 1).inR.length _ rfl he5L]
  have hd5 : d = e5.length := by simpa [he5L] using hd
  subst hd5; clear hd
  sep_step; sep_step
  -- e6
  sep_step from (⟨inG2, 0, inG2.length,
    (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5) ++ List.replicate
      (capFlat - e0.length - (rc 1).inL.length - e2.length - (rc 0).inL.length - e4.length -
        (rc 1).inR.length) 0,
    (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5) e6
    (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5).length e6.length _ rfl rfl]
  have hd6 : d = e6.length := by simpa [e6] using hd
  subst hd6; clear hd
  sep_step; sep_step
  -- e7
  sep_step from (⟨(rc 0).inR, 0, (rc 0).inR.length,
    (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6) ++ List.replicate
      (capFlat - e0.length - (rc 1).inL.length - e2.length - (rc 0).inL.length - e4.length -
        (rc 1).inR.length - e6.length) 0,
    (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6).length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte, lcSlice_full, Nat.sub_zero]
  rw [glue_list_patch_prefix (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6) e7
    (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6).length (rc 0).inR.length _ rfl he7L]
  have hd7 : d = e7.length := by simpa [he7L] using hd
  subst hd7; clear hd
  sep_step; sep_step
  rw [list_set9_eq, hpos_7, hpos_6, hpos_5, hpos_4, hpos_3, hpos_2, hpos_1, hpos]
  have hflatEq : e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 =
      [e0, e1, e2, e3, e4, e5, e6, e7].flatten := by simp [List.append_assoc]
  have hremEq : capFlat - e0.length - (rc 1).inL.length - e2.length - (rc 0).inL.length -
      e4.length - (rc 1).inR.length - e6.length - (rc 0).inR.length =
      capFlat - [e0, e1, e2, e3, e4, e5, e6, e7].flatten.length := by wr_omega
  have hoffsEq : [0, 0 + e0.length, 0 + e0.length + e1.length,
      0 + e0.length + e1.length + e2.length,
      0 + e0.length + e1.length + e2.length + e3.length,
      0 + e0.length + e1.length + e2.length + e3.length + e4.length,
      0 + e0.length + e1.length + e2.length + e3.length + e4.length + e5.length,
      0 + e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length,
      0 + e0.length + e1.length + e2.length + e3.length + e4.length + e5.length + e6.length +
        e7.length] =
      0 :: lhEdgeOffsAfter 0 [e0, e1, e2, e3, e4, e5, e6, e7] := by
    simp [lhEdgeOffsAfter, Nat.add_assoc]
  rw [hflatEq, hremEq, hoffsEq]
  dsimp only [lcCopySliceCost]
  sep_run
  simp [lhRing8InnerEdgeList, e1, e3, e5, e7]; wr_omega

/-! ## 3. `lhRing8RadialEdges`: 8 radial edges + 8 offsets -/

@[expose] public section

/-- Append `lhRing8RadialEdgeList x` at `(pFlat, pos)` and write the 8 cumulative offsets
`lhEdgeOffsAfter pos (lhRing8RadialEdgeList x)` at `pOff8`. Returns the updated cursor. -/
wram_def lhRing8RadialEdges (copySlice : ℕ)
    (pXb0, nXb0, pXb1, nXb1, pYb0, nYb0, pYb1, nYb1, pIdx24, pFlat, pos, pOff8) {
  b0 := mem[pIdx24 + 2]
  b1 := mem[pIdx24 + 5]
  b2 := mem[pIdx24 + 8]
  b3 := mem[pIdx24 + 11]
  b4 := mem[pIdx24 + 14]
  b5 := mem[pIdx24 + 17]
  b6 := mem[pIdx24 + 20]
  b7 := mem[pIdx24 + 23]
  d := copySlice(pXb0, b0 + 1, nXb0 - 1, pFlat, pos, 1); pos := pos + d; mem[pOff8 + 0] := pos
  d := copySlice(pXb1, 1, b1, pFlat, pos, 0); pos := pos + d; mem[pOff8 + 1] := pos
  d := copySlice(pYb1, b2 + 1, nYb1 - 1, pFlat, pos, 1); pos := pos + d; mem[pOff8 + 2] := pos
  d := copySlice(pXb0, 1, b3, pFlat, pos, 0); pos := pos + d; mem[pOff8 + 3] := pos
  d := copySlice(pYb0, b4 + 1, nYb0 - 1, pFlat, pos, 1); pos := pos + d; mem[pOff8 + 4] := pos
  d := copySlice(pYb1, 1, b5, pFlat, pos, 0); pos := pos + d; mem[pOff8 + 5] := pos
  d := copySlice(pXb1, b6 + 1, nXb1 - 1, pFlat, pos, 1); pos := pos + d; mem[pOff8 + 6] := pos
  d := copySlice(pYb0, 1, b7, pFlat, pos, 0); pos := pos + d; mem[pOff8 + 7] := pos
  return pos
}

/-- Input of `lhRing8RadialEdges`. -/
structure Ring8RadialInput where
  x : HandleRing8Input
  pref : List ℕ

/-- Specification of `lhRing8RadialEdges`. -/
def lhRing8RadialEdgesSpec (w : ℕ) : Spec Ring8RadialInput where
  pre := fun inp args =>
    let x := inp.x
    let R := lhRing8RadialEdgeList x
    ⨆ (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ) (pIdx24 : ℕ) (pFlat : ℕ) (pOff8 : ℕ),
      ⌜args = [pXb0, (x.Xb 0).length, pXb1, (x.Xb 1).length,
          pYb0, (x.Yb 0).length, pYb1, (x.Yb 1).length,
          pIdx24, pFlat, inp.pref.length, pOff8] ∧
        x.EndsInBanks ∧
        inp.pref.length + R.flatten.length ≤ x.capFlat ∧
        pXb0 + (x.Xb 0).length < 2 ^ w ∧ pXb1 + (x.Xb 1).length < 2 ^ w ∧
        pYb0 + (x.Yb 0).length < 2 ^ w ∧ pYb1 + (x.Yb 1).length < 2 ^ w ∧
        pIdx24 + 24 < 2 ^ w ∧ pFlat + x.capFlat < 2 ^ w ∧ pOff8 + 8 < 2 ^ w ∧ 24 < 2 ^ w⌝ *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pIdx24 (lhRing8Idx24 x) *
      Assn.list pFlat (inp.pref ++ List.replicate (x.capFlat - inp.pref.length) 0) *
      Assn.free pOff8 8
  post := fun inp args ret =>
    let x := inp.x
    let R := lhRing8RadialEdgeList x
    ⨆ (pXb0 : ℕ) (pXb1 : ℕ) (pYb0 : ℕ) (pYb1 : ℕ) (pIdx24 : ℕ) (pFlat : ℕ) (pOff8 : ℕ),
      ⌜args = [pXb0, (x.Xb 0).length, pXb1, (x.Xb 1).length,
          pYb0, (x.Yb 0).length, pYb1, (x.Yb 1).length,
          pIdx24, pFlat, inp.pref.length, pOff8] ∧
        ret = inp.pref.length + R.flatten.length⌝ *
      Assn.list pXb0 (x.Xb 0) * Assn.list pXb1 (x.Xb 1) *
      Assn.list pYb0 (x.Yb 0) * Assn.list pYb1 (x.Yb 1) *
      Assn.list pIdx24 (lhRing8Idx24 x) *
      Assn.list pFlat ((inp.pref ++ R.flatten) ++
        List.replicate (x.capFlat - (inp.pref.length + R.flatten.length)) 0) *
      Assn.list pOff8 (lhEdgeOffsAfter inp.pref.length R)

/-- Cost of `lhRing8RadialEdges`: linear in `(lhRing8RadialEdgeList x).flatten.length`. -/
def lhRing8RadialEdgesCost (x : HandleRing8Input) : ℕ :=
  60 * (lhRing8RadialEdgeList x).flatten.length + 900

end

set_option maxHeartbeats 8000000 in
public theorem lhRing8RadialEdges_meets {w : ℕ} {p : Program} {fn copySlice : ℕ}
    (hp : p.procs[fn]? = some (lhRing8RadialEdges copySlice))
    (hcs : Meets w p copySlice ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi)) :
    Meets w p fn ((lhRing8RadialEdgesSpec w).withCost fun inp _ => lhRing8RadialEdgesCost inp.x) := by
  sep_enter inp with hends hcap hpXb0 hpXb1 hpYb0 hpYb1 hpI24 hpF hpO hw
  rcases inp with ⟨x, pref⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8RadialEdgesCost, lhRing8RadialEdgeList, lhRing8Idx24,
    HandleRing8Input.EndsInBanks] at *
  rcases hends with ⟨heW1, heS20, hsW1, hsS11, heW4, heS11, hsW4, hsS10,
    heW3, heS10, hsW3, hsS21, heW2, heS21, hsW2, hsS20⟩
  have h0a := List.idxOf_lt_length_of_mem heW1; have h0b := List.idxOf_lt_length_of_mem heS20
  have h1a := List.idxOf_lt_length_of_mem hsW1; have h1b := List.idxOf_lt_length_of_mem hsS11
  have h2a := List.idxOf_lt_length_of_mem heW4; have h2b := List.idxOf_lt_length_of_mem heS11
  have h3a := List.idxOf_lt_length_of_mem hsW4; have h3b := List.idxOf_lt_length_of_mem hsS10
  have h4a := List.idxOf_lt_length_of_mem heW3; have h4b := List.idxOf_lt_length_of_mem heS10
  have h5a := List.idxOf_lt_length_of_mem hsW3; have h5b := List.idxOf_lt_length_of_mem hsS21
  have h6a := List.idxOf_lt_length_of_mem heW2; have h6b := List.idxOf_lt_length_of_mem heS21
  have h7a := List.idxOf_lt_length_of_mem hsW2; have h7b := List.idxOf_lt_length_of_mem hsS20
  wr_set b0v := max ((Xb 0).idxOf (lhEnd W1)) ((Xb 0).idxOf (lhEnd (S2 0)))
  wr_set b1v := min ((Xb 1).idxOf (lhStart W1)) ((Xb 1).idxOf (lhStart (S1 1)))
  wr_set b2v := max ((Yb 1).idxOf (lhEnd W4)) ((Yb 1).idxOf (lhEnd (S1 1)))
  wr_set b3v := min ((Xb 0).idxOf (lhStart W4)) ((Xb 0).idxOf (lhStart (S1 0)))
  wr_set b4v := max ((Yb 0).idxOf (lhEnd W3)) ((Yb 0).idxOf (lhEnd (S1 0)))
  wr_set b5v := min ((Yb 1).idxOf (lhStart W3)) ((Yb 1).idxOf (lhStart (S2 1)))
  wr_set b6v := max ((Xb 1).idxOf (lhEnd W2)) ((Xb 1).idxOf (lhEnd (S2 1)))
  wr_set b7v := min ((Yb 0).idxOf (lhStart W2)) ((Yb 0).idxOf (lhStart (S2 0)))
  have hb0 : b0v < (Xb 0).length := max_lt h0a h0b
  have hb1 : b1v < (Xb 1).length := lt_of_le_of_lt (Nat.min_le_left _ _) h1a
  have hb2 : b2v < (Yb 1).length := max_lt h2a h2b
  have hb3 : b3v < (Xb 0).length := lt_of_le_of_lt (Nat.min_le_left _ _) h3a
  have hb4 : b4v < (Yb 0).length := max_lt h4a h4b
  have hb5 : b5v < (Yb 1).length := lt_of_le_of_lt (Nat.min_le_left _ _) h5a
  have hb6 : b6v < (Xb 1).length := max_lt h6a h6b
  have hb7 : b7v < (Yb 0).length := lt_of_le_of_lt (Nat.min_le_left _ _) h7a
  wr_set r0 := (lcSlice (Xb 0) (b0v + 1) ((Xb 0).length - 1)).reverse
  wr_set r1 := lcSlice (Xb 1) 1 b1v
  wr_set r2 := (lcSlice (Yb 1) (b2v + 1) ((Yb 1).length - 1)).reverse
  wr_set r3 := lcSlice (Xb 0) 1 b3v
  wr_set r4 := (lcSlice (Yb 0) (b4v + 1) ((Yb 0).length - 1)).reverse
  wr_set r5 := lcSlice (Yb 1) 1 b5v
  wr_set r6 := (lcSlice (Xb 1) (b6v + 1) ((Xb 1).length - 1)).reverse
  wr_set r7 := lcSlice (Yb 0) 1 b7v
  have hr0L : r0.length = ((Xb 0).length - 1) - (b0v + 1) := by
    simp only [r0, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr1L : r1.length = b1v - 1 := by
    simp only [r1]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr2L : r2.length = ((Yb 1).length - 1) - (b2v + 1) := by
    simp only [r2, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr3L : r3.length = b3v - 1 := by
    simp only [r3]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr4L : r4.length = ((Yb 0).length - 1) - (b4v + 1) := by
    simp only [r4, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr5L : r5.length = b5v - 1 := by
    simp only [r5]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr6L : r6.length = ((Xb 1).length - 1) - (b6v + 1) := by
    simp only [r6, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr7L : r7.length = b7v - 1 := by
    simp only [r7]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hRL : [r0, r1, r2, r3, r4, r5, r6, r7].flatten.length =
      r0.length + r1.length + r2.length + r3.length +
      r4.length + r5.length + r6.length + r7.length := by simp; wr_omega
  sep_step; subst b0; sep_step; subst b1; sep_step; subst b2; sep_step; subst b3
  sep_step; subst b4; sep_step; subst b5; sep_step; subst b6; sep_step; subst b7
  sep_apply (show Assn.free pOff8 8 = Assn.list pOff8 (List.replicate 8 0) from rfl)
  -- r0
  sep_step from (⟨Xb 0, b0v + 1, (Xb 0).length - 1,
    pref ++ List.replicate (capFlat - pref.length) 0, pref.length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [glue_list_patch_prefix pref r0 pref.length _ _ rfl hr0L]
  sep_step; sep_step
  have hp0' : pos = (pref ++ r0).length := by simp [hpos, hd, hr0L]
  subst hp0'
  -- r1
  sep_step from (⟨Xb 1, 1, b1v,
    (pref ++ r0) ++ List.replicate (capFlat - pref.length - r0.length) 0,
    (pref ++ r0).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0) r1 (pref ++ r0).length _ _ rfl hr1L]
  sep_step; sep_step
  have hp1' : pos = (pref ++ r0 ++ r1).length := by simp [hpos_1, hr1L]; wr_omega
  subst hp1'
  -- r2
  sep_step from (⟨Yb 1, b2v + 1, (Yb 1).length - 1,
    (pref ++ r0 ++ r1) ++ List.replicate (capFlat - pref.length - r0.length - r1.length) 0,
    (pref ++ r0 ++ r1).length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0 ++ r1) r2 (pref ++ r0 ++ r1).length _ _ rfl hr2L]
  sep_step; sep_step
  have hp2' : pos = (pref ++ r0 ++ r1 ++ r2).length := by simp [hpos_2, hr2L]; wr_omega
  subst hp2'
  -- r3
  sep_step from (⟨Xb 0, 1, b3v,
    (pref ++ r0 ++ r1 ++ r2) ++ List.replicate
      (capFlat - pref.length - r0.length - r1.length - r2.length) 0,
    (pref ++ r0 ++ r1 ++ r2).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0 ++ r1 ++ r2) r3
    (pref ++ r0 ++ r1 ++ r2).length _ _ rfl hr3L]
  sep_step; sep_step
  have hp3' : pos = (pref ++ r0 ++ r1 ++ r2 ++ r3).length := by simp [hpos_3, hr3L]; wr_omega
  subst hp3'
  -- r4
  sep_step from (⟨Yb 0, b4v + 1, (Yb 0).length - 1,
    (pref ++ r0 ++ r1 ++ r2 ++ r3) ++ List.replicate
      (capFlat - pref.length - r0.length - r1.length - r2.length - r3.length) 0,
    (pref ++ r0 ++ r1 ++ r2 ++ r3).length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0 ++ r1 ++ r2 ++ r3) r4
    (pref ++ r0 ++ r1 ++ r2 ++ r3).length _ _ rfl hr4L]
  sep_step; sep_step
  have hp4' : pos = (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4).length := by simp [hpos_4, hr4L]; wr_omega
  subst hp4'
  -- r5
  sep_step from (⟨Yb 1, 1, b5v,
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4) ++ List.replicate
      (capFlat - pref.length - r0.length - r1.length - r2.length - r3.length - r4.length) 0,
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4) r5
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4).length _ _ rfl hr5L, ← hr5L]
  sep_step; sep_step
  have hp5' : pos = (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5).length := by
    simp [hpos_5, hr5L]; wr_omega
  subst hp5'
  -- r6
  sep_step from (⟨Xb 1, b6v + 1, (Xb 1).length - 1,
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5) ++ List.replicate
      (capFlat - pref.length - r0.length - r1.length - r2.length - r3.length - r4.length -
        r5.length) 0,
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5).length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5) r6
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5).length _ _ rfl hr6L, ← hr6L]
  sep_step; sep_step
  have hp6' : pos = (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6).length := by
    simp [hpos_6, hr6L]; wr_omega
  subst hp6'
  -- r7
  sep_step from (⟨Yb 0, 1, b7v,
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6) ++ List.replicate
      (capFlat - pref.length - r0.length - r1.length - r2.length - r3.length - r4.length -
        r5.length - r6.length) 0,
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6).length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [glue_list_patch_prefix (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6) r7
    (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6).length _ _ rfl hr7L]
  sep_step; sep_step
  have hp7' : pos = pref.length + [r0, r1, r2, r3, r4, r5, r6, r7].flatten.length := by
    simp [hpos_7, hr7L]; wr_omega
  subst hp7'
  rw [list_set8_eq]
  have hflatEq : pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 =
      pref ++ [r0, r1, r2, r3, r4, r5, r6, r7].flatten := by simp [List.append_assoc]
  have hremEq : capFlat - pref.length - r0.length - r1.length - r2.length - r3.length -
      r4.length - r5.length - r6.length - r7.length =
      capFlat - (pref.length + [r0, r1, r2, r3, r4, r5, r6, r7].flatten.length) := by wr_omega
  have hoffsEq : [(pref ++ r0).length, (pref ++ r0 ++ r1).length, (pref ++ r0 ++ r1 ++ r2).length,
      (pref ++ r0 ++ r1 ++ r2 ++ r3).length, (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4).length,
      (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5).length,
      (pref ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6).length,
      pref.length + [r0, r1, r2, r3, r4, r5, r6, r7].flatten.length] =
      lhEdgeOffsAfter pref.length [r0, r1, r2, r3, r4, r5, r6, r7] := by
    simp [lhEdgeOffsAfter, Nat.add_assoc]
  rw [← hr7L, hflatEq, hremEq, hoffsEq]
  dsimp only [lcCopySliceCost]
  sep_run

end MinorDecomp
