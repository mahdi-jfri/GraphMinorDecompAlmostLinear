/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Skel
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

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
  mem[pOff9 + 0] := 0
  pos := 0
  rev := 0
  for i in 0 .. 8 {
    pi := mem[pInPtrs + i]
    li := mem[pInLens + i]
    d := copySlice(pi, 0, li, pFlat, pos, rev)
    pos := pos + d
    mem[pOff9 + (i + 1)] := pos
    rev := 1 - rev
  }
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

private lemma list_set8_eq (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    ((((((((List.replicate 8 0).set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set
      5 a5).set 6 a6).set 7 a7 = [a0, a1, a2, a3, a4, a5, a6, a7] := rfl

private lemma lcSlice_full (l : List ℕ) : lcSlice l 0 l.length = l := by
  simp [lcSlice]

private lemma list_prod_extract (xs : List Assn) : ∀ (i : ℕ) (hi : i < xs.length),
    xs.prod = xs[i] * (xs.eraseIdx i).prod := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => simp [List.prod_cons]
    | succ k =>
      simp only [List.prod_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      rw [ih k (Nat.lt_of_succ_lt_succ hi)]
      ac_rfl

private lemma lhEdgeOffsAfter_length (b : ℕ) (es : List (List ℕ)) :
    (lhEdgeOffsAfter b es).length = es.length := by
  induction es generalizing b with
  | nil => rfl
  | cons _ _ ih => simp [lhEdgeOffsAfter, ih]

private lemma lhEdgeOffsAfter_take_succ (b : ℕ) (es : List (List ℕ)) (i : ℕ) (hi : i < es.length) :
    lhEdgeOffsAfter b (es.take (i + 1)) =
      lhEdgeOffsAfter b (es.take i) ++ [b + (es.take i).flatten.length + es[i].length] := by
  rw [List.take_succ_eq_append_getElem hi, lhEdgeOffsAfter_append]
  simp [lhEdgeOffsAfter]

private lemma lhOffs_set_step (es : List (List ℕ)) (i : ℕ) (hi : i < es.length) :
    ((0 :: lhEdgeOffsAfter 0 (es.take i)) ++ List.replicate (es.length - i) 0).set (i + 1)
      ((es.take (i + 1)).flatten.length) =
    (0 :: lhEdgeOffsAfter 0 (es.take (i + 1))) ++ List.replicate (es.length - (i + 1)) 0 := by
  have hlen : (0 :: lhEdgeOffsAfter 0 (es.take i)).length = i + 1 := by
    simp [lhEdgeOffsAfter_length, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hrep : es.length - i = (es.length - (i + 1)) + 1 := by wr_omega
  rw [hrep, List.replicate_succ, List.set_append, ite_eq_right (by wr_omega), hlen, Nat.sub_self,
    List.set_cons_zero, lhEdgeOffsAfter_take_succ 0 es i hi,
    List.take_succ_eq_append_getElem hi]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, Nat.zero_add, List.cons_append, List.append_assoc, List.nil_append]

private lemma glue_list_patch_prefix_acc (acc r : List ℕ) (len cap : ℕ)
    (hlen : r.length = len) :
    (acc ++ List.replicate (cap - acc.length) 0).take acc.length ++ r ++
      (acc ++ List.replicate (cap - acc.length) 0).drop (acc.length + len) =
    (acc ++ r) ++ List.replicate (cap - (acc ++ r).length) 0 := by
  rw [glue_list_patch_prefix acc r acc.length len _ rfl hlen]
  simp [List.length_append, hlen, Nat.sub_sub]

set_option maxHeartbeats 1000000 in
public theorem lhRing8InnerEdges_meets {w : ℕ} {p : Program} {fn copySlice : ℕ}
    (hp : p.procs[fn]? = some (lhRing8InnerEdges copySlice))
    (hcs : Meets w p copySlice ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi)) :
    Meets w p fn ((lhRing8InnerEdgesSpec w).withCost fun inp _ => lhRing8InnerEdgesCost inp.x) := by
  sep_enter inp with hcap hpP hpL hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hpF hpO hw
  refine se_abstract_post fun Q' hQ => ?_
  rcases inp with ⟨x, p0, p1, p2, p3, p4, p5, p6, p7⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8InnerEdgesCost, lhRing8InnerEdgeList] at *
  wr_set srcs : List (ℕ × List ℕ) :=
    [(p0, inG1), (p1, (rc 1).inL), (p2, inG4), (p3, (rc 0).inL),
     (p4, inG3), (p5, (rc 1).inR), (p6, inG2), (p7, (rc 0).inR)]
  wr_set ptrs : List ℕ := [p0, p1, p2, p3, p4, p5, p6, p7]
  wr_set lens : List ℕ :=
    [inG1.length, (rc 1).inL.length, inG4.length, (rc 0).inL.length,
     inG3.length, (rc 1).inR.length, inG2.length, (rc 0).inR.length]
  wr_set elems : List (List ℕ) :=
    [inG1, (rc 1).inL.reverse, inG4, (rc 0).inL.reverse,
     inG3, (rc 1).inR.reverse, inG2, (rc 0).inR.reverse]
  wr_set srcAtoms : List Assn := srcs.map fun s => Assn.list s.1 s.2
  have hSrcLen : srcAtoms.length = 8 := rfl
  have hElemLen : elems.length = 8 := rfl
  have hSrcProd : Assn.list p0 inG1 * Assn.list p1 (rc 1).inL *
      Assn.list p2 inG4 * Assn.list p3 (rc 0).inL *
      Assn.list p4 inG3 * Assn.list p5 (rc 1).inR *
      Assn.list p6 inG2 * Assn.list p7 (rc 0).inR = srcAtoms.prod := by
    simp only [srcAtoms, srcs, List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hPtrGet : ∀ i (hi : i < 8), ptrs[i] = (srcs[i]).1 := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | wr_omega
  have hLenGet : ∀ i (hi : i < 8), lens[i] = (srcs[i]).2.length := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | wr_omega
  have hElemGet : ∀ i (hi : i < 8),
      elems[i] = if i % 2 = 0 then (srcs[i]).2 else (srcs[i]).2.reverse := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | wr_omega
  have hSrcFit : ∀ i (hi : i < 8), (srcs[i]).1 + (srcs[i]).2.length < 2 ^ w := fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (dsimp only [srcs]; assumption) | wr_omega
  clear hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
  obtain ⟨S, hS⟩ : ∃ S : Assn, S = srcAtoms.prod := ⟨srcAtoms.prod, rfl⟩
  sep_apply (hSrcProd.trans hS.symm)
  sep_apply (show Assn.free pFlat capFlat = Assn.list pFlat (List.replicate capFlat 0) from rfl)
  sep_apply (show Assn.free pOff9 9 = Assn.list pOff9 (List.replicate 9 0) from rfl)
  sep_step; sep_step; sep_step
  have hOffInit : (List.replicate 9 0).set 0 0 =
      (0 :: lhEdgeOffsAfter 0 (elems.take 0)) ++ List.replicate (8 - 0) 0 := rfl
  rw [hOffInit]
  sep_for (fun i (st0 : ℕ × ℕ × ℕ) =>
    let pref := (elems.take i).flatten
    ⟨[pInPtrs, pInLens, pFlat, pOff9, pref.length, i % 2, i, st0.1, st0.2.1, st0.2.2],
     i ≤ 8, 60 * (elems.drop i).flatten.length + 97 * (8 - i) + 20,
     [Assn.list pInPtrs ptrs, Assn.list pInLens lens, S,
      Assn.list pFlat (pref ++ List.replicate (capFlat - pref.length) 0),
      Assn.list pOff9 ((0 :: lhEdgeOffsAfter 0 (elems.take i)) ++ List.replicate (8 - i) 0)]⟩)
    with ⟨pi0, li0, d0⟩
  · have hi8 : i < 8 := by wr_omega
    have htake_le : (elems.take i).flatten.length + (elems[i]'hi8).length ≤ elems.flatten.length := by
      have h1 : (elems.take (i + 1)).flatten.length ≤ elems.flatten.length := by
        have hsp := congrArg (fun l => l.flatten.length) (List.take_append_drop (i + 1) elems)
        simp only [List.flatten_append, List.length_append] at hsp; wr_omega
      rw [List.take_succ_eq_append_getElem hi8] at h1
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append] at h1
      exact h1
    have hdrop_split : (elems.drop i).flatten.length =
        (elems[i]'hi8).length + (elems.drop (i + 1)).flatten.length := by
      rw [List.drop_eq_getElem_cons hi8, List.flatten_cons, List.length_append]
    have hlen_eq : (elems[i]'hi8).length = (srcs[i]'hi8).2.length := by
      rw [hElemGet i hi8]; split_ifs <;> simp
    have hfit_i := hSrcFit i hi8
    sep_step
    sep_step
    rw [hPtrGet i hi8, hLenGet i hi8]
    have hSsplit : S = [Assn.list (srcs[i]'hi8).1 (srcs[i]'hi8).2, (srcAtoms.eraseIdx i).prod].prod := by
      rw [hS, list_prod_extract srcAtoms i hi8]
      simp [srcAtoms]
    refine se_unpack_idx 2 rfl hSsplit ?_
    dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
    sep_step from (⟨(srcs[i]'hi8).2, 0, (srcs[i]'hi8).2.length,
      (elems.take i).flatten ++ List.replicate (capFlat - (elems.take i).flatten.length) 0,
      (elems.take i).flatten.length, i % 2⟩ : LcCopySliceInput)
    have hSjoin : Assn.list (srcs[i]'hi8).1 (srcs[i]'hi8).2 * (srcAtoms.eraseIdx i).prod = S := by
      rw [hSsplit]; simp
    sep_apply hSjoin
    have hSliceEq : (if i % 2 = 0 then lcSlice (srcs[i]'hi8).2 0 (srcs[i]'hi8).2.length
        else (lcSlice (srcs[i]'hi8).2 0 (srcs[i]'hi8).2.length).reverse) = elems[i]'hi8 := by
      rw [lcSlice_full, hElemGet i hi8]
    rw [Nat.sub_zero, hSliceEq,
      glue_list_patch_prefix_acc (elems.take i).flatten (elems[i]'hi8) _ capFlat hlen_eq]
    have hTakeSucc : (elems.take i).flatten ++ elems[i]'hi8 = (elems.take (i + 1)).flatten := by
      rw [List.take_succ_eq_append_getElem (show i < elems.length from hi8),
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hTakeSucc]
    have hdEq : d = (elems[i]'hi8).length := by rw [hd, Nat.sub_zero, hlen_eq]
    subst hdEq; clear hd
    sep_step
    have hposEq : pos = (elems.take (i + 1)).flatten.length := by
      rw [hpos, ← hTakeSucc, List.length_append]
    subst hposEq; clear hpos
    have hOffLen : (0 :: (lhEdgeOffsAfter 0 (elems.take i) ++ List.replicate (8 - i) 0)).length = 9 := by
      simp [lhEdgeOffsAfter_length, hElemLen]; wr_omega
    sep_step
    have hstep := lhOffs_set_step elems i hi8
    rw [hElemLen] at hstep
    rw [← List.cons_append, hstep, List.cons_append]
    sep_step
    dsimp only [lcCopySliceCost]
    rw [Nat.sub_zero, hdrop_split, hlen_eq]
    wr_omega
  · have hTakeAll : elems.take 8 = elems := List.take_of_length_le (by rw [hElemLen])
    rw [hTakeAll]
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    have hSall : S = [Assn.list p0 inG1, Assn.list p1 (rc 1).inL, Assn.list p2 inG4,
        Assn.list p3 (rc 0).inL, Assn.list p4 inG3, Assn.list p5 (rc 1).inR,
        Assn.list p6 inG2, Assn.list p7 (rc 0).inR].prod := by
      rw [hS]; rfl
    refine se_unpack_idx 2 rfl hSall ?_
    dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
    rw [hQ]
    sep_run
  · simp only [List.drop_zero]; wr_omega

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

set_option maxHeartbeats 1000000 in
public theorem lhRing8RadialEdges_meets {w : ℕ} {p : Program} {fn copySlice : ℕ}
    (hp : p.procs[fn]? = some (lhRing8RadialEdges copySlice))
    (hcs : Meets w p copySlice ((lcCopySliceSpec w).withCost fun x _ => lcCopySliceCost x.lo x.hi)) :
    Meets w p fn ((lhRing8RadialEdgesSpec w).withCost fun inp _ => lhRing8RadialEdgesCost inp.x) := by
  sep_enter inp with hends hcap hpXb0 hpXb1 hpYb0 hpYb1 hpI24 hpF hpO hw
  refine se_abstract_post fun Q' hQ => ?_
  rcases inp with ⟨x, pref⟩
  rcases x with ⟨rc, Xb, Yb, inG1, inG2, inG3, inG4, W1, W2, W3, W4, S1, S2, capFlat⟩
  dsimp only [lhRing8RadialEdgesCost, lhRing8RadialEdgeList, lhRing8Idx24,
    HandleRing8Input.EndsInBanks] at *
  wr_set b0v := max ((Xb 0).idxOf (lhEnd W1)) ((Xb 0).idxOf (lhEnd (S2 0))) with hb0def
  wr_set b1v := min ((Xb 1).idxOf (lhStart W1)) ((Xb 1).idxOf (lhStart (S1 1))) with hb1def
  wr_set b2v := max ((Yb 1).idxOf (lhEnd W4)) ((Yb 1).idxOf (lhEnd (S1 1))) with hb2def
  wr_set b3v := min ((Xb 0).idxOf (lhStart W4)) ((Xb 0).idxOf (lhStart (S1 0))) with hb3def
  wr_set b4v := max ((Yb 0).idxOf (lhEnd W3)) ((Yb 0).idxOf (lhEnd (S1 0))) with hb4def
  wr_set b5v := min ((Yb 1).idxOf (lhStart W3)) ((Yb 1).idxOf (lhStart (S2 1))) with hb5def
  wr_set b6v := max ((Xb 1).idxOf (lhEnd W2)) ((Xb 1).idxOf (lhEnd (S2 1))) with hb6def
  wr_set b7v := min ((Yb 0).idxOf (lhStart W2)) ((Yb 0).idxOf (lhStart (S2 0))) with hb7def
  have he4 := hends.2.2.2.2; have he8 := he4.2.2.2.2; have he12 := he8.2.2.2.2
  have hb0 : b0v < (Xb 0).length :=
    max_lt (List.idxOf_lt_length_of_mem hends.1) (List.idxOf_lt_length_of_mem hends.2.1)
  have hb1 : b1v < (Xb 1).length :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (List.idxOf_lt_length_of_mem hends.2.2.1)
  have hb2 : b2v < (Yb 1).length :=
    max_lt (List.idxOf_lt_length_of_mem he4.1) (List.idxOf_lt_length_of_mem he4.2.1)
  have hb3 : b3v < (Xb 0).length :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (List.idxOf_lt_length_of_mem he4.2.2.1)
  have hb4 : b4v < (Yb 0).length :=
    max_lt (List.idxOf_lt_length_of_mem he8.1) (List.idxOf_lt_length_of_mem he8.2.1)
  have hb5 : b5v < (Yb 1).length :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (List.idxOf_lt_length_of_mem he8.2.2.1)
  have hb6 : b6v < (Xb 1).length :=
    max_lt (List.idxOf_lt_length_of_mem he12.1) (List.idxOf_lt_length_of_mem he12.2.1)
  have hb7 : b7v < (Yb 0).length :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (List.idxOf_lt_length_of_mem he12.2.2.1)
  clear he12 he8 he4 hends
  clear_value b0v b1v b2v b3v b4v b5v b6v b7v
  wr_set r0 := (lcSlice (Xb 0) (b0v + 1) ((Xb 0).length - 1)).reverse with hr0def
  wr_set r1 := lcSlice (Xb 1) 1 b1v with hr1def
  wr_set r2 := (lcSlice (Yb 1) (b2v + 1) ((Yb 1).length - 1)).reverse with hr2def
  wr_set r3 := lcSlice (Xb 0) 1 b3v with hr3def
  wr_set r4 := (lcSlice (Yb 0) (b4v + 1) ((Yb 0).length - 1)).reverse with hr4def
  wr_set r5 := lcSlice (Yb 1) 1 b5v with hr5def
  wr_set r6 := (lcSlice (Xb 1) (b6v + 1) ((Xb 1).length - 1)).reverse with hr6def
  wr_set r7 := lcSlice (Yb 0) 1 b7v with hr7def
  have hr0L : r0.length = ((Xb 0).length - 1) - (b0v + 1) := by
    rw [hr0def, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr1L : r1.length = b1v - 1 := by
    rw [hr1def]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr2L : r2.length = ((Yb 1).length - 1) - (b2v + 1) := by
    rw [hr2def, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr3L : r3.length = b3v - 1 := by
    rw [hr3def]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr4L : r4.length = ((Yb 0).length - 1) - (b4v + 1) := by
    rw [hr4def, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr5L : r5.length = b5v - 1 := by
    rw [hr5def]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr6L : r6.length = ((Xb 1).length - 1) - (b6v + 1) := by
    rw [hr6def, List.length_reverse]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hr7L : r7.length = b7v - 1 := by
    rw [hr7def]; exact lcSlice_length (by wr_omega) (by wr_omega)
  have hRL : [r0, r1, r2, r3, r4, r5, r6, r7].flatten.length =
      r0.length + r1.length + r2.length + r3.length +
      r4.length + r5.length + r6.length + r7.length := by simp; wr_omega
  wr_set a1 := pref ++ r0 with ha1def
  wr_set a2 := a1 ++ r1 with ha2def
  wr_set a3 := a2 ++ r2 with ha3def
  wr_set a4 := a3 ++ r3 with ha4def
  wr_set a5 := a4 ++ r4 with ha5def
  wr_set a6 := a5 ++ r5 with ha6def
  wr_set a7 := a6 ++ r6 with ha7def
  wr_set a8 := a7 ++ r7 with ha8def
  have ha1 : a1.length = pref.length + r0.length := List.length_append
  have ha2 : a2.length = a1.length + r1.length := List.length_append
  have ha3 : a3.length = a2.length + r2.length := List.length_append
  have ha4 : a4.length = a3.length + r3.length := List.length_append
  have ha5 : a5.length = a4.length + r4.length := List.length_append
  have ha6 : a6.length = a5.length + r5.length := List.length_append
  have ha7 : a7.length = a6.length + r6.length := List.length_append
  have ha8 : a8.length = a7.length + r7.length := List.length_append
  have hflatEq : a8 = pref ++ [r0, r1, r2, r3, r4, r5, r6, r7].flatten := by
    simp [a8, a7, a6, a5, a4, a3, a2, a1, List.append_assoc]
  have ha8Len : a8.length = pref.length + [r0, r1, r2, r3, r4, r5, r6, r7].flatten.length := by
    wr_omega
  have hoffsEq : [a1.length, a2.length, a3.length, a4.length, a5.length, a6.length, a7.length,
      a8.length] = lhEdgeOffsAfter pref.length [r0, r1, r2, r3, r4, r5, r6, r7] := by
    simp [lhEdgeOffsAfter, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, Nat.add_assoc]
  clear_value a1 a2 a3 a4 a5 a6 a7 a8 r0 r1 r2 r3 r4 r5 r6 r7
  dsimp only [Spec.withCost, lhRing8RadialEdgesSpec, lhRing8RadialEdgeList, lhRing8Idx24] at hQ
  rw [← hb0def, ← hb1def, ← hb2def, ← hb3def, ← hb4def, ← hb5def, ← hb6def, ← hb7def] at hQ
  rw [← hr0def, ← hr1def, ← hr2def, ← hr3def, ← hr4def, ← hr5def, ← hr6def, ← hr7def] at hQ
  clear hb0def hb1def hb2def hb3def hb4def hb5def hb6def hb7def
  refine se_hide_mask [false, false, false, false, true, false, false] fun H0 hH0 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH0 ⊢
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb0_1 hb1_1 hb2_1 hb3_1 hb4_1 hb5_1 hb6_1 hb7_1
  subst b0 b1 b2 b3 b4 b5 b6 b7
  refine se_unpack_idx 1 rfl hH0 ?_; clear hH0
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  refine se_hide_mask [false, true, true, true, true, true, true] fun Hdead hHdead => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hHdead ⊢
  sep_apply (show Assn.free pOff8 8 = Assn.list pOff8 (List.replicate 8 0) from rfl)
  -- r0
  sep_step from (⟨Xb 0, b0v + 1, (Xb 0).length - 1,
    pref ++ List.replicate (capFlat - pref.length) 0, pref.length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [← hr0def, glue_list_patch_prefix_acc pref r0 _ capFlat hr0L, ← ha1def]
  sep_step; sep_step
  subst hd; have hp0' : pos = a1.length := by rw [hpos, ← hr0L, ha1]
  subst hp0'; clear hpos
  -- r1
  sep_step from (⟨Xb 1, 1, b1v,
    a1 ++ List.replicate (capFlat - a1.length) 0, a1.length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [← hr1def, glue_list_patch_prefix_acc a1 r1 _ capFlat hr1L, ← ha2def]
  sep_step; sep_step
  have hp1' : pos = a2.length := by rw [hpos, ← hr1L, ha2]
  subst hp1'; clear hpos
  -- r2
  sep_step from (⟨Yb 1, b2v + 1, (Yb 1).length - 1,
    a2 ++ List.replicate (capFlat - a2.length) 0, a2.length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [← hr2def, glue_list_patch_prefix_acc a2 r2 _ capFlat hr2L, ← ha3def]
  sep_step; sep_step
  subst hd; have hp2' : pos = a3.length := by rw [hpos, ← hr2L, ha3]
  subst hp2'; clear hpos
  -- r3
  sep_step from (⟨Xb 0, 1, b3v,
    a3 ++ List.replicate (capFlat - a3.length) 0, a3.length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [← hr3def, glue_list_patch_prefix_acc a3 r3 _ capFlat hr3L, ← ha4def]
  sep_step; sep_step
  have hp3' : pos = a4.length := by rw [hpos, ← hr3L, ha4]
  subst hp3'; clear hpos
  -- r4
  sep_step from (⟨Yb 0, b4v + 1, (Yb 0).length - 1,
    a4 ++ List.replicate (capFlat - a4.length) 0, a4.length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [← hr4def, glue_list_patch_prefix_acc a4 r4 _ capFlat hr4L, ← ha5def]
  sep_step; sep_step
  subst hd; have hp4' : pos = a5.length := by rw [hpos, ← hr4L, ha5]
  subst hp4'; clear hpos
  -- r5
  sep_step from (⟨Yb 1, 1, b5v,
    a5 ++ List.replicate (capFlat - a5.length) 0, a5.length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [← hr5def, glue_list_patch_prefix_acc a5 r5 _ capFlat hr5L, ← ha6def]
  sep_step; sep_step
  have hp5' : pos = a6.length := by rw [hpos, ← hr5L, ha6]
  subst hp5'; clear hpos
  -- r6
  sep_step from (⟨Xb 1, b6v + 1, (Xb 1).length - 1,
    a6 ++ List.replicate (capFlat - a6.length) 0, a6.length, 1⟩ : LcCopySliceInput)
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [← hr6def, glue_list_patch_prefix_acc a6 r6 _ capFlat hr6L, ← ha7def]
  sep_step; sep_step
  subst hd; have hp6' : pos = a7.length := by rw [hpos, ← hr6L, ha7]
  subst hp6'; clear hpos
  -- r7
  sep_step from (⟨Yb 0, 1, b7v,
    a7 ++ List.replicate (capFlat - a7.length) 0, a7.length, 0⟩ : LcCopySliceInput)
  simp only [↓reduceIte]
  rw [← hr7def, glue_list_patch_prefix_acc a7 r7 _ capFlat hr7L, ← ha8def]
  sep_step; sep_step
  have hp7' : pos = a8.length := by rw [hpos, ← hr7L, ha8]
  subst hp7'; clear hpos
  rw [list_set8_eq, hoffsEq, ha8Len, hflatEq]
  refine se_unpack_idx 1 rfl hHdead ?_; clear hHdead
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  dsimp only [lcCopySliceCost]
  rw [hQ]
  sep_run

end MinorDecomp
