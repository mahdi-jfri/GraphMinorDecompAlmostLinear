module

public import MinorDecomp.Society.DiskGroupValid
public import MinorDecomp.TreeDecomp.CountSort
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (A vortex-free disk test) — Word-RAM subroutines, part 4

This file implements and verifies the record emitters, radix-sort wrappers, run-end finders, and
pass-1 expansion-dart extractors matching `MinorDecomp/Society/DiskGroupMath.lean`:

1. Record emitters: `emitComp3Recs`, `emitDart2Recs`, `emitComp2Recs`, `emitEdge2Recs`,
   `emitComp0Recs`, `emitComp1Recs`, `emitLoop1Recs`.
2. Radix-sort wrappers calling `countSortRec` (`countSortMod`): `sortRecs3` (3 passes on fields
   `2, 1, 0`) and `sortRecs2` (2 passes on fields `1, 0`).
3. Run-end finders: `findRunEnd3`, `findRunEnd2`, `findRunEnd10` (exact word-RAM models of
   `runEnd3`, `runEnd2`, `runEnd10`).
4. Pass-1 expansion-dart extractors: `extractC2Darts`, `appendBufDarts`, `extractC10Loops`,
   building `ds = diskParDarts P_0 nB plan` and `ls = diskLoopDarts P_0 plan` directly in memory.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

private lemma free_split_add2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_split_2 (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  change Assn.list a [0, 0] = _; simp [Assn.list_cons, Assn.list_nil]

private lemma free_split_3 (a : ℕ) :
    Assn.free a 3 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) := by
  change Assn.list a [0, 0, 0] = _
  simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl

private lemma list_of_2 (a x y : ℕ) : (a ↦ x) * (a + 1 ↦ y) = Assn.list a [x, y] := by
  simp [Assn.list_cons, Assn.list_nil]

private lemma list_of_3 (a x y z : ℕ) :
    (a ↦ x) * (a + 1 ↦ y) * (a + 2 ↦ z) = Assn.list a [x, y, z] := by
  simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl

private lemma ite_pos'' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg'' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma getElem_congr_idx {α : Type*} {xs : List α} {i j : ℕ}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by subst h; rfl

private lemma edgeCells_get_fst {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j]'(by rw [length_edgeCells]; wr_omega) = (es.getD j (0, 0)).1 := by
  rw [List.getD_eq_getElem _ _ hj]
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.succ_add, Nat.add_succ, List.getElem_cons_succ]
      exact ih hk

private lemma edgeCells_get_snd {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j + 1]'(by rw [length_edgeCells]; wr_omega) = (es.getD j (0, 0)).2 := by
  rw [List.getD_eq_getElem _ _ hj]
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.succ_add, Nat.add_succ, List.getElem_cons_succ]
      exact ih hk

/-! ## Section 1: Record emitters for families 3, 2, and 1/0 -/

/-- Emit width-4 component records `comp3RecsPrefix N embR numC` into `dst`, returning their count. -/
wram_def emitComp3Recs (sortP : ℕ) (no, nl, numC, embR, dst) {
  cnt := 0
  for c in 0 .. numC {
    s0 := mem[no + c]
    s1 := mem[no + c + 1]
    deg := s1 - s0
    if deg == 3 {
      a := mem[nl + s0]; a := mem[embR + a]
      b := mem[nl + s0 + 1]; b := mem[embR + b]
      d := mem[nl + s0 + 2]; d := mem[embR + d]
      off := cnt + cnt + cnt + cnt
      x := sortP(a, b, d, c + c + 1, dst + off)
      cnt := cnt + 1
      a := 0; b := 0; d := 0; off := 0; x := 0
    } else { skip }
    s0 := 0; s1 := 0; deg := 0
  }
  return cnt
}

def emitComp3RecsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (numC, N, embR) args => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [no, nl, numC, er, dst] ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length) ∧
      dst + 4 * numC + 4 < 2 ^ w ∧ 2 * numC + 2 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.adj no nl numC N * Assn.list er embR * Assn.free dst (4 * numC)
  post := fun (numC, N, embR) args v => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    let recs := comp3RecsPrefix N embR numC
    ⌜args = [no, nl, numC, er, dst] ∧ v = recs.length ∧ recs.length ≤ numC⌝ *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.list dst recs.flatten * Assn.free (dst + 4 * recs.length) (4 * numC - 4 * recs.length)

theorem emitComp3Recs_meets {w : ℕ} {p : Program} {f sortP : ℕ}
    (hproc : p.procs[f]? = some (emitComp3Recs sortP))
    (hsort : Meets w p sortP ((emitSortedTriSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((emitComp3RecsSpec w).withCost fun x _ => 210 * x.1 + 40) := by
  sep_enter ⟨numC, N, embR⟩ with hN hdst h2n hw3
  sep_apply (adj_eq no nl numC N).symm
  sep_apply (show Assn.free dst (4 * numC) =
      Assn.list dst (comp3RecsPrefix N embR 0).flatten *
      Assn.free (dst + 4 * (comp3RecsPrefix N embR 0).length)
        (4 * numC - 4 * (comp3RecsPrefix N embR 0).length) by
    simp [comp3RecsPrefix])
  have hlo := length_offsets numC N
  have hlt := length_targets numC N
  sep_step -- cnt := 0
  sep_for fun c =>
    ⟨[no, nl, numC, er, dst, (comp3RecsPrefix N embR c).length, c, 0, 0, 0, 0, 0, 0, 0, 0],
      c ≤ numC, 190 * (numC - c) + 20,
      [Assn.list no (offsets numC N), Assn.list nl (targets numC N), Assn.list er embR,
       Assn.list dst (comp3RecsPrefix N embR c).flatten,
       Assn.free (dst + 4 * (comp3RecsPrefix N embR c).length)
         (4 * numC - 4 * (comp3RecsPrefix N embR c).length)]⟩
  · have hle_c := length_comp3RecsPrefix_le N embR c
    have hU := uniform_comp3RecsPrefix N embR c
    have hfl : (comp3RecsPrefix N embR c).flatten.length = 4 * (comp3RecsPrefix N embR c).length := by
      have := hU.length_flatten; wr_omega
    have hO0 : (offsets numC N)[c]'(by wr_omega) = start N c := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets numC N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hmono := start_mono N (show c + 1 ≤ numC by wr_omega)
    have hsucc := start_succ N c
    have hstep : comp3RecsPrefix N embR (c + 1) =
        comp3RecsPrefix N embR c ++
          (if (N c).length = 3 then
            [sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
                   (embR.getD ((N c).getD 2 0) 0) ++ [2 * c + 1]]
           else []) := by
      simp [comp3RecsPrefix, List.range_succ]
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_step; rw [Nat.add_sub_cancel_left] at hdeg; subst hdeg
    sep_step -- if deg == 3
    · have hget0 : (targets numC N)[start N c]'(by wr_omega) = (N c).getD 0 0 := by
        rw [← List.getD_eq_getElem _ 0, show start N c = start N c + 0 by wr_omega, targets_getD hhi (by wr_omega)]
      have hget1 : (targets numC N)[start N c + 1]'(by wr_omega) = (N c).getD 1 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hhi (by wr_omega)]
      have hget2 : (targets numC N)[start N c + 2]'(by wr_omega) = (N c).getD 2 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hhi (by wr_omega)]
      have hm0 : (N c).getD 0 0 < embR.length :=
        hN c hhi _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      have hm1 : (N c).getD 1 0 < embR.length :=
        hN c hhi _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      have hm2 : (N c).getD 2 0 < embR.length :=
        hN c hhi _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      sep_step; sep_step; rw [hget0] at ha; subst ha
      sep_step; sep_step; rw [← List.getD_eq_getElem embR 0 hm0] at ha; subst ha
      sep_step; sep_step; rw [hget1] at hb; subst hb
      sep_step; sep_step; rw [← List.getD_eq_getElem embR 0 hm1] at hb; subst hb
      sep_step; sep_step; rw [hget2] at hd; subst hd
      sep_step; sep_step; rw [← List.getD_eq_getElem embR 0 hm2] at hd; subst hd
      sep_step; sep_step -- off
      have hsplit4 :
          Assn.free (dst + 4 * (comp3RecsPrefix N embR c).length)
            (4 * numC - 4 * (comp3RecsPrefix N embR c).length) =
          Assn.free (dst + 4 * (comp3RecsPrefix N embR c).length) 4 *
          Assn.free (dst + 4 * ((comp3RecsPrefix N embR c).length + 1))
            (4 * numC - 4 * ((comp3RecsPrefix N embR c).length + 1)) := by
        have h1 := free_split_add2 (dst + 4 * (comp3RecsPrefix N embR c).length) 4
          (4 * numC - 4 * ((comp3RecsPrefix N embR c).length + 1))
        rw [show 4 * numC - 4 * (comp3RecsPrefix N embR c).length =
          4 + (4 * numC - 4 * ((comp3RecsPrefix N embR c).length + 1)) by wr_omega,
          h1, show dst + 4 * (comp3RecsPrefix N embR c).length + 4 =
            dst + 4 * ((comp3RecsPrefix N embR c).length + 1) by wr_omega]
      sep_apply hsplit4
      sep_step
      sep_step from (embR.getD ((N c).getD 0 0) 0, embR.getD ((N c).getD 1 0) 0,
        embR.getD ((N c).getD 2 0) 0, c + c + 1) -- sortP
      have hcat :
          Assn.list dst (comp3RecsPrefix N embR c).flatten *
          Assn.list (dst + 4 * (comp3RecsPrefix N embR c).length)
            (sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
                   (embR.getD ((N c).getD 2 0) 0) ++ [c + c + 1]) =
          Assn.list dst (comp3RecsPrefix N embR (c + 1)).flatten := by
        rw [← hfl, ← Assn.list_append]; congr 1
        rw [hstep, ite_pos'' hcond, List.flatten_append, List.flatten_singleton,
          show c + c + 1 = 2 * c + 1 by wr_omega]
      have hlen_s : (comp3RecsPrefix N embR (c + 1)).length = (comp3RecsPrefix N embR c).length + 1 := by
        rw [hstep, ite_pos'' hcond, List.length_append, List.length_singleton]
      sep_apply hcat
      rw [hlen_s]
      sep_run
    · rw [hstep, ite_neg'' hcond, List.append_nil]
      sep_run
  · have hle := length_comp3RecsPrefix_le N embR numC
    sep_apply adj_eq no nl numC N
    sep_step

/-- Emit width-3 dart records `dart2RecsPrefix P_0 (2 * P_0.m)` into `dst`, returning their count. -/
wram_def emitDart2Recs (p0Orig, m0, dst) {
  cnt := 0
  m2 := m0 + m0
  for d in 0 .. m2 {
    u := mem[p0Orig + d]
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    v := mem[p0Orig + tw]
    if u < v {
      off := cnt + cnt + cnt
      mem[dst + off] := u
      mem[dst + off + 1] := v
      mem[dst + off + 2] := d + d + d
      cnt := cnt + 1
      off := 0
    } else { skip }
    u := 0; tw := 0; v := 0
  }
  return cnt
}

def emitDart2RecsSpec (w : ℕ) : Spec PosRot where
  pre := fun P_0 args => ⨆ (p0Orig : ℕ) (dst : ℕ),
    ⌜args = [p0Orig, P_0.m, dst] ∧ P_0.IsValid ∧
      p0Orig + 2 * P_0.m < 2 ^ w ∧ dst + 6 * P_0.m + 3 < 2 ^ w ∧ 6 * P_0.m + 3 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Orig (posRotOrigList P_0) * Assn.free dst (6 * P_0.m)
  post := fun P_0 args v => ⨆ (p0Orig : ℕ) (dst : ℕ),
    let recs := dart2RecsPrefix P_0 (2 * P_0.m)
    ⌜args = [p0Orig, P_0.m, dst] ∧ v = recs.length ∧ recs.length ≤ 2 * P_0.m⌝ *
    Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list dst recs.flatten * Assn.free (dst + 3 * recs.length) (6 * P_0.m - 3 * recs.length)

theorem emitDart2Recs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitDart2Recs) :
    Meets w p f ((emitDart2RecsSpec w).withCost fun P_0 _ => 240 * P_0.m + 40) := by
  sep_enter P_0 with hP0 hpO hdst h6m hw2
  have hlog : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  sep_apply (show Assn.free dst (6 * P_0.m) =
      Assn.list dst (dart2RecsPrefix P_0 0).flatten *
      Assn.free (dst + 3 * (dart2RecsPrefix P_0 0).length)
        (6 * P_0.m - 3 * (dart2RecsPrefix P_0 0).length) by
    simp [dart2RecsPrefix])
  sep_step; sep_step -- cnt, m2
  sep_for fun d =>
    ⟨[p0Orig, P_0.m, dst, (dart2RecsPrefix P_0 d).length, P_0.m + P_0.m, d, 0, 0, 0, 0],
      d ≤ 2 * P_0.m, 110 * (2 * P_0.m - d) + 20,
      [Assn.list p0Orig (posRotOrigList P_0),
       Assn.list dst (dart2RecsPrefix P_0 d).flatten,
       Assn.free (dst + 3 * (dart2RecsPrefix P_0 d).length)
         (6 * P_0.m - 3 * (dart2RecsPrefix P_0 d).length)]⟩
  · have hle_d := length_dart2RecsPrefix_le P_0 d
    have hU := uniform_dart2RecsPrefix P_0 d
    have hfl : (dart2RecsPrefix P_0 d).flatten.length = 3 * (dart2RecsPrefix P_0 d).length := by
      have := hU.length_flatten; wr_omega
    have hstep : dart2RecsPrefix P_0 (d + 1) =
        dart2RecsPrefix P_0 d ++ (if P_0.origin d < P_0.target d then [[P_0.origin d, P_0.target d, 3 * d]] else []) := by
      simp [dart2RecsPrefix, List.range_succ]
    have hd_lt : d < 2 * P_0.m := by wr_omega
    have htw_lt : twin d < 2 * P_0.m := twin_lt hd_lt
    have horig_d : (posRotOrigList P_0)[d]'(by wr_omega) = P_0.origin d := by simp [posRotOrigList]
    have horig_tw : (posRotOrigList P_0)[twin d]'(by wr_omega) = P_0.target d := by
      simp [posRotOrigList, PosRot.target]
    sep_step; rw [horig_d] at hu; subst hu
    sep_step -- if d % 2 == 0
    · have htw_eq : d + 1 = twin d := by unfold twin; rw [ite_pos'' hcond]
      sep_step
      sep_step; rw [getElem_congr_idx htw_eq _ (by wr_omega), horig_tw] at hv; subst hv
      sep_step -- if u < v
      · sep_step; sep_step -- off
        have hsp3 :
            Assn.free (dst + 3 * (dart2RecsPrefix P_0 d).length)
              (6 * P_0.m - 3 * (dart2RecsPrefix P_0 d).length) =
            (dst + 3 * (dart2RecsPrefix P_0 d).length ↦ 0) *
            (dst + 3 * (dart2RecsPrefix P_0 d).length + 1 ↦ 0) *
            (dst + 3 * (dart2RecsPrefix P_0 d).length + 2 ↦ 0) *
            Assn.free (dst + 3 * ((dart2RecsPrefix P_0 d).length + 1))
              (6 * P_0.m - 3 * ((dart2RecsPrefix P_0 d).length + 1)) := by
          have h1 := free_split_add2 (dst + 3 * (dart2RecsPrefix P_0 d).length) 3
            (6 * P_0.m - 3 * ((dart2RecsPrefix P_0 d).length + 1))
          rw [show 6 * P_0.m - 3 * (dart2RecsPrefix P_0 d).length =
            3 + (6 * P_0.m - 3 * ((dart2RecsPrefix P_0 d).length + 1)) by wr_omega,
            h1, free_split_3, show dst + 3 * (dart2RecsPrefix P_0 d).length + 3 =
              dst + 3 * ((dart2RecsPrefix P_0 d).length + 1) by wr_omega]
        sep_apply hsp3
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- writes
        sep_apply (list_of_3 (dst + 3 * (dart2RecsPrefix P_0 d).length)
          (P_0.origin d) (P_0.target d) (d + d + d))
        have hcat :
            Assn.list dst (dart2RecsPrefix P_0 d).flatten *
            Assn.list (dst + 3 * (dart2RecsPrefix P_0 d).length)
              [P_0.origin d, P_0.target d, d + d + d] =
            Assn.list dst (dart2RecsPrefix P_0 (d + 1)).flatten := by
          rw [← hfl, ← Assn.list_append]; congr 1
          rw [hstep, ite_pos'' hcond_1, List.flatten_append, List.flatten_singleton, show d + d + d = 3 * d by wr_omega]
        have hlen_s : (dart2RecsPrefix P_0 (d + 1)).length = (dart2RecsPrefix P_0 d).length + 1 := by
          rw [hstep, ite_pos'' hcond_1, List.length_append, List.length_singleton]
        sep_apply hcat; rw [hlen_s]; sep_run
      · rw [hstep, ite_neg'' (by wr_omega : ¬ P_0.origin d < P_0.target d), List.append_nil]; sep_run
    · have htw_eq : d - 1 = twin d := by unfold twin; rw [ite_neg'' hcond]
      sep_step
      sep_step; rw [getElem_congr_idx htw_eq _ (by wr_omega), horig_tw] at hv; subst hv
      sep_step -- if u < v
      · sep_step; sep_step -- off
        have hsp3 :
            Assn.free (dst + 3 * (dart2RecsPrefix P_0 d).length)
              (6 * P_0.m - 3 * (dart2RecsPrefix P_0 d).length) =
            (dst + 3 * (dart2RecsPrefix P_0 d).length ↦ 0) *
            (dst + 3 * (dart2RecsPrefix P_0 d).length + 1 ↦ 0) *
            (dst + 3 * (dart2RecsPrefix P_0 d).length + 2 ↦ 0) *
            Assn.free (dst + 3 * ((dart2RecsPrefix P_0 d).length + 1))
              (6 * P_0.m - 3 * ((dart2RecsPrefix P_0 d).length + 1)) := by
          have h1 := free_split_add2 (dst + 3 * (dart2RecsPrefix P_0 d).length) 3
            (6 * P_0.m - 3 * ((dart2RecsPrefix P_0 d).length + 1))
          rw [show 6 * P_0.m - 3 * (dart2RecsPrefix P_0 d).length =
            3 + (6 * P_0.m - 3 * ((dart2RecsPrefix P_0 d).length + 1)) by wr_omega,
            h1, free_split_3, show dst + 3 * (dart2RecsPrefix P_0 d).length + 3 =
              dst + 3 * ((dart2RecsPrefix P_0 d).length + 1) by wr_omega]
        sep_apply hsp3
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        sep_apply (list_of_3 (dst + 3 * (dart2RecsPrefix P_0 d).length)
          (P_0.origin d) (P_0.target d) (d + d + d))
        have hcat :
            Assn.list dst (dart2RecsPrefix P_0 d).flatten *
            Assn.list (dst + 3 * (dart2RecsPrefix P_0 d).length)
              [P_0.origin d, P_0.target d, d + d + d] =
            Assn.list dst (dart2RecsPrefix P_0 (d + 1)).flatten := by
          rw [← hfl, ← Assn.list_append]; congr 1
          rw [hstep, ite_pos'' hcond_1, List.flatten_append, List.flatten_singleton, show d + d + d = 3 * d by wr_omega]
        have hlen_s : (dart2RecsPrefix P_0 (d + 1)).length = (dart2RecsPrefix P_0 d).length + 1 := by
          rw [hstep, ite_pos'' hcond_1, List.length_append, List.length_singleton]
        sep_apply hcat; rw [hlen_s]; sep_run
      · rw [hstep, ite_neg'' (by wr_omega : ¬ P_0.origin d < P_0.target d), List.append_nil]; sep_run
  · subst hm2; rw [show P_0.m + P_0.m = 2 * P_0.m by wr_omega]
    have hle := length_dart2RecsPrefix_le P_0 (2 * P_0.m)
    sep_step

/-- Emit width-3 component records `comp2RecsPrefix N embR numC` into `dst`, returning their count. -/
wram_def emitComp2Recs (no, nl, numC, embR, dst) {
  cnt := 0
  for c in 0 .. numC {
    s0 := mem[no + c]
    s1 := mem[no + c + 1]
    deg := s1 - s0
    if deg == 2 {
      a := mem[nl + s0]; a := mem[embR + a]
      b := mem[nl + s0 + 1]; b := mem[embR + b]
      if b < a { lo := b; hi := a } else { lo := a; hi := b }
      off := cnt + cnt + cnt
      mem[dst + off] := lo
      mem[dst + off + 1] := hi
      mem[dst + off + 2] := c + c + c + 1
      cnt := cnt + 1
      a := 0; b := 0; lo := 0; hi := 0; off := 0
    } else { skip }
    s0 := 0; s1 := 0; deg := 0
  }
  return cnt
}

def emitComp2RecsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (numC, N, embR) args => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [no, nl, numC, er, dst] ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length) ∧
      dst + 3 * numC + 3 < 2 ^ w ∧ 3 * numC + 3 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj no nl numC N * Assn.list er embR * Assn.free dst (3 * numC)
  post := fun (numC, N, embR) args v => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    let recs := comp2RecsPrefix N embR numC
    ⌜args = [no, nl, numC, er, dst] ∧ v = recs.length ∧ recs.length ≤ numC⌝ *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.list dst recs.flatten * Assn.free (dst + 3 * recs.length) (3 * numC - 3 * recs.length)

theorem emitComp2Recs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitComp2Recs) :
    Meets w p f ((emitComp2RecsSpec w).withCost fun x _ => 170 * x.1 + 40) := by
  sep_enter ⟨numC, N, embR⟩ with hN hdst h3n hw2
  sep_apply (adj_eq no nl numC N).symm
  sep_apply (show Assn.free dst (3 * numC) =
      Assn.list dst (comp2RecsPrefix N embR 0).flatten *
      Assn.free (dst + 3 * (comp2RecsPrefix N embR 0).length)
        (3 * numC - 3 * (comp2RecsPrefix N embR 0).length) by
    simp [comp2RecsPrefix])
  have hlo := length_offsets numC N
  have hlt := length_targets numC N
  sep_step -- cnt
  sep_for fun c =>
    ⟨[no, nl, numC, er, dst, (comp2RecsPrefix N embR c).length, c, 0, 0, 0, 0, 0, 0, 0, 0],
      c ≤ numC, 150 * (numC - c) + 20,
      [Assn.list no (offsets numC N), Assn.list nl (targets numC N), Assn.list er embR,
       Assn.list dst (comp2RecsPrefix N embR c).flatten,
       Assn.free (dst + 3 * (comp2RecsPrefix N embR c).length)
         (3 * numC - 3 * (comp2RecsPrefix N embR c).length)]⟩
  · have hle_c := length_comp2RecsPrefix_le N embR c
    have hU := uniform_comp2RecsPrefix N embR c
    have hfl : (comp2RecsPrefix N embR c).flatten.length = 3 * (comp2RecsPrefix N embR c).length := by
      have := hU.length_flatten; wr_omega
    have hO0 : (offsets numC N)[c]'(by wr_omega) = start N c := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets numC N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hmono := start_mono N (show c + 1 ≤ numC by wr_omega)
    have hsucc := start_succ N c
    have hstep : comp2RecsPrefix N embR (c + 1) =
        comp2RecsPrefix N embR c ++
          (if (N c).length = 2 then
            let a := embR.getD ((N c).getD 0 0) 0
            let b := embR.getD ((N c).getD 1 0) 0
            if b < a then [[b, a, 3 * c + 1]] else [[a, b, 3 * c + 1]]
           else []) := by
      simp [comp2RecsPrefix, List.range_succ]
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_step; rw [Nat.add_sub_cancel_left] at hdeg; subst hdeg
    sep_step -- if deg == 2
    · have hget0 : (targets numC N)[start N c]'(by wr_omega) = (N c).getD 0 0 := by
        rw [← List.getD_eq_getElem _ 0, show start N c = start N c + 0 by wr_omega, targets_getD hhi (by wr_omega)]
      have hget1 : (targets numC N)[start N c + 1]'(by wr_omega) = (N c).getD 1 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hhi (by wr_omega)]
      have hm0 : (N c).getD 0 0 < embR.length :=
        hN c hhi _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      have hm1 : (N c).getD 1 0 < embR.length :=
        hN c hhi _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      sep_step; sep_step; rw [hget0] at ha; subst ha
      sep_step; sep_step; rw [← List.getD_eq_getElem embR 0 hm0] at ha; subst ha
      sep_step; sep_step; rw [hget1] at hb; subst hb
      sep_step; sep_step; rw [← List.getD_eq_getElem embR 0 hm1] at hb; subst hb
      have hsp3 :
          Assn.free (dst + 3 * (comp2RecsPrefix N embR c).length)
            (3 * numC - 3 * (comp2RecsPrefix N embR c).length) =
          (dst + 3 * (comp2RecsPrefix N embR c).length ↦ 0) *
          (dst + 3 * (comp2RecsPrefix N embR c).length + 1 ↦ 0) *
          (dst + 3 * (comp2RecsPrefix N embR c).length + 2 ↦ 0) *
          Assn.free (dst + 3 * ((comp2RecsPrefix N embR c).length + 1))
            (3 * numC - 3 * ((comp2RecsPrefix N embR c).length + 1)) := by
        have h1 := free_split_add2 (dst + 3 * (comp2RecsPrefix N embR c).length) 3
          (3 * numC - 3 * ((comp2RecsPrefix N embR c).length + 1))
        rw [show 3 * numC - 3 * (comp2RecsPrefix N embR c).length =
          3 + (3 * numC - 3 * ((comp2RecsPrefix N embR c).length + 1)) by wr_omega,
          h1, free_split_3, show dst + 3 * (comp2RecsPrefix N embR c).length + 3 =
            dst + 3 * ((comp2RecsPrefix N embR c).length + 1) by wr_omega]
      sep_step; sep_step -- if b < a
      · sep_step; sep_step; subst hlo_2
        sep_step; subst hhi_1
        sep_step; sep_step -- off
        sep_apply hsp3
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        sep_apply (list_of_3 (dst + 3 * (comp2RecsPrefix N embR c).length)
          (embR.getD ((N c).getD 1 0) 0) (embR.getD ((N c).getD 0 0) 0) (c + c + c + 1))
        have hcat :
            Assn.list dst (comp2RecsPrefix N embR c).flatten *
            Assn.list (dst + 3 * (comp2RecsPrefix N embR c).length)
              [embR.getD ((N c).getD 1 0) 0, embR.getD ((N c).getD 0 0) 0, c + c + c + 1] =
            Assn.list dst (comp2RecsPrefix N embR (c + 1)).flatten := by
          rw [← hfl, ← Assn.list_append]; congr 1
          rw [hstep, ite_pos'' hcond]; dsimp only
          rw [ite_pos'' hcond_1, List.flatten_append, List.flatten_singleton, show c + c + c + 1 = 3 * c + 1 by wr_omega]
        have hlen_s : (comp2RecsPrefix N embR (c + 1)).length = (comp2RecsPrefix N embR c).length + 1 := by
          rw [hstep, ite_pos'' hcond]; dsimp only; rw [ite_pos'' hcond_1, List.length_append, List.length_singleton]
        sep_apply hcat; rw [hlen_s]; sep_run
      · sep_step; sep_step; subst hlo_2
        sep_step; subst hhi_1
        sep_step; sep_step -- off
        sep_apply hsp3
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        sep_apply (list_of_3 (dst + 3 * (comp2RecsPrefix N embR c).length)
          (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0) (c + c + c + 1))
        have hcat :
            Assn.list dst (comp2RecsPrefix N embR c).flatten *
            Assn.list (dst + 3 * (comp2RecsPrefix N embR c).length)
              [embR.getD ((N c).getD 0 0) 0, embR.getD ((N c).getD 1 0) 0, c + c + c + 1] =
            Assn.list dst (comp2RecsPrefix N embR (c + 1)).flatten := by
          rw [← hfl, ← Assn.list_append]; congr 1
          rw [hstep, ite_pos'' hcond]; dsimp only
          rw [ite_neg'' (by wr_omega : ¬ embR.getD ((N c).getD 1 0) 0 < embR.getD ((N c).getD 0 0) 0),
            List.flatten_append, List.flatten_singleton, show c + c + c + 1 = 3 * c + 1 by wr_omega]
        have hlen_s : (comp2RecsPrefix N embR (c + 1)).length = (comp2RecsPrefix N embR c).length + 1 := by
          rw [hstep, ite_pos'' hcond]; dsimp only
          rw [ite_neg'' (by wr_omega : ¬ embR.getD ((N c).getD 1 0) 0 < embR.getD ((N c).getD 0 0) 0),
            List.length_append, List.length_singleton]
        sep_apply hcat; rw [hlen_s]; sep_run
    · rw [hstep, ite_neg'' hcond, List.append_nil]; sep_run
  · have hle := length_comp2RecsPrefix_le N embR numC
    sep_apply adj_eq no nl numC N
    sep_step

/-- Emit width-3 non-loop induced-edge records `edge2RecsPrefix C_B C_B.m` into `dst`. -/
wram_def emitEdge2Recs (cPtr, mB, dst) {
  cnt := 0
  for j in 0 .. mB {
    u := mem[cPtr + 2 + j + j]
    v := mem[cPtr + 2 + j + j + 1]
    if u == v { skip } else {
      if v < u { lo := v; hi := u } else { lo := u; hi := v }
      off := cnt + cnt + cnt
      mem[dst + off] := lo
      mem[dst + off + 1] := hi
      mem[dst + off + 2] := j + j + j + 2
      cnt := cnt + 1
      lo := 0; hi := 0; off := 0
    }
    u := 0; v := 0
  }
  return cnt
}

def emitEdge2RecsSpec (w : ℕ) : Spec Graph where
  pre := fun C_B args => ⨆ (cPtr : ℕ) (dst : ℕ),
    ⌜args = [cPtr, C_B.m, dst] ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧ dst + 3 * C_B.m + 3 < 2 ^ w ∧ 3 * C_B.m + 3 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list cPtr C_B.encode * Assn.free dst (3 * C_B.m)
  post := fun C_B args v => ⨆ (cPtr : ℕ) (dst : ℕ),
    let recs := edge2RecsPrefix C_B C_B.m
    ⌜args = [cPtr, C_B.m, dst] ∧ v = recs.length ∧ recs.length ≤ C_B.m⌝ *
    Assn.list cPtr C_B.encode *
    Assn.list dst recs.flatten * Assn.free (dst + 3 * recs.length) (3 * C_B.m - 3 * recs.length)

theorem emitEdge2Recs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitEdge2Recs) :
    Meets w p f ((emitEdge2RecsSpec w).withCost fun C_B _ => 140 * C_B.m + 40) := by
  sep_enter C_B with hcPtr hdst h3m hw2
  have hc_split : Assn.list cPtr C_B.encode =
      (cPtr ↦ C_B.n) * (cPtr + 1 ↦ C_B.m) * Assn.list (cPtr + 2) (edgeCells C_B.edges) := by
    rw [Wram.list_encode_eq cPtr C_B, show cPtr + 1 + 1 = cPtr + 2 by wr_omega]
  sep_apply hc_split
  sep_apply (show Assn.free dst (3 * C_B.m) =
      Assn.list dst (edge2RecsPrefix C_B 0).flatten *
      Assn.free (dst + 3 * (edge2RecsPrefix C_B 0).length)
        (3 * C_B.m - 3 * (edge2RecsPrefix C_B 0).length) by
    simp [edge2RecsPrefix])
  have hle_ec : (edgeCells C_B.edges).length = C_B.m + C_B.m := by rw [length_edgeCells]; rfl
  sep_step -- cnt
  sep_for fun j =>
    ⟨[cPtr, C_B.m, dst, (edge2RecsPrefix C_B j).length, j, 0, 0, 0, 0, 0],
      j ≤ C_B.m, 120 * (C_B.m - j) + 20,
      [cPtr ↦ C_B.n, cPtr + 1 ↦ C_B.m, Assn.list (cPtr + 2) (edgeCells C_B.edges),
       Assn.list dst (edge2RecsPrefix C_B j).flatten,
       Assn.free (dst + 3 * (edge2RecsPrefix C_B j).length)
         (3 * C_B.m - 3 * (edge2RecsPrefix C_B j).length)]⟩
  · have hle_j := length_edge2RecsPrefix_le C_B j
    have hU := uniform_edge2RecsPrefix C_B j
    have hfl : (edge2RecsPrefix C_B j).flatten.length = 3 * (edge2RecsPrefix C_B j).length := by
      have := hU.length_flatten; wr_omega
    have hstep : edge2RecsPrefix C_B (j + 1) =
        edge2RecsPrefix C_B j ++
          (let e := C_B.edges.getD j (0, 0)
           if e.1 = e.2 then [] else if e.2 < e.1 then [[e.2, e.1, 3 * j + 2]] else [[e.1, e.2, 3 * j + 2]]) := by
      simp [edge2RecsPrefix, List.range_succ]
    have hj_lt : j < C_B.edges.length := hhi
    sep_step; rw [edgeCells_get_fst hj_lt] at hu; subst hu
    sep_step; rw [edgeCells_get_snd hj_lt] at hv; subst hv
    sep_step -- if u == v
    · rw [hstep]; dsimp only; rw [ite_pos'' hcond, List.append_nil]; sep_run
    · have hsp3 :
          Assn.free (dst + 3 * (edge2RecsPrefix C_B j).length)
            (3 * C_B.m - 3 * (edge2RecsPrefix C_B j).length) =
          (dst + 3 * (edge2RecsPrefix C_B j).length ↦ 0) *
          (dst + 3 * (edge2RecsPrefix C_B j).length + 1 ↦ 0) *
          (dst + 3 * (edge2RecsPrefix C_B j).length + 2 ↦ 0) *
          Assn.free (dst + 3 * ((edge2RecsPrefix C_B j).length + 1))
            (3 * C_B.m - 3 * ((edge2RecsPrefix C_B j).length + 1)) := by
        have h1 := free_split_add2 (dst + 3 * (edge2RecsPrefix C_B j).length) 3
          (3 * C_B.m - 3 * ((edge2RecsPrefix C_B j).length + 1))
        rw [show 3 * C_B.m - 3 * (edge2RecsPrefix C_B j).length =
          3 + (3 * C_B.m - 3 * ((edge2RecsPrefix C_B j).length + 1)) by wr_omega,
          h1, free_split_3, show dst + 3 * (edge2RecsPrefix C_B j).length + 3 =
            dst + 3 * ((edge2RecsPrefix C_B j).length + 1) by wr_omega]
      sep_step; sep_step -- if v < u
      · sep_step; sep_step; subst hlo_1
        sep_step; sep_step; subst hhi_1
        sep_step; sep_step -- off
        sep_apply hsp3
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        sep_apply (list_of_3 (dst + 3 * (edge2RecsPrefix C_B j).length)
          (C_B.edges.getD j (0, 0)).2 (C_B.edges.getD j (0, 0)).1 (j + j + j + 2))
        have hcat :
            Assn.list dst (edge2RecsPrefix C_B j).flatten *
            Assn.list (dst + 3 * (edge2RecsPrefix C_B j).length)
              [(C_B.edges.getD j (0, 0)).2, (C_B.edges.getD j (0, 0)).1, j + j + j + 2] =
            Assn.list dst (edge2RecsPrefix C_B (j + 1)).flatten := by
          rw [← hfl, ← Assn.list_append]; congr 1
          rw [hstep]; dsimp only
          rw [ite_neg'' hcond, ite_pos'' hcond_1, List.flatten_append, List.flatten_singleton,
            show j + j + j + 2 = 3 * j + 2 by wr_omega]
        have hlen_s : (edge2RecsPrefix C_B (j + 1)).length = (edge2RecsPrefix C_B j).length + 1 := by
          rw [hstep]; dsimp only; rw [ite_neg'' hcond, ite_pos'' hcond_1, List.length_append, List.length_singleton]
        sep_apply hcat; rw [hlen_s]; sep_run
      · sep_step; sep_step; subst hlo_1
        sep_step; sep_step; subst hhi_1
        sep_step; sep_step -- off
        sep_apply hsp3
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        sep_apply (list_of_3 (dst + 3 * (edge2RecsPrefix C_B j).length)
          (C_B.edges.getD j (0, 0)).1 (C_B.edges.getD j (0, 0)).2 (j + j + j + 2))
        have hcat :
            Assn.list dst (edge2RecsPrefix C_B j).flatten *
            Assn.list (dst + 3 * (edge2RecsPrefix C_B j).length)
              [(C_B.edges.getD j (0, 0)).1, (C_B.edges.getD j (0, 0)).2, j + j + j + 2] =
            Assn.list dst (edge2RecsPrefix C_B (j + 1)).flatten := by
          rw [← hfl, ← Assn.list_append]; congr 1
          rw [hstep]; dsimp only
          rw [ite_neg'' hcond,
            ite_neg'' (by wr_omega : ¬ (C_B.edges.getD j (0, 0)).2 < (C_B.edges.getD j (0, 0)).1),
            List.flatten_append, List.flatten_singleton,
            show j + j + j + 2 = 3 * j + 2 by wr_omega]
        have hlen_s : (edge2RecsPrefix C_B (j + 1)).length = (edge2RecsPrefix C_B j).length + 1 := by
          rw [hstep]; dsimp only
          rw [ite_neg'' hcond,
            ite_neg'' (by wr_omega : ¬ (C_B.edges.getD j (0, 0)).2 < (C_B.edges.getD j (0, 0)).1),
            List.length_append, List.length_singleton]
        sep_apply hcat; rw [hlen_s]; sep_run
  · have hle := length_edge2RecsPrefix_le C_B C_B.m
    sep_apply hc_split.symm
    sep_step

/-- Emit width-2 records `comp0RecsPrefix N numC` into `dst`, returning their count. -/
wram_def emitComp0Recs (no, numC, dst) {
  cnt := 0
  for c in 0 .. numC {
    s0 := mem[no + c]
    s1 := mem[no + c + 1]
    if s1 == s0 {
      off := cnt + cnt
      mem[dst + off] := 0
      mem[dst + off + 1] := c + c + c
      cnt := cnt + 1
      off := 0
    } else { skip }
    s0 := 0; s1 := 0
  }
  return cnt
}

def emitComp0RecsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ)) where
  pre := fun (numC, N) args => ⨆ (no : ℕ) (dst : ℕ),
    ⌜args = [no, numC, dst] ∧ dst + 2 * numC + 2 < 2 ^ w ∧ 3 * numC + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list no (offsets numC N) * Assn.free dst (2 * numC)
  post := fun (numC, N) args v => ⨆ (no : ℕ) (dst : ℕ),
    let recs := comp0RecsPrefix N numC
    ⌜args = [no, numC, dst] ∧ v = recs.length ∧ recs.length ≤ numC⌝ *
    Assn.list no (offsets numC N) *
    Assn.list dst recs.flatten * Assn.free (dst + 2 * recs.length) (2 * numC - 2 * recs.length)

theorem emitComp0Recs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitComp0Recs) :
    Meets w p f ((emitComp0RecsSpec w).withCost fun x _ => 110 * x.1 + 35) := by
  sep_enter ⟨numC, N⟩ with hdst h3n hw1
  sep_apply (show Assn.free dst (2 * numC) =
      Assn.list dst (comp0RecsPrefix N 0).flatten *
      Assn.free (dst + 2 * (comp0RecsPrefix N 0).length)
        (2 * numC - 2 * (comp0RecsPrefix N 0).length) by
    simp [comp0RecsPrefix])
  have hlo := length_offsets numC N
  sep_step -- cnt
  sep_for fun c =>
    ⟨[no, numC, dst, (comp0RecsPrefix N c).length, c, 0, 0, 0],
      c ≤ numC, 90 * (numC - c) + 20,
      [Assn.list no (offsets numC N),
       Assn.list dst (comp0RecsPrefix N c).flatten,
       Assn.free (dst + 2 * (comp0RecsPrefix N c).length)
         (2 * numC - 2 * (comp0RecsPrefix N c).length)]⟩
  · have hle_c := length_comp0RecsPrefix_le N c
    have hU := uniform_comp0RecsPrefix N c
    have hfl : (comp0RecsPrefix N c).flatten.length = 2 * (comp0RecsPrefix N c).length := by
      have := hU.length_flatten; wr_omega
    have hO0 : (offsets numC N)[c]'(by wr_omega) = start N c := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets numC N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hstep : comp0RecsPrefix N (c + 1) =
        comp0RecsPrefix N c ++ (if (N c).length = 0 then [[0, 3 * c]] else []) := by
      simp [comp0RecsPrefix, List.range_succ]
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_step -- if s1 == s0
    · have hl0 : (N c).length = 0 := by wr_omega
      sep_step; sep_step -- off
      have hsp2 :
          Assn.free (dst + 2 * (comp0RecsPrefix N c).length)
            (2 * numC - 2 * (comp0RecsPrefix N c).length) =
          (dst + 2 * (comp0RecsPrefix N c).length ↦ 0) *
          (dst + 2 * (comp0RecsPrefix N c).length + 1 ↦ 0) *
          Assn.free (dst + 2 * ((comp0RecsPrefix N c).length + 1))
            (2 * numC - 2 * ((comp0RecsPrefix N c).length + 1)) := by
        have h1 := free_split_add2 (dst + 2 * (comp0RecsPrefix N c).length) 2
          (2 * numC - 2 * ((comp0RecsPrefix N c).length + 1))
        rw [show 2 * numC - 2 * (comp0RecsPrefix N c).length =
          2 + (2 * numC - 2 * ((comp0RecsPrefix N c).length + 1)) by wr_omega,
          h1, free_split_2, show dst + 2 * (comp0RecsPrefix N c).length + 2 =
            dst + 2 * ((comp0RecsPrefix N c).length + 1) by wr_omega]
      sep_apply hsp2
      sep_step; sep_step; sep_step; sep_step
      sep_apply (list_of_2 (dst + 2 * (comp0RecsPrefix N c).length) 0 (c + c + c))
      have hcat :
          Assn.list dst (comp0RecsPrefix N c).flatten *
          Assn.list (dst + 2 * (comp0RecsPrefix N c).length) [0, c + c + c] =
          Assn.list dst (comp0RecsPrefix N (c + 1)).flatten := by
        rw [← hfl, ← Assn.list_append]; congr 1
        rw [hstep, ite_pos'' hl0, List.flatten_append, List.flatten_singleton, show c + c + c = 3 * c by wr_omega]
      have hlen_s : (comp0RecsPrefix N (c + 1)).length = (comp0RecsPrefix N c).length + 1 := by
        rw [hstep, ite_pos'' hl0, List.length_append, List.length_singleton]
      sep_apply hcat; rw [hlen_s]; sep_run
    · have hlne : (N c).length ≠ 0 := by wr_omega
      rw [hstep, ite_neg'' hlne, List.append_nil]; sep_run
  · have hle := length_comp0RecsPrefix_le N numC
    sep_step

/-- Emit width-2 records `comp1RecsPrefix N embR numC` into `dst`, returning their count. -/
wram_def emitComp1Recs (no, nl, numC, embR, dst) {
  cnt := 0
  for c in 0 .. numC {
    s0 := mem[no + c]
    s1 := mem[no + c + 1]
    deg := s1 - s0
    if deg == 1 {
      u := mem[nl + s0]; u := mem[embR + u]
      off := cnt + cnt
      mem[dst + off] := u
      mem[dst + off + 1] := c + c + c + 1
      cnt := cnt + 1
      u := 0; off := 0
    } else { skip }
    s0 := 0; s1 := 0; deg := 0
  }
  return cnt
}

def emitComp1RecsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (numC, N, embR) args => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    ⌜args = [no, nl, numC, er, dst] ∧
      (∀ c < numC, ∀ x ∈ N c, x < embR.length) ∧
      dst + 2 * numC + 2 < 2 ^ w ∧ 3 * numC + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj no nl numC N * Assn.list er embR * Assn.free dst (2 * numC)
  post := fun (numC, N, embR) args v => ⨆ (no : ℕ) (nl : ℕ) (er : ℕ) (dst : ℕ),
    let recs := comp1RecsPrefix N embR numC
    ⌜args = [no, nl, numC, er, dst] ∧ v = recs.length ∧ recs.length ≤ numC⌝ *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.list dst recs.flatten * Assn.free (dst + 2 * recs.length) (2 * numC - 2 * recs.length)

theorem emitComp1Recs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitComp1Recs) :
    Meets w p f ((emitComp1RecsSpec w).withCost fun x _ => 130 * x.1 + 35) := by
  sep_enter ⟨numC, N, embR⟩ with hN hdst h3n hw1
  sep_apply (adj_eq no nl numC N).symm
  sep_apply (show Assn.free dst (2 * numC) =
      Assn.list dst (comp1RecsPrefix N embR 0).flatten *
      Assn.free (dst + 2 * (comp1RecsPrefix N embR 0).length)
        (2 * numC - 2 * (comp1RecsPrefix N embR 0).length) by
    simp [comp1RecsPrefix])
  have hlo := length_offsets numC N
  have hlt := length_targets numC N
  sep_step -- cnt
  sep_for fun c =>
    ⟨[no, nl, numC, er, dst, (comp1RecsPrefix N embR c).length, c, 0, 0, 0, 0, 0],
      c ≤ numC, 110 * (numC - c) + 20,
      [Assn.list no (offsets numC N), Assn.list nl (targets numC N), Assn.list er embR,
       Assn.list dst (comp1RecsPrefix N embR c).flatten,
       Assn.free (dst + 2 * (comp1RecsPrefix N embR c).length)
         (2 * numC - 2 * (comp1RecsPrefix N embR c).length)]⟩
  · have hle_c := length_comp1RecsPrefix_le N embR c
    have hU := uniform_comp1RecsPrefix N embR c
    have hfl : (comp1RecsPrefix N embR c).flatten.length = 2 * (comp1RecsPrefix N embR c).length := by
      have := hU.length_flatten; wr_omega
    have hO0 : (offsets numC N)[c]'(by wr_omega) = start N c := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets numC N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hmono := start_mono N (show c + 1 ≤ numC by wr_omega)
    have hsucc := start_succ N c
    have hstep : comp1RecsPrefix N embR (c + 1) =
        comp1RecsPrefix N embR c ++
          (if (N c).length = 1 then [[embR.getD ((N c).getD 0 0) 0, 3 * c + 1]] else []) := by
      simp [comp1RecsPrefix, List.range_succ]
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_step; rw [Nat.add_sub_cancel_left] at hdeg; subst hdeg
    sep_step -- if deg == 1
    · have hget0 : (targets numC N)[start N c]'(by wr_omega) = (N c).getD 0 0 := by
        rw [← List.getD_eq_getElem _ 0, show start N c = start N c + 0 by wr_omega, targets_getD hhi (by wr_omega)]
      have hm0 : (N c).getD 0 0 < embR.length :=
        hN c hhi _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      sep_step; sep_step; rw [hget0] at hu; subst hu
      sep_step; sep_step; rw [← List.getD_eq_getElem embR 0 hm0] at hu; subst hu
      sep_step; sep_step -- off
      have hsp2 :
          Assn.free (dst + 2 * (comp1RecsPrefix N embR c).length)
            (2 * numC - 2 * (comp1RecsPrefix N embR c).length) =
          (dst + 2 * (comp1RecsPrefix N embR c).length ↦ 0) *
          (dst + 2 * (comp1RecsPrefix N embR c).length + 1 ↦ 0) *
          Assn.free (dst + 2 * ((comp1RecsPrefix N embR c).length + 1))
            (2 * numC - 2 * ((comp1RecsPrefix N embR c).length + 1)) := by
        have h1 := free_split_add2 (dst + 2 * (comp1RecsPrefix N embR c).length) 2
          (2 * numC - 2 * ((comp1RecsPrefix N embR c).length + 1))
        rw [show 2 * numC - 2 * (comp1RecsPrefix N embR c).length =
          2 + (2 * numC - 2 * ((comp1RecsPrefix N embR c).length + 1)) by wr_omega,
          h1, free_split_2, show dst + 2 * (comp1RecsPrefix N embR c).length + 2 =
            dst + 2 * ((comp1RecsPrefix N embR c).length + 1) by wr_omega]
      sep_apply hsp2
      sep_step; sep_step; sep_step; sep_step
      sep_apply (list_of_2 (dst + 2 * (comp1RecsPrefix N embR c).length)
        (embR.getD ((N c).getD 0 0) 0) (c + c + c + 1))
      have hcat :
          Assn.list dst (comp1RecsPrefix N embR c).flatten *
          Assn.list (dst + 2 * (comp1RecsPrefix N embR c).length)
            [embR.getD ((N c).getD 0 0) 0, c + c + c + 1] =
          Assn.list dst (comp1RecsPrefix N embR (c + 1)).flatten := by
        rw [← hfl, ← Assn.list_append]; congr 1
        rw [hstep, ite_pos'' hcond, List.flatten_append, List.flatten_singleton, show c + c + c + 1 = 3 * c + 1 by wr_omega]
      have hlen_s : (comp1RecsPrefix N embR (c + 1)).length = (comp1RecsPrefix N embR c).length + 1 := by
        rw [hstep, ite_pos'' hcond, List.length_append, List.length_singleton]
      sep_apply hcat; rw [hlen_s]; sep_run
    · rw [hstep, ite_neg'' hcond, List.append_nil]; sep_run
  · have hle := length_comp1RecsPrefix_le N embR numC
    sep_apply adj_eq no nl numC N
    sep_step

/-- Emit width-2 self-loop records `loop1RecsPrefix C_B C_B.m` into `dst`, returning their count. -/
wram_def emitLoop1Recs (cPtr, mB, dst) {
  cnt := 0
  for j in 0 .. mB {
    u := mem[cPtr + 2 + j + j]
    v := mem[cPtr + 2 + j + j + 1]
    if u == v {
      off := cnt + cnt
      mem[dst + off] := u
      mem[dst + off + 1] := j + j + j + 2
      cnt := cnt + 1
      off := 0
    } else { skip }
    u := 0; v := 0
  }
  return cnt
}

def emitLoop1RecsSpec (w : ℕ) : Spec Graph where
  pre := fun C_B args => ⨆ (cPtr : ℕ) (dst : ℕ),
    ⌜args = [cPtr, C_B.m, dst] ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧ dst + 2 * C_B.m + 2 < 2 ^ w ∧ 3 * C_B.m + 3 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list cPtr C_B.encode * Assn.free dst (2 * C_B.m)
  post := fun C_B args v => ⨆ (cPtr : ℕ) (dst : ℕ),
    let recs := loop1RecsPrefix C_B C_B.m
    ⌜args = [cPtr, C_B.m, dst] ∧ v = recs.length ∧ recs.length ≤ C_B.m⌝ *
    Assn.list cPtr C_B.encode *
    Assn.list dst recs.flatten * Assn.free (dst + 2 * recs.length) (2 * C_B.m - 2 * recs.length)

theorem emitLoop1Recs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitLoop1Recs) :
    Meets w p f ((emitLoop1RecsSpec w).withCost fun C_B _ => 115 * C_B.m + 35) := by
  sep_enter C_B with hcPtr hdst h3m hw2
  have hc_split : Assn.list cPtr C_B.encode =
      (cPtr ↦ C_B.n) * (cPtr + 1 ↦ C_B.m) * Assn.list (cPtr + 2) (edgeCells C_B.edges) := by
    rw [Wram.list_encode_eq cPtr C_B, show cPtr + 1 + 1 = cPtr + 2 by wr_omega]
  sep_apply hc_split
  sep_apply (show Assn.free dst (2 * C_B.m) =
      Assn.list dst (loop1RecsPrefix C_B 0).flatten *
      Assn.free (dst + 2 * (loop1RecsPrefix C_B 0).length)
        (2 * C_B.m - 2 * (loop1RecsPrefix C_B 0).length) by
    simp [loop1RecsPrefix])
  have hle_ec : (edgeCells C_B.edges).length = C_B.m + C_B.m := by rw [length_edgeCells]; rfl
  sep_step -- cnt
  sep_for fun j =>
    ⟨[cPtr, C_B.m, dst, (loop1RecsPrefix C_B j).length, j, 0, 0, 0],
      j ≤ C_B.m, 95 * (C_B.m - j) + 20,
      [cPtr ↦ C_B.n, cPtr + 1 ↦ C_B.m, Assn.list (cPtr + 2) (edgeCells C_B.edges),
       Assn.list dst (loop1RecsPrefix C_B j).flatten,
       Assn.free (dst + 2 * (loop1RecsPrefix C_B j).length)
         (2 * C_B.m - 2 * (loop1RecsPrefix C_B j).length)]⟩
  · have hle_j := length_loop1RecsPrefix_le C_B j
    have hU := uniform_loop1RecsPrefix C_B j
    have hfl : (loop1RecsPrefix C_B j).flatten.length = 2 * (loop1RecsPrefix C_B j).length := by
      have := hU.length_flatten; wr_omega
    have hstep : loop1RecsPrefix C_B (j + 1) =
        loop1RecsPrefix C_B j ++
          (let e := C_B.edges.getD j (0, 0)
           if e.1 = e.2 then [[e.1, 3 * j + 2]] else []) := by
      simp [loop1RecsPrefix, List.range_succ]
    have hj_lt : j < C_B.edges.length := hhi
    sep_step; rw [edgeCells_get_fst hj_lt] at hu; subst hu
    sep_step; rw [edgeCells_get_snd hj_lt] at hv; subst hv
    sep_step -- if u == v
    · sep_step; sep_step -- off
      have hsp2 :
          Assn.free (dst + 2 * (loop1RecsPrefix C_B j).length)
            (2 * C_B.m - 2 * (loop1RecsPrefix C_B j).length) =
          (dst + 2 * (loop1RecsPrefix C_B j).length ↦ 0) *
          (dst + 2 * (loop1RecsPrefix C_B j).length + 1 ↦ 0) *
          Assn.free (dst + 2 * ((loop1RecsPrefix C_B j).length + 1))
            (2 * C_B.m - 2 * ((loop1RecsPrefix C_B j).length + 1)) := by
        have h1 := free_split_add2 (dst + 2 * (loop1RecsPrefix C_B j).length) 2
          (2 * C_B.m - 2 * ((loop1RecsPrefix C_B j).length + 1))
        rw [show 2 * C_B.m - 2 * (loop1RecsPrefix C_B j).length =
          2 + (2 * C_B.m - 2 * ((loop1RecsPrefix C_B j).length + 1)) by wr_omega,
          h1, free_split_2, show dst + 2 * (loop1RecsPrefix C_B j).length + 2 =
            dst + 2 * ((loop1RecsPrefix C_B j).length + 1) by wr_omega]
      sep_apply hsp2
      sep_step; sep_step; sep_step; sep_step
      sep_apply (list_of_2 (dst + 2 * (loop1RecsPrefix C_B j).length)
        (C_B.edges.getD j (0, 0)).1 (j + j + j + 2))
      have hcat :
          Assn.list dst (loop1RecsPrefix C_B j).flatten *
          Assn.list (dst + 2 * (loop1RecsPrefix C_B j).length)
            [(C_B.edges.getD j (0, 0)).1, j + j + j + 2] =
          Assn.list dst (loop1RecsPrefix C_B (j + 1)).flatten := by
        rw [← hfl, ← Assn.list_append]; congr 1
        rw [hstep]; dsimp only
        rw [ite_pos'' hcond, List.flatten_append, List.flatten_singleton, show j + j + j + 2 = 3 * j + 2 by wr_omega]
      have hlen_s : (loop1RecsPrefix C_B (j + 1)).length = (loop1RecsPrefix C_B j).length + 1 := by
        rw [hstep]; dsimp only; rw [ite_pos'' hcond, List.length_append, List.length_singleton]
      sep_apply hcat; rw [hlen_s]; sep_run
    · rw [hstep]; dsimp only; rw [ite_neg'' hcond, List.append_nil]; sep_run
  · have hle := length_loop1RecsPrefix_le C_B C_B.m
    sep_apply hc_split.symm
    sep_step

/-! ## Section 2: Radix-sort wrappers (`sortRecs3`, `sortRecs2`) -/

/-- 3-pass stable radix sort of `nRec` width-4 records at `bufA` by fields `2, 1, 0` (keys `< nB`),
storing the sorted result in `bufB`. -/
wram_def sortRecs3 (csP : ℕ) (bufA, bufB, cnt, nRec, nB) {
  x := csP(bufA, nRec, 4, 2, nB, cnt, bufB)
  x := csP(bufB, nRec, 4, 1, nB, cnt, bufA)
  x := csP(bufA, nRec, 4, 0, nB, cnt, bufB)
  return 0
}

def sortRecs3Spec (w : ℕ) : Spec (ℕ × List (List ℕ)) where
  pre := fun (nB, L) args => ⨆ (bufA : ℕ) (bufB : ℕ) (cnt : ℕ),
    ⌜args = [bufA, bufB, cnt, L.length, nB] ∧ Uniform 4 L ∧
      (∀ r ∈ L, r.getD 0 0 < nB ∧ r.getD 1 0 < nB ∧ r.getD 2 0 < nB) ∧
      L.length * 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list bufA L.flatten * Assn.free bufB (4 * L.length) * Assn.free cnt nB
  post := fun (nB, L) args v => ⨆ (bufA : ℕ) (bufB : ℕ) (cnt : ℕ),
    let L' := countSortList nB 0 (countSortList nB 1 (countSortList nB 2 L))
    ⌜args = [bufA, bufB, cnt, L.length, nB] ∧ v = 0⌝ *
    Assn.block bufA (4 * L.length) * Assn.list bufB L'.flatten * Assn.block cnt nB

theorem sortRecs3_meets {w : ℕ} {p : Program} {f csP : ℕ}
    (hproc : p.procs[f]? = some (sortRecs3 csP))
    (hcs : Meets w p csP ((countSortRecSpec w).withCost fun x _ =>
      countSortRecCost x.1 x.2.1 x.2.2.2.1.length)) :
    Meets w p f ((sortRecs3Spec w).withCost fun x _ =>
      3 * countSortRecCost x.1 4 x.2.length + 50) := by
  sep_enter ⟨nB, L⟩ with hU hkeys h4L hw4
  have hL2_p := countSortList_perm (B := nB) (kf := 2) (fun r hr => (hkeys r hr).2.2)
  have hL2_U : Uniform 4 (countSortList nB 2 L) := countSortList_uniform hU (fun r hr => (hkeys r hr).2.2)
  have hL2_k : ∀ r ∈ countSortList nB 2 L, r.getD 0 0 < nB ∧ r.getD 1 0 < nB :=
    fun r hr => let h := hkeys r (hL2_p.mem_iff.mp hr); ⟨h.1, h.2.1⟩
  have hL1_p := countSortList_perm (B := nB) (kf := 1) (fun r hr => (hL2_k r hr).2)
  have hL1_U : Uniform 4 (countSortList nB 1 (countSortList nB 2 L)) :=
    countSortList_uniform hL2_U (fun r hr => (hL2_k r hr).2)
  have hL1_k : ∀ r ∈ countSortList nB 1 (countSortList nB 2 L), r.getD 0 0 < nB :=
    fun r hr => (hL2_k r (hL1_p.mem_iff.mp hr)).1
  have hlen2 : (countSortList nB 2 L).length = L.length := hL2_p.length_eq
  have hlen1 : (countSortList nB 1 (countSortList nB 2 L)).length = L.length := hL1_p.length_eq.trans hlen2
  have hL_k2 : ∀ r ∈ L, r.getD 2 0 < nB := fun r hr => (hkeys r hr).2.2
  have hL2_k1 : ∀ r ∈ countSortList nB 2 L, r.getD 1 0 < nB := fun r hr => (hL2_k r hr).2
  sep_apply (show Assn.free bufB (4 * L.length) = Assn.list bufB (List.replicate (4 * L.length) 0) from rfl)
  sep_apply (show Assn.free cnt nB = Assn.list cnt (List.replicate nB 0) from rfl)
  sep_step from (nB, 4, 2, L, List.replicate (4 * L.length) 0, List.replicate nB 0)
  have hlen_fl : L.flatten.length = L.length * 4 := hU.length_flatten
  have hlen_co1 : (csOffList nB 2 L 0).length = nB := length_csOffList nB 2 L 0
  sep_step from (nB, 4, 1, countSortList nB 2 L, L.flatten, csOffList nB 2 L 0)
  have hlen_fl2 : (countSortList nB 2 L).flatten.length = L.length * 4 := by
    rw [hL2_U.length_flatten, hlen2]
  have hlen_co2 : (csOffList nB 1 (countSortList nB 2 L) 0).length = nB := length_csOffList ..
  sep_step from (nB, 4, 0, countSortList nB 1 (countSortList nB 2 L),
    (countSortList nB 2 L).flatten, csOffList nB 1 (countSortList nB 2 L) 0)
  have hlen_fl1 : (countSortList nB 1 (countSortList nB 2 L)).flatten.length = 4 * L.length := by
    rw [hL1_U.length_flatten, hlen1]; wr_omega
  have hlen_co3 : (csOffList nB 0 (countSortList nB 1 (countSortList nB 2 L)) 0).length = nB :=
    length_csOffList ..
  sep_apply (Assn.list_le_block hlen_fl1)
  sep_apply (Assn.list_le_block hlen_co3)
  sep_run
  rw [hlen2, hlen1]; push_cast; wr_linarith

/-- 2-pass stable radix sort of `nRec` width-3 records at `bufA` by fields `1, 0` (keys `< nB`),
storing the sorted result back in `bufA`. -/
wram_def sortRecs2 (csP : ℕ) (bufA, bufB, cnt, nRec, nB) {
  x := csP(bufA, nRec, 3, 1, nB, cnt, bufB)
  x := csP(bufB, nRec, 3, 0, nB, cnt, bufA)
  return 0
}

def sortRecs2Spec (w : ℕ) : Spec (ℕ × List (List ℕ)) where
  pre := fun (nB, L) args => ⨆ (bufA : ℕ) (bufB : ℕ) (cnt : ℕ),
    ⌜args = [bufA, bufB, cnt, L.length, nB] ∧ Uniform 3 L ∧
      (∀ r ∈ L, r.getD 0 0 < nB ∧ r.getD 1 0 < nB) ∧
      L.length * 3 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list bufA L.flatten * Assn.free bufB (3 * L.length) * Assn.free cnt nB
  post := fun (nB, L) args v => ⨆ (bufA : ℕ) (bufB : ℕ) (cnt : ℕ),
    let L' := countSortList nB 0 (countSortList nB 1 L)
    ⌜args = [bufA, bufB, cnt, L.length, nB] ∧ v = 0⌝ *
    Assn.list bufA L'.flatten * Assn.block bufB (3 * L.length) * Assn.block cnt nB

theorem sortRecs2_meets {w : ℕ} {p : Program} {f csP : ℕ}
    (hproc : p.procs[f]? = some (sortRecs2 csP))
    (hcs : Meets w p csP ((countSortRecSpec w).withCost fun x _ =>
      countSortRecCost x.1 x.2.1 x.2.2.2.1.length)) :
    Meets w p f ((sortRecs2Spec w).withCost fun x _ =>
      2 * countSortRecCost x.1 3 x.2.length + 40) := by
  sep_enter ⟨nB, L⟩ with hU hkeys h3L hw3
  have hL1_p := countSortList_perm (B := nB) (kf := 1) (fun r hr => (hkeys r hr).2)
  have hL1_U : Uniform 3 (countSortList nB 1 L) := countSortList_uniform hU (fun r hr => (hkeys r hr).2)
  have hL1_k : ∀ r ∈ countSortList nB 1 L, r.getD 0 0 < nB :=
    fun r hr => (hkeys r (hL1_p.mem_iff.mp hr)).1
  have hlen1 : (countSortList nB 1 L).length = L.length := hL1_p.length_eq
  have hL_k1 : ∀ r ∈ L, r.getD 1 0 < nB := fun r hr => (hkeys r hr).2
  sep_apply (show Assn.free bufB (3 * L.length) = Assn.list bufB (List.replicate (3 * L.length) 0) from rfl)
  sep_apply (show Assn.free cnt nB = Assn.list cnt (List.replicate nB 0) from rfl)
  sep_step from (nB, 3, 1, L, List.replicate (3 * L.length) 0, List.replicate nB 0)
  have hlen_fl : L.flatten.length = L.length * 3 := hU.length_flatten
  have hlen_co1 : (csOffList nB 1 L 0).length = nB := length_csOffList ..
  sep_step from (nB, 3, 0, countSortList nB 1 L, L.flatten, csOffList nB 1 L 0)
  have hlen_fl1 : (countSortList nB 1 L).flatten.length = 3 * L.length := by
    rw [hL1_U.length_flatten, hlen1]; wr_omega
  have hlen_co2 : (csOffList nB 0 (countSortList nB 1 L) 0).length = nB := length_csOffList ..
  sep_apply (Assn.list_le_block hlen_fl1)
  sep_apply (Assn.list_le_block hlen_co2)
  sep_run
  rw [hlen1]; push_cast; wr_linarith

/-! ## Section 3: Run-end finders (`findRunEnd3`, `findRunEnd2`, `findRunEnd10`) -/

private lemma flatten_getElem_rec {m : ℕ} {L : List (List ℕ)} (hU : Uniform m L)
    {j kf : ℕ} (hj : j < L.length) (hkf : kf < m) :
    L.flatten[j * m + kf]'(by rw [hU.length_flatten]; have := Nat.mul_le_mul_right m hj; rw [Nat.succ_mul] at this; wr_omega) =
      (L.getD j []).getD kf 0 := by
  have hlt : j * m + kf < L.flatten.length := by
    rw [hU.length_flatten]; have := Nat.mul_le_mul_right m hj; rw [Nat.succ_mul] at this; wr_omega
  rw [List.getD_eq_getElem _ _ hj, ← hU.getD_key 0 hj hkf hlt]

private lemma flatten_getElem_rec_eq {m : ℕ} {L : List (List ℕ)} (hU : Uniform m L)
    (j kf : ℕ) {idx : ℕ} (hidx : idx = j * m + kf) (hj : j < L.length) (hkf : kf < m)
    (hlt : idx < L.flatten.length) :
    L.flatten[idx]'hlt = (L.getD j []).getD kf 0 := by
  subst hidx; exact flatten_getElem_rec hU hj hkf

/-- Find `runEnd3 recs i` for a width-4 record table `recs` at `i < nRec`. -/
wram_def findRunEnd3 (recs, nRec, i) {
  base := i + i + i + i
  s0 := mem[recs + base]
  s1 := mem[recs + base + 1]
  s2 := mem[recs + base + 2]
  j := i
  go := 1
  while go == 1 {
    if j < nRec {
      p := j + j + j + j
      a0 := mem[recs + p]
      a1 := mem[recs + p + 1]
      a2 := mem[recs + p + 2]
      tg := mem[recs + p + 3]
      if a0 == s0 {
        if a1 == s1 {
          if a2 == s2 {
            if tg % 2 == 1 { j := j + 1 } else { go := 0 }
          } else { go := 0 }
        } else { go := 0 }
      } else { go := 0 }
      p := 0; a0 := 0; a1 := 0; a2 := 0; tg := 0
    } else { go := 0 }
  }
  return j
}

def findRunEnd3Spec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun (recs, i) args => ⨆ rp : ℕ,
    ⌜args = [rp, recs.length, i] ∧ Uniform 4 recs ∧ i < recs.length ∧
      rp + 4 * recs.length + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list rp recs.flatten
  post := fun (recs, i) args v => ⨆ rp : ℕ,
    ⌜args = [rp, recs.length, i] ∧ v = runEnd3 recs i⌝ *
    Assn.list rp recs.flatten

theorem findRunEnd3_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some findRunEnd3) :
    Meets w p f ((findRunEnd3Spec w).withCost fun x _ =>
      110 * (runEnd3 x.1 x.2 - x.2 + 1) + 60) := by
  sep_enter ⟨recs, i⟩ with hU hi hrp hw4
  have hfl : recs.flatten.length = recs.length * 4 := hU.length_flatten
  wr_set s0 := (recs.getD i []).getD 0 0
  wr_set s1 := (recs.getD i []).getD 1 0
  wr_set s2 := (recs.getD i []).getD 2 0
  have he_def : runEnd3.go recs s0 s1 s2 i = runEnd3 recs i := rfl
  have hbd := runEnd3_go_bounds recs s0 s1 s2 i (by wr_omega)
  rw [he_def] at hbd
  wr_set e := runEnd3 recs i
  have hgo_eq : ∀ j, i ≤ j → j ≤ e → runEnd3.go recs s0 s1 s2 j = e := by
    intro j hj1 hj2
    induction hdiff : e - j generalizing j with
    | zero =>
      have hje : j = e := by wr_omega
      subst hje
      unfold runEnd3.go
      by_cases hlt : e < recs.length
      · simp only [hlt, ↓reduceDIte]
        rcases hbd.2.2.2 with heq | hne
        · wr_omega
        · rw [ite_neg'' hne]
      · simp only [hlt, ↓reduceDIte]
    | succ d ih =>
      have hjlt : j < e := by wr_omega
      have hcond := hbd.2.2.1 j hj1 hjlt
      unfold runEnd3.go
      simp only [show j < recs.length by wr_omega, ↓reduceDIte, hcond]
      exact ih (j + 1) (by wr_omega) (by wr_omega) (by wr_omega)
  sep_step -- base
  sep_step with hs0_v; rw [flatten_getElem_rec_eq hU i 0 (by wr_omega) hi (by wr_omega)] at hs0_v; subst hs0_v
  sep_step with hs1_v; rw [flatten_getElem_rec_eq hU i 1 (by wr_omega) hi (by wr_omega)] at hs1_v; subst hs1_v
  sep_step with hs2_v; rw [flatten_getElem_rec_eq hU i 2 (by wr_omega) hi (by wr_omega)] at hs2_v; subst hs2_v
  sep_step; sep_step -- j, go
  sep_while (fun st : ℕ × ℕ => (⟨[rp, recs.length, i, base, s0, s1, s2, st.1, st.2, 0, 0, 0, 0, 0],
      i ≤ st.1 ∧ st.1 ≤ e ∧ ¬ 2 ≤ st.2 ∧ (st.2 = 0 → st.1 = e),
      95 * (e - st.1 + st.2) + 15, [Assn.list rp recs.flatten]⟩ : SInv))
    (fun st => e - st.1 + st.2) from (i, 1) with ⟨j, go⟩
  · have hgo1 : go = 1 := by wr_omega
    subst hgo1
    sep_step -- if j < nRec
    · sep_step -- p
      sep_step; rw [flatten_getElem_rec_eq hU j 0 (by wr_omega) hcond_1 (by wr_omega)] at ha0; subst ha0
      sep_step; rw [flatten_getElem_rec_eq hU j 1 (by wr_omega) hcond_1 (by wr_omega)] at ha1; subst ha1
      sep_step; rw [flatten_getElem_rec_eq hU j 2 (by wr_omega) hcond_1 (by wr_omega)] at ha2; subst ha2
      sep_step; rw [flatten_getElem_rec_eq hU j 3 (by wr_omega) hcond_1 (by wr_omega)] at htg; subst htg
      sep_step -- a0 == s0
      · sep_step -- a1 == s1
        · sep_step -- a2 == s2
          · sep_step -- tg % 2 == 1
            · have hje_ne : j ≠ e := by
                intro hEq; subst hEq
                rcases hbd.2.2.2 with h1 | h2
                · wr_omega
                · exact h2 ⟨hcond_2, hcond_3, hcond_4, hcond_5⟩
              sep_run
            · have hje : j = e := by
                by_contra hne
                have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_5 this.2.2.2
              sep_run
          · have hje : j = e := by
              by_contra hne
              have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_4 this.2.2.1
            sep_run
        · have hje : j = e := by
            by_contra hne
            have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_3 this.2.1
          sep_run
      · have hje : j = e := by
          by_contra hne
          have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_2 this.1
        sep_run
    · have hje : j = e := by wr_omega
      sep_run
  · have hje : j = e := by wr_omega
    subst hje; sep_step

/-- Find `runEnd2 recs i` for a width-3 record table `recs` at `i < nRec`. -/
wram_def findRunEnd2 (recs, nRec, i) {
  base := i + i + i
  a := mem[recs + base]
  b := mem[recs + base + 1]
  kd := mem[recs + base + 2] % 3
  j := i
  go := 1
  while go == 1 {
    if j < nRec {
      p := j + j + j
      x0 := mem[recs + p]
      x1 := mem[recs + p + 1]
      k2 := mem[recs + p + 2] % 3
      if x0 == a {
        if x1 == b {
          if k2 == kd { j := j + 1 } else { go := 0 }
        } else { go := 0 }
      } else { go := 0 }
      p := 0; x0 := 0; x1 := 0; k2 := 0
    } else { go := 0 }
  }
  return j
}

def findRunEnd2Spec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun (recs, i) args => ⨆ rp : ℕ,
    ⌜args = [rp, recs.length, i] ∧ Uniform 3 recs ∧ i < recs.length ∧
      rp + 3 * recs.length + 3 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten
  post := fun (recs, i) args v => ⨆ rp : ℕ,
    ⌜args = [rp, recs.length, i] ∧ v = runEnd2 recs i⌝ *
    Assn.list rp recs.flatten

theorem findRunEnd2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some findRunEnd2) :
    Meets w p f ((findRunEnd2Spec w).withCost fun x _ =>
      95 * (runEnd2 x.1 x.2 - x.2 + 1) + 55) := by
  sep_enter ⟨recs, i⟩ with hU hi hrp hw3
  have hfl : recs.flatten.length = recs.length * 3 := hU.length_flatten
  wr_set a := (recs.getD i []).getD 0 0
  wr_set b := (recs.getD i []).getD 1 0
  wr_set kd := (recs.getD i []).getD 2 0 % 3
  have he_def : runEnd2.go recs a b kd i = runEnd2 recs i := rfl
  have hbd := runEnd2_go_bounds recs a b kd i (by wr_omega)
  rw [he_def] at hbd
  wr_set e := runEnd2 recs i
  sep_step -- base
  sep_step with ha_v; rw [flatten_getElem_rec_eq hU i 0 (by wr_omega) hi (by wr_omega)] at ha_v; subst ha_v
  sep_step with hb_v; rw [flatten_getElem_rec_eq hU i 1 (by wr_omega) hi (by wr_omega)] at hb_v; subst hb_v
  sep_step with hkd_v; rw [flatten_getElem_rec_eq hU i 2 (by wr_omega) hi (by wr_omega)] at hkd_v; subst hkd_v
  sep_step; sep_step
  sep_while (fun st : ℕ × ℕ => (⟨[rp, recs.length, i, base, a, b, kd, st.1, st.2, 0, 0, 0, 0],
      i ≤ st.1 ∧ st.1 ≤ e ∧ ¬ 2 ≤ st.2 ∧ (st.2 = 0 → st.1 = e),
      85 * (e - st.1 + st.2) + 15, [Assn.list rp recs.flatten]⟩ : SInv))
    (fun st => e - st.1 + st.2) from (i, 1) with ⟨j, go⟩
  · have hgo1 : go = 1 := by wr_omega
    subst hgo1
    sep_step -- if j < nRec
    · sep_step -- p
      sep_step; rw [flatten_getElem_rec_eq hU j 0 (by wr_omega) hcond_1 (by wr_omega)] at hx0; subst hx0
      sep_step; rw [flatten_getElem_rec_eq hU j 1 (by wr_omega) hcond_1 (by wr_omega)] at hx1; subst hx1
      sep_step; rw [flatten_getElem_rec_eq hU j 2 (by wr_omega) hcond_1 (by wr_omega)] at hk2; subst hk2
      sep_step
      · sep_step
        · sep_step
          · have hje_ne : j ≠ e := by
              intro hEq; subst hEq
              rcases hbd.2.2.2 with h1 | h2
              · wr_omega
              · exact h2 ⟨hcond_2, hcond_3, hcond_4⟩
            sep_run
          · have hje : j = e := by
              by_contra hne; have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_4 this.2.2
            sep_run
        · have hje : j = e := by
            by_contra hne; have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_3 this.2.1
          sep_run
      · have hje : j = e := by
          by_contra hne; have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_2 this.1
        sep_run
    · have hje : j = e := by wr_omega
      sep_run
  · have hje : j = e := by wr_omega
    subst hje; sep_step

/-- Find `runEnd10 recs i` for a width-2 record table `recs` at `i < nRec`. -/
wram_def findRunEnd10 (recs, nRec, i) {
  base := i + i
  u := mem[recs + base]
  kd := mem[recs + base + 1] % 3
  j := i
  go := 1
  while go == 1 {
    if j < nRec {
      p := j + j
      x0 := mem[recs + p]
      k2 := mem[recs + p + 1] % 3
      if x0 == u {
        if k2 == kd { j := j + 1 } else { go := 0 }
      } else { go := 0 }
      p := 0; x0 := 0; k2 := 0
    } else { go := 0 }
  }
  return j
}

def findRunEnd10Spec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun (recs, i) args => ⨆ rp : ℕ,
    ⌜args = [rp, recs.length, i] ∧ Uniform 2 recs ∧ i < recs.length ∧
      rp + 2 * recs.length + 2 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten
  post := fun (recs, i) args v => ⨆ rp : ℕ,
    ⌜args = [rp, recs.length, i] ∧ v = runEnd10 recs i⌝ *
    Assn.list rp recs.flatten

theorem findRunEnd10_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some findRunEnd10) :
    Meets w p f ((findRunEnd10Spec w).withCost fun x _ =>
      70 * (runEnd10 x.1 x.2 - x.2 + 1) + 50) := by
  sep_enter ⟨recs, i⟩ with hU hi hrp hw3
  have hfl : recs.flatten.length = recs.length * 2 := hU.length_flatten
  wr_set u := (recs.getD i []).getD 0 0
  wr_set kd := (recs.getD i []).getD 1 0 % 3
  have he_def : runEnd10.go recs u kd i = runEnd10 recs i := rfl
  have hbd := runEnd10_go_bounds recs u kd i (by wr_omega)
  rw [he_def] at hbd
  wr_set e := runEnd10 recs i
  sep_step -- base
  sep_step with hu_v; rw [flatten_getElem_rec_eq hU i 0 (by wr_omega) hi (by wr_omega)] at hu_v; subst hu_v
  sep_step with hkd_v; rw [flatten_getElem_rec_eq hU i 1 (by wr_omega) hi (by wr_omega)] at hkd_v; subst hkd_v
  sep_step; sep_step
  sep_while (fun st : ℕ × ℕ => (⟨[rp, recs.length, i, i + i, u, kd, st.1, st.2, 0, 0, 0],
      i ≤ st.1 ∧ st.1 ≤ e ∧ ¬ 2 ≤ st.2 ∧ (st.2 = 0 → st.1 = e),
      60 * (e - st.1 + st.2) + 15, [Assn.list rp recs.flatten]⟩ : SInv))
    (fun st => e - st.1 + st.2) from (i, 1) with ⟨j, go⟩
  · have hgo1 : go = 1 := by wr_omega
    subst hgo1
    sep_step -- if j < nRec
    · sep_step -- p
      sep_step; rw [flatten_getElem_rec_eq hU j 0 (by wr_omega) hcond_1 (by wr_omega)] at hx0; subst hx0
      sep_step; rw [flatten_getElem_rec_eq hU j 1 (by wr_omega) hcond_1 (by wr_omega)] at hk2; subst hk2
      sep_step
      · sep_step
        · have hje_ne : j ≠ e := by
            intro hEq; subst hEq
            rcases hbd.2.2.2 with h1 | h2
            · wr_omega
            · exact h2 ⟨hcond_2, hcond_3⟩
          sep_run
        · have hje : j = e := by
            by_contra hne; have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_3 this.2
          sep_run
      · have hje : j = e := by
          by_contra hne; have := hbd.2.2.1 j (by wr_omega) (by wr_omega); exact hcond_2 this.1
        sep_run
    · have hje : j = e := by wr_omega
      sep_run
  · have hje : j = e := by wr_omega
    subst hje; sep_step

/-! ## Section 4: Pass-1 expansion-dart extractors (`extractC2Darts`, `appendBufDarts`, `extractC10Loops`) -/

/-- Prefix of `scanC2Darts` up to index `i` (used as loop invariant for `extractC2Darts`). -/
private lemma scanC2Darts_eq_cons_or_step {recs : List (List ℕ)} {i curD : ℕ} (hi : i < recs.length) :
    scanC2Darts recs i curD =
      if (recs.getD i []).getD 2 0 % 3 = 0 then
        scanC2Darts recs (i + 1) ((recs.getD i []).getD 2 0 / 3)
      else
        curD :: scanC2Darts recs (runEnd2 recs i) curD := by
  conv_lhs => unfold scanC2Darts
  simp only [hi, ↓reduceDIte]

/-- Extract `scanC2Darts recs 0 0` into `dst`, returning its length (`= plan.cells2.length`). -/
wram_def extractC2Darts (run2P : ℕ) (recs, nRec, dst) {
  i := 0
  curD := 0
  cnt := 0
  while i < nRec {
    tg := mem[recs + i + i + i + 2]
    if tg % 3 == 0 {
      curD := tg / 3
      i := i + 1
    } else {
      mem[dst + cnt] := curD
      cnt := cnt + 1
      i := run2P(recs, nRec, i)
    }
    tg := 0
  }
  return cnt
}

def extractC2DartsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun recs args => ⨆ (rp : ℕ) (dst : ℕ),
    ⌜args = [rp, recs.length, dst] ∧ Uniform 3 recs ∧
      rp + 3 * recs.length + 3 < 2 ^ w ∧ dst + recs.length + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.free dst recs.length
  post := fun recs args v => ⨆ (rp : ℕ) (dst : ℕ),
    let ds := scanC2Darts recs 0 0
    ⌜args = [rp, recs.length, dst] ∧ v = ds.length ∧ ds.length ≤ recs.length⌝ *
    Assn.list rp recs.flatten * Assn.list dst ds * Assn.free (dst + ds.length) (recs.length - ds.length)

theorem extractC2Darts_meets {w : ℕ} {p : Program} {f run2P : ℕ}
    (hproc : p.procs[f]? = some (extractC2Darts run2P))
    (hrun2 : Meets w p run2P ((findRunEnd2Spec w).withCost fun x _ =>
      95 * (runEnd2 x.1 x.2 - x.2 + 1) + 55)) :
    Meets w p f ((extractC2DartsSpec w).withCost fun recs _ => 330 * recs.length + 40) := by
  sep_enter recs with hU hrp hdst hw3
  have hfl : recs.flatten.length = recs.length * 3 := hU.length_flatten
  wr_set allDs := scanC2Darts recs 0 0
  sep_apply (show Assn.free dst recs.length =
      Assn.list dst ([] : List ℕ) * Assn.free (dst + ([] : List ℕ).length) (recs.length - ([] : List ℕ).length) by simp)
  sep_step; sep_step; sep_step -- i, curD, cnt
  sep_while (fun st : ℕ × ℕ × List ℕ =>
      (⟨[rp, recs.length, dst, st.1, st.2.1, st.2.2.length, 0],
        st.1 ≤ recs.length ∧ st.2.2 ++ scanC2Darts recs st.1 st.2.1 = allDs ∧
          st.2.2.length + (recs.length - st.1) ≤ recs.length,
        310 * (recs.length - st.1) + 20,
        [Assn.list rp recs.flatten, Assn.list dst st.2.2,
         Assn.free (dst + st.2.2.length) (recs.length - st.2.2.length)]⟩ : SInv))
    (fun st => recs.length - st.1) from (0, 0, []) with ⟨i, curD, acc⟩
  · sep_step
    rw [flatten_getElem_rec_eq hU i 2 (by wr_omega) hcond (by wr_omega)] at htg; subst htg
    sep_step -- if tg % 3 == 0
    · have hsc := scanC2Darts_eq_cons_or_step (curD := curD) hcond
      rw [ite_pos'' hcond_1] at hsc
      sep_run
      subst hcurD_1; rw [← hsc]; exact hinv_1
    · have hsc := scanC2Darts_eq_cons_or_step (curD := curD) hcond
      rw [ite_neg'' hcond_1] at hsc
      have hgt := runEnd2_gt hcond
      have hsp1 :
          Assn.free (dst + acc.length) (recs.length - acc.length) =
          (dst + acc.length ↦ 0) * Assn.free (dst + (acc.length + 1)) (recs.length - (acc.length + 1)) := by
        have h1 := free_split_add2 (dst + acc.length) 1 (recs.length - (acc.length + 1))
        rw [show recs.length - acc.length = 1 + (recs.length - (acc.length + 1)) by wr_omega, h1]
        change (Assn.list (dst + acc.length) [0]) * _ = _
        simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]
      sep_apply hsp1
      sep_step; sep_step -- mem[dst + cnt] := curD
      sep_step; sep_step -- cnt := cnt + 1
      have hcat : Assn.list dst acc * (dst + acc.length ↦ curD) = Assn.list dst (acc ++ [curD]) := by
        rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one]
      sep_apply hcat
      have hfree_eq :
          Assn.free (dst + (acc.length + 1)) (recs.length - (acc.length + 1)) =
          Assn.free (dst + (acc ++ [curD]).length) (recs.length - (acc ++ [curD]).length) := by simp
      sep_apply hfree_eq
      sep_step from (recs, i) -- run2P
      sep_run
      rw [List.append_assoc, List.singleton_append, ← hsc]; exact hinv_1
  · have hi_eq : i = recs.length := by wr_omega
    subst hi_eq
    have hnil : scanC2Darts recs recs.length curD = [] := by unfold scanC2Darts; simp
    have hacc : acc = allDs := by rwa [hnil, List.append_nil] at hinv_1
    subst hacc
    have hle_all : allDs.length ≤ recs.length := by wr_omega
    sep_step

/-- Append `(List.range nB).map (bufDart P_0)` into `dst` (length `nB`). -/
wram_def appendBufDarts (p0Off, p0Rot, nB, dst) {
  for u in 0 .. nB {
    s0 := mem[p0Off + u]
    mem[dst + u] := mem[p0Rot + s0]
    s0 := 0
  }
  return 0
}

def appendBufDartsSpec (w : ℕ) : Spec PosRot where
  pre := fun P_0 args => ⨆ (p0Off : ℕ) (p0Rot : ℕ) (dst : ℕ),
    ⌜args = [p0Off, p0Rot, P_0.n, dst] ∧ P_0.IsValid ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ dst + P_0.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten * Assn.free dst P_0.n
  post := fun P_0 args v => ⨆ (p0Off : ℕ) (p0Rot : ℕ) (dst : ℕ),
    ⌜args = [p0Off, p0Rot, P_0.n, dst] ∧ v = 0⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dst ((List.range P_0.n).map (bufDart P_0))

theorem appendBufDarts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some appendBufDarts) :
    Meets w p f ((appendBufDartsSpec w).withCost fun P_0 _ => 70 * P_0.n + 30) := by
  sep_enter P_0 with hP0 hpO hpR hdst hw1
  have hflat := posRot_flatten_eq_targets hP0
  have hstart := posRot_start_eq_two_m hP0
  have hlo : (posRotOffsets P_0).length = P_0.n + 1 := length_offsets P_0.n _
  have hlt : P_0.rot.flatten.length = 2 * P_0.m := by rw [hflat, length_targets, hstart]
  sep_apply (show Assn.free dst P_0.n =
      Assn.list dst ((List.range 0).map (bufDart P_0)) * Assn.free (dst + 0) (P_0.n - 0) by simp)
  sep_for fun u =>
    ⟨[p0Off, p0Rot, P_0.n, dst, u, 0], u ≤ P_0.n, 55 * (P_0.n - u) + 15,
      [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
       Assn.list dst ((List.range u).map (bufDart P_0)),
       Assn.free (dst + u) (P_0.n - u)]⟩
  · have hdeg := hP0.deg_pos u hhi
    have hO0 : (posRotOffsets P_0)[u]'(by wr_omega) = start (fun v => P_0.rot.getD v []) u := by
      rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
    have hmono : start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length ≤ 2 * P_0.m := by
      rw [← start_succ, ← hstart]; exact start_mono _ (by wr_omega)
    have hbd : P_0.rot.flatten[start (fun v => P_0.rot.getD v []) u]'(by wr_omega) = bufDart P_0 u := by
      rw [← List.getD_eq_getElem _ 0, hflat, show start (fun v => P_0.rot.getD v []) u =
        start (fun v => P_0.rot.getD v []) u + 0 by wr_omega, targets_getD hhi hdeg]; rfl
    have hsp1 : Assn.free (dst + u) (P_0.n - u) = (dst + u ↦ 0) * Assn.free (dst + (u + 1)) (P_0.n - (u + 1)) := by
      have h1 := free_split_add2 (dst + u) 1 (P_0.n - (u + 1))
      rw [show P_0.n - u = 1 + (P_0.n - (u + 1)) by wr_omega, h1]
      change (Assn.list (dst + u) [0]) * _ = _
      simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]
    sep_apply hsp1
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step -- write
    rw [hbd]
    have hcat : Assn.list dst ((List.range u).map (bufDart P_0)) * (dst + u ↦ bufDart P_0 u) =
        Assn.list dst ((List.range (u + 1)).map (bufDart P_0)) := by
      rw [List.range_succ, List.map_append, List.map_singleton, Assn.list_append,
        List.length_map, List.length_range, Assn.list_cons, Assn.list_nil, mul_one]
    sep_apply hcat
    sep_run
  · sep_apply (show Assn.free (dst + P_0.n) (P_0.n - P_0.n) = 1 by rw [Nat.sub_self]; simp [Assn.free])
    sep_step

private lemma scanC10Anch_eq_cons {recs : List (List ℕ)} {i : ℕ} (hi : i < recs.length) :
    scanC10Anch recs i = (recs.getD i []).getD 0 0 :: scanC10Anch recs (runEnd10 recs i) := by
  conv_lhs => unfold scanC10Anch
  simp only [hi, ↓reduceDIte]

/-- Extract `(scanC10Anch recs 0).map (bufDart P_0)` (`= diskLoopDarts P_0 plan`) into `dst`,
returning its length (`= plan.cells10.length`). -/
wram_def extractC10Loops (run10P : ℕ) (recs, nRec, p0Off, p0Rot, dst) {
  i := 0
  cnt := 0
  while i < nRec {
    u := mem[recs + i + i]
    s0 := mem[p0Off + u]
    mem[dst + cnt] := mem[p0Rot + s0]
    cnt := cnt + 1
    i := run10P(recs, nRec, i)
    u := 0; s0 := 0
  }
  return cnt
}

def extractC10LoopsSpec (w : ℕ) : Spec (PosRot × List (List ℕ)) where
  pre := fun (P_0, recs) args => ⨆ (rp : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (dst : ℕ),
    ⌜args = [rp, recs.length, p0Off, p0Rot, dst] ∧ P_0.IsValid ∧ Uniform 2 recs ∧
      (∀ r ∈ recs, r.getD 0 0 < P_0.n) ∧
      rp + 2 * recs.length + 2 < 2 ^ w ∧ p0Off + P_0.n + 1 < 2 ^ w ∧
      p0Rot + 2 * P_0.m < 2 ^ w ∧ dst + recs.length + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list p0Off (posRotOffsets P_0) *
    Assn.list p0Rot P_0.rot.flatten * Assn.free dst recs.length
  post := fun (P_0, recs) args v => ⨆ (rp : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (dst : ℕ),
    let ls := (scanC10Anch recs 0).map (bufDart P_0)
    ⌜args = [rp, recs.length, p0Off, p0Rot, dst] ∧ v = ls.length ∧ ls.length ≤ recs.length⌝ *
    Assn.list rp recs.flatten * Assn.list p0Off (posRotOffsets P_0) *
    Assn.list p0Rot P_0.rot.flatten *
    Assn.list dst ls * Assn.free (dst + ls.length) (recs.length - ls.length)

theorem extractC10Loops_meets {w : ℕ} {p : Program} {f run10P : ℕ}
    (hproc : p.procs[f]? = some (extractC10Loops run10P))
    (hrun10 : Meets w p run10P ((findRunEnd10Spec w).withCost fun x _ =>
      70 * (runEnd10 x.1 x.2 - x.2 + 1) + 50)) :
    Meets w p f ((extractC10LoopsSpec w).withCost fun x _ => 280 * x.2.length + 40) := by
  sep_enter ⟨P_0, recs⟩ with hP0 hU hkeys hrp hpO hpR hdst hw3
  have hfl : recs.flatten.length = recs.length * 2 := hU.length_flatten
  have hflat := posRot_flatten_eq_targets hP0
  have hstart := posRot_start_eq_two_m hP0
  have hlo : (posRotOffsets P_0).length = P_0.n + 1 := length_offsets P_0.n _
  have hlt : P_0.rot.flatten.length = 2 * P_0.m := by rw [hflat, length_targets, hstart]
  wr_set allLs := (scanC10Anch recs 0).map (bufDart P_0)
  sep_apply (show Assn.free dst recs.length =
      Assn.list dst ([] : List ℕ) * Assn.free (dst + ([] : List ℕ).length) (recs.length - ([] : List ℕ).length) by simp)
  sep_step; sep_step -- i, cnt
  sep_while (fun st : ℕ × List ℕ =>
      (⟨[rp, recs.length, p0Off, p0Rot, dst, st.1, st.2.length, 0, 0],
        st.1 ≤ recs.length ∧ st.2 ++ (scanC10Anch recs st.1).map (bufDart P_0) = allLs ∧
          st.2.length + (recs.length - st.1) ≤ recs.length,
        260 * (recs.length - st.1) + 20,
        [Assn.list rp recs.flatten, Assn.list p0Off (posRotOffsets P_0),
         Assn.list p0Rot P_0.rot.flatten, Assn.list dst st.2,
         Assn.free (dst + st.2.length) (recs.length - st.2.length)]⟩ : SInv))
    (fun st => recs.length - st.1) from (0, []) with ⟨i, acc⟩
  · have hu_lt : (recs.getD i []).getD 0 0 < P_0.n := by
      rw [List.getD_eq_getElem _ _ hcond]; exact hkeys _ (List.getElem_mem hcond)
    have hdeg := hP0.deg_pos _ hu_lt
    have hO0 : (posRotOffsets P_0)[(recs.getD i []).getD 0 0]'(by wr_omega) =
        start (fun v => P_0.rot.getD v []) ((recs.getD i []).getD 0 0) := by
      rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
    have hmono : start (fun v => P_0.rot.getD v []) ((recs.getD i []).getD 0 0) +
        (P_0.rot.getD ((recs.getD i []).getD 0 0) []).length ≤ 2 * P_0.m := by
      rw [← start_succ, ← hstart]; exact start_mono _ (by wr_omega)
    have hbd : P_0.rot.flatten[start (fun v => P_0.rot.getD v []) ((recs.getD i []).getD 0 0)]'(by wr_omega) =
        bufDart P_0 ((recs.getD i []).getD 0 0) := by
      rw [← List.getD_eq_getElem _ 0, hflat,
        show start (fun v => P_0.rot.getD v []) ((recs.getD i []).getD 0 0) =
          start (fun v => P_0.rot.getD v []) ((recs.getD i []).getD 0 0) + 0 by wr_omega,
        targets_getD hu_lt hdeg]; rfl
    have hgt := runEnd10_gt hcond
    have hsc := scanC10Anch_eq_cons hcond
    have hsp1 :
        Assn.free (dst + acc.length) (recs.length - acc.length) =
        (dst + acc.length ↦ 0) * Assn.free (dst + (acc.length + 1)) (recs.length - (acc.length + 1)) := by
      have h1 := free_split_add2 (dst + acc.length) 1 (recs.length - (acc.length + 1))
      rw [show recs.length - acc.length = 1 + (recs.length - (acc.length + 1)) by wr_omega, h1]
      change (Assn.list (dst + acc.length) [0]) * _ = _
      simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]
    sep_apply hsp1
    sep_step
    rw [flatten_getElem_rec_eq hU i 0 (by wr_omega) hcond (by wr_omega)] at hu; subst hu
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step -- write
    rw [hbd]
    have hcat : Assn.list dst acc * (dst + acc.length ↦ bufDart P_0 ((recs.getD i []).getD 0 0)) =
        Assn.list dst (acc ++ [bufDart P_0 ((recs.getD i []).getD 0 0)]) := by
      rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one]
    sep_apply hcat
    have hfree_eq :
        Assn.free (dst + (acc.length + 1)) (recs.length - (acc.length + 1)) =
        Assn.free (dst + (acc ++ [bufDart P_0 ((recs.getD i []).getD 0 0)]).length)
          (recs.length - (acc ++ [bufDart P_0 ((recs.getD i []).getD 0 0)]).length) := by simp
    sep_apply hfree_eq
    sep_step -- cnt := cnt + 1
    sep_step from (recs, i) -- run10P
    sep_run
    rw [List.append_assoc, List.singleton_append, ← List.map_cons, ← hsc]; exact hinv_1
  · have hi_eq : i = recs.length := by wr_omega
    subst hi_eq
    have hnil : scanC10Anch recs recs.length = [] := by unfold scanC10Anch; simp
    have hacc : acc = allLs := by rwa [hnil, List.map_nil, List.append_nil] at hinv_1
    subst hacc
    have hle_all : allLs.length ≤ recs.length := by wr_omega
    sep_step

end MinorDecomp
