module

public import MinorDecomp.Lean.UpWLRefineMath
public import MinorDecomp.Lean.UpWLShift
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of Korhonen's Lemma 10.1 on one class

The program `kpRefOne` runs the program of Lemma 9.6 (`pwPart`) with `kk = k` on one class `C`,
which sits at place `st` of the array at `aP`, and moves the ends of the parts (`kpShift`), so
that they count from the start of the array. The ends are written at place `g` of the array at
`foP`. The work arrays `F`, `T` and `stk` may be longer than `C`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph DownWL

/-- The input of `kpRefOne`: the store, the class `C` with the words `X` before it and `Y` after
it, the ends `P` before place `g` and the words `Z` after them, the work arrays, the bound `r` on
the ranks and the number `NB` of work areas. -/
structure KpOneIn where
  L : HGLayout
  S : HGState
  X : List ℕ
  C : List ℕ
  Y : List ℕ
  P : List ℕ
  Z : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  r : ℕ
  NB : ℕ

wram_def kpRefOne (partP shiftP : ℕ)
    (descP, aP, st, n, k, fP, tP, stP, foP, g, hP, sI, sQ, b) {
  a1 := aP + st
  o := foP + g
  cnt := partP(descP, a1, n, k, fP, tP, stP, o, hP, sI, sQ, b)
  x := shiftP(o, cnt, st)
  return cnt
}

/-- The spec of `kpRefOne`. The post gives the parts `D` of `C` of Lemma 9.6 run with `kk = k`;
`D.flatten` replaces `C` in the array, and the ends of the parts, counted from the start of the
array, follow `P`. -/
@[expose] def kpRefOneSpec (w : ℕ) : Spec KpOneIn where
  pre := fun x args => ⨆ (aP : ℕ) (k : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (foP : ℕ) (hP : ℕ)
      (sI : ℕ) (sQ : ℕ) (b : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
    ⌜args = [x.L.descP, aP, x.X.length, x.C.length, k, fP, tP, stP, foP, x.P.length, hP, sI, sQ,
        b] ∧ PwCtx w x.L x.S x.C x.r sI sQ ∧ x.C ≠ [] ∧
      2 * 2 ^ x.S.toHGraph.lam x.C.toFinset ≤ x.NB ∧
      x.C.length ≤ x.F.length ∧ x.C.length ≤ x.T.length ∧ x.C.length ≤ x.stk.length ∧
      x.C.length ≤ x.Z.length ∧
      aP + (x.X.length + x.C.length + x.Y.length) < 2 ^ w ∧ fP + x.F.length < 2 ^ w ∧
      tP + x.T.length < 2 ^ w ∧ stP + x.stk.length < 2 ^ w ∧
      foP + (x.P.length + x.Z.length) < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
      b + x.NB * pwBlk sI sQ < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP (x.X ++ (x.C ++ x.Y)) * Assn.list fP x.F * Assn.list tP x.T *
    Assn.list stP x.stk * Assn.list foP (x.P ++ x.Z) * (hP ↦ s0) * (hP + 1 ↦ s1) *
    (hP + 2 ↦ s2) * (hP + 3 ↦ s3) * Assn.tank b (x.NB * pwBlk sI sQ)
  post := fun x args v => ⨆ (aP : ℕ) (k : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (foP : ℕ) (hP : ℕ)
      (sI : ℕ) (sQ : ℕ) (b : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (D : List (List ℕ))
      (F' : List ℕ) (T' : List ℕ) (stk' : List ℕ) (Z' : List ℕ),
    ⌜args = [x.L.descP, aP, x.X.length, x.C.length, k, fP, tP, stP, foP, x.P.length, hP, sI, sQ,
        b] ∧ v = D.length ∧ D.flatten.Perm x.C ∧ (∀ E ∈ D, E ≠ []) ∧
      (∀ E ∈ D, x.S.toHGraph.IsKWellLinked k E.toFinset) ∧
      (∀ E ∈ D, x.S.toHGraph.lam E.toFinset ≤ x.S.toHGraph.lam x.C.toFinset) ∧
      pwWeight x.S.toHGraph D ≤ 2 ^ x.S.toHGraph.lam x.C.toFinset ∧
      (∀ E ∈ D, x.S.toHGraph.IsLinkedInto (x.S.toHGraph.compl E.toFinset)
        (x.S.toHGraph.compl x.C.toFinset)) ∧
      pwBig x.S.toHGraph k D ≤ 1 ∧
      F'.length = x.F.length ∧ T'.length = x.T.length ∧ stk'.length = x.stk.length ∧
      D.length + Z'.length = x.Z.length⌝ *
    hgAssn x.L x.S * Assn.list aP (x.X ++ (D.flatten ++ x.Y)) * Assn.list fP F' *
    Assn.list tP T' * Assn.list stP stk' *
    Assn.list foP (x.P ++ (pwEnds x.X.length D ++ Z')) * (hP ↦ s0) * (hP + 1 ↦ s1) *
    (hP + 2 ↦ s2) * (hP + 3 ↦ s3)

/-- The cost of `kpRefOne`: Lemma 9.6 on `C`, and the move of at most `|C|` ends. -/
@[expose] def kpRefOneCost (β r n : ℕ) : ℕ := pwPartCost β r n + 30 * n + 60

set_option maxHeartbeats 4000000 in
theorem kpRefOne_meets {w : ℕ} {p : Program} {f partP shiftP : ℕ}
    (hp : p.procs[f]? = some (kpRefOne partP shiftP))
    (hpart : Meets w p partP ((pwPartSpec w).withCost fun x _ =>
      pwPartCost (x.S.toHGraph.lam x.A.toFinset) x.r x.A.length))
    (hshift : Meets w p shiftP ((kpShiftSpec w).withCost fun x _ => 30 * x.2.1 + 20)) :
    Meets w p f ((kpRefOneSpec w).withCost fun x _ =>
      kpRefOneCost (x.S.toHGraph.lam x.C.toFinset) x.r x.C.length) := by
  sep_enter ⟨L, S, X, C, Y, P, Z, F, T, stk, r, NB⟩
    with hctx hCne hNB hF hT hstk hZ haP hfP htP hstP hfoP hhP hb
  sep_step
  sep_step
  -- the class `C` and the slices of the work arrays
  sep_apply (Assn.list_append aP X (C ++ Y))
  sep_apply (Assn.list_append (aP + X.length) C Y)
  sep_apply (Assn.list_append foP P Z)
  sep_apply (list_split (foP + P.length) (xs := Z) (h := C.length) hZ)
  sep_apply (list_split fP (xs := F) (h := C.length) hF)
  sep_apply (list_split tP (xs := T) (h := C.length) hT)
  sep_apply (list_split stP (xs := stk) (h := C.length) hstk)
  have hFl : (F.take C.length).length = C.length := by simp; wr_omega
  have hTl : (T.take C.length).length = C.length := by simp; wr_omega
  have hsl : (stk.take C.length).length = C.length := by simp; wr_omega
  have hZl : (Z.take C.length).length = C.length := by simp; wr_omega
  have ha1 : aP + X.length + C.length < 2 ^ w := by wr_omega
  have hf1 : fP + C.length < 2 ^ w := by wr_omega
  have ht1 : tP + C.length < 2 ^ w := by wr_omega
  have hs1 : stP + C.length < 2 ^ w := by wr_omega
  have ho1 : foP + P.length + C.length < 2 ^ w := by wr_omega
  sep_step from (⟨L, S, C, r, NB⟩ : PwPartIn)
  have hperm : D.flatten.Perm C := by assumption
  have hDne : ∀ E ∈ D, E ≠ [] := by assumption
  have hot : o_1.take D.length = pwEnds 0 D := by assumption
  have hol : o_1.length = C.length := by assumption
  have hF1 : F_1.length = C.length := by assumption
  have hT1 : T_1.length = C.length := by assumption
  have hs1' : stk_1.length = C.length := by assumption
  have hDl := kp_length_le_flatten hDne
  have hDf : D.flatten.length = C.length := hperm.length_eq
  have hsx : ∀ y ∈ o_1.take D.length, y + X.length < 2 ^ w := by
    rw [hot]; intro y hy; have := pwEnds_le 0 D y hy; wr_omega
  have hcw : D.length + 1 < 2 ^ w := by have := hctx.w1; wr_omega
  have hDo : D.length ≤ o_1.length := by wr_omega
  sep_step from (o_1, D.length, X.length)
  have hmap : (o_1.map (· + X.length)).take D.length = pwEnds X.length D := by
    rw [← List.map_take, hot, pwEnds_shift, Nat.zero_add]
  sep_apply (show Assn.list (foP + P.length)
      ((o_1.map (· + X.length)).take D.length ++ o_1.drop D.length) =
      Assn.list (foP + P.length) (pwEnds X.length D ++ o_1.drop D.length) by rw [hmap])
  sep_apply (list_join (aP + X.length) (xs := D.flatten) (ys := Y) hDf)
  sep_apply (Assn.list_append aP X (D.flatten ++ Y)).symm
  sep_apply (list_join (foP + P.length) (xs := pwEnds X.length D ++ o_1.drop D.length)
    (ys := Z.drop C.length) (h := C.length) (by simp; wr_omega))
  sep_apply (show Assn.list foP P * Assn.list (foP + P.length)
      ((pwEnds X.length D ++ o_1.drop D.length) ++ Z.drop C.length) =
      Assn.list foP (P ++ (pwEnds X.length D ++ (o_1.drop D.length ++ Z.drop C.length))) by
    rw [Assn.list_append foP P, List.append_assoc])
  sep_apply (list_join fP (xs := F_1) (ys := F.drop C.length) hF1)
  sep_apply (list_join tP (xs := T_1) (ys := T.drop C.length) hT1)
  sep_apply (list_join stP (xs := stk_1) (ys := stk.drop C.length) hs1')
  have hZ' : D.length + (o_1.drop D.length ++ Z.drop C.length).length = Z.length := by
    simp; wr_omega
  have hF' : (F_1 ++ F.drop C.length).length = F.length := by simp; wr_omega
  have hT' : (T_1 ++ T.drop C.length).length = T.length := by simp; wr_omega
  have hs' : (stk_1 ++ stk.drop C.length).length = stk.length := by simp; wr_omega
  sep_run
  all_goals unfold kpRefOneCost; wr_omega

end MinorDecomp
