module

public import MinorDecomp.Lean.DownWLPartState
public import MinorDecomp.Lean.DownWLPartSplit
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# One test of Lemma 9.6

The program of Lemma 9.6 keeps the parts `D ++ P` of `A` as segments of one array, with a stack
of the ends of the parts of `P` and an output array of the ends of the parts of `D`
(`DownWLPartState.lean`). Four state words hold the height of the stack, the cursor
`d = |D.flatten|`, the number `|D|` of finished parts, and the next free work area.

`pwTest` tests the first part `C` of `P` with Lemma 7.2 (`lsWl`), on a fresh work area. If `C`
is not well-linked, Lemma 7.2 flags one side `B₁` of a split with `λ(B₁), λ(B₂) < λ(C)`;
`pwSplit` puts `B₁` first in the segment of `C`, and the end of `B₁` goes on the stack. Else `C`
is well-linked (as `λ(C) ≤ λ(A) ≤ k`), so it moves to `D`: its end goes to the output and off the
stack. Both cases keep the invariant `PwInv` and lower the measure `pwMeasure`. The cost of a
test is at most `pwTestCost` (`pwTest_meets`), which does not depend on the part.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace DownWL

/-- The facts about the input of Lemma 9.6 that every test uses: the store is valid, `A` lists
distinct hyperedges of `G` of at most `r` vertices, the sums of `A` are at most `sI` and `sQ`,
and the numbers that Lemma 7.2 handles are words. -/
structure PwCtx (w : ℕ) (L : HGLayout) (S : HGState) (A : List ℕ) (r sI sQ : ℕ) : Prop where
  valid : S.Valid
  nodup : A.Nodup
  sub : ∀ e ∈ A, e ∈ S.toHGraph.edges
  rank : ∀ e ∈ A, (S.toHGraph.inc e).card ≤ r
  sumInc : lsSumInc S.toHGraph A ≤ sI
  sumSq : lsSumSq S.toHGraph A ≤ sQ
  w1 : A.length + sI + 2 < 2 ^ w
  w2 : 23 < 2 ^ w
  wDesc : L.descP + 13 < 2 ^ w
  wvD : L.vDegP + S.capV < 2 ^ w
  wvM : L.vMarkP + S.capV < 2 ^ w
  weH : L.eIncHeadP + S.capE < 2 ^ w
  wiV : L.incVP + S.capI < 2 ^ w
  weiN : L.eiNextP + S.capI < 2 ^ w

/-- The input of one test: the store, the set `A`, the parts `D` and `C :: P`, the bound `r` on
the ranks, the number `m` of work areas left, and the address `b` of the next one. -/
structure PwTestIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  D : List (List ℕ)
  C : List ℕ
  P : List (List ℕ)
  r : ℕ
  m : ℕ
  b : ℕ

/-- The cost of one test. -/
@[expose] def pwTestCost (β r n : ℕ) : ℕ := pwWlBound β r n + 100 * n + 300

/-- One test of Lemma 9.6 on the first part of `P`. It returns the new height of the stack. -/
wram_def pwTest (lsWlP splitP : ℕ) (descP, aP, n, kk, fP, tP, stP, outP, hP, sI, sQ) {
  sp := mem[hP]
  d := mem[hP + 1]
  h := mem[hP + 2]
  b := mem[hP + 3]
  top := mem[stP + sp - 1]
  len := top - d
  segP := aP + d
  gBuf := b + 2
  q2 := sQ + sQ
  vOut := gBuf + 2 + q2
  bdOut := vOut + sI
  tk := bdOut + sI
  r := lsWlP(descP, segP, len, vOut, bdOut, b, gBuf, tk, kk, fP)
  nb := b + 23 * sI + 6 * sQ + 10
  mem[hP + 3] := nb
  if r == 1 {
    c := splitP(segP, len, fP, tP)
    mid := d + c
    mem[stP + sp] := mid
    nsp := sp + 1
    mem[hP] := nsp
    return nsp
  } else {
    mem[outP + h] := top
    mem[hP + 2] := h + 1
    mem[hP + 1] := top
    nsp := sp - 1
    mem[hP] := nsp
    return nsp
  }
}

/-- `pwTest` makes no random choice. -/
theorem pwTest_noRand (lsWlP splitP : ℕ) :
    (pwTest lsWlP splitP).NoRand := by
  wram_no_rand

/-- The spec of `pwTest`. The pre holds the invariant `PwInv` with the parts `D` and `C :: P`,
the stack and the output, the state words, and a tank of `m ≥ 1` work areas at `b`. The post
holds the invariant for new parts `D'` and `P'` of smaller measure, with one work area less. -/
@[expose] def pwTestSpec (w : ℕ) : Spec PwTestIn where
  pre := fun x args =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (kk : ℕ)
      (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ),
      ⌜args = [x.L.descP, aP, x.A.length, kk, fP, tP, stP, outP, hP, sI, sQ] ∧
        PwCtx w x.L x.S x.A x.r sI sQ ∧ PwInv x.S.toHGraph kk x.A x.D (x.C :: x.P) ∧ 1 ≤ x.m ∧
        F.length = x.A.length ∧ T.length = x.A.length ∧ stk.length = x.A.length ∧
        o.length = x.A.length ∧
        stk.take (x.P.length + 1) = (pwEnds x.D.flatten.length (x.C :: x.P)).reverse ∧
        o.take x.D.length = pwEnds 0 x.D ∧
        aP + x.A.length < 2 ^ w ∧ fP + x.A.length < 2 ^ w ∧ tP + x.A.length < 2 ^ w ∧
        stP + x.A.length < 2 ^ w ∧ outP + x.A.length < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
        x.b + x.m * pwBlk sI sQ < 2 ^ w⌝ *
      hgAssn x.L x.S * Assn.list aP (x.D ++ x.C :: x.P).flatten * Assn.list fP F *
      Assn.list tP T * Assn.list stP stk * Assn.list outP o *
      (hP ↦ x.P.length + 1) * (hP + 1 ↦ x.D.flatten.length) * (hP + 2 ↦ x.D.length) *
      (hP + 3 ↦ x.b) * Assn.tank x.b (x.m * pwBlk sI sQ)
  post := fun x args v =>
    ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ) (sI : ℕ) (sQ : ℕ) (kk : ℕ)
      (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ) (D' : List (List ℕ))
      (P' : List (List ℕ)),
      ⌜args = [x.L.descP, aP, x.A.length, kk, fP, tP, stP, outP, hP, sI, sQ] ∧
        PwInv x.S.toHGraph kk x.A D' P' ∧
        pwMeasure x.S.toHGraph x.A D' P' < pwMeasure x.S.toHGraph x.A x.D (x.C :: x.P) ∧
        v = P'.length ∧
        F.length = x.A.length ∧ T.length = x.A.length ∧ stk.length = x.A.length ∧
        o.length = x.A.length ∧
        stk.take P'.length = (pwEnds D'.flatten.length P').reverse ∧
        o.take D'.length = pwEnds 0 D'⌝ *
      hgAssn x.L x.S * Assn.list aP (D' ++ P').flatten * Assn.list fP F *
      Assn.list tP T * Assn.list stP stk * Assn.list outP o *
      (hP ↦ P'.length) * (hP + 1 ↦ D'.flatten.length) * (hP + 2 ↦ D'.length) *
      (hP + 3 ↦ x.b + pwBlk sI sQ) * Assn.tank (x.b + pwBlk sI sQ) ((x.m - 1) * pwBlk sI sQ)

/-! ## Moving between the array and its segments -/

private lemma pw_arr_split (a : ℕ) (D P : List (List ℕ)) (C : List ℕ) :
    Assn.list a (D ++ C :: P).flatten = Assn.list a D.flatten *
      Assn.list (a + D.flatten.length) C * Assn.list (a + D.flatten.length + C.length) P.flatten := by
  simp only [List.flatten_append, List.flatten_cons, Assn.list_append, mul_assoc, Nat.add_assoc]

private lemma pw_arr_join_split (a : ℕ) (D P : List (List ℕ)) {C B₁ B₂ : List ℕ}
    (hB : (B₁ ++ B₂).length = C.length) :
    Assn.list a D.flatten * Assn.list (a + D.flatten.length) (B₁ ++ B₂) *
      Assn.list (a + D.flatten.length + C.length) P.flatten =
      Assn.list a (D ++ B₁ :: B₂ :: P).flatten := by
  rw [← hB]
  simp only [List.flatten_append, List.flatten_cons, Assn.list_append, List.length_append,
    mul_assoc, Nat.add_assoc]

private lemma pw_arr_join_done (a : ℕ) (D P : List (List ℕ)) (C : List ℕ) :
    Assn.list a D.flatten * Assn.list (a + D.flatten.length) C *
      Assn.list (a + D.flatten.length + C.length) P.flatten =
      Assn.list a ((D ++ [C]) ++ P).flatten := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    Assn.list_append, List.length_append, mul_assoc, Nat.add_assoc]

private lemma pw_end_le {G : HGraph ℕ ℕ} {A C : List ℕ} {D P : List (List ℕ)}
    {kk : ℕ} (hI : PwInv G kk A D (C :: P)) : D.flatten.length + C.length ≤ A.length := by
  rw [← hI.perm.length_eq]
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  wr_omega

set_option maxHeartbeats 2000000 in
theorem pwTest_meets {w : ℕ} {p : Program} {f lsWlP splitP : ℕ}
    (hp : p.procs[f]? = some (pwTest lsWlP splitP))
    (hls : Meets w p lsWlP ((lsWlSpec w).withCost fun x _ =>
      lsWlCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2))
    (hsplit : Meets w p splitP ((pwSplitSpec w).withCost fun x _ => 100 * x.1.length + 120)) :
    Meets w p f ((pwTestSpec w).withCost fun x _ =>
      pwTestCost (x.S.toHGraph.lam x.A.toFinset) x.r x.A.length) := by
  sep_enter ⟨L, S, A, D, C, P, rk, m, b⟩ with hC hI hm hF hT hstk ho hst hout haP hfP htP
    hstP houtP hhP hb
  have hpb : pwBlk sI sQ = 23 * sI + 6 * sQ + 10 := rfl
  have hlen := hI.length_le
  simp only [List.length_append, List.length_cons] at hlen
  have hend := pw_end_le hI
  obtain ⟨hndC, hsubC, hlenC, hsiC, hsqC⟩ := hI.part_facts hC.nodup
  have htop := pw_stack_top hst (by wr_omega)
  have hlsI := hsiC.trans hC.sumInc
  have hlsQ := hsqC.trans hC.sumSq
  have hbb : b + (23 * sI + 6 * sQ + 10) < 2 ^ w := by
    have : pwBlk sI sQ ≤ m * pwBlk sI sQ := Nat.le_mul_of_pos_left _ hm
    unfold pwBlk at this hb; wr_omega
  sep_apply (pw_arr_split aP D P C)
  sep_apply (list_split fP (xs := F) (h := C.length) (by wr_omega))
  sep_apply (pw_carve (b := b) (tk := lsSumInc S.toHGraph C + 1 + 4 * lsSumSq S.toHGraph C +
    (20 * lsSumInc S.toHGraph C + 5 + 0)) hm (by wr_omega))
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have htopv : top = D.flatten.length + C.length := by
    subst hsp; simp only [Nat.add_sub_cancel] at htop_1; rw [htop_1, htop]
  subst htopv hd
  have hV := hC.valid
  have hsubE : ∀ e ∈ C, e ∈ S.toHGraph.edges := fun e he => hC.sub e (hsubC e he)
  have hFt : (F.take C.length).length = C.length := by simp; wr_omega
  have hw1 := hC.w1
  have hw2 := hC.w2
  have hw3 := hC.wDesc
  have hw4 := hC.wvD
  have hw5 := hC.wvM
  have hw6 := hC.weH
  have hw7 := hC.wiV
  have hw8 := hC.weiN
  have hlamC : S.toHGraph.lam C.toFinset ≤ S.toHGraph.lam A.toFinset := hI.lam_le (by simp)
  have hcost := lsWlCost_part_le (G := S.toHGraph) (k := kk) hlamC hlenC
    (fun e he => hC.rank e (hsubC e he))
  sep_step from (L, S, C, List.replicate sI 0, List.replicate sI 0, List.replicate (sQ + sQ) 0,
    F.take C.length, kk)
  sep_step
  sep_step
  sep_step
  · have hwit := (h_1 hcond).1
    have hperm := pwFlag_append_perm h
    have hl1 : S.toHGraph.lam (pwFlag C F').toFinset < S.toHGraph.lam C.toFinset := by
      rw [pwFlag_toFinset]; exact lt_of_lt_of_le hwit.2.2.1 (min_le_left _ _)
    have hl2 : S.toHGraph.lam (pwUnflag C F').toFinset < S.toHGraph.lam C.toFinset := by
      rw [pwUnflag_toFinset h hndC]; exact hwit.2.2.2
    have hk1 : S.toHGraph.lam (pwFlag C F').toFinset < kk := by
      rw [pwFlag_toFinset]; exact lt_of_lt_of_le hwit.2.2.1 (min_le_right _ _)
    have hL1 : S.toHGraph.IsLinkedInto (S.toHGraph.compl (pwFlag C F').toFinset)
        (S.toHGraph.compl C.toFinset) := by
      rw [pwFlag_toFinset]; exact (h_1 hcond).2.1
    have hL2 : S.toHGraph.IsLinkedInto (S.toHGraph.compl (pwUnflag C F').toFinset)
        (S.toHGraph.compl C.toFinset) := by
      rw [pwUnflag_toFinset h hndC]; exact (h_1 hcond).2.2
    have hI' := hI.split hperm hl1 hl2 hk1 hL1 hL2
    have hmeas := hI'.measure_split (C := C)
    have hlen' := hI'.length_le
    simp only [List.length_append, List.length_cons] at hlen'
    have hBlen : (pwFlag C F' ++ pwUnflag C F').length = C.length := hperm.length_eq
    have hB2 : (pwFlag C F').length + (pwUnflag C F').length = C.length := by
      rw [← hBlen, List.length_append]
    have hpush := pw_stack_push hst hB2 (by wr_omega)
    sep_apply (list_split tP (xs := T) (h := C.length) (by wr_omega))
    sep_step from (C, F', T.take C.length)
    sep_step
    sep_step
    sep_step
    sep_step
    sep_apply (pw_arr_join_split aP D P hBlen)
    sep_apply (list_join fP (xs := F') (ys := F.drop C.length) h)
    sep_apply (list_join tP (xs := pwFlag C F' ++ pwUnflag C F') (ys := T.drop C.length) hBlen)
    sep_step
    have h1 : lsWlCost S.toHGraph C kk + 100 * C.length + 250 ≤
        pwTestCost (S.toHGraph.lam A.toFinset) rk A.length := by unfold pwTestCost; wr_omega
    wr_omega
  · obtain ⟨hr0, hkwl⟩ := h_3 hcond
    have hI' := hI.done hkwl
    have hmeas := hI.measure_done
    have hpop := pw_stack_pop hst
    have hopush := pw_out_push (C := C) hout (by wr_omega)
    have hDl : (D ++ [C]).flatten.length = D.flatten.length + C.length := by simp
    have hDn : (D ++ [C]).length = D.length + 1 := by simp
    -- rewrite output-end prefix length to match `(D ++ [C]).length`
    have hopush' : List.take (D ++ [C]).length (o.set D.length (D.flatten.length + C.length)) =
        pwEnds 0 (D ++ [C]) := by rw [hDn]; exact hopush
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_apply (pw_arr_join_done aP D P C)
    sep_apply (list_join fP (xs := F') (ys := F.drop C.length) h)
    sep_step
    have h1 : lsWlCost S.toHGraph C kk + 133 ≤
        pwTestCost (S.toHGraph.lam A.toFinset) rk A.length := by unfold pwTestCost; wr_omega
    wr_omega

end DownWL

end MinorDecomp
