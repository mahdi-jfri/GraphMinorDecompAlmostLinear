module

public import MinorDecomp.Society.OrderedBagsParts
public import MinorDecomp.Flow.MainProof
import MinorDecomp.Wram.FastArithHook

/-!
# Composite leaf and split steps for the Lemma 11.1 algorithm

This file implements and verifies the composite single-call procedures invoked by the recursive
bisection of **Lemma 11.1 (Ordered bags under a depth bound)**:

* `OrdRecInput`, `OrdRecValid`: the named state and invariants of a local recursive call.
* `ordLeafStep`: handles the base case `|Y| = 1`, marking `{Y[0]} ∪ L ∪ R`, writing `D₀ ++ P₀`,
  and storing `(bagPtr, retLen, bagLen)` in `O(n + 1)` time and `2n` words.
* `ordRunCut`: builds `Wram.incAssn` via `Wram.incBuild`, builds terminal mark arrays for
  `L ∪ I`, `J ∪ R`, and `V = range n`, calls `Flow.disjointPaths` at cap `k = d + 1`, uses
  `Flow.isDisjointPathsAnswer_minCut_ordered` to obtain a minimum cut split `(A, B)` with
  `S = A ∩ B` (`|S| ≤ d`), and constructs mark arrays for `S`, `A`, and `B` in
  `O((d + 1)(n + m + 1))` time and `21n + 4m + 6` words.
* `ordBuildChildren`: renumbers `A` and `B`, splits non-`S` edges into `H_A` and `H_B`, and maps
  the boundary and end lists into both children in `O(n + m + 1)` time and `≤ 9n + 2m + 4` words.
* `ordSplitStep`: combines `ordRunCut` and `ordBuildChildren` to produce both valid child inputs
  (`xL`, `xR`) with `xL.H.n + xR.H.n ≤ n + d`, `xL.H.m + xR.H.m ≤ m`, and the `OrdResult`
  combination guarantee, using at most `40 * (n + m + 1)` heap words and
  `O((d + 1)(n + m + 1))` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Flow

namespace MinorDecomp

private lemma ord_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa [Assn.list_singleton] using Assn.list_le_block (a := a) (l := [v]) rfl

private lemma ord_block_add_eq {a b n m : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma ord_incAssn_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
    Wram.incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq]
  have h1 : Assn.adj o (o + G.n + 1) G.n (Wram.incNbrList G) ≤
      Assn.block o (G.n + 1 + (G.m + G.m)) := by
    rw [Assn.adj]
    have ha := Assn.list_le_block (a := o) (length_offsets G.n (Wram.incNbrList G))
    have hb : Assn.list (o + G.n + 1) (targets G.n (Wram.incNbrList G)) ≤
        Assn.block (o + (G.n + 1)) (G.m + G.m) := by
      rw [show o + (G.n + 1) = o + G.n + 1 by wr_omega]
      exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hG])
    exact le_trans (Assn.mul_le_mul_of_le ha hb) (le_of_eq (Assn.block_add o (G.n + 1) (G.m + G.m)).symm)
  have h2 : Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G)) ≤
      Assn.block (o + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show o + (G.n + 1 + (G.m + G.m)) = o + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  exact le_trans (Assn.mul_le_mul_of_le h1 h2)
    (le_of_eq (Assn.block_add o (G.n + 1 + (G.m + G.m)) (G.m + G.m)).symm)

private lemma ord_graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode encPairs; simp [Graph.m, List.length_flatMap]; wr_omega

/-! ## Shared recursive input structure and invariants -/

/-- Named mathematical input of a recursive call in Lemma 11.1. -/
structure OrdRecInput where
  /-- Depth bound `d`. -/
  d : ℕ
  /-- Local subproblem graph `H` on `0, …, H.n - 1`. -/
  H : Graph
  /-- Back-map from local vertices `0, …, H.n - 1` to original global vertex IDs. -/
  origV : List ℕ
  /-- Local boundary interval `Y` (nonempty, duplicate-free). -/
  Y : List ℕ
  /-- Local left end set `L` (`|L| ≤ d`, duplicate-free). -/
  L : List ℕ
  /-- Local right end set `R` (`|R| ≤ d`, duplicate-free). -/
  R : List ℕ
  /-- Remaining unused words in the heap tank after this call's budget. -/
  r : ℕ

/-- Validity invariant of a recursive call input `x : OrdRecInput`. -/
def OrdRecValid (x : OrdRecInput) : Prop :=
  x.H.IsValid ∧
  x.origV.length = x.H.n ∧ x.origV.Nodup ∧
  x.Y ≠ [] ∧ x.Y.Nodup ∧ (∀ y ∈ x.Y, y < x.H.n) ∧
  x.L.Nodup ∧ x.L.length ≤ x.d ∧ (∀ v ∈ x.L, v < x.H.n) ∧
  x.R.Nodup ∧ x.R.length ≤ x.d ∧ (∀ v ∈ x.R, v < x.H.n) ∧
  OrdCutInv x.d x.H x.Y x.L x.R

lemma list_nodup_length_le_of_lt {xs : List ℕ} {n : ℕ} (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < n) :
    xs.length ≤ n := by
  have hsub : xs.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, List.toFinset_card_of_nodup hnd] at hcard
  exact hcard

lemma OrdRecValid.len_Y_le {x : OrdRecInput} (h : OrdRecValid x) : x.Y.length ≤ x.H.n :=
  list_nodup_length_le_of_lt h.2.2.2.2.1 h.2.2.2.2.2.1

lemma OrdRecValid.len_L_le {x : OrdRecInput} (h : OrdRecValid x) : x.L.length ≤ x.H.n :=
  list_nodup_length_le_of_lt h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1

lemma OrdRecValid.len_R_le {x : OrdRecInput} (h : OrdRecValid x) : x.R.length ≤ x.H.n :=
  list_nodup_length_le_of_lt h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## Local heap-splitting and `Affine` helpers -/

private lemma rep_split (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma rep_split_at {a a' m k : ℕ} (ha : a + m = a') :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list a' (List.replicate k 0) := by
  rw [← ha, rep_split]

private lemma list_of_cons_sep_out (h : ℕ) (S A_side : List ℕ) :
    Assn.list h (1 :: encList S ++ encList A_side) =
      (h ↦ 1) * (h + 1 ↦ S.length) * Assn.list (h + 1 + 1) S *
      (h + 1 + 1 + S.length ↦ A_side.length) *
      Assn.list (h + 1 + 1 + S.length + 1) A_side := by
  simp only [encList, List.cons_append, Assn.list_cons, Assn.list_append]
  ac_rfl

private lemma list_getD_replicate_zero (n u : ℕ) : (List.replicate n 0).getD u 0 = 0 := by
  by_cases h : u < n
  · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega)]

private lemma list_cells_5 (a : ℕ) :
    Assn.list a (List.replicate 5 0) =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) := by
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

private lemma list_cells_11 (a : ℕ) :
    Assn.list a (List.replicate 11 0) =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) *
      (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) * (a + 8 ↦ 0) * (a + 9 ↦ 0) *
      (a + 10 ↦ 0) := by
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

private lemma list_cells_2 (a : ℕ) :
    Assn.list a (List.replicate 2 0) = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]

private lemma se_ret_reg {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {r v : ℕ} {Q : Outcome → Regs → Assn}
    (hv : argRegs l r = v)
    (hQ : $ (c - 2) * Hs.prod ≤ Q (.returned v) (argRegs l) * Assn.gc) :
    SE w p names l c Hs (.ret (.reg r)) Q :=
  SE.ret (hv ▸ EvalsTo.reg r) rfl rfl hQ

private lemma list_map_newIdList {n : ℕ} {P : ℕ → Bool} {xs : List ℕ}
    (hxs : ∀ u ∈ xs, u < n ∧ P u = true) :
    xs.map (fun u => (newIdList n P n).getD u 0) = xs.map (subNewId P) := by
  refine List.map_congr_left fun u hu => ?_
  have ⟨hlt, hP⟩ := hxs u hu
  rw [List.getD_eq_getElem _ _ (by rw [length_newIdList]; exact hlt), newIdList_getElem hlt hP]

/-! ## Step 1: `ordLeafStep` -/

wram_def ordLeafStep (markP leafP : ℕ) (g, ov, ys, lp, ll, rp, rl, bp, retL, bagL, h) {
  n := mem[g]
  x := markP(ys, 1, h)
  x := markP(lp, ll, h)
  x := markP(rp, rl, h)
  lenD := leafP(ov, h, n, h + n)
  mem[bp] := h + n
  mem[retL] := lenD
  mem[bagL] := n
  return h + n + n
}

def ordLeafStepSpec (w : ℕ) : Spec OrdRecInput where
  pre x args :=
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (bp : ℕ) (retL : ℕ) (bagL : ℕ) (h : ℕ)
      (p0 : ℕ) (r0 : ℕ) (b0 : ℕ),
      ⌜args = [g, ov, ys, lp, x.L.length, rp, x.R.length, bp, retL, bagL, h] ∧
        OrdRecValid x ∧ x.Y.length = 1 ∧
        h + (x.H.n + x.H.n) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      (bp ↦ p0) * (retL ↦ r0) * (bagL ↦ b0) *
      Assn.tank h (x.H.n + x.H.n + x.r)
  post x args v :=
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (bp : ℕ) (retL : ℕ) (bagL : ℕ) (h : ℕ)
      (D₀ : List ℕ) (P₀ : List ℕ),
      ⌜args = [g, ov, ys, lp, x.L.length, rp, x.R.length, bp, retL, bagL, h] ∧
        v = h + (x.H.n + x.H.n) ∧
        OrdResult x.d x.H x.origV x.Y x.L x.R [D₀] [P₀] ∧
        D₀.length + P₀.length = x.H.n⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      (bp ↦ h + x.H.n) * (retL ↦ D₀.length) * (bagL ↦ x.H.n) *
      Assn.block h x.H.n *
      Assn.list (h + x.H.n) (D₀ ++ P₀) *
      Assn.tank (h + (x.H.n + x.H.n)) x.r

theorem ordLeafStep_meets {w : ℕ} {p : Program} {f markP leafPr : ℕ}
    (hp : p.procs[f]? = some (ordLeafStep markP leafPr))
    (hmark : Meets w p markP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (hleaf : Meets w p leafPr ((ordLeafWriteSpec w).withCost fun x _ => 90 * x.1.length + 60)) :
    Meets w p f ((ordLeafStepSpec w).withCost fun x _ => 220 * x.H.n + 260) := by
  sep_enter x with hval hY1 hfit hw
  have hLle := hval.len_L_le
  have hRle := hval.len_R_le
  have hov_len : x.origV.length = x.H.n := hval.2.1
  sep_apply list_encode_eq g x.H
  sep_apply Assn.tank_take h (x.H.n + x.H.n) x.r
  sep_apply rep_split h x.H.n x.H.n
  sep_step -- n := mem[g]
  have hm0 : ∀ y ∈ x.Y, y < (List.replicate x.H.n 0).length := by
    simp only [List.length_replicate]; exact hval.2.2.2.2.2.1
  sep_step from (x.Y, List.replicate x.H.n 0) -- markP(ys, 1, h)
  have hm1_len : (markListRun (List.replicate x.H.n 0) x.Y).length = x.H.n := by
    rw [length_markListRun, List.length_replicate]
  have hmL : ∀ v ∈ x.L, v < (markListRun (List.replicate x.H.n 0) x.Y).length := by
    rw [hm1_len]; exact hval.2.2.2.2.2.2.2.2.1
  sep_step from (x.L, markListRun (List.replicate x.H.n 0) x.Y) -- markP(lp, ll, h)
  have hm2_len : (markListRun (markListRun (List.replicate x.H.n 0) x.Y) x.L).length = x.H.n := by
    rw [length_markListRun, hm1_len]
  have hmR : ∀ v ∈ x.R, v < (markListRun (markListRun (List.replicate x.H.n 0) x.Y) x.L).length := by
    rw [hm2_len]; exact hval.2.2.2.2.2.2.2.2.2.2.2.1
  sep_step from (x.R, markListRun (markListRun (List.replicate x.H.n 0) x.Y) x.L) -- markP(rp, rl, h)
  wr_set mD := markListRun (markListRun (markListRun (List.replicate x.H.n 0) x.Y) x.L) x.R
  have hmD_len : mD.length = x.H.n := by rw [length_markListRun, hm2_len]
  have hleaf_tot := length_leafD_add_leafP x.origV mD x.H.n
  have hleaf_res : OrdResult x.d x.H x.origV x.Y x.L x.R
      [leafD x.origV mD x.H.n] [leafP x.origV mD x.H.n] := by
    apply ordResult_leaf hval.1 hov_len hval.2.2.1 hY1 hval.2.2.2.2.2.1
      hval.2.2.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.1
    intro u hu
    simp only [mD]
    rw [markListRun_getD_ne_zero _ x.R (by wr_omega),
      markListRun_getD_ne_zero _ x.L (by wr_omega),
      markListRun_getD_ne_zero _ x.Y (by simp [hu]),
      list_getD_replicate_zero]
    have hYmem : u ∈ x.Y ↔ u = x.Y.getD 0 0 := by
      cases hY : x.Y with
      | nil => simp [hY] at hY1
      | cons a rest =>
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hY] at hY1; simpa using hY1)
        subst hrest; simp
    simp [hYmem, or_assoc]
  sep_step from (x.origV, mD, List.replicate x.H.n 0) -- lenD := leafPr(...)
  sep_step -- mem[bp] := h + n
  sep_step -- mem[retL] := lenD
  sep_step -- mem[bagL] := n
  sep_apply (list_encode_eq g x.H).symm
  sep_apply Assn.list_le_block (a := h) hmD_len
  sep_step -- return h + n + n
  rw [hov_len]; exact hleaf_res

/-! ## Step 2: `ordRunCutFlow`, `ordRunCutMark`, and `ordRunCut` -/

wram_def ordRunCutFlow (incP fillP markP flowP : ℕ)
    (g, ys, t, lp, ll, rp, rl, d, h) {
  n := mem[g]
  m := mem[g + 1]
  k := t / 2
  h1 := incP(g, h)
  mA := h1
  mB := h1 + n
  mV := h1 + n + n
  x := fillP(mV, n, 1)
  x := markP(lp, ll, mA)
  x := markP(ys, k, mA)
  x := markP(ys + k, t - k, mB)
  x := markP(rp, rl, mB)
  flowH := mV + n
  h2 := flowP(h, h + n + 1, h + n + 1 + m + m, n, mA, mB, mV, d + 1, flowH)
  return h2
}

/-- Space used by `ordRunCutFlow`: `18 * n + 4 * m + 6`. -/
def ordRunCutFlowSpace (n m : ℕ) : ℕ :=
  18 * n + 4 * m + 6

def ordRunCutFlowSpec (w : ℕ) : Spec OrdRecInput where
  pre x args :=
    ⨆ (g : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (h : ℕ),
      ⌜args = [g, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, h] ∧
        OrdRecValid x ∧ 2 ≤ x.Y.length ∧
        g + 1 + 1 < 2 ^ w ∧ x.d + 1 < 2 ^ w ∧
        h + ordRunCutFlowSpace x.H.n x.H.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.tank h (ordRunCutFlowSpace x.H.n x.H.m + x.r)
  post x args v :=
    ⨆ (g : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (h : ℕ)
      (S_list : List ℕ) (A_side : List ℕ) (A : Finset ℕ) (B : Finset ℕ) (rem : Assn),
      let n := x.H.n
      let m := x.H.m
      let flowH := h + n + 1 + (m + m) + (m + m) + n + n + n
      ⌜args = [g, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, h] ∧
        v = h + ordRunCutFlowSpace n m ∧
        S_list.Nodup ∧ S_list.length ≤ x.d ∧ S_list.length ≤ n ∧
        (∀ u ∈ S_list, u < n) ∧ (∀ u ∈ A_side, u < n) ∧ A_side.length ≤ n ∧
        A = A_side.toFinset ∧
        x.H.IsCutSplit (Finset.range n)
          (x.L.toFinset ∪ (x.Y.take (x.Y.length / 2)).toFinset)
          ((x.Y.drop (x.Y.length / 2)).toFinset ∪ x.R.toFinset) A B ∧
        A ∩ B = S_list.toFinset ∧
        ((flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
          (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
          Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side) * rem ≤
          Assn.block h (ordRunCutFlowSpace n m)⌝ *
      Assn.list g x.H.encode * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      (flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
      (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
      Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side *
      rem *
      Assn.tank (h + ordRunCutFlowSpace n m) x.r

set_option maxHeartbeats 400000 in
theorem ordRunCutFlow_meets {w : ℕ} {p : Program}
    {f incP fillP markP flowP Kinc Kfl : ℕ}
    (hp : p.procs[f]? = some (ordRunCutFlow incP fillP markP flowP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun y _ => Kinc * (y.1.size + 1)))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun y _ => 14 * y.1.length + 10))
    (hmark : Meets w p markP ((ordMarkListSpec w).withCost fun y _ => 35 * y.1.length + 25))
    (hflow : Meets w p flowP ((disjointPathsSpec w).withCost fun y _ =>
      Kfl * disjointPathsCostShape y [])) :
    Meets w p f ((ordRunCutFlowSpec w).withCost fun x _ =>
      (Kinc + Kfl + 350) * ((x.d + 1) * (x.H.n + x.H.m + 1))) := by
  sep_enter x with hval hY2 hgfit hd1fit hfit hw
  have hYle := hval.len_Y_le
  have hLle := hval.len_L_le
  have hRle := hval.len_R_le
  have h1w : 1 < 2 ^ w := by wr_omega
  wr_set n := x.H.n
  wr_set m := x.H.m
  wr_set t := x.Y.length
  wr_set k := t / 2
  have hk_le : k ≤ x.Y.length := Nat.div_le_self x.Y.length 2
  have hI_len : (x.Y.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk_le]
  have hJ_len : (x.Y.drop k).length = t - k := by simp [List.length_drop, t]
  have hspace_eq : ordRunCutFlowSpace n m + x.r =
      (n + 1 + (m + m) + (m + m)) + ((n + n + n) + (flowSpace n + x.r)) := by
    unfold ordRunCutFlowSpace flowSpace; wr_omega
  rw [hspace_eq]
  sep_apply list_encode_eq g x.H
  sep_step -- n := mem[g]
  subst hn_1
  sep_step -- m := mem[g + 1]
  subst hm_1
  sep_step -- k := t / 2
  sep_apply (list_encode_eq g x.H).symm
  have hHvalid : x.H.IsValid := hval.1
  sep_step from (x.H, (n + n + n) + (flowSpace n + x.r)) -- h1 := incP(g, h)
  sep_apply Assn.tank_take h1 (n + n + n) (flowSpace n + x.r)
  sep_apply rep_split h1 (n + n) n
  sep_apply rep_split h1 n n
  sep_step -- mA := h1
  sep_step -- mB := h1 + n
  sep_step -- mV := h1 + n + n
  subst hmV
  sep_step from (List.replicate n 0, 1) -- fillP(mV, n, 1)
  simp only [List.length_replicate]
  have hL_lt : ∀ v ∈ x.L, v < (List.replicate n 0).length := by
    simp only [List.length_replicate]; exact hval.2.2.2.2.2.2.2.2.1
  sep_step from (x.L, List.replicate n 0) -- markP(lp, ll, mA)
  sep_apply list_split ys (xs := x.Y) (h := k) hk_le
  have hI_lt : ∀ v ∈ x.Y.take k, v < (markListRun (List.replicate n 0) x.L).length := by
    rw [length_markListRun, List.length_replicate]
    intro v hv; exact hval.2.2.2.2.2.1 v (List.mem_of_mem_take hv)
  sep_step from (x.Y.take k, markListRun (List.replicate n 0) x.L) -- markP(ys, k, mA)
  have hJ_lt : ∀ v ∈ x.Y.drop k, v < (List.replicate n 0).length := by
    simp only [List.length_replicate]
    intro v hv; exact hval.2.2.2.2.2.1 v (List.mem_of_mem_drop hv)
  sep_step from (x.Y.drop k, List.replicate n 0) -- markP(ys + k, t - k, mB)
  have hR_lt : ∀ v ∈ x.R, v < (markListRun (List.replicate n 0) (x.Y.drop k)).length := by
    rw [length_markListRun, List.length_replicate]
    exact hval.2.2.2.2.2.2.2.2.2.2.2.1
  sep_step from (x.R, markListRun (List.replicate n 0) (x.Y.drop k)) -- markP(rp, rl, mB)
  sep_apply list_join ys (xs := x.Y.take k) (ys := x.Y.drop k) (h := k) hI_len
  rw [List.take_append_drop]
  wr_set markA_fl := markListRun (markListRun (List.replicate n 0) x.L) (x.Y.take k)
  wr_set markB_fl := markListRun (markListRun (List.replicate n 0) (x.Y.drop k)) x.R
  wr_set markV_fl := List.replicate n 1
  have hmA_len : markA_fl.length = n := by rw [length_markListRun, length_markListRun, List.length_replicate]
  have hmB_len : markB_fl.length = n := by rw [length_markListRun, length_markListRun, List.length_replicate]
  have hmV_len : markV_fl.length = n := List.length_replicate
  sep_step -- flowH := mV + n
  subst hflowH
  have hflow_fit : h1 + n + n + n + flowSpace n < 2 ^ w := by
    unfold ordRunCutFlowSpace at hfit; unfold flowSpace; wr_omega
  sep_step from (⟨x.H, markA_fl, markB_fl, markV_fl, x.d + 1, x.r⟩ : FlowInput)
    with hout_le hout_ans hh2
  have hmV_set : markSet markV_fl = (Finset.range n : Set ℕ) := markSet_replicate_one n
  have hmA_set : markSet markA_fl = ((x.L.toFinset ∪ (x.Y.take k).toFinset : Finset ℕ) : Set ℕ) := by
    ext v
    simp only [markSet, Set.mem_ofPred_eq, hmA_len, Finset.coe_union, Set.mem_union,
      Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hv, hne⟩
      rw [markListRun_getD_ne_zero _ _ (by rw [length_markListRun, List.length_replicate]; exact hv),
        markListRun_getD_ne_zero _ _ (by simp [hv]), list_getD_replicate_zero] at hne
      simpa using hne
    · rintro (hv | hv)
      · have hlt := hval.2.2.2.2.2.2.2.2.1 v hv
        refine ⟨hlt, ?_⟩
        rw [markListRun_getD_ne_zero _ _ (by rw [length_markListRun, List.length_replicate]; exact hlt),
          markListRun_getD_ne_zero _ _ (by simp; exact hlt)]
        exact Or.inl (Or.inr hv)
      · have hlt := hval.2.2.2.2.2.1 v (List.mem_of_mem_take hv)
        refine ⟨hlt, ?_⟩
        rw [markListRun_getD_ne_zero _ _ (by rw [length_markListRun, List.length_replicate]; exact hlt)]
        exact Or.inr hv
  have hmB_set : markSet markB_fl = (((x.Y.drop k).toFinset ∪ x.R.toFinset : Finset ℕ) : Set ℕ) := by
    ext v
    simp only [markSet, Set.mem_ofPred_eq, hmB_len, Finset.coe_union, Set.mem_union,
      Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hv, hne⟩
      rw [markListRun_getD_ne_zero _ _ (by rw [length_markListRun, List.length_replicate]; exact hv),
        markListRun_getD_ne_zero _ _ (by simp [hv]), list_getD_replicate_zero] at hne
      simpa using hne
    · rintro (hv | hv)
      · have hlt := hval.2.2.2.2.2.1 v (List.mem_of_mem_drop hv)
        refine ⟨hlt, ?_⟩
        rw [markListRun_getD_ne_zero _ _ (by rw [length_markListRun, List.length_replicate]; exact hlt),
          markListRun_getD_ne_zero _ _ (by simp; exact hlt)]
        exact Or.inl (Or.inr hv)
      · have hlt := hval.2.2.2.2.2.2.2.2.2.2.2.1 v hv
        refine ⟨hlt, ?_⟩
        rw [markListRun_getD_ne_zero _ _ (by rw [length_markListRun, List.length_replicate]; exact hlt)]
        exact Or.inr hv
  have hX_sub : x.L.toFinset ∪ (x.Y.take k).toFinset ⊆ Finset.range n := by
    refine Finset.union_subset ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (hval.2.2.2.2.2.2.2.2.1 v (List.mem_toFinset.mp hv))
    · intro v hv; exact Finset.mem_range.mpr (hval.2.2.2.2.2.1 v (List.mem_of_mem_take (List.mem_toFinset.mp hv)))
  have hZ_sub : (x.Y.drop k).toFinset ∪ x.R.toFinset ⊆ Finset.range n := by
    refine Finset.union_subset ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (hval.2.2.2.2.2.1 v (List.mem_of_mem_drop (List.mem_toFinset.mp hv)))
    · intro v hv; exact Finset.mem_range.mpr (hval.2.2.2.2.2.2.2.2.2.2.2.1 v (List.mem_toFinset.mp hv))
  rw [hmV_set, hmA_set, hmB_set] at hout_ans
  have hord_ans := isDisjointPathsAnswer_minCut_ordered hval.1 hX_sub hZ_sub hout_ans
  have hcut_le : x.H.minCut (x.L.toFinset ∪ (x.Y.take k).toFinset)
      ((x.Y.drop k).toFinset ∪ x.R.toFinset) ≤ x.d :=
    hval.2.2.2.2.2.2.2.2.2.2.2.2 (x.Y.take k) (x.Y.drop k)
      (List.length_pos_iff.mp (by wr_omega)) (List.length_pos_iff.mp (by wr_omega))
      (List.take_append_drop k x.Y)
  have hsep_branch := hord_ans.resolve_left fun h => by wr_omega
  rcases hsep_branch with ⟨S_list, A_side, hS_nd, hA_nd, hS_lt_d1, _, _, _, hsplit, hAB_inter, hout_eq⟩
  have hS_len_d : S_list.length ≤ x.d := by
    rw [← List.toFinset_card_of_nodup hS_nd]; wr_omega
  have hA_sub : A_side.toFinset ⊆ Finset.range n := by
    rw [← hsplit.1]; exact Finset.subset_union_left
  have hS_sub : S_list.toFinset ⊆ Finset.range n :=
    (hAB_inter ▸ Finset.inter_subset_left).trans hA_sub
  have hS_elt_lt : ∀ u ∈ S_list, u < n := fun u hu =>
    Finset.mem_range.mp (hS_sub (List.mem_toFinset.mpr hu))
  have hA_elt_lt : ∀ u ∈ A_side, u < n := fun u hu =>
    Finset.mem_range.mp (hA_sub (List.mem_toFinset.mpr hu))
  have hS_len_n : S_list.length ≤ n := list_nodup_length_le_of_lt hS_nd hS_elt_lt
  have hA_len_n : A_side.length ≤ n := list_nodup_length_le_of_lt hA_nd hA_elt_lt
  rw [hout_eq]
  have hh1_eq : h1 = h + n + 1 + (m + m) + (m + m) := hh1
  have hh2_eq : h2 = h + ordRunCutFlowSpace n m := by
    unfold ordRunCutFlowSpace flowSpace at *; wr_omega
  have hflowH_eq : h1 + x.H.n + x.H.n + x.H.n =
      h + n + 1 + (m + m) + (m + m) + n + n + n := by wr_omega
  have htank_end : h1 + x.H.n + x.H.n + x.H.n + flowSpace x.H.n =
      h + ordRunCutFlowSpace x.H.n x.H.m := by
    unfold ordRunCutFlowSpace flowSpace; wr_omega
  rw [htank_end, hflowH_eq, hh2_eq]
  sep_apply list_of_cons_sep_out (h + n + 1 + (m + m) + (m + m) + n + n + n) S_list A_side
  wr_set flowH := h + n + 1 + (m + m) + (m + m) + n + n + n
  wr_set remFl : Assn :=
    Wram.incAssn h (h + n + 1) (h + n + 1 + (m + m)) x.H *
    Assn.list h1 markA_fl * Assn.list (h1 + n) markB_fl * Assn.list (h1 + n + n) markV_fl *
    (flowH ↦ 1) *
    Assn.block (flowH + (1 :: encList S_list ++ encList A_side).length)
      (flowSpace n - (1 :: encList S_list ++ encList A_side).length)
  have hremFl_le :
      ((flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
        (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
        Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side) * remFl ≤
        Assn.block h (ordRunCutFlowSpace n m) := by
    have hlen_out : (1 :: encList S_list ++ encList A_side).length =
        1 + 1 + S_list.length + 1 + A_side.length := by simp [encList]; wr_omega
    have hlen_le_fs : (1 :: encList S_list ++ encList A_side).length ≤ flowSpace n := by
      unfold flowSpace; wr_omega
    have hinc_b := ord_incAssn_le_block h hHvalid
    have hmA_b := Assn.list_le_block (a := h1) hmA_len
    have hmB_b := Assn.list_le_block (a := h1 + n) hmB_len
    have hmV_b := Assn.list_le_block (a := h1 + n + n) hmV_len
    have hp0 := ord_pt_le_block flowH 1
    have hp1 := ord_pt_le_block (flowH + 1) S_list.length
    have hS_b := Assn.list_le_block (a := flowH + 1 + 1) (l := S_list) rfl
    have hp2 := ord_pt_le_block (flowH + 1 + 1 + S_list.length) A_side.length
    have hA_b := Assn.list_le_block (a := flowH + 1 + 1 + S_list.length + 1) (l := A_side) rfl
    have hle1 := Assn.mul_le_mul_of_le hinc_b hmA_b
    have hle2 := Assn.mul_le_mul_of_le hle1 hmB_b
    have hle3 := Assn.mul_le_mul_of_le hle2 hmV_b
    have hle4 := Assn.mul_le_mul_of_le hle3 hp0
    have hle5 := Assn.mul_le_mul_of_le hle4 hp1
    have hle6 := Assn.mul_le_mul_of_le hle5 hS_b
    have hle7 := Assn.mul_le_mul_of_le hle6 hp2
    have hle8 := Assn.mul_le_mul_of_le hle7 hA_b
    have hle9 := Assn.mul_le_mul_of_le hle8 (le_refl (Assn.block (flowH + (1 :: encList S_list ++ encList A_side).length)
      (flowSpace n - (1 :: encList S_list ++ encList A_side).length)))
    calc ((flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
            (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
            Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side) * remFl
        = Wram.incAssn h (h + n + 1) (h + n + 1 + (m + m)) x.H *
          Assn.list h1 markA_fl * Assn.list (h1 + n) markB_fl * Assn.list (h1 + n + n) markV_fl *
          (flowH ↦ 1) * (flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
          (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
          Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side *
          Assn.block (flowH + (1 :: encList S_list ++ encList A_side).length)
            (flowSpace n - (1 :: encList S_list ++ encList A_side).length) := by
            dsimp only [remFl]; ac_rfl
      _ ≤ Assn.block h (n + 1 + (m + m) + (m + m)) *
          Assn.block h1 n * Assn.block (h1 + n) n * Assn.block (h1 + n + n) n *
          Assn.block flowH 1 * Assn.block (flowH + 1) 1 * Assn.block (flowH + 1 + 1) S_list.length *
          Assn.block (flowH + 1 + 1 + S_list.length) 1 *
          Assn.block (flowH + 1 + 1 + S_list.length + 1) A_side.length *
          Assn.block (flowH + (1 :: encList S_list ++ encList A_side).length)
            (flowSpace n - (1 :: encList S_list ++ encList A_side).length) := hle9
      _ = Assn.block h (ordRunCutFlowSpace n m) := by
          rw [ord_block_add_eq (by dsimp only [n, m] at hh1_eq ⊢; wr_omega),
            ord_block_add_eq (by dsimp only [n, m] at hh1_eq ⊢; wr_omega),
            ord_block_add_eq (by dsimp only [n, m] at hh1_eq ⊢; wr_omega),
            ord_block_add_eq (by dsimp only [flowH]; wr_omega),
            ord_block_add_eq (by dsimp only [flowH]; wr_omega),
            ord_block_add_eq (by dsimp only [flowH]; wr_omega),
            ord_block_add_eq (by dsimp only [flowH]; wr_omega),
            ord_block_add_eq (by dsimp only [flowH]; wr_omega),
            ord_block_add_eq (by dsimp only [flowH]; wr_omega)]
          congr 1; unfold ordRunCutFlowSpace flowSpace; wr_omega
  dsimp only [remFl, flowH] at hremFl_le
  refine se_ret_reg (v := h + ordRunCutFlowSpace n m) rfl ?_
  dsimp only [Spec.withCost, ordRunCutFlowSpec]
  sep_exists g, ys, lp, rp, h, S_list, A_side, A_side.toFinset,
    ((Finset.range n \ A_side.toFinset) ∪ S_list.toFinset),
    (Wram.incAssn h (h + n + 1) (h + n + 1 + (m + m)) x.H *
      Assn.list h1 markA_fl * Assn.list (h1 + n) markB_fl * Assn.list (h1 + n + n) markV_fl *
      (h + n + 1 + (m + m) + (m + m) + n + n + n ↦ 1) *
      Assn.block (h + n + 1 + (m + m) + (m + m) + n + n + n +
          (1 :: encList S_list ++ encList A_side).length)
        (flowSpace n - (1 :: encList S_list ++ encList A_side).length))
  simp only [disjointPathsCostShape, Graph.size]
  have hmul_le : (x.d + 1) * (n + m) + 1 ≤ (x.d + 1) * (n + m + 1) := by
    rw [Nat.mul_add (x.d + 1) (n + m) 1, Nat.mul_one]; wr_omega
  have hKfl : Kfl * ((x.d + 1) * (n + m) + 1) ≤ Kfl * ((x.d + 1) * (n + m + 1)) :=
    Nat.mul_le_mul_left Kfl hmul_le
  have hnm_le : n + m + 1 ≤ (x.d + 1) * (n + m + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos x.d)
  have hKinc : Kinc * (n + m + 1) ≤ Kinc * ((x.d + 1) * (n + m + 1)) :=
    Nat.mul_le_mul_left Kinc hnm_le
  have h350 : 350 * (n + m + 1) ≤ 350 * ((x.d + 1) * (n + m + 1)) :=
    Nat.mul_le_mul_left 350 hnm_le
  have hsum_k : (Kinc + Kfl + 350) * ((x.d + 1) * (n + m + 1)) =
      Kinc * ((x.d + 1) * (n + m + 1)) + Kfl * ((x.d + 1) * (n + m + 1)) +
      350 * ((x.d + 1) * (n + m + 1)) := by ring
  dsimp only [n, m] at *
  wr_omega

wram_def ordRunCutMark (markP markBP : ℕ) (n, flowH, h2, outInfo) {
  sLen := mem[flowH + 1]
  sPtr := flowH + 1 + 1
  aLen := mem[sPtr + sLen]
  aPtr := sPtr + sLen + 1
  mS := h2
  mAS := h2 + n
  mBS := h2 + n + n
  x := markP(sPtr, sLen, mS)
  x := markP(aPtr, aLen, mAS)
  x := markBP(mAS, mS, mBS, n)
  mem[outInfo] := sPtr
  mem[outInfo + 1] := sLen
  mem[outInfo + 2] := mS
  mem[outInfo + 3] := mAS
  mem[outInfo + 4] := mBS
  ret := h2 + n + n + n
  return ret
}

def ordRunCutMarkSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, S_list, A_side, r) args =>
    ⨆ (flowH : ℕ) (h2 : ℕ) (outInfo : ℕ),
      ⌜args = [n, flowH, h2, outInfo] ∧
        S_list.length ≤ n ∧ A_side.length ≤ n ∧
        (∀ u ∈ S_list, u < n) ∧ (∀ u ∈ A_side, u < n) ∧
        flowH + 1 + 1 + S_list.length + 1 < 2 ^ w ∧
        h2 + (n + n + n) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
      (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
      Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side *
      Assn.list outInfo (List.replicate 5 0) *
      Assn.tank h2 (n + n + n + r)
  post := fun (n, S_list, A_side, r) args v =>
    ⨆ (flowH : ℕ) (h2 : ℕ) (outInfo : ℕ) (markS : List ℕ) (markAS : List ℕ),
      ⌜args = [n, flowH, h2, outInfo] ∧
        v = h2 + (n + n + n) ∧
        markS.length = n ∧ markAS.length = n ∧
        (∀ u < n, markAS.getD u 0 ≠ 0 ↔ u ∈ A_side.toFinset) ∧
        (∀ u < n, markS.getD u 0 ≠ 0 ↔ u ∈ S_list.toFinset)⌝ *
      (flowH + 1 ↦ S_list.length) * Assn.list (flowH + 1 + 1) S_list *
      (flowH + 1 + 1 + S_list.length ↦ A_side.length) *
      Assn.list (flowH + 1 + 1 + S_list.length + 1) A_side *
      Assn.list h2 markS * Assn.list (h2 + n) markAS *
      Assn.list (h2 + n + n) (ordMarkB markAS markS n) *
      (outInfo ↦ flowH + 1 + 1) * (outInfo + 1 ↦ S_list.length) *
      (outInfo + 2 ↦ h2) * (outInfo + 3 ↦ h2 + n) * (outInfo + 4 ↦ h2 + n + n) *
      Assn.tank (h2 + (n + n + n)) r

theorem ordRunCutMark_meets {w : ℕ} {p : Program} {f markP markBP : ℕ}
    (hp : p.procs[f]? = some (ordRunCutMark markP markBP))
    (hmark : Meets w p markP ((ordMarkListSpec w).withCost fun y _ => 35 * y.1.length + 25))
    (hmarkB : Meets w p markBP ((ordBuildMarkBSpec w).withCost fun y _ => 55 * y.1.length + 30)) :
    Meets w p f ((ordRunCutMarkSpec w).withCost fun x _ => 140 * x.1 + 220) := by
  sep_enter ⟨n, S_list, A_side, r⟩ with hSn hAn hSlt hAlt hflFit hfit hw
  sep_apply Assn.tank_take h2 (n + n + n) r
  sep_apply rep_split h2 (n + n) n
  sep_apply rep_split h2 n n
  sep_step -- sLen
  sep_step -- sPtr
  subst hsPtr
  sep_step -- aLen
  sep_step -- aPtr
  subst haPtr
  sep_step -- mS
  sep_step -- mAS
  sep_step -- mBS
  subst hmBS
  have hS_lt_rep : ∀ u ∈ S_list, u < (List.replicate n 0).length := by
    simp only [List.length_replicate]; exact hSlt
  have hA_lt_rep : ∀ u ∈ A_side, u < (List.replicate n 0).length := by
    simp only [List.length_replicate]; exact hAlt
  sep_step from (S_list, List.replicate n 0) -- markP(sPtr, sLen, mS)
  sep_step from (A_side, List.replicate n 0) -- markP(aPtr, aLen, mAS)
  wr_set markS := markListRun (List.replicate n 0) S_list
  wr_set markAS := markListRun (List.replicate n 0) A_side
  have hmS_len : markS.length = n := by rw [length_markListRun, List.length_replicate]
  have hmAS_len : markAS.length = n := by rw [length_markListRun, List.length_replicate]
  sep_step from (markAS, markS, List.replicate n 0) -- markBP(mAS, mS, mBS, n)
  sep_apply list_cells_5 outInfo
  sep_step -- mem[outInfo] := sPtr
  sep_step -- mem[outInfo + 1] := sLen
  sep_step -- mem[outInfo + 2] := mS
  sep_step -- mem[outInfo + 3] := mAS
  sep_step -- mem[outInfo + 4] := mBS
  have hmAS_iff : ∀ u < n, markAS.getD u 0 ≠ 0 ↔ u ∈ A_side.toFinset := by
    intro u hu; rw [markListRun_getD_ne_zero _ _ (by simp [hu]), list_getD_replicate_zero]; simp
  have hmS_iff : ∀ u < n, markS.getD u 0 ≠ 0 ↔ u ∈ S_list.toFinset := by
    intro u hu; rw [markListRun_getD_ne_zero _ _ (by simp [hu]), list_getD_replicate_zero]; simp
  sep_step -- ret := h2 + n + n + n
  subst hret
  have hret_assoc : h2 + n + n + n = h2 + (n + n + n) := by wr_omega
  rw [hret_assoc]
  refine se_ret_reg (v := h2 + (n + n + n)) rfl ?_
  dsimp only [Spec.withCost, ordRunCutMarkSpec]
  sep_exists flowH, h2, outInfo, markS, markAS

wram_def ordRunCut (flowRunP cutMarkP : ℕ)
    (g, ys, t, lp, ll, rp, rl, d, outInfo, h) {
  n := mem[g]
  m := mem[g + 1]
  h2 := flowRunP(g, ys, t, lp, ll, rp, rl, d, h)
  flowH := h + n + 1 + m + m + m + m + n + n + n
  ret := cutMarkP(n, flowH, h2, outInfo)
  return ret
}

/-- Space used by `ordRunCut`: `21 * n + 4 * m + 6`. -/
def ordRunCutSpace (n m : ℕ) : ℕ :=
  21 * n + 4 * m + 6

def ordRunCutSpec (w : ℕ) : Spec OrdRecInput where
  pre x args :=
    ⨆ (g : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (outInfo : ℕ) (h : ℕ),
      ⌜args = [g, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, outInfo, h] ∧
        OrdRecValid x ∧ 2 ≤ x.Y.length ∧
        g + 1 + 1 < 2 ^ w ∧ x.d + 1 < 2 ^ w ∧
        h + ordRunCutSpace x.H.n x.H.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.list outInfo (List.replicate 5 0) *
      Assn.tank h (ordRunCutSpace x.H.n x.H.m + x.r)
  post x args v :=
    ⨆ (g : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (outInfo : ℕ) (h : ℕ)
      (sPtr : ℕ) (mS : ℕ) (mAS : ℕ) (mBS : ℕ)
      (S_list : List ℕ) (markS : List ℕ) (markAS : List ℕ) (A : Finset ℕ) (B : Finset ℕ) (rem : Assn),
      ⌜args = [g, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, outInfo, h] ∧
        v = h + ordRunCutSpace x.H.n x.H.m ∧
        S_list.Nodup ∧ S_list.length ≤ x.d ∧ S_list.length ≤ x.H.n ∧
        (∀ u ∈ S_list, u < x.H.n) ∧
        markS.length = x.H.n ∧ markAS.length = x.H.n ∧
        x.H.IsCutSplit (Finset.range x.H.n)
          (x.L.toFinset ∪ (x.Y.take (x.Y.length / 2)).toFinset)
          ((x.Y.drop (x.Y.length / 2)).toFinset ∪ x.R.toFinset) A B ∧
        A ∩ B = S_list.toFinset ∧
        (∀ u < x.H.n, markAS.getD u 0 ≠ 0 ↔ u ∈ A) ∧
        (∀ u < x.H.n, markS.getD u 0 ≠ 0 ↔ u ∈ S_list.toFinset) ∧
        (Assn.list sPtr S_list * Assn.list mS markS * Assn.list mAS markAS *
          Assn.list mBS (ordMarkB markAS markS x.H.n)) * rem ≤
          Assn.block h (ordRunCutSpace x.H.n x.H.m)⌝ *
      Assn.list g x.H.encode * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.list sPtr S_list *
      Assn.list mS markS * Assn.list mAS markAS *
      Assn.list mBS (ordMarkB markAS markS x.H.n) *
      rem *
      (outInfo ↦ sPtr) * (outInfo + 1 ↦ S_list.length) *
      (outInfo + 2 ↦ mS) * (outInfo + 3 ↦ mAS) * (outInfo + 4 ↦ mBS) *
      Assn.tank (h + ordRunCutSpace x.H.n x.H.m) x.r

theorem ordRunCut_meets {w : ℕ} {p : Program}
    {f flowRunP cutMarkP KflRun : ℕ}
    (hp : p.procs[f]? = some (ordRunCut flowRunP cutMarkP))
    (hflRun : Meets w p flowRunP ((ordRunCutFlowSpec w).withCost fun x _ =>
      KflRun * ((x.d + 1) * (x.H.n + x.H.m + 1))))
    (hcutM : Meets w p cutMarkP ((ordRunCutMarkSpec w).withCost fun y _ => 140 * y.1 + 220)) :
    Meets w p f ((ordRunCutSpec w).withCost fun x _ =>
      (KflRun + 300) * ((x.d + 1) * (x.H.n + x.H.m + 1))) := by
  sep_enter x with hval hY2 hgfit hd1fit hfit hw
  wr_set n := x.H.n
  wr_set m := x.H.m
  have h1w : 1 < 2 ^ w := by wr_omega
  have hsp_eq : ordRunCutSpace n m + x.r = ordRunCutFlowSpace n m + (n + n + n + x.r) := by
    unfold ordRunCutSpace ordRunCutFlowSpace; wr_omega
  have hfl_fit : h + ordRunCutFlowSpace x.H.n x.H.m < 2 ^ w := by
    change h + ordRunCutFlowSpace n m < 2 ^ w
    unfold ordRunCutSpace at hfit; unfold ordRunCutFlowSpace; wr_omega
  rw [hsp_eq]
  sep_apply list_encode_eq g x.H
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (list_encode_eq g x.H).symm
  sep_step from { x with r := n + n + n + x.r }
    with hS_nd hS_d hS_n hS_lt hA_lt hA_n hA_eq hsplit hAB_inter hrem_fl hh2
  sep_step -- flowH := ...
  have hflowH_eq : h + n + 1 + m + m + m + m + n + n + n =
      h + n + 1 + (m + m) + (m + m) + n + n + n := by wr_omega
  have hflFit : h + n + 1 + m + m + m + m + n + n + n + 1 + 1 + S_list.length + 1 < 2 ^ w := by
    unfold ordRunCutSpace at hfit; wr_omega
  have hmark_fit : h2 + (n + n + n) < 2 ^ w := by
    change h2 = h + ordRunCutFlowSpace n m at hh2
    unfold ordRunCutSpace at hfit; unfold ordRunCutFlowSpace at hh2; wr_omega
  sep_step from (n, S_list, A_side, x.r)
    with hret hmS_len hmAS_len hmAS_iff_side hmS_iff
  have hmAS_iff : ∀ u < x.H.n, markAS.getD u 0 ≠ 0 ↔ u ∈ A := by
    rw [hA_eq]; exact hmAS_iff_side
  have hret_eq : ret = h + ordRunCutSpace x.H.n x.H.m := by
    change h2 = h + ordRunCutFlowSpace n m at hh2
    change ret = h + ordRunCutSpace n m
    unfold ordRunCutFlowSpace at hh2; unfold ordRunCutSpace; wr_omega
  have htank_eq : h2 + (n + n + n) = h + ordRunCutSpace x.H.n x.H.m := by wr_omega
  rw [htank_eq]
  wr_set flH := h + n + 1 + m + m + m + m + n + n + n
  wr_set remCut : Assn :=
    (flH + 1 ↦ S_list.length) * (flH + 1 + 1 + S_list.length ↦ A_side.length) *
    Assn.list (flH + 1 + 1 + S_list.length + 1) A_side * rem
  have hremCut_le :
      (Assn.list (h + n + 1 + m + m + m + m + n + n + n + 1 + 1) S_list * Assn.list h2 markS * Assn.list (h2 + n) markAS *
        Assn.list (h2 + n + n) (ordMarkB markAS markS x.H.n)) * remCut ≤
        Assn.block h (ordRunCutSpace x.H.n x.H.m) := by
    have hfl_sub :
        ((flH + 1 ↦ S_list.length) * Assn.list (flH + 1 + 1) S_list *
          (flH + 1 + 1 + S_list.length ↦ A_side.length) *
          Assn.list (flH + 1 + 1 + S_list.length + 1) A_side) * rem ≤
          Assn.block h (ordRunCutFlowSpace n m) := by
      rw [hflowH_eq]; exact hrem_fl
    have hm1 := Assn.list_le_block (a := h2) hmS_len
    have hm2 := Assn.list_le_block (a := h2 + n) hmAS_len
    have hm3 := Assn.list_le_block (a := h2 + n + n) (length_ordMarkB markAS markS n)
    calc (Assn.list (h + n + 1 + m + m + m + m + n + n + n + 1 + 1) S_list * Assn.list h2 markS * Assn.list (h2 + n) markAS *
            Assn.list (h2 + n + n) (ordMarkB markAS markS x.H.n)) * remCut
        = (((flH + 1 ↦ S_list.length) * Assn.list (flH + 1 + 1) S_list *
            (flH + 1 + 1 + S_list.length ↦ A_side.length) *
            Assn.list (flH + 1 + 1 + S_list.length + 1) A_side) * rem) *
          Assn.list h2 markS * Assn.list (h2 + n) markAS *
          Assn.list (h2 + n + n) (ordMarkB markAS markS n) := by dsimp only [remCut, flH, n, m]; ac_rfl
      _ ≤ Assn.block h (ordRunCutFlowSpace n m) * Assn.block h2 n * Assn.block (h2 + n) n *
          Assn.block (h2 + n + n) n :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hfl_sub hm1) hm2) hm3
      _ = Assn.block h (ordRunCutSpace x.H.n x.H.m) := by
          change h2 = h + ordRunCutFlowSpace n m at hh2
          rw [ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega)]
          congr 1; unfold ordRunCutSpace ordRunCutFlowSpace; dsimp only [n, m]; wr_omega
  refine se_ret_reg (v := ret) rfl ?_
  dsimp only [Spec.withCost, ordRunCutSpec]
  sep_exists g, ys, lp, rp, outInfo, h,
    (h + n + 1 + m + m + m + m + n + n + n + 1 + 1), h2, (h2 + n), (h2 + n + n),
    S_list, markS, markAS, A, B,
    ((h + n + 1 + m + m + m + m + n + n + n + 1 ↦ S_list.length) *
      (h + n + 1 + m + m + m + m + n + n + n + 1 + 1 + S_list.length ↦ A_side.length) *
      Assn.list (h + n + 1 + m + m + m + m + n + n + n + 1 + 1 + S_list.length + 1) A_side * rem)
  have hnm_le : n + m + 1 ≤ (x.d + 1) * (n + m + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos x.d)
  have h300 : 300 * (n + m + 1) ≤ 300 * ((x.d + 1) * (n + m + 1)) :=
    Nat.mul_le_mul_left 300 hnm_le
  have hsum : (KflRun + 300) * ((x.d + 1) * (n + m + 1)) =
      KflRun * ((x.d + 1) * (n + m + 1)) + 300 * ((x.d + 1) * (n + m + 1)) := by ring
  dsimp only [n, m] at *
  wr_omega

/-! ## Step 3: `ordBuildGraphs`, `ordBuildMaps`, and `ordBuildChildren` -/

/-- Named input for `ordBuildGraphs` and `ordBuildChildren`. -/
structure OrdBuildInput where
  x : OrdRecInput
  S_list : List ℕ
  markS : List ℕ
  markAS : List ℕ
  A : Finset ℕ
  B : Finset ℕ

/-- Upper bound on space allocated by `ordBuildChildren`: `9 * n + 2 * m + 4`. -/
def ordBuildSpace (n m : ℕ) : ℕ :=
  9 * n + 2 * m + 4

wram_def ordBuildRenum (renumP : ℕ) (ov, mAS, mBS, n, desc, h) {
  nidA := h
  ovA := h + n
  nidB := ovA + n
  ovB := nidB + n
  nA := renumP(ov, mAS, n, nidA, ovA)
  nB := renumP(ov, mBS, n, nidB, ovB)
  mem[desc] := nA
  mem[desc + 1] := ovA
  mem[desc + 6] := nB
  mem[desc + 7] := ovB
  return 0
}

def ordBuildRenumSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (origV, markAS, markBS) args =>
    let n := origV.length
    ⨆ (ov : ℕ) (mAS : ℕ) (mBS : ℕ) (desc : ℕ) (h : ℕ),
      ⌜args = [ov, mAS, mBS, n, desc, h] ∧
        markAS.length = n ∧ markBS.length = n ∧
        h + (n + n + n + n) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ov origV * Assn.list mAS markAS * Assn.list mBS markBS *
      Assn.list desc (List.replicate 11 0) *
      Assn.list h (List.replicate (n + n + n + n) 0)
  post := fun (origV, markAS, markBS) args v =>
    let n := origV.length
    ⨆ (ov : ℕ) (mAS : ℕ) (mBS : ℕ) (desc : ℕ) (h : ℕ),
      ⌜args = [ov, mAS, mBS, n, desc, h] ∧ v = 0⌝ *
      Assn.list ov origV * Assn.list mAS markAS * Assn.list mBS markBS *
      (desc ↦ (subOrigV n (markPred markAS)).length) * (desc + 1 ↦ h + n) *
      (desc + 2 ↦ 0) * (desc + 3 ↦ 0) * (desc + 4 ↦ 0) * (desc + 5 ↦ 0) *
      (desc + 6 ↦ (subOrigV n (markPred markBS)).length) * (desc + 7 ↦ h + n + n + n) *
      (desc + 8 ↦ 0) * (desc + 9 ↦ 0) * (desc + 10 ↦ 0) *
      Assn.list h (newIdList n (markPred markAS) n) *
      Assn.list (h + n) (ordChildOrigV origV markAS n) *
      Assn.block (h + n + (ordChildOrigV origV markAS n).length) (n - (ordChildOrigV origV markAS n).length) *
      Assn.list (h + n + n) (newIdList n (markPred markBS) n) *
      Assn.list (h + n + n + n) (ordChildOrigV origV markBS n) *
      Assn.block (h + n + n + n + (ordChildOrigV origV markBS n).length) (n - (ordChildOrigV origV markBS n).length)

theorem ordBuildRenum_meets {w : ℕ} {p : Program} {f renumP : ℕ}
    (hp : p.procs[f]? = some (ordBuildRenum renumP))
    (hrenum : Meets w p renumP ((ordRenumberSpec w).withCost fun z _ => 60 * z.1.length + 35)) :
    Meets w p f ((ordBuildRenumSpec w).withCost fun z _ => 130 * z.1.length + 140) := by
  sep_enter ⟨origV, markAS, markBS⟩ with hmAS hmBS hfit hw
  wr_set n := origV.length
  sep_apply rep_split h (n + n + n) n
  sep_apply rep_split h (n + n) n
  sep_apply rep_split h n n
  sep_step -- nidA := h
  sep_step -- ovA := h + n
  sep_step -- nidB := ovA + n
  subst hnidB
  sep_step -- ovB := nidB + n
  subst hovB
  sep_step from (origV, markAS) -- nA := renumP
  sep_step from (origV, markBS) -- nB := renumP
  sep_apply list_cells_11 desc
  sep_step -- mem[desc] := nA
  sep_step -- mem[desc + 1] := ovA
  sep_step -- mem[desc + 6] := nB
  sep_step -- mem[desc + 7] := ovB
  have hlenA : (subOrigV n (markPred markAS)).length = (ordChildOrigV origV markAS n).length := by
    simp [ordChildOrigV]
  have hlenB : (subOrigV n (markPred markBS)).length = (ordChildOrigV origV markBS n).length := by
    simp [ordChildOrigV]
  rw [hlenA, hlenB]
  sep_step -- return 0

wram_def ordBuildGraphs (buildRenP cntP wrP : ℕ) (g, ov, mS, mAS, mBS, desc, h) {
  n := mem[g]
  x := buildRenP(ov, mAS, mBS, n, desc, h)
  nA := mem[desc]
  nB := mem[desc + 6]
  x := cntP(g, mAS, mS, desc + 11)
  mA := mem[desc + 11]
  mB := mem[desc + 12]
  gA := h + n + n + n + n
  gB := gA + 1 + 1 + mA + mA
  x := wrP(g, mAS, mS, h, h + n + n, gA, gB, nA, nB)
  mem[desc] := gA
  mem[desc + 6] := gB
  ret := gB + 1 + 1 + mB + mB
  return ret
}

def ordBuildGraphsSpec (w : ℕ) : Spec OrdBuildInput where
  pre y args :=
    let x := y.x
    ⨆ (g : ℕ) (ov : ℕ) (mS : ℕ) (mAS : ℕ) (mBS : ℕ) (desc : ℕ) (h : ℕ),
      ⌜args = [g, ov, mS, mAS, mBS, desc, h] ∧
        OrdRecValid x ∧ 2 ≤ x.Y.length ∧
        y.S_list.Nodup ∧ y.S_list.length ≤ x.d ∧ y.S_list.length ≤ x.H.n ∧
        (∀ u ∈ y.S_list, u < x.H.n) ∧
        y.markS.length = x.H.n ∧ y.markAS.length = x.H.n ∧
        x.H.IsCutSplit (Finset.range x.H.n)
          (x.L.toFinset ∪ (x.Y.take (x.Y.length / 2)).toFinset)
          ((x.Y.drop (x.Y.length / 2)).toFinset ∪ x.R.toFinset) y.A y.B ∧
        y.A ∩ y.B = y.S_list.toFinset ∧
        (∀ u < x.H.n, y.markAS.getD u 0 ≠ 0 ↔ u ∈ y.A) ∧
        (∀ u < x.H.n, y.markS.getD u 0 ≠ 0 ↔ u ∈ y.S_list.toFinset) ∧
        g + 1 + 1 < 2 ^ w ∧ h + ordBuildSpace x.H.n x.H.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV *
      Assn.list mS y.markS * Assn.list mAS y.markAS *
      Assn.list mBS (ordMarkB y.markAS y.markS x.H.n) *
      Assn.list desc (List.replicate 13 0) *
      Assn.tank h (ordBuildSpace x.H.n x.H.m + x.r)
  post y args v :=
    let x := y.x
    let n := x.H.n
    let HA := ordChildGraphA x.H y.markAS y.markS
    let HB := ordChildGraphB x.H y.markAS y.markS
    let mB := ordMarkB y.markAS y.markS n
    let usedG := 4 * n + (1 + 1 + (HA.m + HA.m)) + (1 + 1 + (HB.m + HB.m))
    ⨆ (g : ℕ) (ov : ℕ) (mS : ℕ) (mAS : ℕ) (mBS : ℕ) (desc : ℕ) (h : ℕ)
      (gA : ℕ) (gB : ℕ),
      ⌜args = [g, ov, mS, mAS, mBS, desc, h] ∧
        v = h + usedG ∧ usedG ≤ 4 * n + 2 * x.H.m + 4 ∧
        gA = h + n + n + n + n ∧ gB = gA + 1 + 1 + HA.m + HA.m ∧
        gA + 1 + 1 < 2 ^ w ∧ gB + 1 + 1 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV *
      Assn.list mS y.markS * Assn.list mAS y.markAS * Assn.list mBS mB *
      Assn.list h (newIdList n (markPred y.markAS) n) *
      Assn.list (h + n + n) (newIdList n (markPred mB) n) *
      (desc ↦ gA) * (desc + 1 ↦ h + n) *
      (desc + 2 ↦ 0) * (desc + 3 ↦ 0) * (desc + 4 ↦ 0) * (desc + 5 ↦ 0) *
      (desc + 6 ↦ gB) * (desc + 7 ↦ h + n + n + n) *
      (desc + 8 ↦ 0) * (desc + 9 ↦ 0) * (desc + 10 ↦ 0) *
      (desc + 11 ↦ HA.m) * (desc + 12 ↦ HB.m) *
      Assn.list gA HA.encode * Assn.list (h + n) (ordChildOrigV x.origV y.markAS n) *
      Assn.block (h + n + (ordChildOrigV x.origV y.markAS n).length)
        (n - (ordChildOrigV x.origV y.markAS n).length) *
      Assn.list gB HB.encode * Assn.list (h + n + n + n) (ordChildOrigV x.origV mB n) *
      Assn.block (h + n + n + n + (ordChildOrigV x.origV mB n).length)
        (n - (ordChildOrigV x.origV mB n).length) *
      Assn.tank (h + usedG) (ordBuildSpace n x.H.m - usedG + x.r)

set_option maxHeartbeats 350000 in
theorem ordBuildGraphs_meets {w : ℕ} {p : Program} {f buildRenP cntP wrP : ℕ}
    (hp : p.procs[f]? = some (ordBuildGraphs buildRenP cntP wrP))
    (hren : Meets w p buildRenP ((ordBuildRenumSpec w).withCost fun z _ => 130 * z.1.length + 140))
    (hcnt : Meets w p cntP ((ordSplitEdgesCountSpec w).withCost fun z _ => 110 * z.1.m + 80))
    (hwr : Meets w p wrP ((ordSplitEdgesWriteSpec w).withCost fun z _ => 150 * z.1.m + 100)) :
    Meets w p f ((ordBuildGraphsSpec w).withCost fun y _ =>
      150 * y.x.H.n + 280 * y.x.H.m + 450) := by
  sep_enter y with hval hY2 hSnd hS_d hS_n hS_lt hmS_len hmAS_len hsplit hAB_inter hmAS_iff hmS_iff hgfit hfit hw
  wr_set x := y.x
  wr_set n := x.H.n
  wr_set m := x.H.m
  wr_set mB := ordMarkB y.markAS y.markS n
  wr_set HA := ordChildGraphA x.H y.markAS y.markS
  wr_set HB := ordChildGraphB x.H y.markAS y.markS
  have hov_len : x.origV.length = n := hval.2.1
  have hmB_len : mB.length = n := length_ordMarkB ..
  have hm_sum : HA.m + HB.m ≤ m := ordChildGraph_m_sum x.H y.markAS y.markS
  wr_set usedG := 4 * n + (1 + 1 + (HA.m + HA.m)) + (1 + 1 + (HB.m + HB.m))
  have husedG_le : usedG ≤ 4 * n + 2 * m + 4 := by dsimp only [usedG]; wr_omega
  have husedG_sp : usedG ≤ ordBuildSpace n m := by unfold ordBuildSpace; wr_omega
  have htank_eq : ordBuildSpace n m + x.r = usedG + (ordBuildSpace n m - usedG + x.r) := by wr_omega
  rw [htank_eq]
  sep_apply Assn.tank_take h usedG (ordBuildSpace n m - usedG + x.r)
  have hused_split : usedG = (n + n + n + n) + ((1 + 1 + (HA.m + HA.m)) + (1 + 1 + (HB.m + HB.m))) := by
    dsimp only [usedG]; wr_omega
  rw [hused_split]
  wr_set gA := h + n + n + n + n
  wr_set gB := gA + 1 + 1 + HA.m + HA.m
  sep_apply rep_split_at (a := h) (a' := gA) (m := n + n + n + n) (by dsimp only [gA]; wr_omega)
  sep_apply rep_split desc 11 2
  sep_apply list_cells_2 (desc + 11)
  sep_apply list_encode_eq g x.H
  sep_step -- n := mem[g]
  subst hn_1
  sep_apply (list_encode_eq g x.H).symm
  have h1w : 1 < 2 ^ w := by wr_omega
  have hren_fit : h + (x.origV.length + x.origV.length + x.origV.length + x.origV.length) < 2 ^ w := by
    unfold ordBuildSpace at hfit; wr_omega
  sep_step from (x.origV, y.markAS, mB) -- buildRenP
  rw [hov_len]
  have hHvalid : x.H.IsValid := hval.1
  have hgA_m1 : gA + 1 + 1 + (ordChildGraphA x.H y.markAS y.markS).m < 2 ^ w := by
    unfold ordBuildSpace at hfit; dsimp only [gA, HA] at *; wr_omega
  have hgA_m2 : gA + 1 + 1 + (ordChildGraphA x.H y.markAS y.markS).m +
      (ordChildGraphA x.H y.markAS y.markS).m < 2 ^ w := by
    unfold ordBuildSpace at hfit; dsimp only [gA, HA] at *; wr_omega
  have hgB_m1 : gB + 1 + 1 + (ordChildGraphB x.H y.markAS y.markS).m < 2 ^ w := by
    unfold ordBuildSpace at hfit; dsimp only [gB, gA, HA, HB] at *; wr_omega
  have hgB_m2 : gB + 1 + 1 + (ordChildGraphB x.H y.markAS y.markS).m +
      (ordChildGraphB x.H y.markAS y.markS).m < 2 ^ w := by
    unfold ordBuildSpace at hfit; dsimp only [gB, gA, HA, HB] at *; wr_omega
  sep_step -- nA := mem[desc]
  sep_step -- nB := mem[desc + 6]
  -- match loaded child vertex counts to the child graphs
  have hnA_eq : nA = (ordChildGraphA x.H y.markAS y.markS).n := hnA
  have hnB_eq : nB = (ordChildGraphB x.H y.markAS y.markS).n := hnB
  sep_step from (x.H, y.markAS, y.markS) -- cntP
  sep_step -- mA := mem[desc + 11]
  subst hmA
  sep_step -- mB := mem[desc + 12]
  subst hmB_1
  sep_step -- gA := h + n + n + n + n
  have hgA_eq : gA_1 = gA := by dsimp only [gA, n, x] at *; wr_omega
  rw [hgA_eq]
  sep_step -- gB := gA + 1 + 1 + mA + mA
  have hgB_eq : gB_1 = gB := by dsimp only [gB, gA, HA, n, m, x] at *; wr_omega
  rw [hgB_eq]
  sep_apply rep_split_at (a := gA) (a' := gB) (m := 1 + 1 + (HA.m + HA.m)) (by dsimp only [gB]; wr_omega)
  have hB_eq : y.B = (Finset.range n \ y.A) ∪ y.S_list.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ y.A
      · exact Or.inr (hAB_inter ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · have hBV : y.B ⊆ Finset.range n := by rw [← hsplit.1]; exact Finset.subset_union_right
        exact Or.inl ⟨Finset.mem_range.mp (hBV hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hAB_inter.symm ▸ hvS)).2
  have hmB_iff : ∀ v < n, mB.getD v 0 ≠ 0 ↔ v ∈ y.B := fun v hv =>
    hB_eq ▸ ordMarkB_spec hmAS_iff hmS_iff v hv
  have hQB_mB : ∀ e ∈ x.H.edges, ordEdgePredB y.markAS y.markS e = true →
      markPred mB e.1 = true ∧ markPred mB e.2 = true := by
    intro e he hQ
    have hB' := (ordEdgePredB_iff_of_isCutSplit hval.1 hsplit hAB_inter hmAS_iff hmS_iff he).mp hQ
    exact ⟨markPred_eq_true_iff.mpr ((hmB_iff _ (hval.1 e he).1).mpr hB'.1),
      markPred_eq_true_iff.mpr ((hmB_iff _ (hval.1 e he).2).mpr hB'.2.1)⟩
  have hgAfit : gA + 1 + 1 < 2 ^ w := by unfold ordBuildSpace at hfit; dsimp only [gA]; wr_omega
  have hgBfit : gB + 1 + 1 < 2 ^ w := by unfold ordBuildSpace at hfit; dsimp only [gB, gA]; wr_omega
  sep_step from (x.H, y.markAS, y.markS) -- wrP
  sep_step -- mem[desc] := gA
  sep_step -- mem[desc + 6] := gB
  sep_step -- ret := gB + 1 + 1 + mB + mB
  have hret_eq : ret = h + usedG := by dsimp only [usedG, gB, gA, HA, HB, n, m, x] at *; wr_omega
  rw [← hused_split]
  refine se_ret_reg (v := ret) rfl ?_
  dsimp only [Spec.withCost, ordBuildGraphsSpec]
  sep_exists g, ov, mS, mAS, mBS, desc, h, gA, gB

wram_def ordBuildMapsSide (mapP : ℕ) (p1, l1, p2, l2, p3, l3, nid, h0) {
  d1 := h0
  d2 := d1 + l1
  d3 := d2 + l2
  x := mapP(p1, l1, nid, d1)
  x := mapP(p2, l2, nid, d2)
  x := mapP(p3, l3, nid, d3)
  ret := d3 + l3
  return ret
}

def ordBuildMapsSideSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (xs1, xs2, xs3, nid, r) args =>
    let usedS := xs1.length + xs2.length + xs3.length
    ⨆ (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (nidp : ℕ) (h0 : ℕ),
      ⌜args = [p1, xs1.length, p2, xs2.length, p3, xs3.length, nidp, h0] ∧
        (∀ u ∈ xs1, u < nid.length) ∧
        (∀ u ∈ xs2, u < nid.length) ∧
        (∀ u ∈ xs3, u < nid.length) ∧
        h0 + usedS < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list p1 xs1 * Assn.list p2 xs2 * Assn.list p3 xs3 *
      Assn.list nidp nid * Assn.tank h0 (usedS + r)
  post := fun (xs1, xs2, xs3, nid, r) args v =>
    let usedS := xs1.length + xs2.length + xs3.length
    ⨆ (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (nidp : ℕ) (h0 : ℕ),
      ⌜args = [p1, xs1.length, p2, xs2.length, p3, xs3.length, nidp, h0] ∧
        v = h0 + usedS⌝ *
      Assn.list p1 xs1 * Assn.list p2 xs2 * Assn.list p3 xs3 *
      Assn.list nidp nid *
      Assn.list h0 (xs1.map fun u => nid.getD u 0) *
      Assn.list (h0 + xs1.length) (xs2.map fun u => nid.getD u 0) *
      Assn.list (h0 + xs1.length + xs2.length) (xs3.map fun u => nid.getD u 0) *
      Assn.tank (h0 + usedS) r

theorem ordBuildMapsSide_meets {w : ℕ} {p : Program} {f mapP : ℕ}
    (hp : p.procs[f]? = some (ordBuildMapsSide mapP))
    (hmap : Meets w p mapP ((ordMapListSpec w).withCost fun z _ => 40 * z.1.length + 25)) :
    Meets w p f ((ordBuildMapsSideSpec w).withCost fun z _ =>
      40 * (z.1.length + z.2.1.length + z.2.2.1.length) + 150) := by
  sep_enter ⟨xs1, xs2, xs3, nid, r⟩ with h1 h2 h3 hfit hw
  wr_set usedS := xs1.length + xs2.length + xs3.length
  sep_apply Assn.tank_take h0 usedS r
  have hsp : usedS = xs1.length + (xs2.length + xs3.length) := by dsimp only [usedS]; wr_omega
  rw [hsp]
  sep_apply rep_split h0 xs1.length (xs2.length + xs3.length)
  sep_apply rep_split (h0 + xs1.length) xs2.length xs3.length
  sep_step -- d1
  sep_step -- d2
  sep_step -- d3
  subst hd3
  sep_step from (xs1, nid, List.replicate xs1.length 0) -- mapP 1
  sep_step from (xs2, nid, List.replicate xs2.length 0) -- mapP 2
  sep_step from (xs3, nid, List.replicate xs3.length 0) -- mapP 3
  sep_step -- ret := d3 + l3
  refine se_ret_reg (v := ret) rfl ?_
  dsimp only [Spec.withCost, ordBuildMapsSideSpec]
  sep_exists p1, p2, p3, nidp, h0

wram_def ordBuildMaps (mapSideP : ℕ) (ys, t, lp, ll, rp, rl, sPtr, sLen, nidA, nidB, desc, h1) {
  k := t / 2
  ysA := h1
  lpA := ysA + k
  spA := lpA + ll
  ysB := mapSideP(ys, k, lp, ll, sPtr, sLen, nidA, h1)
  spB := ysB + (t - k)
  rpB := spB + sLen
  ret := mapSideP(ys + k, t - k, sPtr, sLen, rp, rl, nidB, ysB)
  mem[desc + 2] := ysA
  mem[desc + 3] := lpA
  mem[desc + 4] := spA
  mem[desc + 5] := sLen
  mem[desc + 8] := ysB
  mem[desc + 9] := spB
  mem[desc + 10] := rpB
  return ret
}

/-- Named input for `ordBuildMaps`. -/
structure OrdMapsInput where
  Y : List ℕ
  L : List ℕ
  R : List ℕ
  S : List ℕ
  nidA : List ℕ
  nidB : List ℕ
  r : ℕ

def ordBuildMapsSpec (w : ℕ) : Spec OrdMapsInput where
  pre z args :=
    let k := z.Y.length / 2
    let usedM := k + z.L.length + z.S.length + (z.Y.length - k) + z.S.length + z.R.length
    ⨆ (ys : ℕ) (lp : ℕ) (rp : ℕ) (sPtr : ℕ) (nidAp : ℕ) (nidBp : ℕ) (desc : ℕ) (h1 : ℕ),
      ⌜args = [ys, z.Y.length, lp, z.L.length, rp, z.R.length, sPtr, z.S.length,
          nidAp, nidBp, desc, h1] ∧
        (∀ u ∈ z.Y.take k, u < z.nidA.length) ∧
        (∀ u ∈ z.L, u < z.nidA.length) ∧
        (∀ u ∈ z.S, u < z.nidA.length) ∧
        (∀ u ∈ z.Y.drop k, u < z.nidB.length) ∧
        (∀ u ∈ z.S, u < z.nidB.length) ∧
        (∀ u ∈ z.R, u < z.nidB.length) ∧
        h1 + usedM < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ys z.Y * Assn.list lp z.L * Assn.list rp z.R * Assn.list sPtr z.S *
      Assn.list nidAp z.nidA * Assn.list nidBp z.nidB *
      (desc + 2 ↦ 0) * (desc + 3 ↦ 0) * (desc + 4 ↦ 0) * (desc + 5 ↦ 0) *
      (desc + 8 ↦ 0) * (desc + 9 ↦ 0) * (desc + 10 ↦ 0) *
      Assn.tank h1 (usedM + z.r)
  post z args v :=
    let k := z.Y.length / 2
    let usedM := k + z.L.length + z.S.length + (z.Y.length - k) + z.S.length + z.R.length
    ⨆ (ys : ℕ) (lp : ℕ) (rp : ℕ) (sPtr : ℕ) (nidAp : ℕ) (nidBp : ℕ) (desc : ℕ) (h1 : ℕ)
      (ysAp : ℕ) (lpAp : ℕ) (spAp : ℕ) (ysBp : ℕ) (spBp : ℕ) (rpBp : ℕ),
      ⌜args = [ys, z.Y.length, lp, z.L.length, rp, z.R.length, sPtr, z.S.length,
          nidAp, nidBp, desc, h1] ∧
        v = h1 + usedM ∧
        ysAp = h1 ∧ lpAp = h1 + k ∧ spAp = h1 + k + z.L.length ∧
        ysBp = h1 + k + z.L.length + z.S.length ∧
        spBp = ysBp + (z.Y.length - k) ∧ rpBp = spBp + z.S.length⌝ *
      Assn.list ys z.Y * Assn.list lp z.L * Assn.list rp z.R *
      Assn.list sPtr z.S * Assn.list nidAp z.nidA * Assn.list nidBp z.nidB *
      (desc + 2 ↦ ysAp) * (desc + 3 ↦ lpAp) * (desc + 4 ↦ spAp) * (desc + 5 ↦ z.S.length) *
      (desc + 8 ↦ ysBp) * (desc + 9 ↦ spBp) * (desc + 10 ↦ rpBp) *
      Assn.list ysAp ((z.Y.take k).map fun u => z.nidA.getD u 0) *
      Assn.list lpAp (z.L.map fun u => z.nidA.getD u 0) *
      Assn.list spAp (z.S.map fun u => z.nidA.getD u 0) *
      Assn.list ysBp ((z.Y.drop k).map fun u => z.nidB.getD u 0) *
      Assn.list spBp (z.S.map fun u => z.nidB.getD u 0) *
      Assn.list rpBp (z.R.map fun u => z.nidB.getD u 0) *
      Assn.tank (h1 + usedM) z.r

set_option maxHeartbeats 400000 in
theorem ordBuildMaps_meets {w : ℕ} {p : Program} {f mapSideP : ℕ}
    (hp : p.procs[f]? = some (ordBuildMaps mapSideP))
    (hside : Meets w p mapSideP ((ordBuildMapsSideSpec w).withCost fun z _ =>
      40 * (z.1.length + z.2.1.length + z.2.2.1.length) + 150)) :
    Meets w p f ((ordBuildMapsSpec w).withCost fun z _ =>
      40 * (z.Y.length + z.L.length + z.R.length + 2 * z.S.length) + 400) := by
  sep_enter z with hIlt hLlt hSAlt hJlt hSBlt hRlt hfit hw
  wr_set t := z.Y.length
  wr_set k := t / 2
  have hk_le : k ≤ z.Y.length := Nat.div_le_self z.Y.length 2
  have hI_len : (z.Y.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk_le]
  have hJ_len : (z.Y.drop k).length = t - k := by simp [List.length_drop, t]
  wr_set uA := k + z.L.length + z.S.length
  wr_set uB := (t - k) + z.S.length + z.R.length
  have hsp : k + z.L.length + z.S.length + (t - k) + z.S.length + z.R.length + z.r =
      uA + (uB + z.r) := by dsimp only [uA, uB]; wr_omega
  rw [hsp]
  sep_step -- k := t / 2
  sep_step -- ysA := h1
  sep_step -- lpA := ysA + k
  sep_step -- spA := lpA + ll
  subst hspA
  sep_apply list_split ys (xs := z.Y) (h := k) hk_le
  have hfitA : h1 + ((z.Y.take k).length + z.L.length + z.S.length) < 2 ^ w := by
    rw [hI_len]; dsimp only [uA, uB, t, k] at *; wr_omega
  sep_step from (z.Y.take k, z.L, z.S, z.nidA, uB + z.r) with hysB
  sep_step -- spB := ysB + (t - k)
  sep_step -- rpB := spB + sLen
  subst hrpB
  have hfitB : ysB + ((z.Y.drop k).length + z.S.length + z.R.length) < 2 ^ w := by
    rw [hJ_len]; rw [hI_len] at hysB; dsimp only [uA, uB, t, k] at *; wr_omega
  have htankB : h1 + ((z.Y.take k).length + z.L.length + z.S.length) = ysB := by wr_omega
  have htankB_sz : uB + z.r = ((z.Y.drop k).length + z.S.length + z.R.length) + z.r := by
    rw [hJ_len]
  rw [htankB, htankB_sz]
  sep_step from (z.Y.drop k, z.S, z.R, z.nidB, z.r) with hret
  sep_apply list_join ys (xs := z.Y.take k) (ys := z.Y.drop k) (h := k) hI_len
  rw [List.take_append_drop]
  sep_step -- mem[desc + 2] := ysA
  sep_step -- mem[desc + 3] := lpA
  sep_step -- mem[desc + 4] := spA
  sep_step -- mem[desc + 5] := sLen
  sep_step -- mem[desc + 8] := ysB
  sep_step -- mem[desc + 9] := spB
  sep_step -- mem[desc + 10] := rpB
  have haddr_end : ysB + ((z.Y.drop k).length + z.S.length + z.R.length) =
      h1 + (k + z.L.length + z.S.length + (t - k) + z.S.length + z.R.length) := by
    rw [hI_len] at hysB; rw [hJ_len]; wr_omega
  rw [hI_len, hJ_len] at *
  rw [haddr_end]
  refine se_ret_reg (v := ret) rfl ?_
  dsimp only [Spec.withCost, ordBuildMapsSpec]
  sep_exists ys, lp, rp, sPtr, nidAp, nidBp, desc, h1,
    h1, (h1 + k), (h1 + k + z.L.length), ysB, (ysB + (t - k)), (ysB + (t - k) + z.S.length)

wram_def ordBuildChildren (buildGrP buildMpP : ℕ)
    (g, ov, ys, t, lp, ll, rp, rl, sPtr, sLen, mS, mAS, mBS, desc, h) {
  n := mem[g]
  h1 := buildGrP(g, ov, mS, mAS, mBS, desc, h)
  ret := buildMpP(ys, t, lp, ll, rp, rl, sPtr, sLen, h, h + n + n, desc, h1)
  return ret
}

def ordBuildChildrenSpec (w : ℕ) : Spec OrdBuildInput where
  pre y args :=
    let x := y.x
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ)
      (sPtr : ℕ) (mS : ℕ) (mAS : ℕ) (mBS : ℕ) (desc : ℕ) (h : ℕ),
      ⌜args = [g, ov, ys, x.Y.length, lp, x.L.length, rp, x.R.length,
          sPtr, y.S_list.length, mS, mAS, mBS, desc, h] ∧
        OrdRecValid x ∧ 2 ≤ x.Y.length ∧
        y.S_list.Nodup ∧ y.S_list.length ≤ x.d ∧ y.S_list.length ≤ x.H.n ∧
        (∀ u ∈ y.S_list, u < x.H.n) ∧
        y.markS.length = x.H.n ∧ y.markAS.length = x.H.n ∧
        x.H.IsCutSplit (Finset.range x.H.n)
          (x.L.toFinset ∪ (x.Y.take (x.Y.length / 2)).toFinset)
          ((x.Y.drop (x.Y.length / 2)).toFinset ∪ x.R.toFinset) y.A y.B ∧
        y.A ∩ y.B = y.S_list.toFinset ∧
        (∀ u < x.H.n, y.markAS.getD u 0 ≠ 0 ↔ u ∈ y.A) ∧
        (∀ u < x.H.n, y.markS.getD u 0 ≠ 0 ↔ u ∈ y.S_list.toFinset) ∧
        g + 1 + 1 < 2 ^ w ∧ h + ordBuildSpace x.H.n x.H.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.list sPtr y.S_list *
      Assn.list mS y.markS * Assn.list mAS y.markAS *
      Assn.list mBS (ordMarkB y.markAS y.markS x.H.n) *
      Assn.list desc (List.replicate 13 0) *
      Assn.tank h (ordBuildSpace x.H.n x.H.m + x.r)
  post y args v :=
    let x := y.x
    let HA := ordChildGraphA x.H y.markAS y.markS
    let HB := ordChildGraphB x.H y.markAS y.markS
    let mB := ordMarkB y.markAS y.markS x.H.n
    let ovA := ordChildOrigV x.origV y.markAS x.H.n
    let ovB := ordChildOrigV x.origV mB x.H.n
    let ysA := ordMapIds y.markAS (x.Y.take (x.Y.length / 2))
    let lpA := ordMapIds y.markAS x.L
    let spA := ordMapIds y.markAS y.S_list
    let ysB := ordMapIds mB (x.Y.drop (x.Y.length / 2))
    let spB := ordMapIds mB y.S_list
    let rpB := ordMapIds mB x.R
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ)
      (sPtr : ℕ) (mS : ℕ) (mAS : ℕ) (mBS : ℕ) (desc : ℕ) (h : ℕ)
      (gA : ℕ) (ovAp : ℕ) (ysAp : ℕ) (lpAp : ℕ) (spAp : ℕ)
      (gB : ℕ) (ovBp : ℕ) (ysBp : ℕ) (spBp : ℕ) (rpBp : ℕ) (used : ℕ) (rem : Assn),
      ⌜args = [g, ov, ys, x.Y.length, lp, x.L.length, rp, x.R.length,
          sPtr, y.S_list.length, mS, mAS, mBS, desc, h] ∧
        v = h + used ∧ used ≤ ordBuildSpace x.H.n x.H.m ∧
        gA + 1 + 1 < 2 ^ w ∧ gB + 1 + 1 < 2 ^ w ∧
        (Assn.list gA HA.encode * Assn.list ovAp ovA * Assn.list ysAp ysA *
          Assn.list lpAp lpA * Assn.list spAp spA *
          Assn.list gB HB.encode * Assn.list ovBp ovB * Assn.list ysBp ysB *
          Assn.list spBp spB * Assn.list rpBp rpB) * rem ≤ Assn.block h used⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.list sPtr y.S_list * Assn.list mS y.markS * Assn.list mAS y.markAS * Assn.list mBS mB *
      (desc ↦ gA) * (desc + 1 ↦ ovAp) * (desc + 2 ↦ ysAp) * (desc + 3 ↦ lpAp) *
      (desc + 4 ↦ spAp) * (desc + 5 ↦ y.S_list.length) *
      (desc + 6 ↦ gB) * (desc + 7 ↦ ovBp) * (desc + 8 ↦ ysBp) * (desc + 9 ↦ spBp) *
      (desc + 10 ↦ rpBp) * (desc + 11 ↦ HA.m) * (desc + 12 ↦ HB.m) *
      Assn.list gA HA.encode * Assn.list ovAp ovA * Assn.list ysAp ysA *
      Assn.list lpAp lpA * Assn.list spAp spA *
      Assn.list gB HB.encode * Assn.list ovBp ovB * Assn.list ysBp ysB *
      Assn.list spBp spB * Assn.list rpBp rpB *
      rem *
      Assn.tank (h + used) (ordBuildSpace x.H.n x.H.m - used + x.r)

theorem ordBuildChildren_meets {w : ℕ} {p : Program}
    {f buildGrP buildMpP : ℕ}
    (hp : p.procs[f]? = some (ordBuildChildren buildGrP buildMpP))
    (hgr : Meets w p buildGrP ((ordBuildGraphsSpec w).withCost fun y _ =>
      150 * y.x.H.n + 280 * y.x.H.m + 450))
    (hmp : Meets w p buildMpP ((ordBuildMapsSpec w).withCost fun z _ =>
      40 * (z.Y.length + z.L.length + z.R.length + 2 * z.S.length) + 400)) :
    Meets w p f ((ordBuildChildrenSpec w).withCost fun y _ =>
      500 * y.x.H.n + 300 * y.x.H.m + 950) := by
  sep_enter y with hval hY2 hSnd hS_d hS_n hS_lt hmS_len hmAS_len hsplit hAB_inter hmAS_iff hmS_iff hgfit hfit hw
  wr_set x := y.x
  wr_set n := x.H.n
  wr_set m := x.H.m
  wr_set t := x.Y.length
  wr_set k := t / 2
  wr_set mB := ordMarkB y.markAS y.markS n
  wr_set HA := ordChildGraphA x.H y.markAS y.markS
  wr_set HB := ordChildGraphB x.H y.markAS y.markS
  have hYle := hval.len_Y_le
  have hLle := hval.len_L_le
  have hRle := hval.len_R_le
  have h1w : 1 < 2 ^ w := by wr_omega
  have hm_sum : HA.m + HB.m ≤ m := ordChildGraph_m_sum x.H y.markAS y.markS
  sep_apply list_encode_eq g x.H
  sep_step -- n := mem[g]
  subst hn_1
  sep_apply (list_encode_eq g x.H).symm
  sep_step from y with husedG_le hgA_eq hgB_eq hgAfit hgBfit hh1
  wr_set usedG := 4 * n + (1 + 1 + (HA.m + HA.m)) + (1 + 1 + (HB.m + HB.m))
  wr_set usedM := k + x.L.length + y.S_list.length + (t - k) + y.S_list.length + x.R.length
  wr_set used := usedG + usedM
  have hused_le : used ≤ ordBuildSpace n m := by
    unfold ordBuildSpace; dsimp only [used, usedG, usedM, t, k, n, m, x] at *; wr_omega
  have htank_split : ordBuildSpace n m - usedG + x.r = usedM + (ordBuildSpace n m - used + x.r) := by
    dsimp only [used]; wr_omega
  have htank_split' : ordBuildSpace x.H.n x.H.m - usedG + x.r =
      usedM + (ordBuildSpace n m - used + x.r) := htank_split
  rw [htank_split']
  wr_set zM : OrdMapsInput := ⟨x.Y, x.L, x.R, y.S_list,
    newIdList n (markPred y.markAS) n, newIdList n (markPred mB) n,
    ordBuildSpace n m - used + x.r⟩
  have hnidA_len : zM.nidA.length = n := length_newIdList ..
  have hnidB_len : zM.nidB.length = n := length_newIdList ..
  have hI_lt : ∀ u ∈ x.Y.take k, u < zM.nidA.length := fun u hu =>
    hnidA_len ▸ hval.2.2.2.2.2.1 u (List.mem_of_mem_take hu)
  have hJ_lt : ∀ u ∈ x.Y.drop k, u < zM.nidB.length := fun u hu =>
    hnidB_len ▸ hval.2.2.2.2.2.1 u (List.mem_of_mem_drop hu)
  have hL_lt : ∀ u ∈ x.L, u < zM.nidA.length := fun u hu =>
    hnidA_len ▸ hval.2.2.2.2.2.2.2.2.1 u hu
  have hSA_lt : ∀ u ∈ y.S_list, u < zM.nidA.length := fun u hu => hnidA_len ▸ hS_lt u hu
  have hSB_lt : ∀ u ∈ y.S_list, u < zM.nidB.length := fun u hu => hnidB_len ▸ hS_lt u hu
  have hR_lt : ∀ u ∈ x.R, u < zM.nidB.length := fun u hu =>
    hnidB_len ▸ hval.2.2.2.2.2.2.2.2.2.2.2.1 u hu
  have hm_fit : h1 + usedM < 2 ^ w := by
    change h1 = h + usedG at hh1; wr_omega
  sep_step from zM with hysAp_eq hlpAp_eq hspAp_eq hysBp_eq hspBp_eq hrpBp_eq hret
  -- Rewrite the 6 mapped lists to `ordMapIds`
  have hB_eq : y.B = (Finset.range n \ y.A) ∪ y.S_list.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ y.A
      · exact Or.inr (hAB_inter ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · have hBV : y.B ⊆ Finset.range n := by rw [← hsplit.1]; exact Finset.subset_union_right
        exact Or.inl ⟨Finset.mem_range.mp (hBV hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hAB_inter.symm ▸ hvS)).2
  have hmB_iff : ∀ v < n, mB.getD v 0 ≠ 0 ↔ v ∈ y.B := fun v hv =>
    hB_eq ▸ ordMarkB_spec hmAS_iff hmS_iff v hv
  have hLA : x.L.toFinset ⊆ y.A := Finset.subset_union_left.trans hsplit.2.1
  have hIA : (x.Y.take k).toFinset ⊆ y.A := Finset.subset_union_right.trans hsplit.2.1
  have hJB : (x.Y.drop k).toFinset ⊆ y.B := Finset.subset_union_left.trans hsplit.2.2.1
  have hRB : x.R.toFinset ⊆ y.B := Finset.subset_union_right.trans hsplit.2.2.1
  have hSA : y.S_list.toFinset ⊆ y.A := hAB_inter ▸ Finset.inter_subset_left
  have hSB : y.S_list.toFinset ⊆ y.B := hAB_inter ▸ Finset.inter_subset_right
  have hm1 : (zM.Y.take k).map (fun u => zM.nidA.getD u 0) = ordMapIds y.markAS (x.Y.take k) :=
    list_map_newIdList fun u hu =>
      let hl := hval.2.2.2.2.2.1 u (List.mem_of_mem_take hu)
      ⟨hl, markPred_eq_true_iff.mpr ((hmAS_iff u hl).mpr (hIA (List.mem_toFinset.mpr hu)))⟩
  have hm2 : zM.L.map (fun u => zM.nidA.getD u 0) = ordMapIds y.markAS x.L :=
    list_map_newIdList fun u hu =>
      let hl := hval.2.2.2.2.2.2.2.2.1 u hu
      ⟨hl, markPred_eq_true_iff.mpr ((hmAS_iff u hl).mpr (hLA (List.mem_toFinset.mpr hu)))⟩
  have hm3 : zM.S.map (fun u => zM.nidA.getD u 0) = ordMapIds y.markAS y.S_list :=
    list_map_newIdList fun u hu =>
      let hl := hS_lt u hu
      ⟨hl, markPred_eq_true_iff.mpr ((hmAS_iff u hl).mpr (hSA (List.mem_toFinset.mpr hu)))⟩
  have hm4 : (zM.Y.drop k).map (fun u => zM.nidB.getD u 0) = ordMapIds mB (x.Y.drop k) :=
    list_map_newIdList fun u hu =>
      let hl := hval.2.2.2.2.2.1 u (List.mem_of_mem_drop hu)
      ⟨hl, markPred_eq_true_iff.mpr ((hmB_iff u hl).mpr (hJB (List.mem_toFinset.mpr hu)))⟩
  have hm5 : zM.S.map (fun u => zM.nidB.getD u 0) = ordMapIds mB y.S_list :=
    list_map_newIdList fun u hu =>
      let hl := hS_lt u hu
      ⟨hl, markPred_eq_true_iff.mpr ((hmB_iff u hl).mpr (hSB (List.mem_toFinset.mpr hu)))⟩
  have hm6 : zM.R.map (fun u => zM.nidB.getD u 0) = ordMapIds mB x.R :=
    list_map_newIdList fun u hu =>
      let hl := hval.2.2.2.2.2.2.2.2.2.2.2.1 u hu
      ⟨hl, markPred_eq_true_iff.mpr ((hmB_iff u hl).mpr (hRB (List.mem_toFinset.mpr hu)))⟩
  have hret_eq : ret = h + used := by
    change h1 = h + usedG at hh1
    dsimp only [zM, used, usedG, usedM, t, k, n, m, x] at *; wr_omega
  have haddr_eq : h1 + usedM = h + used := by
    change h1 = h + usedG at hh1
    dsimp only [zM, used, usedG, usedM, t, k, n, m, x] at *; wr_omega
  rw [hm1, hm2, hm3, hm4, hm5, hm6, haddr_eq]
  wr_set ovA := ordChildOrigV x.origV y.markAS n
  wr_set ovB := ordChildOrigV x.origV mB n
  wr_set remB : Assn :=
    Assn.list h zM.nidA * Assn.list (h + n + n) zM.nidB *
    Assn.block (h + n + ovA.length) (n - ovA.length) *
    Assn.block (h + n + n + n + ovB.length) (n - ovB.length)
  have hremB_le :
      (Assn.list gA HA.encode * Assn.list (h + n) ovA *
        Assn.list ysAp (ordMapIds y.markAS (x.Y.take k)) *
        Assn.list lpAp (ordMapIds y.markAS x.L) *
        Assn.list spAp (ordMapIds y.markAS y.S_list) *
        Assn.list gB HB.encode * Assn.list (h + n + n + n) ovB *
        Assn.list ysBp (ordMapIds mB (x.Y.drop k)) *
        Assn.list spBp (ordMapIds mB y.S_list) *
        Assn.list rpBp (ordMapIds mB x.R)) * remB ≤ Assn.block h used := by
    have hovA_le : ovA.length ≤ n := by
      dsimp only [ovA, ordChildOrigV]; rw [List.length_map]; exact subOrigV_length_le ..
    have hovB_le : ovB.length ≤ n := by
      dsimp only [ovB, ordChildOrigV]; rw [List.length_map]; exact subOrigV_length_le ..
    have b1 := Assn.list_le_block (a := h) hnidA_len
    have b2 := Assn.list_le_block (a := h + n) (l := ovA) rfl
    have b3 := Assn.list_le_block (a := h + n + n) hnidB_len
    have b4 := Assn.list_le_block (a := h + n + n + n) (l := ovB) rfl
    have b5 := Assn.list_le_block (a := gA) (ord_graph_encode_len HA)
    have b6 := Assn.list_le_block (a := gB) (ord_graph_encode_len HB)
    have b7 := Assn.list_le_block (a := ysAp) (show (ordMapIds y.markAS (x.Y.take k)).length = k by simp [ordMapIds_length]; wr_omega)
    have b8 := Assn.list_le_block (a := lpAp) (ordMapIds_length y.markAS x.L)
    have b9 := Assn.list_le_block (a := spAp) (ordMapIds_length y.markAS y.S_list)
    have b10 := Assn.list_le_block (a := ysBp) (show (ordMapIds mB (x.Y.drop k)).length = t - k by simp [ordMapIds_length, t])
    have b11 := Assn.list_le_block (a := spBp) (ordMapIds_length mB y.S_list)
    have b12 := Assn.list_le_block (a := rpBp) (ordMapIds_length mB x.R)
    have hle1 := Assn.mul_le_mul_of_le b1 b2
    have hle2 := Assn.mul_le_mul_of_le hle1 (le_refl (Assn.block (h + n + ovA.length) (n - ovA.length)))
    have hle3 := Assn.mul_le_mul_of_le hle2 b3
    have hle4 := Assn.mul_le_mul_of_le hle3 b4
    have hle5 := Assn.mul_le_mul_of_le hle4 (le_refl (Assn.block (h + n + n + n + ovB.length) (n - ovB.length)))
    have hle6 := Assn.mul_le_mul_of_le hle5 b5
    have hle7 := Assn.mul_le_mul_of_le hle6 b6
    have hle8 := Assn.mul_le_mul_of_le hle7 b7
    have hle9 := Assn.mul_le_mul_of_le hle8 b8
    have hle10 := Assn.mul_le_mul_of_le hle9 b9
    have hle11 := Assn.mul_le_mul_of_le hle10 b10
    have hle12 := Assn.mul_le_mul_of_le hle11 b11
    have hle13 := Assn.mul_le_mul_of_le hle12 b12
    calc (Assn.list gA HA.encode * Assn.list (h + n) ovA *
            Assn.list ysAp (ordMapIds y.markAS (x.Y.take k)) *
            Assn.list lpAp (ordMapIds y.markAS x.L) *
            Assn.list spAp (ordMapIds y.markAS y.S_list) *
            Assn.list gB HB.encode * Assn.list (h + n + n + n) ovB *
            Assn.list ysBp (ordMapIds mB (x.Y.drop k)) *
            Assn.list spBp (ordMapIds mB y.S_list) *
            Assn.list rpBp (ordMapIds mB x.R)) * remB
        = Assn.list h zM.nidA * Assn.list (h + n) ovA *
          Assn.block (h + n + ovA.length) (n - ovA.length) *
          Assn.list (h + n + n) zM.nidB * Assn.list (h + n + n + n) ovB *
          Assn.block (h + n + n + n + ovB.length) (n - ovB.length) *
          Assn.list gA HA.encode * Assn.list gB HB.encode *
          Assn.list ysAp (ordMapIds y.markAS (x.Y.take k)) *
          Assn.list lpAp (ordMapIds y.markAS x.L) *
          Assn.list spAp (ordMapIds y.markAS y.S_list) *
          Assn.list ysBp (ordMapIds mB (x.Y.drop k)) *
          Assn.list spBp (ordMapIds mB y.S_list) *
          Assn.list rpBp (ordMapIds mB x.R) := by dsimp only [remB]; ac_rfl
      _ ≤ Assn.block h n * Assn.block (h + n) ovA.length *
          Assn.block (h + n + ovA.length) (n - ovA.length) *
          Assn.block (h + n + n) n * Assn.block (h + n + n + n) ovB.length *
          Assn.block (h + n + n + n + ovB.length) (n - ovB.length) *
          Assn.block gA (2 + 2 * HA.m) * Assn.block gB (2 + 2 * HB.m) *
          Assn.block ysAp k * Assn.block lpAp x.L.length * Assn.block spAp y.S_list.length *
          Assn.block ysBp (t - k) * Assn.block spBp y.S_list.length * Assn.block rpBp x.R.length := hle13
      _ = Assn.block h used := by
          change h1 = h + usedG at hh1
          have hgA' : gA = h + n + n + n + n := hgA_eq
          have hgB' : gB = gA + 1 + 1 + HA.m + HA.m := hgB_eq
          have hysA' : ysAp = h1 := hysAp_eq
          have hlpA' : lpAp = h1 + k := hlpAp_eq
          have hspA' : spAp = h1 + k + x.L.length := hspAp_eq
          have hysB' : ysBp = h1 + k + x.L.length + y.S_list.length := hysBp_eq
          have hspB' : spBp = ysBp + (t - k) := hspBp_eq
          have hrpB' : rpBp = spBp + y.S_list.length := hrpBp_eq
          rw [ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega),
            ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega),
            ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega),
            ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega),
            ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega),
            ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega),
            ord_block_add_eq (by wr_omega)]
          congr 1; dsimp only [used, usedG, usedM, t, k, n, m, x] at *; wr_omega
  refine se_ret_reg (v := ret) rfl ?_
  dsimp only [Spec.withCost, ordBuildChildrenSpec]
  sep_exists g, ov, ys, lp, rp, sPtr, mS, mAS, mBS, desc, h,
    gA, (h + n), ysAp, lpAp, spAp, gB, (h + n + n + n), ysBp, spBp, rpBp, used,
    (Assn.list h zM.nidA * Assn.list (h + n + n) zM.nidB *
      Assn.block (h + n + ovA.length) (n - ovA.length) *
      Assn.block (h + n + n + n + ovB.length) (n - ovB.length))
  dsimp only [zM, x, n, m, t, k, used, usedG, usedM] at *; wr_omega

/-! ## Step 4: `ordSplitStep` -/

wram_def ordSplitStep (runCutP buildChP : ℕ) (g, ov, ys, t, lp, ll, rp, rl, d, h) {
  desc := h
  outInfo := h + 13
  h1 := runCutP(g, ys, t, lp, ll, rp, rl, d, outInfo, h + 18)
  sPtr := mem[outInfo]
  sLen := mem[outInfo + 1]
  mS := mem[outInfo + 2]
  mAS := mem[outInfo + 3]
  mBS := mem[outInfo + 4]
  h2 := buildChP(g, ov, ys, t, lp, ll, rp, rl, sPtr, sLen, mS, mAS, mBS, desc, h1)
  return h2
}

/-- Specification of `ordSplitStep`: produces both valid child recursive inputs `xL`, `xR` with
`xL.H.n + xR.H.n ≤ x.H.n + x.d`, `xL.H.m + xR.H.m ≤ x.H.m`, their encoded layouts in memory,
the 11-word descriptor at `h`, remaining tank after at most `40 * (n + m + 1)` words, and the
`OrdResult` combination implication. -/
def ordSplitStepSpec (w : ℕ) : Spec OrdRecInput where
  pre x args :=
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (h : ℕ),
      ⌜args = [g, ov, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, h] ∧
        OrdRecValid x ∧ 2 ≤ x.Y.length ∧
        g + 1 + 1 < 2 ^ w ∧ x.d + 1 < 2 ^ w ∧
        h + 40 * (x.H.n + x.H.m + 1) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.tank h (40 * (x.H.n + x.H.m + 1) + x.r)
  post x args v :=
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (h : ℕ)
      (gA : ℕ) (ovAp : ℕ) (ysAp : ℕ) (lpAp : ℕ) (spAp : ℕ)
      (gB : ℕ) (ovBp : ℕ) (ysBp : ℕ) (spBp : ℕ) (rpBp : ℕ)
      (xL : OrdRecInput) (xR : OrdRecInput) (used : ℕ) (rem : Assn),
      ⌜args = [g, ov, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, h] ∧
        v = h + used ∧ used ≤ 40 * (x.H.n + x.H.m + 1) ∧
        xL.d = x.d ∧ xR.d = x.d ∧
        xL.Y.length = x.Y.length / 2 ∧ xR.Y.length = x.Y.length - x.Y.length / 2 ∧
        xL.L.length = x.L.length ∧ xL.R.length = xR.L.length ∧ xR.R.length = x.R.length ∧
        OrdRecValid xL ∧ OrdRecValid xR ∧
        xL.H.n + xR.H.n ≤ x.H.n + x.d ∧ xL.H.m + xR.H.m ≤ x.H.m ∧
        gA + 1 + 1 < 2 ^ w ∧ gB + 1 + 1 < 2 ^ w ∧
        (∀ DsL PsL DsR PsR,
          OrdResult xL.d xL.H xL.origV xL.Y xL.L xL.R DsL PsL →
          OrdResult xR.d xR.H xR.origV xR.Y xR.L xR.R DsR PsR →
          OrdResult x.d x.H x.origV x.Y x.L x.R (DsL ++ DsR) (PsL ++ PsR)) ∧
        ((h ↦ gA) * (h + 1 ↦ ovAp) * (h + 2 ↦ ysAp) * (h + 3 ↦ lpAp) *
          (h + 4 ↦ spAp) * (h + 5 ↦ xL.R.length) *
          (h + 6 ↦ gB) * (h + 7 ↦ ovBp) * (h + 8 ↦ ysBp) * (h + 9 ↦ spBp) *
          (h + 10 ↦ rpBp) *
          Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
          Assn.list lpAp xL.L * Assn.list spAp xL.R *
          Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
          Assn.list spBp xR.L * Assn.list rpBp xR.R) * rem ≤ Assn.block h used⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      (h ↦ gA) * (h + 1 ↦ ovAp) * (h + 2 ↦ ysAp) * (h + 3 ↦ lpAp) *
      (h + 4 ↦ spAp) * (h + 5 ↦ xL.R.length) *
      (h + 6 ↦ gB) * (h + 7 ↦ ovBp) * (h + 8 ↦ ysBp) * (h + 9 ↦ spBp) *
      (h + 10 ↦ rpBp) *
      Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
      Assn.list lpAp xL.L * Assn.list spAp xL.R *
      Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
      Assn.list spBp xR.L * Assn.list rpBp xR.R *
      rem *
      Assn.tank (h + used) (40 * (x.H.n + x.H.m + 1) - used + x.r)

theorem ordSplitStep_meets {w : ℕ} {p : Program}
    {f runCutP buildChP Kcut : ℕ}
    (hp : p.procs[f]? = some (ordSplitStep runCutP buildChP))
    (hcut : Meets w p runCutP ((ordRunCutSpec w).withCost fun x _ =>
      Kcut * ((x.d + 1) * (x.H.n + x.H.m + 1))))
    (hbuild : Meets w p buildChP ((ordBuildChildrenSpec w).withCost fun y _ =>
      500 * y.x.H.n + 300 * y.x.H.m + 950)) :
    Meets w p f ((ordSplitStepSpec w).withCost fun x _ =>
      (Kcut + 1050) * ((x.d + 1) * (x.H.n + x.H.m + 1))) := by
  sep_enter x with hval hY2 hgfit hd1fit hfit hw
  wr_set n := x.H.n
  wr_set m := x.H.m
  wr_set rem := 40 * (n + m + 1) - (18 + ordRunCutSpace n m + ordBuildSpace n m)
  have hbud : 18 + ordRunCutSpace n m + ordBuildSpace n m ≤ 40 * (n + m + 1) := by
    unfold ordRunCutSpace ordBuildSpace; wr_omega
  have htank_eq : 40 * (n + m + 1) + x.r =
      18 + (ordRunCutSpace n m + (ordBuildSpace n m + (rem + x.r))) := by wr_omega
  rw [htank_eq]
  sep_apply Assn.tank_take h 18 (ordRunCutSpace n m + (ordBuildSpace n m + (rem + x.r)))
  sep_apply rep_split h 13 5
  sep_step -- desc := h
  sep_step -- outInfo := h + 13
  have hcut_fit : h + 18 + ordRunCutSpace x.H.n x.H.m < 2 ^ w := by
    change h + 18 + ordRunCutSpace n m < 2 ^ w; wr_omega
  -- Call `ordRunCut`
  sep_step from { x with r := ordBuildSpace n m + (rem + x.r) }
    with hSnd hS_d hS_n hS_lt hmS_len hmAS_len hsplit hAB_inter hmAS_iff hmS_iff hrem_cut hh1
  sep_step -- sPtr
  sep_step -- sLen
  sep_step -- mS
  sep_step -- mAS
  sep_step -- mBS
  -- Call `ordBuildChildren`
  wr_set yB : OrdBuildInput := ⟨{ x with r := rem + x.r }, S_list, markS, markAS, A, B⟩
  have hbuild_fit : h1 + ordBuildSpace yB.x.H.n yB.x.H.m < 2 ^ w := by
    change h1 = h + 18 + ordRunCutSpace n m at hh1
    change h1 + ordBuildSpace n m < 2 ^ w; wr_omega
  sep_step from yB with hused_le hgAfit hgBfit hrem_build
  change used ≤ ordBuildSpace n m at hused_le
  change h1 = h + 18 + ordRunCutSpace n m at hh1
  -- Construct `xL` and `xR` and verify all invariants
  wr_set mB := ordMarkB markAS markS n
  wr_set HA := ordChildGraphA x.H markAS markS
  wr_set HB := ordChildGraphB x.H markAS markS
  wr_set xL : OrdRecInput := ⟨x.d, HA, ordChildOrigV x.origV markAS n,
    ordMapIds markAS (x.Y.take (x.Y.length / 2)),
    ordMapIds markAS x.L, ordMapIds markAS S_list, 0⟩
  wr_set xR : OrdRecInput := ⟨x.d, HB, ordChildOrigV x.origV mB n,
    ordMapIds mB (x.Y.drop (x.Y.length / 2)),
    ordMapIds mB S_list, ordMapIds mB x.R, 0⟩
  have hB_eq : B = (Finset.range n \ A) ∪ S_list.toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hvB
      by_cases hvA : v ∈ A
      · exact Or.inr (hAB_inter ▸ Finset.mem_inter.mpr ⟨hvA, hvB⟩)
      · have hBV : B ⊆ Finset.range n := by rw [← hsplit.1]; exact Finset.subset_union_right
        exact Or.inl ⟨Finset.mem_range.mp (hBV hvB), hvA⟩
    · rintro (⟨hv, hvnA⟩ | hvS)
      · exact (Finset.mem_union.mp (hsplit.1.symm ▸ Finset.mem_range.mpr hv)).resolve_left hvnA
      · exact (Finset.mem_inter.mp (hAB_inter.symm ▸ hvS)).2
  have hmB_iff : ∀ v < n, mB.getD v 0 ≠ 0 ↔ v ∈ B := fun v hv =>
    hB_eq ▸ ordMarkB_spec hmAS_iff hmS_iff v hv
  have hLA : x.L.toFinset ⊆ A := Finset.subset_union_left.trans hsplit.2.1
  have hIA : (x.Y.take (x.Y.length / 2)).toFinset ⊆ A := Finset.subset_union_right.trans hsplit.2.1
  have hJB : (x.Y.drop (x.Y.length / 2)).toFinset ⊆ B := Finset.subset_union_left.trans hsplit.2.2.1
  have hRB : x.R.toFinset ⊆ B := Finset.subset_union_right.trans hsplit.2.2.1
  have hSA : S_list.toFinset ⊆ A := hAB_inter ▸ Finset.inter_subset_left
  have hSB : S_list.toFinset ⊆ B := hAB_inter ▸ Finset.inter_subset_right
  have hI_in : ∀ u ∈ x.Y.take (x.Y.length / 2), u < n ∧ markPred markAS u = true := fun u hu =>
    let hu_lt := hval.2.2.2.2.2.1 u (List.mem_of_mem_take hu)
    ⟨hu_lt, markPred_eq_true_iff.mpr ((hmAS_iff u hu_lt).mpr (hIA (List.mem_toFinset.mpr hu)))⟩
  have hL_in : ∀ u ∈ x.L, u < n ∧ markPred markAS u = true := fun u hu =>
    let hu_lt := hval.2.2.2.2.2.2.2.2.1 u hu
    ⟨hu_lt, markPred_eq_true_iff.mpr ((hmAS_iff u hu_lt).mpr (hLA (List.mem_toFinset.mpr hu)))⟩
  have hSA_in : ∀ u ∈ S_list, u < n ∧ markPred markAS u = true := fun u hu =>
    let hu_lt := hS_lt u hu
    ⟨hu_lt, markPred_eq_true_iff.mpr ((hmAS_iff u hu_lt).mpr (hSA (List.mem_toFinset.mpr hu)))⟩
  have hJ_in : ∀ u ∈ x.Y.drop (x.Y.length / 2), u < n ∧ markPred mB u = true := fun u hu =>
    let hu_lt := hval.2.2.2.2.2.1 u (List.mem_of_mem_drop hu)
    ⟨hu_lt, markPred_eq_true_iff.mpr ((hmB_iff u hu_lt).mpr (hJB (List.mem_toFinset.mpr hu)))⟩
  have hSB_in : ∀ u ∈ S_list, u < n ∧ markPred mB u = true := fun u hu =>
    let hu_lt := hS_lt u hu
    ⟨hu_lt, markPred_eq_true_iff.mpr ((hmB_iff u hu_lt).mpr (hSB (List.mem_toFinset.mpr hu)))⟩
  have hR_in : ∀ u ∈ x.R, u < n ∧ markPred mB u = true := fun u hu =>
    let hu_lt := hval.2.2.2.2.2.2.2.2.2.2.2.1 u hu
    ⟨hu_lt, markPred_eq_true_iff.mpr ((hmB_iff u hu_lt).mpr (hRB (List.mem_toFinset.mpr hu)))⟩
  have hvalL : OrdRecValid xL :=
    ⟨ordChildGraphA_isValid hval.1 markAS markS,
      ordChildOrigV_length .., ordChildOrigV_nodup hval.2.1 hval.2.2.1,
      List.length_pos_iff.mp (by rw [ordMapIds_length, List.length_take]; wr_omega),
      ordMapIds_nodup (hval.2.2.2.2.1.sublist (List.take_sublist _ _)) hI_in,
      ordMapIds_lt hI_in,
      ordMapIds_nodup hval.2.2.2.2.2.2.1 hL_in,
      by rw [ordMapIds_length]; exact hval.2.2.2.2.2.2.2.1,
      ordMapIds_lt hL_in,
      ordMapIds_nodup hSnd hSA_in,
      by rw [ordMapIds_length]; exact hS_d,
      ordMapIds_lt hSA_in,
      ordCutInv_left hval.1 hY2 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.1
        hval.2.2.2.2.2.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2 hsplit hAB_inter hmAS_iff hmS_iff⟩
  have hvalR : OrdRecValid xR :=
    ⟨ordChildGraphB_isValid hval.1 hsplit hAB_inter hmAS_iff hmS_iff,
      ordChildOrigV_length .., ordChildOrigV_nodup hval.2.1 hval.2.2.1,
      List.length_pos_iff.mp (by rw [ordMapIds_length, List.length_drop]; wr_omega),
      ordMapIds_nodup (hval.2.2.2.2.1.sublist (List.drop_sublist _ _)) hJ_in,
      ordMapIds_lt hJ_in,
      ordMapIds_nodup hSnd hSB_in,
      by rw [ordMapIds_length]; exact hS_d,
      ordMapIds_lt hSB_in,
      ordMapIds_nodup hval.2.2.2.2.2.2.2.2.2.1 hR_in,
      by rw [ordMapIds_length]; exact hval.2.2.2.2.2.2.2.2.2.2.1,
      ordMapIds_lt hR_in,
      ordCutInv_right hval.1 hY2 hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.1
        hval.2.2.2.2.2.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.2 hsplit hAB_inter hmAS_iff hmS_iff⟩
  have hn_sum : xL.H.n + xR.H.n ≤ x.H.n + x.d := by
    have h1 := ordChildGraph_n_sum hsplit hAB_inter hmAS_iff hmS_iff
    have h2 : S_list.toFinset.card ≤ x.d := by rw [List.toFinset_card_of_nodup hSnd]; exact hS_d
    change (ordChildGraphA x.H markAS markS).n + (ordChildGraphB x.H markAS markS).n ≤ x.H.n + x.d
    wr_omega
  have hm_sum : xL.H.m + xR.H.m ≤ x.H.m := ordChildGraph_m_sum x.H markAS markS
  have hcomb : ∀ DsL PsL DsR PsR,
      OrdResult xL.d xL.H xL.origV xL.Y xL.L xL.R DsL PsL →
      OrdResult xR.d xR.H xR.origV xR.Y xR.L xR.R DsR PsR →
      OrdResult x.d x.H x.origV x.Y x.L x.R (DsL ++ DsR) (PsL ++ PsR) :=
    fun DsL PsL DsR PsR hL hR =>
      ordResult_combine hval.1 hval.2.1 hval.2.2.1 hY2 hval.2.2.2.2.2.1
        hval.2.2.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2.2.2.1 hsplit hAB_inter
        (by rw [List.toFinset_card_of_nodup hSnd]; exact hS_d) hmAS_iff hmS_iff hL hR
  wr_set totUsed := 18 + ordRunCutSpace n m + used
  have htotUsed_le : totUsed ≤ 40 * (n + m + 1) := by dsimp only [totUsed]; wr_omega
  have htank_rem : ordBuildSpace n m - used + (rem + x.r) =
      40 * (n + m + 1) - totUsed + x.r := by dsimp only [totUsed, rem]; wr_omega
  have hxLR_len : yB.S_list.length = xL.R.length := (ordMapIds_length ..).symm
  have haddr_tot : h1 + used = h + totUsed := by dsimp only [totUsed]; wr_omega
  have htank_rem' : ordBuildSpace yB.x.H.n yB.x.H.m - used + yB.x.r =
      40 * (x.H.n + x.H.m + 1) - totUsed + x.r := htank_rem
  have hxLY : xL.Y.length = x.Y.length / 2 := by simp [xL, ordMapIds_length]; wr_omega
  have hxRY : xR.Y.length = x.Y.length - x.Y.length / 2 := by simp [xR, ordMapIds_length]
  have hxLL : xL.L.length = x.L.length := by simp [xL, ordMapIds_length]
  have hxLRL : xL.R.length = xR.L.length := by simp [xL, xR, ordMapIds_length]
  have hxRR : xR.R.length = x.R.length := by simp [xR, ordMapIds_length]
  rw [hxLR_len, haddr_tot, htank_rem']
  wr_set remSp : Assn :=
    (h + 11 ↦ HA.m) * (h + 12 ↦ HB.m) *
    (h + 13 ↦ sPtr) * (h + 13 + 1 ↦ xL.R.length) *
    (h + 13 + 2 ↦ mS) * (h + 13 + 3 ↦ mAS) * (h + 13 + 4 ↦ mBS) *
    Assn.list sPtr S_list * Assn.list mS markS * Assn.list mAS markAS *
    Assn.list mBS mB * rem_1 * rem_2
  have hremSp_le :
      ((h ↦ gA) * (h + 1 ↦ ovAp) * (h + 2 ↦ ysAp) * (h + 3 ↦ lpAp) *
        (h + 4 ↦ spAp) * (h + 5 ↦ xL.R.length) *
        (h + 6 ↦ gB) * (h + 7 ↦ ovBp) * (h + 8 ↦ ysBp) * (h + 9 ↦ spBp) *
        (h + 10 ↦ rpBp) *
        Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
        Assn.list lpAp xL.L * Assn.list spAp xL.R *
        Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
        Assn.list spBp xR.L * Assn.list rpBp xR.R) * remSp ≤ Assn.block h totUsed := by
    have h18 :
        (h ↦ gA) * (h + 1 ↦ ovAp) * (h + 2 ↦ ysAp) * (h + 3 ↦ lpAp) *
        (h + 4 ↦ spAp) * (h + 5 ↦ xL.R.length) *
        (h + 6 ↦ gB) * (h + 7 ↦ ovBp) * (h + 8 ↦ ysBp) * (h + 9 ↦ spBp) *
        (h + 10 ↦ rpBp) * (h + 11 ↦ HA.m) * (h + 12 ↦ HB.m) *
        (h + 13 ↦ sPtr) * (h + 13 + 1 ↦ xL.R.length) *
        (h + 13 + 2 ↦ mS) * (h + 13 + 3 ↦ mAS) * (h + 13 + 4 ↦ mBS) ≤ Assn.block h 18 := by
      calc _ ≤ Assn.block h 1 * Assn.block (h + 1) 1 * Assn.block (h + 2) 1 * Assn.block (h + 3) 1 *
            Assn.block (h + 4) 1 * Assn.block (h + 5) 1 * Assn.block (h + 6) 1 * Assn.block (h + 7) 1 *
            Assn.block (h + 8) 1 * Assn.block (h + 9) 1 * Assn.block (h + 10) 1 * Assn.block (h + 11) 1 *
            Assn.block (h + 12) 1 * Assn.block (h + 13) 1 * Assn.block (h + 13 + 1) 1 *
            Assn.block (h + 13 + 2) 1 * Assn.block (h + 13 + 3) 1 * Assn.block (h + 13 + 4) 1 := by
            repeat' apply Assn.mul_le_mul_of_le
            all_goals exact ord_pt_le_block _ _
        _ = Assn.block h 18 := by
            repeat rw [ord_block_add_eq (by wr_omega)]
    calc _ = ((h ↦ gA) * (h + 1 ↦ ovAp) * (h + 2 ↦ ysAp) * (h + 3 ↦ lpAp) *
              (h + 4 ↦ spAp) * (h + 5 ↦ xL.R.length) *
              (h + 6 ↦ gB) * (h + 7 ↦ ovBp) * (h + 8 ↦ ysBp) * (h + 9 ↦ spBp) *
              (h + 10 ↦ rpBp) * (h + 11 ↦ HA.m) * (h + 12 ↦ HB.m) *
              (h + 13 ↦ sPtr) * (h + 13 + 1 ↦ xL.R.length) *
              (h + 13 + 2 ↦ mS) * (h + 13 + 3 ↦ mAS) * (h + 13 + 4 ↦ mBS)) *
            ((Assn.list sPtr S_list * Assn.list mS markS * Assn.list mAS markAS *
              Assn.list mBS mB) * rem_1) *
            ((Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
              Assn.list lpAp xL.L * Assn.list spAp xL.R *
              Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
              Assn.list spBp xR.L * Assn.list rpBp xR.R) * rem_2) := by dsimp only [remSp]; ac_rfl
      _ ≤ Assn.block h 18 * Assn.block (h + 18) (ordRunCutSpace n m) * Assn.block h1 used :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h18 hrem_cut) hrem_build
      _ = Assn.block h totUsed := by
          rw [ord_block_add_eq (by wr_omega), ord_block_add_eq (by wr_omega)]
  dsimp only [remSp] at hremSp_le
  refine se_ret_reg rfl ?_
  dsimp only [Spec.withCost, ordSplitStepSpec]
  sep_exists g, ov, ys, lp, rp, h, gA, ovAp, ysAp, lpAp, spAp, gB, ovBp, ysBp, spBp, rpBp,
    xL, xR, totUsed,
    ((h + 11 ↦ HA.m) * (h + 12 ↦ HB.m) *
      (h + 13 ↦ sPtr) * (h + 13 + 1 ↦ xL.R.length) *
      (h + 13 + 2 ↦ mS) * (h + 13 + 3 ↦ mAS) * (h + 13 + 4 ↦ mBS) *
      Assn.list sPtr S_list * Assn.list mS markS * Assn.list mAS markAS *
      Assn.list mBS mB * rem_1 * rem_2)
  have hnm_le : n + m + 1 ≤ (x.d + 1) * (n + m + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos x.d)
  have h1050 : 1050 * (n + m + 1) ≤ 1050 * ((x.d + 1) * (n + m + 1)) :=
    Nat.mul_le_mul_left 1050 hnm_le
  have hsum : (Kcut + 1050) * ((x.d + 1) * (n + m + 1)) =
      Kcut * ((x.d + 1) * (n + m + 1)) + 1050 * ((x.d + 1) * (n + m + 1)) := by ring
  dsimp only [yB, n, m] at *
  wr_omega

end MinorDecomp
