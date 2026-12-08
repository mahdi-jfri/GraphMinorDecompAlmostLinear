module

public import MinorDecomp.Drivers.SplitSmallBag
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Heavy-component sub-procedures for Lemma 5.1 (`SplitHeavyCompProcs`)

Implements and verifies the three helper procedures invoked by `splitFindHeavyComp`:

1. `splitAccumWeights`: accumulates per-component vertex weights into `compWt[0..c)` and
   returns `weights.sum`.
2. `splitFindHeavyId`: scans `compWt[0..c)` for a component `k` with `totWt / 2 < compWt[k]`,
   returning `k` or `n` if none exists.
3. `splitCollectKD`: builds `K = K₀ ++ Y` and `D = X ++ Y` (with `Y = B ∩ C_heavy`), writing
   `(K.length, D.length)` into `(infoPtr, infoPtr + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. `splitAccumWeights` -/

/-- Sum weights of all vertices `< n` into `compWt[L[u]]` for vertices with `L[u] < c`, returning
the total weight `weights.sum`. -/
wram_def splitAccumWeights (wtPtr, n, compP, c, compWtPtr) {
  tot := 0
  for u in 0 .. n {
    wu := mem[wtPtr + u]
    tot := tot + wu
    cid := mem[compP + u]
    if cid < c {
      old := mem[compWtPtr + cid]
      mem[compWtPtr + cid] := old + wu
      old := 0
    }
    wu := 0; cid := 0
  }
  return tot
}

/-- Partial component weight sum over vertices `u < bound` with `L.getD u 0 = k`. -/
def compWtPrefix (weights L : List ℕ) (bound k : ℕ) : ℕ :=
  ∑ u ∈ (Finset.range bound).filter (fun u => L.getD u 0 = k), weights.getD u 0

private lemma compWtPrefix_zero (weights L : List ℕ) (k : ℕ) :
    compWtPrefix weights L 0 k = 0 := by simp [compWtPrefix]

private lemma compWtPrefix_succ (weights L : List ℕ) (u k : ℕ) :
    compWtPrefix weights L (u + 1) k =
      compWtPrefix weights L u k + if L.getD u 0 = k then weights.getD u 0 else 0 := by
  unfold compWtPrefix
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; wr_omega
  · wr_omega

private lemma compWtPrefix_le_take_sum {weights L : List ℕ} {u k : ℕ} (hu : u ≤ weights.length) :
    compWtPrefix weights L u k ≤ (weights.take u).sum := by
  induction u with
  | zero => simp [compWtPrefix]
  | succ u' ih =>
    rw [compWtPrefix_succ, List.take_add_one, List.getElem?_eq_getElem (by wr_omega),
      Option.toList_some, List.sum_append, List.sum_singleton, sh_getD_lt (l := weights) (by wr_omega)]
    have := ih (by wr_omega)
    split_ifs <;> wr_omega

/-- Specification of `splitAccumWeights`. -/
def splitAccumWeightsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (weights, L, c) args => ⨆ (wtPtr : ℕ) (compP : ℕ) (compWtPtr : ℕ),
    ⌜args = [wtPtr, weights.length, compP, c, compWtPtr] ∧
      L.length = weights.length ∧ c ≤ weights.length ∧
      weights.sum < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list wtPtr weights *
    Assn.list compP L *
    Assn.list compWtPtr (List.replicate weights.length 0)
  post := fun (weights, L, c) args tot => ⨆ (wtPtr : ℕ) (compP : ℕ) (compWtPtr : ℕ) (cw : List ℕ),
    ⌜args = [wtPtr, weights.length, compP, c, compWtPtr] ∧
      tot = weights.sum ∧ cw.length = weights.length ∧
      ∀ k < c, cw.getD k 0 = compWtPrefix weights L weights.length k⌝ *
    Assn.list wtPtr weights *
    Assn.list compP L *
    Assn.list compWtPtr cw

theorem splitAccumWeights_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitAccumWeights) :
    Meets w p f ((splitAccumWeightsSpec w).withCost fun x _ => 95 * x.1.length + 50) := by
  sep_enter ⟨weights, L, c⟩ with hLL hcL hsumFit hw1
  wr_set n := weights.length
  let cwAt (u : ℕ) : List ℕ := (List.range n).map fun k => if k < c then compWtPrefix weights L u k else 0
  have hcwAt_len : ∀ u, (cwAt u).length = n := fun u => by simp [cwAt]
  have hcwAt_zero : cwAt 0 = List.replicate n 0 := by
    refine List.ext_getElem (by simp [cwAt]) fun i hi _ => ?_
    simp [cwAt, compWtPrefix_zero]
  have hcwAt_get : ∀ u k (hk : k < c), (cwAt u)[k]'(by rw [hcwAt_len]; exact lt_of_lt_of_le hk hcL) =
      compWtPrefix weights L u k := fun u k hk => by
    simp [cwAt, hk]
  rw [← hcwAt_zero]
  sep_step -- tot := 0
  sep_for (fun u =>
      ⟨[wtPtr, n, compP, c, compWtPtr, (weights.take u).sum, u, 0, 0, 0],
        u ≤ n,
        80 * (n - u) + 15,
        [Assn.list wtPtr weights, Assn.list compP L, Assn.list compWtPtr (cwAt u)]⟩)
  · have htake_s : (weights.take (u + 1)).sum = (weights.take u).sum + weights[u]'hhi := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.sum_append, List.sum_singleton]
    have htake_le : (weights.take (u + 1)).sum ≤ weights.sum := by
      have hcat := List.take_append_drop (u + 1) weights
      conv_rhs => rw [← hcat, List.sum_append]
      wr_omega
    sep_step -- wu := mem[wtPtr + u]
    sep_step -- tot := tot + wu
    rw [← htake_s] at htot; subst htot
    sep_step -- cid := mem[compP + u]
    sep_step -- if cid < c
    · have hcid_lt : L[u]'(by wr_omega) < n := by wr_omega
      have hcid_cw : L[u]'(by wr_omega) < (cwAt u).length := by rw [hcwAt_len]; wr_omega
      have hcw_old : (cwAt u)[L[u]'(by wr_omega)]'hcid_cw =
          compWtPrefix weights L u (L[u]'(by wr_omega)) := hcwAt_get u _ hcond
      have hadd_le : compWtPrefix weights L u (L[u]'(by wr_omega)) + weights[u]'hhi ≤ (weights.take (u + 1)).sum := by
        have := compWtPrefix_le_take_sum (weights := weights) (L := L) (k := L[u]'(by wr_omega)) (by wr_omega : u ≤ n)
        wr_omega
      have hadd_fit : (cwAt u)[L[u]'(by wr_omega)]'hcid_cw + weights[u]'hhi < 2 ^ w := by
        rw [hcw_old]; wr_omega
      sep_step -- seq_assoc
      sep_step -- old := mem[compWtPtr + cid]
      subst hold
      sep_step -- seq_assoc
      sep_step -- mem[compWtPtr + cid] := old + wu
      have hset_eq : (cwAt u).set (L[u]'(by wr_omega))
          ((cwAt u)[L[u]'(by wr_omega)]'hcid_cw + weights[u]'hhi) = cwAt (u + 1) := by
        refine List.ext_getElem (by simp [hcwAt_len]) fun k hk _ => ?_
        rw [List.getElem_set]
        by_cases hkeq : L[u]'(by wr_omega) = k
        · simp only [ite_eq_left hkeq, hcw_old, cwAt, List.getElem_map, List.getElem_range]
          rw [← hkeq, ite_eq_left hcond, compWtPrefix_succ,
            sh_getD_lt (l := L) (by wr_omega), sh_getD_lt (l := weights) hhi, ite_eq_left rfl]
        · rw [ite_eq_right hkeq]
          simp only [cwAt, List.getElem_map, List.getElem_range]
          split_ifs with hkc
          · rw [compWtPrefix_succ, sh_getD_lt (l := L) (by wr_omega), ite_eq_right hkeq]; wr_omega
          · rfl
      rw [hset_eq]
      sep_run
    · have hno_chg : cwAt u = cwAt (u + 1) := by
        refine List.ext_getElem (by simp [hcwAt_len]) fun k hk _ => ?_
        simp only [cwAt, List.getElem_map, List.getElem_range]
        split_ifs with hkc
        · rw [compWtPrefix_succ, sh_getD_lt (l := L) (by wr_omega)]
          have hne : L[u]'(by wr_omega) ≠ k := by wr_omega
          rw [ite_eq_right hne]; wr_omega
        · rfl
      rw [hno_chg]
      sep_run
  · rw [List.take_length]
    sep_run
    · exact hcwAt_len n
    · intro k hk; rw [sh_getD_lt (by rw [hcwAt_len]; exact lt_of_lt_of_le hk hcL)]; exact hcwAt_get n k hk

/-! ## 2. `splitFindHeavyId` -/

/-- Scan `compWt[0..c)` for a component `k` with `totWt / 2 < compWt[k]` (equivalently
`totWt < 2 * compWt[k]`). Returns such `k < c`, or `n` if none exists. -/
wram_def splitFindHeavyId (compWtPtr, c, totWt, n) {
  half := totWt / 2
  heavy := n
  for k in 0 .. c {
    wk := mem[compWtPtr + k]
    if half < wk {
      heavy := k
    }
    wk := 0
  }
  return heavy
}

/-- Specification of `splitFindHeavyId`. -/
def splitFindHeavyIdSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (cw, c, totWt) args => ⨆ compWtPtr : ℕ,
    ⌜args = [compWtPtr, c, totWt, cw.length] ∧ c ≤ cw.length ∧
      totWt < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list compWtPtr cw
  post := fun (cw, c, totWt) args heavy => ⨆ compWtPtr : ℕ,
    ⌜args = [compWtPtr, c, totWt, cw.length] ∧
      ((heavy < c ∧ totWt < 2 * cw.getD heavy 0) ∨
        (heavy = cw.length ∧ ∀ k < c, 2 * cw.getD k 0 ≤ totWt))⌝ *
    Assn.list compWtPtr cw

private def heavyAtAux (cw : List ℕ) (totWt n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if totWt / 2 < cw.getD k 0 then k else heavyAtAux cw totWt n k

theorem splitFindHeavyId_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitFindHeavyId) :
    Meets w p f ((splitFindHeavyIdSpec w).withCost fun x _ => 60 * x.2.1 + 45) := by
  sep_enter ⟨cw, c, totWt⟩ with hcL htotFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := cw.length
  have hheavy_spec : ∀ k ≤ c,
      (heavyAtAux cw totWt n k < k ∧ totWt < 2 * cw.getD (heavyAtAux cw totWt n k) 0) ∨
      (heavyAtAux cw totWt n k = n ∧ ∀ j < k, 2 * cw.getD j 0 ≤ totWt) := by
    intro k hk
    induction k with
    | zero => right; exact ⟨rfl, fun j hj => by wr_omega⟩
    | succ k ih =>
      simp only [heavyAtAux]
      split_ifs with hgt
      · left; exact ⟨Nat.lt_succ_self k, by wr_omega⟩
      · rcases ih (by wr_omega) with ⟨hlt, hg⟩ | ⟨heq, hall⟩
        · left; exact ⟨by wr_omega, hg⟩
        · right; refine ⟨heq, fun j hj => ?_⟩
          by_cases hjk : j = k
          · subst hjk; wr_omega
          · exact hall j (by wr_omega)
  have hheavy_le : ∀ k ≤ c, heavyAtAux cw totWt n k ≤ n := fun k hk => by
    rcases hheavy_spec k hk with ⟨hlt, _⟩ | ⟨heq, _⟩ <;> wr_omega
  sep_step -- half := totWt / 2
  sep_step -- heavy := n
  sep_for (fun k =>
      ⟨[compWtPtr, c, totWt, n, totWt / 2, heavyAtAux cw totWt n k, k, 0],
        k ≤ c,
        45 * (c - k) + 15,
        [Assn.list compWtPtr cw]⟩)
  · sep_step -- wk := mem[compWtPtr + k]
    sep_step -- if half < wk
    · have hlt : totWt / 2 < cw.getD k 0 := by rwa [sh_getD_lt (by wr_omega)]
      have hnext : heavyAtAux cw totWt n (k + 1) = k := by rw [heavyAtAux, ite_eq_left hlt]
      sep_step; rw [hnext]; sep_run
    · have hle : ¬ totWt / 2 < cw.getD k 0 := by rw [sh_getD_lt (by wr_omega)]; wr_omega
      have hnext : heavyAtAux cw totWt n (k + 1) = heavyAtAux cw totWt n k := by
        rw [heavyAtAux, ite_eq_right hle]
      sep_step; rw [hnext]; sep_run
  · sep_run
    exact hheavy_spec c le_rfl

/-! ## 3. `splitCollectKD` -/

/-- Collect `K = K₀_list ++ Y_list` into `outKPtr` and `D = X ++ Y_list` into `outDPtr` where
`Y_list = B.filter (fun v => L[v] == heavyCid)` (empty when `heavyCid == n`), writing
`(K.length, D.length)` into `(infoPtr, infoPtr + 1)`. -/
wram_def splitCollectKD (copyP : ℕ)
    (k0Ptr, n, compP, heavyCid, bPtr, bLen, xPtr, xLen, outKPtr, outDPtr, infoPtr) {
  kLen := 0
  for u in 0 .. n {
    t := mem[k0Ptr + u]
    if 0 < t {
      mem[outKPtr + kLen] := u
      kLen := kLen + 1
    }
    t := 0
  }
  tmp := copyP(xPtr, outDPtr, xLen)
  dLen := xLen
  if heavyCid < n {
    for i in 0 .. bLen {
      v := mem[bPtr + i]
      t := mem[compP + v]
      if t == heavyCid {
        mem[outKPtr + kLen] := v
        kLen := kLen + 1
        mem[outDPtr + dLen] := v
        dLen := dLen + 1
      }
      v := 0; t := 0
    }
  }
  mem[infoPtr] := kLen
  mem[infoPtr + 1] := dLen
  return 0
}

/-- Input bundle for `splitCollectKD`. -/
structure SplitCollectKDInput where
  k0Mark : List ℕ
  L : List ℕ
  heavyCid : ℕ
  B : List ℕ
  X : List ℕ

/-- Pure list of vertices `< n` marked in `k0Mark`. -/
def markedVertsList (k0Mark : List ℕ) (bound : ℕ) : List ℕ :=
  (List.range bound).filter fun u => decide (k0Mark.getD u 0 ≠ 0)

lemma markedVertsList_succ (k0Mark : List ℕ) (u : ℕ) :
    markedVertsList k0Mark (u + 1) =
      if k0Mark.getD u 0 ≠ 0 then markedVertsList k0Mark u ++ [u]
      else markedVertsList k0Mark u := by
  unfold markedVertsList
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> simp

lemma markedVertsList_nodup (k0Mark : List ℕ) (n : ℕ) :
    (markedVertsList k0Mark n).Nodup :=
  List.nodup_range.filter _

lemma mem_markedVertsList {k0Mark : List ℕ} {n u : ℕ} :
    u ∈ markedVertsList k0Mark n ↔ u < n ∧ k0Mark.getD u 0 ≠ 0 := by
  simp [markedVertsList]

/-- Specification of `splitCollectKD`. -/
def splitCollectKDSpec (w : ℕ) : Spec SplitCollectKDInput where
  pre := fun s args => ⨆ (k0Ptr : ℕ) (compP : ℕ) (bPtr : ℕ) (xPtr : ℕ)
      (outKPtr : ℕ) (outDPtr : ℕ) (infoPtr : ℕ),
    let n := s.k0Mark.length
    ⌜args = [k0Ptr, n, compP, s.heavyCid, bPtr, s.B.length, xPtr, s.X.length,
        outKPtr, outDPtr, infoPtr] ∧
      s.L.length = n ∧ s.B.Nodup ∧ (∀ v ∈ s.B, v < n) ∧
      (∀ u < n, s.k0Mark.getD u 0 ≠ 0 → s.L.getD u 0 = n) ∧
      s.heavyCid ≤ n ∧
      outKPtr + n < 2 ^ w ∧ outDPtr + (s.X.length + n) < 2 ^ w ∧
      infoPtr + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list k0Ptr s.k0Mark *
    Assn.list compP s.L *
    Assn.list bPtr s.B *
    Assn.list xPtr s.X *
    Assn.block outKPtr n *
    Assn.block outDPtr (s.X.length + n) *
    Assn.block infoPtr 2
  post := fun s args ret => ⨆ (k0Ptr : ℕ) (compP : ℕ) (bPtr : ℕ) (xPtr : ℕ)
      (outKPtr : ℕ) (outDPtr : ℕ) (infoPtr : ℕ),
    let n := s.k0Mark.length
    let k0L := markedVertsList s.k0Mark n
    let yL := if s.heavyCid < n then s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else []
    let K := k0L ++ yL
    let D := s.X ++ yL
    ⌜args = [k0Ptr, n, compP, s.heavyCid, bPtr, s.B.length, xPtr, s.X.length,
        outKPtr, outDPtr, infoPtr] ∧
      ret = 0 ∧ K.Nodup ∧ K.length ≤ n ∧ yL.Nodup ∧ yL.length ≤ n⌝ *
    Assn.list k0Ptr s.k0Mark *
    Assn.list compP s.L *
    Assn.list bPtr s.B *
    Assn.list xPtr s.X *
    Assn.list outKPtr K * Assn.block (outKPtr + K.length) (n - K.length) *
    Assn.list outDPtr D * Assn.block (outDPtr + D.length) (s.X.length + n - D.length) *
    (infoPtr ↦ K.length) * (infoPtr + 1 ↦ D.length)

private abbrev collectKDNames : List String :=
  ["k0Ptr", "n", "compP", "heavyCid", "bPtr", "bLen", "xPtr", "xLen",
   "outKPtr", "outDPtr", "infoPtr", "kLen", "u", "t", "tmp", "dLen", "i", "v"]

/-- Back half of `splitCollectKD_meets`: copies `X` into `outDPtr`, appends `Y` to `K` and `D`
when `heavyCid < n`, writes `(K.length, D.length)` into `infoPtr`, and returns `0`. -/
private lemma splitCollectKD_part2 {w : ℕ} {p : Program} {copyP : ℕ}
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    {s : SplitCollectKDInput} {k0Ptr compP bPtr xPtr outKPtr outDPtr infoPtr zi0 zi1 : ℕ}
    {budget : ℤ}
    (hLL : s.L.length = s.k0Mark.length) (hBlt : ∀ v ∈ s.B, v < s.k0Mark.length)
    (hK_nd : (markedVertsList s.k0Mark s.k0Mark.length ++
      (if s.heavyCid < s.k0Mark.length then
        s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else [])).Nodup)
    (hK_le : (markedVertsList s.k0Mark s.k0Mark.length ++
      (if s.heavyCid < s.k0Mark.length then
        s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else [])).length ≤ s.k0Mark.length)
    (hy_nd : (if s.heavyCid < s.k0Mark.length then
      s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else []).Nodup)
    (hy_le : (if s.heavyCid < s.k0Mark.length then
      s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else []).length ≤ s.k0Mark.length)
    (_hkOutF : outKPtr + s.k0Mark.length < 2 ^ w)
    (hdOutF : outDPtr + (s.X.length + s.k0Mark.length) < 2 ^ w)
    (_hinfoF : infoPtr + 2 < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hbud : (100 * s.B.length + 20 * s.X.length + 80 : ℤ) ≤ budget) :
    let n := s.k0Mark.length
    let k0L := markedVertsList s.k0Mark n
    SE w p collectKDNames
      [k0Ptr, n, compP, s.heavyCid, bPtr, s.B.length, xPtr, s.X.length,
       outKPtr, outDPtr, infoPtr, k0L.length, n, 0, 0, 0, 0, 0]
      budget
      [Assn.list k0Ptr s.k0Mark, Assn.list compP s.L, Assn.list bPtr s.B, Assn.list xPtr s.X,
       Assn.list outKPtr k0L, Assn.block (outKPtr + k0L.length) (n - k0L.length),
       Assn.block outDPtr s.X.length, Assn.block (outDPtr + s.X.length) n,
       (infoPtr ↦ zi0), (infoPtr + 1 ↦ zi1)]
      (Stmt.call 14 copyP [Expr.reg 6, Expr.reg 9, Expr.reg 7] ;;
       Stmt.assign 15 (Expr.reg 7) ;;
       Stmt.cond (Expr.bin BinOp.lt (Expr.reg 3) (Expr.reg 1))
         (forRange 16 (Expr.const 0) (Expr.reg 5)
           (Stmt.assign 17 (Expr.load (Expr.bin BinOp.add (Expr.reg 4) (Expr.reg 16))) ;;
            Stmt.assign 13 (Expr.load (Expr.bin BinOp.add (Expr.reg 2) (Expr.reg 17))) ;;
            Stmt.cond (Expr.bin BinOp.eq (Expr.reg 13) (Expr.reg 3))
              (Stmt.store (Expr.bin BinOp.add (Expr.reg 8) (Expr.reg 11)) (Expr.reg 17) ;;
               Stmt.assign 11 (Expr.bin BinOp.add (Expr.reg 11) (Expr.const 1)) ;;
               Stmt.store (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 15)) (Expr.reg 17) ;;
               Stmt.assign 15 (Expr.bin BinOp.add (Expr.reg 15) (Expr.const 1)))
              Stmt.nop ;;
            Stmt.assign 17 (Expr.const 0) ;;
            Stmt.assign 13 (Expr.const 0)))
         Stmt.nop ;;
       Stmt.store (Expr.reg 10) (Expr.reg 11) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 10) (Expr.const 1)) (Expr.reg 15) ;;
       Stmt.ret (Expr.const 0))
      (fun o _ =>
        ((splitCollectKDSpec w).withCost fun s _ =>
          100 * s.k0Mark.length + 100 * s.B.length + 20 * s.X.length + 120).post s
          [k0Ptr, s.k0Mark.length, compP, s.heavyCid, bPtr, s.B.length, xPtr, s.X.length,
           outKPtr, outDPtr, infoPtr] o.value) := by
  intro n k0L
  wr_set yL := if s.heavyCid < n then s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else []
  dsimp only [collectKDNames]
  sep_apply sh_list_of_block outDPtr s.X.length
  have hdstX : l.length = s.X.length := by assumption
  sep_step from (s.X, l) -- copyP
  sep_step -- dLen := xLen
  subst hdLen
  sep_step -- if heavyCid < n
  · have hy_eq : yL = s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) := ite_eq_left hcond
    have htakeY_le : ∀ i ≤ s.B.length,
        ((s.B.take i).filter (fun v => decide (s.L.getD v 0 = s.heavyCid))).length ≤ yL.length := fun i _ => by
      rw [hy_eq]
      have hcat := List.take_append_drop i s.B
      conv_rhs => rw [← hcat, List.filter_append, List.length_append]
      wr_omega
    let yPref (i : ℕ) : List ℕ := (s.B.take i).filter (fun v => decide (s.L.getD v 0 = s.heavyCid))
    have hstartK : Assn.list outKPtr k0L = Assn.list outKPtr (k0L ++ yPref 0) := by simp [yPref]
    have hstartD : Assn.list outDPtr s.X = Assn.list outDPtr (s.X ++ yPref 0) := by simp [yPref]
    have hstartDb : Assn.block (outDPtr + s.X.length) n =
        Assn.block (outDPtr + (s.X ++ yPref 0).length) (s.X.length + n - (s.X ++ yPref 0).length) := by
      simp [yPref]
    have hlenK0 : k0L.length = (k0L ++ yPref 0).length := by simp [yPref]
    have hlenX0 : s.X.length = (s.X ++ yPref 0).length := by simp [yPref]
    sep_apply hstartK; sep_apply hstartD; sep_apply hstartDb
    sep_for (fun i =>
        let yp := yPref i
        ⟨[k0Ptr, n, compP, s.heavyCid, bPtr, s.B.length, xPtr, s.X.length,
          outKPtr, outDPtr, infoPtr, (k0L ++ yp).length, n, 0, 0, (s.X ++ yp).length, i, 0],
          i ≤ s.B.length,
          85 * (s.B.length - i) + 30,
          [Assn.list k0Ptr s.k0Mark, Assn.list compP s.L, Assn.list bPtr s.B, Assn.list xPtr s.X,
           Assn.list outKPtr (k0L ++ yp), Assn.block (outKPtr + (k0L ++ yp).length) (n - (k0L ++ yp).length),
           Assn.list outDPtr (s.X ++ yp),
           Assn.block (outDPtr + (s.X ++ yp).length) (s.X.length + n - (s.X ++ yp).length),
           (infoPtr ↦ zi0), (infoPtr + 1 ↦ zi1)]⟩)
    · wr_set yp := yPref i
      have hv_lt : s.B[i]'hhi < n := hBlt _ (List.getElem_mem hhi)
      have hyp_next : yPref (i + 1) =
          if s.L.getD (s.B[i]'hhi) 0 = s.heavyCid then yp ++ [s.B[i]'hhi] else yp := by
        dsimp only [yPref, yp]
        rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
        split_ifs <;> simp
      sep_step -- v := mem[bPtr + i]
      subst hv
      sep_step -- t := mem[compP + v]
      subst ht
      sep_step -- if t == heavyCid
      · have hmatch : s.L.getD (s.B[i]'hhi) 0 = s.heavyCid := by rwa [sh_getD_lt (by wr_omega)]
        have hsY : yPref (i + 1) = yp ++ [s.B[i]'hhi] := by rw [hyp_next, ite_eq_left hmatch]
        have hlen1 : (yPref (i + 1)).length ≤ yL.length := htakeY_le (i + 1) (by wr_omega)
        have hK_lt : (k0L ++ yp).length < n := by
          rw [hsY, List.length_append] at hlen1
          rw [List.length_append] at hK_le ⊢; simp at hlen1
          dsimp only [k0L, n] at hK_le ⊢; wr_omega
        have hD_lt : (s.X ++ yp).length < s.X.length + n := by
          rw [hsY, List.length_append] at hlen1; rw [List.length_append]; simp at hlen1; wr_omega
        rw [show n - (k0L ++ yp).length = 1 + (n - ((k0L ++ yp).length + 1)) by wr_omega]
        sep_apply sh_block_split (outKPtr + (k0L ++ yp).length) 1 _
        sep_apply sh_list_of_block (outKPtr + (k0L ++ yp).length) 1
        rcases List.length_eq_one_iff.mp (by assumption : l_1.length = 1) with ⟨zk2, rfl⟩
        sep_apply Assn.list_singleton (outKPtr + (k0L ++ yp).length) zk2
        rw [show s.X.length + n - (s.X ++ yp).length = 1 + (s.X.length + n - ((s.X ++ yp).length + 1)) by wr_omega]
        sep_apply sh_block_split (outDPtr + (s.X ++ yp).length) 1 _
        sep_apply sh_list_of_block (outDPtr + (s.X ++ yp).length) 1
        rcases List.length_eq_one_iff.mp (by assumption : l_1.length = 1) with ⟨zd2, rfl⟩
        sep_apply Assn.list_singleton (outDPtr + (s.X ++ yp).length) zd2
        sep_step; sep_step -- seq_assoc; mem[outKPtr + kLen] := v
        sep_step; sep_step -- seq_assoc; kLen := kLen + 1
        subst hkLen
        sep_step; sep_step -- seq_assoc; mem[outDPtr + dLen] := v
        sep_step -- dLen := dLen + 1
        try subst hdLen
        have hjK : Assn.list outKPtr (k0L ++ yp) * (outKPtr + (k0L ++ yp).length ↦ s.B[i]'hhi) =
            Assn.list outKPtr (k0L ++ yPref (i + 1)) := by
          rw [hsY, ← List.append_assoc, Assn.list_append outKPtr (k0L ++ yp) [s.B[i]'hhi], Assn.list_singleton]
        have hjD : Assn.list outDPtr (s.X ++ yp) * (outDPtr + (s.X ++ yp).length ↦ s.B[i]'hhi) =
            Assn.list outDPtr (s.X ++ yPref (i + 1)) := by
          rw [hsY, ← List.append_assoc, Assn.list_append outDPtr (s.X ++ yp) [s.B[i]'hhi], Assn.list_singleton]
        sep_apply hjK
        sep_apply hjD
        have hlK : (k0L ++ yp).length + 1 = (k0L ++ yPref (i + 1)).length := by
          rw [hsY]; simp; wr_omega
        have hlD : (s.X ++ yp).length + 1 = (s.X ++ yPref (i + 1)).length := by
          rw [hsY]; simp; wr_omega
        have haK : outKPtr + (k0L ++ yp).length + 1 = outKPtr + (k0L ++ yPref (i + 1)).length := by wr_omega
        have haD : outDPtr + (s.X ++ yp).length + 1 = outDPtr + (s.X ++ yPref (i + 1)).length := by wr_omega
        rw [hlK, hlD, haK, haD]
        sep_run
      · have hnm : s.L.getD (s.B[i]'hhi) 0 ≠ s.heavyCid := by rwa [sh_getD_lt (by wr_omega)]
        have hsY : yPref (i + 1) = yp := by rw [hyp_next, ite_eq_right hnm]
        rw [← hsY]; sep_run
    · have hyf : yPref s.B.length = yL := by
        dsimp [yPref]; rw [List.take_length, hy_eq]
      rw [hyf]
      sep_run
  · have hy_nil : yL = [] := ite_eq_right (by wr_omega : ¬ s.heavyCid < n)
    have hKn : k0L ++ yL = k0L := by rw [hy_nil, List.append_nil]
    have hDn : s.X ++ yL = s.X := by rw [hy_nil, List.append_nil]
    sep_step -- nop
    sep_apply (show Assn.list outKPtr k0L = Assn.list outKPtr (k0L ++ yL) by rw [hKn])
    sep_apply (show Assn.block (outKPtr + k0L.length) (n - k0L.length) =
        Assn.block (outKPtr + (k0L ++ yL).length) (n - (k0L ++ yL).length) by rw [hKn])
    sep_apply (show Assn.list outDPtr s.X = Assn.list outDPtr (s.X ++ yL) by rw [hDn])
    sep_apply (show Assn.block (outDPtr + s.X.length) n =
        Assn.block (outDPtr + (s.X ++ yL).length) (s.X.length + n - (s.X ++ yL).length) by rw [hDn]; simp)
    have hkl : k0L.length = (k0L ++ yL).length := by rw [hKn]
    have hdl : s.X.length = (s.X ++ yL).length := by rw [hDn]
    sep_run

theorem splitCollectKD_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (splitCollectKD copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((splitCollectKDSpec w).withCost fun s _ =>
      100 * s.k0Mark.length + 100 * s.B.length + 20 * s.X.length + 120) := by
  sep_enter s with hLL hBnd hBlt hk0L hhcLe hkOutF hdOutF hinfoF hw1
  wr_set n := s.k0Mark.length
  wr_set k0L := markedVertsList s.k0Mark n
  wr_set yL := if s.heavyCid < n then s.B.filter (fun v => decide (s.L.getD v 0 = s.heavyCid)) else []
  have hy_nd : yL.Nodup := by dsimp [yL]; split_ifs <;> [exact hBnd.filter _; exact List.nodup_nil]
  have hdisj_ky : ∀ v ∈ k0L, v ∉ yL := by
    intro v hvk hvy
    have hv := mem_markedVertsList.mp hvk
    have hLv := hk0L v hv.1 hv.2
    dsimp [yL] at hvy
    split_ifs at hvy with hlt
    · have hEq := decide_eq_true_eq.mp (List.mem_filter.mp hvy).2
      wr_omega
    · simp at hvy
  have hK_nd : (k0L ++ yL).Nodup :=
    List.nodup_append.mpr ⟨markedVertsList_nodup _ _, hy_nd, fun a ha b hb hab => hdisj_ky a ha (hab ▸ hb)⟩
  have hK_sub : (k0L ++ yL).toFinset ⊆ Finset.range n := by
    intro v hv
    simp only [List.mem_toFinset, List.mem_append] at hv
    rcases hv with hvk | hvy
    · exact Finset.mem_range.mpr (mem_markedVertsList.mp hvk).1
    · dsimp [yL] at hvy
      split_ifs at hvy with hlt
      · exact Finset.mem_range.mpr (hBlt v (List.mem_filter.mp hvy).1)
      · simp at hvy
  have hK_le : (k0L ++ yL).length ≤ n := by
    rw [← List.toFinset_card_of_nodup hK_nd]
    exact (Finset.card_le_card hK_sub).trans (by simp)
  have hy_le : yL.length ≤ n := by rw [List.length_append] at hK_le; wr_omega
  have hprefK_le : ∀ u ≤ n, (markedVertsList s.k0Mark u).length ≤ n := fun u hu => by
    rw [← List.toFinset_card_of_nodup (markedVertsList_nodup _ _)]
    exact (Finset.card_le_card fun v hv =>
      Finset.mem_range.mpr (lt_of_lt_of_le (mem_markedVertsList.mp (List.mem_toFinset.mp hv)).1 hu)).trans
      (by simp)
  sep_apply sh_block_split infoPtr 1 1
  sep_apply sh_list_of_block infoPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zi0, rfl⟩
  sep_apply Assn.list_singleton infoPtr zi0
  sep_apply sh_list_of_block (infoPtr + 1) 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zi1, rfl⟩
  sep_apply Assn.list_singleton (infoPtr + 1) zi1
  sep_apply sh_block_split outDPtr s.X.length n
  sep_step -- kLen := 0
  have hK0_blk : Assn.block outKPtr n =
      Assn.list outKPtr (markedVertsList s.k0Mark 0) *
      Assn.block (outKPtr + (markedVertsList s.k0Mark 0).length) (n - (markedVertsList s.k0Mark 0).length) := by
    simp [markedVertsList]
  sep_apply hK0_blk
  sep_for (fun u =>
      let pk := markedVertsList s.k0Mark u
      ⟨[k0Ptr, n, compP, s.heavyCid, bPtr, s.B.length, xPtr, s.X.length,
        outKPtr, outDPtr, infoPtr, pk.length, u, 0, 0, 0, 0, 0],
        u ≤ n,
        55 * (n - u) + 100 * s.B.length + 20 * s.X.length + 90,
        [Assn.list k0Ptr s.k0Mark, Assn.list compP s.L, Assn.list bPtr s.B, Assn.list xPtr s.X,
         Assn.list outKPtr pk, Assn.block (outKPtr + pk.length) (n - pk.length),
         Assn.block outDPtr s.X.length, Assn.block (outDPtr + s.X.length) n,
         (infoPtr ↦ zi0), (infoPtr + 1 ↦ zi1)]⟩)
  · wr_set pk := markedVertsList s.k0Mark u
    have hpk1_le : (markedVertsList s.k0Mark (u + 1)).length ≤ n := hprefK_le (u + 1) (by wr_omega)
    sep_step -- t := mem[k0Ptr + u]
    sep_step -- if 0 < t
    · have hnz : s.k0Mark.getD u 0 ≠ 0 := by rw [sh_getD_lt hhi]; wr_omega
      have hsucc : markedVertsList s.k0Mark (u + 1) = pk ++ [u] := by
        rw [markedVertsList_succ, ite_eq_left hnz]
      have hpk_lt : pk.length < n := by rw [hsucc, List.length_append] at hpk1_le; simp at hpk1_le; wr_omega
      rw [show n - pk.length = 1 + (n - (pk.length + 1)) by wr_omega]
      sep_apply sh_block_split (outKPtr + pk.length) 1 (n - (pk.length + 1))
      sep_apply sh_list_of_block (outKPtr + pk.length) 1
      rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zk, rfl⟩
      sep_apply Assn.list_singleton (outKPtr + pk.length) zk
      sep_step -- mem[outKPtr + kLen] := u
      sep_step -- kLen := kLen + 1
      have hjoin : Assn.list outKPtr pk * (outKPtr + pk.length ↦ u) = Assn.list outKPtr (pk ++ [u]) := by
        rw [Assn.list_append, Assn.list_singleton]
      sep_apply hjoin
      have hl_succ : pk.length + 1 = (markedVertsList s.k0Mark (u + 1)).length := by rw [hsucc]; simp
      have ha_succ : outKPtr + pk.length + 1 = outKPtr + (markedVertsList s.k0Mark (u + 1)).length := by wr_omega
      rw [← hsucc, hl_succ, ha_succ]
      sep_run
    · have hz : ¬ s.k0Mark.getD u 0 ≠ 0 := by rw [sh_getD_lt hhi]; wr_omega
      have hsucc : markedVertsList s.k0Mark (u + 1) = pk := by
        rw [markedVertsList_succ, ite_eq_right hz]
      rw [← hsucc]; sep_run
  · exact splitCollectKD_part2 hcopy hLL hBlt hK_nd hK_le hy_nd hy_le hkOutF hdOutF hinfoF hw1 (by wr_omega)

end MinorDecomp
