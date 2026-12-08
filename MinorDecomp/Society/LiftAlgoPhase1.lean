module

public import MinorDecomp.Society.LiftAlgoMath1
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.7 — Phase 1 Word-RAM procedures (vortex location, exterior classification, capped society)

This file implements and verifies the linear-time Word-RAM procedures for **Phase 1** of
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. `lift_skipCell` and `lift_skipCells`: skip one or `cnt` consecutive encoded `Cell` records in
   `R_J.encode` (used twice to locate `center` and then the vortex cell `c_H` at `cHPtr`).
2. `lift_markList`: mark all entries of an `encList xs` into a scratch array with a constant `val`.
3. `lift_markExtByOwner` and `lift_markExtByPorts`: compute the exterior-piece indicator array
   `extArr[i] = if D.extFlag i then 1 else 0` via three linear scans (`c_H.edges`, `c_H.verts`,
   `portsList`).
4. `lift_emitKeepJ`, `lift_emitExtG`, and `lift_emitAux`: emit `D.G_cap_algo.edges` together with
   the parallel `D.capKind` and `D.capOrig` arrays in `O(D.inputSize + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure list helpers for Phase 1 invariants -/

/-- Flatten a list of pairs `(u, v)` into `[u₁, v₁, u₂, v₂, …]`. -/
def liftFlatPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

theorem length_liftFlatPairs (ps : List (ℕ × ℕ)) :
    (liftFlatPairs ps).length = ps.length + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [liftFlatPairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

theorem liftFlatPairs_append (ps qs : List (ℕ × ℕ)) :
    liftFlatPairs (ps ++ qs) = liftFlatPairs ps ++ liftFlatPairs qs := by
  simp [liftFlatPairs, List.flatMap_append]

theorem graph_encode_eq_liftFlatPairs (G : Graph) :
    G.encode = [G.n, G.m] ++ liftFlatPairs G.edges := rfl

theorem list_set_two_at {xs ys : List ℕ} {a b k : ℕ}
    (hk : k + 2 ≤ ys.length) (hxs : xs.length = k) :
    ((xs ++ ys.drop k).set k a).set (k + 1) b = (xs ++ [a, b]) ++ ys.drop (k + 2) := by
  have hdrop : ys.drop k = ys[k]'(by wr_omega) :: ys[k + 1]'(by wr_omega) :: ys.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega)]
  rw [hdrop, List.set_append_right _ _ (by wr_omega)]
  simp only [hxs, Nat.sub_self, List.set_cons_zero]
  rw [List.set_append_right _ _ (by wr_omega)]
  simp only [hxs, show k + 1 - k = 1 by wr_omega, List.set_cons_succ, List.set_cons_zero,
    List.append_assoc, List.cons_append, List.nil_append]

theorem list_set_one_at {xs ys : List ℕ} {a k : ℕ}
    (hk : k + 1 ≤ ys.length) (hxs : xs.length = k) :
    (xs ++ ys.drop k).set k a = (xs ++ [a]) ++ ys.drop (k + 1) := by
  have hdrop : ys.drop k = ys[k]'(by wr_omega) :: ys.drop (k + 1) :=
    List.drop_eq_getElem_cons (by wr_omega)
  rw [hdrop, List.set_append_right _ _ (by wr_omega)]
  simp only [hxs, Nat.sub_self, List.set_cons_zero, List.append_assoc, List.cons_append,
    List.nil_append]

/-- Pure step function for `lift_markList`: sets `A[x] := val` for each `x ∈ xs`. -/
def markListFun (xs : List ℕ) (val : ℕ) (A : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => acc.set x val) A

theorem markListFun_length (xs : List ℕ) (val : ℕ) (A : List ℕ) :
    (markListFun xs val A).length = A.length := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    change (markListFun xs val (A.set x val)).length = A.length
    rw [ih, List.length_set]

theorem markListFun_take_succ {xs : List ℕ} {val : ℕ} {A : List ℕ} {i : ℕ} (hi : i < xs.length) :
    markListFun (xs.take (i + 1)) val A = (markListFun (xs.take i) val A).set (xs[i]'hi) val := by
  unfold markListFun
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem markListFun_getD (xs : List ℕ) (val : ℕ) (A : List ℕ) (v : ℕ) (hv : v < A.length) :
    (markListFun xs val A).getD v 0 = if v ∈ xs then val else A.getD v 0 := by
  induction xs generalizing A with
  | nil => simp [markListFun]
  | cons x xs ih =>
    change (markListFun xs val (A.set x val)).getD v 0 = _
    rw [ih (A.set x val) (by simpa using hv)]
    by_cases hmem : v ∈ xs
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false]
      by_cases hvx : v = x
      · subst hvx
        rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_set_self]
      · rw [ite_eq_right hvx, List.getD_eq_getElem _ _ (by simpa using hv),
          List.getD_eq_getElem _ _ hv, List.getElem_set_ne (Ne.symm hvx)]

/-- Pure step function for `lift_markExtByOwner`: for each `x ∈ xs`, if `owner[x] ≠ 0`, clears
`extArr[owner[x] - 1] := 0`. -/
def markExtByOwnerFun (xs owner : List ℕ) (extArr : List ℕ) : List ℕ :=
  xs.foldl (fun acc x =>
    let ow := owner.getD x 0
    if ow = 0 then acc else acc.set (ow - 1) 0) extArr

theorem markExtByOwnerFun_length (xs owner extArr : List ℕ) :
    (markExtByOwnerFun xs owner extArr).length = extArr.length := by
  induction xs generalizing extArr with
  | nil => rfl
  | cons x xs ih =>
    change (markExtByOwnerFun xs owner (if owner.getD x 0 = 0 then extArr else extArr.set (owner.getD x 0 - 1) 0)).length = extArr.length
    rw [ih]
    split_ifs <;> simp

theorem markExtByOwnerFun_take_succ {xs owner extArr : List ℕ} {i : ℕ} (hi : i < xs.length) :
    markExtByOwnerFun (xs.take (i + 1)) owner extArr =
      let acc := markExtByOwnerFun (xs.take i) owner extArr
      let ow := owner.getD (xs[i]'hi) 0
      if ow = 0 then acc else acc.set (ow - 1) 0 := by
  unfold markExtByOwnerFun
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem markExtByOwnerFun_getD (xs owner extArr : List ℕ) (i : ℕ) (hi : i < extArr.length) :
    (markExtByOwnerFun xs owner extArr).getD i 0 =
      if (∀ x ∈ xs, owner.getD x 0 ≠ i + 1) then extArr.getD i 0 else 0 := by
  classical
  induction xs generalizing extArr with
  | nil => simp [markExtByOwnerFun]
  | cons x xs ih =>
    change (markExtByOwnerFun xs owner (if owner.getD x 0 = 0 then extArr else extArr.set (owner.getD x 0 - 1) 0)).getD i 0 = _
    by_cases h0 : owner.getD x 0 = 0
    · rw [ite_eq_left h0, ih extArr hi]
      have hne : owner.getD x 0 ≠ i + 1 := by wr_omega
      have hiff : (∀ y ∈ x :: xs, owner.getD y 0 ≠ i + 1) ↔ (∀ y ∈ xs, owner.getD y 0 ≠ i + 1) := by
        constructor
        · intro h y hy; exact h y (List.mem_cons_of_mem x hy)
        · intro h y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact hne; exact h y hy'
      by_cases hall : ∀ y ∈ xs, owner.getD y 0 ≠ i + 1
      · rw [ite_eq_left hall, ite_eq_left (hiff.mpr hall)]
      · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hiff.mp h))]
    · rw [ite_eq_right h0, ih (extArr.set (owner.getD x 0 - 1) 0) (by simpa using hi)]
      by_cases hhit : owner.getD x 0 = i + 1
      · have hsub : owner.getD x 0 - 1 = i := by wr_omega
        have hnotall : ¬ (∀ y ∈ x :: xs, owner.getD y 0 ≠ i + 1) := fun h => h x (by simp) hhit
        rw [ite_eq_right hnotall]
        split_ifs
        · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_set, ite_eq_left hsub]
        · rfl
      · have hsub : owner.getD x 0 - 1 ≠ i := by wr_omega
        have hiff : (∀ y ∈ x :: xs, owner.getD y 0 ≠ i + 1) ↔ (∀ y ∈ xs, owner.getD y 0 ≠ i + 1) := by
          constructor
          · intro h y hy; exact h y (List.mem_cons_of_mem x hy)
          · intro h y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact hhit; exact h y hy'
        by_cases hall : ∀ y ∈ xs, owner.getD y 0 ≠ i + 1
        · rw [ite_eq_left hall, ite_eq_left (hiff.mpr hall),
            List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
            List.getElem_set_ne hsub]
        · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hiff.mp h))]

/-- Pure step function for `lift_markExtByPorts` on a single piece's terminal list. -/
def markExtOnePortList (ps inHV inC : List ℕ) (cur : ℕ) : ℕ :=
  ps.foldl (fun acc p =>
    if inHV.getD p 0 ≠ 0 ∧ inC.getD p 0 = 0 then 0 else acc) cur

theorem markExtOnePortList_take_succ {ps inHV inC : List ℕ} {cur j : ℕ} (hj : j < ps.length) :
    markExtOnePortList (ps.take (j + 1)) inHV inC cur =
      if inHV.getD (ps[j]'hj) 0 ≠ 0 ∧ inC.getD (ps[j]'hj) 0 = 0 then 0
      else markExtOnePortList (ps.take j) inHV inC cur := by
  unfold markExtOnePortList
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

theorem markExtOnePortList_eq (ps inHV inC : List ℕ) (cur : ℕ) :
    markExtOnePortList ps inHV inC cur =
      if (∀ p ∈ ps, ¬ (inHV.getD p 0 ≠ 0 ∧ inC.getD p 0 = 0)) then cur else 0 := by
  classical
  induction ps generalizing cur with
  | nil => simp [markExtOnePortList]
  | cons p ps ih =>
    change markExtOnePortList ps inHV inC (if inHV.getD p 0 ≠ 0 ∧ inC.getD p 0 = 0 then 0 else cur) = _
    by_cases hbad : inHV.getD p 0 ≠ 0 ∧ inC.getD p 0 = 0
    · rw [ite_eq_left hbad, ih 0]
      have hna : ¬ (∀ q ∈ p :: ps, ¬ (inHV.getD q 0 ≠ 0 ∧ inC.getD q 0 = 0)) :=
        fun h => h p (by simp) hbad
      rw [ite_eq_right hna]; split_ifs <;> rfl
    · rw [ite_eq_right hbad, ih cur]
      have hiff : (∀ q ∈ p :: ps, ¬ (inHV.getD q 0 ≠ 0 ∧ inC.getD q 0 = 0)) ↔
          (∀ q ∈ ps, ¬ (inHV.getD q 0 ≠ 0 ∧ inC.getD q 0 = 0)) := by
        constructor
        · intro h q hq; exact h q (List.mem_cons_of_mem p hq)
        · intro h q hq; rcases List.mem_cons.mp hq with rfl | hq'; exact hbad; exact h q hq'
      by_cases hall : ∀ q ∈ ps, ¬ (inHV.getD q 0 ≠ 0 ∧ inC.getD q 0 = 0)
      · rw [ite_eq_left hall, ite_eq_left (hiff.mpr hall)]
      · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hiff.mp h))]

/-- Pure step function for `lift_markExtByPorts` over the first `r` pieces of `portsList`. -/
def markExtByPortsPrefix (portsList : List (List ℕ)) (inHV inC extArr : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun acc i =>
    acc.set i (markExtOnePortList (portsList.getD i []) inHV inC (acc.getD i 0))) extArr

theorem markExtByPortsPrefix_length (portsList : List (List ℕ)) (inHV inC extArr : List ℕ) (r : ℕ) :
    (markExtByPortsPrefix portsList inHV inC extArr r).length = extArr.length := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [markExtByPortsPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.length_set]
    exact ih

theorem markExtByPortsPrefix_succ (portsList : List (List ℕ)) (inHV inC extArr : List ℕ) (r : ℕ) :
    markExtByPortsPrefix portsList inHV inC extArr (r + 1) =
      let acc := markExtByPortsPrefix portsList inHV inC extArr r
      acc.set r (markExtOnePortList (portsList.getD r []) inHV inC (acc.getD r 0)) := by
  simp [markExtByPortsPrefix, List.range_succ, List.foldl_append]

theorem markExtByPortsPrefix_getD (portsList : List (List ℕ)) (inHV inC extArr : List ℕ)
    (r i : ℕ) (hi : i < extArr.length) :
    (markExtByPortsPrefix portsList inHV inC extArr r).getD i 0 =
      if i < r then
        markExtOnePortList (portsList.getD i []) inHV inC (extArr.getD i 0)
      else extArr.getD i 0 := by
  induction r with
  | zero => simp [markExtByPortsPrefix]
  | succ r ih =>
    rw [markExtByPortsPrefix_succ]
    dsimp only
    have hlen : (markExtByPortsPrefix portsList inHV inC extArr r).length = extArr.length :=
      markExtByPortsPrefix_length _ _ _ _ _
    by_cases hir : i = r
    · subst hir
      simp only [Nat.lt_succ_self, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hi]), List.getElem_set_self, ih]
      simp
    · have hlt_iff : i < r + 1 ↔ i < r := by wr_omega
      simp only [hlt_iff]
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hi]), List.getElem_set_ne (Ne.symm hir),
        ← List.getD_eq_getElem _ 0 (by wr_omega), ih]

/-! ## Procedure 1: `lift_skipCell` and `lift_skipCells` -/

/-- Advance pointer `p` past one encoded `Cell` (`encList ports ++ encList verts ++ encList edges ++ [face]`). -/
wram_def lift_skipCell (p) {
  lp := mem[p]
  p := p + 1 + lp
  lv := mem[p]
  p := p + 1 + lv
  le := mem[p]
  p := p + 1 + le + 1
  return p
}

def lift_skipCellSpec (w : ℕ) : Spec (Cell × List ℕ) where
  pre := fun (c, rest) args => ⨆ p : ℕ,
    ⌜args = [p] ∧ p + c.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p (c.encode ++ rest)
  post := fun (c, rest) args v => ⨆ p : ℕ,
    ⌜args = [p] ∧ v = p + c.encode.length⌝ *
    Assn.list p (c.encode ++ rest)

theorem lift_skipCell_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_skipCell) :
    Meets w prog f ((lift_skipCellSpec w).withCost fun _ _ => 45) := by
  sep_enter ⟨c, rest⟩ with hfit hw1
  have hc_eq : c.encode =
      ([c.ports.length] ++ c.ports) ++ ([c.verts.length] ++ c.verts) ++
      ([c.edges.length] ++ c.edges) ++ [c.face] := by
    simp [Cell.encode, encList, List.append_assoc]
  have hc_len : c.encode.length =
      1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length + 1 := by
    rw [hc_eq]; simp; wr_omega
  have hcr_len : (c.encode ++ rest).length = c.encode.length + rest.length := List.length_append
  have hget_at : ∀ (as bs : List ℕ) (x : ℕ), (as ++ x :: bs)[as.length]'(by simp) = x := by
    intro as bs x; rw [List.getElem_append_right (Nat.le_refl _)]; simp
  have hget0 : (c.encode ++ rest)[0]'(by wr_omega) = c.ports.length := by
    have hsplit : c.encode ++ rest = [] ++ c.ports.length ::
        (c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ rest) := by
      rw [hc_eq]; simp [List.append_assoc]
    exact (List.getElem_of_eq hsplit _).trans (hget_at [] _ _)
  have hget1 : (c.encode ++ rest)[c.ports.length + 1]'(by wr_omega) = c.verts.length := by
    have hsplit : c.encode ++ rest = (c.ports.length :: c.ports) ++ c.verts.length ::
        (c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ rest) := by
      rw [hc_eq]; simp [List.append_assoc]
    refine (List.getElem_of_eq hsplit _).trans ?_
    rw [List.getElem_append_right (by simp)]
    simp
  have hget2 : (c.encode ++ rest)[c.ports.length + c.verts.length + 2]'(by wr_omega) =
      c.edges.length := by
    have hsplit : c.encode ++ rest = (c.ports.length :: c.ports ++ c.verts.length :: c.verts) ++
        c.edges.length :: (c.edges ++ [c.face] ++ rest) := by
      rw [hc_eq]; simp [List.append_assoc]
    refine (List.getElem_of_eq hsplit _).trans ?_
    rw [List.getElem_append_right (by simp; wr_omega)]
    have hsub : c.ports.length + c.verts.length + 2 -
        (c.ports.length :: c.ports ++ c.verts.length :: c.verts).length = 0 := by simp
    simp only [hsub, List.getElem_cons_zero]
  sep_step
  rw [hget0] at hlp; subst hlp
  sep_step
  subst hp_1
  sep_step
  rw [hget1] at hlv; subst hlv
  sep_step
  subst hp_1
  sep_step
  rw [hget2] at hle; subst hle
  sep_run

/-- Skip `cnt` consecutive encoded cells starting at `p`. Returns `p + ((cells.take cnt).flatMap Cell.encode).length`. -/
wram_def lift_skipCells (skipP : ℕ) (p, cnt) {
  cur := p
  for i in 0 .. cnt {
    cur := skipP(cur)
    cur := cur
  }
  return cur
}

def lift_skipCellsSpec (w : ℕ) : Spec (List Cell × ℕ × List ℕ) where
  pre := fun (cells, cnt, rest) args => ⨆ p : ℕ,
    ⌜args = [p, cnt] ∧ cnt ≤ cells.length ∧
      p + ((cells.take cnt).flatMap Cell.encode).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p (cells.flatMap Cell.encode ++ rest)
  post := fun (cells, cnt, rest) args v => ⨆ p : ℕ,
    ⌜args = [p, cnt] ∧ v = p + ((cells.take cnt).flatMap Cell.encode).length⌝ *
    Assn.list p (cells.flatMap Cell.encode ++ rest)

theorem lift_skipCells_meets {w : ℕ} {prog : Program} {f skipP : ℕ}
    (hp : prog.procs[f]? = some (lift_skipCells skipP))
    (hSkip : Meets w prog skipP ((lift_skipCellSpec w).withCost fun _ _ => 45)) :
    Meets w prog f ((lift_skipCellsSpec w).withCost fun x _ => 80 * x.2.1 + 30) := by
  sep_enter ⟨cells, cnt, rest⟩ with hcnt hfit hw1
  sep_step
  sep_for fun i => ⟨[p, cnt, p + ((cells.take i).flatMap Cell.encode).length, i], i ≤ cnt,
      70 * (cnt - i) + 10,
      [Assn.list p (cells.flatMap Cell.encode ++ rest)]⟩
  · have hi_lt : i < cells.length := by wr_omega
    have hsplit : cells.flatMap Cell.encode ++ rest =
        (cells.take i).flatMap Cell.encode ++
        ((cells[i]'hi_lt).encode ++ ((cells.drop (i + 1)).flatMap Cell.encode ++ rest)) := by
      have hcells : cells = cells.take i ++ cells[i]'hi_lt :: cells.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hi_lt, List.take_append_drop]
      conv_lhs => rw [hcells]
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
    have htake_succ : ((cells.take (i + 1)).flatMap Cell.encode).length =
        ((cells.take i).flatMap Cell.encode).length + (cells[i]'hi_lt).encode.length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
    have hle_cnt : ((cells.take (i + 1)).flatMap Cell.encode).length ≤
        ((cells.take cnt).flatMap Cell.encode).length := by
      have hsub : cells.take cnt = cells.take (i + 1) ++ (cells.take cnt).drop (i + 1) := by
        have h1 : (cells.take cnt).take (i + 1) = cells.take (i + 1) := by
          rw [List.take_take, Nat.min_eq_left (by wr_omega : i + 1 ≤ cnt)]
        conv_lhs => rw [← List.take_append_drop (i + 1) (cells.take cnt), h1]
      rw [hsub, List.flatMap_append, List.length_append]; wr_omega
    have hfit_i : p + ((cells.take i).flatMap Cell.encode).length + (cells[i]'hi_lt).encode.length < 2 ^ w := by
      wr_omega
    sep_apply (congrArg (Assn.list p) hsplit)
    sep_apply Assn.list_append p ((cells.take i).flatMap Cell.encode)
      ((cells[i]'hi_lt).encode ++ ((cells.drop (i + 1)).flatMap Cell.encode ++ rest))
    sep_step from (cells[i]'hi_lt, (cells.drop (i + 1)).flatMap Cell.encode ++ rest)
    sep_apply (Assn.list_append p ((cells.take i).flatMap Cell.encode)
      ((cells[i]'hi_lt).encode ++ ((cells.drop (i + 1)).flatMap Cell.encode ++ rest))).symm
    sep_apply (congrArg (Assn.list p) hsplit.symm)
    rw [Nat.add_assoc, ← htake_succ] at hcur; subst hcur
    sep_run
  · sep_run

/-! ## Procedure 2: `lift_markList` -/

/-- Mark every entry `x` of `encList xs` at `pList` by setting `mem[arr + x] := val`. -/
wram_def lift_markList (pList, arr, val) {
  len := mem[pList]
  for i in 0 .. len {
    x := mem[pList + 1 + i]
    mem[arr + x] := val
    x := 0
  }
  return 0
}

def lift_markListSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (xs, A, val) args => ⨆ (pList : ℕ) (arr : ℕ),
    ⌜args = [pList, arr, val] ∧ (∀ x ∈ xs, x < A.length) ∧
      pList + (encList xs).length < 2 ^ w ∧ arr + A.length < 2 ^ w ∧
      val < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pList (encList xs) * Assn.list arr A
  post := fun (xs, A, val) args r => ⨆ (pList : ℕ) (arr : ℕ),
    ⌜args = [pList, arr, val] ∧ r = 0⌝ *
    Assn.list pList (encList xs) * Assn.list arr (markListFun xs val A)

theorem lift_markList_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markList) :
    Meets w prog f ((lift_markListSpec w).withCost fun x _ => 35 * x.1.length + 25) := by
  sep_enter ⟨xs, A, val⟩ with hbound hfitL hfitA hval hw1
  have hlen_enc : (encList xs).length = xs.length + 1 := by simp [encList]
  sep_step
  have hlen0 : (encList xs)[0]'(by wr_omega) = xs.length := rfl
  rw [hlen0] at hlen; subst hlen
  sep_for fun i => ⟨[pList, arr, val, xs.length, i, 0], i ≤ xs.length,
      25 * (xs.length - i) + 5,
      [Assn.list pList (encList xs), Assn.list arr (markListFun (xs.take i) val A)]⟩
  · have hget : (encList xs)[i + 1]'(by wr_omega) = xs[i]'hhi := by
      simp [encList]
    have hx_lt : xs[i]'hhi < (markListFun (xs.take i) val A).length := by
      rw [markListFun_length]; exact hbound _ (List.getElem_mem hhi)
    sep_step
    rw [hget] at hx; subst hx
    rw [markListFun_take_succ hhi]
    sep_run
  · rw [List.take_length]; sep_run

/-! ## Procedure 3: `lift_markExtByOwner` and `lift_markExtByPorts` -/

/-- Scan `encList xs` at `pList`; whenever `owner[x] ≠ 0`, clear `extArr[owner[x] - 1] := 0`. -/
wram_def lift_markExtByOwner (pList, pOwner, extArr) {
  len := mem[pList]
  for i in 0 .. len {
    x := mem[pList + 1 + i]
    ow := mem[pOwner + x]
    if ow {
      mem[extArr + ow - 1] := 0
    }
    x := 0
    ow := 0
  }
  return 0
}

def lift_markExtByOwnerSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs, owner, extArr) args => ⨆ (pList : ℕ) (pOwner : ℕ) (pExt : ℕ),
    ⌜args = [pList, pOwner, pExt] ∧
      (∀ x ∈ xs, x < owner.length) ∧
      (∀ x ∈ xs, owner.getD x 0 ≤ extArr.length) ∧
      pList + (encList xs).length < 2 ^ w ∧ pOwner + owner.length < 2 ^ w ∧
      pExt + extArr.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pList (encList xs) * Assn.list pOwner owner * Assn.list pExt extArr
  post := fun (xs, owner, extArr) args r => ⨆ (pList : ℕ) (pOwner : ℕ) (pExt : ℕ),
    ⌜args = [pList, pOwner, pExt] ∧ r = 0⌝ *
    Assn.list pList (encList xs) * Assn.list pOwner owner *
    Assn.list pExt (markExtByOwnerFun xs owner extArr)

theorem lift_markExtByOwner_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markExtByOwner) :
    Meets w prog f ((lift_markExtByOwnerSpec w).withCost fun x _ => 55 * x.1.length + 25) := by
  sep_enter ⟨xs, owner, extArr⟩ with hxB howB hfitL hfitO hfitE hw1
  have hlen_enc : (encList xs).length = xs.length + 1 := by simp [encList]
  sep_step
  have hlen0 : (encList xs)[0]'(by wr_omega) = xs.length := rfl
  rw [hlen0] at hlen; subst hlen
  sep_for fun i => ⟨[pList, pOwner, pExt, xs.length, i, 0, 0], i ≤ xs.length,
      45 * (xs.length - i) + 5,
      [Assn.list pList (encList xs), Assn.list pOwner owner,
       Assn.list pExt (markExtByOwnerFun (xs.take i) owner extArr)]⟩
  · have hget : (encList xs)[i + 1]'(by wr_omega) = xs[i]'hhi := by
      simp [encList]
    have hx_lt : xs[i]'hhi < owner.length := hxB _ (List.getElem_mem hhi)
    have how_le : owner.getD (xs[i]'hhi) 0 ≤ extArr.length := howB _ (List.getElem_mem hhi)
    have hacc_len : (markExtByOwnerFun (xs.take i) owner extArr).length = extArr.length :=
      markExtByOwnerFun_length _ _ _
    sep_step
    rw [hget] at hx; subst hx
    sep_step
    rw [← List.getD_eq_getElem owner 0 hx_lt] at how; subst how
    rw [markExtByOwnerFun_take_succ hhi]
    dsimp only
    sep_step
    · have hne0 : owner.getD (xs[i]'hhi) 0 ≠ 0 := hcond
      simp only [hne0, ↓reduceIte]
      sep_run
    · have heq0 : owner.getD (xs[i]'hhi) 0 = 0 := by wr_omega
      simp only [heq0, ↓reduceIte]
      sep_run
  · rw [List.take_length]; sep_run

/-- Scan one piece's terminal list `encList ps` at `cur`; clears `extArr[i]` to `0` if any terminal
`p` satisfies `inHV[p] ≠ 0 ∧ inC[p] = 0`. Returns `cur + 1 + ps.length`. -/
wram_def lift_scanOnePorts (cur, i, inHV, inC, extArr) {
  len := mem[cur]
  val := mem[extArr + i]
  for j in 0 .. len {
    u := mem[cur + 1 + j]
    h := mem[inHV + u]
    c := mem[inC + u]
    if h {
      if c == 0 {
        val := 0
      }
    }
    u := 0
    h := 0
    c := 0
  }
  mem[extArr + i] := val
  return cur + 1 + len
}

def lift_scanOnePortsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (ps, rest, inHV, inC, extArr, i) args => ⨆ (cur : ℕ) (pHV : ℕ) (pC : ℕ) (pExt : ℕ),
    ⌜args = [cur, i, pHV, pC, pExt] ∧
      i < extArr.length ∧
      (∀ u ∈ ps, u < inHV.length ∧ u < inC.length) ∧
      cur + (encList ps).length < 2 ^ w ∧
      pHV + inHV.length < 2 ^ w ∧ pC + inC.length < 2 ^ w ∧
      pExt + extArr.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list cur (encList ps ++ rest) * Assn.list pHV inHV * Assn.list pC inC * Assn.list pExt extArr
  post := fun (ps, rest, inHV, inC, extArr, i) args ret => ⨆ (cur : ℕ) (pHV : ℕ) (pC : ℕ) (pExt : ℕ),
    ⌜args = [cur, i, pHV, pC, pExt] ∧ ret = cur + (encList ps).length⌝ *
    Assn.list cur (encList ps ++ rest) * Assn.list pHV inHV * Assn.list pC inC *
    Assn.list pExt (extArr.set i (markExtOnePortList ps inHV inC (extArr.getD i 0)))

theorem lift_scanOnePorts_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_scanOnePorts) :
    Meets w prog f ((lift_scanOnePortsSpec w).withCost fun x _ => 65 * x.1.length + 45) := by
  sep_enter ⟨ps, rest, inHV, inC, extArr, i⟩ with hi hbound hfitCur hfitHV hfitC hfitE hw1
  have hlen_cur : (encList ps ++ rest).length = ps.length + 1 + rest.length := by simp [encList]; wr_omega
  sep_step
  simp only [encList, List.cons_append, List.getElem_cons_zero] at hlen; subst hlen
  sep_step
  rw [← List.getD_eq_getElem extArr 0 hi]
  sep_for fun j => ⟨[cur, i, pHV, pC, pExt, ps.length,
      markExtOnePortList (ps.take j) inHV inC (extArr.getD i 0), j, 0, 0, 0],
      j ≤ ps.length, 55 * (ps.length - j) + 15,
      [Assn.list cur (encList ps ++ rest), Assn.list pHV inHV, Assn.list pC inC, Assn.list pExt extArr]⟩
  · have hget : (encList ps ++ rest)[j + 1]'(by simp [encList]; wr_omega) = ps[j]'hhi := by
      rw [List.getElem_append_left (by simp [encList]; wr_omega)]
      simp [encList]
    have hu_b := hbound _ (List.getElem_mem hhi)
    sep_step
    rw [hget] at hu; subst hu
    sep_step
    rw [← List.getD_eq_getElem inHV 0 hu_b.1] at hh; subst hh
    sep_step
    rw [← List.getD_eq_getElem inC 0 hu_b.2] at hc; subst hc
    rw [markExtOnePortList_take_succ hhi]
    sep_step
    · sep_step
      · rw [ite_eq_left ⟨hcond, hcond_1⟩]
        sep_run
      · have hok : ¬ (inHV.getD (ps[j]'hhi) 0 ≠ 0 ∧ inC.getD (ps[j]'hhi) 0 = 0) := fun h => hcond_1 h.2
        simp only [hok, ↓reduceIte]
        sep_run
    · have hok : ¬ (inHV.getD (ps[j]'hhi) 0 ≠ 0 ∧ inC.getD (ps[j]'hhi) 0 = 0) := fun h => h.1 (by wr_omega)
      simp only [hok, ↓reduceIte]
      sep_run
  · rw [List.take_length]
    have hcur1 : cur + 1 < 2 ^ w := by simp only [encList, List.length_cons] at hfitCur; wr_omega
    sep_run

/-- Scan all `k` terminal lists in `encLists portsList` at `pPorts`, updating `extArr`. -/
wram_def lift_markExtByPorts (scanOneP : ℕ) (pPorts, inHV, inC, extArr) {
  k := mem[pPorts]
  cur := pPorts + 1
  for i in 0 .. k {
    cur := scanOneP(cur, i, inHV, inC, extArr)
    cur := cur
  }
  return 0
}

def lift_markExtByPortsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (portsList, inHV, inC, extArr) args => ⨆ (pPorts : ℕ) (pHV : ℕ) (pC : ℕ) (pExt : ℕ),
    ⌜args = [pPorts, pHV, pC, pExt] ∧
      portsList.length = extArr.length ∧
      (∀ ps ∈ portsList, ∀ u ∈ ps, u < inHV.length ∧ u < inC.length) ∧
      pPorts + (encLists portsList).length < 2 ^ w ∧
      pHV + inHV.length < 2 ^ w ∧ pC + inC.length < 2 ^ w ∧
      pExt + extArr.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pPorts (encLists portsList) * Assn.list pHV inHV * Assn.list pC inC * Assn.list pExt extArr
  post := fun (portsList, inHV, inC, extArr) args r => ⨆ (pPorts : ℕ) (pHV : ℕ) (pC : ℕ) (pExt : ℕ),
    ⌜args = [pPorts, pHV, pC, pExt] ∧ r = 0⌝ *
    Assn.list pPorts (encLists portsList) * Assn.list pHV inHV * Assn.list pC inC *
    Assn.list pExt (markExtByPortsPrefix portsList inHV inC extArr portsList.length)

theorem lift_markExtByPorts_meets {w : ℕ} {prog : Program} {f scanOneP : ℕ}
    (hp : prog.procs[f]? = some (lift_markExtByPorts scanOneP))
    (hScan : Meets w prog scanOneP ((lift_scanOnePortsSpec w).withCost fun x _ => 65 * x.1.length + 45)) :
    Meets w prog f ((lift_markExtByPortsSpec w).withCost fun x _ => 100 * (encLists x.1).length + 35) := by
  sep_enter ⟨portsList, inHV, inC, extArr⟩ with hkLen hbound hfitP hfitHV hfitC hfitE hw1
  have hlen_pl : (encLists portsList).length = 1 + (portsList.flatMap encList).length := by simp [encLists]; wr_omega
  have hle_pl : portsList.length ≤ (portsList.flatMap encList).length := by
    clear hkLen hbound hfitP hfitHV hfitC hfitE hw1 hlen_pl
    induction portsList with
    | nil => simp
    | cons ps rest ih => simp [encList]; wr_omega
  sep_step
  simp only [encLists, List.getElem_cons_zero] at hk; subst hk
  sep_step
  have hremLen : ∀ i ≤ portsList.length,
      (encLists portsList).length =
        1 + ((portsList.take i).flatMap encList).length + ((portsList.drop i).flatMap encList).length := by
    intro i _
    have h1 : portsList = portsList.take i ++ portsList.drop i := (List.take_append_drop i portsList).symm
    conv_lhs => rw [encLists, List.length_cons, h1, List.flatMap_append, List.length_append]
    wr_omega
  have htake0 : ((portsList.take 0).flatMap encList).length = 0 := rfl
  sep_for fun i => ⟨[pPorts, pHV, pC, pExt, portsList.length,
      pPorts + 1 + ((portsList.take i).flatMap encList).length, i],
      i ≤ portsList.length,
      90 * ((portsList.flatMap encList).length - ((portsList.take i).flatMap encList).length) + 10,
      [Assn.list pPorts (encLists portsList), Assn.list pHV inHV, Assn.list pC inC,
       Assn.list pExt (markExtByPortsPrefix portsList inHV inC extArr i)]⟩
  · have hsplit : encLists portsList =
        (portsList.length :: (portsList.take i).flatMap encList) ++
        (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList) := by
      have hpl : portsList = portsList.take i ++ portsList[i]'hhi :: portsList.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hhi, List.take_append_drop]
      rw [encLists, List.cons_append]
      congr 1
      conv_lhs => rw [hpl]
      rw [List.flatMap_append, List.flatMap_cons]
    have hdrop_eq : ((portsList.drop i).flatMap encList).length =
        (encList (portsList[i]'hhi)).length + ((portsList.drop (i + 1)).flatMap encList).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
    have htake_succ : ((portsList.take (i + 1)).flatMap encList).length =
        ((portsList.take i).flatMap encList).length + (encList (portsList[i]'hhi)).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
    have htake_le : ((portsList.take (i + 1)).flatMap encList).length ≤ (portsList.flatMap encList).length := by
      have := hremLen (i + 1) (by wr_omega); wr_omega
    have hfit_i : pPorts + 1 + ((portsList.take i).flatMap encList).length +
        (encList (portsList[i]'hhi)).length < 2 ^ w := by
      have := hremLen i (by wr_omega); wr_omega
    have hacc_len : (markExtByPortsPrefix portsList inHV inC extArr i).length = extArr.length :=
      markExtByPortsPrefix_length _ _ _ _ _
    have hgetD_i : portsList.getD i [] = portsList[i]'hhi := List.getD_eq_getElem _ _ hhi
    sep_apply (congrArg (Assn.list pPorts) hsplit)
    sep_apply Assn.list_append pPorts (portsList.length :: (portsList.take i).flatMap encList)
      (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList)
    have haddr : pPorts + (((portsList.take i).flatMap encList).length + 1) =
        pPorts + 1 + ((portsList.take i).flatMap encList).length := by wr_omega
    rw [haddr]
    have hcost_enc : (encList (portsList[i]'hhi)).length = (portsList[i]'hhi).length + 1 := by
      simp [encList]
    sep_step
    · rw [← haddr]
      sep_apply (Assn.list_append pPorts (portsList.length :: (portsList.take i).flatMap encList)
        (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList)).symm
      sep_apply (congrArg (Assn.list pPorts) hsplit.symm)
      rw [markExtByPortsPrefix_succ, hgetD_i]
      rw [Nat.add_assoc (pPorts + 1), ← htake_succ] at hcur; subst hcur
      sep_run
    · exact hbound _ (List.getElem_mem hhi)
  · rw [List.take_length]
    sep_run

/-! ## Procedure 4: `lift_emitKeepJ`, `lift_emitExtG`, and `lift_emitAux` -/

/-- Prefix of `D.capKeepJTagged` for the first `r` edges of `J`. -/
def emitKeepJPrefix (J : Graph) (ownerEJ baseJtoG inHE extArr : List ℕ) (r : ℕ) :
    List ((ℕ × ℕ) × ℕ × ℕ) :=
  (List.range r).filterMap fun eJ =>
    let ow := ownerEJ.getD eJ 0
    if inHE.getD eJ 0 = 0 ∧ (ow = 0 ∨ extArr.getD (ow - 1) 0 = 0) then
      let kind := if ow = 0 then 0 else 1
      let orig := if ow = 0 then baseJtoG.getD eJ 0 else eJ
      some (J.edges.getD eJ (0, 0), kind, orig)
    else none

theorem emitKeepJPrefix_succ (J : Graph) (ownerEJ baseJtoG inHE extArr : List ℕ) (r : ℕ) :
    emitKeepJPrefix J ownerEJ baseJtoG inHE extArr (r + 1) =
      emitKeepJPrefix J ownerEJ baseJtoG inHE extArr r ++
      (let ow := ownerEJ.getD r 0
       if inHE.getD r 0 = 0 ∧ (ow = 0 ∨ extArr.getD (ow - 1) 0 = 0) then
         [(J.edges.getD r (0, 0), if ow = 0 then 0 else 1, if ow = 0 then baseJtoG.getD r 0 else r)]
       else []) := by
  unfold emitKeepJPrefix
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  dsimp only
  split_ifs <;> rfl

theorem emitKeepJPrefix_length_le (J : Graph) (ownerEJ baseJtoG inHE extArr : List ℕ) (r : ℕ) :
    (emitKeepJPrefix J ownerEJ baseJtoG inHE extArr r).length ≤ r := by
  induction r with
  | zero => simp [emitKeepJPrefix]
  | succ r ih =>
    rw [emitKeepJPrefix_succ, List.length_append]
    dsimp only; split_ifs <;> simp <;> wr_omega

/-- Emit kept `J`-edges into `(outEdges, outKind, outOrig)` starting at index `0`. Returns the
number of emitted edges. -/
wram_def lift_emitKeepJ (pJ, pOEJ, pBase, inHE, extArr, outEdges, outKind, outOrig) {
  mJ := mem[pJ + 1]
  cnt := 0
  for eJ in 0 .. mJ {
    inh := mem[inHE + eJ]
    if inh == 0 {
      ow := mem[pOEJ + eJ]
      take := 0
      if ow == 0 {
        take := 1
      } else {
        ef := mem[extArr + ow - 1]
        if ef == 0 {
          take := 1
        }
      }
      if take {
        u := mem[pJ + 2 + eJ + eJ]
        v := mem[pJ + 2 + eJ + eJ + 1]
        mem[outEdges + cnt + cnt] := u
        mem[outEdges + cnt + cnt + 1] := v
        if ow == 0 {
          mem[outKind + cnt] := 0
          mem[outOrig + cnt] := mem[pBase + eJ]
        } else {
          mem[outKind + cnt] := 1
          mem[outOrig + cnt] := eJ
        }
        cnt := cnt + 1
      }
    }
    inh := 0
    ow := 0
    take := 0
    ef := 0
    u := 0
    v := 0
  }
  return cnt
}

def lift_emitKeepJSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (J, ownerEJ, baseJtoG, inHE, extArr, ysE, ysK, ysO) args =>
    ⨆ (pJ : ℕ) (pOEJ : ℕ) (pBase : ℕ) (pInHE : ℕ) (pExt : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      ⌜args = [pJ, pOEJ, pBase, pInHE, pExt, pOutE, pOutK, pOutO] ∧
        ownerEJ.length = J.m ∧ baseJtoG.length = J.m ∧ inHE.length = J.m ∧
        (∀ e < J.m, ownerEJ.getD e 0 ≤ extArr.length) ∧
        J.m + J.m ≤ ysE.length ∧ J.m ≤ ysK.length ∧ J.m ≤ ysO.length ∧
        pJ + J.encode.length < 2 ^ w ∧ pOEJ + J.m < 2 ^ w ∧ pBase + J.m < 2 ^ w ∧
        pInHE + J.m < 2 ^ w ∧ pExt + extArr.length < 2 ^ w ∧
        pOutE + ysE.length < 2 ^ w ∧ pOutK + ysK.length < 2 ^ w ∧ pOutO + ysO.length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pJ J.encode * Assn.list pOEJ ownerEJ * Assn.list pBase baseJtoG *
      Assn.list pInHE inHE * Assn.list pExt extArr *
      Assn.list pOutE ysE * Assn.list pOutK ysK * Assn.list pOutO ysO
  post := fun (J, ownerEJ, baseJtoG, inHE, extArr, ysE, ysK, ysO) args ret =>
    ⨆ (pJ : ℕ) (pOEJ : ℕ) (pBase : ℕ) (pInHE : ℕ) (pExt : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      let pref := emitKeepJPrefix J ownerEJ baseJtoG inHE extArr J.m
      ⌜args = [pJ, pOEJ, pBase, pInHE, pExt, pOutE, pOutK, pOutO] ∧ ret = pref.length⌝ *
      Assn.list pJ J.encode * Assn.list pOEJ ownerEJ * Assn.list pBase baseJtoG *
      Assn.list pInHE inHE * Assn.list pExt extArr *
      Assn.list pOutE (liftFlatPairs (pref.map Prod.fst) ++ ysE.drop (pref.length + pref.length)) *
      Assn.list pOutK (pref.map (fun x => x.2.1) ++ ysK.drop pref.length) *
      Assn.list pOutO (pref.map (fun x => x.2.2) ++ ysO.drop pref.length)

theorem lift_emitKeepJ_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitKeepJ) :
    Meets w prog f ((lift_emitKeepJSpec w).withCost fun x _ => 140 * x.1.m + 40) := by
  sep_enter ⟨J, ownerEJ, baseJtoG, inHE, extArr, ysE, ysK, ysO⟩
    with hOE hBs hIH howB hysE hysK hysO hfitJ hfitOE hfitBs hfitIH hfitExt hfitOutE hfitOutK hfitOutO hw1
  have hJenc_len : J.encode.length = 2 + (J.m + J.m) := by
    rw [graph_encode_eq_liftFlatPairs, List.length_append, length_liftFlatPairs]; rfl
  have hJ1 : J.encode[1]'(by wr_omega) = J.m := by
    change ([J.n, J.m] ++ liftFlatPairs J.edges)[1]'(by simp) = J.m; rfl
  sep_step
  rw [hJ1] at hmJ; subst hmJ
  sep_step
  sep_for fun eJ =>
      let pref := emitKeepJPrefix J ownerEJ baseJtoG inHE extArr eJ
      ⟨[pJ, pOEJ, pBase, pInHE, pExt, pOutE, pOutK, pOutO, J.m, pref.length, eJ, 0, 0, 0, 0, 0, 0],
      eJ ≤ J.m, 130 * (J.m - eJ) + 10,
      [Assn.list pJ J.encode, Assn.list pOEJ ownerEJ, Assn.list pBase baseJtoG,
       Assn.list pInHE inHE, Assn.list pExt extArr,
       Assn.list pOutE (liftFlatPairs (pref.map Prod.fst) ++ ysE.drop (pref.length + pref.length)),
       Assn.list pOutK (pref.map (fun x => x.2.1) ++ ysK.drop pref.length),
       Assn.list pOutO (pref.map (fun x => x.2.2) ++ ysO.drop pref.length)]⟩
  · wr_set pref := emitKeepJPrefix J ownerEJ baseJtoG inHE extArr eJ
    have hplen_le : pref.length ≤ eJ := emitKeepJPrefix_length_le _ _ _ _ _ _
    have hE_len : (liftFlatPairs (pref.map Prod.fst)).length = pref.length + pref.length := by
      rw [length_liftFlatPairs, List.length_map]
    have hK_len : (pref.map (fun x => x.2.1)).length = pref.length := List.length_map _
    have hO_len : (pref.map (fun x => x.2.2)).length = pref.length := List.length_map _
    have hJedge_get : ∀ b : Fin 2,
        J.encode[2 + eJ + eJ + b.1]'(by wr_omega) =
          if b.1 = 0 then (J.edges.getD eJ (0, 0)).1 else (J.edges.getD eJ (0, 0)).2 := by
      intro b
      refine (List.getElem_of_eq (graph_encode_eq_liftFlatPairs J) _).trans ?_
      rw [List.getElem_append_right (by simp; wr_omega)]
      have hidx : 2 + eJ + eJ + b.1 - [J.n, J.m].length = eJ + eJ + b.1 := by simp; wr_omega
      simp only [hidx]
      have hflat_get : ∀ (ps : List (ℕ × ℕ)) (i : ℕ) (hi : i < ps.length),
          (liftFlatPairs ps)[i + i + b.1]'(by rw [length_liftFlatPairs]; wr_omega) =
            if b.1 = 0 then ps[i].1 else ps[i].2 := by
        intro ps; induction ps with
        | nil => intro i hi; simp at hi
        | cons p ps ih =>
          intro i hi
          cases i with
          | zero =>
            fin_cases b <;> rfl
          | succ i' =>
            simp only [liftFlatPairs, List.flatMap_cons, List.cons_append, List.nil_append]
            have h1 : i' + 1 + (i' + 1) + b.1 = (i' + i' + b.1) + 2 := by wr_omega
            have h2 := ih i' (by simp at hi; wr_omega)
            unfold liftFlatPairs at h2
            simpa [h1] using h2
      rw [hflat_get J.edges eJ hhi, List.getD_eq_getElem _ _ hhi]
    have hJu : J.encode[eJ + eJ + 2]'(by wr_omega) = (J.edges.getD eJ (0, 0)).1 := by
      have h := hJedge_get ⟨0, by decide⟩
      simpa [show 2 + eJ + eJ + 0 = eJ + eJ + 2 by wr_omega] using h
    have hJv : J.encode[eJ + eJ + 3]'(by wr_omega) = (J.edges.getD eJ (0, 0)).2 := by
      have h := hJedge_get ⟨1, by decide⟩
      simpa [show 2 + eJ + eJ + 1 = eJ + eJ + 3 by wr_omega] using h
    sep_step
    rw [emitKeepJPrefix_succ]
    dsimp only
    sep_step with hinh0
    · -- `inHE[eJ] = 0`
      rw [← List.getD_eq_getElem inHE 0 (by wr_omega)] at hinh0
      sep_step -- seq_assoc
      sep_step -- ow := mem[pOEJ + eJ]
      have how_le : ownerEJ.getD eJ 0 ≤ extArr.length := howB eJ hhi
      have how_le' : ownerEJ[eJ]'(by wr_omega) ≤ extArr.length := by
        rw [← List.getD_eq_getElem ownerEJ 0 (by wr_omega)]; exact how_le
      sep_step -- seq_assoc
      sep_step -- take := 0
      sep_step -- seq_assoc
      sep_step with how0 -- if ow == 0
      · -- `ow = 0`
        rw [← List.getD_eq_getElem ownerEJ 0 (by wr_omega)] at how0
        have hcond_full : inHE.getD eJ 0 = 0 ∧ (ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (ownerEJ.getD eJ 0 - 1) 0 = 0) :=
          ⟨hinh0, Or.inl how0⟩
        rw [ite_eq_left hcond_full, ite_eq_left how0]
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          liftFlatPairs_append]
        sep_step -- take := 1
        sep_step with htake -- if take (true)
        · sep_step -- seq_assoc
          sep_step -- u := mem[pJ + 2 + eJ + eJ]
          rw [hJu] at hu; subst hu
          sep_step -- seq_assoc
          sep_step -- v := mem[pJ + 2 + eJ + eJ + 1]
          rw [hJv] at hv; subst hv
          sep_step -- seq_assoc
          sep_step -- store u
          sep_step -- seq_assoc
          sep_step -- store v
          sep_step -- seq_assoc
          sep_step with how_chk -- if ow == 0
          · sep_run
            · rw [list_set_two_at (by wr_omega) hE_len,
                show pref.length + 1 + (pref.length + 1) = pref.length + pref.length + 2 by wr_omega]
              simp [pref, liftFlatPairs, List.append_assoc]
            · rw [list_set_one_at (by wr_omega) hK_len]
            · rw [list_set_one_at (by wr_omega) hO_len, ← List.getD_eq_getElem baseJtoG 0 (by wr_omega),
                ite_eq_left how0]
          · rw [← List.getD_eq_getElem ownerEJ 0 (by wr_omega)] at how_chk; exact (how_chk how0).elim
      · -- `ow ≠ 0`
        have how0_d : ownerEJ.getD eJ 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact how0
        sep_step -- seq_assoc
        sep_step -- ef := mem[extArr + ow - 1]
        sep_step with hef0 -- if ef == 0
        · -- `extArr[ow - 1] = 0`
          rw [hef, ← List.getD_eq_getElem extArr 0 (by wr_omega), ← List.getD_eq_getElem ownerEJ 0 (by wr_omega)] at hef0
          have hcond_full : inHE.getD eJ 0 = 0 ∧ (ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (ownerEJ.getD eJ 0 - 1) 0 = 0) :=
            ⟨hinh0, Or.inr hef0⟩
          rw [ite_eq_left hcond_full, ite_eq_right how0_d]
          simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
            liftFlatPairs_append]
          sep_step -- take := 1
          sep_step with htake -- if take (true)
          · sep_step -- seq_assoc
            sep_step -- u := ...
            rw [hJu] at hu; subst hu
            sep_step -- seq_assoc
            sep_step -- v := ...
            rw [hJv] at hv; subst hv
            sep_step -- seq_assoc
            sep_step -- store u
            sep_step -- seq_assoc
            sep_step -- store v
            sep_step -- seq_assoc
            sep_step with how_chk -- if ow == 0 (only `ow ≠ 0` branch survives!)
            sep_run
            · rw [list_set_two_at (by wr_omega) hE_len,
                show pref.length + 1 + (pref.length + 1) = pref.length + pref.length + 2 by wr_omega]
              simp [pref, liftFlatPairs, List.append_assoc]
            · rw [list_set_one_at (by wr_omega) hK_len]
            · rw [list_set_one_at (by wr_omega) hO_len, ite_eq_right how0_d]
        · -- `extArr[ow - 1] ≠ 0`
          rw [hef, ← List.getD_eq_getElem extArr 0 (by wr_omega), ← List.getD_eq_getElem ownerEJ 0 (by wr_omega)] at hef0
          have hcond_no : ¬ (inHE.getD eJ 0 = 0 ∧ (ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (ownerEJ.getD eJ 0 - 1) 0 = 0)) := by
            intro h; rcases h.2 with h0 | h1; exact how0_d h0; exact hef0 h1
          rw [ite_eq_right hcond_no, List.append_nil]
          sep_run
    · -- `inHE[eJ] ≠ 0`
      rw [← List.getD_eq_getElem inHE 0 (by wr_omega)] at hinh0
      have hcond_no : ¬ (inHE.getD eJ 0 = 0 ∧ (ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (ownerEJ.getD eJ 0 - 1) 0 = 0)) :=
        fun h => hinh0 h.1
      rw [ite_eq_right hcond_no, List.append_nil]
      sep_run
  · sep_run

/-- Prefix of `D.capExtGTagged` for the first `r` edges of `G`. -/
def emitExtGPrefix (G : Graph) (ownerVG ownerEG extArr : List ℕ) (baseG r : ℕ) :
    List ((ℕ × ℕ) × ℕ × ℕ) :=
  (List.range r).filterMap fun eG =>
    let ow := ownerEG.getD eG 0
    if 0 < ow ∧ extArr.getD (ow - 1) 0 ≠ 0 then
      let e := G.edges.getD eG (0, 0)
      let u' := if ownerVG.getD e.1 0 = 0 then e.1 else baseG + e.1
      let v' := if ownerVG.getD e.2 0 = 0 then e.2 else baseG + e.2
      some ((u', v'), 2, eG)
    else none

theorem emitExtGPrefix_succ (G : Graph) (ownerVG ownerEG extArr : List ℕ) (baseG r : ℕ) :
    emitExtGPrefix G ownerVG ownerEG extArr baseG (r + 1) =
      emitExtGPrefix G ownerVG ownerEG extArr baseG r ++
      (let ow := ownerEG.getD r 0
       if 0 < ow ∧ extArr.getD (ow - 1) 0 ≠ 0 then
         let e := G.edges.getD r (0, 0)
         let u' := if ownerVG.getD e.1 0 = 0 then e.1 else baseG + e.1
         let v' := if ownerVG.getD e.2 0 = 0 then e.2 else baseG + e.2
         [((u', v'), 2, r)]
       else []) := by
  unfold emitExtGPrefix
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  dsimp only
  split_ifs <;> rfl

theorem emitExtGPrefix_length_le (G : Graph) (ownerVG ownerEG extArr : List ℕ) (baseG r : ℕ) :
    (emitExtGPrefix G ownerVG ownerEG extArr baseG r).length ≤ r := by
  induction r with
  | zero => simp [emitExtGPrefix]
  | succ r ih =>
    rw [emitExtGPrefix_succ, List.length_append]
    dsimp only; split_ifs <;> simp <;> wr_omega

/-- Emit exterior `P_G` edges into `(outEdges, outKind, outOrig)` starting at index `cnt`.
Returns `cnt + (emitExtGPrefix ...).length`. -/
wram_def lift_emitExtG (pG, pOVG, pOEG, extArr, baseG, outEdges, outKind, outOrig, cnt) {
  mG := mem[pG + 1]
  for eG in 0 .. mG {
    ow := mem[pOEG + eG]
    if ow {
      ef := mem[extArr + ow - 1]
      if ef {
        u := mem[pG + 2 + eG + eG]
        v := mem[pG + 2 + eG + eG + 1]
        ou := mem[pOVG + u]
        if ou {
          u := baseG + u
        }
        ov := mem[pOVG + v]
        if ov {
          v := baseG + v
        }
        mem[outEdges + cnt + cnt] := u
        mem[outEdges + cnt + cnt + 1] := v
        mem[outKind + cnt] := 2
        mem[outOrig + cnt] := eG
        cnt := cnt + 1
      }
    }
    ow := 0
    ef := 0
    u := 0
    v := 0
    ou := 0
    ov := 0
  }
  return cnt
}

def lift_emitExtGSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × ℕ × List ((ℕ × ℕ) × ℕ × ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, ownerVG, ownerEG, extArr, baseG, init, ysE, ysK, ysO) args =>
    ⨆ (pG : ℕ) (pOVG : ℕ) (pOEG : ℕ) (pExt : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      ⌜args = [pG, pOVG, pOEG, pExt, baseG, pOutE, pOutK, pOutO, init.length] ∧
        G.IsValid ∧ ownerVG.length = G.n ∧ ownerEG.length = G.m ∧
        (∀ e < G.m, ownerEG.getD e 0 ≤ extArr.length) ∧
        (init.length + G.m) + (init.length + G.m) ≤ ysE.length ∧
        init.length + G.m ≤ ysK.length ∧ init.length + G.m ≤ ysO.length ∧
        baseG + G.n < 2 ^ w ∧
        pG + G.encode.length < 2 ^ w ∧ pOVG + G.n < 2 ^ w ∧ pOEG + G.m < 2 ^ w ∧
        pExt + extArr.length < 2 ^ w ∧
        pOutE + ysE.length < 2 ^ w ∧ pOutK + ysK.length < 2 ^ w ∧ pOutO + ysO.length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pG G.encode * Assn.list pOVG ownerVG * Assn.list pOEG ownerEG * Assn.list pExt extArr *
      Assn.list pOutE (liftFlatPairs (init.map Prod.fst) ++ ysE.drop (init.length + init.length)) *
      Assn.list pOutK (init.map (fun x => x.2.1) ++ ysK.drop init.length) *
      Assn.list pOutO (init.map (fun x => x.2.2) ++ ysO.drop init.length)
  post := fun (G, ownerVG, ownerEG, extArr, baseG, init, ysE, ysK, ysO) args ret =>
    ⨆ (pG : ℕ) (pOVG : ℕ) (pOEG : ℕ) (pExt : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      let all := init ++ emitExtGPrefix G ownerVG ownerEG extArr baseG G.m
      ⌜args = [pG, pOVG, pOEG, pExt, baseG, pOutE, pOutK, pOutO, init.length] ∧ ret = all.length⌝ *
      Assn.list pG G.encode * Assn.list pOVG ownerVG * Assn.list pOEG ownerEG * Assn.list pExt extArr *
      Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)) *
      Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length) *
      Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)

set_option maxHeartbeats 400000 in
theorem lift_emitExtG_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitExtG) :
    Meets w prog f ((lift_emitExtGSpec w).withCost fun x _ => 145 * x.1.m + 40) := by
  sep_enter ⟨G, ownerVG, ownerEG, extArr, baseG, init, ysE, ysK, ysO⟩
    with hGval hOV hOE howB hysE hysK hysO hbaseFit hfitG hfitOV hfitOE hfitExt hfitOutE hfitOutK hfitOutO hw1
  have hGenc_len : G.encode.length = 2 + (G.m + G.m) := by
    rw [graph_encode_eq_liftFlatPairs, List.length_append, length_liftFlatPairs]; rfl
  have hG1 : G.encode[1]'(by wr_omega) = G.m := by
    change ([G.n, G.m] ++ liftFlatPairs G.edges)[1]'(by simp) = G.m; rfl
  sep_step
  rw [hG1] at hmG; subst hmG
  have h0_eq : init ++ emitExtGPrefix G ownerVG ownerEG extArr baseG 0 = init := List.append_nil init
  sep_for fun eG =>
      let all := init ++ emitExtGPrefix G ownerVG ownerEG extArr baseG eG
      ⟨[pG, pOVG, pOEG, pExt, baseG, pOutE, pOutK, pOutO, all.length, G.m, eG, 0, 0, 0, 0, 0, 0],
      eG ≤ G.m, 135 * (G.m - eG) + 10,
      [Assn.list pG G.encode, Assn.list pOVG ownerVG, Assn.list pOEG ownerEG, Assn.list pExt extArr,
       Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)),
       Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length),
       Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)]⟩
  · wr_set pref := emitExtGPrefix G ownerVG ownerEG extArr baseG eG
    wr_set all := init ++ pref
    have hall_len : all.length = init.length + (emitExtGPrefix G ownerVG ownerEG extArr baseG eG).length :=
      List.length_append
    have hplen_le : pref.length ≤ eG := emitExtGPrefix_length_le _ _ _ _ _ _
    have hall_le : all.length ≤ init.length + eG := by simp [all]; wr_omega
    have hE_len : (liftFlatPairs (all.map Prod.fst)).length = all.length + all.length := by
      rw [length_liftFlatPairs, List.length_map]
    have hK_len : (all.map (fun x => x.2.1)).length = all.length := List.length_map _
    have hO_len : (all.map (fun x => x.2.2)).length = all.length := List.length_map _
    have hGedge_get : ∀ b : Fin 2,
        G.encode[2 + eG + eG + b.1]'(by wr_omega) =
          if b.1 = 0 then (G.edges.getD eG (0, 0)).1 else (G.edges.getD eG (0, 0)).2 := by
      intro b
      refine (List.getElem_of_eq (graph_encode_eq_liftFlatPairs G) _).trans ?_
      rw [List.getElem_append_right (by simp; wr_omega)]
      have hidx : 2 + eG + eG + b.1 - [G.n, G.m].length = eG + eG + b.1 := by simp; wr_omega
      simp only [hidx]
      have hflat_get : ∀ (ps : List (ℕ × ℕ)) (i : ℕ) (hi : i < ps.length),
          (liftFlatPairs ps)[i + i + b.1]'(by rw [length_liftFlatPairs]; wr_omega) =
            if b.1 = 0 then ps[i].1 else ps[i].2 := by
        intro ps; induction ps with
        | nil => intro i hi; simp at hi
        | cons p ps ih =>
          intro i hi
          cases i with
          | zero => fin_cases b <;> rfl
          | succ i' =>
            simp only [liftFlatPairs, List.flatMap_cons, List.cons_append, List.nil_append]
            have h1 : i' + 1 + (i' + 1) + b.1 = (i' + i' + b.1) + 2 := by wr_omega
            have h2 := ih i' (by simp at hi; wr_omega)
            unfold liftFlatPairs at h2
            simpa [h1] using h2
      rw [hflat_get G.edges eG hhi, List.getD_eq_getElem _ _ hhi]
    have hGu : G.encode[eG + eG + 2]'(by wr_omega) = (G.edges.getD eG (0, 0)).1 := by
      have h := hGedge_get ⟨0, by decide⟩
      simpa [show 2 + eG + eG + 0 = eG + eG + 2 by wr_omega] using h
    have hGv : G.encode[eG + eG + 3]'(by wr_omega) = (G.edges.getD eG (0, 0)).2 := by
      have h := hGedge_get ⟨1, by decide⟩
      simpa [show 2 + eG + eG + 1 = eG + eG + 3 by wr_omega] using h
    have huv_lt : (G.edges.getD eG (0, 0)).1 < G.n ∧ (G.edges.getD eG (0, 0)).2 < G.n := by
      rw [List.getD_eq_getElem _ _ hhi]; exact hGval _ (List.getElem_mem hhi)
    sep_step
    have how_le : ownerEG.getD eG 0 ≤ extArr.length := howB eG hhi
    have how_le' : ownerEG[eG]'(by wr_omega) ≤ extArr.length := by
      rw [← List.getD_eq_getElem ownerEG 0 (by wr_omega)]; exact how_le
    rw [emitExtGPrefix_succ]
    dsimp only
    sep_step with how0
    · -- `ow ≠ 0`
      have how0_d : ownerEG.getD eG 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact how0
      sep_step -- seq_assoc
      sep_step -- ef := mem[extArr + ow - 1]
      sep_step with hef0 -- if ef
      · -- `ef ≠ 0`
        rw [hef, ← List.getD_eq_getElem extArr 0 (by wr_omega), ← List.getD_eq_getElem ownerEG 0 (by wr_omega)] at hef0
        have hcond_full : 0 < ownerEG.getD eG 0 ∧ extArr.getD (ownerEG.getD eG 0 - 1) 0 ≠ 0 :=
          ⟨by wr_omega, hef0⟩
        rw [ite_eq_left hcond_full]
        simp only [← List.append_assoc, List.length_append, List.length_singleton,
          List.map_append, List.map_singleton, liftFlatPairs_append]
        sep_step -- seq_assoc
        sep_step -- u := mem[pG + 2 + eG + eG]
        rw [hGu] at hu; subst hu
        sep_step -- seq_assoc
        sep_step -- v := mem[pG + 2 + eG + eG + 1]
        rw [hGv] at hv; subst hv
        sep_step -- seq_assoc
        sep_step -- ou := mem[pOVG + u]
        sep_step -- seq_assoc
        sep_step with hou0 -- if ou
        · -- `ou ≠ 0`
          rw [hou, ← List.getD_eq_getElem ownerVG 0 (by wr_omega)] at hou0
          sep_step with hu' -- u := baseG + u
          subst hu'
          sep_step -- seq_assoc
          sep_step -- ov := mem[pOVG + v]
          sep_step -- seq_assoc
          sep_step with hov0 -- if ov
          · -- `ov ≠ 0`
            rw [hov, ← List.getD_eq_getElem ownerVG 0 (by wr_omega)] at hov0
            rw [ite_eq_right hou0, ite_eq_right hov0]
            sep_step with hv' -- v := baseG + v
            subst hv'
            sep_run
            · rw [list_set_two_at (by wr_omega) hE_len]
              simp only [all, pref, liftFlatPairs, List.map_append, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.length_append, List.append_assoc]
              simp only [show ∀ a b : ℕ, a + b + (a + b) + 2 = a + b + 1 + (a + b + 1) by intro a b; wr_omega]
            · rw [list_set_one_at (by wr_omega) hK_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
            · rw [list_set_one_at (by wr_omega) hO_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
          · -- `ov = 0`
            rw [hov, ← List.getD_eq_getElem ownerVG 0 (by wr_omega)] at hov0
            have hov0' : ownerVG.getD (G.edges.getD eG (0, 0)).2 0 = 0 := by wr_omega
            rw [ite_eq_right hou0, ite_eq_left hov0']
            sep_run
            · rw [list_set_two_at (by wr_omega) hE_len]
              simp only [all, pref, liftFlatPairs, List.map_append, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.length_append, List.append_assoc]
              simp only [show ∀ a b : ℕ, a + b + (a + b) + 2 = a + b + 1 + (a + b + 1) by intro a b; wr_omega]
            · rw [list_set_one_at (by wr_omega) hK_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
            · rw [list_set_one_at (by wr_omega) hO_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
        · -- `ou = 0`
          rw [hou, ← List.getD_eq_getElem ownerVG 0 (by wr_omega)] at hou0
          have hou0' : ownerVG.getD (G.edges.getD eG (0, 0)).1 0 = 0 := by wr_omega
          sep_step -- nop
          sep_step -- seq_assoc
          sep_step -- ov := mem[pOVG + v]
          sep_step -- seq_assoc
          sep_step with hov0 -- if ov
          · -- `ov ≠ 0`
            rw [hov, ← List.getD_eq_getElem ownerVG 0 (by wr_omega)] at hov0
            rw [ite_eq_left hou0', ite_eq_right hov0]
            sep_step with hv' -- v := baseG + v
            subst hv'
            sep_run
            · rw [list_set_two_at (by wr_omega) hE_len]
              simp only [all, pref, liftFlatPairs, List.map_append, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.length_append, List.append_assoc]
              simp only [show ∀ a b : ℕ, a + b + (a + b) + 2 = a + b + 1 + (a + b + 1) by intro a b; wr_omega]
            · rw [list_set_one_at (by wr_omega) hK_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
            · rw [list_set_one_at (by wr_omega) hO_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
          · -- `ov = 0`
            rw [hov, ← List.getD_eq_getElem ownerVG 0 (by wr_omega)] at hov0
            have hov0' : ownerVG.getD (G.edges.getD eG (0, 0)).2 0 = 0 := by wr_omega
            rw [ite_eq_left hou0', ite_eq_left hov0']
            sep_run
            · rw [list_set_two_at (by wr_omega) hE_len]
              simp only [all, pref, liftFlatPairs, List.map_append, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.length_append, List.append_assoc]
              simp only [show ∀ a b : ℕ, a + b + (a + b) + 2 = a + b + 1 + (a + b + 1) by intro a b; wr_omega]
            · rw [list_set_one_at (by wr_omega) hK_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
            · rw [list_set_one_at (by wr_omega) hO_len]
              simp only [all, pref, List.map_append, List.length_append, List.append_assoc]
      · -- `ef = 0`
        rw [hef, ← List.getD_eq_getElem extArr 0 (by wr_omega), ← List.getD_eq_getElem ownerEG 0 (by wr_omega)] at hef0
        have hcond_no : ¬ (0 < ownerEG.getD eG 0 ∧ extArr.getD (ownerEG.getD eG 0 - 1) 0 ≠ 0) :=
          fun h => h.2 (by wr_omega)
        rw [ite_eq_right hcond_no, List.append_nil]
        sep_run
    · -- `ow = 0`
      rw [← List.getD_eq_getElem ownerEG 0 (by wr_omega)] at how0
      have hcond_no : ¬ (0 < ownerEG.getD eG 0 ∧ extArr.getD (ownerEG.getD eG 0 - 1) 0 ≠ 0) :=
        fun h => by wr_omega
      rw [ite_eq_right hcond_no, List.append_nil]
      sep_run
  · sep_run

/-- Emit one cyclic boundary cycle `(L[r], L[(r + 1) % L.length])` for `encList L` at `pL` with
`(kind = 3, orig = 0)`. -/
wram_def lift_emitListRim (pL, outEdges, outKind, outOrig, cnt) {
  len := mem[pL]
  for r in 0 .. len {
    nxt := r + 1
    if nxt == len {
      nxt := 0
    }
    u := mem[pL + 1 + r]
    v := mem[pL + 1 + nxt]
    mem[outEdges + cnt + cnt] := u
    mem[outEdges + cnt + cnt + 1] := v
    mem[outKind + cnt] := 3
    mem[outOrig + cnt] := 0
    cnt := cnt + 1
    nxt := 0
    u := 0
    v := 0
  }
  return cnt
}

def lift_emitListRimSpec (w : ℕ) :
    Spec (List ℕ × List ((ℕ × ℕ) × ℕ × ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (L, init, ysE, ysK, ysO) args =>
    ⨆ (pL : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      ⌜args = [pL, pOutE, pOutK, pOutO, init.length] ∧
        (init.length + L.length) + (init.length + L.length) ≤ ysE.length ∧
        init.length + L.length ≤ ysK.length ∧ init.length + L.length ≤ ysO.length ∧
        pL + (encList L).length < 2 ^ w ∧
        pOutE + ysE.length < 2 ^ w ∧ pOutK + ysK.length < 2 ^ w ∧ pOutO + ysO.length < 2 ^ w ∧
        3 < 2 ^ w⌝ *
      Assn.list pL (encList L) *
      Assn.list pOutE (liftFlatPairs (init.map Prod.fst) ++ ysE.drop (init.length + init.length)) *
      Assn.list pOutK (init.map (fun x => x.2.1) ++ ysK.drop init.length) *
      Assn.list pOutO (init.map (fun x => x.2.2) ++ ysO.drop init.length)
  post := fun (L, init, ysE, ysK, ysO) args ret =>
    ⨆ (pL : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      let added := ((List.range L.length).map fun r => (L.getD r 0, L.getD ((r + 1) % L.length) 0)).map
        fun e => (e, 3, 0)
      let all := init ++ added
      ⌜args = [pL, pOutE, pOutK, pOutO, init.length] ∧ ret = all.length⌝ *
      Assn.list pL (encList L) *
      Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)) *
      Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length) *
      Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)

theorem lift_emitListRim_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitListRim) :
    Meets w prog f ((lift_emitListRimSpec w).withCost fun x _ => 95 * x.1.length + 30) := by
  sep_enter ⟨L, init, ysE, ysK, ysO⟩ with hysE hysK hysO hfitL hfitOutE hfitOutK hfitOutO hw3
  have hlen_enc : (encList L).length = L.length + 1 := by simp [encList]
  sep_step
  simp only [encList, List.getElem_cons_zero] at hlen; subst hlen
  sep_for fun r =>
      let added := ((List.range r).map fun t => (L.getD t 0, L.getD ((t + 1) % L.length) 0)).map
        fun e => (e, 3, 0)
      let all := init ++ added
      ⟨[pL, pOutE, pOutK, pOutO, all.length, L.length, r, 0, 0, 0],
      r ≤ L.length, 85 * (L.length - r) + 10,
      [Assn.list pL (encList L),
       Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)),
       Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length),
       Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)]⟩
  · wr_set added := ((List.range r).map fun t => (L.getD t 0, L.getD ((t + 1) % L.length) 0)).map
      fun e => (e, 3, 0)
    wr_set all := init ++ added
    have hall_len : all.length = init.length + r := by simp [all, added]
    have hE_len : (liftFlatPairs (all.map Prod.fst)).length = all.length + all.length := by
      rw [length_liftFlatPairs, List.length_map]
    have hK_len : (all.map (fun x => x.2.1)).length = all.length := List.length_map _
    have hO_len : (all.map (fun x => x.2.2)).length = all.length := List.length_map _
    have hget_L : ∀ t (ht : t < L.length), (encList L)[t + 1]'(by simp [encList]; wr_omega) = L.getD t 0 := by
      intro t ht; rw [List.getD_eq_getElem _ _ ht]; simp [encList]
    have hsucc_eq : init ++ (((List.range (r + 1)).map fun t => (L.getD t 0, L.getD ((t + 1) % L.length) 0)).map
        fun e => (e, 3, 0)) = all ++ [((L.getD r 0, L.getD ((r + 1) % L.length) 0), 3, 0)] := by
      simp [all, added, List.range_succ, List.map_append, List.append_assoc]
    dsimp only
    rw [hsucc_eq]
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
      liftFlatPairs_append]
    sep_step
    sep_step
    · -- `r + 1 = L.length`
      have hmod0 : (r + 1) % L.length = 0 := by rw [hcond]; exact Nat.mod_self _
      have hget_L0 : (encList L)[1]'(by simp [encList]; wr_omega) = L.getD 0 0 := hget_L 0 (by wr_omega)
      sep_step
      sep_step
      rw [hget_L r hhi] at hu; subst hu
      sep_step
      rw [hget_L0] at hv; subst hv
      sep_run
      · rw [list_set_two_at (by wr_omega) hE_len, hmod0]
        simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
      · rw [list_set_one_at (by wr_omega) hK_len]
      · rw [list_set_one_at (by wr_omega) hO_len]
    · -- `r + 1 < L.length`
      have hmod1 : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt (by wr_omega)
      sep_step
      sep_step
      rw [hget_L r hhi] at hu; subst hu
      sep_step
      rw [hget_L (r + 1) (by wr_omega)] at hv; subst hv
      sep_run
      · rw [list_set_two_at (by wr_omega) hE_len, hmod1]
        simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
      · rw [list_set_one_at (by wr_omega) hK_len]
      · rw [list_set_one_at (by wr_omega) hO_len]
  · sep_run

/-- Emit the three cap auxiliary edge families (`C'`-boundary cycle, `spoke1`, `spoke2`) for
`encList C` at `pC` and fresh cap offset `jn = J.n`, with `(kind = 3, orig = 0)`. -/
wram_def lift_emitCapRings (pC, jn, outEdges, outKind, outOrig, cnt) {
  mC := mem[pC]
  for r in 0 .. mC {
    nxt := r + 1
    if nxt == mC {
      nxt := 0
    }
    mem[outEdges + cnt + cnt] := jn + r
    mem[outEdges + cnt + cnt + 1] := jn + nxt
    mem[outKind + cnt] := 3
    mem[outOrig + cnt] := 0
    cnt := cnt + 1
    nxt := 0
  }
  for r in 0 .. mC {
    mem[outEdges + cnt + cnt] := jn + r
    mem[outEdges + cnt + cnt + 1] := mem[pC + 1 + r]
    mem[outKind + cnt] := 3
    mem[outOrig + cnt] := 0
    cnt := cnt + 1
  }
  for r in 0 .. mC {
    nxt := r + 1
    if nxt == mC {
      nxt := 0
    }
    mem[outEdges + cnt + cnt] := jn + r
    mem[outEdges + cnt + cnt + 1] := mem[pC + 1 + nxt]
    mem[outKind + cnt] := 3
    mem[outOrig + cnt] := 0
    cnt := cnt + 1
    nxt := 0
  }
  return cnt
}

def lift_emitCapRingsSpec (w : ℕ) :
    Spec (List ℕ × ℕ × List ((ℕ × ℕ) × ℕ × ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (C, jn, init, ysE, ysK, ysO) args =>
    ⨆ (pC : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      ⌜args = [pC, jn, pOutE, pOutK, pOutO, init.length] ∧
        (init.length + 3 * C.length) + (init.length + 3 * C.length) ≤ ysE.length ∧
        init.length + 3 * C.length ≤ ysK.length ∧ init.length + 3 * C.length ≤ ysO.length ∧
        jn + C.length < 2 ^ w ∧ pC + (encList C).length < 2 ^ w ∧
        pOutE + ysE.length < 2 ^ w ∧ pOutK + ysK.length < 2 ^ w ∧ pOutO + ysO.length < 2 ^ w ∧
        3 < 2 ^ w⌝ *
      Assn.list pC (encList C) *
      Assn.list pOutE (liftFlatPairs (init.map Prod.fst) ++ ysE.drop (init.length + init.length)) *
      Assn.list pOutK (init.map (fun x => x.2.1) ++ ysK.drop init.length) *
      Assn.list pOutO (init.map (fun x => x.2.2) ++ ysO.drop init.length)
  post := fun (C, jn, init, ysE, ysK, ysO) args ret =>
    ⨆ (pC : ℕ) (pOutE : ℕ) (pOutK : ℕ) (pOutO : ℕ),
      let r1 := (List.range C.length).map fun r => ((jn + r, jn + (r + 1) % C.length), 3, 0)
      let r2 := (List.range C.length).map fun r => ((jn + r, C.getD r 0), 3, 0)
      let r3 := (List.range C.length).map fun r => ((jn + r, C.getD ((r + 1) % C.length) 0), 3, 0)
      let all := init ++ r1 ++ r2 ++ r3
      ⌜args = [pC, jn, pOutE, pOutK, pOutO, init.length] ∧ ret = all.length⌝ *
      Assn.list pC (encList C) *
      Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)) *
      Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length) *
      Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)

set_option maxHeartbeats 400000 in
theorem lift_emitCapRings_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_emitCapRings) :
    Meets w prog f ((lift_emitCapRingsSpec w).withCost fun x _ => 270 * x.1.length + 80) := by
  sep_enter ⟨C, jn, init, ysE, ysK, ysO⟩ with hysE hysK hysO hjnFit hfitC hfitOutE hfitOutK hfitOutO hw3
  have hlen_enc : (encList C).length = C.length + 1 := by simp [encList]
  sep_step
  simp only [encList, List.getElem_cons_zero] at hmC; subst hmC
  have hget_C : ∀ t (ht : t < C.length), (encList C)[t + 1]'(by simp [encList]; wr_omega) = C.getD t 0 := by
    intro t ht; rw [List.getD_eq_getElem _ _ ht]; simp [encList]
  -- Loop 1: C'-boundary cycle
  sep_for fun r =>
      let all := init ++ (List.range r).map fun t => ((jn + t, jn + (t + 1) % C.length), 3, 0)
      ⟨[pC, jn, pOutE, pOutK, pOutO, all.length, C.length, r, 0],
      r ≤ C.length, 75 * (C.length - r) + 175 * C.length + 50,
      [Assn.list pC (encList C),
       Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)),
       Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length),
       Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)]⟩
  · wr_set all := init ++ (List.range r).map fun t => ((jn + t, jn + (t + 1) % C.length), 3, 0)
    have hall_len : all.length = init.length + r := by simp [all]
    have hE_len : (liftFlatPairs (all.map Prod.fst)).length = all.length + all.length := by
      rw [length_liftFlatPairs, List.length_map]
    have hK_len : (all.map (fun x => x.2.1)).length = all.length := List.length_map _
    have hO_len : (all.map (fun x => x.2.2)).length = all.length := List.length_map _
    have hsucc : init ++ (List.range (r + 1)).map (fun t => ((jn + t, jn + (t + 1) % C.length), 3, 0)) =
        all ++ [((jn + r, jn + (r + 1) % C.length), 3, 0)] := by
      simp [all, List.range_succ, List.map_append, List.append_assoc]
    rw [hsucc]
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
      liftFlatPairs_append]
    sep_step
    sep_step
    · have hmod0 : (r + 1) % C.length = 0 := by rw [hcond]; exact Nat.mod_self _
      sep_run
      · rw [list_set_two_at (by wr_omega) hE_len, hmod0]
        simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
      · rw [list_set_one_at (by wr_omega) hK_len]
      · rw [list_set_one_at (by wr_omega) hO_len]
    · have hmod1 : (r + 1) % C.length = r + 1 := Nat.mod_eq_of_lt (by wr_omega)
      sep_run
      · rw [list_set_two_at (by wr_omega) hE_len, hmod1]
        simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
      · rw [list_set_one_at (by wr_omega) hK_len]
      · rw [list_set_one_at (by wr_omega) hO_len]
  · wr_set init1 := init ++ (List.range C.length).map fun t => ((jn + t, jn + (t + 1) % C.length), 3, 0)
    have hi1_len : init1.length = init.length + C.length := by simp [init1]
    -- Loop 2: spoke1
    sep_for fun r =>
        let all := init1 ++ (List.range r).map fun t => ((jn + t, C.getD t 0), 3, 0)
        ⟨[pC, jn, pOutE, pOutK, pOutO, all.length, C.length, r, 0],
        r ≤ C.length, 65 * (C.length - r) + 95 * C.length + 30,
        [Assn.list pC (encList C),
         Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)),
         Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length),
         Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)]⟩
    · wr_set all := init1 ++ (List.range r).map fun t => ((jn + t, C.getD t 0), 3, 0)
      have hall_len : all.length = init.length + C.length + r := by simp [all, hi1_len]
      have hE_len : (liftFlatPairs (all.map Prod.fst)).length = all.length + all.length := by
        rw [length_liftFlatPairs, List.length_map]
      have hK_len : (all.map (fun x => x.2.1)).length = all.length := List.length_map _
      have hO_len : (all.map (fun x => x.2.2)).length = all.length := List.length_map _
      have hsucc : init1 ++ (List.range (r + 1)).map (fun t => ((jn + t, C.getD t 0), 3, 0)) =
          all ++ [((jn + r, C.getD r 0), 3, 0)] := by
        simp [all, List.range_succ, List.map_append, List.append_assoc]
      rw [hsucc]
      simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
        liftFlatPairs_append]
      sep_run
      · rw [hget_C r hhi, list_set_two_at (by wr_omega) hE_len]
        simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
      · rw [list_set_one_at (by wr_omega) hK_len]
      · rw [list_set_one_at (by wr_omega) hO_len]
    · wr_set init2 := init1 ++ (List.range C.length).map fun t => ((jn + t, C.getD t 0), 3, 0)
      have hi2_len : init2.length = init.length + C.length + C.length := by simp [init2, hi1_len]
      -- Loop 3: spoke2
      sep_for fun r =>
          let all := init2 ++ (List.range r).map fun t => ((jn + t, C.getD ((t + 1) % C.length) 0), 3, 0)
          ⟨[pC, jn, pOutE, pOutK, pOutO, all.length, C.length, r, 0],
          r ≤ C.length, 75 * (C.length - r) + 10,
          [Assn.list pC (encList C),
           Assn.list pOutE (liftFlatPairs (all.map Prod.fst) ++ ysE.drop (all.length + all.length)),
           Assn.list pOutK (all.map (fun x => x.2.1) ++ ysK.drop all.length),
           Assn.list pOutO (all.map (fun x => x.2.2) ++ ysO.drop all.length)]⟩
      · wr_set all := init2 ++ (List.range r).map fun t => ((jn + t, C.getD ((t + 1) % C.length) 0), 3, 0)
        have hall_len : all.length = init.length + C.length + C.length + r := by simp [all, hi2_len]
        have hE_len : (liftFlatPairs (all.map Prod.fst)).length = all.length + all.length := by
          rw [length_liftFlatPairs, List.length_map]
        have hK_len : (all.map (fun x => x.2.1)).length = all.length := List.length_map _
        have hO_len : (all.map (fun x => x.2.2)).length = all.length := List.length_map _
        have hsucc : init2 ++ (List.range (r + 1)).map (fun t => ((jn + t, C.getD ((t + 1) % C.length) 0), 3, 0)) =
            all ++ [((jn + r, C.getD ((r + 1) % C.length) 0), 3, 0)] := by
          simp [all, List.range_succ, List.map_append, List.append_assoc]
        rw [hsucc]
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          liftFlatPairs_append]
        sep_step
        sep_step
        · have hmod0 : (r + 1) % C.length = 0 := by rw [hcond]; exact Nat.mod_self _
          have hget_C0 : (encList C)[1]'(by simp [encList]; wr_omega) = C.getD 0 0 := hget_C 0 (by wr_omega)
          sep_run
          · rw [hget_C0, list_set_two_at (by wr_omega) hE_len, hmod0]
            simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
          · rw [list_set_one_at (by wr_omega) hK_len]
          · rw [list_set_one_at (by wr_omega) hO_len]
        · have hmod1 : (r + 1) % C.length = r + 1 := Nat.mod_eq_of_lt (by wr_omega)
          sep_run
          · rw [hget_C (r + 1) (by wr_omega), list_set_two_at (by wr_omega) hE_len, hmod1]
            simp [liftFlatPairs, show all.length + 1 + (all.length + 1) = all.length + all.length + 2 by wr_omega]
          · rw [list_set_one_at (by wr_omega) hK_len]
          · rw [list_set_one_at (by wr_omega) hO_len]
      · sep_run

/-! ## Bridge theorems connecting Phase 1 Word-RAM pure functions to `LiftAlgoMath1` -/

theorem phase1_extArr_eq_extFlag (D : LiftInputData) (hD : D.IsValid) :
    let inHV := markListFun D.cH.verts 1 (List.replicate D.J.n 0)
    let inC := markListFun D.C 1 (List.replicate D.J.n 0)
    let ext0 := List.replicate D.k 1
    let ext1 := markExtByOwnerFun D.cH.edges D.ownerEJ ext0
    let ext2 := markExtByOwnerFun D.cH.verts D.ownerVJ ext1
    let ext3 := markExtByPortsPrefix D.portsList inHV inC ext2 D.portsList.length
    ext3.length = D.k ∧
    ∀ i < D.k, ext3.getD i 0 = if D.extFlag i then 1 else 0 := by
  classical
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hcH_mem : D.cH ∈ D.R_J.cells := by
    unfold LiftInputData.cH
    rw [List.getD_eq_getElem _ _ hD.2.2.2.2.2.2.2.2.1.1]
    exact List.getElem_mem _
  have hcH_v_lt : ∀ v ∈ D.cH.verts, v < D.J.n := (hD.2.2.2.2.2.2.2.1.2.2.2.2.1 D.cH hcH_mem).2.2.1
  have hC_v_lt : ∀ v ∈ D.C, v < D.J.n := fun v hv =>
    hcH_v_lt v ((hD.2.2.2.2.2.2.2.1.2.2.2.2.1 D.cH hcH_mem).2.1 v hv)
  intro inHV inC ext0 ext1 ext2 ext3
  have hlen3 : ext3.length = D.k := by
    dsimp only [ext3, ext2, ext1, ext0]
    rw [markExtByPortsPrefix_length, markExtByOwnerFun_length, markExtByOwnerFun_length,
      List.length_replicate]
  refine ⟨hlen3, fun i hi => ?_⟩
  have hlen2 : ext2.length = D.k := by
    dsimp only [ext2, ext1, ext0]
    rw [markExtByOwnerFun_length, markExtByOwnerFun_length, List.length_replicate]
  have hlen1 : ext1.length = D.k := by
    dsimp only [ext1, ext0]
    rw [markExtByOwnerFun_length, List.length_replicate]
  dsimp only [ext3]
  rw [markExtByPortsPrefix_getD _ _ _ _ _ _ (by wr_omega), hArr.1, ite_eq_left hi, markExtOnePortList_eq]
  have hget2 : ext2.getD i 0 =
      if (∀ e ∈ D.cH.edges, D.ownerEJ.getD e 0 ≠ i + 1) ∧
         (∀ v ∈ D.cH.verts, D.ownerVJ.getD v 0 ≠ i + 1) then 1 else 0 := by
    have h1 : ext2.getD i 0 = if (∀ v ∈ D.cH.verts, D.ownerVJ.getD v 0 ≠ i + 1) then ext1.getD i 0 else 0 :=
      markExtByOwnerFun_getD D.cH.verts D.ownerVJ ext1 i (by wr_omega)
    have h2 : ext1.getD i 0 = if (∀ e ∈ D.cH.edges, D.ownerEJ.getD e 0 ≠ i + 1) then ext0.getD i 0 else 0 :=
      markExtByOwnerFun_getD D.cH.edges D.ownerEJ ext0 i (by simp [ext0]; wr_omega)
    have h0 : ext0.getD i 0 = 1 := by
      dsimp only [ext0]; rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate]
    rw [h1, h2, h0]
    by_cases ha : ∀ e ∈ D.cH.edges, D.ownerEJ.getD e 0 ≠ i + 1 <;>
      by_cases hb : ∀ v ∈ D.cH.verts, D.ownerVJ.getD v 0 ≠ i + 1
    · rw [ite_eq_left hb, ite_eq_left ha, ite_eq_left ⟨ha, hb⟩]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2)]
    · rw [ite_eq_left hb, ite_eq_right ha, ite_eq_right (fun h => ha h.1)]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2)]
  have hports_iff : (∀ p ∈ D.portsList.getD i [], ¬ (inHV.getD p 0 ≠ 0 ∧ inC.getD p 0 = 0)) ↔
      (∀ p ∈ D.portsList.getD i [], ¬ (p ∈ D.cH.verts ∧ p ∉ D.C)) := by
    refine forall₂_congr fun p hp => ?_
    have hp_lt : p < D.J.n := by
      have hp_mem : p ∈ D.ports ⟨i, hi⟩ := by
        rw [← (hArr.2.1 ⟨i, hi⟩).2]; exact List.mem_toFinset.mpr hp
      exact D.A_J.R_lt p (D.A_J.ports_subset _ hp_mem)
    dsimp only [inHV, inC]
    rw [markListFun_getD _ _ _ p (by simp; wr_omega), markListFun_getD _ _ _ p (by simp; wr_omega)]
    have h0 : (List.replicate D.J.n 0).getD p 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate]
    rw [h0]
    by_cases hv : p ∈ D.cH.verts <;> by_cases hc : p ∈ D.C <;> simp [hv, hc]
  rw [hget2]
  unfold LiftInputData.extFlag
  by_cases h1 : ∀ e ∈ D.cH.edges, D.ownerEJ.getD e 0 ≠ i + 1 <;>
    by_cases h2 : ∀ v ∈ D.cH.verts, D.ownerVJ.getD v 0 ≠ i + 1 <;>
    by_cases h3 : ∀ p ∈ D.portsList.getD i [], ¬ (p ∈ D.cH.verts ∧ p ∉ D.C)
  · rw [ite_eq_left (hports_iff.mpr h3), ite_eq_left ⟨h1, h2⟩, decide_eq_true ⟨hi, h1, h2, h3⟩]; rfl
  · rw [ite_eq_right (fun h => h3 (hports_iff.mp h)), decide_eq_false (fun h => h3 h.2.2.2)]; rfl
  · rw [ite_eq_left (hports_iff.mpr h3), ite_eq_right (fun h => h2 h.2), decide_eq_false (fun h => h2 h.2.2.1)]; rfl
  · rw [ite_eq_right (fun h => h3 (hports_iff.mp h)), decide_eq_false (fun h => h3 h.2.2.2)]; rfl
  · rw [ite_eq_left (hports_iff.mpr h3), ite_eq_right (fun h => h1 h.1), decide_eq_false (fun h => h1 h.2.1)]; rfl
  · rw [ite_eq_right (fun h => h3 (hports_iff.mp h)), decide_eq_false (fun h => h3 h.2.2.2)]; rfl
  · rw [ite_eq_left (hports_iff.mpr h3), ite_eq_right (fun h => h1 h.1), decide_eq_false (fun h => h1 h.2.1)]; rfl
  · rw [ite_eq_right (fun h => h3 (hports_iff.mp h)), decide_eq_false (fun h => h3 h.2.2.2)]; rfl

theorem phase1_emit_eq_capEdgesTagged (D : LiftInputData) (hD : D.IsValid) :
    let inHE := markListFun D.cH.edges 1 (List.replicate D.J.m 0)
    let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
    let p1 := emitKeepJPrefix D.J D.ownerEJ D.baseJtoG inHE extArr D.J.m
    let p2 := p1 ++ emitExtGPrefix D.G D.ownerVG D.ownerEG extArr D.baseG D.G.m
    let p3 := p2 ++ (((List.range D.Ω.length).map fun r => (D.Ω.getD r 0, D.Ω.getD ((r + 1) % D.Ω.length) 0)).map
      fun e => (e, 3, 0))
    let p4 := p3 ++ (((List.range D.C.length).map fun r => (D.C.getD r 0, D.C.getD ((r + 1) % D.C.length) 0)).map
      fun e => (e, 3, 0))
    let p5 := p4 ++
      ((List.range D.C.length).map fun r => ((D.J.n + r, D.J.n + (r + 1) % D.C.length), 3, 0)) ++
      ((List.range D.C.length).map fun r => ((D.J.n + r, D.C.getD r 0), 3, 0)) ++
      ((List.range D.C.length).map fun r => ((D.J.n + r, D.C.getD ((r + 1) % D.C.length) 0), 3, 0))
    p5 = D.capEdgesTagged := by
  classical
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hcH_mem : D.cH ∈ D.R_J.cells := by
    unfold LiftInputData.cH
    rw [List.getD_eq_getElem _ _ hD.2.2.2.2.2.2.2.2.1.1]
    exact List.getElem_mem _
  intro inHE extArr p1 p2 p3 p4 p5
  have hext_get : ∀ i, extArr.getD i 0 = if D.extFlag i then 1 else 0 := by
    intro i
    by_cases hi : i < D.k
    · rw [List.getD_eq_getElem _ _ (by simp [extArr]; exact hi)]
      simp [extArr]
    · have hnot : D.extFlag i = false := by
        unfold LiftInputData.extFlag; simp [hi]
      rw [hnot, List.getD_eq_default _ _ (by simp [extArr]; wr_omega)]; rfl
  have hp1 : p1 = D.capKeepJTagged := by
    dsimp only [p1, emitKeepJPrefix, LiftInputData.capKeepJTagged]
    apply List.filterMap_congr
    intro eJ heJ
    rw [List.mem_range] at heJ
    have hin : inHE.getD eJ 0 = 0 ↔ eJ ∉ D.cH.edges := by
      dsimp only [inHE]
      rw [markListFun_getD _ _ _ eJ (by simp; exact heJ),
        List.getD_eq_getElem _ _ (by simp; exact heJ), List.getElem_replicate]
      by_cases h : eJ ∈ D.cH.edges <;> simp [h]
    have hef : extArr.getD (D.ownerEJ.getD eJ 0 - 1) 0 = 0 ↔ D.extFlag (D.ownerEJ.getD eJ 0 - 1) = false := by
      rw [hext_get]; cases D.extFlag (D.ownerEJ.getD eJ 0 - 1) <;> simp
    have hiff : (inHE.getD eJ 0 = 0 ∧ (D.ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (D.ownerEJ.getD eJ 0 - 1) 0 = 0)) ↔
        (eJ ∉ D.cH.edges ∧ (D.ownerEJ.getD eJ 0 = 0 ∨ D.extFlag (D.ownerEJ.getD eJ 0 - 1) = false)) := by
      rw [hin, hef]
    by_cases hc : eJ ∉ D.cH.edges ∧ (D.ownerEJ.getD eJ 0 = 0 ∨ D.extFlag (D.ownerEJ.getD eJ 0 - 1) = false)
    · have hc' : inHE.getD eJ 0 = 0 ∧ (D.ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (D.ownerEJ.getD eJ 0 - 1) 0 = 0) :=
        hiff.mpr hc
      have hdec := decide_eq_true hc
      rw [ite_eq_left hc', ite_eq_left hdec]
    · have hc' : ¬ (inHE.getD eJ 0 = 0 ∧ (D.ownerEJ.getD eJ 0 = 0 ∨ extArr.getD (D.ownerEJ.getD eJ 0 - 1) 0 = 0)) :=
        fun h => hc (hiff.mp h)
      have hdec := decide_eq_false hc
      rw [ite_eq_right hc', hdec]; rfl
  have hp2 : emitExtGPrefix D.G D.ownerVG D.ownerEG extArr D.baseG D.G.m = D.capExtGTagged := by
    dsimp only [emitExtGPrefix, LiftInputData.capExtGTagged]
    apply List.filterMap_congr
    intro eG _
    have hef : extArr.getD (D.ownerEG.getD eG 0 - 1) 0 ≠ 0 ↔ D.extFlag (D.ownerEG.getD eG 0 - 1) = true := by
      rw [hext_get]; cases D.extFlag (D.ownerEG.getD eG 0 - 1) <;> simp
    have hiff : (0 < D.ownerEG.getD eG 0 ∧ extArr.getD (D.ownerEG.getD eG 0 - 1) 0 ≠ 0) ↔
        (0 < D.ownerEG.getD eG 0 ∧ D.extFlag (D.ownerEG.getD eG 0 - 1) = true) := by
      rw [hef]
    by_cases hc : 0 < D.ownerEG.getD eG 0 ∧ D.extFlag (D.ownerEG.getD eG 0 - 1) = true
    · have hc' := hiff.mpr hc
      have hdec := decide_eq_true hc
      rw [ite_eq_left hc', hdec]; rfl
    · have hc' : ¬ (0 < D.ownerEG.getD eG 0 ∧ extArr.getD (D.ownerEG.getD eG 0 - 1) 0 ≠ 0) :=
        fun h => hc (hiff.mp h)
      have hdec := decide_eq_false hc
      rw [ite_eq_right hc', hdec]; rfl
  dsimp only [p5, p4, p3, p2]
  rw [hp1, hp2]
  unfold LiftInputData.capEdgesTagged LiftInputData.capAuxEdges LiftInputData.mC
  simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc]

end MinorDecomp
