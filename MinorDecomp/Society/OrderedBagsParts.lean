module

public import MinorDecomp.Society.OrderedBagsMath
public import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Low-level Word-RAM helper procedures for Lemma 11.1

This file implements and verifies the small, linear-time Word-RAM helper procedures used by the
recursive bisection algorithm of **Lemma 11.1 (Ordered bags under a depth bound)**:

* `ordInitRange`: writes `[0, 1, …, n - 1]` into an array of length `n` in `O(n + 1)` time.
* `ordMarkList`: marks every vertex in a list into a mark array in `O(|xs| + 1)` time.
* `ordLeafWrite`: writes `D₀ ++ P₀` for a leaf bag and returns `|D₀|` in `O(n + 1)` time.
* `ordBuildMarkB`: builds the `0/1` mark array `ordMarkB markA markS n` in `O(n + 1)` time.
* `ordRenumber`: computes `newIdList` and `ordChildOrigV` for a marked subset in `O(n + 1)` time.
* `ordMapList`: maps a list of vertex indices through `newId` in `O(|xs| + 1)` time.
* `ordClassifyEdge`: classifies an edge `(u, v)` as omitted (`0`), left (`1`), or right (`2`) in
  `O(1)` time.
* `ordSplitEdgesCount`, `ordSplitEdgesWrite`: counts and writes the renumbered edge lists of both
  children in `O(m + 1)` time.
* `bagsAssn`, `ordMarkAllRet`, `ordCollectMarked`: memory assertion for the bag lists and postpass
  extracting the deduplicated retained set `D = ⋃_i D_i` in `O(n + ∑_i |D_i| + t + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Pure helpers for marking and leaf partition -/

/-- Set position `v` of a mark array to `1`. -/
def markListStep (ms : List ℕ) (v : ℕ) : List ℕ :=
  ms.set v 1

/-- Mark every vertex in `xs` into `ms`. -/
def markListRun (ms xs : List ℕ) : List ℕ :=
  xs.foldl markListStep ms

lemma length_markListRun (ms xs : List ℕ) : (markListRun ms xs).length = ms.length := by
  induction xs generalizing ms with
  | nil => rfl
  | cons x xs ih =>
    change (markListRun (ms.set x 1) xs).length = ms.length
    rw [ih, List.length_set]

lemma markListRun_take_succ (ms : List ℕ) {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    markListRun ms (xs.take (i + 1)) = (markListRun ms (xs.take i)).set xs[i] 1 := by
  simp only [markListRun, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, markListStep]

lemma markListRun_getD_ne_zero (ms xs : List ℕ) {u : ℕ} (hu : u < ms.length) :
    (markListRun ms xs).getD u 0 ≠ 0 ↔ ms.getD u 0 ≠ 0 ∨ u ∈ xs := by
  induction xs generalizing ms with
  | nil => simp [markListRun]
  | cons x xs ih =>
    change (markListRun (ms.set x 1) xs).getD u 0 ≠ 0 ↔ ms.getD u 0 ≠ 0 ∨ u ∈ x :: xs
    have hlen : (ms.set x 1).length = ms.length := List.length_set
    rw [ih (ms.set x 1) (hlen ▸ hu)]
    simp only [List.mem_cons]
    by_cases hux : u = x
    · subst hux
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hu), List.getElem_set_self]
      simp
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hu),
        List.getElem_set_ne (Ne.symm hux), ← List.getD_eq_getElem ms 0 hu]
      tauto

/-- Retained vertex list of a leaf bag. -/
def leafD (origV markD : List ℕ) (n : ℕ) : List ℕ :=
  (subOrigV n (markPred markD)).map fun u => origV.getD u 0

/-- Private vertex list of a leaf bag. -/
def leafP (origV markD : List ℕ) (n : ℕ) : List ℕ :=
  (subOrigV n (fun u => !markPred markD u)).map fun u => origV.getD u 0

lemma length_leafD_add_leafP (origV markD : List ℕ) (n : ℕ) :
    (leafD origV markD n).length + (leafP origV markD n).length = n := by
  simp only [leafD, leafP, List.length_map, subOrigV]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    cases h : markPred markD k <;> simp [h] <;> wr_omega

/-- Edge class returned by `ordClassifyEdge`: `0` (omitted, wholly in `S`), `1` (left child `A`),
or `2` (right child `B`). -/
def ordEdgeClass (markA markS : List ℕ) (u v : ℕ) : ℕ :=
  if markPred markS u && markPred markS v then 0
  else if markPred markA u && markPred markA v then 1
  else 2

lemma ordEdgeClass_eq_one_iff (markA markS : List ℕ) (u v : ℕ) :
    ordEdgeClass markA markS u v = 1 ↔ ordEdgePredA markA markS (u, v) = true := by
  unfold ordEdgeClass ordEdgePredA
  cases hS : markPred markS u && markPred markS v <;>
  cases hA : markPred markA u && markPred markA v <;> simp

lemma ordEdgeClass_eq_two_iff (markA markS : List ℕ) (u v : ℕ) :
    ordEdgeClass markA markS u v = 2 ↔ ordEdgePredB markA markS (u, v) = true := by
  unfold ordEdgeClass ordEdgePredB
  cases hS : markPred markS u && markPred markS v <;>
  cases hA : markPred markA u && markPred markA v <;> simp

/-! ## `ordInitRange`: write `[0, …, n - 1]` -/

wram_def ordInitRange (dst, n) {
  for i in 0 .. n {
    mem[dst + i] := i
  }
  return 0
}

def ordInitRangeSpec (w : ℕ) : Spec (List ℕ) where
  pre xs args := ⨆ (dst : ℕ),
    ⌜args = [dst, xs.length] ∧ 1 < 2 ^ w⌝ * Assn.list dst xs
  post xs args v := ⨆ (dst : ℕ),
    ⌜args = [dst, xs.length] ∧ v = 0⌝ * Assn.list dst (List.range xs.length)

theorem ordInitRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordInitRange) :
    Meets w p f ((ordInitRangeSpec w).withCost fun xs _ => 25 * xs.length + 25) := by
  sep_enter xs with hw
  sep_for fun i => ⟨[dst, xs.length, i], i ≤ xs.length, 16 * (xs.length - i) + 10,
    [Assn.list dst (List.range i ++ xs.drop i)]⟩
  · sep_run
    rw [List.set_append_right _ _ (by simp), List.length_range, Nat.sub_self,
      List.drop_eq_getElem_cons hhi, List.set_cons_zero, List.range_succ, List.append_assoc,
      List.singleton_append]
  · sep_run

/-! ## `ordMarkList`: mark vertices of a list into a mark array -/

wram_def ordMarkList (arr, k, ms) {
  for i in 0 .. k {
    v := mem[arr + i]
    mem[ms + v] := 1
    v := 0
  }
  return 0
}

def ordMarkListSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ms) args => ⨆ (arr : ℕ) (m : ℕ),
    ⌜args = [arr, xs.length, m] ∧ (∀ x ∈ xs, x < ms.length) ∧ 1 < 2 ^ w⌝ *
      Assn.list arr xs * Assn.list m ms
  post := fun (xs, ms) args v => ⨆ (arr : ℕ) (m : ℕ),
    ⌜args = [arr, xs.length, m] ∧ v = 0⌝ *
      Assn.list arr xs * Assn.list m (markListRun ms xs)

theorem ordMarkList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordMarkList) :
    Meets w p f ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25) := by
  sep_enter ⟨xs, ms⟩ with hxs hw
  sep_for (fun i (v : ℕ) => ⟨[arr, xs.length, m, i, v], i ≤ xs.length,
    26 * (xs.length - i) + 10,
    [Assn.list arr xs, Assn.list m (markListRun ms (xs.take i))]⟩) with v
  · have hlen : (markListRun ms (xs.take i)).length = ms.length := length_markListRun ms _
    have hlt : xs[i] < ms.length := hxs xs[i] (List.getElem_mem hhi)
    sep_run
    exact (markListRun_take_succ ms hhi).symm
  · sep_run

/-! ## `ordLeafWrite`: partition a leaf bag into `D₀ ++ P₀` -/

wram_def ordLeafWrite (ov, md, n, out) {
  c := 0
  for i in 0 .. n {
    if 0 < mem[md + i] {
      mem[out + c] := mem[ov + i]
      c := c + 1
    }
  }
  lenD := c
  for i in 0 .. n {
    if mem[md + i] == 0 {
      mem[out + c] := mem[ov + i]
      c := c + 1
    }
  }
  return lenD
}

def ordLeafWriteSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (origV, markD, buf) args => ⨆ (ov : ℕ) (md : ℕ) (out : ℕ),
    ⌜args = [ov, md, origV.length, out] ∧ markD.length = origV.length ∧
      buf.length = origV.length ∧ 1 < 2 ^ w⌝ *
      Assn.list ov origV * Assn.list md markD * Assn.list out buf
  post := fun (origV, markD, _) args ret => ⨆ (ov : ℕ) (md : ℕ) (out : ℕ),
    ⌜args = [ov, md, origV.length, out] ∧
      ret = (leafD origV markD origV.length).length⌝ *
      Assn.list ov origV * Assn.list md markD *
      Assn.list out (leafD origV markD origV.length ++ leafP origV markD origV.length)

theorem ordLeafWrite_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordLeafWrite) :
    Meets w p f ((ordLeafWriteSpec w).withCost fun x _ => 90 * x.1.length + 60) := by
  sep_enter ⟨origV, markD, buf⟩ with hmd hbuf hw
  have htot := length_leafD_add_leafP origV markD origV.length
  sep_step -- c := 0
  sep_for fun i => ⟨[ov, md, origV.length, out, (leafD origV markD i).length, i, 0],
    i ≤ origV.length, 30 * (origV.length - i) + 45 * origV.length + 30,
    [Assn.list ov origV, Assn.list md markD,
      Assn.list out (leafD origV markD i ++ buf.drop (leafD origV markD i).length)]⟩
  · have hDle : (leafD origV markD i).length ≤ i := by
      simpa [leafD, List.length_map] using subOrigV_length_le i (markPred markD)
    sep_step -- if 0 < mem[md + i]
    · have hpm : markPred markD i = true := by
        rw [markPred_eq_true_iff, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hsucc : leafD origV markD (i + 1) = leafD origV markD i ++ [origV[i]] := by
        simp only [leafD, subOrigV_succ_true i hpm, List.map_append, List.map_singleton,
          List.getD_eq_getElem _ _ hhi]
      sep_run
      rw [List.set_append_right _ _ le_rfl, Nat.sub_self,
        List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero, hsucc,
        List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    · have hpm : markPred markD i = false := by
        simp only [markPred, decide_eq_false_iff_not, not_not]
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hsucc : leafD origV markD (i + 1) = leafD origV markD i := by
        simp only [leafD, subOrigV_succ_false i hpm]
      sep_run
  · sep_step -- lenD := c
    sep_for fun i => ⟨[ov, md, origV.length, out,
        (leafD origV markD origV.length).length + (leafP origV markD i).length,
        i, (leafD origV markD origV.length).length],
      i ≤ origV.length, 30 * (origV.length - i) + 15,
      [Assn.list ov origV, Assn.list md markD,
        Assn.list out ((leafD origV markD origV.length ++ leafP origV markD i) ++
          buf.drop ((leafD origV markD origV.length).length + (leafP origV markD i).length))]⟩
    · have hPle : (leafP origV markD i).length ≤ (leafP origV markD origV.length).length := by
        simp only [leafP, List.length_map, subOrigV]
        have htake : List.range i = (List.range origV.length).take i := by
          rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hhi)]
        rw [htake]
        exact List.Sublist.length_le ((List.take_sublist i _).filter _)
      have hPlt : (leafD origV markD origV.length).length + (leafP origV markD i).length ≤ origV.length := by
        wr_omega
      sep_step -- if mem[md + i] == 0
      · have hpm : (!markPred markD i) = true := by
          simp only [Bool.not_eq_true', markPred, decide_eq_false_iff_not, not_not]
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond
        have hsucc : leafP origV markD (i + 1) = leafP origV markD i ++ [origV[i]] := by
          simp only [leafP, subOrigV_succ_true (P := fun u => !markPred markD u) i hpm,
            List.map_append, List.map_singleton, List.getD_eq_getElem _ _ hhi]
        have hPlt_strict : (leafP origV markD i).length < (leafP origV markD origV.length).length := by
          have hle1 : (leafP origV markD (i + 1)).length ≤ (leafP origV markD origV.length).length := by
            simp only [leafP, List.length_map, subOrigV]
            have htake : List.range (i + 1) = (List.range origV.length).take (i + 1) := by
              rw [List.take_range, Nat.min_eq_left (by wr_omega)]
            rw [htake]
            exact List.Sublist.length_le ((List.take_sublist (i + 1) _).filter _)
          rw [hsucc, List.length_append, List.length_singleton] at hle1
          wr_omega
        sep_run
        · rw [List.set_append_right _ _ (by simp), List.length_append, Nat.sub_self,
            List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero, hsucc]
          simp [List.append_assoc, Nat.add_assoc]
        · rw [hsucc, List.length_append, List.length_singleton]; wr_omega
      · have hpm : (!markPred markD i) = false := by
          simp only [Bool.not_eq_false', markPred, decide_eq_true_eq]
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond
        have hsucc : leafP origV markD (i + 1) = leafP origV markD i := by
          simp only [leafP, subOrigV_succ_false (P := fun u => !markPred markD u) i hpm]
        sep_run
    · rw [htot, List.drop_of_length_le (by wr_omega), List.append_nil]
      sep_run
    · simp [leafP, subOrigV]

/-! ## `ordBuildMarkB`: compute `ordMarkB markA markS n` -/

wram_def ordBuildMarkB (mA, mS, mB, n) {
  for i in 0 .. n {
    if mem[mA + i] == 0 {
      mem[mB + i] := 1
    } else {
      if 0 < mem[mS + i] {
        mem[mB + i] := 1
      } else {
        mem[mB + i] := 0
      }
    }
  }
  return 0
}

def ordBuildMarkBSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (markA, markS, buf) args => ⨆ (mA : ℕ) (mS : ℕ) (mB : ℕ),
    ⌜args = [mA, mS, mB, markA.length] ∧ markS.length = markA.length ∧
      buf.length = markA.length ∧ 1 < 2 ^ w⌝ *
      Assn.list mA markA * Assn.list mS markS * Assn.list mB buf
  post := fun (markA, markS, _) args v => ⨆ (mA : ℕ) (mS : ℕ) (mB : ℕ),
    ⌜args = [mA, mS, mB, markA.length] ∧ v = 0⌝ *
      Assn.list mA markA * Assn.list mS markS * Assn.list mB (ordMarkB markA markS markA.length)

theorem ordBuildMarkB_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordBuildMarkB) :
    Meets w p f ((ordBuildMarkBSpec w).withCost fun x _ => 55 * x.1.length + 30) := by
  sep_enter ⟨markA, markS, buf⟩ with hmS hbuf hw
  have hlenB : (ordMarkB markA markS markA.length).length = markA.length := length_ordMarkB ..
  sep_for fun i => ⟨[mA, mS, mB, markA.length, i], i ≤ markA.length,
    40 * (markA.length - i) + 10,
    [Assn.list mA markA, Assn.list mS markS,
      Assn.list mB ((ordMarkB markA markS markA.length).take i ++ buf.drop i)]⟩
  · sep_run
    · have hval : (ordMarkB markA markS markA.length)[i]'(by wr_omega) = 1 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), ordMarkB_getD markA markS hhi,
          List.getD_eq_getElem _ _ hhi, hcond]
        simp
      exact set_take_append_drop (by wr_omega) (by wr_omega) hval
    · have hval : (ordMarkB markA markS markA.length)[i]'(by wr_omega) = 1 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), ordMarkB_getD markA markS hhi,
          List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ (by wr_omega)]
        split_ifs <;> wr_omega
      exact set_take_append_drop (by wr_omega) (by wr_omega) hval
    · have hval : (ordMarkB markA markS markA.length)[i]'(by wr_omega) = 0 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), ordMarkB_getD markA markS hhi,
          List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ (by wr_omega)]
        split_ifs <;> wr_omega
      exact set_take_append_drop (by wr_omega) (by wr_omega) hval
  · sep_run
    exact take_append_drop_eq (by wr_omega) (by wr_omega)

/-! ## `ordRenumber`: build `newIdList` and `ordChildOrigV` -/

wram_def ordRenumber (ov, mk, n, nid, cov) {
  c := 0
  for i in 0 .. n {
    if 0 < mem[mk + i] {
      mem[nid + i] := c
      mem[cov + c] := mem[ov + i]
      c := c + 1
    }
  }
  return c
}

def ordRenumberSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (origV, mark) args => ⨆ (ov : ℕ) (mk : ℕ) (nid : ℕ) (cov : ℕ),
    ⌜args = [ov, mk, origV.length, nid, cov] ∧ mark.length = origV.length ∧ 1 < 2 ^ w⌝ *
      Assn.list ov origV * Assn.list mk mark *
      Assn.list nid (List.replicate origV.length 0) *
      Assn.list cov (List.replicate origV.length 0)
  post := fun (origV, mark) args ret => ⨆ (ov : ℕ) (mk : ℕ) (nid : ℕ) (cov : ℕ),
    ⌜args = [ov, mk, origV.length, nid, cov] ∧
      ret = (subOrigV origV.length (markPred mark)).length⌝ *
      Assn.list ov origV * Assn.list mk mark *
      Assn.list nid (newIdList origV.length (markPred mark) origV.length) *
      Assn.list cov (ordChildOrigV origV mark origV.length) *
      Assn.block (cov + (subOrigV origV.length (markPred mark)).length)
        (origV.length - (subOrigV origV.length (markPred mark)).length)

theorem ordRenumber_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordRenumber) :
    Meets w p f ((ordRenumberSpec w).withCost fun x _ => 60 * x.1.length + 35) := by
  sep_enter ⟨origV, mark⟩ with hmk hw
  sep_step -- c := 0
  sep_for fun i => ⟨[ov, mk, origV.length, nid, cov, (subOrigV i (markPred mark)).length, i],
    i ≤ origV.length, 45 * (origV.length - i) + 15,
    [Assn.list ov origV, Assn.list mk mark,
      Assn.list nid (newIdList origV.length (markPred mark) i),
      Assn.list cov (padList origV.length (ordChildOrigV origV mark i))]⟩
  · have hle : (subOrigV i (markPred mark)).length ≤ i := subOrigV_length_le i _
    have hclen : (ordChildOrigV origV mark i).length = (subOrigV i (markPred mark)).length :=
      ordChildOrigV_length ..
    have hplen : (padList origV.length (ordChildOrigV origV mark i)).length = origV.length :=
      length_padList (by wr_omega)
    have hnlen : (newIdList origV.length (markPred mark) i).length = origV.length :=
      length_newIdList ..
    sep_step -- if 0 < mem[mk + i]
    · have hpm : markPred mark i = true := by
        rw [markPred_eq_true_iff, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hsucc : subOrigV (i + 1) (markPred mark) = subOrigV i (markPred mark) ++ [i] :=
        subOrigV_succ_true i hpm
      have hsubNew : (subOrigV i (markPred mark)).length = subNewId (markPred mark) i := rfl
      have hcov_succ : ordChildOrigV origV mark (i + 1) =
          ordChildOrigV origV mark i ++ [origV[i]] := by
        simp only [ordChildOrigV, hsucc, List.map_append, List.map_singleton,
          List.getD_eq_getElem _ _ hhi]
      sep_run
      · rw [hsubNew, newIdList_succ_true hpm]
      · rw [← hclen, padList_set_append (by wr_omega), ← hcov_succ]
    · have hpm : markPred mark i = false := by
        simp only [markPred, decide_eq_false_iff_not, not_not]
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hsucc : subOrigV (i + 1) (markPred mark) = subOrigV i (markPred mark) :=
        subOrigV_succ_false i hpm
      have hcov_succ : ordChildOrigV origV mark (i + 1) = ordChildOrigV origV mark i := by
        simp only [ordChildOrigV, hsucc]
      sep_run
      rw [newIdList_succ_false hpm]
  · sep_apply list_padList_le cov origV.length (xs := ordChildOrigV origV mark origV.length)
      (by rw [ordChildOrigV_length]; exact subOrigV_length_le _ _)
    rw [ordChildOrigV_length]
    sep_run
  · exact (newIdList_zero origV.length (markPred mark)).symm

/-! ## `ordMapList`: renumber a vertex list through `newId` -/

wram_def ordMapList (src, len, nid, dst) {
  for i in 0 .. len {
    mem[dst + i] := mem[nid + mem[src + i]]
  }
  return 0
}

def ordMapListSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs, nid, buf) args => ⨆ (src : ℕ) (nA : ℕ) (dst : ℕ),
    ⌜args = [src, xs.length, nA, dst] ∧ buf.length = xs.length ∧
      (∀ u ∈ xs, u < nid.length) ∧ 1 < 2 ^ w⌝ *
      Assn.list src xs * Assn.list nA nid * Assn.list dst buf
  post := fun (xs, nid, _) args v => ⨆ (src : ℕ) (nA : ℕ) (dst : ℕ),
    ⌜args = [src, xs.length, nA, dst] ∧ v = 0⌝ *
      Assn.list src xs * Assn.list nA nid * Assn.list dst (xs.map fun u => nid.getD u 0)

theorem ordMapList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordMapList) :
    Meets w p f ((ordMapListSpec w).withCost fun x _ => 40 * x.1.length + 25) := by
  sep_enter ⟨xs, nid, buf⟩ with hbuf hxs hw
  sep_for fun i => ⟨[src, xs.length, nA, dst, i], i ≤ xs.length,
    30 * (xs.length - i) + 10,
    [Assn.list src xs, Assn.list nA nid,
      Assn.list dst ((xs.map fun u => nid.getD u 0).take i ++ buf.drop i)]⟩
  · have hlt : xs[i] < nid.length := hxs xs[i] (List.getElem_mem hhi)
    sep_run
    have hval : (xs.map fun u => nid.getD u 0)[i]'(by simp [hhi]) = nid[xs[i]] := by
      simp only [List.getElem_map, List.getD_eq_getElem _ _ hlt]
    exact set_take_append_drop (by simp [hhi]) (by simp [hbuf]) hval
  · sep_run
    exact take_append_drop_eq (by simp) (by wr_omega)

/-! ## `ordClassifyEdge`, `ordSplitEdgesCount`, and `ordSplitEdgesWrite` -/

wram_def ordClassifyEdge (mA, mS, u, v) {
  if 0 < mem[mS + u] {
    if 0 < mem[mS + v] {
      return 0
    }
  }
  if 0 < mem[mA + u] {
    if 0 < mem[mA + v] {
      return 1
    }
  }
  return 2
}

def ordClassifyEdgeSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (markA, markS, u, v) args => ⨆ (mA : ℕ) (mS : ℕ),
    ⌜args = [mA, mS, u, v] ∧ u < markA.length ∧ v < markA.length ∧
      markS.length = markA.length ∧ 2 < 2 ^ w⌝ *
      Assn.list mA markA * Assn.list mS markS
  post := fun (markA, markS, u, v) args ret => ⨆ (mA : ℕ) (mS : ℕ),
    ⌜args = [mA, mS, u, v] ∧ ret = ordEdgeClass markA markS u v⌝ *
      Assn.list mA markA * Assn.list mS markS

theorem ordClassifyEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordClassifyEdge) :
    Meets w p f ((ordClassifyEdgeSpec w).withCost fun _ _ => 45) := by
  sep_enter ⟨markA, markS, u, v⟩ with hu hv hmS hw
  sep_run
  all_goals
    unfold ordEdgeClass markPred
    rw [List.getD_eq_getElem markS 0 (by wr_omega), List.getD_eq_getElem markS 0 (by wr_omega),
      List.getD_eq_getElem markA 0 hu, List.getD_eq_getElem markA 0 hv]
    split_ifs with h1 h2 <;> simp_all <;> wr_omega

wram_def ordSplitEdgesCount (clsP : ℕ) (g, mA, mS, outCnt) {
  m := mem[g + 1]
  e := g + 1 + 1
  cA := 0
  cB := 0
  for j in 0 .. m {
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    cls := clsP(mA, mS, u, v)
    if cls == 1 {
      cA := cA + 1
    }
    if cls == 2 {
      cB := cB + 1
    }
    u := 0
    v := 0
    cls := 0
  }
  mem[outCnt] := cA
  mem[outCnt + 1] := cB
  return 0
}

def ordSplitEdgesCountSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (H, markA, markS) args => ⨆ (g : ℕ) (mA : ℕ) (mS : ℕ) (outCnt : ℕ) (x0 : ℕ) (x1 : ℕ),
    ⌜args = [g, mA, mS, outCnt] ∧ H.IsValid ∧
      markA.length = H.n ∧ markS.length = H.n ∧
      g + 1 + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g H.encode * Assn.list mA markA * Assn.list mS markS *
      (outCnt ↦ x0) * (outCnt + 1 ↦ x1)
  post := fun (H, markA, markS) args v => ⨆ (g : ℕ) (mA : ℕ) (mS : ℕ) (outCnt : ℕ),
    ⌜args = [g, mA, mS, outCnt] ∧ v = 0⌝ *
      Assn.list g H.encode * Assn.list mA markA * Assn.list mS markS *
      (outCnt ↦ (ordChildGraphA H markA markS).m) *
      (outCnt + 1 ↦ (ordChildGraphB H markA markS).m)

theorem ordSplitEdgesCount_meets {w : ℕ} {p : Program} {f clsP : ℕ}
    (hp : p.procs[f]? = some (ordSplitEdgesCount clsP))
    (hcls : Meets w p clsP ((ordClassifyEdgeSpec w).withCost fun _ _ => 45)) :
    Meets w p f ((ordSplitEdgesCountSpec w).withCost fun x _ => 110 * x.1.m + 80) := by
  sep_enter ⟨H, markA, markS⟩ with hH hmA hmS hgfit hw
  sep_apply list_encode_eq g H
  have heclen : (edgeCells H.edges).length = H.m + H.m := length_edgeCells H.edges
  sep_step -- m := mem[g + 1]
  sep_step -- e := g + 1 + 1
  sep_step -- cA := 0
  sep_step -- cB := 0
  sep_for (fun j (tmp : ℕ × ℕ × ℕ) =>
    ⟨[g, mA, mS, outCnt, H.m, e,
      (subOrigEPrefix H (ordEdgePredA markA markS) j).length,
      (subOrigEPrefix H (ordEdgePredB markA markS) j).length,
      j, tmp.1, tmp.2.1, tmp.2.2],
    j ≤ H.m, 95 * (H.m - j) + 35,
    [g ↦ H.n, g + 1 ↦ H.m, Assn.list e (edgeCells H.edges),
      Assn.list mA markA, Assn.list mS markS, outCnt ↦ x0, outCnt + 1 ↦ x1]⟩)
    with ⟨tu, tv, tcls⟩
  · have hmem : H.edges.getD j (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have ⟨hu_lt, hv_lt⟩ := hH _ hmem
    have hcell1 : (edgeCells H.edges)[j + j]'(by wr_omega) = (H.edges.getD j (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hcell2 : (edgeCells H.edges)[j + j + 1]'(by wr_omega) = (H.edges.getD j (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    have hleA : (subOrigEPrefix H (ordEdgePredA markA markS) j).length ≤ j :=
      subOrigEPrefix_length_le ..
    have hleB : (subOrigEPrefix H (ordEdgePredB markA markS) j).length ≤ j :=
      subOrigEPrefix_length_le ..
    sep_step -- u
    rw [hcell1] at hu; subst hu
    sep_step -- v
    rw [hcell2] at hv; subst hv
    sep_step -- cls
    have hc1 := ordEdgeClass_eq_one_iff markA markS (H.edges.getD j (0, 0)).1 (H.edges.getD j (0, 0)).2
    have hc2 := ordEdgeClass_eq_two_iff markA markS (H.edges.getD j (0, 0)).1 (H.edges.getD j (0, 0)).2
    sep_run
    all_goals
      first
      | (have hA : ordEdgePredA markA markS (H.edges.getD j (0, 0)) = true := hc1.mp (by wr_omega);
         rw [subOrigEPrefix_succ_true _ _ _ hA, List.length_append, List.length_singleton]; wr_omega)
      | (have hA : ordEdgePredA markA markS (H.edges.getD j (0, 0)) = false :=
          Bool.eq_false_iff.mpr fun h => by have := hc1.mpr h; wr_omega;
         rw [subOrigEPrefix_succ_false _ _ _ hA])
      | (have hB : ordEdgePredB markA markS (H.edges.getD j (0, 0)) = true := hc2.mp (by wr_omega);
         rw [subOrigEPrefix_succ_true _ _ _ hB, List.length_append, List.length_singleton]; wr_omega)
      | (have hB : ordEdgePredB markA markS (H.edges.getD j (0, 0)) = false :=
          Bool.eq_false_iff.mpr fun h => by have := hc2.mpr h; wr_omega;
         rw [subOrigEPrefix_succ_false _ _ _ hB])
  · sep_run
    have hmA_eq : (subOrigEPrefix H (ordEdgePredA markA markS) H.m).length =
        (ordChildGraphA H markA markS).m := by
      simp [ordChildGraphA, subGraph_m, subOrigE, subOrigEPrefix]
    have hmB_eq : (subOrigEPrefix H (ordEdgePredB markA markS) H.m).length =
        (ordChildGraphB H markA markS).m := by
      simp [ordChildGraphB, subGraph_m, subOrigE, subOrigEPrefix]
    rw [he, list_encode_eq g H, hmA_eq, hmB_eq]
    sep_entail

wram_def ordSplitEdgesWrite (clsP : ℕ) (g, mA, mS, nidA, nidB, gA, gB, nA, nB) {
  m := mem[g + 1]
  e := g + 1 + 1
  eA := gA + 1 + 1
  eB := gB + 1 + 1
  cA := 0
  cB := 0
  for j in 0 .. m {
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    cls := clsP(mA, mS, u, v)
    if cls == 1 {
      mem[eA + cA + cA] := mem[nidA + u]
      mem[eA + cA + cA + 1] := mem[nidA + v]
      cA := cA + 1
    }
    if cls == 2 {
      mem[eB + cB + cB] := mem[nidB + u]
      mem[eB + cB + cB + 1] := mem[nidB + v]
      cB := cB + 1
    }
    u := 0
    v := 0
    cls := 0
  }
  mem[gA] := nA
  mem[gA + 1] := cA
  mem[gB] := nB
  mem[gB + 1] := cB
  return 0
}

def ordSplitEdgesWriteSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (H, markA, markS) args =>
    let HA := ordChildGraphA H markA markS
    let HB := ordChildGraphB H markA markS
    let mB := ordMarkB markA markS H.n
    ⨆ (g : ℕ) (mA : ℕ) (mS : ℕ) (nidA : ℕ) (nidB : ℕ) (gA : ℕ) (gB : ℕ),
      ⌜args = [g, mA, mS, nidA, nidB, gA, gB, HA.n, HB.n] ∧
        H.IsValid ∧ markA.length = H.n ∧ markS.length = H.n ∧
        (∀ e ∈ H.edges, ordEdgePredB markA markS e = true →
          markPred mB e.1 = true ∧ markPred mB e.2 = true) ∧
        g + 1 + 1 < 2 ^ w ∧ gA + 1 + 1 < 2 ^ w ∧ gB + 1 + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g H.encode * Assn.list mA markA * Assn.list mS markS *
      Assn.list nidA (newIdList H.n (markPred markA) H.n) *
      Assn.list nidB (newIdList H.n (markPred mB) H.n) *
      Assn.list gA (List.replicate (1 + 1 + (HA.m + HA.m)) 0) *
      Assn.list gB (List.replicate (1 + 1 + (HB.m + HB.m)) 0)
  post := fun (H, markA, markS) args v =>
    let HA := ordChildGraphA H markA markS
    let HB := ordChildGraphB H markA markS
    let mB := ordMarkB markA markS H.n
    ⨆ (g : ℕ) (mA : ℕ) (mS : ℕ) (nidA : ℕ) (nidB : ℕ) (gA : ℕ) (gB : ℕ),
      ⌜args = [g, mA, mS, nidA, nidB, gA, gB, HA.n, HB.n] ∧ v = 0⌝ *
      Assn.list g H.encode * Assn.list mA markA * Assn.list mS markS *
      Assn.list nidA (newIdList H.n (markPred markA) H.n) *
      Assn.list nidB (newIdList H.n (markPred mB) H.n) *
      Assn.list gA HA.encode * Assn.list gB HB.encode

private lemma split_graph_buf (g m : ℕ) :
    Assn.list g (List.replicate (1 + 1 + (m + m)) 0) =
      (g ↦ 0) * (g + 1 ↦ 0) * Assn.list (g + 1 + 1) (padList (m + m) (edgeCells [])) := by
  rw [show 1 + 1 + (m + m) = (1 + 1) + (m + m) by wr_omega, List.replicate_add, Assn.list_append]
  simp only [List.replicate_succ, List.replicate_zero,
    Assn.list_cons, Assn.list_nil, mul_one, padList_nil, edgeCells, List.flatMap_nil]
  ac_rfl

private lemma padList_edgeCells_full (es : List (ℕ × ℕ)) :
    padList (es.length + es.length) (edgeCells es) = edgeCells es := by
  simp [padList, length_edgeCells]

theorem ordSplitEdgesWrite_meets {w : ℕ} {p : Program} {f clsP : ℕ}
    (hp : p.procs[f]? = some (ordSplitEdgesWrite clsP))
    (hcls : Meets w p clsP ((ordClassifyEdgeSpec w).withCost fun _ _ => 45)) :
    Meets w p f ((ordSplitEdgesWriteSpec w).withCost fun x _ => 150 * x.1.m + 100) := by
  sep_enter ⟨H, markA, markS⟩ with hH hmA hmS hQB_mB hgfit hgAfit hgBfit hw
  wr_set HA := ordChildGraphA H markA markS
  wr_set HB := ordChildGraphB H markA markS
  wr_set mB := ordMarkB markA markS H.n
  sep_apply list_encode_eq g H
  sep_apply split_graph_buf gA HA.m
  sep_apply split_graph_buf gB HB.m
  have heclen : (edgeCells H.edges).length = H.m + H.m := length_edgeCells H.edges
  have hnidA_len : (newIdList H.n (markPred markA) H.n).length = H.n := length_newIdList ..
  have hnidB_len : (newIdList H.n (markPred mB) H.n).length = H.n := length_newIdList ..
  sep_step -- m
  sep_step -- e
  sep_step -- eA
  sep_step -- eB
  sep_step -- cA
  sep_step -- cB
  sep_for (fun j (tmp : ℕ × ℕ × ℕ) =>
    ⟨[g, mA, mS, nidA, nidB, gA, gB, HA.n, HB.n, H.m, e, eA, eB,
      (subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j).length,
      (subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j).length,
      j, tmp.1, tmp.2.1, tmp.2.2],
    j ≤ H.m, 135 * (H.m - j) + 50,
    [g ↦ H.n, g + 1 ↦ H.m, Assn.list e (edgeCells H.edges),
      Assn.list mA markA, Assn.list mS markS,
      Assn.list nidA (newIdList H.n (markPred markA) H.n),
      Assn.list nidB (newIdList H.n (markPred mB) H.n),
      gA ↦ 0, gA + 1 ↦ 0, gB ↦ 0, gB + 1 ↦ 0,
      Assn.list eA (padList (HA.m + HA.m) (edgeCells (subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j))),
      Assn.list eB (padList (HB.m + HB.m) (edgeCells (subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j)))]⟩)
    with ⟨tu, tv, tcls⟩
  · have hmem : H.edges.getD j (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have ⟨hu_lt, hv_lt⟩ := hH _ hmem
    have hcell1 : (edgeCells H.edges)[j + j]'(by wr_omega) = (H.edges.getD j (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hcell2 : (edgeCells H.edges)[j + j + 1]'(by wr_omega) = (H.edges.getD j (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    have hsubA : (subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j).length ≤ HA.m := by
      rw [subEdgesPrefix_length]
      have htake : List.range j = (List.range H.m).take j := by
        rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hhi)]
      simp only [HA, ordChildGraphA, subGraph_m, subOrigE, subOrigEPrefix, htake]
      exact List.Sublist.length_le ((List.take_sublist j _).filter _)
    have hsubB : (subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j).length ≤ HB.m := by
      rw [subEdgesPrefix_length]
      have htake : List.range j = (List.range H.m).take j := by
        rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hhi)]
      simp only [HB, ordChildGraphB, subGraph_m, subOrigE, subOrigEPrefix, htake]
      exact List.Sublist.length_le ((List.take_sublist j _).filter _)
    have hplA : (padList (HA.m + HA.m) (edgeCells (subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j))).length = HA.m + HA.m :=
      length_padList (by rw [length_edgeCells]; wr_omega)
    have hplB : (padList (HB.m + HB.m) (edgeCells (subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j))).length = HB.m + HB.m :=
      length_padList (by rw [length_edgeCells]; wr_omega)
    sep_step -- u
    rw [hcell1] at hu; subst hu
    sep_step -- v
    rw [hcell2] at hv; subst hv
    sep_step -- cls
    have hc1 := ordEdgeClass_eq_one_iff markA markS (H.edges.getD j (0, 0)).1 (H.edges.getD j (0, 0)).2
    have hc2 := ordEdgeClass_eq_two_iff markA markS (H.edges.getD j (0, 0)).1 (H.edges.getD j (0, 0)).2
    sep_step -- if cls == 1
    · have hQA : ordEdgePredA markA markS (H.edges.getD j (0, 0)) = true := hc1.mp (by wr_omega)
      have hQB : ordEdgePredB markA markS (H.edges.getD j (0, 0)) = false :=
        Bool.eq_false_iff.mpr fun h => by have := hc2.mpr h; wr_omega
      have hA_strict : (subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j).length < HA.m := by
        have hle1 : (subOrigEPrefix H (ordEdgePredA markA markS) (j + 1)).length ≤ HA.m := by
          have htake : List.range (j + 1) = (List.range H.m).take (j + 1) := by
            rw [List.take_range, Nat.min_eq_left (by wr_omega)]
          simp only [HA, ordChildGraphA, subGraph_m, subOrigE, subOrigEPrefix, htake]
          exact List.Sublist.length_le ((List.take_sublist (j + 1) _).filter _)
        rw [subEdgesPrefix_length]
        rw [subOrigEPrefix_succ_true _ _ _ hQA, List.length_append, List.length_singleton] at hle1
        wr_omega
      have ⟨hp1, hp2⟩ : markPred markA (H.edges.getD j (0, 0)).1 = true ∧
          markPred markA (H.edges.getD j (0, 0)).2 = true := by
        simp only [ordEdgePredA, Bool.and_eq_true] at hQA; exact hQA.1
      have hsuccA : subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) (j + 1) =
          subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j ++
            [(subNewId (markPred markA) (H.edges.getD j (0, 0)).1,
              subNewId (markPred markA) (H.edges.getD j (0, 0)).2)] := by
        simp only [subEdgesPrefix, subOrigEPrefix_succ_true _ _ _ hQA, List.map_append, List.map_singleton]
      have hsuccB : subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) (j + 1) =
          subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j := by
        simp only [subEdgesPrefix, subOrigEPrefix_succ_false _ _ _ hQB]
      sep_run
      rw [newIdList_getElem hu_lt hp1, newIdList_getElem hv_lt hp2,
        padList_set_two hA_strict, ← hsuccA]
    · sep_step -- skip
      sep_step -- if cls == 2
      · have hQA : ordEdgePredA markA markS (H.edges.getD j (0, 0)) = false :=
          Bool.eq_false_iff.mpr fun h => by have := hc1.mpr h; wr_omega
        have hQB : ordEdgePredB markA markS (H.edges.getD j (0, 0)) = true := hc2.mp (by wr_omega)
        have hB_strict : (subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j).length < HB.m := by
          have hle1 : (subOrigEPrefix H (ordEdgePredB markA markS) (j + 1)).length ≤ HB.m := by
            have htake : List.range (j + 1) = (List.range H.m).take (j + 1) := by
              rw [List.take_range, Nat.min_eq_left (by wr_omega)]
            simp only [HB, ordChildGraphB, subGraph_m, subOrigE, subOrigEPrefix, htake]
            exact List.Sublist.length_le ((List.take_sublist (j + 1) _).filter _)
          rw [subEdgesPrefix_length]
          rw [subOrigEPrefix_succ_true _ _ _ hQB, List.length_append, List.length_singleton] at hle1
          wr_omega
        have ⟨hp1, hp2⟩ := hQB_mB _ hmem hQB
        have hsuccA : subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) (j + 1) =
            subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j := by
          simp only [subEdgesPrefix, subOrigEPrefix_succ_false _ _ _ hQA]
        have hsuccB : subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) (j + 1) =
            subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j ++
              [(subNewId (markPred mB) (H.edges.getD j (0, 0)).1,
                subNewId (markPred mB) (H.edges.getD j (0, 0)).2)] := by
          simp only [subEdgesPrefix, subOrigEPrefix_succ_true _ _ _ hQB, List.map_append, List.map_singleton]
        sep_run
        rw [newIdList_getElem hu_lt hp1, newIdList_getElem hv_lt hp2,
          padList_set_two hB_strict, ← hsuccB]
      · have hQA : ordEdgePredA markA markS (H.edges.getD j (0, 0)) = false :=
          Bool.eq_false_iff.mpr fun h => by have := hc1.mpr h; wr_omega
        have hQB : ordEdgePredB markA markS (H.edges.getD j (0, 0)) = false :=
          Bool.eq_false_iff.mpr fun h => by have := hc2.mpr h; wr_omega
        have hsuccA : subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) (j + 1) =
            subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) j := by
          simp only [subEdgesPrefix, subOrigEPrefix_succ_false _ _ _ hQA]
        have hsuccB : subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) (j + 1) =
            subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) j := by
          simp only [subEdgesPrefix, subOrigEPrefix_succ_false _ _ _ hQB]
        sep_run
  · sep_run
    rw [he, heA, heB, list_encode_eq g H, list_encode_eq gA HA, list_encode_eq gB HB]
    have hA_eq : subEdgesPrefix H (markPred markA) (ordEdgePredA markA markS) H.m = HA.edges := rfl
    have hB_eq : subEdgesPrefix H (markPred mB) (ordEdgePredB markA markS) H.m = HB.edges := rfl
    rw [hA_eq, hB_eq]
    have hAm : HA.m = HA.edges.length := rfl
    have hBm : HB.m = HB.edges.length := rfl
    rw [hAm, hBm, padList_edgeCells_full HA.edges, padList_edgeCells_full HB.edges]
    sep_entail

/-! ## `bagsAssn`, `ordMarkAllRet`, and `ordCollectMarked` -/

/-- Ownership assertion for the bag lists: for each `i`, `bagPtrs[i]` stores `Ds[i] ++ Ps[i]`,
so `Ds[i]` lies at `bagPtrs[i] .. bagPtrs[i] + Ds[i].length` and `Ps[i]` lies immediately after. -/
def bagsAssn : List ℕ → List (List ℕ) → List (List ℕ) → Assn
  | [], _, _ => 1
  | p :: ps, D :: Ds, P :: Ps => Assn.list p (D ++ P) * bagsAssn ps Ds Ps
  | _, _, _ => 1

lemma bagsAssn_singleton (p : ℕ) (D P : List ℕ) :
    bagsAssn [p] [D] [P] = Assn.list p (D ++ P) := by
  simp [bagsAssn]

lemma bagsAssn_append {ps₁ ps₂ : List ℕ} {Ds₁ Ds₂ Ps₁ Ps₂ : List (List ℕ)}
    (h1 : ps₁.length = Ds₁.length) (h2 : Ds₁.length = Ps₁.length) :
    bagsAssn (ps₁ ++ ps₂) (Ds₁ ++ Ds₂) (Ps₁ ++ Ps₂) =
      bagsAssn ps₁ Ds₁ Ps₁ * bagsAssn ps₂ Ds₂ Ps₂ := by
  induction ps₁ generalizing Ds₁ Ps₁ with
  | nil =>
    cases Ds₁ with
    | nil =>
      cases Ps₁ with
      | nil => simp [bagsAssn]
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons p ps₁ ih =>
    cases Ds₁ with
    | nil => simp at h1
    | cons D Ds₁ =>
      cases Ps₁ with
      | nil => simp at h2
      | cons P Ps₁ =>
        simp only [List.cons_append, bagsAssn]
        rw [ih (by simpa using h1) (by simpa using h2), mul_assoc]

lemma bagsAssn_split_at {ps : List ℕ} {Ds Ps : List (List ℕ)} {i : ℕ}
    (h1 : ps.length = Ds.length) (h2 : Ds.length = Ps.length) (hi : i < ps.length) :
    bagsAssn ps Ds Ps =
      bagsAssn (ps.take i) (Ds.take i) (Ps.take i) *
      Assn.list (ps[i]'hi) ((Ds[i]'(by wr_omega)) ++ (Ps[i]'(by wr_omega))) *
      bagsAssn (ps.drop (i + 1)) (Ds.drop (i + 1)) (Ps.drop (i + 1)) := by
  have h := bagsAssn_append
    (ps₁ := ps.take i) (ps₂ := ps.drop i)
    (Ds₁ := Ds.take i) (Ds₂ := Ds.drop i)
    (Ps₁ := Ps.take i) (Ps₂ := Ps.drop i)
    (by simp; wr_omega) (by simp; wr_omega)
  rw [List.take_append_drop, List.take_append_drop, List.take_append_drop] at h
  rw [h, List.drop_eq_getElem_cons hi,
    List.drop_eq_getElem_cons (show i < Ds.length by wr_omega),
    List.drop_eq_getElem_cons (show i < Ps.length by wr_omega),
    bagsAssn, mul_assoc]

/-- Mark every vertex of every retained bag `D_i` into `markR`. -/
wram_def ordMarkAllRet (markP : ℕ) (bp, rl, t, markR) {
  for i in 0 .. t {
    p := mem[bp + i]
    l := mem[rl + i]
    x := markP(p, l, markR)
    p := 0
    l := 0
    x := 0
  }
  return 0
}

/-- Cumulative marking of the first `i` retained bags `Ds[0], …, Ds[i - 1]` into `ms`. -/
def markAllRetRun (ms : List ℕ) (Ds : List (List ℕ)) : List ℕ :=
  Ds.foldl markListRun ms

lemma length_markAllRetRun (ms : List ℕ) (Ds : List (List ℕ)) :
    (markAllRetRun ms Ds).length = ms.length := by
  induction Ds generalizing ms with
  | nil => rfl
  | cons D Ds ih =>
    change (markAllRetRun (markListRun ms D) Ds).length = ms.length
    rw [ih, length_markListRun]

lemma markAllRetRun_take_succ (ms : List ℕ) {Ds : List (List ℕ)} {i : ℕ} (hi : i < Ds.length) :
    markAllRetRun ms (Ds.take (i + 1)) = markListRun (markAllRetRun ms (Ds.take i)) Ds[i] := by
  simp only [markAllRetRun, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma markAllRetRun_getD_ne_zero (ms : List ℕ) (Ds : List (List ℕ)) {u : ℕ} (hu : u < ms.length) :
    (markAllRetRun ms Ds).getD u 0 ≠ 0 ↔ ms.getD u 0 ≠ 0 ∨ ∃ D ∈ Ds, u ∈ D := by
  induction Ds generalizing ms with
  | nil => simp [markAllRetRun]
  | cons D Ds ih =>
    change (markAllRetRun (markListRun ms D) Ds).getD u 0 ≠ 0 ↔ _
    have hlen : (markListRun ms D).length = ms.length := length_markListRun ms D
    rw [ih (markListRun ms D) (hlen ▸ hu), markListRun_getD_ne_zero ms D hu]
    simp only [List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨E, hE, huE⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨D, Or.inl rfl, h2⟩
      · exact Or.inr ⟨E, Or.inr hE, huE⟩
    · rintro (h1 | ⟨E, rfl | hE, huE⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr huE)
      · exact Or.inr ⟨E, hE, huE⟩

/-- Sum of lengths of a list of lists. -/
def sumLens (Ls : List (List ℕ)) : ℕ :=
  (Ls.map List.length).sum

lemma sumLens_drop_succ {Ls : List (List ℕ)} {i : ℕ} (hi : i < Ls.length) :
    sumLens (Ls.drop i) = Ls[i].length + sumLens (Ls.drop (i + 1)) := by
  unfold sumLens
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

def ordMarkAllRetSpec (w : ℕ) : Spec (List ℕ × List (List ℕ) × List (List ℕ) × List ℕ) where
  pre := fun (ps, Ds, Ps, ms) args => ⨆ (bp : ℕ) (rl : ℕ) (mR : ℕ),
    ⌜args = [bp, rl, ps.length, mR] ∧ ps.length = Ds.length ∧ Ds.length = Ps.length ∧
      (∀ D ∈ Ds, ∀ x ∈ D, x < ms.length) ∧ 1 < 2 ^ w⌝ *
      Assn.list bp ps * Assn.list rl (Ds.map List.length) *
      bagsAssn ps Ds Ps * Assn.list mR ms
  post := fun (ps, Ds, Ps, ms) args v => ⨆ (bp : ℕ) (rl : ℕ) (mR : ℕ),
    ⌜args = [bp, rl, ps.length, mR] ∧ v = 0⌝ *
      Assn.list bp ps * Assn.list rl (Ds.map List.length) *
      bagsAssn ps Ds Ps * Assn.list mR (markAllRetRun ms Ds)

theorem ordMarkAllRet_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hp : p.procs[f]? = some (ordMarkAllRet markP))
    (hmark : Meets w p markP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25)) :
    Meets w p f ((ordMarkAllRetSpec w).withCost fun x _ =>
      35 * sumLens x.2.1 + 70 * x.1.length + 30) := by
  sep_enter ⟨ps, Ds, Ps, ms⟩ with hlen1 hlen2 hDlt hw
  sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
    ⟨[bp, rl, ps.length, mR, i, tmp.1, tmp.2.1, tmp.2.2],
    i ≤ ps.length, 35 * sumLens (Ds.drop i) + 55 * (ps.length - i) + 15,
    [Assn.list bp ps, Assn.list rl (Ds.map List.length),
      bagsAssn ps Ds Ps, Assn.list mR (markAllRetRun ms (Ds.take i))]⟩)
    with ⟨tp, tl, tx⟩
  · have hDlt_i : ∀ x ∈ Ds[i]'(by wr_omega), x < (markAllRetRun ms (Ds.take i)).length := by
      rw [length_markAllRetRun]
      exact hDlt _ (List.getElem_mem (by wr_omega))
    sep_apply bagsAssn_split_at hlen1 hlen2 hhi
    sep_apply Assn.list_append (ps[i]'hhi) (Ds[i]'(by wr_omega)) (Ps[i]'(by wr_omega))
    sep_step -- p := mem[bp + i]
    sep_step -- l := mem[rl + i]
    simp only [List.getElem_map] at hl; subst hl
    sep_step from (Ds[i]'(by wr_omega), markAllRetRun ms (Ds.take i)) -- x := markP(...)
    sep_step -- p := 0
    sep_step -- l := 0
    sep_apply (Assn.list_append (ps[i]'hhi) (Ds[i]'(by wr_omega)) (Ps[i]'(by wr_omega))).symm
    sep_apply (bagsAssn_split_at hlen1 hlen2 hhi).symm
    sep_step -- x := 0
    · exact (markAllRetRun_take_succ ms (by wr_omega)).symm
    · have hs := sumLens_drop_succ (Ls := Ds) (i := i) (by wr_omega)
      wr_omega
  · sep_run
    rw [List.take_of_length_le (by wr_omega)]
  · simp [sumLens]; wr_omega

/-- Collect all marked indices `i < n` with `mk[i] > 0` into `out`, returning the count. -/
wram_def ordCollectMarked (mk, n, out) {
  c := 0
  for i in 0 .. n {
    if 0 < mem[mk + i] {
      mem[out + c] := i
      c := c + 1
    }
  }
  return c
}

def ordCollectMarkedSpec (w : ℕ) : Spec (List ℕ) where
  pre ms args := ⨆ (mk : ℕ) (out : ℕ),
    ⌜args = [mk, ms.length, out] ∧ 1 < 2 ^ w⌝ *
      Assn.list mk ms * Assn.list out (List.replicate ms.length 0)
  post ms args ret := ⨆ (mk : ℕ) (out : ℕ),
    ⌜args = [mk, ms.length, out] ∧ ret = (subOrigV ms.length (markPred ms)).length⌝ *
      Assn.list mk ms *
      Assn.list out (subOrigV ms.length (markPred ms)) *
      Assn.block (out + (subOrigV ms.length (markPred ms)).length)
        (ms.length - (subOrigV ms.length (markPred ms)).length)

theorem ordCollectMarked_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ordCollectMarked) :
    Meets w p f ((ordCollectMarkedSpec w).withCost fun ms _ => 45 * ms.length + 30) := by
  sep_enter ms with hw
  sep_step -- c := 0
  sep_for fun i => ⟨[mk, ms.length, out, (subOrigV i (markPred ms)).length, i],
    i ≤ ms.length, 30 * (ms.length - i) + 15,
    [Assn.list mk ms, Assn.list out (padList ms.length (subOrigV i (markPred ms)))]⟩
  · have hle : (subOrigV i (markPred ms)).length ≤ i := subOrigV_length_le i _
    have hplen : (padList ms.length (subOrigV i (markPred ms))).length = ms.length :=
      length_padList (by wr_omega)
    sep_step -- if 0 < mem[mk + i]
    · have hpm : markPred ms i = true := by
        rw [markPred_eq_true_iff, List.getD_eq_getElem _ _ hhi]; wr_omega
      have hsucc : subOrigV (i + 1) (markPred ms) = subOrigV i (markPred ms) ++ [i] :=
        subOrigV_succ_true i hpm
      sep_run
      rw [hsucc]
      exact padList_set_append (by wr_omega) i
    · have hpm : markPred ms i = false := by
        simp only [markPred, decide_eq_false_iff_not, not_not]
        rw [List.getD_eq_getElem _ _ hhi]; wr_omega
      have hsucc : subOrigV (i + 1) (markPred ms) = subOrigV i (markPred ms) :=
        subOrigV_succ_false i hpm
      sep_run
  · sep_apply list_padList_le out ms.length (xs := subOrigV ms.length (markPred ms))
      (subOrigV_length_le _ _)
    sep_run

end MinorDecomp
