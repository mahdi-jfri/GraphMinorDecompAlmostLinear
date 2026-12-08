module

public import MinorDecomp.Lean.UnbrLeanSolve
public import MinorDecomp.Lean.UnbrLeanLeaf
public import MinorDecomp.Lean.UnbrLeanMain
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# One leaf of Lemma 15.12, read out for Main Lemma 4.9

Two things for the leaves of the star decomposition of Lemma 15.12.

* The cost of one run of Lemma 15.13 grows with the size of the graph (`mlRunCost_mono`), and so
  does its work area (`mlZ_mono`). A leaf has fewer than `s` vertices, so one bound serves every
  leaf.
* `mlPrep` reads leaf `i` out of the store of `lpMain`: it keeps the vertices `v` of `Xs[i]` with
  `rem[v] ≤ i + 1` (this is the leaf `lpLeaves Xs rem [i]`), and marks the positions whose vertex
  is in the root bag `R`. The cost is `O(|Xs[i]|)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The costs grow with the graph -/

lemma bagPot_range_mono {k n n' : ℕ} (h : n ≤ n') :
    bagPot k (Finset.range n) ≤ bagPot k (Finset.range n') := by
  unfold bagPot
  simp only [Finset.card_range]
  split_ifs with h1 h2 h2
  · exact Nat.mul_le_mul_left _ (by wr_omega)
  · wr_omega
  · calc 4 ^ n ≤ 4 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
      _ ≤ 4 ^ (4 * k) * (n' - 3 * k) := Nat.le_mul_of_pos_right _ (by wr_omega)
  · exact Nat.pow_le_pow_right (by norm_num) h

lemma slStepCost_mono₃ {n n' m m' K K' s k : ℕ} (hn : n ≤ n') (hm : m ≤ m') (hK : K ≤ K') :
    slStepCost n m K s k ≤ slStepCost n' m' K' s k := by
  have h1 : slCutN n K ≤ slCutN n' K' := by unfold slCutN; gcongr
  have h2 : slMinSpace n m K ≤ slMinSpace n' m' K' := by unfold slMinSpace; gcongr
  have h3 : Flow.disjointPathsCost n m 1 ≤ Flow.disjointPathsCost n' m' 1 := by
    unfold Flow.disjointPathsCost
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · split_ifs <;> wr_omega
    · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega), Nat.one_mul, Nat.one_mul]
      wr_omega
  unfold slStepCost slFindCost slLayerCost slRowCost slPairCost slSmallBound slAlphaCost
    slMinBound slWtsCost slWtvCost slRefineCost rfStepCost slBigCost slLeafCost
  gcongr

lemma slLeanCost_mono {n n' m m' s k : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    slLeanCost n m s k ≤ slLeanCost n' m' s k := by
  have hb := bagPot_range_mono (k := k) hn
  have hs := slStepCost_mono₃ (s := s) (k := k) hn hm hb
  unfold slLeanCost
  gcongr

lemma mlRunCost_mono {n n' m m' P s k : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    mlRunCost n m P s k ≤ mlRunCost n' m' P s k := by
  have h1 := slLeanCost_mono (s := s) (k := k) hn hm
  have h2 : slMinSpace n m P ≤ slMinSpace n' m' P := by
    unfold slMinSpace slCutN; gcongr
  unfold mlRunCost Wram.incBuildCost mlI
  gcongr

lemma mlZ_mono {n n' m m' P s k : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    mlZ n m P s k ≤ mlZ n' m' P s k := by
  have h2 : slMinSpace n m P ≤ slMinSpace n' m' P := by
    unfold slMinSpace slCutN; gcongr
  unfold mlZ mlI
  gcongr

/-! ## The store of the leaves -/

lemma getElem_lpOfs {Xs : List (List ℕ)} {i : ℕ} (h : i < (lpOfs Xs).length) :
    (lpOfs Xs)[i] = (Xs.take i).flatten.length := by
  simp [lpOfs]

lemma length_flatten_take_succ {Xs : List (List ℕ)} {i : ℕ} (hi : i < Xs.length) :
    (Xs.take (i + 1)).flatten.length = (Xs.take i).flatten.length + (Xs.getD i []).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatten_append,
    List.length_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.getD_eq_getElem _ _ hi]

lemma flatten_eq_take_getD {Xs : List (List ℕ)} {i : ℕ} (hi : i < Xs.length) :
    Xs.flatten = (Xs.take i).flatten ++ (Xs.getD i [] ++ (Xs.drop (i + 1)).flatten) := by
  conv_lhs => rw [← List.take_append_drop i Xs]
  rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons,
    List.getD_eq_getElem _ _ hi]

lemma getElem_flatten_take {Xs : List (List ℕ)} {T : List ℕ} {i r : ℕ} (hi : i < Xs.length)
    (hr : r < (Xs.getD i []).length) (h : (Xs.take i).flatten.length + r < (Xs.flatten ++ T).length) :
    (Xs.flatten ++ T)[(Xs.take i).flatten.length + r] = (Xs.getD i [])[r] := by
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0 hr]
  rw [flatten_eq_take_getD hi, List.append_assoc, List.getD_append_right _ _ _ _ (by wr_omega),
    Nat.add_sub_cancel_left, List.append_assoc, List.getD_append _ _ _ _ hr]

/-! ## The program -/

lemma set_append_zeros_of_len {pm : List ℕ} {c : ℕ} (hc : pm.length = c) (x r : ℕ) (hr : 0 < r) :
    (pm ++ List.replicate r 0).set c x = (pm ++ [x]) ++ List.replicate (r - 1) 0 := by
  subst hc; exact set_append_zeros _ _ _ hr

/-- The kept vertices of the first `r` vertices of leaf `X = Xs[i]`. -/
def mlKeep (rem : List ℕ) (i : ℕ) (X : List ℕ) (r : ℕ) : List ℕ :=
  (X.take r).filter fun v => rem.getD v 0 ≤ i + 1

lemma mlKeep_succ {rem : List ℕ} {i : ℕ} {X : List ℕ} {r : ℕ} (hr : r < X.length) :
    mlKeep rem i X (r + 1) =
      mlKeep rem i X r ++ if rem.getD X[r] 0 ≤ i + 1 then [X[r]] else [] := by
  unfold mlKeep
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

lemma length_mlKeep_le (rem : List ℕ) (i : ℕ) (X : List ℕ) (r : ℕ) :
    (mlKeep rem i X r).length ≤ r :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- The mark of a vertex: `1` in `R`, `0` outside. -/
def mlMk (R : Finset ℕ) (v : ℕ) : ℕ := if v ∈ R then 1 else 0

/-- The positions of `Y` whose vertex lies in `R`: the adhesion of the leaf, as positions. -/
def mlAdh (Y : List ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Finset.range Y.length).filter fun u => Y.getD u 0 ∈ R

lemma map_mlMk (Y : List ℕ) (R : Finset ℕ) : Y.map (mlMk R) = wsMarks Y.length (mlAdh Y R) := by
  apply List.ext_getElem (by simp [wsMarks])
  intro u h1 h2
  simp only [List.length_map] at h1
  simp [wsMarks, mlMk, mlAdh, h1]

/-- Copy the kept vertices of leaf `i` to `ys`, and their marks for `R` to `am`. -/
wram_def mlPrep (st, ofs, rm, xm, i, ys, am) {
  lo := mem[ofs + i]
  hi := mem[ofs + i + 1]
  c := 0
  for j in lo .. hi {
    v := mem[st + j]
    if mem[rm + v] < i + 2 {
      mem[ys + c] := v
      mem[am + c] := mem[xm + v]
      c := c + 1
    }
    v := 0
  }
  return c
}

/-- The argument of `mlPrep`: the leaves `Xs` and the array `rem` of `lpMain`, the root bag `R`,
the number `n` of vertices, the leaf `i`, the tails `T₁`, `T₂` of the store and of the offsets,
and the length `L` of the two output areas. -/
structure MlPrepArg where
  Xs : List (List ℕ)
  rem : List ℕ
  R : Finset ℕ
  n : ℕ
  i : ℕ
  T₁ : List ℕ
  T₂ : List ℕ
  L : ℕ

/-- The spec of `mlPrep`: `ys` gets the leaf `Y = Xs[i].filter (rem[·] ≤ i + 1)`, and `am` gets the
marks of the adhesion `mlAdh Y R`. The result is `|Y|`. -/
def mlPrepSpec (w : ℕ) : Spec MlPrepArg where
  pre := fun x args => ⨆ (st : ℕ) (ofs : ℕ) (rm : ℕ) (xm : ℕ) (ys : ℕ) (am : ℕ),
    ⌜args = [st, ofs, rm, xm, x.i, ys, am] ∧ x.i < x.Xs.length ∧
      (∀ v ∈ x.Xs.getD x.i [], v < x.n) ∧ x.rem.length = x.n ∧
      (x.Xs.getD x.i []).length ≤ x.L ∧ x.i + 2 < 2 ^ w⌝ *
      Assn.list st (x.Xs.flatten ++ x.T₁) * Assn.list ofs (lpOfs x.Xs ++ x.T₂) *
      Assn.list rm x.rem * Assn.list xm (wsMarks x.n x.R) *
      Assn.list ys (List.replicate x.L 0) * Assn.list am (List.replicate x.L 0)
  post := fun x args r => ⨆ (st : ℕ) (ofs : ℕ) (rm : ℕ) (xm : ℕ) (ys : ℕ) (am : ℕ),
    ⌜args = [st, ofs, rm, xm, x.i, ys, am] ∧
      r = (mlKeep x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length).length⌝ *
      Assn.list st (x.Xs.flatten ++ x.T₁) * Assn.list ofs (lpOfs x.Xs ++ x.T₂) *
      Assn.list rm x.rem * Assn.list xm (wsMarks x.n x.R) *
      Assn.list ys (mlKeep x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length ++
        List.replicate (x.L -
          (mlKeep x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length).length) 0) *
      Assn.list am ((mlKeep x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length).map
          (mlMk x.R) ++ List.replicate (x.L -
          (mlKeep x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length).length) 0)

theorem mlPrep_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mlPrep) :
    Meets w p f ((mlPrepSpec w).withCost fun x _ => 50 * (x.Xs.getD x.i []).length + 40) := by
  sep_enter x with hil hXn hrem hXL hw
  have hlen := length_lpOfs x.Xs
  have hO0 : (lpOfs x.Xs ++ x.T₂)[x.i]'(by simp; wr_omega) = (x.Xs.take x.i).flatten.length := by
    rw [List.getElem_append_left (by simp; wr_omega), getElem_lpOfs]
  have hO1 : (lpOfs x.Xs ++ x.T₂)[x.i + 1]'(by simp; wr_omega) =
      (x.Xs.take x.i).flatten.length + (x.Xs.getD x.i []).length := by
    rw [List.getElem_append_left (by simp; wr_omega), getElem_lpOfs, length_flatten_take_succ hil]
  sep_step
  sep_step
  rw [hO0] at hlo; rw [hO1] at hhi
  subst hlo hhi
  sep_step
  sep_apply (show Assn.list ys (List.replicate x.L 0) =
    Assn.list ys (mlKeep x.rem x.i (x.Xs.getD x.i []) 0 ++
      List.replicate (x.L - (mlKeep x.rem x.i (x.Xs.getD x.i []) 0).length) 0) by
    simp [mlKeep])
  sep_apply (show Assn.list am (List.replicate x.L 0) =
    Assn.list am ((mlKeep x.rem x.i (x.Xs.getD x.i []) 0).map (mlMk x.R) ++
      List.replicate (x.L - (mlKeep x.rem x.i (x.Xs.getD x.i []) 0).length) 0) by
    simp [mlKeep])
  sep_for fun j => ⟨[st, ofs, rm, xm, x.i, ys, am, (x.Xs.take x.i).flatten.length,
      (x.Xs.take x.i).flatten.length + (x.Xs.getD x.i []).length,
      (mlKeep x.rem x.i (x.Xs.getD x.i []) (j - (x.Xs.take x.i).flatten.length)).length, j, 0],
    (x.Xs.take x.i).flatten.length ≤ j,
    40 * ((x.Xs.take x.i).flatten.length + (x.Xs.getD x.i []).length - j) + 10,
    [Assn.list st (x.Xs.flatten ++ x.T₁), Assn.list ofs (lpOfs x.Xs ++ x.T₂), Assn.list rm x.rem,
      Assn.list xm (wsMarks x.n x.R),
      Assn.list ys (mlKeep x.rem x.i (x.Xs.getD x.i []) (j - (x.Xs.take x.i).flatten.length) ++
        List.replicate (x.L - (mlKeep x.rem x.i (x.Xs.getD x.i [])
          (j - (x.Xs.take x.i).flatten.length)).length) 0),
      Assn.list am ((mlKeep x.rem x.i (x.Xs.getD x.i [])
          (j - (x.Xs.take x.i).flatten.length)).map (mlMk x.R) ++
        List.replicate (x.L - (mlKeep x.rem x.i (x.Xs.getD x.i [])
          (j - (x.Xs.take x.i).flatten.length)).length) 0)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = (x.Xs.take x.i).flatten.length + r :=
      ⟨j - (x.Xs.take x.i).flatten.length, by wr_omega⟩
    have hr : r < (x.Xs.getD x.i []).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show (x.Xs.take x.i).flatten.length + r + 1 - (x.Xs.take x.i).flatten.length = r + 1 by
      wr_omega]
    have hfl : (x.Xs.take x.i).flatten.length + r < (x.Xs.flatten ++ x.T₁).length := by
      have e := congrArg List.length (flatten_eq_take_getD hil)
      simp only [List.length_append] at e ⊢
      wr_omega
    have eX := getElem_flatten_take (T := x.T₁) hil hr hfl
    have hv : (x.Xs.getD x.i [])[r] < x.n := hXn _ (List.getElem_mem hr)
    have hvr : (x.Xs.getD x.i [])[r] < x.rem.length := by wr_omega
    have hvm : (x.Xs.getD x.i [])[r] < (wsMarks x.n x.R).length := by
      rw [length_wsMarks]; exact hv
    have em : (wsMarks x.n x.R)[(x.Xs.getD x.i [])[r]] = mlMk x.R (x.Xs.getD x.i [])[r] := by
      simp [wsMarks, mlMk]
    have er : x.rem[(x.Xs.getD x.i [])[r]] = x.rem.getD (x.Xs.getD x.i [])[r] 0 :=
      (List.getD_eq_getElem _ _ hvr).symm
    have hle := length_mlKeep_le x.rem x.i (x.Xs.getD x.i []) r
    sep_step
    rw [eX] at hv_1
    subst hv_1
    sep_step
    · rw [er] at hcond
      have hnext : mlKeep x.rem x.i (x.Xs.getD x.i []) (r + 1) =
          mlKeep x.rem x.i (x.Xs.getD x.i []) r ++ [(x.Xs.getD x.i [])[r]] := by
        rw [mlKeep_succ hr, ite_eq_left_of_eq_true _ _ (eq_true (by wr_omega))]
      have hlen : (mlKeep x.rem x.i (x.Xs.getD x.i []) r).length < x.L := by wr_omega
      sep_step
      sep_step
      sep_step
      sep_step
      rw [hnext, List.length_append, List.length_singleton, List.map_append, List.map_singleton,
        set_append_zeros _ _ _ (by wr_omega), em,
        set_append_zeros_of_len (List.length_map _) _ _ (by wr_omega)]
      sep_run
    · rw [er] at hcond
      have hnext : mlKeep x.rem x.i (x.Xs.getD x.i []) (r + 1) =
          mlKeep x.rem x.i (x.Xs.getD x.i []) r := by
        rw [mlKeep_succ hr, ite_eq_right (by wr_omega), List.append_nil]
      rw [hnext]
      sep_run
  · rw [show (x.Xs.take x.i).flatten.length + (x.Xs.getD x.i []).length -
      (x.Xs.take x.i).flatten.length = (x.Xs.getD x.i []).length by wr_omega]
    sep_step
  all_goals simp [mlKeep]

end MinorDecomp
