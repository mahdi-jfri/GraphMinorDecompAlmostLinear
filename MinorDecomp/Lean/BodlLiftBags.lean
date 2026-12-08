module

public import MinorDecomp.Lean.BodlLiftBag
import MinorDecomp.Wram.FastArithHook

/-!
# All bags of Lemmas 5.4 and 5.5

`lfBags` reads the bags `encLists ls` of the decomposition of `G * I` and writes, for each node
`t`, the list `lfOut phl Il ex ls[t] t` with its length in front (`lfFlat`). It calls `lfBag`
once for each bag and takes `O(|encLists ls| + Σ_t |ex t|)` time. The number of bags is not
written; the caller writes it.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The bags that `lfBags` writes, for the first `t` nodes. -/
def lfBagsPre (phl Il : List ℕ) (ex : ℕ → List ℕ) (ls : List (List ℕ)) (t : ℕ) :
    List (List ℕ) :=
  (List.range t).map fun i => lfOut phl Il ex (ls.getD i []) i

/-- The words that `lfBags` writes, for the first `t` nodes. -/
def lfFlat (phl Il : List ℕ) (ex : ℕ → List ℕ) (ls : List (List ℕ)) (t : ℕ) : List ℕ :=
  (lfBagsPre phl Il ex ls t).flatMap encList

lemma lfFlat_zero (phl Il : List ℕ) (ex : ℕ → List ℕ) (ls : List (List ℕ)) :
    lfFlat phl Il ex ls 0 = [] := by
  simp [lfFlat, lfBagsPre]

lemma lfFlat_succ (phl Il : List ℕ) (ex : ℕ → List ℕ) (ls : List (List ℕ)) (t : ℕ) :
    lfFlat phl Il ex ls (t + 1) = lfFlat phl Il ex ls t ++
      ((lfOut phl Il ex (ls.getD t []) t).length :: lfOut phl Il ex (ls.getD t []) t) := by
  simp [lfFlat, lfBagsPre, List.range_succ, encList]

lemma length_lfFlat (phl Il : List ℕ) (ex : ℕ → List ℕ) (ls : List (List ℕ)) {t : ℕ}
    (ht : t ≤ ls.length) :
    (lfFlat phl Il ex ls t).length = ((ls.take t).flatMap encList).length + start ex t := by
  induction t with
  | zero => simp [lfFlat_zero, start_zero]
  | succ t ih =>
    rw [lfFlat_succ, List.length_append, ih (by wr_omega), List.length_cons, length_lfOut,
      length_flatMap_encList_take_succ ls (by wr_omega), start_succ,
      List.getD_eq_getElem _ _ (by wr_omega)]
    wr_omega

private lemma lf_getElem_last (a : ℕ) (P : List ℕ) (l : ℕ)
    (h : 1 + P.length < (a :: (P ++ [l])).length) : (a :: (P ++ [l]))[1 + P.length] = l := by
  simp [show 1 + P.length = P.length + 1 by wr_omega]

/-- Write the bags of `G` for all bags of `G * I`. -/
wram_def lfBags (bg : ℕ) (ph, dd, K, eo, eb, pI, ob) {
  p := 1
  q := 0
  for t in 0 .. K {
    l := mem[dd + p]
    r := bg(ph, dd + p + 1, l, eo, eb, pI, t, ob + q + 1)
    mem[ob + q] := r
    p := p + l + 1
    q := q + r + 1
    l := 0
    r := 0
  }
  return q
}

/-- The argument of `lfBags`: the map `phl`, the list `Il`, the lists `ex` on `K2` nodes, the
bags `ls`, the words `E` after them in the store, and the size `L` of the output area. -/
structure LfBagsArg where
  phl : List ℕ
  Il : List ℕ
  ex : ℕ → List ℕ
  K2 : ℕ
  ls : List (List ℕ)
  E : List ℕ
  L : ℕ

/-- The spec of `lfBags`. -/
def lfBagsSpec (w : ℕ) : Spec LfBagsArg where
  pre := fun x args => ⨆ (ph : ℕ) (dd : ℕ) (eo : ℕ) (eb : ℕ) (pI : ℕ) (ob : ℕ),
    ⌜args = [ph, dd, x.ls.length, eo, eb, pI, ob] ∧ (∀ b ∈ x.ls, ∀ y ∈ b, y < x.phl.length) ∧
      x.ls.length ≤ x.K2 ∧ (∀ t < x.ls.length, ∀ j ∈ x.ex t, j < x.Il.length) ∧
      (lfFlat x.phl x.Il x.ex x.ls x.ls.length).length ≤ x.L ∧ ob + x.L < 2 ^ w ∧
      dd + (encLists x.ls ++ x.E).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ph x.phl * Assn.list dd (encLists x.ls ++ x.E) * Assn.adj eo eb x.K2 x.ex *
      Assn.list pI x.Il * Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ph : ℕ) (dd : ℕ) (eo : ℕ) (eb : ℕ) (pI : ℕ) (ob : ℕ),
    ⌜args = [ph, dd, x.ls.length, eo, eb, pI, ob] ∧
      r = (lfFlat x.phl x.Il x.ex x.ls x.ls.length).length⌝ *
    Assn.list ph x.phl * Assn.list dd (encLists x.ls ++ x.E) * Assn.adj eo eb x.K2 x.ex *
      Assn.list pI x.Il * Assn.list ob (lfFlat x.phl x.Il x.ex x.ls x.ls.length ++
        List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls x.ls.length).length) 0)

set_option maxHeartbeats 2000000 in
theorem lfBags_meets {w : ℕ} {p : Program} {f bg : ℕ} (hp : p.procs[f]? = some (lfBags bg))
    (hbg : Meets w p bg ((lfBagSpec w).withCost fun x _ =>
      50 * (x.b.length + (x.ex x.t).length) + 60)) :
    Meets w p f ((lfBagsSpec w).withCost fun x _ =>
      120 * ((encLists x.ls).length + start x.ex x.ls.length) + 40) := by
  sep_enter x with hls hK2 hex hL hob hdd hw1
  have hEl : (encLists x.ls).length = 1 + (x.ls.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hKf := length_le_flatMap_encList x.ls
  have hsm : ∀ t ≤ x.ls.length, start x.ex t ≤ start x.ex x.ls.length :=
    fun t ht => start_mono x.ex ht
  sep_apply (show Assn.list ob (List.replicate x.L 0) =
    Assn.list ob (lfFlat x.phl x.Il x.ex x.ls 0 ++
      List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls 0).length) 0) by
      simp [lfFlat_zero])
  sep_step
  sep_step
  sep_for fun t => ⟨[ph, dd, x.ls.length, eo, eb, pI, ob,
      1 + ((x.ls.take t).flatMap encList).length,
      (lfFlat x.phl x.Il x.ex x.ls t).length, t, 0, 0],
    t ≤ x.ls.length,
    110 * ((x.ls.flatMap encList).length - ((x.ls.take t).flatMap encList).length) +
      110 * (start x.ex x.ls.length - start x.ex t) + 20,
    [Assn.list ph x.phl, Assn.list dd (encLists x.ls ++ x.E), Assn.adj eo eb x.K2 x.ex,
      Assn.list pI x.Il,
      Assn.list ob (lfFlat x.phl x.Il x.ex x.ls t ++
        List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls t).length) 0)]⟩
  · have ht : t < x.ls.length := by wr_omega
    have hsplit := encLists_split x.ls ht x.E
    have hPs := length_flatMap_encList_take_succ x.ls ht
    have hPle := length_flatMap_encList_take_le x.ls (t + 1)
    have hidx : 1 + ((x.ls.take t).flatMap encList).length <
        ((x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length])) ++ x.ls[t] ++
          ((x.ls.drop (t + 1)).flatMap encList ++ x.E)).length := by
      simp only [List.length_append, List.length_cons]; wr_omega
    have hread : ((x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length])) ++
          x.ls[t] ++ ((x.ls.drop (t + 1)).flatMap encList ++ x.E))[1 +
            ((x.ls.take t).flatMap encList).length] = x.ls[t].length := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      exact lf_getElem_last _ _ _ _
    have hbt : ∀ y ∈ x.ls[t], y < x.phl.length := hls _ (List.getElem_mem ht)
    -- the extra indices for bag `t` are in bounds
    have hext : ∀ j ∈ x.ex t, j < x.Il.length := hex t ht
    have hgt : x.ls.getD t [] = x.ls[t] := List.getD_eq_getElem _ _ ht
    have hF := length_lfFlat x.phl x.Il x.ex x.ls (le_of_lt ht)
    have hF1 := length_lfFlat x.phl x.Il x.ex x.ls (Nat.succ_le_of_lt ht)
    have hFK := length_lfFlat x.phl x.Il x.ex x.ls (le_refl x.ls.length)
    rw [List.take_length] at hFK
    have hsu := start_succ x.ex t
    have hsm1 := hsm (t + 1) (by wr_omega)
    have hlo := length_lfOut x.phl x.Il x.ex x.ls[t] t
    have hAl : (x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length])).length =
        1 + ((x.ls.take t).flatMap encList).length + 1 := by simp; wr_omega
    have hALL : (x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length]) ++ x.ls[t] ++
        ((x.ls.drop (t + 1)).flatMap encList ++ x.E)).length = (encLists x.ls ++ x.E).length := by
      rw [← hsplit]
    rw [hsplit]
    sep_step
    rw [hread] at hl
    subst hl
    sep_apply (show Assn.list ob (lfFlat x.phl x.Il x.ex x.ls t ++
        List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls t).length) 0) =
        Assn.list ob (lfFlat x.phl x.Il x.ex x.ls t ++ [0]) *
        Assn.list (ob + (lfFlat x.phl x.Il x.ex x.ls t).length + 1)
          (List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls t).length - 1) 0) by
      obtain ⟨k, hk⟩ : ∃ k, x.L - (lfFlat x.phl x.Il x.ex x.ls t).length = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (by wr_omega)).symm⟩
      rw [hk, Nat.add_sub_cancel, List.replicate_succ,
        show ∀ (U R : List ℕ), U ++ 0 :: R = (U ++ [0]) ++ R from fun U R => by simp,
        Assn.list_append]
      congr 2
      simp; wr_omega)
    sep_step from (⟨x.phl, x.Il, x.ex, x.K2, t,
      x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length]),
      x.ls[t], (x.ls.drop (t + 1)).flatMap encList ++ x.E,
      x.L - (lfFlat x.phl x.Il x.ex x.ls t).length - 1⟩ : LfBagArg)
    obtain rfl : dd_1 = dd := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h_1; wr_omega
    sep_step
    rw [hr, List.set_append_right _ _ (by simp), Nat.sub_self, List.set_cons_zero]
    have jb : Assn.list ob (lfFlat x.phl x.Il x.ex x.ls t ++
          [(lfOut x.phl x.Il x.ex x.ls[t] t).length]) *
        Assn.list (ob + (lfFlat x.phl x.Il x.ex x.ls t).length + 1)
          (lfOut x.phl x.Il x.ex x.ls[t] t ++ List.replicate (x.L -
            (lfFlat x.phl x.Il x.ex x.ls t).length - 1 -
              (lfOut x.phl x.Il x.ex x.ls[t] t).length) 0) =
        Assn.list ob (lfFlat x.phl x.Il x.ex x.ls (t + 1) ++
          List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls (t + 1)).length) 0) := by
      have hlist : lfFlat x.phl x.Il x.ex x.ls (t + 1) ++
          List.replicate (x.L - (lfFlat x.phl x.Il x.ex x.ls (t + 1)).length) 0 =
          (lfFlat x.phl x.Il x.ex x.ls t ++ [(lfOut x.phl x.Il x.ex x.ls[t] t).length]) ++
            (lfOut x.phl x.Il x.ex x.ls[t] t ++ List.replicate (x.L -
              (lfFlat x.phl x.Il x.ex x.ls t).length - 1 -
                (lfOut x.phl x.Il x.ex x.ls[t] t).length) 0) := by
        rw [lfFlat_succ, hgt]
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
          List.length_cons]
        congr 4; wr_omega
      rw [hlist, Assn.list_append ob (lfFlat x.phl x.Il x.ex x.ls t ++ _)]
      simp only [List.length_append, List.length_singleton, Nat.add_assoc]
    sep_apply jb
    rw [← hsplit]
    sep_step
    sep_step
    sep_step
    sep_step
    all_goals try (subst_vars; rw [lfFlat_succ, hgt]; simp only [List.length_append,
      List.length_cons]; wr_omega)
  · rw [List.take_length]
    sep_step

end MinorDecomp
