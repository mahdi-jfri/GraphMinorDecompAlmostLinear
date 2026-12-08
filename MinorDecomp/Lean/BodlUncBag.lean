module

public import MinorDecomp.Lean.BodlUncInv
import MinorDecomp.Wram.FastArithHook

/-!
# One bag of Lemma 5.7

`ucBag` reads one bag `b` of the decomposition of `G / M` and writes `uncBag pl n b`: for each
vertex `y` of `b` its first preimage when `y` has one, and its second preimage when `y` has two
(`ucOut_eq`). It reads the tables of `ucInv` and takes `O(|b|)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- What the program writes for `y`: the first two preimages. -/
lemma ucOut_eq (l : List ℕ) :
    ((if 0 < l.length then [l.getD 0 0] else []) ++
      if 1 < l.length then [l.getD 1 0] else []) = l.take 2 := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t => simp

private lemma uc_set_append_zeros (pm : List ℕ) (x r : ℕ) (hr : 0 < r) :
    (pm ++ List.replicate r 0).set pm.length x = (pm ++ [x]) ++ List.replicate (r - 1) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by wr_omega⟩
  rw [List.set_append_right _ _ (by simp), Nat.sub_self, List.replicate_succ, List.set_cons_zero]
  simp

lemma uncBag_append (pl : List ℕ) (n : ℕ) (b b' : List ℕ) :
    uncBag pl n (b ++ b') = uncBag pl n b ++ uncBag pl n b' := by
  simp [uncBag]

lemma length_uncBag_le (pl : List ℕ) (n : ℕ) (b : List ℕ) :
    (uncBag pl n b).length ≤ 2 * b.length := by
  induction b with
  | nil => simp [uncBag]
  | cons y b ih =>
    have h := uncBag_append pl n [y] b
    simp only [List.singleton_append] at h
    rw [h, List.length_append, List.length_cons]
    have : (uncBag pl n [y]).length ≤ 2 := by simp [uncBag]
    wr_omega

/-- Write the bag of `G` for the bag of `G / M` at `a` (of length `l`). -/
wram_def ucBag (c, f1, f2, a, l, ob) {
  r := 0
  for j in 0 .. l {
    y := mem[a + j]
    q := mem[c + y]
    if 0 < q {
      mem[ob + r] := mem[f1 + y]
      r := r + 1
    }
    if 1 < q {
      mem[ob + r] := mem[f2 + y]
      r := r + 1
    }
    y := 0
    q := 0
  }
  return r
}

/-- The argument of `ucBag`: the map `π = pl`, the number `n'` of vertices of `G / M`, the words
`A ++ b ++ C` of the store with the bag `b` in the middle, and the size `L` of the output area. -/
structure UcBagArg where
  pl : List ℕ
  n' : ℕ
  A : List ℕ
  b : List ℕ
  C : List ℕ
  L : ℕ

/-- The spec of `ucBag`. -/
def ucBagSpec (w : ℕ) : Spec UcBagArg where
  pre := fun x args => ⨆ (c : ℕ) (f1 : ℕ) (f2 : ℕ) (dd : ℕ) (ob : ℕ),
    ⌜args = [c, f1, f2, dd + x.A.length, x.b.length, ob] ∧ (∀ y ∈ x.b, y < x.n') ∧
      2 * x.b.length ≤ x.L ∧ ob + x.L < 2 ^ w ∧ dd + (x.A ++ x.b ++ x.C).length < 2 ^ w ∧
      c + x.n' < 2 ^ w ∧ f1 + x.n' < 2 ^ w ∧ f2 + x.n' < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list c (ucCnt x.pl x.n' x.pl.length) * Assn.list f1 (ucF1 x.pl x.n' x.pl.length) *
      Assn.list f2 (ucF2 x.pl x.n' x.pl.length) * Assn.list dd (x.A ++ x.b ++ x.C) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (c : ℕ) (f1 : ℕ) (f2 : ℕ) (dd : ℕ) (ob : ℕ),
    ⌜args = [c, f1, f2, dd + x.A.length, x.b.length, ob] ∧
      r = (uncBag x.pl x.pl.length x.b).length⌝ *
    Assn.list c (ucCnt x.pl x.n' x.pl.length) * Assn.list f1 (ucF1 x.pl x.n' x.pl.length) *
      Assn.list f2 (ucF2 x.pl x.n' x.pl.length) * Assn.list dd (x.A ++ x.b ++ x.C) *
      Assn.list ob (uncBag x.pl x.pl.length x.b ++
        List.replicate (x.L - (uncBag x.pl x.pl.length x.b).length) 0)

set_option maxHeartbeats 1000000 in
theorem ucBag_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some ucBag) :
    Meets w p f ((ucBagSpec w).withCost fun x _ => 70 * x.b.length + 30) := by
  sep_enter x with hb hL hob hdd hc hf1 hf2 hw1
  sep_apply (show Assn.list ob (List.replicate x.L 0) =
    Assn.list ob (uncBag x.pl x.pl.length (x.b.take 0) ++
      List.replicate (x.L - (uncBag x.pl x.pl.length (x.b.take 0)).length) 0) by
        simp [uncBag])
  sep_step
  sep_for fun j => ⟨[c, f1, f2, dd + x.A.length, x.b.length, ob,
      (uncBag x.pl x.pl.length (x.b.take j)).length, j, 0, 0], j ≤ x.b.length,
    60 * (x.b.length - j) + 10,
    [Assn.list c (ucCnt x.pl x.n' x.pl.length), Assn.list f1 (ucF1 x.pl x.n' x.pl.length),
      Assn.list f2 (ucF2 x.pl x.n' x.pl.length), Assn.list dd (x.A ++ x.b ++ x.C),
      Assn.list ob (uncBag x.pl x.pl.length (x.b.take j) ++
        List.replicate (x.L - (uncBag x.pl x.pl.length (x.b.take j)).length) 0)]⟩
  · have hj : j < x.b.length := by wr_omega
    have hidx : x.A.length + j < (x.A ++ x.b ++ x.C).length := by simp; wr_omega
    have hX : (x.A ++ x.b ++ x.C)[x.A.length + j] = x.b[j] := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
      simp
    have hyn : x.b[j] < x.n' := hb _ (List.getElem_mem hj)
    have hcl : x.b[j] < (ucCnt x.pl x.n' x.pl.length).length := by rw [length_ucCnt]; exact hyn
    have hl1 : x.b[j] < (ucF1 x.pl x.n' x.pl.length).length := by rw [length_ucF1]; exact hyn
    have hl2 : x.b[j] < (ucF2 x.pl x.n' x.pl.length).length := by rw [length_ucF2]; exact hyn
    have eq_q : (ucCnt x.pl x.n' x.pl.length)[x.b[j]] = (uncFib x.pl x.pl.length x.b[j]).length :=
      getElem_ucCnt _
    have eq_1 : (ucF1 x.pl x.n' x.pl.length)[x.b[j]] = (uncFib x.pl x.pl.length x.b[j]).getD 0 0 :=
      getElem_ucF1 _
    have eq_2 : (ucF2 x.pl x.n' x.pl.length)[x.b[j]] = (uncFib x.pl x.pl.length x.b[j]).getD 1 0 :=
      getElem_ucF2 _
    have hnext : uncBag x.pl x.pl.length (x.b.take (j + 1)) =
        uncBag x.pl x.pl.length (x.b.take j) ++ (uncFib x.pl x.pl.length x.b[j]).take 2 := by
      rw [List.take_succ_eq_append_getElem hj, uncBag_append]
      simp [uncBag]
    have hlen := length_uncBag_le x.pl x.pl.length (x.b.take j)
    have hlt : j < x.b.length := hj
    have htk : (x.b.take j).length = j := by simp; wr_omega
    rw [htk] at hlen
    rw [hnext, ← ucOut_eq]
    sep_step
    rw [hX] at hy
    subst hy
    sep_step
    subst hq
    rw [eq_q]
    by_cases h0 : (uncFib x.pl x.pl.length x.b[j]).length = 0
    · simp only [h0, lt_self_iff_false, Nat.not_lt_zero, ite_false, List.append_nil]
      sep_run
    · have hU : (uncBag x.pl x.pl.length (x.b.take j)).length <
          (uncBag x.pl x.pl.length (x.b.take j) ++
            List.replicate (x.L - (uncBag x.pl x.pl.length (x.b.take j)).length) 0).length := by
        simp; wr_omega
      sep_step
      sep_step
      sep_step
      rw [eq_1, uc_set_append_zeros _ _ _ (by wr_omega)]
      rw [show x.L - (uncBag x.pl x.pl.length (x.b.take j)).length - 1 =
        x.L - (uncBag x.pl x.pl.length (x.b.take j) ++
          [(uncFib x.pl x.pl.length x.b[j]).getD 0 0]).length by simp; wr_omega]
      by_cases h1 : (uncFib x.pl x.pl.length x.b[j]).length = 1
      · simp only [h1, Nat.lt_irrefl, ite_false, List.append_nil, Nat.one_pos, ite_true]
        sep_run
      · have hU2 : (uncBag x.pl x.pl.length (x.b.take j) ++
            [(uncFib x.pl x.pl.length x.b[j]).getD 0 0]).length <
            ((uncBag x.pl x.pl.length (x.b.take j) ++
              [(uncFib x.pl x.pl.length x.b[j]).getD 0 0]) ++
              List.replicate (x.L - (uncBag x.pl x.pl.length (x.b.take j) ++
                [(uncFib x.pl x.pl.length x.b[j]).getD 0 0]).length) 0).length := by
          simp; wr_omega
        simp only [show 0 < (uncFib x.pl x.pl.length x.b[j]).length by wr_omega,
          show 1 < (uncFib x.pl x.pl.length x.b[j]).length by wr_omega, ite_true]
        sep_step
        sep_step
        sep_step
        sep_step
        rw [hr, eq_2, show (uncBag x.pl x.pl.length (x.b.take j)).length + 1 =
          (uncBag x.pl x.pl.length (x.b.take j) ++
            [(uncFib x.pl x.pl.length x.b[j]).getD 0 0]).length by simp,
          uc_set_append_zeros _ _ _ (by simp; wr_omega)]
        rw [show x.L - (uncBag x.pl x.pl.length (x.b.take j) ++
            [(uncFib x.pl x.pl.length x.b[j]).getD 0 0]).length - 1 =
          x.L - (uncBag x.pl x.pl.length (x.b.take j) ++
            [(uncFib x.pl x.pl.length x.b[j]).getD 0 0] ++
            [(uncFib x.pl x.pl.length x.b[j]).getD 1 0]).length by simp; wr_omega]
        sep_run
  · sep_run

end MinorDecomp
