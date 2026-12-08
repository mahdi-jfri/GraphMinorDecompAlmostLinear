module

public import MinorDecomp.Lean.BodlUncBag
import MinorDecomp.Wram.FastArithHook

/-!
# All bags of Lemma 5.7

`ucBags` reads the bags `encLists ls` of the decomposition of `G / M` from the front of its store
and writes `encLists (ls.map (uncBag pl n))`, calling `ucBag` once for each bag. It also gives the
position where the bags end, which is where the tree edges start. It takes
`O(|encLists ls|)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The store of the bags, cut at bag `t`: the words before bag `t` (with its length last), the
bag, and the words after it. -/
lemma flatMap_encList_split (ls : List (List ℕ)) {t : ℕ} (ht : t < ls.length) :
    ls.flatMap encList =
      (ls.take t).flatMap encList ++ (encList ls[t] ++ (ls.drop (t + 1)).flatMap encList) := by
  conv_lhs => rw [← List.take_append_drop t ls, List.drop_eq_getElem_cons ht]
  rw [List.flatMap_append, List.flatMap_cons]

lemma encLists_split (ls : List (List ℕ)) {t : ℕ} (ht : t < ls.length) (E : List ℕ) :
    encLists ls ++ E = (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ++ ls[t] ++
      ((ls.drop (t + 1)).flatMap encList ++ E) := by
  rw [encLists, flatMap_encList_split ls ht]
  simp [encList]

lemma length_flatMap_encList_take_succ (ls : List (List ℕ)) {t : ℕ} (ht : t < ls.length) :
    ((ls.take (t + 1)).flatMap encList).length =
      ((ls.take t).flatMap encList).length + ls[t].length + 1 := by
  rw [List.take_succ_eq_append_getElem ht, List.flatMap_append, List.length_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, encList, List.length_cons]
  wr_omega

lemma length_flatMap_encList_take_le (ls : List (List ℕ)) (t : ℕ) :
    ((ls.take t).flatMap encList).length ≤ (ls.flatMap encList).length := by
  have h := congrArg (fun l => (List.flatMap encList l).length) (List.take_append_drop t ls)
  simp only [List.flatMap_append, List.length_append] at h
  wr_omega

lemma length_le_flatMap_encList (ls : List (List ℕ)) :
    ls.length ≤ (ls.flatMap encList).length := by
  induction ls with
  | nil => simp
  | cons b ls ih =>
    rw [List.flatMap_cons, List.length_append, encList, List.length_cons, List.length_cons]
    wr_omega

lemma length_encLists_map_uncBag_le (pl : List ℕ) (n : ℕ) (ls : List (List ℕ)) :
    ((ls.map (uncBag pl n)).flatMap encList).length + ls.length ≤
      2 * (ls.flatMap encList).length := by
  induction ls with
  | nil => simp
  | cons b ls ih =>
    have := length_uncBag_le pl n b
    simp [encList] at ih ⊢
    wr_omega

private lemma getElem_cons_append_last (a l : ℕ) (P : List ℕ)
    (h : 1 + P.length < (a :: (P ++ [l])).length) : (a :: (P ++ [l]))[1 + P.length] = l := by
  simp [show 1 + P.length = P.length + 1 by wr_omega]

private lemma uc_join_out (ob L : ℕ) (U B : List ℕ) :
    Assn.list ob (0 :: (U ++ [B.length])) * Assn.list (ob + (U.length + 1) + 1)
      (B ++ List.replicate (L - 1 - U.length - 1 - B.length) 0) =
    Assn.list ob (0 :: ((U ++ [B.length] ++ B) ++
      List.replicate (L - 1 - (U ++ [B.length] ++ B).length) 0)) := by
  rw [show L - 1 - (U ++ [B.length] ++ B).length = L - 1 - U.length - 1 - B.length by simp; wr_omega,
    show (0 :: ((U ++ [B.length] ++ B) ++ List.replicate (L - 1 - U.length - 1 - B.length) 0)) =
      (0 :: (U ++ [B.length])) ++ (B ++ List.replicate (L - 1 - U.length - 1 - B.length) 0) by
        simp,
    Assn.list_append ob (0 :: (U ++ [B.length])),
    show ob + (0 :: (U ++ [B.length])).length = ob + (U.length + 1) + 1 by simp; wr_omega]

private lemma set_cons_append_last (U : List ℕ) (r : ℕ) :
    (0 :: (U ++ [0])).set (U.length + 1) r = 0 :: (U ++ [r]) := by
  rw [List.set_cons_succ, List.set_append_right _ _ (by simp)]
  simp

/-- Write the bags of `G` for all bags of `G / M`. -/
wram_def ucBags (bg : ℕ) (c, f1, f2, dd, K, ob, rv) {
  p := 1
  q := 1
  for t in 0 .. K {
    l := mem[dd + p]
    r := bg(c, f1, f2, dd + p + 1, l, ob + q + 1)
    mem[ob + q] := r
    p := p + l + 1
    q := q + r + 1
    l := 0
    r := 0
  }
  mem[ob] := K
  mem[rv] := p
  return q
}

/-- The argument of `ucBags`: the map `π = pl`, the number `n'` of vertices of `G / M`, the bags
`ls`, the words `E` after them in the store, the size `L` of the output area, and the old value
`v0` of the cell `rv`. -/
structure UcBagsArg where
  pl : List ℕ
  n' : ℕ
  ls : List (List ℕ)
  E : List ℕ
  L : ℕ
  v0 : ℕ

/-- The spec of `ucBags`. The cell `rv` gets the length of `encLists ls`, the position of `E`. -/
def ucBagsSpec (w : ℕ) : Spec UcBagsArg where
  pre := fun x args => ⨆ (c : ℕ) (f1 : ℕ) (f2 : ℕ) (dd : ℕ) (ob : ℕ) (rv : ℕ),
    ⌜args = [c, f1, f2, dd, x.ls.length, ob, rv] ∧ (∀ b ∈ x.ls, ∀ y ∈ b, y < x.n') ∧
      2 * (encLists x.ls).length ≤ x.L ∧ ob + x.L < 2 ^ w ∧
      dd + (encLists x.ls ++ x.E).length < 2 ^ w ∧ c + x.n' < 2 ^ w ∧ f1 + x.n' < 2 ^ w ∧
      f2 + x.n' < 2 ^ w ∧ rv + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list c (ucCnt x.pl x.n' x.pl.length) * Assn.list f1 (ucF1 x.pl x.n' x.pl.length) *
      Assn.list f2 (ucF2 x.pl x.n' x.pl.length) * Assn.list dd (encLists x.ls ++ x.E) *
      Assn.list ob (List.replicate x.L 0) * Assn.list rv [x.v0]
  post := fun x args r => ⨆ (c : ℕ) (f1 : ℕ) (f2 : ℕ) (dd : ℕ) (ob : ℕ) (rv : ℕ),
    ⌜args = [c, f1, f2, dd, x.ls.length, ob, rv] ∧
      r = (encLists (x.ls.map (uncBag x.pl x.pl.length))).length⌝ *
    Assn.list c (ucCnt x.pl x.n' x.pl.length) * Assn.list f1 (ucF1 x.pl x.n' x.pl.length) *
      Assn.list f2 (ucF2 x.pl x.n' x.pl.length) * Assn.list dd (encLists x.ls ++ x.E) *
      Assn.list ob (encLists (x.ls.map (uncBag x.pl x.pl.length)) ++
        List.replicate (x.L - (encLists (x.ls.map (uncBag x.pl x.pl.length))).length) 0) *
      Assn.list rv [(encLists x.ls).length]

set_option maxHeartbeats 2000000 in
theorem ucBags_meets {w : ℕ} {p : Program} {f bg : ℕ} (hp : p.procs[f]? = some (ucBags bg))
    (hbg : Meets w p bg ((ucBagSpec w).withCost fun x _ => 70 * x.b.length + 30)) :
    Meets w p f ((ucBagsSpec w).withCost fun x _ => 120 * (encLists x.ls).length + 40) := by
  sep_enter x with hls hL hob hdd hc hf1 hf2 hrv hw1
  have hEl : (encLists x.ls).length = 1 + (x.ls.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hOut := length_encLists_map_uncBag_le x.pl x.pl.length x.ls
  have hKf := length_le_flatMap_encList x.ls
  sep_apply (show Assn.list ob (List.replicate x.L 0) =
    Assn.list ob (0 :: ((((x.ls.take 0).map (uncBag x.pl x.pl.length)).flatMap encList) ++
      List.replicate (x.L - 1 -
        (((x.ls.take 0).map (uncBag x.pl x.pl.length)).flatMap encList).length) 0)) by
      simp only [List.take_zero, List.map_nil, List.flatMap_nil, List.nil_append, List.length_nil,
        Nat.sub_zero]
      rw [← List.replicate_succ, show x.L - 1 + 1 = x.L by wr_omega])
  sep_step
  sep_step
  sep_for fun t => ⟨[c, f1, f2, dd, x.ls.length, ob, rv,
      1 + ((x.ls.take t).flatMap encList).length,
      1 + (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length, t, 0, 0],
    t ≤ x.ls.length,
    110 * ((x.ls.flatMap encList).length - ((x.ls.take t).flatMap encList).length) + 20,
    [Assn.list c (ucCnt x.pl x.n' x.pl.length), Assn.list f1 (ucF1 x.pl x.n' x.pl.length),
      Assn.list f2 (ucF2 x.pl x.n' x.pl.length), Assn.list dd (encLists x.ls ++ x.E),
      Assn.list ob (0 :: ((((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList) ++
        List.replicate (x.L - 1 -
          (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length) 0)),
      Assn.list rv [x.v0]]⟩
  · have ht : t < x.ls.length := by wr_omega
    have hsplit := encLists_split x.ls ht x.E
    have hPs := length_flatMap_encList_take_succ x.ls ht
    have hPle := length_flatMap_encList_take_le x.ls (t + 1)
    have hidx : 1 + ((x.ls.take t).flatMap encList).length <
        ((x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length])) ++ x.ls[t] ++
          ((x.ls.drop (t + 1)).flatMap encList ++ x.E)).length := by
      simp only [List.length_append, List.length_cons]; wr_omega
    have hread : ((x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length])) ++ x.ls[t] ++
          ((x.ls.drop (t + 1)).flatMap encList ++ x.E))[1 + ((x.ls.take t).flatMap encList).length]
          = x.ls[t].length := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      exact getElem_cons_append_last _ _ _ _
    have hbt : ∀ y ∈ x.ls[t], y < x.n' := hls _ (List.getElem_mem ht)
    have hU := length_encLists_map_uncBag_le x.pl x.pl.length (x.ls.take t)
    have htk : (x.ls.take t).length = t := by simp; wr_omega
    rw [htk] at hU
    have hub := length_uncBag_le x.pl x.pl.length x.ls[t]
    have hUs : ((x.ls.take (t + 1)).map (uncBag x.pl x.pl.length)).flatMap encList =
        (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList ++
          [(uncBag x.pl x.pl.length x.ls[t]).length]) ++ uncBag x.pl x.pl.length x.ls[t] := by
      rw [List.take_succ_eq_append_getElem ht, List.map_append, List.flatMap_append]
      simp [encList]
    have hUl : (((x.ls.take (t + 1)).map (uncBag x.pl x.pl.length)).flatMap encList).length =
        (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length +
          (uncBag x.pl x.pl.length x.ls[t]).length + 1 := by
      rw [hUs]; simp; wr_omega
    have hAl : (x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length])).length =
        1 + ((x.ls.take t).flatMap encList).length + 1 := by simp; wr_omega
    have hALL : (x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length]) ++ x.ls[t] ++
        ((x.ls.drop (t + 1)).flatMap encList ++ x.E)).length = (encLists x.ls ++ x.E).length := by
      rw [← hsplit]
    have hL1 : 1 + 2 * x.ls[t].length ≤ x.L - 1 -
        (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length - 1 := by wr_omega
    have hob1 : ob + 1 + (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length + 1 +
        (x.L - 1 - (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length - 1) <
        2 ^ w := by wr_omega
    rw [hsplit]
    sep_step
    rw [hread] at hl
    subst hl
    sep_apply (show Assn.list ob (0 :: (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap
        encList ++ List.replicate (x.L - 1 -
          (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length) 0)) =
        Assn.list ob (0 :: (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList ++ [0])) *
        Assn.list (ob + (1 + (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap
          encList).length) + 1) (List.replicate (x.L - 1 -
            (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length - 1) 0) by
      obtain ⟨k, hk⟩ : ∃ k, x.L - 1 -
          (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (by wr_omega)).symm⟩
      rw [hk, Nat.add_sub_cancel, List.replicate_succ,
        show ∀ (U R : List ℕ), (0 :: (U ++ 0 :: R)) = (0 :: (U ++ [0])) ++ R from fun U R => by simp,
        Assn.list_append]
      congr 2
      simp; wr_omega)
    sep_step from (⟨x.pl, x.n', x.ls.length :: ((x.ls.take t).flatMap encList ++ [x.ls[t].length]),
      x.ls[t], (x.ls.drop (t + 1)).flatMap encList ++ x.E, x.L - 1 -
        (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length - 1⟩ : UcBagArg)
    obtain rfl : dd_1 = dd := by
      simp only [List.length_append, List.length_singleton] at h_3; wr_omega
    sep_step
    rw [hr, show 1 + (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length =
      (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length + 1 by wr_omega,
      set_cons_append_last]
    have jb : Assn.list ob (0 :: (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList ++
          [(uncBag x.pl x.pl.length x.ls[t]).length])) *
        Assn.list (ob + ((((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length + 1)
          + 1) (uncBag x.pl x.pl.length x.ls[t] ++ List.replicate (x.L - 1 -
            (((x.ls.take t).map (uncBag x.pl x.pl.length)).flatMap encList).length - 1 -
              (uncBag x.pl x.pl.length x.ls[t]).length) 0) =
        Assn.list ob (0 :: (((x.ls.take (t + 1)).map (uncBag x.pl x.pl.length)).flatMap encList ++
          List.replicate (x.L - 1 -
            (((x.ls.take (t + 1)).map (uncBag x.pl x.pl.length)).flatMap encList).length) 0)) := by
      rw [hUs]; exact uc_join_out ob x.L _ _
    sep_apply jb
    rw [← hsplit]
    sep_step
    sep_step
    sep_step
    sep_step
  · rw [List.take_length]
    have e : x.ls.length :: (((x.ls.map (uncBag x.pl
        x.pl.length)).flatMap encList) ++ List.replicate (x.L - 1 - ((x.ls.map (uncBag x.pl
          x.pl.length)).flatMap encList).length) 0) =
        encLists (x.ls.map (uncBag x.pl x.pl.length)) ++
          List.replicate (x.L - (encLists (x.ls.map (uncBag x.pl x.pl.length))).length) 0 := by
      simp only [encLists, List.cons_append, List.length_cons, List.length_map]
      congr 3
      wr_omega
    sep_step
    sep_step
    have e2 : 1 + ((x.ls.map (uncBag x.pl x.pl.length)).flatMap encList).length =
        (encLists (x.ls.map (uncBag x.pl x.pl.length))).length := by
      simp only [encLists, List.length_cons]; wr_omega
    rw [List.set_cons_zero, e, List.set_cons_zero, show 1 + (x.ls.flatMap encList).length =
      (encLists x.ls).length by simp [encLists]; wr_omega]
    rw [e2]
    sep_step

end MinorDecomp
