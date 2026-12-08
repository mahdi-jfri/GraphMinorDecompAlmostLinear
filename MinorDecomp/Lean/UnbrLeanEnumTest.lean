module

public import MinorDecomp.Lean.UnbrLeanEnumMark
import MinorDecomp.Wram.FastArithHook

/-!
# The parts of the test of a candidate pair (for Korhonen, Lemma 15.17)

The test of a pair `(D, R)` in the proof of Lemma 15.17 (`lem:compwelstrucleanwit`) checks the
conditions of `WSAccept`. Besides `|N(C)|` and `|bag(t) ∩ N(C)|`
(`MinorDecomp/Lean/UnbrLeanEnumMark.lean`), it needs three more numbers, which the programs of this
file compute, for `C = D \ R` given by the list `Dl` of `D` and the state array `wsSt n D R`.

* `wsCx` returns `|X ∩ C|` for the set `X` given by its marks.
* `wsHasC` tells whether a vertex `x` has a neighbour in `C`, and `wsRchk` whether each vertex of
  `R` has one, that is, whether `R ⊆ N(C)`.
* `wsWrite` writes the vertices of `C` into an output array and returns `|C|`.

Each takes `O(s²)` steps when `|D| < s` and the vertices of `D` have degree `< s`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

lemma card_wsPre_le (Dl : List ℕ) (R : Finset ℕ) (i : ℕ) : (wsPre Dl R i).card ≤ i :=
  (Finset.card_le_card Finset.sdiff_subset).trans
    ((List.toFinset_card_le _).trans (List.length_take_le _ _))

/-- The state of a vertex `v ∈ D` is `2` exactly when `v ∈ R`. -/
lemma wsSt_eq_two_iff {D R : Finset ℕ} {v : ℕ} :
    (if v ∈ R then 2 else if v ∈ D then 1 else 0) = 2 ↔ v ∈ R := by
  split_ifs with h1 h2 <;> simp_all

lemma getElem_notMem_take {Dl : List ℕ} (hnd : Dl.Nodup) {i : ℕ} (hi : i < Dl.length) :
    Dl[i] ∉ Dl.take i := by
  intro h
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at hji
  simp only [List.length_take] at hj
  have := (List.Nodup.getElem_inj_iff hnd).mp hji
  wr_omega

lemma getElem_notMem_wsPre {Dl : List ℕ} (hnd : Dl.Nodup) {R : Finset ℕ} {i : ℕ}
    (hi : i < Dl.length) : Dl[i] ∉ wsPre Dl R i := fun h =>
  getElem_notMem_take hnd hi (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)

lemma card_inter_insert_ite {X S : Finset ℕ} {x : ℕ} (hx : x ∉ S) :
    (X ∩ insert x S).card = (X ∩ S).card + if x ∈ X then 1 else 0 := by
  split_ifs with h
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem
      (fun h' => hx (Finset.mem_inter.mp h').2)]
  · rw [Finset.inter_insert_of_notMem h, Nat.add_zero]

lemma mem_D_of_mem {Dl : List ℕ} {i : ℕ} (hi : i < Dl.length) : Dl[i] ∈ Dl.toFinset :=
  List.mem_toFinset.mpr (List.getElem_mem hi)

/-! ## `|X ∩ C|` -/

/-- Count the vertices of state `1` among the first `a` entries at `dP` whose cell at `xm` is
`1`. -/
wram_def wsCx (st, xm, dP, a) {
  cnt := 0
  for i in 0 .. a {
    if mem[st + mem[dP + i]] == 1 {
      cnt := cnt + mem[xm + mem[dP + i]]
    }
  }
  return cnt
}

/-- `wsCx` returns `|X ∩ (D \ R)|`, for `D` given by the list `Dl` without repeats, a prefix of
`buf`. -/
def wsCxSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ × List ℕ × Finset ℕ) where
  pre := fun (n, X, Dl, buf, R) args => ⨆ (st : ℕ) (xm : ℕ) (dP : ℕ),
    ⌜args = [st, xm, dP, Dl.length] ∧ (∀ u ∈ Dl, u < n) ∧ Dl.Nodup ∧ Dl <+: buf ∧ 2 < 2 ^ w⌝ *
    Assn.list st (wsSt n Dl.toFinset R) * Assn.list xm (wsMarks n X) * Assn.list dP buf
  post := fun (n, X, Dl, buf, R) args r => ⨆ (st : ℕ) (xm : ℕ) (dP : ℕ),
    ⌜args = [st, xm, dP, Dl.length] ∧ r = (X ∩ (Dl.toFinset \ R)).card⌝ *
    Assn.list st (wsSt n Dl.toFinset R) * Assn.list xm (wsMarks n X) * Assn.list dP buf

theorem wsCx_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wsCx) :
    Meets w p f ((wsCxSpec w).withCost fun x _ => 30 * x.2.2.1.length + 20) := by
  sep_enter ⟨n, X, Dl, buf, R⟩ with hDn hnd hpre hw
  sep_step
  have hc0 : (X ∩ wsPre Dl R 0).card = 0 := by
    rw [wsPre_zero, Finset.inter_empty, Finset.card_empty]
  have hlen := hpre.length_le
  sep_for fun i => ⟨[st, xm, dP, Dl.length, (X ∩ wsPre Dl R i).card, i], i ≤ Dl.length,
    20 * (Dl.length - i) + 3,
    [Assn.list st (wsSt n Dl.toFinset R), Assn.list xm (wsMarks n X), Assn.list dP buf]⟩
  · have hb : buf[i]'(by wr_omega) = Dl[i] := (hpre.getElem hhi).symm
    have hu : Dl[i] < n := hDn _ (List.getElem_mem hhi)
    have hci : (X ∩ wsPre Dl R (i + 1)).card ≤ i + 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (card_wsPre_le Dl R (i + 1))
    rw [wsPre_succ hhi] at hci ⊢
    sep_step
    · rw [getElem_wsSt, hb] at hcond
      have hC := wsSt_eq_one_iff.mp hcond
      rw [ite_eq_right (Finset.mem_sdiff.mp hC).2] at hci ⊢
      rw [card_inter_insert_ite (getElem_notMem_wsPre hnd hhi)] at hci ⊢
      sep_step
      all_goals rw [getElem_wsMarks, hb] at *
      all_goals (generalize (if Dl[i] ∈ X then 1 else 0) = e at *; wr_omega)
    · rw [getElem_wsSt, hb] at hcond
      have hR : Dl[i] ∈ R := by
        by_contra h
        exact hcond (wsSt_eq_one_iff.mpr (Finset.mem_sdiff.mpr ⟨mem_D_of_mem hhi, h⟩))
      rw [ite_eq_left hR]
      sep_run
  · rw [wsPre_length]
    sep_run

/-! ## `R ⊆ N(C)` -/

/-- Return `ok` if `x` has a neighbour of state `1`, and `0` otherwise. -/
wram_def wsHasC (o, nb, st, x, ok) {
  lo := mem[o + x]
  hi := mem[o + x + 1]
  for j in lo .. hi {
    if mem[st + mem[nb + j]] == 1 { return ok }
  }
  return 0
}

/-- `wsHasC` tells whether `x` has a neighbour in `D \ R`. -/
def wsHasCSpec : Spec (ℕ × (ℕ → List ℕ) × Finset ℕ × Finset ℕ × ℕ × ℕ) where
  pre := fun (n, N, D, R, x, ok) args => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ),
    ⌜args = [o, nb, st, x, ok] ∧ x < n ∧ (∀ u < n, ∀ y ∈ N u, y < n)⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n D R)
  post := fun (n, N, D, R, x, ok) args r => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ),
    ⌜args = [o, nb, st, x, ok] ∧ r = if ∃ y ∈ N x, y ∈ D \ R then ok else 0⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n D R)

theorem wsHasC_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wsHasC) :
    Meets w p f (wsHasCSpec.withCost fun x _ => 25 * (x.2.1 x.2.2.2.2.1).length + 30) := by
  sep_enter ⟨n, N, D, R, x, ok⟩ with hx hNn
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[x]'(by wr_omega) = start N x := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[x + 1]'(by wr_omega) = start N x + (N x).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have h0 : ∀ y ∈ (N x).take (start N x - start N x), y ∉ D \ R := by simp
  sep_for fun j => ⟨[o, nb, st, x, ok, start N x, start N x + (N x).length, j],
    start N x ≤ j ∧ ∀ y ∈ (N x).take (j - start N x), y ∉ D \ R,
    15 * (start N x + (N x).length - j) + 3,
    [Assn.list o (offsets n N), Assn.list nb (targets n N), Assn.list st (wsSt n D R)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N x + r := ⟨j - start N x, by wr_omega⟩
    have hr : r < (N x).length := by wr_omega
    rw [Nat.add_sub_cancel_left] at hinv_1
    rw [show start N x + r + 1 - start N x = r + 1 by wr_omega]
    have hlt := length_targets n N
    have hsu := start_succ N x
    have hsn := start_mono N (show x + 1 ≤ n by wr_omega)
    have hTg : (targets n N)[start N x + r]'(by wr_omega) = (N x)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hx hr, List.getD_eq_getElem _ _ hr]
    have hy : (N x)[r] < n := hNn x hx _ (List.getElem_mem hr)
    sep_step
    · rw [getElem_wsSt, hTg] at hcond
      have hC := wsSt_eq_one_iff.mp hcond
      have hex : ∃ y ∈ N x, y ∈ D \ R := ⟨_, List.getElem_mem hr, hC⟩
      sep_apply (adj_eq o nb n N)
      sep_run
      rw [ite_eq_left hex]
    · rw [getElem_wsSt, hTg] at hcond
      have hC : (N x)[r] ∉ D \ R := fun h => hcond (wsSt_eq_one_iff.mpr h)
      sep_run
      intro y hy'
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some] at hy'
      rcases List.mem_append.mp hy' with h | h
      · exact hinv_1 y h
      · rw [List.mem_singleton.mp h]; exact hC
  · have hall : ¬ ∃ y ∈ N x, y ∈ D \ R := by
      rintro ⟨y, hy, hyC⟩
      rw [show start N x + (N x).length - start N x = (N x).length by wr_omega,
        List.take_length] at hinv_1
      exact hinv_1 y hy hyC
    sep_apply (adj_eq o nb n N)
    sep_run
    rw [ite_eq_right hall]

/-- `1` if each vertex of `L` in `R` has a neighbour in `D \ R`, and `0` otherwise. -/
def wsRok (N : ℕ → List ℕ) (D R : Finset ℕ) (L : List ℕ) : ℕ :=
  if ∀ x ∈ L, x ∈ R → ∃ y ∈ N x, y ∈ D \ R then 1 else 0

lemma wsRok_nil (N : ℕ → List ℕ) (D R : Finset ℕ) : wsRok N D R [] = 1 := by
  simp [wsRok]

lemma wsRok_append_of_mem {N : ℕ → List ℕ} {D R : Finset ℕ} {L : List ℕ} {x : ℕ} (hx : x ∈ R) :
    wsRok N D R (L ++ [x]) = if ∃ y ∈ N x, y ∈ D \ R then wsRok N D R L else 0 := by
  unfold wsRok
  by_cases h : ∃ y ∈ N x, y ∈ D \ R
  · rw [ite_eq_left h]
    congr 1
    apply propext
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · exact fun H z hz => H z (Or.inl hz)
    · rintro H z (hz | rfl) hzR
      · exact H z hz hzR
      · exact h
  · rw [ite_eq_right h, ite_eq_right]
    intro H
    exact h (H x (List.mem_append_right _ (List.mem_singleton_self x)) hx)

lemma wsRok_append_of_notMem {N : ℕ → List ℕ} {D R : Finset ℕ} {L : List ℕ} {x : ℕ}
    (hx : x ∉ R) : wsRok N D R (L ++ [x]) = wsRok N D R L := by
  unfold wsRok
  congr 1
  apply propext
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · exact fun H z hz => H z (Or.inl hz)
  · rintro H z (hz | rfl) hzR
    · exact H z hz hzR
    · exact absurd hzR hx

lemma wsRok_le_one (N : ℕ → List ℕ) (D R : Finset ℕ) (L : List ℕ) : wsRok N D R L ≤ 1 := by
  unfold wsRok; split_ifs <;> wr_omega

/-- Return `1` if each vertex of state `2` among the first `a` entries at `dP` has a neighbour
of state `1`, and `0` otherwise. -/
wram_def wsRchk (hc : ℕ) (o, nb, st, dP, a) {
  ok := 1
  for i in 0 .. a {
    if mem[st + mem[dP + i]] == 2 {
      ok := hc(o, nb, st, mem[dP + i], ok)
      skip
    }
  }
  return ok
}

/-- `wsRchk` tells whether each vertex of `R` in the list `Dl` (a prefix of `buf`) has a
neighbour in `D \ R`. -/
def wsRchkSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ × List ℕ × Finset ℕ) where
  pre := fun (n, N, s, Dl, buf, R) args => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (dP : ℕ),
    ⌜args = [o, nb, st, dP, Dl.length] ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧ (∀ u ∈ Dl, u < n) ∧
      (∀ u ∈ Dl, (N u).length < s) ∧ Dl <+: buf ∧ 2 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list dP buf
  post := fun (n, N, _s, Dl, buf, R) args r => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (dP : ℕ),
    ⌜args = [o, nb, st, dP, Dl.length] ∧ r = wsRok N Dl.toFinset R Dl⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list dP buf

theorem wsRchk_meets {w : ℕ} {p : Program} {f hc : ℕ} (hp : p.procs[f]? = some (wsRchk hc))
    (hhc : Meets w p hc (wsHasCSpec.withCost fun x _ => 25 * (x.2.1 x.2.2.2.2.1).length + 30)) :
    Meets w p f ((wsRchkSpec w).withCost fun x _ => x.2.2.2.1.length * (25 * x.2.2.1 + 50) + 20) := by
  sep_enter ⟨n, N, s, Dl, buf, R⟩ with hNn hDn hDs hpre hw
  sep_step
  have hc0 : wsRok N Dl.toFinset R (Dl.take 0) = 1 := by rw [List.take_zero, wsRok_nil]
  have hlen := hpre.length_le
  sep_for fun i => ⟨[o, nb, st, dP, Dl.length, wsRok N Dl.toFinset R (Dl.take i), i],
    i ≤ Dl.length, (25 * s + 40) * (Dl.length - i) + 3,
    [Assn.adj o nb n N, Assn.list st (wsSt n Dl.toFinset R), Assn.list dP buf]⟩
  · have hb : buf[i]'(by wr_omega) = Dl[i] := (hpre.getElem hhi).symm
    have hu : Dl[i] < n := hDn _ (List.getElem_mem hhi)
    have hus : (N Dl[i]).length < s := hDs _ (List.getElem_mem hhi)
    have hle := wsRok_le_one N Dl.toFinset R (Dl.take i)
    rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    sep_step
    · rw [getElem_wsSt, hb] at hcond
      have hR := wsSt_eq_two_iff.mp hcond
      rw [wsRok_append_of_mem hR]
      sep_step from (n, N, Dl.toFinset, R, Dl[i], wsRok N Dl.toFinset R (Dl.take i))
      sep_run
    · rw [getElem_wsSt, hb] at hcond
      have hR : Dl[i] ∉ R := fun h => hcond (wsSt_eq_two_iff.mpr h)
      rw [wsRok_append_of_notMem hR]
      sep_run
  · rw [List.take_length]
    sep_run

/-! ## Writing `C` -/

/-- The output array after writing the vertices of `L` outside `R` over the first cells of
`ob`. -/
def wsOut (L : List ℕ) (R : Finset ℕ) (ob : List ℕ) : List ℕ :=
  L.filter (fun x => x ∉ R) ++ ob.drop (L.filter (fun x => x ∉ R)).length

lemma length_wsOut {L : List ℕ} {R : Finset ℕ} {ob : List ℕ}
    (h : (L.filter (fun x => x ∉ R)).length ≤ ob.length) : (wsOut L R ob).length = ob.length := by
  simp only [wsOut, List.length_append, List.length_drop]; wr_omega

lemma wsOut_nil (R : Finset ℕ) (ob : List ℕ) : wsOut [] R ob = ob := by
  simp [wsOut]

lemma wsOut_append_of_notMem {L : List ℕ} {R : Finset ℕ} {ob : List ℕ} {x : ℕ} (hx : x ∉ R)
    (h : (L.filter (fun x => x ∉ R)).length < ob.length) :
    (wsOut L R ob).set (L.filter (fun x => x ∉ R)).length x = wsOut (L ++ [x]) R ob := by
  unfold wsOut
  rw [List.filter_append, List.filter_singleton]
  simp only [hx, decide_true, not_false_eq_true, Bool.cond_true, List.length_append,
    List.length_singleton]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  obtain ⟨y, ys, hys⟩ : ∃ y ys, ob.drop (L.filter (fun x => x ∉ R)).length = y :: ys := by
    cases hc : ob.drop (L.filter (fun x => x ∉ R)).length with
    | nil => rw [List.drop_eq_nil_iff] at hc; wr_omega
    | cons y ys => exact ⟨y, ys, rfl⟩
  rw [hys, List.set_cons_zero, ← List.drop_drop, hys, List.drop_one, List.tail_cons,
    List.append_assoc, List.singleton_append]

lemma wsOut_append_of_mem {L : List ℕ} {R : Finset ℕ} {ob : List ℕ} {x : ℕ} (hx : x ∈ R) :
    wsOut (L ++ [x]) R ob = wsOut L R ob := by
  unfold wsOut
  rw [List.filter_append, List.filter_singleton]
  simp [hx]

lemma length_filter_take_le (L : List ℕ) (R : Finset ℕ) (i : ℕ) :
    ((L.take i).filter (fun x => x ∉ R)).length ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- Write the vertices of state `1` among the first `a` entries at `dP` into the cells from `ob`
on, and return their number. -/
wram_def wsWrite (st, dP, ob, a) {
  cnt := 0
  for i in 0 .. a {
    if mem[st + mem[dP + i]] == 1 {
      mem[ob + cnt] := mem[dP + i]
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- `wsWrite` writes the list of the vertices of `Dl` outside `R` at `ob`. -/
def wsWriteSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, Dl, buf, R, ob) args => ⨆ (st : ℕ) (dP : ℕ) (obP : ℕ),
    ⌜args = [st, dP, obP, Dl.length] ∧ (∀ u ∈ Dl, u < n) ∧ Dl <+: buf ∧
      Dl.length ≤ ob.length ∧ 2 < 2 ^ w⌝ *
    Assn.list st (wsSt n Dl.toFinset R) * Assn.list dP buf * Assn.list obP ob
  post := fun (n, Dl, buf, R, ob) args r => ⨆ (st : ℕ) (dP : ℕ) (obP : ℕ),
    ⌜args = [st, dP, obP, Dl.length] ∧ r = (Dl.filter (fun x => x ∉ R)).length⌝ *
    Assn.list st (wsSt n Dl.toFinset R) * Assn.list dP buf * Assn.list obP (wsOut Dl R ob)

theorem wsWrite_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wsWrite) :
    Meets w p f ((wsWriteSpec w).withCost fun x _ => 35 * x.2.1.length + 20) := by
  sep_enter ⟨n, Dl, buf, R, ob⟩ with hDn hpre hob hw
  sep_step
  have hc0 : ((Dl.take 0).filter (fun x => x ∉ R)).length = 0 := by simp
  sep_apply (show Assn.list obP ob = Assn.list obP (wsOut (Dl.take 0) R ob) by
    rw [List.take_zero, wsOut_nil])
  have hlen := hpre.length_le
  sep_for fun i => ⟨[st, dP, obP, Dl.length, ((Dl.take i).filter (fun x => x ∉ R)).length, i],
    i ≤ Dl.length, 25 * (Dl.length - i) + 3,
    [Assn.list st (wsSt n Dl.toFinset R), Assn.list dP buf,
      Assn.list obP (wsOut (Dl.take i) R ob)]⟩
  · have hb : buf[i]'(by wr_omega) = Dl[i] := (hpre.getElem hhi).symm
    have hu : Dl[i] < n := hDn _ (List.getElem_mem hhi)
    have hci := length_filter_take_le Dl R i
    have hlo := length_wsOut (L := Dl.take i) (R := R) (ob := ob) (by wr_omega)
    rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    sep_step
    · rw [getElem_wsSt, hb] at hcond
      have hC := wsSt_eq_one_iff.mp hcond
      have hR := (Finset.mem_sdiff.mp hC).2
      have hf : ((Dl.take i ++ [Dl[i]]).filter (fun x => x ∉ R)).length =
          ((Dl.take i).filter (fun x => x ∉ R)).length + 1 := by
        rw [List.filter_append, List.filter_singleton]; simp [hR]
      rw [hf, ← wsOut_append_of_notMem hR (by wr_omega)]
      sep_step
      rw [hb]
      sep_run
    · rw [getElem_wsSt, hb] at hcond
      have hR : Dl[i] ∈ R := by
        by_contra h
        exact hcond (wsSt_eq_one_iff.mpr (Finset.mem_sdiff.mpr ⟨mem_D_of_mem hhi, h⟩))
      have hf : ((Dl.take i ++ [Dl[i]]).filter (fun x => x ∉ R)).length =
          ((Dl.take i).filter (fun x => x ∉ R)).length := by
        rw [List.filter_append, List.filter_singleton]; simp [hR]
      rw [hf, wsOut_append_of_mem hR]
      sep_run
  · rw [List.take_length]
    sep_run

end MinorDecomp
