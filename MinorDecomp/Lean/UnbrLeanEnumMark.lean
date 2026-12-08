module

public import MinorDecomp.Lean.UnbrLeanEnumMath
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Marking the neighbourhood of a candidate set (for Korhonen, Lemma 15.17)

The test of a pair `(D, R)` in the proof of Lemma 15.17 (`lem:compwelstrucleanwit`) needs `|N(C)|`
and `|bag(t) ∩ N(C)|` for `C = D \ R`. The programs of this file compute them with a scratch array
of marks, in `O(s²)` steps, since `C` has fewer than `s` vertices and each of them has degree `< s`.

The graph is given by adjacency arrays of the lists `N u`, the set `D` by the list `Dl` of its
vertices, and the state of each vertex by the array `wsSt n D R`, with `2` on `R`, `1` on
`D \ R` and `0` elsewhere.

* `wsNbrMark` marks the neighbours of one vertex `u` outside `C`, and `wsMarkAll` does this for
  all `u ∈ C`. It returns `|N(C)|` and leaves the marks of `N(C)`.
* `wsNbrClear` clears the marks of the neighbours of one vertex `u`, and adds up the marks of
  `bag(t)` that it clears. `wsClearAll` does this for all `u ∈ C`. It returns `|bag(t) ∩ N(C)|`
  and leaves the array of marks zero.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Arrays of marks and states -/

/-- The array of `n` cells with `1` on `M` and `0` elsewhere. -/
def wsMarks (n : ℕ) (M : Finset ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ M then 1 else 0

/-- The state array: `2` on `R`, `1` on `D \ R`, and `0` elsewhere. -/
def wsSt (n : ℕ) (D R : Finset ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ R then 2 else if v ∈ D then 1 else 0

/-- The vertices among the first `i` entries of `Dl` that are not in `R`. -/
def wsPre (Dl : List ℕ) (R : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (Dl.take i).toFinset \ R

/-- The union of the lists `N u` over `u ∈ U`. -/
def wsNB (N : ℕ → List ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.biUnion fun u => (N u).toFinset

@[sep_len] lemma length_wsMarks (n : ℕ) (M : Finset ℕ) : (wsMarks n M).length = n := by
  simp [wsMarks]

@[sep_len] lemma length_wsSt (n : ℕ) (D R : Finset ℕ) : (wsSt n D R).length = n := by
  simp [wsSt]

lemma getElem_wsMarks {n : ℕ} {M : Finset ℕ} {v : ℕ} (hv : v < (wsMarks n M).length) :
    (wsMarks n M)[v] = if v ∈ M then 1 else 0 := by
  simp [wsMarks]

lemma getElem_wsSt {n : ℕ} {D R : Finset ℕ} {v : ℕ} (hv : v < (wsSt n D R).length) :
    (wsSt n D R)[v] = if v ∈ R then 2 else if v ∈ D then 1 else 0 := by
  simp [wsSt]

lemma wsMarks_empty (n : ℕ) : wsMarks n ∅ = List.replicate n 0 := by
  simp [wsMarks, List.map_const']

lemma wsMarks_set_one {n : ℕ} {M : Finset ℕ} {x : ℕ} :
    (wsMarks n M).set x 1 = wsMarks n (insert x M) := by
  apply List.ext_getElem (by simp [length_wsMarks])
  intro v h1 h2
  simp only [List.getElem_set, wsMarks, List.getElem_map, List.getElem_range, Finset.mem_insert]
  split_ifs <;> simp_all

lemma wsMarks_set_zero {n : ℕ} {M : Finset ℕ} {x : ℕ} :
    (wsMarks n M).set x 0 = wsMarks n (M.erase x) := by
  apply List.ext_getElem (by simp [length_wsMarks])
  intro v h1 h2
  simp only [List.getElem_set, wsMarks, List.getElem_map, List.getElem_range, Finset.mem_erase]
  split_ifs <;> simp_all

/-- The state of a vertex `v` is `1` exactly when `v ∈ D \ R`. -/
lemma wsSt_eq_one_iff {D R : Finset ℕ} {v : ℕ} :
    (if v ∈ R then 2 else if v ∈ D then 1 else 0) = 1 ↔ v ∈ D \ R := by
  rw [Finset.mem_sdiff]
  split_ifs with h1 h2 <;> simp_all

lemma wsPre_zero (Dl : List ℕ) (R : Finset ℕ) : wsPre Dl R 0 = ∅ := by
  simp [wsPre]

lemma wsPre_succ {Dl : List ℕ} {R : Finset ℕ} {i : ℕ} (hi : i < Dl.length) :
    wsPre Dl R (i + 1) = if Dl[i] ∈ R then wsPre Dl R i else insert Dl[i] (wsPre Dl R i) := by
  unfold wsPre
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.toFinset_append]
  ext x
  split_ifs with h
  · simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_singleton]
    constructor
    · rintro ⟨h1 | rfl, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd h h2
    · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨h1 | rfl, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inr rfl, h⟩
      · exact ⟨Or.inl h1, h2⟩

lemma wsPre_length (Dl : List ℕ) (R : Finset ℕ) : wsPre Dl R Dl.length = Dl.toFinset \ R := by
  simp [wsPre]

lemma wsPre_subset_range {Dl : List ℕ} {R : Finset ℕ} {n : ℕ} (hD : ∀ u ∈ Dl, u < n) (i : ℕ) :
    wsPre Dl R i ⊆ Finset.range n := fun u hu => by
  have := List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
  exact Finset.mem_range.mpr (hD u this)

lemma wsNB_empty (N : ℕ → List ℕ) : wsNB N ∅ = ∅ := by
  simp [wsNB]

lemma wsNB_insert (N : ℕ → List ℕ) (U : Finset ℕ) (u : ℕ) :
    wsNB N (insert u U) = (N u).toFinset ∪ wsNB N U := by
  simp [wsNB, Finset.biUnion_insert]

/-- The neighbourhood `N(C)` from the lists. -/
lemma setNbr_eq_wsNB {G : Graph} {N : ℕ → List ℕ} (hN : G.IsAdjList N) (hG : G.IsValid)
    {C : Finset ℕ} (hC : C ⊆ Finset.range G.n) : G.setNbr C = wsNB N C \ C := by
  ext x
  rw [Graph.mem_setNbr hG, Finset.mem_sdiff, wsNB, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx, u, hu, hux⟩
    exact ⟨⟨u, hu, List.mem_toFinset.mpr (((hN u (Finset.mem_range.mp (hC hu))).2 x).mpr hux)⟩, hx⟩
  · rintro ⟨⟨u, hu, hux⟩, hx⟩
    exact ⟨hx, u, hu, ((hN u (Finset.mem_range.mp (hC hu))).2 x).mp (List.mem_toFinset.mp hux)⟩

/-- The set after `r + 1` neighbours of a list `L`: the entry `L[r]` is added unless it is in
`C`. -/
lemma union_take_succ_sdiff {M C : Finset ℕ} {L : List ℕ} {r : ℕ} (hr : r < L.length) :
    M ∪ ((L.take (r + 1)).toFinset \ C) =
      if L[r] ∈ C then M ∪ ((L.take r).toFinset \ C)
      else insert L[r] (M ∪ ((L.take r).toFinset \ C)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.toFinset_append]
  ext x
  split_ifs with h
  · simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_singleton]
    constructor
    · rintro (h0 | ⟨h1 | rfl, h2⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd h h2
    · rintro (h0 | ⟨h1, h2⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨Or.inl h1, h2⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro (h0 | ⟨h1 | rfl, h2⟩)
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inl rfl
    · rintro (rfl | h0 | ⟨h1, h2⟩)
      · exact Or.inr ⟨Or.inr rfl, h⟩
      · exact Or.inl h0
      · exact Or.inr ⟨Or.inl h1, h2⟩

/-! ## Marking the neighbours of one vertex -/

/-- Mark each neighbour `x ∉ C` of `u` (state `≠ 1`), and return the number of marked cells,
which starts at `cnt`. -/
wram_def wsNbrMark (o, nb, st, nm, u, cnt) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    if mem[st + mem[nb + j]] == 1 {
      skip
    } else {
      if mem[nm + mem[nb + j]] == 0 {
        mem[nm + mem[nb + j]] := 1
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

/-- `wsNbrMark` on the marks of `M`, for `C = D \ R`: it adds the neighbours of `u` outside `C`
to `M` and returns the size of the new set. -/
def wsNbrMarkSpec : Spec (ℕ × (ℕ → List ℕ) × Finset ℕ × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (n, N, D, R, M, u) args => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (nm : ℕ),
    ⌜args = [o, nb, st, nm, u, M.card] ∧ u < n ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧
      M ⊆ Finset.range n⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n D R) * Assn.list nm (wsMarks n M)
  post := fun (n, N, D, R, M, u) args r => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (nm : ℕ),
    ⌜args = [o, nb, st, nm, u, M.card] ∧ r = (M ∪ ((N u).toFinset \ (D \ R))).card⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n D R) *
      Assn.list nm (wsMarks n (M ∪ ((N u).toFinset \ (D \ R))))

theorem wsNbrMark_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wsNbrMark) :
    Meets w p f (wsNbrMarkSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.2).length + 30) := by
  sep_enter ⟨n, N, D, R, M, u⟩ with hu hNn hM
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[u]'(by wr_omega) = start N u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[u + 1]'(by wr_omega) = start N u + (N u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  sep_apply (show Assn.list nm (wsMarks n M) =
    Assn.list nm (wsMarks n (M ∪ (((N u).take (start N u - start N u)).toFinset \ (D \ R)))) by
      simp)
  sep_for fun j => ⟨[o, nb, st, nm, u,
      (M ∪ (((N u).take (j - start N u)).toFinset \ (D \ R))).card,
      start N u, start N u + (N u).length, j], start N u ≤ j,
    35 * (start N u + (N u).length - j) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N), Assn.list st (wsSt n D R),
      Assn.list nm (wsMarks n (M ∪ (((N u).take (j - start N u)).toFinset \ (D \ R))))]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N u + r := ⟨j - start N u, by wr_omega⟩
    have hr : r < (N u).length := by wr_omega
    rw [Nat.add_sub_cancel_left, show start N u + r + 1 - start N u = r + 1 by wr_omega,
      union_take_succ_sdiff hr]
    have hlt := length_targets n N
    have hsu := start_succ N u
    have hsn := start_mono N (show u + 1 ≤ n by wr_omega)
    have hT : (targets n N)[start N u + r]'(by wr_omega) = (N u)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr, List.getD_eq_getElem _ _ hr]
    have hx : (N u)[r] < n := hNn u hu _ (List.getElem_mem hr)
    generalize hS : M ∪ (((N u).take r).toFinset \ (D \ R)) = S
    have hSn : S ⊆ Finset.range n := by
      rw [← hS]
      refine Finset.union_subset hM fun y hy => Finset.mem_range.mpr (hNn u hu y ?_)
      exact List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
    have hcard := Finset.card_le_card hSn
    rw [Finset.card_range] at hcard
    sep_step
    · rw [getElem_wsSt, hT] at hcond
      rw [ite_eq_left (wsSt_eq_one_iff.mp hcond)]
      sep_run
    · rw [getElem_wsSt, hT] at hcond
      have hxC : (N u)[r] ∉ D \ R := fun h => hcond (wsSt_eq_one_iff.mpr h)
      rw [ite_eq_right hxC]
      sep_step
      · rw [getElem_wsMarks, hT] at hcond_1
        have hxS : (N u)[r] ∉ S := fun h => by simp [h] at hcond_1
        have hcS : (insert (N u)[r] S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
        have hlt2 : (insert (N u)[r] S).card ≤ n := by
          rw [← Finset.card_range n]
          exact Finset.card_le_card (Finset.insert_subset (Finset.mem_range.mpr hx) hSn)
        sep_step
        rw [wsMarks_set_one]
        sep_run
      · rw [getElem_wsMarks, hT] at hcond_1
        have hxS : (N u)[r] ∈ S := by
          by_contra h; simp [h] at hcond_1
        rw [Finset.insert_eq_of_mem hxS]
        sep_run
  · rw [show start N u + (N u).length - start N u = (N u).length by wr_omega, List.take_length]
    sep_apply (adj_eq o nb n N)
    sep_run

lemma wsNB_subset_range {N : ℕ → List ℕ} {n : ℕ} (hNn : ∀ x < n, ∀ y ∈ N x, y < n)
    {U : Finset ℕ} (hU : U ⊆ Finset.range n) : wsNB N U ⊆ Finset.range n := fun y hy => by
  obtain ⟨u, hu, hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_range.mpr (hNn u (Finset.mem_range.mp (hU hu)) y (List.mem_toFinset.mp hy))

/-- Adding a vertex `u` to `U` adds the neighbours of `u` outside `C` to `N(U) \ C`. -/
lemma wsNB_insert_sdiff (N : ℕ → List ℕ) (U C : Finset ℕ) (u : ℕ) :
    wsNB N (insert u U) \ C = (wsNB N U \ C) ∪ ((N u).toFinset \ C) := by
  rw [wsNB_insert, Finset.union_sdiff_distrib, Finset.union_comm]

/-! ## Marking `N(C)` -/

/-- Mark `N(C)` for the set `C` of the vertices of state `1` among the first `a` entries at `dP`,
and return `|N(C)|`. -/
wram_def wsMarkAll (mk : ℕ) (o, nb, st, nm, dP, a) {
  cnt := 0
  for i in 0 .. a {
    if mem[st + mem[dP + i]] == 1 {
      cnt := mk(o, nb, st, nm, mem[dP + i], cnt)
      skip
    }
  }
  return cnt
}

/-- `wsMarkAll` for the set `D` given by the list `Dl`, a prefix of the list `buf` at `dP`. It
starts with no marks and ends with the marks of `N(C)`, `C = D \ R`. -/
def wsMarkAllSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ × List ℕ × Finset ℕ) where
  pre := fun (n, N, s, Dl, buf, R) args => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (nm : ℕ) (dP : ℕ),
    ⌜args = [o, nb, st, nm, dP, Dl.length] ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧ (∀ u ∈ Dl, u < n) ∧
      (∀ u ∈ Dl, (N u).length < s) ∧ Dl <+: buf ∧ 2 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list nm (wsMarks n ∅) *
      Assn.list dP buf
  post := fun (n, N, _s, Dl, buf, R) args r => ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (nm : ℕ) (dP : ℕ),
    ⌜args = [o, nb, st, nm, dP, Dl.length] ∧
      r = (wsNB N (Dl.toFinset \ R) \ (Dl.toFinset \ R)).card⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) *
      Assn.list nm (wsMarks n (wsNB N (Dl.toFinset \ R) \ (Dl.toFinset \ R))) * Assn.list dP buf

theorem wsMarkAll_meets {w : ℕ} {p : Program} {f mk : ℕ} (hp : p.procs[f]? = some (wsMarkAll mk))
    (hmk : Meets w p mk (wsNbrMarkSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.2).length + 30)) :
    Meets w p f ((wsMarkAllSpec w).withCost fun x _ => x.2.2.2.1.length * (45 * x.2.2.1 + 60) + 20) := by
  sep_enter ⟨n, N, s, Dl, buf, R⟩ with hNn hDn hDs hpre hw
  sep_step
  have hP0 : (∅ : Finset ℕ) = wsNB N (wsPre Dl R 0) \ (Dl.toFinset \ R) := by
    rw [wsPre_zero, wsNB_empty, Finset.empty_sdiff]
  have hc0 : (wsNB N (wsPre Dl R 0) \ (Dl.toFinset \ R)).card = 0 := by rw [← hP0]; rfl
  rw [hP0]
  have hlen := hpre.length_le
  sep_for fun i => ⟨[o, nb, st, nm, dP, Dl.length,
      (wsNB N (wsPre Dl R i) \ (Dl.toFinset \ R)).card, i], i ≤ Dl.length,
    (45 * s + 50) * (Dl.length - i) + 3,
    [Assn.adj o nb n N, Assn.list st (wsSt n Dl.toFinset R),
      Assn.list nm (wsMarks n (wsNB N (wsPre Dl R i) \ (Dl.toFinset \ R))), Assn.list dP buf]⟩
  · have hb : buf[i]'(by wr_omega) = Dl[i] := (hpre.getElem hhi).symm
    have hu : Dl[i] < n := hDn _ (List.getElem_mem hhi)
    have hus : (N Dl[i]).length < s := hDs _ (List.getElem_mem hhi)
    have hMn : wsNB N (wsPre Dl R i) \ (Dl.toFinset \ R) ⊆ Finset.range n :=
      Finset.sdiff_subset.trans (wsNB_subset_range hNn (wsPre_subset_range hDn i))
    rw [wsPre_succ hhi]
    sep_step
    · rw [getElem_wsSt, hb] at hcond
      have hC := wsSt_eq_one_iff.mp hcond
      rw [ite_eq_right (Finset.mem_sdiff.mp hC).2, wsNB_insert_sdiff]
      sep_step from (n, N, Dl.toFinset, R, wsNB N (wsPre Dl R i) \ (Dl.toFinset \ R), Dl[i])
      sep_run
    · rw [getElem_wsSt, hb] at hcond
      have hR : Dl[i] ∈ R := by
        by_contra h
        exact hcond (wsSt_eq_one_iff.mpr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
          (List.getElem_mem hhi), h⟩))
      rw [ite_eq_left hR]
      sep_run
  · rw [wsPre_length]
    sep_run

/-! ## Clearing the marks of the neighbours of one vertex -/

/-- Clear the mark of each neighbour of `u`, and add `1` to `cnt` for each cleared cell whose
cell at `xm` is `1`. -/
wram_def wsNbrClear (o, nb, xm, nm, u, cnt) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    if mem[nm + mem[nb + j]] == 1 {
      mem[nm + mem[nb + j]] := 0
      cnt := cnt + mem[xm + mem[nb + j]]
    }
  }
  return cnt
}

/-- `wsNbrClear` on the marks of `M`, with the marks of `X` at `xm` and the count `|X ∩ T|` of a
set `T` of cleared cells: it moves the neighbours of `u` from `M` to `T`. -/
def wsNbrClearSpec : Spec (ℕ × (ℕ → List ℕ) × Finset ℕ × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (n, N, X, M, T, u) args => ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (nm : ℕ),
    ⌜args = [o, nb, xm, nm, u, (X ∩ T).card] ∧ u < n ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧
      M ⊆ Finset.range n ∧ T ⊆ Finset.range n ∧ Disjoint M T⌝ *
    Assn.adj o nb n N * Assn.list xm (wsMarks n X) * Assn.list nm (wsMarks n M)
  post := fun (n, N, X, M, T, u) args r => ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (nm : ℕ),
    ⌜args = [o, nb, xm, nm, u, (X ∩ T).card] ∧
      r = (X ∩ (T ∪ (M ∩ (N u).toFinset))).card⌝ *
    Assn.adj o nb n N * Assn.list xm (wsMarks n X) *
      Assn.list nm (wsMarks n (M \ (N u).toFinset))

lemma sdiff_take_succ {M : Finset ℕ} {L : List ℕ} {r : ℕ} (hr : r < L.length) :
    M \ (L.take (r + 1)).toFinset = (M \ (L.take r).toFinset).erase L[r] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.toFinset_append]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_singleton,
    Finset.mem_erase]
  tauto

lemma union_inter_take_succ {M T : Finset ℕ} {L : List ℕ} {r : ℕ} (hr : r < L.length) :
    T ∪ (M ∩ (L.take (r + 1)).toFinset) =
      if L[r] ∈ M \ (L.take r).toFinset then insert L[r] (T ∪ (M ∩ (L.take r).toFinset))
      else T ∪ (M ∩ (L.take r).toFinset) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.toFinset_append]
  ext x
  split_ifs with h
  · simp only [Finset.mem_sdiff, List.mem_toFinset] at h
    simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro (h0 | ⟨h1, h2 | rfl⟩)
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inl rfl
    · rintro (rfl | h0 | ⟨h1, h2⟩)
      · exact Or.inr ⟨h.1, Or.inr rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, Or.inl h2⟩
  · simp only [Finset.mem_sdiff, List.mem_toFinset, not_and, not_not] at h
    simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_singleton]
    constructor
    · rintro (h0 | ⟨h1, h2 | rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h h1⟩
    · rintro (h0 | ⟨h1, h2⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨h1, Or.inl h2⟩

theorem wsNbrClear_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some wsNbrClear) :
    Meets w p f (wsNbrClearSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.2).length + 30) := by
  sep_enter ⟨n, N, X, M, T, u⟩ with hu hNn hM hT hMT
  sep_apply (adj_eq o nb n N).symm
  sep_words
  have hn : n < 2 ^ w := by
    have h1 := length_offsets n N
    have h2 : offsets n N ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    simp only [ne_eq, h2, not_false_eq_true, forall_const] at *
    wr_omega
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[u]'(by wr_omega) = start N u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[u + 1]'(by wr_omega) = start N u + (N u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  sep_apply (show Assn.list nm (wsMarks n M) =
    Assn.list nm (wsMarks n (M \ ((N u).take (start N u - start N u)).toFinset)) by simp)
  have hc0 : (X ∩ T).card =
      (X ∩ (T ∪ (M ∩ ((N u).take (start N u - start N u)).toFinset))).card := by simp
  rw [hc0]
  sep_for fun j => ⟨[o, nb, xm, nm, u,
      (X ∩ (T ∪ (M ∩ ((N u).take (j - start N u)).toFinset))).card,
      start N u, start N u + (N u).length, j], start N u ≤ j,
    35 * (start N u + (N u).length - j) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N), Assn.list xm (wsMarks n X),
      Assn.list nm (wsMarks n (M \ ((N u).take (j - start N u)).toFinset))]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N u + r := ⟨j - start N u, by wr_omega⟩
    have hr : r < (N u).length := by wr_omega
    rw [Nat.add_sub_cancel_left, show start N u + r + 1 - start N u = r + 1 by wr_omega,
      union_inter_take_succ hr, sdiff_take_succ hr]
    have hlt := length_targets n N
    have hsu := start_succ N u
    have hsn := start_mono N (show u + 1 ≤ n by wr_omega)
    have hTg : (targets n N)[start N u + r]'(by wr_omega) = (N u)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr, List.getD_eq_getElem _ _ hr]
    have hx : (N u)[r] < n := hNn u hu _ (List.getElem_mem hr)
    have hTn : T ∪ (M ∩ ((N u).take r).toFinset) ⊆ Finset.range n :=
      Finset.union_subset hT (Finset.inter_subset_left.trans hM)
    generalize hS : T ∪ (M ∩ ((N u).take r).toFinset) = S at hTn
    generalize hMr : M \ ((N u).take r).toFinset = Mr
    sep_step
    · rw [getElem_wsMarks, hTg] at hcond
      have hxM : (N u)[r] ∈ Mr := by
        by_contra h; simp [h] at hcond
      have hxS : (N u)[r] ∉ S := by
        rw [← hS, ← hMr] at *
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hMT (Finset.mem_sdiff.mp hxM).1 h
        · exact (Finset.mem_sdiff.mp hxM).2 (Finset.mem_inter.mp h).2
      have hcX : (X ∩ insert (N u)[r] S).card = (X ∩ S).card + (if (N u)[r] ∈ X then 1 else 0) := by
        split_ifs with h
        · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem
            (fun h' => hxS (Finset.mem_inter.mp h').2)]
        · rw [Finset.inter_insert_of_notMem h, Nat.add_zero]
      have hle : (X ∩ insert (N u)[r] S).card ≤ n := by
        rw [← Finset.card_range n]
        exact Finset.card_le_card (Finset.inter_subset_right.trans
          (Finset.insert_subset (Finset.mem_range.mpr hx) hTn))
      rw [ite_eq_left hxM]
      sep_step
      rw [wsMarks_set_zero]
      sep_step
      all_goals rw [getElem_wsMarks, hTg] at *
      all_goals first | exact hcX.symm | (rw [← hcX]; wr_omega)
    · rw [getElem_wsMarks, hTg] at hcond
      have hxM : (N u)[r] ∉ Mr := fun h => by simp [h] at hcond
      rw [ite_eq_right hxM, Finset.erase_eq_of_notMem hxM]
      sep_run
  · rw [show start N u + (N u).length - start N u = (N u).length by wr_omega, List.take_length]
    sep_apply (adj_eq o nb n N)
    sep_run

/-! ## Clearing the marks of `N(C)` -/

/-- Clear the marks of `N(C)` for the set `C` of the vertices of state `1` among the first `a`
entries at `dP`, and return the number of cleared cells whose cell at `xm` is `1`. -/
wram_def wsClearAll (cl : ℕ) (o, nb, st, xm, nm, dP, a) {
  cnt := 0
  for i in 0 .. a {
    if mem[st + mem[dP + i]] == 1 {
      cnt := cl(o, nb, xm, nm, mem[dP + i], cnt)
      skip
    }
  }
  return cnt
}

/-- `wsClearAll` for the set `D` given by the list `Dl`, a prefix of the list `buf` at `dP`, and
the marks of `X` at `xm`. It starts with the marks of `N(C)`, `C = D \ R`, ends with no marks,
and returns `|X ∩ N(C)|`. -/
def wsClearAllSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × ℕ × Finset ℕ × List ℕ × List ℕ × Finset ℕ) where
  pre := fun (n, N, s, X, Dl, buf, R) args =>
    ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (xm : ℕ) (nm : ℕ) (dP : ℕ),
    ⌜args = [o, nb, st, xm, nm, dP, Dl.length] ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧
      (∀ u ∈ Dl, u < n) ∧ (∀ u ∈ Dl, (N u).length < s) ∧ Dl <+: buf ∧ 2 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list xm (wsMarks n X) *
      Assn.list nm (wsMarks n (wsNB N (Dl.toFinset \ R) \ (Dl.toFinset \ R))) * Assn.list dP buf
  post := fun (n, N, _s, X, Dl, buf, R) args r =>
    ⨆ (o : ℕ) (nb : ℕ) (st : ℕ) (xm : ℕ) (nm : ℕ) (dP : ℕ),
    ⌜args = [o, nb, st, xm, nm, dP, Dl.length] ∧
      r = (X ∩ (wsNB N (Dl.toFinset \ R) \ (Dl.toFinset \ R))).card⌝ *
    Assn.adj o nb n N * Assn.list st (wsSt n Dl.toFinset R) * Assn.list xm (wsMarks n X) *
      Assn.list nm (wsMarks n ∅) * Assn.list dP buf

lemma wsClr_M_succ (N : ℕ → List ℕ) (K P : Finset ℕ) (u : ℕ) :
    K \ wsNB N (insert u P) = (K \ wsNB N P) \ (N u).toFinset := by
  rw [wsNB_insert]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

lemma wsClr_T_succ (N : ℕ → List ℕ) (K P : Finset ℕ) (u : ℕ) :
    K ∩ wsNB N (insert u P) = (K ∩ wsNB N P) ∪ ((K \ wsNB N P) ∩ (N u).toFinset) := by
  rw [wsNB_insert]
  ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto

theorem wsClearAll_meets {w : ℕ} {p : Program} {f cl : ℕ} (hp : p.procs[f]? = some (wsClearAll cl))
    (hcl : Meets w p cl (wsNbrClearSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.2).length + 30)) :
    Meets w p f ((wsClearAllSpec w).withCost fun x _ =>
      x.2.2.2.2.1.length * (45 * x.2.2.1 + 60) + 20) := by
  sep_enter ⟨n, N, s, X, Dl, buf, R⟩ with hNn hDn hDs hpre hw
  sep_step
  wr_set K := wsNB N (Dl.toFinset \ R) \ (Dl.toFinset \ R) with hK
  have hKn : K ⊆ Finset.range n :=
    Finset.sdiff_subset.trans (wsNB_subset_range hNn (fun u hu => Finset.mem_range.mpr
      (hDn u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1))))
  have hM0 : K = K \ wsNB N (wsPre Dl R 0) := by
    rw [wsPre_zero, wsNB_empty, Finset.sdiff_empty]
  have hc0 : (X ∩ (K ∩ wsNB N (wsPre Dl R 0))).card = 0 := by
    rw [wsPre_zero, wsNB_empty, Finset.inter_empty, Finset.inter_empty, Finset.card_empty]
  sep_apply (show Assn.list nm (wsMarks n K) = Assn.list nm (wsMarks n (K \ wsNB N (wsPre Dl R 0)))
    by rw [← hM0])
  have hlen := hpre.length_le
  sep_for fun i => ⟨[o, nb, st, xm, nm, dP, Dl.length,
      (X ∩ (K ∩ wsNB N (wsPre Dl R i))).card, i], i ≤ Dl.length,
    (45 * s + 50) * (Dl.length - i) + 3,
    [Assn.adj o nb n N, Assn.list st (wsSt n Dl.toFinset R), Assn.list xm (wsMarks n X),
      Assn.list nm (wsMarks n (K \ wsNB N (wsPre Dl R i))), Assn.list dP buf]⟩
  · have hb : buf[i]'(by wr_omega) = Dl[i] := (hpre.getElem hhi).symm
    have hu : Dl[i] < n := hDn _ (List.getElem_mem hhi)
    have hus : (N Dl[i]).length < s := hDs _ (List.getElem_mem hhi)
    have hMn : K \ wsNB N (wsPre Dl R i) ⊆ Finset.range n := Finset.sdiff_subset.trans hKn
    have hTn : K ∩ wsNB N (wsPre Dl R i) ⊆ Finset.range n := Finset.inter_subset_left.trans hKn
    have hMT : Disjoint (K \ wsNB N (wsPre Dl R i)) (K ∩ wsNB N (wsPre Dl R i)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [wsPre_succ hhi]
    sep_step
    · rw [getElem_wsSt, hb] at hcond
      have hC := wsSt_eq_one_iff.mp hcond
      rw [ite_eq_right (Finset.mem_sdiff.mp hC).2, wsClr_M_succ, wsClr_T_succ]
      sep_step from (n, N, X, K \ wsNB N (wsPre Dl R i), K ∩ wsNB N (wsPre Dl R i), Dl[i])
      sep_run
    · rw [getElem_wsSt, hb] at hcond
      have hR : Dl[i] ∈ R := by
        by_contra h
        exact hcond (wsSt_eq_one_iff.mpr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
          (List.getElem_mem hhi), h⟩))
      rw [ite_eq_left hR]
      sep_run
  · have hNBC : wsNB N (wsPre Dl R Dl.length) = wsNB N (Dl.toFinset \ R) := by rw [wsPre_length]
    have hT : K ∩ wsNB N (wsPre Dl R Dl.length) = K := by
      rw [hNBC, hK, Finset.inter_eq_left]; exact Finset.sdiff_subset
    have hM : K \ wsNB N (wsPre Dl R Dl.length) = ∅ := by
      rw [hNBC, hK, Finset.sdiff_eq_empty_iff_subset]; exact Finset.sdiff_subset
    rw [hT, hM]
    sep_run

end MinorDecomp
