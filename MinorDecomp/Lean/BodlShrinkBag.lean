module

public import MinorDecomp.Lean.BodlShrinkRow
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.11: writing a bag without repeats

The bag lists of a decomposition may repeat a vertex. The size bound of Lemma 5.11 counts each
vertex of a bag once, so the program writes each bag without repeats: `shKeep l` keeps the first
copy of each entry of `l`. `shBag` does this with a mark array of `n` cells, which it clears again
by a second pass over the bag.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Keeping the first copies -/

/-- The list `l` without repeats: the first copy of each entry, in order. -/
def shKeep (l : List ℕ) : List ℕ := l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

lemma shKeep_nil : shKeep [] = [] := rfl

lemma shKeep_append_single (l : List ℕ) (x : ℕ) :
    shKeep (l ++ [x]) = if x ∈ shKeep l then shKeep l else shKeep l ++ [x] := by
  unfold shKeep
  rw [List.foldl_append]
  rfl

lemma mem_shKeep (l : List ℕ) : ∀ x, x ∈ shKeep l ↔ x ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [shKeep]
  | append_singleton l y ih =>
    intro x
    rw [shKeep_append_single, List.mem_append, List.mem_singleton]
    split_ifs with hy
    · rw [ih]
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact (ih _).mp hy
    · rw [List.mem_append, List.mem_singleton, ih]

lemma shKeep_nodup (l : List ℕ) : (shKeep l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp [shKeep]
  | append_singleton l y ih =>
    rw [shKeep_append_single]
    split_ifs with hy
    · exact ih
    · rw [← List.concat_eq_append]; exact ih.concat hy

lemma length_shKeep_le (l : List ℕ) : (shKeep l).length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [shKeep]
  | append_singleton l y ih =>
    rw [shKeep_append_single]
    split_ifs <;> simp <;> wr_omega

lemma shKeep_toFinset (l : List ℕ) : (shKeep l).toFinset = l.toFinset := by
  ext x; simp [mem_shKeep]

/-! ## Mark arrays -/

/-- The mark array of `n` cells with a `1` at the entries of `S`. -/
def shMarks (n : ℕ) (S : List ℕ) : List ℕ := (List.range n).map fun x => if x ∈ S then 1 else 0

lemma length_shMarks (n : ℕ) (S : List ℕ) : (shMarks n S).length = n := by simp [shMarks]

lemma shMarks_nil (n : ℕ) : shMarks n [] = List.replicate n 0 := by
  apply List.ext_getElem (by simp [shMarks])
  intro x h1 h2
  simp [shMarks]

lemma shMarks_getElem (n : ℕ) (S : List ℕ) {x : ℕ} (hx : x < (shMarks n S).length) :
    (shMarks n S)[x] = if x ∈ S then 1 else 0 := by
  simp [shMarks]

lemma shMarks_congr (n : ℕ) {S S' : List ℕ} (h : ∀ x, x ∈ S ↔ x ∈ S') :
    shMarks n S = shMarks n S' := by
  simp only [shMarks, h]

lemma shMarks_set_one (n : ℕ) (S : List ℕ) (v : ℕ) :
    (shMarks n S).set v 1 = shMarks n (S ++ [v]) := by
  apply List.ext_getElem (by simp [shMarks])
  intro x h1 h2
  rw [List.getElem_set]
  by_cases hx : v = x
  · subst hx; simp [shMarks]
  · have hx' : x ≠ v := Ne.symm hx
    simp [shMarks, hx, hx']

lemma shMarks_set_zero (n : ℕ) {S S' : List ℕ} {v : ℕ} (hS : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ≠ v) :
    (shMarks n S).set v 0 = shMarks n S' := by
  apply List.ext_getElem (by simp [shMarks])
  intro x h1 h2
  rw [List.getElem_set]
  by_cases hx : v = x
  · subst hx; simp [shMarks, hS]
  · have hx' : x ≠ v := Ne.symm hx
    simp [shMarks, hx, hS, hx']

/-! ## Writing one bag -/

/-- Write the bag of node `t` without repeats at `ob + 1`, and its length at `ob`. The result is
the number of words written. `mk` is a mark array of `n` clear cells. -/
wram_def shBag (bo, bb, mk, t, ob) {
  lo := mem[bo + t]
  hi := mem[bo + t + 1]
  c := 0
  for j in lo .. hi {
    v := mem[bb + j]
    if mem[mk + v] == 0 {
      mem[mk + v] := 1
      mem[ob + 1 + c] := v
      c := c + 1
    }
    v := 0
  }
  for j in lo .. hi {
    v := mem[bb + j]
    mem[mk + v] := 0
    v := 0
  }
  mem[ob] := c
  return c + 1
}

/-- The spec of `shBag`: the bags `B` of `K` nodes as adjacency arrays, the vertices below `n`, and
an output area of `L` cells. -/
def shBagSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (K, B, n, t, L) args => ⨆ (bo : ℕ) (bb : ℕ) (mk : ℕ) (ob : ℕ),
    ⌜args = [bo, bb, mk, t, ob] ∧ t < K ∧ (∀ v ∈ B t, v < n) ∧ (B t).length + 1 ≤ L ∧
      ob + L < 2 ^ w ∧ mk + n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj bo bb K B * Assn.list mk (List.replicate n 0) * Assn.list ob (List.replicate L 0)
  post := fun (K, B, n, t, L) args r => ⨆ (bo : ℕ) (bb : ℕ) (mk : ℕ) (ob : ℕ),
    ⌜args = [bo, bb, mk, t, ob] ∧ r = (shKeep (B t)).length + 1⌝ *
    Assn.adj bo bb K B * Assn.list mk (List.replicate n 0) *
      Assn.list ob (encList (shKeep (B t)) ++
        List.replicate (L - ((shKeep (B t)).length + 1)) 0)

lemma sh_take_succ (B : List ℕ) {r : ℕ} (hr : r < B.length) :
    B.take (r + 1) = B.take r ++ [B.getD r 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

set_option maxHeartbeats 1000000 in
theorem shBag_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some shBag) :
    Meets w p f ((shBagSpec w).withCost fun x _ => 90 * (x.2.1 x.2.2.2.1).length + 90) := by
  sep_enter ⟨k, B, n, t, L⟩ with ht hBn hL hob hmk hw1
  sep_apply (adj_eq bo bb k B).symm
  have hlo := length_offsets k B
  have hO0 : (offsets k B)[t]'(by wr_omega) = start B t := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega)]
  have hO1 : (offsets k B)[t + 1]'(by wr_omega) = start B t + (B t).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hlt := length_targets k B
  have hsu := start_succ B t
  have hsn := start_mono B (show t + 1 ≤ k by wr_omega)
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by wr_omega⟩
  sep_step
  sep_apply (show Assn.list mk (List.replicate n 0) =
      Assn.list mk (shMarks n ((B t).take (start B t - start B t))) by
    rw [Nat.sub_self, List.take_zero, shMarks_nil])
  sep_apply (show Assn.list ob (List.replicate (L' + 1) 0) =
      Assn.list ob ((0 :: shKeep ((B t).take (start B t - start B t))) ++
        List.replicate (L' - (shKeep ((B t).take (start B t - start B t))).length) 0) by
    rw [Nat.sub_self, List.take_zero, shKeep_nil]; simp [List.replicate_succ])
  sep_for fun j => ⟨[bo, bb, mk, t, ob, start B t, start B t + (B t).length,
      (shKeep ((B t).take (j - start B t))).length, j, 0], start B t ≤ j,
    40 * (start B t + (B t).length - j) + 30 * (B t).length + 30,
    [Assn.list bo (offsets k B), Assn.list bb (targets k B),
      Assn.list mk (shMarks n ((B t).take (j - start B t))),
      Assn.list ob ((0 :: shKeep ((B t).take (j - start B t))) ++
        List.replicate (L' - (shKeep ((B t).take (j - start B t))).length) 0)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start B t + r := ⟨j - start B t, by wr_omega⟩
    have hr : r < (B t).length := by wr_omega
    rw [Nat.add_sub_cancel_left, show start B t + r + 1 - start B t = r + 1 by wr_omega,
      sh_take_succ _ hr]
    have hT : (targets k B)[start B t + r]'(by wr_omega) = (B t).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD ht hr]
    have hvmem : (B t).getD r 0 ∈ B t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.getElem_mem hr
    have hv : (B t).getD r 0 < n := hBn _ hvmem
    have hv' : (B t).getD r 0 < (shMarks n ((B t).take r)).length := by
      rw [length_shMarks]; exact hv
    have hKl := length_shKeep_le ((B t).take r)
    have htl : ((B t).take r).length = r := by simp; wr_omega
    sep_step
    rw [hT] at hv_1
    subst hv_1
    have hM : (shMarks n ((B t).take r))[(B t).getD r 0]'(by rw [length_shMarks]; exact hv) =
        if (B t).getD r 0 ∈ (B t).take r then 1 else 0 := shMarks_getElem _ _ _
    sep_step
    · have hc : (B t).getD r 0 ∉ (B t).take r := by
        intro hm; rw [hM, ite_eq_left hm] at hcond; exact absurd hcond one_ne_zero
      have hcK : (B t).getD r 0 ∉ shKeep ((B t).take r) := fun hm => hc ((mem_shKeep _ _).mp hm)
      have hpost : (0 :: (shKeep ((B t).take r) ++ [(B t).getD r 0])) ++
          List.replicate (L' - (shKeep ((B t).take r) ++ [(B t).getD r 0]).length) 0 =
          ((0 :: shKeep ((B t).take r)) ++ [(B t).getD r 0]) ++
          List.replicate (L' - (shKeep ((B t).take r)).length - 1) 0 := by
        rw [List.length_append, List.length_singleton, Nat.sub_sub]; rfl
      rw [shKeep_append_single, ite_eq_right hcK, hpost, List.length_append,
        List.length_singleton]
      sep_step
      sep_step
      rw [shMarks_set_one]
      sep_step
      sep_step
      rw [lf_set_append_zeros' _ _ _ _ (by simp) (by wr_omega)]
      sep_run
    · have hc : (B t).getD r 0 ∈ (B t).take r := by
        by_contra hm; rw [hM, ite_eq_right hm] at hcond; exact hcond rfl
      have hcK : (B t).getD r 0 ∈ shKeep ((B t).take r) := (mem_shKeep _ _).mpr hc
      rw [shKeep_append_single, ite_eq_left hcK,
        shMarks_congr n (S := (B t).take r ++ [(B t).getD r 0]) (S' := (B t).take r) fun x => by
          rw [List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim id fun h => h ▸ hc, Or.inl⟩]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_apply (show Assn.list mk (shMarks n (B t)) = Assn.list mk (shMarks n ((B t).filter
        fun y => decide (y ∉ (B t).take (start B t - start B t)))) by
      rw [Nat.sub_self, List.take_zero]
      congr 1
      exact shMarks_congr n fun x => by simp)
    sep_for fun j => ⟨[bo, bb, mk, t, ob, start B t, start B t + (B t).length,
        (shKeep (B t)).length, j, 0], start B t ≤ j,
      20 * (start B t + (B t).length - j) + 10,
      [Assn.list bo (offsets k B), Assn.list bb (targets k B),
        Assn.list mk (shMarks n ((B t).filter
          fun y => decide (y ∉ (B t).take (j - start B t)))),
        Assn.list ob ((0 :: shKeep (B t)) ++
          List.replicate (L' - (shKeep (B t)).length) 0)]⟩
    · obtain ⟨r, rfl⟩ : ∃ r, j = start B t + r := ⟨j - start B t, by wr_omega⟩
      have hr : r < (B t).length := by wr_omega
      rw [Nat.add_sub_cancel_left, show start B t + r + 1 - start B t = r + 1 by wr_omega,
        sh_take_succ _ hr]
      have hT : (targets k B)[start B t + r]'(by wr_omega) = (B t).getD r 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD ht hr]
      have hvmem : (B t).getD r 0 ∈ B t := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        exact List.getElem_mem hr
      have hv : (B t).getD r 0 < n := hBn _ hvmem
      have hv' : (B t).getD r 0 < (shMarks n ((B t).filter
          fun y => decide (y ∉ (B t).take r))).length := by
        rw [length_shMarks]; exact hv
      sep_step
      rw [hT] at hv_1
      subst hv_1
      sep_step
      rw [shMarks_set_zero n (S' := (B t).filter
          fun y => decide (y ∉ (B t).take r ++ [(B t).getD r 0])) fun x => by
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_singleton,
          not_or]
        tauto]
      sep_run
    · rw [Nat.add_sub_cancel_left, List.take_length,
        shMarks_congr n (S' := []) fun x => by simp, shMarks_nil]
      sep_step
      rw [List.cons_append, List.set_cons_zero,
        show L' - (shKeep (B t)).length = L' + 1 - ((shKeep (B t)).length + 1) by wr_omega]
      have hKl := length_shKeep_le (B t)
      sep_run
      all_goals first | wr_omega | (rw [← adj_eq]; sep_entail)
  all_goals first | wr_omega | simp [shKeep_nil]

end MinorDecomp
