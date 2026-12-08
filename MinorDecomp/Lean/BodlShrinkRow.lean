module

public import MinorDecomp.Lean.BodlShrinkLean
public import MinorDecomp.Lean.BodlLiftLoad
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.11: one bag at a time

Two procedures that look at the bag of one node `t`, given by the arrays of `tdBagArr`:

* `shNecRow` tells whether some vertex `v` of the bag has its first place `top[v]` equal to `i`.
  With `t = ord[i]` and `i ≠ 0`, this holds exactly when `t` is necessary
  (`shNec_iff_hit`): the bag of `t` is not inside the bag of its parent. This is how the paper
  tests necessity in linear time, with the first places of Lemma 3.16.
* `shBag` writes the bag without repeats (`shKeep`), with a mark array that it clears again.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Necessity from the first places -/

/-- Some vertex of `B` has first place `i`. -/
def shHit (B T : List ℕ) (i : ℕ) : Bool := B.any fun v => T.getD v 0 == i

lemma shHit_take_succ (B T : List ℕ) (i : ℕ) {r : ℕ} (hr : r < B.length) :
    shHit (B.take (r + 1)) T i = (shHit (B.take r) T i || (T.getD (B.getD r 0) 0 == i)) := by
  have h1 : B.take (r + 1) = B.take r ++ [B.getD r 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  rw [h1, shHit, shHit, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

lemma shHit_iff (B T : List ℕ) (i : ℕ) : shHit B T i = true ↔ ∃ v ∈ B, T.getD v 0 = i := by
  simp [shHit]

/-- **Necessity from the first places.** For `i ≠ 0`, the node `t = ord[i]` is necessary exactly
when some vertex `v` of its bag has first place `i`. If `v ∈ B_t \ B_{par t}`, then no node before
`t` holds `v`: such a node lies outside the subtree of `t`, and a walk to it through bags holding
`v` passes the parent of `t`. Conversely, a vertex of `B_{par t}` has a first place at most the
place of `par t`, which is before `i`. -/
lemma shNec_iff_hit {G : Graph} {D : TreeDecomp} {ord par top : List ℕ}
    (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) (hC : CliqData G D ord top)
    {i : ℕ} (hi : i < D.k) (hi0 : i ≠ 0) :
    shNec D par (ord.getD i 0) ↔ shHit (D.bags.getD (ord.getD i 0) []) top i = true := by
  have hT := hD.2.2.1
  wr_set t : Fin D.k := ⟨ord.getD i 0, hR.getD_lt hi⟩
  have hti : ord.idxOf t.1 = i := hR.idxOf_getD hi
  have ht0 : t.1 ≠ 0 := by
    intro h0
    have := hR.idxOf_zero (RootedOrder.k_pos hT)
    rw [← hti, h0] at hi0; exact hi0 this
  have hbag : ∀ v, v ∈ D.bags.getD t.1 [] ↔ v ∈ D.bag t.1 := fun v => by
    simp [TreeDecomp.bag]
  rw [shHit_iff]
  constructor
  · intro hn
    have hn' := hn.resolve_left ht0
    obtain ⟨v, hvt, hvp⟩ := Finset.not_subset.mp hn'
    refine ⟨v, (hbag v).mpr hvt, ?_⟩
    have hvn := hD.2.2.2.2.1 t v hvt
    obtain ⟨hj, hjv, hjfirst⟩ := hC.first v hvn
    wr_set j := top.getD v 0
    have hji : j ≤ i := by
      by_contra hlt
      exact hjfirst i (by wr_omega) hvt
    by_contra hne
    have hjlt : j < i := by wr_omega
    wr_set s : Fin D.k := ⟨ord.getD j 0, hR.getD_lt hj⟩
    have hsj : ord.idxOf s.1 = j := hR.idxOf_getD hj
    obtain ⟨w, hw⟩ := exists_walk_mem_bag hD hvn (x := t) (y := s) hvt hjv
    have hnot : ¬ hR.InSubtree t s := by
      intro hts
      have := hR.idxOf_le_of_inSubtree hT hts
      wr_omega
    exact hvp (hw _ (hR.mem_support_of_exit hT (hR.inSubtree_self hT t) hnot w).2)
  · rintro ⟨v, hvt, hvi⟩
    refine Or.inr fun hsub => ?_
    have hvt' := (hbag v).mp hvt
    have hvn := hD.2.2.2.2.1 t v hvt'
    obtain ⟨-, -, hjfirst⟩ := hC.first v hvn
    have hlt := hR.idxOf_par_lt ht0
    rw [hvi, hti] at *
    have := hjfirst _ hlt
    rw [hR.getD_idxOf] at this
    exact this (hsub hvt')

/-! ## Testing one bag -/

/-- Return `1` when some vertex `v` of the bag of node `t` has `top[v] = i`, and `0` otherwise. -/
wram_def shNecRow (bo, bb, topP, t, i) {
  lo := mem[bo + t]
  hi := mem[bo + t + 1]
  f := 0
  for j in lo .. hi {
    v := mem[bb + j]
    if mem[topP + v] == i {
      f := 1
    }
    v := 0
  }
  return f
}

/-- The spec of `shNecRow`: the bags `B` of `K` nodes as adjacency arrays, the first places `T`. -/
def shNecRowSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (K, B, T, t, i) args => ⨆ (bo : ℕ) (bb : ℕ) (topP : ℕ),
    ⌜args = [bo, bb, topP, t, i] ∧ t < K ∧ (∀ v ∈ B t, v < T.length) ∧ 1 < 2 ^ w⌝ *
    Assn.adj bo bb K B * Assn.list topP T
  post := fun (K, B, T, t, i) args r => ⨆ (bo : ℕ) (bb : ℕ) (topP : ℕ),
    ⌜args = [bo, bb, topP, t, i] ∧ r = if shHit (B t) T i then 1 else 0⌝ *
    Assn.adj bo bb K B * Assn.list topP T

theorem shNecRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some shNecRow) :
    Meets w p f ((shNecRowSpec w).withCost fun x _ => 35 * (x.2.1 x.2.2.2.1).length + 30) := by
  sep_enter ⟨k, B, T, t, i⟩ with ht hBT hw1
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
  sep_step
  sep_for fun j => ⟨[bo, bb, topP, t, i, start B t, start B t + (B t).length,
      if shHit ((B t).take (j - start B t)) T i then 1 else 0, j, 0], start B t ≤ j,
    25 * (start B t + (B t).length - j) + 5,
    [Assn.list bo (offsets k B), Assn.list bb (targets k B), Assn.list topP T]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start B t + r := ⟨j - start B t, by wr_omega⟩
    have hr : r < (B t).length := by wr_omega
    rw [Nat.add_sub_cancel_left, show start B t + r + 1 - start B t = r + 1 by wr_omega,
      shHit_take_succ _ _ _ hr]
    have hlt := length_targets k B
    have hsu := start_succ B t
    have hsn := start_mono B (show t + 1 ≤ k by wr_omega)
    have hT : (targets k B)[start B t + r]'(by wr_omega) = (B t).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD ht hr]
    have hvmem : (B t).getD r 0 ∈ B t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.getElem_mem hr
    have hv : (B t).getD r 0 < T.length := hBT _ hvmem
    have hget : T[(B t).getD r 0]'hv = T.getD ((B t).getD r 0) 0 :=
      (List.getD_eq_getElem T 0 hv).symm
    sep_step
    rw [hT] at hv_1
    subst hv_1
    sep_step
    · have hc : (T.getD ((B t).getD r 0) 0 == i) = true := beq_iff_eq.mpr (hget ▸ hcond)
      rw [hc, Bool.or_true]
      sep_run
    · have hc : (T.getD ((B t).getD r 0) 0 == i) = false := beq_false_of_ne (hget ▸ hcond)
      rw [hc, Bool.or_false]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail
  all_goals first | (split <;> wr_omega) | simp [shHit]

end MinorDecomp
