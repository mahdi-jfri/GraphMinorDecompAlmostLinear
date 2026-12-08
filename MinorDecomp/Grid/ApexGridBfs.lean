module

public import MinorDecomp.Grid.ApexGridSpec
public import MinorDecomp.Wram.Incidence
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 Word-RAM procedures for `[KPS, Lemma 5.7]`

This file implements and verifies the deterministic linear-time Word-RAM procedures for Phase 1
of `[KPS, Lemma 5.7]`:

1. `agMarkApex`: marks `M.branch[q * q]` in `inApex[0 .. n - 1]` and returns root `r0`.
2. `agApexBfs`: BFS over `Wram.incAssn` inside `S_apex`, building `bfsOrd`, `par`, `depth`, `vis`
   (defining a `RootedTree` `T₀` on `S_apex` with `bfsOrd` in non-decreasing depth order).
3. `agAttach`: reads the `agNumY h p` apex-to-grid joining edges in `M.edge`, computing
   `attach`, `coordR`, `coordC`, `leafDeg`, and initial `repLeaf`.
4. `agPruneAndFind`: reverse-BFS pass computing `hasLeaf`, `childHas`, and propagated `repLeaf`,
   followed by a forward scan returning the first `u ∈ S_apex` with `leafDeg[u] + childHas[u] ≥ d`
   (or `n` if none, certifying `(completeGraph h).HasMinor G` via `completeGraph_minor_of_lowDeg_apexTree`).
5. `agCollectStar`: collects `p^4` pairwise distinct children of `u` in the pruned tree `T`
   into `starLeaf[0 .. p^4 - 1]` and `starChild[0 .. p^4 - 1]`.
6. `agSelectRows`: zero-sort `O(q + p^4)` row/column pigeonhole scan selecting `p^2` marked
   indices `selIdx` with strictly increasing coordinates `selRows` (`ValidMarkedRows`) and
   orientation `tr ∈ {0, 1}`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Helper list lemmas -/

lemma getD_set_self_ag {l : List ℕ} {i x : ℕ} (hi : i < l.length) :
    (l.set i x).getD i 0 = x := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

lemma getD_set_ne_ag {l : List ℕ} {i j x : ℕ} (hj : j < l.length)
    (hne : i ≠ j) : (l.set i x).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
    List.getElem_set_ne hne]

private lemma list_append_replicate_set {Q : List ℕ} {n w : ℕ} (hQ : Q.length < n) :
    (Q ++ List.replicate (n - Q.length) 0).set Q.length w =
      (Q ++ [w]) ++ List.replicate (n - (Q ++ [w]).length) 0 := by
  have hsub : n - Q.length = (n - (Q.length + 1)) + 1 := by wr_omega
  rw [hsub, List.replicate_succ, List.set_append]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.length_append,
    List.length_singleton, List.append_assoc, List.singleton_append]

lemma getD_replicate_zero {n i : ℕ} : (List.replicate n 0).getD i 0 = 0 := by
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega)]

private lemma ag_branch_len_le_n {G : Graph} {xs : List ℕ} (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < G.n) :
    xs.length ≤ G.n := by
  have hsub : xs.toFinset ⊆ Finset.range G.n := fun v hv => Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma offsets_getElem_eq {n u : ℕ} (f : ℕ → List ℕ) (hu : u ≤ n) :
    (offsets n f)[u]'(by rw [length_offsets]; wr_omega) = start f u := by
  rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega)]
  exact offsets_getD f hu

private lemma targets_getElem_add_eq {n u r : ℕ} (f : ℕ → List ℕ) (hu : u < n) (hr : r < (f u).length) :
    (targets n f)[start f u + r]'(by
      rw [length_targets]
      have hle := start_mono f (show u + 1 ≤ n by wr_omega)
      rw [start_succ] at hle; wr_omega) = (f u)[r]'hr := by
  rw [← List.getD_eq_getElem _ 0 (by
    rw [length_targets]; have hle := start_mono f (show u + 1 ≤ n by wr_omega)
    rw [start_succ] at hle; wr_omega), targets_getD hu hr, List.getD_eq_getElem _ _ hr]

private def agSetMarks (xs arr : List ℕ) : List ℕ :=
  xs.foldl (fun a v => a.set v 1) arr

private lemma length_agSetMarks (xs arr : List ℕ) : (agSetMarks xs arr).length = arr.length := by
  unfold agSetMarks
  induction xs generalizing arr with
  | nil => rfl
  | cons a l ih => simp [ih]

private lemma agSetMarks_take_succ {xs arr : List ℕ} {t : ℕ} (ht : t < xs.length) :
    agSetMarks (xs.take (t + 1)) arr = (agSetMarks (xs.take t) arr).set (xs[t]'ht) 1 := by
  unfold agSetMarks
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]; rfl

private lemma agSetMarks_getD_eq {xs arr : List ℕ} {v : ℕ} (hv : v < arr.length) :
    (agSetMarks xs arr).getD v 0 = if v ∈ xs then 1 else arr.getD v 0 := by
  unfold agSetMarks
  induction xs generalizing arr with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (arr := arr.set a 1) (by simp [hv])]
    by_cases hvl : v ∈ l
    · simp only [hvl, or_true, ↓reduceIte]
    · by_cases hva : v = a
      · subst hva; simp only [hvl, or_false, ↓reduceIte]; exact getD_set_self_ag hv
      · simp only [hvl, hva, or_false, ↓reduceIte]; exact getD_set_ne_ag hv (Ne.symm hva)

lemma filter_range_succ_pos (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (h : P n) :
    ((Finset.range (n + 1)).filter P).card = ((Finset.range n).filter P).card + 1 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [h, ↓reduceIte]
  exact Finset.card_insert_of_notMem (by simp)

lemma filter_range_succ_neg (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (h : ¬ P n) :
    ((Finset.range (n + 1)).filter P).card = ((Finset.range n).filter P).card := by
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [h, ↓reduceIte]

lemma filter_range_mono_card (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range n).filter P).card ≤ ((Finset.range (n + 1)).filter P).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))

/-! ## Procedure 1: `agMarkApex` -/

/-- Mark every vertex of `M.branch[q2]` as `1` in `inApex[0 .. n - 1]` and return `M.branch[q2][0]`. -/
wram_def agMarkApex (brOff, brVerts, q2, inApex) {
  st := mem[brOff + q2]
  en := mem[brOff + q2 + 1]
  len := en - st
  for t in 0 .. len {
    mem[inApex + mem[brVerts + st + t]] := 1
  }
  r0 := mem[brVerts + st]
  return r0
}

/-- Specification of `agMarkApex`. -/
def agMarkApexSpec (w : ℕ) : Spec (Graph × ℕ × MinorModel) where
  pre := fun (G, q2, M) args =>
    ⨆ (brOff : ℕ) (brVerts : ℕ) (inApex : ℕ),
    ⌜args = [brOff, brVerts, q2, inApex] ∧
      M.branch.length = q2 + 1 ∧
      (∀ v ∈ M.branch.getD q2 [], v < G.n) ∧
      (M.branch.getD q2 []).length ≥ 1 ∧
      (M.branch.getD q2 []).Nodup ∧
      (targets (q2 + 1) fun i => M.branch.getD i []).length < 2 ^ w ∧
      brOff + (q2 + 2) < 2 ^ w ∧
      brVerts + (targets (q2 + 1) fun i => M.branch.getD i []).length + 1 < 2 ^ w ∧
      inApex + G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets (q2 + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q2 + 1) fun i => M.branch.getD i []) *
      Assn.list inApex (List.replicate G.n 0)
  post := fun (G, q2, M) args r0 =>
    ⨆ (brOff : ℕ) (brVerts : ℕ) (inApex : ℕ) (arr : List ℕ),
    ⌜args = [brOff, brVerts, q2, inApex] ∧
      r0 = (M.branch.getD q2 []).getD 0 0 ∧
      r0 ∈ M.branch.getD q2 [] ∧ r0 < G.n ∧
      arr.length = G.n ∧
      (∀ v < G.n, arr.getD v 0 = 1 ↔ v ∈ M.branch.getD q2 []) ∧
      (∀ v < G.n, arr.getD v 0 = 0 ∨ arr.getD v 0 = 1)⌝ *
      Assn.list brOff (offsets (q2 + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q2 + 1) fun i => M.branch.getD i []) *
      Assn.list inApex arr

def agMarkApexCost (n : ℕ) : ℕ := 35 * n + 50

theorem agMarkApex_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some agMarkApex) :
    Meets w p f ((agMarkApexSpec w).withCost fun x _ => agMarkApexCost x.1.n) := by
  sep_enter ⟨G, q2, M⟩ with hbrLen hlt hpos hnd hTargW hbrOffW hbrVertsW hinApexW hw1
  wr_set fB : ℕ → List ℕ := fun i => M.branch.getD i []
  wr_set xs := fB q2
  have hxs_pos : 1 ≤ xs.length := hpos
  have hxs_le : xs.length ≤ G.n := ag_branch_len_le_n hnd hlt
  have hlen_off : (offsets (q2 + 1) fB).length = q2 + 2 := length_offsets (q2 + 1) fB
  have hst_eq : (offsets (q2 + 1) fB)[q2]'(by wr_omega) = start fB q2 := offsets_getElem_eq fB (by wr_omega)
  have hen_eq : (offsets (q2 + 1) fB)[q2 + 1]'(by wr_omega) = start fB (q2 + 1) := offsets_getElem_eq fB (by wr_omega)
  have hst_succ : start fB (q2 + 1) = start fB q2 + xs.length := start_succ fB q2
  have htarg_len : (targets (q2 + 1) fB).length = start fB (q2 + 1) := length_targets (q2 + 1) fB
  have htarg_get : ∀ t (ht : t < xs.length),
      (targets (q2 + 1) fB)[start fB q2 + t]'(by wr_omega) = xs[t]'ht :=
    fun t ht => targets_getElem_add_eq fB (Nat.lt_succ_self q2) ht
  sep_step -- st
  rw [hst_eq] at hst
  subst st
  sep_step -- en
  rw [hen_eq, hst_succ] at hen
  subst en
  sep_step -- len
  have hlen_val : len = xs.length := by wr_omega
  clear hlen
  subst len
  sep_for fun t => ⟨[brOff, brVerts, q2, inApex, start fB q2, start fB q2 + xs.length, xs.length, t, 0],
    t ≤ xs.length, 20 * (xs.length - t) + 15,
    [Assn.list brOff (offsets (q2 + 1) fB),
     Assn.list brVerts (targets (q2 + 1) fB),
     Assn.list inApex (agSetMarks (xs.take t) (List.replicate G.n 0))]⟩
  · have ht_targ : start fB q2 + t < (targets (q2 + 1) fB).length := by wr_omega
    have hv_lt : (targets (q2 + 1) fB)[start fB q2 + t]'ht_targ < G.n := by
      rw [htarg_get t hhi]; exact hlt _ (List.getElem_mem hhi)
    have hlen_arr : (agSetMarks (xs.take t) (List.replicate G.n 0)).length = G.n := by
      rw [length_agSetMarks, List.length_replicate]
    sep_step -- mem[inApex + mem[brVerts + st + t]] := 1
    rw [htarg_get t hhi, agSetMarks_take_succ hhi]
  · have hst_lt_targ : start fB q2 < (targets (q2 + 1) fB).length := by wr_omega
    sep_step -- r0
    have hr0_eq : r0 = xs[0]'(by wr_omega) := by rw [hr0]; simpa using htarg_get 0 (by wr_omega)
    have htake : xs.take xs.length = xs := List.take_length
    have hlen_arr : (agSetMarks xs (List.replicate G.n 0)).length = G.n := by
      rw [length_agSetMarks, List.length_replicate]
    have hiff : ∀ v < G.n, (agSetMarks xs (List.replicate G.n 0)).getD v 0 = 1 ↔ v ∈ xs := by
      intro v hv
      rw [agSetMarks_getD_eq (by simp [hv]), getD_replicate_zero]
      by_cases hmem : v ∈ xs <;> simp [hmem]
    have hvals : ∀ v < G.n, (agSetMarks xs (List.replicate G.n 0)).getD v 0 = 0 ∨
        (agSetMarks xs (List.replicate G.n 0)).getD v 0 = 1 := by
      intro v hv
      rw [agSetMarks_getD_eq (by simp [hv]), getD_replicate_zero]
      by_cases hmem : v ∈ xs <;> simp [hmem]
    have hr0_getD : r0 = xs.getD 0 0 := by rw [hr0_eq, List.getD_eq_getElem _ _ (by wr_omega)]
    have hr0_mem : r0 ∈ xs := by rw [hr0_eq]; exact List.getElem_mem (by wr_omega)
    have hr0_lt : r0 < G.n := hlt _ hr0_mem
    sep_apply (congrArg (Assn.list inApex) (congrArg (fun l => agSetMarks l (List.replicate G.n 0)) htake))
    sep_step -- return
  · have hxs_le' : (M.branch.getD q2 []).length ≤ G.n := hxs_le
    unfold agMarkApexCost; push_cast; wr_omega

/-! ## Procedure 2: `agApexBfs` -/

/-- BFS inside `S_apex = {v < n | inApex[v] = 1}` starting from `r0` over `Wram.incAssn oG bG eG G`.
Populates `bfsOrd[0 .. s - 1]` (in non-decreasing depth order), `par`, `depth`, `vis`, and returns `s`. -/
wram_def agApexBfs (oG, bG, inApex, r0, bfsOrd, par, depth, vis) {
  mem[vis + r0] := 1
  mem[par + r0] := r0
  mem[depth + r0] := 0
  mem[bfsOrd] := r0
  hd := 0
  tl := 1
  u := 0
  du := 0
  lo := 0
  hi := 0
  deg := 0
  t := 0
  w := 0
  while hd < tl {
    u := mem[bfsOrd + hd]
    hd := hd + 1
    du := mem[depth + u]
    lo := mem[oG + u]
    hi := mem[oG + u + 1]
    deg := hi - lo
    t := 0
    while t < deg {
      w := mem[bG + lo + t]
      if mem[inApex + w] == 1 {
        if mem[vis + w] == 0 {
          mem[vis + w] := 1
          mem[par + w] := u
          mem[depth + w] := du + 1
          mem[bfsOrd + tl] := w
          tl := tl + 1
        }
      }
      t := t + 1
    }
  }
  return tl
}

/-- Loop invariant for `agApexBfs` on a connected vertex subset `B ⊆ Finset.range G.n`. -/
def AgBfsInv (G : Graph) (B : Finset ℕ) (r0 : ℕ) (Q par depth vis : List ℕ) (hd : ℕ) : Prop :=
  vis.length = G.n ∧ par.length = G.n ∧ depth.length = G.n ∧
  Q.Nodup ∧ 1 ≤ Q.length ∧ hd ≤ Q.length ∧ Q.getD 0 0 = r0 ∧
  (∀ v ∈ Q, v ∈ B) ∧
  (∀ v < G.n, vis.getD v 0 = 1 ↔ v ∈ Q) ∧
  (∀ v < G.n, vis.getD v 0 = 0 ∨ vis.getD v 0 = 1) ∧
  par.getD r0 0 = r0 ∧ depth.getD r0 0 = 0 ∧
  (∀ v ∈ Q, v ≠ r0 → par.getD v 0 ∈ Q ∧ G.adj.Adj v (par.getD v 0) ∧
    depth.getD (par.getD v 0) 0 + 1 = depth.getD v 0) ∧
  (∀ a b, a < b → b < Q.length → depth.getD (Q.getD a 0) 0 ≤ depth.getD (Q.getD b 0) 0) ∧
  (∀ k, hd ≤ k → k < Q.length →
    (hd < Q.length → depth.getD (Q.getD k 0) 0 ≤ depth.getD (Q.getD hd 0) 0 + 1)) ∧
  (∀ r < hd, ∀ w ∈ Wram.incNbrList G (Q.getD r 0), w ∈ B → w ∈ Q)

/-- Inner-loop invariant while scanning `t` neighbors of `u = Q[hd0]`. -/
def AgBfsInnerInv (G : Graph) (B : Finset ℕ) (r0 : ℕ) (Q0 Q par depth vis : List ℕ) (hd0 du0 t : ℕ) : Prop :=
  vis.length = G.n ∧ par.length = G.n ∧ depth.length = G.n ∧
  Q.Nodup ∧ hd0 < Q.length ∧ Q.getD 0 0 = r0 ∧
  Q.take (hd0 + 1) = Q0.take (hd0 + 1) ∧
  depth.getD (Q.getD hd0 0) 0 = du0 ∧
  (∀ v ∈ Q, v ∈ B) ∧
  (∀ v < G.n, vis.getD v 0 = 1 ↔ v ∈ Q) ∧
  (∀ v < G.n, vis.getD v 0 = 0 ∨ vis.getD v 0 = 1) ∧
  par.getD r0 0 = r0 ∧ depth.getD r0 0 = 0 ∧
  (∀ v ∈ Q, v ≠ r0 → par.getD v 0 ∈ Q ∧ G.adj.Adj v (par.getD v 0) ∧
    depth.getD (par.getD v 0) 0 + 1 = depth.getD v 0) ∧
  (∀ a b, a < b → b < Q.length → depth.getD (Q.getD a 0) 0 ≤ depth.getD (Q.getD b 0) 0) ∧
  (∀ k, hd0 ≤ k → k < Q.length → depth.getD (Q.getD k 0) 0 ≤ du0 + 1) ∧
  (∀ r < hd0, ∀ w ∈ Wram.incNbrList G (Q.getD r 0), w ∈ B → w ∈ Q) ∧
  (∀ idx < t, idx < (Wram.incNbrList G (Q.getD hd0 0)).length →
    (Wram.incNbrList G (Q.getD hd0 0)).getD idx 0 ∈ B →
    (Wram.incNbrList G (Q.getD hd0 0)).getD idx 0 ∈ Q)

private lemma agBfsInv_complete {G : Graph} {B : Finset ℕ} {r0 : ℕ}
    (hBconn : G.IsConnectedSet (B : Set ℕ)) {Q par depth vis : List ℕ}
    (hinv : AgBfsInv G B r0 Q par depth vis Q.length) :
    Q.toFinset = B := by
  apply Finset.Subset.antisymm
  · intro v hv; exact hinv.2.2.2.2.2.2.2.1 v (List.mem_toFinset.mp hv)
  · intro v hv
    have hr0Q : r0 ∈ Q := by
      have h0 : 0 < Q.length := hinv.2.2.2.2.1
      rw [← hinv.2.2.2.2.2.2.1, List.getD_eq_getElem _ _ h0]; exact List.getElem_mem h0
    have hr0B : r0 ∈ B := hinv.2.2.2.2.2.2.2.1 r0 hr0Q
    obtain ⟨walk⟩ := hBconn.preconnected ⟨r0, hr0B⟩ ⟨v, hv⟩
    have hgo : ∀ {a b : ↥(B : Set ℕ)} (wk : (G.adj.induce (B : Set ℕ)).Walk a b), a.1 ∈ Q → b.1 ∈ Q := by
      intro a b wk; induction wk with
      | nil => exact id
      | @cons a₁ a₂ _ hadj _ ih =>
        intro ha₁
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ha₁
        have hmem_nbr : a₂.1 ∈ Wram.incNbrList G a₁.1 := (Wram.adj_iff_mem_incNbrList.mp hadj).2
        rw [← heq, ← List.getD_eq_getElem _ 0 hidx] at hmem_nbr
        exact ih (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx a₂.1 hmem_nbr a₂.2)
    exact List.mem_toFinset.mpr (hgo walk hr0Q)

private lemma agBfs_sum_deg_le {G : Graph} {B : Finset ℕ} (hBsub : B ⊆ Finset.range G.n) :
    ∑ u ∈ B, (Wram.incNbrList G u).length ≤ 2 * G.m := by
  have h1 : ∑ u ∈ B, (Wram.incNbrList G u).length ≤ ∑ u ∈ Finset.range G.n, (Wram.incNbrList G u).length :=
    Finset.sum_le_sum_of_subset hBsub
  have hdir := Wram.length_dirIncidences G
  have hbi : (Finset.range G.n).biUnion (fun u =>
      ((List.finRange (Wram.dirIncidences G).length).toFinset.filter
        fun idx => ((Wram.dirIncidences G)[idx.1]'idx.2).1 = u)) ⊆ Finset.univ := Finset.subset_univ _
  have hpw : ((Finset.range G.n : Set ℕ)).PairwiseDisjoint (fun u =>
      ((List.finRange (Wram.dirIncidences G).length).toFinset.filter
        fun idx => ((Wram.dirIncidences G)[idx.1]'idx.2).1 = u)) := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro idx h1 h2
    rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hcard_each : ∀ u, (Wram.incNbrList G u).length =
      ((List.finRange (Wram.dirIncidences G).length).toFinset.filter
        fun idx => ((Wram.dirIncidences G)[idx.1]'idx.2).1 = u).card := by
    intro u
    simp only [Wram.incNbrList, Wram.incidences, List.length_map]
    have hgo : ∀ (L : List (ℕ × ℕ × ℕ)),
        (L.filter fun t => t.1 = u).length =
        ((List.finRange L.length).toFinset.filter fun idx => (L[idx.1]'idx.2).1 = u).card := by
      intro L
      have h1 : (L.filter fun t => t.1 = u).length =
          ((List.finRange L.length).filter fun idx => (L[idx.1]'idx.2).1 = u).length := by
        have hmap : L = (List.finRange L.length).map fun idx => L[idx.1]'idx.2 := by
          apply List.ext_getElem (by simp); intro i hi _; simp
        conv_lhs => rw [hmap]
        rw [List.filter_map, List.length_map]; rfl
      rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext idx; simp
    exact hgo (Wram.dirIncidences G)
  have hsum : ∑ u ∈ Finset.range G.n, (Wram.incNbrList G u).length ≤ G.m + G.m :=
    calc ∑ u ∈ Finset.range G.n, (Wram.incNbrList G u).length
        = ∑ u ∈ Finset.range G.n, ((List.finRange (Wram.dirIncidences G).length).toFinset.filter
            fun idx => ((Wram.dirIncidences G)[idx.1]'idx.2).1 = u).card :=
          Finset.sum_congr rfl fun u _ => hcard_each u
      _ = ((Finset.range G.n).biUnion fun u =>
            ((List.finRange (Wram.dirIncidences G).length).toFinset.filter
              fun idx => ((Wram.dirIncidences G)[idx.1]'idx.2).1 = u)).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ : Finset (Fin (Wram.dirIncidences G).length)).card := Finset.card_le_card hbi
      _ = G.m + G.m := by rw [Finset.card_univ, Fintype.card_fin, hdir]
  wr_omega

/-- Specification of `agApexBfs`. -/
def agApexBfsSpec (w : ℕ) : Spec (Graph × Finset ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (G, B, r0, inApex, eG) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (inApexA : ℕ) (bfsOrdA : ℕ) (parA : ℕ) (depthA : ℕ) (visA : ℕ),
    ⌜args = [oG, bG, inApexA, r0, bfsOrdA, parA, depthA, visA] ∧
      G.IsValid ∧ B ⊆ Finset.range G.n ∧ G.IsConnectedSet (B : Set ℕ) ∧ r0 ∈ B ∧
      inApex.length = G.n ∧
      (∀ v < G.n, inApex.getD v 0 = 1 ↔ v ∈ B) ∧
      (∀ v < G.n, inApex.getD v 0 = 0 ∨ inApex.getD v 0 = 1) ∧
      G.n + 1 < 2 ^ w ∧ G.m + G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Wram.incAssn oG bG eG G *
      Assn.list inApexA inApex *
      Assn.list bfsOrdA (List.replicate G.n 0) *
      Assn.list parA (List.replicate G.n 0) *
      Assn.list depthA (List.replicate G.n 0) *
      Assn.list visA (List.replicate G.n 0)
  post := fun (G, B, r0, inApex, eG) args s =>
    ⨆ (oG : ℕ) (bG : ℕ) (inApexA : ℕ) (bfsOrdA : ℕ) (parA : ℕ) (depthA : ℕ) (visA : ℕ)
      (Q : List ℕ) (par : List ℕ) (depth : List ℕ) (vis : List ℕ),
    ⌜args = [oG, bG, inApexA, r0, bfsOrdA, parA, depthA, visA] ∧
      s = Q.length ∧ s = B.card ∧ 1 ≤ s ∧ Q.Nodup ∧ Q.toFinset = B ∧ Q.getD 0 0 = r0 ∧
      par.length = G.n ∧ depth.length = G.n ∧ vis.length = G.n ∧
      par.getD r0 0 = r0 ∧ depth.getD r0 0 = 0 ∧
      (∀ v ∈ B, v ≠ r0 → par.getD v 0 ∈ B ∧ G.adj.Adj v (par.getD v 0) ∧
        depth.getD (par.getD v 0) 0 + 1 = depth.getD v 0) ∧
      (∀ a b, a < b → b < s → depth.getD (Q.getD a 0) 0 ≤ depth.getD (Q.getD b 0) 0)⌝ *
      Wram.incAssn oG bG eG G *
      Assn.list inApexA inApex *
      Assn.list bfsOrdA (Q ++ List.replicate (G.n - s) 0) *
      Assn.list parA par *
      Assn.list depthA depth *
      Assn.list visA vis

def agApexBfsCost (n m : ℕ) : ℕ := 180 * m + 120 * n + 140

private lemma agBfsInnerInv_step_push {G : Graph} {B : Finset ℕ} {r0 : ℕ}
    {Q0 Q par depth vis : List ℕ} {hd0 du0 t w : ℕ}
    (hBsub : B ⊆ Finset.range G.n)
    (hin : AgBfsInnerInv G B r0 Q0 Q par depth vis hd0 du0 t)
    (ht : t < (Wram.incNbrList G (Q.getD hd0 0)).length)
    (hw_eq : w = (Wram.incNbrList G (Q.getD hd0 0)).getD t 0)
    (hwB : w ∈ B) (hw_nQ : w ∉ Q) :
    AgBfsInnerInv G B r0 Q0 (Q ++ [w]) (par.set w (Q.getD hd0 0)) (depth.set w (du0 + 1)) (vis.set w 1)
      hd0 du0 (t + 1) := by
  have ⟨hvisL, hparL, hdepL, hQnd, hhd0, hQ0, htake, hdu0, hQB, hvisIff, hvis01,
    hparR, hdepR, hparSpec, hmono, hbound, hprev, hcur⟩ := hin
  wr_set u0 := Q.getD hd0 0
  have hu0_Q : u0 ∈ Q := by dsimp only [u0]; rw [List.getD_eq_getElem _ _ hhd0]; exact List.getElem_mem hhd0
  have hu0_B : u0 ∈ B := hQB u0 hu0_Q
  have hu0_lt : u0 < G.n := Finset.mem_range.mp (hBsub hu0_B)
  have hw_lt : w < G.n := Finset.mem_range.mp (hBsub hwB)
  have hr0_Q : r0 ∈ Q := by rw [← hQ0, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hw_ne_r0 : w ≠ r0 := fun h => hw_nQ (h ▸ hr0_Q)
  have hw_ne_u0 : w ≠ u0 := fun h => hw_nQ (h ▸ hu0_Q)
  have hw_nbr : w ∈ Wram.incNbrList G u0 := by
    rw [hw_eq, List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hadj_wu : G.adj.Adj w u0 :=
    (Wram.adj_iff_mem_incNbrList.mpr ⟨hw_ne_u0.symm, hw_nbr⟩).symm
  have hQ_take' : (Q ++ [w]).take (hd0 + 1) = Q.take (hd0 + 1) :=
    List.take_append_of_le_length (by wr_omega)
  have hQ_get_lt : ∀ k < Q.length, (Q ++ [w]).getD k 0 = Q.getD k 0 := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hk, List.getD_eq_getElem _ _ hk]
  have hQ_get_last : (Q ++ [w]).getD Q.length 0 = w := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]; simp
  refine ⟨by simp [hvisL], by simp [hparL], by simp [hdepL],
    List.nodup_append.mpr ⟨hQnd, List.nodup_singleton w, fun x hx y hy hxy => by
      simp at hy; subst hy; subst hxy; exact hw_nQ hx⟩,
    by simp; wr_omega, by rw [hQ_get_lt 0 (by wr_omega)]; exact hQ0,
    by rw [hQ_take', htake],
    by rw [hQ_get_lt hd0 hhd0, getD_set_ne_ag (by wr_omega) hw_ne_u0]; exact hdu0,
    fun v hv => by rw [List.mem_append, List.mem_singleton] at hv; rcases hv with hv | rfl; exact hQB v hv; exact hwB,
    fun v hv => by
      by_cases hvw : v = w
      · subst hvw; rw [getD_set_self_ag (by wr_omega : v < vis.length)]; simp
      · rw [getD_set_ne_ag (by wr_omega : v < vis.length) (Ne.symm hvw), hvisIff v hv]; simp [hvw],
    fun v hv => by
      by_cases hvw : v = w
      · subst hvw; right; exact getD_set_self_ag (by wr_omega : v < vis.length)
      · rw [getD_set_ne_ag (by wr_omega : v < vis.length) (Ne.symm hvw)]; exact hvis01 v hv,
    by rw [getD_set_ne_ag (by rw [hparL]; exact Finset.mem_range.mp (hBsub (hQB r0 hr0_Q))) hw_ne_r0]; exact hparR,
    by rw [getD_set_ne_ag (by rw [hdepL]; exact Finset.mem_range.mp (hBsub (hQB r0 hr0_Q))) hw_ne_r0]; exact hdepR,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hvr
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hvQ | rfl
    · have hvw : v ≠ w := fun h => hw_nQ (h ▸ hvQ)
      obtain ⟨hpQ, hadj, hdp⟩ := hparSpec v hvQ hvr
      have hpw : par.getD v 0 ≠ w := fun h => hw_nQ (h ▸ hpQ)
      have hv_lt : v < G.n := Finset.mem_range.mp (hBsub (hQB v hvQ))
      have hp_lt : par.getD v 0 < G.n := Finset.mem_range.mp (hBsub (hQB _ hpQ))
      rw [getD_set_ne_ag (by wr_omega) hvw.symm, getD_set_ne_ag (by wr_omega) hpw.symm, getD_set_ne_ag (by wr_omega) hvw.symm]
      exact ⟨List.mem_append_left _ hpQ, hadj, hdp⟩
    · rw [getD_set_self_ag (by wr_omega), getD_set_self_ag (by wr_omega), getD_set_ne_ag (by wr_omega) hw_ne_u0]
      exact ⟨List.mem_append_left _ hu0_Q, hadj_wu, by rw [hdu0]⟩
  · intro a b hab hb
    simp only [List.length_append, List.length_singleton] at hb
    by_cases hb_lt : b < Q.length
    · rw [hQ_get_lt a (by wr_omega), hQ_get_lt b hb_lt]
      have ha_n : Q.getD a 0 ≠ w := fun h => hw_nQ (by rw [← h, List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      have hb_n : Q.getD b 0 ≠ w := fun h => hw_nQ (by rw [← h, List.getD_eq_getElem _ _ hb_lt]; exact List.getElem_mem _)
      have ha_lt : Q.getD a 0 < G.n := Finset.mem_range.mp (hBsub (hQB _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)))
      have hb_lt' : Q.getD b 0 < G.n := Finset.mem_range.mp (hBsub (hQB _ (by rw [List.getD_eq_getElem _ _ hb_lt]; exact List.getElem_mem _)))
      rw [getD_set_ne_ag (by wr_omega) ha_n.symm, getD_set_ne_ag (by wr_omega) hb_n.symm]
      exact hmono a b hab hb_lt
    · have hb_eq : b = Q.length := by wr_omega
      subst hb_eq
      rw [hQ_get_lt a hab, hQ_get_last, getD_set_self_ag (by wr_omega)]
      have ha_n : Q.getD a 0 ≠ w := fun h => hw_nQ (by rw [← h, List.getD_eq_getElem _ _ hab]; exact List.getElem_mem _)
      have ha_lt : Q.getD a 0 < G.n := Finset.mem_range.mp (hBsub (hQB _ (by rw [List.getD_eq_getElem _ _ hab]; exact List.getElem_mem _)))
      rw [getD_set_ne_ag (by wr_omega) ha_n.symm]
      by_cases ha_ge : hd0 ≤ a
      · exact hbound a ha_ge hab
      · have hle := hmono a hd0 (by wr_omega) hhd0
        change depth.getD (Q.getD a 0) 0 ≤ depth.getD u0 0 at hle
        wr_omega
  · intro k hk hkl
    simp only [List.length_append, List.length_singleton] at hkl
    by_cases hk_lt : k < Q.length
    · rw [hQ_get_lt k hk_lt]
      have hk_n : Q.getD k 0 ≠ w := fun h => hw_nQ (by rw [← h, List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem _)
      have hk_lt' : Q.getD k 0 < G.n := Finset.mem_range.mp (hBsub (hQB _ (by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem _)))
      rw [getD_set_ne_ag (by wr_omega) hk_n.symm]
      exact hbound k hk hk_lt
    · have hk_eq : k = Q.length := by wr_omega
      subst hk_eq; rw [hQ_get_last, getD_set_self_ag (by wr_omega)]
  · intro r hr w' hw' hw'B
    rw [hQ_get_lt r (by wr_omega)] at hw'
    exact List.mem_append_left _ (hprev r hr w' hw' hw'B)
  · intro idx hidx hlen hB
    rw [hQ_get_lt hd0 hhd0] at hlen hB ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
    · exact List.mem_append_left _ (hcur idx hlt hlen hB)
    · rw [← hw_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)

private def AgBfsInnerLoopInv (G : Graph) (B : Finset ℕ) (r0 : ℕ)
    (Q0 Q par depth vis : List ℕ) (hd0 du0 t : ℕ) : Prop :=
  t ≤ (Wram.incNbrList G (Q0.getD hd0 0)).length ∧ AgBfsInnerInv G B r0 Q0 Q par depth vis hd0 du0 t

set_option maxHeartbeats 800000 in
theorem agApexBfs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some agApexBfs) :
    Meets w p f ((agApexBfsSpec w).withCost fun x _ => agApexBfsCost x.1.n x.1.m) := by
  sep_enter ⟨G, B, r0, inApex, eG⟩ with hG hBsub hBconn hr0B hinLen hinIff hin01 hnW hmW hw1
  have hr0_lt : r0 < G.n := Finset.mem_range.mp (hBsub hr0B)
  have hBcard_le : B.card ≤ G.n := (Finset.card_le_card hBsub).trans (by simp)
  have hsumB : ∑ u ∈ B, (Wram.incNbrList G u).length ≤ 2 * G.m := agBfs_sum_deg_le hBsub
  have hinc_unfold : Wram.incAssn oG bG eG G =
      Assn.list oG (offsets G.n (Wram.incNbrList G)) *
      Assn.list bG (targets G.n (Wram.incNbrList G)) *
      Assn.list eG (targets G.n (Wram.incEidList G)) := rfl
  sep_apply hinc_unfold
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  wr_set vis0 := (List.replicate G.n 0).set r0 1
  wr_set par0 := (List.replicate G.n 0).set r0 r0
  wr_set dep0 := (List.replicate G.n 0).set r0 0
  have hbfs0_eq : (List.replicate G.n 0).set 0 r0 = [r0] ++ List.replicate (G.n - 1) 0 := by
    cases hgn : G.n with
    | zero => wr_omega
    | succ k => simp [List.replicate_succ]
  sep_apply (congrArg (Assn.list bfsOrdA) hbfs0_eq)
  have hinv0 : AgBfsInv G B r0 [r0] par0 dep0 vis0 0 := by
    refine ⟨by simp [vis0], by simp [par0], by simp [dep0], List.nodup_singleton r0,
      le_rfl, Nat.zero_le _, rfl, fun v hv => by simp at hv; subst hv; exact hr0B,
      fun v hv => ?_, fun v hv => ?_, getD_set_self_ag (by simp [hr0_lt]),
      getD_set_self_ag (by simp [hr0_lt]), fun v hv hne => by simp at hv; exact (hne hv).elim,
      fun a b hab hb => by simp at hb; wr_omega, fun k _ hk _ => by
        simp only [List.length_singleton] at hk
        have hk0 : k = 0 := by wr_omega
        subst hk0; wr_omega,
      fun r hr => by wr_omega⟩
    · by_cases hvr : v = r0
      · subst hvr; rw [getD_set_self_ag (by simp [hr0_lt])]; simp
      · rw [getD_set_ne_ag (by simp [hv]) (Ne.symm hvr), getD_replicate_zero]; simp [hvr]
    · by_cases hvr : v = r0
      · subst hvr; right; exact getD_set_self_ag (by simp [hr0_lt])
      · left; rw [getD_set_ne_ag (by simp [hv]) (Ne.symm hvr), getD_replicate_zero]
  have hrem_deg : ∀ (Q : List ℕ) (hd : ℕ), Q.Nodup → (∀ v ∈ Q, v ∈ B) → hd ≤ Q.length →
      ((Q.take hd).map fun u => (Wram.incNbrList G u).length).sum ≤ ∑ u ∈ B, (Wram.incNbrList G u).length := by
    intro Q hd hnd hsub _
    rw [← List.sum_toFinset _ hnd.take]
    exact Finset.sum_le_sum_of_subset fun v hv => hsub v (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hQ_le_B : ∀ (Q : List ℕ), Q.Nodup → (∀ v ∈ Q, v ∈ B) → Q.length ≤ B.card := by
    intro Q hnd hsub
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun v hv => hsub v (List.mem_toFinset.mp hv)
  let remDeg : List ℕ → ℕ → ℕ := fun Q hd =>
    (∑ u ∈ B, (Wram.incNbrList G u).length) - ((Q.take hd).map fun u => (Wram.incNbrList G u).length).sum
  sep_while
    (fun (st : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let Q := st.1; let par := st.2.1; let depth := st.2.2.1; let vis := st.2.2.2.1
      let hd := st.2.2.2.2.1; let u_ := st.2.2.2.2.2.1; let du_ := st.2.2.2.2.2.2.1
      let lo_ := st.2.2.2.2.2.2.2.1; let hi_ := st.2.2.2.2.2.2.2.2.1
      let deg_ := st.2.2.2.2.2.2.2.2.2.1; let t_ := st.2.2.2.2.2.2.2.2.2.2.1
      let w_ := st.2.2.2.2.2.2.2.2.2.2.2
      ⟨[oG, bG, inApexA, r0, bfsOrdA, parA, depthA, visA, hd, Q.length, u_, du_, lo_, hi_, deg_, t_, w_],
       AgBfsInv G B r0 Q par depth vis hd,
       85 * remDeg Q hd + 95 * (B.card - hd) + 15,
       [Assn.list oG (offsets G.n (Wram.incNbrList G)),
        Assn.list bG (targets G.n (Wram.incNbrList G)),
        Assn.list eG (targets G.n (Wram.incEidList G)),
        Assn.list inApexA inApex,
        Assn.list bfsOrdA (Q ++ List.replicate (G.n - Q.length) 0),
        Assn.list parA par,
        Assn.list depthA depth,
        Assn.list visA vis]⟩)
    (fun st => B.card - st.2.2.2.2.1)
    from ([r0], par0, dep0, vis0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨Q, par, depth, vis, hd, u_, du_, lo_, hi_, deg_, t_, w_⟩
  · -- Outer loop body: `hd < Q.length`
    have hhd_lt : hd < Q.length := by wr_omega
    have hQleB : Q.length ≤ B.card := hQ_le_B Q hinv.2.2.2.1 hinv.2.2.2.2.2.2.2.1
    have hQ_len_n : (Q ++ List.replicate (G.n - Q.length) 0).length = G.n := by
      rw [List.length_append, List.length_replicate]; wr_omega
    have hu_get : (Q ++ List.replicate (G.n - Q.length) 0)[hd]'(by rw [hQ_len_n]; wr_omega) = Q[hd]'hhd_lt :=
      List.getElem_append_left hhd_lt
    have hlen_off : (offsets G.n (Wram.incNbrList G)).length = G.n + 1 := length_offsets G.n _
    sep_step -- u
    wr_set u0 := Q[hd]'hhd_lt
    have hu_eq : u = u0 := by rw [hu]; exact hu_get
    clear hu; subst u
    have hu0_B : u0 ∈ B := hinv.2.2.2.2.2.2.2.1 u0 (List.getElem_mem hhd_lt)
    have hu0_lt : u0 < G.n := Finset.mem_range.mp (hBsub hu0_B)
    have hu0_getD : Q.getD hd 0 = u0 := List.getD_eq_getElem _ _ hhd_lt
    have hdepthL : depth.length = G.n := hinv.2.2.1
    have hparL : par.length = G.n := hinv.2.1
    have hvisL : vis.length = G.n := hinv.1
    sep_step -- hd := hd + 1
    sep_step -- du
    sep_step -- lo
    have hlo_eq : (offsets G.n (Wram.incNbrList G))[u0]'(by rw [hlen_off]; wr_omega) =
        start (Wram.incNbrList G) u0 := offsets_getElem_eq (Wram.incNbrList G) (by wr_omega)
    rw [hlo_eq] at hlo; subst hlo
    sep_step -- hi
    have hhi_eq : (offsets G.n (Wram.incNbrList G))[u0 + 1]'(by rw [hlen_off]; wr_omega) =
        start (Wram.incNbrList G) u0 + (Wram.incNbrList G u0).length := by
      rw [offsets_getElem_eq (Wram.incNbrList G) (by wr_omega), start_succ]
    rw [hhi_eq] at hhi; subst hhi
    sep_step -- deg
    sep_step -- t := 0
    have hdu_le_hd : ∀ (i : ℕ), i < Q.length → depth.getD (Q.getD i 0) 0 ≤ i := by
      intro i hi
      induction i with
      | zero => rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1]
      | succ k ih =>
        have hk : k < Q.length := by wr_omega
        have hstep_d : depth.getD (Q.getD (k + 1) 0) 0 ≤ depth.getD (Q.getD k 0) 0 + 1 := by
          have hv_mem : Q.getD (k + 1) 0 ∈ Q := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          by_cases hvr : Q.getD (k + 1) 0 = r0
          · rw [hvr, hinv.2.2.2.2.2.2.2.2.2.2.2.1]; wr_omega
          · obtain ⟨hpQ, _, hdp⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hv_mem hvr
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hpQ
            have hlt_idx : idx < k + 1 := by
              by_contra hge
              rcases eq_or_lt_of_le (show k + 1 ≤ idx by wr_omega) with rfl | hgt
              · have : par.getD (Q.getD (k + 1) 0) 0 = Q.getD (k + 1) 0 := by
                  rw [← heq, List.getD_eq_getElem _ _ hi]
                rw [this] at hdp; wr_omega
              · have hmono := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) idx hgt hidx
                rw [List.getD_eq_getElem _ _ hidx, heq] at hmono; wr_omega
            have hle_k : depth.getD (Q.getD idx 0) 0 ≤ depth.getD (Q.getD k 0) 0 := by
              rcases eq_or_lt_of_le (show idx ≤ k by wr_omega) with rfl | hlt'
              · exact le_rfl
              · exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx k hlt' hk
            rw [List.getD_eq_getElem _ _ hidx, heq] at hle_k; wr_omega
        have := ih hk; wr_omega
    have hdu0_lt_n : depth.getD u0 0 < G.n := by
      have := hdu_le_hd hd hhd_lt; rw [hu0_getD] at this; wr_omega
    have htake_sum : ((Q.take (hd + 1)).map fun v => (Wram.incNbrList G v).length).sum =
        ((Q.take hd).map fun v => (Wram.incNbrList G v).length).sum + (Wram.incNbrList G u0).length := by
      rw [List.take_succ_eq_append_getElem hhd_lt, List.map_append, List.sum_append]; simp [u0]
    have hsum_step : ((Q.take hd).map fun v => (Wram.incNbrList G v).length).sum + (Wram.incNbrList G u0).length ≤
        ∑ v ∈ B, (Wram.incNbrList G v).length := by
      rw [← htake_sum]; exact hrem_deg Q (hd + 1) hinv.2.2.2.1 hinv.2.2.2.2.2.2.2.1 hhd_lt
    have hinner0 : AgBfsInnerInv G B r0 Q Q par depth vis hd (depth.getD u0 0) 0 :=
      ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hhd_lt, hinv.2.2.2.2.2.2.1, rfl,
       by rw [hu0_getD], hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1,
       hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1,
       hinv.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun k hk hkl => by rw [← hu0_getD]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk hkl hhd_lt,
       hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, fun idx hidx => by wr_omega⟩
    sep_while
      (fun (st : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
        let Q' := st.1; let par' := st.2.1; let depth' := st.2.2.1; let vis' := st.2.2.2.1
        let t := st.2.2.2.2.1; let w_i := st.2.2.2.2.2
        ⟨[oG, bG, inApexA, r0, bfsOrdA, parA, depthA, visA, hd + 1, Q'.length, u0, depth.getD u0 0,
          start (Wram.incNbrList G) u0, start (Wram.incNbrList G) u0 + (Wram.incNbrList G u0).length,
          (Wram.incNbrList G u0).length, t, w_i],
         AgBfsInnerLoopInv G B r0 Q Q' par' depth' vis' hd (depth.getD u0 0) t,
         85 * ((Wram.incNbrList G u0).length - t) + 85 * (remDeg Q hd - (Wram.incNbrList G u0).length) + 95 * (B.card - (hd + 1)) + 25,
         [Assn.list oG (offsets G.n (Wram.incNbrList G)),
          Assn.list bG (targets G.n (Wram.incNbrList G)),
          Assn.list eG (targets G.n (Wram.incEidList G)),
          Assn.list inApexA inApex,
          Assn.list bfsOrdA (Q' ++ List.replicate (G.n - Q'.length) 0),
          Assn.list parA par',
          Assn.list depthA depth',
          Assn.list visA vis']⟩)
      (fun st => (Wram.incNbrList G u0).length - st.2.2.2.2.1)
      from (Q, par, depth, vis, 0, w_)
      with ⟨Q', par', depth', vis', t, w_i⟩
    · -- Inner loop body: `t < deg`
      have ht_lt : t < (Wram.incNbrList G u0).length := by wr_omega
      have hin := hinv_1.2
      have hhd_lt' : hd < Q'.length := hin.2.2.2.2.1
      have hQ'u0 : Q'.getD hd 0 = u0 := by
        have h1 : (Q'.take (hd + 1)).getD hd 0 = (Q.take (hd + 1)).getD hd 0 := congrArg (·.getD hd 0) hin.2.2.2.2.2.2.1
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take] at h1
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take] at h1
        rw [List.getD_eq_getElem _ _ hhd_lt']; exact h1
      have htarg_u0 : start (Wram.incNbrList G) u0 + t < (targets G.n (Wram.incNbrList G)).length := by
        rw [length_targets]; have hle := start_mono (Wram.incNbrList G) (show u0 + 1 ≤ G.n by wr_omega)
        rw [start_succ] at hle; wr_omega
      have hget_w : (targets G.n (Wram.incNbrList G))[start (Wram.incNbrList G) u0 + t]'htarg_u0 =
          (Wram.incNbrList G u0)[t]'ht_lt := targets_getElem_add_eq (Wram.incNbrList G) hu0_lt ht_lt
      sep_step -- w
      wr_set w0 := (Wram.incNbrList G u0)[t]'ht_lt
      have hw_eq : w_1 = w0 := by rw [hw_1]; exact hget_w
      clear hw_1; subst hw_eq
      have hw0_lt : w0 < G.n := Wram.incNbrList_lt hG (List.getElem_mem ht_lt)
      have hvis'L : vis'.length = G.n := hin.1
      have hpar'L : par'.length = G.n := hin.2.1
      have hdep'L : depth'.length = G.n := hin.2.2.1
      have hw0_getD : (Wram.incNbrList G (Q'.getD hd 0)).getD t 0 = w0 := by
        rw [hQ'u0, List.getD_eq_getElem _ _ ht_lt]
      sep_step -- if mem[inApex + w0] == 1
      · have hw0_B : w0 ∈ B := (hinIff w0 hw0_lt).mp (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega)
        sep_step -- if mem[vis' + w0] == 0
        · have hw0_nQ : w0 ∉ Q' := by
            intro hmem
            have h1 := (hin.2.2.2.2.2.2.2.2.2.1 w0 hw0_lt).mpr hmem
            rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1; wr_omega
          have hQ'lt : Q'.length < G.n := by
            have h1 : Q'.toFinset ⊂ B := Finset.ssubset_iff_subset_ne.mpr
              ⟨fun v hv => hin.2.2.2.2.2.2.2.2.1 v (List.mem_toFinset.mp hv),
               fun hEq => hw0_nQ (List.mem_toFinset.mp (hEq.symm ▸ hw0_B))⟩
            have h2 := Finset.card_lt_card h1
            rw [List.toFinset_card_of_nodup hin.2.2.2.1] at h2; wr_omega
          have hbfslen : (Q' ++ List.replicate (G.n - Q'.length) 0).length = G.n := by
            rw [List.length_append, List.length_replicate]; wr_omega
          have hdu0_w : depth.getD u0 0 + 1 < 2 ^ w := by wr_omega
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- 4 seq_assoc + vis, par, depth, bfsOrd
          sep_apply (congrArg (Assn.list bfsOrdA) (list_append_replicate_set hQ'lt))
          have hstep := agBfsInnerInv_step_push hBsub hin (by rw [hQ'u0]; exact ht_lt) hw0_getD.symm hw0_B hw0_nQ
          rw [hQ'u0] at hstep
          sep_run
          exact ⟨by rw [hu0_getD]; wr_omega, hstep⟩
        · have hw0_Q : w0 ∈ Q' := by
            rcases hin.2.2.2.2.2.2.2.2.2.2.1 w0 hw0_lt with h0 | h1
            · rw [List.getD_eq_getElem _ _ (by wr_omega)] at h0; wr_omega
            · exact (hin.2.2.2.2.2.2.2.2.2.1 w0 hw0_lt).mp h1
          sep_run
          refine ⟨by rw [hu0_getD]; wr_omega, hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.1,
            hin.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.1,
            hin.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hin.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
          intro idx hidx hlen hB
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
          · exact hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hlt hlen hB
          · rw [hw0_getD]; exact hw0_Q
      · have hw0_nB : w0 ∉ B := fun hB => by
          have h1 := (hinIff w0 hw0_lt).mpr hB
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1; wr_omega
        sep_run
        refine ⟨by rw [hu0_getD]; wr_omega, hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.1,
          hin.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.1,
          hin.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hin.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro idx hidx hlen hB
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · exact hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hlt hlen hB
        · rw [hw0_getD] at hB; exact (hw0_nB hB).elim
    · exact ⟨Nat.zero_le _, hinner0⟩
    · -- Inner loop exit credits
      have ht_le : t ≤ (Wram.incNbrList G u0).length := by have := hinv_1.1; rwa [hu0_getD] at this
      have ht_eq : t = (Wram.incNbrList G u0).length := by wr_omega
      have hrem_eq : remDeg Q' (hd + 1) = remDeg Q hd - (Wram.incNbrList G u0).length := by
        dsimp only [remDeg]; rw [hinv_1.2.2.2.2.2.2.2.1, htake_sum]; wr_omega
      have hrem_ge : (Wram.incNbrList G u0).length ≤ remDeg Q hd := by dsimp only [remDeg]; wr_omega
      simp only [Expr.size]; rw [hrem_eq]; push_cast; wr_omega
    · -- Inner loop exit invariant (`AgBfsInv ... (hd + 1)`)
      have ht_le : t ≤ (Wram.incNbrList G u0).length := by have := hinv_1.1; rwa [hu0_getD] at this
      have ht_eq : t = (Wram.incNbrList G u0).length := by wr_omega
      have hin := hinv_1.2
      have hhd_lt' : hd < Q'.length := hin.2.2.2.2.1
      have hQ'u0 : Q'.getD hd 0 = u0 := by
        have h1 : (Q'.take (hd + 1)).getD hd 0 = (Q.take (hd + 1)).getD hd 0 := congrArg (·.getD hd 0) hin.2.2.2.2.2.2.1
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take] at h1
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take] at h1
        rw [List.getD_eq_getElem _ _ hhd_lt']; exact h1
      refine ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, by wr_omega, by wr_omega, hin.2.2.2.2.2.1,
        hin.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.1,
        hin.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hin.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · intro k hk hkl hhd1
        have h1 := hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (by wr_omega) hkl
        have h2 := hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd (hd + 1) (Nat.lt_succ_self hd) hhd1
        rw [hin.2.2.2.2.2.2.2.1] at h2; wr_omega
      · intro r hr w' hw' hw'B
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hlt w' hw' hw'B
        · rcases List.getElem_of_mem hw' with ⟨idx, hidx, hEq⟩
          have hidx_t : idx < t := by rw [ht_eq, ← hQ'u0]; exact hidx
          have hres := hin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx_t hidx
          rw [List.getD_eq_getElem _ _ hidx, hEq] at hres
          exact hres hw'B
  · -- Outer loop exit: `hd = Q.length`!
    have hhd_le : hd ≤ Q.length := hinv.2.2.2.2.2.1
    have hhd_eq : hd = Q.length := by wr_omega
    subst hd
    have hcomplete : Q.toFinset = B := agBfsInv_complete hBconn hinv
    have hQlen_card : Q.length = B.card := by rw [← hcomplete, List.toFinset_card_of_nodup hinv.2.2.2.1]
    have hQpos : 1 ≤ Q.length := hinv.2.2.2.2.1
    have hQnd : Q.Nodup := hinv.2.2.2.1
    have hQ0 : Q.getD 0 0 = r0 := hinv.2.2.2.2.2.2.1
    have hparL : par.length = G.n := hinv.2.1
    have hdepL : depth.length = G.n := hinv.2.2.1
    have hvisL : vis.length = G.n := hinv.1
    have hparR : par.getD r0 0 = r0 := hinv.2.2.2.2.2.2.2.2.2.2.1
    have hdepR : depth.getD r0 0 = 0 := hinv.2.2.2.2.2.2.2.2.2.2.2.1
    have hparB : ∀ v ∈ B, v ≠ r0 → par.getD v 0 ∈ B ∧ G.adj.Adj v (par.getD v 0) ∧
        depth.getD (par.getD v 0) 0 + 1 = depth.getD v 0 := by
      intro v hv hne
      have hvQ : v ∈ Q := List.mem_toFinset.mp (hcomplete.symm ▸ hv)
      obtain ⟨hpQ, hadj, hdp⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 v hvQ hne
      exact ⟨hinv.2.2.2.2.2.2.2.1 _ hpQ, hadj, hdp⟩
    have hmono : ∀ a b, a < b → b < Q.length → depth.getD (Q.getD a 0) 0 ≤ depth.getD (Q.getD b 0) 0 :=
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    sep_apply hinc_unfold.symm
    sep_step -- return tl
  · unfold agApexBfsCost
    have hrem0 : remDeg [r0] 0 ≤ 2 * G.m := by dsimp only [remDeg]; wr_omega
    push_cast; wr_omega

/-! ## Procedure 3: `agAttach` -/

/-- For each of the `side * side` spaced points `idx = a * side + b`, find its attachment vertex
in `S_apex` from `M.edge[gm + cellY]`, recording `attach[idx]`, `coordR[idx]`, `coordC[idx]`,
incrementing `leafDeg[att]`, and setting `repLeaf[att] := idx`. -/
wram_def agAttach (gAddr, clEdges, inApex, mgn, side, spc, q, gm, attach, coordR, coordC, leafDeg, repLeaf) {
  idx := 0
  a := 0
  r := 0
  b := 0
  c := 0
  y := 0
  eIdx := 0
  ea := 0
  eb := 0
  att := 0
  while a < side {
    r := mgn + a * spc
    b := 0
    while b < side {
      c := mgn + b * spc
      y := r * q + c
      eIdx := mem[clEdges + gm + y]
      ea := mem[gAddr + 2 + eIdx + eIdx]
      eb := mem[gAddr + 2 + eIdx + eIdx + 1]
      att := eb
      if mem[inApex + ea] == 1 {
        att := ea
      }
      mem[attach + idx] := att
      mem[coordR + idx] := r
      mem[coordC + idx] := c
      mem[leafDeg + att] := mem[leafDeg + att] + 1
      mem[repLeaf + att] := idx
      idx := idx + 1
      b := b + 1
    }
    a := a + 1
  }
  return 0
}

/-- Pure attachment vertex of the `idx`-th spaced point in `Y` as computed by `agAttach`. -/
def agAttachVert (h p : ℕ) (G : Graph) (M : MinorModel) (inApex : List ℕ) (idx : ℕ) : ℕ :=
  let y := agCellY h p idx
  let eIdx := M.edge.getD ((grid (apexGridOrder h p) (apexGridOrder h p)).m + y) 0
  let e := G.edges.getD eIdx (0, 0)
  if inApex.getD e.1 0 = 1 then e.1 else e.2

lemma agAttachVert_spec {h p idx : ℕ} {G : Graph} {M : MinorModel} {inApex : List ℕ}
    (hG : G.IsValid)
    (hM : M.IsModel (apexGrid (apexGridOrder h p)) G)
    (_hinLen : inApex.length = G.n)
    (hinIff : ∀ v < G.n, inApex.getD v 0 = 1 ↔ v ∈ M.branch.getD (apexGridOrder h p * apexGridOrder h p) [])
    (hidx : idx < agNumY h p) :
    let att := agAttachVert h p G M inApex idx
    att ∈ M.branchSet (apexGridOrder h p * apexGridOrder h p) ∧
    att < G.n ∧
    ∃ z ∈ M.branchSet (agCellY h p idx), G.adj.Adj att z := by
  wr_set q := apexGridOrder h p
  wr_set y := agCellY h p idx
  have hy : y < q * q := agCellY_lt hidx
  obtain ⟨hltA, hAe⟩ := apexGrid_edges_apex hy
  obtain ⟨hm, va, hva, vb, hvb, hjn⟩ := hM.2.2.2.2.2 ⟨apexEdgeIdx q y, hltA⟩
  rw [hAe] at hva hvb
  have hvne : va ≠ vb := fun h => by
    subst h
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 y (Nat.lt_succ_of_lt hy) (q * q) (Nat.lt_succ_self _)
      (Nat.ne_of_lt hy)) hva hvb
  have hGadj : G.adj.Adj vb va :=
    ⟨hvne.symm, G.edge ⟨M.edge.getD (apexEdgeIdx q y) 0, hm⟩, List.getElem_mem hm, Or.symm hjn⟩
  wr_set e0 := G.edge ⟨M.edge.getD (apexEdgeIdx q y) 0, hm⟩
  have he_eq : G.edges.getD (M.edge.getD ((grid q q).m + y) 0) (0, 0) = e0 := by
    change G.edges.getD (M.edge.getD (apexEdgeIdx q y) 0) (0, 0) = G.edges[M.edge.getD (apexEdgeIdx q y) 0]'hm
    exact List.getD_eq_getElem _ _ hm
  have hval : e0.1 < G.n ∧ e0.2 < G.n := hG e0 (List.getElem_mem hm)
  unfold agAttachVert
  dsimp only
  rw [he_eq]
  rcases hjn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hnot : e0.1 ∉ M.branch.getD (q * q) [] := by
      rw [h1]; exact Set.disjoint_left.mp (hM.2.2.2.2.1 y (Nat.lt_succ_of_lt hy) (q * q) (Nat.lt_succ_self _)
        (Nat.ne_of_lt hy)) hva
    have hne1 : inApex.getD e0.1 0 ≠ 1 := fun h => hnot ((hinIff _ hval.1).mp h)
    simp only [hne1, ↓reduceIte, h2]
    exact ⟨hvb, hM.2.2.1 (q * q) (Nat.lt_succ_self _) vb hvb, va, hva, hGadj⟩
  · have heq1 : inApex.getD e0.1 0 = 1 := (hinIff _ hval.1).mpr (by rw [h1]; exact hvb)
    have hite : (if inApex.getD e0.1 0 = 1 then e0.1 else e0.2) = e0.1 := by simp only [heq1, ↓reduceIte]
    rw [hite, h1]
    exact ⟨hvb, hM.2.2.1 (q * q) (Nat.lt_succ_self _) vb hvb, va, hva, hGadj⟩

/-- Invariant after processing the first `t` spaced points `0 .. t - 1` in `agAttach`. -/
def AgAttachInv (h p : ℕ) (G : Graph) (M : MinorModel) (inApex attArr rArr cArr lDeg rLeaf : List ℕ) (t : ℕ) : Prop :=
  attArr.length = agNumY h p ∧ rArr.length = agNumY h p ∧ cArr.length = agNumY h p ∧
  lDeg.length = G.n ∧ rLeaf.length = G.n ∧
  (∀ i < t, attArr.getD i 0 = agAttachVert h p G M inApex i ∧
            rArr.getD i 0 = (agCoordY h p i).1 ∧
            cArr.getD i 0 = (agCoordY h p i).2) ∧
  (∀ v < G.n, lDeg.getD v 0 = ((Finset.range t).filter fun i => agAttachVert h p G M inApex i = v).card) ∧
  (∀ v < G.n, 0 < lDeg.getD v 0 → rLeaf.getD v 0 < t ∧ agAttachVert h p G M inApex (rLeaf.getD v 0) = v)

/-- Specification of `agAttach`. -/
def agAttachSpec (w h p : ℕ) : Spec (Graph × MinorModel × List ℕ) where
  pre := fun (G, M, inApex) args =>
    let q := apexGridOrder h p
    ⨆ (gAddr : ℕ) (clEdges : ℕ) (inApexA : ℕ) (attA : ℕ) (rA : ℕ) (cA : ℕ) (ldA : ℕ) (rlA : ℕ),
    ⌜args = [gAddr, clEdges, inApexA, agMargin h p, agSide h p, agSpacing h, q, (grid q q).m,
             attA, rA, cA, ldA, rlA] ∧
      G.IsValid ∧ M.IsModel (apexGrid q) G ∧
      inApex.length = G.n ∧
      (∀ v < G.n, inApex.getD v 0 = 1 ↔ v ∈ M.branch.getD (q * q) []) ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      clEdges + (apexGrid q).m + 1 < 2 ^ w ∧
      (apexGrid q).m + agNumY h p + q * q + 10 < 2 ^ w ∧
      G.n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      Assn.list clEdges M.edge *
      Assn.list inApexA inApex *
      Assn.list attA (List.replicate (agNumY h p) 0) *
      Assn.list rA (List.replicate (agNumY h p) 0) *
      Assn.list cA (List.replicate (agNumY h p) 0) *
      Assn.list ldA (List.replicate G.n 0) *
      Assn.list rlA (List.replicate G.n 0)
  post := fun (G, M, inApex) args res =>
    let q := apexGridOrder h p
    ⨆ (gAddr : ℕ) (clEdges : ℕ) (inApexA : ℕ) (attA : ℕ) (rA : ℕ) (cA : ℕ) (ldA : ℕ) (rlA : ℕ)
      (attArr : List ℕ) (rArr : List ℕ) (cArr : List ℕ) (lDeg : List ℕ) (rLeaf : List ℕ),
    ⌜args = [gAddr, clEdges, inApexA, agMargin h p, agSide h p, agSpacing h, q, (grid q q).m,
             attA, rA, cA, ldA, rlA] ∧ res = 0 ∧
      AgAttachInv h p G M inApex attArr rArr cArr lDeg rLeaf (agNumY h p)⌝ *
      Assn.list gAddr G.encode *
      Assn.list clEdges M.edge *
      Assn.list inApexA inApex *
      Assn.list attA attArr *
      Assn.list rA rArr *
      Assn.list cA cArr *
      Assn.list ldA lDeg *
      Assn.list rlA rLeaf

def agAttachCost (h p : ℕ) : ℕ := 120 * agNumY h p + 35 * agSide h p + 70

private def AgAttachLoopInv (h p : ℕ) (G : Graph) (M : MinorModel)
    (inApex attArr rArr cArr lDeg rLeaf : List ℕ) (k lim t : ℕ) : Prop :=
  k ≤ lim ∧ AgAttachInv h p G M inApex attArr rArr cArr lDeg rLeaf t

set_option maxHeartbeats 1200000 in
theorem agAttach_meets {w h p : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agAttach) :
    Meets w prog f ((agAttachSpec w h p).withCost fun _ _ => agAttachCost h p) := by
  sep_enter ⟨G, M, inApex⟩ with hG hM hinLen hinIff hgFit hclFit hqFit hnW hw1
  wr_set q := apexGridOrder h p
  wr_set side := agSide h p
  wr_set mgn := agMargin h p
  wr_set spc := agSpacing h
  wr_set numY := agNumY h p
  wr_set gm := (grid q q).m
  wr_set mEdge := M.edge
  have hmEdge_len : mEdge.length = gm + q * q := by
    dsimp only [mEdge, gm]; rw [hM.2.1, apexGrid_m_eq]
  have hside_pos : 0 < side := agSide_pos h p
  wr_set gFlat := G.edges.flatMap fun e => [e.1, e.2]
  have hflat_len : gFlat.length = G.m + G.m := by
    dsimp only [gFlat]
    have hgo : ∀ L : List (ℕ × ℕ), (L.flatMap fun e => [e.1, e.2]).length = L.length + L.length := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
    exact hgo G.edges
  have hflat_even : ∀ j (hj : j < G.m),
      gFlat[j + j]'(by rw [hflat_len]; wr_omega) = (G.edges[j]'hj).1 := by
    intro j hj
    dsimp only [gFlat]
    have hgo : ∀ (L : List (ℕ × ℕ)) (i : ℕ) (hi : i < L.length),
        (L.flatMap fun e => [e.1, e.2])[i + i]'(by
          have : (L.flatMap fun e => [e.1, e.2]).length = L.length + L.length := by
            clear hi; induction L with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
          wr_omega) = (L[i]'hi).1 := by
      intro L; induction L with
      | nil => intro i hi; simp at hi
      | cons e t ih =>
        intro i hi; cases i with
        | zero => simp
        | succ k =>
          have hk : k < t.length := by simp at hi; wr_omega
          simpa [show k + 1 + (k + 1) = k + k + 2 by wr_omega] using ih k hk
    exact hgo G.edges j hj
  have hflat_odd : ∀ j (hj : j < G.m),
      gFlat[j + j + 1]'(by rw [hflat_len]; wr_omega) = (G.edges[j]'hj).2 := by
    intro j hj
    dsimp only [gFlat]
    have hgo : ∀ (L : List (ℕ × ℕ)) (i : ℕ) (hi : i < L.length),
        (L.flatMap fun e => [e.1, e.2])[i + i + 1]'(by
          have : (L.flatMap fun e => [e.1, e.2]).length = L.length + L.length := by
            clear hi; induction L with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
          wr_omega) = (L[i]'hi).2 := by
      intro L; induction L with
      | nil => intro i hi; simp at hi
      | cons e t ih =>
        intro i hi; cases i with
        | zero => simp
        | succ k =>
          have hk : k < t.length := by simp at hi; wr_omega
          simpa [show k + 1 + (k + 1) + 1 = k + k + 1 + 2 by wr_omega] using ih k hk
    exact hgo G.edges j hj
  sep_apply Wram.list_encode_eq gAddr G
  have hgf_eq : Assn.list (gAddr + 1 + 1) (edgeCells G.edges) = Assn.list (gAddr + 2) gFlat := by
    congr 1
  sep_apply hgf_eq
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hq_def : apexGridOrder h p = q := rfl
  have hside_def : agSide h p = side := rfl
  have hmgn_def : agMargin h p = mgn := rfl
  have hspc_def : agSpacing h = spc := rfl
  have hnumY_def : agNumY h p = numY := rfl
  have hgm_def : (grid q q).m = gm := rfl
  have hmEdge_def : M.edge = mEdge := rfl
  have hgFlat_def : (G.edges.flatMap fun e => [e.1, e.2]) = gFlat := rfl
  have hnumY_eq : numY = side * side := rfl
  have hcoordY_eq : ∀ a b, a < side → b < side → agCoordY h p (a * side + b) = (mgn + a * spc, mgn + b * spc) := by
    intro a b _ hb
    unfold agCoordY
    rw [hside_def, hmgn_def, hspc_def,
      show (a * side + b) / side = a by rw [Nat.mul_comm a side, Nat.mul_add_div hside_pos, Nat.div_eq_of_lt hb, Nat.add_zero],
      show (a * side + b) % side = b by rw [Nat.mul_comm a side, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]]
  have hcellY_eq : ∀ a b, a < side → b < side → agCellY h p (a * side + b) = (mgn + a * spc) * q + (mgn + b * spc) := by
    intro a b ha hb
    unfold agCellY gridVertex; rw [hq_def, hcoordY_eq a b ha hb]
  have hbox_ab : ∀ a b, a < side → b < side → mgn + a * spc < q ∧ mgn + b * spc < q := by
    intro a b ha hb
    have hidx : a * side + b < agNumY h p := by
      rw [hnumY_def, hnumY_eq]
      have := Nat.mul_le_mul_right side ha; rw [Nat.succ_mul] at this; wr_omega
    have hb' := agCoordY_box hidx
    rw [hcoordY_eq a b ha hb, hq_def] at hb'; exact ⟨by wr_omega, by wr_omega⟩
  have hcellY_lt : ∀ idx < numY, agCellY h p idx < q * q := fun idx hidx => by
    rw [← hq_def]; exact agCellY_lt (by rwa [hnumY_def])
  have hedge_lt_m : ∀ idx < numY, mEdge.getD (gm + agCellY h p idx) 0 < G.m := by
    intro idx hidx
    have hy_lt : agCellY h p idx < (apexGridOrder h p) * (apexGridOrder h p) := agCellY_lt (by rwa [hnumY_def])
    obtain ⟨hltA, _⟩ := apexGrid_edges_apex hy_lt
    obtain ⟨he_lt_m, _, _, _, _, _⟩ := hM.2.2.2.2.2 ⟨apexEdgeIdx (apexGridOrder h p) (agCellY h p idx), hltA⟩
    simpa [apexEdgeIdx, hq_def, hgm_def, hmEdge_def] using he_lt_m
  have hAttDef_eq : ∀ idx < numY,
      agAttachVert h p G M inApex idx =
        let e0 := mEdge.getD (gm + agCellY h p idx) 0
        if inApex.getD (gFlat.getD (e0 + e0) 0) 0 = 1
        then gFlat.getD (e0 + e0) 0
        else gFlat.getD (e0 + e0 + 1) 0 := by
    intro idx hidx
    dsimp only
    wr_set e0 := mEdge.getD (gm + agCellY h p idx) 0
    have he0 : e0 < G.m := hedge_lt_m idx hidx
    have hg1 : e0 < G.edges.length := he0
    have hev : gFlat.getD (e0 + e0) 0 = (G.edges[e0]'hg1).1 := by
      rw [List.getD_eq_getElem _ _ (by rw [hflat_len]; wr_omega)]; exact hflat_even e0 he0
    have hod : gFlat.getD (e0 + e0 + 1) 0 = (G.edges[e0]'hg1).2 := by
      rw [List.getD_eq_getElem _ _ (by rw [hflat_len]; wr_omega)]; exact hflat_odd e0 he0
    unfold agAttachVert; dsimp only
    rw [hq_def, hgm_def, hmEdge_def, hev, hod]
    change (if inApex.getD (G.edges.getD e0 (0, 0)).1 0 = 1 then (G.edges.getD e0 (0, 0)).1 else (G.edges.getD e0 (0, 0)).2) = _
    rw [List.getD_eq_getElem _ _ hg1]
  have hAttSpec_all : ∀ idx < numY, agAttachVert h p G M inApex idx < G.n := fun idx hidx =>
    (agAttachVert_spec hG hM hinLen hinIff (by rwa [hnumY_def])).2.1
  have hinv0 : AgAttachLoopInv h p G M inApex (List.replicate numY 0) (List.replicate numY 0)
      (List.replicate numY 0) (List.replicate G.n 0) (List.replicate G.n 0) 0 side 0 :=
    ⟨Nat.zero_le _, by simp [hnumY_def], by simp [hnumY_def], by simp [hnumY_def], by simp, by simp,
     fun i hi => by wr_omega, fun v _ => by simp,
     fun v _ hpos => by rw [getD_replicate_zero] at hpos; wr_omega⟩
  clear_value q side mgn spc numY gm mEdge gFlat
  sep_while
    (fun (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let attArr := st.1; let rArr := st.2.1; let cArr := st.2.2.1; let lDeg := st.2.2.2.1; let rLeaf := st.2.2.2.2.1
      let a := st.2.2.2.2.2.1; let r_ := st.2.2.2.2.2.2.1; let b_ := st.2.2.2.2.2.2.2.1
      let c_ := st.2.2.2.2.2.2.2.2.1; let y_ := st.2.2.2.2.2.2.2.2.2.1; let e_ := st.2.2.2.2.2.2.2.2.2.2.1
      let ea_ := st.2.2.2.2.2.2.2.2.2.2.2.1; let eb_ := st.2.2.2.2.2.2.2.2.2.2.2.2.1; let at_ := st.2.2.2.2.2.2.2.2.2.2.2.2.2
      ⟨[gAddr, clEdges, inApexA, mgn, side, spc, q, gm, attA, rA, cA, ldA, rlA, a * side, a, r_, b_, c_, y_, e_, ea_, eb_, at_],
       AgAttachLoopInv h p G M inApex attArr rArr cArr lDeg rLeaf a side (a * side),
       115 * (numY - a * side) + 30 * (side - a) + 20,
       [gAddr ↦ G.n,
        (gAddr + 1) ↦ G.m,
        Assn.list (gAddr + 2) gFlat,
        Assn.list clEdges mEdge,
        Assn.list inApexA inApex,
        Assn.list attA attArr,
        Assn.list rA rArr,
        Assn.list cA cArr,
        Assn.list ldA lDeg,
        Assn.list rlA rLeaf]⟩)
    (fun st => side - st.2.2.2.2.2.1)
    from (List.replicate numY 0, List.replicate numY 0, List.replicate numY 0,
          List.replicate G.n 0, List.replicate G.n 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨attArr, rArr, cArr, lDeg, rLeaf, a, r_, b_, c_, y_, e_, ea_, eb_, at_⟩
  · have ha_lt : a < side := by wr_omega
    have ha_mul_le : a * side + side ≤ numY := by
      rw [hnumY_eq]; have := Nat.mul_le_mul_right side ha_lt; rw [Nat.succ_mul] at this; exact this
    have hbox0 : mgn + a * spc < q := (hbox_ab a 0 ha_lt hside_pos).1
    sep_step -- r := mgn + a * spc
    sep_step -- b := 0
    sep_while
      (fun (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let att' := st.1; let r' := st.2.1; let c' := st.2.2.1; let ld' := st.2.2.2.1; let rl' := st.2.2.2.2.1
        let b := st.2.2.2.2.2.1; let ci := st.2.2.2.2.2.2.1; let yi := st.2.2.2.2.2.2.2.1
        let ei := st.2.2.2.2.2.2.2.2.1; let eai := st.2.2.2.2.2.2.2.2.2.1; let ebi := st.2.2.2.2.2.2.2.2.2.2.1
        let ati := st.2.2.2.2.2.2.2.2.2.2.2
        ⟨[gAddr, clEdges, inApexA, mgn, side, spc, q, gm, attA, rA, cA, ldA, rlA, a * side + b, a,
          mgn + a * spc, b, ci, yi, ei, eai, ebi, ati],
         AgAttachLoopInv h p G M inApex att' r' c' ld' rl' b side (a * side + b),
         115 * (side - b) + 115 * (numY - (a * side + side)) + 30 * (side - (a + 1)) + 35,
         [gAddr ↦ G.n,
          (gAddr + 1) ↦ G.m,
          Assn.list (gAddr + 2) gFlat,
          Assn.list clEdges mEdge,
          Assn.list inApexA inApex,
          Assn.list attA att',
          Assn.list rA r',
          Assn.list cA c',
          Assn.list ldA ld',
          Assn.list rlA rl']⟩)
      (fun st => side - st.2.2.2.2.2.1)
      from (attArr, rArr, cArr, lDeg, rLeaf, 0, c_, y_, e_, ea_, eb_, at_)
      with ⟨att', r', c', ld', rl', b, ci, yi, ei, eai, ebi, ati⟩
    · have hb_lt : b < side := by wr_omega
      wr_set idx := a * side + b
      have hidx_lt : idx < numY := by wr_omega
      have hcoord : agCoordY h p idx = (mgn + a * spc, mgn + b * spc) := hcoordY_eq a b ha_lt hb_lt
      have hbox := hbox_ab a b ha_lt hb_lt
      have hy_eq : (mgn + a * spc) * q + (mgn + b * spc) = agCellY h p idx := (hcellY_eq a b ha_lt hb_lt).symm
      have hy_lt : agCellY h p idx < q * q := hcellY_lt idx hidx_lt
      have hmE_lt : gm + agCellY h p idx < mEdge.length := by wr_omega
      have he_eq_m : mEdge[gm + agCellY h p idx]'hmE_lt < G.m := by
        rw [← List.getD_eq_getElem _ 0 hmE_lt]; exact hedge_lt_m idx hidx_lt
      have hatt'L : att'.length = numY := by rw [← hnumY_def]; exact hinv_1.2.1
      have hr'L : r'.length = numY := by rw [← hnumY_def]; exact hinv_1.2.2.1
      have hc'L : c'.length = numY := by rw [← hnumY_def]; exact hinv_1.2.2.2.1
      have hld'L : ld'.length = G.n := hinv_1.2.2.2.2.1
      have hrl'L : rl'.length = G.n := hinv_1.2.2.2.2.2.1
      have hgm_y : gm + ((mgn + a * spc) * q + (mgn + b * spc)) < mEdge.length := by rw [hy_eq]; exact hmE_lt
      have he_eq_m' : mEdge[gm + ((mgn + a * spc) * q + (mgn + b * spc))]'hgm_y < G.m := by
        simpa only [hy_eq] using he_eq_m
      wr_set e0 := mEdge[gm + ((mgn + a * spc) * q + (mgn + b * spc))]'hgm_y
      have he0_getD : mEdge.getD (gm + agCellY h p idx) 0 = e0 := by
        rw [List.getD_eq_getElem _ _ hmE_lt]; simp only [e0, hy_eq]
      have hval_e0 := hG _ (List.getElem_mem he_eq_m')
      have hea_lt_in : gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega) < inApex.length := by
        rw [hflat_even e0 he_eq_m']; wr_omega
      have hea_lt_ld : gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega) < ld'.length := by
        rw [hflat_even e0 he_eq_m']; wr_omega
      have hea_lt_rl : gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega) < rl'.length := by
        rw [hflat_even e0 he_eq_m']; wr_omega
      have heb_lt_ld : gFlat[e0 + e0 + 1]'(by rw [hflat_len]; wr_omega) < ld'.length := by
        rw [hflat_odd e0 he_eq_m']; wr_omega
      have heb_lt_rl : gFlat[e0 + e0 + 1]'(by rw [hflat_len]; wr_omega) < rl'.length := by
        rw [hflat_odd e0 he_eq_m']; wr_omega
      have hAttDef : agAttachVert h p G M inApex idx =
          if inApex[gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega)]'hea_lt_in = 1
          then gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega)
          else gFlat[e0 + e0 + 1]'(by rw [hflat_len]; wr_omega) := by
        have h1 := hAttDef_eq idx hidx_lt
        dsimp only at h1
        rw [he0_getD, List.getD_eq_getElem _ _ (by rw [hflat_len]; wr_omega : e0 + e0 < gFlat.length),
          List.getD_eq_getElem _ _ (by rw [hflat_len]; wr_omega : e0 + e0 + 1 < gFlat.length),
          List.getD_eq_getElem _ _ hea_lt_in] at h1
        exact h1
      have hAtt_lt_n : agAttachVert h p G M inApex idx < G.n := hAttSpec_all idx hidx_lt
      have hld_lt : ld'.getD (agAttachVert h p G M inApex idx) 0 < numY := by
        rw [hinv_1.2.2.2.2.2.2.2.1 _ hAtt_lt_n]
        calc ((Finset.range idx).filter _).card ≤ (Finset.range idx).card := Finset.card_filter_le _ _
          _ = idx := Finset.card_range _
          _ < numY := hidx_lt
      have hstep_inv : AgAttachInv h p G M inApex
          (att'.set idx (agAttachVert h p G M inApex idx))
          (r'.set idx (mgn + a * spc))
          (c'.set idx (mgn + b * spc))
          (ld'.set (agAttachVert h p G M inApex idx) (ld'.getD (agAttachVert h p G M inApex idx) 0 + 1))
          (rl'.set (agAttachVert h p G M inApex idx) idx)
          (idx + 1) := by
        have hi := hinv_1.2
        refine ⟨by simp [hi.1], by simp [hi.2.1], by simp [hi.2.2.1], by simp [hi.2.2.2.1], by simp [hi.2.2.2.2.1],
          fun i hi_lt => ?_, fun v hv => ?_, fun v hv hpos => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | rfl
          · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt)]
            exact hi.2.2.2.2.2.1 i hlt
          · rw [getD_set_self_ag (by wr_omega),
                getD_set_self_ag (by wr_omega),
                getD_set_self_ag (by wr_omega), hcoord]
            exact ⟨rfl, rfl, rfl⟩
        · by_cases hvA : agAttachVert h p G M inApex idx = v
          · subst hvA
            rw [filter_range_succ_pos (fun i => agAttachVert h p G M inApex i = agAttachVert h p G M inApex idx) rfl,
              getD_set_self_ag (by wr_omega), hi.2.2.2.2.2.2.1 _ hv]
          · rw [filter_range_succ_neg (fun i => agAttachVert h p G M inApex i = v) hvA,
              getD_set_ne_ag (by wr_omega) hvA, hi.2.2.2.2.2.2.1 _ hv]
        · by_cases hvA : agAttachVert h p G M inApex idx = v
          · subst hvA
            rw [getD_set_self_ag (by wr_omega)]
            exact ⟨Nat.lt_succ_self _, rfl⟩
          · rw [getD_set_ne_ag (by wr_omega) hvA] at hpos
            rw [getD_set_ne_ag (by wr_omega) hvA]
            have ⟨hlt, heq⟩ := hi.2.2.2.2.2.2.2 v hv hpos
            exact ⟨Nat.lt_succ_of_lt hlt, heq⟩
      sep_step; sep_step; sep_step -- c, y, eIdx
      have heIdx_eq : eIdx = e0 := by rw [heIdx]; dsimp only [e0]; congr 1; rw [hy, hc]
      have heIdx_lt : eIdx < G.m := by rw [heIdx_eq]; exact he_eq_m'
      sep_step; sep_step; sep_step -- ea, eb, att := eb
      have hea_eq : ea = gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega) := by rw [hea]; congr 1; wr_omega
      have heb_eq : eb = gFlat[e0 + e0 + 1]'(by rw [hflat_len]; wr_omega) := by rw [heb]; congr 1; wr_omega
      have hea_in : ea < inApex.length := by rw [hea_eq]; exact hea_lt_in
      have hea_ld : ea < ld'.length := by rw [hea_eq]; exact hea_lt_ld
      have hea_rl : ea < rl'.length := by rw [hea_eq]; exact hea_lt_rl
      have heb_ld : eb < ld'.length := by rw [heb_eq]; exact heb_lt_ld
      have heb_rl : eb < rl'.length := by rw [heb_eq]; exact heb_lt_rl
      sep_step -- if mem[inApex + ea] == 1
      · have hcond_in : inApex[gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega)]'hea_lt_in = 1 := by
          have : inApex[ea]'hea_in = inApex[gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega)]'hea_lt_in := by congr 1
          wr_omega
        have hAttEq : agAttachVert h p G M inApex idx = ea := by
          rw [hAttDef, hea_eq]; simp only [hcond_in, ↓reduceIte]
        have hld_ea_w : ld'[ea]'hea_ld + 1 < 2 ^ w := by
          rw [← List.getD_eq_getElem _ 0 hea_ld, ← hAttEq]; wr_omega
        sep_run
        rw [hc, ← List.getD_eq_getElem _ 0 hea_ld, ← hAttEq]
        exact ⟨by wr_omega, by simpa only [idx, Nat.add_assoc] using hstep_inv⟩
      · have hcond_in : inApex[gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega)]'hea_lt_in ≠ 1 := by
          have : inApex[ea]'hea_in = inApex[gFlat[e0 + e0]'(by rw [hflat_len]; wr_omega)]'hea_lt_in := by congr 1
          wr_omega
        have hAttEq : agAttachVert h p G M inApex idx = eb := by
          rw [hAttDef, heb_eq]; simp only [hcond_in, ↓reduceIte]
        have hld_eb_w : ld'[eb]'heb_ld + 1 < 2 ^ w := by
          rw [← List.getD_eq_getElem _ 0 heb_ld, ← hAttEq]; wr_omega
        sep_run
        rw [hc, ← List.getD_eq_getElem _ 0 heb_ld, ← hAttEq]
        exact ⟨by wr_omega, by simpa only [idx, Nat.add_assoc] using hstep_inv⟩
    · have hb_eq : b = side := by have := hinv_1.1; wr_omega
      subst b
      sep_run
      exact ⟨by wr_omega, by simpa [Nat.succ_mul] using hinv_1.2⟩
    · exact ⟨Nat.zero_le _, by simpa using hinv.2⟩
  · have ha_eq : a = side := by have := hinv.1; wr_omega
    subst a
    have hpost_inv : AgAttachInv h p G M inApex attArr rArr cArr lDeg rLeaf (agNumY h p) := by
      rw [hnumY_def, hnumY_eq]; exact hinv.2
    sep_apply hgf_eq.symm
    sep_apply (congrArg (Assn.list clEdges) hmEdge_def.symm)
    sep_apply (Wram.list_encode_eq gAddr G).symm
    rw [← hq_def, ← hside_def, ← hmgn_def, ← hspc_def, ← hgm_def]
    sep_step -- return 0
  · unfold agAttachCost; rw [hnumY_def, hside_def]; push_cast; wr_omega
  · simpa using hinv0


end

end MinorDecomp
