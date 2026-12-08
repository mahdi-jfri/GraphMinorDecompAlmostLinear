module

public import MinorDecomp.Lean.BodlMatchMath
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8: the marks and the count

After `G★★` is known, the paper marks as *meaningful* the chosen useful vertices `X'(uv)` of the
edges `uv` of `G★★`. The program does this in one pass over the numbers `u` of `G★` (`mkRun`):

* it sets `A[v] := 1` for the neighbours `v` of `u` in `G★★`;
* for each incidence `(v, j)` of `u` in `G★` with `j` a triple edge, of the free vertex
  `w = wf[j]`: if `1 ≤ A[v] ≤ k` and `w` has no mark, it marks `w` and adds one to `A[v]`;
* it sets `A[v] := 0` again for the neighbours `v` of `u` in `G★★`.

So each edge `uv` of `G★★` marks at most `k` vertices from the row of `u`, and at most `k` from
the row of `v`. This is the set `X'(uv)` of the paper, chosen in the order of the incidences. A
free vertex `w` that ends without a mark is then `I_k`-simplicial (`mos_simplicial`): for two
neighbours `u, v` of `w` that are not adjacent, either `uv` is not an edge of `G★★`, and Claim 5.A
(`gs_highflow`) applies, or `A[v]` was already above `k`, and `k` other marked common neighbours
of `u` and `v` give `flow*_G(u, v) ≥ k` (`properConnGe_of_common`).

The count is also the paper's: at most `2k · |E(G★★)| ≤ 8k³ |V(M)|` vertices get a mark.
-/

@[expose] public section

open WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Lists of words -/

lemma bm_getD_set_eq (l : List ℕ) (i v j : ℕ) :
    (l.set i v).getD j 0 = if j = i ∧ i < l.length then v else l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : i = j
  · subst h
    by_cases hi : i < l.length
    · simp [hi]
    · have : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      simp [hi, this]
  · simp [h, Ne.symm h]

lemma sum_set_one {l : List ℕ} {x : ℕ} (hx : x < l.length) (h0 : l.getD x 0 = 0) :
    (l.set x 1).sum = l.sum + 1 := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    cases x with
    | zero =>
      simp only [List.getD_cons_zero] at h0
      simp [h0, Nat.add_comm]
    | succ x =>
      simp only [List.getD_cons_succ] at h0
      simp only [List.set_cons_succ, List.sum_cons]
      rw [ih (by simpa using hx) h0]
      wr_omega

/-- The places with a nonzero entry are at most the sum of the entries. -/
lemma length_filter_ne_zero_le (l : List ℕ) :
    ((List.range l.length).filter fun w => l.getD w 0 ≠ 0).length ≤ l.sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.length_append, List.sum_append, List.sum_singleton]
    have h1 : ((List.range l.length).filter fun w => (l ++ [a]).getD w 0 ≠ 0) =
        (List.range l.length).filter fun w => l.getD w 0 ≠ 0 := by
      refine List.filter_congr fun w hw => ?_
      rw [List.mem_range] at hw
      rw [List.getD_append _ _ _ _ hw]
    have h3 : (l ++ [a]).getD l.length 0 = a := by simp
    have h2 : ([l.length].filter fun w => (l ++ [a]).getD w 0 ≠ 0).length ≤ a := by
      rw [List.filter_cons, h3]
      by_cases ha : a = 0
      · simp [ha]
      · simp [ha]; wr_omega
    rw [h1]
    wr_omega

/-! ## Setting a list of places -/

/-- Set the places of `l` to `x`. -/
def mkSet (x : ℕ) (A : List ℕ) (l : List ℕ) : List ℕ := l.foldl (fun A v => A.set v x) A

lemma length_mkSet (x : ℕ) (A l : List ℕ) : (mkSet x A l).length = A.length := by
  induction l generalizing A with
  | nil => rfl
  | cons v l ih => simp only [mkSet, List.foldl_cons] at ih ⊢; rw [ih, List.length_set]

lemma getD_mkSet (x : ℕ) (A l : List ℕ) (y : ℕ) :
    (mkSet x A l).getD y 0 = if y ∈ l ∧ y < A.length then x else A.getD y 0 := by
  induction l generalizing A with
  | nil => simp [mkSet]
  | cons v l ih =>
    simp only [mkSet, List.foldl_cons] at ih ⊢
    rw [ih, List.length_set, bm_getD_set_eq]
    by_cases hy : y ∈ l <;> by_cases hyv : y = v <;> by_cases hA : y < A.length <;>
      simp_all

lemma mkSet_take_succ (x : ℕ) (A l : List ℕ) {i : ℕ} (hi : i < l.length) :
    mkSet x A (l.take (i + 1)) = (mkSet x A (l.take i)).set (l.getD i 0) x := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, mkSet, List.foldl_append]
  rw [List.getD_eq_getElem _ _ hi]
  rfl

/-! ## The marking pass -/

/-- One incidence `(v, j)` of the row: when `j < T` is a triple edge, `1 ≤ A[v] ≤ k`, and the
vertex `wf[j]` of the triple has no mark, mark it and add one to `A[v]`. -/
def mkInc (T k : ℕ) (wf : List ℕ) (st : List ℕ × List ℕ) (vj : ℕ × ℕ) : List ℕ × List ℕ :=
  if vj.2 < T ∧ st.1.getD vj.1 0 ≠ 0 ∧ st.1.getD vj.1 0 ≤ k ∧
      st.2.getD (wf.getD vj.2 0) 0 = 0 then
    (st.1.set vj.1 (st.1.getD vj.1 0 + 1), st.2.set (wf.getD vj.2 0) 1)
  else st

/-- The middle of the row of `u`: `A` is set to `1` on `Ns u`, then the incidences `Inc u` run. -/
def mkRowMid (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (T k : ℕ) (wf : List ℕ)
    (st : List ℕ × List ℕ) (u : ℕ) : List ℕ × List ℕ :=
  (Inc u).foldl (mkInc T k wf) (mkSet 1 st.1 (Ns u), st.2)

/-- The row of `u`: set `A` to `1` on the neighbours `Ns u` of `u` in `G★★`, run the incidences
`Inc u` of `u` in `G★`, and set `A` back to `0` on `Ns u`. -/
def mkRow (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (T k : ℕ) (wf : List ℕ)
    (st : List ℕ × List ℕ) (u : ℕ) : List ℕ × List ℕ :=
  (mkSet 0 (mkRowMid Ns Inc T k wf st u).1 (Ns u), (mkRowMid Ns Inc T k wf st u).2)

/-- The marking pass over the rows `0, …, K - 1`, from `A = 0` and no marks on `n` vertices. -/
def mkRun (Ns : ℕ → List ℕ) (Inc : ℕ → List (ℕ × ℕ)) (T k : ℕ) (wf : List ℕ) (K n : ℕ) (u : ℕ) :
    List ℕ × List ℕ :=
  (List.range u).foldl (mkRow Ns Inc T k wf) (List.replicate K 0, List.replicate n 0)

/-- `k` marked vertices `x`, each the vertex `wf[j]` of a triple edge `j` with `(y, j)` in `P`. -/
def MkWit (P : List (ℕ × ℕ)) (T : ℕ) (wf mk : List ℕ) (y c : ℕ) : Prop :=
  ∃ W : Finset ℕ, c ≤ W.card ∧ ∀ x ∈ W, mk.getD x 0 ≠ 0 ∧ ∃ j, (y, j) ∈ P ∧ j < T ∧ wf.getD j 0 = x

lemma MkWit.mono {P P' : List (ℕ × ℕ)} {T : ℕ} {wf mk mk' : List ℕ} {y c c' : ℕ}
    (h : MkWit P T wf mk y c) (hP : ∀ z ∈ P, z ∈ P') (hm : ∀ x, mk.getD x 0 ≠ 0 → mk'.getD x 0 ≠ 0)
    (hc : c' ≤ c) : MkWit P' T wf mk' y c' := by
  obtain ⟨W, hW, hx⟩ := h
  refine ⟨W, hc.trans hW, fun x hxW => ?_⟩
  obtain ⟨h1, j, hj, hjT, hjx⟩ := hx x hxW
  exact ⟨hm x h1, j, hP _ hj, hjT, hjx⟩

/-- The invariant of the incidences of one row: `S` is the list of the neighbours in `G★★`, `mk0`
the marks at the start of the row, `P` the incidences done so far. -/
structure MkInv (S : List ℕ) (P : List (ℕ × ℕ)) (T k K n : ℕ) (wf mk0 : List ℕ)
    (st : List ℕ × List ℕ) : Prop where
  lenA : st.1.length = K
  lenM : st.2.length = n
  out : ∀ y, y ∉ S → st.1.getD y 0 = 0
  bnd : ∀ y ∈ S, 1 ≤ st.1.getD y 0 ∧ st.1.getD y 0 ≤ k + 1
  sum : st.2.sum + S.toFinset.card = mk0.sum + ∑ y ∈ S.toFinset, st.1.getD y 0
  mono : ∀ x, mk0.getD x 0 ≠ 0 → st.2.getD x 0 ≠ 0
  wit : ∀ y ∈ S, MkWit P T wf st.2 y (st.1.getD y 0 - 1)
  done : ∀ y j, (y, j) ∈ P → j < T → y ∈ S →
    st.2.getD (wf.getD j 0) 0 ≠ 0 ∨ MkWit P T wf st.2 y k

lemma sum_set_succ {S : Finset ℕ} {A : List ℕ} {y : ℕ} (hy : y ∈ S) (hyA : y < A.length) :
    ∑ z ∈ S, (A.set y (A.getD y 0 + 1)).getD z 0 = ∑ z ∈ S, A.getD z 0 + 1 := by
  rw [← Finset.add_sum_erase S _ hy, ← Finset.add_sum_erase S _ hy, bm_getD_set_eq,
    ite_eq_left ⟨rfl, hyA⟩]
  have : ∑ z ∈ S.erase y, (A.set y (A.getD y 0 + 1)).getD z 0 = ∑ z ∈ S.erase y, A.getD z 0 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [bm_getD_set_eq, ite_eq_right (fun h => (Finset.ne_of_mem_erase hz) h.1)]
  rw [this]
  wr_omega

/-- **One incidence** keeps the invariant. -/
lemma mkInv_step {S : List ℕ} {P : List (ℕ × ℕ)} {T k K n : ℕ} {wf mk0 : List ℕ}
    {st : List ℕ × List ℕ} (hI : MkInv S P T k K n wf mk0 st) (vj : ℕ × ℕ) (hv : vj.1 < K)
    (hwf : ∀ j < T, wf.getD j 0 < n) :
    MkInv S (P ++ [vj]) T k K n wf mk0 (mkInc T k wf st vj) := by
  obtain ⟨y, j⟩ := vj
  simp only at hv
  have hPP : ∀ z ∈ P, z ∈ P ++ [(y, j)] := fun z hz => List.mem_append_left _ hz
  unfold mkInc
  simp only
  split_ifs with hc
  · obtain ⟨hjT, hA0, hAk, hm0⟩ := hc
    wr_set x := wf.getD j 0
    have hyS : y ∈ S := by
      by_contra h; exact hA0 (hI.out y h)
    have hyA : y < st.1.length := by rw [hI.lenA]; exact hv
    have hxn : x < st.2.length := by rw [hI.lenM]; exact hwf j hjT
    have hmk : ∀ x', st.2.getD x' 0 ≠ 0 → (st.2.set x 1).getD x' 0 ≠ 0 := by
      intro x' h
      rw [bm_getD_set_eq]; split_ifs <;> simp_all
    refine ⟨by rw [List.length_set, hI.lenA], by rw [List.length_set, hI.lenM], fun y' hy' => ?_,
      fun y' hy' => ?_, ?_, fun x' h => hmk x' (hI.mono x' h), fun y' hy' => ?_,
      fun y' j' hP hj' hy' => ?_⟩
    · rw [bm_getD_set_eq]
      split_ifs with h
      · exact absurd (h.1 ▸ hyS) hy'
      · exact hI.out y' hy'
    · rw [bm_getD_set_eq]
      split_ifs with h
      · wr_omega
      · exact hI.bnd y' hy'
    · rw [sum_set_one hxn hm0, sum_set_succ (List.mem_toFinset.mpr hyS) hyA]
      have := hI.sum
      wr_omega
    · by_cases hyy : y' = y
      · subst hyy
        rw [bm_getD_set_eq, ite_eq_left ⟨rfl, hyA⟩]
        obtain ⟨W, hW, hWx⟩ := hI.wit y' hy'
        have hxW : x ∉ W := fun h => (hWx x h).1 hm0
        refine ⟨insert x W, ?_, fun x' hx' => ?_⟩
        · rw [Finset.card_insert_of_notMem hxW]; wr_omega
        · rcases Finset.mem_insert.mp hx' with rfl | hx'
          · refine ⟨?_, j, List.mem_append_right _ (List.mem_singleton_self _), hjT, rfl⟩
            rw [bm_getD_set_eq, ite_eq_left ⟨rfl, hxn⟩]; wr_omega
          · obtain ⟨h1, j', hj', hjT', hjx'⟩ := hWx x' hx'
            exact ⟨hmk x' h1, j', hPP _ hj', hjT', hjx'⟩
      · rw [bm_getD_set_eq, ite_eq_right (fun h => hyy h.1)]
        exact (hI.wit y' hy').mono hPP hmk le_rfl
    · rcases List.mem_append.mp hP with hP | hP
      · rcases hI.done y' j' hP hj' hy' with h | h
        · exact Or.inl (hmk _ h)
        · exact Or.inr (h.mono hPP hmk le_rfl)
      · rw [List.mem_singleton] at hP
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hP
        left
        rw [bm_getD_set_eq, ite_eq_left ⟨rfl, hxn⟩]; wr_omega
  · refine ⟨hI.lenA, hI.lenM, hI.out, hI.bnd, hI.sum, hI.mono,
      fun y' hy' => (hI.wit y' hy').mono hPP (fun _ h => h) le_rfl,
      fun y' j' hP hj' hy' => ?_⟩
    rcases List.mem_append.mp hP with hP | hP
    · rcases hI.done y' j' hP hj' hy' with h | h
      · exact Or.inl h
      · exact Or.inr (h.mono hPP (fun _ h => h) le_rfl)
    · rw [List.mem_singleton] at hP
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hP
      have hb := hI.bnd y' hy'
      by_cases hm : st.2.getD (wf.getD j' 0) 0 = 0
      · right
        have hk : k < st.1.getD y' 0 := by
          by_contra hle
          exact hc ⟨hj', by wr_omega, by wr_omega, hm⟩
        exact (hI.wit y' hy').mono hPP (fun _ h => h) (by wr_omega)
      · exact Or.inl hm

lemma mkInv_fold {S : List ℕ} {T k K n : ℕ} {wf mk0 : List ℕ} (hwf : ∀ j < T, wf.getD j 0 < n)
    (l : List (ℕ × ℕ)) (hl : ∀ vj ∈ l, vj.1 < K) :
    ∀ (P : List (ℕ × ℕ)) (st : List ℕ × List ℕ), MkInv S P T k K n wf mk0 st →
      MkInv S (P ++ l) T k K n wf mk0 (l.foldl (mkInc T k wf) st) := by
  induction l with
  | nil => intro P st h; simpa using h
  | cons vj l ih =>
    intro P st h
    have := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) (P ++ [vj]) _
      (mkInv_step h vj (hl vj List.mem_cons_self) hwf)
    simpa using this

/-- **One row.** From `A = 0`, the row leaves `A = 0`, adds at most `k |Ns u|` to the sum of the
marks, keeps the marks, and for each incidence `(y, j)` of `u` with `j` a triple edge: the vertex
`wf[j]` has a mark, or `y` is not a neighbour of `u` in `G★★`, or `k` marked vertices come from
incidences `(y, j')` of `u` (`mkInv_fold`). -/
lemma mkRow_spec {Ns : ℕ → List ℕ} {Inc : ℕ → List (ℕ × ℕ)} {T k K n : ℕ} {wf mk : List ℕ}
    (u : ℕ) (hNs : ∀ v ∈ Ns u, v < K) (hInc : ∀ vj ∈ Inc u, vj.1 < K)
    (hwf : ∀ j < T, wf.getD j 0 < n) (hmk : mk.length = n) :
    (mkRow Ns Inc T k wf (List.replicate K 0, mk) u).1 = List.replicate K 0 ∧
    (mkRow Ns Inc T k wf (List.replicate K 0, mk) u).2.length = n ∧
    (mkRow Ns Inc T k wf (List.replicate K 0, mk) u).2.sum ≤ mk.sum + k * (Ns u).length ∧
    (∀ x, mk.getD x 0 ≠ 0 → (mkRow Ns Inc T k wf (List.replicate K 0, mk) u).2.getD x 0 ≠ 0) ∧
    ∀ y j, (y, j) ∈ Inc u → j < T →
      (mkRow Ns Inc T k wf (List.replicate K 0, mk) u).2.getD (wf.getD j 0) 0 ≠ 0 ∨
      y ∉ Ns u ∨ MkWit (Inc u) T wf (mkRow Ns Inc T k wf (List.replicate K 0, mk) u).2 y k := by
  wr_set S := Ns u
  have h1 : ∀ y, (mkSet 1 (List.replicate K 0) S).getD y 0 = if y ∈ S then 1 else 0 := by
    intro y
    rw [getD_mkSet, List.length_replicate]
    by_cases hy : y ∈ S
    · rw [ite_eq_left ⟨hy, hNs y hy⟩, ite_eq_left hy]
    · rw [ite_eq_right (fun h => hy h.1), ite_eq_right hy]
      by_cases hyK : y < K <;> simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hyK]
  have hI0 : MkInv S [] T k K n wf mk (mkSet 1 (List.replicate K 0) S, mk) := by
    refine ⟨by rw [length_mkSet, List.length_replicate], hmk, fun y hy => ?_, fun y hy => ?_, ?_,
      fun _ h => h, fun y hy => ⟨∅, ?_, by simp⟩, fun y j h => by simp at h⟩
    · simp only; rw [h1, ite_eq_right hy]
    · simp only; rw [h1, ite_eq_left hy]; wr_omega
    · simp only
      rw [Finset.sum_congr rfl fun y hy => by rw [h1, ite_eq_left (List.mem_toFinset.mp hy)]]
      simp
    · simp only; rw [h1, ite_eq_left hy]; simp
  have hI := mkInv_fold hwf (Inc u) hInc [] _ hI0
  rw [List.nil_append] at hI
  have hmid : mkRowMid Ns Inc T k wf (List.replicate K 0, mk) u =
      (Inc u).foldl (mkInc T k wf) (mkSet 1 (List.replicate K 0) S, mk) := rfl
  simp only [mkRow, hmid]
  wr_set st := (Inc u).foldl (mkInc T k wf) (mkSet 1 (List.replicate K 0) S, mk)
  refine ⟨?_, hI.lenM, ?_, hI.mono, fun y j hyj hj => ?_⟩
  · refine List.ext_getElem (by rw [length_mkSet, hI.lenA, List.length_replicate]) fun i h1' h2' => ?_
    rw [List.getElem_replicate, ← List.getD_eq_getElem _ 0 h1', getD_mkSet]
    split_ifs with h
    · rfl
    · have : i ∉ S := fun hi => h ⟨hi, by rw [hI.lenA]; exact hNs i hi⟩
      exact hI.out i this
  · have hs := hI.sum
    have hle : ∑ y ∈ S.toFinset, st.1.getD y 0 ≤ ∑ _y ∈ S.toFinset, (k + 1) :=
      Finset.sum_le_sum fun y hy => (hI.bnd y (List.mem_toFinset.mp hy)).2
    rw [Finset.sum_const, smul_eq_mul] at hle
    have hc := List.toFinset_card_le S
    have : S.toFinset.card * (k + 1) = S.toFinset.card * k + S.toFinset.card := by ring
    have h2 : S.toFinset.card * k ≤ k * S.length := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hc
    wr_omega
  · by_cases hy : y ∈ S
    · rcases hI.done y j hyj hj hy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl hy)

/-- **The marking pass.** After the rows `0, …, u - 1`: `A = 0`, the marks sum to at most
`k (|Ns 0| + ⋯ + |Ns (u - 1)|)`, and every incidence of an earlier row satisfies the conclusion of
`mkRow_spec` (`mkRow_spec`, row by row; marks are never removed). -/
theorem mkRun_spec {Ns : ℕ → List ℕ} {Inc : ℕ → List (ℕ × ℕ)} {T k K n : ℕ} {wf : List ℕ}
    (hNs : ∀ u, ∀ v ∈ Ns u, v < K) (hInc : ∀ u, ∀ vj ∈ Inc u, vj.1 < K)
    (hwf : ∀ j < T, wf.getD j 0 < n) (u : ℕ) :
    (mkRun Ns Inc T k wf K n u).1 = List.replicate K 0 ∧
    (mkRun Ns Inc T k wf K n u).2.length = n ∧
    (mkRun Ns Inc T k wf K n u).2.sum ≤ k * start Ns u ∧
    ∀ u' < u, ∀ y j, (y, j) ∈ Inc u' → j < T →
      (mkRun Ns Inc T k wf K n u).2.getD (wf.getD j 0) 0 ≠ 0 ∨
      y ∉ Ns u' ∨ MkWit (Inc u') T wf (mkRun Ns Inc T k wf K n u).2 y k := by
  induction u with
  | zero =>
    refine ⟨rfl, List.length_replicate, ?_, fun u' h => absurd h (Nat.not_lt_zero _)⟩
    simp [mkRun, start]
  | succ u ih =>
    obtain ⟨hA, hn, hs, hd⟩ := ih
    have hrun : mkRun Ns Inc T k wf K n (u + 1) =
        mkRow Ns Inc T k wf (List.replicate K 0, (mkRun Ns Inc T k wf K n u).2) u := by
      rw [mkRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show (List.range u).foldl (mkRow Ns Inc T k wf) (List.replicate K 0, List.replicate n 0) =
        mkRun Ns Inc T k wf K n u from rfl]
      rw [show mkRun Ns Inc T k wf K n u = ((mkRun Ns Inc T k wf K n u).1,
        (mkRun Ns Inc T k wf K n u).2) from rfl, hA]
    obtain ⟨r1, r2, r3, r4, r5⟩ := mkRow_spec (Ns := Ns) (Inc := Inc) (T := T) (k := k)
      (wf := wf) u (hNs u) (hInc u) hwf hn
    rw [hrun]
    refine ⟨r1, r2, ?_, fun u' hu' y j hyj hj => ?_⟩
    · rw [start_succ]
      have := Nat.mul_add k (start Ns u) (Ns u).length
      wr_omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hu' | rfl
      · rcases hd u' hu' y j hyj hj with h | h | h
        · exact Or.inl (r4 _ h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (h.mono (fun z hz => hz) r4 le_rfl))
      · exact r5 y j hyj hj


/-! ## Lemma 5.8, the second case -/

/-- **Common neighbours give flow.** If `k ≤ |W|` and each `x ∈ W` is adjacent to both `u` and `v`,
then every proper `(u, v)`-separator holds `W`, by the paths `u, x, v`. -/
lemma properConnGe_of_common {G : Graph} {k u v : ℕ} (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v)
    (W : Finset ℕ) (hW : ∀ x ∈ W, G.adj.Adj u x ∧ G.adj.Adj x v) (hk : k ≤ W.card) :
    G.ProperConnGe k u v := by
  refine ⟨hu, hv, huv, fun S ⟨huS, hvS, hsep⟩ => hk.trans (Finset.card_le_card fun x hx => ?_)⟩
  obtain ⟨hux, hxv⟩ := hW x hx
  obtain ⟨z, hz, hzS⟩ := (Graph.isSeparator_iff_walk.mp hsep).2 u (Finset.mem_singleton_self u) v
    (Finset.mem_singleton_self v)
    (SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons hxv SimpleGraph.Walk.nil))
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact absurd hzS huS
  · exact hzS
  · exact absurd hzS hvS

lemma length_le_filter3 (l : List ℕ) (p q r : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] (h : ∀ x ∈ l, p x ∨ q x ∨ r x) :
    l.length ≤ (l.filter p).length + (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons, List.length_cons]
    rcases h x List.mem_cons_self with hx | hx | hx <;>
      split_ifs <;> simp_all <;> wr_omega

lemma length_filter_le_add (l : List ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    (l.filter p).length ≤ (l.filter fun x => p x ∧ q x).length + (l.filter fun x => ¬ q x).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp_all <;> wr_omega

/-- The output of the second case: the free vertices of degree at most `4k` with no mark. -/
def mosI (G : Graph) (vl : List ℕ) (k : ℕ) (mk : List ℕ) : List ℕ :=
  (List.range G.n).filter fun w => gsLow G vl k w ∧ mk.getD w 0 = 0

/-- The marks of the program, from the graph `G★★`. -/
def mosMarks (G Gss : Graph) (vl : List ℕ) (k : ℕ) : List ℕ :=
  (mkRun (incNbrList Gss) (incidences (gsGraph G vl k)) (gsTri G vl k).length k
    ((gsTri G vl k).map Prod.snd) vl.length G.n vl.length).2

/-- The edge of `G★` of a triple is the pair of the triple. -/
lemma gsGraph_edge_tri {G : Graph} {vl : List ℕ} {k j : ℕ} (hj : j < (gsTri G vl k).length) :
    (gsGraph G vl k).edges.getD j (0, 0) = ((gsTri G vl k)[j]'hj).1 ∧
      j < (gsGraph G vl k).m ∧ ((gsTri G vl k).map Prod.snd).getD j 0 = ((gsTri G vl k)[j]'hj).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gsGraph]
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simpa using hj),
      List.getElem_map]
  · simp only [gsGraph, Graph.m, List.length_append, List.length_map]; wr_omega
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

/-- **Lemma 5.8, the second case** (`lem:matchorsimpl`). Let the matched vertices `vl` of a
maximal matching satisfy `64k³ |vl| < n`, and let `G★★` be a `4k²`-sparsifier of `G★` with at most
`4k² |vl|` edges. Then the free vertices of degree at most `4k` without a mark (`mosI`) form an
independent set of `I_k`-simplicial vertices with `n ≤ 4 |I|`.

Independence holds since every edge has a matched end. For simpliciality, take two neighbours
`a ≠ b` of an unmarked `w ∈ X'` that are not adjacent. Their triple edge `j` through `w` is an
incidence `(b, j)` of `a` in `G★`, or of `b` in `G★` the other way round. By `mkRun_spec`, either
`b` is not a neighbour of `a` in `G★★`, and Claim 5.A (`gs_highflow`) gives `flow*_G(a, b) ≥ k`;
or `k` marked vertices come from triples on the pair `a, b`, so they are common neighbours, and
`properConnGe_of_common` applies. For the count: at most `8k³ |vl| < n / 8` vertices have a mark
(each of the `2 |E(G★★)|` incidences of `G★★` allows at most `k`), fewer than `n / 64` are
matched, and fewer than `n / 2` free vertices have degree above `4k`, since `|E(G)| ≤ kn`. -/
theorem mos_simplicial {G : Graph} (hG : G.IsSimple) {k : ℕ} (hk : 1 ≤ k) (hm : G.m ≤ k * G.n)
    {vl : List ℕ} (hnd : vl.Nodup) (hvl : ∀ v ∈ vl, v < G.n)
    (hcov : ∀ e ∈ G.edges, e.1 ∈ vl ∨ e.2 ∈ vl) (hsmall : 64 * k ^ 3 * vl.length < G.n)
    {Gss : Graph} (hss : (gsGraph G vl k).IsSparsifier (4 * k ^ 2) Gss) (hssV : Gss.IsValid)
    (hssm : Gss.m ≤ 4 * k ^ 2 * vl.length) :
    (mosI G vl k (mosMarks G Gss vl k)).Nodup ∧
    G.IsIndepSet (mosI G vl k (mosMarks G Gss vl k)).toFinset ∧
    (∀ w ∈ mosI G vl k (mosMarks G Gss vl k),
      G.IsIkSimplicial k w ∧ (G.nbrFinset w).card ≤ 4 * k) ∧
    G.n ≤ 4 * (mosI G vl k (mosMarks G Gss vl k)).length := by
  classical
  wr_set Gs := gsGraph G vl k with hGs
  wr_set mk := mosMarks G Gss vl k with hmk
  have hGV := hG.1
  have hGsV : Gs.IsValid := gsGraph_valid hcov
  have hn : Gss.n = vl.length := hss.1.1
  have hNs : ∀ u, ∀ v ∈ incNbrList Gss u, v < vl.length := fun u v hv => hn ▸ incNbrList_lt hssV hv
  have hInc : ∀ u, ∀ vj ∈ incidences Gs u, vj.1 < vl.length := by
    rintro u ⟨v, j⟩ hvj
    obtain ⟨hj, hjn⟩ := mem_incidences_iff.mp hvj
    have he : Gs.edges.getD j (0, 0) ∈ Gs.edges := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hb := hGsV _ he
    have hGsn : Gs.n = vl.length := rfl
    rcases hjn with ⟨_, h2⟩ | ⟨h1, _⟩
    · simp only; rw [← h2, ← hGsn]; exact hb.2
    · simp only; rw [← h1, ← hGsn]; exact hb.1
  have hwf : ∀ j < (gsTri G vl k).length, ((gsTri G vl k).map Prod.snd).getD j 0 < G.n := by
    intro j hj
    rw [(gsGraph_edge_tri hj).2.2]
    exact (mem_gsTri (List.getElem_mem hj)).1
  obtain ⟨_, hlen, hsum, hdone⟩ := mkRun_spec (k := k) hNs hInc hwf vl.length
  have hmk' : mk = (mkRun (incNbrList Gss) (incidences Gs) (gsTri G vl k).length k
      ((gsTri G vl k).map Prod.snd) vl.length G.n vl.length).2 := rfl
  rw [← hmk'] at hlen hsum hdone
  -- The pair `a, b` of a triple of `w`, with `b` not adjacent to `a`, has `flow* ≥ k`.
  have key : ∀ w a b, gsLow G vl k w → mk.getD w 0 = 0 → a ∈ vl → b ∈ vl → a ≠ b →
      ¬ G.adj.Adj a b → ((vl.idxOf a, vl.idxOf b), w) ∈ gsTri G vl k → G.ProperConnGe k a b := by
    intro w a b hlow hw0 ha hb hab hnab ht
    have hia := List.idxOf_lt_length_iff.mpr ha
    have hne : vl.idxOf a ≠ vl.idxOf b := fun h => hab ((List.idxOf_inj ha).mp h)
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨he, hjm, hwj⟩ := gsGraph_edge_tri hj
    rw [hjt] at he hwj
    have hinc : (vl.idxOf b, j) ∈ incidences Gs (vl.idxOf a) :=
      mem_incidences_iff.mpr ⟨hjm, by rw [he]; exact Or.inl ⟨rfl, rfl⟩⟩
    rcases hdone (vl.idxOf a) hia (vl.idxOf b) j hinc hj with h | h | h
    · rw [hwj] at h; exact absurd hw0 h
    · have hnss : ¬ Gss.adj.Adj (vl.idxOf a) (vl.idxOf b) := fun hadj =>
        h (mem_incNbrList_iff.mpr hadj.2)
      exact gs_highflow hGV hk hnd hvl hcov hss ha hb (gsGraph_adj_of_tri ht hne) hnss
    · obtain ⟨W, hW, hWx⟩ := h
      refine properConnGe_of_common (hvl a ha) (hvl b hb) hab W (fun x hx => ?_) hW
      obtain ⟨_, j', hj', hj'T, hj'x⟩ := hWx x hx
      obtain ⟨hj'm, hjoin⟩ := mem_incidences_iff.mp hj'
      obtain ⟨he', _, hwj'⟩ := gsGraph_edge_tri hj'T
      have ht' := List.getElem_mem hj'T (l := gsTri G vl k)
      obtain ⟨_, hxlow, a', b', ha', hb', hab'⟩ := mem_gsTri ht'
      rw [hwj'] at hj'x
      rw [hj'x] at ha' hb' hxlow
      rw [he', hab'] at hjoin
      have ha'' := gs_nbr_mem hcov hxlow.1 ha'
      have hb'' := gs_nbr_mem hcov hxlow.1 hb'
      have hxa : ∀ c, c ∈ vl → c ∈ incNbrList G x → G.adj.Adj x c := fun c hc hcx =>
        ⟨fun h => hxlow.1 (h ▸ hc), mem_incNbrList_iff.mp hcx⟩
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        rw [List.idxOf_inj ha''] at h1
        rw [List.idxOf_inj hb''] at h2
        subst h1 h2
        exact ⟨(hxa a' ha'' ha').symm, hxa b' hb'' hb'⟩
      · simp only at h1 h2
        rw [List.idxOf_inj ha''] at h1
        rw [List.idxOf_inj hb''] at h2
        subst h1 h2
        exact ⟨(hxa b' hb'' hb').symm, hxa a' ha'' ha'⟩
  have hmemI : ∀ w, w ∈ mosI G vl k mk ↔ w < G.n ∧ gsLow G vl k w ∧ mk.getD w 0 = 0 := by
    intro w
    simp [mosI, List.mem_filter, List.mem_range]
  refine ⟨List.nodup_range.filter _, ⟨fun w hw => ?_, fun u hu v hv huv => ?_⟩, fun w hw => ?_, ?_⟩
  · exact Finset.mem_range.mpr ((hmemI w).mp (List.mem_toFinset.mp hw)).1
  · have hu' := ((hmemI u).mp (List.mem_toFinset.mp hu)).2.1.1
    have hv' := ((hmemI v).mp (List.mem_toFinset.mp hv)).2.1.1
    obtain ⟨_, e, he, hj⟩ := huv
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcov e he with h | h <;> simp_all
  · obtain ⟨hwn, hlow, hw0⟩ := (hmemI w).mp hw
    refine ⟨⟨hwn, fun a ha b hb hab => ?_⟩,
      (card_nbrFinset_le hGV w).trans hlow.2⟩
    have hwa := (Graph.mem_nbrFinset hGV).mp ha
    have hwb := (Graph.mem_nbrFinset hGV).mp hb
    have ha' := gs_nbr_mem hcov hlow.1 (mem_incNbrList_iff.mpr hwa.2)
    have hb' := gs_nbr_mem hcov hlow.1 (mem_incNbrList_iff.mpr hwb.2)
    refine ⟨hvl a ha', hvl b hb', hab, ?_⟩
    by_cases hadj : G.adj.Adj a b
    · exact Or.inl hadj
    · right
      rcases exists_gsTri hGV hlow hwa hwb hab with h | h
      · exact key w a b hlow hw0 ha' hb' hab hadj h
      · exact (key w b a hlow hw0 hb' ha' hab.symm (fun h' => hadj h'.symm) h).symm
  · -- The count.
    wr_set marked := (List.range G.n).filter fun w => mk.getD w 0 ≠ 0
    have hmarked : marked.length ≤ mk.sum := by
      have := length_filter_ne_zero_le mk
      rwa [hlen] at this
    have hst : start (incNbrList Gss) vl.length = Gss.m + Gss.m := by
      rw [← hn]; exact start_incNbrList_eq hssV
    rw [hst] at hsum
    wr_set P := k ^ 3 * vl.length
    have hP1 : 64 * P < G.n := by
      have : 64 * k ^ 3 * vl.length = 64 * P := by ring
      wr_omega
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    have hP2 : vl.length ≤ P := Nat.le_mul_of_pos_left _ hk3
    have hP3 : mk.sum ≤ 8 * P := by
      have h1 : k * (Gss.m + Gss.m) ≤ k * (4 * k ^ 2 * vl.length + 4 * k ^ 2 * vl.length) :=
        Nat.mul_le_mul_left _ (by wr_omega)
      have h2 : k * (4 * k ^ 2 * vl.length + 4 * k ^ 2 * vl.length) = 8 * P := by ring
      wr_omega
    -- The free vertices of degree above `4k`.
    wr_set H := (List.range G.n).filter fun w => w ∉ vl ∧ ¬ (incNbrList G w).length ≤ 4 * k
    have hH : (4 * k + 1) * H.length ≤ G.m + G.m := by
      have h1 : (H.map fun _ => 4 * k + 1).sum ≤ (H.map fun w => (incNbrList G w).length).sum :=
        List.sum_le_sum fun w hw => by
          have := (List.mem_filter.mp hw).2
          simp only [decide_eq_true_eq] at this
          wr_omega
      have h2 : (H.map fun w => (incNbrList G w).length).sum ≤
          ((List.range G.n).map fun w => (incNbrList G w).length).sum :=
        (List.Sublist.map _ List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _
      have h3 : ((List.range G.n).map fun w => (incNbrList G w).length).sum = G.m + G.m :=
        start_incNbrList_eq hGV
      rw [List.map_const', List.sum_replicate, smul_eq_mul] at h1
      rw [Nat.mul_comm]; wr_omega
    have hH2 : 2 * H.length ≤ G.n := by
      have h1 : k * (4 * H.length) ≤ k * (2 * G.n) := by
        have := Nat.mul_le_mul_left 2 hm
        wr_nlinarith
      have := Nat.le_of_mul_le_mul_left h1 (by wr_omega)
      wr_omega
    have hV : ((List.range G.n).filter fun w => w ∈ vl).length ≤ vl.length := by
      refine ((List.nodup_range.filter _).subperm fun x hx => ?_).length_le
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have h3 : G.n ≤ ((List.range G.n).filter fun w => w ∈ vl).length +
        ((List.range G.n).filter (gsLow G vl k)).length + H.length := by
      have := length_le_filter3 (List.range G.n) (fun w => w ∈ vl) (gsLow G vl k)
        (fun w => w ∉ vl ∧ ¬ (incNbrList G w).length ≤ 4 * k) (fun x _ => by
          by_cases h1 : x ∈ vl
          · exact Or.inl h1
          · by_cases h2 : (incNbrList G x).length ≤ 4 * k
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩))
      rwa [List.length_range] at this
    have h4 : ((List.range G.n).filter (gsLow G vl k)).length ≤
        (mosI G vl k mk).length + marked.length :=
      length_filter_le_add (List.range G.n) (gsLow G vl k) (fun w => mk.getD w 0 = 0)
    wr_omega

end MinorDecomp
