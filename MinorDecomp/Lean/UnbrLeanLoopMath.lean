module

public import MinorDecomp.Lean.UnbrLeanCut
import MinorDecomp.Wram.FastArithHook

/-!
# The state of the loop of Korhonen's Lemma 15.12

The loop of Lemma 15.12 (`lem:leanalglarge`) keeps a star decomposition.
The program keeps it in a simple form, without lists per leaf that would have to be cut down at
each refinement:

* the root bag `R` as an array of marks;
* the leaves as the lists `X₁, …, X_T` they were created with, one after another in a store;
* for each vertex `v` the number `rem(v)` of the last refinement that removed `v` from the
  other bags, that is, the last `j` with `v ∈ X_j \ S_j`, or `0`.

A vertex `v` of `X_i` is still in leaf `i` when no later refinement removed it, that is, when
`rem(v) ≤ i` (`lpLeaves`, with leaves counted from `1`). This file shows that a refinement in
this form is the refinement of Lemma 15.19 (`lpLeaves_refine`), and puts the invariants of the
loop together (`LpState`): `lpState_init`, `lpState_pop`, `lpState_refine` and `lpState_end`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## The root bag and the leaves -/

/-- The root bag `R` as a list. -/
def lpRoot (n : ℕ) (R : Finset ℕ) : List ℕ := (List.range n).filter (· ∈ R)

lemma toFinset_lpRoot {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Finset.range n) :
    (lpRoot n R).toFinset = R := by
  ext v
  simp only [lpRoot, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hR h), h⟩⟩

/-- The leaves: leaf `i` (counted from `0`) is the part of `X_{i+1}` that no later refinement
removed. -/
def lpLeaves (Xs : List (List ℕ)) (rem : List ℕ) : List (List ℕ) :=
  (List.range Xs.length).map fun i => (Xs.getD i []).filter fun v => rem.getD v 0 ≤ i + 1

@[simp] lemma length_lpLeaves (Xs : List (List ℕ)) (rem : List ℕ) :
    (lpLeaves Xs rem).length = Xs.length := by
  simp [lpLeaves]

lemma getD_lpLeaves {Xs : List (List ℕ)} {rem : List ℕ} {i : ℕ} (hi : i < Xs.length) :
    (lpLeaves Xs rem).getD i [] = (Xs.getD i []).filter fun v => rem.getD v 0 ≤ i + 1 := by
  simp [lpLeaves, hi]

/-- The array `rem` after the vertices of `P` were removed by refinement `j`. -/
def lpRem (rem : List ℕ) (P : Finset ℕ) (j : ℕ) : List ℕ :=
  (List.range rem.length).map fun v => if v ∈ P then j else rem.getD v 0

@[simp] lemma length_lpRem (rem : List ℕ) (P : Finset ℕ) (j : ℕ) :
    (lpRem rem P j).length = rem.length := by
  simp [lpRem]

lemma getD_lpRem {rem : List ℕ} {P : Finset ℕ} {j v : ℕ} (hv : v < rem.length) :
    (lpRem rem P j).getD v 0 = if v ∈ P then j else rem.getD v 0 := by
  simp [lpRem, hv]

lemma lpRem_empty (rem : List ℕ) (j : ℕ) : lpRem rem ∅ j = rem := by
  apply List.ext_getElem (by simp)
  intro v h1 h2
  simp [lpRem, List.getElem?_eq_getElem h2]

lemma lpRem_set {rem : List ℕ} {P : Finset ℕ} {j : ℕ} (v : ℕ) :
    (lpRem rem P j).set v j = lpRem rem (insert v P) j := by
  apply List.ext_getElem (by simp)
  intro u h1 h2
  simp only [List.getElem_set, lpRem, List.getElem_map, List.getElem_range, Finset.mem_insert]
  split_ifs <;> simp_all

/-- **A refinement in the form of the program is the refinement of Lemma 15.19.** Refinement
number `T + 1` with the side `X` and the separator `S ⊆ X` makes the root bag `(R \ X) ∪ S`, adds
the leaf `X`, and sets `rem(v) = T + 1` for `v ∈ X \ S`. This is the refinement with the
separation `(X, V(G) \ (X \ S))`. -/
theorem lpLeaves_refine {n : ℕ} {R : Finset ℕ} {Xs : List (List ℕ)} {rem : List ℕ}
    (hXs : ∀ i < Xs.length, ∀ v ∈ Xs.getD i [], v < n) (hlen : rem.length = n)
    (hrem : ∀ v, rem.getD v 0 ≤ Xs.length) {X : List ℕ} {S : Finset ℕ}
    (hSX : S ⊆ X.toFinset) (hR : R ⊆ Finset.range n) (hX : ∀ v ∈ X, v < n) :
    IsStarRefinement (lpRoot n R) (lpLeaves Xs rem) X.toFinset
      (Finset.range n \ (X.toFinset \ S)) (lpRoot n ((R \ X.toFinset) ∪ S))
      (lpLeaves (Xs ++ [X]) (lpRem rem (X.toFinset \ S) (Xs.length + 1))) := by
  have hR' : (R \ X.toFinset) ∪ S ⊆ Finset.range n := fun v hv => by
    rcases Finset.mem_union.mp hv with h | h
    · exact hR (Finset.mem_sdiff.mp h).1
    · exact Finset.mem_range.mpr (hX v (List.mem_toFinset.mp (hSX h)))
  refine ⟨?_, by simp, ?_, ?_⟩
  · rw [toFinset_lpRoot hR', toFinset_lpRoot hR]
    congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
    constructor
    · intro h
      exact ⟨List.mem_toFinset.mp (hSX h), hX v (List.mem_toFinset.mp (hSX h)),
        fun h' => h'.2 h⟩
    · rintro ⟨h1, -, h3⟩
      by_contra h4
      exact h3 ⟨h1, h4⟩
  · intro i hi
    rw [length_lpLeaves] at hi
    rw [getD_lpLeaves (by simp; wr_omega), getD_lpLeaves hi,
      List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hi,
      ← List.getD_eq_getElem _ [] hi]
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter,
      Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨hv, hle⟩
      have hvn := hXs i hi v hv
      rw [getD_lpRem (by wr_omega)] at hle
      by_cases hP : v ∈ X.toFinset \ S
      · simp only [hP, ↓reduceIte] at hle; wr_omega
      · simp only [hP, ↓reduceIte] at hle
        exact ⟨⟨hv, hle⟩, hvn, by simpa using hP⟩
    · rintro ⟨⟨hv, hle⟩, hvn, hP⟩
      have hP' : v ∉ X.toFinset \ S := by simpa using hP
      refine ⟨hv, ?_⟩
      rw [getD_lpRem (by wr_omega)]
      simp only [hP', ↓reduceIte]
      exact hle
  · rw [length_lpLeaves, getD_lpLeaves (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.1, fun hv => ⟨hv, ?_⟩⟩
    rw [getD_lpRem (by rw [hlen]; exact hX v hv)]
    split_ifs
    · exact le_refl _
    · exact (hrem v).trans (Nat.le_succ _)

/-! ## The invariant of the loop -/

/-- The state of the loop of Lemma 15.12: the root bag `R`, the lists `Xs` of the leaves, the
array `rem`, and the queue `Q` (top first). The decomposition is `starTD (lpRoot n R)
(lpLeaves Xs rem)`. -/
structure LpState (G : Graph) (s k : ℕ) (R : Finset ℕ) (Xs : List (List ℕ)) (rem : List ℕ)
    (Q : List ℕ) : Prop where
  inv : StarInv G s k (lpRoot G.n R) (lpLeaves Xs rem)
  queue : WSQueue G s k (lpRoot G.n R) (lpLeaves Xs rem) Q
  low : ∀ v ∈ Q, v ∈ G.lowDeg s
  rn : R ⊆ Finset.range G.n
  xn : ∀ i < Xs.length, ∀ v ∈ Xs.getD i [], v < G.n
  nd : ∀ i < Xs.length, (Xs.getD i []).Nodup
  sz : ∀ i < Xs.length, (Xs.getD i []).length < s
  remLen : rem.length = G.n
  remLe : ∀ v, rem.getD v 0 ≤ Xs.length
  count : Xs.length + R.card ≤ G.n

/-- The bag at the root is `R`. -/
lemma LpState.bag_root {G : Graph} {s k : ℕ} {R : Finset ℕ} {Xs : List (List ℕ)}
    {rem : List ℕ} {Q : List ℕ} (h : LpState G s k R Xs rem Q) :
    (starTD (lpRoot G.n R) (lpLeaves Xs rem)).bag
      (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)) = R := by
  rw [starTD.bag_root, toFinset_lpRoot h.rn]

/-- The root bag has at least `2s` vertices (by `StarInv.two_mul_le_root`, that is, Lemma
15.2). -/
lemma LpState.two_mul_le {G : Graph} {s k : ℕ} {R : Finset ℕ} {Xs : List (List ℕ)}
    {rem : List ℕ} {Q : List ℕ} (h : LpState G s k R Xs rem Q) (hs : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) : 2 * s ≤ R.card := by
  have := h.inv.two_mul_le_root hs hk hunbr hbig
  rwa [toFinset_lpRoot h.rn] at this

/-- The start of the loop: the root bag is `V(G)`, there are no leaves, and the queue holds the
vertices of degree `< s` (Korhonen: "we initialize `Q` to contain all vertices of degree `< s`").
-/
lemma lpState_init {G : Graph} (hG : G.IsValid) (hn : 0 < G.n) (s k : ℕ) {Q : List ℕ}
    (hQ : ∀ v, v ∈ Q ↔ v ∈ G.lowDeg s) :
    LpState G s k (Finset.range G.n) [] (List.replicate G.n 0) Q := by
  have hroot : lpRoot G.n (Finset.range G.n) = List.range G.n := by
    unfold lpRoot
    exact List.filter_eq_self.mpr fun v hv => by simpa using hv
  have hls : lpLeaves [] (List.replicate G.n 0) = [] := rfl
  refine ⟨?_, ?_, fun v hv => (hQ v).mp hv, le_refl _, fun i hi => absurd hi (by simp),
    fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp), by simp, fun v => by simp [List.getD_eq_getElem?_getD],
    by simp⟩
  · rw [hroot, hls]; exact starInv_init hG hn s k
  · exact wsQueue_init fun v hv => (hQ v).mpr hv

/-- **A pop keeps the state** (by `wsQueue_pop`): Lemma 15.17 found no well-structured witness
`(A, B, t, t)` with `v ∈ A`. -/
lemma lpState_pop {G : Graph} {s k : ℕ} {R : Finset ℕ} {Xs : List (List ℕ)} {rem : List ℕ}
    {v : ℕ} {Q : List ℕ} (h : LpState G s k R Xs rem (v :: Q))
    (hv : ∀ A B, (starTD (lpRoot G.n R) (lpLeaves Xs rem)).IsWellStructured G s k
      (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)) A B → v ∉ A) :
    LpState G s k R Xs rem Q :=
  ⟨h.inv, wsQueue_pop h.queue hv, fun u hu => h.low u (List.mem_cons_of_mem v hu), h.rn, h.xn,
    h.nd, h.sz, h.remLen, h.remLe, h.count⟩

/-- **The end of the loop** (by `isBigStarLean_of_wsQueue_nil`): with an empty queue the
decomposition is big-star-`k`-lean. -/
lemma lpState_end {G : Graph} {s k : ℕ} (hs : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) {R : Finset ℕ}
    {Xs : List (List ℕ)} {rem : List ℕ} (h : LpState G s k R Xs rem []) :
    (starTD (lpRoot G.n R) (lpLeaves Xs rem)).IsBigStarLean G s k
      (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)) :=
  isBigStarLean_of_wsQueue_nil hs hk hunbr hbig h.inv h.queue

/-- The facts that `alCut` needs of a well-structured witness `(N[C], V(G) \ C, t, t)`: `C` is a
set of vertices and `|N(C)| < k`. -/
lemma lp_witness_facts {G : Graph} {s k : ℕ} {D : TreeDecomp} {t : Fin D.k} {C : Finset ℕ}
    (hw : D.IsWellStructured G s k t (C ∪ G.setNbr C) (Finset.range G.n \ C)) :
    C ⊆ Finset.range G.n ∧ (G.setNbr C).card < k ∧ (C ∪ G.setNbr C).card < s := by
  have hC : C ⊆ Finset.range G.n := fun x hx => by
    rw [← hw.1.1.1]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  refine ⟨hC, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hw.1.2.1, hw.2.1⟩
  refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, Finset.mem_sdiff.mpr
    ⟨Graph.setNbr_subset_range G C hx, (Finset.mem_sdiff.mp hx).2⟩⟩

/-- **A refinement keeps the state** (by `StarInv.refine`, `lpLeaves_refine` and
`wsQueue_refine`, that is, Lemmas 15.18–15.20 and the queue step of the proof of Lemma 15.12).
Lemma 15.17 gave the well-structured witness `(N[C], V(G) \ C, t, t)`, and `alCut` gave the side
`X` and the separator `S` of a minimum cut. The new root bag `(R \ X) ∪ S` is smaller, `X` has
fewer than `s` vertices, and the queue gets the vertices of `X` of degree `< s` on top. -/
theorem lpState_refine {G : Graph} (hG : G.IsValid) {s k : ℕ} (hs : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) {R : Finset ℕ}
    {Xs : List (List ℕ)} {rem : List ℕ} {Q : List ℕ} (h : LpState G s k R Xs rem Q)
    {C : Finset ℕ}
    (hw : (starTD (lpRoot G.n R) (lpLeaves Xs rem)).IsWellStructured G s k
      (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)) (C ∪ G.setNbr C) (Finset.range G.n \ C))
    {Xl Sl : List ℕ} (hXnd : Xl.Nodup)
    (hcut : ∃ Y, IsMinLinkCut G R C Xl.toFinset Y ∧ Xl.toFinset ∩ Y = Sl.toFinset)
    {Q' : List ℕ} (hQQ : ∀ x ∈ Q, x ∈ Q') (hXQ : ∀ x ∈ Xl, x ∈ G.lowDeg s → x ∈ Q')
    (hQ'low : ∀ x ∈ Q', x ∈ Q ∨ (x ∈ Xl ∧ x ∈ G.lowDeg s)) :
    LpState G s k ((R \ Xl.toFinset) ∪ Sl.toFinset) (Xs ++ [Xl])
        (lpRem rem (Xl.toFinset \ Sl.toFinset) (Xs.length + 1)) Q' ∧
      ((R \ Xl.toFinset) ∪ Sl.toFinset).card < R.card ∧ Xl.length < s ∧
      Sl.toFinset ⊆ Xl.toFinset ∧ (∀ v ∈ Xl, v < G.n) := by
  have hn : 0 < G.n := by
    have := h.two_mul_le hs hk hunbr hbig
    have := Finset.card_le_card h.rn
    simp at this; wr_omega
  obtain ⟨Y, hY, hXY⟩ := hcut
  have hSX : Sl.toFinset ⊆ Xl.toFinset := by rw [← hXY]; exact Finset.inter_subset_left
  have hXY' : Xl.toFinset \ Y = Xl.toFinset \ Sl.toFinset := by
    rw [← hXY, Finset.sdiff_inter_self_left]
  obtain ⟨hCn, -, hAs⟩ := lp_witness_facts hw
  have hXU := hY.1
  have hXA : Xl.toFinset ⊆ C ∪ G.setNbr C := by
    rw [← toFinset_lpRoot h.rn, ← starTD.bag_root (ls := lpLeaves Xs rem)] at hY
    exact (aLinked_of_minLinkCut hG hCn hw.1 hY).1
  have hXn : ∀ v ∈ Xl, v < G.n := fun v hv => by
    rcases Finset.mem_union.mp (hXA (List.mem_toFinset.mpr hv)) with h1 | h1
    · exact Finset.mem_range.mp (hCn h1)
    · exact Finset.mem_range.mp (Graph.setNbr_subset_range G C h1)
  have hXs : Xl.length < s := by
    rw [← List.toFinset_card_of_nodup hXnd]
    exact lt_of_le_of_lt (Finset.card_le_card hXA) hAs
  have hRef := lpLeaves_refine h.xn h.remLen h.remLe hSX h.rn hXn
  have hRefY := hRef
  rw [← hXY'] at hRefY
  have hcut' : IsMinLinkCut G (lpRoot G.n R).toFinset C Xl.toFinset Y := by
    rw [toFinset_lpRoot h.rn]; exact hY
  obtain ⟨hinv', hlt⟩ := StarInv.refine hG hn h.inv hw hcut' hRefY
  rw [hXY'] at hinv'
  have hR' : (R \ Xl.toFinset) ∪ Sl.toFinset ⊆ Finset.range G.n := fun v hv => by
    rcases Finset.mem_union.mp hv with h1 | h1
    · exact h.rn (Finset.mem_sdiff.mp h1).1
    · exact Finset.mem_range.mpr (hXn v (List.mem_toFinset.mp (hSX h1)))
  rw [toFinset_lpRoot hR', toFinset_lpRoot h.rn] at hlt
  have hQ' := wsQueue_refine hs hk hunbr hbig h.inv hRef hinv' h.queue
    hQQ (fun x hx hxL => hXQ x (List.mem_toFinset.mp hx) hxL)
  refine ⟨⟨hinv', hQ', fun x hx => ?_, hR', ?_, ?_, ?_, by simp [h.remLen], ?_, ?_⟩, hlt, hXs,
    hSX, hXn⟩
  · rcases hQ'low x hx with h1 | h1
    · exact h.low x h1
    · exact h1.2
  · intro i hi v hv
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hiL : i < Xs.length
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hiL,
        ← List.getD_eq_getElem _ [] hiL] at hv
      exact h.xn i hiL v hv
    · obtain rfl : i = Xs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)] at hv
      simp only [Nat.sub_self, List.getElem_cons_zero] at hv
      exact hXn v hv
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hiL : i < Xs.length
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hiL,
        ← List.getD_eq_getElem _ [] hiL]
      exact h.nd i hiL
    · obtain rfl : i = Xs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using hXnd
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hiL : i < Xs.length
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hiL,
        ← List.getD_eq_getElem _ [] hiL]
      exact h.sz i hiL
    · obtain rfl : i = Xs.length := by wr_omega
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using hXs
  · intro v
    simp only [List.length_append, List.length_singleton]
    by_cases hv : v < rem.length
    · rw [getD_lpRem hv]
      split_ifs
      · exact le_refl _
      · exact (h.remLe v).trans (Nat.le_succ _)
    · rw [List.getD_eq_default _ _ (by simp; wr_omega)]; exact Nat.zero_le _
  · have := h.count
    simp only [List.length_append, List.length_singleton]
    wr_omega

end MinorDecomp
