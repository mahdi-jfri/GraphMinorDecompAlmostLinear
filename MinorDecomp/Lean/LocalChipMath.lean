module

public import MinorDecomp.Lean.LocalSearchMath
public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematics for the program of Korhonen's Lemma 7.3

Lemma 7.3 (`lem:localchipalgo`) lists, for `I ⊆ E(G)` and `p, s, k`,
all sets `A ⊇ I` with `|V(A)| ≤ s`, `λ(A) ≤ k` and every internal component of `A` meeting `I`,
or returns a multiplicity-`p`-violator. This file holds the facts the program needs.

**Finding a violator.** The proof finds a violator in a set `Q` with `|V(Q)| ≤ s` and
`|Q| > p (s + 1)^{rank(G)}` "using radix sort for finding duplicates". The program does the same
grouping one place at a time. It numbers the vertices of `V(Q)` by `1, …, |V(Q)|`, and in round
`j` it keeps the hyperedges whose `j`-th smallest number is the most common one. Each round keeps
at least a `1/(s + 1)` share of the hyperedges (`length_le_mul_countP`), so after `rank(G)`
rounds more than `p` hyperedges are left, and they all have the same numbers in every place, so
the same vertex set (`toFinset_eq_of_lcSeq`).

* `lcNxt l t s1` is the least entry of `l` above `t`, or `s1` if there is none.
* `lcSeq l s1 j` is the `j`-th smallest entry of `l` (or `s1` once the entries run out).

**The recursion.** `LcCond G s kB I X A` says that `A` is one of the sets that the call on `I` and
`X` must list: `I ⊆ A`, `|V(A)| ≤ s`, `X ⊆ bd(A)`, `λ(A) ≤ kB` and every internal component of
`A` meets `I`. Lemma 7.3 is the case `X = ∅`, `kB = k`. The program also takes a nonempty first
`X`, which Lemma 7.4 needs; the proof of Lemma 7.3 already works with such an `X`.
The lemmas `LcCond.eq_of_bd`, `LcCond.branch` and `LcCond.verts_le` are the steps of the proof:
the stop when `bd(I) ⊆ X`, the two kinds of recursive calls, and the test `|V(I)| ≤ s`.
`card_inner_lt` is the reason that the second kind of call makes progress: `|V(I) \ bd(I)|`
grows. The number of calls is bounded by `chipTreeMaxNodes` (`chipTreeMaxNodes_mono`).
-/

public section

namespace MinorDecomp

/-! ## The next entry above a threshold -/

/-- The least entry of `l` above `t` and below `s1`, or `s1` if there is none. -/
@[expose] def lcNxt (l : List ℕ) (t s1 : ℕ) : ℕ :=
  l.foldl (fun b x => if t < x then (if x < b then x else b) else b) s1

private lemma foldl_nxt_le (l : List ℕ) (t b : ℕ) :
    l.foldl (fun b x => if t < x then (if x < b then x else b) else b) b ≤ b := by
  induction l generalizing b with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs <;> wr_omega

private lemma foldl_nxt_mem (l : List ℕ) (t b : ℕ)
    (h : l.foldl (fun b x => if t < x then (if x < b then x else b) else b) b < b) :
    l.foldl (fun b x => if t < x then (if x < b then x else b) else b) b ∈ l ∧
      t < l.foldl (fun b x => if t < x then (if x < b then x else b) else b) b := by
  induction l generalizing b with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.foldl_cons] at h ⊢
    by_cases hx : t < x ∧ x < b
    · rw [ite_eq_left hx.1, ite_eq_left hx.2] at h ⊢
      by_cases h2 : l.foldl (fun b x => if t < x then (if x < b then x else b) else b) x < x
      · exact ⟨List.mem_cons_of_mem _ (ih x h2).1, (ih x h2).2⟩
      · have he : l.foldl (fun b x => if t < x then (if x < b then x else b) else b) x = x :=
          le_antisymm (foldl_nxt_le l t x) (by wr_omega)
        rw [he]; exact ⟨List.mem_cons_self .., hx.1⟩
    · have hb : (if t < x then (if x < b then x else b) else b) = b := by
        split_ifs <;> first | rfl | (exfalso; exact hx ⟨by assumption, by assumption⟩)
      rw [hb] at h ⊢
      exact ⟨List.mem_cons_of_mem _ (ih b h).1, (ih b h).2⟩

private lemma foldl_nxt_min (l : List ℕ) (t b x : ℕ) (hx : x ∈ l) (htx : t < x) (hxb : x < b) :
    l.foldl (fun b x => if t < x then (if x < b then x else b) else b) b ≤ x := by
  induction l generalizing b with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [ite_eq_left htx, ite_eq_left hxb]; exact foldl_nxt_le l t _
    · by_cases hy : t < y ∧ y < b
      · rw [ite_eq_left hy.1, ite_eq_left hy.2]
        by_cases hxy : x < y
        · exact ih y hx' hxy
        · exact (foldl_nxt_le l t y).trans (by wr_omega)
      · have hb : (if t < y then (if y < b then y else b) else b) = b := by
          split_ifs <;> first | rfl | (exfalso; exact hy ⟨by assumption, by assumption⟩)
        rw [hb]; exact ih b hx' hxb

lemma lcNxt_le (l : List ℕ) (t s1 : ℕ) : lcNxt l t s1 ≤ s1 := foldl_nxt_le l t s1

private lemma lcNxt_mem {l : List ℕ} {t s1 : ℕ} (h : lcNxt l t s1 < s1) :
    lcNxt l t s1 ∈ l ∧ t < lcNxt l t s1 := foldl_nxt_mem l t s1 h

private lemma lcNxt_min {l : List ℕ} {t s1 x : ℕ} (hx : x ∈ l) (htx : t < x) (hxs : x < s1) :
    lcNxt l t s1 ≤ x := foldl_nxt_min l t s1 x hx htx hxs

lemma lt_lcNxt {l : List ℕ} {t s1 : ℕ} (h : t < s1) : t < lcNxt l t s1 := by
  by_cases h2 : lcNxt l t s1 < s1
  · exact (lcNxt_mem h2).2
  · have := lcNxt_le l t s1; wr_omega

lemma lcNxt_self (l : List ℕ) (s1 : ℕ) : lcNxt l s1 s1 = s1 := by
  by_contra h
  have h2 : lcNxt l s1 s1 < s1 := lt_of_le_of_ne (lcNxt_le l s1 s1) h
  have := (lcNxt_mem h2).2; wr_omega

/-- The entry of `l` in place `j` in increasing order (`lcSeq l s1 0 = 0`), or `s1` once the
entries run out. -/
@[expose] def lcSeq (l : List ℕ) (s1 : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => lcNxt l (lcSeq l s1 j) s1

private lemma lcSeq_le (l : List ℕ) (s1 j : ℕ) : lcSeq l s1 j ≤ s1 := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact lcNxt_le _ _ _

private lemma lcSeq_lt_of_lt {l : List ℕ} {s1 i j : ℕ} (hij : i < j) (hj : lcSeq l s1 j < s1) :
    lcSeq l s1 i < lcSeq l s1 j := by
  induction j with
  | zero => wr_omega
  | succ j ih =>
    have hjs : lcSeq l s1 j < s1 := by
      by_contra hc
      have he : lcSeq l s1 j = s1 := le_antisymm (lcSeq_le l s1 j) (by wr_omega)
      have : lcSeq l s1 (j + 1) = s1 := by simp only [lcSeq]; rw [he]; exact lcNxt_self l s1
      wr_omega
    have hstep : lcSeq l s1 j < lcSeq l s1 (j + 1) := lt_lcNxt hjs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact (ih h hjs).trans hstep
    · subst h; exact hstep

/-- The entries of `l` up to `lcSeq l s1 (j + 1)` are those up to `lcSeq l s1 j` and, if it is
an entry, `lcSeq l s1 (j + 1)` itself. -/
private lemma filter_le_succ {l : List ℕ} {s1 : ℕ} (hl : ∀ x ∈ l, x < s1) (j : ℕ) :
    l.toFinset.filter (· ≤ lcSeq l s1 (j + 1)) =
      l.toFinset.filter (· ≤ lcSeq l s1 j) ∪
        (if lcSeq l s1 (j + 1) < s1 then {lcSeq l s1 (j + 1)} else ∅) := by
  have hd : lcSeq l s1 (j + 1) = lcNxt l (lcSeq l s1 j) s1 := rfl
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union]
  constructor
  · rintro ⟨hx, hle⟩
    by_cases hxj : x ≤ lcSeq l s1 j
    · exact Or.inl ⟨hx, hxj⟩
    · right
      have hmin : lcSeq l s1 (j + 1) ≤ x := by
        rw [hd]; exact lcNxt_min hx (by wr_omega) (hl x hx)
      have hxe : x = lcSeq l s1 (j + 1) := le_antisymm hle hmin
      have hlt : lcSeq l s1 (j + 1) < s1 := hxe ▸ hl x hx
      rw [ite_eq_left hlt]; exact Finset.mem_singleton.mpr hxe
  · rintro (⟨hx, hle⟩ | hx)
    · refine ⟨hx, hle.trans ?_⟩
      have := lt_lcNxt (l := l) (t := lcSeq l s1 j) (s1 := s1)
      by_cases hjs : lcSeq l s1 j < s1
      · rw [hd]; exact le_of_lt (lt_lcNxt hjs)
      · have he : lcSeq l s1 j = s1 := le_antisymm (lcSeq_le l s1 j) (by wr_omega)
        rw [hd, he, lcNxt_self]
    · split_ifs at hx with hlt
      · rw [Finset.mem_singleton] at hx
        subst hx
        rw [hd] at hlt ⊢
        exact ⟨(lcNxt_mem hlt).1, le_rfl⟩
      · simp at hx

/-- **Equal places give equal sets.** If two lists with entries in `1, …, s1 - 1` and at most `r`
distinct entries each agree on their first `r` places in increasing order, they have the same
entries. -/
theorem toFinset_eq_of_lcSeq {l l' : List ℕ} {s1 r : ℕ}
    (hl : ∀ x ∈ l, 0 < x ∧ x < s1) (hl' : ∀ x ∈ l', 0 < x ∧ x < s1)
    (hr : l.toFinset.card ≤ r) (hr' : l'.toFinset.card ≤ r)
    (heq : ∀ j ≤ r, lcSeq l s1 j = lcSeq l' s1 j) : l.toFinset = l'.toFinset := by
  have hl1 : ∀ x ∈ l, x < s1 := fun x hx => (hl x hx).2
  have hl1' : ∀ x ∈ l', x < s1 := fun x hx => (hl' x hx).2
  -- The entries up to place `j` agree.
  have hA : ∀ j ≤ r, l.toFinset.filter (· ≤ lcSeq l s1 j) =
      l'.toFinset.filter (· ≤ lcSeq l s1 j) := by
    intro j hj
    induction j with
    | zero =>
      ext x
      simp only [lcSeq, Finset.mem_filter, List.mem_toFinset, nonpos_iff_eq_zero]
      constructor
      · rintro ⟨hx, rfl⟩; exact absurd (hl _ hx).1 (lt_irrefl 0)
      · rintro ⟨hx, rfl⟩; exact absurd (hl' _ hx).1 (lt_irrefl 0)
    | succ j ih =>
      rw [filter_le_succ hl1 j, ih (by wr_omega), heq (j + 1) hj, heq j (by wr_omega),
        ← filter_le_succ hl1' j]
  have hfull : ∀ m : List ℕ, (∀ x ∈ m, x < s1) → m.toFinset.card ≤ r →
      (∀ j ≤ r, lcSeq m s1 j = lcSeq l s1 j) →
      m.toFinset.filter (· ≤ lcSeq l s1 r) = l.toFinset.filter (· ≤ lcSeq l s1 r) →
      m.toFinset = m.toFinset.filter (· ≤ lcSeq l s1 r) := by
    intro m hm hmr hmeq hmf
    by_cases hrs : lcSeq l s1 r < s1
    · -- The places `1, …, r` are `r` distinct entries up to place `r`.
      have hsub : (Finset.Icc 1 r).image (lcSeq l s1) ⊆ l.toFinset.filter (· ≤ lcSeq l s1 r) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_Icc] at hj
        have hjs : lcSeq l s1 j < s1 := by
          rcases Nat.lt_or_ge j r with h | h
          · exact (lcSeq_lt_of_lt h hrs).trans hrs
          · rw [show j = r by wr_omega]; exact hrs
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by wr_omega⟩
        refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (lcNxt_mem hjs).1, ?_⟩
        rcases Nat.lt_or_ge (j' + 1) r with h | h
        · exact le_of_lt (lcSeq_lt_of_lt h hrs)
        · rw [show j' + 1 = r by wr_omega]
      have hinj : Set.InjOn (lcSeq l s1) (Finset.Icc 1 r : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have hjs : lcSeq l s1 j < s1 := by
            rcases Nat.lt_or_ge j r with h' | h'
            · exact (lcSeq_lt_of_lt h' hrs).trans hrs
            · rw [show j = r by wr_omega]; exact hrs
          exact absurd hij (ne_of_lt (lcSeq_lt_of_lt h hjs))
        · have his : lcSeq l s1 i < s1 := by
            rcases Nat.lt_or_ge i r with h' | h'
            · exact (lcSeq_lt_of_lt h' hrs).trans hrs
            · rw [show i = r by wr_omega]; exact hrs
          exact absurd hij.symm (ne_of_lt (lcSeq_lt_of_lt h his))
      have hcard : r ≤ (m.toFinset.filter (· ≤ lcSeq l s1 r)).card := by
        rw [hmf]
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
        wr_omega
      exact (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hmr.trans hcard)).symm
    · have he : lcSeq l s1 r = s1 := le_antisymm (lcSeq_le l s1 r) (by wr_omega)
      rw [he]
      ext x
      simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun hx => ⟨hx, le_of_lt (hm x hx)⟩, fun h => h.1⟩
  have h1 := hfull l hl1 hr (fun _ _ => rfl) rfl
  have h2 := hfull l' hl1' hr' (fun j hj => (heq j hj).symm) (hA r le_rfl).symm
  rw [h1, h2, hA r le_rfl]

/-! ## One round keeps a share of the hyperedges -/

/-- If every key lies in `1, …, s1` and `d` is a most common key, then at least a `1/s1` share of
the list has key `d`. -/
theorem length_le_mul_countP {α : Type*} (C : List α) (key : α → ℕ) (s1 d : ℕ)
    (hk : ∀ e ∈ C, 1 ≤ key e ∧ key e ≤ s1)
    (hmax : ∀ d', 1 ≤ d' → d' ≤ s1 → C.countP (fun e => key e = d') ≤
      C.countP (fun e => key e = d)) :
    C.length ≤ s1 * C.countP (fun e => key e = d) := by
  have hsum : C.length = ∑ d' ∈ Finset.Icc 1 s1, C.countP (fun e => key e = d') := by
    clear hmax
    induction C with
    | nil => simp
    | cons e C ih =>
      have hk' : ∀ x ∈ C, 1 ≤ key x ∧ key x ≤ s1 := fun x hx => hk x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.countP_cons]
      rw [Finset.sum_add_distrib, ← ih hk']
      have hke := hk e (List.mem_cons_self ..)
      simp only [decide_eq_true_eq]
      rw [Finset.sum_ite_eq (Finset.Icc 1 s1) (key e) (fun _ => 1),
        ite_eq_left (Finset.mem_Icc.mpr hke)]
  rw [hsum]
  calc ∑ d' ∈ Finset.Icc 1 s1, C.countP (fun e => key e = d')
      ≤ ∑ _d' ∈ Finset.Icc 1 s1, C.countP (fun e => key e = d) :=
        Finset.sum_le_sum fun d' hd' => hmax d' (Finset.mem_Icc.mp hd').1 (Finset.mem_Icc.mp hd').2
    _ = s1 * C.countP (fun e => key e = d) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1

/-! ## The steps of the recursion -/

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Adding all hyperedges at a boundary vertex `v` of `I` makes `v` an inner vertex, so the
number of inner vertices `|V(I) \ bd(I)|` grows. -/
theorem card_inner_lt {G : HGraph V E} {I : Finset E} {v : V} (hI : I ⊆ G.edges)
    (hv : v ∈ G.bd I) :
    (G.edgeVerts I \ G.bd I).card <
      (G.edgeVerts (I ∪ G.incEdges v) \ G.bd (I ∪ G.incEdges v)).card := by
  have hB : I ∪ G.incEdges v ⊆ G.edges :=
    Finset.union_subset hI (Finset.filter_subset _ _)
  rcases localChip_branch_sound (X := ∅) (X₀ := ∅) Finset.subset_union_left hB
      (Finset.empty_subset _) (Finset.empty_subset _) (by simpa using hv) with h | h
  · exfalso
    obtain ⟨_, ⟨e, heG, heB, hve⟩⟩ := mem_bd.mp h.1
    exact heB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heG, hve⟩))
  · exact h.2

end HGraph

/-- `A` is a set that the call on `I` and `X` must list: `I ⊆ A ⊆ E(G)`, `|V(A)| ≤ s`,
`X ⊆ bd(A)`, `λ(A) ≤ kB`, and every internal component of `A` meets `I`. -/
@[expose] def LcCond (G : HGraph ℕ ℕ) (s kB : ℕ) (I X A : Finset ℕ) : Prop :=
  I ⊆ A ∧ A ⊆ G.edges ∧ (G.edgeVerts A).card ≤ s ∧ X ⊆ G.bd A ∧ G.lam A ≤ kB ∧
    ∀ C, G.IsInternalComponent A C → (C ∩ I).Nonempty

namespace LcCond

variable {G : HGraph ℕ ℕ} {s kB : ℕ} {I X A : Finset ℕ}

lemma verts_le (h : LcCond G s kB I X A) : (G.edgeVerts I).card ≤ s :=
  (Finset.card_le_card (G.edgeVerts_mono h.1)).trans h.2.2.1

lemma card_le (h : LcCond G s kB I X A) : X.card ≤ kB :=
  (Finset.card_le_card h.2.2.2.1).trans h.2.2.2.2.1

/-- When `bd(I) ⊆ X`, the only set to list is `I` itself. -/
lemma eq_of_bd (h : LcCond G s kB I X A) (hb : G.bd I ⊆ X) : A = I :=
  HGraph.eq_of_bd_subset_of_internalComponent_meets h.1 h.2.1 (hb.trans h.2.2.2.1) h.2.2.2.2.2

/-- **The two kinds of recursive calls**: for `v ∈ bd(I) \ X`, either
`v ∈ bd(A)`, or every hyperedge at `v` lies in `A`. -/
lemma branch (h : LcCond G s kB I X A) {v : ℕ} (hv : v ∈ G.bd I) (hvX : v ∉ X) :
    LcCond G s kB I (insert v X) A ∨ LcCond G s kB (I ∪ G.incEdges v) X A := by
  rcases HGraph.localChip_branch_sound (X₀ := ∅) h.1 h.2.1 h.2.2.2.1 (Finset.empty_subset _)
      (Finset.mem_sdiff.mpr ⟨hv, hvX⟩) with h1 | h1
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h1.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · refine Or.inr ⟨h1.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun C hC => ?_⟩
    obtain ⟨e, he⟩ := h.2.2.2.2.2 C hC
    exact ⟨e, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
      Finset.mem_union_left _ (Finset.mem_inter.mp he).2⟩⟩

end LcCond

/-! ## The number of calls -/

open HGraph in
lemma one_le_chipTreeMaxNodes (a b : ℕ) : 1 ≤ chipTreeMaxNodes a b := by
  unfold chipTreeMaxNodes
  have := Nat.choose_pos (n := a + b + 1) (k := b + 1) (by wr_omega)
  wr_omega

open HGraph in
lemma chipTreeMaxNodes_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    chipTreeMaxNodes a b ≤ chipTreeMaxNodes a' b' := by
  unfold chipTreeMaxNodes
  have h1 : Nat.choose (a + b + 1) (b + 1) ≤ Nat.choose (a' + b + 1) (b + 1) :=
    Nat.choose_le_choose _ (by wr_omega)
  have h2 : Nat.choose (a' + b + 1) (b + 1) ≤ Nat.choose (a' + b' + 1) (b' + 1) := by
    rw [← Nat.choose_symm_of_eq_add (show a' + b + 1 = a' + (b + 1) by wr_omega),
      ← Nat.choose_symm_of_eq_add (show a' + b' + 1 = a' + (b' + 1) by wr_omega)]
    exact Nat.choose_le_choose _ (by wr_omega)
  wr_omega

/-! ## The hyperedges at a vertex in the store -/

/-- The hyperedges of the incidence slots of `v`, in the order of its list. -/
@[expose] def HGState.vEdges (S : HGState) (v : ℕ) : List ℕ :=
  (S.vSlots v).map fun s => S.incE.getD s 0

lemma HGState.Valid.vEdges_spec {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    (S.vEdges v).Nodup ∧ (S.vEdges v).toFinset = S.toHGraph.incEdges v := by
  have ⟨hdll, _, hvprops⟩ := hV.vDLL v hv
  refine ⟨?_, ?_⟩
  · refine hdll.nodup.map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
    have hv₁ := (hvprops s₁ hs₁).1
    have ha₁ := (hvprops s₁ hs₁).2
    have hb₁ := hdll.bounds s₁ hs₁
    have hb₂ := hdll.bounds s₂ hs₂
    wr_set e₀ := S.incE.getD s₁ 0
    have he₁ : s₁ ∈ S.eSlots e₀ :=
      ((hV.duality s₁ hb₁.1 hb₁.2).mp (hv₁.symm ▸ hs₁)).1
    have he₂ : s₂ ∈ S.eSlots e₀ := by
      have : S.incE.getD s₂ 0 = e₀ := heq.symm
      rw [← this]
      exact ((hV.duality s₂ hb₂.1 hb₂.2).mp ((hvprops s₂ hs₂).1.symm ▸ hs₂)).1
    have he_lt : e₀ < S.capE :=
      lt_of_lt_of_le (hV.eActive_lt_edgeNext ha₁) hV.edgeNext_le
    have hnd_v := ((hV.eSLL e₀ he_lt).1 ha₁).2.2.1
    obtain ⟨i₁, hi₁, h1eq⟩ := List.getElem_of_mem he₁
    obtain ⟨i₂, hi₂, h2eq⟩ := List.getElem_of_mem he₂
    have heq_v : S.incV.getD (S.eSlots e₀)[i₁] 0 = S.incV.getD (S.eSlots e₀)[i₂] 0 := by
      rw [h1eq, h2eq, hv₁, (hvprops s₂ hs₂).1]
    have hinj := List.nodup_iff_injective_getElem.mp hnd_v
    have hidx := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simp only [List.getElem_map]; exact heq_v)
    have : i₁ = i₂ := congrArg Fin.val hidx
    subst this; exact h1eq.symm.trans h2eq
  · ext e
    simp only [HGState.vEdges, List.mem_toFinset, List.mem_map, HGraph.incEdges,
      Finset.mem_filter, hV.mem_edges_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hv_s := (hvprops s hs).1
      have ha_s := (hvprops s hs).2
      have hb := hdll.bounds s hs
      have hse := ((hV.duality s hb.1 hb.2).mp (hv_s.symm ▸ hs)).1
      refine ⟨⟨hV.eActive_lt_edgeNext ha_s, ha_s⟩, ?_⟩
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]
      exact ⟨s, hse, hv_s⟩
    · rintro ⟨⟨he_lt, ha⟩, hve⟩
      simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hve
      obtain ⟨s, hse, hv_s⟩ := hve
      have ⟨hsll, _, _, heprops⟩ := (hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha
      have hb := hsll.bounds s hse
      have he_s := (heprops s hse).1
      have hsv : s ∈ S.vSlots v := by
        rw [← hv_s]
        exact (hV.duality s hb.1 hb.2).mpr ⟨he_s.symm ▸ hse, he_s.symm ▸ ha⟩
      exact ⟨s, hsv, he_s⟩

end MinorDecomp
