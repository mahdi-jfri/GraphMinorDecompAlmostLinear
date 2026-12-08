module

public import MinorDecomp.Lean.UnbrLeanStar
import MinorDecomp.Wram.FastArithHook

/-!
# The mathematics of Korhonen, Lemmas 15.18 and 15.12

Lemma 15.12 (`lem:leanalglarge`) of Korhonen, arXiv:2411.02658v1, computes
a big-star-`k`-lean tree decomposition of an `(s, k)`-unbreakable graph with at least
`(2s)^{k+2}` vertices. It keeps a star decomposition and a queue `Q` of vertices of degree
`< s`, and repeats: take the front vertex `v` of `Q`; if Lemma 15.17 finds no well-structured
witness `(A, B, t, t)` with `v ∈ A`, pop `v`; otherwise make the witness `A`-linked by
Lemma 15.18, refine the decomposition, and add the vertices of degree `< s` of the new leaf to
`Q`. This file proves the facts that this loop needs.

* `aLinked_of_minLinkCut` is **Lemma 15.18** (`lem:alinkedwitness`): a separation `(X, Y)` of
  `G[N[C]]` of minimum order with `bag(t) ∩ N[C] ⊆ X` and `N(C) ⊆ Y` gives the `A`-linked
  witness `(X, V(G) \ (X \ Y), t, t)`.
* `StarInv` is the invariant of the decomposition: a star decomposition with leaves of size
  `< s` and adhesion `< k`. `StarInv.two_mul_le_root` shows that the root bag has at least
  `2s` vertices (Lemma 15.2).
* `WSQueue` is the invariant of the queue: every well-structured witness `(A, B, t, t)` has a
  vertex of `Q` in `A`. The lemmas `wsQueue_init`, `wsQueue_pop` and `wsQueue_refine` show that
  the loop keeps it, and `isBigStarLean_of_wsQueue_nil` that an empty queue ends the loop with a
  big-star-`k`-lean decomposition.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Lemma 15.18 -/

/-- `(X, Y)` is a separation of the induced subgraph `G[U]`. -/
def Graph.IsSepIn (G : Graph) (U X Y : Finset ℕ) : Prop :=
  X ∪ Y = U ∧ ∀ a ∈ X \ Y, ∀ b ∈ Y \ X, ¬ G.adj.Adj a b

/-- `(X, Y)` is a separation of `G[N[C]]` of minimum order among those with `X₀ ∩ N[C] ⊆ X`
and `N(C) ⊆ Y` (Korhonen, proof of Lemma 15.18, with `X₀ = bag(t)`). -/
def IsMinLinkCut (G : Graph) (X₀ C X Y : Finset ℕ) : Prop :=
  G.IsSepIn (C ∪ G.setNbr C) X Y ∧ X₀ ∩ (C ∪ G.setNbr C) ⊆ X ∧ G.setNbr C ⊆ Y ∧
    ∀ X' Y', G.IsSepIn (C ∪ G.setNbr C) X' Y' → X₀ ∩ (C ∪ G.setNbr C) ⊆ X' →
      G.setNbr C ⊆ Y' → (X ∩ Y).card ≤ (X' ∩ Y').card

/-- **Korhonen, Lemma 15.18 (`lem:alinkedwitness`).** If `(N[C], V(G) \ C, t, t)` is a
non-`k`-lean-witness and `(X, Y)` is a minimum cut of `G[N[C]]` between `bag(t) ∩ N[C]` and
`N(C)`, then `(X, V(G) \ (X \ Y), t, t)` is an `A`-linked non-`k`-lean-witness with
`X ⊆ N[C]`, and its separator is `X ∩ Y`. -/
theorem aLinked_of_minLinkCut {G : Graph} (hG : G.IsValid) {k : ℕ} {T : TreeDecomp}
    {t : Fin T.k} {C X Y : Finset ℕ} (hC : C ⊆ Finset.range G.n)
    (hw : T.IsNonLeanWitness G k (C ∪ G.setNbr C) (Finset.range G.n \ C) t t)
    (hcut : IsMinLinkCut G (T.bag t) C X Y) :
    X ⊆ C ∪ G.setNbr C ∧ X ∩ (Finset.range G.n \ (X \ Y)) = X ∩ Y ∧
      T.IsNonLeanWitness G k X (Finset.range G.n \ (X \ Y)) t t ∧
      IsALinked G (T.bag t) X (Finset.range G.n \ (X \ Y)) := by
  obtain ⟨⟨hXY, hsep⟩, hTX, hNY, hmin⟩ := hcut
  set U := C ∪ G.setNbr C with hU
  set Nc := G.setNbr C
  have hUn : U ⊆ Finset.range G.n := Finset.union_subset hC (Graph.setNbr_subset_range G C)
  have hXU : X ⊆ U := hXY ▸ Finset.subset_union_left
  have hYU : Y ⊆ U := hXY ▸ Finset.subset_union_right
  have hXYC : X \ Y ⊆ C := by
    intro x hx
    obtain ⟨hxX, hxY⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hXU hxX) with h | h
    · exact h
    · exact absurd (hNY h) hxY
  have hinter : X ∩ (Finset.range G.n \ (X \ Y)) = X ∩ Y := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range, not_and, not_not]
    constructor
    · rintro ⟨hx, _, h⟩; exact ⟨hx, h hx⟩
    · rintro ⟨hx, hy⟩; exact ⟨hx, Finset.mem_range.mp (hUn (hXU hx)), fun _ => hy⟩
  -- The order of `(X, Y)` is at most `|N(C)|`.
  have hUNc : U ∩ Nc = Nc := Finset.inter_eq_right.mpr Finset.subset_union_right
  have hle : (X ∩ Y).card ≤ Nc.card := by
    have := hmin U Nc ⟨Finset.union_eq_left.mpr Finset.subset_union_right, fun a ha b hb _ => by
      simp only [Finset.mem_sdiff] at hb
      exact hb.2 (Finset.mem_union_right _ hb.1)⟩ Finset.inter_subset_right
      (fun x hx => hx)
    rwa [hUNc] at this
  -- The orders of the given witness.
  have hUC : U ∩ (Finset.range G.n \ C) = Nc := by
    ext x
    simp only [U, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨h | h, _, hxC⟩
      · exact absurd h hxC
      · exact h
    · intro h
      have hxC : x ∉ C := ((Graph.mem_setNbr hG).mp h).1
      exact ⟨Or.inr h, Finset.mem_range.mp (Graph.setNbr_subset_range G C h), hxC⟩
  obtain ⟨_, hw1, hw2, hw3, _⟩ := hw
  rw [hUC] at hw1 hw2 hw3
  refine ⟨hXU, hinter, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, fun S hS => absurd hS (T.not_isPathAdhesion_self t S)⟩,
    ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, not_and, not_not]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Finset.mem_range.mp (hUn (hXU h))
      · exact h
    · intro hx
      by_cases h : x ∈ X ∧ x ∉ Y
      · exact Or.inl h.1
      · exact Or.inr ⟨hx, fun hX => by by_contra hY; exact h ⟨hX, hY⟩⟩
  · intro a ha b hb hab
    have haX : a ∈ X := (Finset.mem_sdiff.mp ha).1
    have haXY : a ∈ X \ Y := by
      refine Finset.mem_sdiff.mpr ⟨haX, fun hy => (Finset.mem_sdiff.mp ha).2 ?_⟩
      refine Finset.mem_sdiff.mpr ⟨hUn (hXU haX), fun h => (Finset.mem_sdiff.mp h).2 hy⟩
    have haC := hXYC haXY
    simp only [Finset.mem_sdiff, Finset.mem_range, not_and, not_not] at hb
    obtain ⟨⟨hbn, hbXY⟩, hbX⟩ := hb
    have hbU : b ∈ U := by
      by_cases hbC : b ∈ C
      · exact Finset.mem_union_left _ hbC
      · exact Finset.mem_union_right _ ((Graph.mem_setNbr hG).mpr ⟨hbC, a, haC, hab⟩)
    have hbY : b ∈ Y := by
      rcases Finset.mem_union.mp (hXY ▸ hbU) with h | h
      · exact absurd h hbX
      · exact h
    exact hsep a haXY b (Finset.mem_sdiff.mpr ⟨hbY, hbX⟩) hab
  · rw [hinter]; omega
  · rw [hinter]
    have : T.bag t ∩ U ⊆ T.bag t ∩ X := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hTX hx⟩
    have h1 := Finset.card_le_card this
    omega
  · rw [hinter]
    have hsub : T.bag t ∩ (Finset.range G.n \ C) ⊆ T.bag t ∩ (Finset.range G.n \ (X \ Y)) :=
      Finset.inter_subset_inter_left (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hXYC)
    have h1 := Finset.card_le_card hsub
    omega
  · intro X' Y' hsep' hX' hY'
    rw [hinter] at hY' ⊢
    have hmem' : ∀ x < G.n, x ∈ X' ∨ x ∈ Y' := fun x hx => by
      rw [← Finset.mem_union, hsep'.1]; exact Finset.mem_range.mpr hx
    have hcand : G.IsSepIn U (X ∩ X') ((Y ∪ Y') ∩ U) := by
      refine ⟨?_, fun a ha b hb hab => ?_⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨_, hx⟩)
          · exact hXU hx
          · exact hx
        · intro hx
          rcases Finset.mem_union.mp (hXY ▸ hx) with h | h
          · rcases hmem' x (Finset.mem_range.mp (hUn hx)) with h' | h'
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr ⟨Or.inr h', hx⟩
          · exact Or.inr ⟨Or.inl h, hx⟩
      · have haX : a ∈ X := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).1
        have haX' : a ∈ X' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
        have haYY : a ∉ (Y ∪ Y') ∩ U := (Finset.mem_sdiff.mp ha).2
        have haY : a ∉ Y := fun h =>
          haYY (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h, hXU haX⟩)
        have haY' : a ∉ Y' := fun h =>
          haYY (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h, hXU haX⟩)
        have hbU : b ∈ U := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
        have hb2 : b ∉ X ∩ X' := (Finset.mem_sdiff.mp hb).2
        by_cases hbX : b ∈ X
        · have hbX' : b ∉ X' := fun h => hb2 (Finset.mem_inter.mpr ⟨hbX, h⟩)
          have hbY' : b ∈ Y' := (hmem' b (Finset.mem_range.mp (hUn hbU))).resolve_left hbX'
          exact hsep'.2 a (Finset.mem_sdiff.mpr ⟨haX', haY'⟩) b
            (Finset.mem_sdiff.mpr ⟨hbY', hbX'⟩) hab
        · have hbY : b ∈ Y := by
            rcases Finset.mem_union.mp (hXY ▸ hbU) with h | h
            · exact absurd h hbX
            · exact h
          exact hsep a (Finset.mem_sdiff.mpr ⟨haX, haY⟩) b (Finset.mem_sdiff.mpr ⟨hbY, hbX⟩) hab
    have h1 := hmin _ _ hcand (fun x hx => Finset.mem_inter.mpr ⟨hTX hx,
      hX' (Finset.mem_inter.mpr ⟨hTX hx, (Finset.mem_inter.mp hx).1⟩)⟩)
      (fun x hx => Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (hNY hx),
        Finset.mem_union_right _ hx⟩)
    have hsub : (X ∩ X') ∩ ((Y ∪ Y') ∩ U) ⊆ X' ∩ Y' := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_union] at hx
      obtain ⟨⟨hxX, hxX'⟩, hxY | hxY', _⟩ := hx
      · exact Finset.mem_inter.mpr ⟨hxX', hY' (Finset.mem_inter.mpr ⟨hxX, hxY⟩)⟩
      · exact Finset.mem_inter.mpr ⟨hxX', hxY'⟩
    exact h1.trans (Finset.card_le_card hsub)

/-! ## The invariant of the decomposition -/

/-- The invariant of the decomposition in the proof of Lemma 15.12: `starTD r ls` is a tree
decomposition of `G`, its leaves have fewer than `s` vertices, and its adhesions fewer than
`k`. -/
def StarInv (G : Graph) (s k : ℕ) (r : List ℕ) (ls : List (List ℕ)) : Prop :=
  (starTD r ls).IsTreeDecomposition G ∧ (∀ i < ls.length, (ls.getD i []).toFinset.card < s) ∧
    ∀ i < ls.length, (r.toFinset ∩ (ls.getD i []).toFinset).card < k

lemma starTD.bag_root {r : List ℕ} {ls : List (List ℕ)} :
    (starTD r ls).bag (starTD.root r ls) = r.toFinset :=
  starTD.bag_zero

lemma starTD.bag_of_ne_zero {r : List ℕ} {ls : List (List ℕ)} {t : Fin (starTD r ls).k}
    (ht : t.1 ≠ 0) : (starTD r ls).bag t = (ls.getD (t.1 - 1) []).toFinset ∧ t.1 - 1 < ls.length := by
  have h := lt_of_lt_of_eq t.2 starTD.k_eq
  refine ⟨?_, by omega⟩
  rw [show (t : ℕ) = t.1 - 1 + 1 by omega, starTD.bag_succ, Nat.add_sub_cancel]

lemma StarInv.adh {G : Graph} {s k : ℕ} {r : List ℕ} {ls : List (List ℕ)}
    (h : StarInv G s k r ls) :
    ∀ u v : Fin (starTD r ls).k, (starTD r ls).tree.Adj u v →
      ((starTD r ls).bag u ∩ (starTD r ls).bag v).card < k := by
  intro u v huv
  rcases starTD.adj_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨e, hi⟩ := starTD.bag_of_ne_zero h2
    rw [show (u : ℕ) = 0 from h1, starTD.bag_zero, e]
    exact h.2.2 _ hi
  · obtain ⟨e, hi⟩ := starTD.bag_of_ne_zero h2
    rw [show (v : ℕ) = 0 from h1, starTD.bag_zero, e, Finset.inter_comm]
    exact h.2.2 _ hi

/-- **The root is the big bag** (by Lemma 15.2): under the invariant, the root bag has at least
`2s` vertices. -/
lemma StarInv.two_mul_le_root {G : Graph} {s k : ℕ} {r : List ℕ} {ls : List (List ℕ)}
    (h : StarInv G s k r ls) (hs : k ≤ s) (hk : 1 ≤ k) (hunbr : G.IsUnbreakable s k)
    (hbig : (2 * s) ^ (k + 2) ≤ G.n) : 2 * s ≤ r.toFinset.card := by
  obtain ⟨t, ht, _⟩ := TreeDecomp.existsUnique_bag_ge_two_mul hs hk h.1 hunbr hbig h.adh
  by_cases h0 : t.1 = 0
  · rwa [show (t : ℕ) = 0 from h0, starTD.bag_zero] at ht
  · obtain ⟨e, hi⟩ := starTD.bag_of_ne_zero h0
    rw [e] at ht
    have := h.2.1 _ hi
    omega

/-- The trivial decomposition with one bag `V(G)` satisfies the invariant. -/
lemma starInv_init {G : Graph} (hG : G.IsValid) (hn : 0 < G.n) (s k : ℕ) :
    StarInv G s k (List.range G.n) [] := by
  refine ⟨starTD.isTreeDecomposition hn (fun v hv => List.mem_range.mp hv)
    (fun i hi => absurd hi (by simp)) (fun v hv => Or.inl (List.mem_range.mpr hv))
    (fun e he => Or.inl ⟨List.mem_range.mpr (hG e he).1, List.mem_range.mpr (hG e he).2⟩)
    (fun v i hi => absurd hi (by simp)), fun i hi => absurd hi (by simp),
    fun i hi => absurd hi (by simp)⟩

/-- **One refinement keeps the invariant** (Korhonen, proof of Lemma 15.12, by Lemmas 15.18,
15.19 and 15.20). Let `(N[C], V(G) \ C, t, t)` be a well-structured witness, `(X, Y)` a minimum
cut of `G[N[C]]` between `bag(t)` and `N(C)`, and `(r', ls')` the refinement with
`(X, V(G) \ (X \ Y))`. Then `(r', ls')` satisfies the invariant and its root bag is smaller. -/
theorem StarInv.refine {G : Graph} (hG : G.IsValid) (hn : 0 < G.n) {s k : ℕ} {r : List ℕ}
    {ls : List (List ℕ)} (h : StarInv G s k r ls) {C X Y : Finset ℕ}
    (hw : (starTD r ls).IsWellStructured G s k (starTD.root r ls) (C ∪ G.setNbr C)
      (Finset.range G.n \ C))
    (hcut : IsMinLinkCut G r.toFinset C X Y) {r' : List ℕ} {ls' : List (List ℕ)}
    (hR : IsStarRefinement r ls X (Finset.range G.n \ (X \ Y)) r' ls') :
    StarInv G s k r' ls' ∧ r'.toFinset.card < r.toFinset.card := by
  have hC : C ⊆ Finset.range G.n := fun x hx => by
    rw [← hw.1.1.1]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  rw [← starTD.bag_root (ls := ls)] at hcut
  obtain ⟨hXU, hinter, hwit, hlink⟩ := aLinked_of_minLinkCut hG hC hw.1 hcut
  rw [starTD.bag_root] at hlink
  refine ⟨⟨starTD.refine_isTreeDecomposition hG hn h.1 hwit.1 hR, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [hR.2.1] at hi
    by_cases hiL : i < ls.length
    · rw [hR.2.2.1 i hiL]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) (h.2.1 i hiL)
    · obtain rfl : i = ls.length := by omega
      rw [hR.2.2.2]
      exact lt_of_le_of_lt (Finset.card_le_card hXU) hw.2.1
  · exact starTD.refine_adh_lt h.1 hwit.1 hlink hwit.2.1 h.2.2 hR
  · have h3 := hwit.2.2.1
    rw [starTD.bag_root] at h3
    exact starTD.refine_card_lt hR h3

/-! ## The invariant of the queue -/

/-- The invariant of the queue in the proof of Lemma 15.12: every well-structured witness
`(A, B, t, t)` at the root has a vertex of `Q` in `A`. -/
def WSQueue (G : Graph) (s k : ℕ) (r : List ℕ) (ls : List (List ℕ)) (Q : List ℕ) : Prop :=
  ∀ A B, (starTD r ls).IsWellStructured G s k (starTD.root r ls) A B → ∃ v ∈ Q, v ∈ A

/-- A queue that holds all vertices of degree `< s` satisfies the invariant, because a
well-structured witness has a vertex of `A \ B ⊆ L`. -/
lemma wsQueue_init {G : Graph} {s k : ℕ} {r : List ℕ} {ls : List (List ℕ)} {Q : List ℕ}
    (hQ : ∀ v ∈ G.lowDeg s, v ∈ Q) : WSQueue G s k r ls Q := by
  intro A B hw
  obtain ⟨v, hv⟩ := hw.2.2.2.1
  exact ⟨v, hQ v (hw.2.2.1 hv), (Finset.mem_sdiff.mp hv).1⟩

/-- Popping a vertex `v` that lies in no well-structured witness keeps the invariant. -/
lemma wsQueue_pop {G : Graph} {s k : ℕ} {r : List ℕ} {ls : List (List ℕ)} {v : ℕ} {Q : List ℕ}
    (hQ : WSQueue G s k r ls (v :: Q))
    (hv : ∀ A B, (starTD r ls).IsWellStructured G s k (starTD.root r ls) A B → v ∉ A) :
    WSQueue G s k r ls Q := by
  intro A B hw
  obtain ⟨u, hu, huA⟩ := hQ A B hw
  rcases List.mem_cons.mp hu with rfl | hu
  · exact absurd huA (hv A B hw)
  · exact ⟨u, hu, huA⟩

/-- A separation `(A, B)` with `|A| < s ≤ |X|` has `|A ∩ B| < |X ∩ B|`. -/
lemma card_inter_lt_of_card_lt {G : Graph} {A B X : Finset ℕ} {s : ℕ}
    (hsep : G.IsSeparation A B) (hX : X ⊆ Finset.range G.n) (hXs : s ≤ X.card)
    (hA : A.card < s) : (A ∩ B).card < (X ∩ B).card := by
  have h1 : X \ B ⊆ A \ B := fun x hx => by
    obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
    have : x ∈ A ∪ B := hsep.1 ▸ hX hxX
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp this).resolve_right hxB, hxB⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_inter_add_card_sdiff X B
  have h4 := Finset.card_sdiff_add_card_inter A B
  omega

/-- **A refinement keeps the invariant of the queue** when the low-degree vertices of the new
leaf `A'` are added to the queue (Korhonen, proof of Lemma 15.12: "We add all vertices in `A`
with degree `< s` to `Q`"). A witness of the new decomposition that avoids the new queue meets
`A'` only in vertices of degree `≥ s`, which are in both root bags by Lemma 15.14, so it is a
witness of the old decomposition too. -/
theorem wsQueue_refine {G : Graph} {s k : ℕ} (hs : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) {r : List ℕ}
    {ls : List (List ℕ)} (h : StarInv G s k r ls) {A' B' : Finset ℕ} {r' : List ℕ}
    {ls' : List (List ℕ)} (hR : IsStarRefinement r ls A' B' r' ls') (h' : StarInv G s k r' ls')
    {Q Q' : List ℕ} (hQ : WSQueue G s k r ls Q) (hQQ : ∀ x ∈ Q, x ∈ Q')
    (hA'Q : ∀ x ∈ A', x ∈ G.lowDeg s → x ∈ Q') : WSQueue G s k r' ls' Q' := by
  intro A B hw
  by_contra hno
  push Not at hno
  have hroot := h.two_mul_le_root hs hk hunbr hbig
  have hroot' := h'.two_mul_le_root hs hk hunbr hbig
  obtain ⟨⟨hsep, hord, hX, _, _⟩, hAs, hrest⟩ := hw
  rw [starTD.bag_root] at hX
  have hAn : ∀ x ∈ A, x < G.n := fun x hx => Finset.mem_range.mp
    (hsep.1 ▸ Finset.mem_union_left B hx)
  have hsame : r.toFinset ∩ A = r'.toFinset ∩ A := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxr, hxA⟩
      refine ⟨?_, hxA⟩
      by_cases hxA' : x ∈ A'
      · have hxL : x ∉ G.lowDeg s := fun hL => hno x (hA'Q x hxA' hL) hxA
        have hdeg : s ≤ (G.nbrFinset x).card := by
          by_contra hd
          exact hxL (Graph.mem_lowDeg.mpr ⟨hAn x hxA, by omega⟩)
        have := TreeDecomp.highDeg_mem_largeBag h'.1 hunbr h'.adh
          (t := starTD.root r' ls') (by rw [starTD.bag_root]; omega) (hAn x hxA) hdeg
        rwa [starTD.bag_root] at this
      · rw [hR.1]
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxr, hxA'⟩)
    · rintro ⟨hxr, hxA⟩
      refine ⟨?_, hxA⟩
      by_cases hxA' : x ∈ A'
      · have hxL : x ∉ G.lowDeg s := fun hL => hno x (hA'Q x hxA' hL) hxA
        have hdeg : s ≤ (G.nbrFinset x).card := by
          by_contra hd
          exact hxL (Graph.mem_lowDeg.mpr ⟨hAn x hxA, by omega⟩)
        have := TreeDecomp.highDeg_mem_largeBag h.1 hunbr h.adh
          (t := starTD.root r ls) (by rw [starTD.bag_root]; omega) (hAn x hxA) hdeg
        rwa [starTD.bag_root] at this
      · rw [hR.1] at hxr
        rcases Finset.mem_union.mp hxr with h1 | h1
        · exact (Finset.mem_sdiff.mp h1).1
        · exact absurd (Finset.mem_inter.mp h1).1 hxA'
  have hrn : r.toFinset ⊆ Finset.range G.n := fun x hx =>
    Finset.mem_range.mpr (starTD.sub_root h.1 (List.mem_toFinset.mp hx))
  have hw0 : (starTD r ls).IsWellStructured G s k (starTD.root r ls) A B := by
    refine ⟨⟨hsep, hord, ?_, ?_, fun S hS => absurd hS (TreeDecomp.not_isPathAdhesion_self _ _ S)⟩,
      hAs, hrest⟩
    · rw [starTD.bag_root, hsame]; exact hX
    · rw [starTD.bag_root]
      exact card_inter_lt_of_card_lt hsep hrn (by omega) hAs
  obtain ⟨v, hv, hvA⟩ := hQ A B hw0
  exact hno v (hQQ v hv) hvA

/-- **The end of the loop.** When the queue is empty, the decomposition is big-star-`k`-lean:
by Lemma 15.15 every non-`k`-lean-witness at the root gives a well-structured one, and the
empty queue meets none. -/
theorem isBigStarLean_of_wsQueue_nil {G : Graph} {s k : ℕ} (hs : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) {r : List ℕ}
    {ls : List (List ℕ)} (h : StarInv G s k r ls) (hQ : WSQueue G s k r ls []) :
    (starTD r ls).IsBigStarLean G s k (starTD.root r ls) := by
  have hroot := h.two_mul_le_root hs hk hunbr hbig
  refine ⟨h.1, ?_, h.adh, ?_, ?_⟩
  · intro x hx
    have hx0 : x.1 ≠ 0 := fun h0 => hx (Fin.ext h0)
    refine ⟨starTD.root r ls, starTD.adj_iff.mpr (Or.inr ⟨rfl, hx0⟩), fun y hy => ?_⟩
    rcases starTD.adj_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hx0
    · exact Fin.ext h1
  · intro x hx
    have hx0 : x.1 ≠ 0 := fun h0 => hx (Fin.ext h0)
    obtain ⟨e, hi⟩ := starTD.bag_of_ne_zero hx0
    rw [e]
    exact h.2.1 _ hi
  · rintro ⟨A, B, hw⟩
    obtain ⟨A', B', hws⟩ := TreeDecomp.exists_isWellStructured h.1 hunbr h.adh
      (t := starTD.root r ls) (by rw [starTD.bag_root]; omega) ⟨A, B, hw⟩
    obtain ⟨v, hv, _⟩ := hQ A' B' hws
    exact absurd hv (List.not_mem_nil)

end MinorDecomp
