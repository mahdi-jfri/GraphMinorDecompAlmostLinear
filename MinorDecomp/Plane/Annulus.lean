module

public import MinorDecomp.Plane.NonAlternating
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.6: Adding a society across a plane annulus

This file formalizes **Lemma 8.6 (Adding a society across a plane annulus)** from Section 8
("Interval cuts across a plane annulus") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> **Lemma 8.6.** Let `P` be a plane graph between an outer cyclic list `O` and an inner cyclic list
> `I` on their respective boundary circles, whose open outside and inside disks are disjoint. The
> circles may touch at vertices. Attach a society `(H, I)` of depth `d` in the inner disk, meeting
> `P` only on `I`. For any interval partition `A, B` of `O` and any `A–B` cut `S` in `P`, there is
> a vertex set `T` of `H` of size at most `d` such that `S ∪ T` separates `A, B` in `P ∪ H`. In
> particular, `λ_{P ∪ H}(A, B) ≤ λ_P(A, B) + d`. The inequality applies the asserted extension to a
> minimum cut in `P`; the proof constructs its at most `d` additional vertices by separating two
> intervals on the inner circle.

## Formal representation (`PlaneAnnulus`)

The plane graph `P` between the outer list `O` and inner list `I` is represented by a valid sphere
`NodeMap` (`map.IsValid`, `map.eulerChar = 2`) with two distinct faces `outer` and `inner`
(`¬ map.SameFace outer inner`), around which `O` and `I` appear (`map.AppearsAround outer O` and
`map.AppearsAround inner I`), and in which every edge of `P` is realized as an edge between its
labeled endpoints (`P_drawn`). The two faces are distinct (representing disjoint open outside and
inside disks), while `O` and `I` are free to share vertices (the boundary circles may touch at
vertices). The attached society `(H, I)` meets `P` only on `I` in the sense (`meet_only_I`) that
any vertex incident to an edge of `H` and either in `O` or incident to an edge of `P` belongs to
`I`; this allows `P` and `H` to share an ambient vertex range `0, …, G.n - 1` (as in
`Cell.toSociety` for renditions).

## Main definitions and results

* `Graph.union P H`: the edge-union graph `⟨max P.n H.n, P.edges ++ H.edges⟩`.
* `PlaneAnnulus P H O I`: the formal data and hypotheses of Lemma 8.6.
* `lemma_8_6_cut`: given `PlaneAnnulus P H O I`, `IsIntervalPartition O A B`, and
  `P.SeparatesComponents A B S`, constructs `T ⊆ Finset.range H.n` with
  `T.card ≤ (Society.mk H I).depth` such that `(P.union H).SeparatesComponents A B (S ∪ T)`.
* `lemma_8_6`: `(P.union H).minCut A B ≤ P.minCut A B + (Society.mk H I).depth`.
-/

namespace MinorDecomp

/-! ## Graph union and transfer lemmas -/

@[expose] public section

/-- The union of two graphs `P` and `H` on vertex set `{0, …, max P.n H.n - 1}` with the
concatenation of their edge lists. -/
def Graph.union (P H : Graph) : Graph where
  n := max P.n H.n
  edges := P.edges ++ H.edges

/-- A plane graph `P` in the annulus between an outer cyclic list `O` and an inner cyclic list `I`,
with an attached society `(H, I)` meeting `P` only on `I` (Lemma 8.6). -/
structure PlaneAnnulus (P H : Graph) (O I : List ℕ) where
  /-- `P` is a valid graph. -/
  P_valid : P.IsValid
  /-- `H` is a valid graph. -/
  H_valid : H.IsValid
  /-- The outer cyclic list `O` has no duplicates. -/
  O_nodup : O.Nodup
  /-- Every vertex of `O` is a vertex of `P`. -/
  O_lt : ∀ v ∈ O, v < P.n
  /-- The inner cyclic list `I` has no duplicates. -/
  I_nodup : I.Nodup
  /-- Every vertex of `I` is a vertex of `H`. -/
  I_lt : ∀ v ∈ I, v < H.n
  /-- The sphere map in which `P` is embedded between the faces `outer` and `inner`. -/
  map : NodeMap
  /-- `map` is a valid `NodeMap`. -/
  map_valid : map.IsValid
  /-- `map` embeds in the sphere (`eulerChar = 2`). -/
  map_sphere : map.eulerChar = 2
  /-- A flag of the outside disk face. -/
  outer : Fin map.F
  /-- A flag of the inside disk face. -/
  inner : Fin map.F
  /-- The open outside and inside disks are disjoint (distinct faces of `map`). -/
  faces_ne : ¬ map.SameFace outer inner
  /-- `O` appears in cyclic order around `outer`. -/
  outer_order : map.AppearsAround outer O
  /-- `I` appears in cyclic order around `inner`. -/
  inner_order : map.AppearsAround inner I
  /-- Every edge of `P` is drawn as an edge of `map` between its labeled endpoints. -/
  P_drawn : ∀ u v, P.adj.Adj u v →
    ∃ z : Fin map.F, map.lab z = some u ∧ map.lab (map.t0 z) = some v
  /-- The society `(H, I)` meets `P` (and `O`) only on `I`: any vertex incident to an edge of `H`
  that also lies in `O` or is incident to an edge of `P` belongs to `I`. -/
  meet_only_I : ∀ v, (∃ u, H.adj.Adj v u) → (v ∈ O ∨ ∃ u, P.adj.Adj v u) → v ∈ I

end

public section

/-- Adjacency in `P.union H` is the disjunction of adjacency in `P` and adjacency in `H`. -/
theorem Graph.union_adj_iff (P H : Graph) (u v : ℕ) :
    (P.union H).adj.Adj u v ↔ P.adj.Adj u v ∨ H.adj.Adj u v := by
  simp only [Graph.adj, Graph.union, List.mem_append]
  constructor
  · rintro ⟨hne, e, he | he, hJ⟩
    · exact Or.inl ⟨hne, e, he, hJ⟩
    · exact Or.inr ⟨hne, e, he, hJ⟩
  · rintro (⟨hne, e, he, hJ⟩ | ⟨hne, e, he, hJ⟩)
    · exact ⟨hne, e, Or.inl he, hJ⟩
    · exact ⟨hne, e, Or.inr he, hJ⟩

/-- `SeparatesComponents` depends only on `G.n` and `G.adj`. -/
theorem Graph.separatesComponents_iff_of_adj_eq {G₁ G₂ : Graph}
    (hn : G₁.n = G₂.n) (hadj : G₁.adj = G₂.adj) (A B S : Finset ℕ) :
    G₁.SeparatesComponents A B S ↔ G₂.SeparatesComponents A B S := by
  rcases G₁ with ⟨n₁, e₁⟩
  rcases G₂ with ⟨n₂, e₂⟩
  dsimp only at hn hadj
  subst hn
  simp only [Graph.SeparatesComponents, hadj]

/-- `minCut` depends only on `G.n` and `G.adj`. -/
theorem Graph.minCut_eq_of_adj_eq {G₁ G₂ : Graph}
    (hn : G₁.n = G₂.n) (hadj : G₁.adj = G₂.adj) (A B : Finset ℕ) :
    G₁.minCut A B = G₂.minCut A B := by
  unfold Graph.minCut
  simp_rw [Graph.separatesComponents_iff_of_adj_eq hn hadj]

end

public section

end

/-! ## Cyclic open-gap lemma -/

/-- Given a `Nodup` list `I` and two disjoint nonempty subsets `I_A, I_B ⊆ I.toFinset` whose pairs
never cross on `I`, there is an interval partition `IsIntervalPartition I G_open G_comp` such that
`I_A ⊆ G_comp`, `I_B ⊆ G_open`, and either `G_comp = I_A` (when `I_A.card = 1`) or there exist
distinct `a₁, a₂ ∈ I_A` such that every `c₁ ∈ G_open` and `c₂ ∈ G_comp \ I_A` satisfy
`Crosses I a₁ a₂ c₁ c₂`. -/
private theorem exists_open_gap {I : List ℕ} (hI_nd : I.Nodup) {I_A I_B : Finset ℕ}
    (hA_sub : I_A ⊆ I.toFinset) (hB_sub : I_B ⊆ I.toFinset)
    (hdisj : Disjoint I_A I_B) (hA_ne : I_A.Nonempty) (hB_ne : I_B.Nonempty)
    (hnocross : ∀ a₁ ∈ I_A, ∀ a₂ ∈ I_A, a₁ ≠ a₂ → ∀ b₁ ∈ I_B, ∀ b₂ ∈ I_B, ¬ Crosses I a₁ a₂ b₁ b₂) :
    ∃ G_open G_comp : Finset ℕ,
      IsIntervalPartition I G_open G_comp ∧
      I_A ⊆ G_comp ∧ I_B ⊆ G_open ∧
      (G_comp = I_A ∨
        ∃ a₁ ∈ I_A, ∃ a₂ ∈ I_A, a₁ ≠ a₂ ∧
          ∀ c₁ ∈ G_open, ∀ c₂ ∈ G_comp, c₂ ∉ I_A → Crosses I a₁ a₂ c₁ c₂) := by
  classical
  have hI_pos : 0 < I.length := by
    rcases hA_ne with ⟨a₀, ha₀⟩
    exact List.length_pos_of_mem (List.mem_toFinset.mp (hA_sub ha₀))
  by_cases hcard1 : I_A.card = 1
  · rcases Finset.card_eq_one.mp hcard1 with ⟨a₀, hIA_eq⟩
    have ha₀_mem : a₀ ∈ I := List.mem_toFinset.mp (hA_sub (by simp [hIA_eq]))
    let r := I.idxOf a₀
    have hr : r < I.length := List.idxOf_lt_length_iff.mpr ha₀_mem
    let I' := I.rotate r
    have hI'_len : I'.length = I.length := List.length_rotate I r
    have hI'_nd : I'.Nodup := List.nodup_rotate.mpr hI_nd
    have hI'_0 : I'[0]'(by omega) = a₀ := by
      simp only [I', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr, r]
      exact List.getElem_idxOf hr
    let G_comp : Finset ℕ := {a₀}
    let G_open : Finset ℕ := I.toFinset \ {a₀}
    have hGcomp_seg : IsSegment I (G_comp : Set ℕ) := by
      have hset : (G_comp : Set ℕ) = {v | ∃ j < 1, I'.getD ((0 + j) % I.length) 0 = v} := by
        ext v
        simp only [G_comp, Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl
          refine ⟨0, by omega, ?_⟩
          rw [Nat.add_zero, Nat.zero_mod, List.getD_eq_getElem _ _ (by omega : 0 < I'.length), hI'_0]
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = 0 := by omega
          subst hj0
          rw [Nat.add_zero, Nat.zero_mod, List.getD_eq_getElem _ _ (by omega : 0 < I'.length), hI'_0]
      rw [hset]
      exact isSegment_slice_rotate r 0 1 (by omega)
    have hGopen_seg : IsSegment I (G_open : Set ℕ) := by
      have hset : (G_open : Set ℕ) =
          {v | ∃ j < I.length - 1, I'.getD ((1 + j) % I.length) 0 = v} := by
        ext v
        simp only [G_open, Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset,
          Finset.mem_singleton, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hvI, hne⟩
          have hvI' : v ∈ I' := List.mem_rotate.mpr hvI
          rcases List.mem_iff_getElem.mp hvI' with ⟨k, hk, rfl⟩
          have hk0 : k ≠ 0 := fun h0 => hne (by subst h0; exact hI'_0)
          refine ⟨k - 1, by omega, ?_⟩
          have hidx : (1 + (k - 1)) % I.length = k := by
            rw [show 1 + (k - 1) = k by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hidx, List.getD_eq_getElem _ _ hk]
        · rintro ⟨j, hj, rfl⟩
          have hlt : 1 + j < I'.length := by omega
          have hmod : (1 + j) % I.length = 1 + j := Nat.mod_eq_of_lt (by omega)
          rw [hmod, List.getD_eq_getElem _ _ hlt]
          refine ⟨List.mem_rotate.mp (List.getElem_mem hlt), fun heq => ?_⟩
          rw [← hI'_0] at heq
          have := (List.Nodup.getElem_inj_iff hI'_nd).mp heq
          omega
      rw [hset]
      exact isSegment_slice_rotate r 1 (I.length - 1) (by omega)
    have hB_sub_open : I_B ⊆ G_open := by
      intro b hb
      exact Finset.mem_sdiff.mpr ⟨hB_sub hb, fun h =>
        Finset.disjoint_left.mp hdisj (by rw [hIA_eq]; exact h) hb⟩
    rcases hB_ne with ⟨b₀, hb₀⟩
    refine ⟨G_open, G_comp, ⟨hGopen_seg, hGcomp_seg, ⟨b₀, hB_sub_open hb₀⟩, ⟨a₀, by simp [G_comp]⟩,
      Finset.sdiff_disjoint, ?_⟩, by rw [hIA_eq], hB_sub_open, Or.inl hIA_eq.symm⟩
    ext v
    simp only [G_open, G_comp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hv : v = a₀
    · subst hv; simp [ha₀_mem]
    · simp [hv]
  · -- Case `2 ≤ I_A.card`: rotate `b₀ ∈ I_B` to index `0`!
    have hcard_ge : 2 ≤ I_A.card := by
      have := Finset.Nonempty.card_pos hA_ne; omega
    rcases hB_ne with ⟨b₀, hb₀⟩
    have hb₀_mem : b₀ ∈ I := List.mem_toFinset.mp (hB_sub hb₀)
    let r := I.idxOf b₀
    have hr : r < I.length := List.idxOf_lt_length_iff.mpr hb₀_mem
    let I' := I.rotate r
    have hI'_len : I'.length = I.length := List.length_rotate I r
    have hI'_nd : I'.Nodup := List.nodup_rotate.mpr hI_nd
    have hI'_0 : I'[0]'(by omega) = b₀ := by
      simp only [I', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr, r]
      exact List.getElem_idxOf hr
    have hI'_sub : CyclicSublist I' I :=
      CyclicSublist.of_rotate (CyclicSublist.of_sublist (List.Sublist.refl I'))
    let S_idx : Finset ℕ := I_A.image (fun a => I'.idxOf a)
    have hS_ne : S_idx.Nonempty := hA_ne.image _
    have hS_card : 2 ≤ S_idx.card := by
      have hinj : Set.InjOn (fun a => I'.idxOf a) (I_A : Set ℕ) := by
        intro x hx y hy hxy
        have hx' : x ∈ I' := List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub hx))
        have hy' : y ∈ I' := List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub hy))
        have h1 : I'[I'.idxOf x]'(List.idxOf_lt_length_iff.mpr hx') = x := List.getElem_idxOf _
        have h2 : I'[I'.idxOf y]'(List.idxOf_lt_length_iff.mpr hy') = y := List.getElem_idxOf _
        rw [← h1, ← h2]; congr 1
      rw [Finset.card_image_of_injOn hinj]; exact hcard_ge
    let m₁ := S_idx.min' hS_ne
    let m₂ := S_idx.max' hS_ne
    have hm₁_mem : m₁ ∈ S_idx := Finset.min'_mem S_idx hS_ne
    have hm₂_mem : m₂ ∈ S_idx := Finset.max'_mem S_idx hS_ne
    have hm₁_lt_m₂ : m₁ < m₂ := by
      have hle : m₁ ≤ m₂ := Finset.min'_le S_idx m₂ hm₂_mem
      have hne : m₁ ≠ m₂ := by
        intro heq
        have hsub : S_idx ⊆ {m₁} := fun k hk => by
          rw [Finset.mem_singleton]
          have h1 := Finset.min'_le S_idx k hk
          have h2 := Finset.le_max' S_idx k hk
          omega
        have := Finset.card_le_card hsub
        simp at this; omega
      omega
    have hm₁_pos : 0 < m₁ := by
      rcases Finset.mem_image.mp hm₁_mem with ⟨a₁, ha₁, ha₁_idx⟩
      by_contra h0
      have hm0 : m₁ = 0 := by omega
      rw [hm0] at ha₁_idx
      have ha₁' : a₁ ∈ I' := List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub ha₁))
      have hget : I'[0]'(by omega) = a₁ := by
        have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₁')
        simpa [ha₁_idx] using this
      have hab : a₁ = b₀ := hget.symm.trans hI'_0
      exact Finset.disjoint_left.mp hdisj ha₁ (hab ▸ hb₀)
    have hm₂_lt : m₂ < I'.length := by
      rcases Finset.mem_image.mp hm₂_mem with ⟨a₂, ha₂, ha₂_idx⟩
      rw [← ha₂_idx]
      exact List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub ha₂)))
    let a₁ := I'[m₁]'(by omega)
    let a₂ := I'[m₂]'hm₂_lt
    have ha₁_mem : a₁ ∈ I_A := by
      rcases Finset.mem_image.mp hm₁_mem with ⟨x, hx, hx_idx⟩
      have hx' : x ∈ I' := List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub hx))
      have hget : I'[I'.idxOf x]'(List.idxOf_lt_length_iff.mpr hx') = x := List.getElem_idxOf _
      have heq : a₁ = x := by dsimp only [a₁]; simpa [hx_idx] using hget
      exact heq ▸ hx
    have ha₂_mem : a₂ ∈ I_A := by
      rcases Finset.mem_image.mp hm₂_mem with ⟨x, hx, hx_idx⟩
      have hx' : x ∈ I' := List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub hx))
      have hget : I'[I'.idxOf x]'(List.idxOf_lt_length_iff.mpr hx') = x := List.getElem_idxOf _
      have heq : a₂ = x := by dsimp only [a₂]; simpa [hx_idx] using hget
      exact heq ▸ hx
    have ha₁_idx : I'.idxOf a₁ = m₁ := List.Nodup.idxOf_getElem hI'_nd m₁ (by omega)
    have ha₂_idx : I'.idxOf a₂ = m₂ := List.Nodup.idxOf_getElem hI'_nd m₂ hm₂_lt
    have ha_ne : a₁ ≠ a₂ := fun h => by
      have := congrArg (fun x => I'.idxOf x) h
      rw [ha₁_idx, ha₂_idx] at this; omega
    -- Define `G_comp = {v ∈ I | m₁ ≤ I'.idxOf v ≤ m₂}` and `G_open = I.toFinset \ G_comp`.
    let G_comp : Finset ℕ := I.toFinset.filter fun v => m₁ ≤ I'.idxOf v ∧ I'.idxOf v ≤ m₂
    let G_open : Finset ℕ := I.toFinset \ G_comp
    have hmem_Gcomp : ∀ v, v ∈ G_comp ↔ v ∈ I ∧ m₁ ≤ I'.idxOf v ∧ I'.idxOf v ≤ m₂ := by
      intro v; simp [G_comp]
    have hmem_Gopen : ∀ v, v ∈ G_open ↔ v ∈ I ∧ (I'.idxOf v < m₁ ∨ m₂ < I'.idxOf v) := by
      intro v
      simp only [G_open, G_comp, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_filter, not_and]
      constructor
      · rintro ⟨hvI, hnot⟩
        refine ⟨hvI, ?_⟩
        by_contra h
        push Not at h
        exact hnot hvI h.1 h.2
      · rintro ⟨hvI, h⟩
        exact ⟨hvI, fun _ h2 => by omega⟩
    -- Helper: crossing criterion in `I'`.
    have hcross_of_idx : ∀ c₁ c₂, c₁ ∈ G_open → c₂ ∈ G_comp → c₂ ≠ a₁ → c₂ ≠ a₂ →
        Crosses I a₁ a₂ c₁ c₂ := by
      intro c₁ c₂ hc₁ hc₂ hne1 hne2
      rw [hmem_Gopen] at hc₁
      rw [hmem_Gcomp] at hc₂
      have hc₂_lt1 : m₁ < I'.idxOf c₂ := by
        have hne_i : I'.idxOf c₂ ≠ m₁ := fun h => hne1 (by
          have h2' : c₂ ∈ I' := List.mem_rotate.mpr hc₂.1
          have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2')
          dsimp only [a₁]; rw [← hget]; congr 1)
        omega
      have hc₂_lt2 : I'.idxOf c₂ < m₂ := by
        have hne_i : I'.idxOf c₂ ≠ m₂ := fun h => hne2 (by
          have h2' : c₂ ∈ I' := List.mem_rotate.mpr hc₂.1
          have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h2')
          dsimp only [a₂]; rw [← hget]; congr 1)
        omega
      have hcr' : Crosses I' a₁ a₂ c₁ c₂ := by
        right
        unfold CyclicBetween
        rw [ha₁_idx, ha₂_idx]
        have hnot21 : ¬ m₂ < m₁ := by omega
        simp only [hm₁_lt_m₂, hnot21, ↓reduceIte]
        exact ⟨⟨hc₂_lt1, hc₂_lt2⟩, hc₁.2.symm⟩
      exact (Crosses.cyclicSublist_iff hI_nd hI'_sub
        (List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub ha₁_mem)))
        (List.mem_rotate.mpr (List.mem_toFinset.mp (hA_sub ha₂_mem)))
        (List.mem_rotate.mpr hc₁.1) (List.mem_rotate.mpr hc₂.1)).mp hcr'
    have hIA_sub : I_A ⊆ G_comp := by
      intro a ha
      rw [hmem_Gcomp]
      have ha_idx : I'.idxOf a ∈ S_idx := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      exact ⟨List.mem_toFinset.mp (hA_sub ha),
        Finset.min'_le S_idx _ ha_idx, Finset.le_max' S_idx _ ha_idx⟩
    have hb₀_open : b₀ ∈ G_open := by
      rw [hmem_Gopen]
      refine ⟨hb₀_mem, Or.inl ?_⟩
      have hidx0 : I'.idxOf b₀ = 0 := by
        rw [← hI'_0]; exact List.Nodup.idxOf_getElem hI'_nd 0 (by omega)
      omega
    have hIB_sub : I_B ⊆ G_open := by
      intro b hb
      by_contra hnot
      have hb_comp : b ∈ G_comp := by
        have hbI : b ∈ I.toFinset := hB_sub hb
        by_contra hnc; exact hnot (Finset.mem_sdiff.mpr ⟨hbI, hnc⟩)
      have hne1 : b ≠ a₁ := fun h => Finset.disjoint_left.mp hdisj ha₁_mem (h ▸ hb)
      have hne2 : b ≠ a₂ := fun h => Finset.disjoint_left.mp hdisj ha₂_mem (h ▸ hb)
      exact hnocross a₁ ha₁_mem a₂ ha₂_mem ha_ne b₀ hb₀ b hb
        (hcross_of_idx b₀ b hb₀_open hb_comp hne1 hne2)
    have hGcomp_seg : IsSegment I (G_comp : Set ℕ) := by
      have hset : (G_comp : Set ℕ) =
          {v | ∃ j < m₂ - m₁ + 1, I'.getD ((m₁ + j) % I.length) 0 = v} := by
        ext v
        simp only [Finset.mem_coe, hmem_Gcomp, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hvI, h1, h2⟩
          have hvI' : v ∈ I' := List.mem_rotate.mpr hvI
          have hlt := List.idxOf_lt_length_iff.mpr hvI'
          refine ⟨I'.idxOf v - m₁, by omega, ?_⟩
          have hmod : (m₁ + (I'.idxOf v - m₁)) % I.length = I'.idxOf v := by
            rw [Nat.add_sub_of_le h1, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
        · rintro ⟨j, hj, rfl⟩
          have hlt : m₁ + j < I'.length := by omega
          have hmod : (m₁ + j) % I.length = m₁ + j := Nat.mod_eq_of_lt (by omega)
          rw [hmod, List.getD_eq_getElem _ _ hlt]
          have hidx := List.Nodup.idxOf_getElem hI'_nd (m₁ + j) hlt
          rw [hidx]
          exact ⟨List.mem_rotate.mp (List.getElem_mem hlt), by omega, by omega⟩
      rw [hset]
      exact isSegment_slice_rotate r m₁ (m₂ - m₁ + 1) (by omega)
    have hGopen_seg : IsSegment I (G_open : Set ℕ) := by
      let lenO := I.length - (m₂ - m₁ + 1)
      have hset : (G_open : Set ℕ) =
          {v | ∃ j < lenO, I'.getD ((m₂ + 1 + j) % I.length) 0 = v} := by
        ext v
        simp only [Finset.mem_coe, hmem_Gopen, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hvI, hlt1 | hgt2⟩
          · have hvI' : v ∈ I' := List.mem_rotate.mpr hvI
            have hlt := List.idxOf_lt_length_iff.mpr hvI'
            let j := I.length - m₂ - 1 + I'.idxOf v
            refine ⟨j, by omega, ?_⟩
            have hmod : (m₂ + 1 + j) % I.length = I'.idxOf v := by
              have hsum : m₂ + 1 + j = I'.idxOf v + I.length := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
          · have hvI' : v ∈ I' := List.mem_rotate.mpr hvI
            have hlt := List.idxOf_lt_length_iff.mpr hvI'
            let j := I'.idxOf v - (m₂ + 1)
            refine ⟨j, by omega, ?_⟩
            have hmod : (m₂ + 1 + j) % I.length = I'.idxOf v := by
              rw [show m₂ + 1 + j = I'.idxOf v by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
        · rintro ⟨j, hj, rfl⟩
          have hmod_lt : (m₂ + 1 + j) % I.length < I'.length := by
            rw [hI'_len]; exact Nat.mod_lt _ hI_pos
          rw [List.getD_eq_getElem _ _ hmod_lt]
          have hidx := List.Nodup.idxOf_getElem hI'_nd ((m₂ + 1 + j) % I.length) hmod_lt
          rw [hidx]
          refine ⟨List.mem_rotate.mp (List.getElem_mem hmod_lt), ?_⟩
          by_cases hwrap : m₂ + 1 + j < I.length
          · rw [Nat.mod_eq_of_lt hwrap]; right; omega
          · have hsub : (m₂ + 1 + j) % I.length = m₂ + 1 + j - I.length := by
              have hs : m₂ + 1 + j = (m₂ + 1 + j - I.length) + I.length := by omega
              conv_lhs => rw [hs]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]; left; omega
      rw [hset]
      exact isSegment_slice_rotate r (m₂ + 1) lenO (by omega)
    refine ⟨G_open, G_comp,
      ⟨hGopen_seg, hGcomp_seg, ⟨b₀, hb₀_open⟩, ⟨a₁, hIA_sub ha₁_mem⟩,
        Finset.sdiff_disjoint, ?_⟩,
      hIA_sub, hIB_sub, Or.inr ⟨a₁, ha₁_mem, a₂, ha₂_mem, ha_ne, fun c₁ hc₁ c₂ hc₂ hnotA =>
        hcross_of_idx c₁ c₂ hc₁ hc₂ (fun h => hnotA (h ▸ ha₁_mem)) (fun h => hnotA (h ▸ ha₂_mem))⟩⟩
    ext v
    simp only [G_open, Finset.mem_union, Finset.mem_sdiff]
    by_cases hv : v ∈ G_comp
    · simp only [hv, not_true_eq_false, and_false, false_or, true_iff]
      exact (Finset.mem_filter.mp hv).1
    · simp [hv]

/-! ## Proof of Lemma 8.6 -/

public section

/-- **Lemma 8.6 (Adding a society across a plane annulus)**, separator form (Section 8): given a
plane annulus `(P, H, O, I)`, an interval partition `A, B` of `O`, and an `A–B` cut `S` in `P`,
there exists `T ⊆ V(H)` of size at most `depth(H, I)` such that `S ∪ T` separates `A` and `B` in
`P ∪ H`. -/
theorem lemma_8_6_cut {P H : Graph} {O I : List ℕ} (hAnn : PlaneAnnulus P H O I)
    {A B S : Finset ℕ} (hpart : IsIntervalPartition O A B)
    (hS : P.SeparatesComponents A B S) :
    ∃ T : Finset ℕ, T ⊆ Finset.range H.n ∧ T.card ≤ (Society.mk H I).depth ∧
      (P.union H).SeparatesComponents A B (S ∪ T) := by
  classical
  let M := hAnn.map
  have hM := hAnn.map_valid
  -- Reachability in `P - S`.
  let ReachP (u v : ℕ) : Prop :=
    ∃ (hu : u < P.n ∧ u ∉ S) (hv : v < P.n ∧ v ∉ S),
      (P.adj.induce {w : ℕ | w < P.n ∧ w ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  have hRP_symm : ∀ {u v}, ReachP u v → ReachP v u := by
    rintro u v ⟨hu, hv, hr⟩; exact ⟨hv, hu, hr.symm⟩
  have hRP_trans : ∀ {u v w}, ReachP u v → ReachP v w → ReachP u w := by
    rintro u v w ⟨hu, hv, h1⟩ ⟨_, hw, h2⟩; exact ⟨hu, hw, h1.trans h2⟩
  have hRP_adj : ∀ {u v}, P.adj.Adj u v → u ∉ S → v ∉ S → ReachP u v := by
    intro u v huv huS hvS
    obtain ⟨hu_lt, hv_lt⟩ := hAnn.P_valid.adj_lt huv
    exact ⟨⟨hu_lt, huS⟩, ⟨hv_lt, hvS⟩, SimpleGraph.Adj.reachable huv⟩
  -- Lifting a walk in `P - S` to a walk in `M.toMap.graph` staying in `M.labVert K`.
  have hlift_walk : ∀ (K : Set ℕ) {u v : {x : ℕ | x < P.n ∧ x ∉ S}}
      (w : (P.adj.induce {x : ℕ | x < P.n ∧ x ∉ S}).Walk u v)
      (_hK : ∀ x ∈ w.support, x.1 ∈ K)
      {qu qv : Quot M.vStep}
      (hqu : ∃ z, Quot.mk M.vStep z = qu ∧ M.lab z = some u.1)
      (hqv : ∃ z, Quot.mk M.vStep z = qv ∧ M.lab z = some v.1),
      ∃ wM : M.toMap.graph.Walk qu qv, ∀ q ∈ wM.support, q ∈ M.labVert K := by
    intro K u v w
    induction w with
    | @nil a =>
      rintro hK qu qv ⟨zu, rfl, hlu⟩ ⟨zv, rfl, hlv⟩
      have hsame : Quot.mk M.vStep zu = Quot.mk M.vStep zv := hM.2.2 zu zv a.1 hlu hlv
      refine ⟨SimpleGraph.Walk.nil.copy rfl hsame, fun q hq => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hq
      have hqa : q = Quot.mk M.vStep zu := by simpa using hq
      subst hqa
      exact ⟨zu, rfl, a.1, hK a (SimpleGraph.Walk.start_mem_support _), hlu⟩
    | @cons a b c hab rest ih =>
      rintro hK qu qv ⟨zu, rfl, hlu⟩ hqv
      have hab_P : P.adj.Adj a.1 b.1 := hab
      obtain ⟨ze, hze1, hze2⟩ := hAnn.P_drawn a.1 b.1 hab_P
      have hzu_ze : Quot.mk M.vStep zu = Quot.mk M.vStep ze := hM.2.2 zu ze a.1 hlu hze1
      have hne_q : Quot.mk M.vStep zu ≠ Quot.mk M.vStep (M.t0 ze) := by
        intro heq
        have hlab_eq := hM.lab_eq_of_sameVertex (hzu_ze.symm.trans heq)
        rw [hze1, hze2] at hlab_eq
        exact hab_P.ne (Option.some.inj hlab_eq)
      have hadj_M : M.toMap.graph.Adj (Quot.mk M.vStep zu) (Quot.mk M.vStep (M.t0 ze)) :=
        hM.1.graph_adj_iff.mpr ⟨hne_q, ze, hzu_ze.symm, rfl⟩
      obtain ⟨wM, hwM⟩ := ih (fun x hx => hK x (List.mem_cons_of_mem a hx))
        ⟨M.t0 ze, rfl, hze2⟩ hqv
      refine ⟨SimpleGraph.Walk.cons hadj_M wM, fun q hq => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨zu, rfl, a.1, hK a (SimpleGraph.Walk.start_mem_support _), hlu⟩
      · exact hwM q hq
  -- Components `K_A` and `K_B` of `P - S` meeting `A \ S` and `B \ S`.
  let K_A : Set ℕ := {w | ∃ a ∈ A \ S, ReachP a w}
  let K_B : Set ℕ := {w | ∃ b ∈ B \ S, ReachP b w}
  have hA_sub_O : ∀ a ∈ A, a ∈ O := fun a ha =>
    List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B ha)
  have hB_sub_O : ∀ b ∈ B, b ∈ O := fun b hb =>
    List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hb)
  have hA_in_KA : ∀ a ∈ A \ S, a ∈ K_A := fun a ha => by
    have ha_lt : a < P.n := hAnn.O_lt a (hA_sub_O a (Finset.mem_sdiff.mp ha).1)
    exact ⟨a, ha, ⟨ha_lt, (Finset.mem_sdiff.mp ha).2⟩, ⟨ha_lt, (Finset.mem_sdiff.mp ha).2⟩, .refl _⟩
  have hB_in_KB : ∀ b ∈ B \ S, b ∈ K_B := fun b hb => by
    have hb_lt : b < P.n := hAnn.O_lt b (hB_sub_O b (Finset.mem_sdiff.mp hb).1)
    exact ⟨b, hb, ⟨hb_lt, (Finset.mem_sdiff.mp hb).2⟩, ⟨hb_lt, (Finset.mem_sdiff.mp hb).2⟩, .refl _⟩
  have hKA_KB_disj : Disjoint K_A K_B := by
    rw [Set.disjoint_left]
    rintro w ⟨a, ha, hRa⟩ ⟨b, hb, hRb⟩
    obtain ⟨ha_lt, hb_lt, hr⟩ := hRP_trans hRa (hRP_symm hRb)
    exact hS.2 a ha ha_lt.1 b hb hb_lt.1 hr
  let I_A : Finset ℕ := I.toFinset.filter fun v => v ∈ K_A
  let I_B : Finset ℕ := I.toFinset.filter fun v => v ∈ K_B
  have hIA_IB_disj : Disjoint I_A I_B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Set.disjoint_left.mp hKA_KB_disj (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  -- Helper: any vertex in `K_A` (resp. `K_B`) either lies in `O` or has an incident `P`-edge.
  have hKA_in_P : ∀ w ∈ K_A, w ∈ O ∨ ∃ u, P.adj.Adj w u := by
    rintro w ⟨a, ha, ha_in, hw_in, hr⟩
    obtain ⟨walk⟩ := hr
    cases walk with
    | nil => exact Or.inl (hA_sub_O w (Finset.mem_sdiff.mp ha).1)
    | @cons x y z hxy rest =>
      cases hrev : (SimpleGraph.Walk.cons hxy rest).reverse with
      | nil =>
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp at hlen
      | @cons p q r hpq _ =>
        exact Or.inr ⟨q.1, hpq⟩
  have hKB_in_P : ∀ w ∈ K_B, w ∈ O ∨ ∃ u, P.adj.Adj w u := by
    rintro w ⟨b, hb, hb_in, hw_in, hr⟩
    obtain ⟨walk⟩ := hr
    cases walk with
    | nil => exact Or.inl (hB_sub_O w (Finset.mem_sdiff.mp hb).1)
    | @cons x y z hxy rest =>
      cases hrev : (SimpleGraph.Walk.cons hxy rest).reverse with
      | nil =>
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp at hlen
      | @cons p q r hpq _ =>
        exact Or.inr ⟨q.1, hpq⟩
  -- Helper: a 2-coloring on `V(P ∪ H) \ U` preserved by edges yields `SeparatesComponents`.
  have hsep_of_col : ∀ (U : Finset ℕ) (Col : ℕ → Prop),
      U ⊆ Finset.range (P.union H).n →
      (∀ a ∈ A \ U, Col a) →
      (∀ b ∈ B \ U, ¬ Col b) →
      (∀ u v, (P.union H).adj.Adj u v → u ∉ U → v ∉ U → (Col u ↔ Col v)) →
      (P.union H).SeparatesComponents A B U := by
    intro U Col hU_sub hColA hColB hCol_adj
    refine ⟨hU_sub, fun a ha ha_lt b hb hb_lt hr => ?_⟩
    obtain ⟨walk⟩ := hr
    have hconst : ∀ {x y : {w : ℕ | w < (P.union H).n ∧ w ∉ U}}
        (w : ((P.union H).adj.induce {w : ℕ | w < (P.union H).n ∧ w ∉ U}).Walk x y),
        Col x.1 ↔ Col y.1 := by
      intro x y w
      induction w with
      | nil => exact Iff.rfl
      | @cons p q r hpq _ ih => exact (hCol_adj p.1 q.1 hpq p.2.2 q.2.2).trans ih
    exact hColB b hb ((hconst walk).mp (hColA a ha))
  -- Case 1: `I_A = ∅` or `I_B = ∅` — take `T = ∅`!
  by_cases hIA_empty : I_A = ∅
  · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
    rw [Finset.union_empty]
    refine hsep_of_col S (fun w => w ∈ K_A)
      (hS.1.trans (Finset.range_mono (le_max_left P.n H.n)))
      (fun a ha => hA_in_KA a ha)
      (fun b hb hKA => Set.disjoint_left.mp hKA_KB_disj hKA (hB_in_KB b hb)) ?_
    intro u v huv huS hvS
    rcases (Graph.union_adj_iff P H u v).mp huv with hP | hH
    · have hR := hRP_adj hP huS hvS
      exact ⟨fun ⟨a, ha, hr⟩ => ⟨a, ha, hRP_trans hr hR⟩,
        fun ⟨a, ha, hr⟩ => ⟨a, ha, hRP_trans hr (hRP_symm hR)⟩⟩
    · have hu_not : u ∉ K_A := fun huA => by
        have huI : u ∈ I := hAnn.meet_only_I u ⟨v, hH⟩ (hKA_in_P u huA)
        have hmem : u ∈ I_A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huI, huA⟩
        rw [hIA_empty] at hmem; simp at hmem
      have hv_not : v ∉ K_A := fun hvA => by
        have hvI : v ∈ I := hAnn.meet_only_I v ⟨u, hH.symm⟩ (hKA_in_P v hvA)
        have hmem : v ∈ I_A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvI, hvA⟩
        rw [hIA_empty] at hmem; simp at hmem
      simp [hu_not, hv_not]
  by_cases hIB_empty : I_B = ∅
  · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
    rw [Finset.union_empty]
    refine hsep_of_col S (fun w => w ∉ K_B)
      (hS.1.trans (Finset.range_mono (le_max_left P.n H.n)))
      (fun a ha hKB => Set.disjoint_left.mp hKA_KB_disj (hA_in_KA a ha) hKB)
      (fun b hb hnot => hnot (hB_in_KB b hb)) ?_
    intro u v huv huS hvS
    rcases (Graph.union_adj_iff P H u v).mp huv with hP | hH
    · have hR := hRP_adj hP huS hvS
      exact not_congr ⟨fun ⟨b, hb, hr⟩ => ⟨b, hb, hRP_trans hr hR⟩,
        fun ⟨b, hb, hr⟩ => ⟨b, hb, hRP_trans hr (hRP_symm hR)⟩⟩
    · have hu_not : u ∉ K_B := fun huB => by
        have huI : u ∈ I := hAnn.meet_only_I u ⟨v, hH⟩ (hKB_in_P u huB)
        have hmem : u ∈ I_B := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huI, huB⟩
        rw [hIB_empty] at hmem; simp at hmem
      have hv_not : v ∉ K_B := fun hvB => by
        have hvI : v ∈ I := hAnn.meet_only_I v ⟨u, hH.symm⟩ (hKB_in_P v hvB)
        have hmem : v ∈ I_B := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvI, hvB⟩
        rw [hIB_empty] at hmem; simp at hmem
      simp [hu_not, hv_not]
  -- Case 2: Both `I_A` and `I_B` are nonempty!
  have hIA_ne : I_A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIA_empty
  have hIB_ne : I_B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIB_empty
  -- Helper: every `a ∈ O` has a flag in `M` with label `some a`.
  have hO_node : ∀ v ∈ O, ∃ z : Fin M.F, M.lab z = some v := by
    intro v hv
    obtain ⟨x, _, pos, _, _, hlab⟩ := hAnn.outer_order
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    exact ⟨M.faceStep^[pos ⟨k, hk⟩] x, hlab ⟨k, hk⟩⟩
  -- Anchored walk properties for `M.labVert K_A` and `M.labVert K_B`.
  have hKA_anch : ∀ u ∈ M.labVert K_A,
      ∃ a ∈ M.labVert ((A \ S : Finset ℕ) : Set ℕ),
        ∃ w : M.toMap.graph.Walk u a, ∀ z ∈ w.support, z ∈ M.labVert K_A := by
    rintro u ⟨zu, rfl, w, ⟨a, ha, ha_in, hw_in, hr⟩, hlu⟩
    obtain ⟨za, hza⟩ := hO_node a (hA_sub_O a (Finset.mem_sdiff.mp ha).1)
    obtain ⟨walk⟩ := hr.symm
    obtain ⟨wM, hwM⟩ := hlift_walk K_A walk
      (fun x hx => ⟨a, ha, ha_in, x.2, ⟨(walk.dropUntil x hx).reverse⟩⟩)
      ⟨zu, rfl, hlu⟩ ⟨za, rfl, hza⟩
    exact ⟨Quot.mk M.vStep za, ⟨za, rfl, a, ha, hza⟩, wM, hwM⟩
  have hKB_anch : ∀ u ∈ M.labVert K_B,
      ∃ b ∈ M.labVert ((B \ S : Finset ℕ) : Set ℕ),
        ∃ w : M.toMap.graph.Walk u b, ∀ z ∈ w.support, z ∈ M.labVert K_B := by
    rintro u ⟨zu, rfl, w, ⟨b, hb, hb_in, hw_in, hr⟩, hlu⟩
    obtain ⟨zb, hzb⟩ := hO_node b (hB_sub_O b (Finset.mem_sdiff.mp hb).1)
    obtain ⟨walk⟩ := hr.symm
    obtain ⟨wM, hwM⟩ := hlift_walk K_B walk
      (fun x hx => ⟨b, hb, hb_in, x.2, ⟨(walk.dropUntil x hx).reverse⟩⟩)
      ⟨zu, rfl, hlu⟩ ⟨zb, rfl, hzb⟩
    exact ⟨Quot.mk M.vStep zb, ⟨zb, rfl, b, hb, hzb⟩, wM, hwM⟩
  -- Non-alternation between `I_A` and `I_B` on `I`.
  have hnocross_AB : ∀ a₁ ∈ I_A, ∀ a₂ ∈ I_A, a₁ ≠ a₂ →
      ∀ b₁ ∈ I_B, ∀ b₂ ∈ I_B, ¬ Crosses I a₁ a₂ b₁ b₂ := by
    intro a₁ ha₁ a₂ ha₂ hne b₁ hb₁ b₂ hb₂ hcr
    exact NodeMap.no_alternating_contacts_interval_vs_interval hM hAnn.map_sphere hAnn.faces_ne
      hAnn.outer_order hAnn.O_nodup hAnn.inner_order hpart
      (fun x hx => (Finset.mem_sdiff.mp hx).1)
      (fun x hx => (Finset.mem_sdiff.mp hx).1)
      (hM.disjoint_labVert hKA_KB_disj)
      (fun q ⟨z, hq, v, hv, hl⟩ => ⟨z, hq, v, hA_in_KA v hv, hl⟩)
      (fun q ⟨z, hq, v, hv, hl⟩ => ⟨z, hq, v, hB_in_KB v hv, hl⟩)
      hKA_anch hKB_anch
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha₁).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha₂).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp hb₁).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp hb₂).1)
      hne
      (fun z hl => ⟨z, rfl, a₁, (Finset.mem_filter.mp ha₁).2, hl⟩)
      (fun z hl => ⟨z, rfl, a₂, (Finset.mem_filter.mp ha₂).2, hl⟩)
      (fun z hl => ⟨z, rfl, b₁, (Finset.mem_filter.mp hb₁).2, hl⟩)
      (fun z hl => ⟨z, rfl, b₂, (Finset.mem_filter.mp hb₂).2, hl⟩)
      hcr
  -- Obtain the open gap `G_open` and its complementary interval `G_comp`.
  obtain ⟨G_open, G_comp, hGpart, hIA_sub, hIB_sub, hgap_prop⟩ :=
    exists_open_gap hAnn.I_nodup (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hIA_IB_disj hIA_ne hIB_ne hnocross_AB
  -- Key separation property in `P - S`: no component of `P - S` meets both `G_open` and `G_comp`!
  have hno_P_cross : ∀ c₁ ∈ G_open, ∀ c₂ ∈ G_comp, ¬ ReachP c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hR
    have hc₁_not_KA : c₁ ∉ K_A := fun h => by
      have hc₁I : c₁ ∈ I.toFinset := hGpart.2.2.2.2.2 ▸ Finset.mem_union_left G_comp hc₁
      have hc₁IA : c₁ ∈ I_A := Finset.mem_filter.mpr ⟨hc₁I, h⟩
      exact Finset.disjoint_left.mp hGpart.2.2.2.2.1 hc₁ (hIA_sub hc₁IA)
    have hc₂_not_IA : c₂ ∉ I_A := fun h =>
      hc₁_not_KA (by
        obtain ⟨a, ha, hRa⟩ := (Finset.mem_filter.mp h).2
        exact ⟨a, ha, hRP_trans hRa (hRP_symm hR)⟩)
    rcases hgap_prop with hGeq | ⟨a₁, ha₁, a₂, ha₂, ha_ne, hcr_prop⟩
    · exact hc₂_not_IA (by dsimp only [I_A]; rw [← hGeq]; exact hc₂)
    · -- Component `C := {w | ReachP c₁ w}` is disjoint from `K_A` and connected in `M.toMap.graph`!
      let C : Set ℕ := {w | ReachP c₁ w}
      have hdisj_KC : Disjoint K_A C := by
        rw [Set.disjoint_left]
        rintro w ⟨a, ha, hRa⟩ hRc
        exact hc₁_not_KA ⟨a, ha, hRP_trans hRa (hRP_symm hRc)⟩
      have hC_conn : ∀ u ∈ M.labVert C, ∀ v ∈ M.labVert C,
          ∃ w : M.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ M.labVert C := by
        rintro u ⟨zu, rfl, x, hRx, hlu⟩ v ⟨zv, rfl, y, hRy, hlv⟩
        obtain ⟨hx_in, hy_in, hr⟩ := hRP_trans (hRP_symm hRx) hRy
        obtain ⟨walk⟩ := hr
        exact hlift_walk C walk
          (fun w hw => hRP_trans hRx ⟨hx_in, w.2, ⟨walk.takeUntil w hw⟩⟩)
          ⟨zu, rfl, hlu⟩ ⟨zv, rfl, hlv⟩
      have hc₁I : c₁ ∈ I := List.mem_toFinset.mp (hGpart.2.2.2.2.2 ▸ Finset.mem_union_left G_comp hc₁)
      have hc₂I : c₂ ∈ I := List.mem_toFinset.mp (hGpart.2.2.2.2.2 ▸ Finset.mem_union_right G_open hc₂)
      exact NodeMap.no_alternating_contacts_interval_vs_connected hM hAnn.map_sphere hAnn.faces_ne
        hAnn.outer_order hAnn.O_nodup hAnn.inner_order hpart
        (fun x hx => (Finset.mem_sdiff.mp hx).1)
        (hM.disjoint_labVert hdisj_KC)
        (fun q ⟨z, hq, v, hv, hl⟩ => ⟨z, hq, v, hA_in_KA v hv, hl⟩)
        hKA_anch hC_conn
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha₁).1)
        (List.mem_toFinset.mp (Finset.mem_filter.mp ha₂).1)
        hc₁I hc₂I ha_ne
        (fun z hl => ⟨z, rfl, a₁, (Finset.mem_filter.mp ha₁).2, hl⟩)
        (fun z hl => ⟨z, rfl, a₂, (Finset.mem_filter.mp ha₂).2, hl⟩)
        (fun z hl => ⟨z, rfl, c₁, hRP_trans hR (hRP_symm hR), hl⟩)
        (fun z hl => ⟨z, rfl, c₂, hR, hl⟩)
        (hcr_prop c₁ hc₁ c₂ hc₂ hc₂_not_IA)
  -- Apply Lemma 8.5 to `(H, I)` to cut `G_open` from `G_comp` in `H` using `T` of size
  -- `≤ depth(H, I)`.
  let socH : Society := ⟨H, I⟩
  have hsocH_valid : socH.IsValid := ⟨hAnn.H_valid, hAnn.I_nodup, hAnn.I_lt⟩
  have hcut_le : H.minCut G_open G_comp ≤ socH.depth := by
    rw [lemma_8_5 hsocH_valid]
    exact le_csSup socH.bddAbove_intervalCuts ⟨G_open, G_comp, hGpart, rfl⟩
  obtain ⟨T, hT_sep, hT_card⟩ := H.exists_minCut_separator G_open G_comp
  refine ⟨T, hT_sep.1, hT_card ▸ hcut_le, ?_⟩
  -- Define the 2-coloring on `V(P ∪ H) \ (S ∪ T)`.
  let ReachH (u v : ℕ) : Prop :=
    ∃ (hu : u < H.n ∧ u ∉ T) (hv : v < H.n ∧ v ∉ T),
      (H.adj.induce {w : ℕ | w < H.n ∧ w ∉ T}).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  let ReachP_all (w : ℕ) : Prop :=
    w ∈ G_comp ∨ (∃ a ∈ A \ S, ReachP a w) ∨ (∃ g ∈ G_comp \ S, ReachP g w)
  let ReachH_all (w : ℕ) : Prop :=
    ∃ g ∈ G_comp \ T, ReachH g w
  let Col (w : ℕ) : Prop :=
    if w ∈ O ∨ ∃ u, P.adj.Adj w u then ReachP_all w else ReachH_all w
  -- Key Fact 1: on `I \ S`, `ReachP_all v ↔ v ∈ G_comp`.
  have hRP_all_I : ∀ v ∈ I, v ∉ S → (ReachP_all v ↔ v ∈ G_comp) := by
    intro v hvI _hvS
    constructor
    · rintro (hvG | ⟨a, ha, hRa⟩ | ⟨g, hg, hRg⟩)
      · exact hvG
      · exact hIA_sub (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvI, ⟨a, ha, hRa⟩⟩)
      · by_contra hnotG
        have hv_open : v ∈ G_open := by
          have hvU : v ∈ G_open ∪ G_comp := hGpart.2.2.2.2.2.symm ▸ List.mem_toFinset.mpr hvI
          rcases Finset.mem_union.mp hvU with h1 | h2
          · exact h1
          · exact absurd h2 hnotG
        exact hno_P_cross v hv_open g (Finset.mem_sdiff.mp hg).1 (hRP_symm hRg)
    · exact Or.inl
  -- Key Fact 2: on `I \ T`, `ReachH_all v ↔ v ∈ G_comp`.
  have hRH_all_I : ∀ v ∈ I, v ∉ T → (ReachH_all v ↔ v ∈ G_comp) := by
    intro v hvI hvT
    constructor
    · rintro ⟨g, hg, hg_in, hv_in, hr⟩
      by_contra hnotG
      have hv_open : v ∈ G_open := by
        have hvU : v ∈ G_open ∪ G_comp := hGpart.2.2.2.2.2.symm ▸ List.mem_toFinset.mpr hvI
        rcases Finset.mem_union.mp hvU with h1 | h2
        · exact h1
        · exact absurd h2 hnotG
      exact hT_sep.2 v (Finset.mem_sdiff.mpr ⟨hv_open, hvT⟩) (hAnn.I_lt v hvI)
        g hg hg_in.1 hr.symm
    · intro hvG
      have hv_lt : v < H.n := hAnn.I_lt v hvI
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hvG, hvT⟩, ⟨hv_lt, hvT⟩, ⟨hv_lt, hvT⟩, .refl _⟩
  -- Key Fact 3: `P`-edges off `S` preserve `ReachP_all`, and `H`-edges off `T` preserve `ReachH_all`.
  have hRP_all_adj : ∀ u v, P.adj.Adj u v → u ∉ S → v ∉ S → (ReachP_all u ↔ ReachP_all v) := by
    have hdir : ∀ u v, P.adj.Adj u v → u ∉ S → v ∉ S → ReachP_all u → ReachP_all v := by
      intro u v huv huS hvS hu
      have hR := hRP_adj huv huS hvS
      rcases hu with huG | ⟨a, ha, hRa⟩ | ⟨g, hg, hRg⟩
      · exact Or.inr (Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨huG, huS⟩, hR⟩)
      · exact Or.inr (Or.inl ⟨a, ha, hRP_trans hRa hR⟩)
      · exact Or.inr (Or.inr ⟨g, hg, hRP_trans hRg hR⟩)
    intro u v huv huS hvS
    exact ⟨hdir u v huv huS hvS, hdir v u huv.symm hvS huS⟩
  have hRH_all_adj : ∀ u v, H.adj.Adj u v → u ∉ T → v ∉ T → (ReachH_all u ↔ ReachH_all v) := by
    have hdir : ∀ u v, H.adj.Adj u v → u ∉ T → v ∉ T → ReachH_all u → ReachH_all v := by
      intro u v huv huT hvT ⟨g, hg, hg_in, hu_in, hr⟩
      have hv_lt : v < H.n := (hAnn.H_valid.adj_lt huv).2
      exact ⟨g, hg, hg_in, ⟨hv_lt, hvT⟩, hr.trans (SimpleGraph.Adj.reachable huv)⟩
    intro u v huv huT hvT
    exact ⟨hdir u v huv huT hvT, hdir v u huv.symm hvT huT⟩
  -- Apply `hsep_of_col` to `S ∪ T` and `Col`!
  have hST_sub : S ∪ T ⊆ Finset.range (P.union H).n :=
    Finset.union_subset
      (hS.1.trans (Finset.range_mono (le_max_left P.n H.n)))
      (hT_sep.1.trans (Finset.range_mono (le_max_right P.n H.n)))
  refine hsep_of_col (S ∪ T) Col hST_sub ?_ ?_ ?_
  · intro a ha
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have haS : a ∉ S := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left T h)
    have haO : a ∈ O := hA_sub_O a haA
    simp only [Col, Or.inl haO, ↓reduceIte]
    exact Or.inr (Or.inl (hA_in_KA a (Finset.mem_sdiff.mpr ⟨haA, haS⟩)))
  · intro b hb hColb
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
    have hbS : b ∉ S := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left T h)
    have hbO : b ∈ O := hB_sub_O b hbB
    simp only [Col, Or.inl hbO, ↓reduceIte] at hColb
    have hb_KB : b ∈ K_B := hB_in_KB b (Finset.mem_sdiff.mpr ⟨hbB, hbS⟩)
    rcases hColb with hbG | ⟨a, ha, hRa⟩ | ⟨g, hg, hRg⟩
    · have hbI : b ∈ I.toFinset := hGpart.2.2.2.2.2 ▸ Finset.mem_union_right G_open hbG
      have hbIB : b ∈ I_B := Finset.mem_filter.mpr ⟨hbI, hb_KB⟩
      exact Finset.disjoint_left.mp hGpart.2.2.2.2.1 (hIB_sub hbIB) hbG
    · exact Set.disjoint_left.mp hKA_KB_disj ⟨a, ha, hRa⟩ hb_KB
    · have hg_KB : g ∈ K_B := ⟨b, Finset.mem_sdiff.mpr ⟨hbB, hbS⟩, hRP_symm hRg⟩
      have hgG : g ∈ G_comp := (Finset.mem_sdiff.mp hg).1
      have hgI : g ∈ I.toFinset := hGpart.2.2.2.2.2 ▸ Finset.mem_union_right G_open hgG
      have hgIB : g ∈ I_B := Finset.mem_filter.mpr ⟨hgI, hg_KB⟩
      exact Finset.disjoint_left.mp hGpart.2.2.2.2.1 (hIB_sub hgIB) hgG
  · intro u v huv huST hvST
    have huS : u ∉ S := fun h => huST (Finset.mem_union_left T h)
    have hvS : v ∉ S := fun h => hvST (Finset.mem_union_left T h)
    have huT : u ∉ T := fun h => huST (Finset.mem_union_right S h)
    have hvT : v ∉ T := fun h => hvST (Finset.mem_union_right S h)
    rcases (Graph.union_adj_iff P H u v).mp huv with hP | hH
    · have huP : u ∈ O ∨ ∃ w, P.adj.Adj u w := Or.inr ⟨v, hP⟩
      have hvP : v ∈ O ∨ ∃ w, P.adj.Adj v w := Or.inr ⟨u, hP.symm⟩
      simp only [Col, huP, hvP, ↓reduceIte]
      exact hRP_all_adj u v hP huS hvS
    · have hCol_eq_RH : ∀ w, (∃ z, H.adj.Adj w z) → w ∉ S → w ∉ T → (Col w ↔ ReachH_all w) := by
        intro w hwH hwS hwT
        by_cases hwP : w ∈ O ∨ ∃ z, P.adj.Adj w z
        · simp only [Col, hwP, ↓reduceIte]
          have hwI : w ∈ I := hAnn.meet_only_I w hwH hwP
          exact (hRP_all_I w hwI hwS).trans (hRH_all_I w hwI hwT).symm
        · simp only [Col, hwP, ↓reduceIte]
      exact (hCol_eq_RH u ⟨v, hH⟩ huS huT).trans
        ((hRH_all_adj u v hH huT hvT).trans (hCol_eq_RH v ⟨u, hH.symm⟩ hvS hvT).symm)

/-- **Lemma 8.6 (Adding a society across a plane annulus)** (Section 8):
for any plane annulus `(P, H, O, I)` and any interval partition `A, B` of `O`,
`λ_{P ∪ H}(A, B) ≤ λ_P(A, B) + depth(H, I)`. -/
theorem lemma_8_6 {P H : Graph} {O I : List ℕ} (hAnn : PlaneAnnulus P H O I)
    {A B : Finset ℕ} (hpart : IsIntervalPartition O A B) :
    (P.union H).minCut A B ≤ P.minCut A B + (Society.mk H I).depth := by
  obtain ⟨S, hS_sep, hS_card⟩ := P.exists_minCut_separator A B
  obtain ⟨T, _, hT_le, hST_sep⟩ := lemma_8_6_cut hAnn hpart hS_sep
  have h1 : (P.union H).minCut A B ≤ (S ∪ T).card :=
    Graph.minCut_le_of_separatesComponents hST_sep
  have h2 : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
  omega

end

end MinorDecomp
