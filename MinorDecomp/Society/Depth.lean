module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Lean.Defs
import MinorDecomp.Bridge.Menger
import MinorDecomp.Crooked.CyclicOrder
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Depth of a society and Lemma 8.5 (Depth by interval separators)

This file defines the depth of a society and proves **Lemma 8.5 (Depth by interval separators)**
from Section 8 ("Interval cuts across a plane annulus") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

## Main definitions

* `Society.depth`: the largest order of a transaction of a society `(G, Ω)`, or zero if there is
  none (Section 4, "Cells and renditions": "A society's depth is its largest
  transaction order, or zero if there is none").
* `Cell.toSociety`: the society of a cell of a rendition, on its terminals in cyclic order (Section
  4: "The society of each vortex uses its terminals in cyclic order").
* `IsIntervalPartition`: a partition `Ω = A ∪̇ B` of a cyclic society vertex list `Ω` into two
  nonempty segments.
* `Graph.SeparatesComponents`: `S ⊆ V(G)` separates `A` and `B` when no connected component of
  `G - S` meets both `A \ S` and `B \ S` (allowing `S` to contain boundary vertices).
* `Graph.minCut`: `λ_G(A, B)`, the minimum size of such a set `S`.
* `Society.maxIntervalCut`: `max_{Ω = A ∪̇ B} λ_G(A, B)` over all partitions of `Ω` into two
  nonempty segments, equal to zero when `|Ω| < 2`.

## Main results

* `Society.depth_le_iff`, `Society.le_depth_of_isTransaction`: basic characterization of
  `Society.depth`.
* `Rendition.depthAtMost_iff_cellSociety_depth_le`:
  exact relationship between `Society.depth` on vortex cells and the statement's
  `Rendition.DepthAtMost`.
* `Graph.separatesComponents_iff_isSeparator` and `Graph.hasDisjointPaths_iff_le_minCut`:
  equivalence between component separation, `Graph.IsSeparator`, and Menger's theorem for
  `Graph.minCut`.
* `lemma_8_5` (**Lemma 8.5, Depth by interval separators**): for any valid society `S`,
  `S.depth = S.maxIntervalCut` (and `S.maxIntervalCut = 0` when `S.sites.length < 2`).
-/

namespace MinorDecomp

/-! ## Basic path and transaction helpers -/

private lemma Path.first_mem_verts {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases h : P.verts with
  | nil => exact (hne h).elim
  | cons a l => simp [Path.first, h]

private lemma getLastD_eq_getLast {l : List ℕ} (d : ℕ) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  induction l generalizing d with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.getLastD_cons, List.getLast_cons (List.cons_ne_nil b t')]
      exact ih a (List.cons_ne_nil b t')

private lemma Path.last_mem_verts {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  rw [getLastD_eq_getLast 0 hne]
  exact List.getLast_mem hne

private lemma Path.inner_mem_and_ne {P : Path} (hne : P.verts ≠ []) (hnd : P.verts.Nodup)
    {v : ℕ} (hv : v ∈ P.inner) : v ∈ P.verts ∧ v ≠ P.first ∧ v ≠ P.last := by
  cases h : P.verts with
  | nil => exact (hne h).elim
  | cons a l =>
    unfold Path.inner at hv
    rw [h, List.tail_cons] at hv
    have hl_ne : l ≠ [] := by
      intro hl0
      rw [hl0] at hv
      simp at hv
    have hsplit : l = l.dropLast ++ [l.getLast hl_ne] := (List.dropLast_append_getLast hl_ne).symm
    have hnd_cons : a ∉ l ∧ l.Nodup := List.nodup_cons.mp (h ▸ hnd)
    have hv_l : v ∈ l := List.dropLast_subset l hv
    refine ⟨List.mem_cons_of_mem a hv_l, ?_, ?_⟩
    · intro hva
      simp only [Path.first, h, List.headD_cons] at hva
      exact hnd_cons.1 (hva ▸ hv_l)
    · intro hvl
      have hlast : P.last = l.getLast hl_ne := by
        unfold Path.last
        rw [h, List.getLastD_cons, getLastD_eq_getLast a hl_ne]
      rw [hlast] at hvl
      have hnd_app := List.nodup_append.mp (hsplit ▸ hnd_cons.2)
      exact hnd_app.2.2 v hv (l.getLast hl_ne) (by simp) hvl

private lemma Path.mem_verts_of_isPathIn_edge {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (hge : 2 ≤ P.verts.length) {v : ℕ} (hv : v ∈ P.verts) :
    ∃ i : Fin P.edges.length, ∃ h : P.edges[i] < G.m, P.edges[i] ∈ E ∧
      ((G.edge ⟨P.edges[i], h⟩).1 = v ∨ (G.edge ⟨P.edges[i], h⟩).2 = v) := by
  rcases hP with ⟨_, _, hlen, _, hedges⟩
  rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
  by_cases hke : k < P.edges.length
  · obtain ⟨h, hE, hJ⟩ := hedges ⟨k, hke⟩
    refine ⟨⟨k, hke⟩, h, hE, ?_⟩
    rw [List.getD_eq_getElem _ _ hk] at hJ
    rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · have hkpos : 0 < k := by omega
    have hkpred : k - 1 < P.edges.length := by omega
    obtain ⟨h, hE, hJ⟩ := hedges ⟨k - 1, hkpred⟩
    refine ⟨⟨k - 1, hkpred⟩, h, hE, ?_⟩
    have hidx : (k - 1) + 1 = k := by omega
    rw [hidx, List.getD_eq_getElem _ _ hk] at hJ
    rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1

public section

/-- Every transaction of a society on `Ω` has at most `Ω.length / 2` paths: its `2 · |T|` endpoints
are pairwise distinct vertices of `Ω`. -/
theorem Transaction.IsTransactionIn.paths_length_le_half {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {T : Transaction} (hT : T.IsTransactionIn G V E Ω) :
    T.paths.length ≤ Ω.length / 2 := by
  classical
  rcases hT with ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩
  let f : Fin T.paths.length × Bool → ℕ := fun p =>
    if p.2 then T.paths[p.1].first else T.paths[p.1].last
  have hf_mem : ∀ p : Fin T.paths.length × Bool, f p ∈ Ω.toFinset := by
    rintro ⟨i, b⟩
    have hi_mem : T.paths[i] ∈ T.paths := List.getElem_mem i.2
    have hABi := hends T.paths[i] hi_mem
    refine List.mem_toFinset.mpr ?_
    cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true]
    · rcases hABi with ⟨_, hl⟩ | ⟨_, hl⟩
      · exact hB.mem_sites hl
      · exact hA.mem_sites hl
    · rcases hABi with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact hA.mem_sites hf
      · exact hB.mem_sites hf
  have hf_inj : Function.Injective (fun p : Fin T.paths.length × Bool =>
      (⟨f p, hf_mem p⟩ : Ω.toFinset)) := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
    have hval : f (i, b₁) = f (j, b₂) := congrArg Subtype.val heq
    by_cases hij : i = j
    · subst hij
      congr 1
      have hABi := hends T.paths[i] (List.getElem_mem i.2)
      have hne : T.paths[i].first ≠ T.paths[i].last := by
        intro hfl
        rcases hABi with ⟨hf, hl⟩ | ⟨hf, hl⟩
        · exact Set.disjoint_left.mp hAB hf (hfl ▸ hl)
        · exact Set.disjoint_left.mp hAB hl (hfl ▸ hf)
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; exact hne hval.symm
      · exfalso; exact hne hval
      · rfl
    · exfalso
      have hne_i : T.paths[i].verts ≠ [] := (hpaths T.paths[i] (List.getElem_mem i.2)).1.1
      have hne_j : T.paths[j].verts ≠ [] := (hpaths T.paths[j] (List.getElem_mem j.2)).1.1
      have hmi : f (i, b₁) ∈ T.paths[i].verts := by
        cases b₁
        · exact Path.last_mem_verts hne_i
        · exact Path.first_mem_verts hne_i
      have hmj : f (j, b₂) ∈ T.paths[j].verts := by
        cases b₂
        · exact Path.last_mem_verts hne_j
        · exact Path.first_mem_verts hne_j
      exact hdisj i j hij (f (i, b₁)) hmi (hval ▸ hmj)
  have hcard := Fintype.card_le_of_injective _ hf_inj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hcard
  have hlen : Ω.toFinset.card ≤ Ω.length := List.toFinset_card_le Ω
  omega

/-- The empty transaction is valid for every society. -/
lemma Transaction.isTransactionIn_empty (G : Graph) (V E : Set ℕ) (Ω : List ℕ) :
    (Transaction.mk []).IsTransactionIn G V E Ω := by
  refine ⟨fun _ h => by simp at h, fun i => Fin.elim0 i, ∅, ∅,
    isSegment_empty Ω, isSegment_empty Ω, disjoint_bot_left, fun _ h => by simp at h⟩

/-- The empty transaction is valid for every `Society`. -/
lemma Transaction.isTransaction_empty (S : Society) :
    (Transaction.mk []).IsTransaction S :=
  Transaction.isTransactionIn_empty S.graph {v | v < S.graph.n} {j | j < S.graph.m} S.sites

end

/-! ## Depth of a society and relation to `Rendition.DepthAtMost` -/

@[expose] public section

/-- The depth of a society `(G, Ω)` (Section 4, "Cells and renditions"):
> A society's depth is its largest transaction order, or zero if there is none. -/
noncomputable def Society.depth (S : Society) : ℕ :=
  sSup {k : ℕ | ∃ T : Transaction, T.IsTransaction S ∧ T.paths.length = k}

/-- The society of a cell `c` of a rendition in a graph `G` (Section 4):
its graph retains vertex labels `0, …, G.n - 1` with the edges assigned to `c`, and its society
vertices are `c.ports` in their cyclic order. -/
def Cell.toSociety (G : Graph) (c : Cell) : Society where
  graph := ⟨G.n, c.edges.map fun j => G.edges.getD j (0, 0)⟩
  sites := c.ports

end

public section

lemma Society.bddAbove_transactionOrders (S : Society) :
    BddAbove {k : ℕ | ∃ T : Transaction, T.IsTransaction S ∧ T.paths.length = k} := by
  refine ⟨S.sites.length / 2, ?_⟩
  rintro k ⟨T, hT, rfl⟩
  exact hT.paths_length_le_half

lemma Society.nonempty_transactionOrders (S : Society) :
    {k : ℕ | ∃ T : Transaction, T.IsTransaction S ∧ T.paths.length = k}.Nonempty :=
  ⟨0, ⟨[]⟩, Transaction.isTransaction_empty S, rfl⟩

/-- Any valid transaction of `S` has order at most `S.depth`. -/
theorem Society.le_depth_of_isTransaction {S : Society} {T : Transaction}
    (hT : T.IsTransaction S) : T.paths.length ≤ S.depth :=
  le_csSup S.bddAbove_transactionOrders ⟨T, hT, rfl⟩

/-- `S.depth ≤ d` iff every transaction of `S` has order at most `d`. -/
theorem Society.depth_le_iff {S : Society} {d : ℕ} :
    S.depth ≤ d ↔ ∀ T : Transaction, T.IsTransaction S → T.paths.length ≤ d := by
  constructor
  · intro h T hT
    exact le_trans (S.le_depth_of_isTransaction hT) h
  · intro h
    refine csSup_le S.nonempty_transactionOrders ?_
    rintro k ⟨T, hT, rfl⟩
    exact h T hT

/-- Every cell of a valid rendition defines a valid society via `Cell.toSociety`. -/
theorem Cell.toSociety_isValid {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {c : Cell} (hc : c ∈ R.cells) : (c.toSociety S.graph).IsValid := by
  have hc_ports := hR.2.2.2.2.1 c hc
  have hc_edges := hR.2.2.2.2.2.2.2.1 c hc
  refine ⟨?_, hc_ports.1, fun v hv => hc_ports.2.2.1 v (hc_ports.2.1 v hv)⟩
  intro e he
  rw [Cell.toSociety, List.mem_map] at he
  rcases he with ⟨j, hj, rfl⟩
  obtain ⟨hjm, h1, h2⟩ := hc_edges j hj
  rw [List.getD_eq_getElem _ _ hjm]
  exact ⟨hc_ports.2.2.1 _ h1, hc_ports.2.2.1 _ h2⟩

/-- Transactions of a cell `c` in `R` (`Transaction.IsTransactionIn`) have the same achievable
orders as transactions of `c.toSociety S.graph`. -/
private lemma exists_transaction_cellSociety_iff {S : Society} {R : Rendition}
    (hR : R.IsRendition S) {c : Cell} (hc : c ∈ R.cells) {k : ℕ} :
    (∃ T : Transaction, T.IsTransactionIn S.graph {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports ∧
      T.paths.length = k) ↔
    (∃ T : Transaction, T.IsTransaction (c.toSociety S.graph) ∧ T.paths.length = k) := by
  have hc_ports := hR.2.2.2.2.1 c hc
  have hc_edges := hR.2.2.2.2.2.2.2.1 c hc
  constructor
  · rintro ⟨T, ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩, hlen⟩
    let mapPath : Path → Path := fun P => ⟨P.verts, P.edges.map fun e => c.edges.idxOf e⟩
    refine ⟨⟨T.paths.map mapPath⟩, ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩, by simp [hlen]⟩
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      rcases hpaths P hP with ⟨⟨hne, hnd, hplen, hV, hedges⟩, hinner⟩
      refine ⟨⟨hne, hnd, by simp [mapPath, hplen],
        fun v hv => hc_ports.2.2.1 v (hV v hv), ?_⟩, hinner⟩
      intro i
      have hi : i.1 < P.edges.length := by simpa [mapPath] using i.2
      obtain ⟨hjm, hje, hJ⟩ := hedges ⟨i.1, hi⟩
      have hidx : c.edges.idxOf P.edges[i.1] < (c.toSociety S.graph).graph.m := by
        simp only [Cell.toSociety, Graph.m, List.length_map]
        exact List.idxOf_lt_length_iff.mpr hje
      have hget : (mapPath P).edges[i] = c.edges.idxOf P.edges[i.1] := by
        simp [mapPath]
      refine ⟨hget ▸ hidx, hget ▸ hidx, ?_⟩
      have hedge_eq : (c.toSociety S.graph).graph.edge ⟨(mapPath P).edges[i], hget ▸ hidx⟩ =
          S.graph.edge ⟨P.edges[i.1], hjm⟩ := by
        simp only [Graph.edge, Cell.toSociety, List.getElem_map, hget, List.getElem_idxOf]
        exact List.getD_eq_getElem _ _ hjm
      rw [hedge_eq]
      exact hJ
    · intro i j hij v hvi hvj
      have hi : i.1 < T.paths.length := by simpa using i.2
      have hj : j.1 < T.paths.length := by simpa using j.2
      have hne : (⟨i.1, hi⟩ : Fin T.paths.length) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [Fin.getElem_fin, List.getElem_map, mapPath] at hvi hvj
      exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne v hvi hvj
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      exact hends P hP
  · rintro ⟨T, ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩, hlen⟩
    let unmapPath : Path → Path := fun P => ⟨P.verts, P.edges.map fun idx => c.edges.getD idx 0⟩
    refine ⟨⟨T.paths.map unmapPath⟩, ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩, by simp [hlen]⟩
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      rcases hpaths P hP with ⟨hP_in, hinner⟩
      rcases hP_in with ⟨hne, hnd, hplen, hV, hedges⟩
      have hfl_ne : P.first ≠ P.last := by
        intro hfl
        rcases hends P hP with ⟨hf, hl⟩ | ⟨hf, hl⟩
        · exact Set.disjoint_left.mp hAB hf (hfl ▸ hl)
        · exact Set.disjoint_left.mp hAB hl (hfl ▸ hf)
      have hge2 : 2 ≤ P.verts.length := by
        cases hv : P.verts with
        | nil => exact (hne hv).elim
        | cons a l =>
          cases l with
          | nil =>
            exfalso
            apply hfl_ne
            simp [Path.first, Path.last, hv]
          | cons b l' => simp
      have hV_cell : ∀ v ∈ P.verts, v ∈ c.verts := by
        intro v hv
        obtain ⟨i, hi_lt, _, hve⟩ := Path.mem_verts_of_isPathIn_edge
          ⟨hne, hnd, hplen, hV, hedges⟩ hge2 hv
        have hi_clen : P.edges[i] < c.edges.length := by
          simpa [Cell.toSociety, Graph.m] using hi_lt
        have hj_mem : c.edges[P.edges[i]]'hi_clen ∈ c.edges := List.getElem_mem hi_clen
        obtain ⟨hjm, h1, h2⟩ := hc_edges _ hj_mem
        have hedge_eq : (c.toSociety S.graph).graph.edge ⟨P.edges[i], hi_lt⟩ =
            S.graph.edge ⟨c.edges[P.edges[i]]'hi_clen, hjm⟩ := by
          simp only [Graph.edge, Cell.toSociety, List.getElem_map]
          rw [List.getD_eq_getElem _ _ hjm]
        rw [hedge_eq] at hve
        rcases hve with rfl | rfl
        · exact h1
        · exact h2
      refine ⟨⟨hne, hnd, by simp [unmapPath, hplen], hV_cell, ?_⟩, hinner⟩
      intro i
      have hi : i.1 < P.edges.length := by simpa [unmapPath] using i.2
      obtain ⟨hidx_lt, _, hJ⟩ := hedges ⟨i.1, hi⟩
      have hi_clen : P.edges[i.1] < c.edges.length := by
        simpa [Cell.toSociety, Graph.m] using hidx_lt
      have hget : (unmapPath P).edges[i] = c.edges[P.edges[i.1]]'hi_clen := by
        simp only [Fin.getElem_fin, unmapPath, List.getElem_map]
        exact List.getD_eq_getElem _ _ hi_clen
      have hj_mem : c.edges[P.edges[i.1]]'hi_clen ∈ c.edges := List.getElem_mem hi_clen
      obtain ⟨hjm, _, _⟩ := hc_edges _ hj_mem
      refine ⟨hget ▸ hjm, hget ▸ hj_mem, ?_⟩
      have hedge_eq : S.graph.edge ⟨(unmapPath P).edges[i], hget ▸ hjm⟩ =
          (c.toSociety S.graph).graph.edge ⟨P.edges[i.1], hidx_lt⟩ := by
        simp only [Graph.edge, Cell.toSociety, List.getElem_map, hget]
        exact (List.getD_eq_getElem _ _ hjm).symm
      rw [hedge_eq]
      exact hJ
    · intro i j hij v hvi hvj
      have hi : i.1 < T.paths.length := by simpa using i.2
      have hj : j.1 < T.paths.length := by simpa using j.2
      have hne : (⟨i.1, hi⟩ : Fin T.paths.length) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [Fin.getElem_fin, List.getElem_map, unmapPath] at hvi hvj
      exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne v hvi hvj
    · intro P' hP'
      rw [List.mem_map] at hP'
      rcases hP' with ⟨P, hP, rfl⟩
      exact hends P hP

/-- Relation between `Rendition.DepthAtMost` and `Society.depth`: for a valid rendition `R` of `S`,
`R` has depth at most `d` iff every vortex cell's society (`c.toSociety S.graph`) has depth at
most `d`. -/
theorem Rendition.depthAtMost_iff_cellSociety_depth_le {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (d : ℕ) :
    R.DepthAtMost S d ↔ ∀ c ∈ R.cells, 4 ≤ c.ports.length → (c.toSociety S.graph).depth ≤ d := by
  constructor
  · intro h c hc hports
    rw [Society.depth_le_iff]
    intro T hT
    obtain ⟨T', hT', hlen⟩ := (exists_transaction_cellSociety_iff hR hc).mpr ⟨T, hT, rfl⟩
    exact hlen ▸ h c hc hports T' hT'
  · intro h c hc hports T hT
    obtain ⟨T', hT', hlen⟩ := (exists_transaction_cellSociety_iff hR hc).mp ⟨T, hT, rfl⟩
    exact hlen ▸ (Society.depth_le_iff.mp (h c hc hports) T' hT')

end

/-! ## Interval partitions, component separators and `λ_G(A, B)` -/

@[expose] public section

/-- A partition `Ω = A ∪̇ B` of the cyclic society vertex list `Ω` into two nonempty segments
(Lemma 8.5). -/
def IsIntervalPartition (Ω : List ℕ) (A B : Finset ℕ) : Prop :=
  IsSegment Ω (A : Set ℕ) ∧ IsSegment Ω (B : Set ℕ) ∧
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Ω.toFinset

/-- `S ⊆ V(G)` separates `A` and `B` in `G - S` (Lemma 8.5): no connected component of `G - S`
meets both `A \ S` and `B \ S`. In particular, `S` is allowed to contain boundary vertices. -/
def Graph.SeparatesComponents (G : Graph) (A B S : Finset ℕ) : Prop :=
  S ⊆ Finset.range G.n ∧
  ∀ u (hu : u ∈ A \ S) (hu' : u < G.n), ∀ v (hv : v ∈ B \ S) (hv' : v < G.n),
    ¬ (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ S}).Reachable
        ⟨u, hu', (Finset.mem_sdiff.mp hu).2⟩ ⟨v, hv', (Finset.mem_sdiff.mp hv).2⟩

/-- `λ_G(A, B)` (Lemma 8.5): the minimum size of a set `S ⊆ V(G)` such that no component of
`G - S` meets both `A \ S` and `B \ S`. -/
noncomputable def Graph.minCut (G : Graph) (A B : Finset ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ℕ, G.SeparatesComponents A B S ∧ S.card = k}

/-- `max_{Ω = A ∪̇ B} λ_G(A, B)` over all partitions of `S.sites` into two nonempty segments,
defined to be `0` when no such partition exists (in particular when `|Ω| < 2`). -/
noncomputable def Society.maxIntervalCut (S : Society) : ℕ :=
  sSup {k : ℕ | ∃ A B : Finset ℕ, IsIntervalPartition S.sites A B ∧ S.graph.minCut A B = k}

end

public section

lemma Graph.separatesComponents_range (G : Graph) (A B : Finset ℕ) :
    G.SeparatesComponents A B (Finset.range G.n) := by
  refine ⟨Finset.Subset.refl _, fun u hu hu' => ?_⟩
  exact ((Finset.mem_sdiff.mp hu).2 (Finset.mem_range.mpr hu')).elim

lemma Graph.separatesComponents_iff_isSeparator {G : Graph} (hG : G.IsValid)
    {A B S : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hB : B ⊆ Finset.range G.n) :
    G.SeparatesComponents A B S ↔ G.IsSeparator A B S := by
  rw [Graph.isSeparator_iff_not_reachable hG hA hB]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h u hu v hv
    exact h u hu (Finset.mem_range.mp (hA (Finset.mem_sdiff.mp hu).1))
      v hv (Finset.mem_range.mp (hB (Finset.mem_sdiff.mp hv).1))
  · intro h u hu _ v hv _
    exact h u hu v hv

lemma Graph.nonempty_cutSizes (G : Graph) (A B : Finset ℕ) :
    {k : ℕ | ∃ S : Finset ℕ, G.SeparatesComponents A B S ∧ S.card = k}.Nonempty :=
  ⟨G.n, Finset.range G.n, G.separatesComponents_range A B, Finset.card_range G.n⟩

theorem Graph.exists_minCut_separator (G : Graph) (A B : Finset ℕ) :
    ∃ S : Finset ℕ, G.SeparatesComponents A B S ∧ S.card = G.minCut A B :=
  Nat.sInf_mem (G.nonempty_cutSizes A B)

theorem Graph.minCut_le_of_separatesComponents {G : Graph} {A B S : Finset ℕ}
    (hS : G.SeparatesComponents A B S) : G.minCut A B ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem Graph.minCut_le_n (G : Graph) (A B : Finset ℕ) : G.minCut A B ≤ G.n := by
  simpa using G.minCut_le_of_separatesComponents (G.separatesComponents_range A B)

theorem Graph.le_minCut_iff {G : Graph} {A B : Finset ℕ} {k : ℕ} :
    k ≤ G.minCut A B ↔ ∀ S : Finset ℕ, G.SeparatesComponents A B S → k ≤ S.card := by
  constructor
  · intro hk S hS
    exact le_trans hk (G.minCut_le_of_separatesComponents hS)
  · intro h
    obtain ⟨S, hS, hcard⟩ := G.exists_minCut_separator A B
    exact hcard ▸ h S hS

/-- By Menger's theorem, `λ_G(A, B)` equals the maximum number of pairwise vertex-disjoint
`(A, B)`-paths in `G`. -/
theorem Graph.hasDisjointPaths_iff_le_minCut {G : Graph} (hG : G.IsValid) {A B : Finset ℕ}
    (hA : A ⊆ Finset.range G.n) (hB : B ⊆ Finset.range G.n) {k : ℕ} :
    G.HasDisjointPaths A B k ↔ k ≤ G.minCut A B := by
  rw [Graph.menger hG hA, Graph.le_minCut_iff]
  exact forall_congr' fun S => by rw [Graph.separatesComponents_iff_isSeparator hG hA hB]

lemma Society.bddAbove_intervalCuts (S : Society) :
    BddAbove {k : ℕ | ∃ A B : Finset ℕ, IsIntervalPartition S.sites A B ∧ S.graph.minCut A B = k} := by
  refine ⟨S.graph.n, ?_⟩
  rintro k ⟨A, B, _, rfl⟩
  exact S.graph.minCut_le_n A B

end

/-! ## Proof helpers for Lemma 8.5 -/

/-- Shortening a walk to its first visit to `B`. -/
private lemma exists_prefix_first_mem {K : SimpleGraph ℕ} {B : Finset ℕ} {u v : ℕ}
    (w : K.Walk u v) (hw : w.IsPath) (hv : v ∈ B) :
    ∃ b ∈ B, ∃ w₁ : K.Walk u b, w₁.IsPath ∧
      (∀ x ∈ w₁.support, x ∈ w.support) ∧
      (∀ x ∈ w₁.support, x ∈ B → x = b) := by
  induction w with
  | nil =>
    refine ⟨_, hv, .nil, .nil, fun _ hx => hx, fun x hx _ => ?_⟩
    simpa [SimpleGraph.Walk.support_nil] using hx
  | @cons a b' c hab rest ih =>
    by_cases ha : a ∈ B
    · refine ⟨a, ha, .nil, .nil, fun x hx => ?_, fun x hx _ => ?_⟩
      · simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact SimpleGraph.Walk.start_mem_support _
      · simpa [SimpleGraph.Walk.support_nil] using hx
    · have hnd := hw.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      obtain ⟨b, hb, w₁, hw₁_path, hw₁_sub, hw₁_only⟩ := ih hw.of_cons hv
      have ha_notMem : a ∉ w₁.support := fun hmem => hnd.1 (hw₁_sub a hmem)
      refine ⟨b, hb, SimpleGraph.Walk.cons hab w₁,
        SimpleGraph.Walk.IsPath.cons hw₁_path ha_notMem, ?_, ?_⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        exact hx.imp_right (hw₁_sub x)
      · intro x hx hxB
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (ha hxB).elim
        · exact hw₁_only x hx hxB

/-- The paper's shortening step: direct an `A–B` path from `A` to `B` and keep
the segment from its last society visit before its first `B` vertex to that `B` vertex. Because
`Ω = A ∪̇ B`, the preceding visit lies in `A`, giving a proper `A–B` subpath. -/
private lemma exists_proper_subpath {K : SimpleGraph ℕ} {Ω : List ℕ} {A B : Finset ℕ}
    (hpart : IsIntervalPartition Ω A B) {u v : ℕ}
    (w : K.Walk u v) (hw : w.IsPath) (hu : u ∈ A) (hv : v ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ q : K.Walk a b, q.IsPath ∧
      (∀ x ∈ q.support, x ∈ w.support) ∧
      (∀ x ∈ q.support, x ≠ a → x ≠ b → x ∉ Ω) := by
  rcases hpart with ⟨_, _, _, _, hdisj, hunion⟩
  obtain ⟨b, hb, w₁, hw₁_path, hw₁_sub, hw₁_only⟩ := exists_prefix_first_mem w hw hv
  have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hb)
  have hrev_path : w₁.reverse.IsPath := hw₁_path.reverse
  rcases hrev : w₁.reverse with _ | ⟨hbx, rest⟩
  · exact (hub rfl).elim
  · rw [hrev] at hrev_path
    have hnd := hrev_path.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have huΩ : u ∈ Ω.toFinset := by
      rw [← hunion]
      exact Finset.mem_union_left B hu
    obtain ⟨a, haΩ, w₂, hw₂_path, hw₂_sub, hw₂_only⟩ :=
      exists_prefix_first_mem rest hrev_path.of_cons huΩ
    have hb_notMem : b ∉ w₂.support := fun hmem => hnd.1 (hw₂_sub b hmem)
    have hcons_path : (SimpleGraph.Walk.cons hbx w₂).IsPath :=
      SimpleGraph.Walk.IsPath.cons hw₂_path hb_notMem
    have hw₂_in_w₁ : ∀ z ∈ w₂.support, z ∈ w₁.support := by
      intro z hz
      have hz_rev : z ∈ w₁.reverse.support := by
        rw [hrev, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem b (hw₂_sub z hz)
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_rev
    have ha_in_w₂ : a ∈ w₂.support := w₂.end_mem_support
    have hab : a ≠ b := fun h => hb_notMem (h ▸ ha_in_w₂)
    have haA : a ∈ A := by
      rw [← hunion, Finset.mem_union] at haΩ
      rcases haΩ with haA | haB
      · exact haA
      · exact (hab (hw₁_only a (hw₂_in_w₁ a ha_in_w₂) haB)).elim
    let q : K.Walk a b := (SimpleGraph.Walk.cons hbx w₂).reverse
    refine ⟨a, haA, b, hb, q, hcons_path.reverse, ?_, ?_⟩
    · intro z hz
      simp only [q, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hw₁_sub _ w₁.end_mem_support
      · exact hw₁_sub z (hw₂_in_w₁ z hz)
    · intro z hz hza hzb hzΩ
      simp only [q, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hzb rfl
      · exact hza (hw₂_only z hz (List.mem_toFinset.mpr hzΩ))

/-- Converting a path in `G.adj` (with vertices `< G.n`) to a statement `Path`. -/
private lemma walk_to_path {G : Graph} {u v : ℕ} (w : G.adj.Walk u v) (hw : w.IsPath)
    (hV : ∀ x ∈ w.support, x < G.n) :
    ∃ P : Path, P.verts = w.support ∧ P.first = u ∧ P.last = v ∧
      P.IsPathIn G {x | x < G.n} {j | j < G.m} := by
  induction w with
  | @nil a =>
    refine ⟨⟨[a], []⟩, rfl, rfl, rfl, ?_⟩
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton a, rfl, fun x hx => hV x hx,
      fun i => Fin.elim0 i⟩
  | @cons a b c hab rest ih =>
    have hV_rest : ∀ x ∈ rest.support, x < G.n := fun x hx => hV x (List.mem_cons_of_mem a hx)
    obtain ⟨P', hP'_verts, hP'_first, hP'_last, ⟨hP'_ne, _, hP'_len, _, hP'_edges⟩⟩ :=
      ih hw.of_cons hV_rest
    have ⟨_, e, he, hJ⟩ := hab
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    let P : Path := ⟨a :: P'.verts, j :: P'.edges⟩
    have hverts : P.verts = (SimpleGraph.Walk.cons hab rest).support := by
      simp [P, hP'_verts]
    have hlast : P.last = c := by
      simp only [Path.last, P, List.getLastD_cons]
      rw [getLastD_eq_getLast a hP'_ne, ← getLastD_eq_getLast 0 hP'_ne]
      exact hP'_last
    refine ⟨P, hverts, rfl, hlast, List.cons_ne_nil _ _, hverts ▸ hw.support_nodup,
      by simp [P, hP'_len], fun x hx => hV x (hverts ▸ hx), ?_⟩
    intro i
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      refine ⟨hj, hj, ?_⟩
      have h0 : P.verts.getD 0 0 = a := rfl
      have h1 : P.verts.getD 1 0 = b := by
        cases hPv : P'.verts with
        | nil => exact (hP'_ne hPv).elim
        | cons x xs =>
          have hxb : x = b := by simpa [Path.first, hPv] using hP'_first
          simp [P, hPv, hxb]
      rw [h0, h1]
      exact hJ
    | succ k =>
      have hk : k < P'.edges.length := by simpa [P] using hidx
      obtain ⟨hkm, _, hkJ⟩ := hP'_edges ⟨k, hk⟩
      refine ⟨hkm, hkm, ?_⟩
      simpa [P] using hkJ

/-- Converting a statement `Path` in `G` to a path in `G.adj` with the same vertex support. -/
private lemma path_to_walk {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) :
    ∃ w : G.adj.Walk P.first P.last, w.IsPath ∧ w.support = P.verts := by
  rcases P with ⟨vs, es⟩
  induction es generalizing vs with
  | nil =>
    rcases hP with ⟨hne, _, hlen, _, _⟩
    cases vs with
    | nil => exact (hne rfl).elim
    | cons u rest =>
      cases rest with
      | nil => exact ⟨.nil, .nil, rfl⟩
      | cons _ _ => simp at hlen
  | cons e es' ih =>
    rcases hP with ⟨hne, hnd, hlen, hV, hedges⟩
    cases vs with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b vs' =>
        have hP' : (Path.mk (b :: vs') es').IsPathIn G V E := by
          refine ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hnd).2, by simpa using hlen,
            fun v hv => hV v (List.mem_cons_of_mem a hv), fun i => ?_⟩
          have hi : i.1 + 1 < (e :: es').length := Nat.succ_lt_succ i.2
          simpa using hedges ⟨i.1 + 1, hi⟩
        obtain ⟨w', hw'_path, hw'_supp⟩ := ih (b :: vs') hP'
        obtain ⟨he_lt, _, he_J⟩ := hedges ⟨0, Nat.zero_lt_succ _⟩
        have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        have hab : G.adj.Adj a b := ⟨hab_ne, G.edge ⟨e, he_lt⟩, List.getElem_mem he_lt, he_J⟩
        have hlast_eq : (Path.mk (a :: b :: vs') (e :: es')).last =
            (Path.mk (b :: vs') es').last := by
          simp [Path.last]
        let w'' : G.adj.Walk b (Path.mk (b :: vs') es').last := w'
        have hw''_path : w''.IsPath := hw'_path
        have ha_not : a ∉ w''.support := by
          change a ∉ w'.support
          rw [hw'_supp]
          exact (List.nodup_cons.mp hnd).1
        have hfirst_eq : a = (Path.mk (a :: b :: vs') (e :: es')).first := rfl
        refine ⟨(SimpleGraph.Walk.cons hab w'').copy hfirst_eq hlast_eq.symm, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          exact (SimpleGraph.Walk.IsPath.cons hw''_path ha_not).support_nodup
        · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons]
          change a :: w'.support = a :: b :: vs'
          rw [hw'_supp]

/-- Enlarging two disjoint nonempty segments `A₀, B₀` of `Ω` (`Ω.Nodup`) to a partition
`Ω = A ∪̇ B` into two nonempty segments (`A₀ ⊆ A`, `B₀ ⊆ B`), as in the converse direction of
Lemma 8.5. -/
private lemma exists_intervalPartition_of_disjoint_segments {Ω : List ℕ} (hΩ : Ω.Nodup)
    {A₀ B₀ : Set ℕ} (hA₀ : IsSegment Ω A₀) (hB₀ : IsSegment Ω B₀)
    (hdisj : Disjoint A₀ B₀) (hA₀_ne : A₀.Nonempty) (hB₀_ne : B₀.Nonempty) :
    ∃ A B : Finset ℕ, IsIntervalPartition Ω A B ∧
      (∀ v ∈ A₀, v ∈ A) ∧ (∀ v ∈ B₀, v ∈ B) := by
  rcases hA₀ with ⟨iA, lenA, hlenA, rfl⟩
  let Ω' := Ω.rotate iA
  have hΩ' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hlenΩ' : Ω'.length = Ω.length := List.length_rotate Ω iA
  let l₁ := Ω'.take lenA
  let l₂ := Ω'.drop lenA
  have hsplit : Ω' = l₁ ++ l₂ := (List.take_append_drop lenA Ω').symm
  have hmemA : ∀ v, v ∈ l₁ ↔ v ∈ {v | ∃ j < lenA, Ω.getD ((iA + j) % Ω.length) 0 = v} := by
    intro v
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      have hl₁_len : l₁.length = lenA := by simp only [l₁, List.length_take, hlenΩ']; omega
      have hjA : j < lenA := hl₁_len ▸ hj
      have hpos : 0 < Ω.length := by omega
      refine ⟨j, hjA, ?_⟩
      have hlt : (iA + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [l₁, Ω', List.getElem_take, List.getElem_rotate]
      congr 1; rw [Nat.add_comm]
    · rintro ⟨j, hj, rfl⟩
      have hpos : 0 < Ω.length := by omega
      have hlt : (iA + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      have hjl₁ : j < l₁.length := by simp only [l₁, List.length_take, hlenΩ']; omega
      rw [List.getD_eq_getElem _ _ hlt]
      have hget : l₁[j]'hjl₁ = Ω[(iA + j) % Ω.length]'hlt := by
        simp only [l₁, Ω', List.getElem_take, List.getElem_rotate]
        congr 1; rw [Nat.add_comm]
      rw [← hget]
      exact List.getElem_mem hjl₁
  let A : Finset ℕ := l₁.toFinset
  let B : Finset ℕ := l₂.toFinset
  have hA_coe : (A : Set ℕ) = {v | ∃ j < lenA, Ω.getD ((iA + j) % Ω.length) 0 = v} := by
    ext v
    simp only [A, Finset.mem_coe, List.mem_toFinset, hmemA]
  have hB_coe : (B : Set ℕ) =
      {v | ∃ j < Ω.length - lenA, Ω'.getD ((lenA + j) % Ω.length) 0 = v} := by
    ext v
    simp only [B, Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      have hl₂_len : l₂.length = Ω.length - lenA := by simp only [l₂, List.length_drop, hlenΩ']
      have hjB : j < Ω.length - lenA := hl₂_len ▸ hj
      have hlt : (lenA + j) % Ω.length < Ω'.length := by
        rw [hlenΩ', Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨j, hjB, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [l₂, List.getElem_drop, Nat.mod_eq_of_lt (show lenA + j < Ω.length by omega)]
    · rintro ⟨j, hj, rfl⟩
      have hlt : (lenA + j) % Ω.length < Ω'.length := by
        rw [hlenΩ', Nat.mod_eq_of_lt (by omega)]; omega
      have hjl₂ : j < l₂.length := by simp only [l₂, List.length_drop, hlenΩ']; omega
      rw [List.getD_eq_getElem _ _ hlt]
      have hget : l₂[j]'hjl₂ = Ω'[(lenA + j) % Ω.length]'hlt := by
        simp only [l₂, List.getElem_drop, Nat.mod_eq_of_lt (show lenA + j < Ω.length by omega)]
      rw [← hget]
      exact List.getElem_mem hjl₂
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hnd : (l₁ ++ l₂).Nodup := hsplit ▸ hΩ'
    exact (List.nodup_append.mp hnd).2.2 v (List.mem_toFinset.mp hvA) v
      (List.mem_toFinset.mp hvB) rfl
  have hAB_union : A ∪ B = Ω.toFinset := by
    ext v
    simp only [A, B, Finset.mem_union, List.mem_toFinset]
    rw [← List.mem_append, ← hsplit]
    exact List.mem_rotate
  have hB₀_sub : ∀ v ∈ B₀, v ∈ B := by
    intro v hv
    have hvΩ : v ∈ Ω.toFinset := List.mem_toFinset.mpr (hB₀.mem_sites hv)
    rw [← hAB_union, Finset.mem_union] at hvΩ
    rcases hvΩ with hvA | hvB
    · exfalso
      have hvA₀ : v ∈ {v | ∃ j < lenA, Ω.getD ((iA + j) % Ω.length) 0 = v} :=
        (hmemA v).mp (List.mem_toFinset.mp hvA)
      exact Set.disjoint_left.mp hdisj hvA₀ hv
    · exact hvB
  have hA₀_sub : ∀ v ∈ {v | ∃ j < lenA, Ω.getD ((iA + j) % Ω.length) 0 = v}, v ∈ A :=
    fun v hv => List.mem_toFinset.mpr ((hmemA v).mpr hv)
  rcases hA₀_ne with ⟨a₀, ha₀⟩
  rcases hB₀_ne with ⟨b₀, hb₀⟩
  refine ⟨A, B, ⟨⟨iA, lenA, hlenA, hA_coe⟩, hB_coe ▸ isSegment_slice_rotate iA lenA
    (Ω.length - lenA) (by omega), ⟨a₀, hA₀_sub a₀ ha₀⟩, ⟨b₀, hB₀_sub b₀ hb₀⟩,
    hAB_disj, hAB_union⟩, hA₀_sub, hB₀_sub⟩

/-! ## Lemma 8.5 (Depth by interval separators) -/

public section

/-- **Lemma 8.5 (Depth by interval separators)** (Section 8):
for any valid society `S = (G, Ω)`,
`depth(G, Ω) = max_{Ω = A ∪̇ B} λ_G(A, B)`,
where the maximum is taken over all partitions `Ω = A ∪̇ B` into two nonempty segments and is zero
when `|Ω| < 2`. -/
theorem lemma_8_5 {S : Society} (hS : S.IsValid) : S.depth = S.maxIntervalCut := by
  apply le_antisymm
  · -- Direction 1: `S.depth ≤ S.maxIntervalCut` (enlarge transaction intervals to a partition).
    rw [Society.depth_le_iff]
    intro T hT
    rcases Nat.eq_zero_or_pos T.paths.length with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · rcases hT with ⟨hpaths, hdisj, A₀, B₀, hA₀, hB₀, hAB₀, hends⟩
      have hP0_mem : T.paths[0]'hpos ∈ T.paths := List.getElem_mem hpos
      have hA₀_ne : A₀.Nonempty := by
        rcases hends _ hP0_mem with ⟨hf, _⟩ | ⟨_, hl⟩
        · exact ⟨_, hf⟩
        · exact ⟨_, hl⟩
      have hB₀_ne : B₀.Nonempty := by
        rcases hends _ hP0_mem with ⟨_, hl⟩ | ⟨hf, _⟩
        · exact ⟨_, hl⟩
        · exact ⟨_, hf⟩
      obtain ⟨A, B, hpart, hA_sub, hB_sub⟩ :=
        exists_intervalPartition_of_disjoint_segments hS.2.1 hA₀ hB₀ hAB₀ hA₀_ne hB₀_ne
      have hA_range : A ⊆ Finset.range S.graph.n := fun v hv => by
        have hvΩ : v ∈ S.sites := hpart.1.mem_sites hv
        exact Finset.mem_range.mpr (hS.2.2 v hvΩ)
      have hB_range : B ⊆ Finset.range S.graph.n := fun v hv => by
        have hvΩ : v ∈ S.sites := hpart.2.1.mem_sites hv
        exact Finset.mem_range.mpr (hS.2.2 v hvΩ)
      have hex_xy : ∀ i : Fin T.paths.length, ∃ Q : S.graph.XYPath A B,
          ∀ v, v ∈ Q.walk.support ↔ v ∈ T.paths[i].verts := by
        intro i
        have hi_mem : T.paths[i] ∈ T.paths := List.getElem_mem i.2
        obtain ⟨w, hw_path, hw_supp⟩ := path_to_walk (hpaths T.paths[i] hi_mem).1
        rcases hends T.paths[i] hi_mem with ⟨hf, hl⟩ | ⟨hf, hl⟩
        · refine ⟨⟨_, _, hA_sub _ hf, hB_sub _ hl, w, hw_path⟩, fun v => by rw [hw_supp]⟩
        · refine ⟨⟨_, _, hA_sub _ hl, hB_sub _ hf, w.reverse, hw_path.reverse⟩, fun v => ?_⟩
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hw_supp]
      choose Q hQ_supp using hex_xy
      have hDP : S.graph.HasDisjointPaths A B T.paths.length := by
        refine ⟨Q, fun i j hij v hvi hvj => ?_⟩
        exact hdisj i j hij v ((hQ_supp i v).mp hvi) ((hQ_supp j v).mp hvj)
      have hle_cut : T.paths.length ≤ S.graph.minCut A B :=
        (Graph.hasDisjointPaths_iff_le_minCut hS.1 hA_range hB_range).mp hDP
      exact le_trans hle_cut
        (le_csSup S.bddAbove_intervalCuts ⟨A, B, hpart, rfl⟩)
  · -- Direction 2: `S.maxIntervalCut ≤ S.depth` (Menger + shortening to consecutive society vertex
    -- visits).
    rcases Set.eq_empty_or_nonempty
        {k : ℕ | ∃ A B : Finset ℕ, IsIntervalPartition S.sites A B ∧ S.graph.minCut A B = k}
      with hempty | hne
    · unfold Society.maxIntervalCut
      rw [hempty, csSup_empty]
      exact Nat.zero_le _
    · refine csSup_le hne ?_
      rintro k ⟨A, B, hpart, rfl⟩
      have hA_range : A ⊆ Finset.range S.graph.n := fun v hv =>
        Finset.mem_range.mpr (hS.2.2 v (hpart.1.mem_sites hv))
      have hB_range : B ⊆ Finset.range S.graph.n := fun v hv =>
        Finset.mem_range.mpr (hS.2.2 v (hpart.2.1.mem_sites hv))
      have hDP : S.graph.HasDisjointPaths A B (S.graph.minCut A B) :=
        (Graph.hasDisjointPaths_iff_le_minCut hS.1 hA_range hB_range).mpr le_rfl
      rcases hDP with ⟨P, hdisj⟩
      have hshort : ∀ i : Fin (S.graph.minCut A B),
          ∃ R : Path, R.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
            (∀ v ∈ R.inner, v ∉ S.sites) ∧
            R.first ∈ A ∧ R.last ∈ B ∧
            (∀ v ∈ R.verts, v ∈ (P i).walk.support) := by
        intro i
        obtain ⟨a, haA, b, hbB, q, hq_path, hq_sub, hq_inner⟩ :=
          exists_proper_subpath hpart (P i).walk (P i).isPath (P i).start_mem (P i).finish_mem
        have hq_lt : ∀ x ∈ q.support, x < S.graph.n := by
          intro x hx
          have hxP : x ∈ (P i).walk.support := hq_sub x hx
          have hstart_lt : (P i).start < S.graph.n := Finset.mem_range.mp (hA_range (P i).start_mem)
          -- Every vertex of a walk starting at a valid vertex in a valid graph is `< G.n`.
          have hwalk_lt : ∀ {u v : ℕ} (w : S.graph.adj.Walk u v), u < S.graph.n →
              ∀ z ∈ w.support, z < S.graph.n := by
            intro u v w hu
            induction w with
            | nil =>
              intro z hz
              simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              exact hz ▸ hu
            | @cons x y _ hxy _ ih =>
              intro z hz
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact hu
              · exact ih (hS.1.adj_lt hxy).2 z hz
          exact hwalk_lt (P i).walk hstart_lt x hxP
        obtain ⟨R, hR_verts, hR_first, hR_last, hR_in⟩ := walk_to_path q hq_path hq_lt
        refine ⟨R, hR_in, ?_, hR_first ▸ haA, hR_last ▸ hbB, fun v hv => hq_sub v (hR_verts ▸ hv)⟩
        intro v hv
        obtain ⟨hv_mem, hvf, hvl⟩ := Path.inner_mem_and_ne hR_in.1 hR_in.2.1 hv
        exact hq_inner v (hR_verts ▸ hv_mem) (hR_first ▸ hvf) (hR_last ▸ hvl)
      choose R hR_in hR_proper hR_first hR_last hR_sub using hshort
      let T : Transaction := ⟨List.ofFn R⟩
      have hT : T.IsTransaction S := by
        refine ⟨?_, ?_, (A : Set ℕ), (B : Set ℕ), hpart.1, hpart.2.1,
          Finset.disjoint_coe.mpr hpart.2.2.2.2.1, ?_⟩
        · intro Q hQ
          rw [List.mem_ofFn] at hQ
          rcases hQ with ⟨i, rfl⟩
          exact ⟨hR_in i, hR_proper i⟩
        · intro i j hij v hvi hvj
          have hi : i.1 < S.graph.minCut A B := by simpa [T] using i.2
          have hj : j.1 < S.graph.minCut A B := by simpa [T] using j.2
          have hne : (⟨i.1, hi⟩ : Fin (S.graph.minCut A B)) ≠ ⟨j.1, hj⟩ :=
            fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp only [T, Fin.getElem_fin, List.getElem_ofFn] at hvi hvj
          exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne v (hR_sub ⟨i.1, hi⟩ v hvi) (hR_sub ⟨j.1, hj⟩ v hvj)
        · intro Q hQ
          rw [List.mem_ofFn] at hQ
          rcases hQ with ⟨i, rfl⟩
          exact Or.inl ⟨hR_first i, hR_last i⟩
      have hlen : T.paths.length = S.graph.minCut A B := List.length_ofFn
      exact hlen ▸ S.le_depth_of_isTransaction hT

end

end MinorDecomp
