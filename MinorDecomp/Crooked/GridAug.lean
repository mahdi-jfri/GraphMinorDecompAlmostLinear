module

public import MinorDecomp.Crooked.Bijection
public import MinorDecomp.Crooked.GridSep
public import MinorDecomp.Nest.CropAlgo
public import MinorDecomp.Society.Improper
import Mathlib.Data.List.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Augmented grid graph, rotated crooked matchings, and completeness of Lemma 12.1

This file formalizes the graph construction and the completeness half of **Lemma 12.1**
(`lem:r5s-selector`, Section 12) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

* `augGridGraph S m`: attaches an `m × |Ω|` rectangular grid and `m` fresh row terminals
  `t_0, …, t_{m-1}` to the society `S = (G, Ω)`, keeping `G.edges` as edges `0 .. G.m - 1`
  unchanged so original edge identifiers are preserved.
* `augTerminals S m`: the list `[t_0, …, t_{m-1}]` of `m` row terminals in bottom-to-top order.
* `rotatedCrookedMatchings u`: for each cyclic shift `s < u` and crooked permutation `π ∈ S_u`
  (`π[0] ≠ u - 1 ∧ π[u - 1] ≠ 0`), pairs `(s + i) % (2u)` with `(s + u + π[i]) % (2u)` using
  `unrankPerm` from `MinorDecomp/Nest/CropAlgo.lean` so the pure list matches the Word-RAM
  generator identically.
* `augCoord S m`: injective coordinate map from `S.sites ∪ (V(augGridGraph) \ V(G))` into
  `[0 .. m] × [0 .. |Ω|]` mapping every non-`G` edge of `augGridGraph S m` to a 4-neighbor step.
* `lemma_12_1_completeness`: every *improper* crooked transaction of order `u ≥ 2` in `S` forces
  `2 * u ≤ S.sites.length` and extends along disjoint grid arms to a realization of some matching
  in `rotatedCrookedMatchings u` on `augTerminals S (2 * u)` in `augGridGraph S (2 * u)`.
  Consequently, a miss certifies that `S` has no improper crooked transaction of order `u`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## 1. Augmented grid graph -/

/-- Vertex ID of grid cell `(r, c)` (`0 ≤ r < m`, `0 ≤ c < n`) in the augmented graph. -/
def augGridVert (gN n r c : ℕ) : ℕ := gN + r * n + c

/-- Vertex ID of left-side row terminal `t_r` (`0 ≤ r < m`) in the augmented graph. -/
def augTermVert (gN m n r : ℕ) : ℕ := gN + m * n + r

/-- Horizontal edges of the `m × n` grid. -/
def augHorizEdges (gN m n : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun r =>
    (List.range (n - 1)).map fun c =>
      (augGridVert gN n r c, augGridVert gN n r (c + 1))

/-- Vertical edges of the `m × n` grid. -/
def augVertEdges (gN m n : ℕ) : List (ℕ × ℕ) :=
  (List.range (m - 1)).flatMap fun r =>
    (List.range n).map fun c =>
      (augGridVert gN n r c, augGridVert gN n (r + 1) c)

/-- Attachment edges joining each row terminal `t_r` to the left end `(r, 0)` of row `r`. -/
def augTermEdges (gN m n : ℕ) : List (ℕ × ℕ) :=
  if 0 < n then
    (List.range m).map fun r => (augTermVert gN m n r, augGridVert gN n r 0)
  else []

/-- Attachment edges joining the bottom `(0, c)` of each column `c` to the `c`-th society vertex
`Ω[c]`. -/
def augBotEdges (gN m : ℕ) (Ω : List ℕ) : List (ℕ × ℕ) :=
  if 0 < m then
    (List.range Ω.length).map fun c => (augGridVert gN Ω.length 0 c, Ω.getD c 0)
  else []

/-- The augmented graph of Lemma 12.1: `G` plus an `m × |Ω|` grid, `m` fresh
left-side row terminals, and bottom attachments to `Ω`. Original edges of `G` occupy indices
`0 .. G.m - 1` unchanged. -/
def augGridGraph (S : Society) (m : ℕ) : Graph where
  n := S.graph.n + m * S.sites.length + m
  edges := S.graph.edges ++
    augHorizEdges S.graph.n m S.sites.length ++
    augVertEdges S.graph.n m S.sites.length ++
    augTermEdges S.graph.n m S.sites.length ++
    augBotEdges S.graph.n m S.sites

/-- The `m` row terminals `[t_0, …, t_{m-1}]` in bottom-to-top order. -/
def augTerminals (S : Society) (m : ℕ) : List ℕ :=
  (List.range m).map fun r => augTermVert S.graph.n m S.sites.length r

theorem augTerminals_length (S : Society) (m : ℕ) : (augTerminals S m).length = m := by
  simp [augTerminals]

theorem augTerminals_getD (S : Society) (m r : ℕ) (hr : r < m) :
    (augTerminals S m).getD r 0 = augTermVert S.graph.n m S.sites.length r := by
  rw [List.getD_eq_getElem _ _ (by simp [augTerminals, hr])]
  simp [augTerminals]

theorem augTerminals_nodup (S : Society) (m : ℕ) : (augTerminals S m).Nodup := by
  unfold augTerminals
  refine List.nodup_range.map fun a b h => ?_
  unfold augTermVert at h; wr_omega

theorem augTerminals_lt (S : Society) (m : ℕ) :
    ∀ v ∈ augTerminals S m, v < (augGridGraph S m).n := by
  intro v hv
  simp only [augTerminals, List.mem_map, List.mem_range] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  simp only [augGridGraph, augTermVert]; wr_omega

theorem augGridVert_lt {gN m n r c : ℕ} (hr : r < m) (hc : c < n) :
    augGridVert gN n r c < gN + m * n := by
  unfold augGridVert
  have h1 : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at h1
  wr_omega

theorem augGridGraph_isValid {S : Society} (hS : S.IsValid) (m : ℕ) :
    (augGridGraph S m).IsValid := by
  intro e he
  simp only [augGridGraph] at he ⊢
  simp only [List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · have h := hS.1 e he; wr_omega
  · simp only [augHorizEdges, List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, c, hc, rfl⟩ := he
    have h1 := augGridVert_lt (gN := S.graph.n) hr (show c < S.sites.length by wr_omega)
    have h2 := augGridVert_lt (gN := S.graph.n) hr (show c + 1 < S.sites.length by wr_omega)
    exact ⟨by wr_omega, by wr_omega⟩
  · simp only [augVertEdges, List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, c, hc, rfl⟩ := he
    have h1 := augGridVert_lt (gN := S.graph.n) (show r < m by wr_omega) hc
    have h2 := augGridVert_lt (gN := S.graph.n) (show r + 1 < m by wr_omega) hc
    exact ⟨by wr_omega, by wr_omega⟩
  · unfold augTermEdges at he
    split_ifs at he with hn
    · simp only [List.mem_map, List.mem_range] at he
      obtain ⟨r, hr, rfl⟩ := he
      have h2 := augGridVert_lt (gN := S.graph.n) hr hn
      exact ⟨by unfold augTermVert; wr_omega, by wr_omega⟩
    · simp at he
  · unfold augBotEdges at he
    split_ifs at he with hm
    · simp only [List.mem_map, List.mem_range] at he
      obtain ⟨c, hc, rfl⟩ := he
      have h1 := augGridVert_lt (gN := S.graph.n) hm hc
      have h2 : S.sites.getD c 0 < S.graph.n := by
        rw [List.getD_eq_getElem _ _ hc]; exact hS.2.2 _ (List.getElem_mem hc)
      exact ⟨by wr_omega, by wr_omega⟩
    · simp at he

theorem augHorizEdges_length (gN m n : ℕ) :
    (augHorizEdges gN m n).length = m * (n - 1) := by
  unfold augHorizEdges
  rw [List.length_flatMap]
  have hmap : ((List.range m).map fun r => ((List.range (n - 1)).map fun c =>
      (augGridVert gN n r c, augGridVert gN n r (c + 1))).length) =
      List.replicate m (n - 1) := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem augVertEdges_length (gN m n : ℕ) :
    (augVertEdges gN m n).length = (m - 1) * n := by
  unfold augVertEdges
  rw [List.length_flatMap]
  have hmap : ((List.range (m - 1)).map fun r => ((List.range n).map fun c =>
      (augGridVert gN n r c, augGridVert gN n (r + 1) c)).length) =
      List.replicate (m - 1) n := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem augGridGraph_m (S : Society) (m : ℕ) :
    (augGridGraph S m).m = S.graph.m + m * (S.sites.length - 1) + (m - 1) * S.sites.length +
      (if 0 < S.sites.length then m else 0) + (if 0 < m then S.sites.length else 0) := by
  simp only [augGridGraph, Graph.m, List.length_append, augHorizEdges_length, augVertEdges_length]
  have h1 : (augTermEdges S.graph.n m S.sites.length).length = if 0 < S.sites.length then m else 0 := by
    unfold augTermEdges; split_ifs <;> simp
  have h2 : (augBotEdges S.graph.n m S.sites).length = if 0 < m then S.sites.length else 0 := by
    unfold augBotEdges; split_ifs <;> simp
  rw [h1, h2]

theorem society_sites_length_le_n {S : Society} (hS : S.IsValid) :
    S.sites.length ≤ S.graph.n := by
  have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := by
    intro v hv
    exact Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hcard
  exact hcard

theorem augGridGraph_size_ge (S : Society) (m : ℕ) :
    S.size ≤ (augGridGraph S m).size := by
  simp only [Society.size, Graph.size, augGridGraph, Graph.m, List.length_append]
  wr_omega

theorem augGridGraph_size_le {S : Society} (hS : S.IsValid) (m : ℕ) :
    (augGridGraph S m).size ≤ (3 * m + 2) * S.size + 2 * m := by
  have hsn : S.sites.length ≤ S.graph.n := society_sites_length_le_n hS
  have hm := augGridGraph_m S m
  have hn : (augGridGraph S m).n = S.graph.n + m * S.sites.length + m := rfl
  have h1 : m * S.sites.length ≤ m * S.graph.n := Nat.mul_le_mul_left m hsn
  have h2 : m * (S.sites.length - 1) ≤ m * S.graph.n := Nat.mul_le_mul_left m (by wr_omega)
  have h3 : (m - 1) * S.sites.length ≤ m * S.graph.n := Nat.mul_le_mul (by wr_omega) hsn
  have h4 : (if 0 < S.sites.length then m else 0) ≤ m := by split_ifs <;> wr_omega
  have h5 : (if 0 < m then S.sites.length else 0) ≤ S.graph.n := by split_ifs <;> wr_omega
  simp only [Graph.size, Society.size] at *
  have hmul : (3 * m + 2) * (S.graph.n + S.graph.m) =
      3 * (m * S.graph.n) + 2 * S.graph.n + 3 * (m * S.graph.m) + 2 * S.graph.m := by ring
  wr_omega

theorem augGridGraph_edge_orig {S : Society} {m e : ℕ} (he : e < S.graph.m) :
    (augGridGraph S m).edges.getD e (0, 0) = S.graph.edges.getD e (0, 0) := by
  have he' : e < (augGridGraph S m).edges.length := by
    simp only [augGridGraph, List.length_append]; have : S.graph.m = S.graph.edges.length := rfl; wr_omega
  rw [List.getD_eq_getElem _ _ he', List.getD_eq_getElem _ _ he]
  simp only [augGridGraph, List.append_assoc]
  exact List.getElem_append_left he

/-! ## 2. Coordinate map into `[0 .. m] × [0 .. |Ω|]` for grid separation -/

/-- Coordinate map from vertices of `augGridGraph S m` into `[0 .. m] × [0 .. |Ω|]`:
* society vertex `Ω[c]` (`< S.graph.n`) maps to `(0, c + 1)` on the Bottom side;
* grid cell `(r, c)` maps to `(r + 1, c + 1)`;
* terminal `t_r` maps to `(r + 1, 0)` on the Left side. -/
def augCoord (S : Society) (m v : ℕ) : ℕ × ℕ :=
  let gN := S.graph.n
  let n := S.sites.length
  if v < gN then (0, S.sites.idxOf v + 1)
  else if v < gN + m * n then
    let off := v - gN
    (off / n + 1, off % n + 1)
  else
    (v - (gN + m * n) + 1, 0)

theorem augCoord_site {S : Society} (hS : S.IsValid) (m c : ℕ) (hc : c < S.sites.length) :
    augCoord S m (S.sites.getD c 0) = (0, c + 1) := by
  rw [List.getD_eq_getElem _ _ hc]
  have hvlt : S.sites[c]'hc < S.graph.n := hS.2.2 _ (List.getElem_mem hc)
  have hidx : S.sites.idxOf (S.sites[c]'hc) = c := hS.2.1.idxOf_getElem c hc
  dsimp only [augCoord]
  simp [hvlt, hidx]

theorem augCoord_grid {S : Society} {m r c : ℕ} (hr : r < m) (hc : c < S.sites.length) :
    augCoord S m (augGridVert S.graph.n S.sites.length r c) = (r + 1, c + 1) := by
  have hlt := augGridVert_lt (gN := S.graph.n) hr hc
  have hge : ¬ augGridVert S.graph.n S.sites.length r c < S.graph.n := by unfold augGridVert; wr_omega
  have hoff : augGridVert S.graph.n S.sites.length r c - S.graph.n = r * S.sites.length + c := by
    unfold augGridVert; wr_omega
  have hpos : 0 < S.sites.length := by wr_omega
  dsimp only [augCoord]
  simp only [hge, hlt, ↓reduceIte, hoff]
  rw [Nat.mul_comm r S.sites.length, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem augCoord_term {S : Society} {m r : ℕ} :
    augCoord S m (augTermVert S.graph.n m S.sites.length r) = (r + 1, 0) := by
  have hge1 : ¬ augTermVert S.graph.n m S.sites.length r < S.graph.n := by unfold augTermVert; wr_omega
  have hge2 : ¬ augTermVert S.graph.n m S.sites.length r < S.graph.n + m * S.sites.length := by
    unfold augTermVert; wr_omega
  have hoff : augTermVert S.graph.n m S.sites.length r - (S.graph.n + m * S.sites.length) = r := by
    unfold augTermVert; wr_omega
  unfold augCoord
  simp [hge1, hge2, hoff]

/-- A vertex in `augGridGraph S m` belonging to the grid, terminals, or society vertices. -/
def IsRectVert (S : Society) (m v : ℕ) : Prop :=
  v ∈ S.sites ∨ (S.graph.n ≤ v ∧ v < (augGridGraph S m).n)

theorem augCoord_bounds {S : Society} (hS : S.IsValid) {m v : ℕ} (hv : IsRectVert S m v) :
    (augCoord S m v).1 < m + 1 ∧ (augCoord S m v).2 < S.sites.length + 1 := by
  rcases hv with hsite | ⟨hge, hlt⟩
  · have hvlt : v < S.graph.n := hS.2.2 v hsite
    have hidx : S.sites.idxOf v < S.sites.length := List.idxOf_lt_length_of_mem hsite
    unfold augCoord; simp only [hvlt, ↓reduceIte]; exact ⟨by wr_omega, by wr_omega⟩
  · unfold augCoord
    have hnot : ¬ v < S.graph.n := by wr_omega
    simp only [hnot, ↓reduceIte]
    split_ifs with hmid
    · have hn : 0 < S.sites.length := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, Nat.mul_zero] at hmid; wr_omega
      have hdiv : (v - S.graph.n) / S.sites.length < m := by
        rw [Nat.div_lt_iff_lt_mul hn]; wr_omega
      have hmod : (v - S.graph.n) % S.sites.length < S.sites.length := Nat.mod_lt _ hn
      exact ⟨by wr_omega, by wr_omega⟩
    · simp only [augGridGraph] at hlt
      exact ⟨by wr_omega, by wr_omega⟩

/-- Every non-`G` edge of `augGridGraph S m` connects two `IsRectVert` vertices at `GridAdj`
coordinates, and if either endpoint is `< S.graph.n` then it is a society vertex joined to the
unique bottom grid vertex `(0, idxOf v)`. -/
theorem augGridGraph_nonOrig_edge {S : Society} (hS : S.IsValid) {m eid : ℕ}
    (hge : S.graph.m ≤ eid) (hlt : eid < (augGridGraph S m).m) :
    let e := (augGridGraph S m).edges[eid]'hlt
    IsRectVert S m e.1 ∧ IsRectVert S m e.2 ∧
    GridAdj (augCoord S m e.1) (augCoord S m e.2) ∧
    (e.1 < S.graph.n → False) ∧
    (e.2 < S.graph.n → e.2 ∈ S.sites ∧ e.1 = augGridVert S.graph.n S.sites.length 0 (S.sites.idxOf e.2)) ∧
    (∀ r < m, e.1 = augTermVert S.graph.n m S.sites.length r → e.2 = augGridVert S.graph.n S.sites.length r 0) ∧
    (∀ r < m, e.2 = augTermVert S.graph.n m S.sites.length r → False) := by
  have hmem : (augGridGraph S m).edges[eid]'hlt ∈
      augHorizEdges S.graph.n m S.sites.length ++
      augVertEdges S.graph.n m S.sites.length ++
      augTermEdges S.graph.n m S.sites.length ++
      augBotEdges S.graph.n m S.sites := by
    have heq : (augGridGraph S m).edges = S.graph.edges ++
        (augHorizEdges S.graph.n m S.sites.length ++
         augVertEdges S.graph.n m S.sites.length ++
         augTermEdges S.graph.n m S.sites.length ++
         augBotEdges S.graph.n m S.sites) := by
      simp [augGridGraph, List.append_assoc]
    have hidx : eid - S.graph.edges.length <
        (augHorizEdges S.graph.n m S.sites.length ++
         augVertEdges S.graph.n m S.sites.length ++
         augTermEdges S.graph.n m S.sites.length ++
         augBotEdges S.graph.n m S.sites).length := by
      have := congrArg List.length heq
      rw [List.length_append] at this
      have : S.graph.m = S.graph.edges.length := rfl
      have : (augGridGraph S m).m = (augGridGraph S m).edges.length := rfl
      wr_omega
    have hget : (S.graph.edges ++
        (augHorizEdges S.graph.n m S.sites.length ++
         augVertEdges S.graph.n m S.sites.length ++
         augTermEdges S.graph.n m S.sites.length ++
         augBotEdges S.graph.n m S.sites))[eid]'(by rw [← heq]; exact hlt) =
        (augHorizEdges S.graph.n m S.sites.length ++
         augVertEdges S.graph.n m S.sites.length ++
         augTermEdges S.graph.n m S.sites.length ++
         augBotEdges S.graph.n m S.sites)[eid - S.graph.edges.length]'hidx :=
      List.getElem_append_right (by exact hge)
    have hget' : (augGridGraph S m).edges[eid]'hlt =
        (augHorizEdges S.graph.n m S.sites.length ++
         augVertEdges S.graph.n m S.sites.length ++
         augTermEdges S.graph.n m S.sites.length ++
         augBotEdges S.graph.n m S.sites)[eid - S.graph.edges.length]'hidx := by
      simpa [heq] using hget
    rw [hget']
    exact List.getElem_mem hidx
  generalize (augGridGraph S m).edges[eid]'hlt = e at hmem ⊢
  simp only [List.mem_append] at hmem
  rcases hmem with ((hmem | hmem) | hmem) | hmem
  · simp only [augHorizEdges, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    obtain ⟨r, hr, c, hc, rfl⟩ := hmem
    have h1 := augGridVert_lt (gN := S.graph.n) hr (show c < S.sites.length by wr_omega)
    have h2 := augGridVert_lt (gN := S.graph.n) hr (show c + 1 < S.sites.length by wr_omega)
    refine ⟨Or.inr ⟨by unfold augGridVert; wr_omega, by simp only [augGridGraph]; wr_omega⟩,
      Or.inr ⟨by unfold augGridVert; wr_omega, by simp only [augGridGraph]; wr_omega⟩, ?_,
      by unfold augGridVert; wr_omega, by unfold augGridVert; wr_omega,
      fun r' _ h => by unfold augTermVert at h; wr_omega,
      fun r' _ h => by unfold augTermVert at h; wr_omega⟩
    rw [augCoord_grid hr (by wr_omega), augCoord_grid hr (by wr_omega)]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  · simp only [augVertEdges, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    obtain ⟨r, hr, c, hc, rfl⟩ := hmem
    have h1 := augGridVert_lt (gN := S.graph.n) (show r < m by wr_omega) hc
    have h2 := augGridVert_lt (gN := S.graph.n) (show r + 1 < m by wr_omega) hc
    refine ⟨Or.inr ⟨by unfold augGridVert; wr_omega, by simp only [augGridGraph]; wr_omega⟩,
      Or.inr ⟨by unfold augGridVert; wr_omega, by simp only [augGridGraph]; wr_omega⟩, ?_,
      by unfold augGridVert; wr_omega, by unfold augGridVert; wr_omega,
      fun r' _ h => by unfold augTermVert at h; wr_omega,
      fun r' _ h => by unfold augTermVert at h; wr_omega⟩
    rw [augCoord_grid (by wr_omega) hc, augCoord_grid (by wr_omega) hc]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  · unfold augTermEdges at hmem
    split_ifs at hmem with hn
    · simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨r, hr, rfl⟩ := hmem
      have h2 := augGridVert_lt (gN := S.graph.n) hr hn
      refine ⟨Or.inr ⟨by unfold augTermVert; wr_omega, by simp only [augGridGraph, augTermVert]; wr_omega⟩,
        Or.inr ⟨by unfold augGridVert; wr_omega, by simp only [augGridGraph]; wr_omega⟩, ?_,
        by unfold augTermVert; wr_omega, by unfold augGridVert; wr_omega,
        fun r' _ h => by
          have hr' : r = r' := by unfold augTermVert at h; wr_omega
          subst hr'; rfl,
        fun r' _ h => by unfold augTermVert at h; wr_omega⟩
      rw [augCoord_term, augCoord_grid hr hn]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · simp at hmem
  · unfold augBotEdges at hmem
    split_ifs at hmem with hm
    · simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨c, hc, rfl⟩ := hmem
      have h1 := augGridVert_lt (gN := S.graph.n) hm hc
      have hsite : S.sites.getD c 0 ∈ S.sites := by
        rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
      have hidx : S.sites.idxOf (S.sites.getD c 0) = c := by
        rw [List.getD_eq_getElem _ _ hc]; exact hS.2.1.idxOf_getElem c hc
      refine ⟨Or.inr ⟨by unfold augGridVert; wr_omega, by simp only [augGridGraph]; wr_omega⟩,
        Or.inl hsite, ?_, by unfold augGridVert; wr_omega,
        fun _ => ⟨hsite, by rw [hidx]⟩,
        fun r' _ h => by unfold augTermVert at h; wr_omega,
        fun r' _ h => by
          have := hS.2.2 _ hsite; unfold augTermVert at h; wr_omega⟩
      rw [augCoord_grid hm hc, augCoord_site hS m c hc]
      exact Or.inr ⟨rfl, Or.inr rfl⟩
    · simp at hmem

/-! ## 3. Rotated crooked matchings (`rotatedCrookedMatchings`) -/

/-- Pair `(s + i) % (2u)` with `(s + u + π[i]) % (2u)` for `i = 0 .. u - 1`. -/
def rotPermToPairs (u s : ℕ) (π : List ℕ) : List (ℕ × ℕ) :=
  (List.range u).map fun i => ((s + i) % (2 * u), (s + u + π.getD i 0) % (2 * u))

/-- All cyclic rotations (`s < u`) of crooked boundary matchings on `2 * u` terminals, matching
the order emitted by the Word-RAM generator (`genRotCrookedMatchings`). -/
def rotatedCrookedMatchings (u : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range u).flatMap fun s =>
    (List.range (Nat.factorial u)).filterMap fun idx =>
      let π := unrankPerm u idx
      if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then
        some (rotPermToPairs u s π)
      else none

theorem rotatedCrookedMatchings_spec {u : ℕ} (pairs : List (ℕ × ℕ)) :
    pairs ∈ rotatedCrookedMatchings u ↔
      ∃ s < u, ∃ π, IsCrookedPermList u π ∧ pairs = rotPermToPairs u s π := by
  simp only [rotatedCrookedMatchings, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨s, hs, idx, _, h⟩
    split_ifs at h with hc
    exact ⟨s, hs, unrankPerm u idx, ⟨unrankPerm_perm u idx, hc.1, hc.2⟩, (Option.some.inj h).symm⟩
  · rintro ⟨s, hs, π, hπ, rfl⟩
    obtain ⟨idx, hidx, hEq⟩ := unrankPerm_surj hπ.1
    refine ⟨s, hs, idx, hidx, ?_⟩
    rw [hEq]
    split_ifs with hc
    · rfl
    · exact (hc ⟨hπ.2.1, hπ.2.2⟩).elim

theorem rotatedCrookedMatchings_length_le (u : ℕ) :
    (rotatedCrookedMatchings u).length ≤ u * Nat.factorial u := by
  unfold rotatedCrookedMatchings
  rw [List.length_flatMap]
  have hle : ∀ s ∈ List.range u,
      ((List.range (Nat.factorial u)).filterMap fun idx =>
        let π := unrankPerm u idx
        if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then
          some (rotPermToPairs u s π)
        else none).length ≤ Nat.factorial u := fun _ _ =>
    (List.length_filterMap_le _ _).trans (by simp)
  have hsum : ∀ (l : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro l f B hf
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hf a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      wr_omega
  simpa using hsum (List.range u) _ (Nat.factorial u) hle

theorem isPartialMatching_rotPermToPairs {u s : ℕ} {π : List ℕ} (hπ : π.Perm (List.range u)) :
    IsPartialMatching (2 * u) (rotPermToPairs u s π) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [IsPartialMatching, rotPermToPairs]
  have h2u : 0 < 2 * u := by wr_omega
  have hπlen : π.length = u := hπ.length_eq.trans List.length_range
  have hπnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hπlt : ∀ i < u, π.getD i 0 < u := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_range.mp (hπ.subset (List.getElem_mem _))
  have hmod_inj : ∀ a b : ℕ, a < 2 * u → b < 2 * u → (s + a) % (2 * u) = (s + b) % (2 * u) → a = b := by
    intro a b ha hb heq
    have h1 := Nat.modEq_iff_dvd.mp heq
    -- Direct arithmetic via `s % (2*u)`:
    have h2 : (s % (2 * u) + a) % (2 * u) = (s % (2 * u) + b) % (2 * u) := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
    wr_set r := s % (2 * u)
    have hr : r < 2 * u := Nat.mod_lt s h2u
    by_cases hA : r + a < 2 * u <;> by_cases hB : r + b < 2 * u
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h2; wr_omega
    · rw [Nat.mod_eq_of_lt hA, show r + b = (r + b - 2 * u) + 2 * u by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2; wr_omega
    · rw [Nat.mod_eq_of_lt hB, show r + a = (r + a - 2 * u) + 2 * u by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2; wr_omega
    · rw [show r + a = (r + a - 2 * u) + 2 * u by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega),
        show r + b = (r + b - 2 * u) + 2 * u by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at h2
      wr_omega
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [rotPermToPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    refine ⟨Nat.mod_lt _ h2u, Nat.mod_lt _ h2u, fun heq => ?_⟩
    have hpi := hπlt i hi
    have heq' : (s + i) % (2 * u) = (s + (u + π.getD i 0)) % (2 * u) := by
      simpa [Nat.add_assoc] using heq
    have := hmod_inj i (u + π.getD i 0) (by wr_omega) (by wr_omega) heq'
    wr_omega
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [rotPermToPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      intro heq
      have hpi := hπlt i hi
      have heq' : (s + i) % (2 * u) = (s + (u + π.getD i 0)) % (2 * u) := by
        simpa [Nat.add_assoc] using heq
      have := hmod_inj i (u + π.getD i 0) (by wr_omega) (by wr_omega) heq'
      wr_omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hxi hxj
      have hi' : i < u := by simpa [rotPermToPairs] using hi
      have hj' : j < u := by simpa [rotPermToPairs] using hj
      simp only [rotPermToPairs, List.getElem_map, List.getElem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      have hpi := hπlt i hi'
      have hpj := hπlt j hj'
      rcases hxi with rfl | rfl <;> rcases hxj with heq | heq
      · have := hmod_inj i j (by wr_omega) (by wr_omega) heq; wr_omega
      · have heq' : (s + i) % (2 * u) = (s + (u + π.getD j 0)) % (2 * u) := by
          simpa [Nat.add_assoc] using heq
        have := hmod_inj i (u + π.getD j 0) (by wr_omega) (by wr_omega) heq'; wr_omega
      · have heq' : (s + (u + π.getD i 0)) % (2 * u) = (s + j) % (2 * u) := by
          simpa [Nat.add_assoc] using heq
        have := hmod_inj (u + π.getD i 0) j (by wr_omega) (by wr_omega) heq'; wr_omega
      · have heq' : (s + (u + π.getD i 0)) % (2 * u) = (s + (u + π.getD j 0)) % (2 * u) := by
          simpa [Nat.add_assoc] using heq
        have h1 := hmod_inj (u + π.getD i 0) (u + π.getD j 0) (by wr_omega) (by wr_omega) heq'
        have h2 : π[i]'(by wr_omega) = π[j]'(by wr_omega) := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; wr_omega
        have := (List.Nodup.getElem_inj_iff hπnd).mp h2
        wr_omega

theorem rotatedCrookedMatchings_isPartialMatching {u : ℕ} :
    ∀ M ∈ rotatedCrookedMatchings u, IsPartialMatching (2 * u) M := by
  intro M hM
  obtain ⟨s, _, π, hπ, rfl⟩ := (rotatedCrookedMatchings_spec M).mp hM
  exact isPartialMatching_rotPermToPairs hπ.1

/-- Convert a permutation list `π` of `List.range u` to an `Equiv.Perm (Fin u)`. -/
noncomputable def listToPerm {u : ℕ} (π : List ℕ) (hπ : π.Perm (List.range u)) : Equiv.Perm (Fin u) :=
  let f : Fin u → Fin u := fun i =>
    ⟨π.getD i.1 0, by
      have hlen : π.length = u := hπ.length_eq.trans List.length_range
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.mem_range.mp (hπ.subset (List.getElem_mem _))⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hlen : π.length = u := hπ.length_eq.trans List.length_range
    have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
    have hval : π[a.1]'(by wr_omega) = π[b.1]'(by wr_omega) := by
      have h1 := congrArg Fin.val hab
      dsimp only [f] at h1
      rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

theorem isCrookedPairing_rotPermToPairs {u s : ℕ} (hu : 2 ≤ u) {π : List ℕ}
    (hπ : IsCrookedPermList u π) :
    IsCrookedPairing (List.range (2 * u)) (rotPermToPairs u s π) := by
  let a : Fin u → ℕ := fun i => (s + i.1) % (2 * u)
  let b : Fin u → ℕ := fun j => (s + u + j.1) % (2 * u)
  let eπ : Equiv.Perm (Fin u) := listToPerm π hπ.1
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) (List.range (2 * u)) := by
    refine ⟨s, ?_⟩
    have heq : List.ofFn a ++ List.ofFn b = (List.range (2 * u)).rotate s := by
      apply List.ext_getElem (by simp; wr_omega)
      intro k hk _
      rw [List.getElem_rotate, List.getElem_range]
      simp only [List.length_range]
      by_cases hku : k < u
      · rw [List.getElem_append_left (by simp [hku]), List.getElem_ofFn]
        dsimp only [a]; congr 1; wr_omega
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]
        simp only [List.length_ofFn, b]
        congr 1; wr_omega
    rw [heq]
  have hbp : rotPermToPairs u s π = bijectionPairs a b eπ := by
    apply List.ext_getElem (by simp [rotPermToPairs, bijectionPairs])
    intro k hk _
    have hku : k < u := by simpa [rotPermToPairs] using hk
    simp [rotPermToPairs, bijectionPairs, a, b, eπ, listToPerm]
  rw [hbp]
  apply (isCrookedPairing_bijection_iff hu List.nodup_range a b hord eπ).mpr
  refine ⟨fun h => hπ.2.1 ?_, fun h => hπ.2.2 ?_⟩
  · exact congrArg Fin.val h
  · exact congrArg Fin.val h

theorem rotatedCrookedMatchings_isCrooked {u : ℕ} (hu : 2 ≤ u) {M : List (ℕ × ℕ)}
    (hM : M ∈ rotatedCrookedMatchings u) :
    M.length = u ∧ IsCrookedPairing (List.range (2 * u)) M := by
  obtain ⟨s, _, π, hπ, rfl⟩ := (rotatedCrookedMatchings_spec M).mp hM
  exact ⟨by simp [rotPermToPairs], isCrookedPairing_rotPermToPairs hu hπ⟩

/-! ## 4. Completeness of `rotatedCrookedMatchings` on `List.range (2 * u)` -/

/-- Every crooked pairing of order `u ≥ 2` on `List.range (2 * u)` matches some entry of
`rotatedCrookedMatchings u` as a multiset of unordered pairs. -/
theorem exists_mem_rotatedCrookedMatchings {u : ℕ} (hu : 2 ≤ u) {pairs : List (ℕ × ℕ)}
    (hlen : pairs.length = u) (hcr : IsCrookedPairing (List.range (2 * u)) pairs) :
    ∃ M ∈ rotatedCrookedMatchings u,
      (pairs.map fun p => s(p.1, p.2)).Perm (M.map fun p => s(p.1, p.2)) := by
  classical
  obtain ⟨a, b, π, e, ⟨r, hsub⟩, hmatch⟩ := hcr.1.exists_banks_perm List.nodup_range
  have hlen_ab : (List.ofFn a ++ List.ofFn b).length = ((List.range (2 * u)).rotate r).length := by
    simp [hlen]; wr_omega
  have hab_eq : List.ofFn a ++ List.ofFn b = (List.range (2 * u)).rotate r :=
    hsub.eq_of_length hlen_ab
  have hget_a : ∀ i : Fin pairs.length, a i = (r + i.1) % (2 * u) := fun i => by
    have h1 : (List.ofFn a ++ List.ofFn b)[i.1]'(by simp; wr_omega) =
        ((List.range (2 * u)).rotate r)[i.1]'(by simp; wr_omega) := by
      simp [hab_eq]
    rw [List.getElem_append_left (by simp), List.getElem_ofFn, List.getElem_rotate,
      List.getElem_range] at h1
    simpa [List.length_range, Nat.add_comm] using h1
  have hget_b : ∀ j : Fin pairs.length, b j = (r + u + j.1) % (2 * u) := fun j => by
    have h1 : (List.ofFn a ++ List.ofFn b)[u + j.1]'(by simp [hlen]; wr_omega) =
        ((List.range (2 * u)).rotate r)[u + j.1]'(by simp; wr_omega) := by
      simp [hab_eq]
    rw [List.getElem_append_right (by simp [hlen]), List.getElem_ofFn, List.getElem_rotate,
      List.getElem_range] at h1
    simp only [List.length_ofFn, hlen, List.length_range] at h1
    have hsub_j : u + j.1 - u = j.1 := by wr_omega
    simp only [hsub_j] at h1
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1
  -- Extract crookedness of `π`: `π 0 ≠ u - 1 ∧ π (u - 1) ≠ 0`.
  have hperm_bp : (pairs.map fun p => s(p.1, p.2)).Perm
      ((bijectionPairs a b π).map fun p => s(p.1, p.2)) := by
    have hnd1 : (pairs.map fun p => s(p.1, p.2)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      apply Fin.ext
      by_contra hne
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hcr.1.1).2
      have hhi : i < pairs.length := by simpa using hi
      have hhj : j < pairs.length := by simpa using hj
      simp only [List.getElem_map, Sym2.eq_iff] at heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpw i j hhi hhj hlt (a := pairs[i].1) (by simp) (by simp [h1])
        · exact hpw i j hhi hhj hlt (a := pairs[i].1) (by simp) (by simp [h1])
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpw j i hhj hhi hgt (a := pairs[i].1) (by simp [h1]) (by simp)
        · exact hpw j i hhj hhi hgt (a := pairs[i].1) (by simp [h1]) (by simp)
    have htb_bp := isTwoBankPairing_bijection List.nodup_range a b ⟨r, hsub⟩ π
    have hnd2 : ((bijectionPairs a b π).map fun p => s(p.1, p.2)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      apply Fin.ext
      by_contra hne
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp htb_bp.1).2
      have hhi : i < (bijectionPairs a b π).length := by simpa using hi
      have hhj : j < (bijectionPairs a b π).length := by simpa using hj
      simp only [List.getElem_map, Sym2.eq_iff] at heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpw i j hhi hhj hlt (a := (bijectionPairs a b π)[i].1) (by simp) (by simp [h1])
        · exact hpw i j hhi hhj hlt (a := (bijectionPairs a b π)[i].1) (by simp) (by simp [h1])
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpw j i hhj hhi hgt (a := (bijectionPairs a b π)[i].1) (by simp [h1]) (by simp)
        · exact hpw j i hhj hhi hgt (a := (bijectionPairs a b π)[i].1) (by simp [h1]) (by simp)
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro s
    rw [List.mem_map, List.mem_map]
    simp only [List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨(a (e ⟨k, hk⟩), b (π (e ⟨k, hk⟩))),
        ⟨(e ⟨k, hk⟩).1, by simp [bijectionPairs], by simp [bijectionPairs]⟩, ?_⟩
      rcases hmatch ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2]
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, Sym2.eq_swap]
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hkp : k < pairs.length := by simpa [bijectionPairs] using hk
      let k' : Fin pairs.length := e.symm ⟨k, hkp⟩
      refine ⟨pairs[k'.1]'k'.2, ⟨k'.1, k'.2, rfl⟩, ?_⟩
      have hek : e k' = ⟨k, hkp⟩ := Equiv.apply_symm_apply e _
      have hbp_k : (bijectionPairs a b π)[k]'hk = (a ⟨k, hkp⟩, b (π ⟨k, hkp⟩)) := by
        simp [bijectionPairs]
      rw [hbp_k]
      rcases hmatch k' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek]
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek, Sym2.eq_swap]
  have hcr_bp := (IsCrookedPairing.of_unordered_perm hperm_bp).mp hcr
  have ⟨hπ0, hπm⟩ := (isCrookedPairing_bijection_iff (by wr_omega) List.nodup_range a b ⟨r, hsub⟩ π).mp hcr_bp
  -- Reduce `r % (2 * u)` to `s < u` (swapping boundaries via `π.symm` if `r % (2 * u) ≥ u`).
  have hcast_perm : ∀ (σ : Equiv.Perm (Fin pairs.length)),
      (σ ⟨0, by wr_omega⟩).1 ≠ u - 1 → (σ ⟨pairs.length - 1, by wr_omega⟩).1 ≠ 0 →
      let πL := List.ofFn fun i : Fin u => (σ ⟨i.1, by wr_omega⟩).1
      IsCrookedPermList u πL := by
    intro σ h0 hm
    refine ⟨?_, ?_, ?_⟩
    · have hnd : (List.ofFn fun i : Fin u => (σ ⟨i.1, by wr_omega⟩).1).Nodup := by
        rw [List.nodup_ofFn]
        intro i j hij
        have h1 : (⟨i.1, by wr_omega⟩ : Fin pairs.length) = ⟨j.1, by wr_omega⟩ := σ.injective (Fin.ext hij)
        exact Fin.ext (congrArg (Fin.val (n := pairs.length)) h1)
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
      intro x
      simp only [List.mem_ofFn, List.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; have := (σ ⟨i.1, by wr_omega⟩).2; wr_omega
      · intro hx
        let j := σ.symm ⟨x, by wr_omega⟩
        refine ⟨⟨j.1, by wr_omega⟩, ?_⟩
        have := Equiv.apply_symm_apply σ ⟨x, by wr_omega⟩
        exact congrArg Fin.val this
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_ofFn]; exact h0
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_ofFn]
      have hidx : (⟨u - 1, by wr_omega⟩ : Fin pairs.length) = ⟨pairs.length - 1, by wr_omega⟩ :=
        Fin.ext (by dsimp only; wr_omega)
      simpa [hidx] using hm
  have hrmod : r % (2 * u) < 2 * u := Nat.mod_lt r (by wr_omega)
  by_cases hrs : r % (2 * u) < u
  · wr_set s := r % (2 * u)
    let πL : List ℕ := List.ofFn fun i : Fin u => (π ⟨i.1, by wr_omega⟩).1
    have hπL : IsCrookedPermList u πL := hcast_perm π
      (fun h => hπ0 (Fin.ext (by simpa [hlen] using h)))
      (fun h => hπm (Fin.ext (by simpa using h)))
    refine ⟨rotPermToPairs u s πL, (rotatedCrookedMatchings_spec _).mpr ⟨s, hrs, πL, hπL, rfl⟩, ?_⟩
    have heq : bijectionPairs a b π = rotPermToPairs u s πL := by
      apply List.ext_getElem (by simp [bijectionPairs, rotPermToPairs, hlen])
      intro k hk _
      have hku : k < u := by simpa [bijectionPairs, hlen] using hk
      simp only [bijectionPairs, rotPermToPairs, List.getElem_ofFn, List.getElem_map,
        List.getElem_range]
      rw [hget_a ⟨k, by wr_omega⟩, hget_b (π ⟨k, by wr_omega⟩)]
      have hgetπ : πL.getD k 0 = (π ⟨k, by wr_omega⟩).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [πL, hku])]; simp [πL]
      rw [hgetπ]
      refine Prod.ext ?_ ?_
      · dsimp only [s]; rw [Nat.mod_add_mod]
      · dsimp only [s]
        rw [Nat.add_assoc (r % (2 * u)), Nat.mod_add_mod, ← Nat.add_assoc]
    rwa [← heq]
  · wr_set s := r % (2 * u) - u
    have hs_lt : s < u := by wr_omega
    let πL : List ℕ := List.ofFn fun i : Fin u => (π.symm ⟨i.1, by wr_omega⟩).1
    have hπs0 : (π.symm ⟨0, by wr_omega⟩).1 ≠ u - 1 := fun h => by
      have h1 : π.symm ⟨0, by wr_omega⟩ = ⟨pairs.length - 1, by wr_omega⟩ := Fin.ext (by simp [h, hlen])
      have h2 := congrArg π h1
      simp only [Equiv.apply_symm_apply] at h2
      exact hπm h2.symm
    have hπsm : (π.symm ⟨pairs.length - 1, by wr_omega⟩).1 ≠ 0 := fun h => by
      have h1 : π.symm ⟨pairs.length - 1, by wr_omega⟩ = ⟨0, by wr_omega⟩ := Fin.ext h
      have h2 := congrArg π h1
      simp only [Equiv.apply_symm_apply] at h2
      exact hπ0 h2.symm
    have hπL : IsCrookedPermList u πL := hcast_perm π.symm hπs0 hπsm
    refine ⟨rotPermToPairs u s πL, (rotatedCrookedMatchings_spec _).mpr ⟨s, hs_lt, πL, hπL, rfl⟩, ?_⟩
    refine hperm_bp.trans ?_
    have htb_bp := isTwoBankPairing_bijection List.nodup_range a b ⟨r, hsub⟩ π
    have htb_rot := (isCrookedPairing_rotPermToPairs hu hπL (s := s)).1
    have hnd_sym : ∀ l : List (ℕ × ℕ), (pairEnds l).Nodup → (l.map fun p => s(p.1, p.2)).Nodup := by
      intro l hl
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      apply Fin.ext; by_contra hne
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hl).2
      have hhi : i < l.length := by simpa using hi
      have hhj : j < l.length := by simpa using hj
      simp only [List.getElem_map, Sym2.eq_iff] at heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpw i j hhi hhj hlt (a := l[i].1) (by simp) (by simp [h1])
        · exact hpw i j hhi hhj hlt (a := l[i].1) (by simp) (by simp [h1])
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hpw j i hhj hhi hgt (a := l[i].1) (by simp [h1]) (by simp)
        · exact hpw j i hhj hhi hgt (a := l[i].1) (by simp [h1]) (by simp)
    rw [List.perm_ext_iff_of_nodup (hnd_sym _ htb_bp.1) (hnd_sym _ htb_rot.1)]
    have hmod_a : ∀ i : Fin pairs.length, (r + i.1) % (2 * u) = (s + u + i.1) % (2 * u) := fun i => by
      have : r % (2 * u) = s + u := by wr_omega
      rw [← Nat.mod_add_mod, this]
    have hmod_b : ∀ j : Fin pairs.length, (r + u + j.1) % (2 * u) = (s + j.1) % (2 * u) := fun j => by
      have : r % (2 * u) = s + u := by wr_omega
      calc (r + u + j.1) % (2 * u)
          = (r + (u + j.1)) % (2 * u) := by rw [Nat.add_assoc]
        _ = (r % (2 * u) + (u + j.1)) % (2 * u) := (Nat.mod_add_mod _ _ _).symm
        _ = ((s + j.1) + 2 * u) % (2 * u) := by rw [this]; congr 1; wr_omega
        _ = (s + j.1) % (2 * u) := Nat.add_mod_right _ _
    intro p
    simp only [List.mem_map, bijectionPairs, rotPermToPairs, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      let j := π i
      refine ⟨((s + j.1) % (2 * u), (s + u + πL.getD j.1 0) % (2 * u)),
        ⟨j.1, by have := j.2; wr_omega, rfl⟩, ?_⟩
      have hgetπ : πL.getD j.1 0 = i.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [πL]; have := j.2; wr_omega)]
        simp [πL, j]
      rw [hgetπ, hget_a i, hget_b j, hmod_a i, hmod_b j, Sym2.eq_swap]
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      let i := π.symm ⟨j, by wr_omega⟩
      refine ⟨(a i, b (π i)), ⟨i, rfl⟩, ?_⟩
      have hgetπ : πL.getD j 0 = i.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [πL, hj])]; simp [πL, i]
      have hπi : π i = ⟨j, by wr_omega⟩ := Equiv.apply_symm_apply π _
      rw [hgetπ, hπi, hget_a i, hget_b ⟨j, by wr_omega⟩, hmod_a i, hmod_b ⟨j, by wr_omega⟩, Sym2.eq_swap]

/-! ## 5. Building disjoint grid arms and proving completeness (`lemma_12_1_completeness`) -/

private theorem getLastD_append_of_ne_nil {α : Type*} (l₁ : List α) {l₂ : List α}
    (h : l₂ ≠ []) (d : α) : (l₁ ++ l₂).getLastD d = l₂.getLastD d := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ h]

/-- Concatenating two paths `P` and `Q` sharing only `P.last = Q.first` yields a simple path. -/
def Path.concat (P Q : Path) : Path where
  verts := P.verts ++ Q.verts.tail
  edges := P.edges ++ Q.edges

theorem Path.concat_isPathIn {G : Graph} {V E : Set ℕ} {P Q : Path}
    (hP : P.IsPathIn G V E) (hQ : Q.IsPathIn G V E)
    (hlink : P.last = Q.first)
    (hdisj : ∀ v ∈ P.verts, v ∈ Q.verts.tail → False) :
    (P.concat Q).IsPathIn G V E := by
  have hQlen : 1 ≤ Q.verts.length := List.length_pos_of_ne_nil hQ.1
  have hPlen : 1 ≤ P.verts.length := List.length_pos_of_ne_nil hP.1
  have hQt_len : Q.verts.tail.length = Q.verts.length - 1 := List.length_tail
  have hQnd : Q.verts.tail.Nodup := hQ.2.1.sublist (List.tail_sublist _)
  refine ⟨by simp [Path.concat, hP.1],
    List.nodup_append.mpr ⟨hP.2.1, hQnd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩,
    by simp [Path.concat, hQt_len]; have := hP.2.2.1; have := hQ.2.2.1; wr_omega,
    fun v hv => by
      simp only [Path.concat, List.mem_append] at hv
      rcases hv with h1 | h2
      · exact hP.2.2.2.1 v h1
      · exact hQ.2.2.2.1 v (List.mem_of_mem_tail h2), ?_⟩
  intro ⟨i, hi⟩
  have hPe := hP.2.2.1
  have hQe := hQ.2.2.1
  by_cases hiP : i < P.edges.length
  · obtain ⟨hgm, heE, hjoin⟩ := hP.2.2.2.2 ⟨i, hiP⟩
    have heq : (P.concat Q).edges[i]'hi = P.edges[i]'hiP := List.getElem_append_left hiP
    have hv0 : (P.concat Q).verts.getD i 0 = P.verts.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [Path.concat]; wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_append_left (by wr_omega)
    have hv1 : (P.concat Q).verts.getD (i + 1) 0 = P.verts.getD (i + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [Path.concat]; wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_append_left (by wr_omega)
    simp only [Fin.getElem_fin]
    refine ⟨by rwa [heq], by rwa [heq], ?_⟩
    rw [hv0, hv1]; simpa [Graph.edge, heq] using hjoin
  · have hiQ : i - P.edges.length < Q.edges.length := by
      simp only [Path.concat, List.length_append] at hi; wr_omega
    obtain ⟨hgm, heE, hjoin⟩ := hQ.2.2.2.2 ⟨i - P.edges.length, hiQ⟩
    have heq : (P.concat Q).edges[i]'hi = Q.edges[i - P.edges.length]'hiQ :=
      List.getElem_append_right (by wr_omega)
    have hv1 : (P.concat Q).verts.getD (i + 1) 0 = Q.verts.getD (i - P.edges.length + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [Path.concat, hQt_len]; wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
      simp only [Path.concat]
      rw [List.getElem_append_right (by wr_omega), List.getElem_tail]
      congr 1; wr_omega
    have hv0 : (P.concat Q).verts.getD i 0 = Q.verts.getD (i - P.edges.length) 0 := by
      by_cases h0 : i = P.edges.length
      · subst h0
        simp only [Nat.sub_self]
        rw [List.getD_eq_getElem _ _ (by simp [Path.concat]; wr_omega)]
        simp only [Path.concat]
        rw [List.getElem_append_left (by wr_omega)]
        have hlast : P.verts[P.edges.length]'(by wr_omega) = P.last := by
          unfold Path.last
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
          have hsub : P.verts.length - 1 = P.edges.length := by wr_omega
          rw [hsub, List.getElem?_eq_getElem (by wr_omega)]
          rfl
        have hfirst : Q.verts.getD 0 0 = Q.first := by
          cases hqv : Q.verts with
          | nil => exact (hQ.1 hqv).elim
          | cons a tl => unfold Path.first; rw [hqv]; rfl
        rw [hlast, hfirst, hlink]
      · rw [List.getD_eq_getElem _ _ (by simp [Path.concat, hQt_len]; wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
        simp only [Path.concat]
        rw [List.getElem_append_right (by wr_omega), List.getElem_tail]
        congr 1; wr_omega
    simp only [Fin.getElem_fin]
    refine ⟨by rwa [heq], by rwa [heq], ?_⟩
    rw [hv0, hv1]; simpa [Graph.edge, heq] using hjoin

/-- Helper: finding an edge index in `augGridGraph S m` from `e ∈ (augGridGraph S m).edges`. -/
private theorem exists_path_of_adj_list {G : Graph} {vs : List ℕ}
    (hne : vs ≠ []) (hnd : vs.Nodup) (hV : ∀ v ∈ vs, v < G.n)
    (hstep : ∀ i (hi : i + 1 < vs.length),
      ∃ eid, ∃ heid : eid < G.m, Joins (G.edge ⟨eid, heid⟩) (vs[i]'(by wr_omega)) (vs[i + 1]'hi)) :
    ∃ P : Path, P.verts = vs ∧ P.IsPathIn G {v | v < G.n} {e | e < G.m} := by
  classical
  let es : List ℕ := List.ofFn fun i : Fin (vs.length - 1) =>
    (hstep i.1 (by have := i.2; have := List.length_pos_of_ne_nil hne; wr_omega)).choose
  refine ⟨⟨vs, es⟩, rfl, hne, hnd, ?_, hV, ?_⟩
  · simp [es]; have := List.length_pos_of_ne_nil hne; wr_omega
  · intro ⟨i, hi⟩
    have hi' : i < vs.length - 1 := by simpa [es] using hi
    have hhi1 : i + 1 < vs.length := by wr_omega
    have hspec := (hstep i hhi1).choose_spec
    have heq : es[i]'hi = (hstep i hhi1).choose := by simp [es]
    simp only [Fin.getElem_fin]
    refine ⟨by rw [heq]; exact hspec.choose, by rw [heq]; exact hspec.choose, ?_⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hhi1]
    simpa [Graph.edge, heq] using hspec.choose_spec

/-- Existence of an explicit L-shaped grid arm from terminal `t_r` across row `r` to column `c`,
then down column `c` to society vertex `Ω[c]`. -/
private theorem exists_grid_arm {S : Society} (hS : S.IsValid) {m r c : ℕ}
    (hr : r < m) (hc : c < S.sites.length) :
    ∃ A : Path,
      A.IsPathIn (augGridGraph S m) {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m} ∧
      A.first = augTermVert S.graph.n m S.sites.length r ∧
      A.last = S.sites.getD c 0 ∧
      (∀ v ∈ A.verts,
        v = augTermVert S.graph.n m S.sites.length r ∨
        v = S.sites.getD c 0 ∨
        (∃ c' ≤ c, v = augGridVert S.graph.n S.sites.length r c') ∨
        (∃ r' ≤ r, v = augGridVert S.graph.n S.sites.length r' c)) := by
  let gN := S.graph.n
  let n := S.sites.length
  let horiz : List ℕ := (List.range (c + 1)).map fun c' => augGridVert gN n r c'
  let vert : List ℕ := (List.range r).map fun k => augGridVert gN n (r - 1 - k) c
  let vs : List ℕ := augTermVert gN m n r :: horiz ++ vert ++ [S.sites.getD c 0]
  have hmem_v : ∀ v ∈ vs,
      v = augTermVert gN m n r ∨
      v = S.sites.getD c 0 ∨
      (∃ c' ≤ c, v = augGridVert gN n r c') ∨
      (∃ r' ≤ r, v = augGridVert gN n r' c) := by
    intro v hv
    simp only [vs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, horiz, vert,
      List.mem_map, List.mem_range] at hv
    rcases hv with (((rfl | ⟨c', hc', rfl⟩) | ⟨k, hk, rfl⟩) | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨c', by wr_omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r - 1 - k, by wr_omega, rfl⟩))
    · exact Or.inr (Or.inl rfl)
  have hlt_v : ∀ v ∈ vs, v < (augGridGraph S m).n := by
    intro v hv
    rcases hmem_v v hv with rfl | rfl | ⟨c', hc', rfl⟩ | ⟨r', hr', rfl⟩
    · simp only [augGridGraph, augTermVert, gN, n]; wr_omega
    · have : S.sites.getD c 0 < S.graph.n := by
        rw [List.getD_eq_getElem _ _ hc]; exact hS.2.2 _ (List.getElem_mem hc)
      simp only [augGridGraph]; wr_omega
    · have h1 := augGridVert_lt (gN := S.graph.n) hr (show c' < S.sites.length by wr_omega)
      simp only [augGridGraph, gN, n]; wr_omega
    · have h1 := augGridVert_lt (gN := S.graph.n) (show r' < m by wr_omega) hc
      simp only [augGridGraph, gN, n]; wr_omega
  have hgrid_inj : ∀ r₁ r₂ c₁ c₂, c₁ < n → c₂ < n →
      augGridVert gN n r₁ c₁ = augGridVert gN n r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂ := by
    intro r₁ r₂ c₁ c₂ hc₁ hc₂ heq
    unfold augGridVert at heq
    have hn_pos : 0 < n := by wr_omega
    have h1 : n * r₁ + c₁ = n * r₂ + c₂ := by
      have : r₁ * n + c₁ = r₂ * n + c₂ := by wr_omega
      wr_linarith
    have hq := congrArg (· / n) h1
    have hr' := congrArg (· % n) h1
    rw [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂] at hq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hr'
    exact ⟨by wr_omega, hr'⟩
  have hnd : vs.Nodup := by
    have hnd_h : horiz.Nodup := List.nodup_range.map fun a b h => by
      unfold augGridVert at h; wr_omega
    have hnd_v : vert.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      have ha' : a < r := by simpa [vert] using ha
      have hb' : b < r := by simpa [vert] using hb
      simp only [vert, List.getElem_map, List.getElem_range] at heq
      have h1 : r - 1 - a = r - 1 - b := (hgrid_inj _ _ c c hc hc heq).1
      exact Fin.ext (by dsimp only; wr_omega)
    have hdisj_hv : ∀ a ∈ horiz, ∀ b ∈ vert, a ≠ b := by
      intro a ha b hb heq
      simp only [horiz, vert, List.mem_map, List.mem_range] at ha hb
      obtain ⟨c', hc', rfl⟩ := ha
      obtain ⟨k, hk, rfl⟩ := hb
      have h1 := (hgrid_inj r (r - 1 - k) c' c (by wr_omega) hc heq).1
      wr_omega
    have hnd_hv : (horiz ++ vert).Nodup := List.nodup_append.mpr ⟨hnd_h, hnd_v, hdisj_hv⟩
    have hnot_t : augTermVert gN m n r ∉ horiz ++ vert := by
      intro hmem
      simp only [List.mem_append, horiz, vert, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨c', hc', heq⟩ | ⟨k, hk, heq⟩
      · have := augGridVert_lt (gN := gN) hr (show c' < n by wr_omega)
        unfold augTermVert at heq; wr_omega
      · have := augGridVert_lt (gN := gN) (show r - 1 - k < m by wr_omega) (show c < n by exact hc)
        unfold augTermVert at heq; wr_omega
    have hnd_thv : (augTermVert gN m n r :: (horiz ++ vert)).Nodup :=
      List.nodup_cons.mpr ⟨hnot_t, hnd_hv⟩
    have hsite_lt : S.sites.getD c 0 < gN := by
      rw [List.getD_eq_getElem _ _ hc]; exact hS.2.2 _ (List.getElem_mem hc)
    have hnot_s : ∀ x ∈ augTermVert gN m n r :: (horiz ++ vert), x ≠ S.sites.getD c 0 := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, horiz, vert, List.mem_map, List.mem_range] at hx
      rcases hx with rfl | ⟨c', _, rfl⟩ | ⟨k, _, rfl⟩
      · unfold augTermVert; wr_omega
      · unfold augGridVert; wr_omega
      · unfold augGridVert; wr_omega
    simpa [vs, List.cons_append] using List.nodup_append.mpr
      ⟨hnd_thv, List.nodup_singleton _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact hnot_s a ha⟩
  have hmem_edge : ∀ u v, (u, v) ∈ (augGridGraph S m).edges →
      ∃ eid, ∃ heid : eid < (augGridGraph S m).m, Joins ((augGridGraph S m).edge ⟨eid, heid⟩) u v := by
    intro u v huv
    obtain ⟨eid, heid, heq⟩ := List.mem_iff_getElem.mp huv
    exact ⟨eid, heid, Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩
  have hmem_edge_symm : ∀ u v, (v, u) ∈ (augGridGraph S m).edges →
      ∃ eid, ∃ heid : eid < (augGridGraph S m).m, Joins ((augGridGraph S m).edge ⟨eid, heid⟩) u v := by
    intro u v hvu
    obtain ⟨eid, heid, hj⟩ := hmem_edge v u hvu
    exact ⟨eid, heid, Or.symm hj⟩
  have hvs_len : vs.length = c + r + 3 := by
    simp only [vs, horiz, vert, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range]
    wr_omega
  have hvs_get : ∀ i (hi : i < vs.length),
      vs[i]'hi =
        if i = 0 then augTermVert gN m n r
        else if i ≤ c + 1 then augGridVert gN n r (i - 1)
        else if i ≤ c + 1 + r then augGridVert gN n (c + r + 1 - i) c
        else S.sites.getD c 0 := by
    intro i hi
    have hveq : vs = augTermVert gN m n r :: (horiz ++ (vert ++ [S.sites.getD c 0])) := by
      simp [vs, List.append_assoc]
    rw [List.getElem_of_eq hveq]
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hj1 : j < c + 1
      · have hle1 : j + 1 ≤ c + 1 := by wr_omega
        simp only [hle1, ↓reduceIte]
        rw [List.getElem_append_left (by simp [horiz, hj1])]
        simp [horiz]
      · have hnot1 : ¬ (j + 1 ≤ c + 1) := by wr_omega
        simp only [hnot1, ↓reduceIte]
        rw [List.getElem_append_right (by simp [horiz]; wr_omega)]
        simp only [horiz, List.length_map, List.length_range]
        by_cases hj2 : j - (c + 1) < r
        · have hle2 : j + 1 ≤ c + 1 + r := by wr_omega
          simp only [hle2, ↓reduceIte]
          rw [List.getElem_append_left (by simp [vert, hj2])]
          simp only [vert, List.getElem_map, List.getElem_range]
          congr 1; wr_omega
        · have hnot2 : ¬ (j + 1 ≤ c + 1 + r) := by wr_omega
          simp only [hnot2, ↓reduceIte]
          rw [List.getElem_append_right (by simp [vert]; wr_omega)]
          simp [vert]
  have hstep : ∀ i (hi : i + 1 < vs.length),
      ∃ eid, ∃ heid : eid < (augGridGraph S m).m, Joins ((augGridGraph S m).edge ⟨eid, heid⟩)
        (vs[i]'(by wr_omega)) (vs[i + 1]'hi) := by
    intro i hi
    simp only [hvs_get]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Nat.succ_ne_zero, show 1 ≤ c + 1 by wr_omega, Nat.sub_self]
      apply hmem_edge
      simp only [augGridGraph, List.mem_append]
      left; right
      unfold augTermEdges
      have hn : 0 < S.sites.length := by wr_omega
      simp only [hn, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨r, hr, rfl⟩
    · by_cases hi1 : i + 1 ≤ c + 1
      · have hi1' : i ≤ c + 1 := by wr_omega
        simp only [hi0, hi1, hi1', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hsub : i - 1 + 1 = i := by wr_omega
        rw [← hsub]
        apply hmem_edge
        simp only [augGridGraph, List.mem_append]
        left; left; left; right
        simp only [augHorizEdges, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨r, hr, i - 1, by wr_omega, rfl⟩
      · by_cases hi2 : i + 1 ≤ c + 1 + r
        · have hi2' : i ≤ c + 1 + r := by wr_omega
          simp only [hi0, hi1, hi2, hi2', Nat.succ_ne_zero, ↓reduceIte]
          by_cases hic : i ≤ c + 1
          · have hic_eq : i = c + 1 := by wr_omega
            subst hic_eq
            simp only [le_refl, ↓reduceIte, Nat.add_sub_cancel]
            have hr0 : c + r + 1 - (c + 1 + 1) = r - 1 := by wr_omega
            rw [hr0]
            apply hmem_edge_symm
            simp only [augGridGraph, List.mem_append]
            left; left; right
            simp only [augVertEdges, List.mem_flatMap, List.mem_map, List.mem_range]
            refine ⟨r - 1, by wr_omega, c, hc, ?_⟩
            have : r - 1 + 1 = r := by wr_omega
            rw [this]
          · simp only [hic, ↓reduceIte]
            apply hmem_edge_symm
            simp only [augGridGraph, List.mem_append]
            left; left; right
            simp only [augVertEdges, List.mem_flatMap, List.mem_map, List.mem_range]
            refine ⟨c + r + 1 - (i + 1), by wr_omega, c, hc, ?_⟩
            have : c + r + 1 - (i + 1) + 1 = c + r + 1 - i := by wr_omega
            rw [this]
        · have hieq : i = c + 1 + r := by wr_omega
          subst hieq
          have hnot1 : ¬ (c + 1 + r + 1 ≤ c + 1) := by wr_omega
          have hnot2 : ¬ (c + 1 + r + 1 ≤ c + 1 + r) := by wr_omega
          have hle2 : c + 1 + r ≤ c + 1 + r := le_rfl
          by_cases hr0 : r = 0
          · subst hr0
            simp only [Nat.add_zero, hi0, le_refl, hnot1, ↓reduceIte]
            apply hmem_edge
            simp only [augGridGraph, List.mem_append]
            right; unfold augBotEdges
            have hm0 : 0 < m := by wr_omega
            simp only [hm0, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨c, hc, rfl⟩
          · have hnotc : ¬ (c + 1 + r ≤ c + 1) := by wr_omega
            simp only [hi0, hnotc, hle2, hnot1, hnot2, Nat.succ_ne_zero, ↓reduceIte]
            have hz : c + r + 1 - (c + 1 + r) = 0 := by wr_omega
            rw [hz]
            apply hmem_edge
            simp only [augGridGraph, List.mem_append]
            right; unfold augBotEdges
            have hm0 : 0 < m := by wr_omega
            simp only [hm0, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨c, hc, rfl⟩
  obtain ⟨A, hAvs, hAP⟩ := exists_path_of_adj_list (by simp [vs]) hnd hlt_v hstep
  refine ⟨A, hAP, ?_, ?_, fun v hv => hmem_v v (hAvs ▸ hv)⟩
  · unfold Path.first; rw [hAvs]; rfl
  · unfold Path.last; rw [hAvs]
    have hvs_eq : vs = (augTermVert gN m n r :: horiz ++ vert) ++ [S.sites.getD c 0] := rfl
    rw [hvs_eq, getLastD_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

/-- Any improper transaction `T` of a valid society `S` has a two-boundary pairing of its endpoints.
-/
theorem Transaction.IsImproperTransaction.isTwoBankPairing {S : Society} {T : Transaction}
    (hT : T.IsImproperTransaction S) :
    IsTwoBankPairing S.sites (T.paths.map fun P => (P.first, P.last)) := by
  rcases hT with ⟨hpaths, hdisj_paths, A, B, hA, hB, hAB_disj, hAB⟩
  refine ⟨?_, A, B, hA, hB, hAB_disj, ?_⟩
  · rw [Transaction.pairEnds_eq_ends]
    have hfirst_mem : ∀ P ∈ T.paths, P.first ∈ P.verts := by
      intro P hP
      have hne := (hpaths P hP).1
      cases hv : P.verts with
      | nil => exact (hne hv).elim
      | cons x xs => simp [Path.first, hv]
    have hlast_mem : ∀ P ∈ T.paths, P.last ∈ P.verts := by
      intro P hP
      have hne := (hpaths P hP).1
      unfold Path.last
      generalize P.verts = vs at hne ⊢
      induction vs using List.reverseRecOn with
      | nil => exact (hne rfl).elim
      | append_singleton _ _ _ => simp
    have hne_ends : ∀ P ∈ T.paths, P.first ≠ P.last := by
      intro P hP heq
      rcases hAB P hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.disjoint_left.mp hAB_disj h1 (heq ▸ h2)
      · exact Set.disjoint_left.mp hAB_disj h2 (heq.symm ▸ h1)
    rw [Transaction.ends, List.nodup_flatMap]
    refine ⟨fun P hP => by simp [hne_ends P hP], ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx hy
    have hxi : x ∈ T.paths[i].verts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfirst_mem _ (List.getElem_mem hi)
      · exact hlast_mem _ (List.getElem_mem hi)
    have hxj : x ∈ T.paths[j].verts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hfirst_mem _ (List.getElem_mem hj)
      · exact hlast_mem _ (List.getElem_mem hj)
    exact hdisj_paths ⟨i, hi⟩ ⟨j, hj⟩ (by simp [Fin.ext_iff]; wr_omega) x hxi hxj
  · intro p hp
    rcases List.mem_map.mp hp with ⟨P, hP, rfl⟩
    exact hAB P hP

/-- Lifting a `G`-path directly into `augGridGraph S m` (original edges `0 .. G.m - 1` stay unchanged). -/
theorem Path.isPathIn_augGridGraph {S : Society} {m : ℕ} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) :
    P.IsPathIn (augGridGraph S m) {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m} := by
  have hm_le : S.graph.m ≤ (augGridGraph S m).m := by
    simp only [augGridGraph, Graph.m, List.length_append]; wr_omega
  refine ⟨hP.1, hP.2.1, hP.2.2.1, fun v hv => by
    have : v < S.graph.n := hP.2.2.2.1 v hv
    change v < (augGridGraph S m).n
    simp only [augGridGraph]; wr_omega, ?_⟩
  intro i
  obtain ⟨hgm, _, hjoin⟩ := hP.2.2.2.2 i
  have hlt : P.edges[i] < (augGridGraph S m).m := by wr_omega
  refine ⟨hlt, hlt, ?_⟩
  have hedge : (augGridGraph S m).edge ⟨P.edges[i], hlt⟩ = S.graph.edge ⟨P.edges[i], hgm⟩ := by
    simp only [Graph.edge]
    rw [← List.getD_eq_getElem _ (0, 0) hlt, ← List.getD_eq_getElem _ (0, 0) hgm]
    exact augGridGraph_edge_orig hgm
  rw [hedge]; exact hjoin

/-- Helper: pulling back a crooked pairing on `S.sites` to `List.range (2 * u)` via `eSites.idxOf`. -/
private theorem idxPairs_isCrooked {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    {T : Transaction} (hlen : T.paths.length = u)
    (htb : IsTwoBankPairing S.sites (T.paths.map fun P => (P.first, P.last)))
    (hcrP : IsCrookedPairing S.sites (T.paths.map fun P => (P.first, P.last)))
    {eSites : List ℕ} (he_filt : eSites = S.sites.filter fun v => decide (v ∈ T.ends))
    (heSites_len : eSites.length = 2 * u) (heSites_nd : eSites.Nodup) :
    IsCrookedPairing (List.range (2 * u))
      (T.paths.map fun P => (eSites.idxOf P.first, eSites.idxOf P.last)) := by
  classical
  let idxPairs : List (ℕ × ℕ) := T.paths.map fun P => (eSites.idxOf P.first, eSites.idxOf P.last)
  obtain ⟨a, b, π, e, hord, hmatch⟩ := htb.exists_banks_perm hS.2.1
  have hperm_pe : (pairEnds (T.paths.map fun P => (P.first, P.last))).Perm (List.ofFn a ++ List.ofFn b) := by
    have hnd_ab : (List.ofFn a ++ List.ofFn b).Nodup := hord.nodup hS.2.1
    rw [List.perm_ext_iff_of_nodup htb.1 hnd_ab]
    intro z
    rw [mem_pairEnds_iff, List.mem_append, List.mem_ofFn, List.mem_ofFn]
    constructor
    · rintro ⟨p, hp, hz⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      rcases hmatch ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hz with rfl | rfl
        · exact Or.inl ⟨e ⟨k, hk⟩, h1.symm⟩
        · exact Or.inr ⟨π (e ⟨k, hk⟩), h2.symm⟩
      · rcases hz with rfl | rfl
        · exact Or.inr ⟨π (e ⟨k, hk⟩), h1.symm⟩
        · exact Or.inl ⟨e ⟨k, hk⟩, h2.symm⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · let k := e.symm i
        refine ⟨(T.paths.map fun P => (P.first, P.last))[k.1]'k.2, List.getElem_mem k.2, ?_⟩
        have hek : e k = i := Equiv.apply_symm_apply e i
        rcases hmatch k with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl (by simp only [Fin.getElem_fin] at h1; rw [h1, hek])
        · exact Or.inr (by simp only [Fin.getElem_fin] at h2; rw [h2, hek])
      · let k := e.symm (π.symm j)
        refine ⟨(T.paths.map fun P => (P.first, P.last))[k.1]'k.2, List.getElem_mem k.2, ?_⟩
        have hek : π (e k) = j := by simp [k]
        rcases hmatch k with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (by simp only [Fin.getElem_fin] at h2; rw [h2, hek])
        · exact Or.inl (by simp only [Fin.getElem_fin] at h1; rw [h1, hek])
  have hcyc_ab_e : CyclicSublist (List.ofFn a ++ List.ofFn b) eSites := by
    rcases hord with ⟨r, hr⟩
    have hrot_filt : ∀ (L : List ℕ) (p : ℕ → Bool) (k : ℕ),
        (L.rotate k).filter p = (L.filter p).rotate ((L.take (k % L.length)).filter p).length := by
      intro L p k
      rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
      have hL : L = L.take (k % L.length) ++ L.drop (k % L.length) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hL, List.filter_append, List.rotate_eq_drop_append_take (by simp)]
      simp
    have hsub_filt : (List.ofFn a ++ List.ofFn b).Sublist
        ((S.sites.rotate r).filter fun v => decide (v ∈ T.ends)) := by
      have hmem_ab : ∀ x ∈ List.ofFn a ++ List.ofFn b, decide (x ∈ T.ends) = true := by
        intro x hx
        rw [decide_eq_true_eq, ← Transaction.pairEnds_eq_ends]
        exact hperm_pe.symm.subset hx
      have h1 := hr.filter (fun v => decide (v ∈ T.ends))
      rwa [List.filter_eq_self.mpr hmem_ab] at h1
    rw [hrot_filt, ← he_filt] at hsub_filt
    exact ⟨_, hsub_filt⟩
  let a' : Fin (T.paths.map fun P => (P.first, P.last)).length → ℕ := fun i => eSites.idxOf (a i)
  let b' : Fin (T.paths.map fun P => (P.first, P.last)).length → ℕ := fun j => eSites.idxOf (b j)
  have hord' : CyclicSublist (List.ofFn a' ++ List.ofFn b') (List.range (2 * u)) := by
    rcases hcyc_ab_e with ⟨r, hr⟩
    have hlen_eq : (List.ofFn a ++ List.ofFn b).length = (eSites.rotate r).length := by
      rw [List.length_rotate, heSites_len, List.length_append, List.length_ofFn, List.length_ofFn,
        List.length_map, hlen]; wr_omega
    have heq_rot := hr.eq_of_length hlen_eq
    refine ⟨r, ?_⟩
    have hmap_eq : List.ofFn a' ++ List.ofFn b' = (List.range (2 * u)).rotate r := by
      have h1 : List.ofFn a' ++ List.ofFn b' = (List.ofFn a ++ List.ofFn b).map eSites.idxOf := by
        simp [a', b', List.map_append, List.map_ofFn, Function.comp_def]
      rw [h1, heq_rot]
      apply List.ext_getElem (by simp [heSites_len])
      intro k hk _
      have hk' : k < 2 * u := by simpa [heSites_len] using hk
      rw [List.getElem_map, List.getElem_rotate, List.getElem_rotate, List.getElem_range]
      simp only [heSites_len, List.length_range]
      exact heSites_nd.idxOf_getElem ((k + r) % (2 * u)) (by rw [heSites_len]; exact Nat.mod_lt _ (by wr_omega))
    rw [hmap_eq]
  have htb_bp := isTwoBankPairing_bijection hS.2.1 a b hord π
  have hnd_sym : ∀ l : List (ℕ × ℕ), (pairEnds l).Nodup → (l.map fun p => s(p.1, p.2)).Nodup := by
    intro l hl
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq; apply Fin.ext; by_contra hne
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hl).2
    have hhi : i < l.length := by simpa using hi
    have hhj : j < l.length := by simpa using hj
    simp only [List.getElem_map, Sym2.eq_iff] at heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpw i j hhi hhj hlt (a := l[i].1) (by simp) (by simp [h1])
      · exact hpw i j hhi hhj hlt (a := l[i].1) (by simp) (by simp [h1])
    · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpw j i hhj hhi hgt (a := l[i].1) (by simp [h1]) (by simp)
      · exact hpw j i hhj hhi hgt (a := l[i].1) (by simp [h1]) (by simp)
  have hperm : ((T.paths.map fun P => (P.first, P.last)).map fun p => s(p.1, p.2)).Perm
      ((bijectionPairs a b π).map fun p => s(p.1, p.2)) := by
    rw [List.perm_ext_iff_of_nodup (hnd_sym _ htb.1) (hnd_sym _ htb_bp.1)]
    intro s; rw [List.mem_map, List.mem_map]; simp only [List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨(a (e ⟨k, hk⟩), b (π (e ⟨k, hk⟩))),
        ⟨(e ⟨k, hk⟩).1, by simpa [bijectionPairs] using (e ⟨k, hk⟩).2, by simp [bijectionPairs]⟩, ?_⟩
      rcases hmatch ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2]
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, Sym2.eq_swap]
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hkp : k < (T.paths.map fun P => (P.first, P.last)).length := by simpa [bijectionPairs] using hk
      let k' := e.symm ⟨k, hkp⟩
      refine ⟨(T.paths.map fun P => (P.first, P.last))[k'.1]'k'.2, ⟨k'.1, k'.2, rfl⟩, ?_⟩
      have hek : e k' = ⟨k, hkp⟩ := Equiv.apply_symm_apply e _
      have hbp_k : (bijectionPairs a b π)[k]'hk = (a ⟨k, hkp⟩, b (π ⟨k, hkp⟩)) := by
        simp [bijectionPairs]
      rw [hbp_k]
      rcases hmatch k' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek]
      · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek, Sym2.eq_swap]
  have hcr_bp : IsCrookedPairing S.sites (bijectionPairs a b π) :=
    (IsCrookedPairing.of_unordered_perm hperm).mp hcrP
  have hπ_cr := (isCrookedPairing_bijection_iff (by simp [hlen]; wr_omega) hS.2.1 a b hord π).mp hcr_bp
  have hcr_bp' : IsCrookedPairing (List.range (2 * u)) (bijectionPairs a' b' π) :=
    (isCrookedPairing_bijection_iff (by simp [hlen]; wr_omega) List.nodup_range a' b' hord' π).mpr hπ_cr
  have hperm_idx : (idxPairs.map fun p => s(p.1, p.2)).Perm
      ((bijectionPairs a' b' π).map fun p => s(p.1, p.2)) := by
    have hidx_map : idxPairs = (T.paths.map fun P => (P.first, P.last)).map
        fun p => (eSites.idxOf p.1, eSites.idxOf p.2) := by simp [idxPairs]
    have hbp_map : bijectionPairs a' b' π = (bijectionPairs a b π).map
        fun p => (eSites.idxOf p.1, eSites.idxOf p.2) := by
      simp [bijectionPairs, a', b', List.map_ofFn]; rfl
    have hmapped := hperm.map (Sym2.map eSites.idxOf)
    rw [hidx_map, hbp_map, List.map_map, List.map_map]
    simpa [List.map_map, Function.comp_def] using hmapped
  exact (IsCrookedPairing.of_unordered_perm hperm_idx).mpr hcr_bp'

/-- Helper: concatenate two disjoint grid arms `A₁` (from `t_{r₁}` to `s₁`) and `A₂` (from `t_{r₂}`
to `s₂`) with an internal `G`-path `P` from `s₁` to `s₂`. -/
private theorem concat_arm_path_arm {S : Society} {m : ℕ}
    {r₁ r₂ : Fin m} {A₁ A₂ P : Path} {s₁ s₂ : ℕ} (hs12 : s₁ ≠ s₂)
    (hs₂_lt : s₂ < S.graph.n)
    (hA₁ : A₁.IsPathIn (augGridGraph S m) {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    (hA₁_f : A₁.first = augTermVert S.graph.n m S.sites.length r₁.1)
    (hA₁_l : A₁.last = s₁)
    (hA₁_ge : ∀ v ∈ A₁.verts, v < S.graph.n → v = s₁)
    (hA₁_term : ∀ v ∈ A₁.verts, v ∈ augTerminals S m → v = augTermVert S.graph.n m S.sites.length r₁.1)
    (hA₂ : A₂.IsPathIn (augGridGraph S m) {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m})
    (hA₂_f : A₂.first = augTermVert S.graph.n m S.sites.length r₂.1)
    (hA₂_l : A₂.last = s₂)
    (hA₂_ge : ∀ v ∈ A₂.verts, v < S.graph.n → v = s₂)
    (hA₂_term : ∀ v ∈ A₂.verts, v ∈ augTerminals S m → v = augTermVert S.graph.n m S.sites.length r₂.1)
    (hA_disj : ∀ v ∈ A₁.verts, v ∉ A₂.verts)
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_f : P.first = s₁) (hP_l : P.last = s₂) :
    ∃ Q : Path,
      Q.IsPathIn (augGridGraph S m) {v | v < (augGridGraph S m).n} {e | e < (augGridGraph S m).m} ∧
      Q.first = (augTerminals S m).getD r₁.1 0 ∧
      Q.last = (augTerminals S m).getD r₂.1 0 ∧
      (∀ w ∈ Q.inner, w ∉ augTerminals S m) ∧
      (∀ v ∈ Q.verts, v ∈ P.verts ∨ v ∈ A₁.verts ∨ v ∈ A₂.verts) := by
  have hA2_rev := Path.reverse_isPathIn hA₂
  have hP_aug := Path.isPathIn_augGridGraph hP (m := m)
  have hQ1_disj : ∀ v ∈ A₁.verts, v ∈ P.verts.tail → False := by
    intro v hv1 hvt
    have hvP : v ∈ P.verts := List.mem_of_mem_tail hvt
    have hvlt : v < S.graph.n := hP.2.2.2.1 v hvP
    have hveq : v = s₁ := hA₁_ge v hv1 hvlt
    cases hpv : P.verts with
    | nil => exact hP.1 hpv
    | cons a tl =>
      rw [hpv] at hvt
      have ha : a = s₁ := by have := hP_f; unfold Path.first at this; rw [hpv] at this; exact this
      have hnd := hP.2.1; rw [hpv] at hnd
      exact (List.nodup_cons.mp hnd).1 (ha.trans hveq.symm ▸ hvt)
  let Q1 := A₁.concat P
  have hQ1_path := Path.concat_isPathIn hA₁ hP_aug (hA₁_l.trans hP_f.symm) hQ1_disj
  have hQ1_last : Q1.last = s₂ := by
    have hPne_ends : P.first ≠ P.last := by rw [hP_f, hP_l]; exact hs12
    have hPtl_ne : P.verts.tail ≠ [] := by
      cases hpv : P.verts with
      | nil => exact (hP.1 hpv).elim
      | cons a tl =>
        cases tl with
        | nil => exfalso; apply hPne_ends; unfold Path.first Path.last; rw [hpv]; rfl
        | cons b tl' => simp
    unfold Q1 Path.concat Path.last
    rw [getLastD_append_of_ne_nil _ hPtl_ne]
    have hPlast : P.verts.tail.getLastD 0 = P.last := by
      cases hpv : P.verts with
      | nil => exact (hP.1 hpv).elim
      | cons a tl =>
        unfold Path.last; rw [hpv, List.tail_cons]
        cases tl with
        | nil => exact (hPtl_ne (by simp [hpv])).elim
        | cons b tl' => simp
    rw [hPlast, hP_l]
  have hA2_first : A₂.reverse.first = s₂ := by rw [Path.reverse_first hA₂.1, hA₂_l]
  have hQ2_disj : ∀ v ∈ Q1.verts, v ∈ A₂.reverse.verts.tail → False := by
    intro v hv1 hvt
    have hvA2 : v ∈ A₂.verts := List.mem_reverse.mp (List.mem_of_mem_tail hvt)
    have hv_ne_s2 : v ≠ s₂ := by
      cases hrv : A₂.reverse.verts with
      | nil => exact (hA2_rev.1 hrv).elim
      | cons a tl =>
        rw [hrv] at hvt
        have ha : a = s₂ := by have := hA2_first; unfold Path.first at this; rw [hrv] at this; exact this
        have hnd := hA2_rev.2.1; rw [hrv] at hnd
        intro heq; exact (List.nodup_cons.mp hnd).1 (ha.trans heq.symm ▸ hvt)
    simp only [Q1, Path.concat, List.mem_append] at hv1
    rcases hv1 with hvA1 | hvPt
    · exact hA_disj v hvA1 hvA2
    · have hvlt : v < S.graph.n := hP.2.2.2.1 v (List.mem_of_mem_tail hvPt)
      exact hv_ne_s2 (hA₂_ge v hvA2 hvlt)
  let Q := Q1.concat A₂.reverse
  have hQ_path := Path.concat_isPathIn hQ1_path hA2_rev (hQ1_last.trans hA2_first.symm) hQ2_disj
  have hQ_first : Q.first = (augTerminals S m).getD r₁.1 0 := by
    rw [augTerminals_getD S m r₁.1 r₁.2]
    unfold Q Q1 Path.concat Path.first
    cases hav : A₁.verts with
    | nil => exact (hA₁.1 hav).elim
    | cons a tl =>
      have ha : a = augTermVert S.graph.n m S.sites.length r₁.1 := by
        have := hA₁_f; unfold Path.first at this; rw [hav] at this; exact this
      simp [ha]
  have hA2_tl_ne : A₂.reverse.verts.tail ≠ [] := by
    have hne : A₂.first ≠ A₂.last := by
      rw [hA₂_f, hA₂_l]; unfold augTermVert; wr_omega
    cases hrv : A₂.reverse.verts with
    | nil => exact (hA2_rev.1 hrv).elim
    | cons a tl =>
      cases tl with
      | nil =>
        exfalso; apply hne
        have h1 : A₂.reverse.first = a := by unfold Path.first; rw [hrv]; rfl
        have h2 : A₂.reverse.last = a := by unfold Path.last; rw [hrv]; rfl
        have hf := Path.reverse_first hA₂.1
        have hl := Path.reverse_last hA₂.1
        rw [h1] at hf; rw [h2] at hl; exact hl.symm.trans hf
      | cons b tl' => simp
  have hQ_last : Q.last = (augTerminals S m).getD r₂.1 0 := by
    rw [augTerminals_getD S m r₂.1 r₂.2]
    unfold Q Path.concat Path.last
    rw [getLastD_append_of_ne_nil _ hA2_tl_ne]
    have hl : A₂.reverse.verts.tail.getLastD 0 = A₂.reverse.last := by
      cases hrv : A₂.reverse.verts with
      | nil => exact (hA2_rev.1 hrv).elim
      | cons a tl =>
        unfold Path.last; rw [hrv, List.tail_cons]
        cases tl with
        | nil => exact (hA2_tl_ne (by simp [hrv])).elim
        | cons b tl' => simp
    rw [hl, Path.reverse_last hA₂.1, hA₂_f]
  have hQ_verts : ∀ v ∈ Q.verts, v ∈ P.verts ∨ v ∈ A₁.verts ∨ v ∈ A₂.verts := by
    intro v hv
    simp only [Q, Q1, Path.concat, List.mem_append] at hv
    rcases hv with (hv1 | hv2) | hv3
    · exact Or.inr (Or.inl hv1)
    · exact Or.inl (List.mem_of_mem_tail hv2)
    · exact Or.inr (Or.inr (List.mem_reverse.mp (List.mem_of_mem_tail hv3)))
  have hQ_inner : ∀ w ∈ Q.inner, w ∉ augTerminals S m := by
    intro w hw hwt
    have hw_mem : w ∈ Q.verts := by
      unfold Path.inner at hw; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)
    have hw_ne_first : w ≠ Q.first := by
      cases hqv : Q.verts with
      | nil => exact (hQ_path.1 hqv).elim
      | cons a tl =>
        unfold Path.inner at hw; rw [hqv, List.tail_cons] at hw
        unfold Path.first; rw [hqv, List.headD_cons]
        have hnd := hQ_path.2.1; rw [hqv] at hnd
        intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 (List.mem_of_mem_dropLast hw)
    have hw_ne_last : w ≠ Q.last := by
      cases hqv : Q.verts with
      | nil => exact (hQ_path.1 hqv).elim
      | cons a tl =>
        unfold Path.inner at hw; rw [hqv, List.tail_cons] at hw
        have hnd := (List.nodup_cons.mp (hqv ▸ hQ_path.2.1)).2
        induction tl using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton init b _ =>
          simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hw
          have hl : Q.last = b := by unfold Path.last; rw [hqv, List.getLastD_cons]; simp
          rw [hl]
          intro heq; subst heq
          exact (List.nodup_append.mp hnd).2.2 w hw w (List.mem_singleton_self w) rfl
    rcases hQ_verts w hw_mem with hwP | hwA1 | hwA2
    · have hlt : w < S.graph.n := hP.2.2.2.1 w hwP
      simp only [augTerminals, List.mem_map, List.mem_range] at hwt
      obtain ⟨r', _, rfl⟩ := hwt
      unfold augTermVert at hlt; wr_omega
    · have heq := hA₁_term w hwA1 hwt
      apply hw_ne_first; rw [hQ_first, augTerminals_getD S m r₁.1 r₁.2]; exact heq
    · have heq := hA₂_term w hwA2 hwt
      apply hw_ne_last; rw [hQ_last, augTerminals_getD S m r₂.1 r₂.2]; exact heq
  exact ⟨Q, hQ_path, hQ_first, hQ_last, hQ_inner, hQ_verts⟩

/-- **Completeness of Lemma 12.1 (`lem:r5s-selector`):**
If a valid society `S = (G, Ω)` admits an *improper* crooked transaction `T` of order `u ≥ 2`, then:
1. `2 * u ≤ S.sites.length`, and
2. there exists an allowed rotated crooked matching `M ∈ rotatedCrookedMatchings u` realized by
   disjoint simple paths in `augGridGraph S (2 * u)` on `augTerminals S (2 * u)`.

Contrapositively, either `S.sites.length < 2 * u` or a miss from `RootedMinor` certifies that `S`
has no improper crooked transaction of order `u`. -/
theorem lemma_12_1_completeness {S : Society} (hS : S.IsValid) {u : ℕ} (hu : 2 ≤ u)
    {T : Transaction} (hT : T.IsImproperTransaction S) (hcr : T.IsCrooked S.sites)
    (hlen : T.paths.length = u) :
    2 * u ≤ S.sites.length ∧
    ∃ M ∈ rotatedCrookedMatchings u, ∃ Ps : List Path,
      RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M Ps := by
  classical
  have htb : IsTwoBankPairing S.sites (T.paths.map fun P => (P.first, P.last)) := hT.isTwoBankPairing
  have hcrP : IsCrookedPairing S.sites (T.paths.map fun P => (P.first, P.last)) :=
    ⟨htb, (Transaction.isCrooked_iff_isCrookedPairs S.sites T).mp hcr⟩
  -- `ends` has `2 * u` distinct elements in `S.sites`, so `2 * u ≤ S.sites.length`.
  have hends_nd : T.ends.Nodup := by
    have := htb.1; rwa [Transaction.pairEnds_eq_ends] at this
  have hends_len : T.ends.length = 2 * u := by
    rw [← Transaction.pairEnds_eq_ends, length_pairEnds, List.length_map, hlen]
  have hends_sub : ∀ v ∈ T.ends, v ∈ S.sites := fun v hv =>
    htb.mem_sites (by rwa [Transaction.pairEnds_eq_ends])
  have h2u_le : 2 * u ≤ S.sites.length := by
    have hsub : T.ends.toFinset ⊆ S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hends_sub v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hends_nd, List.toFinset_card_of_nodup hS.2.1, hends_len] at hcard
    exact hcard
  refine ⟨h2u_le, ?_⟩
  -- Collect the sorted society vertex positions `idxs` of the `2 * u` endpoints in `S.sites`.
  let idxs : List ℕ := (List.range S.sites.length).filter fun c => decide (S.sites.getD c 0 ∈ T.ends)
  have hidxs_pw : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hidxs_nd : idxs.Nodup := List.nodup_range.filter _
  have hidxs_mem : ∀ c, c ∈ idxs ↔ c < S.sites.length ∧ S.sites.getD c 0 ∈ T.ends := by
    intro c; simp [idxs]
  have hidxs_len : idxs.length = 2 * u := by
    have hbij : idxs.toFinset.card = T.ends.toFinset.card := by
      refine Finset.card_bij (fun c _ => S.sites.getD c 0) ?_ ?_ ?_
      · intro c hc; exact List.mem_toFinset.mpr ((hidxs_mem c).mp (List.mem_toFinset.mp hc)).2
      · intro c₁ hc₁ c₂ hc₂ hEq
        have h1 := ((hidxs_mem c₁).mp (List.mem_toFinset.mp hc₁)).1
        have h2 := ((hidxs_mem c₂).mp (List.mem_toFinset.mp hc₂)).1
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hEq
        exact (List.Nodup.getElem_inj_iff hS.2.1).mp hEq
      · intro v hv
        have hvS := hends_sub v (List.mem_toFinset.mp hv)
        have hlt := List.idxOf_lt_length_of_mem hvS
        have hget : S.sites.getD (S.sites.idxOf v) 0 = v := by
          rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_idxOf hlt
        exact ⟨S.sites.idxOf v, List.mem_toFinset.mpr ((hidxs_mem _).mpr ⟨hlt, hget.symm ▸ List.mem_toFinset.mp hv⟩), hget⟩
    rw [List.toFinset_card_of_nodup hidxs_nd, List.toFinset_card_of_nodup hends_nd, hends_len] at hbij
    exact hbij
  have hidxs_mono : ∀ i j (hi : i < 2 * u) (hj : j < 2 * u), i < j →
      idxs[i]'(by wr_omega) < idxs[j]'(by wr_omega) := fun i j hi hj hij =>
    List.pairwise_iff_getElem.mp hidxs_pw i j (by wr_omega) (by wr_omega) hij
  -- Define `eSite r = S.sites.getD (idxs[r]) 0` for `r < 2 * u`.
  let eSites : List ℕ := idxs.map fun c => S.sites.getD c 0
  have heSites_len : eSites.length = 2 * u := by simp [eSites, hidxs_len]
  have heSites_sub : eSites.Sublist S.sites := by
    have hrange : (List.range S.sites.length).map (fun c => S.sites.getD c 0) = S.sites := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < S.sites.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ hi'
    rw [← hrange]
    exact List.filter_sublist.map _
  have heSites_nd : eSites.Nodup := heSites_sub.nodup hS.2.1
  have heSites_mem_iff : ∀ v, v ∈ eSites ↔ v ∈ T.ends := by
    intro v
    simp only [eSites, List.mem_map, hidxs_mem]
    constructor
    · rintro ⟨c, ⟨_, hc⟩, rfl⟩; exact hc
    · intro hv
      have hvS := hends_sub v hv
      have hlt := List.idxOf_lt_length_of_mem hvS
      have hget : S.sites.getD (S.sites.idxOf v) 0 = v := by
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_idxOf hlt
      exact ⟨S.sites.idxOf v, ⟨hlt, hget.symm ▸ hv⟩, hget⟩
  -- Map `T`'s endpoint pairs into `List.range (2 * u)` via `eSites.idxOf`.
  let idxPairs : List (ℕ × ℕ) := T.paths.map fun P => (eSites.idxOf P.first, eSites.idxOf P.last)
  have hidxPairs_len : idxPairs.length = u := by simp [idxPairs, hlen]
  have hidx_bij : ∀ r (hr : r < 2 * u), eSites.idxOf (eSites[r]'(by rw [heSites_len]; exact hr)) = r :=
    fun r hr => heSites_nd.idxOf_getElem r (by rw [heSites_len]; exact hr)
  have hmem_eSites_get : ∀ v (hv : v ∈ T.ends), eSites[eSites.idxOf v]'(by
      have := List.idxOf_lt_length_of_mem ((heSites_mem_iff v).mpr hv); wr_omega) = v := fun v hv =>
    List.getElem_idxOf _
  -- Show `IsCrookedPairing (List.range (2 * u)) idxPairs` by pulling back `hcrP` along `eSites`.
  have he_filt : eSites = S.sites.filter fun v => decide (v ∈ T.ends) := by
    have hrange : (List.range S.sites.length).map (fun c => S.sites.getD c 0) = S.sites := by
      apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < S.sites.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ hi'
    conv_rhs => rw [← hrange]
    rw [List.filter_map]; rfl
  have hcr_idx : IsCrookedPairing (List.range (2 * u)) idxPairs :=
    idxPairs_isCrooked hS hu hlen htb hcrP he_filt heSites_len heSites_nd
  -- Obtain `M ∈ rotatedCrookedMatchings u` matching `idxPairs`.
  obtain ⟨M, hM_mem, hM_perm⟩ := exists_mem_rotatedCrookedMatchings hu hidxPairs_len hcr_idx
  have hM_pm : IsPartialMatching (2 * u) M := rotatedCrookedMatchings_isPartialMatching M hM_mem
  have hM_len : M.length = u := (rotatedCrookedMatchings_isCrooked hu hM_mem).1
  -- Build the `2 * u` pairwise disjoint grid arms `arm r` from `t_r` to `Ω[idxs[r]]`.
  have harm_ex : ∀ r : Fin (2 * u),
      ∃ A : Path,
        A.IsPathIn (augGridGraph S (2 * u))
          {v | v < (augGridGraph S (2 * u)).n} {e | e < (augGridGraph S (2 * u)).m} ∧
        A.first = augTermVert S.graph.n (2 * u) S.sites.length r.1 ∧
        A.last = eSites[r.1]'(by wr_omega) ∧
        (∀ v ∈ A.verts,
          v = augTermVert S.graph.n (2 * u) S.sites.length r.1 ∨
          v = eSites[r.1]'(by wr_omega) ∨
          (∃ c' ≤ idxs[r.1]'(by wr_omega), v = augGridVert S.graph.n S.sites.length r.1 c') ∨
          (∃ r' ≤ r.1, v = augGridVert S.graph.n S.sites.length r' (idxs[r.1]'(by wr_omega)))) := fun r => by
    have hrc : idxs[r.1]'(by wr_omega) < S.sites.length :=
      ((hidxs_mem _).mp (List.getElem_mem (by wr_omega))).1
    have heq_site : S.sites.getD (idxs[r.1]'(by wr_omega)) 0 = eSites[r.1]'(by wr_omega) := by
      simp [eSites]
    have h := exists_grid_arm hS (m := 2 * u) r.2 hrc
    rwa [heq_site] at h
  choose arm harm using harm_ex
  -- Prove distinct arms are pairwise vertex-disjoint!
  have harm_disj : ∀ r₁ r₂ : Fin (2 * u), r₁ ≠ r₂ →
      ∀ v ∈ (arm r₁).verts, v ∉ (arm r₂).verts := by
    have hgrid_inj : ∀ r₁ r₂ c₁ c₂, c₁ < S.sites.length → c₂ < S.sites.length →
        augGridVert S.graph.n S.sites.length r₁ c₁ = augGridVert S.graph.n S.sites.length r₂ c₂ →
        r₁ = r₂ ∧ c₁ = c₂ := by
      intro r₁ r₂ c₁ c₂ hc₁ hc₂ heq
      unfold augGridVert at heq
      have hn_pos : 0 < S.sites.length := by wr_omega
      have h1 : S.sites.length * r₁ + c₁ = S.sites.length * r₂ + c₂ := by
        have : r₁ * S.sites.length + c₁ = r₂ * S.sites.length + c₂ := by wr_omega
        wr_linarith
      have hq := congrArg (· / S.sites.length) h1
      have hr' := congrArg (· % S.sites.length) h1
      rw [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
          Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂] at hq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hr'
      exact ⟨by wr_omega, hr'⟩
    have hlt_disj : ∀ r₁ r₂ : Fin (2 * u), r₁.1 < r₂.1 → ∀ v ∈ (arm r₁).verts, v ∉ (arm r₂).verts := by
      intro r₁ r₂ hlt v hv1 hv2
      have hc₁ : idxs[r₁.1]'(by wr_omega) < S.sites.length := ((hidxs_mem _).mp (List.getElem_mem _)).1
      have hc₂ : idxs[r₂.1]'(by wr_omega) < S.sites.length := ((hidxs_mem _).mp (List.getElem_mem _)).1
      have hc12 : idxs[r₁.1]'(by wr_omega) < idxs[r₂.1]'(by wr_omega) := hidxs_mono r₁.1 r₂.1 r₁.2 r₂.2 hlt
      have hs1_lt : eSites[r₁.1]'(by wr_omega) < S.graph.n := hS.2.2 _ (heSites_sub.subset (List.getElem_mem _))
      have hs2_lt : eSites[r₂.1]'(by wr_omega) < S.graph.n := hS.2.2 _ (heSites_sub.subset (List.getElem_mem _))
      have hs_ne : eSites[r₁.1]'(by wr_omega) ≠ eSites[r₂.1]'(by wr_omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff heSites_nd).mp h; wr_omega
      have hv_lt1 := (harm r₁).2.2.2 v hv1
      have hv_lt2 := (harm r₂).2.2.2 v hv2
      rcases hv_lt1 with rfl | rfl | ⟨c', hc', rfl⟩ | ⟨r', hr', rfl⟩ <;>
        rcases hv_lt2 with heq | heq | ⟨c'', hc'', heq⟩ | ⟨r'', hr'', heq⟩
      · unfold augTermVert at heq; wr_omega
      · unfold augTermVert at heq; wr_omega
      · have := augGridVert_lt (gN := S.graph.n) r₂.2 (show c'' < S.sites.length by wr_omega)
        unfold augTermVert at heq; wr_omega
      · have := augGridVert_lt (gN := S.graph.n) (show r'' < 2 * u by wr_omega) hc₂
        unfold augTermVert at heq; wr_omega
      · unfold augTermVert at heq; wr_omega
      · exact hs_ne heq
      · unfold augGridVert at heq; wr_omega
      · unfold augGridVert at heq; wr_omega
      · have := augGridVert_lt (gN := S.graph.n) r₁.2 (show c' < S.sites.length by wr_omega)
        unfold augTermVert at heq; wr_omega
      · unfold augGridVert at heq; wr_omega
      · have := (hgrid_inj r₁.1 r₂.1 c' c'' (by wr_omega) (by wr_omega) heq).1; wr_omega
      · have := (hgrid_inj r₁.1 r'' c' (idxs[r₂.1]'(by wr_omega)) (by wr_omega) hc₂ heq).2; wr_omega
      · have := augGridVert_lt (gN := S.graph.n) (show r' < 2 * u by wr_omega) hc₁
        unfold augTermVert at heq; wr_omega
      · unfold augGridVert at heq; wr_omega
      · have := (hgrid_inj r' r₂.1 (idxs[r₁.1]'(by wr_omega)) c'' hc₁ (by wr_omega) heq).1; wr_omega
      · have := (hgrid_inj r' r'' (idxs[r₁.1]'(by wr_omega)) (idxs[r₂.1]'(by wr_omega)) hc₁ hc₂ heq).2; wr_omega
    intro r₁ r₂ hne v hv1 hv2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_disj r₁ r₂ hlt v hv1 hv2
    · exact hlt_disj r₂ r₁ hgt v hv2 hv1
  -- For each `r : Fin (2 * u)`, every vertex of `arm r` other than `eSites[r]` is `≥ S.graph.n`,
  -- and every vertex of `arm r` other than `t_r` is NOT in `augTerminals S (2 * u)`.
  have harm_ge : ∀ r : Fin (2 * u), ∀ v ∈ (arm r).verts, v < S.graph.n → v = eSites[r.1]'(by wr_omega) := by
    intro r v hv hlt
    rcases (harm r).2.2.2 v hv with rfl | rfl | ⟨c', _, rfl⟩ | ⟨r', _, rfl⟩
    · unfold augTermVert at hlt; wr_omega
    · rfl
    · unfold augGridVert at hlt; wr_omega
    · unfold augGridVert at hlt; wr_omega
  have harm_term : ∀ r : Fin (2 * u), ∀ v ∈ (arm r).verts, v ∈ augTerminals S (2 * u) →
      v = augTermVert S.graph.n (2 * u) S.sites.length r.1 := by
    intro r v hv hvt
    simp only [augTerminals, List.mem_map, List.mem_range] at hvt
    obtain ⟨r', hr', rfl⟩ := hvt
    rcases (harm r).2.2.2 _ hv with heq | heq | ⟨c', hc', heq⟩ | ⟨r'', hr'', heq⟩
    · exact heq
    · have hs := hS.2.2 _ (heSites_sub.subset (List.getElem_mem (by wr_omega : r.1 < eSites.length)))
      unfold augTermVert at heq; wr_omega
    · have hc := ((hidxs_mem _).mp (List.getElem_mem (by wr_omega : r.1 < idxs.length))).1
      have := augGridVert_lt (gN := S.graph.n) r.2 (show c' < S.sites.length by wr_omega)
      unfold augTermVert at heq; wr_omega
    · have hc := ((hidxs_mem _).mp (List.getElem_mem (by wr_omega : r.1 < idxs.length))).1
      have := augGridVert_lt (gN := S.graph.n) (show r'' < 2 * u by wr_omega) hc
      unfold augTermVert at heq; wr_omega
  -- For each `k : Fin M.length`, locate the corresponding path in `T.paths` and extend it by its two arms.
  have hmatch_k : ∀ k : Fin M.length,
      ∃ j : Fin T.paths.length,
        let P := T.paths[j]
        (eSites.idxOf P.first = M[k].1 ∧ eSites.idxOf P.last = M[k].2) ∨
        (eSites.idxOf P.first = M[k].2 ∧ eSites.idxOf P.last = M[k].1) := by
    intro k
    have hmem : s(M[k].1, M[k].2) ∈ idxPairs.map fun p => s(p.1, p.2) :=
      hM_perm.symm.subset (List.mem_map.mpr ⟨M[k], List.getElem_mem k.2, rfl⟩)
    obtain ⟨p, hp, hsym⟩ := List.mem_map.mp hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjT : j < T.paths.length := by simpa [idxPairs] using hj
    refine ⟨⟨j, hjT⟩, ?_⟩
    simp only [idxPairs, List.getElem_map, Sym2.eq_iff] at hsym
    exact hsym
  choose idxT hidxT using hmatch_k
  -- Distinct `k₁ ≠ k₂` select distinct paths `idxT k₁ ≠ idxT k₂` (since `M` is a partial matching).
  have hidxT_inj : Function.Injective idxT := by
    intro k₁ k₂ heq
    by_contra hne
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hM_pm.2).2
    have h1 := hidxT k₁
    have h2 := hidxT k₂
    rw [heq] at h1
    have hne_m : M[k₁].1 ≠ M[k₂].1 ∧ M[k₁].1 ≠ M[k₂].2 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨fun h => by simp only [Fin.getElem_fin] at h; exact hpw k₁.1 k₂.1 k₁.2 k₂.2 hlt (a := M[k₁.1].1) (by simp) (by simp [h]),
          fun h => by simp only [Fin.getElem_fin] at h; exact hpw k₁.1 k₂.1 k₁.2 k₂.2 hlt (a := M[k₁.1].1) (by simp) (by simp [h])⟩
      · exact ⟨fun h => by simp only [Fin.getElem_fin] at h; exact hpw k₂.1 k₁.1 k₂.2 k₁.2 hgt (a := M[k₁.1].1) (by simp [h]) (by simp),
          fun h => by simp only [Fin.getElem_fin] at h; exact hpw k₂.1 k₁.1 k₂.2 k₁.2 hgt (a := M[k₁.1].1) (by simp [h]) (by simp)⟩
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> wr_omega
  -- Helper: build the extended path `arm r₁ ++ P_dir ++ (arm r₂).reverse`.
  have hext_k : ∀ k : Fin M.length,
      ∃ Q : Path,
        Q.IsPathIn (augGridGraph S (2 * u))
          {v | v < (augGridGraph S (2 * u)).n} {e | e < (augGridGraph S (2 * u)).m} ∧
        Q.first = (augTerminals S (2 * u)).getD M[k].1 0 ∧
        Q.last = (augTerminals S (2 * u)).getD M[k].2 0 ∧
        (∀ w ∈ Q.inner, w ∉ augTerminals S (2 * u)) ∧
        (∀ v ∈ Q.verts, v ∈ (T.paths[idxT k]).verts ∨
          v ∈ (arm ⟨M[k].1, (hM_pm.1 _ (List.getElem_mem k.2)).1⟩).verts ∨
          v ∈ (arm ⟨M[k].2, (hM_pm.1 _ (List.getElem_mem k.2)).2.1⟩).verts) := by
    intro k
    have hmk := hM_pm.1 _ (List.getElem_mem k.2)
    let r₁ : Fin (2 * u) := ⟨M[k].1, hmk.1⟩
    let r₂ : Fin (2 * u) := ⟨M[k].2, hmk.2.1⟩
    have hr12 : r₁ ≠ r₂ := fun h => hmk.2.2 (congrArg Fin.val h)
    let P0 := T.paths[idxT k]
    have hP0_mem : P0 ∈ T.paths := List.getElem_mem (idxT k).2
    have hP0_path : P0.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := hT.1 P0 hP0_mem
    have hP0_f_ends : P0.first ∈ T.ends :=
      List.mem_flatMap.mpr ⟨P0, hP0_mem, by simp⟩
    have hP0_l_ends : P0.last ∈ T.ends :=
      List.mem_flatMap.mpr ⟨P0, hP0_mem, by simp⟩
    let P : Path := if eSites.idxOf P0.first = M[k].1 then P0 else P0.reverse
    have hP_verts : ∀ v, v ∈ P.verts ↔ v ∈ P0.verts := by
      intro v; dsimp only [P]; split_ifs
      · rfl
      · exact List.mem_reverse
    have hP_path : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
      dsimp only [P]; split_ifs
      · exact hP0_path
      · exact Path.reverse_isPathIn hP0_path
    have hP_first : P.first = eSites[r₁.1]'(by wr_omega) := by
      dsimp only [P]; split_ifs with h1
      · have h2 := hmem_eSites_get P0.first hP0_f_ends
        have h3 : eSites[r₁.1]'(by wr_omega) = eSites[eSites.idxOf P0.first]'(by
            have := List.idxOf_lt_length_of_mem ((heSites_mem_iff _).mpr hP0_f_ends); wr_omega) := by
          congr 1; exact h1.symm
        exact (h3.trans h2).symm
      · rcases hidxT k with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact (h1 ha).elim
        · rw [P0.reverse_first hP0_path.1]
          have h2 := hmem_eSites_get P0.last hP0_l_ends
          have h3 : eSites[r₁.1]'(by wr_omega) = eSites[eSites.idxOf P0.last]'(by
              have := List.idxOf_lt_length_of_mem ((heSites_mem_iff _).mpr hP0_l_ends); wr_omega) := by
            congr 1; exact hb.symm
          exact (h3.trans h2).symm
    have hP_last : P.last = eSites[r₂.1]'(by wr_omega) := by
      dsimp only [P]; split_ifs with h1
      · rcases hidxT k with ⟨_, hb⟩ | ⟨ha, hb⟩
        · have h2 := hmem_eSites_get P0.last hP0_l_ends
          have h3 : eSites[r₂.1]'(by wr_omega) = eSites[eSites.idxOf P0.last]'(by
              have := List.idxOf_lt_length_of_mem ((heSites_mem_iff _).mpr hP0_l_ends); wr_omega) := by
            congr 1; exact hb.symm
          exact (h3.trans h2).symm
        · exact (hmk.2.2 (h1.symm.trans ha)).elim
      · rcases hidxT k with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact (h1 ha).elim
        · rw [P0.reverse_last hP0_path.1]
          have h2 := hmem_eSites_get P0.first hP0_f_ends
          have h3 : eSites[r₂.1]'(by wr_omega) = eSites[eSites.idxOf P0.first]'(by
              have := List.idxOf_lt_length_of_mem ((heSites_mem_iff _).mpr hP0_f_ends); wr_omega) := by
            congr 1; exact ha.symm
          exact (h3.trans h2).symm
    have hs12 : eSites[r₁.1]'(by wr_omega) ≠ eSites[r₂.1]'(by wr_omega) := fun h =>
      hr12 (Fin.ext ((List.Nodup.getElem_inj_iff heSites_nd).mp h))
    have hs2_lt : eSites[r₂.1]'(by wr_omega) < S.graph.n :=
      hS.2.2 _ (heSites_sub.subset (List.getElem_mem (by wr_omega : r₂.1 < eSites.length)))
    obtain ⟨Q, hQ_path, hQ_first, hQ_last, hQ_inner, hQ_verts⟩ :=
      concat_arm_path_arm hs12 hs2_lt
        (harm r₁).1 (harm r₁).2.1 (harm r₁).2.2.1 (harm_ge r₁) (harm_term r₁)
        (harm r₂).1 (harm r₂).2.1 (harm r₂).2.2.1 (harm_ge r₂) (harm_term r₂)
        (harm_disj r₁ r₂ hr12) hP_path hP_first hP_last
    exact ⟨Q, hQ_path, hQ_first, hQ_last, hQ_inner, fun v hv => by
      rcases hQ_verts v hv with hvP | hvA1 | hvA2
      · exact Or.inl ((hP_verts v).mp hvP)
      · exact Or.inr (Or.inl hvA1)
      · exact Or.inr (Or.inr hvA2)⟩
  choose fQ hfQ using hext_k
  let Ps : List Path := List.ofFn fQ
  refine ⟨M, hM_mem, Ps, by simp [Ps], ?_, ?_⟩
  · intro k hk
    have hget : Ps.getD k ⟨[], []⟩ = fQ ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk])]; simp [Ps]
    rw [hget]
    exact ⟨(hfQ ⟨k, hk⟩).1, (hfQ ⟨k, hk⟩).2.1, (hfQ ⟨k, hk⟩).2.2.1, (hfQ ⟨k, hk⟩).2.2.2.1⟩
  · intro k₁ hk₁ k₂ hk₂ hne
    have hg1 : Ps.getD k₁ ⟨[], []⟩ = fQ ⟨k₁, hk₁⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk₁])]; simp [Ps]
    have hg2 : Ps.getD k₂ ⟨[], []⟩ = fQ ⟨k₂, hk₂⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Ps, hk₂])]; simp [Ps]
    rw [hg1, hg2, Set.disjoint_left]
    intro v hv1 hv2
    have h1 := (hfQ ⟨k₁, hk₁⟩).2.2.2.2 v hv1
    have h2 := (hfQ ⟨k₂, hk₂⟩).2.2.2.2 v hv2
    have hTne : idxT ⟨k₁, hk₁⟩ ≠ idxT ⟨k₂, hk₂⟩ := fun h => hne (congrArg Fin.val (hidxT_inj h))
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hM_pm.2).2
    have hne_ends : M[k₁].1 ≠ M[k₂].1 ∧ M[k₁].1 ≠ M[k₂].2 ∧ M[k₁].2 ≠ M[k₂].1 ∧ M[k₁].2 ≠ M[k₂].2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨fun h => hpw k₁ k₂ hk₁ hk₂ hlt (a := M[k₁].1) (by simp) (by simp [h]),
          fun h => hpw k₁ k₂ hk₁ hk₂ hlt (a := M[k₁].1) (by simp) (by simp [h]),
          fun h => hpw k₁ k₂ hk₁ hk₂ hlt (a := M[k₁].2) (by simp) (by simp [h]),
          fun h => hpw k₁ k₂ hk₁ hk₂ hlt (a := M[k₁].2) (by simp) (by simp [h])⟩
      · exact ⟨fun h => hpw k₂ k₁ hk₂ hk₁ hgt (a := M[k₁].1) (by simp [h]) (by simp),
          fun h => hpw k₂ k₁ hk₂ hk₁ hgt (a := M[k₁].1) (by simp [h]) (by simp),
          fun h => hpw k₂ k₁ hk₂ hk₁ hgt (a := M[k₁].2) (by simp [h]) (by simp),
          fun h => hpw k₂ k₁ hk₂ hk₁ hgt (a := M[k₁].2) (by simp [h]) (by simp)⟩
    have hP_arm_disj : ∀ (kA kB : Fin M.length) (r : Fin (2 * u)),
        r.1 = M[kB].1 ∨ r.1 = M[kB].2 → kA ≠ kB →
        v ∈ (T.paths[idxT kA]).verts → v ∈ (arm r).verts → False := by
      intro kA kB r hr hAB hvP hvA
      have hvlt : v < S.graph.n := (hT.1 _ (List.getElem_mem (idxT kA).2)).2.2.2.1 v hvP
      have hr_len : r.1 < eSites.length := by rw [heSites_len]; exact r.2
      have hveq : v = eSites[r.1]'hr_len := harm_ge r v hvA hvlt
      have hvB : v ∈ (T.paths[idxT kB]).verts := by
        have hP_mem := List.getElem_mem (idxT kB).2
        have hP_path := hT.1 _ hP_mem
        have hf_ends : (T.paths[idxT kB]).first ∈ T.ends := List.mem_flatMap.mpr ⟨_, hP_mem, by simp⟩
        have hl_ends : (T.paths[idxT kB]).last ∈ T.ends := List.mem_flatMap.mpr ⟨_, hP_mem, by simp⟩
        have hf_mem : (T.paths[idxT kB]).first ∈ (T.paths[idxT kB]).verts := by
          cases hv' : (T.paths[idxT kB]).verts with
          | nil => exact (hP_path.1 hv').elim
          | cons x _ => unfold Path.first; rw [hv']; simp
        have hl_mem : (T.paths[idxT kB]).last ∈ (T.paths[idxT kB]).verts := by
          unfold Path.last; have hne' := hP_path.1
          generalize (T.paths[idxT kB]).verts = vs at hne' ⊢
          induction vs using List.reverseRecOn with
          | nil => exact (hne' rfl).elim
          | append_singleton _ _ _ => simp
        have hget_eq : ∀ w (hw : w ∈ T.ends), eSites.idxOf w = r.1 → eSites[r.1]'hr_len = w := by
          intro w hw heq
          have h2 := hmem_eSites_get w hw
          have h3 : eSites[r.1]'hr_len = eSites[eSites.idxOf w]'(by
              have := List.idxOf_lt_length_of_mem ((heSites_mem_iff _).mpr hw); wr_omega) := by
            congr 1; exact heq.symm
          exact h3.trans h2
        have hdisj_or : eSites.idxOf (T.paths[idxT kB]).first = r.1 ∨
            eSites.idxOf (T.paths[idxT kB]).last = r.1 := by
          rcases hidxT kB with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rcases hr with hr' | hr'
            · exact Or.inl (h1'.trans hr'.symm)
            · exact Or.inr (h2'.trans hr'.symm)
          · rcases hr with hr' | hr'
            · exact Or.inr (h2'.trans hr'.symm)
            · exact Or.inl (h1'.trans hr'.symm)
        rcases hdisj_or with hfeq | hleq
        · exact (hveq.trans (hget_eq _ hf_ends hfeq)).symm ▸ hf_mem
        · exact (hveq.trans (hget_eq _ hl_ends hleq)).symm ▸ hl_mem
      exact hT.2.1 (idxT kA) (idxT kB) (fun h => hAB (hidxT_inj h)) v hvP hvB
    rcases h1 with hvP1 | hvA1 | hvA2 <;> rcases h2 with hvP2 | hvB1 | hvB2
    · exact hT.2.1 (idxT ⟨k₁, hk₁⟩) (idxT ⟨k₂, hk₂⟩) hTne v hvP1 hvP2
    · exact hP_arm_disj ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ _ (Or.inl rfl) (fun h => hne (congrArg Fin.val h)) hvP1 hvB1
    · exact hP_arm_disj ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ _ (Or.inr rfl) (fun h => hne (congrArg Fin.val h)) hvP1 hvB2
    · exact hP_arm_disj ⟨k₂, hk₂⟩ ⟨k₁, hk₁⟩ _ (Or.inl rfl) (fun h => hne (congrArg Fin.val h).symm) hvP2 hvA1
    · exact harm_disj _ _ (fun h => hne_ends.1 (congrArg Fin.val h)) v hvA1 hvB1
    · exact harm_disj _ _ (fun h => hne_ends.2.1 (congrArg Fin.val h)) v hvA1 hvB2
    · exact hP_arm_disj ⟨k₂, hk₂⟩ ⟨k₁, hk₁⟩ _ (Or.inr rfl) (fun h => hne (congrArg Fin.val h).symm) hvP2 hvA2
    · exact harm_disj _ _ (fun h => hne_ends.2.2.1 (congrArg Fin.val h)) v hvA2 hvB1
    · exact harm_disj _ _ (fun h => hne_ends.2.2.2 (congrArg Fin.val h)) v hvA2 hvB2

end MinorDecomp

