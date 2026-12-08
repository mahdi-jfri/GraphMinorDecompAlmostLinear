module

public import MinorDecomp.Rim.Defs
public import MinorDecomp.Rim.GridBag
public import MinorDecomp.Rim.RimExists
import MinorDecomp.Rim.PlanarOps
import MinorDecomp.Society.OrderedBags
import MinorDecomp.TreeDecomp.FibreExpansion
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Part 2 of Lemma 9.2: Connectivity of `H ∪ C` and exclusion of `W`-rooted `p`-grids

This file proves the second half of **Lemma 9.2 (A boundary cycle exists and encloses no rooted
grid)** (Section 9) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026):

1. `lemma_9_2_connected`: for every permitted pair `(C, E_C, W, E_H)` in a vertex-induced residual
   `F = F_0[V_F]`, `H ∪ C` (and hence `F[W]`) connects `W`.
2. `nonCrossing_of_wheel_embedsIn_sphere`: if a cycle `C` (`4 ≤ C.length`) plus a fresh hub `z`
   adjacent to all of `C` plus chords `E` embeds in the sphere, then the chords `E` are
   non-crossing on `C` (otherwise `K_5` is a minor, contradicting `not_k5_minor_of_planar`).
3. `lemma_9_2_no_rooted_grid`: for `p = rimParam d b = 1 + max {3(2d + 1), b}`, no `p × p` grid
   minor model in `F = F_0[V_F]` is rooted in `W`.
-/

namespace MinorDecomp

/-! ## Helper: no edge of `F` leaves `W \ C` to outside `W` -/

private lemma residual_adj_off_C_mem_W {J : Graph} {Ω : List ℕ} {d : ℕ}
    {V_F : Finset ℕ} {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H)
    {u v : ℕ} (huW : u ∈ W) (huC : u ∉ C)
    (hadj : (residualGraph (rimAugGraph J Ω) V_F).adj.Adj u v) :
    v ∈ W ∧ (edgeSubsetGraph J E_H).adj.Adj u v := by
  obtain ⟨_, _, _, hW_lt, _, hW_offΩ, hEH_ends, _, hEH_inc, _, _, _⟩ := hP
  rw [residualGraph_adj_iff] at hadj
  obtain ⟨_, _, hF0⟩ := hadj
  have hu_lt : u < J.n := hW_lt u huW
  have hu_nΩ : u ∉ Ω := hW_offΩ u huW huC
  rw [rimAugGraph_adj_iff] at hF0
  rcases hF0 with hJ | ⟨_, idx, hJ⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · obtain ⟨hne, e, he, hJoins⟩ := hJ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hj_in : j ∈ E_H := by
      apply hEH_inc ⟨j, hj⟩
      rcases hJoins with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl ⟨huW, huC⟩
      · exact Or.inr ⟨huW, huC⟩
    obtain ⟨_, h1, h2⟩ := hEH_ends j hj_in
    have hvW : v ∈ W := by
      rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2; exact h1
    exact ⟨hvW, edgeSubsetGraph_adj_iff.mpr ⟨hne, ⟨j, hj⟩, hj_in, hJoins⟩⟩
  · exfalso
    rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu_nΩ (List.getElem_mem idx.2)
    · exact hu_nΩ (List.getElem_mem _)
  · omega
  · exact absurd h2 hu_nΩ

/-! ## Connectivity of `H ∪ C` on `W` -/

public section

/-- **Lemma 9.2, connectivity part** (Section 9): for every permitted pair
`(C, E_C, W, E_H)` in a vertex-induced residual `F = F_0[V_F]`, `H ∪ C` connects `W`. -/
theorem lemma_9_2_connected {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b) {V_F : Finset ℕ}
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H) :
    (edgeSubsetGraph (rimAugGraph J Ω) (E_H ∪ E_C.toFinset)).IsConnectedSet (W : Set ℕ) := by
  classical
  obtain ⟨_, _, _, _, h4, _⟩ := hH
  obtain ⟨⟨hC4, hCnd, hC_in, hEC_len, _, hEC_joins⟩, _, _, hW_lt, hC_sub, hW_offΩ,
    hEH_ends, _, hEH_inc, _, _, _⟩ := hP
  let F₀ := rimAugGraph J Ω
  let HC := edgeSubsetGraph F₀ (E_H ∪ E_C.toFinset)
  have hC0_mem : C[0]'(by omega) ∈ W := hC_sub (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
  -- Step 1: Every vertex of `C` reaches `C[0]` in `HC[W]`.
  have hC_reach : ∀ k (hk : k < C.length),
      (HC.adj.induce (W : Set ℕ)).Reachable
        ⟨C[k]'hk, hC_sub (List.mem_toFinset.mpr (List.getElem_mem hk))⟩
        ⟨C[0]'(by omega), hC0_mem⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      obtain ⟨hjm, _, hJ⟩ := hEC_joins ⟨k, by omega⟩
      have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [Fin.getElem_fin, hmod] at hJ
      have hne : C[k + 1]'hk ≠ C[k]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hCnd).mp h; omega
      have he_mem : E_C.getD k 0 ∈ E_H ∪ E_C.toFinset := by
        apply Finset.mem_union_right
        rw [List.mem_toFinset, List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem (by omega)
      have hadj : (HC.adj.induce (W : Set ℕ)).Adj
          ⟨C[k + 1]'hk, hC_sub (List.mem_toFinset.mpr (List.getElem_mem hk))⟩
          ⟨C[k]'(by omega), hC_sub (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩ :=
        edgeSubsetGraph_adj_iff.mpr ⟨hne, ⟨E_C.getD k 0, hjm⟩, he_mem, Or.symm hJ⟩
      exact hadj.reachable.trans (ih (by omega))
  -- Step 2: Every vertex `v ∈ W` reaches some vertex of `C` in `HC[W]`.
  have hall_reach : ∀ v (hv : v ∈ W),
      (HC.adj.induce (W : Set ℕ)).Reachable ⟨v, hv⟩ ⟨C[0]'(by omega), hC0_mem⟩ := by
    intro v hv
    let U : Finset ℕ := W.filter fun w =>
      ∃ hw : w ∈ W, (HC.adj.induce (W : Set ℕ)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
    have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hv, hv, SimpleGraph.Reachable.refl _⟩
    by_cases hhit : ∃ c ∈ C, c ∈ U
    · obtain ⟨c, hc, hcU⟩ := hhit
      obtain ⟨_, hcW, hvc⟩ := Finset.mem_filter.mp hcU
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact hvc.trans (hC_reach k hk)
    · exfalso
      push Not at hhit
      have hU_sub : U ⊆ Finset.range J.n \ Ω.toFinset := by
        intro u hu
        have huW : u ∈ W := (Finset.mem_filter.mp hu).1
        have huC : u ∉ C := fun h => hhit u h hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hW_lt u huW),
          fun hΩ => hW_offΩ u huW huC (List.mem_toFinset.mp hΩ)⟩
      have hnbr_pos : 0 < (J.openNbr U).card := by have := h4 U ⟨v, hvU⟩ hU_sub; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hnbr_pos
      obtain ⟨_, hw_notU, u, huU, huw⟩ := Graph.mem_openNbr.mp hw
      obtain ⟨huW, _, hvu⟩ := Finset.mem_filter.mp huU
      have huC : u ∉ C := fun h => hhit u h huU
      obtain ⟨hne, e, he, hJoins⟩ := huw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      have hjH : j ∈ E_H := by
        apply hEH_inc ⟨j, hj⟩
        rcases hJoins with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Or.inl ⟨huW, huC⟩
        · exact Or.inr ⟨huW, huC⟩
      obtain ⟨_, h1, h2⟩ := hEH_ends j hjH
      have hwW : w ∈ W := by rcases hJoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2; exact h1
      have hadj_uw : (HC.adj.induce (W : Set ℕ)).Adj ⟨u, huW⟩ ⟨w, hwW⟩ := by
        refine edgeSubsetGraph_adj_iff.mpr
          ⟨hne, ⟨j, by rw [rimAugGraph_m]; omega⟩, Finset.mem_union_left _ hjH, ?_⟩
        rw [rimAugGraph_edge_orig hj]; exact hJoins
      exact hw_notU (Finset.mem_filter.mpr ⟨hwW, hwW, hvu.trans hadj_uw.reachable⟩)
  refine { nonempty := ⟨⟨C[0]'(by omega), hC0_mem⟩⟩, preconnected := fun a b => ?_ }
  exact (hall_reach a.1 a.2).trans (hall_reach b.1 b.2).symm

/-- Corollary: `W` is also connected in the residual graph `F = F_0[V_F]`. -/
theorem lemma_9_2_connected_residual {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b) {V_F : Finset ℕ}
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H) :
    (residualGraph (rimAugGraph J Ω) V_F).IsConnectedSet (W : Set ℕ) := by
  have hconn := lemma_9_2_connected hH hP
  obtain ⟨_, _, hW_sub, _, _, _, _, _, _, _, _, _⟩ := hP
  refine { nonempty := hconn.nonempty, preconnected := fun a b => ?_ }
  obtain ⟨p⟩ := hconn.preconnected a b
  refine ⟨p.map ⟨id, fun {x y} hxy => ?_⟩⟩
  change (residualGraph (rimAugGraph J Ω) V_F).adj.Adj x.1 y.1
  rw [residualGraph_adj_iff]
  exact ⟨hW_sub x.2, hW_sub y.2, edgeSubsetGraph_adj_le hxy⟩

end

/-! ## Planarity of wheel + chords forces chords to be non-crossing -/

private def wheelWithChords (C : List ℕ) (z : ℕ) (E : List (ℕ × ℕ)) : Graph where
  n := max (z + 1) (C.foldr max 0 + 1)
  edges := E ++ flaggedCycleEdges C ++ C.map fun c => (z, c)

private lemma mem_le_foldr_max {C : List ℕ} {v : ℕ} (hv : v ∈ C) : v ≤ C.foldr max 0 := by
  induction C with
  | nil => simp at hv
  | cons a t ih =>
    rcases List.mem_cons.mp hv with rfl | ht
    · exact le_max_left v _
    · exact (ih ht).trans (le_max_right a _)

private lemma wheelWithChords_isValid {C : List ℕ} {z : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 ∈ C ∧ e.2 ∈ C) : (wheelWithChords C z E).IsValid := by
  intro e he
  simp only [wheelWithChords, List.mem_append, List.mem_map] at he
  rcases he with (he | he) | ⟨c, hc, rfl⟩
  · obtain ⟨h1, h2⟩ := hE e he
    have := mem_le_foldr_max h1; have := mem_le_foldr_max h2
    exact ⟨by simp [wheelWithChords]; omega, by simp [wheelWithChords]; omega⟩
  · rw [mem_flaggedCycleEdges_iff] at he
    obtain ⟨i, rfl⟩ := he
    have := mem_le_foldr_max (List.getElem_mem i.2)
    have := mem_le_foldr_max (List.getElem_mem (Nat.mod_lt (i.1 + 1) (Fin.pos i)))
    exact ⟨by simp [wheelWithChords]; omega, by simp [wheelWithChords]; omega⟩
  · have := mem_le_foldr_max hc
    exact ⟨by simp [wheelWithChords], by simp [wheelWithChords]; omega⟩

private lemma wheelWithChords_adj_spoke {C : List ℕ} {z : ℕ} {E : List (ℕ × ℕ)}
    (hz : z ∉ C) {c : ℕ} (hc : c ∈ C) : (wheelWithChords C z E).adj.Adj z c :=
  ⟨fun h => hz (h ▸ hc), (z, c),
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩

private lemma wheelWithChords_adj_cycle {C : List ℕ} {z : ℕ} {E : List (ℕ × ℕ)}
    (h4 : 4 ≤ C.length) (hnd : C.Nodup) (i : Fin C.length) :
    (wheelWithChords C z E).adj.Adj C[i]
      (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  have hne : C[i] ≠ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    have hi := i.2
    by_cases hlast : i.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hlast] at this; omega
    · have hl : i.1 + 1 = C.length := by omega
      rw [hl, Nat.mod_self] at this; omega
  exact ⟨hne, _, List.mem_append_left _ (List.mem_append_right _ (mem_flaggedCycleEdges_iff.mpr ⟨i, rfl⟩)),
    Or.inl ⟨rfl, rfl⟩⟩

private lemma wheelWithChords_adj_chord {C : List ℕ} {z : ℕ} {E : List (ℕ × ℕ)}
    {u v : ℕ} (huv : u ≠ v) (h : ∃ e ∈ E, Joins e u v) :
    (wheelWithChords C z E).adj.Adj u v := by
  obtain ⟨e, he, hJ⟩ := h
  exact ⟨huv, e, List.mem_append_left _ (List.mem_append_left _ he), hJ⟩

/-- If `wheelWithChords C z E` embeds in the sphere (`4 ≤ C.length`, `C.Nodup`, `z ∉ C`), then the
chords `E` are non-crossing on `C` (otherwise `K_5` is a minor). -/
private theorem nonCrossing_of_wheel_embedsIn_sphere {C : List ℕ} {z : ℕ} {E : List (ℕ × ℕ)}
    (h4 : 4 ≤ C.length) (hnd : C.Nodup) (hz : z ∉ C)
    (hE : ∀ e ∈ E, e.1 ∈ C ∧ e.2 ∈ C)
    (hpl : (wheelWithChords C z E).EmbedsIn 2 True) :
    NonCrossingOnCycle C E := by
  unfold NonCrossingOnCycle
  intro i₁ j₁ i₂ j₂ h1 h2 h3 he₁ he₂
  let G := wheelWithChords C z E
  have hG_val : G.IsValid := wheelWithChords_isValid hE
  have hL := C.length
  have hi1 := i₁.2; have hj1 := j₁.2; have hi2 := i₂.2; have hj2 := j₂.2
  -- Build a `K_5` minor model in `G`: branch 0 = `{z}`, branches 1..4 = four arcs of `C`.
  let arc1 : List ℕ := (List.range (j₁.1 - i₁.1)).map fun k => C.getD (i₁.1 + k) 0
  let arc2 : List ℕ := (List.range (i₂.1 - j₁.1)).map fun k => C.getD (j₁.1 + k) 0
  let arc3 : List ℕ := (List.range (j₂.1 - i₂.1)).map fun k => C.getD (i₂.1 + k) 0
  let arc4 : List ℕ := (List.range (C.length - j₂.1 + i₁.1)).map fun k => C.getD ((j₂.1 + k) % C.length) 0
  let brList : List (List ℕ) := [[z], arc1, arc2, arc3, arc4]
  have hmem_arc : ∀ (a len : ℕ), 0 < len → len ≤ C.length →
      ∀ v, v ∈ (List.range len).map (fun k => C.getD ((a + k) % C.length) 0) ↔
        ∃ k < len, C[(a + k) % C.length]'(Nat.mod_lt _ (by omega)) = v := by
    intro a len _ _ v
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, (List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))⟩
  have harc_conn : ∀ (a len : ℕ), 0 < len → len ≤ C.length →
      G.IsConnectedSet {v | v ∈ (List.range len).map (fun k => C.getD ((a + k) % C.length) 0)} := by
    intro a len hpos hle
    let S : Set ℕ := {v | v ∈ (List.range len).map (fun k => C.getD ((a + k) % C.length) 0)}
    have hmemk : ∀ k (hk : k < len), C[(a + k) % C.length]'(Nat.mod_lt _ (by omega)) ∈ S := fun k hk =>
      (hmem_arc a len hpos hle _).mpr ⟨k, hk, rfl⟩
    have hreach0 : ∀ k (hk : k < len),
        (G.adj.induce S).Reachable ⟨_, hmemk k hk⟩ ⟨_, hmemk 0 hpos⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hadj := (wheelWithChords_adj_cycle (E := E) (z := z) h4 hnd
          ⟨(a + k) % C.length, Nat.mod_lt _ (by omega)⟩).symm
        have hmod : ((a + k) % C.length + 1) % C.length = (a + (k + 1)) % C.length := by
          rw [Nat.mod_add_mod, show a + k + 1 = a + (k + 1) by omega]
        have hadj' : (G.adj.induce S).Adj ⟨_, hmemk (k + 1) hk⟩ ⟨_, hmemk k (by omega)⟩ := by
          simpa [hmod] using hadj
        exact hadj'.reachable.trans (ih (by omega))
    refine { nonempty := ⟨⟨_, hmemk 0 hpos⟩⟩, preconnected := fun x y => ?_ }
    obtain ⟨kx, hkx, hxeq⟩ := (hmem_arc a len hpos hle x.1).mp x.2
    obtain ⟨ky, hky, hyeq⟩ := (hmem_arc a len hpos hle y.1).mp y.2
    have hx' : x = ⟨_, hmemk kx hkx⟩ := Subtype.ext hxeq.symm
    have hy' : y = ⟨_, hmemk ky hky⟩ := Subtype.ext hyeq.symm
    rw [hx', hy']
    exact (hreach0 kx hkx).trans (hreach0 ky hky).symm
  -- Rewrite `arc1, arc2, arc3` in modular form for uniform membership and connectivity.
  have harc1_eq : arc1 = (List.range (j₁.1 - i₁.1)).map (fun k => C.getD ((i₁.1 + k) % C.length) 0) := by
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk; rw [Nat.mod_eq_of_lt (by omega)]
  have harc2_eq : arc2 = (List.range (i₂.1 - j₁.1)).map (fun k => C.getD ((j₁.1 + k) % C.length) 0) := by
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk; rw [Nat.mod_eq_of_lt (by omega)]
  have harc3_eq : arc3 = (List.range (j₂.1 - i₂.1)).map (fun k => C.getD ((i₂.1 + k) % C.length) 0) := by
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk; rw [Nat.mod_eq_of_lt (by omega)]
  have hbr_mem : ∀ (idx : Fin 5) (v : ℕ), v ∈ brList[idx.1]'(by simp [brList]) →
      (idx.1 = 0 ∧ v = z) ∨
      (idx.1 = 1 ∧ ∃ k, i₁.1 ≤ k ∧ k < j₁.1 ∧ ∃ hk : k < C.length, C[k]'hk = v) ∨
      (idx.1 = 2 ∧ ∃ k, j₁.1 ≤ k ∧ k < i₂.1 ∧ ∃ hk : k < C.length, C[k]'hk = v) ∨
      (idx.1 = 3 ∧ ∃ k, i₂.1 ≤ k ∧ k < j₂.1 ∧ ∃ hk : k < C.length, C[k]'hk = v) ∨
      (idx.1 = 4 ∧ ∃ k, (j₂.1 ≤ k ∨ k < i₁.1) ∧ ∃ hk : k < C.length, C[k]'hk = v) := by
    intro idx v hv
    fin_cases idx
    · simp only [brList, List.getElem_cons_zero, List.mem_singleton] at hv
      exact Or.inl ⟨rfl, hv⟩
    · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero, harc1_eq] at hv
      obtain ⟨k, hk, rfl⟩ := (hmem_arc i₁.1 (j₁.1 - i₁.1) (by omega) (by omega) v).mp hv
      have hm : (i₁.1 + k) % C.length = i₁.1 + k := Nat.mod_eq_of_lt (by omega)
      exact Or.inr (Or.inl ⟨rfl, i₁.1 + k, by omega, by omega, by omega, by simp [hm]⟩)
    · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero, harc2_eq] at hv
      obtain ⟨k, hk, rfl⟩ := (hmem_arc j₁.1 (i₂.1 - j₁.1) (by omega) (by omega) v).mp hv
      have hm : (j₁.1 + k) % C.length = j₁.1 + k := Nat.mod_eq_of_lt (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨rfl, j₁.1 + k, by omega, by omega, by omega, by simp [hm]⟩))
    · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero, harc3_eq] at hv
      obtain ⟨k, hk, rfl⟩ := (hmem_arc i₂.1 (j₂.1 - i₂.1) (by omega) (by omega) v).mp hv
      have hm : (i₂.1 + k) % C.length = i₂.1 + k := Nat.mod_eq_of_lt (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i₂.1 + k, by omega, by omega, by omega, by simp [hm]⟩)))
    · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero] at hv
      obtain ⟨k, hk, rfl⟩ := (hmem_arc j₂.1 (C.length - j₂.1 + i₁.1) (by omega) (by omega) v).mp hv
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (j₂.1 + k) % C.length, ?_, Nat.mod_lt _ (by omega), rfl⟩)))
      by_cases hwrap : j₂.1 + k < C.length
      · left; rw [Nat.mod_eq_of_lt hwrap]; omega
      · right
        have hmod : (j₂.1 + k) % C.length = j₂.1 + k - C.length := by
          calc (j₂.1 + k) % C.length = ((j₂.1 + k - C.length) + C.length) % C.length := by congr 1; omega
            _ = (j₂.1 + k - C.length) % C.length := Nat.add_mod_right _ _
            _ = j₂.1 + k - C.length := Nat.mod_eq_of_lt (by omega)
        omega
  -- Check pairwise adjacency between every pair of distinct branches in `brList`.
  have hpair_adj : ∀ a b : Fin 5, a.1 < b.1 →
      ∃ p ∈ brList[a.1]'(by simp [brList]),
        ∃ q ∈ brList[b.1]'(by simp [brList]), G.adj.Adj p q := by
    have hi1_in : C[i₁] ∈ arc1 := by
      rw [harc1_eq, hmem_arc i₁.1 (j₁.1 - i₁.1) (by omega) (by omega)]
      exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hi1]⟩
    have hj1_in : C[j₁] ∈ arc2 := by
      rw [harc2_eq, hmem_arc j₁.1 (i₂.1 - j₁.1) (by omega) (by omega)]
      exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hj1]⟩
    have hi2_in : C[i₂] ∈ arc3 := by
      rw [harc3_eq, hmem_arc i₂.1 (j₂.1 - i₂.1) (by omega) (by omega)]
      exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hi2]⟩
    have hj2_in : C[j₂] ∈ arc4 := by
      rw [hmem_arc j₂.1 (C.length - j₂.1 + i₁.1) (by omega) (by omega)]
      exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hj2]⟩
    have hj1p_in : C[j₁.1 - 1]'(by omega) ∈ arc1 := by
      rw [harc1_eq, hmem_arc i₁.1 (j₁.1 - i₁.1) (by omega) (by omega)]
      exact ⟨j₁.1 - 1 - i₁.1, by omega, by
        have h1 : i₁.1 + (j₁.1 - 1 - i₁.1) = j₁.1 - 1 := by omega
        simp [h1, Nat.mod_eq_of_lt (show j₁.1 - 1 < C.length by omega)]⟩
    have hi2p_in : C[i₂.1 - 1]'(by omega) ∈ arc2 := by
      rw [harc2_eq, hmem_arc j₁.1 (i₂.1 - j₁.1) (by omega) (by omega)]
      exact ⟨i₂.1 - 1 - j₁.1, by omega, by
        have h1 : j₁.1 + (i₂.1 - 1 - j₁.1) = i₂.1 - 1 := by omega
        simp [h1, Nat.mod_eq_of_lt (show i₂.1 - 1 < C.length by omega)]⟩
    have hj2p_in : C[j₂.1 - 1]'(by omega) ∈ arc3 := by
      rw [harc3_eq, hmem_arc i₂.1 (j₂.1 - i₂.1) (by omega) (by omega)]
      exact ⟨j₂.1 - 1 - i₂.1, by omega, by
        have h1 : i₂.1 + (j₂.1 - 1 - i₂.1) = j₂.1 - 1 := by omega
        simp [h1, Nat.mod_eq_of_lt (show j₂.1 - 1 < C.length by omega)]⟩
    have hi1p_in : C[(i₁.1 + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ arc4 := by
      rw [hmem_arc j₂.1 (C.length - j₂.1 + i₁.1) (by omega) (by omega)]
      refine ⟨C.length - j₂.1 + i₁.1 - 1, by omega, ?_⟩
      have hsum : j₂.1 + (C.length - j₂.1 + i₁.1 - 1) = i₁.1 + C.length - 1 := by omega
      simp [hsum]
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact ⟨z, by simp [brList], C[i₁], hi1_in, wheelWithChords_adj_spoke hz (List.getElem_mem hi1)⟩
    · exact ⟨z, by simp [brList], C[j₁], hj1_in, wheelWithChords_adj_spoke hz (List.getElem_mem hj1)⟩
    · exact ⟨z, by simp [brList], C[i₂], hi2_in, wheelWithChords_adj_spoke hz (List.getElem_mem hi2)⟩
    · exact ⟨z, by simp [brList], C[j₂], hj2_in, wheelWithChords_adj_spoke hz (List.getElem_mem hj2)⟩
    · refine ⟨C[j₁.1 - 1]'(by omega), hj1p_in, C[j₁], hj1_in, ?_⟩
      have := wheelWithChords_adj_cycle (E := E) (z := z) h4 hnd ⟨j₁.1 - 1, by omega⟩
      have hm : (j₁.1 - 1 + 1) % C.length = j₁.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj1]
      simpa [hm] using this
    · refine ⟨C[i₁], hi1_in, C[i₂], hi2_in, wheelWithChords_adj_chord (fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega) he₁⟩
    · refine ⟨C[i₁], hi1_in, C[(i₁.1 + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)), hi1p_in, ?_⟩
      have := (wheelWithChords_adj_cycle (E := E) (z := z) h4 hnd
        ⟨(i₁.1 + C.length - 1) % C.length, Nat.mod_lt _ (by omega)⟩).symm
      have hm : ((i₁.1 + C.length - 1) % C.length + 1) % C.length = i₁.1 := by
        rw [Nat.mod_add_mod, show i₁.1 + C.length - 1 + 1 = i₁.1 + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi1]
      simpa [hm] using this
    · refine ⟨C[i₂.1 - 1]'(by omega), hi2p_in, C[i₂], hi2_in, ?_⟩
      have := wheelWithChords_adj_cycle (E := E) (z := z) h4 hnd ⟨i₂.1 - 1, by omega⟩
      have hm : (i₂.1 - 1 + 1) % C.length = i₂.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi2]
      simpa [hm] using this
    · refine ⟨C[j₁], hj1_in, C[j₂], hj2_in, wheelWithChords_adj_chord (fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega) he₂⟩
    · refine ⟨C[j₂.1 - 1]'(by omega), hj2p_in, C[j₂], hj2_in, ?_⟩
      have := wheelWithChords_adj_cycle (E := E) (z := z) h4 hnd ⟨j₂.1 - 1, by omega⟩
      have hm : (j₂.1 - 1 + 1) % C.length = j₂.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj2]
      simpa [hm] using this
  -- Choose edge indices for all edges of `completeGraph 5`.
  have hedge_ex : ∀ j : Fin (completeGraph 5).m,
      ∃ (eidx : ℕ) (heidx : eidx < G.m),
        ∃ p ∈ brList[((completeGraph 5).edge j).1]'(by
          have := ((completeGraph_isSimple 5).1 _ (List.getElem_mem j.2)).1; simp [brList]; exact this),
        ∃ q ∈ brList[((completeGraph 5).edge j).2]'(by
          have := ((completeGraph_isSimple 5).1 _ (List.getElem_mem j.2)).2; simp [brList]; exact this),
        Joins (G.edge ⟨eidx, heidx⟩) p q := by
    intro j
    have hlt := (completeGraph_isSimple 5).1 _ (List.getElem_mem j.2)
    have hnl := (completeGraph_isSimple 5).2.1 _ (List.getElem_mem j.2)
    let a : Fin 5 := ⟨((completeGraph 5).edge j).1, hlt.1⟩
    let b : Fin 5 := ⟨((completeGraph 5).edge j).2, hlt.2⟩
    have hne : a.1 ≠ b.1 := hnl
    have haux : ∃ p ∈ brList[a.1]'(by simp [brList]),
        ∃ q ∈ brList[b.1]'(by simp [brList]), G.adj.Adj p q := by
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hpair_adj a b hlt'
      · obtain ⟨q, hq, p, hp, hadj⟩ := hpair_adj b a hgt'
        exact ⟨p, hp, q, hq, hadj.symm⟩
    obtain ⟨p, hp, q, hq, _, e, he, hJ⟩ := haux
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨idx, hidx, p, hp, q, hq, hJ⟩
  choose eidx heidx_lt heidx_spec using hedge_ex
  let M : MinorModel := ⟨brList, List.ofFn eidx⟩
  have hM : M.IsModel (completeGraph 5) G := by
    refine ⟨by simp [M, brList, completeGraph], by simp [M], ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      have hx' : x < brList.length := by simpa [brList, completeGraph] using hx
      have hxv : v ∈ brList[x]'hx' := by
        rw [MinorModel.branchSet] at hv
        change v ∈ brList.getD x [] at hv
        rwa [List.getD_eq_getElem _ _ hx'] at hv
      rcases hbr_mem ⟨x, hx⟩ v hxv with ⟨_, rfl⟩ | ⟨_, k, _, _, hk, rfl⟩ | ⟨_, k, _, _, hk, rfl⟩ |
        ⟨_, k, _, _, hk, rfl⟩ | ⟨_, k, _, hk, rfl⟩
      · change v < max (v + 1) _; omega
      · have := mem_le_foldr_max (List.getElem_mem hk); change C[k] < max (z + 1) _; omega
      · have := mem_le_foldr_max (List.getElem_mem hk); change C[k] < max (z + 1) _; omega
      · have := mem_le_foldr_max (List.getElem_mem hk); change C[k] < max (z + 1) _; omega
      · have := mem_le_foldr_max (List.getElem_mem hk); change C[k] < max (z + 1) _; omega
    · intro x hx
      have hx' : x < brList.length := by simpa [brList, completeGraph] using hx
      have hset : M.branchSet x = {v | v ∈ brList[x]'hx'} := by
        ext v; change v ∈ brList.getD x [] ↔ v ∈ brList[x]'hx'; rw [List.getD_eq_getElem _ _ hx']
      rw [hset]
      have hx5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by change x < 5 at hx; omega
      rcases hx5 with rfl | rfl | rfl | rfl | rfl
      · refine { nonempty := ⟨⟨z, by simp [brList]⟩⟩, preconnected := fun a b => ?_ }
        have ha : a.1 = z := by simpa [brList] using a.2
        have hb : b.1 = z := by simpa [brList] using b.2
        have : a = b := Subtype.ext (ha.trans hb.symm)
        rw [this]
      · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero, harc1_eq]
        exact harc_conn i₁.1 (j₁.1 - i₁.1) (by omega) (by omega)
      · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero, harc2_eq]
        exact harc_conn j₁.1 (i₂.1 - j₁.1) (by omega) (by omega)
      · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero, harc3_eq]
        exact harc_conn i₂.1 (j₂.1 - i₂.1) (by omega) (by omega)
      · simp only [brList, List.getElem_cons_succ, List.getElem_cons_zero]
        exact harc_conn j₂.1 (C.length - j₂.1 + i₁.1) (by omega) (by omega)
    · intro x hx y hy hxy
      rw [Set.disjoint_left]
      intro v hvx hvy
      have hx' : x < brList.length := by simpa [brList, completeGraph] using hx
      have hy' : y < brList.length := by simpa [brList, completeGraph] using hy
      have hvx' : v ∈ brList[x]'hx' := by
        rw [MinorModel.branchSet] at hvx; change v ∈ brList.getD x [] at hvx
        rwa [List.getD_eq_getElem _ _ hx'] at hvx
      have hvy' : v ∈ brList[y]'hy' := by
        rw [MinorModel.branchSet] at hvy; change v ∈ brList.getD y [] at hvy
        rwa [List.getD_eq_getElem _ _ hy'] at hvy
      let arcOf (k : ℕ) : ℕ :=
        if i₁.1 ≤ k ∧ k < j₁.1 then 1
        else if j₁.1 ≤ k ∧ k < i₂.1 then 2
        else if i₂.1 ≤ k ∧ k < j₂.1 then 3
        else 4
      have hclassify : ∀ (u : ℕ) (hu : u < 5), v ∈ brList[u]'(by simp [brList]; exact hu) →
          (u = 0 ∧ v = z) ∨ (∃ k, ∃ hk : k < C.length, C[k]'hk = v ∧ u = arcOf k) := by
        intro u hu hvu
        rcases hbr_mem ⟨u, hu⟩ v hvu with ⟨h0, hEq⟩ | ⟨h1, k, ha, hb, hk, hEq⟩ |
          ⟨h2, k, ha, hb, hk, hEq⟩ | ⟨h3, k, ha, hb, hk, hEq⟩ | ⟨h4, k, hab, hk, hEq⟩
        · exact Or.inl ⟨h0, hEq⟩
        · refine Or.inr ⟨k, hk, hEq, ?_⟩; dsimp only [arcOf]; simp only [ha, hb, and_self, ↓reduceIte]; exact h1
        · refine Or.inr ⟨k, hk, hEq, ?_⟩
          dsimp only [arcOf]; simp only [show ¬ (i₁.1 ≤ k ∧ k < j₁.1) by omega, ha, hb, and_self, ↓reduceIte]; exact h2
        · refine Or.inr ⟨k, hk, hEq, ?_⟩
          dsimp only [arcOf]
          simp only [show ¬ (i₁.1 ≤ k ∧ k < j₁.1) by omega, show ¬ (j₁.1 ≤ k ∧ k < i₂.1) by omega,
            ha, hb, and_self, ↓reduceIte]; exact h3
        · refine Or.inr ⟨k, hk, hEq, ?_⟩
          dsimp only [arcOf]
          simp only [show ¬ (i₁.1 ≤ k ∧ k < j₁.1) by omega, show ¬ (j₁.1 ≤ k ∧ k < i₂.1) by omega,
            show ¬ (i₂.1 ≤ k ∧ k < j₂.1) by omega, ↓reduceIte]; exact h4
      rcases hclassify x hx hvx' with ⟨hx0, hvz⟩ | ⟨k1, hk1, hCk1, hx_arc⟩ <;>
      rcases hclassify y hy hvy' with ⟨hy0, hvz'⟩ | ⟨k2, hk2, hCk2, hy_arc⟩
      · exact hxy (hx0.trans hy0.symm)
      · exact hz (by rw [← hvz, ← hCk2]; exact List.getElem_mem hk2)
      · exact hz (by rw [← hvz', ← hCk1]; exact List.getElem_mem hk1)
      · have hkeq : k1 = k2 := (List.Nodup.getElem_inj_iff hnd).mp (hCk1.trans hCk2.symm)
        exact hxy (hx_arc.trans (hkeq ▸ hy_arc.symm))
    · intro j
      have hget : M.edge.getD j.1 0 = eidx j := by
        rw [List.getD_eq_getElem _ _ (by simp [M])]
        simp [M]
      rw [hget]
      obtain ⟨p, hp, q, hq, hJ⟩ := heidx_spec j
      have hlt := (completeGraph_isSimple 5).1 _ (List.getElem_mem j.2)
      have h1' : ((completeGraph 5).edge j).1 < brList.length := hlt.1
      have h2' : ((completeGraph 5).edge j).2 < brList.length := hlt.2
      refine ⟨heidx_lt j, p, ?_, q, ?_, hJ⟩
      · change p ∈ brList.getD ((completeGraph 5).edge j).1 []; rwa [List.getD_eq_getElem _ _ h1']
      · change q ∈ brList.getD ((completeGraph 5).edge j).2 []; rwa [List.getD_eq_getElem _ _ h2']
  exact not_k5_minor_of_planar hG_val hpl ⟨M, hM⟩

/-! ## Contracting a connected branch toward `W` -/

/-- Partition a connected set `B` in `F` meeting `W` into connected stars `S(w)` (`w ∈ B ∩ W`)
such that `S(w) ∩ W = {w}`. -/
private lemma partition_branch_to_W {F : Graph} {B W : Set ℕ}
    (hconn : F.IsConnectedSet B) (hmeet : ∃ w ∈ B, w ∈ W) :
    ∃ root : {u // u ∈ B} → {w // w ∈ B ∧ w ∈ W},
      (∀ u (hu : u.1 ∈ W), root u = ⟨u.1, u.2, hu⟩) ∧
      ∀ w : {w // w ∈ B ∧ w ∈ W},
        F.IsConnectedSet {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = w} := by
  classical
  let P (u : {u // u ∈ B}) (k : ℕ) : Prop :=
    ∃ w : {w // w ∈ B ∧ w ∈ W}, ∃ p : (F.adj.induce B).Walk u ⟨w.1, w.2.1⟩, p.length = k
  have hP_ex : ∀ u : {u // u ∈ B}, ∃ k, P u k := fun u => by
    obtain ⟨w₀, hw₀B, hw₀W⟩ := hmeet
    obtain ⟨p⟩ := hconn.preconnected u ⟨w₀, hw₀B⟩
    exact ⟨p.length, ⟨w₀, hw₀B, hw₀W⟩, p, rfl⟩
  let distW (u : {u // u ∈ B}) : ℕ := Nat.find (hP_ex u)
  have hdist_spec : ∀ u, P u (distW u) := fun u => Nat.find_spec (hP_ex u)
  have hdist_le : ∀ u k, P u k → distW u ≤ k := fun u k hk => Nat.find_min' (hP_ex u) hk
  have hstep_ex : ∀ u : {u // u ∈ B}, u.1 ∉ W →
      ∃ v : {u // u ∈ B}, (F.adj.induce B).Adj u v ∧ distW v < distW u := by
    intro u huW
    obtain ⟨w, p, hp⟩ := hdist_spec u
    cases p with
    | nil =>
      exact absurd w.2.2 huW
    | @cons _ v _ hadj rest =>
      have hv_le : distW v ≤ rest.length := hdist_le v rest.length ⟨w, rest, rfl⟩
      simp only [SimpleGraph.Walk.length_cons] at hp
      exact ⟨v, hadj, by omega⟩
  let root : {u // u ∈ B} → {w // w ∈ B ∧ w ∈ W} :=
    WellFounded.fix (InvImage.wf distW wellFounded_lt) fun u rec =>
      if hu : u.1 ∈ W then ⟨u.1, u.2, hu⟩
      else
        let hst := hstep_ex u hu
        rec hst.choose hst.choose_spec.2
  have hroot_W : ∀ u (hu : u.1 ∈ W), root u = ⟨u.1, u.2, hu⟩ := by
    intro u hu
    dsimp only [root]
    rw [WellFounded.fix_eq]
    simp only [hu, ↓reduceDIte]
  have hroot_step : ∀ u (hu : u.1 ∉ W),
      ∃ v : {u // u ∈ B}, (F.adj.induce B).Adj u v ∧ distW v < distW u ∧ root u = root v := by
    intro u hu
    refine ⟨(hstep_ex u hu).choose, (hstep_ex u hu).choose_spec.1, (hstep_ex u hu).choose_spec.2, ?_⟩
    conv_lhs => dsimp only [root]; rw [WellFounded.fix_eq]
    simp only [hu, ↓reduceDIte]
    rfl
  have hreach_root : ∀ u : {u // u ∈ B},
      (F.adj.induce {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = root u}).Reachable
        ⟨u.1, u.2, rfl⟩
        ⟨(root u).1, (root u).2.1, hroot_W ⟨(root u).1, (root u).2.1⟩ (root u).2.2⟩ := by
    intro u
    induction h : distW u using Nat.strong_induction_on generalizing u with
    | ind d ih =>
      by_cases hu : u.1 ∈ W
      · have hEq : root u = ⟨u.1, u.2, hu⟩ := hroot_W u hu
        have hsub : (⟨u.1, u.2, rfl⟩ : {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = root u}) =
            ⟨(root u).1, (root u).2.1, hroot_W ⟨(root u).1, (root u).2.1⟩ (root u).2.2⟩ :=
          Subtype.ext (by simp [hEq])
        rw [hsub]
      · obtain ⟨v, hadj, hlt, hrv⟩ := hroot_step u hu
        have hstep : (F.adj.induce {x | ∃ hx : x ∈ B, root ⟨x, hx⟩ = root u}).Adj
            ⟨u.1, u.2, rfl⟩ ⟨v.1, v.2, hrv.symm⟩ := hadj
        have hv_reach := ih (distW v) (h ▸ hlt) v rfl
        let f : {x | ∃ hx : x ∈ B, root ⟨x, hx⟩ = root v} →
            {x | ∃ hx : x ∈ B, root ⟨x, hx⟩ = root u} :=
          fun x => ⟨x.1, x.2.1, x.2.2.trans hrv.symm⟩
        have hv_reach' : (F.adj.induce {x | ∃ hx : x ∈ B, root ⟨x, hx⟩ = root u}).Reachable
            ⟨v.1, v.2, hrv.symm⟩
            ⟨(root u).1, (root u).2.1, hroot_W ⟨(root u).1, (root u).2.1⟩ (root u).2.2⟩ := by
          obtain ⟨q⟩ := hv_reach
          exact ⟨(q.map ⟨f, fun h => h⟩).copy rfl (Subtype.ext (by show (root v).1 = (root u).1; rw [hrv]))⟩
        exact hstep.reachable.trans hv_reach'
  refine ⟨root, hroot_W, fun w => ?_⟩
  have hw_mem : w.1 ∈ {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = w} :=
    ⟨w.2.1, hroot_W ⟨w.1, w.2.1⟩ w.2.2⟩
  refine { nonempty := ⟨⟨w.1, hw_mem⟩⟩, preconnected := fun a b => ?_ }
  have hto_w : ∀ x : {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = w},
      (F.adj.induce {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = w}).Reachable x ⟨w.1, hw_mem⟩ := by
    intro x
    have hrx : root ⟨x.1, x.2.1⟩ = w := x.2.2
    obtain ⟨q⟩ := hreach_root ⟨x.1, x.2.1⟩
    let f : {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = root ⟨x.1, x.2.1⟩} →
        {v | ∃ hv : v ∈ B, root ⟨v, hv⟩ = w} :=
      fun z => ⟨z.1, z.2.1, z.2.2.trans hrx⟩
    exact ⟨(q.map ⟨f, fun h => h⟩).copy rfl (Subtype.ext (by show (root ⟨x.1, x.2.1⟩).1 = w.1; rw [hrx]))⟩
  exact (hto_w a).trans (hto_w b).symm

/-! ## Helper: re-indexing a tree decomposition on `C.toFinset` to `Fin C.length` -/

private lemma reindex_cycle_treeDecomp {C : List ℕ} {E : List (ℕ × ℕ)} {D : TreeDecomp}
    (hC2 : 2 ≤ C.length) (hnd : C.Nodup)
    (hE : ∀ e ∈ E, e.1 ∈ C ∧ e.2 ∈ C)
    (hD : D.IsTreeDecompositionOn C.toFinset (E ++ flaggedCycleEdges C))
    (hbag : ∀ t : Fin D.k, (D.bag t.1).card ≤ 3) :
    let J_C : Graph :=
      ⟨C.length, (E ++ flaggedCycleEdges C).map fun e => (C.idxOf e.1, C.idxOf e.2)⟩
    ∃ DJ : TreeDecomp,
      DJ.IsTreeDecomposition J_C ∧
      (∀ t : Fin DJ.k, (DJ.bag t.1).card ≤ 3) ∧
      (∀ i : Fin C.length, J_C.adj.Adj i.1 ((i.1 + 1) % C.length)) ∧
      (∀ e ∈ E, e.1 ≠ e.2 → J_C.adj.Adj (C.idxOf e.1) (C.idxOf e.2)) := by
  classical
  intro J_C
  let DJ : TreeDecomp := ⟨D.bags.map fun B => B.map C.idxOf, D.treeEdges⟩
  have hDJk : DJ.k = D.k := by simp [DJ, TreeDecomp.k]
  have hDJ_bag : ∀ t : ℕ, t < D.k → DJ.bag t = (D.bag t).image C.idxOf := by
    intro t ht
    have ht' : t < D.bags.length := ht
    simp only [DJ, TreeDecomp.bag, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ht']
    ext x; simp
  have hidx_inj : ∀ u ∈ C, ∀ v ∈ C, C.idxOf u = C.idxOf v → u = v := by
    intro u hu v hv hEq
    have hlu := List.idxOf_lt_length_iff.mpr hu
    have hlv := List.idxOf_lt_length_iff.mpr hv
    have := congrArg (fun idx => C.getD idx 0) hEq
    rw [List.getD_eq_getElem _ _ hlu, List.getD_eq_getElem _ _ hlv,
      List.getElem_idxOf, List.getElem_idxOf] at this
    exact this
  have hidx_get : ∀ i : Fin C.length, C.idxOf C[i] = i.1 :=
    fun i => List.Nodup.idxOf_getElem hnd i.1 i.2
  have hmem_bag_iff : ∀ (t : Fin D.k) (i : Fin C.length),
      i.1 ∈ DJ.bag t.1 ↔ C[i] ∈ D.bag t.1 := by
    intro t i
    rw [hDJ_bag t.1 t.2, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, hvi⟩
      have hvC : v ∈ C := List.mem_toFinset.mp (hD.1.2.2.2.1 t v hv)
      have : v = C[i] := hidx_inj v hvC C[i] (List.getElem_mem i.2) (hvi.trans (hidx_get i).symm)
      rwa [← this]
    · intro hi; exact ⟨C[i], hi, hidx_get i⟩
  have hDJ_iso : DJ.tree ≃g D.tree :=
    { toEquiv := finCongr hDJk
      map_rel_iff' := by intro a b; simp [TreeDecomp.tree, DJ, Fin.ext_iff, finCongr] }
  have hDJ_td : DJ.IsTreeDecomposition J_C := by
    refine ⟨?_, hD.1.2.1, hDJ_iso.isTree_iff.mpr hD.1.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; rw [hDJk]; exact hD.1.1 e he
    · intro h0; change C.length = 0 at h0; omega
    · intro t x hx
      have ht : t.1 < D.k := hDJk ▸ t.2
      rw [hDJ_bag t.1 ht, Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      have hvC : v ∈ C := List.mem_toFinset.mp (hD.1.2.2.2.1 ⟨t.1, ht⟩ v hv)
      exact List.idxOf_lt_length_iff.mpr hvC
    · intro x hx
      have hxc : C[x]'hx ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem hx)
      obtain ⟨t, ht⟩ := hD.1.2.2.2.2.1 _ hxc
      exact ⟨⟨t.1, hDJk.symm ▸ t.2⟩, (hmem_bag_iff t ⟨x, hx⟩).mpr ht⟩
    · intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, h1, h2⟩ := hD.1.2.2.2.2.2.1 e₀ he₀
      refine ⟨⟨t.1, hDJk.symm ▸ t.2⟩, ?_, ?_⟩
      · rw [hDJ_bag t.1 t.2]; exact Finset.mem_image.mpr ⟨e₀.1, h1, rfl⟩
      · rw [hDJ_bag t.1 t.2]; exact Finset.mem_image.mpr ⟨e₀.2, h2, rfl⟩
    · intro x hx
      have hxc : C[x]'hx ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem hx)
      have hconn := hD.1.2.2.2.2.2.2 (C[x]'hx) hxc
      let f : {t : Fin D.k | C[x]'hx ∈ D.bag t.1} → {t : Fin DJ.k | x ∈ DJ.bag t.1} :=
        fun t => ⟨⟨t.1.1, hDJk.symm ▸ t.1.2⟩, (hmem_bag_iff t.1 ⟨x, hx⟩).mpr t.2⟩
      refine { nonempty := ⟨f hconn.nonempty.some⟩, preconnected := fun a b => ?_ }
      have ha : C[x]'hx ∈ D.bag a.1.1 := (hmem_bag_iff ⟨a.1.1, hDJk ▸ a.1.2⟩ ⟨x, hx⟩).mp a.2
      have hb : C[x]'hx ∈ D.bag b.1.1 := (hmem_bag_iff ⟨b.1.1, hDJk ▸ b.1.2⟩ ⟨x, hx⟩).mp b.2
      obtain ⟨p⟩ := hconn.preconnected ⟨⟨a.1.1, hDJk ▸ a.1.2⟩, ha⟩ ⟨⟨b.1.1, hDJk ▸ b.1.2⟩, hb⟩
      exact ⟨(p.map ⟨f, fun {u v} h => by
        change DJ.tree.Adj (f u).1 (f v).1
        exact ⟨fun heq => h.1 (Fin.ext (by simpa [f] using congrArg Fin.val heq)), h.2⟩⟩).copy
        (Subtype.ext (Fin.ext rfl)) (Subtype.ext (Fin.ext rfl))⟩
  refine ⟨DJ, hDJ_td, fun t => ?_, fun i => ?_, fun e he hne => ?_⟩
  · have ht : t.1 < D.k := hDJk ▸ t.2
    rw [hDJ_bag t.1 ht]
    exact Finset.card_image_le.trans (hbag ⟨t.1, ht⟩)
  · have hne : i.1 ≠ (i.1 + 1) % C.length := by
      have hi := i.2
      by_cases hlast : i.1 + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have hl : i.1 + 1 = C.length := by omega
        rw [hl, Nat.mod_self]; omega
    have hmem_fc : (C[i], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))) ∈ flaggedCycleEdges C :=
      mem_flaggedCycleEdges_iff.mpr ⟨i, rfl⟩
    refine ⟨hne, (i.1, (i.1 + 1) % C.length), ?_, Or.inl ⟨rfl, rfl⟩⟩
    change (i.1, (i.1 + 1) % C.length) ∈
      (E ++ flaggedCycleEdges C).map fun e => (C.idxOf e.1, C.idxOf e.2)
    rw [List.mem_map]
    refine ⟨(C[i], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))),
      List.mem_append_right _ hmem_fc, ?_⟩
    exact Prod.ext (hidx_get i) (hidx_get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Fin.pos i)⟩)
  · obtain ⟨h1, h2⟩ := hE e he
    have hne' : C.idxOf e.1 ≠ C.idxOf e.2 := fun h => hne (hidx_inj e.1 h1 e.2 h2 h)
    refine ⟨hne', (C.idxOf e.1, C.idxOf e.2), ?_, Or.inl ⟨rfl, rfl⟩⟩
    exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩

/-- Trivial one-bag tree decomposition on a singleton `{v}` for a graph with no edges incident to `v`. -/
private lemma singleton_isTreeDecompositionOn (G : Graph) (v : ℕ)
    (hno : ∀ e ∈ G.edges, e.1 ≠ v ∧ e.2 ≠ v) :
    let D : TreeDecomp := ⟨[[v]], []⟩
    D.IsTreeDecompositionOn ({v} ∪ ∅) (TreeDecomp.edgesIn G ({v} ∪ ∅)) ∧
    0 < D.k ∧ ∅ ⊆ D.bag 0 ∧ ∀ t : Fin D.k, (D.bag t.1).card ≤ 1 := by
  intro D
  have hDk : D.k = 1 := rfl
  have htree : D.tree.IsTree := by
    have : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
    have : Subsingleton (Fin D.k) := ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
    exact SimpleGraph.IsTree.of_subsingleton
  refine ⟨⟨⟨fun _ h => by simp [D] at h, by simp [D], htree, ?_, ?_, ?_, ?_⟩, ?_⟩,
    by omega, Finset.empty_subset _, ?_⟩
  · intro t x hx
    have ht0 : t.1 = 0 := by have := t.2; omega
    simpa [D, TreeDecomp.bag, ht0] using hx
  · intro x hx
    exact ⟨⟨0, by omega⟩, by simpa [D, TreeDecomp.bag] using hx⟩
  · intro e he
    rw [TreeDecomp.mem_edgesIn] at he
    have h1 : e.1 = v := by simpa using he.2.1
    exact ((hno e he.1).1 h1).elim
  · intro x hx
    have hne : Nonempty {t : Fin D.k | x ∈ D.bag t.1} :=
      ⟨⟨⟨0, by omega⟩, by simpa [D, TreeDecomp.bag] using hx⟩⟩
    refine { nonempty := hne, preconnected := fun a b => ?_ }
    have ha : a.1.1 = 0 := by have := a.1.2; omega
    have hb : b.1.1 = 0 := by have := b.1.2; omega
    have : a = b := Subtype.ext (Fin.ext (ha.trans hb.symm))
    rw [this]
  · intro h; simp at h
  · intro t
    have ht0 : t.1 = 0 := by have := t.2; omega
    simp [D, TreeDecomp.bag, ht0]

/-! ## Helper: non-crossing chords + `H` yield a tree decomposition of `G_W` with bags `< p` -/

private lemma exists_treeDecomp_lt_rimParam
    {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b) {V_F : Finset ℕ}
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H)
    {E_ch : List (ℕ × ℕ)}
    (hE_ch_in : ∀ e ∈ E_ch, e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2)
    (hnc : NonCrossingOnCycle C E_ch) :
    let G_W : Graph := ⟨J.n, (edgeSubsetGraph J E_H).edges ++ E_ch ++ flaggedCycleEdges C⟩
    ∃ D : TreeDecomp,
      D.IsTreeDecomposition G_W ∧
      ∀ t : Fin D.k, (D.bag t.1).card < rimParam d b := by
  classical
  intro G_W
  obtain ⟨hS, _, _, _, _, hSmall⟩ := hH
  obtain ⟨⟨hC4, hCnd, _, _, _, _⟩, hC_lt, _, hW_lt, hC_sub, hW_offΩ,
    hEH_ends, _, hEH_inc, _, hdepth, _⟩ := hP
  let H_g := edgeSubsetGraph J E_H
  have hp_gt1 : 3 * (2 * d + 1) < rimParam d b := by unfold rimParam; omega
  have hp_gt2 : b < rimParam d b := by unfold rimParam; omega
  have hp_gt_one : 1 < rimParam d b := by unfold rimParam; omega
  have hHg_val : H_g.IsValid := edgeSubsetGraph_isValid hS.1 E_H
  have hGW_val : G_W.IsValid := by
    intro e he
    simp only [G_W, List.mem_append] at he
    rcases he with (he | he) | he
    · exact hHg_val e he
    · obtain ⟨h1, h2, _⟩ := hE_ch_in e he
      exact ⟨hC_lt _ h1, hC_lt _ h2⟩
    · rw [mem_flaggedCycleEdges_iff] at he
      obtain ⟨i, rfl⟩ := he
      exact ⟨hC_lt _ (List.getElem_mem i.2), hC_lt _ (List.getElem_mem _)⟩
  -- Step 1: Outerplanar tree decomposition of `(C, E_ch ∪ C)` with bags `≤ 3`, reindexed to `Fin C.length`.
  obtain ⟨D_out, hD_out, hD_out_card⟩ := outerplanar_treeDecomp_bag_le_three
    C.length C E_ch rfl (by omega) hCnd (fun e he => ⟨(hE_ch_in e he).1, (hE_ch_in e he).2.1⟩) hnc
  obtain ⟨DJ, hDJ, hDJ_card, hJ_cyc, hJ_ch⟩ := reindex_cycle_treeDecomp
    (by omega) hCnd (fun e he => ⟨(hE_ch_in e he).1, (hE_ch_in e he).2.1⟩) hD_out hD_out_card
  let J_C : Graph := ⟨C.length, (E_ch ++ flaggedCycleEdges C).map fun e => (C.idxOf e.1, C.idxOf e.2)⟩
  -- Step 2: Lemma 11.1 on the society `(H_g, C)` of depth `≤ d`.
  have hSH_val : (Society.mk H_g C).IsValid := ⟨hHg_val, hCnd, hC_lt⟩
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨B, hB_len, hB_pd, hB_sites, _, hB_ret_eq, hB_ret_card, hB_priv_uniq, hB_priv_nbr⟩ :=
    lemma_11_1_ordered_bags hSH_val hC_ne hdepth
  dsimp only at hB_len
  -- Step 3: Fibres `φ i = retainedBag C B i ∩ W` on `R = retainedSet C B ∩ W`.
  let R : Finset ℕ := retainedSet C B ∩ W
  let φ : ℕ → Finset ℕ := fun i => if i < C.length then retainedBag C B i ∩ W else ∅
  have hC_sub_R : ∀ c ∈ C, c ∈ R := fun c hc =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr hc),
      hC_sub (List.mem_toFinset.mpr hc)⟩
  have hCi_mem_φ : ∀ i : Fin C.length, C[i] ∈ φ i.1 := fun i => by
    simp only [φ, i.2, ↓reduceIte, Finset.mem_inter]
    refine ⟨?_, hC_sub (List.mem_toFinset.mpr (List.getElem_mem i.2))⟩
    rw [hB_ret_eq i]
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem i.2)),
      hB_sites i⟩
  have hφ_sub : ∀ i < J_C.n, ∀ v ∈ φ i, v ∈ R := by
    intro i hi v hv
    simp only [J_C] at hi
    simp only [φ, hi, ↓reduceIte, Finset.mem_inter] at hv
    rw [hB_ret_eq ⟨i, hi⟩] at hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv.1).1, hv.2⟩
  have hφ_mem_iff : ∀ v ∈ R, ∀ i (hi : i < C.length), v ∈ φ i ↔ v ∈ B.getD i ∅ := by
    intro v hvR i hi
    obtain ⟨hv_ret, hvW⟩ := Finset.mem_inter.mp hvR
    simp only [φ, hi, ↓reduceIte, Finset.mem_inter, hB_ret_eq ⟨i, hi⟩]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨hv_ret, h⟩, hvW⟩⟩
  have hφ_conn : ∀ v ∈ R, J_C.IsConnectedSet {i | i < J_C.n ∧ v ∈ φ i} := by
    intro v hvR
    have hv_lt : v < J.n := hW_lt v (Finset.mem_inter.mp hvR).2
    obtain ⟨i₀, hi₀⟩ := hB_pd.2.2.2.1 v hv_lt
    have hi₀_lt : i₀.1 < C.length := by rw [← hB_len]; exact i₀.2
    have hv_i₀ : v ∈ φ i₀.1 := (hφ_mem_iff v hvR i₀.1 hi₀_lt).mpr (by rwa [List.getD_eq_getElem _ _ i₀.2])
    refine { nonempty := ⟨⟨i₀.1, hi₀_lt, hv_i₀⟩⟩, preconnected := fun a b => ?_ }
    have hstep : ∀ x y : ℕ, x ≤ y → (hx : x < C.length) → (hy : y < C.length) →
        (hvx : v ∈ φ x) → (hvy : v ∈ φ y) →
        (J_C.adj.induce {i | i < J_C.n ∧ v ∈ φ i}).Reachable ⟨x, hx, hvx⟩ ⟨y, hy, hvy⟩ := by
      intro x y hxy
      induction y with
      | zero =>
        intro hx hy hvx hvy
        have hEq : x = 0 := by omega
        subst hEq; exact SimpleGraph.Reachable.refl _
      | succ y ih =>
        intro hx hy hvx hvy
        by_cases hEq : x = y + 1
        · subst hEq; exact SimpleGraph.Reachable.refl _
        · have hxy' : x ≤ y := by omega
          have hy' : y < C.length := by omega
          have hvy' : v ∈ φ y := by
            rw [hφ_mem_iff v hvR y hy']
            rw [List.getD_eq_getElem _ _ (by omega)]
            have hxa : v ∈ B[x]'(by omega) := by
              rw [← List.getD_eq_getElem _ _ (by omega)]; exact (hφ_mem_iff v hvR x hx).mp hvx
            have hya : v ∈ B[y + 1]'(by omega) := by
              rw [← List.getD_eq_getElem _ _ (by omega)]; exact (hφ_mem_iff v hvR (y + 1) hy).mp hvy
            exact hB_pd.2.2.2.2.2 v ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨y + 1, by omega⟩
              (Fin.mk_le_mk.mpr hxy') (Fin.mk_le_mk.mpr (by omega)) hxa hya
          have hadj : (J_C.adj.induce {i | i < J_C.n ∧ v ∈ φ i}).Adj ⟨y, hy', hvy'⟩ ⟨y + 1, hy, hvy⟩ := by
            have := hJ_cyc ⟨y, hy'⟩
            rwa [Nat.mod_eq_of_lt hy] at this
          exact (ih hxy' hx hy' hvx hvy').trans hadj.reachable
    by_cases hab : a.1 ≤ b.1
    · exact hstep a.1 b.1 hab a.2.1 b.2.1 a.2.2 b.2.2
    · exact (hstep b.1 a.1 (by omega) b.2.1 a.2.1 b.2.2 a.2.2).symm
  have hφ_edge : ∀ e ∈ TreeDecomp.edgesIn G_W R, ∃ x < J_C.n, ∃ y < J_C.n,
      e.1 ∈ φ x ∧ e.2 ∈ φ y ∧ (x = y ∨ J_C.adj.Adj x y) := by
    intro e he
    rw [TreeDecomp.mem_edgesIn] at he
    obtain ⟨heG, h1R, h2R⟩ := he
    simp only [G_W, List.mem_append] at heG
    rcases heG with (heH | heCh) | heC
    · obtain ⟨i, h1i, h2i⟩ := hB_pd.2.2.2.2.1 e heH
      have hi : i.1 < C.length := by rw [← hB_len]; exact i.2
      refine ⟨i.1, hi, i.1, hi,
        (hφ_mem_iff e.1 h1R i.1 hi).mpr (by rwa [List.getD_eq_getElem _ _ i.2]),
        (hφ_mem_iff e.2 h2R i.1 hi).mpr (by rwa [List.getD_eq_getElem _ _ i.2]),
        Or.inl rfl⟩
    · obtain ⟨h1C, h2C, hne⟩ := hE_ch_in e heCh
      have hx : C.idxOf e.1 < C.length := List.idxOf_lt_length_iff.mpr h1C
      have hy : C.idxOf e.2 < C.length := List.idxOf_lt_length_iff.mpr h2C
      have hgx : C[C.idxOf e.1]'hx = e.1 := List.getElem_idxOf hx
      have hgy : C[C.idxOf e.2]'hy = e.2 := List.getElem_idxOf hy
      have h1φ : e.1 ∈ φ (C.idxOf e.1) := by
        have := hCi_mem_φ ⟨C.idxOf e.1, hx⟩; rwa [Fin.getElem_fin, hgx] at this
      have h2φ : e.2 ∈ φ (C.idxOf e.2) := by
        have := hCi_mem_φ ⟨C.idxOf e.2, hy⟩; rwa [Fin.getElem_fin, hgy] at this
      exact ⟨C.idxOf e.1, hx, C.idxOf e.2, hy, h1φ, h2φ, Or.inr (hJ_ch e heCh hne)⟩
    · rw [mem_flaggedCycleEdges_iff] at heC
      obtain ⟨i, rfl⟩ := heC
      exact ⟨i.1, i.2, (i.1 + 1) % C.length, Nat.mod_lt _ (Fin.pos i),
        hCi_mem_φ i, hCi_mem_φ ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Fin.pos i)⟩,
        Or.inr (hJ_cyc i)⟩
  -- Step 4: Expand `DJ` by `φ` via `lemma_11_3_on`.
  have hmaxφ : maxFibre J_C φ ≤ 2 * d + 1 := by
    unfold maxFibre
    apply Finset.sup_le
    intro i hi
    have hi' : i < C.length := Finset.mem_range.mp hi
    simp only [φ, hi', ↓reduceIte]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (hB_ret_card ⟨i, hi'⟩)
  obtain ⟨hD₀_td, _, _, hD₀_bags, hD₀_has⟩ := lemma_11_3_on hDJ hφ_sub hφ_conn hφ_edge
  let D₀ := expandFibresOn R DJ φ
  have hD₀_card : ∀ t : Fin D₀.k, (D₀.bag t.1).card < rimParam d b := by
    intro t
    obtain ⟨s, _, hle⟩ := hD₀_bags t
    have h1 := hDJ_card s
    have h2 : (DJ.bag s.1).card * maxFibre J_C φ ≤ 3 * (2 * d + 1) := Nat.mul_le_mul h1 hmaxφ
    exact lt_of_le_of_lt (le_trans hle h2) hp_gt1
  -- Step 5: Build local `PrivateAttachment`s for each `i : Fin C.length` with `P_i = privateBag C B i ∩ W`.
  let P_priv (i : Fin C.length) : Finset ℕ := privateBag C B i.1 ∩ W
  let S_priv (i : Fin C.length) : Finset ℕ := J.openNbr (P_priv i)
  have hP_sub_offΩ : ∀ i : Fin C.length, P_priv i ⊆ Finset.range J.n \ Ω.toFinset := by
    intro i v hv
    obtain ⟨hvP, hvW⟩ := Finset.mem_inter.mp hv
    have hv_notC : v ∉ C := by
      intro hvC
      have hvR : v ∈ retainedSet C B := Finset.mem_union_left _ (List.mem_toFinset.mpr hvC)
      have hvBi : v ∈ B.getD i.1 ∅ := (Finset.mem_sdiff.mp hvP).1
      have hvRet : v ∈ retainedBag C B i.1 := by rw [hB_ret_eq i]; exact Finset.mem_inter.mpr ⟨hvR, hvBi⟩
      exact (Finset.mem_sdiff.mp hvP).2 hvRet
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hW_lt v hvW),
      by simpa using hW_offΩ v hvW hv_notC⟩
  have hP_notC : ∀ (i : Fin C.length) {v : ℕ}, v ∈ P_priv i → v ∉ C := by
    intro i v hv hvC
    obtain ⟨hvP, _⟩ := Finset.mem_inter.mp hv
    have hvR : v ∈ retainedSet C B := Finset.mem_union_left _ (List.mem_toFinset.mpr hvC)
    have hvBi : v ∈ B.getD i.1 ∅ := (Finset.mem_sdiff.mp hvP).1
    exact (Finset.mem_sdiff.mp hvP).2 (by rw [hB_ret_eq i]; exact Finset.mem_inter.mpr ⟨hvR, hvBi⟩)
  have hS_sub_φ : ∀ i : Fin C.length, S_priv i ⊆ φ i.1 := by
    intro i u hu
    obtain ⟨hu_lt, hu_notP, v, hvP, hvu⟩ := Graph.mem_openNbr.mp hu
    have hvW : v ∈ W := (Finset.mem_inter.mp hvP).2
    have hv_notC : v ∉ C := hP_notC i hvP
    obtain ⟨hne, e, he, hJ⟩ := hvu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hjE : j ∈ E_H := hEH_inc ⟨j, hj⟩ (by
      rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl ⟨hvW, hv_notC⟩
      · exact Or.inr ⟨hvW, hv_notC⟩)
    obtain ⟨_, h1W, h2W⟩ := hEH_ends j hjE
    have huW : u ∈ W := by rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h2W; exact h1W
    have hu_not_priv : u ∉ privateBag C B i.1 := fun h => hu_notP (Finset.mem_inter.mpr ⟨h, huW⟩)
    have hvu_H : H_g.adj.Adj v u := edgeSubsetGraph_adj_iff.mpr ⟨hne, ⟨j, hj⟩, hjE, hJ⟩
    have hu_open : u ∈ H_g.openNbr (privateBag C B i.1) :=
      Graph.mem_openNbr.mpr ⟨hu_lt, hu_not_priv, v, (Finset.mem_inter.mp hvP).1, hvu_H⟩
    simp only [φ, i.2, ↓reduceIte]
    exact Finset.mem_inter.mpr ⟨hB_priv_nbr i hu_open, huW⟩
  have hatt_i_ex : ∀ i : Fin C.length,
      ∃ a : PrivateAttachment,
        a.interior = P_priv i ∧
        a.boundary = S_priv i ∧
        a.decomp.IsTreeDecompositionOn (a.interior ∪ a.boundary)
          (TreeDecomp.edgesIn G_W (a.interior ∪ a.boundary)) ∧
        (a.localBag < a.decomp.k ∧ a.boundary ⊆ a.decomp.bag a.localBag) ∧
        (a.baseBag < D₀.k ∧ a.boundary ⊆ D₀.bag a.baseBag) ∧
        (∀ t : Fin a.decomp.k, (a.decomp.bag t.1).card < rimParam d b) := by
    intro i
    have hS_card : (S_priv i).card ≤ 2 * d + 1 :=
      (Finset.card_le_card (hS_sub_φ i)).trans
        ((Finset.card_le_card (by simp only [φ, i.2, ↓reduceIte]; exact Finset.inter_subset_left)).trans
          (hB_ret_card i))
    obtain ⟨D_loc, hD_loc, hD_loc_card⟩ := hSmall (P_priv i) (hP_sub_offΩ i) hS_card
    obtain ⟨t_loc, ht_loc⟩ := clique_subset_bag_on hD_loc Finset.subset_union_right
      (fun u hu v hv hne => ⟨(u, v), List.mem_append_right _ (mem_rimCliqueEdges_iff.mpr ⟨hu, hv, hne⟩),
        Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨sJ, hsJ⟩ := hDJ.2.2.2.2.2.1 i.1 i.2
    obtain ⟨t_base, ht_base⟩ := hD₀_has sJ
    have hS_base : S_priv i ⊆ D₀.bag t_base.1 := by
      rw [← ht_base]
      exact (hS_sub_φ i).trans (Finset.subset_biUnion_of_mem φ hsJ)
    have hD_loc_GW : D_loc.IsTreeDecompositionOn (P_priv i ∪ S_priv i)
        (TreeDecomp.edgesIn G_W (P_priv i ∪ S_priv i)) := by
      refine ⟨⟨hD_loc.1.1, hD_loc.1.2.1, hD_loc.1.2.2.1, hD_loc.1.2.2.2.1, hD_loc.1.2.2.2.2.1,
        ?_, hD_loc.1.2.2.2.2.2.2⟩, hD_loc.2⟩
      intro e he
      rw [TreeDecomp.mem_edgesIn] at he
      obtain ⟨heG, h1, h2⟩ := he
      by_cases h1S : e.1 ∈ S_priv i ∧ e.2 ∈ S_priv i
      · exact ⟨t_loc, ht_loc h1S.1, ht_loc h1S.2⟩
      · -- At least one endpoint is in `P_priv i`, hence not in `C`, so `e ∈ H_g.edges ⊆ J.edges`.
        have heP : e.1 ∈ P_priv i ∨ e.2 ∈ P_priv i := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · exact Or.inl h1'
          · rcases Finset.mem_union.mp h2 with h2' | h2'
            · exact Or.inr h2'
            · exact (h1S ⟨h1', h2'⟩).elim
        have heJ : e ∈ J.edges := by
          simp only [G_W, List.mem_append] at heG
          rcases heG with (heH | heCh) | heC
          · simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at heH
            obtain ⟨j, hj⟩ := heH
            split_ifs at hj
            simp only [Option.some.injEq] at hj; subst hj
            exact List.getElem_mem j.2
          · exfalso; rcases heP with h | h
            · exact hP_notC i h (hE_ch_in e heCh).1
            · exact hP_notC i h (hE_ch_in e heCh).2.1
          · exfalso; rw [mem_flaggedCycleEdges_iff] at heC; obtain ⟨k, rfl⟩ := heC
            rcases heP with h | h
            · exact hP_notC i h (List.getElem_mem k.2)
            · exact hP_notC i h (List.getElem_mem _)
        exact hD_loc.1.2.2.2.2.2.1 e (List.mem_append_left _ (TreeDecomp.mem_edgesIn.mpr ⟨heJ, h1, h2⟩))
    exact ⟨⟨P_priv i, S_priv i, D_loc, t_loc.1, t_base.1⟩, rfl, rfl, hD_loc_GW,
      ⟨t_loc.2, ht_loc⟩, ⟨t_base.2, hS_base⟩, fun t => lt_of_le_of_lt (hD_loc_card t) hp_gt2⟩
  choose attP hattP using hatt_i_ex
  -- Step 6: Trivial singleton attachments for `v ∈ Finset.range J.n \ W` (isolated in `G_W`).
  have hGW_in_W : ∀ e ∈ G_W.edges, e.1 ∈ W ∧ e.2 ∈ W := by
    intro e he
    simp only [G_W, List.mem_append] at he
    rcases he with (heH | heCh) | heC
    · simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at heH
      obtain ⟨j, hj⟩ := heH
      split_ifs at hj with hmem
      simp only [Option.some.injEq] at hj; subst hj
      obtain ⟨_, h1, h2⟩ := hEH_ends j.1 hmem
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, _⟩ := hE_ch_in e heCh
      exact ⟨hC_sub (List.mem_toFinset.mpr h1), hC_sub (List.mem_toFinset.mpr h2)⟩
    · rw [mem_flaggedCycleEdges_iff] at heC; obtain ⟨k, rfl⟩ := heC
      exact ⟨hC_sub (List.mem_toFinset.mpr (List.getElem_mem k.2)),
        hC_sub (List.mem_toFinset.mpr (List.getElem_mem _))⟩
  have hD₀k_pos : 0 < D₀.k := TreeDecomp.k_pos_of_isTree hD₀_td.1.2.2.1
  let offW : List ℕ := (Finset.range J.n \ W).toList
  let attIso (v : ℕ) : PrivateAttachment := ⟨{v}, ∅, ⟨[[v]], []⟩, 0, 0⟩
  let atts : List PrivateAttachment := (List.finRange C.length).map attP ++ offW.map attIso
  -- Step 7: Verify all hypotheses of `attach_private`.
  have hR_sub : ∀ v ∈ R, v < G_W.n := fun v hv => hW_lt v (Finset.mem_inter.mp hv).2
  have h_cover : ∀ v < G_W.n, v ∈ R ∨ ∃ a ∈ atts, v ∈ a.interior := by
    intro v hv
    by_cases hvW : v ∈ W
    · by_cases hvRet : v ∈ retainedSet C B
      · exact Or.inl (Finset.mem_inter.mpr ⟨hvRet, hvW⟩)
      · right
        obtain ⟨i, hi⟩ := hB_pd.2.2.2.1 v hv
        have hi' : i.1 < C.length := by rw [← hB_len]; exact i.2
        have hvBi : v ∈ B.getD i.1 ∅ := by rwa [List.getD_eq_getElem _ _ i.2]
        have hv_notRetBag : v ∉ retainedBag C B i.1 := by
          rw [hB_ret_eq ⟨i.1, hi'⟩]; intro h; exact hvRet (Finset.mem_inter.mp h).1
        refine ⟨attP ⟨i.1, hi'⟩, List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩), ?_⟩
        rw [(hattP ⟨i.1, hi'⟩).1]
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvBi, hv_notRetBag⟩, hvW⟩
    · right
      refine ⟨attIso v, List.mem_append_right _ (List.mem_map.mpr ⟨v, ?_, rfl⟩), Finset.mem_singleton_self v⟩
      exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, hvW⟩)
  have h_int_sub : ∀ a ∈ atts, ∀ v ∈ a.interior, v < G_W.n := by
    intro a ha v hv
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [(hattP i).1] at hv
      exact hW_lt v (Finset.mem_inter.mp hv).2
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
      have hw' : w ∈ Finset.range J.n \ W := Finset.mem_toList.mp hw
      have hvw : v = w := Finset.mem_singleton.mp hv
      subst hvw; exact Finset.mem_range.mp (Finset.mem_sdiff.mp hw').1
  have h_int_disj_base : ∀ a ∈ atts, Disjoint a.interior R := by
    intro a ha
    rw [Finset.disjoint_left]
    intro v hv hvR
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [(hattP i).1] at hv
      obtain ⟨hvP, _⟩ := Finset.mem_inter.mp hv
      have hvBi : v ∈ B.getD i.1 ∅ := (Finset.mem_sdiff.mp hvP).1
      exact (Finset.mem_sdiff.mp hvP).2 (by rw [hB_ret_eq i]; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvR).1, hvBi⟩)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
      have hvw : v = w := Finset.mem_singleton.mp hv; subst hvw
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2 (Finset.mem_inter.mp hvR).2
  have h_int_disj : atts.Pairwise fun a b => Disjoint a.interior b.interior := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.nodup_finRange C.length).imp_of_mem fun {i j} _ _ hij => ?_
      rw [(hattP i).1, (hattP j).1, Finset.disjoint_left]
      intro v hvi hvj
      have h1 := (Finset.mem_inter.mp hvi).1
      have h2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvj).1).1
      have hj' : j.1 < B.length := by rw [hB_len]; exact j.2
      rw [List.getD_eq_getElem _ _ hj'] at h2
      exact hij (Fin.ext (hB_priv_uniq i v h1 ⟨j.1, hj'⟩ h2).symm)
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList _).imp_of_mem fun {u v} _ _ huv => ?_
      simp [attIso, huv]
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      rw [(hattP i).1, Finset.disjoint_left]
      intro v hvi hvw
      have hEq : v = w := Finset.mem_singleton.mp hvw; subst hEq
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2 (Finset.mem_inter.mp hvi).2
  have h_bnd_sub : ∀ a ∈ atts, a.boundary ⊆ R := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [(hattP i).2.1]
      exact (hS_sub_φ i).trans (fun v hv => hφ_sub i.1 i.2 v hv)
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      exact Finset.empty_subset _
  have h_no_cross : ∀ a ∈ atts, ∀ e ∈ G_W.edges,
      (e.1 ∈ a.interior → e.2 ∈ a.interior ∪ a.boundary) ∧
      (e.2 ∈ a.interior → e.1 ∈ a.interior ∪ a.boundary) := by
    intro a ha e he
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [(hattP i).1, (hattP i).2.1]
      have hedge_to_J : ∀ u v, (u, v) = e ∨ (v, u) = e → u ∈ P_priv i → v ∈ P_priv i ∪ S_priv i := by
        intro u v hpair huP
        by_cases hvP : v ∈ P_priv i
        · exact Finset.mem_union_left _ hvP
        · refine Finset.mem_union_right _ (Graph.mem_openNbr.mpr ⟨?_, hvP, u, huP, ?_⟩)
          · have hlt := hGW_val e he
            rcases hpair with h | h <;> rw [← h] at hlt; exact hlt.2; exact hlt.1
          · have huv_ne : u ≠ v := fun h => hvP (h ▸ huP)
            have heJ : e ∈ J.edges := by
              simp only [G_W, List.mem_append] at he
              rcases he with (heH | heCh) | heC
              · simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at heH
                obtain ⟨j, hj⟩ := heH; split_ifs at hj; simp only [Option.some.injEq] at hj; subst hj
                exact List.getElem_mem j.2
              · exfalso; have := hE_ch_in e heCh
                rcases hpair with h | h <;> rw [← h] at this
                · exact hP_notC i huP this.1
                · exact hP_notC i huP this.2.1
              · exfalso; rw [mem_flaggedCycleEdges_iff] at heC; obtain ⟨k, rfl⟩ := heC
                rcases hpair with h | h
                · have : u = C[k] := congrArg Prod.fst h; exact hP_notC i huP (this ▸ List.getElem_mem k.2)
                · have : u = C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos k)) := congrArg Prod.snd h
                  exact hP_notC i huP (this ▸ List.getElem_mem _)
            refine ⟨huv_ne, e, heJ, ?_⟩
            rcases hpair with h | h
            · exact Or.inl (Prod.ext_iff.mp h.symm)
            · exact Or.inr (Prod.ext_iff.mp h.symm)
      exact ⟨fun h1 => hedge_to_J e.1 e.2 (Or.inl rfl) h1,
        fun h2 => hedge_to_J e.2 e.1 (Or.inr rfl) h2⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
      have hw_notW : w ∉ W := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2
      obtain ⟨h1W, h2W⟩ := hGW_in_W e he
      exact ⟨fun h1 => absurd (Finset.mem_singleton.mp h1 ▸ h1W) hw_notW,
        fun h2 => absurd (Finset.mem_singleton.mp h2 ▸ h2W) hw_notW⟩
  have h_local : ∀ a ∈ atts, a.decomp.IsTreeDecompositionOn
      (a.interior ∪ a.boundary) (TreeDecomp.edgesIn G_W (a.interior ∪ a.boundary)) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact (hattP i).2.2.1
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
      have hw_notW : w ∉ W := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2
      exact (singleton_isTreeDecompositionOn G_W w fun e he =>
        ⟨fun h => hw_notW (h ▸ (hGW_in_W e he).1), fun h => hw_notW (h ▸ (hGW_in_W e he).2)⟩).1
  have h_localBag : ∀ a ∈ atts, a.localBag < a.decomp.k ∧ a.boundary ⊆ a.decomp.bag a.localBag := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact (hattP i).2.2.2.1
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨by simp [attIso, TreeDecomp.k], Finset.empty_subset _⟩
  have h_baseBag : ∀ a ∈ atts, a.baseBag < D₀.k ∧ a.boundary ⊆ D₀.bag a.baseBag := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact (hattP i).2.2.2.2.1
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨hD₀k_pos, Finset.empty_subset _⟩
  obtain ⟨hD_td, _, hD_bags, _⟩ := attach_private hGW_val hD₀_td hR_sub h_cover h_int_sub
    h_int_disj_base h_int_disj h_bnd_sub h_no_cross h_local h_localBag h_baseBag
  refine ⟨attachPrivate G_W D₀ atts, hD_td, fun t => ?_⟩
  rcases hD_bags t with hemp | ⟨s, hs⟩ | ⟨a, ha, s, hs⟩
  · rw [hemp]; simp; unfold rimParam; omega
  · rw [hs]; exact hD₀_card s
  · rw [hs]
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact (hattP i).2.2.2.2.2 s
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      have hs0 : s.1 = 0 := by have := s.2; simp [attIso, TreeDecomp.k] at this; omega
      have hcard : ((attIso w).decomp.bag s.1).card ≤ 1 := by simp [attIso, TreeDecomp.bag, hs0]
      omega

/-! ## Part 2 of Lemma 9.2: No `W`-rooted `p × p` grid minor in `F` -/

public section

/-- **Lemma 9.2, no-rooted-grid part** (Section 9): for `p = rimParam d b =
1 + max {3(2d + 1), b}` and any permitted pair `(C, E_C, W, E_H)` in a vertex-induced residual
`F = F_0[V_F]`, no `p × p` grid minor model in `F` is rooted in `W`. -/
theorem lemma_9_2_no_rooted_grid {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b) {V_F : Finset ℕ}
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H)
    {M : MinorModel}
    (hM : M.IsModel (grid (rimParam d b) (rimParam d b)) (residualGraph (rimAugGraph J Ω) V_F))
    (hroot : M.IsRootedIn (grid (rimParam d b) (rimParam d b)) (W : Set ℕ)) : False := by
  classical
  let p := rimParam d b
  let F₀ := rimAugGraph J Ω
  let F := residualGraph F₀ V_F
  let H_g := edgeSubsetGraph J E_H
  let F_ext := exteriorWithHub J Ω V_F C W E_H
  have hH_save := hH
  obtain ⟨hS, _, _, _, _, _⟩ := hH
  have hP_save := hP
  obtain ⟨⟨hC4, hCnd, hC_in, hEC_len, _, hEC_joins⟩, hC_lt, hW_sub, hW_lt, hC_sub, _,
    hEH_ends, hDisj_EH_EC, _, _, _, hExtPlanar⟩ := hP
  have hF₀_val : F₀.IsValid := rimAugGraph_isValid hS
  have hF_ext_val : F_ext.IsValid := exteriorWithHub_isValid hS hC_lt W E_H
  -- Step 1: Partition each grid branch `B_x` into connected stars `S_x(w)` (`w ∈ B_x ∩ W`).
  have hpart_ex : ∀ x : Fin (grid p p).n,
      ∃ root : {u // u ∈ M.branchSet x.1} → {w // w ∈ M.branchSet x.1 ∧ w ∈ W},
        (∀ u (hu : u.1 ∈ W), root u = ⟨u.1, u.2, hu⟩) ∧
        ∀ w : {w // w ∈ M.branchSet x.1 ∧ w ∈ W},
          F.IsConnectedSet {v | ∃ hv : v ∈ M.branchSet x.1, root ⟨v, hv⟩ = w} := fun x =>
    partition_branch_to_W (hM.2.2.2.1 x.1 x.2) (hroot x.1 x.2)
  choose root hroot_W hroot_conn using hpart_ex
  -- For `w ∈ W \ C`, its star is the singleton `{w}` because no edge of `F` leaves `W \ C`.
  have hroot_offC : ∀ (x : Fin (grid p p).n) (u : {u // u ∈ M.branchSet x.1}),
      (root x u).1 ∉ C → u.1 = (root x u).1 := by
    intro x u hw_notC
    let w := root x u
    let Sw : Set ℕ := {v | ∃ hv : v ∈ M.branchSet x.1, root x ⟨v, hv⟩ = w}
    have hconn_w := hroot_conn x w
    have hw_mem : w.1 ∈ Sw := ⟨w.2.1, hroot_W x ⟨w.1, w.2.1⟩ w.2.2⟩
    have hu_mem : u.1 ∈ Sw := ⟨u.2, rfl⟩
    obtain ⟨q⟩ := hconn_w.preconnected ⟨w.1, hw_mem⟩ ⟨u.1, hu_mem⟩
    have hwalk_eq : ∀ {a b : Sw} (walk : (F.adj.induce Sw).Walk a b),
        a.1 = w.1 → b.1 = w.1 := by
      intro a b walk
      induction walk with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        have haW : a.1 ∈ W := ha ▸ w.2.2
        have ha_notC : a.1 ∉ C := ha ▸ hw_notC
        have hbW : b.1 ∈ W := (residual_adj_off_C_mem_W hP_save haW ha_notC hab).1
        have hrb : root x ⟨b.1, b.2.1⟩ = ⟨b.1, b.2.1, hbW⟩ := hroot_W x ⟨b.1, b.2.1⟩ hbW
        have hbw : b.1 = w.1 := congrArg Subtype.val (hrb.symm.trans b.2.2)
        exact ih hbw
    exact hwalk_eq q rfl
  -- Step 2: For each `i : Fin C.length`, define its star `star i : List ℕ` in `F_ext`.
  let starSet (i : Fin C.length) : Set ℕ :=
    if h : ∃ x : Fin (grid p p).n, C[i] ∈ M.branchSet x.1 then
      {v | ∃ hv : v ∈ M.branchSet h.choose.1, (root h.choose ⟨v, hv⟩).1 = C[i]}
    else {C[i]}
  have hstar_of_x : ∀ (i : Fin C.length) (x : Fin (grid p p).n) (hmem : C[i] ∈ M.branchSet x.1),
      starSet i = {v | ∃ hv : v ∈ M.branchSet x.1, (root x ⟨v, hv⟩).1 = C[i]} := by
    intro i x hmem
    have hex : ∃ y : Fin (grid p p).n, C[i] ∈ M.branchSet y.1 := ⟨x, hmem⟩
    simp only [starSet, hex, ↓reduceDIte]
    have hEq : hex.choose = x := by
      by_contra hne
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 hex.choose.1 hex.choose.2 x.1 x.2 (fun h => hne (Fin.ext h)))
        hex.choose_spec hmem
    rw [hEq]
  have hCi_mem_star : ∀ i : Fin C.length, C[i] ∈ starSet i := by
    intro i
    by_cases hex : ∃ x : Fin (grid p p).n, C[i] ∈ M.branchSet x.1
    · obtain ⟨x, hx⟩ := hex
      rw [hstar_of_x i x hx]
      refine ⟨hx, ?_⟩
      rw [hroot_W x ⟨C[i], hx⟩ (hC_sub (List.mem_toFinset.mpr (List.getElem_mem i.2)))]
    · simp only [starSet, hex, ↓reduceDIte, Set.mem_singleton_iff]
  have hstar_sub_Vext : ∀ (i : Fin C.length) {v : ℕ}, v ∈ starSet i →
      v ∈ V_F \ (W \ C.toFinset) ∧ v < F_ext.n ∧ (v ∈ W → v = C[i]) := by
    intro i v hv
    by_cases hex : ∃ x : Fin (grid p p).n, C[i] ∈ M.branchSet x.1
    · obtain ⟨x, hx⟩ := hex
      rw [hstar_of_x i x hx] at hv
      obtain ⟨hvB, hrv⟩ := hv
      have hv_lt_F₀ : v < F₀.n := hM.2.2.1 x.1 x.2 v hvB
      have hv_W_eq : v ∈ W → v = C[i] := fun hvW => by
        have := hroot_W x ⟨v, hvB⟩ hvW
        have := congrArg Subtype.val this
        exact this.symm.trans hrv
      have hv_VF : v ∈ V_F := by
        by_cases hvC : v = C[i]
        · rw [hvC]; exact (hC_in _ (List.getElem_mem i.2)).1
        · -- `v ≠ C[i]` lies in the connected star `S_x(C[i])`, so `v` has an incident `F`-edge, hence `v ∈ V_F`.
          have hcw : C[i] ∈ W := hC_sub (List.mem_toFinset.mpr (List.getElem_mem i.2))
          have hconn := hroot_conn x ⟨C[i], hx, hcw⟩
          obtain ⟨q⟩ := hconn.preconnected
            ⟨v, hvB, Subtype.ext hrv⟩
            ⟨C[i], hx, hroot_W x ⟨C[i], hx⟩ hcw⟩
          have hwalk_VF : ∀ {a b : {u | ∃ hu : u ∈ M.branchSet x.1, root x ⟨u, hu⟩ = ⟨C[i], hx, hcw⟩}}
              (walk : (F.adj.induce _).Walk a b), a.1 ≠ b.1 → a.1 ∈ V_F := by
            intro a b walk
            cases walk with
            | nil => intro h; exact (h rfl).elim
            | cons hab _ => intro _; exact (residualGraph_adj_iff.mp hab).1
          exact hwalk_VF q hvC
      refine ⟨Finset.mem_sdiff.mpr ⟨hv_VF, fun h => ?_⟩, ?_, hv_W_eq⟩
      · obtain ⟨hvW, hv_notC⟩ := Finset.mem_sdiff.mp h
        have hEq := hv_W_eq hvW
        exact hv_notC (List.mem_toFinset.mpr (hEq ▸ List.getElem_mem i.2))
      · change v < J.n + 2; simp only [F₀, rimAugGraph_n] at hv_lt_F₀; omega
    · simp only [starSet, hex, ↓reduceDIte, Set.mem_singleton_iff] at hv
      rw [hv]
      refine ⟨Finset.mem_sdiff.mpr ⟨(hC_in _ (List.getElem_mem i.2)).1,
        fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.getElem_mem i.2))⟩,
        by change C[i] < J.n + 2; have := hC_lt _ (List.getElem_mem i.2); simp only [Fin.getElem_fin]; omega,
        fun _ => rfl⟩
  have hstar_disj : ∀ i j : Fin C.length, i ≠ j → Disjoint (starSet i) (starSet j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    have hCne : C[i] ≠ C[j] := fun h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hCnd).mp h))
    by_cases hi : ∃ x : Fin (grid p p).n, C[i] ∈ M.branchSet x.1
    · obtain ⟨x, hx⟩ := hi
      rw [hstar_of_x i x hx] at hvi
      by_cases hj : ∃ y : Fin (grid p p).n, C[j] ∈ M.branchSet y.1
      · obtain ⟨y, hy⟩ := hj
        rw [hstar_of_x j y hy] at hvj
        have hxy : x = y := by
          by_contra hne
          exact Set.disjoint_left.mp
            (hM.2.2.2.2.1 x.1 x.2 y.1 y.2 (fun h => hne (Fin.ext h))) hvi.1 hvj.1
        subst hxy
        exact hCne (hvi.2.symm.trans hvj.2)
      · simp only [starSet, hj, ↓reduceDIte, Set.mem_singleton_iff] at hvj
        subst hvj
        exact hj ⟨x, hvi.1⟩
    · simp only [starSet, hi, ↓reduceDIte, Set.mem_singleton_iff] at hvi
      subst hvi
      by_cases hj : ∃ y : Fin (grid p p).n, C[j] ∈ M.branchSet y.1
      · obtain ⟨y, hy⟩ := hj
        rw [hstar_of_x j y hy] at hvj
        exact hi ⟨y, hvj.1⟩
      · simp only [starSet, hj, ↓reduceDIte, Set.mem_singleton_iff] at hvj
        exact hCne hvj
  -- Any `F`-edge not in `E_H` with both ends in `V_ext` is an edge of `F_ext`.
  have hF_ext_adj_of_F : ∀ {u v : ℕ},
      u ∈ V_F \ (W \ C.toFinset) → v ∈ V_F \ (W \ C.toFinset) →
      F.adj.Adj u v → ¬ H_g.adj.Adj u v → F_ext.adj.Adj u v := by
    intro u v hu hv hFuv hnotH
    obtain ⟨_, _, hne, e, he, hJ⟩ := residualGraph_adj_iff.mp hFuv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hj_notE : j ∉ E_H := by
      intro hjE
      obtain ⟨hj_lt, _, _⟩ := hEH_ends j hjE
      have heEq : F₀.edge ⟨j, hj⟩ = J.edge ⟨j, hj_lt⟩ := rimAugGraph_edge_orig hj_lt
      exact hnotH (edgeSubsetGraph_adj_iff.mpr ⟨hne, ⟨j, hj_lt⟩, hjE, heEq ▸ hJ⟩)
    refine ⟨hne, F₀.edge ⟨j, hj⟩, List.mem_append_left _ ?_, hJ⟩
    rw [List.mem_filterMap]
    refine ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
    have h12 : (F₀.edge ⟨j, hj⟩).1 ∈ V_F \ (W \ C.toFinset) ∧
        (F₀.edge ⟨j, hj⟩).2 ∈ V_F \ (W \ C.toFinset) := by
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hu, h2 ▸ hv⟩
      · exact ⟨h1 ▸ hv, h2 ▸ hu⟩
    change (if j ∉ E_H ∧ (F₀.edge ⟨j, hj⟩).1 ∈ V_F \ (W \ C.toFinset) ∧
        (F₀.edge ⟨j, hj⟩).2 ∈ V_F \ (W \ C.toFinset) then some (F₀.edge ⟨j, hj⟩) else none) =
      some (F₀.edge ⟨j, hj⟩)
    simp only [hj_notE, h12.1, h12.2, not_false_eq_true, and_self, ↓reduceIte]
  have hstar_conn_Fext : ∀ i : Fin C.length, F_ext.IsConnectedSet (starSet i) := by
    intro i
    by_cases hex : ∃ x : Fin (grid p p).n, C[i] ∈ M.branchSet x.1
    · obtain ⟨x, hx⟩ := hex
      rw [hstar_of_x i x hx]
      have hcw : C[i] ∈ W := hC_sub (List.mem_toFinset.mpr (List.getElem_mem i.2))
      have hconnF := hroot_conn x ⟨C[i], hx, hcw⟩
      have hEqSet : {v | ∃ hv : v ∈ M.branchSet x.1, root x ⟨v, hv⟩ = ⟨C[i], hx, hcw⟩} =
          {v | ∃ hv : v ∈ M.branchSet x.1, (root x ⟨v, hv⟩).1 = C[i]} := by
        ext v; simp [Subtype.ext_iff]
      rw [hEqSet] at hconnF
      refine { nonempty := hconnF.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨q⟩ := hconnF.preconnected a b
      refine ⟨q.map ⟨id, fun {u v} huv => ?_⟩⟩
      have hu_in : u.1 ∈ starSet i := by rw [hstar_of_x i x hx]; exact u.2
      have hv_in : v.1 ∈ starSet i := by rw [hstar_of_x i x hx]; exact v.2
      have hnotH : ¬ H_g.adj.Adj u.1 v.1 := by
        intro hHuv
        obtain ⟨hne, j, hjE, hJ⟩ := edgeSubsetGraph_adj_iff.mp hHuv
        obtain ⟨_, h1W, h2W⟩ := hEH_ends j.1 hjE
        have huW : u.1 ∈ W := by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1W; exact h2 ▸ h2W
        have hvW : v.1 ∈ W := by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2W; exact h1 ▸ h1W
        exact hne (((hstar_sub_Vext i hu_in).2.2 huW).trans ((hstar_sub_Vext i hv_in).2.2 hvW).symm)
      exact hF_ext_adj_of_F (hstar_sub_Vext i hu_in).1 (hstar_sub_Vext i hv_in).1 huv hnotH
    · simp only [starSet, hex, ↓reduceDIte]
      refine { nonempty := ⟨⟨C[i], rfl⟩⟩, preconnected := fun a b => ?_ }
      have : a = b := Subtype.ext (a.2.trans b.2.symm)
      rw [this]
  -- Step 3: Define the chord list `E_ch` on `C` (and its indexed copy `E_ch_idx` on `Fin C.length`).
  let hasExtEdge (i j : Fin C.length) : Prop :=
    i ≠ j ∧ ∃ u ∈ starSet i, ∃ v ∈ starSet j, F_ext.adj.Adj u v
  let E_ch_idx : List (ℕ × ℕ) :=
    (List.finRange C.length).flatMap fun i =>
      (List.finRange C.length).filterMap fun j =>
        if hasExtEdge i j then some (i.1, j.1) else none
  let E_ch : List (ℕ × ℕ) :=
    (List.finRange C.length).flatMap fun i =>
      (List.finRange C.length).filterMap fun j =>
        if hasExtEdge i j then some (C[i], C[j]) else none
  have hmem_E_ch_idx : ∀ {a b : ℕ}, (a, b) ∈ E_ch_idx ↔
      ∃ i j : Fin C.length, i.1 = a ∧ j.1 = b ∧ hasExtEdge i j := by
    intro a b
    simp only [E_ch_idx, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨i, j, hj⟩
      split_ifs at hj with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      exact ⟨i, j, hj.1, hj.2, hc⟩
    · rintro ⟨i, j, rfl, rfl, hc⟩
      exact ⟨i, j, by simp [hc]⟩
  have hmem_E_ch : ∀ {u v : ℕ}, (u, v) ∈ E_ch ↔
      ∃ i j : Fin C.length, C[i] = u ∧ C[j] = v ∧ hasExtEdge i j := by
    intro u v
    simp only [E_ch, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨i, j, hj⟩
      split_ifs at hj with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      exact ⟨i, j, hj.1, hj.2, hc⟩
    · rintro ⟨i, j, rfl, rfl, hc⟩
      exact ⟨i, j, by simp [hc]⟩
  -- Step 4: `wheelWithChords (List.range C.length) C.length E_ch_idx` is a minor of `F_ext`,
  -- hence planar, hence `E_ch` is non-crossing on `C`.
  let W_idx := wheelWithChords (List.range C.length) C.length E_ch_idx
  have hW_idx_n : W_idx.n = C.length + 1 := by
    have hfold : (List.range C.length).foldr max 0 < C.length := by
      have hrec : ∀ n, (List.range n).foldr max 0 ≤ n - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil, Nat.max_zero]
          have hle : ∀ l : List ℕ, ∀ a b, a ≤ b → l.foldr max a ≤ max (l.foldr max 0) b := by
            intro l
            induction l with
            | nil => intro a b hab; simp; omega
            | cons x xs ih' =>
              intro a b hab
              simp only [List.foldr_cons]
              have := ih' a b hab; omega
          have := hle (List.range k) k k le_rfl
          omega
      have := hrec C.length; omega
    change max (C.length + 1) ((List.range C.length).foldr max 0 + 1) = C.length + 1
    omega
  have hW_idx_val : W_idx.IsValid := by
    rintro ⟨a, b⟩ he
    rw [hW_idx_n]
    simp only [W_idx, wheelWithChords, List.mem_append, List.mem_map] at he
    rcases he with (he | he) | ⟨c, hc, hce⟩
    · obtain ⟨i, j, hi, hj, _⟩ := hmem_E_ch_idx.mp he
      exact ⟨by omega, by omega⟩
    · rw [mem_flaggedCycleEdges_iff] at he
      obtain ⟨i, hiEq⟩ := he
      have hi_lt : i.1 < C.length := by simpa using i.2
      have ha : a = i.1 := by
        have := congrArg Prod.fst hiEq
        simpa [Fin.getElem_fin, List.getElem_range] using this
      have hb : b = (i.1 + 1) % C.length := by
        have := congrArg Prod.snd hiEq
        simpa [Fin.getElem_fin, List.getElem_range, List.length_range] using this
      exact ⟨by omega, by have := Nat.mod_lt (i.1 + 1) (show 0 < C.length by omega); omega⟩
    · rw [List.mem_range] at hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hce.symm
      exact ⟨by omega, by omega⟩
  have hW_idx_minor : W_idx.HasMinor F_ext := by
    -- Branch `i < C.length` is `starSet i`; branch `C.length` is `{freshHub J}`.
    let brFin (x : Fin W_idx.n) : Finset ℕ :=
      if h : x.1 < C.length then
        (Finset.range F_ext.n).filter fun v => v ∈ starSet ⟨x.1, h⟩
      else {freshHub J}
    have hbr_mem_lt : ∀ (i : Fin C.length) (v : ℕ),
        v ∈ brFin ⟨i.1, by rw [hW_idx_n]; omega⟩ ↔ v ∈ starSet i := by
      intro i v
      simp only [brFin, i.2, ↓reduceDIte, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun hv => ⟨(hstar_sub_Vext i hv).2.1, hv⟩⟩
    have hbr_mem_hub : ∀ v : ℕ,
        v ∈ brFin ⟨C.length, by rw [hW_idx_n]; omega⟩ ↔ v = freshHub J := by
      intro v; simp [brFin]
    have hsub : ∀ x : Fin W_idx.n, ∀ v ∈ (brFin x).toList, v < F_ext.n := by
      intro x v hv
      rw [Finset.mem_toList] at hv
      by_cases hx : x.1 < C.length
      · exact (hstar_sub_Vext ⟨x.1, hx⟩ ((hbr_mem_lt ⟨x.1, hx⟩ v).mp hv)).2.1
      · have hxW : x.1 < C.length + 1 := hW_idx_n ▸ x.2
        have hxEq : x = ⟨C.length, by rw [hW_idx_n]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hxEq, hbr_mem_hub] at hv; subst hv; change freshHub J < J.n + 2; unfold freshHub; omega
    have hconn : ∀ x : Fin W_idx.n, F_ext.IsConnectedSet {v | v ∈ (brFin x).toList} := by
      intro x
      have hset : {v | v ∈ (brFin x).toList} = (brFin x : Set ℕ) := by ext v; simp
      rw [hset]
      by_cases hx : x.1 < C.length
      · have hEq : (brFin x : Set ℕ) = starSet ⟨x.1, hx⟩ := by
          ext v; exact hbr_mem_lt ⟨x.1, hx⟩ v
        rw [hEq]; exact hstar_conn_Fext ⟨x.1, hx⟩
      · have hxW : x.1 < C.length + 1 := hW_idx_n ▸ x.2
        have hxEq : x = ⟨C.length, by rw [hW_idx_n]; omega⟩ := Fin.ext (by dsimp; omega)
        have hEq : (brFin x : Set ℕ) = {freshHub J} := by
          ext v; rw [hxEq]; exact hbr_mem_hub v
        rw [hEq]
        refine { nonempty := ⟨⟨freshHub J, rfl⟩⟩, preconnected := fun a b => ?_ }
        have : a = b := Subtype.ext (a.2.trans b.2.symm); rw [this]
    have hdisj : ∀ x y : Fin W_idx.n, x ≠ y →
        Disjoint {v | v ∈ (brFin x).toList} {v | v ∈ (brFin y).toList} := by
      intro x y hxy
      rw [Set.disjoint_left]
      intro v hvx hvy
      simp only [Set.mem_ofPred_eq, Finset.mem_toList] at hvx hvy
      by_cases hx : x.1 < C.length
      · have hv1 := (hbr_mem_lt ⟨x.1, hx⟩ v).mp hvx
        by_cases hy : y.1 < C.length
        · have hv2 := (hbr_mem_lt ⟨y.1, hy⟩ v).mp hvy
          exact Set.disjoint_left.mp
            (hstar_disj ⟨x.1, hx⟩ ⟨y.1, hy⟩ (fun h => hxy (Fin.ext (by simpa using congrArg Fin.val h)))) hv1 hv2
        · have hyW : y.1 < C.length + 1 := hW_idx_n ▸ y.2
          have hyEq : y = ⟨C.length, by rw [hW_idx_n]; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hyEq, hbr_mem_hub] at hvy; subst hvy
          have hv_lt_F₀ : freshHub J < F₀.n := by
            let ix : Fin C.length := ⟨x.1, hx⟩
            by_cases hex : ∃ z : Fin (grid p p).n, C[ix] ∈ M.branchSet z.1
            · obtain ⟨z, hz⟩ := hex
              rw [hstar_of_x ix z hz] at hv1
              exact hM.2.2.1 z.1 z.2 _ hv1.1
            · dsimp only [starSet] at hv1
              rw [dite_eq_right (fun h => (hex h).elim), Set.mem_singleton_iff] at hv1
              have hlt := hC_lt _ (List.getElem_mem hx)
              rw [Fin.getElem_fin] at hv1
              rw [hv1]; simp only [F₀, rimAugGraph_n]; omega
          simp only [F₀, rimAugGraph_n, freshHub] at hv_lt_F₀; omega
      · have hxW : x.1 < C.length + 1 := hW_idx_n ▸ x.2
        have hxEq : x = ⟨C.length, by rw [hW_idx_n]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hxEq, hbr_mem_hub] at hvx; subst hvx
        have hyW : y.1 < C.length + 1 := hW_idx_n ▸ y.2
        have hy : y.1 < C.length := by by_contra h; exact hxy (Fin.ext (by omega))
        have hv2 := (hbr_mem_lt ⟨y.1, hy⟩ (freshHub J)).mp hvy
        have hv_lt_F₀ : freshHub J < F₀.n := by
          let iy : Fin C.length := ⟨y.1, hy⟩
          by_cases hex : ∃ z : Fin (grid p p).n, C[iy] ∈ M.branchSet z.1
          · obtain ⟨z, hz⟩ := hex
            rw [hstar_of_x iy z hz] at hv2
            exact hM.2.2.1 z.1 z.2 _ hv2.1
          · dsimp only [starSet] at hv2
            rw [dite_eq_right (fun h => (hex h).elim), Set.mem_singleton_iff] at hv2
            have hlt := hC_lt _ (List.getElem_mem hy)
            rw [Fin.getElem_fin] at hv2
            rw [hv2]; simp only [F₀, rimAugGraph_n]; omega
        simp only [F₀, rimAugGraph_n, freshHub] at hv_lt_F₀; omega
    have hjoin : ∀ j : Fin W_idx.m,
        ∃ h1 : (W_idx.edge j).1 < W_idx.n, ∃ h2 : (W_idx.edge j).2 < W_idx.n,
          ∃ p ∈ (brFin ⟨(W_idx.edge j).1, h1⟩).toList, ∃ q ∈ (brFin ⟨(W_idx.edge j).2, h2⟩).toList,
            F_ext.adj.Adj p q := by
      intro j
      have he := List.getElem_mem j.2
      obtain ⟨h1, h2⟩ := hW_idx_val _ he
      refine ⟨h1, h2, ?_⟩
      change W_idx.edge j ∈ W_idx.edges at he
      simp only [W_idx, wheelWithChords, List.mem_append, List.mem_map] at he
      rcases he with (he | he) | ⟨c, hc, hce⟩
      · have he_pair : ((W_idx.edge j).1, (W_idx.edge j).2) ∈ E_ch_idx := by
          rw [Prod.mk.eta]; exact he
        obtain ⟨i, k, hi, hk, _, u, hu, v, hv, huv⟩ := hmem_E_ch_idx.mp he_pair
        refine ⟨u, Finset.mem_toList.mpr ?_, v, Finset.mem_toList.mpr ?_, huv⟩
        · have hsub : (⟨(W_idx.edge j).1, h1⟩ : Fin W_idx.n) = ⟨i.1, by rw [hW_idx_n]; omega⟩ :=
            Fin.ext hi.symm
          rw [hsub]; exact (hbr_mem_lt i u).mpr hu
        · have hsub : (⟨(W_idx.edge j).2, h2⟩ : Fin W_idx.n) = ⟨k.1, by rw [hW_idx_n]; omega⟩ :=
            Fin.ext hk.symm
          rw [hsub]; exact (hbr_mem_lt k v).mpr hv
      · rw [mem_flaggedCycleEdges_iff] at he
        obtain ⟨i, hiEq⟩ := he
        have hi_lt : i.1 < C.length := by simpa using i.2
        have hmod : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        obtain ⟨hjm, _, hJ⟩ := hEC_joins ⟨i.1, hi_lt⟩
        have hnotEH : E_C.getD i.1 0 ∉ E_H := by
          intro hmem
          have hmemEC : E_C.getD i.1 0 ∈ E_C.toFinset := by
            rw [List.mem_toFinset, List.getD_eq_getElem _ _ (by rw [hEC_len]; exact hi_lt)]
            exact List.getElem_mem (by rw [hEC_len]; exact hi_lt)
          exact Finset.disjoint_left.mp hDisj_EH_EC hmem hmemEC
        have hneC : C[i.1]'hi_lt ≠ C[(i.1 + 1) % C.length]'hmod := fun h => by
          have hinj := (List.Nodup.getElem_inj_iff hCnd).mp h
          by_cases hlast : i.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt hlast] at hinj; omega
          · have hlast_eq : i.1 + 1 = C.length := by omega
            rw [hlast_eq, Nat.mod_self] at hinj; omega
        have hadj_ext : F_ext.adj.Adj (C[i.1]'hi_lt) (C[(i.1 + 1) % C.length]'hmod) := by
          refine ⟨hneC, F₀.edge ⟨E_C.getD i.1 0, hjm⟩, List.mem_append_left _ ?_, hJ⟩
          rw [List.mem_filterMap]
          refine ⟨⟨E_C.getD i.1 0, hjm⟩, List.mem_finRange _, ?_⟩
          have hc1 := (hstar_sub_Vext ⟨i.1, hi_lt⟩ (hCi_mem_star ⟨i.1, hi_lt⟩)).1
          have hc2 := (hstar_sub_Vext ⟨(i.1 + 1) % C.length, hmod⟩ (hCi_mem_star ⟨(i.1 + 1) % C.length, hmod⟩)).1
          have h12 : (F₀.edge ⟨E_C.getD i.1 0, hjm⟩).1 ∈ V_F \ (W \ C.toFinset) ∧
              (F₀.edge ⟨E_C.getD i.1 0, hjm⟩).2 ∈ V_F \ (W \ C.toFinset) := by
            rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨ha ▸ hc1, hb ▸ hc2⟩
            · exact ⟨ha ▸ hc2, hb ▸ hc1⟩
          change (if E_C.getD i.1 0 ∉ E_H ∧
              (F₀.edge ⟨E_C.getD i.1 0, hjm⟩).1 ∈ V_F \ (W \ C.toFinset) ∧
              (F₀.edge ⟨E_C.getD i.1 0, hjm⟩).2 ∈ V_F \ (W \ C.toFinset)
              then some (F₀.edge ⟨E_C.getD i.1 0, hjm⟩) else none) =
            some (F₀.edge ⟨E_C.getD i.1 0, hjm⟩)
          simp only [hnotEH, h12.1, h12.2, not_false_eq_true, and_self, ↓reduceIte]
        have he1 : (W_idx.edge j).1 = i.1 := by
          have := congrArg Prod.fst hiEq
          dsimp only [W_idx, wheelWithChords]
          simpa [Fin.getElem_fin, List.getElem_range] using this
        have he2 : (W_idx.edge j).2 = (i.1 + 1) % C.length := by
          have := congrArg Prod.snd hiEq
          dsimp only [W_idx, wheelWithChords]
          simpa [Fin.getElem_fin, List.getElem_range, List.length_range] using this
        refine ⟨C[i.1]'hi_lt, Finset.mem_toList.mpr ?_, C[(i.1 + 1) % C.length]'hmod, Finset.mem_toList.mpr ?_, hadj_ext⟩
        · have hsub : (⟨(W_idx.edge j).1, h1⟩ : Fin W_idx.n) = ⟨i.1, by rw [hW_idx_n]; omega⟩ := Fin.ext he1
          rw [hsub]; exact (hbr_mem_lt ⟨i.1, hi_lt⟩ _).mpr (hCi_mem_star ⟨i.1, hi_lt⟩)
        · have hsub : (⟨(W_idx.edge j).2, h2⟩ : Fin W_idx.n) = ⟨(i.1 + 1) % C.length, by rw [hW_idx_n]; omega⟩ := Fin.ext he2
          rw [hsub]
          exact (hbr_mem_lt ⟨(i.1 + 1) % C.length, hmod⟩ _).mpr
            (hCi_mem_star ⟨(i.1 + 1) % C.length, hmod⟩)
      · rw [List.mem_range] at hc
        have he1 : (W_idx.edge j).1 = C.length := congrArg Prod.fst hce.symm
        have he2 : (W_idx.edge j).2 = c := congrArg Prod.snd hce.symm
        have hne : freshHub J ≠ C[c]'hc := by
          have := hC_lt _ (List.getElem_mem hc); unfold freshHub; omega
        have hadj_spoke : F_ext.adj.Adj (freshHub J) (C[c]'hc) :=
          ⟨hne, (freshHub J, C[c]'hc),
            List.mem_append_right _ (List.mem_map.mpr ⟨C[c]'hc, List.getElem_mem hc, rfl⟩),
            Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨freshHub J, Finset.mem_toList.mpr ?_, C[c]'hc, Finset.mem_toList.mpr ?_, hadj_spoke⟩
        · have hsub : (⟨(W_idx.edge j).1, h1⟩ : Fin W_idx.n) = ⟨C.length, by rw [hW_idx_n]; omega⟩ := Fin.ext he1
          rw [hsub, hbr_mem_hub]
        · have hsub : (⟨(W_idx.edge j).2, h2⟩ : Fin W_idx.n) = ⟨c, by rw [hW_idx_n]; omega⟩ := Fin.ext he2
          rw [hsub]; exact (hbr_mem_lt ⟨c, hc⟩ _).mpr (hCi_mem_star ⟨c, hc⟩)
    obtain ⟨MW, hMW, _⟩ := exists_minorModel_of_branches hW_idx_val (fun x => (brFin x).toList) hsub hconn hdisj hjoin
    exact ⟨MW, hMW⟩
  have hW_idx_planar : W_idx.EmbedsIn 2 True :=
    embedsIn_sphere_of_hasMinor hW_idx_val hF_ext_val hW_idx_minor hExtPlanar
  have hnc_idx : NonCrossingOnCycle (List.range C.length) E_ch_idx :=
    nonCrossing_of_wheel_embedsIn_sphere (by simpa using hC4) List.nodup_range
      (by simp) (fun e he => by
        obtain ⟨i, j, h1, h2, _⟩ := hmem_E_ch_idx.mp (by simpa using he)
        exact ⟨List.mem_range.mpr (h1 ▸ i.2), List.mem_range.mpr (h2 ▸ j.2)⟩)
      hW_idx_planar
  have hnc : NonCrossingOnCycle C E_ch := by
    intro i₁ j₁ i₂ j₂ h1 h2 h3 ⟨e₁, he₁, hJ₁⟩ ⟨e₂, he₂, hJ₂⟩
    have hconv : ∀ {e : ℕ × ℕ} {a b : Fin C.length}, e ∈ E_ch → Joins e C[a] C[b] →
        ∃ e' ∈ E_ch_idx, Joins e' a.1 b.1 := by
      intro e a b he hJ
      obtain ⟨i, k, hi, hk, hhe⟩ := hmem_E_ch.mp (by simpa using he)
      refine ⟨(i.1, k.1), hmem_E_ch_idx.mpr ⟨i, k, rfl, rfl, hhe⟩, ?_⟩
      rcases hJ with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hCnd).mp (hi.trans hA),
          (List.Nodup.getElem_inj_iff hCnd).mp (hk.trans hB)⟩
      · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hCnd).mp (hi.trans hA),
          (List.Nodup.getElem_inj_iff hCnd).mp (hk.trans hB)⟩
    obtain ⟨e₁', he₁', hJ₁'⟩ := hconv he₁ hJ₁
    obtain ⟨e₂', he₂', hJ₂'⟩ := hconv he₂ hJ₂
    exact hnc_idx ⟨i₁.1, by simp⟩ ⟨j₁.1, by simp⟩
      ⟨i₂.1, by simp⟩ ⟨j₂.1, by simp⟩
      h1 h2 h3
      ⟨e₁', he₁', by simpa [List.getElem_range] using hJ₁'⟩
      ⟨e₂', he₂', by simpa [List.getElem_range] using hJ₂'⟩
  -- Step 5: Construct a `p × p` grid minor of `G_W = ⟨J.n, H_g.edges ++ E_ch ++ flaggedCycleEdges C⟩`.
  let G_W : Graph := ⟨J.n, H_g.edges ++ E_ch ++ flaggedCycleEdges C⟩
  have hGW_adj_of_F : ∀ (x y : Fin (grid p p).n) (u : {u // u ∈ M.branchSet x.1})
      (v : {v // v ∈ M.branchSet y.1}),
      F.adj.Adj u.1 v.1 → (root x u).1 ≠ (root y v).1 →
      G_W.adj.Adj (root x u).1 (root y v).1 := by
    intro x y u v huv hne_w
    let w₁ := root x u
    let w₂ := root y v
    by_cases hH_edge : H_g.adj.Adj w₁.1 w₂.1
    · obtain ⟨hne, e, he, hJ⟩ := hH_edge
      exact ⟨hne, e, List.mem_append_left _ (List.mem_append_left _ he), hJ⟩
    · -- Otherwise neither `w₁` nor `w₂` lies in `W \ C`, so both lie in `C` and `(w₁, w₂) ∈ E_ch`.
      have hw1C : w₁.1 ∈ C := by
        by_contra hnotC
        have huEq : u.1 = w₁.1 := hroot_offC x u hnotC
        obtain ⟨hvW, hHuv⟩ := residual_adj_off_C_mem_W hP_save (huEq ▸ w₁.2.2) (huEq ▸ hnotC) huv
        have hvEq : v.1 = w₂.1 := (congrArg Subtype.val (hroot_W y v hvW)).symm
        exact hH_edge (huEq ▸ hvEq ▸ hHuv)
      have hw2C : w₂.1 ∈ C := by
        by_contra hnotC
        have hvEq : v.1 = w₂.1 := hroot_offC y v hnotC
        obtain ⟨huW, hHvu⟩ := residual_adj_off_C_mem_W hP_save (hvEq ▸ w₂.2.2) (hvEq ▸ hnotC) huv.symm
        have huEq : u.1 = w₁.1 := (congrArg Subtype.val (hroot_W x u huW)).symm
        exact hH_edge (huEq ▸ hvEq ▸ hHvu.symm)
      obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hw1C
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hw2C
      have hij : (⟨i, hi⟩ : Fin C.length) ≠ ⟨j, hj⟩ := fun h =>
        hne_w (hiEq.symm.trans ((congrArg (fun k : Fin C.length => C[k]) h).trans hjEq))
      have hu_star : u.1 ∈ starSet ⟨i, hi⟩ := by
        rw [hstar_of_x ⟨i, hi⟩ x (hiEq.symm ▸ w₁.2.1)]
        exact ⟨u.2, hiEq.symm⟩
      have hv_star : v.1 ∈ starSet ⟨j, hj⟩ := by
        rw [hstar_of_x ⟨j, hj⟩ y (hjEq.symm ▸ w₂.2.1)]
        exact ⟨v.2, hjEq.symm⟩
      have hnotH_uv : ¬ H_g.adj.Adj u.1 v.1 := by
        intro hHuv
        have hHuv_save := hHuv
        obtain ⟨_, e, he, hJ⟩ := hHuv
        simp only [H_g, edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
        obtain ⟨k, hk⟩ := he; split_ifs at hk with hkE; simp only [Option.some.injEq] at hk; subst hk
        obtain ⟨_, h1W, h2W⟩ := hEH_ends k.1 hkE
        have huW : u.1 ∈ W := by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1W; exact h2 ▸ h2W
        have hvW : v.1 ∈ W := by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2W; exact h1 ▸ h1W
        have huEq : u.1 = w₁.1 := (congrArg Subtype.val (hroot_W x u huW)).symm
        have hvEq : v.1 = w₂.1 := (congrArg Subtype.val (hroot_W y v hvW)).symm
        exact hH_edge (huEq ▸ hvEq ▸ hHuv_save)
      have huv_ext : F_ext.adj.Adj u.1 v.1 :=
        hF_ext_adj_of_F (hstar_sub_Vext ⟨i, hi⟩ hu_star).1 (hstar_sub_Vext ⟨j, hj⟩ hv_star).1 huv hnotH_uv
      have hch_mem : (w₁.1, w₂.1) ∈ E_ch :=
        hmem_E_ch.mpr ⟨⟨i, hi⟩, ⟨j, hj⟩, hiEq, hjEq, hij, u.1, hu_star, v.1, hv_star, huv_ext⟩
      exact ⟨hne_w, (w₁.1, w₂.1), List.mem_append_left _ (List.mem_append_right _ hch_mem), Or.inl ⟨rfl, rfl⟩⟩
  have hgrid_GW : (grid p p).HasMinor G_W := by
    let brW (x : Fin (grid p p).n) : Finset ℕ := (M.branch.getD x.1 []).toFinset ∩ W
    have hbrW_mem : ∀ (x : Fin (grid p p).n) (v : ℕ), v ∈ brW x ↔ v ∈ M.branchSet x.1 ∧ v ∈ W := by
      intro x v; simp [brW, MinorModel.branchSet]
    have hsubW : ∀ x : Fin (grid p p).n, ∀ v ∈ (brW x).toList, v < G_W.n := fun x v hv =>
      hW_lt v ((hbrW_mem x v).mp (Finset.mem_toList.mp hv)).2
    have hconnW : ∀ x : Fin (grid p p).n, G_W.IsConnectedSet {v | v ∈ (brW x).toList} := by
      intro x
      have hset : {v | v ∈ (brW x).toList} = (brW x : Set ℕ) := by ext v; simp
      rw [hset]
      obtain ⟨w₀, hw₀M, hw₀W⟩ := hroot x.1 x.2
      refine { nonempty := ⟨⟨w₀, (hbrW_mem x w₀).mpr ⟨hw₀M, hw₀W⟩⟩⟩, preconnected := fun a b => ?_ }
      have ha := (hbrW_mem x a.1).mp a.2
      have hb := (hbrW_mem x b.1).mp b.2
      obtain ⟨q⟩ := (hM.2.2.2.1 x.1 x.2).preconnected ⟨a.1, ha.1⟩ ⟨b.1, hb.1⟩
      have hmap_walk : ∀ {s t : {u // u ∈ M.branchSet x.1}} (walk : (F.adj.induce (M.branchSet x.1)).Walk s t),
          (G_W.adj.induce (brW x : Set ℕ)).Reachable
            ⟨(root x s).1, (hbrW_mem x _).mpr (root x s).2⟩
            ⟨(root x t).1, (hbrW_mem x _).mpr (root x t).2⟩ := by
        intro s t walk
        induction walk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons s t r hst _ ih =>
          by_cases hEq : (root x s).1 = (root x t).1
          · have hsub : (⟨(root x s).1, (hbrW_mem x _).mpr (root x s).2⟩ : (brW x : Set ℕ)) =
                ⟨(root x t).1, (hbrW_mem x _).mpr (root x t).2⟩ := Subtype.ext hEq
            rw [hsub]; exact ih
          · have hadj : (G_W.adj.induce (brW x : Set ℕ)).Adj
                ⟨(root x s).1, (hbrW_mem x _).mpr (root x s).2⟩
                ⟨(root x t).1, (hbrW_mem x _).mpr (root x t).2⟩ :=
              hGW_adj_of_F x x s t hst hEq
            exact hadj.reachable.trans ih
      have hres := hmap_walk q
      have ha_eq : (⟨(root x ⟨a.1, ha.1⟩).1, (hbrW_mem x _).mpr (root x ⟨a.1, ha.1⟩).2⟩ : (brW x : Set ℕ)) = a :=
        Subtype.ext (by show (root x ⟨a.1, ha.1⟩).1 = a.1; rw [hroot_W x ⟨a.1, ha.1⟩ ha.2])
      have hb_eq : (⟨(root x ⟨b.1, hb.1⟩).1, (hbrW_mem x _).mpr (root x ⟨b.1, hb.1⟩).2⟩ : (brW x : Set ℕ)) = b :=
        Subtype.ext (by show (root x ⟨b.1, hb.1⟩).1 = b.1; rw [hroot_W x ⟨b.1, hb.1⟩ hb.2])
      rwa [ha_eq, hb_eq] at hres
    have hdisjW : ∀ x y : Fin (grid p p).n, x ≠ y →
        Disjoint {v | v ∈ (brW x).toList} {v | v ∈ (brW y).toList} := by
      intro x y hxy
      rw [Set.disjoint_left]
      intro v hvx hvy
      simp only [Set.mem_ofPred_eq, Finset.mem_toList] at hvx hvy
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 x.1 x.2 y.1 y.2 (fun h => hxy (Fin.ext h)))
        ((hbrW_mem x v).mp hvx).1 ((hbrW_mem y v).mp hvy).1
    have hjoinW : ∀ j : Fin (grid p p).m,
        ∃ h1 : ((grid p p).edge j).1 < (grid p p).n,
        ∃ h2 : ((grid p p).edge j).2 < (grid p p).n,
          ∃ u ∈ (brW ⟨((grid p p).edge j).1, h1⟩).toList, ∃ v ∈ (brW ⟨((grid p p).edge j).2, h2⟩).toList,
            G_W.adj.Adj u v := by
      intro j
      obtain ⟨h1, h2⟩ := grid_isValid p p _ (List.getElem_mem j.2)
      obtain ⟨hgm, a, ha, b, hb, hJ⟩ := hM.2.2.2.2.2 j
      have hx_ne : ((grid p p).edge j).1 ≠ ((grid p p).edge j).2 :=
        (grid_isSimple p p).2.1 _ (List.getElem_mem j.2)
      have hab_ne : a ≠ b := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 _ h1 _ h2 hx_ne) ha (h ▸ hb)
      have hab_F : F.adj.Adj a b := ⟨hab_ne, F.edge ⟨M.edge.getD j.1 0, hgm⟩, List.getElem_mem hgm, hJ⟩
      let x : Fin (grid p p).n := ⟨((grid p p).edge j).1, h1⟩
      let y : Fin (grid p p).n := ⟨((grid p p).edge j).2, h2⟩
      have hne_w : (root x ⟨a, ha⟩).1 ≠ (root y ⟨b, hb⟩).1 := fun h =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 x.1 x.2 y.1 y.2 hx_ne)
          (root x ⟨a, ha⟩).2.1 (h ▸ (root y ⟨b, hb⟩).2.1)
      exact ⟨h1, h2, (root x ⟨a, ha⟩).1, Finset.mem_toList.mpr ((hbrW_mem x _).mpr (root x ⟨a, ha⟩).2),
        (root y ⟨b, hb⟩).1, Finset.mem_toList.mpr ((hbrW_mem y _).mpr (root y ⟨b, hb⟩).2),
        hGW_adj_of_F x y ⟨a, ha⟩ ⟨b, hb⟩ hab_F hne_w⟩
    obtain ⟨MGW, hMGW, _⟩ := exists_minorModel_of_branches (grid_isValid p p) (fun x => (brW x).toList) hsubW hconnW hdisjW hjoinW
    exact ⟨MGW, hMGW⟩
  -- Step 6: Tree decomposition of `G_W` with all bags `< p` contradicts Claim 9.A
  -- (`grid_minor_bag_card_ge`).
  have hE_ch_in : ∀ e ∈ E_ch, e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, j, hi, hj, hij, _⟩ := hmem_E_ch.mp (by simpa using he)
    exact ⟨hi ▸ List.getElem_mem i.2, hj ▸ List.getElem_mem j.2,
      fun h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hCnd).mp (hi.trans (h.trans hj.symm))))⟩
  obtain ⟨D, hD, hD_lt⟩ := exists_treeDecomp_lt_rimParam hH_save hP_save hE_ch_in hnc
  obtain ⟨t, ht⟩ := grid_minor_bag_card_ge hD hgrid_GW
  exact absurd ht (not_le.mpr (hD_lt t))

end

end MinorDecomp
