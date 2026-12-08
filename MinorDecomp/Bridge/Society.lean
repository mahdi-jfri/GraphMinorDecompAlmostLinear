module

public import MinorDecomp.Bridge.RS9
public import MinorDecomp.Wram.SimpleShadow
public import GraphMinor.GM09.Defs
import MinorDecomp.Crooked.CyclicOrder
import MinorDecomp.Crooked.Bijection
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Results
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorial bridge between our societies and `GraphMinor.GM09`

This file builds the combinatorial parts (a) and (b) of the bridge from our society definitions
(`MinorDecomp/Statement/Society.lean`, `MinorDecomp/Bridge/RS9.lean`) to the `GraphMinor.GM09`
formalization of Robertson and Seymour, *Graph Minors. IX. Disjoint crossed paths*, J. Combin.
Theory Ser. B **49** (1990), (6.1):

* **Part (a) — Graphs, cyclic orders, societies, simple shadow, and connectivity:**
  - `Graph.toGMGraph`: turns a valid `MinorDecomp.Graph` into Mathlib's multigraph `Graph ℕ ℕ`
    on vertex set `{v | v < G.n}` and edge set `{j | j < G.m}`.
  - `sitesToCyclicPerm`: turns a duplicate-free list `Ω : List ℕ` into a
    `GraphMinor.GM09.CyclicPerm ℕ`, with exact equivalences for intervals (`CyclicBetween`),
    crossings, consecutiveness (`ConsecutiveIn`), and disjoint segments vs. fences (`IsFence`).
  - `Society.toGMSociety`: turns a valid `Society` into a `GraphMinor.GM09.Society ℕ ℕ`.
  - `Society.FourNeighbour.isKConnected_four` (and `.isKConnected_three`,
    `.isInternallyKConnected_four`): the four-neighbour condition of Lemma 8.1 implies
    `IsKConnected 4`, hence both `IsKConnected 3` and `IsInternallyKConnected 4` in `GM09`.

* **Part (b) — Paths, transactions, crookedness, and `GM09.theorem_6_1`:**
  - Bidirectional translation between our `Path.IsPathIn` and `GM09.IsGraphPathWithEnds`, and
    between `Transaction.IsImproperTransaction` (and `Transaction.IsTransaction`) and
    `GM09.Society.IsTransaction`, preserving cardinality, endpoints, properness, and crookedness
    (`Transaction.IsCrooked ↔ GM09.Society.IsCrookedTransaction`).
  - `hasSophisticationLE_of_fourNeighbour_no_improper_crooked`: invokes `GraphMinor.GM09.theorem_6_1`
    directly for any valid society with `FourNeighbour`, `u ≥ 4`, and no improper crooked
    transaction of order `u`.
-/

namespace MinorDecomp

open Set

/-! ## Part (a.1): Graphs (`MinorDecomp.Graph` → Mathlib `Graph ℕ ℕ`) -/

section GraphBridge

/-- Convert a valid `MinorDecomp.Graph` to Mathlib's multigraph `Graph ℕ ℕ` on vertices
`{v | v < G.n}` and edge indices `{j | j < G.m}`. -/
@[expose] public def Graph.toGMGraph (G : Graph) (hG : G.IsValid) : _root_.Graph ℕ ℕ where
  vertexSet := {v | v < G.n}
  edgeSet := {j | j < G.m}
  IsLink j u v := ∃ h : j < G.m, Joins (G.edge ⟨j, h⟩) u v
  isLink_symm _ _ := ⟨fun _ _ ⟨h, hj⟩ => ⟨h, hj.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink {j u v x y} h1 h2 := by
    rcases h1 with ⟨hj, h1⟩
    rcases h2 with ⟨_, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr h3
    · exact Or.inr h4
    · exact Or.inl h4
  edge_mem_iff_exists_isLink j := by
    constructor
    · intro hj
      exact ⟨(G.edge ⟨j, hj⟩).1, (G.edge ⟨j, hj⟩).2, hj, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨_, _, hj, _⟩
      exact hj
  left_mem_of_isLink j u v := by
    rintro ⟨hj, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact (hG (G.edge ⟨j, hj⟩) (List.getElem_mem hj)).1
    · exact (hG (G.edge ⟨j, hj⟩) (List.getElem_mem hj)).2

public theorem Graph.toGMGraph_isLink_iff (G : Graph) (hG : G.IsValid) (j u v : ℕ) :
    (G.toGMGraph hG).IsLink j u v ↔ ∃ h : j < G.m, Joins (G.edge ⟨j, h⟩) u v := Iff.rfl

public theorem Graph.toGMGraph_adj_of_adj {G : Graph} (hG : G.IsValid) {u v : ℕ}
    (h : G.adj.Adj u v) : ∃ j, (G.toGMGraph hG).IsLink j u v := by
  rcases h with ⟨_, e, he, hj⟩
  obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem he
  exact ⟨j, hjlt, hj⟩

public theorem Graph.adj_of_toGMGraph_isLink {G : Graph} (hG : G.IsValid) {j u v : ℕ}
    (h : (G.toGMGraph hG).IsLink j u v) (hne : u ≠ v) : G.adj.Adj u v := by
  rcases h with ⟨hj, hjoin⟩
  exact ⟨hne, G.edge ⟨j, hj⟩, List.getElem_mem hj, hjoin⟩

end GraphBridge

/-! ## Part (a.2): Cyclic orders (`List ℕ` → `GraphMinor.GM09.CyclicPerm ℕ`) -/

section CyclicOrderBridge

/-- Successor in the cyclic order `Ω : List ℕ` (identity outside `Ω`). -/
@[expose] public def sitesNext (Ω : List ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ Ω then
    Ω[(Ω.idxOf x + 1) % Ω.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else x

private theorem sitesNext_getElem {Ω : List ℕ} (hΩ : Ω.Nodup) {i : ℕ} (hi : i < Ω.length) :
    sitesNext Ω (Ω[i]'hi) = Ω[(i + 1) % Ω.length]'(Nat.mod_lt _ (by wr_omega)) := by
  have hmem : Ω[i]'hi ∈ Ω := List.getElem_mem hi
  simp only [sitesNext, hmem, ↓reduceDIte, List.Nodup.idxOf_getElem hΩ i hi]

private theorem sitesNext_iterate_getElem {Ω : List ℕ} (hΩ : Ω.Nodup) (k : ℕ) {i : ℕ}
    (hi : i < Ω.length) :
    (sitesNext Ω)^[k] (Ω[i]'hi) = Ω[(i + k) % Ω.length]'(Nat.mod_lt _ (by wr_omega)) := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply, sitesNext_getElem hΩ hi, ih (Nat.mod_lt _ (by wr_omega))]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

private theorem sitesNext_iterate_mem {Ω : List ℕ} (hΩ : Ω.Nodup) (k : ℕ) {x : ℕ} (hx : x ∈ Ω) :
    (sitesNext Ω)^[k] x =
      Ω[(Ω.idxOf x + k) % Ω.length]'(Nat.mod_lt _ (List.length_pos_of_mem hx)) := by
  have hi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
  conv_lhs => rw [← List.getElem_idxOf hi]
  exact sitesNext_iterate_getElem hΩ k hi

private theorem eq_of_idxOf_eq {Ω : List ℕ} {x y : ℕ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (h : Ω.idxOf x = Ω.idxOf y) : x = y := by
  have hxi := List.idxOf_lt_length_iff.mpr hx
  have hyi := List.idxOf_lt_length_iff.mpr hy
  rw [← List.getElem_idxOf hxi, ← List.getElem_idxOf hyi]
  congr 1

private theorem mod_sub_pos_of_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    0 < (b + n - a) % n := by
  by_cases hle : a ≤ b
  · have h1 : b + n - a = (b - a) + n := by wr_omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    wr_omega
  · rw [Nat.mod_eq_of_lt (by wr_omega)]
    wr_omega

/-- Convert a duplicate-free list `Ω` of society vertices to a `GraphMinor.GM09.CyclicPerm ℕ`. -/
@[expose] public def sitesToCyclicPerm (Ω : List ℕ) (hΩ : Ω.Nodup) :
    GraphMinor.GM09.CyclicPerm ℕ where
  bar := {v | v ∈ Ω}
  toFun := sitesNext Ω
  finite_bar := Ω.finite_toSet
  bijOn := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change x ∈ Ω at hx
      simp only [sitesNext, hx, ↓reduceDIte]
      exact List.getElem_mem _
    · intro x hx y hy hxy
      change x ∈ Ω at hx
      change y ∈ Ω at hy
      have hxi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
      have hyi : Ω.idxOf y < Ω.length := List.idxOf_lt_length_iff.mpr hy
      simp only [sitesNext, hx, hy, ↓reduceDIte] at hxy
      have hidx := (List.Nodup.getElem_inj_iff hΩ).mp hxy
      have hpos : 0 < Ω.length := by wr_omega
      have heq : Ω.idxOf x = Ω.idxOf y := by
        by_cases hxlast : Ω.idxOf x + 1 = Ω.length <;>
        by_cases hylast : Ω.idxOf y + 1 = Ω.length
        · wr_omega
        · rw [hxlast, Nat.mod_self, Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
        · rw [hylast, Nat.mod_self, Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
        · rw [Nat.mod_eq_of_lt (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
      exact eq_of_idxOf_eq hx hy heq
    · intro y hy
      change y ∈ Ω at hy
      have hyi : Ω.idxOf y < Ω.length := List.idxOf_lt_length_iff.mpr hy
      have hpos : 0 < Ω.length := by wr_omega
      let j := (Ω.idxOf y + Ω.length - 1) % Ω.length
      have hj : j < Ω.length := Nat.mod_lt _ hpos
      refine ⟨Ω[j]'hj, List.getElem_mem hj, ?_⟩
      rw [sitesNext_getElem hΩ hj]
      have hmod : (j + 1) % Ω.length = Ω.idxOf y := by
        dsimp only [j]
        rw [Nat.mod_add_mod]
        have h1 : Ω.idxOf y + Ω.length - 1 + 1 = Ω.idxOf y + Ω.length := by wr_omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hyi]
      simp only [hmod, List.getElem_idxOf]
  single_orbit := by
    intro x hx y hy
    change x ∈ Ω at hx
    change y ∈ Ω at hy
    have hxi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
    have hyi : Ω.idxOf y < Ω.length := List.idxOf_lt_length_iff.mpr hy
    refine ⟨(Ω.idxOf y + Ω.length - Ω.idxOf x) % Ω.length, ?_⟩
    rw [sitesNext_iterate_mem hΩ _ hx]
    have hmod : (Ω.idxOf x + (Ω.idxOf y + Ω.length - Ω.idxOf x) % Ω.length) % Ω.length =
        Ω.idxOf y := by
      rw [Nat.add_mod_mod]
      have h1 : Ω.idxOf x + (Ω.idxOf y + Ω.length - Ω.idxOf x) = Ω.idxOf y + Ω.length := by wr_omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hyi]
    simp only [hmod, List.getElem_idxOf]

@[simp] public theorem sitesToCyclicPerm_bar (Ω : List ℕ) (hΩ : Ω.Nodup) :
    (sitesToCyclicPerm Ω hΩ).bar = {v | v ∈ Ω} := rfl

public theorem sitesToCyclicPerm_iterate (Ω : List ℕ) (hΩ : Ω.Nodup) (k : ℕ) {x : ℕ}
    (hx : x ∈ Ω) :
    ((sitesToCyclicPerm Ω hΩ).toFun^[k]) x =
      Ω[(Ω.idxOf x + k) % Ω.length]'(Nat.mod_lt _ (List.length_pos_of_mem hx)) :=
  sitesNext_iterate_mem hΩ k hx

/-- For distinct `x, y ∈ X ⊆ Ω`, `y` is the first hit in `X` after `x` in `sitesToCyclicPerm Ω hΩ`
iff no `z ∈ X` lies strictly between `x` and `y` in `CyclicBetween`. -/
public theorem sitesToCyclicPerm_firstHitIn_iff {Ω : List ℕ} (hΩ : Ω.Nodup) {X : Set ℕ}
    (hX : X ⊆ {v | v ∈ Ω}) {x y : ℕ} (hx : x ∈ Ω) (hy : y ∈ X) (hxy : x ≠ y) :
    (sitesToCyclicPerm Ω hΩ).FirstHitIn X x y ↔
      ∀ z ∈ X, ¬ CyclicBetween (Ω.idxOf x) (Ω.idxOf y) (Ω.idxOf z) := by
  have hyΩ : y ∈ Ω := hX hy
  have hxi : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
  have hyi : Ω.idxOf y < Ω.length := List.idxOf_lt_length_iff.mpr hyΩ
  have hne : Ω.idxOf x ≠ Ω.idxOf y := fun h => hxy (eq_of_idxOf_eq hx hyΩ h)
  have hpos : 0 < Ω.length := by wr_omega
  let d := (Ω.idxOf y + Ω.length - Ω.idxOf x) % Ω.length
  have hd_lt : d < Ω.length := Nat.mod_lt _ hpos
  have hd_pos : 1 ≤ d := mod_sub_pos_of_ne hxi hyi hne
  have hd_hit : ((sitesToCyclicPerm Ω hΩ).toFun^[d]) x = y := by
    rw [sitesToCyclicPerm_iterate Ω hΩ d hx]
    have h1 : (Ω.idxOf x + d) % Ω.length = Ω.idxOf y := by
      dsimp only [d]
      rw [Nat.add_mod_mod]
      have : Ω.idxOf x + (Ω.idxOf y + Ω.length - Ω.idxOf x) = Ω.idxOf y + Ω.length := by wr_omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hyi]
    simp only [h1, List.getElem_idxOf]
  constructor
  · rintro ⟨k, hk1, hky, -, hmin⟩ z hz hbet
    have hzΩ : z ∈ Ω := hX hz
    have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
    have hmod := (cyclicBetween_iff_mod hxi hyi hzi hne).mp hbet
    wr_set j := (Ω.idxOf z + Ω.length - Ω.idxOf x) % Ω.length
    have hj1 : 1 ≤ j := by wr_omega
    have hjd : j < d := hmod.2
    have hdk : d ≤ k := by
      by_contra hlt
      have hkd : k < d := by wr_omega
      have hkz : ((sitesToCyclicPerm Ω hΩ).toFun^[k]) x = y := hky
      rw [sitesToCyclicPerm_iterate Ω hΩ k hx] at hkz
      have hidx := (List.Nodup.getElem_inj_iff hΩ).mp
        (hkz.trans (List.getElem_idxOf hyi).symm)
      have hsum : (Ω.idxOf x + k) % Ω.length = (Ω.idxOf x + d) % Ω.length := by
        rw [hidx]
        dsimp only [d]
        rw [Nat.add_mod_mod]
        have : Ω.idxOf x + (Ω.idxOf y + Ω.length - Ω.idxOf x) = Ω.idxOf y + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hyi]
      have hkl : k < Ω.length := by wr_omega
      have hdiff : k = d := by
        have h1 : (Ω.idxOf x + k) % Ω.length =
            if Ω.idxOf x + k < Ω.length then Ω.idxOf x + k else Ω.idxOf x + k - Ω.length := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : Ω.idxOf x + k = (Ω.idxOf x + k - Ω.length) + Ω.length := by wr_omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        have h2 : (Ω.idxOf x + d) % Ω.length =
            if Ω.idxOf x + d < Ω.length then Ω.idxOf x + d else Ω.idxOf x + d - Ω.length := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · have : Ω.idxOf x + d = (Ω.idxOf x + d - Ω.length) + Ω.length := by wr_omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [h1, h2] at hsum
        split_ifs at hsum <;> wr_omega
      wr_omega
    have hjhit : ((sitesToCyclicPerm Ω hΩ).toFun^[j]) x = z := by
      rw [sitesToCyclicPerm_iterate Ω hΩ j hx]
      have h1 : (Ω.idxOf x + j) % Ω.length = Ω.idxOf z := by
        dsimp only [j]
        rw [Nat.add_mod_mod]
        have : Ω.idxOf x + (Ω.idxOf z + Ω.length - Ω.idxOf x) = Ω.idxOf z + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hzi]
      simp only [h1, List.getElem_idxOf]
    exact hmin j hj1 (by wr_omega) (hjhit ▸ hz)
  · intro hnobet
    refine ⟨d, hd_pos, hd_hit, hy, fun j hj1 hjd hjmem => ?_⟩
    rw [sitesToCyclicPerm_iterate Ω hΩ j hx] at hjmem
    wr_set z := Ω[(Ω.idxOf x + j) % Ω.length]'(Nat.mod_lt _ hpos)
    have hzi : Ω.idxOf z = (Ω.idxOf x + j) % Ω.length :=
      List.Nodup.idxOf_getElem hΩ _ (Nat.mod_lt _ hpos)
    have hzd : (Ω.idxOf z + Ω.length - Ω.idxOf x) % Ω.length = j := by
      rw [hzi]
      have hjl : j < Ω.length := by wr_omega
      by_cases hlt : Ω.idxOf x + j < Ω.length
      · rw [Nat.mod_eq_of_lt hlt]
        have : Ω.idxOf x + j + Ω.length - Ω.length = Ω.idxOf x + j := by wr_omega
        have h2 : Ω.idxOf x + j + Ω.length - Ω.idxOf x = j + Ω.length := by wr_omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hjl]
      · have hsub : (Ω.idxOf x + j) % Ω.length = Ω.idxOf x + j - Ω.length := by
          have : Ω.idxOf x + j = (Ω.idxOf x + j - Ω.length) + Ω.length := by wr_omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [hsub]
        have : Ω.idxOf x + j - Ω.length + Ω.length - Ω.idxOf x = j := by wr_omega
        rw [this, Nat.mod_eq_of_lt hjl]
    have hzlt : Ω.idxOf z < Ω.length := by rw [hzi]; exact Nat.mod_lt _ hpos
    exact hnobet z hjmem ((cyclicBetween_iff_mod hxi hyi hzlt hne).mpr ⟨by wr_omega, by wr_omega⟩)

/-- Membership in `GM09`'s cyclic interval `Ω.interval a b` agrees with `CyclicBetween`. -/
public theorem sitesToCyclicPerm_mem_interval_iff {Ω : List ℕ} (hΩ : Ω.Nodup) {a b z : ℕ}
    (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b) :
    z ∈ (sitesToCyclicPerm Ω hΩ).interval a b ↔
      z ∈ Ω ∧ CyclicBetween (Ω.idxOf a) (Ω.idxOf b) (Ω.idxOf z) := by
  have hai : Ω.idxOf a < Ω.length := List.idxOf_lt_length_iff.mpr ha
  have hbi : Ω.idxOf b < Ω.length := List.idxOf_lt_length_iff.mpr hb
  have hne : Ω.idxOf a ≠ Ω.idxOf b := fun h => hab (eq_of_idxOf_eq ha hb h)
  constructor
  · rintro ⟨⟨hzΩ, hzne⟩, hcw⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzne
    have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
    have h3 := (sitesToCyclicPerm Ω hΩ).isClockwise3_iff.mp hcw
    have hfh := (sitesToCyclicPerm_firstHitIn_iff hΩ
      (X := {a, z, b}) (by rintro w (rfl | rfl | rfl) <;> assumption)
      ha (by simp) (Ne.symm hzne.1)).mp h3.2.2.2.2.2.2.1
    have hnb : ¬ CyclicBetween (Ω.idxOf a) (Ω.idxOf z) (Ω.idxOf b) := hfh b (by simp)
    have hza : Ω.idxOf z ≠ Ω.idxOf a := fun h => hzne.1 (eq_of_idxOf_eq hzΩ ha h)
    have hzb : Ω.idxOf z ≠ Ω.idxOf b := fun h => hzne.2 (eq_of_idxOf_eq hzΩ hb h)
    refine ⟨hzΩ, ?_⟩
    have hmod_az := cyclicBetween_iff_mod hai hzi hbi hza.symm
    rw [cyclicBetween_iff_mod hai hbi hzi hne]
    rw [hmod_az] at hnb
    have h1 : 0 < (Ω.idxOf z + Ω.length - Ω.idxOf a) % Ω.length :=
      mod_sub_pos_of_ne hai hzi hza.symm
    have h2 : 0 < (Ω.idxOf b + Ω.length - Ω.idxOf a) % Ω.length :=
      mod_sub_pos_of_ne hai hbi hne
    have hne_mod : (Ω.idxOf b + Ω.length - Ω.idxOf a) % Ω.length ≠
        (Ω.idxOf z + Ω.length - Ω.idxOf a) % Ω.length := by
      intro heq
      have h1a : (Ω.idxOf a + (Ω.idxOf b + Ω.length - Ω.idxOf a) % Ω.length) % Ω.length =
          Ω.idxOf b := by
        rw [Nat.add_mod_mod]
        have : Ω.idxOf a + (Ω.idxOf b + Ω.length - Ω.idxOf a) = Ω.idxOf b + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hbi]
      have h2a : (Ω.idxOf a + (Ω.idxOf z + Ω.length - Ω.idxOf a) % Ω.length) % Ω.length =
          Ω.idxOf z := by
        rw [Nat.add_mod_mod]
        have : Ω.idxOf a + (Ω.idxOf z + Ω.length - Ω.idxOf a) = Ω.idxOf z + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hzi]
      rw [heq] at h1a
      exact hzb (h2a.symm.trans h1a)
    wr_omega
  · rintro ⟨hzΩ, hbet⟩
    have hzi : Ω.idxOf z < Ω.length := List.idxOf_lt_length_iff.mpr hzΩ
    have hza : z ≠ a := by rintro rfl; exact cyclicBetween_irrefl_left hbet
    have hzb : z ≠ b := by rintro rfl; exact cyclicBetween_irrefl_right hbet
    have hzai : Ω.idxOf z ≠ Ω.idxOf a := fun h => hza (eq_of_idxOf_eq hzΩ ha h)
    have hzbi : Ω.idxOf z ≠ Ω.idxOf b := fun h => hzb (eq_of_idxOf_eq hzΩ hb h)
    refine ⟨⟨hzΩ, by simp [hza, hzb]⟩, ?_⟩
    rw [(sitesToCyclicPerm Ω hΩ).isClockwise3_iff]
    refine ⟨hza.symm, hab, hzb, ha, hzΩ, hb, ?_, ?_, ?_⟩
    · rw [sitesToCyclicPerm_firstHitIn_iff hΩ (by rintro w (rfl | rfl | rfl) <;> assumption)
        ha (by simp) hza.symm]
      rintro w (rfl | rfl | rfl)
      · exact cyclicBetween_irrefl_left
      · exact cyclicBetween_irrefl_right
      · rw [cyclicBetween_iff_mod hai hbi hzi hne] at hbet
        rw [cyclicBetween_iff_mod hai hzi hbi hzai.symm]
        wr_omega
    · rw [sitesToCyclicPerm_firstHitIn_iff hΩ (by rintro w (rfl | rfl | rfl) <;> assumption)
        hzΩ (by simp) hzb]
      rintro w (rfl | rfl | rfl)
      · unfold CyclicBetween at hbet ⊢
        split_ifs at hbet ⊢ <;> wr_omega
      · exact cyclicBetween_irrefl_left
      · exact cyclicBetween_irrefl_right
    · rw [sitesToCyclicPerm_firstHitIn_iff hΩ (by rintro w (rfl | rfl | rfl) <;> assumption)
        hb (by simp) hab.symm]
      rintro w (rfl | rfl | rfl)
      · exact cyclicBetween_irrefl_right
      · unfold CyclicBetween at hbet ⊢
        split_ifs at hbet ⊢ <;> wr_omega
      · exact cyclicBetween_irrefl_left

/-- `ConsecutiveIn` in our cyclic order agrees with disjointness of one of the two `GM09`
intervals from `ends`. -/
public theorem consecutiveIn_iff_disjoint_interval {Ω ends : List ℕ} (hΩ : Ω.Nodup)
    (hends : ∀ z ∈ ends, z ∈ Ω) {a b : ℕ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hab : a ≠ b) :
    ConsecutiveIn Ω ends a b ↔
      Disjoint ((sitesToCyclicPerm Ω hΩ).interval a b) {v | v ∈ ends} ∨
      Disjoint ((sitesToCyclicPerm Ω hΩ).interval b a) {v | v ∈ ends} := by
  unfold ConsecutiveIn
  constructor
  · rintro (h | h)
    · left
      rw [Set.disjoint_left]
      intro z hzi hz
      exact h z hz ((sitesToCyclicPerm_mem_interval_iff hΩ ha hb hab).mp hzi).2
    · right
      rw [Set.disjoint_left]
      intro z hzi hz
      exact h z hz ((sitesToCyclicPerm_mem_interval_iff hΩ hb ha hab.symm).mp hzi).2
  · rintro (h | h)
    · left
      intro z hz hbet
      exact Set.disjoint_left.mp h
        ((sitesToCyclicPerm_mem_interval_iff hΩ ha hb hab).mpr ⟨hends z hz, hbet⟩) hz
    · right
      intro z hz hbet
      exact Set.disjoint_left.mp h
        ((sitesToCyclicPerm_mem_interval_iff hΩ hb ha hab.symm).mpr ⟨hends z hz, hbet⟩) hz

/-- Two disjoint segments of `Ω` can be enlarged to a `GM09` fence of `sitesToCyclicPerm Ω hΩ`. -/
public theorem exists_isFence_of_disjoint_segments {Ω : List ℕ} (hΩ : Ω.Nodup) {A B : Set ℕ}
    (hA : IsSegment Ω A) (hB : IsSegment Ω B) (hdisj : Disjoint A B) :
    ∃ A' B' : Set ℕ, A ⊆ A' ∧ B ⊆ B' ∧ (sitesToCyclicPerm Ω hΩ).IsFence A' B' := by
  rcases hA with ⟨i, len, hlen, rfl⟩
  by_cases hlen0 : len = 0
  · subst hlen0
    refine ⟨∅, {v | v ∈ Ω}, by intro v hv; rcases hv with ⟨j, hj, _⟩; wr_omega,
      fun v hv => hB.mem_sites hv, ?_⟩
    refine ⟨empty_subset _, Subset.rfl, empty_disjoint _, empty_union _, ?_⟩
    intro a₁ ha₁; exact ha₁.elim
  by_cases hlenall : len = Ω.length
  · subst hlenall
    have hall : {v | ∃ j < Ω.length, Ω.getD ((i + j) % Ω.length) 0 = v} = {v | v ∈ Ω} := by
      ext v
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hlt : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ (by wr_omega)
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      · intro hv
        have hvi : Ω.idxOf v < Ω.length := List.idxOf_lt_length_iff.mpr hv
        have hpos : 0 < Ω.length := by wr_omega
        refine ⟨(Ω.idxOf v + Ω.length - i % Ω.length) % Ω.length, Nat.mod_lt _ hpos, ?_⟩
        have hmod : (i + (Ω.idxOf v + Ω.length - i % Ω.length) % Ω.length) % Ω.length =
            Ω.idxOf v := by
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
          have : i % Ω.length + (Ω.idxOf v + Ω.length - i % Ω.length) = Ω.idxOf v + Ω.length := by
            have := Nat.mod_lt i hpos; wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvi]
        rw [hmod, List.getD_eq_getElem _ _ hvi, List.getElem_idxOf]
    refine ⟨{v | v ∈ Ω}, ∅, hall.le, ?_, ?_⟩
    · intro v hv
      exact (Set.disjoint_left.mp hdisj (hall ▸ hB.mem_sites hv) hv).elim
    · refine ⟨Subset.rfl, empty_subset _, disjoint_empty _, union_empty _, ?_⟩
      intro _ _ _ _ _ b₁ hb₁; exact hb₁.elim
  -- Now `0 < len < Ω.length`: let `A' = A` and `B' = Ω \ A'`.
  have hpos : 0 < Ω.length := by wr_omega
  let A' := {v | ∃ j < len, Ω.getD ((i + j) % Ω.length) 0 = v}
  let B' := {v | v ∈ Ω} \ A'
  have hA'_sub : A' ⊆ {v | v ∈ Ω} := by
    rintro v ⟨j, _, rfl⟩
    have hlt := Nat.mod_lt (i + j) hpos
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have hB_sub : B ⊆ B' := fun v hv => ⟨hB.mem_sites hv, Set.disjoint_right.mp hdisj hv⟩
  refine ⟨A', B', Subset.rfl, hB_sub, ?_⟩
  refine ⟨hA'_sub, sdiff_subset, disjoint_sdiff_self_right, union_sdiff_cancel hA'_sub, ?_⟩
  intro a₁ ha₁ a₂ ha₂ ha12 b₁ hb₁ b₂ hb₂ hb12 hcr
  have ha₁Ω : a₁ ∈ Ω := hA'_sub ha₁
  have ha₂Ω : a₂ ∈ Ω := hA'_sub ha₂
  have hb₁Ω : b₁ ∈ Ω := hb₁.1
  have hb₂Ω : b₂ ∈ Ω := hb₂.1
  -- Characterize membership in `A'` by shifted index `(idxOf v + Ω.length - i % Ω.length) % Ω.length < len`.
  have hshift_mem : ∀ v ∈ Ω,
      (v ∈ A' ↔ (Ω.idxOf v + Ω.length - i % Ω.length) % Ω.length < len) := by
    intro v hv
    have hvi : Ω.idxOf v < Ω.length := List.idxOf_lt_length_iff.mpr hv
    have him : i % Ω.length < Ω.length := Nat.mod_lt i hpos
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hlt : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [List.getD_eq_getElem _ _ hlt, List.Nodup.idxOf_getElem hΩ _ hlt]
      have hjl : j < Ω.length := by wr_omega
      have h1 : ((i + j) % Ω.length + Ω.length - i % Ω.length) % Ω.length = j := by
        have hmod : (i + j) % Ω.length = (i % Ω.length + j) % Ω.length :=
          (Nat.mod_add_mod i Ω.length j).symm
        rw [hmod]
        by_cases hsum : i % Ω.length + j < Ω.length
        · rw [Nat.mod_eq_of_lt hsum]
          have : i % Ω.length + j + Ω.length - i % Ω.length = j + Ω.length := by wr_omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjl]
        · have : (i % Ω.length + j) % Ω.length = i % Ω.length + j - Ω.length := by
            have h2 : i % Ω.length + j = (i % Ω.length + j - Ω.length) + Ω.length := by wr_omega
            conv_lhs => rw [h2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          rw [this]
          have : i % Ω.length + j - Ω.length + Ω.length - i % Ω.length = j := by wr_omega
          rw [this, Nat.mod_eq_of_lt hjl]
      rw [h1]; exact hj
    · intro hlt
      refine ⟨(Ω.idxOf v + Ω.length - i % Ω.length) % Ω.length, hlt, ?_⟩
      have hmod : (i + (Ω.idxOf v + Ω.length - i % Ω.length) % Ω.length) % Ω.length =
          Ω.idxOf v := by
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have : i % Ω.length + (Ω.idxOf v + Ω.length - i % Ω.length) = Ω.idxOf v + Ω.length := by
          wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvi]
      rw [hmod, List.getD_eq_getElem _ _ hvi, List.getElem_idxOf]
  -- Shift by `d = Ω.length - i % Ω.length` preserves `CyclicBetween`
  let d := Ω.length - i % Ω.length
  have hshift : ∀ v ∈ Ω, (Ω.idxOf v + d) % Ω.length =
      (Ω.idxOf v + Ω.length - i % Ω.length) % Ω.length := by
    intro v _; dsimp only [d]; congr 1; have := Nat.mod_lt i hpos; wr_omega
  have hfa₁ : (Ω.idxOf a₁ + d) % Ω.length < len := by
    rw [hshift a₁ ha₁Ω]; exact (hshift_mem a₁ ha₁Ω).mp ha₁
  have hfa₂ : (Ω.idxOf a₂ + d) % Ω.length < len := by
    rw [hshift a₂ ha₂Ω]; exact (hshift_mem a₂ ha₂Ω).mp ha₂
  have hfb₁ : len ≤ (Ω.idxOf b₁ + d) % Ω.length := by
    rw [hshift b₁ hb₁Ω]; exact not_lt.mp (mt (hshift_mem b₁ hb₁Ω).mpr hb₁.2)
  have hfb₂ : len ≤ (Ω.idxOf b₂ + d) % Ω.length := by
    rw [hshift b₂ hb₂Ω]; exact not_lt.mp (mt (hshift_mem b₂ hb₂Ω).mpr hb₂.2)
  rw [(sitesToCyclicPerm Ω hΩ).crosses_iff_interval] at hcr
  have ha₁i : Ω.idxOf a₁ < Ω.length := List.idxOf_lt_length_iff.mpr ha₁Ω
  have ha₂i : Ω.idxOf a₂ < Ω.length := List.idxOf_lt_length_iff.mpr ha₂Ω
  have hb₁i : Ω.idxOf b₁ < Ω.length := List.idxOf_lt_length_iff.mpr hb₁Ω
  have hb₂i : Ω.idxOf b₂ < Ω.length := List.idxOf_lt_length_iff.mpr hb₂Ω
  have hfa12 : (Ω.idxOf a₁ + d) % Ω.length ≠ (Ω.idxOf a₂ + d) % Ω.length := by
    intro heq
    have h1 : (i + (Ω.idxOf a₁ + d) % Ω.length) % Ω.length = Ω.idxOf a₁ := by
      rw [hshift a₁ ha₁Ω, Nat.add_mod_mod, ← Nat.mod_add_mod]
      have : i % Ω.length + (Ω.idxOf a₁ + Ω.length - i % Ω.length) = Ω.idxOf a₁ + Ω.length := by
        have := Nat.mod_lt i hpos; wr_omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha₁i]
    have h2 : (i + (Ω.idxOf a₂ + d) % Ω.length) % Ω.length = Ω.idxOf a₂ := by
      rw [hshift a₂ ha₂Ω, Nat.add_mod_mod, ← Nat.mod_add_mod]
      have : i % Ω.length + (Ω.idxOf a₂ + Ω.length - i % Ω.length) = Ω.idxOf a₂ + Ω.length := by
        have := Nat.mod_lt i hpos; wr_omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha₂i]
    rw [heq] at h1
    exact ha12 (eq_of_idxOf_eq ha₁Ω ha₂Ω (h1.symm.trans h2))
  rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' := ((sitesToCyclicPerm_mem_interval_iff hΩ ha₁Ω ha₂Ω ha12).mp h1).2
    have h2' := ((sitesToCyclicPerm_mem_interval_iff hΩ ha₂Ω ha₁Ω ha12.symm).mp h2).2
    rw [← cyclicBetween_add_mod ha₁i ha₂i hb₁i (d := d)] at h1'
    rw [← cyclicBetween_add_mod ha₂i ha₁i hb₂i (d := d)] at h2'
    unfold CyclicBetween at h1' h2'
    split_ifs at h1' h2' <;> wr_omega
  · have h1' := ((sitesToCyclicPerm_mem_interval_iff hΩ ha₁Ω ha₂Ω ha12).mp h1).2
    have h2' := ((sitesToCyclicPerm_mem_interval_iff hΩ ha₂Ω ha₁Ω ha12.symm).mp h2).2
    rw [← cyclicBetween_add_mod ha₁i ha₂i hb₂i (d := d)] at h1'
    rw [← cyclicBetween_add_mod ha₂i ha₁i hb₁i (d := d)] at h2'
    unfold CyclicBetween at h1' h2'
    split_ifs at h1' h2' <;> wr_omega

/-- Every `GM09` fence `(A, B)` of `sitesToCyclicPerm Ω hΩ` is a pair of disjoint segments of `Ω`. -/
public theorem isSegment_of_isFence {Ω : List ℕ} (hΩ : Ω.Nodup) {A B : Set ℕ}
    (hf : (sitesToCyclicPerm Ω hΩ).IsFence A B) :
    IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B := by
  classical
  rcases hf with ⟨hAsub, hBsub, hdisj, hunion, hncr⟩
  -- Handle empty `A` or empty `B` first.
  have seg_empty : IsSegment Ω ∅ :=
    ⟨0, 0, Nat.zero_le _, by ext v; simp⟩
  have seg_all : IsSegment Ω {v | v ∈ Ω} := by
    refine ⟨0, Ω.length, le_rfl, ?_⟩
    ext v
    simp only [mem_ofPred_eq]
    constructor
    · intro hv
      have hvi := List.idxOf_lt_length_iff.mpr hv
      refine ⟨Ω.idxOf v, hvi, ?_⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt hvi, List.getD_eq_getElem _ _ hvi, List.getElem_idxOf]
    · rintro ⟨j, hj, rfl⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt hj, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hB_eq : B = {v | v ∈ Ω} := by simpa using hunion
    exact ⟨seg_empty, hB_eq ▸ seg_all, hdisj⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hA_eq : A = {v | v ∈ Ω} := by simpa using hunion
    exact ⟨hA_eq ▸ seg_all, seg_empty, hdisj⟩
  have ha₀Ω : a₀ ∈ Ω := hAsub ha₀
  have hb₀Ω : b₀ ∈ Ω := hBsub hb₀
  have hpos : 0 < Ω.length := List.length_pos_of_mem ha₀Ω
  -- Find a transition index `i < Ω.length` where `Ω[i] ∈ A` and `Ω[(i + Ω.length - 1) % Ω.length] ∈ B`.
  have hex_trans : ∃ i, ∃ hi : i < Ω.length,
      (Ω[i]'hi) ∈ A ∧
      (Ω[(i + Ω.length - 1) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ B := by
    let r := Ω.idxOf b₀
    have hr : r < Ω.length := List.idxOf_lt_length_iff.mpr hb₀Ω
    have hex_k : ∃ k < Ω.length, (Ω[(r + k) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ A := by
      have ha₀i := List.idxOf_lt_length_iff.mpr ha₀Ω
      refine ⟨(Ω.idxOf a₀ + Ω.length - r) % Ω.length, Nat.mod_lt _ hpos, ?_⟩
      have hmod : (r + (Ω.idxOf a₀ + Ω.length - r) % Ω.length) % Ω.length = Ω.idxOf a₀ := by
        rw [Nat.add_mod_mod]
        have : r + (Ω.idxOf a₀ + Ω.length - r) = Ω.idxOf a₀ + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha₀i]
      simpa only [hmod, List.getElem_idxOf] using ha₀
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : Nat.find hex_k = 0 := by wr_omega
      have hmemA := hk_spec.2
      simp only [hk0, Nat.add_zero, Nat.mod_eq_of_lt hr, r, List.getElem_idxOf] at hmemA
      exact Set.disjoint_left.mp hdisj hmemA hb₀
    have hprev_notA : (Ω[(r + (k - 1)) % Ω.length]'(Nat.mod_lt _ hpos)) ∉ A := by
      intro hmem
      exact Nat.find_min hex_k (by wr_omega : k - 1 < k) ⟨by wr_omega, hmem⟩
    have hprev_memB : (Ω[(r + (k - 1)) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ B := by
      have hmem : Ω[(r + (k - 1)) % Ω.length]'(Nat.mod_lt _ hpos) ∈ A ∪ B := by
        rw [hunion]; exact List.getElem_mem _
      exact hmem.resolve_left hprev_notA
    refine ⟨(r + k) % Ω.length, Nat.mod_lt _ hpos, hk_spec.2, ?_⟩
    have hmod_prev : ((r + k) % Ω.length + Ω.length - 1) % Ω.length =
        (r + (k - 1)) % Ω.length := by
      have h1 : (r + k) % Ω.length = (r + (k - 1) + 1) % Ω.length := by
        congr 1; wr_omega
      rw [h1]
      by_cases hwrap : (r + (k - 1)) % Ω.length + 1 = Ω.length
      · have hdiv := Nat.div_add_mod (r + (k - 1)) Ω.length
        have hzero' : (r + (k - 1) + 1) % Ω.length = 0 := by
          have : r + (k - 1) + 1 = Ω.length * ((r + (k - 1)) / Ω.length + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; wr_omega
          rw [this, Nat.mul_mod_right]
        rw [hzero', Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]
        wr_omega
      · have hlt : (r + (k - 1)) % Ω.length + 1 < Ω.length := by
          have := Nat.mod_lt (r + (k - 1)) hpos; wr_omega
        have hstep : (r + (k - 1) + 1) % Ω.length = (r + (k - 1)) % Ω.length + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by wr_omega : 1 < Ω.length), Nat.mod_eq_of_lt hlt]
        rw [hstep]
        have : (r + (k - 1)) % Ω.length + 1 + Ω.length - 1 =
            (r + (k - 1)) % Ω.length + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_mod]
    simpa only [hmod_prev] using hprev_memB
  obtain ⟨i, hi, hiA, hprevB⟩ := hex_trans
  -- Find the smallest `t < Ω.length` with `Ω[(i + t) % Ω.length] ∈ B`.
  have hex_t : ∃ t < Ω.length, (Ω[(i + t) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ B := by
    refine ⟨Ω.length - 1, by wr_omega, ?_⟩
    have hmod : (i + (Ω.length - 1)) % Ω.length = (i + Ω.length - 1) % Ω.length := by
      congr 1; wr_omega
    simpa only [hmod] using hprevB
  let t := Nat.find hex_t
  have ht_spec := Nat.find_spec hex_t
  have ht_lt : t < Ω.length := ht_spec.1
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : Nat.find hex_t = 0 := by wr_omega
    have hmemB := ht_spec.2
    simp only [ht0, Nat.add_zero, Nat.mod_eq_of_lt hi] at hmemB
    exact Set.disjoint_left.mp hdisj hiA hmemB
  -- Every `j < t` lands in `A`.
  have hlt_A : ∀ j < t, (Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ A := by
    intro j hj
    have hnotB : (Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos)) ∉ B :=
      fun h => Nat.find_min hex_t hj ⟨by wr_omega, h⟩
    have hmem : Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos) ∈ A ∪ B := by
      rw [hunion]; exact List.getElem_mem _
    exact hmem.resolve_right hnotB
  -- Every `t ≤ j < Ω.length` lands in `B` (otherwise we get a crossing!).
  have hge_B : ∀ j, t ≤ j → j < Ω.length → (Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ B := by
    intro j htj hjlt
    by_contra hnotB
    have hmem : Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos) ∈ A ∪ B := by
      rw [hunion]; exact List.getElem_mem _
    have hjA : (Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos)) ∈ A := hmem.resolve_right hnotB
    have hjt : t < j := by
      rcases eq_or_lt_of_le htj with rfl | h
      · exact (hnotB ht_spec.2).elim
      · exact h
    have hj_last : j < Ω.length - 1 := by
      by_contra hge
      have hjeq : j = Ω.length - 1 := by wr_omega
      subst hjeq
      have hmod : (i + (Ω.length - 1)) % Ω.length = (i + Ω.length - 1) % Ω.length := by
        congr 1; wr_omega
      exact hnotB (by simpa only [hmod] using hprevB)
    -- `0 < t < j < Ω.length - 1`: `a₁ = Ω[i]`, `b₁ = Ω[(i+t)%n]`, `a₂ = Ω[(i+j)%n]`, `b₂ = Ω[(i+n-1)%n]` cross!
    let a₁ := Ω[i]'hi
    let b₁ := Ω[(i + t) % Ω.length]'(Nat.mod_lt _ hpos)
    let a₂ := Ω[(i + j) % Ω.length]'(Nat.mod_lt _ hpos)
    let b₂ := Ω[(i + Ω.length - 1) % Ω.length]'(Nat.mod_lt _ hpos)
    have hmod_ne : ∀ u v, u < Ω.length → v < Ω.length → u ≠ v →
        (i + u) % Ω.length ≠ (i + v) % Ω.length := by
      intro u v hu hv huv heq
      have h1 : (i + u) % Ω.length = if i + u < Ω.length then i + u else i + u - Ω.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : i + u = (i + u - Ω.length) + Ω.length := by wr_omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      have h2 : (i + v) % Ω.length = if i + v < Ω.length then i + v else i + v - Ω.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : i + v = (i + v - Ω.length) + Ω.length := by wr_omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      rw [h1, h2] at heq
      split_ifs at heq <;> wr_omega
    have ha12 : a₁ ≠ a₂ := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hΩ).mp heq
      have h0 : i = (i + 0) % Ω.length := by simp [Nat.mod_eq_of_lt hi]
      exact hmod_ne 0 j hpos hjlt (by wr_omega) (h0.symm.trans this)
    have hb12 : b₁ ≠ b₂ := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hΩ).mp heq
      have hlast : (i + Ω.length - 1) % Ω.length = (i + (Ω.length - 1)) % Ω.length := by
        congr 1; wr_omega
      exact hmod_ne t (Ω.length - 1) ht_lt (by wr_omega) (by wr_omega) (this.trans hlast)
    have hcr : (sitesToCyclicPerm Ω hΩ).Crosses a₁ a₂ b₁ b₂ := by
      rw [(sitesToCyclicPerm Ω hΩ).crosses_iff_interval]
      left
      have ha₁Ω : a₁ ∈ Ω := List.getElem_mem hi
      have ha₂Ω : a₂ ∈ Ω := List.getElem_mem _
      have hb₁Ω : b₁ ∈ Ω := List.getElem_mem _
      have hb₂Ω : b₂ ∈ Ω := List.getElem_mem _
      rw [sitesToCyclicPerm_mem_interval_iff hΩ ha₁Ω ha₂Ω ha12,
        sitesToCyclicPerm_mem_interval_iff hΩ ha₂Ω ha₁Ω ha12.symm]
      have hia₁ : Ω.idxOf a₁ = (i + 0) % Ω.length := by
        simp [a₁, List.Nodup.idxOf_getElem hΩ, Nat.mod_eq_of_lt hi]
      have hia₂ : Ω.idxOf a₂ = (i + j) % Ω.length := List.Nodup.idxOf_getElem hΩ _ _
      have hib₁ : Ω.idxOf b₁ = (i + t) % Ω.length := List.Nodup.idxOf_getElem hΩ _ _
      have hib₂ : Ω.idxOf b₂ = (i + (Ω.length - 1)) % Ω.length := by
        have hlast : (i + Ω.length - 1) % Ω.length = (i + (Ω.length - 1)) % Ω.length := by
          congr 1; wr_omega
        dsimp only [b₂]
        rw [List.Nodup.idxOf_getElem hΩ, hlast]
      refine ⟨⟨hb₁Ω, ?_⟩, ⟨hb₂Ω, ?_⟩⟩
      · rw [hia₁, hia₂, hib₁, Nat.add_comm i 0, Nat.add_comm i j, Nat.add_comm i t,
          cyclicBetween_add_mod hpos hjlt ht_lt]
        unfold CyclicBetween; simp only [ht_pos, hjt, show 0 < j by wr_omega, ↓reduceIte, and_self]
      · rw [hia₂, hia₁, hib₂, Nat.add_comm i 0, Nat.add_comm i j, Nat.add_comm i (Ω.length - 1),
          cyclicBetween_add_mod hjlt hpos (by wr_omega)]
        unfold CyclicBetween
        simp only [show ¬ (j < 0) by wr_omega, ↓reduceIte]
        left; exact hj_last
    exact hncr a₁ hiA a₂ hjA ha12 b₁ ht_spec.2 b₂ hprevB hb12 hcr
  -- Conclude `A` is `[i .. i + t)` and `B` is `[i + t .. i + Ω.length)`.
  refine ⟨⟨i, t, le_of_lt ht_lt, ?_⟩, ⟨(i + t) % Ω.length, Ω.length - t, by wr_omega, ?_⟩, hdisj⟩
  · ext v
    simp only [mem_ofPred_eq]
    constructor
    · intro hvA
      have hvΩ : v ∈ Ω := hAsub hvA
      have hvi := List.idxOf_lt_length_iff.mpr hvΩ
      let j := (Ω.idxOf v + Ω.length - i) % Ω.length
      have hjlt : j < Ω.length := Nat.mod_lt _ hpos
      have hmod : (i + j) % Ω.length = Ω.idxOf v := by
        dsimp only [j]; rw [Nat.add_mod_mod]
        have : i + (Ω.idxOf v + Ω.length - i) = Ω.idxOf v + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvi]
      have hjt : j < t := by
        by_contra hge
        have hmemB := hge_B j (by wr_omega) hjlt
        simp only [hmod, List.getElem_idxOf] at hmemB
        exact Set.disjoint_left.mp hdisj hvA hmemB
      refine ⟨j, hjt, ?_⟩
      rw [hmod, List.getD_eq_getElem _ _ hvi, List.getElem_idxOf]
    · rintro ⟨j, hj, rfl⟩
      have hlt : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [List.getD_eq_getElem _ _ hlt]
      exact hlt_A j hj
  · ext v
    simp only [mem_ofPred_eq]
    constructor
    · intro hvB
      have hvΩ : v ∈ Ω := hBsub hvB
      have hvi := List.idxOf_lt_length_iff.mpr hvΩ
      let j := (Ω.idxOf v + Ω.length - i) % Ω.length
      have hjlt : j < Ω.length := Nat.mod_lt _ hpos
      have hmod : (i + j) % Ω.length = Ω.idxOf v := by
        dsimp only [j]; rw [Nat.add_mod_mod]
        have : i + (Ω.idxOf v + Ω.length - i) = Ω.idxOf v + Ω.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvi]
      have htj : t ≤ j := by
        by_contra hlt
        have hmemA := hlt_A j (by wr_omega)
        simp only [hmod, List.getElem_idxOf] at hmemA
        exact Set.disjoint_left.mp hdisj hmemA hvB
      refine ⟨j - t, by wr_omega, ?_⟩
      have hmod' : ((i + t) % Ω.length + (j - t)) % Ω.length = Ω.idxOf v := by
        rw [Nat.mod_add_mod]
        have : i + t + (j - t) = i + j := by wr_omega
        rw [this, hmod]
      rw [hmod', List.getD_eq_getElem _ _ hvi, List.getElem_idxOf]
    · rintro ⟨j, hj, rfl⟩
      have hmod : ((i + t) % Ω.length + j) % Ω.length = (i + (t + j)) % Ω.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hlt : (i + (t + j)) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      rw [hmod, List.getD_eq_getElem _ _ hlt]
      exact hge_B (t + j) (by wr_omega) (by wr_omega)

end CyclicOrderBridge

/-! ## Part (a.3): Societies and connectivity (`FourNeighbour` → `IsKConnected 4`) -/

section SocietyBridge

/-- Convert a valid `MinorDecomp.Society` to a `GraphMinor.GM09.Society ℕ ℕ`. -/
@[expose] public def Society.toGMSociety (S : Society) (hS : S.IsValid) :
    GraphMinor.GM09.Society ℕ ℕ where
  G := S.graph.toGMGraph hS.1
  Ω := sitesToCyclicPerm S.sites hS.2.1
  finite_V := Set.finite_lt_nat S.graph.n
  finite_E := Set.finite_lt_nat S.graph.m
  bar_subset := fun v hv => hS.2.2 v hv

/-- The four-neighbour condition implies `IsKConnected 4` in `GraphMinor.GM09`. -/
public theorem Society.FourNeighbour.isKConnected_four {S : Society} (hS : S.IsValid)
    (h4 : S.FourNeighbour) : (S.toGMSociety hS).IsKConnected 4 := by
  intro k' hk' G₁ G₂ ⟨⟨⟨hG₁, hG₂, hV, hE, _⟩, hΩ⟩, hcard, hV₂ne⟩
  let U : Set ℕ := G₁.vertexSet \ G₂.vertexSet
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : G₁.vertexSet ⊆ G₂.vertexSet := Set.sdiff_eq_empty.mp hemp
    apply hV₂ne
    exact Subset.antisymm hG₂.vertexSet_mono (hV ▸ union_subset hsub Subset.rfl)
  have hUsub : ∀ u ∈ U, u < S.graph.n ∧ u ∉ S.sites := by
    intro u ⟨hu1, hu2⟩
    exact ⟨hG₁.vertexSet_mono hu1, fun h => hu2 (hΩ h)⟩
  have hnbrs : S.nbrs U ⊆ G₁.vertexSet ∩ G₂.vertexSet := by
    rintro w ⟨hwlt, hwnotU, u, huU, hadj⟩
    obtain ⟨j, hlink⟩ := Graph.toGMGraph_adj_of_adj hS.1 hadj
    have hlinkG : (S.toGMSociety hS).G.IsLink j u w := hlink
    have hjE : j ∈ G₁.edgeSet ∪ G₂.edgeSet := hE.symm ▸ hlinkG.edge_mem
    have hj1 : j ∈ G₁.edgeSet := by
      rcases hjE with h1 | h2
      · exact h1
      · exfalso
        have hlink2 : G₂.IsLink j u w := (_root_.Graph.IsSubgraph.isLink_iff hG₂ h2).mpr hlinkG
        exact huU.2 hlink2.left_mem
    have hlink1 : G₁.IsLink j u w := (_root_.Graph.IsSubgraph.isLink_iff hG₁ hj1).mpr hlinkG
    have hw1 : w ∈ G₁.vertexSet := hlink1.right_mem
    have hw2 : w ∈ G₂.vertexSet := by
      by_contra h
      exact hwnotU ⟨hw1, h⟩
    exact ⟨hw1, hw2⟩
  have hfin : (G₁.vertexSet ∩ G₂.vertexSet).Finite :=
    (Set.finite_lt_nat S.graph.n).subset (inter_subset_left.trans hG₁.vertexSet_mono)
  have hle : (S.nbrs U).ncard ≤ (G₁.vertexSet ∩ G₂.vertexSet).ncard := Set.ncard_le_ncard hnbrs hfin
  have hge4 := h4 U hUne hUsub
  wr_omega

/-- The four-neighbour condition implies `IsKConnected 3` in `GraphMinor.GM09`. -/
public theorem Society.FourNeighbour.isKConnected_three {S : Society} (hS : S.IsValid)
    (h4 : S.FourNeighbour) : (S.toGMSociety hS).IsKConnected 3 :=
  fun k' hk' => h4.isKConnected_four hS k' (by wr_omega)

/-- The four-neighbour condition implies `IsInternallyKConnected 4` in `GraphMinor.GM09`. -/
public theorem Society.FourNeighbour.isInternallyKConnected_four {S : Society} (hS : S.IsValid)
    (h4 : S.FourNeighbour) : (S.toGMSociety hS).IsInternallyKConnected 4 :=
  fun k' hk' G₁ G₂ h => h4.isKConnected_four hS k' hk' G₁ G₂ h.1

end SocietyBridge

/-! ## Part (b.1): Paths (`Path.IsPathIn` ↔ `GraphMinor.GM09.IsGraphPathWithEnds`) -/

section PathBridge

private theorem mem_inner_iff {P : Path} (hne : P.verts ≠ []) (hnd : P.verts.Nodup)
    (hfl : P.first ≠ P.last) {v : ℕ} :
    v ∈ P.inner ↔ v ∈ P.verts ∧ v ≠ P.first ∧ v ≠ P.last := by
  unfold Path.inner
  unfold Path.first Path.last at hfl ⊢
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a rest =>
    rw [hv] at hnd hfl
    simp only [List.headD_cons, List.tail_cons, List.mem_cons]
    cases rest using List.reverseRecOn with
    | nil =>
      simp [List.getLastD] at hfl
    | append_singleton mid b =>
      have hlast_aux : ∀ (l : List ℕ), (l ++ [b]).getLastD 0 = b := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys => exact ih
      have hlast : (a :: (mid ++ [b])).getLastD 0 = b := by
        rw [← List.cons_append]
        exact hlast_aux (a :: mid)
      rw [hlast] at hfl ⊢
      rw [List.dropLast_concat]
      rw [List.nodup_cons] at hnd
      have hnd_mb := List.nodup_append.mp hnd.2
      constructor
      · intro hvm
        refine ⟨Or.inr (List.mem_append_left _ hvm), ?_, ?_⟩
        · rintro rfl; exact hnd.1 (List.mem_append_left _ hvm)
        · intro hvb; subst hvb; exact hnd_mb.2.2 _ hvm _ (List.mem_singleton_self _) rfl
      · rintro ⟨rfl | hmem, hne_a, hne_b⟩
        · exact (hne_a rfl).elim
        · rcases List.mem_append.mp hmem with hm | hb
          · exact hm
          · exact (hne_b (List.mem_singleton.mp hb)).elim

/-- Construct a `GraphWalk` in `G.toGMGraph hG` from a nonempty vertex list and matching edge
index list. -/
private def mkGraphWalk (G : Graph) (hG : G.IsValid) :
    ∀ (u : ℕ) (rest : List ℕ) (es : List ℕ),
      es.length = rest.length →
      u < G.n →
      (∀ v ∈ rest, v < G.n) →
      (∀ i : Fin es.length, ∃ h : es[i] < G.m,
        Joins (G.edge ⟨es[i], h⟩) ((u :: rest).getD i 0) ((u :: rest).getD (i + 1) 0)) →
      GraphMinor.Surface.GraphWalk (G.toGMGraph hG) u ((u :: rest).getLastD 0)
  | u, [], [], _, hu, _, _ =>
    GraphMinor.Surface.GraphWalk.nil hu
  | u, v :: rest, e :: es, hlen, _, hrest, hstep =>
    have h0 := hstep ⟨0, by simp⟩
    have hlink : (G.toGMGraph hG).IsLink e u v := by
      rw [Graph.toGMGraph_isLink_iff]
      simpa using h0
    have htail := mkGraphWalk G hG v rest es (by simpa using hlen)
      (hrest v (List.mem_cons_self ..))
      (fun w hw => hrest w (List.mem_cons_of_mem _ hw))
      (fun i => by
        have hi := hstep ⟨i.1 + 1, by simp [i.2]⟩
        simpa using hi)
    GraphMinor.Surface.GraphWalk.cons hlink htail

private theorem mkGraphWalk_support (G : Graph) (hG : G.IsValid) :
    ∀ (u : ℕ) (rest : List ℕ) (es : List ℕ) (hlen : es.length = rest.length)
      (hu : u < G.n) (hrest : ∀ v ∈ rest, v < G.n)
      (hstep : ∀ i : Fin es.length, ∃ h : es[i] < G.m,
        Joins (G.edge ⟨es[i], h⟩) ((u :: rest).getD i 0) ((u :: rest).getD (i + 1) 0)),
      (mkGraphWalk G hG u rest es hlen hu hrest hstep).support = u :: rest
  | u, [], [], _, _, _, _ => rfl
  | u, v :: rest, e :: es, hlen, hu, hrest, hstep => by
    simp only [mkGraphWalk, GraphMinor.Surface.GraphWalk.support]
    congr 1
    exact mkGraphWalk_support G hG v rest es _ _ _ _

private theorem mkGraphWalk_edges (G : Graph) (hG : G.IsValid) :
    ∀ (u : ℕ) (rest : List ℕ) (es : List ℕ) (hlen : es.length = rest.length)
      (hu : u < G.n) (hrest : ∀ v ∈ rest, v < G.n)
      (hstep : ∀ i : Fin es.length, ∃ h : es[i] < G.m,
        Joins (G.edge ⟨es[i], h⟩) ((u :: rest).getD i 0) ((u :: rest).getD (i + 1) 0)),
      (mkGraphWalk G hG u rest es hlen hu hrest hstep).edges = es
  | u, [], [], _, _, _, _ => rfl
  | u, v :: rest, e :: es, hlen, hu, hrest, hstep => by
    simp only [mkGraphWalk, GraphMinor.Surface.GraphWalk.edges]
    congr 1
    exact mkGraphWalk_edges G hG v rest es _ _ _ _

/-- Convert a `MinorDecomp.Path` in `G` into the corresponding path subgraph of `G.toGMGraph hG`. -/
public def Path.toGMSubgraph (G : Graph) (hG : G.IsValid) (P : Path)
    (hP : P.IsPathIn G {v | v < G.n} {j | j < G.m}) : _root_.Graph ℕ ℕ :=
  match hv : P.verts with
  | [] => (hP.1 hv).elim
  | u :: rest =>
    GraphMinor.GM09.walkSubgraph
      (mkGraphWalk G hG u rest P.edges (by have := hP.2.2.1; rw [hv] at this; simpa using this)
        (hP.2.2.2.1 u (hv ▸ List.mem_cons_self ..))
        (fun w hw => hP.2.2.2.1 w (hv ▸ List.mem_cons_of_mem _ hw))
        (fun i => by
          obtain ⟨hlt, _, hjoin⟩ := hP.2.2.2.2 i
          exact ⟨hlt, by simpa [hv] using hjoin⟩))

public theorem Path.vertexSet_toGMSubgraph {G : Graph} (hG : G.IsValid) {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {j | j < G.m}) :
    (P.toGMSubgraph G hG hP).vertexSet = {v | v ∈ P.verts} := by
  unfold Path.toGMSubgraph
  split
  · next hv => exact (hP.1 hv).elim
  · next u rest hv =>
    rw [GraphMinor.GM09.vertexSet_walkSubgraph, mkGraphWalk_support, hv]

public theorem Path.edgeSet_toGMSubgraph {G : Graph} (hG : G.IsValid) {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {j | j < G.m}) :
    (P.toGMSubgraph G hG hP).edgeSet = {j | j ∈ P.edges} := by
  unfold Path.toGMSubgraph
  split
  · next hv => exact (hP.1 hv).elim
  · next u rest hv =>
    rw [GraphMinor.GM09.edgeSet_walkSubgraph, mkGraphWalk_edges]

public theorem Path.toGMSubgraph_isGraphPathWithEnds {G : Graph} (hG : G.IsValid) {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {j | j < G.m}) :
    GraphMinor.GM09.IsGraphPathWithEnds (G.toGMGraph hG) (P.toGMSubgraph G hG hP) P.first P.last := by
  unfold Path.toGMSubgraph Path.first Path.last
  split
  · next hv => exact (hP.1 hv).elim
  · next u rest hv =>
    have hsimp : (mkGraphWalk G hG u rest P.edges
        (by have := hP.2.2.1; rw [hv] at this; simpa using this)
        (hP.2.2.2.1 u (hv ▸ List.mem_cons_self ..))
        (fun w hw => hP.2.2.2.1 w (hv ▸ List.mem_cons_of_mem _ hw))
        (fun i => by
          obtain ⟨hlt, _, hjoin⟩ := hP.2.2.2.2 i
          exact ⟨hlt, by simpa [hv] using hjoin⟩)).IsSimple := by
      unfold GraphMinor.Surface.GraphWalk.IsSimple
      rw [mkGraphWalk_support]
      exact hv ▸ hP.2.1
    simpa [hv] using GraphMinor.GM09.isGraphPathWithEnds_walkSubgraph hsimp

/-- Convert a `GraphWalk` in a subgraph of `G.toGMGraph hG` to a `MinorDecomp.Path`. -/
@[expose] public def Path.ofGMWalk {H : _root_.Graph ℕ ℕ} {a b : ℕ}
    (W : GraphMinor.Surface.GraphWalk H a b) : Path :=
  ⟨W.support, W.edges⟩

private theorem ofGMWalk_first {H : _root_.Graph ℕ ℕ} {a b : ℕ}
    (W : GraphMinor.Surface.GraphWalk H a b) : (Path.ofGMWalk W).first = a := by
  cases W <;> rfl

private theorem ofGMWalk_last {H : _root_.Graph ℕ ℕ} {a b : ℕ}
    (W : GraphMinor.Surface.GraphWalk H a b) : (Path.ofGMWalk W).last = b := by
  induction W with
  | nil _ => rfl
  | cons _ rest ih =>
    unfold Path.ofGMWalk Path.last at ih ⊢
    cases rest with
    | nil _ => rfl
    | cons _ _ => simpa [GraphMinor.Surface.GraphWalk.support] using ih

private theorem ofGMWalk_support_ne_nil {H : _root_.Graph ℕ ℕ} {a b : ℕ}
    (W : GraphMinor.Surface.GraphWalk H a b) : W.support ≠ [] := by
  cases W <;> simp [GraphMinor.Surface.GraphWalk.support]

private theorem ofGMWalk_len {H : _root_.Graph ℕ ℕ} {a b : ℕ}
    (W : GraphMinor.Surface.GraphWalk H a b) : W.edges.length + 1 = W.support.length := by
  induction W with
  | nil _ => rfl
  | cons _ rest ih => simp [GraphMinor.Surface.GraphWalk.edges, GraphMinor.Surface.GraphWalk.support, ih]

private theorem ofGMWalk_verts_mem {G : Graph} (hG : G.IsValid) {H : _root_.Graph ℕ ℕ}
    (hHG : H ≤ G.toGMGraph hG) {a b : ℕ} (W : GraphMinor.Surface.GraphWalk H a b) :
    ∀ v ∈ W.support, v < G.n := by
  induction W with
  | nil hv =>
    intro v h
    simp only [GraphMinor.Surface.GraphWalk.support, List.mem_singleton] at h
    exact h ▸ hHG.vertexSet_mono hv
  | cons hlink rest ih =>
    intro v hv
    simp only [GraphMinor.Surface.GraphWalk.support, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hHG.vertexSet_mono hlink.left_mem
    · exact ih v hv

private theorem ofGMWalk_edges_ok {G : Graph} (hG : G.IsValid) {H : _root_.Graph ℕ ℕ}
    (hHG : H ≤ G.toGMGraph hG) {a b : ℕ} (W : GraphMinor.Surface.GraphWalk H a b) :
    ∀ i : Fin W.edges.length, ∃ h : W.edges[i] < G.m,
      W.edges[i] ∈ {j | j < G.m} ∧
      Joins (G.edge ⟨W.edges[i], h⟩) (W.support.getD i 0) (W.support.getD (i + 1) 0) := by
  induction W with
  | nil _ => intro i; exact Fin.elim0 i
  | @cons u v w e hlink rest ih =>
    intro ⟨idx, hidx⟩
    cases idx with
    | zero =>
      have hl : (G.toGMGraph hG).IsLink e u v := hlink.mono hHG
      rcases hl with ⟨hlt, hjoin⟩
      have hhead : rest.support[0]?.getD 0 = v := by
        cases rest <;> rfl
      refine ⟨hlt, hlt, ?_⟩
      simpa [GraphMinor.Surface.GraphWalk.edges, GraphMinor.Surface.GraphWalk.support, hhead] using hjoin
    | succ k =>
      have hk : k < rest.edges.length := by
        simp only [GraphMinor.Surface.GraphWalk.edges, List.length_cons] at hidx; wr_omega
      obtain ⟨hlt, -, hjoin⟩ := ih ⟨k, hk⟩
      exact ⟨hlt, hlt, by simpa [GraphMinor.Surface.GraphWalk.edges, GraphMinor.Surface.GraphWalk.support] using hjoin⟩

public theorem Path.ofGMWalk_isPathIn {G : Graph} (hG : G.IsValid) {H : _root_.Graph ℕ ℕ}
    (hHG : H ≤ G.toGMGraph hG) {a b : ℕ} (W : GraphMinor.Surface.GraphWalk H a b)
    (hW : W.IsSimple) :
    (Path.ofGMWalk W).IsPathIn G {v | v < G.n} {j | j < G.m} :=
  ⟨ofGMWalk_support_ne_nil W, hW, ofGMWalk_len W, ofGMWalk_verts_mem hG hHG W,
    ofGMWalk_edges_ok hG hHG W⟩

end PathBridge

/-! ## Part (b.2): Transactions and crookedness in both directions -/

section TransactionBridge

/-- Any `GM09` transaction of `S.toGMSociety hS` is a finite set of paths. -/
public theorem gmTransaction_finite {S : Society} (hS : S.IsValid)
    {P_set : Set (_root_.Graph ℕ ℕ)} (hP : (S.toGMSociety hS).IsTransaction P_set) :
    P_set.Finite := by
  classical
  rcases hP with ⟨_, _, ⟨hω, hdisj⟩, _, _⟩
  let pick : _root_.Graph ℕ ℕ → ℕ := fun P =>
    if h : P ∈ P_set then (hω P h).choose else 0
  have hinj : Set.InjOn pick P_set := by
    intro P₁ h₁ P₂ h₂ heq
    by_contra hne
    have h1 := (hω P₁ h₁).choose_spec.choose_spec
    have h2 := (hω P₂ h₂).choose_spec.choose_spec
    have hp1 : pick P₁ = (hω P₁ h₁).choose := by simp [pick, h₁]
    have hp2 : pick P₂ = (hω P₂ h₂).choose := by simp [pick, h₂]
    rw [hp1, hp2] at heq
    exact Set.disjoint_left.mp (hdisj h₁ h₂ hne) h1.1.left_mem (heq ▸ h2.1.left_mem)
  have himg : pick '' P_set ⊆ {v | v ∈ S.sites} := by
    rintro _ ⟨P, hPm, rfl⟩
    simp only [pick, hPm, ↓reduceDIte]
    exact (hω P hPm).choose_spec.choose_spec.2.2.1
  exact Set.Finite.of_finite_image (S.sites.finite_toSet.subset himg) hinj

/-- Backward bridge: every `GM09` transaction `P_set` of `S.toGMSociety hS` lifts to an improper
transaction `T` of `S` with the same order, endpoints, and crookedness; if no path of `P_set` has
an internal vertex in `Ω`, then `T` is a proper transaction (`T.IsTransaction S`). -/
public theorem gmTransaction_exists_improper {S : Society} (hS : S.IsValid)
    {P_set : Set (_root_.Graph ℕ ℕ)} (hP : (S.toGMSociety hS).IsTransaction P_set) :
    ∃ T : Transaction,
      T.IsImproperTransaction S ∧
      T.paths.length = P_set.ncard ∧
      {v | v ∈ T.ends} = (S.toGMSociety hS).transactionEnds P_set ∧
      (T.IsCrooked S.sites ↔ (S.toGMSociety hS).IsCrookedTransaction P_set) ∧
      ((∀ P ∈ P_set,
          Disjoint (GraphMinor.GM09.pathInternalVerts (S.toGMSociety hS).G P)
            (S.toGMSociety hS).Ω.bar) →
        T.IsTransaction S) := by
  classical
  have hfin : P_set.Finite := gmTransaction_finite hS hP
  rcases hP with ⟨A, B, ⟨hω, hdisj⟩, hfence, hAB⟩
  obtain ⟨hsegA, hsegB, hAB_disj⟩ := isSegment_of_isFence hS.2.1 hfence
  let L : List (_root_.Graph ℕ ℕ) := hfin.toFinset.toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ P, P ∈ L ↔ P ∈ P_set := fun P => by
    simp [L, hfin.mem_toFinset]
  have hL_len : L.length = P_set.ncard := by
    rw [Finset.length_toList, Set.ncard_eq_toFinset_card P_set hfin]
  -- For each `P ∈ P_set`, choose a `MinorDecomp.Path` representing `P` with the exact vertices and ends.
  have hmk : ∀ P ∈ P_set, ∃ Q : Path,
      Q.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
      {v | v ∈ Q.verts} = P.vertexSet ∧
      Q.first ∈ A ∧ Q.last ∈ B ∧
      (S.toGMSociety hS).IsOmegaPathWithEnds P Q.first Q.last := by
    intro P hPm
    obtain ⟨a, ha, b, hb, hPab⟩ := hAB P hPm
    obtain ⟨hPle, W, hW, hV, _⟩ := hPab.1
    refine ⟨Path.ofGMWalk W, Path.ofGMWalk_isPathIn hS.1 hPle W hW, ?_, ?_, ?_, ?_⟩
    · exact hV.symm
    · rwa [ofGMWalk_first]
    · rwa [ofGMWalk_last]
    · rwa [ofGMWalk_first, ofGMWalk_last]
  let conv : _root_.Graph ℕ ℕ → Path := fun P =>
    if h : P ∈ P_set then (hmk P h).choose else ⟨[], []⟩
  have hconv_spec : ∀ P (hPm : P ∈ P_set),
      (conv P).IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
      {v | v ∈ (conv P).verts} = P.vertexSet ∧
      (conv P).first ∈ A ∧ (conv P).last ∈ B ∧
      (S.toGMSociety hS).IsOmegaPathWithEnds P (conv P).first (conv P).last := by
    intro P hPm
    simp only [conv, hPm, ↓reduceDIte]
    exact (hmk P hPm).choose_spec
  let T : Transaction := ⟨L.map conv⟩
  have hT_len : T.paths.length = P_set.ncard := by
    simp only [T, List.length_map, hL_len]
  have hT_imp : T.IsImproperTransaction S := by
    refine ⟨?_, ?_, A, B, hsegA, hsegB, hAB_disj, ?_⟩
    · intro Q hQ
      rcases List.mem_map.mp hQ with ⟨P, hPL, rfl⟩
      exact (hconv_spec P ((hL_mem P).mp hPL)).1
    · intro i j hij v hvi hvj
      have hiL : i.1 < L.length := by simpa [T] using i.2
      have hjL : j.1 < L.length := by simpa [T] using j.2
      have hneL : L[i.1]'hiL ≠ L[j.1]'hjL := fun heq =>
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq))
      have hPi : L[i.1]'hiL ∈ P_set := (hL_mem _).mp (List.getElem_mem hiL)
      have hPj : L[j.1]'hjL ∈ P_set := (hL_mem _).mp (List.getElem_mem hjL)
      have hvi' : v ∈ (L[i.1]'hiL).vertexSet := by
        rw [← (hconv_spec _ hPi).2.1]
        simpa [T] using hvi
      have hvj' : v ∈ (L[j.1]'hjL).vertexSet := by
        rw [← (hconv_spec _ hPj).2.1]
        simpa [T] using hvj
      exact Set.disjoint_left.mp (hdisj hPi hPj hneL) hvi' hvj'
    · intro Q hQ
      rcases List.mem_map.mp hQ with ⟨P, hPL, rfl⟩
      have hs := hconv_spec P ((hL_mem P).mp hPL)
      exact Or.inl ⟨hs.2.2.1, hs.2.2.2.1⟩
  have hends_eq : {v | v ∈ T.ends} = (S.toGMSociety hS).transactionEnds P_set := by
    ext v
    simp only [GraphMinor.GM09.Society.transactionEnds, mem_ofPred_eq, Transaction.ends, T,
      List.flatMap_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨P, hPL, rfl | rfl⟩
      · have hPm := (hL_mem P).mp hPL
        exact ⟨P, hPm, (conv P).last, (hconv_spec P hPm).2.2.2.2⟩
      · have hPm := (hL_mem P).mp hPL
        exact ⟨P, hPm, (conv P).first, (hconv_spec P hPm).2.2.2.2.symm⟩
    · rintro ⟨P, hPm, b, hvb⟩
      have hPL := (hL_mem P).mpr hPm
      rcases (hconv_spec P hPm).2.2.2.2.ends_eq (S.toGMSociety hS) hvb with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨P, hPL, Or.inl h1⟩
      · exact ⟨P, hPL, Or.inr h1⟩
  have hends_memΩ : ∀ z ∈ T.ends, z ∈ S.sites := by
    intro z hz
    have : z ∈ (S.toGMSociety hS).transactionEnds P_set := hends_eq ▸ hz
    rcases this with ⟨_, _, _, h⟩
    exact h.2.2.1
  have htr : (S.toGMSociety hS).IsTransaction P_set := ⟨A, B, ⟨hω, hdisj⟩, hfence, hAB⟩
  have hcr_iff : T.IsCrooked S.sites ↔ (S.toGMSociety hS).IsCrookedTransaction P_set := by
    unfold Transaction.IsCrooked GraphMinor.GM09.Society.IsCrookedTransaction
    constructor
    · intro hcr
      refine ⟨htr, fun P hPm hper => ?_⟩
      have he := (hconv_spec P hPm).2.2.2.2
      rw [he.isPeripheralIn_iff (S.toGMSociety hS) hPm, ← hends_eq] at hper
      exact hcr (conv P) (List.mem_map.mpr ⟨P, (hL_mem P).mpr hPm, rfl⟩)
        ((consecutiveIn_iff_disjoint_interval hS.2.1 hends_memΩ he.2.2.1 he.2.2.2 he.2.1).mpr hper)
    · intro ⟨_, hnp⟩ Q hQ hconsec
      rcases List.mem_map.mp hQ with ⟨P, hPL, rfl⟩
      have hPm := (hL_mem P).mp hPL
      have he := (hconv_spec P hPm).2.2.2.2
      apply hnp P hPm
      rw [he.isPeripheralIn_iff (S.toGMSociety hS) hPm, ← hends_eq]
      exact (consecutiveIn_iff_disjoint_interval hS.2.1 hends_memΩ he.2.2.1 he.2.2.2 he.2.1).mp hconsec
  refine ⟨T, hT_imp, hT_len, hends_eq, hcr_iff, ?_⟩
  intro hno_int
  refine ⟨fun Q hQ => ?_, hT_imp.2.1, hT_imp.2.2⟩
  rcases List.mem_map.mp hQ with ⟨P, hPL, rfl⟩
  have hPm := (hL_mem P).mp hPL
  have hs := hconv_spec P hPm
  refine ⟨hs.1, fun v hv hvΩ => ?_⟩
  have hfl : (conv P).first ≠ (conv P).last := hs.2.2.2.2.2.1
  have hvin := (mem_inner_iff hs.1.1 hs.1.2.1 hfl).mp hv
  have hvV : v ∈ P.vertexSet := hs.2.1 ▸ hvin.1
  have hvnotend : v ∉ GraphMinor.GM09.pathEnds (S.toGMSociety hS).G P := by
    rintro ⟨w, hvw⟩
    rcases hs.2.2.2.2.1.ends_eq hvw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hvin.2.1 h1
    · exact hvin.2.2 h1
  exact Set.disjoint_left.mp (hno_int P hPm) ⟨hvV, hvnotend⟩ hvΩ

end TransactionBridge

section SimpleShadowBridge

end SimpleShadowBridge

/-! ## Part (b.3): Invoking `GraphMinor.GM09.theorem_6_1` -/

section Theorem61Bridge

/-- Direct application of `GraphMinor.GM09.theorem_6_1` via the combinatorial bridge:
any valid society satisfying `FourNeighbour` with `u ≥ 4` and no improper crooked transaction
of order `u` has `GM09` sophistication at most `3 * u + 7`. -/
public theorem hasSophisticationLE_of_fourNeighbour_no_improper_crooked
    {S : Society} (hS : S.IsValid) (h4 : S.FourNeighbour) {u : ℕ} (hu : 4 ≤ u)
    (hno : ∀ T : Transaction, T.IsImproperTransaction S → T.IsCrooked S.sites →
      T.paths.length ≠ u) :
    (S.toGMSociety hS).HasSophisticationLE (3 * u + 7) := by
  refine (GraphMinor.GM09.theorem_6_1 (by wr_omega : 2 ≤ u) (by wr_omega : u ≠ 3)
    (h4.isKConnected_three hS) (h4.isInternallyKConnected_four hS) ?_).1
  intro P_set hcr hcard
  obtain ⟨T, hT, hlen, -, hcr_iff, -⟩ := gmTransaction_exists_improper hS hcr.1
  exact hno T hT (hcr_iff.mpr hcr) (hlen.trans hcard)

end Theorem61Bridge

end MinorDecomp
