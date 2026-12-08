module

public import MinorDecomp.Nest.InnerCrop
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Map cycle-equivalence and piece-path chord-match lemmas (`ChildMapLemmas`)

Reusable `Map` / `NodeMap` cycle lemmas and the piece-path chord-matching utility shared by
`ChildCylinder`, `Lemma107Planar`, `Lemma107Crosscap`, `Lemma107Handle`, and `Lemma108`:

1. `Map.onCycle_iff_of_subset_eq_len`, `Map.sameFaceSide_iff_of_onCycle_iff`,
   `NodeMap.sameFaceSide_of_sameVertex_not_onCycle`, `NodeMap.cycle_length_eq_filter_nodes`.
2. `PieceChordMatch` and `cycle_chord_match_of_pieces`: converts piece-path chord matches
   (2-piece planar, 4-piece crosscap, or 8-piece handle) into the cyclic-consecutive chord match
   required by `buildChildCylinder`.
-/

namespace MinorDecomp

/-! ## 1. `OnCycle` / `SameFaceSide` helpers -/

public section

/-- If two simple cycles `Γ₁, Γ₂` in a closed map `M` have the same length and every flag of `Γ₁`
lies on `Γ₂`, then `OnCycle Γ₁` and `OnCycle Γ₂` are identical predicates. -/
theorem Map.onCycle_iff_of_subset_eq_len {M : Map}
    {Γ₁ Γ₂ : List (Fin M.F)} (h₁ : M.IsCycle Γ₁)
    (hlen : Γ₁.length = Γ₂.length)
    (hsub : ∀ c ∈ Γ₁, M.OnCycle Γ₂ c) :
    ∀ z : Fin M.F, M.OnCycle Γ₁ z ↔ M.OnCycle Γ₂ z := by
  classical
  have hex : ∀ i : Fin Γ₁.length, ∃ j : Fin Γ₂.length, M.SameEdge Γ₂[j] Γ₁[i] := fun i => by
    obtain ⟨d, hd, hse⟩ := hsub Γ₁[i] (List.getElem_mem i.2)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    exact ⟨⟨j, hj⟩, hse⟩
  let f : Fin Γ₁.length → Fin Γ₂.length := fun i => (hex i).choose
  have hf_se : ∀ i : Fin Γ₁.length, M.SameEdge Γ₂[f i] Γ₁[i] := fun i => (hex i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    have hΓ2 : Γ₂[f i₁] = Γ₂[f i₂] := congrArg (fun j : Fin Γ₂.length => Γ₂[j]) heq
    exact h₁.2.2.1 i₁ i₂ hne ((hf_se i₁).symm.trans (hΓ2 ▸ hf_se i₂))
  let g : Fin Γ₁.length → Fin Γ₁.length := fun i => (finCongr hlen).symm (f i)
  have hg_inj : Function.Injective g := (finCongr hlen).symm.injective.comp hf_inj
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  have hf_surj : Function.Surjective f := fun j => by
    obtain ⟨i, hi⟩ := hg_surj ((finCongr hlen).symm j)
    exact ⟨i, (finCongr hlen).symm.injective hi⟩
  intro z
  constructor
  · rintro ⟨c, hc, hse⟩
    obtain ⟨d, hd, hcd⟩ := hsub c hc
    exact ⟨d, hd, hcd.trans hse⟩
  · rintro ⟨d, hd, hse⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨i, hi⟩ := hf_surj ⟨j, hj⟩
    refine ⟨Γ₁[i], List.getElem_mem i.2, ?_⟩
    have hΓ2 : Γ₂[f i] = Γ₂[j]'hj := congrArg (fun q : Fin Γ₂.length => Γ₂[q]) hi
    exact (hf_se i).symm.trans (hΓ2.symm ▸ hse)

/-- Equal `OnCycle` predicates give identical `SameFaceSide` relations. -/
theorem Map.sameFaceSide_iff_of_onCycle_iff {M : Map} {Γ₁ Γ₂ : List (Fin M.F)}
    (hiff : ∀ z : Fin M.F, M.OnCycle Γ₁ z ↔ M.OnCycle Γ₂ z) :
    ∀ a b : Fin M.F, M.SameFaceSide Γ₁ a b ↔ M.SameFaceSide Γ₂ a b := by
  intro a b
  constructor
  · intro h
    exact h.mono fun _ _ step => by
      rcases step with hf | ⟨rfl, hnot⟩
      · exact Or.inl hf
      · exact Or.inr ⟨rfl, fun h2 => hnot ((hiff _).mpr h2)⟩
  · intro h
    exact h.mono fun _ _ step => by
      rcases step with hf | ⟨rfl, hnot⟩
      · exact Or.inl hf
      · exact Or.inr ⟨rfl, fun h1 => hnot ((hiff _).mp h1)⟩

/-- Around any labeled node `v` not lying on a simple cycle `Γ`, all flags carrying label `v` lie
on the same `SameFaceSide` of `Γ`. -/
theorem NodeMap.sameFaceSide_of_sameVertex_not_onCycle {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {v : ℕ}
    (hnot : ∀ c ∈ Γ, M.lab c ≠ some v)
    {a b : Fin M.F} (ha : M.lab a = some v) (hb : M.lab b = some v) :
    M.SameFaceSide Γ a b := by
  have hsv : M.SameVertex a b := hM.2.2 a b v ha hb
  have hnot_on : ∀ z : Fin M.F, M.lab z = some v → ¬ M.OnCycle Γ z := by
    rintro z hlz ⟨c, hc, hse⟩
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
    · exact hnot c hc (h ▸ hlz)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnext := hM.lab_eq_of_sameVertex (hΓ.2.2.2 ⟨k, hk⟩)
      exact hnot _ (List.getElem_mem (Nat.mod_lt _ hΓ.1)) (hnext.symm.trans (h ▸ hlz))
    · exact hnot c hc ((hM.2.1 c).2.symm.trans (h ▸ hlz))
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have ht02 : M.lab (M.t0 (M.t2 (Γ[k]'hk))) = M.lab (M.t0 (Γ[k]'hk)) := by
        rw [hM.1.t0_t2]; exact (hM.2.1 (M.t0 (Γ[k]'hk))).2
      have hnext := hM.lab_eq_of_sameVertex (hΓ.2.2.2 ⟨k, hk⟩)
      exact hnot _ (List.getElem_mem (Nat.mod_lt _ hΓ.1)) (hnext.symm.trans (ht02.symm.trans (h ▸ hlz)))
  have hgen : ∀ x y : Fin M.F, Relation.EqvGen M.vStep x y →
      M.lab x = some v → M.SameFaceSide Γ x y := by
    intro x y hxy
    induction hxy with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm p q hpq ih =>
      intro hq
      have hp : M.lab p = some v := (hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr hpq)).trans hq
      exact Relation.EqvGen.symm _ _ (ih hp)
    | trans p q r hpq hqr ih1 ih2 =>
      intro hp
      have hq : M.lab q = some v := (hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr hpq)).symm.trans hp
      exact Relation.EqvGen.trans _ _ _ (ih1 hp) (ih2 hq)
    | rel p q hpq =>
      intro hp
      rcases hpq with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on p hp⟩)
  exact hgen a b (Map.sameVertex_iff_eqvGen.mp hsv) ha

/-- If a simple cycle `Γ` in a valid `NodeMap` `M` carries a `some` label at every flag and its
label set equals `{v ∈ vs | M.IsNode v}` for a duplicate-free list `vs`, then `Γ.length` equals
the number of `M`-nodes in `vs`. -/
theorem NodeMap.cycle_length_eq_filter_nodes {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ)
    (hlab_some : ∀ c ∈ Γ, ∃ v, M.lab c = some v)
    {vs : List ℕ} (hvs_nd : vs.Nodup)
    (hmem : ∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ vs ∧ M.IsNode v) :
    letI := Classical.decPred M.IsNode
    Γ.length = (vs.filter fun v => decide (M.IsNode v)).length := by
  classical
  let L₁ : List ℕ := Γ.map fun c => (M.lab c).getD 0
  let L₂ : List ℕ := vs.filter fun v => decide (M.IsNode v)
  have hL₁_nd : L₁.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi : i.1 < Γ.length := by simpa [L₁] using i.2
    have hj : j.1 < Γ.length := by simpa [L₁] using j.2
    obtain ⟨vi, hvi⟩ := hlab_some (Γ[i.1]'hi) (List.getElem_mem hi)
    obtain ⟨vj, hvj⟩ := hlab_some (Γ[j.1]'hj) (List.getElem_mem hj)
    have hveq : vi = vj := by
      have h1 : L₁[i.1]'i.2 = vi := by simp [L₁, hvi]
      have h2 : L₁[j.1]'j.2 = vj := by simp [L₁, hvj]
      exact h1.symm.trans (heq.trans h2)
    have hsv : M.SameVertex (Γ[i.1]'hi) (Γ[j.1]'hj) := hM.2.2 _ _ vi hvi (hveq ▸ hvj)
    by_contra hne
    exact hΓ.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (Fin.mk.inj h))) hsv
  have hL₂_nd : L₂.Nodup := hvs_nd.filter _
  have hfin_eq : L₁.toFinset = L₂.toFinset := by
    ext v
    simp only [List.mem_toFinset, L₁, L₂, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rw [← hmem v]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨w, hw⟩ := hlab_some c hc
      exact ⟨c, hc, by rw [hw]; rfl⟩
    · rintro ⟨c, hc, hlc⟩
      exact ⟨c, hc, by rw [hlc]; rfl⟩
  have hcard : L₁.toFinset.card = L₂.toFinset.card := congrArg Finset.card hfin_eq
  rw [List.toFinset_card_of_nodup hL₁_nd, List.toFinset_card_of_nodup hL₂_nd] at hcard
  simpa [L₁] using hcard

end

public section

/-- A cycle `D` is covered by simple piece paths whose consecutive `M`-node segments map onto a
traced cycle `Γ` via `CellRefinement.chord`. Shared by 2-piece planar, 4-piece crosscap, and
8-piece handle face cycles. -/
@[expose] def PieceChordMatch (G : Graph) (M : NodeMap) (cs : List Cell)
    (refs : ∀ k : Fin cs.length, CellRefinement M cs[k]) (D : Cycle) (Γ : List (Fin M.F)) : Prop :=
  ∀ e ∈ D.edges, ∃ P : Path,
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    e ∈ P.edges ∧
    (∀ v ∈ P.verts, v ∈ D.verts) ∧
    (∀ e' ∈ P.edges, e' ∈ D.edges) ∧
    M.IsNode P.first ∧ M.IsNode P.last ∧
    ∀ (p q : ℕ) (hp : p < q) (hq : q < P.verts.length) (he : p < P.edges.length),
      M.IsNode (P.verts[p]'(by omega)) → M.IsNode (P.verts[q]'hq) →
      (∀ t (_ht : p < t) (_htq : t < q), ¬ M.IsNode (P.verts[t]'(by omega))) →
      ∀ (k : Fin cs.length), P.edges[p]'he ∈ cs[k].edges →
        M.OnCycle Γ ((refs k).chord (P.verts[p]'(by omega)) (P.verts[q]'hq))

/-- Converts a piece-path chord match (`PieceChordMatch`) on a simple cycle `D` into the
cyclic-consecutive chord match required by `buildChildCylinder`. -/
theorem cycle_chord_match_of_pieces {G : Graph} {M : NodeMap} (_hM : M.IsValid)
    {cs : List Cell} (refs : ∀ k : Fin cs.length, CellRefinement M cs[k])
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ k : Fin cs.length, e ∈ cs[k].edges ∧ ∀ k' : Fin cs.length, e ∈ cs[k'].edges → k' = k)
    (hcells_node_port : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_shared : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ c ∈ cs, e ∈ c.edges)
    {Γ : List (Fin M.F)} (hpieces : PieceChordMatch G M cs refs D Γ) :
    ∀ (a b : Fin D.verts.length), a ≠ b →
      M.IsNode D.verts[a] → M.IsNode D.verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
        ¬ M.IsNode (D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ hD.1))) →
      ∀ (k : Fin cs.length), D.edges[a.1]'(hD.2.1.symm ▸ a.2) ∈ cs[k].edges →
        M.OnCycle Γ ((refs k).chord D.verts[a] D.verts[b]) := by
  classical
  have hjoins_other : ∀ {pe : ℕ × ℕ} {u v w : ℕ}, Joins pe u v → Joins pe u w → v = w := by
    rintro ⟨x, y⟩ u v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h2
    · exact h2.trans h1
    · exact h1.trans h2
    · exact h1
  have hD_inc : ∀ (idx : Fin D.verts.length) (e : ℕ) (he : e ∈ D.edges) (hlt : e < G.m),
      ((G.edge ⟨e, hlt⟩).1 = D.verts[idx] ∨ (G.edge ⟨e, hlt⟩).2 = D.verts[idx]) →
      e = D.edges[idx.1]'(hD.2.1.symm ▸ idx.2) ∨
      e = D.edges[(idx.1 + D.verts.length - 1) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1) := by
    intro idx e he hlt hinc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hjv : j < D.verts.length := hD.2.1 ▸ hj
    have hJ := hD.edge_joins ⟨j, hj⟩
    have he_eq : G.edge ⟨D.edges[j]'hj, hlt⟩ = G.edge ⟨D.edges[(⟨j, hj⟩ : Fin D.edges.length)], hD.edge_lt ⟨j, hj⟩⟩ := rfl
    rw [he_eq] at hinc
    have hmem : D.verts[idx] = D.verts[j]'hjv ∨ D.verts[idx] = D.verts[(j + 1) % D.verts.length]'(Nat.mod_lt _ hD.1) := by
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc with h | h
      · exact Or.inl (h.symm.trans h1)
      · exact Or.inr (h.symm.trans h2)
      · exact Or.inr (h.symm.trans h1)
      · exact Or.inl (h.symm.trans h2)
    rcases hmem with h1 | h2
    · left
      have hidx_j : idx.1 = j := (List.Nodup.getElem_inj_iff hD.2.2.1).mp h1
      congr 1; exact hidx_j.symm
    · right
      have hidx_j1 : idx.1 = (j + 1) % D.verts.length := (List.Nodup.getElem_inj_iff hD.2.2.1).mp h2
      have hj_eq : j = (idx.1 + D.verts.length - 1) % D.verts.length := by
        by_cases hj_last : j + 1 = D.verts.length
        · have hidx0 : idx.1 = 0 := by rw [hidx_j1, hj_last, Nat.mod_self]
          rw [hidx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hidx_s : idx.1 = j + 1 := by rw [hidx_j1, Nat.mod_eq_of_lt (by omega)]
          rw [hidx_s, show j + 1 + D.verts.length - 1 = j + D.verts.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hjv]
      congr 1
  intro a b hab ha_n hb_n hmid k hea_k
  let L := D.verts.length
  have hL : 0 < L := hD.1
  let e_a := D.edges[a.1]'(hD.2.1.symm ▸ a.2)
  obtain ⟨P, hP, hea_P, hPv_sub, hPe_sub, hPf_n, hPl_n, hseg_P⟩ := hpieces e_a (List.getElem_mem _)
  obtain ⟨r, hr_e, hr_eq⟩ := List.mem_iff_getElem.mp hea_P
  have hP_el : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hr_v : r + 1 < P.verts.length := by omega
  have hP_len_le : P.verts.length ≤ L := by
    have hsub : P.verts.toFinset ⊆ D.verts.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hPv_sub v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hP.2.1, List.toFinset_card_of_nodup hD.2.2.1] at hcard
  -- Largest `p ≤ r` with `M.IsNode P.verts[p]`, smallest `q > r` with `M.IsNode P.verts[q]`.
  let S_lo : Finset ℕ := (Finset.range (r + 1)).filter fun t =>
    ∃ ht : t < P.verts.length, M.IsNode (P.verts[t]'ht)
  have h0_lo : 0 ∈ S_lo := by
    simp only [S_lo, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    have hf : P.verts[0]'(by omega) = P.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hf.symm ▸ hPf_n
  let p := S_lo.max' ⟨0, h0_lo⟩
  have hp_mem : p ∈ S_lo := Finset.max'_mem S_lo ⟨0, h0_lo⟩
  have hp_le_r : p ≤ r := by
    have := (Finset.mem_filter.mp hp_mem).1; rw [Finset.mem_range] at this; omega
  have hp_lt : p < P.verts.length := by omega
  have hp_n : M.IsNode (P.verts[p]'hp_lt) := (Finset.mem_filter.mp hp_mem).2.2
  let S_hi : Finset ℕ := (Finset.range P.verts.length).filter fun t =>
    r < t ∧ ∃ ht : t < P.verts.length, M.IsNode (P.verts[t]'ht)
  have hlast_hi : P.verts.length - 1 ∈ S_hi := by
    simp only [S_hi, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hl : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hl.symm ▸ hPl_n
  let q := S_hi.min' ⟨P.verts.length - 1, hlast_hi⟩
  have hq_mem : q ∈ S_hi := Finset.min'_mem S_hi ⟨P.verts.length - 1, hlast_hi⟩
  have hr_lt_q : r < q := (Finset.mem_filter.mp hq_mem).2.1
  have hq_lt : q < P.verts.length := (Finset.mem_filter.mp hq_mem).2.2.1
  have hq_n : M.IsNode (P.verts[q]'hq_lt) := (Finset.mem_filter.mp hq_mem).2.2.2
  have hP_mid : ∀ t (ht1 : p < t) (ht2 : t < q), ¬ M.IsNode (P.verts[t]'(by omega)) := by
    intro t ht1 ht2 hn
    by_cases htr : t ≤ r
    · have ht_lo : t ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hn⟩
      have := Finset.le_max' S_lo t ht_lo; omega
    · have ht_hi : t ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hn⟩
      have := Finset.min'_le S_hi t ht_hi; omega
  -- All edges `P.edges[t]` for `p ≤ t < q` belong to cell `cs[k]`.
  have hcell_step : ∀ t (ht : t + 1 < q) (hp_t : p ≤ t),
      ∀ k₁ k₂ : Fin cs.length, P.edges[t]'(by omega) ∈ cs[k₁].edges →
        P.edges[t + 1]'(by omega) ∈ cs[k₂].edges → k₁ = k₂ := by
    intro t ht hp_t k₁ k₂ h1 h2
    by_contra hne
    obtain ⟨hlt1, h1v1, h1v2⟩ := hcells_edges _ (List.getElem_mem k₁.2) _ h1
    obtain ⟨hlt2, h2v1, h2v2⟩ := hcells_edges _ (List.getElem_mem k₂.2) _ h2
    obtain ⟨_, _, hJ1⟩ := hP.2.2.2.2 ⟨t, by omega⟩
    obtain ⟨_, _, hJ2⟩ := hP.2.2.2.2 ⟨t + 1, by omega⟩
    simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : t + 1 < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : t + 1 + 1 < P.verts.length)] at hJ1 hJ2
    have hv1 : P.verts[t + 1]'(by omega) ∈ cs[k₁].verts := by
      rcases hJ1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h ▸ h1v2; exact h ▸ h1v1]
    have hv2 : P.verts[t + 1]'(by omega) ∈ cs[k₂].verts := by
      rcases hJ2 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ h2v1; exact h ▸ h2v2]
    exact hP_mid (t + 1) (by omega) ht (hcells_shared k₁ k₂ hne _ hv1 hv2)
  have hcell_all : ∀ t (ht1 : p ≤ t) (ht2 : t < q), P.edges[t]'(by omega) ∈ cs[k].edges := by
    have hdown : ∀ d t (hpt : p ≤ t) (htr : t + d = r), P.edges[t]'(by omega) ∈ cs[k].edges := by
      intro d; induction d with
      | zero =>
        intro t _ htr
        have hteq : t = r := by omega
        have heq_e : P.edges[t]'(by omega) = e_a := (by congr 1 : P.edges[t]'(by omega) = P.edges[r]'hr_e).trans hr_eq
        exact heq_e.symm ▸ hea_k
      | succ d ih =>
        intro t hpt htr
        have hsucc := ih (t + 1) (by omega) (by omega)
        obtain ⟨k', hk', _⟩ := hcells_cov _ (hD_cov _ (hPe_sub _ (List.getElem_mem (by omega : t < P.edges.length))))
        have hkeq := hcell_step t (by omega) hpt k' k hk' hsucc
        exact (congrArg (fun j : Fin cs.length => cs[j].edges) hkeq) ▸ hk'
    have hup : ∀ d (hlt : r + d < q), P.edges[r + d]'(by omega) ∈ cs[k].edges := by
      intro d; induction d with
      | zero =>
        intro _
        have heq_e : P.edges[r + 0]'(by omega) = e_a := (by congr 1 : P.edges[r + 0]'(by omega) = P.edges[r]'hr_e).trans hr_eq
        exact heq_e.symm ▸ hea_k
      | succ d ih =>
        intro hlt
        have hprev := ih (by omega)
        obtain ⟨k', hk', _⟩ := hcells_cov _ (hD_cov _ (hPe_sub _ (List.getElem_mem (by omega : r + d + 1 < P.edges.length))))
        have hkeq := hcell_step (r + d) hlt (by omega) k k' hprev hk'
        exact (congrArg (fun j : Fin cs.length => cs[j].edges) hkeq.symm) ▸ hk'
    intro t ht1 ht2
    by_cases htr : t ≤ r
    · exact hdown (r - t) t ht1 (by omega)
    · have := hup (t - r) (by omega); exact (show P.edges[r + (t - r)]'(by omega) = P.edges[t]'(by omega) by congr 1; omega) ▸ this
  have hon_pq : M.OnCycle Γ ((refs k).chord (P.verts[p]'hp_lt) (P.verts[q]'hq_lt)) :=
    hseg_P p q (by omega) hq_lt (by omega) hp_n hq_n hP_mid k (hcell_all p (le_refl p) (by omega))
  -- Also `P.verts[p]` and `P.verts[q]` are terminals of `cs[k]`.
  have hp_port : P.verts[p]'hp_lt ∈ cs[k].ports := by
    obtain ⟨hlt, hv1, hv2⟩ := hcells_edges _ (List.getElem_mem k.2) _ (hcell_all p (le_refl p) (by omega))
    obtain ⟨_, _, hJ⟩ := hP.2.2.2.2 ⟨p, by omega⟩
    simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ hp_lt] at hJ
    exact hcells_node_port _ (List.getElem_mem k.2) _ (by rcases hJ with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact h ▸ hv1; exact h ▸ hv2]) hp_n
  have hq_port : P.verts[q]'hq_lt ∈ cs[k].ports := by
    obtain ⟨hlt, hv1, hv2⟩ := hcells_edges _ (List.getElem_mem k.2) _ (hcell_all (q - 1) (by omega) (by omega))
    obtain ⟨_, _, hJ⟩ := hP.2.2.2.2 ⟨q - 1, by omega⟩
    simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ (by omega : q - 1 + 1 < P.verts.length)] at hJ
    have hqe : P.verts[q - 1 + 1]'(by omega) = P.verts[q]'hq_lt := by congr 1; omega
    rw [hqe] at hJ
    exact hcells_node_port _ (List.getElem_mem k.2) _ (by rcases hJ with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h ▸ hv2; exact h ▸ hv1]) hq_n
  -- Identify `D.verts[a]` with `P.verts[p]` or `P.verts[q]`, then walk `q - p` steps along `D`.
  let dist := if a.1 < b.1 then b.1 - a.1 else b.1 + L - a.1
  have hdist_pos : 0 < dist := by dsimp only [dist]; split_ifs <;> omega
  have hdist_lt : dist < L := by dsimp only [dist]; split_ifs <;> omega
  have ha_dist_b : (a.1 + dist) % L = b.1 := by
    dsimp only [dist]; split_ifs with h
    · rw [show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
    · rw [show a.1 + (b.1 + L - a.1) = b.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  have hP_e_ne : ∀ t (ht : t + 1 < P.edges.length), P.edges[t]'(by omega) ≠ P.edges[t + 1]'ht := by
    intro t ht heq
    obtain ⟨hlt1, _, hJ1⟩ := hP.2.2.2.2 ⟨t, by omega⟩
    obtain ⟨hlt2, _, hJ2⟩ := hP.2.2.2.2 ⟨t + 1, ht⟩
    have hJ2' : Joins (G.edge ⟨P.edges[t]'(by omega), hlt1⟩)
        (P.verts.getD (t + 1) 0) (P.verts.getD (t + 2) 0) := by
      have : G.edge ⟨P.edges[t]'(by omega), hlt1⟩ = G.edge ⟨P.edges[t + 1]'ht, hlt2⟩ := by
        congr 1; exact Fin.ext heq
      rw [this]; exact hJ2
    have hveq : P.verts.getD t 0 = P.verts.getD (t + 2) 0 := hjoins_other hJ1.symm hJ2'
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hveq
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp hveq; omega
  have hJr : Joins (G.edge ⟨e_a, hD.edge_lt ⟨a.1, hD.2.1.symm ▸ a.2⟩⟩)
      (P.verts[r]'(by omega)) (P.verts[r + 1]'hr_v) := by
    obtain ⟨hlt_r, _, hJ⟩ := hP.2.2.2.2 ⟨r, hr_e⟩
    have heq : G.edge ⟨e_a, hD.edge_lt ⟨a.1, hD.2.1.symm ▸ a.2⟩⟩ = G.edge ⟨P.edges[r]'hr_e, hlt_r⟩ := by
      congr 1; exact Fin.ext hr_eq.symm
    rw [heq]
    rw [List.getD_eq_getElem _ _ (by omega : r < P.verts.length), List.getD_eq_getElem _ _ hr_v] at hJ
    exact hJ
  have hJa : Joins (G.edge ⟨e_a, hD.edge_lt ⟨a.1, hD.2.1.symm ▸ a.2⟩⟩)
      D.verts[a] (D.verts[(a.1 + 1) % L]'(Nat.mod_lt _ hL)) := hD.edge_joins ⟨a.1, hD.2.1.symm ▸ a.2⟩
  have ha_cases : D.verts[a] = P.verts[r]'(by omega) ∨ D.verts[a] = P.verts[r + 1]'hr_v := by
    rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hJr with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (h1.symm.trans h3)
    · exact Or.inr (h1.symm.trans h3)
    · exact Or.inr (h2.symm.trans h4)
    · exact Or.inl (h2.symm.trans h4)
  rcases ha_cases with ha_eq | ha_eq
  · -- Case 1: `D.verts[a] = P.verts[r]`, forcing `r = p` and walking forward to `P.verts[q]`.
    have hrp : r = p := by
      by_contra hne
      exact hP_mid r (by omega) hr_lt_q (ha_eq ▸ ha_n)
    have hwalk : ∀ d (hd : d ≤ q - p),
        D.verts[(a.1 + d) % L]'(Nat.mod_lt _ hL) = P.verts[p + d]'(by omega) ∧
        ∀ hdl : d < q - p, D.edges[(a.1 + d) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hL) = P.edges[p + d]'(by omega) := by
      intro d; induction d with
      | zero =>
        intro _
        have ha0 : (a.1 + 0) % L = a.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt a.2]
        refine ⟨?_, fun _ => ?_⟩
        · exact (show D.verts[(a.1 + 0) % L]'(Nat.mod_lt _ hL) = D.verts[a] by congr 1).trans
            (ha_eq.trans (by congr 1))
        · exact (show D.edges[(a.1 + 0) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hL) = e_a by congr 1).trans
            (hr_eq.symm.trans (by congr 1))
      | succ d ih =>
        intro hd
        obtain ⟨hv_prev, he_prev_fn⟩ := ih (by omega)
        have he_prev := he_prev_fn (by omega)
        have hJ_D := hD.edge_joins ⟨(a.1 + d) % L, hD.2.1.symm ▸ Nat.mod_lt _ hL⟩
        obtain ⟨hlt_P, _, hJ_P⟩ := hP.2.2.2.2 ⟨p + d, by omega⟩
        simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ (by omega : p + d < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : p + d + 1 < P.verts.length)] at hJ_P
        have hJ_D' : Joins (G.edge ⟨P.edges[p + d]'(by omega), hlt_P⟩)
            (P.verts[p + d]'(by omega)) (D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL)) := by
          have hmod : ((a.1 + d) % L + 1) % L = (a.1 + (d + 1)) % L := by
            rw [Nat.mod_add_mod]; congr 1
          have heq_e : G.edge ⟨P.edges[p + d]'(by omega), hlt_P⟩ =
              G.edge ⟨D.edges[(a.1 + d) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hL), hD.edge_lt ⟨(a.1 + d) % L, hD.2.1.symm ▸ Nat.mod_lt _ hL⟩⟩ := by
            congr 1; exact Fin.ext he_prev.symm
          rw [heq_e, ← hv_prev]
          exact (show D.verts[((a.1 + d) % L + 1) % D.verts.length]'(Nat.mod_lt _ hL) =
            D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) by simp only [show D.verts.length = L from rfl, hmod]) ▸ hJ_D
        have hv_cur : D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) = P.verts[p + (d + 1)]'(by omega) :=
          hjoins_other hJ_D' hJ_P
        refine ⟨hv_cur, fun hdl => ?_⟩
        obtain ⟨hlt_next, _, hJ_next⟩ := hP.2.2.2.2 ⟨p + (d + 1), by omega⟩
        simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ (by omega : p + (d + 1) < P.verts.length)] at hJ_next
        have hinc : (G.edge ⟨P.edges[p + (d + 1)]'(by omega), hlt_next⟩).1 = D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) ∨
            (G.edge ⟨P.edges[p + (d + 1)]'(by omega), hlt_next⟩).2 = D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) := by
          rw [hv_cur]; rcases hJ_next with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
        rcases hD_inc ⟨(a.1 + (d + 1)) % L, Nat.mod_lt _ hL⟩ _ (hPe_sub _ (List.getElem_mem _)) hlt_next hinc with h1 | h2
        · exact h1.symm
        · have hprev_mod : ((a.1 + (d + 1)) % L + L - 1) % L = (a.1 + d) % L := by
            have hlt_cur : (a.1 + (d + 1)) % L < L := Nat.mod_lt _ hL
            by_cases h0 : (a.1 + (d + 1)) % L = 0
            · rw [h0, Nat.zero_add]
              have hd1 : (a.1 + d + 1) % L = 0 := by simpa [Nat.add_assoc] using h0
              have : (a.1 + d) % L = L - 1 := by
                have hlt' : (a.1 + d) % L < L := Nat.mod_lt _ hL
                have h2 : ((a.1 + d) % L + 1) % L = 0 := by rw [Nat.mod_add_mod]; exact hd1
                by_contra hne
                have : ((a.1 + d) % L + 1) % L = (a.1 + d) % L + 1 := Nat.mod_eq_of_lt (by omega)
                omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            · have hpos : 0 < (a.1 + (d + 1)) % L := Nat.pos_of_ne_zero h0
              have : ((a.1 + (d + 1)) % L + L - 1) % L = (a.1 + (d + 1)) % L - 1 := by
                rw [show (a.1 + (d + 1)) % L + L - 1 = ((a.1 + (d + 1)) % L - 1) + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [this]
              have h2 : ((a.1 + d) % L + 1) % L = (a.1 + (d + 1)) % L := by rw [Nat.mod_add_mod]; congr 1
              have hlt' : (a.1 + d) % L < L := Nat.mod_lt _ hL
              by_cases hl : (a.1 + d) % L + 1 = L
              · rw [hl, Nat.mod_self] at h2; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          have heq_prev : P.edges[p + (d + 1)]'(by omega) = P.edges[p + d]'(by omega) := by
            rw [h2, ← he_prev]; congr 1
          exact (hP_e_ne (p + d) (by omega) heq_prev.symm).elim
    have hqp_eq : q - p = dist := by
      rcases lt_trichotomy (q - p) dist with hlt | heq | hgt
      · exfalso
        have hvq := (hwalk (q - p) (le_refl _)).1
        have hq_v : P.verts[p + (q - p)]'(by omega) = P.verts[q]'hq_lt := by congr 1; omega
        exact hmid (q - p) (by omega) hlt ((hvq.trans hq_v).symm ▸ hq_n)
      · exact heq
      · exfalso
        have hvd := (hwalk dist (le_of_lt hgt)).1
        have hdb : D.verts[(a.1 + dist) % L]'(Nat.mod_lt _ hL) = D.verts[b] := by congr 1
        exact hP_mid (p + dist) (by omega) (by omega) ((hdb.symm.trans hvd) ▸ hb_n)
    have hb_eq : D.verts[b] = P.verts[q]'hq_lt := by
      have hvq := (hwalk (q - p) (le_refl _)).1
      have hdb : D.verts[(a.1 + (q - p)) % L]'(Nat.mod_lt _ hL) = D.verts[b] := by
        congr 1; rw [hqp_eq, ha_dist_b]
      have hq_v : P.verts[p + (q - p)]'(by omega) = P.verts[q]'hq_lt := by congr 1; omega
      exact hdb.symm.trans (hvq.trans hq_v)
    have ha_eq' : D.verts[a] = P.verts[p]'hp_lt := ha_eq.trans (by congr 1)
    rw [ha_eq', hb_eq]; exact hon_pq
  · -- Case 2: `D.verts[a] = P.verts[r + 1]`, forcing `r + 1 = q` and walking backward to `P.verts[p]`.
    have hrq : r + 1 = q := by
      by_contra hne
      exact hP_mid (r + 1) (by omega) (by omega) (ha_eq ▸ ha_n)
    have hwalk : ∀ d (hd : d ≤ q - p),
        D.verts[(a.1 + d) % L]'(Nat.mod_lt _ hL) = P.verts[q - d]'(by omega) ∧
        ∀ hdl : d < q - p, D.edges[(a.1 + d) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hL) = P.edges[q - 1 - d]'(by omega) := by
      intro d; induction d with
      | zero =>
        intro _
        have ha0 : (a.1 + 0) % L = a.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt a.2]
        refine ⟨?_, fun _ => ?_⟩
        · exact (show D.verts[(a.1 + 0) % L]'(Nat.mod_lt _ hL) = D.verts[a] by congr 1).trans
            (ha_eq.trans (by congr 1))
        · exact (show D.edges[(a.1 + 0) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hL) = e_a by congr 1).trans
            (hr_eq.symm.trans (by congr 1; omega))
      | succ d ih =>
        intro hd
        obtain ⟨hv_prev, he_prev_fn⟩ := ih (by omega)
        have he_prev := he_prev_fn (by omega)
        have hJ_D := hD.edge_joins ⟨(a.1 + d) % L, hD.2.1.symm ▸ Nat.mod_lt _ hL⟩
        obtain ⟨hlt_P, _, hJ_P⟩ := hP.2.2.2.2 ⟨q - 1 - d, by omega⟩
        simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ (by omega : q - 1 - d < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : q - 1 - d + 1 < P.verts.length)] at hJ_P
        have hJ_D' : Joins (G.edge ⟨P.edges[q - 1 - d]'(by omega), hlt_P⟩)
            (P.verts[q - d]'(by omega)) (D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL)) := by
          have hmod : ((a.1 + d) % L + 1) % L = (a.1 + (d + 1)) % L := by
            rw [Nat.mod_add_mod]; congr 1
          have heq_e : G.edge ⟨P.edges[q - 1 - d]'(by omega), hlt_P⟩ =
              G.edge ⟨D.edges[(a.1 + d) % L]'(hD.2.1.symm ▸ Nat.mod_lt _ hL), hD.edge_lt ⟨(a.1 + d) % L, hD.2.1.symm ▸ Nat.mod_lt _ hL⟩⟩ := by
            congr 1; exact Fin.ext he_prev.symm
          rw [heq_e, ← hv_prev]
          exact (show D.verts[((a.1 + d) % L + 1) % D.verts.length]'(Nat.mod_lt _ hL) =
            D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) by simp only [show D.verts.length = L from rfl, hmod]) ▸ hJ_D
        have hv_cur : D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) = P.verts[q - (d + 1)]'(by omega) := by
          have hv1 : P.verts[q - 1 - d + 1]'(by omega) = P.verts[q - d]'(by omega) := by congr 1; omega
          have hv2 : P.verts[q - 1 - d]'(by omega) = P.verts[q - (d + 1)]'(by omega) := by congr 1; omega
          have hJ_P' : Joins (G.edge ⟨P.edges[q - 1 - d]'(by omega), hlt_P⟩)
              (P.verts[q - d]'(by omega)) (P.verts[q - (d + 1)]'(by omega)) := hv1 ▸ hv2 ▸ hJ_P.symm
          exact hjoins_other hJ_D' hJ_P'
        refine ⟨hv_cur, fun hdl => ?_⟩
        obtain ⟨hlt_next, _, hJ_next⟩ := hP.2.2.2.2 ⟨q - 1 - (d + 1), by omega⟩
        simp only [Fin.getElem_fin, List.getD_eq_getElem _ _ (by omega : q - 1 - (d + 1) + 1 < P.verts.length)] at hJ_next
        have hinc : (G.edge ⟨P.edges[q - 1 - (d + 1)]'(by omega), hlt_next⟩).1 = D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) ∨
            (G.edge ⟨P.edges[q - 1 - (d + 1)]'(by omega), hlt_next⟩).2 = D.verts[(a.1 + (d + 1)) % L]'(Nat.mod_lt _ hL) := by
          rw [hv_cur]
          have hv_n : P.verts[q - 1 - (d + 1) + 1]'(by omega) = P.verts[q - (d + 1)]'(by omega) := by congr 1; omega
          have hJ_n' : Joins (G.edge ⟨P.edges[q - 1 - (d + 1)]'(by omega), hlt_next⟩)
              (P.verts.getD (q - 1 - (d + 1)) 0) (P.verts[q - (d + 1)]'(by omega)) := hv_n ▸ hJ_next
          rcases hJ_n' with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
        rcases hD_inc ⟨(a.1 + (d + 1)) % L, Nat.mod_lt _ hL⟩ _ (hPe_sub _ (List.getElem_mem _)) hlt_next hinc with h1 | h2
        · exact h1.symm
        · have hprev_mod : ((a.1 + (d + 1)) % L + L - 1) % L = (a.1 + d) % L := by
            have hlt_cur : (a.1 + (d + 1)) % L < L := Nat.mod_lt _ hL
            by_cases h0 : (a.1 + (d + 1)) % L = 0
            · rw [h0, Nat.zero_add]
              have hd1 : (a.1 + d + 1) % L = 0 := by simpa [Nat.add_assoc] using h0
              have : (a.1 + d) % L = L - 1 := by
                have hlt' : (a.1 + d) % L < L := Nat.mod_lt _ hL
                have h2 : ((a.1 + d) % L + 1) % L = 0 := by rw [Nat.mod_add_mod]; exact hd1
                by_contra hne
                have : ((a.1 + d) % L + 1) % L = (a.1 + d) % L + 1 := Nat.mod_eq_of_lt (by omega)
                omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            · have hpos : 0 < (a.1 + (d + 1)) % L := Nat.pos_of_ne_zero h0
              have : ((a.1 + (d + 1)) % L + L - 1) % L = (a.1 + (d + 1)) % L - 1 := by
                rw [show (a.1 + (d + 1)) % L + L - 1 = ((a.1 + (d + 1)) % L - 1) + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [this]
              have h2 : ((a.1 + d) % L + 1) % L = (a.1 + (d + 1)) % L := by rw [Nat.mod_add_mod]; congr 1
              have hlt' : (a.1 + d) % L < L := Nat.mod_lt _ hL
              by_cases hl : (a.1 + d) % L + 1 = L
              · rw [hl, Nat.mod_self] at h2; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          have heq_prev : P.edges[q - 1 - (d + 1)]'(by omega) = P.edges[q - 1 - d]'(by omega) := by
            rw [h2, ← he_prev]; congr 1
          have hne_adj := hP_e_ne (q - 1 - (d + 1)) (by omega)
          have hidx_e : P.edges[q - 1 - d]'(by omega) = P.edges[q - 1 - (d + 1) + 1]'(by omega) := by congr 1; omega
          exact (hne_adj (heq_prev.trans hidx_e)).elim
    have hqp_eq : q - p = dist := by
      rcases lt_trichotomy (q - p) dist with hlt | heq | hgt
      · exfalso
        have hvp := (hwalk (q - p) (le_refl _)).1
        have hp_v : P.verts[q - (q - p)]'(by omega) = P.verts[p]'hp_lt := by congr 1; omega
        exact hmid (q - p) (by omega) hlt ((hvp.trans hp_v).symm ▸ hp_n)
      · exact heq
      · exfalso
        have hvd := (hwalk dist (le_of_lt hgt)).1
        have hdb : D.verts[(a.1 + dist) % L]'(Nat.mod_lt _ hL) = D.verts[b] := by congr 1
        exact hP_mid (q - dist) (by omega) (by omega) ((hdb.symm.trans hvd) ▸ hb_n)
    have hb_eq : D.verts[b] = P.verts[p]'hp_lt := by
      have hvp := (hwalk (q - p) (le_refl _)).1
      have hdb : D.verts[(a.1 + (q - p)) % L]'(Nat.mod_lt _ hL) = D.verts[b] := by
        congr 1; rw [hqp_eq, ha_dist_b]
      have hp_v : P.verts[q - (q - p)]'(by omega) = P.verts[p]'hp_lt := by congr 1; omega
      exact hdb.symm.trans (hvp.trans hp_v)
    have ha_eq' : D.verts[a] = P.verts[q]'hq_lt := ha_eq.trans (by congr 1)
    have hpq_ne : P.verts[p]'hp_lt ≠ P.verts[q]'hq_lt := fun h => by
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
    rw [ha_eq', hb_eq, ← (refs k).chord_t0 _ hp_port _ hq_port hpq_ne]
    obtain ⟨c, hc, hse⟩ := hon_pq
    exact ⟨c, hc, hse.trans (M.toMap.sameEdge_t0 _)⟩

end

end MinorDecomp
