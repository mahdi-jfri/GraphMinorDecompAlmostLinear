module

public import MinorDecomp.Nest.Orientation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.3 (Parts 1–3): Cycle separation, prefixes, cyclic order, and pendant radial paths

This file formalizes Parts 1–3 of **Lemma 10.3** ("Read cycles and path pairs",
`\label{lem:ring-contacts}\label{lem:matching-grid}`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Nesting monotonicity**: for nested separating curves `Γ_0, …, Γ_{s-1}` around `R.center`,
   `onOuterSide` is antitone, `onDiskSide` is monotone, `I_i ⊆ I_j`, and `O_j ⊆ O_i` for `i < j`
   (both for `fullTrace` and for `stdTrack`).
2. **Lemma 10.3, Part 1 (`lemma_10_3_part1`)**: for `i < j`,
   `(V(I_i) ∪ V(C_i)) ∩ (V(O_j) ∪ V(C_j)) = ∅` (and their edge sets are disjoint).
3. **Lemma 10.3, Part 2 — prefix (`lemma_10_3_part2_prefix`)**: for an orthogonal radial path `P`
   and `i < j`, its last contact `a₁(j)` with `C_j` strictly precedes its first contact `a₀(i)` with
   `C_i`, and the entire prefix of `P` from the society through its last contact with `C_j` lies in
   `O_i` (in both vertices and edges).
4. **Lemma 10.3, Part 2 — cyclic order (`lemma_10_3_part2_order`, `lemma_10_3_part2_intervals`)**:
   for pairwise vertex-disjoint orthogonal radial paths whose society ends appear in cyclic order
   along `S.sites`, on every cycle `C_j` (oriented consistently via `T.orientedCycle`) the contact
   intervals `P_r ∩ C_j` are pairwise disjoint nonempty segments appearing in the exact same cyclic
   order, with explicit ordered interval boundaries `[lo_r, hi_r]` in a rotation of the oriented
   cycle.
5. **Lemma 10.3, Part 3 (`lemma_10_3_part3`, `pendant_prefix_forced`)**: if a subgraph `H` of
   `S.graph` agrees with selected pairwise vertex-disjoint orthogonal radial paths `Rs` in vertices
   and edges on `O_i`, then every simple path `Q` in `H` between two selected society ends
   `P_a.first` and `P_b.first` traverses `P_a[0..a₀(i)]` at its start and `(P_b[0..a₀(i)]).rev` at
   its end, avoids the strict prefixes of all other radial paths in `Rs`, and agrees with
   `P_a ∪ P_b` on `O_j` for every `j > i`.
-/

namespace MinorDecomp

/-! ## 1. Nesting monotonicity for any nested family of separating curves -/

public section

namespace TracedMap

/-- If `Γ_i` and `Γ_j` are edge-disjoint separating cycles and every flag of `Γ_i` lies on
`onDiskSide Γ_j`, then every flag on `OnCycle Γ_i` lies on `onDiskSide Γ_j`. -/
private theorem onDiskSide_of_onCycle_inner {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γᵢ Γⱼ : List (Fin T.map.F)}
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c)
    {z : Fin T.map.F} (hz : T.map.OnCycle Γᵢ z) :
    T.onDiskSide Γⱼ z := by
  rcases hz with ⟨c, hc, hse⟩
  have hc_disk : T.onDiskSide Γⱼ c := hnest c hc
  have hnot_on : ¬ T.map.OnCycle Γⱼ c := fun ⟨d, hd, hsed⟩ => hdisj_e c hc d hd hsed.symm
  have hsame : T.map.SameFaceSide Γⱼ z c := by
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · rw [h]; exact Relation.EqvGen.refl _
    · rw [h]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
    · rw [h]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
    · rw [h]
      have h1 : T.map.SameFaceSide Γⱼ (T.map.t0 (T.map.t2 c)) (T.map.t2 c) :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      have h2 : T.map.SameFaceSide Γⱼ (T.map.t2 c) c :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
      exact Relation.EqvGen.trans _ _ _ h1 h2
  exact Relation.EqvGen.trans _ c _ hsame hc_disk

/-- Nesting monotonicity (outer side): if `Γᵢ` lies on `onDiskSide Γⱼ` and is edge-disjoint from
`Γⱼ`, then `onOuterSide Γⱼ z → onOuterSide Γᵢ z`. -/
theorem onOuterSide_anti_of_nested {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γᵢ Γⱼ : List (Fin T.map.F)} (hΓⱼ : T.map.IsCycle Γⱼ) (hsepⱼ : T.SeparatesCenter Γⱼ)
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c)
    {z : Fin T.map.F} (hz : T.onOuterSide Γⱼ z) :
    T.onOuterSide Γᵢ z := by
  have hlift : ∀ a b : Fin T.map.F, T.map.SameFaceSide Γⱼ a b → T.onOuterSide Γⱼ a →
      T.map.SameFaceSide Γᵢ a b := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hx_out
      rcases hxy with hf | ⟨rfl, _⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hf)
      · have hnot_i : ¬ T.map.OnCycle Γᵢ x := fun hon =>
          (T.two_sides_dichotomy hΓⱼ hsepⱼ x).2
            ⟨T.onDiskSide_of_onCycle_inner hdisj_e hnest hon, hx_out⟩
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_i⟩)
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm x y hxy ih =>
      intro hy_out
      have hx_out : T.onOuterSide Γⱼ x := Relation.EqvGen.trans _ y _ hxy hy_out
      exact Relation.EqvGen.symm _ _ (ih hx_out)
    | trans x y w hxy hyw ih1 ih2 =>
      intro hx_out
      have hy_out : T.onOuterSide Γⱼ y := Relation.EqvGen.trans _ x _ hxy.symm hx_out
      exact Relation.EqvGen.trans _ y _ (ih1 hx_out) (ih2 hy_out)
  exact hlift z T.outerFlag hz hz

/-- Nesting monotonicity (disk side): `onDiskSide Γᵢ z → onDiskSide Γⱼ z`. -/
theorem onDiskSide_mono_of_nested {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γᵢ Γⱼ : List (Fin T.map.F)}
    (hΓᵢ : T.map.IsCycle Γᵢ) (hsepᵢ : T.SeparatesCenter Γᵢ)
    (hΓⱼ : T.map.IsCycle Γⱼ) (hsepⱼ : T.SeparatesCenter Γⱼ)
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c)
    {z : Fin T.map.F} (hz : T.onDiskSide Γᵢ z) :
    T.onDiskSide Γⱼ z := by
  rw [T.onDiskSide_iff_not_onOuterSide hΓⱼ hsepⱼ]
  intro hzo
  exact (T.two_sides_dichotomy hΓᵢ hsepᵢ z).2
    ⟨hz, T.onOuterSide_anti_of_nested hΓⱼ hsepⱼ hdisj_e hnest hzo⟩

/-- Every flag of the outer cycle `Γⱼ` lies on `onOuterSide Γᵢ`. -/
theorem onOuterSide_outer_cycle_of_nested {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γᵢ Γⱼ : List (Fin T.map.F)}
    (hΓⱼ : T.map.IsCycle Γⱼ) (hsepⱼ : T.SeparatesCenter Γⱼ)
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c)
    {c : Fin T.map.F} (hc : c ∈ Γⱼ) :
    T.onOuterSide Γᵢ c := by
  obtain ⟨_, hsep_e, _⟩ := Map.cycle_two_sides T.valid.1 T.sphere hΓⱼ
  have hnot_i : ¬ T.map.OnCycle Γᵢ c := fun ⟨d, hd, hsed⟩ => hdisj_e d hd c hc hsed
  have hct2_i : T.map.SameFaceSide Γᵢ c (T.map.t2 c) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_i⟩)
  rcases (T.two_sides_dichotomy hΓⱼ hsepⱼ c).1 with hc_d | hc_o
  · rcases (T.two_sides_dichotomy hΓⱼ hsepⱼ (T.map.t2 c)).1 with ht_d | ht_o
    · exfalso; exact hsep_e c hc (Relation.EqvGen.trans _ T.centerFlag _ hc_d ht_d.symm)
    · exact Relation.EqvGen.trans _ (T.map.t2 c) _ hct2_i
        (T.onOuterSide_anti_of_nested hΓⱼ hsepⱼ hdisj_e hnest ht_o)
  · exact T.onOuterSide_anti_of_nested hΓⱼ hsepⱼ hdisj_e hnest hc_o

/-- Inner subgraph monotonicity: `I(Γᵢ) ⊆ I(Γⱼ)` in both vertices and edges. -/
theorem innerSubgraph_mono_of_nested {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool)
    {Γᵢ Γⱼ : List (Fin T.map.F)}
    (hΓᵢ : T.map.IsCycle Γᵢ) (hsepᵢ : T.SeparatesCenter Γᵢ)
    (hΓⱼ : T.map.IsCycle Γⱼ) (hsepⱼ : T.SeparatesCenter Γⱼ)
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c) :
    (T.innerSubgraph arcChoice Γᵢ).verts ⊆ (T.innerSubgraph arcChoice Γⱼ).verts ∧
    (T.innerSubgraph arcChoice Γᵢ).edges ⊆ (T.innerSubgraph arcChoice Γⱼ).edges := by
  constructor
  · rintro v ((⟨c, hc, hlc⟩ | ⟨idx, hdisk, hv⟩) | ⟨z, hlz, hdisk⟩)
    · exact Or.inr ⟨c, hlc, hnest c hc⟩
    · exact Or.inl (Or.inr ⟨idx, T.onDiskSide_mono_of_nested hΓᵢ hsepᵢ hΓⱼ hsepⱼ hdisj_e hnest hdisk, hv⟩)
    · exact Or.inr ⟨z, hlz, T.onDiskSide_mono_of_nested hΓᵢ hsepᵢ hΓⱼ hsepⱼ hdisj_e hnest hdisk⟩
  · rintro e ⟨idx, hdisk, he⟩
    exact ⟨idx, T.onDiskSide_mono_of_nested hΓᵢ hsepᵢ hΓⱼ hsepⱼ hdisj_e hnest hdisk, he⟩

/-- Outer subgraph antitonicity: `O(Γⱼ) ⊆ O(Γᵢ)` in both vertices and edges. -/
theorem outerSubgraph_anti_of_nested {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool)
    {Γᵢ Γⱼ : List (Fin T.map.F)}
    (hΓⱼ : T.map.IsCycle Γⱼ) (hsepⱼ : T.SeparatesCenter Γⱼ)
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c) :
    (T.outerSubgraph arcChoice Γⱼ).verts ⊆ (T.outerSubgraph arcChoice Γᵢ).verts ∧
    (T.outerSubgraph arcChoice Γⱼ).edges ⊆ (T.outerSubgraph arcChoice Γᵢ).edges := by
  constructor
  · rintro v ((⟨c, hc, hlc⟩ | ⟨idx, hout, hv⟩) | ⟨z, hlz, hout⟩)
    · exact Or.inr ⟨c, hlc, T.onOuterSide_outer_cycle_of_nested hΓⱼ hsepⱼ hdisj_e hnest hc⟩
    · exact Or.inl (Or.inr ⟨idx, T.onOuterSide_anti_of_nested hΓⱼ hsepⱼ hdisj_e hnest hout, hv⟩)
    · exact Or.inr ⟨z, hlz, T.onOuterSide_anti_of_nested hΓⱼ hsepⱼ hdisj_e hnest hout⟩
  · rintro e ⟨idx, hout, he⟩
    exact ⟨idx, T.onOuterSide_anti_of_nested hΓⱼ hsepⱼ hdisj_e hnest hout, he⟩

/-- Monotonicity of `I` and antitonicity of `O` for `fullTrace` on a nest (`i ≤ j`). -/
theorem IsNest.fullTrace_inner_mono {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (arcChoice : Fin R.cells.length → Bool) {i j : Fin s} (hij : i ≤ j) :
    (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).verts ⊆
      (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).verts ∧
    (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).edges ⊆
      (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).edges := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  · exact T.innerSubgraph_mono_of_nested arcChoice
      (T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)) (hN.separates i)
      (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)) (hN.separates j)
      (T.fullTrace_disjoint hR (hN.grounded i) (hN.avoids_center i)
        (hN.grounded j) (hN.avoids_center j) (hN.disjoint i j (ne_of_lt hlt))).2
      (hN.nested i j hlt)

theorem IsNest.fullTrace_outer_anti {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (arcChoice : Fin R.cells.length → Bool) {i j : Fin s} (hij : i ≤ j) :
    (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).verts ⊆
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).verts ∧
    (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).edges ⊆
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))).edges := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  · exact T.outerSubgraph_anti_of_nested arcChoice
      (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)) (hN.separates j)
      (T.fullTrace_disjoint hR (hN.grounded i) (hN.avoids_center i)
        (hN.grounded j) (hN.avoids_center j) (hN.disjoint i j (ne_of_lt hlt))).2
      (hN.nested i j hlt)

/-! ## 2. Lemma 10.3, Part 1: `(V(I_i) ∪ V(C_i)) ∩ (V(O_j) ∪ V(C_j)) = ∅` for `i < j` -/

/-- Any cell containing an edge of a grounded cycle `C` has a transition node of `C` among its
terminals. -/
private theorem grounded_cell_has_transition_port {S : Society} {R : Rendition}
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    {idx : Fin R.cells.length} {e : ℕ} (heC : e ∈ C.edges) (heCell : e ∈ R.cells[idx].edges) :
    ∃ u ∈ Rendition.transitionNodes hR hG.1, u ∈ R.cells[idx].ports := by
  classical
  rcases List.mem_iff_getElem.mp heC with ⟨k, hk_e, rfl⟩
  have hkL : k < C.verts.length := hG.1.2.1 ▸ hk_e
  have hk_cell : Rendition.cycleCellAt hR hG.1 k = idx := by
    rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hkL]
    exact (Rendition.cellOfEdge_eq_iff hR _).mpr heCell
  obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
  have hex_other : ∃ b < C.verts.length, Rendition.cycleCellAt hR hG.1 b ≠ idx := by
    by_cases h1 : i₁ = idx
    · rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, rfl⟩
      have hbL : b < C.verts.length := hG.1.2.1 ▸ hb
      refine ⟨b, hbL, ?_⟩
      rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hbL, (Rendition.cellOfEdge_eq_iff hR _).mpr hc₂]
      exact fun h => hi12 (h1.trans h.symm)
    · rcases List.mem_iff_getElem.mp he₁ with ⟨b, hb, rfl⟩
      have hbL : b < C.verts.length := hG.1.2.1 ▸ hb
      refine ⟨b, hbL, ?_⟩
      rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hbL, (Rendition.cellOfEdge_eq_iff hR _).mpr hc₁]
      exact h1
  obtain ⟨b, hbL, hfb⟩ := hex_other
  let f := Rendition.cycleCellAt hR hG.1
  have hex_bwd : ∃ d < C.verts.length, f (k + C.verts.length - d) ≠ idx := by
    refine ⟨(k + C.verts.length - b) % C.verts.length, Nat.mod_lt _ hG.1.1, ?_⟩
    have hmod : (k + C.verts.length - (k + C.verts.length - b) % C.verts.length) % C.verts.length =
        b % C.verts.length := by
      have h1 : (k + C.verts.length - b) % C.verts.length =
          if b ≤ k then k - b else k + C.verts.length - b := by
        split_ifs with hle
        · have : k + C.verts.length - b = (k - b) + C.verts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; split_ifs with hle
      · have : k + C.verts.length - (k - b) = b + C.verts.length := by omega
        rw [this, Nat.add_mod_right]
      · have : k + C.verts.length - (k + C.verts.length - b) = b := by omega
        rw [this]
    dsimp only [f]; rw [Rendition.cycleCellAt_congr hR hG.1 hmod]; exact hfb
  let db := Nat.find hex_bwd
  have hdb := Nat.find_spec hex_bwd
  have hdb_pos : 0 < db := by
    by_contra h0; have h0' : db = 0 := by omega
    have hne : f (k + C.verts.length - db) ≠ idx := hdb.2
    rw [h0', Nat.sub_zero] at hne
    exact hne ((Rendition.cycleCellAt_add_length hR hG.1 k).trans hk_cell)
  have hdb_prev : f (k + C.verts.length - (db - 1)) = idx := by
    have hnot := Nat.find_min hex_bwd (show db - 1 < db by omega)
    push Not at hnot; exact hnot (by omega)
  let entry : Fin C.verts.length :=
    ⟨(k + C.verts.length - (db - 1)) % C.verts.length, Nat.mod_lt _ hG.1.1⟩
  have hentry_t : Rendition.IsTransitionPos hR hG.1 entry := by
    have hne : f (k + C.verts.length - db) ≠ f (k + C.verts.length - db + 1) := by
      have hs : k + C.verts.length - db + 1 = k + C.verts.length - (db - 1) := by omega
      rw [hs, hdb_prev]; exact hdb.2
    have h := Rendition.isTransitionPos_of_ne hR hG.1 hne
    have hfin : (⟨(k + C.verts.length - db + 1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ :
        Fin C.verts.length) = entry :=
      Fin.ext (by dsimp only [entry]; congr 1; omega)
    rwa [hfin] at h
  have hmem_tn : C.verts[entry.1]'entry.2 ∈ Rendition.transitionNodes hR hG.1 := by
    unfold Rendition.transitionNodes
    refine List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨List.mem_finRange entry, ?_⟩, rfl⟩
    simp [hentry_t]
  have hmem_port : C.verts[entry.1]'entry.2 ∈ R.cells[idx].ports := by
    have hv := (Rendition.cycleCellAt_ends_mem hR hG.1 (k + C.verts.length - (db - 1))).1
    have hce' : Rendition.cycleCellAt hR hG.1 (k + C.verts.length - (db - 1)) = idx := hdb_prev
    simp only [hce'] at hv
    exact hR.node_in_cell_is_port (List.getElem_mem idx.2) hv
      (Rendition.isTransitionPos_isNode hR hG.1 hentry_t)
  exact ⟨C.verts[entry.1]'entry.2, hmem_tn, hmem_port⟩

/-- General version of **Lemma 10.3, Part 1** (Section 10): for two
vertex-disjoint grounded cycles `Cᵢ, Cⱼ` with nested separating tracks `Γᵢ, Γⱼ` whose track nodes
are contained in `V(Cᵢ), V(Cⱼ)` and meet every traversed cell at a terminal,
`(V(I_i) ∪ V(C_i)) ∩ (V(O_j) ∪ V(C_j)) = ∅` and their edge sets are disjoint. -/
theorem lemma_10_3_part1_of_nested {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Cᵢ Cⱼ : Cycle} (hGᵢ : Rendition.IsGrounded S R Cᵢ) (hGⱼ : Rendition.IsGrounded S R Cⱼ)
    (hdisjC : Disjoint {v | v ∈ Cᵢ.verts} {v | v ∈ Cⱼ.verts})
    {Γᵢ Γⱼ : List (Fin T.map.F)}
    (hΓᵢ : T.map.IsCycle Γᵢ) (hsepᵢ : T.SeparatesCenter Γᵢ)
    (hΓⱼ : T.map.IsCycle Γⱼ) (hsepⱼ : T.SeparatesCenter Γⱼ)
    (hdisj_e : ∀ c₁ ∈ Γᵢ, ∀ c₂ ∈ Γⱼ, ¬ T.map.SameEdge c₁ c₂)
    (hnest : ∀ c ∈ Γᵢ, T.onDiskSide Γⱼ c)
    (htrack_i : T.trackNodes Γᵢ ⊆ {v | v ∈ Cᵢ.verts})
    (htrack_j : T.trackNodes Γⱼ ⊆ {v | v ∈ Cⱼ.verts})
    (hport_i : ∀ idx : Fin R.cells.length, ∀ e ∈ Cᵢ.edges, e ∈ R.cells[idx].edges →
      ∃ u ∈ T.trackNodes Γᵢ, u ∈ R.cells[idx].ports)
    (hport_j : ∀ idx : Fin R.cells.length, ∀ e ∈ Cⱼ.edges, e ∈ R.cells[idx].edges →
      ∃ u ∈ T.trackNodes Γⱼ, u ∈ R.cells[idx].ports) :
    Disjoint (T.closedInnerSubgraph arcChoice Γᵢ Cᵢ).verts
      ((T.outerSubgraph arcChoice Γⱼ).union Cⱼ.toSubgraph).verts ∧
    Disjoint (T.closedInnerSubgraph arcChoice Γᵢ Cᵢ).edges
      ((T.outerSubgraph arcChoice Γⱼ).union Cⱼ.toSubgraph).edges := by
  have hout_j_on_i : ∀ c ∈ Γⱼ, T.onOuterSide Γᵢ c := fun c hc =>
    T.onOuterSide_outer_cycle_of_nested hΓⱼ hsepⱼ hdisj_e hnest hc
  -- Helper: any vertex of `I_i` that is NOT in `trackNodes Γ_i` has all its node-flags / cell on `onDiskSide Γ_i`.
  have hIi_strict : ∀ v ∈ (T.innerSubgraph arcChoice Γᵢ).verts, v ∉ T.trackNodes Γᵢ →
      (R.map.IsNode v ∧ ∃ z, T.map.lab z = some v ∧ T.onDiskSide Γᵢ z) ∨
      (¬ R.map.IsNode v ∧ ∃ idx : Fin R.cells.length,
        T.onDiskSide Γᵢ (T.shrunkFace arcChoice idx) ∧ v ∈ R.cells[idx].verts) := by
    intro v hvI hv_nt
    rcases hvI with (htr | ⟨idx, hdisk, hvi⟩) | ⟨z, hlz, hdisk⟩
    · exact (hv_nt htr).elim
    · by_cases hn : R.map.IsNode v
      · obtain ⟨z, hlz⟩ := (T.isNode_iff v).mpr hn
        have hvp := hR.node_in_cell_is_port (List.getElem_mem idx.2) hvi hn
        have hsame := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓᵢ hvp hv_nt hlz
        exact Or.inl ⟨hn, z, hlz, Relation.EqvGen.trans _ _ _ hsame.symm hdisk⟩
      · exact Or.inr ⟨hn, idx, hdisk, hvi⟩
    · exact Or.inl ⟨(T.isNode_iff v).mp ⟨z, hlz⟩, z, hlz, hdisk⟩
  -- Helper: every vertex of `I_i` avoids `trackNodes Γ_j` and lies strictly on `onDiskSide Γ_j`.
  have hIi_disk_j : ∀ v ∈ (T.innerSubgraph arcChoice Γᵢ).verts, v ∉ T.trackNodes Γⱼ ∧
      ((R.map.IsNode v ∧ ∃ z, T.map.lab z = some v ∧ T.onDiskSide Γⱼ z) ∨
       (¬ R.map.IsNode v ∧ ∃ idx : Fin R.cells.length,
         T.onDiskSide Γⱼ (T.shrunkFace arcChoice idx) ∧ v ∈ R.cells[idx].verts)) := by
    intro v hvI
    by_cases hv_ti : v ∈ T.trackNodes Γᵢ
    · have hv_ntj : v ∉ T.trackNodes Γⱼ := fun hv_tj =>
        Set.disjoint_left.mp hdisjC (htrack_i hv_ti) (htrack_j hv_tj)
      rcases hv_ti with ⟨c, hc, hlc⟩
      exact ⟨hv_ntj, Or.inl ⟨(T.isNode_iff v).mp ⟨c, hlc⟩, c, hlc, hnest c hc⟩⟩
    · have hst := hIi_strict v hvI hv_ti
      rcases hst with ⟨hn, z, hlz, hdisk_i⟩ | ⟨hnn, idx, hdisk_i, hvi⟩
      · have hv_ntj : v ∉ T.trackNodes Γⱼ := by
          rintro ⟨c, hc, hlc⟩
          have hsame := T.non_track_node_same_side hR hCyl arcChoice hΓᵢ hv_ti hlz hlc
          have hc_disk_i : T.onDiskSide Γᵢ c := Relation.EqvGen.trans _ z _ hsame.symm hdisk_i
          exact (T.two_sides_dichotomy hΓᵢ hsepᵢ c).2 ⟨hc_disk_i, hout_j_on_i c hc⟩
        exact ⟨hv_ntj, Or.inl ⟨hn, z, hlz,
          T.onDiskSide_mono_of_nested hΓᵢ hsepᵢ hΓⱼ hsepⱼ hdisj_e hnest hdisk_i⟩⟩
      · have hv_ntj : v ∉ T.trackNodes Γⱼ := fun ⟨c, _, hlc⟩ =>
          hnn ((T.isNode_iff v).mp ⟨c, hlc⟩)
        exact ⟨hv_ntj, Or.inr ⟨hnn, idx,
          T.onDiskSide_mono_of_nested hΓᵢ hsepᵢ hΓⱼ hsepⱼ hdisj_e hnest hdisk_i, hvi⟩⟩
  -- Helper: every vertex of `Cᵢ` lies in some cell of `Cᵢ` whose shrunk face is on `onDiskSide Γ_j`.
  have hCi_disk_j : ∀ v ∈ Cᵢ.verts, v ∉ T.trackNodes Γⱼ ∧
      ((R.map.IsNode v ∧ ∃ z, T.map.lab z = some v ∧ T.onDiskSide Γⱼ z) ∨
       (¬ R.map.IsNode v ∧ ∃ idx : Fin R.cells.length,
         T.onDiskSide Γⱼ (T.shrunkFace arcChoice idx) ∧ v ∈ R.cells[idx].verts)) := by
    intro v hvCi
    have hv_ntj : v ∉ T.trackNodes Γⱼ := fun hv_tj =>
      Set.disjoint_left.mp hdisjC hvCi (htrack_j hv_tj)
    rcases List.mem_iff_getElem.mp hvCi with ⟨k, hkL, rfl⟩
    let idx := Rendition.cycleCellAt hR hGᵢ.1 k
    have hk_e : k < Cᵢ.edges.length := hGᵢ.1.2.1.symm ▸ hkL
    have he_cell : Cᵢ.edges[k]'hk_e ∈ R.cells[idx].edges := by
      have hce := Rendition.cycleCellAt_eq_of_lt hR hGᵢ.1 hkL
      simpa only [idx, hce, Fin.getElem_fin] using Rendition.cellOfEdge_mem hR (hGᵢ.1.edge_lt ⟨k, hk_e⟩)
    obtain ⟨u, hu_ti, hu_port⟩ := hport_i idx (Cᵢ.edges[k]'hk_e) (List.getElem_mem hk_e) he_cell
    have hu_ntj : u ∉ T.trackNodes Γⱼ := fun hu_tj =>
      Set.disjoint_left.mp hdisjC (htrack_i hu_ti) (htrack_j hu_tj)
    rcases hu_ti with ⟨c, hc, hlc⟩
    have hcell_same := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓⱼ hu_port hu_ntj hlc
    have hcell_disk_j : T.onDiskSide Γⱼ (T.shrunkFace arcChoice idx) :=
      Relation.EqvGen.trans _ c _ hcell_same (hnest c hc)
    have hv_in_idx : Cᵢ.verts[k]'hkL ∈ R.cells[idx].verts := by
      have hv := (Rendition.cycleCellAt_ends_mem hR hGᵢ.1 k).1
      simpa only [Nat.mod_eq_of_lt hkL] using hv
    refine ⟨hv_ntj, ?_⟩
    by_cases hn : R.map.IsNode (Cᵢ.verts[k]'hkL)
    · obtain ⟨z, hlz⟩ := (T.isNode_iff _).mpr hn
      have hvp := hR.node_in_cell_is_port (List.getElem_mem idx.2) hv_in_idx hn
      have hsame := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓⱼ hvp hv_ntj hlz
      exact Or.inl ⟨hn, z, hlz, Relation.EqvGen.trans _ _ _ hsame.symm hcell_disk_j⟩
    · exact Or.inr ⟨hn, idx, hcell_disk_j, hv_in_idx⟩
  -- Prove vertex disjointness!
  have hV_disj : Disjoint (T.closedInnerSubgraph arcChoice Γᵢ Cᵢ).verts
      ((T.outerSubgraph arcChoice Γⱼ).union Cⱼ.toSubgraph).verts := by
    rw [Set.disjoint_left]
    intro v hv_left hv_right
    rcases hv_right with hvOj | hvCj
    · -- Case 1: `v ∈ O_j`
      have hdisk : v ∉ T.trackNodes Γⱼ ∧
          ((R.map.IsNode v ∧ ∃ z, T.map.lab z = some v ∧ T.onDiskSide Γⱼ z) ∨
           (¬ R.map.IsNode v ∧ ∃ idx : Fin R.cells.length,
             T.onDiskSide Γⱼ (T.shrunkFace arcChoice idx) ∧ v ∈ R.cells[idx].verts)) := by
        rcases hv_left with hvIi | hvCi
        · exact hIi_disk_j v hvIi
        · exact hCi_disk_j v hvCi
      obtain ⟨hv_ntj, hside⟩ := hdisk
      rcases hvOj with (htrj | ⟨idx₂, hout₂, hv₂⟩) | ⟨z₂, hlz₂, hout₂⟩
      · exact hv_ntj htrj
      · rcases hside with ⟨hn, z₁, hlz₁, hdisk₁⟩ | ⟨hnn, idx₁, hdisk₁, hv₁⟩
        · have hvp := hR.node_in_cell_is_port (List.getElem_mem idx₂.2) hv₂ hn
          have hsame := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓⱼ hvp hv_ntj hlz₁
          exact (T.two_sides_dichotomy hΓⱼ hsepⱼ z₁).2
            ⟨hdisk₁, Relation.EqvGen.trans _ _ _ hsame.symm hout₂⟩
        · have heq : idx₁ = idx₂ := by
            by_contra hne; exact hnn (hR.shared_vert_is_node hne hv₁ hv₂)
          subst heq
          exact (T.two_sides_dichotomy hΓⱼ hsepⱼ (T.shrunkFace arcChoice idx₁)).2 ⟨hdisk₁, hout₂⟩
      · rcases hside with ⟨_, z₁, hlz₁, hdisk₁⟩ | ⟨hnn, _, _, _⟩
        · have hsame := T.non_track_node_same_side hR hCyl arcChoice hΓⱼ hv_ntj hlz₁ hlz₂
          exact (T.two_sides_dichotomy hΓⱼ hsepⱼ z₁).2
            ⟨hdisk₁, Relation.EqvGen.trans _ _ _ hsame hout₂⟩
        · exact hnn ((T.isNode_iff v).mp ⟨z₂, hlz₂⟩)
    · -- Case 2: `v ∈ C_j`
      rcases hv_left with hvIi | hvCi
      · have hv_nti : v ∉ T.trackNodes Γᵢ := fun hv_ti =>
          Set.disjoint_left.mp hdisjC (htrack_i hv_ti) hvCj
        rcases List.mem_iff_getElem.mp hvCj with ⟨k, hkL, rfl⟩
        let idx₂ := Rendition.cycleCellAt hR hGⱼ.1 k
        have hk_e : k < Cⱼ.edges.length := hGⱼ.1.2.1.symm ▸ hkL
        have he_cell : Cⱼ.edges[k]'hk_e ∈ R.cells[idx₂].edges := by
          have hce := Rendition.cycleCellAt_eq_of_lt hR hGⱼ.1 hkL
          simpa only [idx₂, hce, Fin.getElem_fin] using Rendition.cellOfEdge_mem hR (hGⱼ.1.edge_lt ⟨k, hk_e⟩)
        obtain ⟨u, hu_tj, hu_port⟩ := hport_j idx₂ (Cⱼ.edges[k]'hk_e) (List.getElem_mem hk_e) he_cell
        have hu_nti : u ∉ T.trackNodes Γᵢ := fun hu_ti =>
          Set.disjoint_left.mp hdisjC (htrack_i hu_ti) (htrack_j hu_tj)
        rcases hu_tj with ⟨c, hc, hlc⟩
        have hcell_same := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓᵢ hu_port hu_nti hlc
        have hcell_out_i : T.onOuterSide Γᵢ (T.shrunkFace arcChoice idx₂) :=
          Relation.EqvGen.trans _ c _ hcell_same (hout_j_on_i c hc)
        have hv_in_idx₂ : Cⱼ.verts[k]'hkL ∈ R.cells[idx₂].verts := by
          have hv := (Rendition.cycleCellAt_ends_mem hR hGⱼ.1 k).1
          simpa only [Nat.mod_eq_of_lt hkL] using hv
        rcases hIi_strict (Cⱼ.verts[k]'hkL) hvIi hv_nti with ⟨hn, z₁, hlz₁, hdisk₁⟩ | ⟨hnn, idx₁, hdisk₁, hv₁⟩
        · have hvp := hR.node_in_cell_is_port (List.getElem_mem idx₂.2) hv_in_idx₂ hn
          have hsame := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓᵢ hvp hv_nti hlz₁
          exact (T.two_sides_dichotomy hΓᵢ hsepᵢ z₁).2
            ⟨hdisk₁, Relation.EqvGen.trans _ _ _ hsame.symm hcell_out_i⟩
        · have heq : idx₁ = idx₂ := by
            by_contra hne; exact hnn (hR.shared_vert_is_node hne hv₁ hv_in_idx₂)
          subst heq
          exact (T.two_sides_dichotomy hΓᵢ hsepᵢ (T.shrunkFace arcChoice idx₂)).2 ⟨hdisk₁, hcell_out_i⟩
      · exact Set.disjoint_left.mp hdisjC hvCi hvCj
  -- Edge disjointness follows immediately because both sides are valid subgraphs of `S.graph`!
  have hIi_sub := (T.inner_outer_partition hR hCyl arcChoice hΓᵢ hsepᵢ).1
  have hOj_sub := (T.inner_outer_partition hR hCyl arcChoice hΓⱼ hsepⱼ).2.1
  have hE_disj : Disjoint (T.closedInnerSubgraph arcChoice Γᵢ Cᵢ).edges
      ((T.outerSubgraph arcChoice Γⱼ).union Cⱼ.toSubgraph).edges := by
    rw [Set.disjoint_left]
    intro e he_l he_r
    have he_end_l : ∃ h : e < S.graph.m,
        (S.graph.edge ⟨e, h⟩).1 ∈ (T.closedInnerSubgraph arcChoice Γᵢ Cᵢ).verts := by
      rcases he_l with heI | heC
      · obtain ⟨hlt, h1, _⟩ := hIi_sub.2 e heI
        exact ⟨hlt, Or.inl h1⟩
      · rcases List.mem_iff_getElem.mp heC with ⟨k, hk, rfl⟩
        refine ⟨hGᵢ.1.edge_lt ⟨k, hk⟩, ?_⟩
        have hJ := hGᵢ.1.edge_joins ⟨k, hk⟩
        simp only [Fin.getElem_fin] at hJ
        rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (h1 ▸ List.getElem_mem _)
        · exact Or.inr (h1 ▸ List.getElem_mem _)
    have he_end_r : ∀ h : e < S.graph.m,
        (S.graph.edge ⟨e, h⟩).1 ∈ ((T.outerSubgraph arcChoice Γⱼ).union Cⱼ.toSubgraph).verts := by
      intro hlt
      rcases he_r with heO | heC
      · obtain ⟨_, h1, _⟩ := hOj_sub.2 e heO
        exact Or.inl h1
      · rcases List.mem_iff_getElem.mp heC with ⟨k, hk, rfl⟩
        have hJ := hGⱼ.1.edge_joins ⟨k, hk⟩
        simp only [Fin.getElem_fin] at hJ
        rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (h1 ▸ List.getElem_mem _)
        · exact Or.inr (h1 ▸ List.getElem_mem _)
    obtain ⟨hlt, h1l⟩ := he_end_l
    exact Set.disjoint_left.mp hV_disj h1l (he_end_r hlt)
  exact ⟨hV_disj, hE_disj⟩

/-- **Lemma 10.3, Part 1** (for `fullTrace`, Section 10): for `i < j` in a nest
`C_0, …, C_{s-1}`, `(V(I_i) ∪ V(C_i)) ∩ (V(O_j) ∪ V(C_j)) = ∅` (and their edge sets are disjoint). -/
theorem lemma_10_3_part1 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {i j : Fin s} (hij : i < j) :
    let Γᵢ := T.fullTrace hR (hN.grounded i) (hN.avoids_center i)
    let Γⱼ := T.fullTrace hR (hN.grounded j) (hN.avoids_center j)
    Disjoint (T.closedInnerSubgraph arcChoice Γᵢ (C i)).verts
      ((T.outerSubgraph arcChoice Γⱼ).union (C j).toSubgraph).verts ∧
    Disjoint (T.closedInnerSubgraph arcChoice Γᵢ (C i)).edges
      ((T.outerSubgraph arcChoice Γⱼ).union (C j).toSubgraph).edges := by
  refine T.lemma_10_3_part1_of_nested hR hCyl arcChoice (hN.grounded i) (hN.grounded j)
    (hN.disjoint i j (ne_of_lt hij))
    (T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)) (hN.separates i)
    (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)) (hN.separates j)
    (T.fullTrace_disjoint hR (hN.grounded i) (hN.avoids_center i)
      (hN.grounded j) (hN.avoids_center j) (hN.disjoint i j (ne_of_lt hij))).2
    (hN.nested i j hij)
    (T.trackNodes_fullTrace_subset hR (hN.grounded i) (hN.avoids_center i))
    (T.trackNodes_fullTrace_subset hR (hN.grounded j) (hN.avoids_center j))
    (fun idx e heC heCell => by
      obtain ⟨u, hu_tn, hu_p⟩ := grounded_cell_has_transition_port hR (hN.grounded i) heC heCell
      exact ⟨u, by rw [T.trackNodes_fullTrace]; exact (Rendition.transitionNodes_sublist_cycleNodes hR (hN.grounded i).1).subset hu_tn, hu_p⟩)
    (fun idx e heC heCell => by
      obtain ⟨u, hu_tn, hu_p⟩ := grounded_cell_has_transition_port hR (hN.grounded j) heC heCell
      exact ⟨u, by rw [T.trackNodes_fullTrace]; exact (Rendition.transitionNodes_sublist_cycleNodes hR (hN.grounded j).1).subset hu_tn, hu_p⟩)

/-! ## 3. Lemma 10.3, Part 2 (prefix): prefix through last contact with `C_j` lies in `O_i` -/

/-- **Lemma 10.3, Part 2 (prefix assertion, Section 10)**: for an
orthogonal radial path `P` and `i < j`, the last contact `a₁(j)` of `P` with `C_j` strictly precedes
the first contact `a₀(i)` of `P` with `C_i`, and the entire prefix of `P` from the society through
`P.verts[a₁(j)]` lies in `O_i` (vertices and edges) and avoids `I_i`. -/
theorem lemma_10_3_part2_prefix {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {P : Path}
    (hP : T.IsOrthogonal arcChoice hs
      (fun r => T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) C P)
    {i j : Fin s} (hij : i < j) :
    let Γᵢ := T.fullTrace hR (hN.grounded i) (hN.avoids_center i)
    ∃ a₀_i a₁_i a₀_j a₁_j : ℕ,
      ∃ _ : a₀_j ≤ a₁_j, ∃ _ : a₁_j < a₀_i, ∃ _ : a₀_i ≤ a₁_i, ∃ _ : a₁_i < P.verts.length,
      (∀ k : Fin P.verts.length, P.verts[k] ∈ (C i).verts ↔ a₀_i ≤ k.1 ∧ k.1 ≤ a₁_i) ∧
      (∀ k : Fin P.verts.length, P.verts[k] ∈ (C j).verts ↔ a₀_j ≤ k.1 ∧ k.1 ≤ a₁_j) ∧
      (∀ k (hk : k ≤ a₁_j), P.verts[k]'(by omega) ∈ (T.outerSubgraph arcChoice Γᵢ).verts ∧
        P.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice Γᵢ).verts) ∧
      (∀ k (hk : k < a₁_j), P.edges[k]'(by have := hP.1.1.2.2.1; omega) ∈
        (T.outerSubgraph arcChoice Γᵢ).edges) := by
  intro Γᵢ
  have hlast_i : P.last ∈ (T.innerSubgraph arcChoice Γᵢ).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le i.1)).1 hP.1.2.2.1
  rcases T.orthogonal_ray_decomp hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)) (hN.separates i)
      (T.trackNodes_fullTrace_subset hR (hN.grounded i) (hN.avoids_center i))
      hP.1.1 hP.1.2.1 hlast_i (hP.2 i) with
    ⟨a₀_i, a₁_i, ha01_i, ha1lt_i, hVi, _, hprefV_i, hprefE_i, hnotI_i, hsuffV_i, _, _, _, _⟩
  obtain ⟨a₀_j, a₁_j, ha01_j, ha1lt_j, hVj, _⟩ := hP.2 j
  have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN hij).1
  have hlt : a₁_j < a₀_i := by
    by_contra hge
    have ha1j_in_Cj : P.verts[a₁_j]'ha1lt_j ∈ (C j).verts :=
      (hVj ⟨a₁_j, ha1lt_j⟩).mpr ⟨ha01_j, le_refl _⟩
    have ha1j_in_closed : P.verts[a₁_j]'ha1lt_j ∈ (T.closedInnerSubgraph arcChoice Γᵢ (C i)).verts := by
      by_cases hle : a₁_j ≤ a₁_i
      · exact Or.inr ((hVi ⟨a₁_j, ha1lt_j⟩).mpr ⟨by dsimp only; omega, hle⟩)
      · exact Or.inl (hsuffV_i a₁_j ha1lt_j (by omega))
    exact Set.disjoint_left.mp hpart1 ha1j_in_closed (Or.inr ha1j_in_Cj)
  exact ⟨a₀_i, a₁_i, a₀_j, a₁_j, ha01_j, hlt, ha01_i, ha1lt_i, hVi, hVj,
    fun k hk => ⟨hprefV_i k (by omega), hnotI_i k (by omega)⟩,
    fun k hk => hprefE_i k (by omega)⟩

/-! ## 4. Lemma 10.3, Part 2 (cyclic order of contact intervals on every cycle) -/

/-- The canonically oriented cycle for a grounded cycle `C` avoiding `R.center`, matching
`T.orientedVerts` (positively oriented relative to `T.orient` and `S.sites`). -/
noncomputable def orientedCycle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) : Cycle := by
  classical
  exact if T.IsPositivelyOriented (T.fullTrace hR hG hAv) then C else C.reverse

theorem orientedCycle_verts {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.orientedCycle hR hG hAv).verts = T.orientedVerts hR hG hAv := by
  classical
  unfold orientedCycle orientedVerts
  split_ifs <;> rfl

theorem orientedCycle_isCycleIn {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.orientedCycle hR hG hAv).IsCycleIn S.graph := by
  classical
  unfold orientedCycle
  split_ifs
  · exact hG.1
  · exact hG.1.reverse

theorem mem_orientedCycle_edges_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) (e : ℕ) :
    e ∈ (T.orientedCycle hR hG hAv).edges ↔ e ∈ C.edges := by
  classical
  unfold orientedCycle
  split_ifs
  · rfl
  · simp [Cycle.reverse, List.mem_rotate]

end TracedMap

/-- Helper: if `P` is a path in `S.graph` orthogonal to a simple cycle `C` in `S.graph`, then
`{v | v ∈ P.verts ∧ v ∈ C.verts}` is a nonempty contiguous segment (`IsSegment C.verts`) of
`C.verts`. -/
theorem isOrthogonalToCycle_isSegment {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) {C : Cycle} (hC : C.IsCycleIn G)
    (horth : IsOrthogonalToCycle P C) :
    IsSegment C.verts {v | v ∈ P.verts ∧ v ∈ C.verts} := by
  obtain ⟨a₀, a₁, ha01, ha1lt, hV_iff, hE_iff⟩ := horth
  have hL : 0 < C.verts.length := hC.1
  have hndC : C.verts.Nodup := hC.2.2.1
  have hndP : P.verts.Nodup := hP.2.1
  have hpos_lt : ∀ m (hm : a₀ ≤ m) (hm1 : m ≤ a₁),
      C.verts.idxOf (P.verts[m]'(by omega)) < C.verts.length := fun m hm hm1 =>
    List.idxOf_lt_length_iff.mpr ((hV_iff ⟨m, by omega⟩).mpr ⟨hm, hm1⟩)
  -- Consecutive vertices in `P[a₀..a₁]` are adjacent along `C`!
  have hadj_step : ∀ m (hm : a₀ ≤ m) (hm1 : m < a₁),
      let p1 := C.verts.idxOf (P.verts[m]'(by omega))
      let p2 := C.verts.idxOf (P.verts[m + 1]'(by omega))
      p2 = (p1 + 1) % C.verts.length ∨ p1 = (p2 + 1) % C.verts.length := by
    intro m hm hm1 p1 p2
    have hm_e : m < P.edges.length := by have := hP.2.2.1; omega
    have heC : P.edges[m]'hm_e ∈ C.edges := (hE_iff ⟨m, hm_e⟩).mpr ⟨hm, hm1⟩
    rcases List.mem_iff_getElem.mp heC with ⟨q, hq_e, hq_eq⟩
    have hqL : q < C.verts.length := hC.2.1 ▸ hq_e
    have hJ_C := hC.edge_joins ⟨q, hq_e⟩
    have hJ_P := (hP.2.2.2.2 ⟨m, hm_e⟩).2.2
    have hEL := hP.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : m < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : m + 1 < P.verts.length)] at hJ_P
    simp only [Fin.getElem_fin] at hJ_P hJ_C
    have hedge_eq : G.edge ⟨C.edges[q]'hq_e, hC.edge_lt ⟨q, hq_e⟩⟩ =
        G.edge ⟨P.edges[m]'hm_e, (hP.2.2.2.2 ⟨m, hm_e⟩).1⟩ := by
      congr 1; exact Fin.ext hq_eq
    rw [hedge_eq] at hJ_C
    have hne_P : P.verts[m]'(by omega) ≠ P.verts[m + 1]'(by omega) := fun heq => by
      have := (List.Nodup.getElem_inj_iff hndP).mp heq; omega
    have hp_get1 : C.verts[q]'hqL = P.verts[m]'(by omega) ∧
        C.verts[(q + 1) % C.verts.length]'(Nat.mod_lt _ hL) = P.verts[m + 1]'(by omega) ∨
        C.verts[q]'hqL = P.verts[m + 1]'(by omega) ∧
        C.verts[(q + 1) % C.verts.length]'(Nat.mod_lt _ hL) = P.verts[m]'(by omega) := by
      rcases hJ_P with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJ_C with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact Or.inl ⟨c1.symm.trans h1, c2.symm.trans h2⟩
      · exact Or.inr ⟨c2.symm.trans h2, c1.symm.trans h1⟩
      · exact Or.inr ⟨c1.symm.trans h1, c2.symm.trans h2⟩
      · exact Or.inl ⟨c2.symm.trans h2, c1.symm.trans h1⟩
    rcases hp_get1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have h1 : p1 = q := by dsimp only [p1]; rw [← ha]; exact List.Nodup.idxOf_getElem hndC q hqL
      have h2 : p2 = (q + 1) % C.verts.length := by
        dsimp only [p2]; rw [← hb]; exact List.Nodup.idxOf_getElem hndC _ (Nat.mod_lt _ hL)
      rw [h1, h2]
    · right
      have h1 : p2 = q := by dsimp only [p2]; rw [← ha]; exact List.Nodup.idxOf_getElem hndC q hqL
      have h2 : p1 = (q + 1) % C.verts.length := by
        dsimp only [p1]; rw [← hb]; exact List.Nodup.idxOf_getElem hndC _ (Nat.mod_lt _ hL)
      rw [h1, h2]
  have hlen_le : a₁ - a₀ + 1 ≤ C.verts.length := by
    let f : Fin (a₁ - a₀ + 1) → Fin C.verts.length := fun r =>
      ⟨C.verts.idxOf (P.verts[a₀ + r.1]'(by omega)), hpos_lt (a₀ + r.1) (by omega) (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      have hidx : C.verts.idxOf (P.verts[a₀ + r₁.1]'(by omega)) =
          C.verts.idxOf (P.verts[a₀ + r₂.1]'(by omega)) := congrArg Fin.val heq
      have hg1 := List.getElem_idxOf (hpos_lt (a₀ + r₁.1) (by omega) (by omega))
      have hg2 := List.getElem_idxOf (hpos_lt (a₀ + r₂.1) (by omega) (by omega))
      have hveq : P.verts[a₀ + r₁.1]'(by omega) = P.verts[a₀ + r₂.1]'(by omega) := by
        rw [← hg1, ← hg2]; congr 1
      have := (List.Nodup.getElem_inj_iff hndP).mp hveq
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa using hcard
  by_cases h01 : a₀ = a₁
  · subst h01
    refine ⟨C.verts.idxOf (P.verts[a₀]'ha1lt), 1, by omega, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hvP, hvC⟩
      rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
      have hkeq : k = a₀ := by have := (hV_iff ⟨k, hk⟩).mp hvC; dsimp only at this; omega
      refine ⟨0, by omega, ?_⟩
      rw [Nat.add_zero, Nat.mod_eq_of_lt (hpos_lt a₀ (le_refl _) (le_refl _)),
        List.getD_eq_getElem _ _ (hpos_lt a₀ (le_refl _) (le_refl _)), List.getElem_idxOf]
      congr 1; exact hkeq.symm
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.add_zero, Nat.mod_eq_of_lt (hpos_lt a₀ (le_refl _) (le_refl _)),
        List.getD_eq_getElem _ _ (hpos_lt a₀ (le_refl _) (le_refl _)), List.getElem_idxOf]
      exact ⟨List.getElem_mem ha1lt, (hV_iff ⟨a₀, ha1lt⟩).mpr ⟨le_refl _, le_refl _⟩⟩
  · have ha01_lt : a₀ < a₁ := by omega
    -- Check `L ≤ 2` vs `L ≥ 3`.
    by_cases hL2 : C.verts.length ≤ 2
    · -- Since `a₁ - a₀ + 1 ≥ 2` and `a₁ - a₀ + 1 ≤ C.verts.length ≤ 2`, `K = all of C.verts`!
      refine ⟨0, C.verts.length, le_refl _, ?_⟩
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hvC⟩
        rcases List.mem_iff_getElem.mp hvC with ⟨q, hq, rfl⟩
        exact ⟨q, hq, by rw [Nat.zero_add, Nat.mod_eq_of_lt hq, List.getD_eq_getElem _ _ hq]⟩
      · rintro ⟨q, hq, rfl⟩
        rw [Nat.zero_add, Nat.mod_eq_of_lt hq, List.getD_eq_getElem _ _ hq]
        refine ⟨?_, List.getElem_mem hq⟩
        have hlen2 : C.verts.length = 2 := by omega
        have h1 : P.verts[a₀]'(by omega) ∈ C.verts := (hV_iff ⟨a₀, by omega⟩).mpr ⟨le_refl _, ha01⟩
        have h2 : P.verts[a₀ + 1]'(by omega) ∈ C.verts :=
          (hV_iff ⟨a₀ + 1, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hne : P.verts[a₀]'(by omega) ≠ P.verts[a₀ + 1]'(by omega) := fun heq => by
          have := (List.Nodup.getElem_inj_iff hndP).mp heq; omega
        rcases List.mem_iff_getElem.mp h1 with ⟨q₁, hq₁, hq₁_eq⟩
        rcases List.mem_iff_getElem.mp h2 with ⟨q₂, hq₂, hq₂_eq⟩
        have hq12 : q₁ ≠ q₂ := fun h => hne (by rw [← hq₁_eq, ← hq₂_eq]; congr 1)
        have hcases : q = q₁ ∨ q = q₂ := by omega
        rcases hcases with rfl | rfl
        · rw [hq₁_eq]; exact List.getElem_mem _
        · rw [hq₂_eq]; exact List.getElem_mem _
    · -- `C.verts.length ≥ 3`: step direction `+1` or `-1` is constant on `[a₀, a₁)`!
      have hmod_inv : ∀ a b : ℕ, a < C.verts.length → b < C.verts.length →
          (a + 1) % C.verts.length = (b + 1) % C.verts.length → a = b := by
        intro a b ha hb heq
        by_cases ha1 : a + 1 = C.verts.length <;> by_cases hb1 : b + 1 = C.verts.length
        · omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      rcases hadj_step a₀ (le_refl _) ha01_lt with hfwd0 | hbwd0
      · -- Forward direction: `idx(a₀ + d) = (idx(a₀) + d) % L` for all `d ≤ a₁ - a₀`!
        have hfwd : ∀ d (hd : d ≤ a₁ - a₀),
            C.verts.idxOf (P.verts[a₀ + d]'(by omega)) =
              (C.verts.idxOf (P.verts[a₀]'(by omega)) + d) % C.verts.length := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih =>
            intro hd
            cases d with
            | zero =>
              simp only [Nat.add_zero]
              exact (Nat.mod_eq_of_lt (hpos_lt a₀ (le_refl _) ha01)).symm
            | succ d =>
              rcases Nat.eq_zero_or_pos d with rfl | hdpos
              · simpa using hfwd0
              · have ih_d := ih d (by omega) (by omega)
                have ih_prev := ih (d - 1) (by omega) (by omega)
                rcases hadj_step (a₀ + d) (by omega) (by omega) with hstep | hback
                · have hge : P.verts[a₀ + (d + 1)]'(by omega) = P.verts[a₀ + d + 1]'(by omega) := by
                    congr 1
                  rw [hge, hstep, ih_d, Nat.mod_add_mod, Nat.add_assoc]
                · exfalso
                  have hprev_step : C.verts.idxOf (P.verts[a₀ + d]'(by omega)) =
                      (C.verts.idxOf (P.verts[a₀ + (d - 1)]'(by omega)) + 1) % C.verts.length := by
                    rw [ih_d, ih_prev, Nat.mod_add_mod]
                    congr 1; omega
                  have heq_idx := hmod_inv _ _ (hpos_lt (a₀ + d + 1) (by omega) (by omega))
                    (hpos_lt (a₀ + (d - 1)) (by omega) (by omega)) (hback.symm.trans hprev_step)
                  have hg1 := List.getElem_idxOf (hpos_lt (a₀ + d + 1) (by omega) (by omega))
                  have hg2 := List.getElem_idxOf (hpos_lt (a₀ + (d - 1)) (by omega) (by omega))
                  have hveq : P.verts[a₀ + d + 1]'(by omega) = P.verts[a₀ + (d - 1)]'(by omega) := by
                    rw [← hg1, ← hg2]; congr 1
                  have := (List.Nodup.getElem_inj_iff hndP).mp hveq; omega
        refine ⟨C.verts.idxOf (P.verts[a₀]'(by omega)), a₁ - a₀ + 1, hlen_le, ?_⟩
        ext v; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hvP, hvC⟩
          rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
          have ⟨hlo, hhi⟩ := (hV_iff ⟨k, hk⟩).mp hvC
          dsimp only at hlo hhi
          refine ⟨k - a₀, by omega, ?_⟩
          have heq_k : a₀ + (k - a₀) = k := by omega
          have hmod := hfwd (k - a₀) (by omega)
          rw [← hmod, List.getD_eq_getElem _ _ (hpos_lt (a₀ + (k - a₀)) (by omega) (by omega)),
            List.getElem_idxOf]
          congr 1
        · rintro ⟨d, hd, rfl⟩
          have hmod := hfwd d (by omega)
          rw [← hmod, List.getD_eq_getElem _ _ (hpos_lt (a₀ + d) (by omega) (by omega)),
            List.getElem_idxOf]
          exact ⟨List.getElem_mem _, (hV_iff ⟨a₀ + d, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      · -- Backward direction: `idx(a₀ + d) = (idx(a₀ + d + 1) + 1) % L` for all `d < a₁ - a₀`!
        have hbwd : ∀ d (hd : d < a₁ - a₀),
            C.verts.idxOf (P.verts[a₀ + d]'(by omega)) =
              (C.verts.idxOf (P.verts[a₀ + d + 1]'(by omega)) + 1) % C.verts.length := by
          intro d
          induction d with
          | zero => intro _; simpa using hbwd0
          | succ d ih =>
            intro hd
            have ih_d := ih (by omega)
            rcases hadj_step (a₀ + (d + 1)) (by omega) (by omega) with hfwd_step | hback
            · exfalso
              have hsame : C.verts.idxOf (P.verts[a₀ + (d + 1) + 1]'(by omega)) =
                  C.verts.idxOf (P.verts[a₀ + d]'(by omega)) := by
                rw [hfwd_step]; simpa [show a₀ + d + 1 = a₀ + (d + 1) by omega] using ih_d.symm
              have hg1 := List.getElem_idxOf (hpos_lt (a₀ + (d + 1) + 1) (by omega) (by omega))
              have hg2 := List.getElem_idxOf (hpos_lt (a₀ + d) (by omega) (by omega))
              have hveq : P.verts[a₀ + (d + 1) + 1]'(by omega) = P.verts[a₀ + d]'(by omega) := by
                rw [← hg1, ← hg2]; congr 1
              have := (List.Nodup.getElem_inj_iff hndP).mp hveq; omega
            · exact hback
        have hbwd_dist : ∀ d (hd : d ≤ a₁ - a₀),
            C.verts.idxOf (P.verts[a₁ - d]'(by omega)) =
              (C.verts.idxOf (P.verts[a₁]'ha1lt) + d) % C.verts.length := by
          intro d
          induction d with
          | zero =>
            intro _; simp only [Nat.sub_zero, Nat.add_zero]
            exact (Nat.mod_eq_of_lt (hpos_lt a₁ ha01 (le_refl _))).symm
          | succ d ih =>
            intro hd
            have ih_d := ih (by omega)
            have hstep := hbwd (a₁ - a₀ - (d + 1)) (by omega)
            have h1 : a₀ + (a₁ - a₀ - (d + 1)) = a₁ - (d + 1) := by omega
            have h2 : a₀ + (a₁ - a₀ - (d + 1)) + 1 = a₁ - d := by omega
            have hg1 : P.verts[a₀ + (a₁ - a₀ - (d + 1))]'(by omega) = P.verts[a₁ - (d + 1)]'(by omega) := by congr 1
            have hg2 : P.verts[a₀ + (a₁ - a₀ - (d + 1)) + 1]'(by omega) = P.verts[a₁ - d]'(by omega) := by congr 1
            rw [hg1, hg2] at hstep
            rw [hstep, ih_d, Nat.mod_add_mod, Nat.add_assoc]
        refine ⟨C.verts.idxOf (P.verts[a₁]'ha1lt), a₁ - a₀ + 1, hlen_le, ?_⟩
        ext v; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hvP, hvC⟩
          rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
          have ⟨hlo, hhi⟩ := (hV_iff ⟨k, hk⟩).mp hvC
          dsimp only at hlo hhi
          refine ⟨a₁ - k, by omega, ?_⟩
          have hmod := hbwd_dist (a₁ - k) (by omega)
          rw [← hmod, List.getD_eq_getElem _ _ (hpos_lt (a₁ - (a₁ - k)) (by omega) (by omega)),
            List.getElem_idxOf]
          congr 1; omega
        · rintro ⟨d, hd, rfl⟩
          have hmod := hbwd_dist d (by omega)
          rw [← hmod, List.getD_eq_getElem _ _ (hpos_lt (a₁ - d) (by omega) (by omega)),
            List.getElem_idxOf]
          exact ⟨List.getElem_mem _, (hV_iff ⟨a₁ - d, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

/-- Helper: given `k ≥ 1` pairwise disjoint nonempty segments `S : Fin k → Set ℕ` of a duplicate-free
list `Ω`, and representatives `t : Fin k → ℕ` with `t r ∈ S r` forming a `CyclicSublist` of `Ω`,
there exists a rotation `rot` of `Ω` and strictly ordered intervals `0 = lo 0 ≤ hi 0 < lo 1 ≤ hi 1
< … < lo (k-1) ≤ hi (k-1) < Ω.length` such that each `S r` consists of the elements of
`Ω.rotate rot` at indices `lo r ≤ q ≤ hi r`. Moreover, ANY choice of representatives `w r ∈ S r`
forms a `CyclicSublist` of `Ω`. -/
theorem cyclicSublist_segments_intervals {Ω : List ℕ} (hΩ : Ω.Nodup) {k : ℕ} (hk : 0 < k)
    (S : Fin k → Set ℕ) (hseg : ∀ r : Fin k, IsSegment Ω (S r))
    (hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂))
    (t : Fin k → ℕ) (ht : ∀ r : Fin k, t r ∈ S r)
    (ht_cyc : CyclicSublist (List.ofFn t) Ω) :
    (∃ rot : ℕ, ∃ lo hi : Fin k → ℕ,
      lo ⟨0, hk⟩ = 0 ∧
      (∀ r : Fin k, lo r ≤ hi r ∧ hi r < Ω.length) ∧
      (∀ r₁ r₂ : Fin k, r₁ < r₂ → hi r₁ < lo r₂) ∧
      (∀ r : Fin k, ∀ v : ℕ, v ∈ S r ↔
        ∃ q, lo r ≤ q ∧ q ≤ hi r ∧ ∃ hq : q < (Ω.rotate rot).length, (Ω.rotate rot)[q]'hq = v)) ∧
    (∀ w : Fin k → ℕ, (∀ r : Fin k, w r ∈ S r) → CyclicSublist (List.ofFn w) Ω) := by
  have hΩ_pos : 0 < Ω.length := by
    have ht0 := ht_cyc.subset (t ⟨0, hk⟩) (List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩)
    exact List.length_pos_of_mem ht0
  -- Rotate `Ω` so `S 0` starts at index `0`!
  obtain ⟨start0, len0, hlen0_le, hS0_eq⟩ := hseg ⟨0, hk⟩
  have hlen0_pos : 0 < len0 := by
    have h0 := ht ⟨0, hk⟩
    rw [hS0_eq] at h0
    rcases h0 with ⟨j, hj, _⟩; omega
  let rot := start0 % Ω.length
  let Ω' := Ω.rotate rot
  have hΩ'_len : Ω'.length = Ω.length := List.length_rotate Ω rot
  have hΩ'_nd : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hΩ'_get : ∀ j (hj : j < Ω.length),
      Ω'[j]'(hΩ'_len.symm ▸ hj) = Ω.getD ((start0 + j) % Ω.length) 0 := by
    intro j hj
    dsimp only [Ω', rot]
    rw [List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hΩ_pos)]
    congr 1
    rw [Nat.add_comm j (start0 % Ω.length), Nat.mod_add_mod]
  have hS0_rot : ∀ v, v ∈ S ⟨0, hk⟩ ↔
      ∃ q < len0, ∃ hq : q < Ω'.length, Ω'[q]'hq = v := by
    intro v
    rw [hS0_eq]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, by omega, hΩ'_get j (by omega)⟩
    · rintro ⟨q, hq, _, rfl⟩
      exact ⟨q, hq, (hΩ'_get q (by omega)).symm⟩
  -- Every `S r` is a segment of `Ω'`, and for `r > 0` it avoids `[0, len0)`, so it doesn't wrap!
  have hS_bounds : ∀ r : Fin k, ∃ lo hi : ℕ, lo ≤ hi ∧ hi < Ω.length ∧
      ∀ v, v ∈ S r ↔ ∃ q, lo ≤ q ∧ q ≤ hi ∧ ∃ hq : q < Ω'.length, Ω'[q]'hq = v := by
    intro r
    by_cases hr0 : r.1 = 0
    · have hreq : r = ⟨0, hk⟩ := Fin.ext hr0
      subst hreq
      refine ⟨0, len0 - 1, by omega, by omega, fun v => ?_⟩
      rw [hS0_rot]
      constructor
      · rintro ⟨q, hq, hql, rfl⟩; exact ⟨q, Nat.zero_le _, by omega, hql, rfl⟩
      · rintro ⟨q, _, hq, hql, rfl⟩; exact ⟨q, by omega, hql, rfl⟩
    · obtain ⟨ir, lenr, hlenr_le, hSr_eq⟩ := hseg r
      have hlenr_pos : 0 < lenr := by
        have hr := ht r; rw [hSr_eq] at hr
        rcases hr with ⟨j, hj, _⟩; omega
      let lo := (ir % Ω.length + Ω.length - rot) % Ω.length
      have hlo_lt : lo < Ω.length := Nat.mod_lt _ hΩ_pos
      have hshift : ∀ j < lenr, (lo + j) % Ω.length < Ω'.length ∧
          Ω'[(lo + j) % Ω.length]'(by rw [hΩ'_len]; exact Nat.mod_lt _ hΩ_pos) =
            Ω.getD ((ir + j) % Ω.length) 0 := by
        intro j _
        refine ⟨by rw [hΩ'_len]; exact Nat.mod_lt _ hΩ_pos, ?_⟩
        rw [hΩ'_get ((lo + j) % Ω.length) (Nat.mod_lt _ hΩ_pos)]
        congr 1
        have hrot_lt : rot < Ω.length := Nat.mod_lt _ hΩ_pos
        have hir_lt : ir % Ω.length < Ω.length := Nat.mod_lt _ hΩ_pos
        rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod (start0 + lo)]
        have hsum : (start0 + lo) % Ω.length = ir % Ω.length := by
          rw [Nat.add_mod, show start0 % Ω.length = rot from rfl]
          dsimp only [lo]
          rw [Nat.mod_mod, Nat.add_mod_mod]
          have : rot + (ir % Ω.length + Ω.length - rot) = ir % Ω.length + Ω.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
        rw [hsum, Nat.mod_add_mod]
      -- Because `S r` is disjoint from `S 0 = [0, len0)`, `lo + j` can never hit `0`!
      have hno_zero : ∀ j < lenr, (lo + j) % Ω.length ≠ 0 := by
        intro j hj h0
        have hv_r : Ω'[0]'(by omega) ∈ S r := by
          rw [hSr_eq]; refine ⟨j, hj, ?_⟩
          have hsh := (hshift j hj).2
          have hge : Ω'[(lo + j) % Ω.length]'(by rw [hΩ'_len]; exact Nat.mod_lt _ hΩ_pos) =
              Ω'[0]'(by omega) := by congr 1
          rw [hge] at hsh; exact hsh.symm
        have hv_0 : Ω'[0]'(by omega) ∈ S ⟨0, hk⟩ :=
          (hS0_rot _).mpr ⟨0, hlen0_pos, by omega, rfl⟩
        exact Set.disjoint_left.mp (hdisj r ⟨0, hk⟩ (fun h => hr0 (congrArg Fin.val h))) hv_r hv_0
      have hno_wrap : lo + (lenr - 1) < Ω.length := by
        by_contra hge
        have hj_lt : Ω.length - lo < lenr := by omega
        have hbad := hno_zero (Ω.length - lo) hj_lt
        have : lo + (Ω.length - lo) = Ω.length := by omega
        rw [this, Nat.mod_self] at hbad; exact hbad rfl
      refine ⟨lo, lo + (lenr - 1), by omega, hno_wrap, fun v => ?_⟩
      rw [hSr_eq]; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨lo + j, by omega, by omega, by omega, ?_⟩
        have hsh := (hshift j hj).2
        have hmod : (lo + j) % Ω.length = lo + j := Nat.mod_eq_of_lt (by omega)
        simpa only [hmod] using hsh
      · rintro ⟨q, hqlo, hqhi, _, rfl⟩
        refine ⟨q - lo, by omega, ?_⟩
        have hsh := (hshift (q - lo) (by omega)).2
        have hmod : (lo + (q - lo)) % Ω.length = q := by
          have : lo + (q - lo) = q := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        simpa only [hmod] using hsh.symm
  choose lo hi hlo_hi hhi_lt hS_iff using hS_bounds
  -- Adjust `lo 0` if needed (it is already 0, since `Ω'[0] ∈ S 0`!).
  have hlo0 : lo ⟨0, hk⟩ = 0 := by
    have h0_mem : Ω'[0]'(by omega) ∈ S ⟨0, hk⟩ := (hS0_rot _).mpr ⟨0, hlen0_pos, by omega, rfl⟩
    rcases (hS_iff ⟨0, hk⟩ _).mp h0_mem with ⟨q, hqlo, _, hql, hqeq⟩
    have hq0 : q = 0 := (List.Nodup.getElem_inj_iff hΩ'_nd).mp hqeq
    omega
  -- For any `r`, `Ω'.idxOf (t r)` lies in `[lo r, hi r]`.
  have ht_idx : ∀ r : Fin k, lo r ≤ Ω'.idxOf (t r) ∧ Ω'.idxOf (t r) ≤ hi r := by
    intro r
    rcases (hS_iff r (t r)).mp (ht r) with ⟨q, hqlo, hqhi, hql, hqeq⟩
    rw [← hqeq, List.Nodup.idxOf_getElem hΩ'_nd q hql]
    exact ⟨hqlo, hqhi⟩
  -- For any `r₁ ≠ r₂`, the intervals `[lo r₁, hi r₁]` and `[lo r₂, hi r₂]` are disjoint!
  have hdisj_int : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → hi r₁ < lo r₂ ∨ hi r₂ < lo r₁ := by
    intro r₁ r₂ hne
    by_contra hnot
    push Not at hnot
    let q := max (lo r₁) (lo r₂)
    have hq1 : lo r₁ ≤ q := le_max_left _ _
    have hq2 : lo r₂ ≤ q := le_max_right _ _
    have hq3 : q ≤ hi r₁ := max_le (hlo_hi r₁) hnot.1
    have hq4 : q ≤ hi r₂ := max_le hnot.2 (hlo_hi r₂)
    have hq_lt : q < Ω'.length := by have := hhi_lt r₁; omega
    have hv1 : Ω'[q]'hq_lt ∈ S r₁ := (hS_iff r₁ _).mpr ⟨q, hq1, hq3, hq_lt, rfl⟩
    have hv2 : Ω'[q]'hq_lt ∈ S r₂ := (hS_iff r₂ _).mpr ⟨q, hq2, hq4, hq_lt, rfl⟩
    exact Set.disjoint_left.mp (hdisj r₁ r₂ hne) hv1 hv2
  -- Prove `r₁ < r₂ → hi r₁ < lo r₂` using `CyclicSublist (List.ofFn t) Ω'`!
  have ht_cyc' : CyclicSublist (List.ofFn t) Ω' := ht_cyc.to_rotate rot
  have hord : ∀ r₁ r₂ : Fin k, r₁ < r₂ → hi r₁ < lo r₂ := by
    intro r₁ r₂ hlt
    by_cases hr1 : r₁.1 = 0
    · have hreq : r₁ = ⟨0, hk⟩ := Fin.ext hr1
      subst hreq
      rcases hdisj_int ⟨0, hk⟩ r₂ (ne_of_lt hlt) with h | h
      · exact h
      · omega
    · have h0_lt1 : (⟨0, hk⟩ : Fin k) < r₁ := Fin.mk_lt_mk.mpr (by omega)
      have h0_lt2 : (⟨0, hk⟩ : Fin k) < r₂ := lt_trans h0_lt1 hlt
      have hhi0_lt1 : hi ⟨0, hk⟩ < lo r₁ := by
        rcases hdisj_int ⟨0, hk⟩ r₁ (ne_of_lt h0_lt1) with h | h <;> omega
      have hhi0_lt2 : hi ⟨0, hk⟩ < lo r₂ := by
        rcases hdisj_int ⟨0, hk⟩ r₂ (ne_of_lt h0_lt2) with h | h <;> omega
      have ht_nd : (List.ofFn t).Nodup := ht_cyc'.nodup hΩ'_nd
      have hcb_fn : CyclicBetween ((List.ofFn t).idxOf (t ⟨0, hk⟩))
          ((List.ofFn t).idxOf (t r₂)) ((List.ofFn t).idxOf (t r₁)) := by
        have hi0 : (List.ofFn t).idxOf (t ⟨0, hk⟩) = 0 := by
          have := List.Nodup.idxOf_getElem ht_nd 0 (by simp [hk]); simpa using this
        have hi1 : (List.ofFn t).idxOf (t r₁) = r₁.1 := by
          have := List.Nodup.idxOf_getElem ht_nd r₁.1 (by simp); simpa using this
        have hi2 : (List.ofFn t).idxOf (t r₂) = r₂.1 := by
          have := List.Nodup.idxOf_getElem ht_nd r₂.1 (by simp); simpa using this
        rw [hi0, hi1, hi2]
        unfold CyclicBetween; split_ifs <;> omega
      have hcb_Ω' : CyclicBetween (Ω'.idxOf (t ⟨0, hk⟩)) (Ω'.idxOf (t r₂)) (Ω'.idxOf (t r₁)) :=
        (ht_cyc'.cyclicBetween_iff hΩ'_nd (List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩)
          (List.mem_ofFn.mpr ⟨r₂, rfl⟩) (List.mem_ofFn.mpr ⟨r₁, rfl⟩)).mp hcb_fn
      have ht0 := ht_idx ⟨0, hk⟩
      have ht1 := ht_idx r₁
      have ht2 := ht_idx r₂
      have ht1_lt_t2 : Ω'.idxOf (t r₁) < Ω'.idxOf (t r₂) := by
        unfold CyclicBetween at hcb_Ω'
        split_ifs at hcb_Ω' <;> omega
      rcases hdisj_int r₁ r₂ (ne_of_lt hlt) with h | h
      · exact h
      · omega
  refine ⟨⟨rot, lo, hi, hlo0, fun r => ⟨hlo_hi r, hhi_lt r⟩, hord, hS_iff⟩, ?_⟩
  -- Second claim: ANY `w r ∈ S r` has strictly increasing `Ω'.idxOf (w r)`, hence `CyclicSublist`!
  intro w hw
  have hw_idx : ∀ r : Fin k, lo r ≤ Ω'.idxOf (w r) ∧ Ω'.idxOf (w r) ≤ hi r := by
    intro r
    rcases (hS_iff r (w r)).mp (hw r) with ⟨q, hqlo, hqhi, hql, hqeq⟩
    rw [← hqeq, List.Nodup.idxOf_getElem hΩ'_nd q hql]
    exact ⟨hqlo, hqhi⟩
  have hw_mem : ∀ x ∈ List.ofFn w, x ∈ Ω' := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨r, rfl⟩
    rcases (hS_iff r (w r)).mp (hw r) with ⟨q, _, _, hql, hqeq⟩
    exact hqeq ▸ List.getElem_mem hql
  have hw_nd : (List.ofFn w).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < k := by simpa using ha
    have hb' : b < k := by simpa using hb
    simp only [List.getElem_ofFn] at heq
    by_contra hne
    have hne_fin : (⟨a, ha'⟩ : Fin k) ≠ ⟨b, hb'⟩ := fun h => hne (Fin.ext (show a = b from congrArg (fun x : Fin k => x.1) h))
    exact Set.disjoint_left.mp (hdisj ⟨a, ha'⟩ ⟨b, hb'⟩ hne_fin) (hw ⟨a, ha'⟩) (heq ▸ hw ⟨b, hb'⟩)
  have hcyc' : CyclicSublist (List.ofFn w) Ω' := by
    apply cyclicSublist_of_triple_order hΩ'_nd hw_nd hw_mem
    intro a b c ha hb hc hab hbc
    have ha' : a < k := by simpa using ha
    have hb' : b < k := by simpa using hb
    have hc' : c < k := by simpa using hc
    simp only [List.getElem_ofFn]
    have hwa := hw_idx ⟨a, ha'⟩
    have hwb := hw_idx ⟨b, hb'⟩
    have hwc := hw_idx ⟨c, hc'⟩
    have hab_i := hord ⟨a, ha'⟩ ⟨b, hb'⟩ (Fin.mk_lt_mk.mpr hab)
    have hbc_i := hord ⟨b, hb'⟩ ⟨c, hc'⟩ (Fin.mk_lt_mk.mpr hbc)
    unfold CyclicBetween; split_ifs <;> omega
  exact hcyc'.of_rotate

namespace TracedMap

/-- Build a `FlagPath` in `T.map` from a society vertex `P.first` to a flag on the positively
oriented cycle track `Γ_j = T.posTrace (T.fullTrace ...)` by truncating an orthogonal radial path
`P` at its first node on `Γ_j` and replacing each non-vortex cell passage by its `cellData` chord
(Section 10). -/
private theorem radial_prefix_to_flagPath {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (hsep : T.SeparatesCenter (T.fullTrace hR hG hAv))
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hfirst : P.first ∈ S.sites)
    (hlast : P.last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR hG hAv)).verts) :
    let Γ := T.posTrace (T.fullTrace hR hG hAv)
    ∃ (b : ℕ) (hb : b < P.verts.length) (p : Fin Γ.length) (fs : Fin T.map.F)
      (Q : List (Fin T.map.F)),
      P.verts[b]'hb ∈ C.verts ∧
      T.map.lab fs = some P.first ∧
      T.map.lab Γ[p] = some (P.verts[b]'hb) ∧
      T.map.toMap.FlagPath (Quot.mk T.map.vStep fs) (Quot.mk T.map.vStep Γ[p]) Q ∧
      (∀ f ∈ Q, ∃ v ∈ P.verts, T.map.lab f = some v) ∧
      (∀ f ∈ Q, ∀ c ∈ Γ, ¬ T.map.SameVertex c f) ∧
      (∀ f ∈ Q, ¬ T.map.OnCycle Γ f) := by
  classical
  intro Γ
  let F := T.fullTrace hR hG hAv
  have hΓ_cyc : T.map.IsCycle Γ := T.posTrace_isCycle (T.fullTrace_isCycle hR hG hAv)
  have hΓ_sep : T.SeparatesCenter Γ := fun h => hsep ((T.posTrace_sameFaceSide_iff F _ _).mp h)
  -- `T.trackNodes Γ = T.trackNodes F` (both equal `cycleNodes R C`)!
  obtain ⟨vs, hvs_labs, hvs_cyc⟩ := T.posTrace_fullTrace_verts_cyclicSublist hR hG hAv
  have htrack_eq : T.trackNodes Γ = T.trackNodes F := by
    ext v
    constructor
    · rintro ⟨c, hc, hlc⟩
      have hm : some v ∈ Γ.map T.map.lab := List.mem_map.mpr ⟨c, hc, hlc⟩
      rw [hvs_labs, List.mem_map] at hm
      rcases hm with ⟨w, hw, heq⟩
      have hv_in_C : v ∈ C.verts := (T.mem_orientedVerts_iff hR hG hAv v).mp (hvs_cyc.subset v (Option.some.inj heq ▸ hw))
      have hv_node : R.map.IsNode v := (T.isNode_iff v).mp ⟨c, hlc⟩
      rw [T.trackNodes_fullTrace hR hG hAv]
      change v ∈ Rendition.cycleNodes R C
      unfold Rendition.cycleNodes
      exact List.mem_filter.mpr ⟨hv_in_C, by simp [hv_node]⟩
    · intro hvF
      have hlen_eq : Γ.length = F.length := by
        unfold Γ posTrace
        split_ifs
        · exact Map.alignOrient_length _ _
        · rw [Map.reverseCycle_length, Map.alignOrient_length]
      have hvs_nd : vs.Nodup := hvs_cyc.nodup (T.orientedVerts_nodup hR hG hAv)
      have hvs_sub : ∀ w ∈ vs, w ∈ Rendition.cycleNodes R C := by
        intro w hw
        have hm : some w ∈ Γ.map T.map.lab := by rw [hvs_labs]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
        rcases List.mem_map.mp hm with ⟨c, hc, hlc⟩
        have hw_C : w ∈ C.verts := (T.mem_orientedVerts_iff hR hG hAv w).mp (hvs_cyc.subset w hw)
        have hw_n : R.map.IsNode w := (T.isNode_iff w).mp ⟨c, hlc⟩
        unfold Rendition.cycleNodes; exact List.mem_filter.mpr ⟨hw_C, by simp [hw_n]⟩
      have hcn_nd : (Rendition.cycleNodes R C).Nodup :=
        (Rendition.cycleNodes_sublist_verts R C).nodup hG.1.2.2.1
      have hvs_len : vs.length = (Rendition.cycleNodes R C).length := by
        have h1 := congrArg List.length hvs_labs
        simp only [List.length_map] at h1
        rw [← h1, hlen_eq, T.fullTrace_length hR hG hAv]
      have hfin_eq : vs.toFinset = (Rendition.cycleNodes R C).toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; exact List.mem_toFinset.mpr (hvs_sub w (List.mem_toFinset.mp hw))
        · rw [List.toFinset_card_of_nodup hvs_nd, List.toFinset_card_of_nodup hcn_nd, hvs_len]
      rw [T.trackNodes_fullTrace hR hG hAv] at hvF
      have hv_vs : v ∈ vs := List.mem_toFinset.mp (hfin_eq ▸ List.mem_toFinset.mpr hvF)
      have hm : some v ∈ Γ.map T.map.lab := by rw [hvs_labs]; exact List.mem_map.mpr ⟨v, hv_vs, rfl⟩
      exact List.mem_map.mp hm
  have hI_eq : (T.innerSubgraph arcChoice Γ).verts = (T.innerSubgraph arcChoice F).verts := by
    have hside_eq : ∀ z, T.onDiskSide Γ z ↔ T.onDiskSide F z :=
      fun z => T.posTrace_sameFaceSide_iff F z T.centerFlag
    ext v
    simp only [innerSubgraph, Set.mem_union, Set.mem_ofPred_eq, htrack_eq, hside_eq]
  have hlast_Γ : P.last ∈ (T.innerSubgraph arcChoice Γ).verts := hI_eq.symm ▸ hlast
  obtain ⟨_, _, hIO_inter, _, _, _, hsites_O, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ_cyc hΓ_sep
  -- `P` must hit `T.trackNodes Γ` at some position!
  have hP_pos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have hex_hit : ∃ m : ℕ, ∃ hm : m < P.verts.length, P.verts[m]'hm ∈ T.trackNodes Γ := by
    by_contra hno
    push Not at hno
    have hpref := T.path_prefix_in_outer hR hCyl arcChoice hΓ_cyc hΓ_sep hP (hsites_O _ hfirst)
      (show P.verts.length - 1 < P.verts.length by omega)
      (fun k hk => hno k (by omega))
    have hlast_O : P.verts[P.verts.length - 1]'(by omega) ∈ (T.outerSubgraph arcChoice Γ).verts :=
      hpref.1 (P.verts.length - 1) (le_refl _)
    have hlast_eq : P.last = P.verts[P.verts.length - 1]'(by omega) := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp [show P.verts.length - 1 < P.verts.length by omega]
    have htr : P.verts[P.verts.length - 1]'(by omega) ∈ T.trackNodes Γ := by
      rw [← hIO_inter]; exact ⟨hlast_eq ▸ hlast_Γ, hlast_O⟩
    exact hno (P.verts.length - 1) (by omega) htr
  let b := Nat.find hex_hit
  have hb_spec := Nat.find_spec hex_hit
  have hb : b < P.verts.length := hb_spec.1
  have hb_tr : P.verts[b]'hb ∈ T.trackNodes Γ := hb_spec.2
  have hb_min : ∀ m (hm : m < b), P.verts[m]'(by omega) ∉ T.trackNodes Γ := by
    intro m hm htr
    exact Nat.find_min hex_hit hm ⟨by omega, htr⟩
  have hb_in_C : P.verts[b]'hb ∈ C.verts :=
    T.trackNodes_fullTrace_subset hR hG hAv (htrack_eq ▸ hb_tr)
  -- Locate `p : Fin Γ.length` with `T.map.lab Γ[p] = some (P.verts[b]'hb)`.
  obtain ⟨c_p, hc_p, hlab_p⟩ := hb_tr
  rcases List.mem_iff_getElem.mp hc_p with ⟨p_i, hp_i, rfl⟩
  let p : Fin Γ.length := ⟨p_i, hp_i⟩
  -- Locate `fs : Fin T.map.F` with `T.map.lab fs = some P.first`.
  obtain ⟨fs, hfs⟩ := (T.isNode_iff P.first).mpr (hR.site_isNode hfirst)
  -- Every edge `P.edges[m]` (`m < b`) lies in `O(Γ)`, hence in an non-vortex cell `≠ R.center`!
  have hpref_b := T.path_prefix_in_outer hR hCyl arcChoice hΓ_cyc hΓ_sep hP (hsites_O _ hfirst) hb hb_min
  have hedge_not_ctr : ∀ m (hm : m < b),
      (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m, by have := hP.2.2.1; omega⟩).1).1 ≠ R.center := by
    intro m hm hEq
    have hm_e : m < P.edges.length := by have := hP.2.2.1; omega
    have heO := hpref_b.2.1 m hm
    rcases heO with ⟨idx, hout, he_idx⟩
    have hidx_eq : idx = Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m, hm_e⟩).1 :=
      Rendition.cellOfEdge_unique hR _ he_idx
    have hidx_ctr : idx = ⟨R.center, hCyl.1⟩ := Fin.ext (by rw [hidx_eq, hEq])
    rw [hidx_ctr] at hout
    have hsf_ctr : T.shrunkFace arcChoice ⟨R.center, hCyl.1⟩ = T.centerFlag := by
      unfold shrunkFace; simp
    rw [hsf_ctr] at hout
    exact hΓ_sep hout
  -- Collect all `R.map`-node positions `0 = ns[0] < ns[1] < … < ns[t] = b` along `P[0..b]`!
  let ns : List ℕ := (List.range (b + 1)).filter (fun m =>
    if hm : m < P.verts.length then decide (R.map.IsNode (P.verts[m]'hm)) else false)
  have hns_mem : ∀ m, m ∈ ns ↔ ∃ hm : m ≤ b, R.map.IsNode (P.verts[m]'(by omega)) := by
    intro m
    simp only [ns, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hm1, hdec⟩
      have hmlt : m < P.verts.length := by omega
      simp only [hmlt, ↓reduceDIte, decide_eq_true_eq] at hdec
      exact ⟨by omega, hdec⟩
    · rintro ⟨hm1, hn⟩
      refine ⟨by omega, ?_⟩
      simp only [show m < P.verts.length by omega, ↓reduceDIte, decide_eq_true_eq]
      exact hn
  have hns_pw : ns.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hns_ord : ∀ i j (hi : i < ns.length) (hj : j < ns.length), i < j → ns[i]'hi < ns[j]'hj :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hns_pw i j hi hj hij
  have h0_mem : 0 ∈ ns := (hns_mem 0).mpr ⟨Nat.zero_le _, by
    have h0eq : P.verts[0]'hP_pos = P.first := by
      rcases List.exists_cons_of_ne_nil hP.1 with ⟨v, vs', hvs'⟩
      simp [Path.first, hvs']
    rw [h0eq]; exact hR.site_isNode hfirst⟩
  have hb_mem : b ∈ ns := (hns_mem b).mpr ⟨le_refl _, (T.isNode_iff _).mp ⟨Γ[p], hlab_p⟩⟩
  have hns_pos : 0 < ns.length := List.length_pos_of_mem h0_mem
  have hns_first : ns[0]'hns_pos = 0 := by
    rcases List.mem_iff_getElem.mp h0_mem with ⟨i, hi, hi0⟩
    by_cases h0 : i = 0
    · subst h0; exact hi0
    · have := hns_ord 0 i hns_pos hi (by omega); omega
  have hns_last : ns[ns.length - 1]'(by omega) = b := by
    rcases List.mem_iff_getElem.mp hb_mem with ⟨i, hi, hib⟩
    by_cases hlast_i : i = ns.length - 1
    · subst hlast_i; exact hib
    · have hlt := hns_ord i (ns.length - 1) hi (by omega) (by omega)
      have hle := ((hns_mem (ns[ns.length - 1]'(by omega))).mp (List.getElem_mem _)).1
      omega
  -- Between consecutive node positions `ns[q] < ns[q + 1]`, all edges lie in ONE non-vortex cell!
  have hseg_cell : ∀ q (hq : q + 1 < ns.length),
      let m₁ := ns[q]'(by omega)
      let m₂ := ns[q + 1]'hq
      ∃ hm₁ : m₁ < b, ∃ hm₂ : m₂ ≤ b,
        let c := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁, by have := hP.2.2.1; omega⟩).1
        c.1 ≠ R.center ∧
        P.verts[m₁]'(by omega) ≠ P.verts[m₂]'(by omega) ∧
        P.verts[m₁]'(by omega) ∈ R.cells[c].ports ∧
        P.verts[m₂]'(by omega) ∈ R.cells[c].ports := by
    intro q hq m₁ m₂
    have hm₁_lt_m₂ : m₁ < m₂ := hns_ord q (q + 1) (by omega) hq (by omega)
    have ⟨hm₁_le, hn₁⟩ := (hns_mem m₁).mp (List.getElem_mem (by omega))
    have ⟨hm₂_le, hn₂⟩ := (hns_mem m₂).mp (List.getElem_mem hq)
    have hm₁_lt : m₁ < b := by omega
    have hno_mid : ∀ m (_h1 : m₁ < m) (_h2 : m < m₂), ¬ R.map.IsNode (P.verts[m]'(by omega)) := by
      intro m h1 h2 hn
      have hm_ns : m ∈ ns := (hns_mem m).mpr ⟨by omega, hn⟩
      rcases List.mem_iff_getElem.mp hm_ns with ⟨r, hr, hrm⟩
      by_cases hle : r ≤ q
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := hns_ord r q hr (by omega) hlt; omega
      · by_cases hge : q + 1 ≤ r
        · rcases eq_or_lt_of_le hge with rfl | hlt
          · omega
          · have := hns_ord (q + 1) r hq hr hlt; omega
        · omega
    let c := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁, by have := hP.2.2.1; omega⟩).1
    have hcell_const : ∀ d (hd : m₁ + d < m₂),
        Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁ + d, by have := hP.2.2.1; omega⟩).1 = c := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hm_e1 : m₁ + d < P.edges.length := by have := hP.2.2.1; omega
        have hm_e2 : m₁ + d + 1 < P.edges.length := by have := hP.2.2.1; omega
        let c1 := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁ + d, hm_e1⟩).1
        let c2 := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁ + d + 1, hm_e2⟩).1
        have hshared1 : P.verts[m₁ + d + 1]'(by omega) ∈ R.cells[c1].verts := by
          obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem c1.2) (Rendition.cellOfEdge_mem hR _)
          have hJ := (hP.2.2.2.2 ⟨m₁ + d, hm_e1⟩).2.2
          have hEL := hP.2.2.1
          rw [List.getD_eq_getElem _ _ (by omega : m₁ + d < P.verts.length),
              List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 < P.verts.length)] at hJ
          simp only [Fin.getElem_fin] at hJ
          rcases hJ with ⟨_, hb'⟩ | ⟨hb', _⟩ <;> exact hb' ▸ (by first | exact h2 | exact h1)
        have hshared2 : P.verts[m₁ + d + 1]'(by omega) ∈ R.cells[c2].verts := by
          obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem c2.2) (Rendition.cellOfEdge_mem hR _)
          have hJ := (hP.2.2.2.2 ⟨m₁ + d + 1, hm_e2⟩).2.2
          have hEL := hP.2.2.1
          rw [List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 < P.verts.length),
              List.getD_eq_getElem _ _ (by omega : m₁ + d + 1 + 1 < P.verts.length)] at hJ
          simp only [Fin.getElem_fin] at hJ
          rcases hJ with ⟨ha', _⟩ | ⟨_, ha'⟩ <;> exact ha' ▸ (by first | exact h1 | exact h2)
        have hceq : c2 = c1 := by
          by_contra hne
          exact hno_mid (m₁ + d + 1) (by omega) (by omega) (hR.shared_vert_is_node hne hshared2 hshared1)
        exact hceq.trans hprev
    have hv1_in : P.verts[m₁]'(by omega) ∈ R.cells[c].verts := by
      have hm_e : m₁ < P.edges.length := by have := hP.2.2.1; omega
      obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem c.2) (Rendition.cellOfEdge_mem hR _)
      have hJ := (hP.2.2.2.2 ⟨m₁, hm_e⟩).2.2
      have hEL := hP.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : m₁ < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : m₁ + 1 < P.verts.length)] at hJ
      simp only [Fin.getElem_fin] at hJ
      rcases hJ with ⟨ha', _⟩ | ⟨_, ha'⟩ <;> exact ha' ▸ (by first | exact h1 | exact h2)
    have hv2_in : P.verts[m₂]'(by omega) ∈ R.cells[c].verts := by
      have hm_e : m₂ - 1 < P.edges.length := by have := hP.2.2.1; omega
      have hlast_c := hcell_const (m₂ - 1 - m₁) (by omega)
      have hidx_eq : m₁ + (m₂ - 1 - m₁) = m₂ - 1 := by omega
      have hmem_e : P.edges[m₂ - 1]'hm_e ∈ R.cells[c].edges := by
        have hm' := Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨m₁ + (m₂ - 1 - m₁), by have := hP.2.2.1; omega⟩).1
        have hge : P.edges[m₁ + (m₂ - 1 - m₁)]'(by have := hP.2.2.1; omega) = P.edges[m₂ - 1]'hm_e := by
          congr 1
        have hm'' : P.edges[m₂ - 1]'hm_e ∈
            R.cells[Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁ + (m₂ - 1 - m₁), by have := hP.2.2.1; omega⟩).1].edges := by
          simpa only [Fin.getElem_fin, hge] using hm'
        have hc_eq : R.cells[Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁ + (m₂ - 1 - m₁), by have := hP.2.2.1; omega⟩).1].edges =
            R.cells[c].edges := congrArg (fun idx : Fin R.cells.length => R.cells[idx].edges) hlast_c
        exact hc_eq ▸ hm''
      obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem c.2) hmem_e
      have hJ := (hP.2.2.2.2 ⟨m₂ - 1, hm_e⟩).2.2
      have hEL := hP.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : m₂ - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : m₂ - 1 + 1 < P.verts.length)] at hJ
      simp only [Fin.getElem_fin] at hJ
      have hv2_eq : P.verts[m₂ - 1 + 1]'(by omega) = P.verts[m₂]'(by omega) := by congr 1; omega
      rw [hv2_eq] at hJ
      rcases hJ with ⟨_, hb'⟩ | ⟨hb', _⟩ <;> exact hb' ▸ (by first | exact h2 | exact h1)
    have hne_v : P.verts[m₁]'(by omega) ≠ P.verts[m₂]'(by omega) := fun heq => by
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; omega
    exact ⟨hm₁_lt, hm₂_le, hedge_not_ctr m₁ hm₁_lt, hne_v,
      hR.node_in_cell_is_port (List.getElem_mem c.2) hv1_in hn₁,
      hR.node_in_cell_is_port (List.getElem_mem c.2) hv2_in hn₂⟩
  -- Build `Q` of length `ns.length - 1` using `(T.cellData c hc).chord u v`!
  let Q : List (Fin T.map.F) := List.ofFn fun q : Fin (ns.length - 1) =>
    let hs := hseg_cell q.1 (by omega)
    let m₁ := ns[q.1]'(by omega)
    let m₂ := ns[q.1 + 1]'(by omega)
    let c := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m₁, by have := hP.2.2.1; have := hs.1; omega⟩).1
    (T.cellData c hs.2.2.1).chord (P.verts[m₁]'(by have := hs.1; omega)) (P.verts[m₂]'(by have := hs.2.1; omega))
  have hQ_len : Q.length = ns.length - 1 := List.length_ofFn
  have hQ_labs : ∀ q (hq : q < Q.length),
      T.map.lab (Q[q]'hq) = some (P.verts[ns[q]'(by omega)]'(by
        have := ((hns_mem (ns[q]'(by omega))).mp (List.getElem_mem _)).1; omega)) ∧
      T.map.lab (T.map.t0 (Q[q]'hq)) = some (P.verts[ns[q + 1]'(by omega)]'(by
        have := ((hns_mem (ns[q + 1]'(by omega))).mp (List.getElem_mem _)).1; omega)) := by
    intro q hq
    have hq' : q < ns.length - 1 := hQ_len ▸ hq
    have hs := hseg_cell q (by omega)
    dsimp only [Q]; simp only [List.getElem_ofFn]
    exact (T.cellData _ hs.2.2.1).chord_lab _ hs.2.2.2.2.1 _ hs.2.2.2.2.2 hs.2.2.2.1
  have hQ_fp : T.map.toMap.FlagPath (Quot.mk T.map.vStep fs) (Quot.mk T.map.vStep Γ[p]) Q := by
    by_cases h0 : ns.length - 1 = 0
    · left
      have hQ_nil : Q = [] := List.eq_nil_of_length_eq_zero (hQ_len.trans h0)
      have hb0 : b = 0 := by
        have h1 : ns.length - 1 = 0 := h0
        have := hns_last
        simp only [h1] at this
        exact this.symm.trans hns_first
      have h0eq : P.verts[b]'hb = P.first := by
        have hge : P.verts[b]'hb = P.verts[0]'hP_pos := by congr 1
        rw [hge]
        rcases List.exists_cons_of_ne_nil hP.1 with ⟨v, vs', hvs'⟩
        simp [Path.first, hvs']
      exact ⟨hQ_nil, T.valid.2.2 fs Γ[p] P.first hfs (h0eq ▸ hlab_p)⟩
    · right
      have hQ_pos : 0 < Q.length := by omega
      refine ⟨hQ_pos, ?_, ?_, ?_, ?_, ?_⟩
      · have hl := (hQ_labs 0 hQ_pos).1
        have h0eq : P.verts[ns[0]'hns_pos]'(by
            have := ((hns_mem (ns[0]'hns_pos)).mp (List.getElem_mem _)).1; omega) = P.first := by
          have hge : P.verts[ns[0]'hns_pos]'(by
              have := ((hns_mem (ns[0]'hns_pos)).mp (List.getElem_mem _)).1; omega) = P.verts[0]'hP_pos := by
            congr 1
          rw [hge]
          rcases List.exists_cons_of_ne_nil hP.1 with ⟨v, vs', hvs'⟩
          simp [Path.first, hvs']
        rw [h0eq] at hl
        exact T.valid.2.2 _ _ P.first hl hfs
      · have hl := (hQ_labs (Q.length - 1) (by omega)).2
        have hlast_eq : P.verts[ns[Q.length - 1 + 1]'(by omega)]'(by
            have := ((hns_mem (ns[Q.length - 1 + 1]'(by omega))).mp (List.getElem_mem _)).1; omega) =
            P.verts[b]'hb := by
          congr 1; have : Q.length - 1 + 1 = ns.length - 1 := by omega
          simpa only [this] using hns_last
        rw [hlast_eq] at hl
        exact T.valid.2.2 _ _ (P.verts[b]'hb) hl hlab_p
      · intro i hi
        have hl1 := (hQ_labs i.1 i.2).2
        have hl2 := (hQ_labs (i.1 + 1) hi).1
        exact T.valid.2.2 _ _ _ hl1 hl2
      · intro i j hij hsv
        have hl1 := (hQ_labs i.1 i.2).1
        have hl2 := (hQ_labs j.1 j.2).1
        have hveq := Option.some.inj (hl1.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans hl2))
        have hmeq : ns[i.1]'(by omega) = ns[j.1]'(by omega) := (List.Nodup.getElem_inj_iff hP.2.1).mp hveq
        have hnd_ns : ns.Nodup := hns_pw.imp (fun h => ne_of_lt h)
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd_ns).mp hmeq))
      · intro i hsv
        have hl1 := (hQ_labs i.1 i.2).1
        have hveq := Option.some.inj (hl1.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans hlab_p))
        have hmeq : ns[i.1]'(by omega) = b := (List.Nodup.getElem_inj_iff hP.2.1).mp hveq
        have hlt_b : ns[i.1]'(by omega) < ns[ns.length - 1]'(by omega) := hns_ord i.1 (ns.length - 1) (by omega) (by omega) (by omega)
        rw [hns_last] at hlt_b; omega
  have hQ_verts : ∀ f ∈ Q, ∃ v ∈ P.verts, T.map.lab f = some v := by
    intro f hf
    rcases List.mem_iff_getElem.mp hf with ⟨q, hq, rfl⟩
    exact ⟨_, List.getElem_mem _, (hQ_labs q hq).1⟩
  have hQ_av : ∀ f ∈ Q, ∀ c ∈ Γ, ¬ T.map.SameVertex c f := by
    intro f hf c hc hsv
    rcases List.mem_iff_getElem.mp hf with ⟨q, hq, rfl⟩
    have hl := (hQ_labs q hq).1
    have hlt_b : ns[q]'(by omega) < b := by
      have := hns_ord q (ns.length - 1) (by omega) (by omega) (by omega)
      rwa [hns_last] at this
    exact hb_min (ns[q]'(by omega)) hlt_b ⟨c, hc, (T.valid.lab_eq_of_sameVertex hsv).trans hl⟩
  have hQ_e : ∀ f ∈ Q, ¬ T.map.OnCycle Γ f := by
    rintro f hf ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨r, hr, rfl⟩
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · exact hQ_av f hf _ (List.getElem_mem hr) (h ▸ T.map.toMap.sameVertex_refl _)
    · exact hQ_av f hf _ (List.getElem_mem (Nat.mod_lt _ hΓ_cyc.1))
        ((hΓ_cyc.2.2.2 ⟨r, hr⟩).symm.trans (h ▸ T.map.toMap.sameVertex_refl _))
    · exact hQ_av f hf _ (List.getElem_mem hr) (h ▸ T.map.toMap.sameVertex_t2 _)
    · have ht02 : T.map.SameVertex (T.map.t0 (Γ[r]'hr)) (T.map.t0 (T.map.t2 (Γ[r]'hr))) := by
        rw [T.valid.1.t0_t2]; exact T.map.toMap.sameVertex_t2 _
      exact hQ_av f hf _ (List.getElem_mem (Nat.mod_lt _ hΓ_cyc.1))
        ((hΓ_cyc.2.2.2 ⟨r, hr⟩).symm.trans (h ▸ ht02))
  exact ⟨b, hb, p, fs, Q, hb_in_C, hfs, hlab_p, hQ_fp, hQ_verts, hQ_av, hQ_e⟩

/-- **Lemma 10.3, Part 2 (cyclic order of contact intervals, Section 10)**:
for `k ≥ 1` pairwise vertex-disjoint orthogonal radial paths `P : Fin k → Path` whose society ends
appear in cyclic order along `S.sites`, on every cycle `j : Fin s` oriented consistently via
`C'_j := T.orientedCycle hR (hN.grounded j) (hN.avoids_center j)`:
1. Each contact `K_r := {v | v ∈ (P r).verts ∧ v ∈ (C j).verts}` is a nonempty segment of `C'_j.verts`,
   pairwise disjoint for distinct `r`, and there exists a rotation `rot` of `C'_j.verts` and strictly
   ordered intervals `0 = lo 0 ≤ hi 0 < lo 1 ≤ hi 1 < … < lo (k-1) ≤ hi (k-1) < C'_j.verts.length`
   such that `K_r` is the slice `[lo r, hi r]` of `C'_j.verts.rotate rot`.
2. For any choice of representatives `w r ∈ (P r).verts ∩ (C j).verts`, `List.ofFn w` is a
   `CyclicSublist` of `C'_j.verts` (with consistent orientations across all cycles `j`, determined
   by `T.orient`). -/
theorem lemma_10_3_part2_order {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hS_nd : S.sites.Nodup)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {k : ℕ} (hk : 0 < k) (P : Fin k → Path)
    (hP_orth : ∀ r : Fin k, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P r))
    (hP_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (P r₁).verts} {v | v ∈ (P r₂).verts})
    (hs_cyc : CyclicSublist (List.ofFn (fun r => (P r).first)) S.sites)
    (j : Fin s) :
    let ov := (T.orientedCycle hR (hN.grounded j) (hN.avoids_center j)).verts
    (∃ rot : ℕ, ∃ lo hi : Fin k → ℕ,
      lo ⟨0, hk⟩ = 0 ∧
      (∀ r : Fin k, lo r ≤ hi r ∧ hi r < ov.length) ∧
      (∀ r₁ r₂ : Fin k, r₁ < r₂ → hi r₁ < lo r₂) ∧
      (∀ r : Fin k, ∀ v : ℕ, (v ∈ (P r).verts ∧ v ∈ (C j).verts) ↔
        ∃ q, lo r ≤ q ∧ q ≤ hi r ∧ ∃ hq : q < (ov.rotate rot).length, (ov.rotate rot)[q]'hq = v)) ∧
    (∀ w : Fin k → ℕ, (∀ r : Fin k, w r ∈ (P r).verts ∧ w r ∈ (C j).verts) →
      CyclicSublist (List.ofFn w) ov) := by
  intro ov
  let Γ := T.posTrace (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))
  have hΓ_cyc : T.map.IsCycle Γ := T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j))
  have hΓ_sep : T.SeparatesCenter Γ := fun h =>
    hN.separates j ((T.posTrace_sameFaceSide_iff _ _ _).mp h)
  have hΓ_orient : ∀ g ∈ Γ, T.orient g = true := T.posTrace_orient _
  have hΓ_outer : ∀ g ∈ Γ, T.onOuterSide Γ g ∧ T.onDiskSide Γ (T.map.t2 g) :=
    T.posTrace_onOuterSide (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)) (hN.separates j)
  obtain ⟨vs, hvs_labs, hvs_cyc⟩ :=
    T.posTrace_fullTrace_verts_cyclicSublist hR (hN.grounded j) (hN.avoids_center j)
  have hov_eq : ov = T.orientedVerts hR (hN.grounded j) (hN.avoids_center j) :=
    T.orientedCycle_verts hR (hN.grounded j) (hN.avoids_center j)
  have hov_nd : ov.Nodup := hov_eq ▸ T.orientedVerts_nodup hR (hN.grounded j) (hN.avoids_center j)
  have hvs_nd : vs.Nodup := hvs_cyc.nodup (T.orientedVerts_nodup hR (hN.grounded j) (hN.avoids_center j))
  -- Apply `radial_prefix_to_flagPath` to each `P r`!
  have hbuild : ∀ r : Fin k,
      ∃ (b : ℕ) (hb : b < (P r).verts.length) (p : Fin Γ.length) (fs : Fin T.map.F)
        (Q : List (Fin T.map.F)),
        (P r).verts[b]'hb ∈ (C j).verts ∧
        T.map.lab fs = some (P r).first ∧
        T.map.lab Γ[p] = some ((P r).verts[b]'hb) ∧
        T.map.toMap.FlagPath (Quot.mk T.map.vStep fs) (Quot.mk T.map.vStep Γ[p]) Q ∧
        (∀ f ∈ Q, ∃ v ∈ (P r).verts, T.map.lab f = some v) ∧
        (∀ f ∈ Q, ∀ c ∈ Γ, ¬ T.map.SameVertex c f) ∧
        (∀ f ∈ Q, ¬ T.map.OnCycle Γ f) := by
    intro r
    have hlast_j : (P r).last ∈
        (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))).verts :=
      (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ j from Nat.zero_le j.1)).1 (hP_orth r).1.2.2.1
    exact T.radial_prefix_to_flagPath hR hCyl arcChoice (hN.grounded j) (hN.avoids_center j)
      (hN.separates j) (hP_orth r).1.1 (hP_orth r).1.2.1 hlast_j
  choose b hb p fs Q hbC hfs hlab_p hfp hQ_v hQ_av hQ_e using hbuild
  let t : Fin k → ℕ := fun r => (P r).verts[b r]'(hb r)
  have hp_inj : Function.Injective p := by
    intro r₁ r₂ heq
    by_contra hne
    have hveq : (P r₁).verts[b r₁]'(hb r₁) = (P r₂).verts[b r₂]'(hb r₂) :=
      Option.some.inj ((hlab_p r₁).symm.trans ((congrArg (fun idx => T.map.lab Γ[idx]) heq).trans (hlab_p r₂)))
    exact Set.disjoint_left.mp (hP_disj r₁ r₂ hne) (List.getElem_mem (hb r₁)) (hveq ▸ List.getElem_mem (hb r₂))
  have ht_cyc_vs : CyclicSublist (List.ofFn t) vs := by
    apply T.annulus_paths_cyclicSublist hS_nd hΓ_cyc hΓ_sep hΓ_orient hΓ_outer hvs_labs hvs_nd
      (fun r => (P r).first) t p Q hs_cyc hlab_p hp_inj
      (fun r => ⟨fs r, hfs r, hfp r⟩) hQ_av hQ_e
    · intro r₁ r₂ hne f₁ hf₁ f₂ hf₂ hsv
      obtain ⟨v₁, hv₁, hl₁⟩ := hQ_v r₁ f₁ hf₁
      obtain ⟨v₂, hv₂, hl₂⟩ := hQ_v r₂ f₂ hf₂
      have hveq := Option.some.inj (hl₁.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans hl₂))
      exact Set.disjoint_left.mp (hP_disj r₁ r₂ hne) hv₁ (hveq ▸ hv₂)
    · intro r₁ r₂ hne f₁ hf₁ hsv
      obtain ⟨v₁, hv₁, hl₁⟩ := hQ_v r₁ f₁ hf₁
      have hveq := Option.some.inj (hl₁.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans (hlab_p r₂)))
      exact Set.disjoint_left.mp (hP_disj r₁ r₂ hne) hv₁ (hveq ▸ List.getElem_mem (hb r₂))
  have ht_cyc_ov : CyclicSublist (List.ofFn t) ov := by
    rw [hov_eq]; exact ht_cyc_vs.trans hvs_cyc
  -- Each contact set `S r := {v | v ∈ (P r).verts ∧ v ∈ (C j).verts}` is a segment of `ov`!
  let S_set : Fin k → Set ℕ := fun r => {v | v ∈ (P r).verts ∧ v ∈ (C j).verts}
  have hseg_ov : ∀ r : Fin k, IsSegment ov (S_set r) := by
    intro r
    have hseg_C := isOrthogonalToCycle_isSegment (hP_orth r).1.1 (hN.grounded j).1 ((hP_orth r).2 j)
    have hov_cases : ov = (C j).verts ∨ ov = (C j).verts.reverse := by
      rw [hov_eq]; unfold orientedVerts; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hov_cases with h | h
    · rwa [h]
    · rw [h]; exact isSegment_reverse_iff.mpr hseg_C
  have hdisj_S : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (S_set r₁) (S_set r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (hP_disj r₁ r₂ hne) hv₁.1 hv₂.1
  exact cyclicSublist_segments_intervals hov_nd hk S_set hseg_ov hdisj_S t
    (fun r => ⟨List.getElem_mem (hb r), hbC r⟩) ht_cyc_ov

end TracedMap

/-! ## 5. Lemma 10.3, Part 3: Pendant prefixes and agreement of simple paths on `O_j` (`j > i`) -/

/-- Reversing a `Path` (reversing both `verts` and `edges`). -/
@[expose] def Path.reverse (P : Path) : Path where
  verts := P.verts.reverse
  edges := P.edges.reverse

theorem Path.reverse_isPathIn {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) :
    P.reverse.IsPathIn G V E := by
  rcases hP with ⟨hne, hnd, hlen, hV, hE⟩
  refine ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd, by simp [Path.reverse, hlen],
    fun v hv => hV v (List.mem_reverse.mp hv), ?_⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa [Path.reverse] using hi
  let j := P.edges.length - 1 - i
  have hj : j < P.edges.length := by omega
  obtain ⟨hlt, hmem, hJ⟩ := hE ⟨j, hj⟩
  have hedge_eq : P.reverse.edges[i]'hi = P.edges[j]'hj := by
    simp [Path.reverse, List.getElem_reverse, j]
  refine ⟨hedge_eq ▸ hlt, hedge_eq ▸ hmem, ?_⟩
  have heq_e : G.edge ⟨P.reverse.edges[(⟨i, hi⟩ : Fin P.reverse.edges.length)], hedge_eq ▸ hlt⟩ =
      G.edge ⟨P.edges[(⟨j, hj⟩ : Fin P.edges.length)], hlt⟩ := by
    congr 1; exact Fin.ext hedge_eq
  rw [heq_e]
  have hi_v : i < P.reverse.verts.length := by simp [Path.reverse]; omega
  have hi1_v : i + 1 < P.reverse.verts.length := by simp [Path.reverse]; omega
  rw [List.getD_eq_getElem _ _ hi_v, List.getD_eq_getElem _ _ hi1_v]
  simp only [Path.reverse, List.getElem_reverse]
  rw [List.getD_eq_getElem _ _ (by omega : j < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : j + 1 < P.verts.length)] at hJ
  have h1 : P.verts.length - 1 - i = j + 1 := by omega
  have h2 : P.verts.length - 1 - (i + 1) = j := by omega
  have hg1 : P.verts[P.verts.length - 1 - i]'(by omega) = P.verts[j + 1]'(by omega) := by congr 1
  have hg2 : P.verts[P.verts.length - 1 - (i + 1)]'(by omega) = P.verts[j]'(by omega) := by congr 1
  rw [hg1, hg2]
  exact hJ.symm

theorem Path.reverse_first {P : Path} (hne : P.verts ≠ []) : P.reverse.first = P.last := by
  unfold Path.reverse Path.first Path.last
  rw [List.headD_eq_head?, List.getLastD_eq_getLast?, List.head?_reverse]

theorem Path.reverse_last {P : Path} (hne : P.verts ≠ []) : P.reverse.last = P.first := by
  unfold Path.reverse Path.first Path.last
  rw [List.headD_eq_head?, List.getLastD_eq_getLast?, List.getLast?_reverse]

/-- Helper: in a valid simple path `P`, an edge `P.edges[t]` incident to `P.verts[m]` must have
`t = m` (if `m < P.edges.length`) or `t + 1 = m` (if `0 < m`). -/
private theorem path_edge_incident_indices {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {m : ℕ} (hm : m < P.verts.length) {t : ℕ} (ht : t < P.edges.length)
    {w : ℕ} (hJ : Joins (G.edge ⟨P.edges[t]'ht, (hP.2.2.2.2 ⟨t, ht⟩).1⟩) (P.verts[m]'hm) w) :
    (∃ hm1 : m + 1 < P.verts.length, t = m ∧ w = P.verts[m + 1]'hm1) ∨
    (t + 1 = m ∧ w = P.verts[m - 1]'(by omega)) := by
  have hEL := hP.2.2.1
  have hJt := (hP.2.2.2.2 ⟨t, ht⟩).2.2
  rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : t + 1 < P.verts.length)] at hJt
  simp only [Fin.getElem_fin] at hJt
  have hpair : (P.verts[m]'hm = P.verts[t]'(by omega) ∧ w = P.verts[t + 1]'(by omega)) ∨
      (P.verts[m]'hm = P.verts[t + 1]'(by omega) ∧ w = P.verts[t]'(by omega)) := by
    rcases hJ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hJt with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩
    · exact Or.inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩
    · exact Or.inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    · exact Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩
  rcases hpair with ⟨hm_t, hw⟩ | ⟨hm_t1, hw⟩
  · have hmt : m = t := (List.Nodup.getElem_inj_iff hP.2.1).mp hm_t
    left; subst hmt; exact ⟨by omega, rfl, hw⟩
  · have hmt : m = t + 1 := (List.Nodup.getElem_inj_iff hP.2.1).mp hm_t1
    right; refine ⟨hmt.symm, ?_⟩
    rw [hw]; congr 1; omega

namespace TracedMap

/-- **Pendant-prefix forcing (core of Lemma 10.3, Part 3 and Part 4)**:
suppose `H` is a subgraph of `S.graph` that agrees with `k` pairwise vertex-disjoint orthogonal
radial paths `P : Fin k → Path` on `O_i` (`Γᵢ = fullTrace i`), and let `a₀ r` be the index of the
first contact of `P r` with `C i` in the original graph. Then for any `a ≠ b` and any simple path
`Q` in `H` from `(P a).first` to `(P b).first`:
1. `Q` begins with `(P a)[0..a₀ a]` in both vertices and edges.
2. `Q` ends with `(P b)[0..a₀ b]` reversed in both vertices and edges.
3. For every `c : Fin k` with `c ≠ a` and `c ≠ b`, `Q` visits NO vertex `(P c).verts[m]` with
   `m < a₀ c`. -/
theorem pendant_prefix_forced {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) (i : Fin s)
    {k : ℕ} (P : Fin k → Path)
    (hP_orth : ∀ r : Fin k, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P r))
    (hP_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (P r₁).verts} {v | v ∈ (P r₂).verts})
    {H : Subgraph} (hH_sub : H.IsSubgraphOf S.graph)
    (hH_agree : H.AgreesOn (unionPaths (List.ofFn P))
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))))
    (a₀ : Fin k → ℕ) (ha0_lt : ∀ r : Fin k, a₀ r < (P r).verts.length)
    (ha0_first : ∀ r : Fin k, ∀ m (hm : m < a₀ r), (P r).verts[m]'(by have := ha0_lt r; omega) ∉ (C i).verts)
    {a b : Fin k} (hab : a ≠ b)
    {Q : Path} (hQ : Q.IsPathIn S.graph H.verts H.edges)
    (hQ_first : Q.first = (P a).first) (hQ_last : Q.last = (P b).first) :
    (∀ m (hm : m ≤ a₀ a), ∃ hqm : m < Q.verts.length,
      Q.verts[m]'hqm = (P a).verts[m]'(by have := ha0_lt a; omega)) ∧
    (∀ m (hm : m < a₀ a), ∃ hqm : m < Q.edges.length,
      Q.edges[m]'hqm = (P a).edges[m]'(by have := (hP_orth a).1.1.2.2.1; have := ha0_lt a; omega)) ∧
    (∀ m (hm : m ≤ a₀ b), ∃ hqm : m < Q.verts.length,
      Q.verts[Q.verts.length - 1 - m]'(by omega) = (P b).verts[m]'(by have := ha0_lt b; omega)) ∧
    (∀ m (hm : m < a₀ b), ∃ hqm : m < Q.edges.length,
      Q.edges[Q.edges.length - 1 - m]'(by omega) = (P b).edges[m]'(by have := (hP_orth b).1.1.2.2.1; have := ha0_lt b; omega)) ∧
    (∀ c : Fin k, c ≠ a → c ≠ b → ∀ m (hm : m < a₀ c),
      (P c).verts[m]'(by have := ha0_lt c; omega) ∉ Q.verts) := by
  let Γᵢ := T.fullTrace hR (hN.grounded i) (hN.avoids_center i)
  have hΓᵢ := T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)
  have hsepᵢ := hN.separates i
  obtain ⟨hI_sub, _, _, _, _, hE_union, hsites_O, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓᵢ hsepᵢ
  -- Every vertex `(P r).verts[m]` (`m < a₀ r`) is outside `I_i`, so EVERY incident edge in `H`
  -- lies in `O_i` and hence belongs to `P r`!
  have hstrict_not_I : ∀ r : Fin k, ∀ m (hm : m < a₀ r),
      (P r).verts[m]'(by have := ha0_lt r; omega) ∉ (T.innerSubgraph arcChoice Γᵢ).verts := by
    intro r m hm
    have hpref := T.path_prefix_in_outer hR hCyl arcChoice hΓᵢ hsepᵢ (hP_orth r).1.1
      (hsites_O _ (hP_orth r).1.2.1) (ha0_lt r)
      (fun t ht htr => ha0_first r t ht (T.trackNodes_fullTrace_subset hR (hN.grounded i) (hN.avoids_center i) htr))
    exact hpref.2.2 m hm
  have hinc_edge : ∀ (r : Fin k) (m : ℕ) (hm : m < a₀ r) (e : ℕ) (heH : e ∈ H.edges)
      (he_lt : e < S.graph.m) (w : ℕ),
      Joins (S.graph.edge ⟨e, he_lt⟩) ((P r).verts[m]'(by have := ha0_lt r; omega)) w →
      (e = (P r).edges[m]'(by have := (hP_orth r).1.1.2.2.1; have := ha0_lt r; omega) ∧
        w = (P r).verts[m + 1]'(by have := ha0_lt r; omega)) ∨
      (0 < m ∧ e = (P r).edges[m - 1]'(by have := (hP_orth r).1.1.2.2.1; have := ha0_lt r; omega) ∧
        w = (P r).verts[m - 1]'(by have := ha0_lt r; omega)) := by
    intro r m hm e heH he_lt w hJ
    have hlt_r := ha0_lt r
    -- `e ∈ O_i` (otherwise `e ∈ I_i`, putting `(P r).verts[m] ∈ I_i`, contradiction!).
    have heO : e ∈ (T.outerSubgraph arcChoice Γᵢ).edges := by
      have hu : e ∈ (T.innerSubgraph arcChoice Γᵢ).edges ∪ (T.outerSubgraph arcChoice Γᵢ).edges := by
        rw [hE_union]; exact he_lt
      rcases hu with heI | heO
      · exfalso
        obtain ⟨_, h1, h2⟩ := hI_sub.2 e heI
        have hvm_I : (P r).verts[m]'(by omega) ∈ (T.innerSubgraph arcChoice Γᵢ).verts := by
          rcases hJ with ⟨ha', _⟩ | ⟨_, ha'⟩
          · exact ha' ▸ h1
          · exact ha' ▸ h2
        exact hstrict_not_I r m hm hvm_I
      · exact heO
    have he_rs : e ∈ (unionPaths (List.ofFn P)).edges := by
      have hm' : e ∈ H.edges ∩ (T.outerSubgraph arcChoice Γᵢ).edges := ⟨heH, heO⟩
      rw [hH_agree.2] at hm'; exact hm'.1
    rcases he_rs with ⟨Q', hQ'_mem, heQ'⟩
    rcases List.mem_ofFn.mp hQ'_mem with ⟨r', rfl⟩
    rcases List.mem_iff_getElem.mp heQ' with ⟨t, ht, rfl⟩
    have hJt := ((hP_orth r').1.1.2.2.2.2 ⟨t, ht⟩).2.2
    have hEL' := (hP_orth r').1.1.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : t < (P r').verts.length),
        List.getD_eq_getElem _ _ (by omega : t + 1 < (P r').verts.length)] at hJt
    simp only [Fin.getElem_fin] at hJt
    have hvm_in_r' : (P r).verts[m]'(by omega) ∈ (P r').verts := by
      rcases hJ with ⟨a1, _⟩ | ⟨_, a1⟩ <;> rcases hJt with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b1) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
      · exact (a1.symm.trans b2) ▸ List.getElem_mem _
    have hr_eq : r' = r := by
      by_contra hne
      exact Set.disjoint_left.mp (hP_disj r r' (Ne.symm hne)) (List.getElem_mem _) hvm_in_r'
    subst hr_eq
    rcases path_edge_incident_indices (hP_orth r').1.1 (by omega : m < (P r').verts.length) ht hJ with
      ⟨_, rfl, hw⟩ | ⟨ht1, hw⟩
    · exact Or.inl ⟨rfl, hw⟩
    · right
      have hmpos : 0 < m := by omega
      have hteq : t = m - 1 := by omega
      subst hteq
      exact ⟨hmpos, rfl, hw⟩
  -- Prove the forward forcing lemma for ANY path `Q'` from `(P x).first` to `(P y).first` (`x ≠ y`)!
  have hfwd_force : ∀ (x y : Fin k) (_hxy : x ≠ y) (Q' : Path)
      (hQ' : Q'.IsPathIn S.graph H.verts H.edges)
      (_hQ'f : Q'.first = (P x).first) (_hQ'l : Q'.last = (P y).first),
      (∀ m (hm : m ≤ a₀ x), ∃ hqm : m < Q'.verts.length,
        Q'.verts[m]'hqm = (P x).verts[m]'(by have := ha0_lt x; omega)) ∧
      (∀ m (hm : m < a₀ x), ∃ hqm : m < Q'.edges.length,
        Q'.edges[m]'hqm = (P x).edges[m]'(by have := (hP_orth x).1.1.2.2.1; have := ha0_lt x; omega)) := by
    intro x y hxy Q' hQ' hQ'f hQ'l
    have hlt_x := ha0_lt x
    have hV_step : ∀ m (hm : m ≤ a₀ x), ∃ hqm : m < Q'.verts.length,
        Q'.verts[m]'hqm = (P x).verts[m]'(by omega) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        cases m with
        | zero =>
          have hpos : 0 < Q'.verts.length := List.length_pos_of_ne_nil hQ'.1
          refine ⟨hpos, ?_⟩
          have hq0 : Q'.verts[0]'hpos = Q'.first := by
            rcases List.exists_cons_of_ne_nil hQ'.1 with ⟨v, vs', hvs'⟩
            simp [Path.first, hvs']
          have hp0 : (P x).verts[0]'(List.length_pos_of_ne_nil (hP_orth x).1.1.1) = (P x).first := by
            rcases List.exists_cons_of_ne_nil (hP_orth x).1.1.1 with ⟨v, vs', hvs'⟩
            simp [Path.first, hvs']
          exact hq0.trans (hQ'f.trans hp0.symm)
        | succ m =>
          obtain ⟨hqm, hvm⟩ := ih m (by omega) (by omega)
          have hm1_lt : m + 1 < Q'.verts.length := by
            by_contra hge
            have hlast_idx : m = Q'.verts.length - 1 := by omega
            have hlast_eq : Q'.verts[m]'hqm = Q'.last := by
              unfold Path.last
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
              simp [← hlast_idx, hqm]
            have hpx_in_py : (P x).verts[m]'(by omega) = (P y).first := hvm.symm.trans (hlast_eq.trans hQ'l)
            have hpy_mem : (P y).first ∈ (P y).verts := by
              rcases List.exists_cons_of_ne_nil (hP_orth y).1.1.1 with ⟨v, vs', hvs'⟩
              simp [Path.first, hvs']
            exact Set.disjoint_left.mp (hP_disj x y hxy) (List.getElem_mem _) (hpx_in_py ▸ hpy_mem)
          have hme : m < Q'.edges.length := by have := hQ'.2.2.1; omega
          obtain ⟨hlt, heH, hJ⟩ := hQ'.2.2.2.2 ⟨m, hme⟩
          have hEL := hQ'.2.2.1
          rw [List.getD_eq_getElem _ _ hqm, List.getD_eq_getElem _ _ hm1_lt] at hJ
          simp only [Fin.getElem_fin] at hJ
          rw [hvm] at hJ
          rcases hinc_edge x m (by omega) (Q'.edges[m]'hme) heH hlt (Q'.verts[m + 1]'hm1_lt) hJ with
            ⟨_, hw⟩ | ⟨hmpos, _, hw⟩
          · exact ⟨hm1_lt, hw⟩
          · exfalso
            obtain ⟨hqm1, hvm1⟩ := ih (m - 1) (by omega) (by omega)
            have heq_v : Q'.verts[m + 1]'hm1_lt = Q'.verts[m - 1]'hqm1 := hw.trans hvm1.symm
            have := (List.Nodup.getElem_inj_iff hQ'.2.1).mp heq_v; omega
    refine ⟨hV_step, fun m hm => ?_⟩
    obtain ⟨hqm, hvm⟩ := hV_step m (by omega)
    obtain ⟨hqm1, hvm1⟩ := hV_step (m + 1) (by omega)
    have hme : m < Q'.edges.length := by have := hQ'.2.2.1; omega
    obtain ⟨hlt, heH, hJ⟩ := hQ'.2.2.2.2 ⟨m, hme⟩
    rw [List.getD_eq_getElem _ _ hqm, List.getD_eq_getElem _ _ hqm1] at hJ
    simp only [Fin.getElem_fin] at hJ
    rw [hvm, hvm1] at hJ
    rcases hinc_edge x m hm (Q'.edges[m]'hme) heH hlt ((P x).verts[m + 1]'(by omega)) hJ with
      ⟨he, _⟩ | ⟨hmpos, _, hw⟩
    · exact ⟨hme, he⟩
    · exfalso
      have := (List.Nodup.getElem_inj_iff (hP_orth x).1.1.2.1).mp hw; omega
  have hfwd := hfwd_force a b hab Q hQ hQ_first hQ_last
  have hbwd_raw := hfwd_force b a hab.symm Q.reverse (Path.reverse_isPathIn hQ)
    ((Path.reverse_first hQ.1).trans hQ_last) ((Path.reverse_last hQ.1).trans hQ_first)
  refine ⟨hfwd.1, hfwd.2, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hqm, hvm⟩ := hbwd_raw.1 m hm
    have hqm' : m < Q.verts.length := by simpa [Path.reverse] using hqm
    refine ⟨hqm', ?_⟩
    simpa [Path.reverse, List.getElem_reverse] using hvm
  · intro m hm
    obtain ⟨hqm, hem⟩ := hbwd_raw.2 m hm
    have hqm' : m < Q.edges.length := by simpa [Path.reverse] using hqm
    refine ⟨hqm', ?_⟩
    simpa [Path.reverse, List.getElem_reverse] using hem
  · -- Third radial avoidance: minimum-`m` argument!
    intro c hca hcb m hm hvQ
    classical
    have hlt_c := ha0_lt c
    have hex : ∃ t, ∃ _ : t < a₀ c, (P c).verts[t]'(by omega) ∈ Q.verts := ⟨m, hm, hvQ⟩
    let t := Nat.find hex
    have ht_lt : t < a₀ c := (Nat.find_spec hex).1
    have ht_in : (P c).verts[t]'(by omega) ∈ Q.verts := (Nat.find_spec hex).2
    rcases List.mem_iff_getElem.mp ht_in with ⟨pos, hpos, hQ_pos⟩
    have hpos_gt0 : 0 < pos := by
      by_contra h0
      have h0' : pos = 0 := by omega
      subst h0'
      have hq0 : Q.verts[0]'hpos = Q.first := by
        rcases List.exists_cons_of_ne_nil hQ.1 with ⟨v, vs', hvs'⟩
        simp [Path.first, hvs']
      have hpa_mem : (P a).first ∈ (P a).verts := by
        rcases List.exists_cons_of_ne_nil (hP_orth a).1.1.1 with ⟨v, vs', hvs'⟩
        simp [Path.first, hvs']
      exact Set.disjoint_left.mp (hP_disj c a hca) (List.getElem_mem _)
        ((hQ_pos.symm.trans (hq0.trans hQ_first)) ▸ hpa_mem)
    have hpos_lt_last : pos + 1 < Q.verts.length := by
      by_contra hge
      have hlast_idx : pos = Q.verts.length - 1 := by omega
      have hlast_eq : Q.verts[pos]'hpos = Q.last := by
        unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
        simp [← hlast_idx, hpos]
      have hpb_mem : (P b).first ∈ (P b).verts := by
        rcases List.exists_cons_of_ne_nil (hP_orth b).1.1.1 with ⟨v, vs', hvs'⟩
        simp [Path.first, hvs']
      exact Set.disjoint_left.mp (hP_disj c b hcb) (List.getElem_mem _)
        ((hQ_pos.symm.trans (hlast_eq.trans hQ_last)) ▸ hpb_mem)
    -- `Q.verts[pos]` has TWO distinct neighbors in `Q`: `Q.verts[pos - 1]` and `Q.verts[pos + 1]`!
    have hEL := hQ.2.2.1
    have hpe1 : pos - 1 < Q.edges.length := by omega
    have hpe2 : pos < Q.edges.length := by omega
    obtain ⟨hlt1, heH1, hJ1⟩ := hQ.2.2.2.2 ⟨pos - 1, hpe1⟩
    obtain ⟨hlt2, heH2, hJ2⟩ := hQ.2.2.2.2 ⟨pos, hpe2⟩
    rw [List.getD_eq_getElem _ _ (by omega : pos - 1 < Q.verts.length),
        List.getD_eq_getElem _ _ (by omega : pos - 1 + 1 < Q.verts.length)] at hJ1
    rw [List.getD_eq_getElem _ _ hpos, List.getD_eq_getElem _ _ hpos_lt_last] at hJ2
    simp only [Fin.getElem_fin] at hJ1 hJ2
    have hge_pos : Q.verts[pos - 1 + 1]'(by omega) = Q.verts[pos]'hpos := by congr 1; omega
    rw [hge_pos, hQ_pos] at hJ1
    rw [hQ_pos] at hJ2
    have hc1 := hinc_edge c t ht_lt (Q.edges[pos - 1]'hpe1) heH1 hlt1 (Q.verts[pos - 1]'(by omega)) hJ1.symm
    have hc2 := hinc_edge c t ht_lt (Q.edges[pos]'hpe2) heH2 hlt2 (Q.verts[pos + 1]'hpos_lt_last) hJ2
    have hne_nbr : Q.verts[pos - 1]'(by omega) ≠ Q.verts[pos + 1]'hpos_lt_last := fun heq => by
      have := (List.Nodup.getElem_inj_iff hQ.2.1).mp heq; omega
    rcases hc1 with ⟨_, hw1⟩ | ⟨htpos, _, hw1⟩
    · rcases hc2 with ⟨_, hw2⟩ | ⟨htpos, _, hw2⟩
      · exact hne_nbr (hw1.trans hw2.symm)
      · exact Nat.find_min hex (show t - 1 < t by omega) ⟨by omega, hw2 ▸ List.getElem_mem _⟩
    · exact Nat.find_min hex (show t - 1 < t by omega) ⟨by omega, hw1 ▸ List.getElem_mem _⟩

/-- **Lemma 10.3, Part 3** (Section 10):
if a subgraph `H` of `S.graph` agrees with selected pairwise vertex-disjoint orthogonal radial paths
`P : Fin k → Path` in vertices and edges on `O_i`, then every simple path `Q` in `H` between two
selected society ends `(P a).first` and `(P b).first` (`a ≠ b`) agrees with its own two radial paths
`[P a, P b]` on `O_j` for every `j > i`. -/
theorem lemma_10_3_part3 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C) {i j : Fin s} (hij : i < j)
    {k : ℕ} (P : Fin k → Path)
    (hP_orth : ∀ r : Fin k, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P r))
    (hP_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (P r₁).verts} {v | v ∈ (P r₂).verts})
    {H : Subgraph} (hH_sub : H.IsSubgraphOf S.graph)
    (hH_agree : H.AgreesOn (unionPaths (List.ofFn P))
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))))
    {a b : Fin k} (hab : a ≠ b)
    {Q : Path} (hQ : Q.IsPathIn S.graph H.verts H.edges)
    (hQ_first : Q.first = (P a).first) (hQ_last : Q.last = (P b).first) :
    Q.toSubgraph.AgreesOn (unionPaths [P a, P b])
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded j) (hN.avoids_center j))) := by
  let Γᵢ := T.fullTrace hR (hN.grounded i) (hN.avoids_center i)
  let Γⱼ := T.fullTrace hR (hN.grounded j) (hN.avoids_center j)
  have hΓᵢ := T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)
  have hΓⱼ := T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j)
  have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN hij).1
  have hO_anti := hN.fullTrace_outer_anti arcChoice (le_of_lt hij)
  have hOj_sub := (T.inner_outer_partition hR hCyl arcChoice hΓⱼ (hN.separates j)).2.1
  -- Extract `a₀ r, a₁ r` for each radial path `P r` on `C i`!
  have hdecomp : ∀ r : Fin k, ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < (P r).verts.length ∧
      (∀ t : Fin (P r).verts.length, (P r).verts[t] ∈ (C i).verts ↔ a₀ ≤ t.1 ∧ t.1 ≤ a₁) ∧
      (∀ t (ht : t < (P r).verts.length), a₀ ≤ t →
        (P r).verts[t]'ht ∈ (T.closedInnerSubgraph arcChoice Γᵢ (C i)).verts) := by
    intro r
    have hlast_i : (P r).last ∈ (T.innerSubgraph arcChoice Γᵢ).verts :=
      (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le i.1)).1 (hP_orth r).1.2.2.1
    rcases T.orthogonal_ray_decomp hR hCyl arcChoice hΓᵢ (hN.separates i)
        (T.trackNodes_fullTrace_subset hR (hN.grounded i) (hN.avoids_center i))
        (hP_orth r).1.1 (hP_orth r).1.2.1 hlast_i ((hP_orth r).2 i) with
      ⟨a₀, a₁, ha01, ha1lt, hV, _, _, _, _, hsuffV, _, _, _, _⟩
    refine ⟨a₀, a₁, ha01, ha1lt, hV, fun t ht hge => ?_⟩
    by_cases hle : t ≤ a₁
    · exact Or.inr ((hV ⟨t, ht⟩).mpr ⟨hge, hle⟩)
    · exact Or.inl (hsuffV t ht (by omega))
  choose a₀ a₁ ha01 ha1lt hVi hclosed_ge using hdecomp
  have hforce := T.pendant_prefix_forced hR hCyl arcChoice hs hN i P hP_orth hP_disj
    hH_sub hH_agree a₀ (fun r => by have := ha01 r; have := ha1lt r; omega)
    (fun r m hm hmem => by
      have := ha01 r; have := ha1lt r
      have := (hVi r ⟨m, by omega⟩).mp hmem; dsimp only at this; omega)
    hab hQ hQ_first hQ_last
  constructor
  · -- Vertices on `O_j`
    ext v
    simp only [Set.mem_inter_iff, Path.toSubgraph, unionPaths, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hvQ, hvOj⟩
      have hvOi : v ∈ (T.outerSubgraph arcChoice Γᵢ).verts := hO_anti.1 hvOj
      have hvH : v ∈ H.verts := hQ.2.2.2.1 v hvQ
      have hv_rs : v ∈ (unionPaths (List.ofFn P)).verts := by
        have hm : v ∈ H.verts ∩ (T.outerSubgraph arcChoice Γᵢ).verts := ⟨hvH, hvOi⟩
        rw [hH_agree.1] at hm; exact hm.1
      rcases hv_rs with ⟨Q', hQ'_m, hvQ'⟩
      rcases List.mem_ofFn.mp hQ'_m with ⟨c, rfl⟩
      rcases List.mem_iff_getElem.mp hvQ' with ⟨m, hm, rfl⟩
      have hm_lt : m < a₀ c := by
        by_contra hge
        exact Set.disjoint_left.mp hpart1 (hclosed_ge c m hm (by omega)) (Or.inl hvOj)
      by_cases hca : c = a
      · subst hca; exact ⟨⟨P c, Or.inl rfl, List.getElem_mem hm⟩, hvOj⟩
      · by_cases hcb : c = b
        · subst hcb; exact ⟨⟨P c, Or.inr rfl, List.getElem_mem hm⟩, hvOj⟩
        · exact (hforce.2.2.2.2 c hca hcb m hm_lt hvQ).elim
    · rintro ⟨⟨Q', rfl | rfl, hvQ'⟩, hvOj⟩
      · rcases List.mem_iff_getElem.mp hvQ' with ⟨m, hm, rfl⟩
        have hm_lt : m < a₀ a := by
          by_contra hge
          exact Set.disjoint_left.mp hpart1 (hclosed_ge a m hm (by omega)) (Or.inl hvOj)
        obtain ⟨hqm, hvm⟩ := hforce.1 m (by omega)
        exact ⟨hvm ▸ List.getElem_mem hqm, hvOj⟩
      · rcases List.mem_iff_getElem.mp hvQ' with ⟨m, hm, rfl⟩
        have hm_lt : m < a₀ b := by
          by_contra hge
          exact Set.disjoint_left.mp hpart1 (hclosed_ge b m hm (by omega)) (Or.inl hvOj)
        obtain ⟨hqm, hvm⟩ := hforce.2.2.1 m (by omega)
        exact ⟨hvm ▸ List.getElem_mem _, hvOj⟩
  · -- Edges on `O_j`
    ext e
    simp only [Set.mem_inter_iff, Path.toSubgraph, unionPaths, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨heQ, heOj⟩
      have heOi : e ∈ (T.outerSubgraph arcChoice Γᵢ).edges := hO_anti.2 heOj
      have heH : e ∈ H.edges := by
        rcases List.mem_iff_getElem.mp heQ with ⟨t, ht, rfl⟩
        exact (hQ.2.2.2.2 ⟨t, ht⟩).2.1
      have he_rs : e ∈ (unionPaths (List.ofFn P)).edges := by
        have hm : e ∈ H.edges ∩ (T.outerSubgraph arcChoice Γᵢ).edges := ⟨heH, heOi⟩
        rw [hH_agree.2] at hm; exact hm.1
      rcases he_rs with ⟨Q', hQ'_m, heQ'⟩
      rcases List.mem_ofFn.mp hQ'_m with ⟨c, rfl⟩
      rcases List.mem_iff_getElem.mp heQ' with ⟨m, hm, rfl⟩
      have hELc := (hP_orth c).1.1.2.2.1
      -- Both endpoints of `(P c).edges[m]` are in `V(O_j)` AND in `Q.verts`!
      obtain ⟨hlt, h1, h2⟩ := hOj_sub.2 ((P c).edges[m]'hm) heOj
      have hJc := ((hP_orth c).1.1.2.2.2.2 ⟨m, hm⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : m < (P c).verts.length),
          List.getD_eq_getElem _ _ (by omega : m + 1 < (P c).verts.length)] at hJc
      simp only [Fin.getElem_fin] at hJc
      have hvm_Oj : (P c).verts[m]'(by omega) ∈ (T.outerSubgraph arcChoice Γⱼ).verts := by
        rcases hJc with ⟨ha', _⟩ | ⟨_, ha'⟩
        · exact ha' ▸ h1
        · exact ha' ▸ h2
      have hm_lt : m < a₀ c := by
        by_contra hge
        exact Set.disjoint_left.mp hpart1 (hclosed_ge c m (by omega) (by omega)) (Or.inl hvm_Oj)
      -- Also `(P c).verts[m] ∈ Q.verts` since `(P c).edges[m] ∈ Q.edges`!
      rcases List.mem_iff_getElem.mp heQ with ⟨t, ht, hteq⟩
      have hJt := (hQ.2.2.2.2 ⟨t, ht⟩).2.2
      have hELQ := hQ.2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : t < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < Q.verts.length)] at hJt
      simp only [Fin.getElem_fin] at hJt
      have heq_e : S.graph.edge ⟨Q.edges[t]'ht, (hQ.2.2.2.2 ⟨t, ht⟩).1⟩ =
          S.graph.edge ⟨(P c).edges[m]'hm, hlt⟩ := by congr 1; exact Fin.ext hteq
      rw [heq_e] at hJt
      have hvm_Q : (P c).verts[m]'(by omega) ∈ Q.verts := by
        rcases hJc with ⟨ha', _⟩ | ⟨_, ha'⟩ <;> rcases hJt with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact (ha'.symm.trans b1) ▸ List.getElem_mem _
        · exact (ha'.symm.trans b1) ▸ List.getElem_mem _
        · exact (ha'.symm.trans b2) ▸ List.getElem_mem _
        · exact (ha'.symm.trans b2) ▸ List.getElem_mem _
      by_cases hca : c = a
      · subst hca; exact ⟨⟨P c, Or.inl rfl, List.getElem_mem hm⟩, heOj⟩
      · by_cases hcb : c = b
        · subst hcb; exact ⟨⟨P c, Or.inr rfl, List.getElem_mem hm⟩, heOj⟩
        · exact (hforce.2.2.2.2 c hca hcb m hm_lt hvm_Q).elim
    · rintro ⟨⟨Q', rfl | rfl, heQ'⟩, heOj⟩
      · rcases List.mem_iff_getElem.mp heQ' with ⟨m, hm, rfl⟩
        have hELa := (hP_orth a).1.1.2.2.1
        obtain ⟨_, h1, h2⟩ := hOj_sub.2 ((P a).edges[m]'hm) heOj
        have hJa := ((hP_orth a).1.1.2.2.2.2 ⟨m, hm⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : m < (P a).verts.length),
            List.getD_eq_getElem _ _ (by omega : m + 1 < (P a).verts.length)] at hJa
        simp only [Fin.getElem_fin] at hJa
        have hvm_Oj : (P a).verts[m]'(by omega) ∈ (T.outerSubgraph arcChoice Γⱼ).verts := by
          rcases hJa with ⟨ha', _⟩ | ⟨_, ha'⟩
          · exact ha' ▸ h1
          · exact ha' ▸ h2
        have hm_lt : m < a₀ a := by
          by_contra hge
          exact Set.disjoint_left.mp hpart1 (hclosed_ge a m (by omega) (by omega)) (Or.inl hvm_Oj)
        obtain ⟨hqm, hem⟩ := hforce.2.1 m hm_lt
        exact ⟨hem ▸ List.getElem_mem hqm, heOj⟩
      · rcases List.mem_iff_getElem.mp heQ' with ⟨m, hm, rfl⟩
        have hELb := (hP_orth b).1.1.2.2.1
        obtain ⟨_, h1, h2⟩ := hOj_sub.2 ((P b).edges[m]'hm) heOj
        have hJb := ((hP_orth b).1.1.2.2.2.2 ⟨m, hm⟩).2.2
        rw [List.getD_eq_getElem _ _ (by omega : m < (P b).verts.length),
            List.getD_eq_getElem _ _ (by omega : m + 1 < (P b).verts.length)] at hJb
        simp only [Fin.getElem_fin] at hJb
        have hvm_Oj : (P b).verts[m]'(by omega) ∈ (T.outerSubgraph arcChoice Γⱼ).verts := by
          rcases hJb with ⟨ha', _⟩ | ⟨_, ha'⟩
          · exact ha' ▸ h1
          · exact ha' ▸ h2
        have hm_lt : m < a₀ b := by
          by_contra hge
          exact Set.disjoint_left.mp hpart1 (hclosed_ge b m (by omega) (by omega)) (Or.inl hvm_Oj)
        obtain ⟨hqm, hem⟩ := hforce.2.2.2.1 m hm_lt
        exact ⟨hem ▸ List.getElem_mem _, heOj⟩

end TracedMap

end

end MinorDecomp
