module

public import MinorDecomp.Nest.Lemma107PlanarBand
public import MinorDecomp.Nest.SphereSplitChild
public import MinorDecomp.Nest.TwoHoleDiskBuild
public import MinorDecomp.Nest.PlanarGapRadials
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Planar Band Split Helpers (Lemma 10.7 & Lemma 10.8)

Provides reusable helpers shared by `Lemma107PlanarSplit` (Lemma 10.7, `m_lvl = none`) and
`Lemma107PlanarMerge` (Lemma 10.8, `m_lvl = some m0`):
`planar_cycle_cells_on_side` certifies cell-side containment, two-cell contact, and vertex cover
for every traced cycle inside a disjoint boundary cycle.
-/

namespace MinorDecomp

private theorem sameFace_to_sameFaceSide_ps {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.SameFace a b) : M.SameFaceSide Γ a b :=
  ((Map.onChosenSide_of_sameFace h).mp (Relation.EqvGen.refl _)).symm

private theorem sameFaceSide_of_sameVertex_not_on {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {a b : Fin M.F} {v : ℕ}
    (hmiss : ∀ c ∈ Γ, M.lab c ≠ some v) (hla : M.lab a = some v) (hab : M.SameVertex a b) :
    M.SameFaceSide Γ a b := by
  have hnot_on : ∀ w : Fin M.F, M.lab w = some v → ¬ M.OnCycle Γ w := by
    intro w hlw hon
    obtain ⟨c, hc, hvc⟩ := exists_sameVertex_of_onCycle hM hΓ hon
    exact hmiss c hc ((hM.lab_eq_of_sameVertex hvc).trans hlw)
  have hgen : ∀ x y : Fin M.F, Relation.EqvGen M.vStep x y → M.lab x = some v →
      M.SameFaceSide Γ x y := by
    intro x y hxy
    induction hxy with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ h' ih =>
      intro hly
      exact Relation.EqvGen.symm _ _ (ih ((hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr h')).trans hly))
    | trans _ _ _ h1 _ ih1 ih2 =>
      intro hlx
      exact Relation.EqvGen.trans _ _ _ (ih1 hlx)
        (ih2 ((hM.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr h1)).symm.trans hlx))
    | rel x _ hxy =>
      intro hlx
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on x hlx⟩)
  exact hgen a b (Map.sameVertex_iff_eqvGen.mp hab) hla

public section

/-- Extract a flag `z` on face `f` with `M.lab z = some v` from `M.AppearsAround f ω` and `v ∈ ω`. -/
theorem flag_of_appearsAround {M : NodeMap} {f : Fin M.F} {ω : List ℕ}
    (happ : M.AppearsAround f ω) {v : ℕ} (hv : v ∈ ω) :
    ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v := by
  obtain ⟨r, hfr, pos, _, _, hlab⟩ := happ
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨M.faceStep^[pos ⟨idx, hidx⟩] r, hfr.trans (M.toMap.sameFace_faceStep_iterate r _), hlab ⟨idx, hidx⟩⟩

/-- Extract a flag `z` on face `f` with `M.lab z = some v` from `some v ∈ M.faceLabs f`. -/
theorem flag_of_faceLabs {M : NodeMap} {f : Fin M.F} {v : ℕ}
    (hv : some v ∈ M.faceLabs f) :
    ∃ z : Fin M.F, M.SameFace f z ∧ M.lab z = some v := by
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hv
  obtain ⟨z, ⟨k, rfl⟩, hlab⟩ := hv
  exact ⟨M.faceStep^[k.1] f, M.toMap.sameFace_faceStep_iterate f k.1, hlab⟩

/-- Any surface cell `k` containing an edge of a simple cycle `D` traced by `Γ` (`4 ≤ Γ.length`)
has `(surfRefs k).faceA` on the `side` side of any disjoint cycle `Γ_ref` whenever `Γ` lies on
the `side` side of `Γ_ref`. Also certifies that `D` meets at least two distinct surface cells. -/
theorem planar_cycle_cells_on_side {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {surfCells : List Cell} (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3)
    (hcells_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ → ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcells_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    {Γ Γ_ref : List (Fin M.F)} (hΓ_cyc : M.IsCycle Γ) (hΓ_len : 4 ≤ Γ.length)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, M.lab c = some v)
    (hΓ_nodes : ∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v)
    (hΓref_cyc : M.IsCycle Γ_ref)
    (hD_miss_ref : ∀ v ∈ D.verts, ∀ c ∈ Γ_ref, M.lab c ≠ some v)
    {side : Fin M.F} (hΓ_side : ∀ c ∈ Γ, onChosenSide M.toMap Γ_ref side c) :
    (∀ e ∈ D.edges, ∀ k : Fin surfCells.length, e ∈ surfCells[k].edges →
      onChosenSide M.toMap Γ_ref side (surfRefs k).faceA) ∧
    (∃ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ ∧
      onChosenSide M.toMap Γ_ref side (surfRefs k₁).faceA ∧
      onChosenSide M.toMap Γ_ref side (surfRefs k₂).faceA ∧
      (∃ e ∈ D.edges, e ∈ surfCells[k₁].edges) ∧
      (∃ e ∈ D.edges, e ∈ surfCells[k₂].edges)) ∧
    (∀ v ∈ D.verts,
      (∃ z, onChosenSide M.toMap Γ_ref side z ∧ M.lab z = some v) ∨
      ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_ref side (surfRefs k).faceA ∧ v ∈ surfCells[k].verts) := by
  classical
  have htwo_raw : ∃ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ ∧
      (∃ e ∈ D.edges, e ∈ surfCells[k₁].edges) ∧ (∃ e ∈ D.edges, e ∈ surfCells[k₂].edges) := by
    have he0_mem : D.edges[0]'(hD.2.1.symm ▸ hD.1) ∈ D.edges := List.getElem_mem _
    obtain ⟨k₁, hk₁⟩ := hD_cov _ he0_mem
    by_contra hnone
    have hall_k1 : ∀ e ∈ D.edges, e ∈ surfCells[k₁].edges := by
      intro e he
      obtain ⟨k₂, hk₂⟩ := hD_cov e he
      by_cases heq : k₁ = k₂
      · exact heq ▸ hk₂
      · exact (hnone ⟨k₁, k₂, heq, ⟨_, he0_mem, hk₁⟩, ⟨e, he, hk₂⟩⟩).elim
    obtain ⟨hΩ_len, hΩ_nd, _, _, hΩ_mem⟩ := cycle_nodeList_props hM hΓ_cyc hΓ_lab
    have hsub : ∀ v ∈ Γ.map (fun c => (M.lab c).getD 0), v ∈ surfCells[k₁].ports := by
      intro v hv
      obtain ⟨c, hc, hlc⟩ := (hΩ_mem v).mp hv
      have hvD : v ∈ D.verts := ((hΓ_nodes v).mp ⟨c, hc, hlc⟩).1
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvD
      have he_in := hall_k1 _ (List.getElem_mem (hD.2.1.symm ▸ hidx))
      obtain ⟨hlt, h1, h2⟩ := hcells_edges _ (List.getElem_mem k₁.2) _ he_in
      have hJ := hD.edge_joins ⟨idx, hD.2.1.symm ▸ hidx⟩
      simp only [Fin.getElem_fin] at hJ
      have hv_k1 : D.verts[idx]'hidx ∈ surfCells[k₁].verts := by
        have hEq : G.edge ⟨D.edges[idx]'(hD.2.1.symm ▸ hidx), hD.edge_lt ⟨idx, hD.2.1.symm ▸ hidx⟩⟩ =
            G.edge ⟨D.edges[idx]'(hD.2.1.symm ▸ hidx), hlt⟩ := rfl
        rw [hEq] at hJ
        rcases hJ with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h' ▸ h1; exact h' ▸ h2]
      exact hcells_np _ (List.getElem_mem k₁.2) _ hv_k1 ⟨c, hlc⟩
    have hcard : (Γ.map (fun c => (M.lab c).getD 0)).length ≤ surfCells[k₁].ports.length := by
      have hsub_fs : (Γ.map (fun c => (M.lab c).getD 0)).toFinset ⊆ surfCells[k₁].ports.toFinset := by
        intro v hv; exact List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
      have h1 := Finset.card_le_card hsub_fs
      rw [List.toFinset_card_of_nodup hΩ_nd] at h1
      exact h1.trans (List.toFinset_card_le _)
    have hle3 : surfCells[k₁].ports.length ≤ 3 := hcells_ord _ (List.getElem_mem k₁.2)
    omega
  have hon_side : ∀ e ∈ D.edges, ∀ k : Fin surfCells.length, e ∈ surfCells[k].edges →
      onChosenSide M.toMap Γ_ref side (surfRefs k).faceA := by
    intro e he k hek
    obtain ⟨v, hvD, hvp⟩ := cycle_hits_port_of_two_cells hcells_edges hcells_edisj hcells_np hcells_sh
      hD hD_cov htwo_raw ⟨e, he, hek⟩
    obtain ⟨z, hzf, hlz⟩ := (surfRefs k).port_in_faceA v hvp
    obtain ⟨c, hcΓ, hlc⟩ := (hΓ_nodes v).mpr ⟨hvD, ⟨z, hlz⟩⟩
    have hsv : M.SameVertex z c := hM.2.2 z c v hlz hlc
    have hsfs_zc := sameFaceSide_of_sameVertex_not_on hM hΓref_cyc (hD_miss_ref v hvD) hlz hsv
    exact Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_ps hzf.symm)
      (Relation.EqvGen.trans _ _ _ hsfs_zc (hΓ_side c hcΓ))
  obtain ⟨k₁, k₂, hne, ⟨e₁, he₁D, he₁k⟩, ⟨e₂, he₂D, he₂k⟩⟩ := htwo_raw
  refine ⟨hon_side, ⟨k₁, k₂, hne, hon_side e₁ he₁D k₁ he₁k, hon_side e₂ he₂D k₂ he₂k,
    ⟨e₁, he₁D, he₁k⟩, ⟨e₂, he₂D, he₂k⟩⟩, ?_⟩
  intro v hvD
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvD
  have he_mem : D.edges[idx]'(hD.2.1.symm ▸ hidx) ∈ D.edges := List.getElem_mem _
  obtain ⟨k, hek⟩ := hD_cov _ he_mem
  obtain ⟨hlt, h1, h2⟩ := hcells_edges _ (List.getElem_mem k.2) _ hek
  have hJ := hD.edge_joins ⟨idx, hD.2.1.symm ▸ hidx⟩
  simp only [Fin.getElem_fin] at hJ
  have hv_k : D.verts[idx]'hidx ∈ surfCells[k].verts := by
    have hEq : G.edge ⟨D.edges[idx]'(hD.2.1.symm ▸ hidx), hD.edge_lt ⟨idx, hD.2.1.symm ▸ hidx⟩⟩ =
        G.edge ⟨D.edges[idx]'(hD.2.1.symm ▸ hidx), hlt⟩ := rfl
    rw [hEq] at hJ
    rcases hJ with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h' ▸ h1; exact h' ▸ h2]
  exact Or.inr ⟨k, hon_side _ he_mem k hek, hv_k⟩

end

end MinorDecomp
