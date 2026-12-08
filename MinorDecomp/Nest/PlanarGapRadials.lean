module

public import MinorDecomp.Nest.Lemma107PlanarCore
public import MinorDecomp.Nest.SphereSplitHost
import MinorDecomp.Nest.PathOps
import MinorDecomp.Nest.Lemma103
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Generic Path-Cycle Separation and Cycle-Length Bound (`PlanarGapRadials`)

Provides reusable `(G, M, surfCells, surfRefs)`-level lemmas for planar, crosscap, handle, and
Lemma 10.8 child-cylinder extraction:
1. `sameFaceSide_of_path_miss_cycle` & `path_hits_cycle_of_sep`: a simple path whose edges are
   covered by `surfCells` and whose vertices miss a cycle `Γ` stays on one side of `Γ`.
2. `cycle_length_ge_of_disj_paths`: `k` pairwise vertex-disjoint paths between two faces separated
   by `Γ` force `k ≤ Γ.length`.
-/

namespace MinorDecomp

private theorem sameFace_to_sameFaceSide_aux {M : Map} {Γ : List (Fin M.F)} {a b : Fin M.F}
    (h : M.SameFace a b) : M.SameFaceSide Γ a b :=
  ((Map.onChosenSide_of_sameFace h).mp (Relation.EqvGen.refl _)).symm

private theorem cycle_end_labs {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)}
    (hΓ : M.IsCycle Γ) (hΓ_lab : ∀ c ∈ Γ, ∃ v, M.lab c = some v) :
    ∀ c ∈ Γ, (∃ v ∈ {v | ∃ c' ∈ Γ, M.lab c' = some v}, M.lab c = some v) ∧
      (∃ v ∈ {v | ∃ c' ∈ Γ, M.lab c' = some v}, M.lab (M.t0 c) = some v) := by
  intro c hc
  obtain ⟨v1, hv1⟩ := hΓ_lab c hc
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
  have hnext := hΓ.2.2.2 ⟨idx, hidx⟩
  let c' := Γ[(idx + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1)
  obtain ⟨v2, hv2⟩ := hΓ_lab c' (List.getElem_mem _)
  refine ⟨⟨v1, ⟨_, List.getElem_mem hidx, hv1⟩, hv1⟩,
    ⟨v2, ⟨c', List.getElem_mem _, hv2⟩, (hM.lab_eq_of_sameVertex hnext).trans hv2⟩⟩

public section

/-- If a simple path `P` in `G` has edges covered by `surfCells` and misses every vertex label of
a cycle `Γ`, then any flags at `P.first` and `P.last` lie on the same side of `Γ`. -/
theorem sameFaceSide_of_path_miss_cycle {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {surfCells : List Cell} (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ → ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcells_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (hchords_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((surfRefs k₁).chord a b) ((surfRefs k₂).chord a' b'))
    {Γ : List (Fin M.F)} (hΓ_cyc : M.IsCycle Γ) (hΓ_lab : ∀ c ∈ Γ, ∃ v, M.lab c = some v)
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hP_cov : ∀ e ∈ P.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hP_miss : ∀ v ∈ P.verts, ∀ c ∈ Γ, M.lab c ≠ some v)
    {zs ze : Fin M.F} (hzs : M.lab zs = some P.first) (hze : M.lab ze = some P.last) :
    M.SameFaceSide Γ zs ze := by
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  let V_Γ : Set ℕ := {v | ∃ c ∈ Γ, M.lab c = some v}
  have hΓ_V := cycle_end_labs hM hΓ_cyc hΓ_lab
  by_cases hlen : 2 ≤ P.verts.length
  · have hcov_uniq : ∀ e, (∃ c ∈ surfCells, e ∈ c.edges) →
        ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges ∧ ∀ k' : Fin surfCells.length, e ∈ surfCells[k'].edges → k' = k := by
      rintro e ⟨c, hc, he⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨⟨k, hk⟩, he, fun k' hk' => by by_contra hne; exact hcells_edisj k' ⟨k, hk⟩ hne e hk' he⟩
    obtain ⟨Φ, nds, hΦ_pos, hnds_len, _, hhead, hlast, hnds_iff, hΦ_props, _, _, _, hΦ_link, _, _⟩ :=
      traceSimplePath_in_cells hM surfRefs hcells_edges hcov_uniq hcells_np hcells_sh hchords_disj
        hP hlen ⟨zs, hzs⟩ ⟨ze, hze⟩
        (fun e he => let ⟨k, hk⟩ := hP_cov e he; ⟨surfCells[k], List.getElem_mem k.2, hk⟩)
    have h0_eq : nds[0]'(by omega) = P.first := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
      exact Option.some.inj hhead
    have hl_eq : nds[Φ.length]'(by omega) = P.last := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      have hidx : nds[nds.length - 1]'(by omega) = nds[Φ.length]'(by omega) := by congr 1; omega
      exact hidx.symm.trans (Option.some.inj hlast)
    refine sameFaceSide_along_disjoint_path hM hΓ_V hΦ_pos hΦ_link (fun k => ?_) ?_ ?_
    · exact ⟨⟨nds[k.1]'(by omega), fun ⟨c, hc, hlc⟩ => hP_miss _ ((hnds_iff _).mp (List.getElem_mem _)).1 c hc hlc, (hΦ_props k).1⟩,
        ⟨nds[k.1 + 1]'(by omega), fun ⟨c, hc, hlc⟩ => hP_miss _ ((hnds_iff _).mp (List.getElem_mem _)).1 c hc hlc, (hΦ_props k).2.1⟩⟩
    · exact hM.2.2 zs (Φ[0]'hΦ_pos) P.first hzs ((hΦ_props ⟨0, hΦ_pos⟩).1.trans (congrArg some h0_eq))
    · have hlab_last : M.lab (M.t0 (Φ[Φ.length - 1]'(by omega))) = some P.last := by
        have h := (hΦ_props ⟨Φ.length - 1, by omega⟩).2.1
        dsimp only at h
        have hidx : nds[Φ.length - 1 + 1]'(by omega) = nds[Φ.length]'(by omega) := by congr 1; omega
        exact h.trans (congrArg some (hidx.trans hl_eq))
      exact hM.2.2 ze (M.t0 (Φ[Φ.length - 1]'(by omega))) P.last hze hlab_last
  · have h1 : P.verts.length = 1 := by omega
    have hfl : P.first = P.last := by
      unfold Path.first Path.last
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
          List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]; congr 1; omega
    have hf_mem : P.first ∈ P.verts := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; exact List.getElem_mem hpos
    exact NodeMap.sameFaceSide_of_sameVertex_not_onCycle hM hΓ_cyc
      (fun c hc hlc => hP_miss _ hf_mem c hc hlc) hzs (hfl ▸ hze)

/-- If a simple cycle `Γ` separates faces `f₁` and `f₂`, then any simple path `P` covered by
`surfCells` starting on `f₁` and ending on `f₂` hits a vertex label of `Γ`. -/
theorem path_hits_cycle_of_sep {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {surfCells : List Cell} (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ → ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcells_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (hchords_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((surfRefs k₁).chord a b) ((surfRefs k₂).chord a' b'))
    {Γ : List (Fin M.F)} (hΓ_cyc : M.IsCycle Γ) (hΓ_lab : ∀ c ∈ Γ, ∃ v, M.lab c = some v)
    {f₁ f₂ : Fin M.F} (hsep : ¬ M.SameFaceSide Γ f₁ f₂)
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hP_cov : ∀ e ∈ P.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    {zs ze : Fin M.F} (hf1 : M.SameFace f₁ zs) (hzs : M.lab zs = some P.first)
    (hf2 : M.SameFace f₂ ze) (hze : M.lab ze = some P.last) :
    ∃ idx : Fin P.verts.length, ∃ c ∈ Γ, M.lab c = some P.verts[idx] := by
  by_contra hnone
  push Not at hnone
  have hmiss : ∀ v ∈ P.verts, ∀ c ∈ Γ, M.lab c ≠ some v := fun v hv c hc => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hnone ⟨idx, hidx⟩ c hc
  have hsfs := sameFaceSide_of_path_miss_cycle hM surfRefs hcells_edges hcells_edisj hcells_np
    hcells_sh hchords_disj hΓ_cyc hΓ_lab hP hP_cov hmiss hzs hze
  exact hsep (Relation.EqvGen.trans _ _ _ (sameFace_to_sameFaceSide_aux hf1)
    (Relation.EqvGen.trans _ _ _ hsfs (sameFace_to_sameFaceSide_aux hf2).symm))

/-- If `k` pairwise vertex-disjoint simple paths covered by `surfCells` connect `f₁` to `f₂`
and `Γ` separates `f₁` from `f₂`, then `k ≤ Γ.length`. -/
theorem cycle_length_ge_of_disj_paths {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {surfCells : List Cell} (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ → ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcells_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (hchords_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((surfRefs k₁).chord a b) ((surfRefs k₂).chord a' b'))
    {Γ : List (Fin M.F)} (hΓ_cyc : M.IsCycle Γ) (hΓ_lab : ∀ c ∈ Γ, ∃ v, M.lab c = some v)
    {f₁ f₂ : Fin M.F} (hsep : ¬ M.SameFaceSide Γ f₁ f₂)
    {k : ℕ} (Ps : Fin k → Path)
    (hPs_path : ∀ j, (Ps j).IsPathIn G {v | v < G.n} {e | e < G.m})
    (hPs_cov : ∀ j, ∀ e ∈ (Ps j).edges, ∃ c : Fin surfCells.length, e ∈ surfCells[c].edges)
    (hPs_disj : ∀ a b : Fin k, a ≠ b → Disjoint {v | v ∈ (Ps a).verts} {v | v ∈ (Ps b).verts})
    (hPs_ends : ∀ j, (∃ zs, M.SameFace f₁ zs ∧ M.lab zs = some (Ps j).first) ∧
                     (∃ ze, M.SameFace f₂ ze ∧ M.lab ze = some (Ps j).last)) :
    k ≤ Γ.length := by
  classical
  obtain ⟨hω_len, _, _, _, hω_mem⟩ := cycle_nodeList_props hM hΓ_cyc hΓ_lab
  have hhit : ∀ j : Fin k, ∃ v ∈ (Ps j).verts, v ∈ Γ.map fun c => (M.lab c).getD 0 := fun j => by
    obtain ⟨⟨zs, hf1, hzs⟩, ⟨ze, hf2, hze⟩⟩ := hPs_ends j
    obtain ⟨idx, c, hc, hlc⟩ := path_hits_cycle_of_sep hM surfRefs hcells_edges hcells_edisj
      hcells_np hcells_sh hchords_disj hΓ_cyc hΓ_lab hsep (hPs_path j) (hPs_cov j) hf1 hzs hf2 hze
    exact ⟨(Ps j).verts[idx], List.getElem_mem idx.2, (hω_mem _).mpr ⟨c, hc, hlc⟩⟩
  let w : Fin k → ℕ := fun j => (hhit j).choose
  have hw_inj : Function.Injective w := fun a b hab => by
    by_contra hne
    have hwa : w a ∈ (Ps a).verts := (hhit a).choose_spec.1
    have hwb : w b ∈ (Ps b).verts := (hhit b).choose_spec.1
    exact Set.disjoint_left.mp (hPs_disj a b hne) hwa (hab ▸ hwb)
  have hsub : (Finset.univ.image w) ⊆ (Γ.map fun c => (M.lab c).getD 0).toFinset := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact List.mem_toFinset.mpr (hhit j).choose_spec.2
  have h1 : k = (Finset.univ.image w).card := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
  have h2 := Finset.card_le_card hsub
  have h3 := List.toFinset_card_le (Γ.map fun c => (M.lab c).getD 0)
  omega

/-- Restrict an `IsOrthogonalToCycle P D` guarantee to `P.subpath a b` whenever every vertex of
`P` on `D.verts` lies in the index range `[a, b]`. -/
theorem isOrthogonalToCycle_subpath {P : Path} {D : Cycle} (hP_len : P.edges.length + 1 = P.verts.length)
    (horth : IsOrthogonalToCycle P D) {a b : ℕ} (hab : a ≤ b) (hb : b < P.verts.length)
    (hwithin : ∀ k : Fin P.verts.length, P.verts[k] ∈ D.verts → a ≤ k.1 ∧ k.1 ≤ b) :
    IsOrthogonalToCycle (P.subpath a b) D := by
  obtain ⟨a₀, a₁, hle, hlt, hv_iff, he_iff⟩ := horth
  have hsub_vlen : (P.subpath a b).verts.length = b - a + 1 := Path.subpath_verts_length P a b
  have hsub_elen : (P.subpath a b).edges.length = b - a := Path.subpath_edges_length P a b
  have ha0_in : a ≤ a₀ ∧ a₀ ≤ b := hwithin ⟨a₀, by omega⟩ ((hv_iff ⟨a₀, by omega⟩).mpr ⟨le_refl _, hle⟩)
  have ha1_in : a ≤ a₁ ∧ a₁ ≤ b := hwithin ⟨a₁, hlt⟩ ((hv_iff ⟨a₁, hlt⟩).mpr ⟨hle, le_refl _⟩)
  refine ⟨a₀ - a, a₁ - a, by omega, by omega, ?_, ?_⟩
  · intro k
    have hk_get : (P.subpath a b).verts[k] = P.verts[a + k.1]'(by omega) :=
      Path.subpath_verts_getElem (by omega) (by omega)
    rw [hk_get]
    have h := hv_iff ⟨a + k.1, by omega⟩
    simp only [Fin.getElem_fin] at h
    rw [h]; omega
  · intro k
    have hk_get : (P.subpath a b).edges[k] = P.edges[a + k.1]'(by omega) :=
      Path.subpath_edges_getElem (by omega) (by omega)
    rw [hk_get]
    have h := he_iff ⟨a + k.1, by omega⟩
    simp only [Fin.getElem_fin] at h
    rw [h]; omega

end

end MinorDecomp
