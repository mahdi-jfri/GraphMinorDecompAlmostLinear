module

public import MinorDecomp.Nest.Lemma107PlanarTop
public import MinorDecomp.Nest.Lemma107BandData
import MinorDecomp.Nest.TwoHoleDiskBuild
import MinorDecomp.Nest.SphereSplitHost
import MinorDecomp.Nest.PlanarSplitHelpers
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Planar Band Traced Spheres and Two-Hole Host (`AA^R`, Lemma 10.7)

Converts `PlanarBandStepOutput` + `PlanarBandStepExtra` (`Lemma107PlanarTop.lean`) into the two
opening `BandSphere`s (`sph 0`, `sph 1`), the outstanding subgraph `(Vout, Eout)`, and the
two-hole sphere host rendition (`host`, `hole`, `rev`) required by `BandSphereData`
(`Lemma107BandData.lean`).

* `cutPlanarOpeningSphere`: cuts `rb.M_ref` along the other opening's top trace `Γ_other_top`
  keeping `outer_ref`, filters `rb.surfCells` to cells with both `faceA` and `faceB` on the
  `outer_ref` side so every kept cell retains a full `CellRefinement`, lifts `Γ i`, and proves
  exact `insideV`, `insideE`, `coreV`, `coreE`, and `topList` equivalences back to `rb.M_ref`.
* `buildPlanarBandHost`: cuts `rb.M_ref` along `Γ1_top` then `Γ2_top` keeping `outer_ref`, installs
  the two vortex cells `hole 0` (`rev = false`) and `hole 1` (`rev = true`), and certifies
  `IsBorderedRenditionOn` on `(bandHostV, bandHostE)`.
* `buildPlanarBandSphereBundle`: bundles `Vout`, `Eout`, `sph`, `host`, `hole`, `rev`, and all
  enclosure, contact, foreignness, and path-side properties for `Lemma107PlanarData.lean`.
-/

namespace MinorDecomp

private theorem fin2_cases (o : Fin 2) : o = 0 ∨ o = 1 := by wr_omega

private theorem list_getElem_fin_eq {α : Type*} (L : List α) (j : ℕ) (hj : j < L.length) :
    L[j]'hj = L[(⟨j, hj⟩ : Fin L.length)] := rfl

private theorem list_getElem_fin_mem {α : Type*} (L : List α) (k : Fin L.length) : L[k] ∈ L :=
  List.getElem_mem k.2

/-- Given a simple path `P` in `G` whose endpoints are nodes of `M` and whose edges lie in
`surfCells`, any edge `P.edges[r] ∈ surfCells[k].edges` is bracketed by consecutive nodes
`p < q` on `P` such that `P.edges[p] ∈ surfCells[k].edges`, `P.verts[p]` and `P.verts[q]`
are distinct terminals of `surfCells[k]`, and no interior vertex between `p` and `q` is a node. -/
private theorem path_edge_bracket_nodes {G : Graph} {M : NodeMap} {surfCells : List Cell}
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (P : Path) (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hP_cov : ∀ e ∈ P.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hPf : M.IsNode P.first) (hPl : M.IsNode P.last)
    (r : ℕ) (hr : r < P.edges.length) (k : Fin surfCells.length) (hk : P.edges[r]'hr ∈ surfCells[k].edges) :
    ∃ p q : ℕ, ∃ (hpq : p < q) (hq : q < P.verts.length) (he : p < P.edges.length),
      p ≤ r ∧ r < q ∧
      M.IsNode (P.verts[p]'(by wr_omega)) ∧ M.IsNode (P.verts[q]'hq) ∧
      (∀ t (_ht1 : p < t) (_ht2 : t < q), ¬ M.IsNode (P.verts[t]'(by wr_omega))) ∧
      P.edges[p]'he ∈ surfCells[k].edges ∧
      P.verts[p]'(by wr_omega) ∈ surfCells[k].ports ∧
      P.verts[q]'hq ∈ surfCells[k].ports ∧
      P.verts[p]'(by wr_omega) ≠ P.verts[q]'hq := by
  classical
  have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have h0_node : M.IsNode (P.verts[0]'(by wr_omega)) := by
    have h0 : P.first = P.verts[0]'(by wr_omega) := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
    exact h0 ▸ hPf
  have hlast_node : M.IsNode (P.verts[P.verts.length - 1]'(by wr_omega)) := by
    have hl : P.last = P.verts[P.verts.length - 1]'(by wr_omega) := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
    exact hl ▸ hPl
  -- Largest node index `p ≤ r`:
  let S_le : Finset ℕ := (Finset.range (r + 1)).filter fun t =>
    ∃ ht : t < P.verts.length, M.IsNode (P.verts[t]'ht)
  have h0_in : 0 ∈ S_le := by simp [S_le]; exact ⟨by wr_omega, h0_node⟩
  let p : ℕ := S_le.max' ⟨0, h0_in⟩
  have hp_mem := Finset.mem_filter.mp (Finset.max'_mem S_le ⟨0, h0_in⟩)
  have hp_le : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem.1)
  obtain ⟨hp_lt, hp_node⟩ := hp_mem.2
  -- Smallest node index `q > r`:
  let S_gt : Finset ℕ := (Finset.Ioc r (P.verts.length - 1)).filter fun t =>
    ∃ ht : t < P.verts.length, M.IsNode (P.verts[t]'ht)
  have hl_in : P.verts.length - 1 ∈ S_gt := by
    simp [S_gt]; exact ⟨by wr_omega, by wr_omega, hlast_node⟩
  let q : ℕ := S_gt.min' ⟨P.verts.length - 1, hl_in⟩
  have hq_mem := Finset.mem_filter.mp (Finset.min'_mem S_gt ⟨P.verts.length - 1, hl_in⟩)
  have hr_lt_q : r < q := (Finset.mem_Ioc.mp hq_mem.1).1
  obtain ⟨hq_lt, hq_node⟩ := hq_mem.2
  have hmid : ∀ t (ht1 : p < t) (ht2 : t < q), ¬ M.IsNode (P.verts[t]'(by wr_omega)) := by
    intro t ht1 ht2 hn
    by_cases htr : t ≤ r
    · have ht_in : t ∈ S_le := by simp [S_le]; exact ⟨by wr_omega, by wr_omega, hn⟩
      exact Nat.not_lt_of_ge (Finset.le_max' S_le t ht_in) ht1
    · have ht_in : t ∈ S_gt := by simp [S_gt]; exact ⟨by wr_omega, by wr_omega, hn⟩
      exact Nat.not_lt_of_ge (Finset.min'_le S_gt t ht_in) ht2
  -- Helper: adjacent edges sharing a non-node vertex lie in the same cell:
  have hstep_same : ∀ t (ht1 : p ≤ t) (ht2 : t + 1 < q), ∀ k₁ k₂ : Fin surfCells.length,
      P.edges[t]'(by wr_omega) ∈ surfCells[k₁].edges → P.edges[t + 1]'(by wr_omega) ∈ surfCells[k₂].edges →
      k₁ = k₂ := by
    intro t ht1 ht2 k₁ k₂ h1 h2
    by_contra hne
    obtain ⟨hm1, hv1a, hv1b⟩ := hcell_edges _ (List.getElem_mem k₁.2) _ h1
    obtain ⟨hm2, hv2a, hv2b⟩ := hcell_edges _ (List.getElem_mem k₂.2) _ h2
    obtain ⟨he1, _, hJ1⟩ := hP.2.2.2.2 ⟨t, by wr_omega⟩
    obtain ⟨he2, _, hJ2⟩ := hP.2.2.2.2 ⟨t + 1, by wr_omega⟩
    have hv_in1 : P.verts[t + 1]'(by wr_omega) ∈ surfCells[k₁].verts := by
      have : G.edge ⟨_, hm1⟩ = G.edge ⟨_, he1⟩ := rfl
      rw [this] at hv1a hv1b
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ1
      rcases hJ1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h ▸ hv1b
      · exact h ▸ hv1a
    have hv_in2 : P.verts[t + 1]'(by wr_omega) ∈ surfCells[k₂].verts := by
      have : G.edge ⟨_, hm2⟩ = G.edge ⟨_, he2⟩ := rfl
      rw [this] at hv2a hv2b
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ2
      rcases hJ2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h ▸ hv2a
      · exact h ▸ hv2b
    exact hmid (t + 1) (by wr_omega) ht2 (hcell_sh k₁ k₂ hne _ hv_in1 hv_in2)
  have hall_in_k : ∀ t (ht1 : p ≤ t) (ht2 : t < q), P.edges[t]'(by wr_omega) ∈ surfCells[k].edges := by
    have hdown : ∀ d, p + d ≤ r → P.edges[r - d]'(by wr_omega) ∈ surfCells[k].edges := by
      intro d; induction d with
      | zero => intro _; simpa using hk
      | succ d ih =>
        intro hge
        have hprev := ih (by wr_omega)
        obtain ⟨k', hk'⟩ := hP_cov _ (List.getElem_mem (show r - (d + 1) < P.edges.length by wr_omega))
        have hprev' : P.edges[r - (d + 1) + 1]'(by wr_omega) ∈ surfCells[k].edges := by
          have heq_idx : r - (d + 1) + 1 = r - d := by wr_omega
          simpa [heq_idx] using hprev
        have hkk' := hstep_same (r - (d + 1)) (by wr_omega) (by wr_omega) k' k hk' hprev'
        exact hkk' ▸ hk'
    have hup : ∀ d (_hd : r + d < q), P.edges[r + d]'(by wr_omega) ∈ surfCells[k].edges := by
      intro d; induction d with
      | zero => intro _; simpa using hk
      | succ d ih =>
        intro hlt
        have hprev := ih (by wr_omega)
        obtain ⟨k', hk'⟩ := hP_cov _ (List.getElem_mem (show r + (d + 1) < P.edges.length by wr_omega))
        have hkk' := hstep_same (r + d) (by wr_omega) (by wr_omega) k k' hprev hk'
        exact hkk'.symm ▸ hk'
    intro t ht1 ht2
    by_cases htr : t ≤ r
    · have h1 := hdown (r - t) (by wr_omega)
      have heq : r - (r - t) = t := by wr_omega
      exact (by simpa [heq] using h1)
    · have h1 := hup (t - r) (by wr_omega)
      have heq : r + (t - r) = t := by wr_omega
      exact (by simpa [heq] using h1)
  have hep_k : P.edges[p]'(by wr_omega) ∈ surfCells[k].edges := hall_in_k p (le_refl _) (by wr_omega)
  have heq_k : P.edges[q - 1]'(by wr_omega) ∈ surfCells[k].edges := hall_in_k (q - 1) (by wr_omega) (by wr_omega)
  have hp_port : P.verts[p]'(by wr_omega) ∈ surfCells[k].ports := by
    obtain ⟨hm, hv1, hv2⟩ := hcell_edges _ (List.getElem_mem k.2) _ hep_k
    obtain ⟨he, _, hJ⟩ := hP.2.2.2.2 ⟨p, by wr_omega⟩
    have : G.edge ⟨_, hm⟩ = G.edge ⟨_, he⟩ := rfl
    rw [this] at hv1 hv2
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
    refine hcell_np _ (List.getElem_mem k.2) _ ?_ hp_node
    rcases hJ with ⟨h, _⟩ | ⟨_, h⟩
    · exact h ▸ hv1
    · exact h ▸ hv2
  have hq_port : P.verts[q]'hq_lt ∈ surfCells[k].ports := by
    obtain ⟨hm, hv1, hv2⟩ := hcell_edges _ (List.getElem_mem k.2) _ heq_k
    obtain ⟨he, _, hJ⟩ := hP.2.2.2.2 ⟨q - 1, by wr_omega⟩
    have : G.edge ⟨_, hm⟩ = G.edge ⟨_, he⟩ := rfl
    rw [this] at hv1 hv2
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
    have hidx : q - 1 + 1 = q := by wr_omega
    simp only [hidx] at hJ
    refine hcell_np _ (List.getElem_mem k.2) _ ?_ hq_node
    rcases hJ with ⟨_, h⟩ | ⟨h, _⟩
    · exact h ▸ hv2
    · exact h ▸ hv1
  have hpq_ne : P.verts[p]'(by wr_omega) ≠ P.verts[q]'hq_lt := fun h => by
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
  exact ⟨p, q, by wr_omega, hq_lt, by wr_omega, hp_le, hr_lt_q, hp_node, hq_node, hmid, hep_k, hp_port, hq_port, hpq_ne⟩

section MapHelpers

private theorem two_sides_of_sep_sph {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {a b : Fin M.F} (hsep : ¬ M.SameFaceSide Γ a b)
    (z : Fin M.F) : M.SameFaceSide Γ z a ∨ M.SameFaceSide Γ z b := by
  have hc0 : Γ[0]'hΓ.1 ∈ Γ := List.getElem_mem hΓ.1
  obtain ⟨_, _, hcov⟩ := M.cycle_two_sides hM hχ hΓ
  rcases hcov _ hc0 a with ha1 | ha2
  · rcases hcov _ hc0 b with hb1 | hb2
    · exact (hsep (Relation.EqvGen.trans _ _ _ ha1 hb1.symm)).elim
    · rcases hcov _ hc0 z with hz1 | hz2
      · exact Or.inl (Relation.EqvGen.trans _ _ _ hz1 ha1.symm)
      · exact Or.inr (Relation.EqvGen.trans _ _ _ hz2 hb2.symm)
  · rcases hcov _ hc0 b with hb1 | hb2
    · rcases hcov _ hc0 z with hz1 | hz2
      · exact Or.inr (Relation.EqvGen.trans _ _ _ hz1 hb1.symm)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ hz2 ha2.symm)
    · exact (hsep (Relation.EqvGen.trans _ _ _ ha2 hb2.symm)).elim

private theorem sameFaceSide_of_sameVertex_not_on_sph {M : NodeMap} (hM : M.IsValid)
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

/-- A path `P` whose edges lie in `surfCells`, starting at a vertex with a flag on `fOut`-side of
`Γ` and disjoint from `V_Γ` (which contains all labels of `Γ`), keeps every flag of its vertices
and both faces `faceA, faceB` of every cell meeting it strictly on the `fOut`-side of `Γ`. -/
public theorem path_cells_on_chosenSide {G : Graph} {M : NodeMap} (hM : M.IsValid)
    {surfCells : List Cell} (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    {Γ : List (Fin M.F)} (hΓ_cyc : M.IsCycle Γ) {fOut : Fin M.F} {V_Γ : Set ℕ}
    (hΓ_V : ∀ c ∈ Γ, ∃ v ∈ V_Γ, M.lab c = some v)
    {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hP_start : ∃ z : Fin M.F, onChosenSide M.toMap Γ fOut z ∧ M.lab z = some P.first)
    (hP_cov : ∀ e ∈ P.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hP_disj : Disjoint {v | v ∈ P.verts} V_Γ) :
    (∀ v ∈ P.verts,
      (∀ z : Fin M.F, M.lab z = some v → onChosenSide M.toMap Γ fOut z) ∧
      (∀ k : Fin surfCells.length, v ∈ surfCells[k].verts →
        onChosenSide M.toMap Γ fOut (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ fOut (surfRefs k).faceB)) ∧
    (∀ e ∈ P.edges, ∀ k : Fin surfCells.length, e ∈ surfCells[k].edges →
      onChosenSide M.toMap Γ fOut (surfRefs k).faceA ∧
      onChosenSide M.toMap Γ fOut (surfRefs k).faceB) := by
  have hmiss : ∀ v ∈ P.verts, ∀ c ∈ Γ, M.lab c ≠ some v := fun v hv c hc hlc => by
    obtain ⟨w, hw, hlw⟩ := hΓ_V c hc
    exact Set.disjoint_left.mp hP_disj hv (Option.some.inj (hlc.symm.trans hlw) ▸ hw)
  have hinv : ∀ t (ht : t < P.verts.length),
      (∀ z : Fin M.F, M.lab z = some (P.verts[t]'ht) → onChosenSide M.toMap Γ fOut z) ∧
      (∀ k : Fin surfCells.length, P.verts[t]'ht ∈ surfCells[k].verts →
        onChosenSide M.toMap Γ fOut (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ fOut (surfRefs k).faceB) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 : P.verts[0]'ht = P.first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem ht]; rfl
      obtain ⟨z0, hz0_s, hz0_l⟩ := hP_start
      have hall : ∀ z : Fin M.F, M.lab z = some (P.verts[0]'ht) → onChosenSide M.toMap Γ fOut z := fun z hlz => by
        have hsv := hM.2.2 z z0 (P.verts[0]'ht) hlz (hz0_l.trans (congrArg some h0.symm))
        exact Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph hM hΓ_cyc (hmiss _ (List.getElem_mem ht)) hlz hsv) hz0_s
      refine ⟨hall, fun k hvk => ?_⟩
      have hport : P.verts[0]'ht ∈ surfCells[k].ports :=
        hcells_np _ (List.getElem_mem k.2) _ hvk ⟨z0, hz0_l.trans (congrArg some h0.symm)⟩
      obtain ⟨za, hsfA, hlA⟩ := (surfRefs k).port_in_faceA _ hport
      obtain ⟨zb, hsfB, hlB⟩ := (surfRefs k).port_in_faceB _ hport
      exact ⟨(Map.onChosenSide_of_sameFace hsfA).mp (hall za hlA),
             (Map.onChosenSide_of_sameFace hsfB).mp (hall zb hlB)⟩
    | succ t ih =>
      intro ht
      have ht0 : t < P.verts.length := by wr_omega
      have hte : t < P.edges.length := by have := hP.2.2.1; wr_omega
      obtain ⟨k0, hk0⟩ := hP_cov _ (List.getElem_mem hte)
      obtain ⟨he_lt, _, hJ⟩ := hP.2.2.2.2 ⟨t, hte⟩
      rw [List.getD_eq_getElem _ _ ht0, List.getD_eq_getElem _ _ ht] at hJ
      obtain ⟨he_lt', h1v, h2v⟩ := hcells_edges _ (List.getElem_mem k0.2) _ hk0
      have hedge_eq : G.edge ⟨P.edges[t]'hte, he_lt'⟩ = G.edge ⟨P.edges[t]'hte, he_lt⟩ := rfl
      rw [hedge_eq] at h1v h2v
      have hvt_k0 : P.verts[t]'ht0 ∈ surfCells[k0].verts := by
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1v; exact h2 ▸ h2v
      have hvt1_k0 : P.verts[t + 1]'ht ∈ surfCells[k0].verts := by
        rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2v; exact h1 ▸ h1v
      have hk0_AB := (ih ht0).2 k0 hvt_k0
      have hall : ∀ z : Fin M.F, M.lab z = some (P.verts[t + 1]'ht) → onChosenSide M.toMap Γ fOut z := fun z hlz => by
        have hport : P.verts[t + 1]'ht ∈ surfCells[k0].ports :=
          hcells_np _ (List.getElem_mem k0.2) _ hvt1_k0 ⟨z, hlz⟩
        obtain ⟨za, hsfA, hlA⟩ := (surfRefs k0).port_in_faceA _ hport
        have hza_s : onChosenSide M.toMap Γ fOut za := (Map.onChosenSide_of_sameFace hsfA).mpr hk0_AB.1
        have hsv := hM.2.2 z za _ hlz hlA
        exact Relation.EqvGen.trans _ za _ (sameFaceSide_of_sameVertex_not_on_sph hM hΓ_cyc (hmiss _ (List.getElem_mem ht)) hlz hsv) hza_s
      refine ⟨hall, fun k hvk => ?_⟩
      by_cases hk : k = k0
      · exact hk ▸ hk0_AB
      · have hnd : M.IsNode (P.verts[t + 1]'ht) := hcells_sh k k0 hk _ hvk hvt1_k0
        have hport : P.verts[t + 1]'ht ∈ surfCells[k].ports := hcells_np _ (List.getElem_mem k.2) _ hvk hnd
        obtain ⟨za, hsfA, hlA⟩ := (surfRefs k).port_in_faceA _ hport
        obtain ⟨zb, hsfB, hlB⟩ := (surfRefs k).port_in_faceB _ hport
        exact ⟨(Map.onChosenSide_of_sameFace hsfA).mp (hall za hlA),
               (Map.onChosenSide_of_sameFace hsfB).mp (hall zb hlB)⟩
  refine ⟨fun v hv => ?_, fun e he k hk => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hinv t ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨he_lt, _, hJ⟩ := hP.2.2.2.2 ⟨t, ht⟩
    have ht0 : t < P.verts.length := by have := hP.2.2.1; wr_omega
    have ht1 : t + 1 < P.verts.length := by have := hP.2.2.1; wr_omega
    rw [List.getD_eq_getElem _ _ ht0, List.getD_eq_getElem _ _ ht1] at hJ
    obtain ⟨he_lt', h1v, h2v⟩ := hcells_edges _ (List.getElem_mem k.2) _ hk
    have hedge_eq : G.edge ⟨P.edges[t]'ht, he_lt'⟩ = G.edge ⟨P.edges[t]'ht, he_lt⟩ := rfl
    rw [hedge_eq] at h1v h2v
    have hvt_k : P.verts[t]'ht0 ∈ surfCells[k].verts := by
      rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1v; exact h2 ▸ h2v
    exact (hinv t ht0).2 k hvt_k

end MapHelpers

/-! ## 1. Cutting one opening sphere from `rb.M_ref` -/

public section CutOpening

/-- Bundled `BandSphere` produced by cutting a two-opening sphere `M` along the other opening's top
trace `Γ_other`, together with exact equivalences back to `M`. -/
structure CutOpeningSphere (G : Graph) (n : ℕ) (M : NodeMap) (fOpen fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (D : Fin (3 * n + 2) → Cycle) (Γ : Fin (3 * n + 2) → List (Fin M.F))
    (Γ_other : List (Fin M.F)) where
  sph : BandSphere G n
  hD_eq : sph.D = D
  hports_eq : ∀ ports, sph.ports = ports → True
  hnode_iff : ∀ v, sph.M.IsNode v ↔
    ∃ z : Fin M.F, (onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z) ∧ M.lab z = some v
  hcell_sub : ∀ c ∈ sph.cells, ∃ k : Fin surfCells.length,
    onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
    onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB ∧
    c.ports = surfCells[k].ports ∧ c.verts = surfCells[k].verts ∧ c.edges = surfCells[k].edges
  hcell_of : ∀ k : Fin surfCells.length,
    onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA →
    onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB →
    ∃ j : Fin sph.cells.length, sph.cells[j].edges = surfCells[k].edges ∧ sph.cells[j].verts = surfCells[k].verts
  hinsideV_eq : ∀ i : Fin (3 * n + 2), sph.insideV i =
    {v | (∃ z : Fin M.F, onChosenSide M.toMap (Γ i) fOpen z ∧ M.lab z = some v) ∨
      (∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ i) fOpen (surfRefs k).faceA ∧ v ∈ surfCells[k].verts) ∨
      v ∈ (D i).verts}
  hinsideE_eq : ∀ i : Fin (3 * n + 2), sph.insideE i =
    {e | (∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ i) fOpen (surfRefs k).faceA ∧ e ∈ surfCells[k].edges) ∨
      e ∈ (D i).edges}
  hcoreV_eq : sph.coreV =
    {v | (∃ z : Fin M.F, (onChosenSide M.toMap (Γ (BandSphere.top n)) fOpen z ∨ M.OnCycle (Γ (BandSphere.top n)) z) ∧
        M.lab z = some v) ∨
      ∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ (BandSphere.top n)) fOpen (surfRefs k).faceA ∧
        v ∈ surfCells[k].verts}
  hcoreE_eq : sph.coreE =
    {e | ∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ (BandSphere.top n)) fOpen (surfRefs k).faceA ∧
      e ∈ surfCells[k].edges}
  htopList_eq : sph.topList = (Γ (BandSphere.top n)).map fun c => (M.lab c).getD 0
  hsite_out : ∀ v, (∃ z : Fin M.F, M.SameFace fOut z ∧ M.lab z = some v) →
    sph.M.IsNode v ∧ ∃ z : Fin sph.M.F, sph.M.lab z = some v ∧
      sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut

end CutOpening

private theorem cutOpening_inside_eqs {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2) (fOpen fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (D : Fin (3 * n + 2) → Cycle) (Γ : Fin (3 * n + 2) → List (Fin M.F))
    (Γ_other : List (Fin M.F)) (hΓother_cyc : M.IsCycle Γ_other)
    (hfOpen_on_out_other : onChosenSide M.toMap Γ_other fOut fOpen)
    (hΓ_on_out_other : ∀ i, ∀ c ∈ Γ i,
      onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c))
    (hmutual_open : ∀ i, ∀ z : Fin M.F, M.SameFaceSide (Γ i) z fOpen → onChosenSide M.toMap Γ_other fOut z)
    (sph : BandSphere G n)
    (hM_eq : sph.M = M.splitSide hM hχ Γ_other hΓother_cyc fOut)
    (hfOpen_eq : sph.fOpen = hM_eq ▸ M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOpen (Or.inl hfOpen_on_out_other))
    (hfOut_eq : sph.fOut = hM_eq ▸ M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOut (Or.inl (Relation.EqvGen.refl _)))
    (hD_eq : sph.D = D)
    (hΓ_eq : ∀ i, sph.Γ i = hM_eq ▸ (Γ i).pmap
      (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h))
    (orig : Fin sph.cells.length → Fin surfCells.length)
    (horig_in : ∀ j, onChosenSide M.toMap Γ_other fOut (surfRefs (orig j)).faceA ∧
      onChosenSide M.toMap Γ_other fOut (surfRefs (orig j)).faceB)
    (horig_surj : ∀ k, onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA →
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB → ∃ j, orig j = k)
    (hopen_cell_keep : ∀ i k, onChosenSide M.toMap (Γ i) fOpen (surfRefs k).faceA →
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB)
    (hcell_ve : ∀ j, sph.cells[j].verts = surfCells[orig j].verts ∧ sph.cells[j].edges = surfCells[orig j].edges)
    (href_fA : ∀ j, (sph.refs j).faceA = hM_eq ▸ M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
      (surfRefs (orig j)).faceA (Or.inl (horig_in j).1))
    (hΓ₀_props : ∀ i,
      let Γ₀i := (Γ i).pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
      (∀ z, (M.splitSide hM hχ Γ_other hΓother_cyc fOut).OnCycle Γ₀i z ↔
        M.OnCycle (Γ i) (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z)) ∧
      (∀ a b (ha : onChosenSide M.toMap Γ_other fOut a) (hb : onChosenSide M.toMap Γ_other fOut b),
        ((M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFaceSide Γ₀i
          (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut a (Or.inl ha))
          (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut b (Or.inl hb)) ↔
          M.SameFaceSide (Γ i) a b)) ∧
      (∀ z, (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFaceSide Γ₀i z
          (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOpen (Or.inl hfOpen_on_out_other)) →
        onChosenSide M.toMap Γ_other fOut (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z))) :
    (∀ i, sph.insideV i =
      {v | (∃ z : Fin M.F, onChosenSide M.toMap (Γ i) fOpen z ∧ M.lab z = some v) ∨
        (∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ i) fOpen (surfRefs k).faceA ∧ v ∈ surfCells[k].verts) ∨
        v ∈ (D i).verts}) ∧
    (∀ i, sph.insideE i =
      {e | (∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ i) fOpen (surfRefs k).faceA ∧ e ∈ surfCells[k].edges) ∨
        e ∈ (D i).edges}) ∧
    (sph.coreV =
      {v | (∃ z : Fin M.F, (onChosenSide M.toMap (Γ (BandSphere.top n)) fOpen z ∨ M.OnCycle (Γ (BandSphere.top n)) z) ∧
          M.lab z = some v) ∨
        ∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ (BandSphere.top n)) fOpen (surfRefs k).faceA ∧
          v ∈ surfCells[k].verts}) ∧
    (sph.coreE =
      {e | ∃ k : Fin surfCells.length, onChosenSide M.toMap (Γ (BandSphere.top n)) fOpen (surfRefs k).faceA ∧
        e ∈ surfCells[k].edges}) ∧
    (sph.topList = (Γ (BandSphere.top n)).map fun c => (M.lab c).getD 0) ∧
    (∀ v, (∃ z : Fin M.F, M.SameFace fOut z ∧ M.lab z = some v) →
      sph.M.IsNode v ∧ ∃ z : Fin sph.M.F, sph.M.lab z = some v ∧
        sph.M.SameFaceSide (sph.Γ (BandSphere.top n)) z sph.fOut) := by
  cases sph with | mk M' valid' sphere' fOpen' fOut' nodes_lt' cells' refs' cell_ord' cell_nd' cell_faces' cell_open' cell_chords' cell_edges' cell_edisj' cell_np' cell_sh' ports' ports_nd' ports_app' D' Γ' D_cyc' D_disj' D_cov' ports_off' Γ_cyc' Γ_len' Γ_lab' Γ_nodes' Γ_match' Γ_sep' Γ_nested' =>
  dsimp only at hM_eq hfOpen_eq hfOut_eq hD_eq hΓ_eq orig horig_in horig_surj hcell_ve href_fA
  subst hM_eq
  dsimp only at hfOpen_eq hfOut_eq hD_eq hΓ_eq href_fA
  subst hfOpen_eq hfOut_eq hD_eq
  have hΓ_eq' : ∀ i, Γ' i = (Γ i).pmap
      (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h) := hΓ_eq
  have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
      M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z hz) = z :=
    fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; ext v; simp only [BandSphere.insideV, Set.mem_ofPred_eq, hΓ_eq' i]
    constructor
    · rintro (⟨z, hz, hlz⟩ | ⟨j, hj, hvj⟩ | hvD)
      · have hz_in := (hΓ₀_props i).2.2 z hz
        have hz_eq : z = M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
            (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z) (Or.inl hz_in) :=
          Map.splitOut_injective hM.1 hχ hΓother_cyc hso.symm
        rw [hz_eq] at hz
        exact Or.inl ⟨M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z,
          ((hΓ₀_props i).2.1 _ _ hz_in hfOpen_on_out_other).mp hz, hlz⟩
      · rw [href_fA j] at hj; rw [(hcell_ve j).1] at hvj
        exact Or.inr (Or.inl ⟨orig j, ((hΓ₀_props i).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mp hj, hvj⟩)
      · exact Or.inr (Or.inr hvD)
    · rintro (⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD)
      · have hz_in := hmutual_open i z hz
        refine Or.inl ⟨M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z (Or.inl hz_in),
          ((hΓ₀_props i).2.1 z fOpen hz_in hfOpen_on_out_other).mpr hz, ?_⟩
        change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut _) = some v; rwa [hso]
      · have hkeep := hopen_cell_keep i k hk
        obtain ⟨j, hj⟩ := horig_surj k hkeep.1 hkeep.2
        refine Or.inr (Or.inl ⟨j, ?_, by rw [(hcell_ve j).1]; simpa [hj] using hvk⟩)
        rw [href_fA j]
        exact ((hΓ₀_props i).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mpr (hj.symm ▸ hk)
      · exact Or.inr (Or.inr hvD)
  · intro i; ext e; simp only [BandSphere.insideE, Set.mem_ofPred_eq, hΓ_eq' i]
    constructor
    · rintro (⟨j, hj, hej⟩ | heD)
      · rw [href_fA j] at hj; rw [(hcell_ve j).2] at hej
        exact Or.inl ⟨orig j, ((hΓ₀_props i).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mp hj, hej⟩
      · exact Or.inr heD
    · rintro (⟨k, hk, hek⟩ | heD)
      · have hkeep := hopen_cell_keep i k hk
        obtain ⟨j, hj⟩ := horig_surj k hkeep.1 hkeep.2
        refine Or.inl ⟨j, ?_, by rw [(hcell_ve j).2]; simpa [hj] using hek⟩
        rw [href_fA j]
        exact ((hΓ₀_props i).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mpr (hj.symm ▸ hk)
      · exact Or.inr heD
  · ext v; simp only [BandSphere.coreV, Set.mem_ofPred_eq, hΓ_eq' (BandSphere.top n)]
    constructor
    · rintro (⟨z, hz | hon, hlz⟩ | ⟨j, hj, hvj⟩)
      · have hz_in := (hΓ₀_props (BandSphere.top n)).2.2 z hz
        have hz_eq : z = M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
            (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z) (Or.inl hz_in) :=
          Map.splitOut_injective hM.1 hχ hΓother_cyc hso.symm
        rw [hz_eq] at hz
        exact Or.inl ⟨M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z,
          Or.inl (((hΓ₀_props _).2.1 _ _ hz_in hfOpen_on_out_other).mp hz), hlz⟩
      · exact Or.inl ⟨M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z,
          Or.inr (((hΓ₀_props _).1 z).mp hon), hlz⟩
      · rw [href_fA j] at hj; rw [(hcell_ve j).1] at hvj
        exact Or.inr ⟨orig j, ((hΓ₀_props _).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mp hj, hvj⟩
    · rintro (⟨z, hz | hon, hlz⟩ | ⟨k, hk, hvk⟩)
      · have hz_in := hmutual_open (BandSphere.top n) z hz
        refine Or.inl ⟨M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z (Or.inl hz_in),
          Or.inl (((hΓ₀_props _).2.1 _ _ hz_in hfOpen_on_out_other).mpr hz), ?_⟩
        change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut _) = some v; rwa [hso]
      · have hz_in : onChosenSide M.toMap Γ_other fOut z := by
          obtain ⟨c, hc, hse⟩ := hon
          have ht0_s : ∀ w : Fin M.F, onChosenSide M.toMap Γ_other fOut w → onChosenSide M.toMap Γ_other fOut (M.t0 w) :=
            fun w hw => (Map.onChosenSide_of_sameFace (M.toMap.sameFace_t0 w)).mp hw
          rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
          · exact h ▸ (hΓ_on_out_other _ c hc).1
          · exact h ▸ ht0_s _ (hΓ_on_out_other _ c hc).1
          · exact h ▸ (hΓ_on_out_other _ c hc).2
          · exact h ▸ ht0_s _ (hΓ_on_out_other _ c hc).2
        refine Or.inl ⟨M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z (Or.inl hz_in),
          Or.inr (((hΓ₀_props _).1 _).mpr (by rw [hso]; exact hon)), ?_⟩
        change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut _) = some v; rwa [hso]
      · have hkeep := hopen_cell_keep (BandSphere.top n) k hk
        obtain ⟨j, hj⟩ := horig_surj k hkeep.1 hkeep.2
        refine Or.inr ⟨j, ?_, by rw [(hcell_ve j).1]; simpa [hj] using hvk⟩
        rw [href_fA j]
        exact ((hΓ₀_props _).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mpr (hj.symm ▸ hk)
  · ext e; simp only [BandSphere.coreE, Set.mem_ofPred_eq, hΓ_eq' (BandSphere.top n)]
    constructor
    · rintro ⟨j, hj, hej⟩
      rw [href_fA j] at hj; rw [(hcell_ve j).2] at hej
      exact ⟨orig j, ((hΓ₀_props _).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mp hj, hej⟩
    · rintro ⟨k, hk, hek⟩
      have hkeep := hopen_cell_keep (BandSphere.top n) k hk
      obtain ⟨j, hj⟩ := horig_surj k hkeep.1 hkeep.2
      refine ⟨j, ?_, by rw [(hcell_ve j).2]; simpa [hj] using hek⟩
      rw [href_fA j]
      exact ((hΓ₀_props _).2.1 _ _ (horig_in j).1 hfOpen_on_out_other).mpr (hj.symm ▸ hk)
  · dsimp only [BandSphere.topList]; rw [hΓ_eq' (BandSphere.top n)]
    refine List.ext_getElem ((List.length_map _).trans ((List.length_pmap).trans (List.length_map _).symm)) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_pmap, NodeMap.splitSide]
    rw [hso]
  · rintro v ⟨z, hsf, hlz⟩
    have hz_in : onChosenSide M.toMap Γ_other fOut z :=
      (Map.sameFace_iff_eqvGen.mp hsf.symm).mono fun _ _ hf => Or.inl hf
    let z₀ := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z (Or.inl hz_in)
    have hlz₀ : (M.splitSide hM hχ Γ_other hΓother_cyc fOut).lab z₀ = some v := by
      change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut _) = some v; rwa [hso]
    have hsfs : (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFaceSide (Γ' (BandSphere.top n)) z₀
        (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOut (Or.inl (Relation.EqvGen.refl _))) := by
      rw [hΓ_eq' (BandSphere.top n)]
      exact ((hΓ₀_props _).2.1 z fOut hz_in (Relation.EqvGen.refl _)).mpr
        ((Map.sameFace_iff_eqvGen.mp hsf.symm).mono fun _ _ hf => Or.inl hf)
    exact ⟨⟨z₀, hlz₀⟩, ⟨z₀, hlz₀, hsfs⟩⟩

/-- Any cell carrying an edge of `D i` has both `faceA` and `faceB` on the `fOut`-side of `Γ_other`. -/
private theorem cutOpening_D_cell_on_out {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (D : Fin (3 * n + 2) → Cycle) (Γ : Fin (3 * n + 2) → List (Fin M.F))
    (hD_cov : ∀ i, ∀ e ∈ (D i).edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hΓ_match : ∀ i, PieceChordMatch G M surfCells surfRefs (D i) (Γ i))
    (Γ_other : List (Fin M.F))
    (hΓ_on_out_other : ∀ i, ∀ c ∈ Γ i,
      onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c))
    (i : Fin (3 * n + 2)) (e : ℕ) (he : e ∈ (D i).edges)
    (k : Fin surfCells.length) (hk : e ∈ surfCells[k].edges) :
    onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
    onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB := by
  obtain ⟨P, hP, heP, _, hPE, hPf, hPl, hPch⟩ := hΓ_match i e he
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp heP
  obtain ⟨p, q, hpq, hq, hep, _, _, hp_n, hq_n, hmid, hep_k, hp_p, hq_p, hpq_ne⟩ :=
    path_edge_bracket_nodes hcell_edges hcell_np hcell_sh P hP
      (fun e' he' => hD_cov i e' (hPE e' he')) hPf hPl r hr k hk
  obtain ⟨c, hcΓ, hse⟩ := hPch p q hpq hq hep hp_n hq_n hmid k hep_k
  have hc_out := hΓ_on_out_other i c hcΓ
  have hch_out : onChosenSide M.toMap Γ_other fOut ((surfRefs k).chord (P.verts[p]'(by wr_omega)) (P.verts[q]'hq)) ∧
      onChosenSide M.toMap Γ_other fOut (M.t2 ((surfRefs k).chord (P.verts[p]'(by wr_omega)) (P.verts[q]'hq))) := by
    have ht0_s : ∀ w : Fin M.F, onChosenSide M.toMap Γ_other fOut w → onChosenSide M.toMap Γ_other fOut (M.t0 w) :=
      fun w hw => (Map.onChosenSide_of_sameFace (M.toMap.sameFace_t0 w)).mp hw
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
    · exact ⟨h ▸ hc_out.1, h ▸ hc_out.2⟩
    · exact ⟨h ▸ ht0_s _ hc_out.1, by rw [h, ← hM.1.t0_t2]; exact ht0_s _ hc_out.2⟩
    · exact ⟨h ▸ hc_out.2, by rw [h, hM.1.t2_t2]; exact hc_out.1⟩
    · exact ⟨h ▸ ht0_s _ hc_out.2, by rw [h, ← hM.1.t0_t2, hM.1.t2_t2]; exact ht0_s _ hc_out.1⟩
  have hA_out : onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA :=
    (Map.onChosenSide_of_sameFace ((surfRefs k).chord_sameFace_faceA _ hp_p _ hq_p hpq_ne)).mp hch_out.1
  refine ⟨hA_out, ?_⟩
  by_cases h2 : surfCells[k].ports.length = 2
  · exact (Map.onChosenSide_of_sameFace ((surfRefs k).chord_t2_faceB_of_two h2 _ hp_p _ hq_p hpq_ne)).mp hch_out.2
  · rw [(surfRefs k).faceB_eq_of_ne_two h2]; exact hA_out

private theorem cutOpening_pieceChordMatch {G : Graph} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (fOut : Fin M.F) (Γ_other : List (Fin M.F)) (hΓother_cyc : M.IsCycle Γ_other)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (cells₀ : List Cell) (refs₀ : ∀ j : Fin cells₀.length, CellRefinement (M.splitSide hM hχ Γ_other hΓother_cyc fOut) cells₀[j])
    (orig : Fin cells₀.length → Fin surfCells.length)
    (hget₀_edges : ∀ j : Fin cells₀.length, cells₀[j].edges = surfCells[orig j].edges)
    (href₀_ch : ∀ (j : Fin cells₀.length) {a b : ℕ}
      (_ha : a ∈ surfCells[orig j].ports) (_hb : b ∈ surfCells[orig j].ports) (_hab : a ≠ b),
      ∃ hch : onChosenSide M.toMap Γ_other fOut ((surfRefs (orig j)).chord a b),
        (refs₀ j).chord a b = M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs (orig j)).chord a b) (Or.inl hch))
    (D : Cycle) (Γ : List (Fin M.F)) (Γ₀ : List (Fin (M.splitSide hM hχ Γ_other hΓother_cyc fOut).F))
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hΓ_nodes : ∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v)
    (hΓ_match : PieceChordMatch G M surfCells surfRefs D Γ)
    (hΓ_on_out_other : ∀ c ∈ Γ,
      onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c))
    (hΓ₀_on : ∀ z : Fin (M.splitSide hM hχ Γ_other hΓother_cyc fOut).F,
      (M.splitSide hM hχ Γ_other hΓother_cyc fOut).OnCycle Γ₀ z ↔
        M.OnCycle Γ (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z)) :
    PieceChordMatch G (M.splitSide hM hχ Γ_other hΓother_cyc fOut) cells₀ refs₀ D Γ₀ := by
  let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
  have hM₀_node_iff : ∀ v, M₀.IsNode v ↔
      ∃ z : Fin M.F, (onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z) ∧ M.lab z = some v :=
    fun v => NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v
  have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
      M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z hz) = z :=
    fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
  intro e he
  obtain ⟨P, hP, heP, hPV, hPE, hPf, hPl, hPch⟩ := hΓ_match e he
  have hM_to_M0 : ∀ v ∈ D.verts, M.IsNode v → M₀.IsNode v := fun v hvD hnv => by
    obtain ⟨c0, hc0, hlc0⟩ := (hΓ_nodes v).mpr ⟨hvD, hnv⟩
    exact (hM₀_node_iff v).mpr ⟨c0, Or.inl (hΓ_on_out_other c0 hc0).1, hlc0⟩
  have hPf_mem : P.first ∈ P.verts := by
    have hp := List.length_pos_of_ne_nil hP.1
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
    exact List.getElem_mem hp
  have hPl_mem : P.last ∈ P.verts := by
    have hp := List.length_pos_of_ne_nil hP.1
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hp Nat.zero_lt_one)]
    exact List.getElem_mem _
  have hPf0 : M₀.IsNode P.first := hM_to_M0 P.first (hPV P.first hPf_mem) hPf
  have hPl0 : M₀.IsNode P.last := hM_to_M0 P.last (hPV P.last hPl_mem) hPl
  refine ⟨P, hP, heP, hPV, hPE, hPf0, hPl0, fun p q hpq hq hep hp_n hq_n hmid j he_j => ?_⟩
  have hp_nM : M.IsNode (P.verts[p]'(by wr_omega)) := let ⟨z, _, hlz⟩ := (hM₀_node_iff _).mp hp_n; ⟨z, hlz⟩
  have hq_nM : M.IsNode (P.verts[q]'hq) := let ⟨z, _, hlz⟩ := (hM₀_node_iff _).mp hq_n; ⟨z, hlz⟩
  have hmidM : ∀ t (_ht1 : p < t) (_ht2 : t < q), ¬ M.IsNode (P.verts[t]'(by wr_omega)) := fun t ht1 ht2 hn =>
    hmid t ht1 ht2 (hM_to_M0 _ (hPV _ (List.getElem_mem (by wr_omega))) hn)
  have heM : P.edges[p]'hep ∈ surfCells[orig j].edges := hget₀_edges j ▸ he_j
  have honM := hPch p q hpq hq hep hp_nM hq_nM hmidM (orig j) heM
  obtain ⟨p', q', _, hq', _, hp'le, hlt_q', hp'n, hq'n, hmid', _, hp'p, hq'p, hpq'_ne⟩ :=
    path_edge_bracket_nodes hcell_edges hcell_np hcell_sh P hP
      (fun e' he' => hD_cov e' (hPE e' he')) hPf hPl p hep (orig j) heM
  have hp'_eq : p' = p := by
    by_contra hne
    by_cases hlt : p' < p
    · exact hmid' p hlt hlt_q' hp_nM
    · wr_omega
  have hq'_eq : q' = q := by
    by_contra hne
    by_cases hlt : q' < q
    · exact hmidM q' (by wr_omega) hlt hq'n
    · exact hmid' q (by wr_omega) (by wr_omega) hq_nM
  have hpa : P.verts[p]'(by wr_omega) ∈ surfCells[orig j].ports := hp'_eq ▸ hp'p
  have hpb : P.verts[q]'hq ∈ surfCells[orig j].ports := hq'_eq ▸ hq'p
  have hne_pq : P.verts[p]'(by wr_omega) ≠ P.verts[q]'hq := by subst hp'_eq; subst hq'_eq; exact hpq'_ne
  obtain ⟨_, hch_eq⟩ := href₀_ch j hpa hpb hne_pq
  rw [hch_eq]; exact (hΓ₀_on _).mpr (by rw [hso]; exact honM)

private theorem cutOpening_cell_chords {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (fOut : Fin M.F) (Γ_other : List (Fin M.F)) (hΓother_cyc : M.IsCycle Γ_other)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_chords : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((surfRefs k₁).chord a b) ((surfRefs k₂).chord a' b'))
    (cells₀ : List Cell)
    (refs₀ : ∀ j : Fin cells₀.length, CellRefinement (M.splitSide hM hχ Γ_other hΓother_cyc fOut) cells₀[j])
    (orig : Fin cells₀.length → Fin surfCells.length)
    (horig_inj : Function.Injective orig)
    (hget₀_ports : ∀ j : Fin cells₀.length, cells₀[j].ports = surfCells[orig j].ports)
    (href₀_ch : ∀ (j : Fin cells₀.length) {a b : ℕ}
      (_ha : a ∈ surfCells[orig j].ports) (_hb : b ∈ surfCells[orig j].ports) (_hab : a ≠ b),
      ∃ hch : onChosenSide M.toMap Γ_other fOut ((surfRefs (orig j)).chord a b),
        (refs₀ j).chord a b = M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs (orig j)).chord a b) (Or.inl hch)) :
    ∀ j₁ j₂ : Fin cells₀.length, j₁ ≠ j₂ →
      ∀ a ∈ cells₀[j₁].ports, ∀ b ∈ cells₀[j₁].ports, a ≠ b →
      ∀ a' ∈ cells₀[j₂].ports, ∀ b' ∈ cells₀[j₂].ports, a' ≠ b' →
        ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameEdge ((refs₀ j₁).chord a b) ((refs₀ j₂).chord a' b') := by
  let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
  have hM₀ : M₀.IsValid := NodeMap.splitSide_isValid hM hχ hΓother_cyc
  have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
      M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z hz) = z :=
    fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
  intro j₁ j₂ hne a ha b hb hab a' ha' b' hb' hab' hse
  have ha1 : a ∈ surfCells[orig j₁].ports := hget₀_ports j₁ ▸ ha
  have hb1 : b ∈ surfCells[orig j₁].ports := hget₀_ports j₁ ▸ hb
  have ha2 : a' ∈ surfCells[orig j₂].ports := hget₀_ports j₂ ▸ ha'
  have hb2 : b' ∈ surfCells[orig j₂].ports := hget₀_ports j₂ ▸ hb'
  obtain ⟨_, hch1⟩ := href₀_ch j₁ ha1 hb1 hab
  obtain ⟨_, hch2⟩ := href₀_ch j₂ ha2 hb2 hab'
  rw [hch1, hch2] at hse
  have hseM : M.SameEdge ((surfRefs (orig j₁)).chord a b) ((surfRefs (orig j₂)).chord a' b') := by
    rcases (M₀.toMap.sameEdge_iff hM₀.1).mp hse with h | h | h | h
    · have h1 := congrArg (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut) h
      rw [hso, hso] at h1; exact h1 ▸ M.toMap.sameEdge_refl _
    · have h1 := congrArg (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut) h
      rw [show M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M₀.t0 _) =
        M.t0 (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut _) from Map.splitSide_t0_out .., hso, hso] at h1
      exact h1 ▸ M.toMap.sameEdge_t0 _
    · have h1 := congrArg (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut) h
      rw [show M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M₀.t2 _) =
        M.t2 (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut _) from Map.splitSide_t2_out .., hso, hso] at h1
      exact h1 ▸ M.toMap.sameEdge_t2 _
    · have h1 := congrArg (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut) h
      have ht0 : M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M₀.t0 (M₀.t2 (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs (orig j₁)).chord a b) (Or.inl ‹_›)))) =
          M.t0 (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M₀.t2 (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs (orig j₁)).chord a b) (Or.inl ‹_›)))) :=
        Map.splitSide_t0_out ..
      have ht2 : M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M₀.t2 (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs (orig j₁)).chord a b) (Or.inl ‹_›))) =
          M.t2 (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs (orig j₁)).chord a b) (Or.inl ‹_›))) :=
        Map.splitSide_t2_out ..
      rw [ht0, ht2, hso, hso] at h1
      exact h1 ▸ (M.toMap.sameEdge_t2 _).trans (M.toMap.sameEdge_t0 _)
  exact hcell_chords (orig j₁) (orig j₂) (fun h => hne (horig_inj h)) a ha1 b hb1 hab a' ha2 b' hb2 hab' hseM

private theorem cutOpening_lift_traces {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (fOpen fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_nd : ∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ ∀ v ∈ c.verts, v < G.n)
    (D : Fin (3 * n + 2) → Cycle) (Γ : Fin (3 * n + 2) → List (Fin M.F))
    (hΓ_cyc : ∀ i, M.IsCycle (Γ i))
    (hΓ_lab : ∀ i, ∀ c ∈ Γ i,
      (∃ v ∈ (D i).verts, M.lab c = some v) ∧ ∃ v ∈ (D i).verts, M.lab (M.t0 c) = some v)
    (hΓ_sep : ∀ i, ¬ M.SameFaceSide (Γ i) fOpen fOut)
    (D_other : Cycle) (Γ_other : List (Fin M.F))
    (hΓother_cyc : M.IsCycle Γ_other)
    (hΓother_lab : ∀ c ∈ Γ_other,
      (∃ v ∈ D_other.verts, M.lab c = some v) ∧ ∃ v ∈ D_other.verts, M.lab (M.t0 c) = some v)
    (hD_disj_other : ∀ i, Disjoint {v | v ∈ (D i).verts} {v | v ∈ D_other.verts})
    (hfOpen_on_out_other : onChosenSide M.toMap Γ_other fOut fOpen)
    (hΓ_on_out_other : ∀ i, ∀ c ∈ Γ i,
      onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c))
    (hΓother_on_out : ∀ i, ∀ c ∈ Γ_other,
      onChosenSide M.toMap (Γ i) fOut c ∧ onChosenSide M.toMap (Γ i) fOut (M.t2 c))
    (hmutual_open : ∀ i, ∀ z : Fin M.F, M.SameFaceSide (Γ i) z fOpen → onChosenSide M.toMap Γ_other fOut z) :
    let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
    let splitIn := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
    let splitOut := M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut
    let fOpen₀ : Fin M₀.F := splitIn fOpen (Or.inl hfOpen_on_out_other)
    let Γ₀ : Fin (3 * n + 2) → List (Fin M₀.F) := fun i =>
      (Γ i).pmap (fun c hc => splitIn c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
    (∀ i, M₀.IsCycle (Γ₀ i) ∧
      (∀ z : Fin M₀.F, M₀.OnCycle (Γ₀ i) z ↔ M.OnCycle (Γ i) (splitOut z)) ∧
      (∀ a b : Fin M.F, (ha : onChosenSide M.toMap Γ_other fOut a) → (hb : onChosenSide M.toMap Γ_other fOut b) →
        (M₀.SameFaceSide (Γ₀ i) (splitIn a (Or.inl ha)) (splitIn b (Or.inl hb)) ↔ M.SameFaceSide (Γ i) a b)) ∧
      (∀ z : Fin M₀.F, M₀.SameFaceSide (Γ₀ i) z fOpen₀ → onChosenSide M.toMap Γ_other fOut (splitOut z))) ∧
    (∀ (i : Fin (3 * n + 2)) (k : Fin surfCells.length),
      onChosenSide M.toMap (Γ i) fOpen (surfRefs k).faceA →
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB) := by
  let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
  let splitIn := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
  let splitOut := M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut
  have hout_in : onChosenSide M.toMap Γ_other fOut fOut := Relation.EqvGen.refl _
  let fOpen₀ : Fin M₀.F := splitIn fOpen (Or.inl hfOpen_on_out_other)
  let fOut₀ : Fin M₀.F := splitIn fOut (Or.inl hout_in)
  let Γ₀ : Fin (3 * n + 2) → List (Fin M₀.F) := fun i =>
    (Γ i).pmap (fun c hc => splitIn c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
  refine ⟨fun i => ?_, fun i k hA_op => ?_⟩
  · have hp := NodeMap.splitSide_liftCycle_props hM hχ hΓother_cyc (hΓ_cyc i) (hΓ_on_out_other i)
    refine ⟨hp.1, hp.2.2.1, fun a b ha hb => hp.2.2.2.1 a b ha hb, fun z hzf => ?_⟩
    by_contra hnot
    have hsf_bdry : M₀.SameFace (M.toMap.splitBdryFlag hM.1 hχ Γ_other hΓother_cyc fOut) z :=
      (Map.splitSide_bdryFace_iff hM.1 hχ hΓother_cyc z).mpr hnot
    obtain ⟨c0, hc0_or, hc0_in, hmirror⟩ := Map.splitSide_bdry_mirror_flag hM.1 hχ hΓother_cyc fOut
    have hbdry_out : M₀.SameFaceSide (Γ₀ i) (M.toMap.splitBdryFlag hM.1 hχ Γ_other hΓother_cyc fOut) fOut₀ := by
      have hc0_out : onChosenSide M.toMap (Γ i) fOut c0 := by
        have h0 := hΓother_on_out i (Γ_other[0]'hΓother_cyc.1) (List.getElem_mem hΓother_cyc.1)
        rcases hc0_or with rfl | rfl; exact h0.1; exact h0.2
      exact Relation.EqvGen.trans _ _ _ (hp.2.2.2.2 c0 hc0_in hmirror)
        ((hp.2.2.2.1 c0 fOut hc0_in hout_in).mpr hc0_out)
    have hz_out : M₀.SameFaceSide (Γ₀ i) z fOut₀ :=
      Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_bdry.symm).mono fun _ _ hf => Or.inl hf) hbdry_out
    exact hΓ_sep i ((hp.2.2.2.1 fOpen fOut hfOpen_on_out_other hout_in).mp
      (Relation.EqvGen.trans _ z _ hzf.symm hz_out))
  · have hA_out : onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA := hmutual_open i _ hA_op
    refine ⟨hA_out, ?_⟩
    by_cases h2 : surfCells[k].ports.length = 2
    · by_contra hnotB
      have hports_other := twoPort_split_ports_on_cycle hM hΓother_cyc
        (hcell_nd _ (list_getElem_fin_mem surfCells k)).1 h2 (surfRefs k) hA_out hnotB
      have hne : surfCells[k].ports ≠ [] := by intro h; rw [h] at h2; simp at h2
      obtain ⟨p, tl, hpt⟩ := List.exists_cons_of_ne_nil hne
      have hp_mem : p ∈ surfCells[k].ports := hpt ▸ List.mem_cons_self
      obtain ⟨w, hwΓ, hlw⟩ := hports_other p hp_mem
      obtain ⟨v_oth, hv_oth, hlw'⟩ := (hΓother_lab w hwΓ).1
      have hp_oth : p ∈ D_other.verts := Option.some.inj (hlw.symm.trans hlw') ▸ hv_oth
      obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA p hp_mem
      have hza_op : onChosenSide M.toMap (Γ i) fOpen za := (Map.onChosenSide_of_sameFace hsfA).mpr hA_op
      have hmiss_p : ∀ c ∈ Γ i, M.lab c ≠ some p := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := (hΓ_lab i c hc).1
        exact Set.disjoint_left.mp (hD_disj_other i) (Option.some.inj (hlc.symm.trans hlu) ▸ hu) hp_oth
      have hw_op : M.SameFaceSide (Γ i) w fOpen :=
        Relation.EqvGen.trans _ za _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ_cyc i) hmiss_p hlw (hM.2.2 w za p hlw hlza)) hza_op
      exact hΓ_sep i (Relation.EqvGen.trans _ w _ hw_op.symm (hΓother_on_out i w hwΓ).1)
    · rw [(surfRefs k).faceB_eq_of_ne_two h2]; exact hA_out

private noncomputable def cutOpening_mkSphere {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (fOpen fOut : Fin M.F)
    (hnodes_lt : ∀ v, M.IsNode v → v < G.n)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3)
    (hcell_nd : ∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ ∀ v ∈ c.verts, v < G.n)
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (ports : List ℕ) (hports_nd : ports.Nodup) (hports_app : M.AppearsAround fOpen ports)
    (D : Fin (3 * n + 2) → Cycle) (Γ : Fin (3 * n + 2) → List (Fin M.F))
    (hD_cyc : ∀ i, (D i).IsCycleIn G)
    (hD_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hports_off : ∀ v ∈ ports, v ∉ (D ⟨0, by wr_omega⟩).verts)
    (hΓ_len : ∀ i, 4 ≤ (Γ i).length)
    (hΓ_lab : ∀ i, ∀ c ∈ Γ i,
      (∃ v ∈ (D i).verts, M.lab c = some v) ∧ ∃ v ∈ (D i).verts, M.lab (M.t0 c) = some v)
    (hΓ_nodes : ∀ i v, (∃ c ∈ Γ i, M.lab c = some v) ↔ v ∈ (D i).verts ∧ M.IsNode v)
    (hΓ_sep : ∀ i, ¬ M.SameFaceSide (Γ i) fOpen fOut)
    (hΓ_nested : ∀ i j, i < j → ∀ z, M.SameFaceSide (Γ i) z fOpen → M.SameFaceSide (Γ j) z fOpen)
    (Γ_other : List (Fin M.F)) (hΓother_cyc : M.IsCycle Γ_other)
    (hfOpen_on_out_other : onChosenSide M.toMap Γ_other fOut fOpen)
    (hΓ_on_out_other : ∀ i, ∀ c ∈ Γ i,
      onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c))
    (cells₀ : List Cell)
    (refs₀ : ∀ j : Fin cells₀.length, CellRefinement (M.splitSide hM hχ Γ_other hΓother_cyc fOut) cells₀[j])
    (orig : Fin cells₀.length → Fin surfCells.length)
    (horig_in : ∀ j : Fin cells₀.length,
      onChosenSide M.toMap Γ_other fOut (surfRefs (orig j)).faceA ∧
      onChosenSide M.toMap Γ_other fOut (surfRefs (orig j)).faceB)
    (horig_inj : Function.Injective orig)
    (hget₀_ports : ∀ j : Fin cells₀.length, cells₀[j].ports = surfCells[orig j].ports)
    (hget₀_verts : ∀ j : Fin cells₀.length, cells₀[j].verts = surfCells[orig j].verts)
    (hget₀_edges : ∀ j : Fin cells₀.length, cells₀[j].edges = surfCells[orig j].edges)
    (hD_cell_keep : ∀ (i : Fin (3 * n + 2)) (e : ℕ), e ∈ (D i).edges → ∃ j : Fin cells₀.length, e ∈ cells₀[j].edges)
    (hcell_faces₀ : ∀ j₁ j₂ : Fin cells₀.length, j₁ ≠ j₂ →
      ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFace (refs₀ j₁).faceA (refs₀ j₂).faceA ∧
      ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFace (refs₀ j₁).faceA (refs₀ j₂).faceB ∧
      ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFace (refs₀ j₁).faceB (refs₀ j₂).faceA ∧
      ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFace (refs₀ j₁).faceB (refs₀ j₂).faceB)
    (hcell_open₀ : ∀ j : Fin cells₀.length,
      ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFace (refs₀ j).faceA
          (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOpen (Or.inl hfOpen_on_out_other)) ∧
      ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameFace (refs₀ j).faceB
          (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOpen (Or.inl hfOpen_on_out_other)))
    (hcell_chords₀ : ∀ j₁ j₂ : Fin cells₀.length, j₁ ≠ j₂ →
      ∀ a ∈ cells₀[j₁].ports, ∀ b ∈ cells₀[j₁].ports, a ≠ b →
      ∀ a' ∈ cells₀[j₂].ports, ∀ b' ∈ cells₀[j₂].ports, a' ≠ b' →
        ¬ (M.splitSide hM hχ Γ_other hΓother_cyc fOut).SameEdge ((refs₀ j₁).chord a b) ((refs₀ j₂).chord a' b'))
    (hΓ₀_props : ∀ i,
      let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
      let splitIn := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
      let splitOut := M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut
      let Γ₀i := (Γ i).pmap (fun c hc => splitIn c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
      M₀.IsCycle Γ₀i ∧
      (∀ z : Fin M₀.F, M₀.OnCycle Γ₀i z ↔ M.OnCycle (Γ i) (splitOut z)) ∧
      (∀ a b : Fin M.F, (ha : onChosenSide M.toMap Γ_other fOut a) → (hb : onChosenSide M.toMap Γ_other fOut b) →
        (M₀.SameFaceSide Γ₀i (splitIn a (Or.inl ha)) (splitIn b (Or.inl hb)) ↔ M.SameFaceSide (Γ i) a b)) ∧
      (∀ z : Fin M₀.F, M₀.SameFaceSide Γ₀i z (splitIn fOpen (Or.inl hfOpen_on_out_other)) →
        onChosenSide M.toMap Γ_other fOut (splitOut z)))
    (hΓ_match₀ : ∀ i, PieceChordMatch G (M.splitSide hM hχ Γ_other hΓother_cyc fOut) cells₀ refs₀ (D i)
      ((Γ i).pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h))) :
    BandSphere G n where
  M := M.splitSide hM hχ Γ_other hΓother_cyc fOut
  valid := NodeMap.splitSide_isValid hM hχ hΓother_cyc
  sphere := NodeMap.splitSide_eulerChar_eq_two hM hχ hΓother_cyc
  fOpen := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOpen (Or.inl hfOpen_on_out_other)
  fOut := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOut (Or.inl (Relation.EqvGen.refl _))
  nodes_lt := fun v hv => hnodes_lt v (let ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v).mp hv; ⟨z, hlz⟩)
  cells := cells₀
  refs := refs₀
  cell_ord := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [list_getElem_fin_eq cells₀ j hj, hget₀_ports ⟨j, hj⟩]
    exact hcell_ord _ (list_getElem_fin_mem surfCells (orig ⟨j, hj⟩))
  cell_nd := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [list_getElem_fin_eq cells₀ j hj, hget₀_ports ⟨j, hj⟩, hget₀_verts ⟨j, hj⟩]
    exact hcell_nd _ (list_getElem_fin_mem surfCells (orig ⟨j, hj⟩))
  cell_faces := hcell_faces₀
  cell_open := hcell_open₀
  cell_chords := hcell_chords₀
  cell_edges := fun c hc e he => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [list_getElem_fin_eq cells₀ j hj] at he ⊢
    rw [hget₀_edges ⟨j, hj⟩] at he; rw [hget₀_verts ⟨j, hj⟩]
    exact hcell_edges _ (list_getElem_fin_mem surfCells (orig ⟨j, hj⟩)) e he
  cell_edisj := fun j₁ j₂ hne e h1 h2 => by
    rw [hget₀_edges j₁] at h1; rw [hget₀_edges j₂] at h2
    exact hcell_edisj (orig j₁) (orig j₂) (fun h => hne (horig_inj h)) e h1 h2
  cell_np := fun c hc v hv hnv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rw [list_getElem_fin_eq cells₀ j hj] at hv ⊢
    rw [hget₀_verts ⟨j, hj⟩] at hv; rw [hget₀_ports ⟨j, hj⟩]
    obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v).mp hnv
    exact hcell_np _ (list_getElem_fin_mem surfCells (orig ⟨j, hj⟩)) v hv ⟨z, hlz⟩
  cell_sh := fun j₁ j₂ hne v hv1 hv2 => by
    rw [hget₀_verts j₁] at hv1; rw [hget₀_verts j₂] at hv2
    have hnv : M.IsNode v := hcell_sh (orig j₁) (orig j₂) (fun h => hne (horig_inj h)) v hv1 hv2
    have hport : v ∈ surfCells[orig j₁].ports := hcell_np _ (list_getElem_fin_mem surfCells (orig j₁)) v hv1 hnv
    obtain ⟨za, hsfA, hlza⟩ := (surfRefs (orig j₁)).port_in_faceA v hport
    exact (NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v).mpr
      ⟨za, Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr (horig_in j₁).1), hlza⟩
  ports := ports
  ports_nodup := hports_nd
  ports_app := NodeMap.splitSide_appearsAround_inSide hM hχ hΓother_cyc hfOpen_on_out_other hports_app
  D := D
  Γ := fun i => (Γ i).pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
  D_cyc := hD_cyc
  D_disj := hD_disj
  D_cov := hD_cell_keep
  ports_off := hports_off
  Γ_cyc := fun i => (hΓ₀_props i).1
  Γ_len := fun i => by
    have hl : ((Γ i).pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)).length = (Γ i).length := List.length_pmap
    exact hl.symm ▸ hΓ_len i
  Γ_lab := fun i c hc => by
    have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
        M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z hz) = z :=
      fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
    rcases List.mem_pmap.mp hc with ⟨c0, hc0, rfl⟩
    have hlab1 : (M.splitSide hM hχ Γ_other hΓother_cyc fOut).lab (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 (Or.inl (hΓ_on_out_other i c0 hc0).1)) = M.lab c0 := by
      change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 _)) = M.lab c0; rw [hso]
    have hlab2 : (M.splitSide hM hχ Γ_other hΓother_cyc fOut).lab ((M.splitSide hM hχ Γ_other hΓother_cyc fOut).t0 (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 (Or.inl (hΓ_on_out_other i c0 hc0).1))) = M.lab (M.t0 c0) := by
      change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut ((M.splitSide hM hχ Γ_other hΓother_cyc fOut).t0 (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 _))) = M.lab (M.t0 c0)
      have ht0 : M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut ((M.splitSide hM hχ Γ_other hΓother_cyc fOut).t0 (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 (Or.inl (hΓ_on_out_other i c0 hc0).1))) =
          M.t0 (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 (Or.inl (hΓ_on_out_other i c0 hc0).1))) := Map.splitSide_t0_out ..
      rw [ht0, hso]
    rw [hlab1, hlab2]; exact hΓ_lab i c0 hc0
  Γ_nodes := fun i v => by
    have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
        M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut z hz) = z :=
      fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
    constructor
    · rintro ⟨c, hc, hlc⟩
      rcases List.mem_pmap.mp hc with ⟨c0, hc0, rfl⟩
      have hlc0 : M.lab c0 = some v := by
        change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 _)) = some v at hlc
        rwa [hso] at hlc
      exact ⟨((hΓ_nodes i v).mp ⟨c0, hc0, hlc0⟩).1, ⟨M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 (Or.inl (hΓ_on_out_other i c0 hc0).1), hlc⟩⟩
    · rintro ⟨hvD, hnv⟩
      obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v).mp hnv
      obtain ⟨c0, hc0, hlc0⟩ := (hΓ_nodes i v).mpr ⟨hvD, ⟨z, hlz⟩⟩
      refine ⟨M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 (Or.inl (hΓ_on_out_other i c0 hc0).1), List.mem_pmap.mpr ⟨c0, hc0, rfl⟩, ?_⟩
      change M.lab (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c0 _)) = some v
      rwa [hso]
  Γ_match := hΓ_match₀
  Γ_sep := fun i h => hΓ_sep i (((hΓ₀_props i).2.2.1 fOpen fOut hfOpen_on_out_other (Relation.EqvGen.refl _)).mp h)
  Γ_nested := fun i j hij z hzi => by
    have hso : ∀ {w : Fin M.F} {hw : onChosenSide M.toMap Γ_other fOut w ∨ M.OnCycle Γ_other w},
        M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut w hw) = w :=
      fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
    have hz_in : onChosenSide M.toMap Γ_other fOut (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z) := (hΓ₀_props i).2.2.2 z hzi
    have hz_eq : z = M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut (M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut z) (Or.inl hz_in) :=
      Map.splitOut_injective hM.1 hχ hΓother_cyc hso.symm
    rw [hz_eq] at hzi ⊢
    exact ((hΓ₀_props j).2.2.1 _ _ hz_in hfOpen_on_out_other).mpr
      (hΓ_nested i j hij _ (((hΓ₀_props i).2.2.1 _ _ hz_in hfOpen_on_out_other).mp hzi))

private theorem cutPlanarOpeningSphere {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (fOpen fOut : Fin M.F)
    (hnodes_lt : ∀ v, M.IsNode v → v < G.n)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3)
    (hcell_nd : ∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ ∀ v ∈ c.verts, v < G.n)
    (hcell_faces : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ¬ M.SameFace (surfRefs k₁).faceA (surfRefs k₂).faceA ∧
      ¬ M.SameFace (surfRefs k₁).faceA (surfRefs k₂).faceB ∧
      ¬ M.SameFace (surfRefs k₁).faceB (surfRefs k₂).faceA ∧
      ¬ M.SameFace (surfRefs k₁).faceB (surfRefs k₂).faceB)
    (hcell_open : ∀ k : Fin surfCells.length,
      ¬ M.SameFace (surfRefs k).faceA fOpen ∧ ¬ M.SameFace (surfRefs k).faceB fOpen)
    (hcell_chords : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((surfRefs k₁).chord a b) ((surfRefs k₂).chord a' b'))
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (ports : List ℕ) (hports_nd : ports.Nodup) (hports_app : M.AppearsAround fOpen ports)
    (D : Fin (3 * n + 2) → Cycle) (Γ : Fin (3 * n + 2) → List (Fin M.F))
    (hD_cyc : ∀ i, (D i).IsCycleIn G)
    (hD_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hD_cov : ∀ i, ∀ e ∈ (D i).edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hports_off : ∀ v ∈ ports, v ∉ (D ⟨0, by wr_omega⟩).verts)
    (hΓ_cyc : ∀ i, M.IsCycle (Γ i)) (hΓ_len : ∀ i, 4 ≤ (Γ i).length)
    (hΓ_lab : ∀ i, ∀ c ∈ Γ i,
      (∃ v ∈ (D i).verts, M.lab c = some v) ∧ ∃ v ∈ (D i).verts, M.lab (M.t0 c) = some v)
    (hΓ_nodes : ∀ i v, (∃ c ∈ Γ i, M.lab c = some v) ↔ v ∈ (D i).verts ∧ M.IsNode v)
    (hΓ_match : ∀ i, PieceChordMatch G M surfCells surfRefs (D i) (Γ i))
    (hΓ_sep : ∀ i, ¬ M.SameFaceSide (Γ i) fOpen fOut)
    (hΓ_nested : ∀ i j, i < j → ∀ z, M.SameFaceSide (Γ i) z fOpen → M.SameFaceSide (Γ j) z fOpen)
    (D_other : Cycle) (Γ_other : List (Fin M.F))
    (hΓother_cyc : M.IsCycle Γ_other)
    (hΓother_lab : ∀ c ∈ Γ_other,
      (∃ v ∈ D_other.verts, M.lab c = some v) ∧ ∃ v ∈ D_other.verts, M.lab (M.t0 c) = some v)
    (hD_disj_other : ∀ i, Disjoint {v | v ∈ (D i).verts} {v | v ∈ D_other.verts})
    (hfOpen_on_out_other : onChosenSide M.toMap Γ_other fOut fOpen)
    (hΓ_on_out_other : ∀ i, ∀ c ∈ Γ i,
      onChosenSide M.toMap Γ_other fOut c ∧ onChosenSide M.toMap Γ_other fOut (M.t2 c))
    (hΓother_on_out : ∀ i, ∀ c ∈ Γ_other,
      onChosenSide M.toMap (Γ i) fOut c ∧ onChosenSide M.toMap (Γ i) fOut (M.t2 c))
    (hmutual_open : ∀ i, ∀ z : Fin M.F, M.SameFaceSide (Γ i) z fOpen → onChosenSide M.toMap Γ_other fOut z) :
    ∃ cs : CutOpeningSphere G n M fOpen fOut surfCells surfRefs D Γ Γ_other,
      cs.sph.ports = ports := by
  classical
  let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
  have hM₀ : M₀.IsValid := NodeMap.splitSide_isValid hM hχ hΓother_cyc
  have hχ₀ : M₀.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two hM hχ hΓother_cyc
  let splitIn := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
  let splitOut := M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut
  have hout_in : onChosenSide M.toMap Γ_other fOut fOut := Relation.EqvGen.refl _
  let fOpen₀ : Fin M₀.F := splitIn fOpen (Or.inl hfOpen_on_out_other)
  let fOut₀ : Fin M₀.F := splitIn fOut (Or.inl hout_in)
  -- Filter to cells with both `faceA` and `faceB` on `onChosenSide Γ_other fOut`:
  let keep : List (Fin surfCells.length) :=
    (List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
        onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB)
  have hkeep_nd : keep.Nodup := (List.nodup_finRange _).filter _
  have hkeep_mem : ∀ k : Fin surfCells.length, k ∈ keep ↔
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB := fun k => by simp [keep]
  let cells₀ : List Cell :=
    keep.pmap (fun k hk =>
      let fk := splitIn (surfRefs k).faceA (Or.inl ((hkeep_mem k).mp hk).1)
      ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges, fk.1⟩) (fun _ h => h)
  have hlen₀ : cells₀.length = keep.length := List.length_pmap
  let orig (j : Fin cells₀.length) : Fin surfCells.length := keep[j.1]'(hlen₀ ▸ j.2)
  have horig_in : ∀ j : Fin cells₀.length,
      onChosenSide M.toMap Γ_other fOut (surfRefs (orig j)).faceA ∧
      onChosenSide M.toMap Γ_other fOut (surfRefs (orig j)).faceB :=
    fun j => (hkeep_mem _).mp (List.getElem_mem (hlen₀ ▸ j.2))
  have horig_inj : Function.Injective orig := fun j₁ j₂ h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hkeep_nd).mp h)
  have horig_surj : ∀ k : Fin surfCells.length,
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA →
      onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB →
      ∃ j : Fin cells₀.length, orig j = k := by
    intro k hA hB
    obtain ⟨j, hj, hkeq⟩ := List.mem_iff_getElem.mp ((hkeep_mem k).mpr ⟨hA, hB⟩)
    exact ⟨⟨j, hlen₀.symm ▸ hj⟩, hkeq⟩
  have hget₀ : ∀ j : Fin cells₀.length,
      cells₀[j] = ⟨surfCells[orig j].ports, surfCells[orig j].verts, surfCells[orig j].edges,
        (splitIn (surfRefs (orig j)).faceA (Or.inl (horig_in j).1)).1⟩ := fun j => List.getElem_pmap ..
  have hget₀_ports : ∀ j : Fin cells₀.length, cells₀[j].ports = surfCells[orig j].ports := fun j => by
    rw [hget₀ j]
  have hget₀_verts : ∀ j : Fin cells₀.length, cells₀[j].verts = surfCells[orig j].verts := fun j => by
    rw [hget₀ j]
  have hget₀_edges : ∀ j : Fin cells₀.length, cells₀[j].edges = surfCells[orig j].edges := fun j => by
    rw [hget₀ j]
  let refs₀ : ∀ j : Fin cells₀.length, CellRefinement M₀ cells₀[j] := fun j =>
    let r := (surfRefs (orig j)).splitSide hM hχ hΓother_cyc (horig_in j).1 (horig_in j).2
    let r' : CellRefinement M₀ ⟨surfCells[orig j].ports, surfCells[orig j].verts, surfCells[orig j].edges,
        (splitIn (surfRefs (orig j)).faceA (Or.inl (horig_in j).1)).1⟩ := {
      faceA := r.faceA, faceB := r.faceB, chord := r.chord
      faceB_eq_of_ne_two := r.faceB_eq_of_ne_two
      faceA_ne_faceB_of_two := r.faceA_ne_faceB_of_two
      port_in_faceA := r.port_in_faceA, port_in_faceB := r.port_in_faceB
      chord_lab := r.chord_lab, chord_t0 := r.chord_t0
      chord_sameFace_faceA := r.chord_sameFace_faceA
      chord_t2_faceB_of_two := r.chord_t2_faceB_of_two
      chord_sameEdge_iff := r.chord_sameEdge_iff
      tri_boundary := r.tri_boundary, tri_t2_ne := r.tri_t2_ne
    }
    r'.cast (hget₀ j).symm
  have href₀_fA : ∀ j : Fin cells₀.length,
      (refs₀ j).faceA = splitIn (surfRefs (orig j)).faceA (Or.inl (horig_in j).1) := fun j => by
    dsimp only [refs₀]; rw [CellRefinement.cast_faceA]; exact CellRefinement.splitSide_faceA ..
  have href₀_fB : ∀ j : Fin cells₀.length,
      (refs₀ j).faceB = splitIn (surfRefs (orig j)).faceB (Or.inl (horig_in j).2) := fun j => by
    dsimp only [refs₀]; rw [CellRefinement.cast_faceB]; exact CellRefinement.splitSide_faceB ..
  have href₀_ch : ∀ (j : Fin cells₀.length) {a b : ℕ}
      (ha : a ∈ surfCells[orig j].ports) (hb : b ∈ surfCells[orig j].ports) (hab : a ≠ b),
      ∃ hch : onChosenSide M.toMap Γ_other fOut ((surfRefs (orig j)).chord a b),
        (refs₀ j).chord a b = splitIn ((surfRefs (orig j)).chord a b) (Or.inl hch) := by
    intro j a b ha hb hab
    have hch : onChosenSide M.toMap Γ_other fOut ((surfRefs (orig j)).chord a b) :=
      (Map.onChosenSide_of_sameFace ((surfRefs (orig j)).chord_sameFace_faceA a ha b hb hab)).mpr (horig_in j).1
    refine ⟨hch, ?_⟩
    dsimp only [refs₀]
    rw [CellRefinement.cast_chord]
    exact CellRefinement.splitSide_chord hM hχ hΓother_cyc _ _ _ ha hb hab
  -- Lift traces `Γ i`:
  let Γ₀ : Fin (3 * n + 2) → List (Fin M₀.F) := fun i =>
    (Γ i).pmap (fun c hc => splitIn c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
  obtain ⟨hΓ₀_props, hopen_cell_keep⟩ := cutOpening_lift_traces hM hχ fOpen fOut surfCells surfRefs
    hcell_nd D Γ hΓ_cyc hΓ_lab hΓ_sep D_other Γ_other hΓother_cyc hΓother_lab hD_disj_other
    hfOpen_on_out_other hΓ_on_out_other hΓother_on_out hmutual_open
  -- Helper: any flag `z` of `M` on `onChosenSide (Γ i) fOpen` is on `onChosenSide Γ_other fOut`:
  have hM₀_node_iff : ∀ v, M₀.IsNode v ↔
      ∃ z : Fin M.F, (onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z) ∧ M.lab z = some v :=
    fun v => NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v
  -- Any cell carrying an edge of `D i` is kept:
  have hD_cell_keep : ∀ (i : Fin (3 * n + 2)) (e : ℕ), e ∈ (D i).edges →
      ∃ j : Fin cells₀.length, e ∈ cells₀[j].edges := by
    intro i e he
    obtain ⟨k, hk⟩ := hD_cov i e he
    have hk_in := cutOpening_D_cell_on_out hM fOut surfCells surfRefs hcell_edges hcell_np hcell_sh
      D Γ hD_cov hΓ_match Γ_other hΓ_on_out_other i e he k hk
    obtain ⟨j, hj⟩ := horig_surj k hk_in.1 hk_in.2
    refine ⟨j, ?_⟩; rw [hget₀_edges j]; simpa [hj] using hk
  -- Build `BandSphere`:
  have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
      splitOut (splitIn z hz) = z := fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
  have hsf_splitIn : ∀ {a b : Fin M.F} (ha : onChosenSide M.toMap Γ_other fOut a) (hb : onChosenSide M.toMap Γ_other fOut b),
      M₀.SameFace (splitIn a (Or.inl ha)) (splitIn b (Or.inl hb)) → M.SameFace a b := fun {a b} ha hb h => by
    have ha' : onChosenSide M.toMap Γ_other fOut (splitOut (splitIn a (Or.inl ha))) := by rw [hso]; exact ha
    have h1 := (Map.splitSide_sameFace_inSide hM.1 hχ hΓother_cyc ha').mp h
    change M.SameFace (splitOut (splitIn a (Or.inl ha))) (splitOut (splitIn b (Or.inl hb))) at h1
    rwa [hso, hso] at h1
  have hcell_faces₀ : ∀ j₁ j₂ : Fin cells₀.length, j₁ ≠ j₂ →
      ¬ M₀.SameFace (refs₀ j₁).faceA (refs₀ j₂).faceA ∧ ¬ M₀.SameFace (refs₀ j₁).faceA (refs₀ j₂).faceB ∧
      ¬ M₀.SameFace (refs₀ j₁).faceB (refs₀ j₂).faceA ∧ ¬ M₀.SameFace (refs₀ j₁).faceB (refs₀ j₂).faceB := fun j₁ j₂ hne => by
    have hfd := hcell_faces (orig j₁) (orig j₂) (fun h => hne (horig_inj h))
    rw [href₀_fA j₁, href₀_fB j₁, href₀_fA j₂, href₀_fB j₂]
    exact ⟨fun h => hfd.1 (hsf_splitIn (horig_in j₁).1 (horig_in j₂).1 h),
           fun h => hfd.2.1 (hsf_splitIn (horig_in j₁).1 (horig_in j₂).2 h),
           fun h => hfd.2.2.1 (hsf_splitIn (horig_in j₁).2 (horig_in j₂).1 h),
           fun h => hfd.2.2.2 (hsf_splitIn (horig_in j₁).2 (horig_in j₂).2 h)⟩
  have hcell_open₀ : ∀ j : Fin cells₀.length,
      ¬ M₀.SameFace (refs₀ j).faceA fOpen₀ ∧ ¬ M₀.SameFace (refs₀ j).faceB fOpen₀ := fun j => by
    have hop := hcell_open (orig j)
    rw [href₀_fA j, href₀_fB j]
    exact ⟨fun h => hop.1 (hsf_splitIn (horig_in j).1 hfOpen_on_out_other h),
           fun h => hop.2 (hsf_splitIn (horig_in j).2 hfOpen_on_out_other h)⟩
  have hcell_chords₀ := cutOpening_cell_chords hM hχ fOut Γ_other hΓother_cyc
    surfCells surfRefs hcell_chords cells₀ refs₀ orig horig_inj hget₀_ports href₀_ch
  have hΓ_match₀ : ∀ i, PieceChordMatch G M₀ cells₀ refs₀ (D i) (Γ₀ i) := fun i =>
    cutOpening_pieceChordMatch hM hχ fOut Γ_other hΓother_cyc surfCells surfRefs
      hcell_edges hcell_np hcell_sh cells₀ refs₀ orig hget₀_edges href₀_ch
      (D i) (Γ i) (Γ₀ i) (hD_cov i) (hΓ_nodes i) (hΓ_match i) (hΓ_on_out_other i) (hΓ₀_props i).2.1
  let sph : BandSphere G n := cutOpening_mkSphere hM hχ fOpen fOut hnodes_lt surfCells surfRefs
    hcell_ord hcell_nd hcell_edges hcell_edisj hcell_np hcell_sh ports hports_nd hports_app
    D Γ hD_cyc hD_disj hports_off hΓ_len hΓ_lab hΓ_nodes hΓ_sep hΓ_nested Γ_other hΓother_cyc
    hfOpen_on_out_other hΓ_on_out_other cells₀ refs₀ orig horig_in horig_inj
    hget₀_ports hget₀_verts hget₀_edges hD_cell_keep hcell_faces₀ hcell_open₀ hcell_chords₀
    hΓ₀_props hΓ_match₀
  -- Exact equivalences back to `M`:
  obtain ⟨hinsideV_eq, hinsideE_eq, hcoreV_eq, hcoreE_eq, htopList_eq, hsite_out⟩ :=
    cutOpening_inside_eqs hM hχ fOpen fOut surfCells surfRefs D Γ Γ_other hΓother_cyc
      hfOpen_on_out_other hΓ_on_out_other hmutual_open sph rfl rfl rfl rfl (fun _ => rfl)
      orig horig_in horig_surj hopen_cell_keep (fun j => ⟨hget₀_verts j, hget₀_edges j⟩)
      href₀_fA (fun i => ⟨(hΓ₀_props i).2.1, (hΓ₀_props i).2.2.1, (hΓ₀_props i).2.2.2⟩)
  exact ⟨{
    sph := sph, hD_eq := rfl, hports_eq := fun _ _ => trivial
    hnode_iff := hM₀_node_iff
    hcell_sub := fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨orig ⟨j, hj⟩, (horig_in ⟨j, hj⟩).1, (horig_in ⟨j, hj⟩).2,
        by rw [list_getElem_fin_eq sph.cells j hj]; exact hget₀_ports ⟨j, hj⟩,
        by rw [list_getElem_fin_eq sph.cells j hj]; exact hget₀_verts ⟨j, hj⟩,
        by rw [list_getElem_fin_eq sph.cells j hj]; exact hget₀_edges ⟨j, hj⟩⟩
    hcell_of := fun k hA hB => by
      obtain ⟨j, hj⟩ := horig_surj k hA hB
      exact ⟨j,
        (hget₀_edges j).trans (congrArg (fun idx => surfCells[idx].edges) hj),
        (hget₀_verts j).trans (congrArg (fun idx => surfCells[idx].verts) hj)⟩
    hinsideV_eq := hinsideV_eq, hinsideE_eq := hinsideE_eq
    hcoreV_eq := hcoreV_eq, hcoreE_eq := hcoreE_eq
    htopList_eq := htopList_eq, hsite_out := hsite_out
  }, rfl⟩

/-- Generic foreignness lemma: if `v` lies in the level-`3n` closed inside of `(D', Γ', fOpen')`
and `cs` is cut along `Γ' top` keeping `fOut`, then `v` is neither a node of `cs.sph.M` nor in
any cell of `cs.sph.cells`. -/
private theorem cutOpening_foreign_one {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2) (fOpen fOpen' fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (D D' : Fin (3 * n + 2) → Cycle) (Γ Γ' : Fin (3 * n + 2) → List (Fin M.F))
    (hD'_cyc : ∀ i, (D' i).IsCycleIn G)
    (hD'_cov : ∀ i, ∀ e ∈ (D' i).edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hD'_disj : ∀ i j, i ≠ j → Disjoint {v | v ∈ (D' i).verts} {v | v ∈ (D' j).verts})
    (hΓ'_cyc : ∀ i, M.IsCycle (Γ' i))
    (hΓ'_lab : ∀ i, ∀ c ∈ Γ' i,
      (∃ v ∈ (D' i).verts, M.lab c = some v) ∧ ∃ v ∈ (D' i).verts, M.lab (M.t0 c) = some v)
    (hΓ'_nodes : ∀ i v, (∃ c ∈ Γ' i, M.lab c = some v) ↔ v ∈ (D' i).verts ∧ M.IsNode v)
    (hΓ'_sep : ∀ i, ¬ M.SameFaceSide (Γ' i) fOpen' fOut)
    (hΓ'_nest : ∀ i j, i < j → ∀ z : Fin M.F, M.SameFaceSide (Γ' i) z fOpen' → M.SameFaceSide (Γ' j) z fOpen')
    (hΓ'_pieces : ∀ i, PieceChordMatch G M surfCells surfRefs (D' i) (Γ' i))
    (cs : CutOpeningSphere G n M fOpen fOut surfCells surfRefs D Γ (Γ' (BandSphere.top n)))
    (cs' : CutOpeningSphere G n M fOpen' fOut surfCells surfRefs D' Γ' (Γ (BandSphere.top n)))
    (v : ℕ) (hv : v ∈ cs'.sph.insideV ⟨3 * n, by wr_omega⟩) :
    ¬ cs.sph.M.IsNode v ∧ ∀ cl ∈ cs.sph.cells, v ∉ cl.verts := by
  let top : Fin (3 * n + 2) := BandSphere.top n
  let lvl3n : Fin (3 * n + 2) := ⟨3 * n, by wr_omega⟩
  have htop_val : top.1 = 3 * n + 1 := rfl
  have hlvl_lt : lvl3n < top := Fin.mk_lt_mk.mpr (by wr_omega)
  have hΓtop_out : ∀ c ∈ Γ' top, M.SameFaceSide (Γ' lvl3n) c fOut := fun c hc => by
    rcases two_sides_of_sep_sph hM.1 hχ (hΓ'_cyc lvl3n) (hΓ'_sep lvl3n) c with hf | ho
    · have hnot_on : ¬ M.OnCycle (Γ' lvl3n) c := fun ⟨d, hd, hse⟩ => by
        obtain ⟨v1, hv1, hl1⟩ := (hΓ'_lab top c hc).1
        obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := hΓ'_lab lvl3n d hd
        have hdisj := hD'_disj top lvl3n (ne_of_gt hlvl_lt)
        rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
        · exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
        · exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
        · exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ (hM.2.1 d).2.trans hlu1)) ▸ hu1)
        · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hlu2
          exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
      have ht2_f : M.SameFaceSide (Γ' lvl3n) (M.t2 c) fOpen' :=
        Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) hf
      have h1 := hΓ'_nest lvl3n top hlvl_lt c hf
      have h2 := hΓ'_nest lvl3n top hlvl_lt (M.t2 c) ht2_f
      exact ((M.toMap.cycle_two_sides hM.1 hχ (hΓ'_cyc top)).2.1 c hc
        (Relation.EqvGen.trans _ fOpen' _ h1 h2.symm)).elim
    · exact ho
  have hΓlvl_in : ∀ c ∈ Γ' lvl3n, M.SameFaceSide (Γ' top) c fOpen' := fun c hc => by
    have hnot_on : ¬ M.OnCycle (Γ' top) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v1, hv1, hl1⟩ := (hΓ'_lab lvl3n c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := hΓ'_lab top d hd
      have hdisj := hD'_disj lvl3n top (ne_of_lt hlvl_lt)
      rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
      · exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
      · exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ (hM.2.1 d).2.trans hlu1)) ▸ hu1)
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp hdisj hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
    rcases two_sides_of_sep_sph hM.1 hχ (hΓ'_cyc lvl3n) (hΓ'_sep lvl3n) c with hf | ho
    · exact hΓ'_nest lvl3n top hlvl_lt c hf
    · have ht2_f : M.SameFaceSide (Γ' lvl3n) (M.t2 c) fOpen' := by
        rcases two_sides_of_sep_sph hM.1 hχ (hΓ'_cyc lvl3n) (hΓ'_sep lvl3n) (M.t2 c) with h2 | h2
        · exact h2
        · exact ((M.toMap.cycle_two_sides hM.1 hχ (hΓ'_cyc lvl3n)).2.1 c hc
            (Relation.EqvGen.trans _ fOut _ ho h2.symm)).elim
      exact Relation.EqvGen.trans _ (M.t2 c) _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
        (hΓ'_nest lvl3n top hlvl_lt (M.t2 c) ht2_f)
  rw [cs'.hinsideV_eq lvl3n] at hv
  have hv_notDtop : ∀ c ∈ Γ' top, M.lab c ≠ some v := fun c hc hlc => by
    obtain ⟨u, hu, hlu⟩ := (hΓ'_lab top c hc).1
    have hv_eq : v = u := Option.some.inj (hlc.symm.trans hlu)
    rcases hv with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD
    · have hmiss : ∀ d ∈ Γ' lvl3n, M.lab d ≠ some v := fun d hd hld => by
        obtain ⟨w, hw, hlw⟩ := (hΓ'_lab lvl3n d hd).1
        exact Set.disjoint_left.mp (hD'_disj lvl3n top (ne_of_lt hlvl_lt)) (Option.some.inj (hld.symm.trans hlw) ▸ hw) (hv_eq ▸ hu)
      exact hΓ'_sep lvl3n (Relation.EqvGen.trans _ z _ hz.symm
        (Relation.EqvGen.trans _ c _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ'_cyc lvl3n) hmiss hlz (hM.2.2 z c v hlz hlc)) (hΓtop_out c hc)))
    · have hvp : v ∈ surfCells[k].ports := hcell_np _ (List.getElem_mem k.2) v hvk ⟨c, hlc⟩
      obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v hvp
      have hmiss : ∀ d ∈ Γ' lvl3n, M.lab d ≠ some v := fun d hd hld => by
        obtain ⟨w, hw, hlw⟩ := (hΓ'_lab lvl3n d hd).1
        exact Set.disjoint_left.mp (hD'_disj lvl3n top (ne_of_lt hlvl_lt)) (Option.some.inj (hld.symm.trans hlw) ▸ hw) (hv_eq ▸ hu)
      exact hΓ'_sep lvl3n (Relation.EqvGen.trans _ za _ ((Map.onChosenSide_of_sameFace hsfA).mpr hk).symm
        (Relation.EqvGen.trans _ c _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ'_cyc lvl3n) hmiss hlza (hM.2.2 za c v hlza hlc)) (hΓtop_out c hc)))
    · exact Set.disjoint_left.mp (hD'_disj lvl3n top (ne_of_lt hlvl_lt)) hvD (hv_eq ▸ hu)
  have hall_intop : ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (Γ' top) z fOpen' := fun z hlz => by
    rcases hv with ⟨z0, hz0, hlz0⟩ | ⟨k, hk, hvk⟩ | hvD
    · exact Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ'_cyc top) hv_notDtop hlz (hM.2.2 z z0 v hlz hlz0))
        (hΓ'_nest lvl3n top hlvl_lt z0 hz0)
    · have hvp : v ∈ surfCells[k].ports := hcell_np _ (List.getElem_mem k.2) v hvk ⟨z, hlz⟩
      obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v hvp
      exact Relation.EqvGen.trans _ za _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ'_cyc top) hv_notDtop hlz (hM.2.2 z za v hlz hlza))
        (hΓ'_nest lvl3n top hlvl_lt za ((Map.onChosenSide_of_sameFace hsfA).mpr hk))
    · obtain ⟨c, hc, hlc⟩ := (hΓ'_nodes lvl3n v).mpr ⟨hvD, ⟨z, hlz⟩⟩
      exact Relation.EqvGen.trans _ c _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ'_cyc top) hv_notDtop hlz (hM.2.2 z c v hlz hlc))
        (hΓlvl_in c hc)
  refine ⟨fun hn => ?_, fun cl hcl hvc => ?_⟩
  · obtain ⟨z, hz | hon, hlz⟩ := (cs.hnode_iff v).mp hn
    · exact hΓ'_sep top (Relation.EqvGen.trans _ z _ (hall_intop z hlz).symm hz)
    · obtain ⟨w, hw, hvw⟩ := exists_sameVertex_of_onCycle hM (hΓ'_cyc top) hon
      exact hv_notDtop w hw ((hM.lab_eq_of_sameVertex hvw).trans hlz)
  · obtain ⟨k, hkA, _, _, hveq, _⟩ := cs.hcell_sub cl hcl
    by_cases hnd : M.IsNode v
    · obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v (hcell_np _ (List.getElem_mem k.2) v (hveq ▸ hvc) hnd)
      exact hΓ'_sep top (Relation.EqvGen.trans _ za _ (hall_intop za hlza).symm ((Map.onChosenSide_of_sameFace hsfA).mpr hkA))
    · rcases hv with ⟨z, _, hlz⟩ | ⟨k', hk', hvk'⟩ | hvD
      · exact hnd ⟨z, hlz⟩
      · have heq : k = k' := by by_contra hne'; exact hnd (hcell_sh k k' hne' v (hveq ▸ hvc) hvk')
        subst heq
        exact hΓ'_sep top (Relation.EqvGen.trans _ _ _ (hΓ'_nest lvl3n top hlvl_lt _ hk').symm hkA)
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvD
        have he_lt : idx < (D' lvl3n).edges.length := (hD'_cyc lvl3n).2.1.symm ▸ hidx
        obtain ⟨k', hk'⟩ := hD'_cov lvl3n _ (List.getElem_mem he_lt)
        obtain ⟨he_m, hJD⟩ := (hD'_cyc lvl3n).2.2.2.2.2 ⟨idx, he_lt⟩
        obtain ⟨he_m', h1v, h2v⟩ := hcell_edges _ (List.getElem_mem k'.2) _ hk'
        rw [List.getD_eq_getElem _ _ hidx] at hJD
        have hvk' : (D' lvl3n).verts[idx]'hidx ∈ surfCells[k'].verts := by
          have : G.edge ⟨_, he_m'⟩ = G.edge ⟨_, he_m⟩ := rfl
          rw [this] at h1v h2v; rcases hJD with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1v; exact h2 ▸ h2v
        have heq : k = k' := by by_contra hne'; exact hnd (hcell_sh k k' hne' _ (hveq ▸ hvc) hvk')
        subst heq
        obtain ⟨P, hP, heP, hPV, hPE, hPf, hPl, _⟩ := hΓ'_pieces lvl3n _ (List.getElem_mem he_lt)
        obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp heP
        obtain ⟨p, _, _, _, _, _, _, hp_n, _, _, _, hp_p, _, _⟩ :=
          path_edge_bracket_nodes hcell_edges hcell_np hcell_sh P hP
            (fun e' he' => hD'_cov lvl3n e' (hPE e' he')) hPf hPl r hr k (hre.symm ▸ hk')
        have hp_D : P.verts[p]'(by wr_omega) ∈ (D' lvl3n).verts := hPV _ (List.getElem_mem (by wr_omega))
        obtain ⟨c, hc, hlc⟩ := (hΓ'_nodes lvl3n _).mpr ⟨hp_D, hp_n⟩
        obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA _ hp_p
        have hmiss_a : ∀ d ∈ Γ' top, M.lab d ≠ some (P.verts[p]'(by wr_omega)) := fun d hd hld => by
          obtain ⟨u, hu, hlu⟩ := (hΓ'_lab top d hd).1
          exact Set.disjoint_left.mp (hD'_disj lvl3n top (ne_of_lt hlvl_lt)) hp_D
            (Option.some.inj (hld.symm.trans hlu) ▸ hu)
        have hza_in : M.SameFaceSide (Γ' top) za fOpen' :=
          Relation.EqvGen.trans _ c _ (sameFaceSide_of_sameVertex_not_on_sph hM (hΓ'_cyc top) hmiss_a hlza (hM.2.2 za c _ hlza hlc))
            (hΓlvl_in c hc)
        exact hΓ'_sep top (Relation.EqvGen.trans _ za _ hza_in.symm ((Map.onChosenSide_of_sameFace hsfA).mpr hkA))

/-! ## 2. Building the two-hole sphere host rendition (without extra free monogon) -/

private structure PlanarHostBase {M : NodeMap} (outer : Fin M.F) (Ω : List ℕ)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (Γ₁ Γ₂ : List (Fin M.F)) where
  M₂ : NodeMap
  outer₂ : Fin M₂.F
  hole₁₂ : Fin M₂.F
  hole₂₂ : Fin M₂.F
  hM₂ : M₂.IsValid
  hχ₂ : M₂.eulerChar = 2
  hnode₂ : ∀ v, M₂.IsNode v ↔
    ∃ z : Fin M.F, (onChosenSide M.toMap Γ₁ outer z ∨ M.OnCycle Γ₁ z) ∧
      (onChosenSide M.toMap Γ₂ outer z ∨ M.OnCycle Γ₂ z) ∧ M.lab z = some v
  houter₂ : M₂.AppearsAround outer₂ Ω
  hhole₁₂ : M₂.AppearsAround hole₁₂ (Γ₁.map fun c => (M.lab c).getD 0)
  hhole₂₂ : M₂.AppearsAround hole₂₂ (Γ₂.map fun c => (M.lab c).getD 0).reverse
  hne_o1 : ¬ M₂.SameFace outer₂ hole₁₂
  hne_o2 : ¬ M₂.SameFace outer₂ hole₂₂
  hne_12 : ¬ M₂.SameFace hole₁₂ hole₂₂
  hholes_disj : ∀ z₁ z₂ : Fin M₂.F, M₂.SameFace hole₁₂ z₁ → M₂.SameFace hole₂₂ z₂ → ¬ M₂.SameVertex z₁ z₂
  outCells : List Cell
  origK : Fin outCells.length → Fin surfCells.length
  horigK_in : ∀ j : Fin outCells.length,
    onChosenSide M.toMap Γ₁ outer (surfRefs (origK j)).faceA ∧
    onChosenSide M.toMap Γ₂ outer (surfRefs (origK j)).faceA
  horigK_inj : Function.Injective origK
  horigK_surj : ∀ k : Fin surfCells.length,
    onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA →
    onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA → ∃ j : Fin outCells.length, origK j = k
  hout_ports : ∀ j : Fin outCells.length, outCells[j].ports = surfCells[origK j].ports
  hout_verts : ∀ j : Fin outCells.length, outCells[j].verts = surfCells[origK j].verts
  hout_edges : ∀ j : Fin outCells.length, outCells[j].edges = surfCells[origK j].edges
  hout_face_lt : ∀ j : Fin outCells.length, outCells[j].face < M₂.F
  hout_app : ∀ (j : Fin outCells.length) (hf : outCells[j].face < M₂.F),
    M₂.AppearsAround ⟨outCells[j].face, hf⟩ outCells[j].ports
  hout_ne_outer : ∀ (j : Fin outCells.length) (hf : outCells[j].face < M₂.F),
    ¬ M₂.SameFace ⟨outCells[j].face, hf⟩ outer₂
  hout_ne_h1 : ∀ (j : Fin outCells.length) (hf : outCells[j].face < M₂.F),
    ¬ M₂.SameFace ⟨outCells[j].face, hf⟩ hole₁₂
  hout_ne_h2 : ∀ (j : Fin outCells.length) (hf : outCells[j].face < M₂.F),
    ¬ M₂.SameFace ⟨outCells[j].face, hf⟩ hole₂₂
  hout_disj : ∀ (j₁ j₂ : Fin outCells.length), j₁ ≠ j₂ →
    ∀ (hf₁ : outCells[j₁].face < M₂.F) (hf₂ : outCells[j₂].face < M₂.F),
      ¬ M₂.SameFace ⟨outCells[j₁].face, hf₁⟩ ⟨outCells[j₂].face, hf₂⟩

private theorem buildPlanarHostBase {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (outer : Fin M.F) {Ω : List ℕ} (houter : M.AppearsAround outer Ω)
    (surfCells : List Cell)
    (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3)
    (hcells_nd : ∀ c ∈ surfCells, c.ports.Nodup)
    (hrefs_faces_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ¬ M.SameFace (surfRefs k₁).faceA (surfRefs k₂).faceA)
    (hrefs_ne_outer : ∀ k : Fin surfCells.length, ¬ M.SameFace (surfRefs k).faceA outer)
    (Γ₁ Γ₂ : List (Fin M.F))
    (hΓ1_cyc : M.IsCycle Γ₁) (hΓ2_cyc : M.IsCycle Γ₂)
    (hΓ1_lab : ∀ c ∈ Γ₁, ∃ v, M.lab c = some v) (hΓ2_lab : ∀ c ∈ Γ₂, ∃ v, M.lab c = some v)
    (hΓ1_disj_Γ2 : ∀ c₁ ∈ Γ₁, ∀ c₂ ∈ Γ₂, ¬ M.SameVertex c₁ c₂)
    (hΓ2_on_out1 : ∀ c ∈ Γ₂, onChosenSide M.toMap Γ₁ outer c ∧ onChosenSide M.toMap Γ₁ outer (M.t2 c))
    (hΓ1_on_out2 : ∀ c ∈ Γ₁, onChosenSide M.toMap Γ₂ outer c ∧ onChosenSide M.toMap Γ₂ outer (M.t2 c)) :
    Nonempty (PlanarHostBase outer Ω surfCells surfRefs Γ₁ Γ₂) := by
  classical
  let Ω₁ : List ℕ := Γ₁.map fun c => (M.lab c).getD 0
  let Ω₂_raw : List ℕ := Γ₂.map fun c => (M.lab c).getD 0
  let Ω₂ : List ℕ := Ω₂_raw.reverse
  obtain ⟨hΩ1_len, _, _, hΩ1_get, _⟩ := cycle_nodeList_props hM hΓ1_cyc hΓ1_lab
  obtain ⟨hΩ2_len, _, _, hΩ2_get, _⟩ := cycle_nodeList_props hM hΓ2_cyc hΓ2_lab
  let M₁ := M.splitSide hM hχ Γ₁ hΓ1_cyc outer
  have hM1 : M₁.IsValid := NodeMap.splitSide_isValid hM hχ hΓ1_cyc
  have hχ1 : M₁.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two hM hχ hΓ1_cyc
  have hout_in1 : onChosenSide M.toMap Γ₁ outer outer := Relation.EqvGen.refl _
  let outer₁ : Fin M₁.F := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer outer (Or.inl hout_in1)
  let hole₁₁ : Fin M₁.F := M.toMap.splitBdryFlag hM.1 hχ Γ₁ hΓ1_cyc outer
  have houter₁ : M₁.AppearsAround outer₁ Ω :=
    NodeMap.splitSide_appearsAround_inSide hM hχ hΓ1_cyc hout_in1 houter
  have hhole₁₁ : M₁.AppearsAround hole₁₁ Ω₁ :=
    NodeMap.splitSide_appearsAround_bdry hM hχ hΓ1_cyc Ω₁ hΩ1_len hΩ1_get
  let Γ₂' : List (Fin M₁.F) :=
    Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer c (Or.inl (hΓ2_on_out1 c hc).1)) (fun _ h => h)
  have hΓ2'_props := NodeMap.splitSide_liftCycle_props hM hχ hΓ1_cyc hΓ2_cyc hΓ2_on_out1
  have hΓ2'_cyc : M₁.IsCycle Γ₂' := hΓ2'_props.1
  have hΓ2'_len : Ω₂_raw.length = Γ₂'.length := hΩ2_len.trans List.length_pmap.symm
  have hΓ2'_get : ∀ i : Fin Γ₂'.length, M₁.lab Γ₂'[i] = some (Ω₂_raw[i.1]'(hΓ2'_len.symm ▸ i.2)) := by
    intro i
    have hi2 : i.1 < Γ₂.length := by have hlen : Γ₂'.length = Γ₂.length := List.length_pmap; exact hlen ▸ i.2
    have hget_pm : Γ₂'[i] = M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (Γ₂[i.1]'hi2)
        (Or.inl (hΓ2_on_out1 _ (List.getElem_mem hi2)).1) := List.getElem_pmap ..
    rw [hget_pm]
    change M.lab (M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer _) = _
    rw [Map.splitOut_splitIn]; exact hΩ2_get ⟨i.1, hi2⟩
  obtain ⟨c10, hc10_or, hc10_in1, h1bout⟩ := Map.splitSide_bdry_mirror_flag hM.1 hχ hΓ1_cyc outer
  have hc10_in2 : onChosenSide M.toMap Γ₂ outer c10 := by
    have h0 := hΓ1_on_out2 (Γ₁[0]'hΓ1_cyc.1) (List.getElem_mem hΓ1_cyc.1)
    rcases hc10_or with rfl | rfl; exact h0.1; exact h0.2
  have hhole11_in2 : onChosenSide M₁.toMap Γ₂' outer₁ hole₁₁ :=
    Relation.EqvGen.trans _ _ _ (hΓ2'_props.2.2.2.2 c10 hc10_in1 h1bout)
      ((hΓ2'_props.2.2.2.1 c10 outer hc10_in1 hout_in1).mpr hc10_in2)
  let M₂ := M₁.splitSide hM1 hχ1 Γ₂' hΓ2'_cyc outer₁
  have hM2 : M₂.IsValid := NodeMap.splitSide_isValid hM1 hχ1 hΓ2'_cyc
  have hχ2 : M₂.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two hM1 hχ1 hΓ2'_cyc
  have hout1_in2 : onChosenSide M₁.toMap Γ₂' outer₁ outer₁ := Relation.EqvGen.refl _
  let outer₂ : Fin M₂.F := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ outer₁ (Or.inl hout1_in2)
  let hole₁₂ : Fin M₂.F := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ hole₁₁ (Or.inl hhole11_in2)
  let hole₂₂ : Fin M₂.F := M₁.toMap.splitBdryFlag hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁
  have houter₂ : M₂.AppearsAround outer₂ Ω :=
    NodeMap.splitSide_appearsAround_inSide hM1 hχ1 hΓ2'_cyc hout1_in2 houter₁
  have hhole₁₂ : M₂.AppearsAround hole₁₂ Ω₁ :=
    NodeMap.splitSide_appearsAround_inSide hM1 hχ1 hΓ2'_cyc hhole11_in2 hhole₁₁
  have hhole₂₂ : M₂.AppearsAround hole₂₂ Ω₂ :=
    hM2.appearsAround_reverse_iff.mpr (NodeMap.splitSide_appearsAround_bdry hM1 hχ1 hΓ2'_cyc Ω₂_raw hΓ2'_len hΓ2'_get)
  have hon1_in2 : ∀ z : Fin M.F, M.OnCycle Γ₁ z → onChosenSide M.toMap Γ₂ outer z := by
    intro z ⟨c, hc, hse⟩
    have ht0_side : ∀ u : Fin M.F, onChosenSide M.toMap Γ₂ outer u → onChosenSide M.toMap Γ₂ outer (M.t0 u) :=
      fun u hu => (Map.onChosenSide_of_sameFace (M.toMap.sameFace_t0 u)).mp hu
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
    · exact h ▸ (hΓ1_on_out2 c hc).1
    · exact h ▸ ht0_side c (hΓ1_on_out2 c hc).1
    · exact h ▸ (hΓ1_on_out2 c hc).2
    · exact h ▸ ht0_side (M.t2 c) (hΓ1_on_out2 c hc).2
  have hM2_node_iff : ∀ v, M₂.IsNode v ↔
      ∃ z : Fin M.F, (onChosenSide M.toMap Γ₁ outer z ∨ M.OnCycle Γ₁ z) ∧
        (onChosenSide M.toMap Γ₂ outer z ∨ M.OnCycle Γ₂ z) ∧ M.lab z = some v := by
    intro v; constructor
    · rintro ⟨z₂, hlz₂⟩
      let z₁ := M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ z₂
      let z := M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer z₁
      have hz1_mem := Map.splitOut_mem hM1.1 hχ1 hΓ2'_cyc z₂
      have hz_mem := Map.splitOut_mem hM.1 hχ hΓ1_cyc z₁
      refine ⟨z, hz_mem, ?_, hlz₂⟩
      rcases hz1_mem with hs2 | hon2
      · by_cases h1 : onChosenSide M.toMap Γ₁ outer z
        · have hz1_eq : z₁ = M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer z (Or.inl h1) :=
            Map.splitOut_injective hM.1 hχ hΓ1_cyc (by rw [Map.splitOut_splitIn])
          exact Or.inl ((hΓ2'_props.2.2.2.1 z outer h1 hout_in1).mp (hz1_eq ▸ hs2))
        · exact Or.inl (hon1_in2 z (hz_mem.resolve_left h1))
      · exact Or.inr ((hΓ2'_props.2.2.1 z₁).mp hon2)
    · rintro ⟨z, hz1, hz2, hlz⟩
      let z₁ := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer z hz1
      have hz1_cond : onChosenSide M₁.toMap Γ₂' outer₁ z₁ ∨ M₁.OnCycle Γ₂' z₁ := by
        rcases hz2 with hs2 | hon2
        · by_cases h1 : onChosenSide M.toMap Γ₁ outer z
          · exact Or.inl ((hΓ2'_props.2.2.2.1 z outer h1 hout_in1).mpr hs2)
          · have hsf1 : M₁.SameFace hole₁₁ z₁ :=
              (Map.splitSide_bdryFace_iff hM.1 hχ hΓ1_cyc z₁).mpr (by rw [Map.splitOut_splitIn]; exact h1)
            exact Or.inl ((Map.onChosenSide_of_sameFace hsf1).mp hhole11_in2)
        · exact Or.inr ((hΓ2'_props.2.2.1 z₁).mpr (by rw [Map.splitOut_splitIn]; exact hon2))
      refine ⟨M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ z₁ hz1_cond, ?_⟩
      have h1 := Map.splitOut_splitIn hM1.1 hχ1 hΓ2'_cyc z₁ hz1_cond
      have h2 := Map.splitOut_splitIn hM.1 hχ hΓ1_cyc z hz1
      exact (congrArg M.lab ((congrArg (M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer) h1).trans h2)).trans hlz
  have hne_o1_2 : ¬ M₂.SameFace outer₂ hole₁₂ := fun h => by
    have h1 := (Map.splitSide_sameFace_inSide hM1.1 hχ1 hΓ2'_cyc (by rw [Map.splitOut_splitIn]; exact hout1_in2)).mp h
    rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at h1
    have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓ1_cyc outer₁).mp h1.symm
    rw [Map.splitOut_splitIn] at hnot; exact hnot hout_in1
  have hne_o2_2 : ¬ M₂.SameFace outer₂ hole₂₂ := fun h => by
    have hnot := (Map.splitSide_bdryFace_iff hM1.1 hχ1 hΓ2'_cyc outer₂).mp h.symm
    rw [Map.splitOut_splitIn] at hnot; exact hnot hout1_in2
  have hne_12_2 : ¬ M₂.SameFace hole₁₂ hole₂₂ := fun h => by
    have hnot := (Map.splitSide_bdryFace_iff hM1.1 hχ1 hΓ2'_cyc hole₁₂).mp h.symm
    rw [Map.splitOut_splitIn] at hnot; exact hnot hhole11_in2
  have hholes_disj_2 : ∀ z₁ z₂ : Fin M₂.F, M₂.SameFace hole₁₂ z₁ → M₂.SameFace hole₂₂ z₂ →
      ¬ M₂.SameVertex z₁ z₂ := by
    intro z₁ z₂ hsf1 hsf2 hsv
    have hsv1 := (Map.splitSide_sameVertex_iff hM1.1 hχ1 hΓ2'_cyc z₁ z₂).mp hsv
    have hsv0 := (Map.splitSide_sameVertex_iff hM.1 hχ hΓ1_cyc _ _).mp hsv1
    have hsf1_1 := (Map.splitSide_sameFace_inSide hM1.1 hχ1 hΓ2'_cyc (by rw [Map.splitOut_splitIn]; exact hhole11_in2)).mp hsf1
    rw [Map.splitOut_splitIn] at hsf1_1
    have hnot1 := (Map.splitSide_bdryFace_iff hM.1 hχ hΓ1_cyc _).mp hsf1_1
    have hon1 : M.OnCycle Γ₁ _ := (Map.splitOut_mem hM.1 hχ hΓ1_cyc _).resolve_left hnot1
    have hnot2 := (Map.splitSide_bdryFace_iff hM1.1 hχ1 hΓ2'_cyc z₂).mp hsf2
    have hon2' : M₁.OnCycle Γ₂' _ := (Map.splitOut_mem hM1.1 hχ1 hΓ2'_cyc z₂).resolve_left hnot2
    have hon2 : M.OnCycle Γ₂ _ := (hΓ2'_props.2.2.1 _).mp hon2'
    obtain ⟨w₁, hw₁, hvw₁⟩ := exists_sameVertex_of_onCycle hM hΓ1_cyc hon1
    obtain ⟨w₂, hw₂, hvw₂⟩ := exists_sameVertex_of_onCycle hM hΓ2_cyc hon2
    exact hΓ1_disj_Γ2 w₁ hw₁ w₂ hw₂ (hvw₁.trans (hsv0.trans hvw₂.symm))
  let faceM2 : ∀ k : Fin surfCells.length,
      onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA →
      onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA → Fin M₂.F := fun k h1 h2 =>
    let f1 := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs k).faceA (Or.inl h1)
    M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ f1
      (Or.inl ((hΓ2'_props.2.2.2.1 _ outer h1 hout_in1).mpr h2))
  have hfaceM2_out : ∀ {k h1 h2},
      M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ (faceM2 k h1 h2) =
        M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs k).faceA (Or.inl h1) := fun {_ _ _} =>
    Map.splitOut_splitIn hM1.1 hχ1 hΓ2'_cyc _ _
  let keepK : List (Fin surfCells.length) :=
    (List.finRange surfCells.length).filter fun k =>
      decide (onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA ∧ onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA)
  have hkeepK_nd : keepK.Nodup := (List.nodup_finRange _).filter _
  have hkeepK_mem : ∀ k : Fin surfCells.length, k ∈ keepK ↔
      onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA ∧ onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA :=
    fun k => by simp [keepK]
  let outCells : List Cell :=
    keepK.pmap (fun k hk =>
      let h12 := (hkeepK_mem k).mp hk
      ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges, (faceM2 k h12.1 h12.2).1⟩) (fun _ h => h)
  have hout_len : outCells.length = keepK.length := List.length_pmap
  let origK (j : Fin outCells.length) : Fin surfCells.length := keepK[j.1]'(hout_len ▸ j.2)
  have horigK_in : ∀ j : Fin outCells.length,
      onChosenSide M.toMap Γ₁ outer (surfRefs (origK j)).faceA ∧
      onChosenSide M.toMap Γ₂ outer (surfRefs (origK j)).faceA :=
    fun j => (hkeepK_mem _).mp (List.getElem_mem (hout_len ▸ j.2))
  have horigK_inj : Function.Injective origK := fun j₁ j₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hkeepK_nd).mp heq)
  have horigK_surj : ∀ k : Fin surfCells.length,
      onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA →
      onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA → ∃ j : Fin outCells.length, origK j = k := by
    intro k h1 h2
    obtain ⟨j, hj, hkeq⟩ := List.mem_iff_getElem.mp ((hkeepK_mem k).mpr ⟨h1, h2⟩)
    exact ⟨⟨j, hout_len.symm ▸ hj⟩, hkeq⟩
  have hout_get : ∀ j : Fin outCells.length,
      outCells[j] = ⟨surfCells[origK j].ports, surfCells[origK j].verts, surfCells[origK j].edges,
        (faceM2 (origK j) (horigK_in j).1 (horigK_in j).2).1⟩ := fun j => List.getElem_pmap ..
  have hout_feq : ∀ (j : Fin outCells.length) (hf : outCells[j].face < M₂.F),
      (⟨outCells[j].face, hf⟩ : Fin M₂.F) = faceM2 (origK j) (horigK_in j).1 (horigK_in j).2 :=
    fun j _ => Fin.ext (congrArg Cell.face (hout_get j))
  have hso1 : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ₁ outer z ∨ M.OnCycle Γ₁ z},
      M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer z hz) = z :=
    fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓ1_cyc _ _
  have hso2 : ∀ {z : Fin M₁.F} {hz : onChosenSide M₁.toMap Γ₂' outer₁ z ∨ M₁.OnCycle Γ₂' z},
      M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ (M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ z hz) = z :=
    fun {_ _} => Map.splitOut_splitIn hM1.1 hχ1 hΓ2'_cyc _ _
  have hfaceM2_j : ∀ j : Fin outCells.length,
      M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ (faceM2 (origK j) (horigK_in j).1 (horigK_in j).2) =
        M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs (origK j)).faceA (Or.inl (horigK_in j).1) := fun j =>
    Map.splitOut_splitIn hM1.1 hχ1 hΓ2'_cyc _ _
  exact ⟨{
    M₂ := M₂, outer₂ := outer₂, hole₁₂ := hole₁₂, hole₂₂ := hole₂₂
    hM₂ := hM2, hχ₂ := hχ2, hnode₂ := hM2_node_iff
    houter₂ := houter₂, hhole₁₂ := hhole₁₂, hhole₂₂ := hhole₂₂
    hne_o1 := hne_o1_2, hne_o2 := hne_o2_2, hne_12 := hne_12_2, hholes_disj := hholes_disj_2
    outCells := outCells, origK := origK, horigK_in := horigK_in, horigK_inj := horigK_inj, horigK_surj := horigK_surj
    hout_ports := fun j => by rw [hout_get j]
    hout_verts := fun j => by rw [hout_get j]
    hout_edges := fun j => by rw [hout_get j]
    hout_face_lt := fun j => by rw [hout_get j]; exact (faceM2 (origK j) (horigK_in j).1 (horigK_in j).2).2
    hout_app := fun j hf => by
      rw [hout_feq j hf, hout_get j]
      have happ1 := NodeMap.splitSide_cell_appearsAround hM hχ hΓ1_cyc (surfRefs (origK j))
        (hcells_ord _ (List.getElem_mem _)) (hcells_nd _ (List.getElem_mem _)) (horigK_in j).1
      exact NodeMap.splitSide_appearsAround_inSide hM1 hχ1 hΓ2'_cyc
        ((hΓ2'_props.2.2.2.1 _ outer (horigK_in j).1 hout_in1).mpr (horigK_in j).2) happ1
    hout_ne_outer := fun j hf hsf => by
      rw [hout_feq j hf] at hsf
      have ho2 : onChosenSide M₁.toMap Γ₂' outer₁ (M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ outer₂) := by
        dsimp only [outer₂]; rw [hso2]; exact hout1_in2
      have hsf1 := (Map.splitSide_sameFace_inSide hM1.1 hχ1 hΓ2'_cyc ho2).mp hsf.symm
      dsimp only [outer₂] at hsf1
      rw [hso2, hfaceM2_j j] at hsf1
      have ho1 : onChosenSide M.toMap Γ₁ outer (M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer outer₁) := by
        dsimp only [outer₁]; rw [hso1]; exact hout_in1
      have hsf0 := (Map.splitSide_sameFace_inSide hM.1 hχ hΓ1_cyc ho1).mp hsf1
      dsimp only [outer₁] at hsf0
      rw [hso1, hso1] at hsf0
      exact hrefs_ne_outer (origK j) hsf0.symm
    hout_ne_h1 := fun j hf hsf => by
      rw [hout_feq j hf] at hsf
      have hh12 : onChosenSide M₁.toMap Γ₂' outer₁ (M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ hole₁₂) := by
        dsimp only [hole₁₂]; rw [hso2]; exact hhole11_in2
      have hsf1 := (Map.splitSide_sameFace_inSide hM1.1 hχ1 hΓ2'_cyc hh12).mp hsf.symm
      dsimp only [hole₁₂] at hsf1
      rw [hso2, hfaceM2_j j] at hsf1
      have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓ1_cyc
        (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs (origK j)).faceA (Or.inl (horigK_in j).1))).mp hsf1
      rw [hso1] at hnot; exact hnot (horigK_in j).1
    hout_ne_h2 := fun j hf hsf => by
      rw [hout_feq j hf] at hsf
      have hnot := (Map.splitSide_bdryFace_iff hM1.1 hχ1 hΓ2'_cyc (faceM2 (origK j) (horigK_in j).1 (horigK_in j).2)).mp hsf.symm
      rw [hfaceM2_j j] at hnot
      exact hnot ((hΓ2'_props.2.2.2.1 _ outer (horigK_in j).1 hout_in1).mpr (horigK_in j).2)
    hout_disj := fun j₁ j₂ hne hf₁ hf₂ hsf => by
      rw [hout_feq j₁ hf₁, hout_feq j₂ hf₂] at hsf
      have ha2 : onChosenSide M₁.toMap Γ₂' outer₁
          (M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ (faceM2 (origK j₁) (horigK_in j₁).1 (horigK_in j₁).2)) := by
        rw [hfaceM2_j j₁]; exact (hΓ2'_props.2.2.2.1 _ outer (horigK_in j₁).1 hout_in1).mpr (horigK_in j₁).2
      have hsf1 := (Map.splitSide_sameFace_inSide hM1.1 hχ1 hΓ2'_cyc ha2).mp hsf
      rw [hfaceM2_j j₁, hfaceM2_j j₂] at hsf1
      have ha1 : onChosenSide M.toMap Γ₁ outer
          (M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer
            (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs (origK j₁)).faceA (Or.inl (horigK_in j₁).1))) := by
        rw [hso1]; exact (horigK_in j₁).1
      have hsf0 := (Map.splitSide_sameFace_inSide hM.1 hχ hΓ1_cyc ha1).mp hsf1
      rw [hso1, hso1] at hsf0
      exact hrefs_faces_disj (origK j₁) (origK j₂) (fun h => hne (horigK_inj h)) hsf0
  }⟩

private structure PlanarBandHostOut (S : Society) {n : ℕ} (Z : Finset ℕ) (Vout Eout : Set ℕ)
    (sph : Fin 2 → BandSphere S.graph n) where
  host : Rendition
  hole : Fin 2 → Fin host.cells.length
  host_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph Z Vout sph)
    (bandHostE S.graph Z Eout sph) S.sites
  host_euler : host.map.eulerChar = 2
  host_orient : host.map.IsOrientable
  hole_inj : Function.Injective hole
  hole_disj : ∀ o₁ o₂ : Fin 2, o₁ ≠ o₂ →
    ∀ (h₁ : host.cells[hole o₁].face < host.map.F) (h₂ : host.cells[hole o₂].face < host.map.F)
      (z₁ z₂ : Fin host.map.F), host.map.SameFace ⟨_, h₁⟩ z₁ → host.map.SameFace ⟨_, h₂⟩ z₂ →
      ¬ host.map.SameVertex z₁ z₂
  host_ordinary : ∀ i : Fin host.cells.length, (∀ o : Fin 2, i ≠ hole o) → host.cells[i].IsOrdinary
  rev : Fin 2 → Bool
  hrev0 : rev 0 = false
  hrev1 : rev 1 = true
  hole_ports : ∀ o : Fin 2, host.cells[hole o].ports =
    if rev o then (sph o).topList.reverse else (sph o).topList
  hole_verts : ∀ o : Fin 2, host.cells[hole o].verts = host.cells[hole o].ports
  hole_edges : ∀ o : Fin 2, host.cells[hole o].edges = []

private theorem planarBand_host_disj_faces {M : NodeMap} {outer : Fin M.F} {Ω : List ℕ}
    {surfCells : List Cell} {surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k]}
    {Γ₁ Γ₂ : List (Fin M.F)} (hb : PlanarHostBase outer Ω surfCells surfRefs Γ₁ Γ₂)
    (topL0 topL1 : List ℕ) :
    let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
    let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
    let host : Rendition := ⟨hb.M₂, hb.outer₂.1, hb.outCells ++ [holeCell0, holeCell1], 0⟩
    (∀ cl ∈ host.cells, ∀ (hc : cl.face < host.map.F) (ho : host.outer < host.map.F),
      ¬ host.map.SameFace ⟨cl.face, hc⟩ ⟨host.outer, ho⟩) ∧
    (∀ i j : Fin host.cells.length, i ≠ j →
      ∀ (hi : host.cells[i].face < host.map.F) (hj : host.cells[j].face < host.map.F),
        ¬ host.map.SameFace ⟨host.cells[i].face, hi⟩ ⟨host.cells[j].face, hj⟩) := by
  intro holeCell0 holeCell1 host
  have hcell_0 : ∀ i : Fin host.cells.length, i.1 = hb.outCells.length → host.cells[i] = holeCell0 := fun i hi => by
    simp only [Fin.getElem_fin, host, hi]; rw [List.getElem_append_right (le_refl _)]; simp
  have hcell_1 : ∀ i : Fin host.cells.length, i.1 = hb.outCells.length + 1 → host.cells[i] = holeCell1 := fun i hi => by
    simp only [Fin.getElem_fin, host, hi]; rw [List.getElem_append_right (by wr_omega)]; simp
  refine ⟨?_, ?_⟩
  · intro cl hcl hc ho
    simp only [host, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with hout_c | rfl | rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hout_c
      exact hb.hout_ne_outer ⟨j, hj⟩ hc
    · exact fun h => hb.hne_o1 h.symm
    · exact fun h => hb.hne_o2 h.symm
  · intro i j hij hi hj
    by_cases hi' : i.1 < hb.outCells.length <;> by_cases hj' : j.1 < hb.outCells.length
    · have hci : host.cells[i] = hb.outCells[i.1]'hi' := by
        simp only [Fin.getElem_fin, host]; exact List.getElem_append_left hi'
      have hcj : host.cells[j] = hb.outCells[j.1]'hj' := by
        simp only [Fin.getElem_fin, host]; exact List.getElem_append_left hj'
      have h1 : (⟨host.cells[i].face, hi⟩ : Fin hb.M₂.F) = ⟨(hb.outCells[i.1]'hi').face, hb.hout_face_lt ⟨i.1, hi'⟩⟩ :=
        Fin.ext (congrArg Cell.face hci)
      have h2 : (⟨host.cells[j].face, hj⟩ : Fin hb.M₂.F) = ⟨(hb.outCells[j.1]'hj').face, hb.hout_face_lt ⟨j.1, hj'⟩⟩ :=
        Fin.ext (congrArg Cell.face hcj)
      rw [h1, h2]
      exact hb.hout_disj ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) _ _
    · have hci : host.cells[i] = hb.outCells[i.1]'hi' := by
        simp only [Fin.getElem_fin, host]; exact List.getElem_append_left hi'
      have h1 : (⟨host.cells[i].face, hi⟩ : Fin hb.M₂.F) = ⟨(hb.outCells[i.1]'hi').face, hb.hout_face_lt ⟨i.1, hi'⟩⟩ :=
        Fin.ext (congrArg Cell.face hci)
      have hjlen : j.1 < hb.outCells.length + 2 := by simpa [host] using j.2
      by_cases hj0 : j.1 = hb.outCells.length
      · have h2 : (⟨host.cells[j].face, hj⟩ : Fin hb.M₂.F) = hb.hole₁₂ := Fin.ext (congrArg Cell.face (hcell_0 j hj0))
        rw [h1, h2]; exact hb.hout_ne_h1 ⟨i.1, hi'⟩ _
      · have h2 : (⟨host.cells[j].face, hj⟩ : Fin hb.M₂.F) = hb.hole₂₂ := Fin.ext (congrArg Cell.face (hcell_1 j (by wr_omega)))
        rw [h1, h2]; exact hb.hout_ne_h2 ⟨i.1, hi'⟩ _
    · have hcj : host.cells[j] = hb.outCells[j.1]'hj' := by
        simp only [Fin.getElem_fin, host]; exact List.getElem_append_left hj'
      have h2 : (⟨host.cells[j].face, hj⟩ : Fin hb.M₂.F) = ⟨(hb.outCells[j.1]'hj').face, hb.hout_face_lt ⟨j.1, hj'⟩⟩ :=
        Fin.ext (congrArg Cell.face hcj)
      have hilen : i.1 < hb.outCells.length + 2 := by simpa [host] using i.2
      by_cases hi0 : i.1 = hb.outCells.length
      · have h1 : (⟨host.cells[i].face, hi⟩ : Fin hb.M₂.F) = hb.hole₁₂ := Fin.ext (congrArg Cell.face (hcell_0 i hi0))
        rw [h1, h2]; exact fun h => hb.hout_ne_h1 ⟨j.1, hj'⟩ _ h.symm
      · have h1 : (⟨host.cells[i].face, hi⟩ : Fin hb.M₂.F) = hb.hole₂₂ := Fin.ext (congrArg Cell.face (hcell_1 i (by wr_omega)))
        rw [h1, h2]; exact fun h => hb.hout_ne_h2 ⟨j.1, hj'⟩ _ h.symm
    · have hilen : i.1 < hb.outCells.length + 2 := by simpa [host] using i.2
      have hjlen : j.1 < hb.outCells.length + 2 := by simpa [host] using j.2
      by_cases hi0 : i.1 = hb.outCells.length
      · have hj1 : j.1 = hb.outCells.length + 1 := by by_contra hne; exact hij (Fin.ext (by wr_omega))
        have h1 : (⟨host.cells[i].face, hi⟩ : Fin hb.M₂.F) = hb.hole₁₂ := Fin.ext (congrArg Cell.face (hcell_0 i hi0))
        have h2 : (⟨host.cells[j].face, hj⟩ : Fin hb.M₂.F) = hb.hole₂₂ := Fin.ext (congrArg Cell.face (hcell_1 j hj1))
        rw [h1, h2]; exact hb.hne_12
      · have hi1 : i.1 = hb.outCells.length + 1 := by wr_omega
        have hj0 : j.1 = hb.outCells.length := by by_contra hne; exact hij (Fin.ext (by wr_omega))
        have h1 : (⟨host.cells[i].face, hi⟩ : Fin hb.M₂.F) = hb.hole₂₂ := Fin.ext (congrArg Cell.face (hcell_1 i hi1))
        have h2 : (⟨host.cells[j].face, hj⟩ : Fin hb.M₂.F) = hb.hole₁₂ := Fin.ext (congrArg Cell.face (hcell_0 j hj0))
        rw [h1, h2]; exact fun h => hb.hne_12 h.symm

private theorem planarBand_host_edges {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (cs0 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₁ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D1 out.Γ1 (out.Γ2 (BandSphere.top n)))
    (cs1 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₂ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D2 out.Γ2 (out.Γ1 (BandSphere.top n)))
    (sph : Fin 2 → BandSphere S.graph n) (hsph0 : sph 0 = cs0.sph) (hsph1 : sph 1 = cs1.sph)
    (Eout : Set ℕ)
    (hEout_def : Eout = {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
      e ∉ out.rc.emb.eEmb '' out.rect.E_rect})
    (hIO_disjE : Disjoint (T.innerSubgraph arcChoice out.rc.Γ_g).edges (T.outerSubgraph arcChoice out.rc.Γ_g).edges)
    (hIO_covE : (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice out.rc.Γ_g).edges = {e | e < S.graph.m})
    (hcells_edisj_S : ∀ k₁ k₂ : Fin out.rbm.rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ out.rbm.rb.surfCells[k₁].edges → e ∉ out.rbm.rb.surfCells[k₂].edges)
    (hM_in_band : ∀ v, (out.rbm.rb.M_ref.IsNode v ∨ ∃ cl ∈ out.rbm.rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) ∧ v ∉ out.Z1)
    (hb : PlanarHostBase out.rbm.rb.outer_ref S.sites out.rbm.rb.surfCells out.rbm.rb.surfRefs
      (out.Γ1 (BandSphere.top n)) (out.Γ2 (BandSphere.top n)))
    (topL0 topL1 : List ℕ) :
    let cells := hb.outCells ++ [⟨topL0, topL0, [], hb.hole₁₂.1⟩, ⟨topL1, topL1, [], hb.hole₂₂.1⟩]
    (∀ cl ∈ cells, ∀ e ∈ cl.edges,
      ∃ h : e < S.graph.m, e ∈ bandHostE S.graph out.Z1 Eout sph ∧
        (S.graph.edge ⟨e, h⟩).1 ∈ cl.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ cl.verts) ∧
    (∀ e ∈ bandHostE S.graph out.Z1 Eout sph,
      ∃ i : Fin cells.length, e ∈ cells[i].edges ∧
        ∀ i' : Fin cells.length, e ∈ cells[i'].edges → i' = i) := by
  let rc := out.rc
  let rect := out.rect
  let rb := out.rbm.rb
  let M := rb.M_ref
  let top : Fin (3 * n + 2) := BandSphere.top n
  let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
  let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
  let cells : List Cell := hb.outCells ++ [holeCell0, holeCell1]
  have hcells_len : cells.length = hb.outCells.length + 2 := by simp [cells]
  have hcell0 : ∀ i : Fin cells.length, i.1 = hb.outCells.length → cells[i] = holeCell0 := fun i hi => by
    simp only [Fin.getElem_fin, cells, hi]; rw [List.getElem_append_right (le_refl _)]; simp
  have hcell1 : ∀ i : Fin cells.length, i.1 = hb.outCells.length + 1 → cells[i] = holeCell1 := fun i hi => by
    simp only [Fin.getElem_fin, cells, hi]; rw [List.getElem_append_right (by wr_omega)]; simp
  constructor
  · intro cl hcl e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with hout_c | rfl | rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hout_c
      rw [list_getElem_fin_eq hb.outCells j hj] at he ⊢
      let jf : Fin hb.outCells.length := ⟨j, hj⟩
      let k := hb.origK jf
      have hek : e ∈ out.rbm.rb.surfCells[k].edges := hb.hout_edges jf ▸ he
      have hk_mem : out.rbm.rb.surfCells[k] ∈ out.rbm.rb.surfCells := list_getElem_fin_mem _ k
      obtain ⟨he_lt, he_or, h1, h2⟩ := out.rbm.rb.hcells_edges _ hk_mem e hek
      rw [hb.hout_verts jf]
      refine ⟨he_lt, ⟨he_lt, (hM_in_band _ (Or.inr ⟨_, hk_mem, h1⟩)).2,
        (hM_in_band _ (Or.inr ⟨_, hk_mem, h2⟩)).2, ?_, fun o hce => ?_⟩, h1, h2⟩
      · intro heOut; rw [hEout_def] at heOut
        rcases he_or with heO | heR
        · exact Set.disjoint_left.mp hIO_disjE heOut.2.1 heO
        · exact heOut.2.2.2.2 heR
      · rcases fin2_cases o with rfl | rfl
        · rw [hsph0, cs0.hcoreE_eq] at hce
          obtain ⟨k', hk', hek'⟩ := hce
          have heq : k = k' := by by_contra hne; exact hcells_edisj_S k k' hne e hek hek'
          exact (out.hsep top).2.1 (Relation.EqvGen.trans _ _ _ (heq ▸ hk').symm (hb.horigK_in jf).1)
        · rw [hsph1, cs1.hcoreE_eq] at hce
          obtain ⟨k', hk', hek'⟩ := hce
          have heq : k = k' := by by_contra hne; exact hcells_edisj_S k k' hne e hek hek'
          exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ _ _ (heq ▸ hk').symm (hb.horigK_in jf).2)
    · exact (List.not_mem_nil he).elim
    · exact (List.not_mem_nil he).elim
  · rintro e ⟨he_lt, huZ, hvZ, he_notOut, hnotCore⟩
    have he_or : e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := by
      by_cases hIg : e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges
      · right; by_contra hnotR; exact he_notOut (hEout_def.symm ▸ ⟨he_lt, hIg, huZ, hvZ, hnotR⟩)
      · left; have hun : e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
          rw [hIO_covE]; exact he_lt
        exact hun.resolve_left hIg
    obtain ⟨k, hk, huniq⟩ := rb.hcells_cov e he_or
    have hk1 : onChosenSide M.toMap (out.Γ1 top) rb.outer_ref (rb.surfRefs k).faceA := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).1 (out.hsep top).2.1 (rb.surfRefs k).faceA with hf | ho
      · exact (hnotCore 0 (by rw [hsph0, cs0.hcoreE_eq]; exact ⟨k, hf, hk⟩)).elim
      · exact ho
    have hk2 : onChosenSide M.toMap (out.Γ2 top) rb.outer_ref (rb.surfRefs k).faceA := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1 (out.hsep top).2.2.2 (rb.surfRefs k).faceA with hf | ho
      · exact (hnotCore 1 (by rw [hsph1, cs1.hcoreE_eq]; exact ⟨k, hf, hk⟩)).elim
      · exact ho
    obtain ⟨j, hj⟩ := hb.horigK_surj k hk1 hk2
    let idx : Fin cells.length := ⟨j.1, by simp only [cells, List.length_append]; wr_omega⟩
    have hget_idx : cells[idx] = hb.outCells[j] := by
      simp only [Fin.getElem_fin, cells, idx]; exact List.getElem_append_left j.2
    refine ⟨idx, by rw [hget_idx, hb.hout_edges j]; simpa [hj] using hk, fun i' hi' => ?_⟩
    by_cases hi'lt : i'.1 < hb.outCells.length
    · let i'f : Fin hb.outCells.length := ⟨i'.1, hi'lt⟩
      have hci' : cells[i'] = hb.outCells[i'f] := by
        simp only [Fin.getElem_fin, cells, i'f]; exact List.getElem_append_left hi'lt
      rw [hci', hb.hout_edges i'f] at hi'
      have hk_eq : hb.origK i'f = hb.origK j := (huniq _ hi').trans hj.symm
      have hval : i'f.1 = j.1 := congrArg Fin.val (hb.horigK_inj hk_eq)
      exact Fin.ext hval
    · exfalso
      have hlen : i'.1 < hb.outCells.length + 2 := hcells_len ▸ i'.2
      by_cases hi0 : i'.1 = hb.outCells.length
      · rw [hcell0 i' hi0] at hi'; exact List.not_mem_nil hi'
      · rw [hcell1 i' (by wr_omega)] at hi'; exact List.not_mem_nil hi'

private theorem planarBand_host_shared {M : NodeMap} {outer : Fin M.F} {Ω : List ℕ}
    {surfCells : List Cell} {surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k]}
    {Γ₁ Γ₂ : List (Fin M.F)}
    (hcells_np : ∀ cl ∈ surfCells, ∀ v ∈ cl.verts, M.IsNode v → v ∈ cl.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (hb : PlanarHostBase outer Ω surfCells surfRefs Γ₁ Γ₂)
    (topL0 topL1 : List ℕ)
    (htop0_in_M2 : ∀ v ∈ topL0, hb.M₂.IsNode v)
    (htop1_in_M2 : ∀ v ∈ topL1, hb.M₂.IsNode v) :
    let cells : List Cell := hb.outCells ++ [⟨topL0, topL0, [], hb.hole₁₂.1⟩, ⟨topL1, topL1, [], hb.hole₂₂.1⟩]
    ∀ i j : Fin cells.length, i ≠ j → ∀ v ∈ cells[i].verts, v ∈ cells[j].verts → hb.M₂.IsNode v := by
  let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
  let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
  let cells : List Cell := hb.outCells ++ [holeCell0, holeCell1]
  have hcells_len : cells.length = hb.outCells.length + 2 := by simp [cells]
  have hcell0 : ∀ i : Fin cells.length, i.1 = hb.outCells.length → cells[i] = holeCell0 := fun i hi => by
    simp only [Fin.getElem_fin, cells, hi]; rw [List.getElem_append_right (le_refl _)]; simp
  have hcell1 : ∀ i : Fin cells.length, i.1 = hb.outCells.length + 1 → cells[i] = holeCell1 := fun i hi => by
    simp only [Fin.getElem_fin, cells, hi]; rw [List.getElem_append_right (by wr_omega)]; simp
  dsimp only
  intro i j hij v hvi hvj
  by_cases hi' : i.1 < hb.outCells.length <;> by_cases hj' : j.1 < hb.outCells.length
  · let if_ : Fin hb.outCells.length := ⟨i.1, hi'⟩
    let jf_ : Fin hb.outCells.length := ⟨j.1, hj'⟩
    have hci : cells[i] = hb.outCells[if_] := by
      simp only [Fin.getElem_fin, cells, if_]; exact List.getElem_append_left hi'
    have hcj : cells[j] = hb.outCells[jf_] := by
      simp only [Fin.getElem_fin, cells, jf_]; exact List.getElem_append_left hj'
    have hv1 : v ∈ surfCells[hb.origK if_].verts := hb.hout_verts if_ ▸ hci ▸ hvi
    have hv2 : v ∈ surfCells[hb.origK jf_].verts := hb.hout_verts jf_ ▸ hcj ▸ hvj
    have hne_k : hb.origK if_ ≠ hb.origK jf_ := fun h => by
      have hv_eq : if_.1 = jf_.1 := congrArg Fin.val (hb.horigK_inj h)
      exact hij (Fin.ext hv_eq)
    have hnv : M.IsNode v := hcells_sh _ _ hne_k v hv1 hv2
    obtain ⟨za, hsfA, hlza⟩ := (surfRefs (hb.origK if_)).port_in_faceA v
      (hcells_np _ (list_getElem_fin_mem _ _) v hv1 hnv)
    exact (hb.hnode₂ v).mpr ⟨za, Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr (hb.horigK_in if_).1),
      Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr (hb.horigK_in if_).2), hlza⟩
  · have hjlen : j.1 < hb.outCells.length + 2 := hcells_len ▸ j.2
    by_cases hj0 : j.1 = hb.outCells.length
    · rw [hcell0 j hj0] at hvj; exact htop0_in_M2 v hvj
    · rw [hcell1 j (by wr_omega)] at hvj; exact htop1_in_M2 v hvj
  · have hilen : i.1 < hb.outCells.length + 2 := hcells_len ▸ i.2
    by_cases hi0 : i.1 = hb.outCells.length
    · rw [hcell0 i hi0] at hvi; exact htop0_in_M2 v hvi
    · rw [hcell1 i (by wr_omega)] at hvi; exact htop1_in_M2 v hvi
  · have hilen : i.1 < hb.outCells.length + 2 := hcells_len ▸ i.2
    by_cases hi0 : i.1 = hb.outCells.length
    · rw [hcell0 i hi0] at hvi; exact htop0_in_M2 v hvi
    · rw [hcell1 i (by wr_omega)] at hvi; exact htop1_in_M2 v hvi

private theorem planarBand_host_edges_and_rend {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (cs0 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₁ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D1 out.Γ1 (out.Γ2 (BandSphere.top n)))
    (cs1 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₂ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D2 out.Γ2 (out.Γ1 (BandSphere.top n)))
    (sph : Fin 2 → BandSphere S.graph n) (hsph0 : sph 0 = cs0.sph) (hsph1 : sph 1 = cs1.sph)
    (Vout Eout : Set ℕ)
    (hVout_def : Vout = {v | v ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∧ v ∉ out.Z1 ∧
      v ∉ out.rc.emb.vEmb '' out.rect.V_rect} ∪ {v | v ∈ (sph 0).ports} ∪ {v | v ∈ (sph 1).ports})
    (hEout_def : Eout = {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
      e ∉ out.rc.emb.eEmb '' out.rect.E_rect})
    (hIO_covV : (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∪ (T.outerSubgraph arcChoice out.rc.Γ_g).verts = {v | v < S.graph.n})
    (hIO_disjE : Disjoint (T.innerSubgraph arcChoice out.rc.Γ_g).edges (T.outerSubgraph arcChoice out.rc.Γ_g).edges)
    (hIO_covE : (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice out.rc.Γ_g).edges = {e | e < S.graph.m})
    (hcells_edisj_S : ∀ k₁ k₂ : Fin out.rbm.rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ out.rbm.rb.surfCells[k₁].edges → e ∉ out.rbm.rb.surfCells[k₂].edges)
    (hM_in_band : ∀ v, (out.rbm.rb.M_ref.IsNode v ∨ ∃ cl ∈ out.rbm.rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) ∧ v ∉ out.Z1)
    (hb : PlanarHostBase out.rbm.rb.outer_ref S.sites out.rbm.rb.surfCells out.rbm.rb.surfRefs
      (out.Γ1 (BandSphere.top n)) (out.Γ2 (BandSphere.top n)))
    (topL0 topL1 : List ℕ)
    (htop0_in_M2 : ∀ v ∈ topL0, hb.M₂.IsNode v)
    (htop1_in_M2 : ∀ v ∈ topL1, hb.M₂.IsNode v)
    (hM2_in_hostV : ∀ v, hb.M₂.IsNode v → v ∈ bandHostV S.graph out.Z1 Vout sph)
    (hcell_props_host : ∀ cl ∈ (hb.outCells ++ [⟨topL0, topL0, [], hb.hole₁₂.1⟩, ⟨topL1, topL1, [], hb.hole₂₂.1⟩] : List Cell),
      cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧
      (∀ v ∈ cl.verts, v ∈ bandHostV S.graph out.Z1 Vout sph) ∧
      ∃ h : cl.face < hb.M₂.F, hb.M₂.AppearsAround ⟨cl.face, h⟩ cl.ports)
    (htopL0_mem : ∀ v, v ∈ (sph 0).topList → v ∈ topL0)
    (htopL1_mem : ∀ v, v ∈ (sph 1).topList → v ∈ topL1) :
    ({ map := hb.M₂, outer := hb.outer₂.1,
       cells := hb.outCells ++ [⟨topL0, topL0, [], hb.hole₁₂.1⟩, ⟨topL1, topL1, [], hb.hole₂₂.1⟩],
       center := 0 } : Rendition).IsBorderedRenditionOn
      S.graph (bandHostV S.graph out.Z1 Vout sph) (bandHostE S.graph out.Z1 Eout sph) S.sites := by
  let rc := out.rc
  let rect := out.rect
  let rb := out.rbm.rb
  let M := rb.M_ref
  let top : Fin (3 * n + 2) := BandSphere.top n
  let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
  let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
  let host : Rendition := ⟨hb.M₂, hb.outer₂.1, hb.outCells ++ [holeCell0, holeCell1], 0⟩
  let hole : Fin 2 → Fin host.cells.length := fun o =>
    if o.1 = 0 then ⟨hb.outCells.length, by simp [host]⟩
    else ⟨hb.outCells.length + 1, by simp [host]⟩
  have hhost_cells0 : host.cells[hole 0] = holeCell0 := by
    simp only [host, hole, Fin.val_zero, ↓reduceIte, Fin.getElem_fin]
    rw [List.getElem_append_right (le_refl _)]; simp
  have hhost_cells1 : host.cells[hole 1] = holeCell1 := by
    simp only [host, hole, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.getElem_fin]
    rw [List.getElem_append_right (by wr_omega)]; simp
  obtain ⟨hhost_off_outer, hhost_disj_faces⟩ := planarBand_host_disj_faces hb topL0 topL1
  obtain ⟨hhost_cell_edges, hhost_edge_cov⟩ := planarBand_host_edges T hR arcChoice hn hs hN hc_room
    P_paths radX₀ radY₀ radG1 radG2 guards out cs0 cs1 sph hsph0 hsph1 Eout hEout_def
    hIO_disjE hIO_covE hcells_edisj_S hM_in_band hb topL0 topL1
  refine ⟨hb.hM₂, hM2_in_hostV, ⟨hb.outer₂.2, hb.houter₂⟩, hcell_props_host,
    hhost_off_outer, hhost_disj_faces, hhost_cell_edges, hhost_edge_cov, ?_, ?_, ?_⟩
  · rintro v ⟨hv_lt, hv_noZ, hv_notOut, hcore_top⟩
    have hv_band : v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect := by
      by_cases hIg : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts
      · right; by_contra hnotR; exact hv_notOut (hVout_def.symm ▸ Or.inl (Or.inl ⟨hIg, hv_noZ, hnotR⟩))
      · left; have hun : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∪ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
          rw [hIO_covV]; exact hv_lt
        exact hun.resolve_left hIg
    rcases rb.hcells_verts v hv_band with ⟨z, hlz⟩ | ⟨cl, hcl, hvk⟩
    · by_cases h1 : onChosenSide M.toMap (out.Γ1 top) rb.outer_ref z
      · by_cases h2 : onChosenSide M.toMap (out.Γ2 top) rb.outer_ref z
        · exact Or.inl ((hb.hnode₂ v).mpr ⟨z, Or.inl h1, Or.inl h2, hlz⟩)
        · have hcv1 : v ∈ (sph 1).coreV := by
            rw [hsph1, cs1.hcoreV_eq]
            rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1 (out.hsep top).2.2.2 z with hf | ho
            · exact Or.inl ⟨z, Or.inl hf, hlz⟩
            · exact (h2 ho).elim
          exact Or.inr ⟨holeCell1, by simp [holeCell1], htopL1_mem v (hcore_top 1 hcv1)⟩
      · have hcv0 : v ∈ (sph 0).coreV := by
          rw [hsph0, cs0.hcoreV_eq]
          rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).1 (out.hsep top).2.1 z with hf | ho
          · exact Or.inl ⟨z, Or.inl hf, hlz⟩
          · exact (h1 ho).elim
        exact Or.inr ⟨holeCell0, by simp [holeCell0], htopL0_mem v (hcore_top 0 hcv0)⟩
    · obtain ⟨ki, hki, rfl⟩ := List.mem_iff_getElem.mp hcl
      let k : Fin out.rbm.rb.surfCells.length := ⟨ki, hki⟩
      rw [list_getElem_fin_eq out.rbm.rb.surfCells ki hki] at hvk
      by_cases h1 : onChosenSide M.toMap (out.Γ1 top) rb.outer_ref (out.rbm.rb.surfRefs k).faceA
      · by_cases h2 : onChosenSide M.toMap (out.Γ2 top) rb.outer_ref (out.rbm.rb.surfRefs k).faceA
        · obtain ⟨j, hj⟩ := hb.horigK_surj k h1 h2
          exact Or.inr ⟨hb.outCells[j], List.mem_append_left _ (list_getElem_fin_mem hb.outCells j),
            by rw [hb.hout_verts j]; simpa [hj] using hvk⟩
        · have hcv1 : v ∈ (sph 1).coreV := by
            rw [hsph1, cs1.hcoreV_eq]
            rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1 (out.hsep top).2.2.2 (out.rbm.rb.surfRefs k).faceA with hf | ho
            · exact Or.inr ⟨k, hf, hvk⟩
            · exact (h2 ho).elim
          exact Or.inr ⟨holeCell1, by simp [holeCell1], htopL1_mem v (hcore_top 1 hcv1)⟩
      · have hcv0 : v ∈ (sph 0).coreV := by
          rw [hsph0, cs0.hcoreV_eq]
          rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).1 (out.hsep top).2.1 (out.rbm.rb.surfRefs k).faceA with hf | ho
          · exact Or.inr ⟨k, hf, hvk⟩
          · exact (h1 ho).elim
        exact Or.inr ⟨holeCell0, by simp [holeCell0], htopL0_mem v (hcore_top 0 hcv0)⟩
  · intro cl hcl v hvc hnv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with hout_c | rfl | rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hout_c
      rw [list_getElem_fin_eq hb.outCells j hj] at hvc ⊢
      obtain ⟨z, _, _, hlz⟩ := (hb.hnode₂ v).mp hnv
      rw [hb.hout_verts ⟨j, hj⟩] at hvc; rw [hb.hout_ports ⟨j, hj⟩]
      exact out.rbm.rb.hcells_node_port _ (list_getElem_fin_mem _ _) v hvc ⟨z, hlz⟩
    · exact hvc
    · exact hvc
  · exact planarBand_host_shared out.rbm.rb.hcells_node_port out.rbm.rb.hcells_shared hb topL0 topL1 htop0_in_M2 htop1_in_M2

private theorem planarBand_core_of_out {M : NodeMap}
    (hM : M.IsValid) (fOpen fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcells_np : ∀ cl ∈ surfCells, ∀ v ∈ cl.verts, M.IsNode v → v ∈ cl.ports)
    (hcells_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (Γ : List (Fin M.F)) (hΓ_cyc : M.IsCycle Γ) (hsep : ¬ M.SameFaceSide Γ fOpen fOut)
    (v : ℕ)
    (hcv : (∃ z : Fin M.F, (onChosenSide M.toMap Γ fOpen z ∨ M.OnCycle Γ z) ∧ M.lab z = some v) ∨
      ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ fOpen (surfRefs k).faceA ∧ v ∈ surfCells[k].verts)
    (hout : (∃ z : Fin M.F, (onChosenSide M.toMap Γ fOut z ∨ M.OnCycle Γ z) ∧ M.lab z = some v) ∨
      ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ fOut (surfRefs k).faceA ∧ v ∈ surfCells[k].verts) :
    ∃ c ∈ Γ, M.lab c = some v := by
  by_contra hnot
  have hmiss : ∀ c ∈ Γ, M.lab c ≠ some v := fun c hc hlc => hnot ⟨c, hc, hlc⟩
  have hv_in : ∃ z₁ : Fin M.F, M.SameFaceSide Γ z₁ fOpen ∧ M.lab z₁ = some v := by
    rcases hcv with ⟨z, hz | hon, hlz⟩ | ⟨k, hk, hvk⟩
    · exact ⟨z, hz, hlz⟩
    · obtain ⟨w, hw, hvw⟩ := exists_sameVertex_of_onCycle hM hΓ_cyc hon
      exact (hmiss w hw ((hM.lab_eq_of_sameVertex hvw).trans hlz)).elim
    · have hnd : M.IsNode v := by
        rcases hout with ⟨z, _, hlz⟩ | ⟨k', hk', hvk'⟩
        · exact ⟨z, hlz⟩
        · have hne : k ≠ k' := fun h => hsep (Relation.EqvGen.trans _ _ _ hk.symm (h ▸ hk'))
          exact hcells_sh k k' hne v hvk hvk'
      obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v (hcells_np _ (List.getElem_mem k.2) v hvk hnd)
      exact ⟨za, (Map.onChosenSide_of_sameFace hsfA).mpr hk, hlza⟩
  obtain ⟨z₁, hz₁, hl₁⟩ := hv_in
  have hv_out : ∃ z₂ : Fin M.F, M.SameFaceSide Γ z₂ fOut ∧ M.lab z₂ = some v := by
    rcases hout with ⟨z, hz | hon, hlz⟩ | ⟨k, hk, hvk⟩
    · exact ⟨z, hz, hlz⟩
    · obtain ⟨w, hw, hvw⟩ := exists_sameVertex_of_onCycle hM hΓ_cyc hon
      exact (hmiss w hw ((hM.lab_eq_of_sameVertex hvw).trans hlz)).elim
    · obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v (hcells_np _ (List.getElem_mem k.2) v hvk ⟨z₁, hl₁⟩)
      exact ⟨za, (Map.onChosenSide_of_sameFace hsfA).mpr hk, hlza⟩
  obtain ⟨z₂, hz₂, hl₂⟩ := hv_out
  exact hsep (Relation.EqvGen.trans _ z₁ _ hz₁.symm
    (Relation.EqvGen.trans _ z₂ _ (sameFaceSide_of_sameVertex_not_on_sph hM hΓ_cyc hmiss hl₁ (hM.2.2 z₁ z₂ v hl₁ hl₂)) hz₂))

private theorem planarBand_host_cell_props {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (cs0 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₁ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D1 out.Γ1 (out.Γ2 (BandSphere.top n)))
    (cs1 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₂ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D2 out.Γ2 (out.Γ1 (BandSphere.top n)))
    (hcs0_ports : cs0.sph.ports = [out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++
      [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse)
    (hcs1_ports : cs1.sph.ports = [out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++
      [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse)
    (sph : Fin 2 → BandSphere S.graph n) (hsph0 : sph 0 = cs0.sph) (hsph1 : sph 1 = cs1.sph)
    (Vout : Set ℕ)
    (hcells_nd_S : ∀ cl ∈ out.rbm.rb.surfCells, cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧ ∀ v ∈ cl.verts, v < S.graph.n)
    (hports0_app : out.rbm.rb.M_ref.AppearsAround out.rbm.rb.f_open₁ ([out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++ [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse))
    (hports1_app : out.rbm.rb.M_ref.AppearsAround out.rbm.rb.f_open₂ ([out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++ [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse))
    (hVout_in_band : ∀ v ∈ Vout, (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) →
      v ∈ (sph 0).ports ∨ v ∈ (sph 1).ports)
    (hM_in_band : ∀ v, (out.rbm.rb.M_ref.IsNode v ∨ ∃ cl ∈ out.rbm.rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) ∧ v ∉ out.Z1)
    (hport_on_open : ∀ (o : Fin 2) (v : ℕ), v ∈ (sph o).ports →
      (o = 0 → ∀ z : Fin out.rbm.rb.M_ref.F, out.rbm.rb.M_ref.lab z = some v →
        out.rbm.rb.M_ref.SameFaceSide (out.Γ1 (BandSphere.top n)) z out.rbm.rb.f_open₁) ∧
      (o = 1 → ∀ z : Fin out.rbm.rb.M_ref.F, out.rbm.rb.M_ref.lab z = some v →
        out.rbm.rb.M_ref.SameFaceSide (out.Γ2 (BandSphere.top n)) z out.rbm.rb.f_open₂))
    (hb : PlanarHostBase out.rbm.rb.outer_ref S.sites out.rbm.rb.surfCells out.rbm.rb.surfRefs
      (out.Γ1 (BandSphere.top n)) (out.Γ2 (BandSphere.top n)))
    (topL0 topL1 : List ℕ)
    (htopL0_eq : topL0 = (out.Γ1 (BandSphere.top n)).map fun c => (out.rbm.rb.M_ref.lab c).getD 0)
    (htopL1_eq : topL1 = ((out.Γ2 (BandSphere.top n)).map fun c => (out.rbm.rb.M_ref.lab c).getD 0).reverse)
    (hΩ1_nd : ((out.Γ1 (BandSphere.top n)).map fun c => (out.rbm.rb.M_ref.lab c).getD 0).Nodup)
    (hΩ2_nd : ((out.Γ2 (BandSphere.top n)).map fun c => (out.rbm.rb.M_ref.lab c).getD 0).Nodup)
    (htop0_in_M2 : ∀ v ∈ topL0, hb.M₂.IsNode v)
    (htop1_in_M2 : ∀ v ∈ topL1, hb.M₂.IsNode v)
    (hM2_in_hostV : ∀ v, hb.M₂.IsNode v → v ∈ bandHostV S.graph out.Z1 Vout sph)
    (hcore0_of_out : ∀ v, v ∈ (sph 0).coreV →
      ((∃ z : Fin out.rbm.rb.M_ref.F, (onChosenSide out.rbm.rb.M_ref.toMap (out.Γ1 (BandSphere.top n)) out.rbm.rb.outer_ref z ∨ out.rbm.rb.M_ref.OnCycle (out.Γ1 (BandSphere.top n)) z) ∧ out.rbm.rb.M_ref.lab z = some v) ∨
       ∃ k : Fin out.rbm.rb.surfCells.length, onChosenSide out.rbm.rb.M_ref.toMap (out.Γ1 (BandSphere.top n)) out.rbm.rb.outer_ref (out.rbm.rb.surfRefs k).faceA ∧ v ∈ out.rbm.rb.surfCells[k].verts) →
      v ∈ (sph 0).topList)
    (hcore1_of_out : ∀ v, v ∈ (sph 1).coreV →
      ((∃ z : Fin out.rbm.rb.M_ref.F, (onChosenSide out.rbm.rb.M_ref.toMap (out.Γ2 (BandSphere.top n)) out.rbm.rb.outer_ref z ∨ out.rbm.rb.M_ref.OnCycle (out.Γ2 (BandSphere.top n)) z) ∧ out.rbm.rb.M_ref.lab z = some v) ∨
       ∃ k : Fin out.rbm.rb.surfCells.length, onChosenSide out.rbm.rb.M_ref.toMap (out.Γ2 (BandSphere.top n)) out.rbm.rb.outer_ref (out.rbm.rb.surfRefs k).faceA ∧ v ∈ out.rbm.rb.surfCells[k].verts) →
      v ∈ (sph 1).topList) :
    ∀ cl ∈ (hb.outCells ++ [⟨topL0, topL0, [], hb.hole₁₂.1⟩, ⟨topL1, topL1, [], hb.hole₂₂.1⟩] : List Cell),
      cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧
      (∀ v ∈ cl.verts, v ∈ bandHostV S.graph out.Z1 Vout sph) ∧
      ∃ h : cl.face < hb.M₂.F, hb.M₂.AppearsAround ⟨cl.face, h⟩ cl.ports := by
  let top : Fin (3 * n + 2) := BandSphere.top n
  intro cl hcl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with hout_c | rfl | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hout_c
    rw [list_getElem_fin_eq hb.outCells j hj]
    let jf : Fin hb.outCells.length := ⟨j, hj⟩
    let k := hb.origK jf
    have hk_mem : out.rbm.rb.surfCells[k] ∈ out.rbm.rb.surfCells := list_getElem_fin_mem _ k
    have hnd_k := hcells_nd_S _ hk_mem
    refine ⟨by rw [hb.hout_ports jf]; exact hnd_k.1,
      fun v hv => by rw [hb.hout_verts jf]; rw [hb.hout_ports jf] at hv; exact hnd_k.2.1 v hv,
      fun v hv => ?_, hb.hout_face_lt jf, hb.hout_app jf (hb.hout_face_lt jf)⟩
    have hvk : v ∈ out.rbm.rb.surfCells[k].verts := hb.hout_verts jf ▸ hv
    refine ⟨hnd_k.2.2 v hvk, (hM_in_band v (Or.inr ⟨_, hk_mem, hvk⟩)).2, ?_, fun o hcv => ?_⟩
    · intro hvOut
      rcases hVout_in_band v hvOut (hM_in_band v (Or.inr ⟨_, hk_mem, hvk⟩)).1 with h0 | h1
      · obtain ⟨z0, _, hlz0⟩ := flag_of_appearsAround hports0_app (hcs0_ports ▸ hsph0 ▸ h0)
        obtain ⟨za, hsfA, hlza⟩ := (out.rbm.rb.surfRefs k).port_in_faceA v (out.rbm.rb.hcells_node_port _ hk_mem v hvk ⟨z0, hlz0⟩)
        exact (out.hsep top).2.1 (Relation.EqvGen.trans _ za _ ((hport_on_open 0 v h0).1 rfl za hlza).symm
          ((Map.onChosenSide_of_sameFace hsfA).mpr (hb.horigK_in jf).1))
      · obtain ⟨z0, _, hlz0⟩ := flag_of_appearsAround hports1_app (hcs1_ports ▸ hsph1 ▸ h1)
        obtain ⟨za, hsfA, hlza⟩ := (out.rbm.rb.surfRefs k).port_in_faceA v (out.rbm.rb.hcells_node_port _ hk_mem v hvk ⟨z0, hlz0⟩)
        exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ za _ ((hport_on_open 1 v h1).2 rfl za hlza).symm
          ((Map.onChosenSide_of_sameFace hsfA).mpr (hb.horigK_in jf).2))
    · rcases fin2_cases o with rfl | rfl
      · exact hcore0_of_out v hcv (Or.inr ⟨k, (hb.horigK_in jf).1, hvk⟩)
      · exact hcore1_of_out v hcv (Or.inr ⟨k, (hb.horigK_in jf).2, hvk⟩)
  · refine ⟨by rw [htopL0_eq]; exact hΩ1_nd, fun _ h => h, fun v hv => hM2_in_hostV v (htop0_in_M2 v hv),
      hb.hole₁₂.2, by rw [htopL0_eq]; exact hb.hhole₁₂⟩
  · refine ⟨by rw [htopL1_eq]; exact List.nodup_reverse.mpr hΩ2_nd, fun _ h => h, fun v hv => hM2_in_hostV v (htop1_in_M2 v hv),
      hb.hole₂₂.2, by rw [htopL1_eq]; exact hb.hhole₂₂⟩

private theorem planarBand_host_hole_disj {M : NodeMap} {outer : Fin M.F} {Ω : List ℕ}
    {surfCells : List Cell} {surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k]}
    {Γ₁ Γ₂ : List (Fin M.F)}
    (hb : PlanarHostBase outer Ω surfCells surfRefs Γ₁ Γ₂) (topL0 topL1 : List ℕ) :
    let host : Rendition := ⟨hb.M₂, hb.outer₂.1, hb.outCells ++ [⟨topL0, topL0, [], hb.hole₁₂.1⟩, ⟨topL1, topL1, [], hb.hole₂₂.1⟩], 0⟩
    let hole : Fin 2 → Fin host.cells.length := fun o =>
      if o.1 = 0 then ⟨hb.outCells.length, by simp [host]⟩
      else ⟨hb.outCells.length + 1, by simp [host]⟩
    ∀ o₁ o₂ : Fin 2, o₁ ≠ o₂ →
      ∀ (h₁ : host.cells[hole o₁].face < host.map.F) (h₂ : host.cells[hole o₂].face < host.map.F)
        (z₁ z₂ : Fin host.map.F), host.map.SameFace ⟨_, h₁⟩ z₁ → host.map.SameFace ⟨_, h₂⟩ z₂ →
        ¬ host.map.SameVertex z₁ z₂ := by
  let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
  let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
  let host : Rendition := ⟨hb.M₂, hb.outer₂.1, hb.outCells ++ [holeCell0, holeCell1], 0⟩
  let hole : Fin 2 → Fin host.cells.length := fun o =>
    if o.1 = 0 then ⟨hb.outCells.length, by simp [host]⟩
    else ⟨hb.outCells.length + 1, by simp [host]⟩
  have hhost_cells0 : host.cells[hole 0] = holeCell0 := by
    simp only [host, hole, Fin.val_zero, ↓reduceIte, Fin.getElem_fin]
    rw [List.getElem_append_right (le_refl _)]; simp
  have hhost_cells1 : host.cells[hole 1] = holeCell1 := by
    simp only [host, hole, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.getElem_fin]
    rw [List.getElem_append_right (by wr_omega)]; simp
  have hface0 : host.cells[hole 0].face = hb.hole₁₂.1 := congrArg Cell.face hhost_cells0
  have hface1 : host.cells[hole 1].face = hb.hole₂₂.1 := congrArg Cell.face hhost_cells1
  dsimp only
  intro o₁ o₂ hne h₁ h₂ z₁ z₂ hsf₁ hsf₂ hsv
  rcases fin2_cases o₁ with rfl | rfl <;> rcases fin2_cases o₂ with rfl | rfl
  · exact (hne rfl).elim
  · have hf1 : (⟨host.cells[hole 0].face, h₁⟩ : Fin hb.M₂.F) = hb.hole₁₂ := Fin.ext hface0
    have hf2 : (⟨host.cells[hole 1].face, h₂⟩ : Fin hb.M₂.F) = hb.hole₂₂ := Fin.ext hface1
    exact hb.hholes_disj z₁ z₂ (hf1 ▸ hsf₁) (hf2 ▸ hsf₂) hsv
  · have hf1 : (⟨host.cells[hole 1].face, h₁⟩ : Fin hb.M₂.F) = hb.hole₂₂ := Fin.ext hface1
    have hf2 : (⟨host.cells[hole 0].face, h₂⟩ : Fin hb.M₂.F) = hb.hole₁₂ := Fin.ext hface0
    exact hb.hholes_disj z₂ z₁ (hf2 ▸ hsf₂) (hf1 ▸ hsf₁) hsv.symm
  · exact (hne rfl).elim

private theorem planarBand_build_host {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) (R_crop : Fin kR → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out)
    (cs0 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₁ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D1 out.Γ1 (out.Γ2 (BandSphere.top n)))
    (cs1 : CutOpeningSphere S.graph n out.rbm.rb.M_ref out.rbm.rb.f_open₂ out.rbm.rb.outer_ref
      out.rbm.rb.surfCells out.rbm.rb.surfRefs out.D2 out.Γ2 (out.Γ1 (BandSphere.top n)))
    (hcs0_ports : cs0.sph.ports = [out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++
      [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse)
    (hcs1_ports : cs1.sph.ports = [out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++
      [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse)
    (sph : Fin 2 → BandSphere S.graph n) (hsph0 : sph 0 = cs0.sph) (hsph1 : sph 1 = cs1.sph)
    (Vout Eout : Set ℕ)
    (hVout_def : Vout = {v | v ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∧ v ∉ out.Z1 ∧
      v ∉ out.rc.emb.vEmb '' out.rect.V_rect} ∪ {v | v ∈ (sph 0).ports} ∪ {v | v ∈ (sph 1).ports})
    (hEout_def : Eout = {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
      e ∉ out.rc.emb.eEmb '' out.rect.E_rect})
    (hIO_covV : (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∪ (T.outerSubgraph arcChoice out.rc.Γ_g).verts = {v | v < S.graph.n})
    (hIO_disjE : Disjoint (T.innerSubgraph arcChoice out.rc.Γ_g).edges (T.outerSubgraph arcChoice out.rc.Γ_g).edges)
    (hIO_covE : (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice out.rc.Γ_g).edges = {e | e < S.graph.m})
    (hnodes_lt : ∀ v, out.rbm.rb.M_ref.IsNode v → v < S.graph.n)
    (hcells_nd_S : ∀ cl ∈ out.rbm.rb.surfCells, cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧ ∀ v ∈ cl.verts, v < S.graph.n)
    (hcells_edisj_S : ∀ k₁ k₂ : Fin out.rbm.rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ out.rbm.rb.surfCells[k₁].edges → e ∉ out.rbm.rb.surfCells[k₂].edges)
    (hports0_app : out.rbm.rb.M_ref.AppearsAround out.rbm.rb.f_open₁ ([out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++ [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse))
    (hports1_app : out.rbm.rb.M_ref.AppearsAround out.rbm.rb.f_open₂ ([out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++ [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse))
    (hΓ1_on_out2 : ∀ i, ∀ c ∈ out.Γ1 i,
      onChosenSide out.rbm.rb.M_ref.toMap (out.Γ2 (BandSphere.top n)) out.rbm.rb.outer_ref c ∧
      onChosenSide out.rbm.rb.M_ref.toMap (out.Γ2 (BandSphere.top n)) out.rbm.rb.outer_ref (out.rbm.rb.M_ref.t2 c))
    (hΓ2_on_out1 : ∀ i, ∀ c ∈ out.Γ2 i,
      onChosenSide out.rbm.rb.M_ref.toMap (out.Γ1 (BandSphere.top n)) out.rbm.rb.outer_ref c ∧
      onChosenSide out.rbm.rb.M_ref.toMap (out.Γ1 (BandSphere.top n)) out.rbm.rb.outer_ref (out.rbm.rb.M_ref.t2 c))
    (hVout_in_band : ∀ v ∈ Vout, (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) →
      v ∈ (sph 0).ports ∨ v ∈ (sph 1).ports)
    (hM_in_band : ∀ v, (out.rbm.rb.M_ref.IsNode v ∨ ∃ cl ∈ out.rbm.rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) ∧ v ∉ out.Z1)
    (hport_on_open : ∀ (o : Fin 2) (v : ℕ), v ∈ (sph o).ports →
      (o = 0 → ∀ z : Fin out.rbm.rb.M_ref.F, out.rbm.rb.M_ref.lab z = some v →
        out.rbm.rb.M_ref.SameFaceSide (out.Γ1 (BandSphere.top n)) z out.rbm.rb.f_open₁) ∧
      (o = 1 → ∀ z : Fin out.rbm.rb.M_ref.F, out.rbm.rb.M_ref.lab z = some v →
        out.rbm.rb.M_ref.SameFaceSide (out.Γ2 (BandSphere.top n)) z out.rbm.rb.f_open₂)) :
    Nonempty (PlanarBandHostOut S out.Z1 Vout Eout sph) := by
  classical
  let rc := out.rc
  let rect := out.rect
  let rb := out.rbm.rb
  let M := rb.M_ref
  let top : Fin (3 * n + 2) := BandSphere.top n
  have hΓ12_disj_v : ∀ c₁ ∈ out.Γ1 top, ∀ c₂ ∈ out.Γ2 top, ¬ M.SameVertex c₁ c₂ := fun c₁ hc₁ c₂ hc₂ hsv => by
    obtain ⟨v₁, hv₁, hl₁⟩ := ((out.hΓ_props top).2.2.2.2.1 c₁ hc₁).1
    obtain ⟨v₂, hv₂, hl₂⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c₂ hc₂).1
    exact Set.disjoint_left.mp (out.hD12_disj top top) hv₁
      (Option.some.inj (hl₁.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hsv).trans hl₂)) ▸ hv₂)
  obtain ⟨hb⟩ := buildPlanarHostBase rb.hvalid rb.hchi rb.outer_ref rb.houter rb.surfCells rb.surfRefs
    rb.hcells_ord (fun cl hcl => (rb.hcells_nd cl hcl).1)
    (fun k₁ k₂ hne => (rb.hrefs_faces_disj k₁ k₂ hne).1) (fun k => (rb.hrefs_ne_spec k).1)
    (out.Γ1 top) (out.Γ2 top) (out.hΓ_props top).1 (out.hΓ_props top).2.1
    (fun c hc => let ⟨v, _, hl⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1; ⟨v, hl⟩)
    (fun c hc => let ⟨v, _, hl⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1; ⟨v, hl⟩)
    hΓ12_disj_v (hΓ2_on_out1 top) (hΓ1_on_out2 top)
  let topL0 : List ℕ := (sph 0).topList
  let topL1 : List ℕ := (sph 1).topList.reverse
  have htopL0_eq : topL0 = (out.Γ1 top).map fun c => (M.lab c).getD 0 := by rw [show topL0 = (sph 0).topList from rfl, hsph0]; exact cs0.htopList_eq
  have htopL1_eq : topL1 = ((out.Γ2 top).map fun c => (M.lab c).getD 0).reverse := by
    rw [show topL1 = (sph 1).topList.reverse from rfl, hsph1]; exact congrArg List.reverse cs1.htopList_eq
  obtain ⟨_, hΩ1_nd, _, _, hΩ1_mem⟩ := cycle_nodeList_props rb.hvalid (out.hΓ_props top).1
    (fun c hc => let ⟨v, _, hl⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1; ⟨v, hl⟩)
  obtain ⟨_, hΩ2_nd, _, _, hΩ2_mem⟩ := cycle_nodeList_props rb.hvalid (out.hΓ_props top).2.1
    (fun c hc => let ⟨v, _, hl⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1; ⟨v, hl⟩)
  let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
  let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
  let host : Rendition := ⟨hb.M₂, hb.outer₂.1, hb.outCells ++ [holeCell0, holeCell1], 0⟩
  let hole : Fin 2 → Fin host.cells.length := fun o =>
    if o.1 = 0 then ⟨hb.outCells.length, by simp [host]⟩
    else ⟨hb.outCells.length + 1, by simp [host]⟩
  have hhost_cells0 : host.cells[hole 0] = holeCell0 := by
    simp only [host, hole, Fin.val_zero, ↓reduceIte, Fin.getElem_fin]
    rw [List.getElem_append_right (le_refl _)]; simp
  have hhost_cells1 : host.cells[hole 1] = holeCell1 := by
    simp only [host, hole, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.getElem_fin]
    rw [List.getElem_append_right (by wr_omega)]; simp
  have hcore0_of_out : ∀ v, v ∈ (sph 0).coreV →
      ((∃ z : Fin M.F, (onChosenSide M.toMap (out.Γ1 top) rb.outer_ref z ∨ M.OnCycle (out.Γ1 top) z) ∧ M.lab z = some v) ∨
       ∃ k : Fin rb.surfCells.length, onChosenSide M.toMap (out.Γ1 top) rb.outer_ref (rb.surfRefs k).faceA ∧ v ∈ rb.surfCells[k].verts) →
      v ∈ (sph 0).topList := fun v hcv hout => by
    rw [hsph0, cs0.hcoreV_eq] at hcv
    rw [hsph0, cs0.htopList_eq, hΩ1_mem]
    exact planarBand_core_of_out rb.hvalid rb.f_open₁ rb.outer_ref rb.surfCells rb.surfRefs
      rb.hcells_node_port rb.hcells_shared (out.Γ1 top) (out.hΓ_props top).1 (out.hsep top).2.1 v hcv hout
  have hcore1_of_out : ∀ v, v ∈ (sph 1).coreV →
      ((∃ z : Fin M.F, (onChosenSide M.toMap (out.Γ2 top) rb.outer_ref z ∨ M.OnCycle (out.Γ2 top) z) ∧ M.lab z = some v) ∨
       ∃ k : Fin rb.surfCells.length, onChosenSide M.toMap (out.Γ2 top) rb.outer_ref (rb.surfRefs k).faceA ∧ v ∈ rb.surfCells[k].verts) →
      v ∈ (sph 1).topList := fun v hcv hout => by
    rw [hsph1, cs1.hcoreV_eq] at hcv
    rw [hsph1, cs1.htopList_eq, hΩ2_mem]
    exact planarBand_core_of_out rb.hvalid rb.f_open₂ rb.outer_ref rb.surfCells rb.surfRefs
      rb.hcells_node_port rb.hcells_shared (out.Γ2 top) (out.hΓ_props top).2.1 (out.hsep top).2.2.2 v hcv hout
  have hM2_in_hostV : ∀ v, hb.M₂.IsNode v → v ∈ bandHostV S.graph out.Z1 Vout sph := by
    intro v hv
    obtain ⟨z, hz1, hz2, hlz⟩ := (hb.hnode₂ v).mp hv
    refine ⟨hnodes_lt v ⟨z, hlz⟩, (hM_in_band v (Or.inl ⟨z, hlz⟩)).2, ?_, fun o hcv => ?_⟩
    · intro hvOut
      rcases hVout_in_band v hvOut (hM_in_band v (Or.inl ⟨z, hlz⟩)).1 with h0 | h1
      · have hf1 := (hport_on_open 0 v h0).1 rfl z hlz
        rcases hz1 with hs1 | hon1
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ hf1.symm hs1)
        · obtain ⟨w, hw, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid (out.hΓ_props top).1 hon1
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 w hw).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          exact ((extra.hports_off_all top).1 v (hcs0_ports ▸ hsph0 ▸ h0)).1 (hvu.symm ▸ hu)
      · have hf2 := (hport_on_open 1 v h1).2 rfl z hlz
        rcases hz2 with hs2 | hon2
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ hf2.symm hs2)
        · obtain ⟨w, hw, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid (out.hΓ_props top).2.1 hon2
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 w hw).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          exact ((extra.hports_off_all top).2 v (hcs1_ports ▸ hsph1 ▸ h1)).2 (hvu.symm ▸ hu)
    · rcases fin2_cases o with rfl | rfl
      · exact hcore0_of_out v hcv (Or.inl ⟨z, hz1, hlz⟩)
      · exact hcore1_of_out v hcv (Or.inl ⟨z, hz2, hlz⟩)
  have htop0_in_M2 : ∀ v ∈ topL0, hb.M₂.IsNode v := fun v hv => by
    obtain ⟨c, hc, hlc⟩ := (hΩ1_mem v).mp (htopL0_eq ▸ hv)
    exact (hb.hnode₂ v).mpr ⟨c, Or.inr ⟨c, hc, M.toMap.sameEdge_refl c⟩, Or.inl (hΓ1_on_out2 top c hc).1, hlc⟩
  have htop1_in_M2 : ∀ v ∈ topL1, hb.M₂.IsNode v := fun v hv => by
    obtain ⟨c, hc, hlc⟩ := (hΩ2_mem v).mp (List.mem_reverse.mp (htopL1_eq ▸ hv))
    exact (hb.hnode₂ v).mpr ⟨c, Or.inl (hΓ2_on_out1 top c hc).1, Or.inr ⟨c, hc, M.toMap.sameEdge_refl c⟩, hlc⟩
  have hcell_props_host : ∀ cl ∈ host.cells,
      cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧
      (∀ v ∈ cl.verts, v ∈ bandHostV S.graph out.Z1 Vout sph) ∧
      ∃ h : cl.face < host.map.F, host.map.AppearsAround ⟨cl.face, h⟩ cl.ports :=
    planarBand_host_cell_props T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards
      out cs0 cs1 hcs0_ports hcs1_ports sph hsph0 hsph1 Vout hcells_nd_S hports0_app hports1_app
      hVout_in_band hM_in_band hport_on_open hb topL0 topL1 htopL0_eq htopL1_eq hΩ1_nd hΩ2_nd
      htop0_in_M2 htop1_in_M2 hM2_in_hostV hcore0_of_out hcore1_of_out
  have hhost_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph out.Z1 Vout sph)
      (bandHostE S.graph out.Z1 Eout sph) S.sites :=
    planarBand_host_edges_and_rend T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards
      out cs0 cs1 sph hsph0 hsph1 Vout Eout hVout_def hEout_def
      hIO_covV hIO_disjE hIO_covE hcells_edisj_S hM_in_band hb topL0 topL1
      htop0_in_M2 htop1_in_M2 hM2_in_hostV hcell_props_host (fun _ h => h) (fun _ h => List.mem_reverse.mpr h)
  exact ⟨{
    host := host, hole := hole, host_rend := hhost_rend
    host_euler := hb.hχ₂
    host_orient := Map.isOrientable_of_eulerChar_eq_two hb.hM₂.1 hb.hχ₂
    hole_inj := fun o₁ o₂ h => by
      rcases fin2_cases o₁ with rfl | rfl <;> rcases fin2_cases o₂ with rfl | rfl
      · rfl
      · exfalso; have := congrArg Fin.val h; simp [hole] at this
      · exfalso; have := congrArg Fin.val h; simp [hole] at this
      · rfl
    hole_disj := planarBand_host_hole_disj hb topL0 topL1
    host_ordinary := fun i hi => by
      have hilt : i.1 < hb.outCells.length := by
        have hlen : i.1 < hb.outCells.length + 2 := by simpa [host] using i.2
        by_contra hge
        by_cases h0 : i.1 = hb.outCells.length
        · exact hi 0 (Fin.ext (by simp [hole, h0]))
        · exact hi 1 (Fin.ext (by simp [hole]; wr_omega))
      have hci : host.cells[i] = hb.outCells[i.1]'hilt := by
        simp only [Fin.getElem_fin, host]; exact List.getElem_append_left hilt
      dsimp only [Cell.IsOrdinary]
      rw [hci, list_getElem_fin_eq hb.outCells i.1 hilt, hb.hout_ports ⟨i.1, hilt⟩]
      exact rb.hcells_ord _ (list_getElem_fin_mem _ _)
    rev := fun o => o.1 != 0
    hrev0 := rfl, hrev1 := rfl
    hole_ports := fun o => by
      rcases fin2_cases o with rfl | rfl
      · simp [hhost_cells0, holeCell0, topL0]
      · simp [hhost_cells1, holeCell1, topL1]
    hole_verts := fun o => by
      rcases fin2_cases o with rfl | rfl
      · simp [hhost_cells0, holeCell0]
      · simp [hhost_cells1, holeCell1]
    hole_edges := fun o => by
      rcases fin2_cases o with rfl | rfl
      · simp [hhost_cells0, holeCell0]
      · simp [hhost_cells1, holeCell1] }⟩

private theorem planarBand_top_disj_aux {G : Graph} {n : ℕ} {M : NodeMap}
    (hM : M.IsValid) (_hχ : M.eulerChar = 2) (fOpen₁ fOpen₂ fOut : Fin M.F)
    (surfCells : List Cell) (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M surfCells[k])
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (D1 D2 : Fin (3 * n + 2) → Cycle) (Γ1 Γ2 : Fin (3 * n + 2) → List (Fin M.F))
    (hD1_cyc : (D1 (BandSphere.top n)).IsCycleIn G) (hD2_cyc : (D2 (BandSphere.top n)).IsCycleIn G)
    (hD1_cov : ∀ e ∈ (D1 (BandSphere.top n)).edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hD2_cov : ∀ e ∈ (D2 (BandSphere.top n)).edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    (hD12_disj : Disjoint {v | v ∈ (D1 (BandSphere.top n)).verts} {v | v ∈ (D2 (BandSphere.top n)).verts})
    (hΓ1_cyc : M.IsCycle (Γ1 (BandSphere.top n))) (hΓ2_cyc : M.IsCycle (Γ2 (BandSphere.top n)))
    (hΓ1_lab : ∀ c ∈ Γ1 (BandSphere.top n), ∃ v ∈ (D1 (BandSphere.top n)).verts, M.lab c = some v)
    (hΓ2_lab : ∀ c ∈ Γ2 (BandSphere.top n), ∃ v ∈ (D2 (BandSphere.top n)).verts, M.lab c = some v)
    (hΓ1_nodes : ∀ v, (∃ c ∈ Γ1 (BandSphere.top n), M.lab c = some v) ↔ v ∈ (D1 (BandSphere.top n)).verts ∧ M.IsNode v)
    (hΓ2_nodes : ∀ v, (∃ c ∈ Γ2 (BandSphere.top n), M.lab c = some v) ↔ v ∈ (D2 (BandSphere.top n)).verts ∧ M.IsNode v)
    (hsep1 : ¬ M.SameFaceSide (Γ1 (BandSphere.top n)) fOpen₁ fOut)
    (hsep2 : ¬ M.SameFaceSide (Γ2 (BandSphere.top n)) fOpen₂ fOut)
    (hmut1 : ∀ z, M.SameFaceSide (Γ2 (BandSphere.top n)) z fOpen₂ → M.SameFaceSide (Γ1 (BandSphere.top n)) z fOut)
    (hmut2 : ∀ z, M.SameFaceSide (Γ1 (BandSphere.top n)) z fOpen₁ →
      M.SameFaceSide (Γ2 (BandSphere.top n)) z fOut ∧ ¬ M.SameFaceSide (Γ2 (BandSphere.top n)) z fOpen₂)
    (hΓ1_on_out2 : ∀ c ∈ Γ1 (BandSphere.top n), onChosenSide M.toMap (Γ2 (BandSphere.top n)) fOut c)
    (hΓ2_on_out1 : ∀ c ∈ Γ2 (BandSphere.top n), onChosenSide M.toMap (Γ1 (BandSphere.top n)) fOut c)
    (cs0 : CutOpeningSphere G n M fOpen₁ fOut surfCells surfRefs D1 Γ1 (Γ2 (BandSphere.top n)))
    (cs1 : CutOpeningSphere G n M fOpen₂ fOut surfCells surfRefs D2 Γ2 (Γ1 (BandSphere.top n))) :
    Disjoint (cs0.sph.insideV (BandSphere.top n)) (cs1.sph.insideV (BandSphere.top n)) := by
  let top := BandSphere.top n
  rw [Set.disjoint_left, cs0.hinsideV_eq top, cs1.hinsideV_eq top]
  intro v hv0 hv1
  have hv_in1_to_flag : (∃ z : Fin M.F, M.SameFaceSide (Γ1 top) z fOpen₁ ∧ M.lab z = some v) ∨
      (∃ c ∈ Γ1 top, M.lab c = some v) ∨
      (¬ M.IsNode v ∧ ∃ k : Fin surfCells.length, M.SameFaceSide (Γ1 top) (surfRefs k).faceA fOpen₁ ∧ v ∈ surfCells[k].verts) ∨
      (¬ M.IsNode v ∧ v ∈ (D1 top).verts) := by
    rcases hv0 with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD
    · exact Or.inl ⟨z, hz, hlz⟩
    · by_cases hn : M.IsNode v
      · obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v (hcell_np _ (List.getElem_mem k.2) v hvk hn)
        exact Or.inl ⟨za, (Map.onChosenSide_of_sameFace hsfA).mpr hk, hlza⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hn, k, hk, hvk⟩))
    · by_cases hn : M.IsNode v
      · exact Or.inr (Or.inl ((hΓ1_nodes v).mpr ⟨hvD, hn⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hn, hvD⟩))
  have hv_in2_to_flag : (∃ z : Fin M.F, M.SameFaceSide (Γ2 top) z fOpen₂ ∧ M.lab z = some v) ∨
      (∃ c ∈ Γ2 top, M.lab c = some v) ∨
      (¬ M.IsNode v ∧ ∃ k : Fin surfCells.length, M.SameFaceSide (Γ2 top) (surfRefs k).faceA fOpen₂ ∧ v ∈ surfCells[k].verts) ∨
      (¬ M.IsNode v ∧ v ∈ (D2 top).verts) := by
    rcases hv1 with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD
    · exact Or.inl ⟨z, hz, hlz⟩
    · by_cases hn : M.IsNode v
      · obtain ⟨za, hsfA, hlza⟩ := (surfRefs k).port_in_faceA v (hcell_np _ (List.getElem_mem k.2) v hvk hn)
        exact Or.inl ⟨za, (Map.onChosenSide_of_sameFace hsfA).mpr hk, hlza⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hn, k, hk, hvk⟩))
    · by_cases hn : M.IsNode v
      · exact Or.inr (Or.inl ((hΓ2_nodes v).mpr ⟨hvD, hn⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hn, hvD⟩))
  have hflag_contr : ∀ z₁ z₂ : Fin M.F, M.lab z₁ = some v → M.lab z₂ = some v →
      (M.SameFaceSide (Γ1 top) z₁ fOpen₁ ∨ z₁ ∈ Γ1 top) →
      (M.SameFaceSide (Γ2 top) z₂ fOpen₂ ∨ z₂ ∈ Γ2 top) → False := by
    intro z₁ z₂ hl1 hl2 h1 h2
    have hsv := hM.2.2 z₁ z₂ v hl1 hl2
    have hz1_out2 : M.SameFaceSide (Γ2 top) z₁ fOut := h1.elim (fun hf => (hmut2 z₁ hf).1) (hΓ1_on_out2 z₁)
    have hz2_out1 : M.SameFaceSide (Γ1 top) z₂ fOut := h2.elim (hmut1 z₂) (hΓ2_on_out1 z₂)
    by_cases hvD2 : v ∈ (D2 top).verts
    · have hv_notD1 : v ∉ (D1 top).verts := fun hvD1 => Set.disjoint_left.mp hD12_disj hvD1 hvD2
      have hmiss1 : ∀ c ∈ Γ1 top, M.lab c ≠ some v := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := hΓ1_lab c hc
        exact hv_notD1 (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      rcases h1 with hf | hc
      · exact hsep1 (Relation.EqvGen.trans _ z₁ _ hf.symm
          (Relation.EqvGen.trans _ z₂ _ (sameFaceSide_of_sameVertex_not_on_sph hM hΓ1_cyc hmiss1 hl1 hsv) hz2_out1))
      · exact hmiss1 z₁ hc hl1
    · have hmiss2 : ∀ c ∈ Γ2 top, M.lab c ≠ some v := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := hΓ2_lab c hc
        exact hvD2 (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      rcases h2 with hf | hc
      · exact hsep2 (Relation.EqvGen.trans _ z₂ _ hf.symm
          (Relation.EqvGen.trans _ z₁ _ (sameFaceSide_of_sameVertex_not_on_sph hM hΓ2_cyc hmiss2 hl2 hsv.symm) hz1_out2))
      · exact hmiss2 z₂ hc hl2
  have hD1_cell_out2 : ∀ w ∈ (D1 top).verts, ¬ M.IsNode w →
      ∃ k : Fin surfCells.length, w ∈ surfCells[k].verts ∧ M.SameFaceSide (Γ2 top) (surfRefs k).faceA fOut := by
    intro w hwD hnn
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hwD
    have he_lt : idx < (D1 top).edges.length := hD1_cyc.2.1.symm ▸ hidx
    obtain ⟨k, hk⟩ := hD1_cov _ (List.getElem_mem he_lt)
    obtain ⟨he_m, hJD⟩ := hD1_cyc.2.2.2.2.2 ⟨idx, he_lt⟩
    obtain ⟨he_m', h1v, h2v⟩ := hcell_edges _ (List.getElem_mem k.2) _ hk
    rw [List.getD_eq_getElem _ _ hidx] at hJD
    have hwk : (D1 top).verts[idx]'hidx ∈ surfCells[k].verts := by
      have : G.edge ⟨_, he_m'⟩ = G.edge ⟨_, he_m⟩ := rfl
      rw [this] at h1v h2v; rcases hJD with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1v; exact h2 ▸ h2v
    have he_cs : (D1 top).edges[idx]'he_lt ∈ (cs0.sph.D top).edges := by rw [cs0.hD_eq]; exact List.getElem_mem he_lt
    obtain ⟨j, hj⟩ := cs0.sph.D_cov top _ he_cs
    obtain ⟨k', hk'A, _, _, _, heeq⟩ := cs0.hcell_sub _ (List.getElem_mem j.2)
    have hkk' : k = k' := by by_contra hne; exact hcell_edisj k k' hne _ hk (heeq ▸ hj)
    exact ⟨k, hwk, hkk' ▸ hk'A⟩
  have hD2_cell_out1 : ∀ w ∈ (D2 top).verts, ¬ M.IsNode w →
      ∃ k : Fin surfCells.length, w ∈ surfCells[k].verts ∧ M.SameFaceSide (Γ1 top) (surfRefs k).faceA fOut := by
    intro w hwD hnn
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hwD
    have he_lt : idx < (D2 top).edges.length := hD2_cyc.2.1.symm ▸ hidx
    obtain ⟨k, hk⟩ := hD2_cov _ (List.getElem_mem he_lt)
    obtain ⟨he_m, hJD⟩ := hD2_cyc.2.2.2.2.2 ⟨idx, he_lt⟩
    obtain ⟨he_m', h1v, h2v⟩ := hcell_edges _ (List.getElem_mem k.2) _ hk
    rw [List.getD_eq_getElem _ _ hidx] at hJD
    have hwk : (D2 top).verts[idx]'hidx ∈ surfCells[k].verts := by
      have : G.edge ⟨_, he_m'⟩ = G.edge ⟨_, he_m⟩ := rfl
      rw [this] at h1v h2v; rcases hJD with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1v; exact h2 ▸ h2v
    have he_cs : (D2 top).edges[idx]'he_lt ∈ (cs1.sph.D top).edges := by rw [cs1.hD_eq]; exact List.getElem_mem he_lt
    obtain ⟨j, hj⟩ := cs1.sph.D_cov top _ he_cs
    obtain ⟨k', hk'A, _, _, _, heeq⟩ := cs1.hcell_sub _ (List.getElem_mem j.2)
    have hkk' : k = k' := by by_contra hne; exact hcell_edisj k k' hne _ hk (heeq ▸ hj)
    exact ⟨k, hwk, hkk' ▸ hk'A⟩
  rcases hv_in1_to_flag with ⟨z₁, hz1, hl1⟩ | ⟨c₁, hc1, hl1⟩ | ⟨hnn, k₁, hk1, hvk1⟩ | ⟨hnn, hvD1⟩
  · rcases hv_in2_to_flag with ⟨z₂, hz2, hl2⟩ | ⟨c₂, hc2, hl2⟩ | ⟨hnn, _⟩ | ⟨hnn, _⟩
    · exact hflag_contr z₁ z₂ hl1 hl2 (Or.inl hz1) (Or.inl hz2)
    · exact hflag_contr z₁ c₂ hl1 hl2 (Or.inl hz1) (Or.inr hc2)
    · exact hnn ⟨z₁, hl1⟩
    · exact hnn ⟨z₁, hl1⟩
  · rcases hv_in2_to_flag with ⟨z₂, hz2, hl2⟩ | ⟨c₂, hc2, hl2⟩ | ⟨hnn, _⟩ | ⟨hnn, _⟩
    · exact hflag_contr c₁ z₂ hl1 hl2 (Or.inr hc1) (Or.inl hz2)
    · exact hflag_contr c₁ c₂ hl1 hl2 (Or.inr hc1) (Or.inr hc2)
    · exact hnn ⟨c₁, hl1⟩
    · exact hnn ⟨c₁, hl1⟩
  · rcases hv_in2_to_flag with ⟨z₂, _, hl2⟩ | ⟨c₂, _, hl2⟩ | ⟨_, k₂, hk2, hvk2⟩ | ⟨_, hvD2⟩
    · exact hnn ⟨z₂, hl2⟩
    · exact hnn ⟨c₂, hl2⟩
    · have heq : k₁ = k₂ := by by_contra hne; exact hnn (hcell_sh k₁ k₂ hne v hvk1 hvk2)
      subst heq; exact (hmut2 _ hk1).2 hk2
    · obtain ⟨k₂, hvk2, hk2_out1⟩ := hD2_cell_out1 v hvD2 hnn
      have heq : k₁ = k₂ := by by_contra hne; exact hnn (hcell_sh k₁ k₂ hne v hvk1 hvk2)
      subst heq; exact hsep1 (Relation.EqvGen.trans _ _ _ hk1.symm hk2_out1)
  · rcases hv_in2_to_flag with ⟨z₂, _, hl2⟩ | ⟨c₂, _, hl2⟩ | ⟨_, k₂, hk2, hvk2⟩ | ⟨_, hvD2⟩
    · exact hnn ⟨z₂, hl2⟩
    · exact hnn ⟨c₂, hl2⟩
    · obtain ⟨k₁, hvk1, hk1_out2⟩ := hD1_cell_out2 v hvD1 hnn
      have heq : k₁ = k₂ := by by_contra hne; exact hnn (hcell_sh k₁ k₂ hne v hvk1 hvk2)
      subst heq; exact hsep2 (Relation.EqvGen.trans _ _ _ hk2.symm hk1_out2)
    · exact Set.disjoint_left.mp hD12_disj hvD1 hvD2

/-! ## 3. Full planar sphere & host bundle from `PlanarBandStepOutput` + `PlanarBandStepExtra` -/

public section PlanarBundle

/-- Bundled traced spheres `sph 0, sph 1`, outstanding graph `(Vout, Eout)`, and two-hole host
rendition `host` built from `PlanarBandStepOutput` and `PlanarBandStepExtra`. -/
structure PlanarBandSphereBundle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (_extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out) where
  Vout : Set ℕ
  Eout : Set ℕ
  sph : Fin 2 → BandSphere S.graph n
  hVout_def : Vout =
    {v | v ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∧ v ∉ out.Z1 ∧
      v ∉ out.rc.emb.vEmb '' out.rect.V_rect} ∪
    {v | v ∈ (sph 0).ports} ∪ {v | v ∈ (sph 1).ports}
  hEout_def : Eout =
    {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
      e ∉ out.rc.emb.eEmb '' out.rect.E_rect}
  hD0_eq : (sph 0).D = out.D1
  hD1_eq : (sph 1).D = out.D2
  hports0_eq : (sph 0).ports =
    [out.rc.emb.vEmb out.rect.xR] ++ out.rect.inR.map out.rc.emb.vEmb ++
    [out.rc.emb.vEmb out.rect.yR] ++ out.inG1.reverse
  hports1_eq : (sph 1).ports =
    [out.rc.emb.vEmb out.rect.y1] ++ out.rect.inL.map out.rc.emb.vEmb ++
    [out.rc.emb.vEmb out.rect.x1] ++ out.inG2.reverse
  Vout_sub : ∀ v ∈ Vout, v < S.graph.n ∧ v ∉ out.Z1
  Eout_sub : ∀ e ∈ Eout, ∃ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ Vout ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vout
  contact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 →
    (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 → e ∉ Eout →
    ((S.graph.edge ⟨e, h⟩).1 ∈ Vout → ∃ o : Fin 2, (S.graph.edge ⟨e, h⟩).1 ∈ (sph o).ports) ∧
    ((S.graph.edge ⟨e, h⟩).2 ∈ Vout → ∃ o : Fin 2, (S.graph.edge ⟨e, h⟩).2 ∈ (sph o).ports)
  ports_Vout : ∀ o : Fin 2, ∀ v ∈ (sph o).ports, v ∈ Vout
  sph_Z : ∀ o : Fin 2, (∀ v, (sph o).M.IsNode v → v ∉ out.Z1) ∧
    ∀ c ∈ (sph o).cells, ∀ v ∈ c.verts, v ∉ out.Z1
  cells_Eout : ∀ o : Fin 2, ∀ c ∈ (sph o).cells, ∀ e ∈ c.edges, e ∉ Eout
  Vout_meet : ∀ o : Fin 2, ∀ v ∈ Vout,
    ((sph o).M.IsNode v ∨ ∃ c ∈ (sph o).cells, v ∈ c.verts) → v ∈ (sph o).ports
  sites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ ∀ o : Fin 2, v ∉ (sph o).insideV (BandSphere.top n)
  top_disj : ∀ o o' : Fin 2, o ≠ o' →
    Disjoint ((sph o).insideV (BandSphere.top n)) ((sph o').insideV (BandSphere.top n))
  foreign : ∀ o o' : Fin 2, o ≠ o' → ∀ v ∈ (sph o').insideV ⟨3 * n, by wr_omega⟩,
    ¬ (sph o).M.IsNode v ∧ ∀ c ∈ (sph o).cells, v ∉ c.verts
  enclose : ∀ o (i : Fin (3 * n + 2)) (_hi : i.1 < 3 * n),
    (∀ v ∈ (sph o).insideV i,
      v ∈ (T.ringInner hR arcChoice hN
        ⟨(c + Wall.lemma106L p + 1) + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
    ∀ e ∈ (sph o).insideE i,
      e ∈ (T.ringInner hR arcChoice hN
        ⟨(c + Wall.lemma106L p + 1) + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).edges
  enclose_out :
    (∀ v ∈ Vout, v ∈ (T.ringInner hR arcChoice hN
      ⟨(c + Wall.lemma106L p + 1) + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
    ∀ e ∈ Eout, e ∈ (T.ringInner hR arcChoice hN
      ⟨(c + Wall.lemma106L p + 1) + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).edges
  hsite_enter : ∀ (o : Fin 2) (v : ℕ), v ∈ S.sites →
    (sph o).M.IsNode v ∧ ∃ z : Fin (sph o).M.F, (sph o).M.lab z = some v ∧
      (sph o).M.SameFaceSide ((sph o).Γ (BandSphere.top n)) z (sph o).fOut
  hpath_miss_top : ∀ (o : Fin 2) (P : Path),
    P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
    P.first ∈ S.sites →
    (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∨ e ∈ out.rc.emb.eEmb '' out.rect.E_rect) →
    Disjoint {v | v ∈ P.verts} {v | v ∈ ((sph o).D (BandSphere.top n)).verts} →
    (∀ v ∈ P.verts, v ∉ (sph o).insideV (BandSphere.top n)) ∧
    (∀ o' : Fin 2, o' ≠ o → ∀ e ∈ P.edges, ∃ k : Fin (sph o').cells.length, e ∈ (sph o').cells[k].edges)
  hpath_in_lvl0 : ∀ (o : Fin 2) (P : Path),
    P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
    2 ≤ P.verts.length →
    P.first ∈ (sph o).ports →
    (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).edges ∨ e ∈ out.rc.emb.eEmb '' out.rect.E_rect) →
    Disjoint {v | v ∈ P.verts} {v | v ∈ ((sph o).D ⟨0, by wr_omega⟩).verts} →
    ∀ v ∈ P.verts, v ∈ (sph o).insideV ⟨0, by wr_omega⟩
  hnode_Og_iff : ∀ (o : Fin 2) (v : ℕ),
    v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts →
    v ∈ ((sph o).D (BandSphere.top n)).verts →
    (R.map.IsNode v ↔ (sph o).M.IsNode v) ∧ (out.rbm.rb.M_ref.IsNode v ↔ (sph o).M.IsNode v)
  htopList0_eq : (sph 0).topList = (out.Γ1 (BandSphere.top n)).map fun c => (out.rbm.rb.M_ref.lab c).getD 0
  htopList1_eq : (sph 1).topList = (out.Γ2 (BandSphere.top n)).map fun c => (out.rbm.rb.M_ref.lab c).getD 0
  host : Rendition
  hole : Fin 2 → Fin host.cells.length
  host_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph out.Z1 Vout sph)
    (bandHostE S.graph out.Z1 Eout sph) S.sites
  host_euler : host.map.eulerChar = 2
  host_orient : host.map.IsOrientable
  hole_inj : Function.Injective hole
  hole_disj : ∀ o₁ o₂ : Fin 2, o₁ ≠ o₂ →
    ∀ (h₁ : host.cells[hole o₁].face < host.map.F) (h₂ : host.cells[hole o₂].face < host.map.F)
      (z₁ z₂ : Fin host.map.F), host.map.SameFace ⟨_, h₁⟩ z₁ → host.map.SameFace ⟨_, h₂⟩ z₂ →
      ¬ host.map.SameVertex z₁ z₂
  host_ordinary : ∀ i : Fin host.cells.length, (∀ o : Fin 2, i ≠ hole o) → host.cells[i].IsOrdinary
  rev : Fin 2 → Bool
  hrev0 : rev 0 = false
  hrev1 : rev 1 = true
  hole_ports : ∀ o : Fin 2, host.cells[hole o].ports =
    if rev o then (sph o).topList.reverse else (sph o).topList
  hole_verts : ∀ o : Fin 2, host.cells[hole o].verts = host.cells[hole o].ports
  hole_edges : ∀ o : Fin 2, host.cells[hole o].edges = []

/-- Assembles `PlanarBandSphereBundle` from `PlanarBandStepOutput` and `PlanarBandStepExtra`. -/
theorem buildPlanarBandSphereBundle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g1 g2 kR : ℕ} (P_paths : Fin mP → Path) (radX₀ radY₀ : Fin mP → Path)
    (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (R_crop : Fin kR → Path) (guards : List Path)
    (out : PlanarBandStepOutput T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards)
    (extra : PlanarBandStepExtra T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out) :
    Nonempty (PlanarBandSphereBundle T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards out extra) := by
  classical
  let g : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_val : g.1 = c + Wall.lemma106L p + 1 := rfl
  let rc := out.rc
  let rect := out.rect
  let rb := out.rbm.rb
  let M := rb.M_ref
  let top : Fin (3 * n + 2) := BandSphere.top n
  have htop_val : top.1 = 3 * n + 1 := rfl
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨hI_sub, hO_sub, hIO_inter, hIO_covV, hIO_disjE, hIO_covE, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hcells_edges_S : ∀ cl ∈ rb.surfCells, ∀ e ∈ cl.edges,
      ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∈ cl.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ cl.verts :=
    fun cl hcl e he => let ⟨hlt, _, h1, h2⟩ := rb.hcells_edges cl hcl e he; ⟨hlt, h1, h2⟩
  have hcells_edisj_S : ∀ k₁ k₂ : Fin rb.surfCells.length, k₁ ≠ k₂ →
      ∀ e, e ∈ rb.surfCells[k₁].edges → e ∉ rb.surfCells[k₂].edges := fun k₁ k₂ hne e h1 h2 => by
    obtain ⟨_, he_or, _, _⟩ := rb.hcells_edges _ (List.getElem_mem k₁.2) e h1
    obtain ⟨k, _, huniq⟩ := rb.hcells_cov e he_or
    exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
  have hnodes_lt : ∀ v, M.IsNode v → v < S.graph.n := fun v hv => by
    rcases (rb.hnodes v).mp hv with h1 | ⟨u, hu, rfl⟩
    · exact hO_sub.1 _ (rc.hM_out_nodes v h1)
    · exact rc.emb.hv_lt u (out.st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1
  have hcells_nd_S : ∀ cl ∈ rb.surfCells,
      cl.ports.Nodup ∧ (∀ v ∈ cl.ports, v ∈ cl.verts) ∧ ∀ v ∈ cl.verts, v < S.graph.n := fun cl hcl => by
    obtain ⟨hnd, hps⟩ := rb.hcells_nd cl hcl
    refine ⟨hnd, hps, fun v hv => ?_⟩
    rcases rb.hcells_verts_sub cl hcl v hv with hO | ⟨u, hu, rfl⟩
    · exact hO_sub.1 v hO
    · exact rc.emb.hv_lt u (out.st.hV_sub (rect.hV_sub_st hu)).1
  -- Opening terminal lists:
  let ports0 : List ℕ := [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ out.inG1.reverse
  let ports1 : List ℕ := [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ out.inG2.reverse
  have hsimple_face_nd : ∀ (f : Fin M.F) (ps : List ℕ), M.IsSimpleFace f → M.faceLabs f = ps.map some → ps.Nodup := by
    intro f ps hsf hl
    have hlen : M.faceLength f = ps.length := by
      have := congrArg List.length hl; simpa [NodeMap.faceLabs, Map.faceFlags] using this
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < M.faceLength f := hlen.symm ▸ i.2
    have hj : j.1 < M.faceLength f := hlen.symm ▸ j.2
    have hgi : M.lab (M.faceStep^[i.1] f) = some (ps[i.1]'i.2) := by
      have := congrArg (fun l => l[i.1]?) hl
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
        dite_eq_left, hi, List.getElem?_eq_getElem i.2, Option.map_some] at this
      exact Option.some.inj this
    have hgj : M.lab (M.faceStep^[j.1] f) = some (ps[j.1]'j.2) := by
      have := congrArg (fun l => l[j.1]?) hl
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
        dite_eq_left, hj, List.getElem?_eq_getElem j.2, Option.map_some] at this
      exact Option.some.inj this
    have hgj' : M.lab (M.faceStep^[j.1] f) = some (ps[i.1]'i.2) := by rw [hgj]; congr 1; exact hij.symm
    have hsv : M.toMap.SameVertex (M.toMap.faceStep^[i.1] f) (M.toMap.faceStep^[j.1] f) :=
      rb.hvalid.2.2 _ _ (ps[i.1]'i.2) hgi hgj'
    have hfin_eq : (⟨i.1, hi⟩ : Fin (M.toMap.faceLength f)) = ⟨j.1, hj⟩ := hsf.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hsv
    exact Fin.ext (Fin.mk.inj hfin_eq)
  have hports0_nd : ports0.Nodup := hsimple_face_nd rb.f_open₁ ports0 rb.hsop1 rb.hlop1
  have hports1_nd : ports1.Nodup := hsimple_face_nd rb.f_open₂ ports1 rb.hsop2 rb.hlop2
  have hports0_app : M.AppearsAround rb.f_open₁ ports0 := NodeMap.appearsAround_of_faceLabs rb.hlop1
  have hports1_app : M.AppearsAround rb.f_open₂ ports1 := NodeMap.appearsAround_of_faceLabs rb.hlop2
  -- Cycle-on-other-side facts from `out.hmutual` and `out.hsep`:
  have hΓ1_on_out2 : ∀ i, ∀ c ∈ out.Γ1 i,
      onChosenSide M.toMap (out.Γ2 top) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ2 top) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have h1 : onChosenSide M.toMap (out.Γ2 top) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1 (out.hsep top).2.2.2 c with hf | ho
      · have hc_out1 := (out.hmutual i top).1 c hf
        -- `c ∈ Γ1 i` has `c` on `outer_ref` side of `Γ1 i`, while `M.t2 c` is on the other side:
        have hnot_on2 : ¬ M.OnCycle (out.Γ2 top) c := fun ⟨d, hd, hse⟩ => by
          obtain ⟨v1, hv1, hl1⟩ := ((out.hΓ_props i).2.2.2.2.1 c hc).1
          obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props top).2.2.2.2.2.1 d hd
          rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
          · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
          · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
          · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1)
          · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
            exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
        have ht2_f : M.SameFaceSide (out.Γ2 top) (M.t2 c) rb.f_open₂ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) hf
        have ht2_out1 := (out.hmutual i top).1 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props i).1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out1.1 ht2_out1.1.symm)).elim
      · exact ho
    have hnot_on2 : ¬ M.OnCycle (out.Γ2 top) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v1, hv1, hl1⟩ := ((out.hΓ_props i).2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props top).2.2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
      · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
      · exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1)
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj i top) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) h1⟩
  have hΓ2_on_out1 : ∀ i, ∀ c ∈ out.Γ2 i,
      onChosenSide M.toMap (out.Γ1 top) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ1 top) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on1 : ¬ M.OnCycle (out.Γ1 top) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v2, hv2, hl2⟩ := ((out.hΓ_props i).2.2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props top).2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ hlu1)) ▸ hu1) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ hlu2)) ▸ hu2) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1) hv2
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj top i) (Option.some.inj (hl2.symm.trans (h ▸ hlt)) ▸ hu2) hv2
    have h1 : onChosenSide M.toMap (out.Γ1 top) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props top).1 (out.hsep top).2.1 c with hf | ho
      · have hc_out2 := (out.hmutual top i).2 c hf
        have ht2_f : M.SameFaceSide (out.Γ1 top) (M.t2 c) rb.f_open₁ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) hf
        have ht2_out2 := (out.hmutual top i).2 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props i).2.1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out2.1 ht2_out2.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) h1⟩
  have hΓ2top_on_out1i : ∀ i, ∀ c ∈ out.Γ2 top,
      onChosenSide M.toMap (out.Γ1 i) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ1 i) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on1 : ¬ M.OnCycle (out.Γ1 i) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v2, hv2, hl2⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props i).2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ hlu1)) ▸ hu1) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ hlu2)) ▸ hu2) hv2
      · exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1) hv2
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj i top) (Option.some.inj (hl2.symm.trans (h ▸ hlt)) ▸ hu2) hv2
    have h1 : onChosenSide M.toMap (out.Γ1 i) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props i).1 (out.hsep i).2.1 c with hf | ho
      · have hc_out2 := (out.hmutual i top).2 c hf
        have ht2_f : M.SameFaceSide (out.Γ1 i) (M.t2 c) rb.f_open₁ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) hf
        have ht2_out2 := (out.hmutual i top).2 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props top).2.1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out2.1 ht2_out2.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on1⟩))) h1⟩
  have hΓ1top_on_out2i : ∀ i, ∀ c ∈ out.Γ1 top,
      onChosenSide M.toMap (out.Γ2 i) rb.outer_ref c ∧
      onChosenSide M.toMap (out.Γ2 i) rb.outer_ref (M.t2 c) := by
    intro i c hc
    have hnot_on2 : ¬ M.OnCycle (out.Γ2 i) c := fun ⟨d, hd, hse⟩ => by
      obtain ⟨v1, hv1, hl1⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1
      obtain ⟨⟨u1, hu1, hlu1⟩, ⟨u2, hu2, hlu2⟩⟩ := (out.hΓ_props i).2.2.2.2.2.1 d hd
      rcases (M.toMap.sameEdge_iff rb.hvalid.1).mp hse with h | h | h | h
      · exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu1)) ▸ hu1)
      · exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlu2)) ▸ hu2)
      · exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ (rb.hvalid.2.1 d).2.trans hlu1)) ▸ hu1)
      · have hlt : M.lab (M.t0 (M.t2 d)) = some u2 := by rw [rb.hvalid.1.t0_t2, (rb.hvalid.2.1 _).2]; exact hlu2
        exact Set.disjoint_left.mp (out.hD12_disj top i) hv1 (Option.some.inj (hl1.symm.trans (h ▸ hlt)) ▸ hu2)
    have h1 : onChosenSide M.toMap (out.Γ2 i) rb.outer_ref c := by
      rcases two_sides_of_sep_sph rb.hvalid.1 rb.hchi (out.hΓ_props i).2.1 (out.hsep i).2.2.2 c with hf | ho
      · have hc_out1 := (out.hmutual top i).1 c hf
        have ht2_f : M.SameFaceSide (out.Γ2 i) (M.t2 c) rb.f_open₂ :=
          Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) hf
        have ht2_out1 := (out.hmutual top i).1 (M.t2 c) ht2_f
        have hopp := (M.toMap.cycle_two_sides rb.hvalid.1 rb.hchi (out.hΓ_props top).1).2.1 c hc
        exact (hopp (Relation.EqvGen.trans _ rb.outer_ref _ hc_out1.1 ht2_out1.1.symm)).elim
      · exact ho
    exact ⟨h1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on2⟩))) h1⟩
  -- Build the two opening spheres `cs0, cs1`:
  obtain ⟨cs0, hcs0_ports⟩ := cutPlanarOpeningSphere rb.hvalid rb.hchi rb.f_open₁ rb.outer_ref
    hnodes_lt rb.surfCells rb.surfRefs rb.hcells_ord hcells_nd_S rb.hrefs_faces_disj
    (fun k => ⟨(rb.hrefs_ne_spec k).2.2.1, (rb.hrefs_ne_spec k).2.2.2.1⟩)
    rb.hchords_disj hcells_edges_S hcells_edisj_S rb.hcells_node_port rb.hcells_shared
    ports0 hports0_nd hports0_app out.D1 out.Γ1
    (fun i => (out.hD_cyc i).1) (fun i j h => (out.hD_disj i j h).1)
    (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).1 e he); ⟨k, hk⟩)
    (fun v hv => ((extra.hports_off_all ⟨0, by wr_omega⟩).1 v hv).1)
    (fun i => (out.hΓ_props i).1) (fun i => (out.hΓ_len4 i).1)
    (fun i => (out.hΓ_props i).2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.1)
    (fun i => (out.hpieces i).1) (fun i => (out.hsep i).2.1) (fun i j hij => (out.hnest i j hij).1)
    (out.D2 top) (out.Γ2 top) (out.hΓ_props top).2.1 (out.hΓ_props top).2.2.2.2.2.1
    (fun i => out.hD12_disj i top) (out.hsep top).2.2.1.symm
    hΓ1_on_out2 hΓ2top_on_out1i (fun i z hz => (out.hmutual i top).2 z hz |>.1)
  obtain ⟨cs1, hcs1_ports⟩ := cutPlanarOpeningSphere rb.hvalid rb.hchi rb.f_open₂ rb.outer_ref
    hnodes_lt rb.surfCells rb.surfRefs rb.hcells_ord hcells_nd_S rb.hrefs_faces_disj
    (fun k => ⟨(rb.hrefs_ne_spec k).2.2.2.2.1, (rb.hrefs_ne_spec k).2.2.2.2.2⟩)
    rb.hchords_disj hcells_edges_S hcells_edisj_S rb.hcells_node_port rb.hcells_shared
    ports1 hports1_nd hports1_app out.D2 out.Γ2
    (fun i => (out.hD_cyc i).2) (fun i j h => (out.hD_disj i j h).2)
    (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).2 e he); ⟨k, hk⟩)
    (fun v hv => ((extra.hports_off_all ⟨0, by wr_omega⟩).2 v hv).2)
    (fun i => (out.hΓ_props i).2.1) (fun i => (out.hΓ_len4 i).2)
    (fun i => (out.hΓ_props i).2.2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.2)
    (fun i => (out.hpieces i).2) (fun i => (out.hsep i).2.2.2) (fun i j hij => (out.hnest i j hij).2)
    (out.D1 top) (out.Γ1 top) (out.hΓ_props top).1 (out.hΓ_props top).2.2.2.2.1
    (fun i => (out.hD12_disj top i).symm) (out.hsep top).1.symm
    hΓ2_on_out1 hΓ1top_on_out2i (fun i z hz => (out.hmutual top i).1 z hz |>.1)
  let sph : Fin 2 → BandSphere S.graph n := fun o => if o.1 = 0 then cs0.sph else cs1.sph
  have hsph0 : sph 0 = cs0.sph := rfl
  have hsph1 : sph 1 = cs1.sph := rfl
  let Vout : Set ℕ :=
    {v | v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ v ∉ out.Z1 ∧ v ∉ rc.emb.vEmb '' rect.V_rect} ∪
    {v | v ∈ (sph 0).ports} ∪ {v | v ∈ (sph 1).ports}
  let Eout : Set ℕ :=
    {e | ∃ h : e < S.graph.m, e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 ∧ (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 ∧
      e ∉ rc.emb.eEmb '' rect.E_rect}
  -- Helper: `ports0 ∪ ports1 ⊆ I(Γ_g).verts \ Z1`:
  have hΩ_nd_rot : ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ out.inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ out.inG2).Nodup :=
    out.hrot ▸ List.nodup_rotate.mpr rc.hΩ_nd
  have hports_Ig_noZ : ∀ v, (v ∈ ports0 ∨ v ∈ ports1) →
      v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ v ∉ out.Z1 := by
    intro v hv
    have hrect_noZ : ∀ u ∈ rect.V_rect, rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ rc.emb.vEmb u ∉ out.Z1 := by
      intro u hu
      have hust := out.st.hV_sub (rect.hV_sub_st hu)
      refine ⟨(rc.emb.hv_img _).mpr ⟨u, hust.1, rfl⟩, ?_⟩
      rw [out.hZ1_eq, Finset.mem_image]; rintro ⟨z, hz, hzu⟩
      exact hust.2 (rc.emb.hv_inj (out.hZ_g_lt z hz).1 hust.1 hzu ▸ hz)
    have hbdry_V : ∀ u ∈ [rect.x1] ++ rect.inX ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ rect.inY ++ [rect.y1] ++ rect.inL,
        u ∈ rect.V_rect := fun u hu => by
      have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; exact List.mem_map_of_mem hu
      obtain ⟨z, _, hlz⟩ := flag_of_faceLabs hm; exact rect.hnodes_sub u ⟨z, hlz⟩
    have hΩ_ok : ∀ w ∈ rc.Ω_g, w ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ w ∉ out.Z1 := fun w hw =>
      ⟨Or.inl (Or.inl ((rc.hΩ_track w).mp hw)), fun hz => out.hZ1_miss_Og w hz (Or.inl (Or.inl ((rc.hΩ_track w).mp hw)))⟩
    simp only [ports0, ports1, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at hv
    rcases hv with (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg1) | (((rfl | ⟨u, hu, rfl⟩) | rfl) | hg2)
    · exact hrect_noZ rect.xR (hbdry_V _ (by simp))
    · exact hrect_noZ u (hbdry_V u (by simp [hu]))
    · exact hrect_noZ rect.yR (hbdry_V _ (by simp))
    · have hmem : v ∈ [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ out.inG1 ++
          [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ out.inG2 := by simp [hg1]
      exact hΩ_ok v (List.mem_rotate.mp (out.hrot.symm ▸ hmem))
    · exact hrect_noZ rect.y1 (hbdry_V _ (by simp))
    · exact hrect_noZ u (hbdry_V u (by simp [hu]))
    · exact hrect_noZ rect.x1 (hbdry_V _ (by simp))
    · have hmem : v ∈ [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ out.inG1 ++
          [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ out.inG2 := by simp [hg2]
      exact hΩ_ok v (List.mem_rotate.mp (out.hrot.symm ▸ hmem))
  have hVout_sub_Ig : ∀ v ∈ Vout, v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∧ v ∉ out.Z1 := by
    rintro v ((hv | hv0) | hv1)
    · exact ⟨hv.1, hv.2.1⟩
    · exact hports_Ig_noZ v (Or.inl (hcs0_ports ▸ hv0))
    · exact hports_Ig_noZ v (Or.inr (hcs1_ports ▸ hv1))
  have hVout_sub : ∀ v ∈ Vout, v < S.graph.n ∧ v ∉ out.Z1 := fun v hv =>
    ⟨hI_sub.1 v (hVout_sub_Ig v hv).1, (hVout_sub_Ig v hv).2⟩
  -- `rect.V_rect` boundary / `Eout_sub` / `contact`:
  have hEout_sub : ∀ e ∈ Eout, ∃ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ Vout ∧ (S.graph.edge ⟨e, h⟩).2 ∈ Vout := by
    rintro e ⟨he_lt, heIg, hu_noZ, hv_noZ, he_notR⟩
    obtain ⟨e0, he0_lt, he0_eq⟩ := (rc.emb.he_img e).mp heIg
    have hends := rc.emb.he_ends e0 he0_lt
    have hfin : (⟨rc.emb.eEmb e0, rc.emb.he_lt e0 he0_lt⟩ : Fin S.graph.m) = ⟨e, he_lt⟩ := Fin.ext he0_eq
    rw [hfin] at hends
    let u0 := (rc.S_g.graph.edge ⟨e0, he0_lt⟩).1
    let v0 := (rc.S_g.graph.edge ⟨e0, he0_lt⟩).2
    have hu0_lt : u0 < rc.S_g.graph.n := (rc.hS_g.1 _ (List.getElem_mem he0_lt)).1
    have hv0_lt : v0 < rc.S_g.graph.n := (rc.hS_g.1 _ (List.getElem_mem he0_lt)).2
    have hu_eq : (S.graph.edge ⟨e, he_lt⟩).1 = rc.emb.vEmb u0 := congrArg Prod.fst hends
    have hv_eq : (S.graph.edge ⟨e, he_lt⟩).2 = rc.emb.vEmb v0 := congrArg Prod.snd hends
    have hu0_noZ : u0 ∉ out.Z_g := fun hz => hu_noZ (hu_eq ▸ out.hZ1_eq.symm ▸ Finset.mem_image_of_mem _ hz)
    have hv0_noZ : v0 ∉ out.Z_g := fun hz => hv_noZ (hv_eq ▸ out.hZ1_eq.symm ▸ Finset.mem_image_of_mem _ hz)
    have he0_notR : e0 ∉ rect.E_rect := fun hr => he_notR ⟨e0, hr, he0_eq⟩
    have hside_mem : ∀ w0 < rc.S_g.graph.n, w0 ∉ out.Z_g →
        (w0 ∈ rect.V_rect → w0 ∈ [rect.x1] ++ [rect.xR] ++ rect.inR ++ [rect.yR] ++ [rect.y1] ++ rect.inL) →
        rc.emb.vEmb w0 ∈ Vout := by
      intro w0 hw0_lt hw0_noZ hbd
      by_cases hwR : rc.emb.vEmb w0 ∈ rc.emb.vEmb '' rect.V_rect
      · obtain ⟨w', hw'R, hw'eq⟩ := hwR
        have hw'lt : w' < rc.S_g.graph.n := (out.st.hV_sub (rect.hV_sub_st hw'R)).1
        have hw0R : w0 ∈ rect.V_rect := rc.emb.hv_inj hw'lt hw0_lt hw'eq ▸ hw'R
        have hmem := hbd hw0R
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with ((((rfl | rfl) | hr) | rfl) | rfl) | hl
        · exact Or.inr (hcs1_ports.symm ▸ by simp [ports1])
        · exact Or.inl (Or.inr (hcs0_ports.symm ▸ by simp [ports0]))
        · exact Or.inl (Or.inr (hcs0_ports.symm ▸ by simp only [ports0, List.mem_append]; left; left; right; exact List.mem_map_of_mem hr))
        · exact Or.inl (Or.inr (hcs0_ports.symm ▸ by simp [ports0]))
        · exact Or.inr (hcs1_ports.symm ▸ by simp [ports1])
        · exact Or.inr (hcs1_ports.symm ▸ by simp only [ports1, List.mem_append]; left; left; right; exact List.mem_map_of_mem hl)
      · refine Or.inl (Or.inl ⟨(rc.emb.hv_img _).mpr ⟨w0, hw0_lt, rfl⟩, ?_, hwR⟩)
        rw [out.hZ1_eq, Finset.mem_image]; rintro ⟨z, hz, hze⟩
        exact hw0_noZ (rc.emb.hv_inj (out.hZ_g_lt z hz).1 hw0_lt hze ▸ hz)
    refine ⟨he_lt, ?_, ?_⟩
    · rw [hu_eq]; refine hside_mem u0 hu0_lt hu0_noZ fun huR => ?_
      by_contra hnot
      exact he0_notR (rect.hisolated ⟨e0, he0_lt⟩ u0 v0 (Or.inl ⟨rfl, rfl⟩) hu0_noZ hv0_noZ huR hnot).2
    · rw [hv_eq]; refine hside_mem v0 hv0_lt hv0_noZ fun hvR => ?_
      by_contra hnot
      exact he0_notR (rect.hisolated ⟨e0, he0_lt⟩ v0 u0 (Or.inr ⟨rfl, rfl⟩) hv0_noZ hu0_noZ hvR hnot).2
  -- Helper: any vertex of `Vout` that lies in `O(Γ_g).verts ∪ rc.emb.vEmb '' rect.V_rect` lies in `ports0 ∪ ports1`:
  have hVout_in_band : ∀ v ∈ Vout,
      (v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) →
      v ∈ (sph 0).ports ∨ v ∈ (sph 1).ports := by
    intro v hv hband
    rcases hv with (hv_rem | hv0) | hv1
    · rcases hband with hvO | hvR
      · have hvΩ : v ∈ rc.Ω_g := (rc.hΩ_track v).mpr (hIO_inter ▸ ⟨hv_rem.1, hvO⟩)
        have hrot_mem : v ∈ rc.Ω_g.rotate out.shift := List.mem_rotate.mpr hvΩ
        rw [out.hrot] at hrot_mem
        simp only [List.mem_append, List.mem_singleton] at hrot_mem
        have hinXY_rect : ∀ u ∈ rect.inX ++ rect.inY, rc.emb.vEmb u ∈ rc.emb.vEmb '' rect.V_rect := fun u hu => by
          have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by
            rw [rect.hf_labs]; apply List.mem_map_of_mem; rcases List.mem_append.mp hu with h | h <;> simp [h]
          obtain ⟨z, _, hlz⟩ := flag_of_faceLabs hm; exact ⟨u, rect.hnodes_sub u ⟨z, hlz⟩, rfl⟩
        rcases hrot_mem with ((((((rfl | hx) | rfl) | hg1) | rfl) | hy) | rfl) | hg2
        · exact Or.inr (by rw [hsph1, hcs1_ports]; simp [ports1, rc, rect])
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact (hv_rem.2.2 (hinXY_rect u (List.mem_append_left _ hu))).elim
        · exact Or.inl (by rw [hsph0, hcs0_ports]; simp [ports0, rc, rect])
        · exact Or.inl (by rw [hsph0, hcs0_ports]; simp [ports0, hg1])
        · exact Or.inl (by rw [hsph0, hcs0_ports]; simp [ports0, rc, rect])
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact (hv_rem.2.2 (hinXY_rect u (List.mem_append_right _ hu))).elim
        · exact Or.inr (by rw [hsph1, hcs1_ports]; simp [ports1, rc, rect])
        · exact Or.inr (by rw [hsph1, hcs1_ports]; simp [ports1, hg2])
      · exact (hv_rem.2.2 hvR).elim
    · exact Or.inl hv0
    · exact Or.inr hv1
  have hcontact : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ out.Z1 →
      (S.graph.edge ⟨e, h⟩).2 ∉ out.Z1 → e ∉ Eout →
      ((S.graph.edge ⟨e, h⟩).1 ∈ Vout → ∃ o : Fin 2, (S.graph.edge ⟨e, h⟩).1 ∈ (sph o).ports) ∧
      ((S.graph.edge ⟨e, h⟩).2 ∈ Vout → ∃ o : Fin 2, (S.graph.edge ⟨e, h⟩).2 ∈ (sph o).ports) := by
    intro e he_lt huZ hvZ he_not
    have he_band : e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect := by
      by_cases hIg : e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges
      · right; by_contra hnotR; exact he_not ⟨he_lt, hIg, huZ, hvZ, hnotR⟩
      · left
        have hun : e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
          rw [hIO_covE]; exact he_lt
        exact hun.resolve_left hIg
    have hends_band : ((S.graph.edge ⟨e, he_lt⟩).1 ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨
        (S.graph.edge ⟨e, he_lt⟩).1 ∈ rc.emb.vEmb '' rect.V_rect) ∧
      ((S.graph.edge ⟨e, he_lt⟩).2 ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨
        (S.graph.edge ⟨e, he_lt⟩).2 ∈ rc.emb.vEmb '' rect.V_rect) := by
      rcases he_band with heO | ⟨e0, he0R, he0_eq⟩
      · obtain ⟨_, h1, h2⟩ := hO_sub.2 e heO
        exact ⟨Or.inl h1, Or.inl h2⟩
      · obtain ⟨i, hi, _⟩ := rect.hcells_cov e0 he0R
        obtain ⟨he0_lt, _, h1, h2⟩ := rect.hcells_edges _ (List.getElem_mem i.2) e0 hi
        have h1V := (rect.hcells_props _ (List.getElem_mem i.2)).2.2.1 _ h1
        have h2V := (rect.hcells_props _ (List.getElem_mem i.2)).2.2.1 _ h2
        have hends := rc.emb.he_ends e0 he0_lt
        have hfin : (⟨rc.emb.eEmb e0, rc.emb.he_lt e0 he0_lt⟩ : Fin S.graph.m) = ⟨e, he_lt⟩ := Fin.ext he0_eq
        rw [hfin] at hends
        exact ⟨Or.inr ⟨_, h1V, (congrArg Prod.fst hends).symm⟩, Or.inr ⟨_, h2V, (congrArg Prod.snd hends).symm⟩⟩
    refine ⟨fun hu => ?_, fun hv => ?_⟩
    · rcases hVout_in_band _ hu hends_band.1 with h0 | h1; exact ⟨0, h0⟩; exact ⟨1, h1⟩
    · rcases hVout_in_band _ hv hends_band.2 with h0 | h1; exact ⟨0, h0⟩; exact ⟨1, h1⟩
  -- Every node / cell vertex of `M` lies in `O(Γ_g).verts ∪ rc.emb.vEmb '' rect.V_rect` and misses `Z1`:
  have hM_in_band : ∀ v, (M.IsNode v ∨ ∃ cl ∈ rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect) ∧ v ∉ out.Z1 := by
    have hrect_noZ : ∀ v ∈ rc.emb.vEmb '' rect.V_rect, v ∉ out.Z1 := by
      rintro _ ⟨u, hu, rfl⟩ hz
      rw [out.hZ1_eq, Finset.mem_image] at hz
      obtain ⟨z, hz, hzu⟩ := hz
      exact (out.st.hV_sub (rect.hV_sub_st hu)).2 (rc.emb.hv_inj (out.hZ_g_lt z hz).1 (out.st.hV_sub (rect.hV_sub_st hu)).1 hzu ▸ hz)
    intro v hv
    have hor : v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts ∨ v ∈ rc.emb.vEmb '' rect.V_rect := by
      rcases hv with hnd | ⟨cl, hcl, hvc⟩
      · rcases (rb.hnodes v).mp hnd with h1 | ⟨u, hu, rfl⟩
        · exact Or.inl (rc.hM_out_nodes v h1)
        · exact Or.inr ⟨u, rect.hnodes_sub u hu, rfl⟩
      · exact rb.hcells_verts_sub cl hcl v hvc
    exact ⟨hor, hor.elim (fun hO hz => out.hZ1_miss_Og v hz hO) (hrect_noZ v)⟩
  -- Opening terminals lie strictly on their own opening's side of `Γ_top`, hence miss the other
  -- sphere:
  have hport_on_open : ∀ (o : Fin 2) (v : ℕ), v ∈ (sph o).ports →
      (o = 0 → ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ1 top) z rb.f_open₁) ∧
      (o = 1 → ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ2 top) z rb.f_open₂) := by
    intro o v hv
    rcases fin2_cases o with rfl | rfl
    · refine ⟨fun _ z hlz => ?_, fun h => absurd h (by decide)⟩
      have hv0 : v ∈ ports0 := hcs0_ports ▸ hv
      obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports0_app hv0
      have hmiss : ∀ c ∈ out.Γ1 top, M.lab c ≠ some v := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1
        exact ((extra.hports_off_all top).1 v hv0).1 (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      exact Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
        ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
    · refine ⟨fun h => absurd h (by decide), fun _ z hlz => ?_⟩
      have hv1 : v ∈ ports1 := hcs1_ports ▸ hv
      obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports1_app hv1
      have hmiss : ∀ c ∈ out.Γ2 top, M.lab c ≠ some v := fun c hc hlc => by
        obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1
        exact ((extra.hports_off_all top).2 v hv1).2 (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
      exact Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).2.1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
        ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
  have hsph_Z : ∀ o : Fin 2, (∀ v, (sph o).M.IsNode v → v ∉ out.Z1) ∧
      ∀ cl ∈ (sph o).cells, ∀ v ∈ cl.verts, v ∉ out.Z1 := by
    intro o; rcases fin2_cases o with rfl | rfl
    · refine ⟨fun v hv => (hM_in_band v (Or.inl (let ⟨z, _, hlz⟩ := (cs0.hnode_iff v).mp hv; ⟨z, hlz⟩))).2,
        fun cl hcl v hv => let ⟨k, _, _, _, hveq, _⟩ := cs0.hcell_sub cl hcl
          (hM_in_band v (Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hv⟩)).2⟩
    · refine ⟨fun v hv => (hM_in_band v (Or.inl (let ⟨z, _, hlz⟩ := (cs1.hnode_iff v).mp hv; ⟨z, hlz⟩))).2,
        fun cl hcl v hv => let ⟨k, _, _, _, hveq, _⟩ := cs1.hcell_sub cl hcl
          (hM_in_band v (Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hv⟩)).2⟩
  have hcells_Eout : ∀ o : Fin 2, ∀ cl ∈ (sph o).cells, ∀ e ∈ cl.edges, e ∉ Eout := by
    have hsurf_notE : ∀ k : Fin rb.surfCells.length, ∀ e ∈ rb.surfCells[k].edges, e ∉ Eout := by
      intro k e he heOut
      obtain ⟨_, he_or, _, _⟩ := rb.hcells_edges _ (List.getElem_mem k.2) e he
      rcases he_or with heO | heR
      · exact Set.disjoint_left.mp hIO_disjE heOut.2.1 heO
      · exact heOut.2.2.2.2 heR
    intro o cl hcl e he; rcases fin2_cases o with rfl | rfl
    · obtain ⟨k, _, _, _, _, heeq⟩ := cs0.hcell_sub cl hcl; exact hsurf_notE k e (heeq ▸ he)
    · obtain ⟨k, _, _, _, _, heeq⟩ := cs1.hcell_sub cl hcl; exact hsurf_notE k e (heeq ▸ he)
  have hVout_meet : ∀ o : Fin 2, ∀ v ∈ Vout,
      ((sph o).M.IsNode v ∨ ∃ cl ∈ (sph o).cells, v ∈ cl.verts) → v ∈ (sph o).ports := by
    intro o v hv hmem
    have hM_mem : M.IsNode v ∨ ∃ cl ∈ rb.surfCells, v ∈ cl.verts := by
      rcases fin2_cases o with rfl | rfl
      · rcases hmem with hn | ⟨cl, hcl, hvc⟩
        · obtain ⟨z, _, hlz⟩ := (cs0.hnode_iff v).mp hn; exact Or.inl ⟨z, hlz⟩
        · obtain ⟨k, _, _, _, hveq, _⟩ := cs0.hcell_sub cl hcl; exact Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hvc⟩
      · rcases hmem with hn | ⟨cl, hcl, hvc⟩
        · obtain ⟨z, _, hlz⟩ := (cs1.hnode_iff v).mp hn; exact Or.inl ⟨z, hlz⟩
        · obtain ⟨k, _, _, _, hveq, _⟩ := cs1.hcell_sub cl hcl; exact Or.inr ⟨rb.surfCells[k], List.getElem_mem k.2, hveq ▸ hvc⟩
    rcases hVout_in_band v hv (hM_in_band v hM_mem).1 with h0 | h1
    · rcases fin2_cases o with rfl | rfl
      · exact h0
      · exfalso
        have hv_fop1 := (hport_on_open 0 v h0).1 rfl
        have hv_on_out1 : ∃ z : Fin M.F, (onChosenSide M.toMap (out.Γ1 top) rb.outer_ref z ∨ M.OnCycle (out.Γ1 top) z) ∧ M.lab z = some v := by
          rcases hmem with hn | ⟨cl, hcl, hvc⟩
          · exact (cs1.hnode_iff v).mp hn
          · obtain ⟨k, hkA, _, _, hveq, _⟩ := cs1.hcell_sub cl hcl
            obtain ⟨z0, _, hlz0⟩ := flag_of_appearsAround hports0_app (hcs0_ports ▸ h0)
            have hvp : v ∈ rb.surfCells[k].ports := rb.hcells_node_port _ (List.getElem_mem k.2) v (hveq ▸ hvc) ⟨z0, hlz0⟩
            obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v hvp
            exact ⟨za, Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr hkA), hlza⟩
        obtain ⟨z, hz | hon, hlz⟩ := hv_on_out1
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ (hv_fop1 z hlz).symm hz)
        · obtain ⟨w, hwΓ, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid (out.hΓ_props top).1 hon
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 w hwΓ).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          have hv0 : v ∈ ports0 := by rw [hsph0, hcs0_ports] at h0; exact h0
          exact ((extra.hports_off_all top).1 v hv0).1 (by rw [hvu]; exact hu)
    · rcases fin2_cases o with rfl | rfl
      · exfalso
        have hv_fop2 := (hport_on_open 1 v h1).2 rfl
        have hv_on_out2 : ∃ z : Fin M.F, (onChosenSide M.toMap (out.Γ2 top) rb.outer_ref z ∨ M.OnCycle (out.Γ2 top) z) ∧ M.lab z = some v := by
          rcases hmem with hn | ⟨cl, hcl, hvc⟩
          · exact (cs0.hnode_iff v).mp hn
          · obtain ⟨k, hkA, _, _, hveq, _⟩ := cs0.hcell_sub cl hcl
            have hv1 : v ∈ ports1 := by rw [hsph1, hcs1_ports] at h1; exact h1
            obtain ⟨z0, _, hlz0⟩ := flag_of_appearsAround hports1_app hv1
            have hvp : v ∈ rb.surfCells[k].ports := rb.hcells_node_port _ (List.getElem_mem k.2) v (hveq ▸ hvc) ⟨z0, hlz0⟩
            obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v hvp
            exact ⟨za, Or.inl ((Map.onChosenSide_of_sameFace hsfA).mpr hkA), hlza⟩
        obtain ⟨z, hz | hon, hlz⟩ := hv_on_out2
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ (hv_fop2 z hlz).symm hz)
        · obtain ⟨w, hwΓ, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid (out.hΓ_props top).2.1 hon
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 w hwΓ).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          have hv1 : v ∈ ports1 := by rw [hsph1, hcs1_ports] at h1; exact h1
          exact ((extra.hports_off_all top).2 v hv1).2 (by rw [hvu]; exact hu)
      · exact h1
  -- Society vertices miss `Vout` and `(sph o).insideV top`:
  have hsites_in_O : ∀ (r : Fin s) (v : ℕ), v ∈ S.sites →
      v ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := fun r v hvs =>
    (T.inner_outer_partition hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)) (hN.separates r)).2.2.2.2.2.2.1 v hvs
  have hpos_in_full_V : ∀ v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts,
      v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts := by
    intro v hv; rw [rc.hΓ_eq] at hv
    rcases hv with (⟨c0, hc0, hlc0⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
    · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c0).mp ⟨c0, hc0, T.map.toMap.sameEdge_refl c0⟩
      have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
      left; left
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
      · exact ⟨d, hd, h ▸ hlc0⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc0)⟩
      · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc0)⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
        have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc0
        rw [T.valid.1.t0_t2] at h1
        exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
          ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
    · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
    · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩
  have hpos_in_full_E : ∀ e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges,
      e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).edges := by
    rintro e ⟨idx, hd, he⟩; exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), he⟩
  have hD_miss_Or : ∀ (o : Fin 2) (i : Fin (3 * n + 2)),
      let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := bandStep_g_room hn hc_room; have := i.2; wr_omega⟩
      ∀ v ∈ ((sph o).D i).verts,
        v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next))).verts := by
    intro o i r_next v hvD hvO
    have hΓr_cyc := T.fullTrace_isCycle hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hIO_r := (T.inner_outer_partition hR hCyl arcChoice hΓr_cyc (hN.separates r_next)).2.2.1
    have htr_sub := T.trackNodes_fullTrace_subset hR (hN.grounded r_next) (hN.avoids_center r_next)
    rcases fin2_cases o with rfl | rfl
    · have hvD1 : v ∈ (out.D1 i).verts := by rw [hsph0, cs0.hD_eq] at hvD; exact hvD
      have hvI := (out.hD_enc i).1 v hvD1
      have hv_tr : v ∈ T.trackNodes (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)) := by
        rw [← hIO_r]; exact ⟨hvI, hvO⟩
      exact Set.disjoint_left.mp (extra.hD_miss_next i).1 hvD1 (htr_sub hv_tr)
    · have hvD2 : v ∈ (out.D2 i).verts := by rw [hsph1, cs1.hD_eq] at hvD; exact hvD
      have hvI := (out.hD_enc i).2 v hvD2
      have hv_tr : v ∈ T.trackNodes (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)) := by
        rw [← hIO_r]; exact ⟨hvI, hvO⟩
      exact Set.disjoint_left.mp (extra.hD_miss_next i).2 hvD2 (htr_sub hv_tr)
  have hsites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ ∀ o : Fin 2, v ∉ (sph o).insideV top := by
    intro v hvs
    refine ⟨fun hv => ?_, fun o hvin => ?_⟩
    · let r_top : Fin s := ⟨g.1 + 3 * n + 3, bandStep_g_room hn hc_room⟩
      have hdisj := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show g < r_top from Fin.mk_lt_mk.mpr (by wr_omega))).1
      exact Set.disjoint_left.mp hdisj (Or.inl (hpos_in_full_V v (hVout_sub_Ig v hv).1)) (Or.inl (hsites_in_O r_top v hvs))
    · obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround rb.houter hvs
      have hv_notD : v ∉ ((sph o).D top).verts := fun hvD =>
        hD_miss_Or o top v hvD (hsites_in_O ⟨g.1 + 2 + top.1, by have := bandStep_g_room hn hc_room; wr_omega⟩ v hvs)
      rcases fin2_cases o with rfl | rfl
      · rw [hsph0, cs0.hinsideV_eq top] at hvin
        rw [hsph0, cs0.hD_eq] at hv_notD
        have hmiss : ∀ c ∈ out.Γ1 top, M.lab c ≠ some v := fun c hc hlc => by
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1
          exact hv_notD (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
        have hall_out : ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ1 top) z rb.outer_ref := fun z hlz =>
          Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
            ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
        rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ hzf.symm (hall_out z hlz))
        · have hvp : v ∈ rb.surfCells[k].ports := rb.hcells_node_port _ (List.getElem_mem k.2) v hvk ⟨z0, hlz0⟩
          obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v hvp
          exact (out.hsep top).2.1 (Relation.EqvGen.trans _ za _ ((Map.onChosenSide_of_sameFace hsfA).mpr hkf).symm (hall_out za hlza))
        · exact hv_notD hvD
      · rw [hsph1, cs1.hinsideV_eq top] at hvin
        rw [hsph1, cs1.hD_eq] at hv_notD
        have hmiss : ∀ c ∈ out.Γ2 top, M.lab c ≠ some v := fun c hc hlc => by
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1
          exact hv_notD (Option.some.inj (hlc.symm.trans hlu) ▸ hu)
        have hall_out : ∀ z : Fin M.F, M.lab z = some v → M.SameFaceSide (out.Γ2 top) z rb.outer_ref := fun z hlz =>
          Relation.EqvGen.trans _ z0 _ (sameFaceSide_of_sameVertex_not_on_sph rb.hvalid (out.hΓ_props top).2.1 hmiss hlz (rb.hvalid.2.2 z z0 v hlz hlz0))
            ((Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf)
        rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ hzf.symm (hall_out z hlz))
        · have hvp : v ∈ rb.surfCells[k].ports := rb.hcells_node_port _ (List.getElem_mem k.2) v hvk ⟨z0, hlz0⟩
          obtain ⟨za, hsfA, hlza⟩ := (rb.surfRefs k).port_in_faceA v hvp
          exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ za _ ((Map.onChosenSide_of_sameFace hsfA).mpr hkf).symm (hall_out za hlza))
        · exact hv_notD hvD
  -- Top closed insides of opening 0 and opening 1 are disjoint:
  have htop_disj : ∀ o o' : Fin 2, o ≠ o' → Disjoint ((sph o).insideV top) ((sph o').insideV top) := by
    have h01 : Disjoint ((sph 0).insideV top) ((sph 1).insideV top) := by
      rw [hsph0, hsph1]
      exact planarBand_top_disj_aux rb.hvalid rb.hchi rb.f_open₁ rb.f_open₂ rb.outer_ref
        rb.surfCells rb.surfRefs hcells_edges_S hcells_edisj_S rb.hcells_node_port rb.hcells_shared
        out.D1 out.D2 out.Γ1 out.Γ2 (out.hD_cyc top).1 (out.hD_cyc top).2
        (fun e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E top).1 e he); ⟨k, hk⟩)
        (fun e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E top).2 e he); ⟨k, hk⟩)
        (out.hD12_disj top top) (out.hΓ_props top).1 (out.hΓ_props top).2.1
        (fun c hc => ((out.hΓ_props top).2.2.2.2.1 c hc).1)
        (fun c hc => ((out.hΓ_props top).2.2.2.2.2.1 c hc).1)
        (out.hΓ_props top).2.2.2.2.2.2.1 (out.hΓ_props top).2.2.2.2.2.2.2
        (out.hsep top).2.1 (out.hsep top).2.2.2
        (fun z hz => (out.hmutual top top).1 z hz |>.1) (out.hmutual top top).2
        (fun c hc => (hΓ1_on_out2 top c hc).1) (fun c hc => (hΓ2_on_out1 top c hc).1) cs0 cs1
    intro o o' hne; rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl
    · exact (hne rfl).elim
    · exact h01
    · exact h01.symm
    · exact (hne rfl).elim
  -- Foreignness: `(sph o').insideV ⟨3 * n, _⟩` is completely absent from `(sph o).M` and `(sph o).cells`:
  have hforeign : ∀ o o' : Fin 2, o ≠ o' → ∀ v ∈ (sph o').insideV ⟨3 * n, by wr_omega⟩,
      ¬ (sph o).M.IsNode v ∧ ∀ cl ∈ (sph o).cells, v ∉ cl.verts := by
    intro o o' hne v hv
    rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl
    · exact (hne rfl).elim
    · exact cutOpening_foreign_one rb.hvalid rb.hchi rb.f_open₁ rb.f_open₂ rb.outer_ref
        rb.surfCells rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        out.D1 out.D2 out.Γ1 out.Γ2 (fun i => (out.hD_cyc i).2)
        (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).2 e he); ⟨k, hk⟩)
        (fun i j h => (out.hD_disj i j h).2) (fun i => (out.hΓ_props i).2.1)
        (fun i => (out.hΓ_props i).2.2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.2)
        (fun i => (out.hsep i).2.2.2) (fun i j h => (out.hnest i j h).2)
        (fun i => (out.hpieces i).2) cs0 cs1 v hv
    · exact cutOpening_foreign_one rb.hvalid rb.hchi rb.f_open₂ rb.f_open₁ rb.outer_ref
        rb.surfCells rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        out.D2 out.D1 out.Γ2 out.Γ1 (fun i => (out.hD_cyc i).1)
        (fun i e he => let ⟨k, hk, _⟩ := rb.hcells_cov e ((out.hD_E i).1 e he); ⟨k, hk⟩)
        (fun i j h => (out.hD_disj i j h).1) (fun i => (out.hΓ_props i).1)
        (fun i => (out.hΓ_props i).2.2.2.2.1) (fun i => (out.hΓ_props i).2.2.2.2.2.2.1)
        (fun i => (out.hsep i).2.1) (fun i j h => (out.hnest i j h).1)
        (fun i => (out.hpieces i).1) cs1 cs0 v hv
    · exact (hne rfl).elim
  -- Enclosures (`enclose` and `enclose_out`):
  have henclose : ∀ o (i : Fin (3 * n + 2)) (_hi : i.1 < 3 * n),
      (∀ v ∈ (sph o).insideV i,
        v ∈ (T.ringInner hR arcChoice hN ⟨g.1 + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ (sph o).insideE i,
        e ∈ (T.ringInner hR arcChoice hN ⟨g.1 + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).edges := by
    intro o i hi
    let r_next' : Fin s := ⟨g.1 + 2 + i.1, by have := bandStep_g_room hn hc_room; wr_omega⟩
    have hr_eq : (⟨(c + Wall.lemma106L p + 1) + i.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩ : Fin s) = r_next' :=
      Fin.ext (by dsimp [r_next']; wr_omega)
    rw [hr_eq]
    have hΓr_cyc := T.fullTrace_isCycle hR (hN.grounded r_next') (hN.avoids_center r_next')
    obtain ⟨_, hO_r_sub, _, _, _, hIO_rE, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓr_cyc (hN.separates r_next')
    have hD_e_in : ∀ e ∈ ((sph o).D i).edges, e ∈ (T.ringInner hR arcChoice hN r_next').edges := fun e he => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      have hD_cyc_o : ((sph o).D i).IsCycleIn S.graph := (sph o).D_cyc i
      obtain ⟨he_lt, hJD⟩ := hD_cyc_o.2.2.2.2.2 ⟨idx, hidx⟩
      have hun : ((sph o).D i).edges[idx]'hidx ∈ (T.ringInner hR arcChoice hN r_next').edges ∪
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).edges := by
        rw [TracedMap.ringInner, hIO_rE]; exact he_lt
      refine hun.resolve_right fun heO => ?_
      have h1O := (hO_r_sub.2 _ heO).2.1
      have hidxV : idx < ((sph o).D i).verts.length := hD_cyc_o.2.1 ▸ hidx
      rw [List.getD_eq_getElem _ _ hidxV, List.getD_eq_getElem _ _ (Nat.mod_lt _ hD_cyc_o.1)] at hJD
      rcases hJD with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hD_miss_Or o i _ (List.getElem_mem hidxV) (h1 ▸ h1O)
      · exact hD_miss_Or o i _ (List.getElem_mem _) (h1 ▸ h1O)
    rcases fin2_cases o with rfl | rfl
    · have hlab_off : ∀ c ∈ out.Γ1 i,
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab c = some v) ∧
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab (M.t0 c) = some v) := by
        intro c hc
        obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := (out.hΓ_props i).2.2.2.2.1 c hc
        exact ⟨⟨v1, hD_miss_Or 0 i v1 (by rw [hsph0, cs0.hD_eq]; exact hv1), hl1⟩,
               ⟨v2, hD_miss_Or 0 i v2 (by rw [hsph0, cs0.hD_eq]; exact hv2), hl2⟩⟩
      have hen := extra.hring_enclose r_next' (Fin.mk_lt_mk.mpr (by wr_omega))
        (out.Γ1 i) rb.f_open₁ (Or.inl rfl) hlab_off (out.hsep i).2.1
      rw [hsph0, cs0.hinsideV_eq i, cs0.hinsideE_eq i]
      exact ⟨fun v hv => by
        rcases hv with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD
        · exact hen.1 z hz v hlz
        · exact (hen.2 k hk).1 v hvk
        · exact (out.hD_enc i).1 v hvD,
       fun e he => by
        rcases he with ⟨k, hk, hek⟩ | heD
        · exact (hen.2 k hk).2 e hek
        · exact hD_e_in e (by rw [hsph0, cs0.hD_eq]; exact heD)⟩
    · have hlab_off : ∀ c ∈ out.Γ2 i,
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab c = some v) ∧
          (∃ v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next') (hN.avoids_center r_next'))).verts, M.lab (M.t0 c) = some v) := by
        intro c hc
        obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := (out.hΓ_props i).2.2.2.2.2.1 c hc
        exact ⟨⟨v1, hD_miss_Or 1 i v1 (by rw [hsph1, cs1.hD_eq]; exact hv1), hl1⟩,
               ⟨v2, hD_miss_Or 1 i v2 (by rw [hsph1, cs1.hD_eq]; exact hv2), hl2⟩⟩
      have hen := extra.hring_enclose r_next' (Fin.mk_lt_mk.mpr (by wr_omega))
        (out.Γ2 i) rb.f_open₂ (Or.inr rfl) hlab_off (out.hsep i).2.2.2
      rw [hsph1, cs1.hinsideV_eq i, cs1.hinsideE_eq i]
      exact ⟨fun v hv => by
        rcases hv with ⟨z, hz, hlz⟩ | ⟨k, hk, hvk⟩ | hvD
        · exact hen.1 z hz v hlz
        · exact (hen.2 k hk).1 v hvk
        · exact (out.hD_enc i).2 v hvD,
       fun e he => by
        rcases he with ⟨k, hk, hek⟩ | heD
        · exact (hen.2 k hk).2 e hek
        · exact hD_e_in e (by rw [hsph1, cs1.hD_eq]; exact heD)⟩
  have henclose_out :
      (∀ v ∈ Vout, v ∈ (T.ringInner hR arcChoice hN ⟨g.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).verts) ∧
      ∀ e ∈ Eout, e ∈ (T.ringInner hR arcChoice hN ⟨g.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩).edges := by
    have hmono := hN.fullTrace_inner_mono arcChoice (show g ≤ ⟨g.1 + 2, by have := bandStep_g_room hn hc_room; wr_omega⟩ from Fin.mk_le_mk.mpr (by wr_omega))
    exact ⟨fun v hv => hmono.1 (hpos_in_full_V v (hVout_sub_Ig v hv).1),
           fun e he => hmono.2 (hpos_in_full_E e he.2.1)⟩
  -- `hsite_enter`, `hpath_miss_top`, `hnode_Og_iff`:
  have hsite_enter : ∀ (o : Fin 2) (v : ℕ), v ∈ S.sites →
      (sph o).M.IsNode v ∧ ∃ z : Fin (sph o).M.F, (sph o).M.lab z = some v ∧
        (sph o).M.SameFaceSide ((sph o).Γ top) z (sph o).fOut := by
    intro o v hvs
    have hfl := flag_of_appearsAround rb.houter hvs
    rcases fin2_cases o with rfl | rfl
    · exact cs0.hsite_out v hfl
    · exact cs1.hsite_out v hfl
  have hpath_miss_top : ∀ (o : Fin 2) (P : Path),
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      P.first ∈ S.sites →
      (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      Disjoint {v | v ∈ P.verts} {v | v ∈ ((sph o).D top).verts} →
      (∀ v ∈ P.verts, v ∉ (sph o).insideV top) ∧
      (∀ o' : Fin 2, o' ≠ o → ∀ e ∈ P.edges, ∃ k : Fin (sph o').cells.length, e ∈ (sph o').cells[k].edges) := by
    intro o P hP hPf hPE hPdisj
    obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround rb.houter hPf
    have hPcov : ∀ e ∈ P.edges, ∃ k : Fin rb.surfCells.length, e ∈ rb.surfCells[k].edges := fun e he =>
      let ⟨k, hk, _⟩ := rb.hcells_cov e (hPE e he); ⟨k, hk⟩
    rcases fin2_cases o with rfl | rfl
    · have hPdisj1 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D1 top).verts} := by
        rwa [hsph0, cs0.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props top).1 (fOut := rb.outer_ref) (V_Γ := {v | v ∈ (out.D1 top).verts})
        (fun c hc => ((out.hΓ_props top).2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj1
      refine ⟨fun v hv hvin => ?_, fun o' ho' e he => ?_⟩
      · rw [hsph0, cs0.hinsideV_eq top] at hvin
        rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ hzf.symm ((hp.1 v hv).1 z hlz))
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ _ _ hkf.symm ((hp.1 v hv).2 k hvk).1)
        · exact Set.disjoint_left.mp hPdisj1 hv hvD
      · rcases fin2_cases o' with rfl | rfl
        · exact (ho' rfl).elim
        · obtain ⟨k, hk⟩ := hPcov e he
          have hkAB := hp.2 e he k hk
          obtain ⟨j, hj, _⟩ := cs1.hcell_of k hkAB.1 hkAB.2
          exact ⟨j, hj.symm ▸ hk⟩
    · have hPdisj2 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D2 top).verts} := by
        rwa [hsph1, cs1.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props top).2.1 (fOut := rb.outer_ref) (V_Γ := {v | v ∈ (out.D2 top).verts})
        (fun c hc => ((out.hΓ_props top).2.2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj2
      refine ⟨fun v hv hvin => ?_, fun o' ho' e he => ?_⟩
      · rw [hsph1, cs1.hinsideV_eq top] at hvin
        rcases hvin with ⟨z, hzf, hlz⟩ | ⟨k, hkf, hvk⟩ | hvD
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ hzf.symm ((hp.1 v hv).1 z hlz))
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ _ _ hkf.symm ((hp.1 v hv).2 k hvk).1)
        · exact Set.disjoint_left.mp hPdisj2 hv hvD
      · rcases fin2_cases o' with rfl | rfl
        · obtain ⟨k, hk⟩ := hPcov e he
          have hkAB := hp.2 e he k hk
          obtain ⟨j, hj, _⟩ := cs0.hcell_of k hkAB.1 hkAB.2
          exact ⟨j, hj.symm ▸ hk⟩
        · exact (ho' rfl).elim
  have hpath_in_lvl0 : ∀ (o : Fin 2) (P : Path),
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      2 ≤ P.verts.length →
      P.first ∈ (sph o).ports →
      (∀ e ∈ P.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      Disjoint {v | v ∈ P.verts} {v | v ∈ ((sph o).D ⟨0, by wr_omega⟩).verts} →
      ∀ v ∈ P.verts, v ∈ (sph o).insideV ⟨0, by wr_omega⟩ := by
    intro o P hP hPlen hPf hPE hPdisj v hv
    have hPcov : ∀ e ∈ P.edges, ∃ k : Fin rb.surfCells.length, e ∈ rb.surfCells[k].edges := fun e he =>
      let ⟨k, hk, _⟩ := rb.hcells_cov e (hPE e he); ⟨k, hk⟩
    have hv_cell : ∃ k : Fin rb.surfCells.length, v ∈ rb.surfCells[k].verts := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hlen_e : P.edges.length + 1 = P.verts.length := hP.2.2.1
      by_cases hj0 : j < P.edges.length
      · obtain ⟨k, hk⟩ := hPcov _ (List.getElem_mem hj0)
        obtain ⟨helt, _, hjoin⟩ := hP.2.2.2.2 ⟨j, hj0⟩
        obtain ⟨_, h1, h2⟩ := hcells_edges_S _ (List.getElem_mem k.2) _ hk
        rw [List.getD_eq_getElem _ _ hj] at hjoin
        refine ⟨k, ?_⟩
        rcases hjoin with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha ▸ h1
        · exact hb ▸ h2
      · have hpred : j - 1 < P.edges.length := by wr_omega
        obtain ⟨k, hk⟩ := hPcov _ (List.getElem_mem hpred)
        obtain ⟨helt, _, hjoin⟩ := hP.2.2.2.2 ⟨j - 1, hpred⟩
        obtain ⟨_, h1, h2⟩ := hcells_edges_S _ (List.getElem_mem k.2) _ hk
        have hjeq : j - 1 + 1 = j := by wr_omega
        rw [hjeq, List.getD_eq_getElem _ _ hj] at hjoin
        refine ⟨k, ?_⟩
        rcases hjoin with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb ▸ h2
        · exact ha ▸ h1
    obtain ⟨k, hvk⟩ := hv_cell
    let lvl0 : Fin (3 * n + 2) := ⟨0, by wr_omega⟩
    rcases fin2_cases o with rfl | rfl
    · have hPf0 : P.first ∈ ports0 := by rwa [hsph0, hcs0_ports] at hPf
      obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports0_app hPf0
      have hPdisj1 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D1 lvl0).verts} := by
        rwa [hsph0, cs0.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props lvl0).1 (fOut := rb.f_open₁) (V_Γ := {v | v ∈ (out.D1 lvl0).verts})
        (fun c hc => ((out.hΓ_props lvl0).2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj1
      rw [hsph0, cs0.hinsideV_eq lvl0]
      exact Or.inr (Or.inl ⟨k, ((hp.1 v hv).2 k hvk).1, hvk⟩)
    · have hPf1 : P.first ∈ ports1 := by rwa [hsph1, hcs1_ports] at hPf
      obtain ⟨z0, hsf0, hlz0⟩ := flag_of_appearsAround hports1_app hPf1
      have hPdisj2 : Disjoint {v | v ∈ P.verts} {v | v ∈ (out.D2 lvl0).verts} := by
        rwa [hsph1, cs1.hD_eq] at hPdisj
      have hp := path_cells_on_chosenSide rb.hvalid rb.surfRefs hcells_edges_S rb.hcells_node_port rb.hcells_shared
        (out.hΓ_props lvl0).2.1 (fOut := rb.f_open₂) (V_Γ := {v | v ∈ (out.D2 lvl0).verts})
        (fun c hc => ((out.hΓ_props lvl0).2.2.2.2.2.1 c hc).1) hP
        ⟨z0, (Map.sameFace_iff_eqvGen.mp hsf0.symm).mono fun _ _ hf => Or.inl hf, hlz0⟩ hPcov hPdisj2
      rw [hsph1, cs1.hinsideV_eq lvl0]
      exact Or.inr (Or.inl ⟨k, ((hp.1 v hv).2 k hvk).1, hvk⟩)
  have hnode_Og_iff : ∀ (o : Fin 2) (v : ℕ),
      v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts →
      v ∈ ((sph o).D top).verts →
      (R.map.IsNode v ↔ (sph o).M.IsNode v) ∧ (M.IsNode v ↔ (sph o).M.IsNode v) := by
    intro o v hvO hvD
    have hM_out_iff_M : rc.M_out.IsNode v ↔ M.IsNode v := by
      rw [rb.hnodes v]; constructor
      · exact Or.inl
      · rintro (h1 | ⟨u, hu, rfl⟩)
        · exact h1
        · have hvΩ : rc.emb.vEmb u ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_inter ▸
            ⟨(rc.emb.hv_img _).mpr ⟨u, (out.st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1, rfl⟩, hvO⟩)
          have hm : some (rc.emb.vEmb u) ∈ rc.M_out.faceLabs rc.hole_out := by
            rw [rc.hM_out_hole_labs]; exact List.mem_map_of_mem hvΩ
          obtain ⟨z, _, hlz⟩ := flag_of_faceLabs hm; exact ⟨z, hlz⟩
    have hM_iff_sph : M.IsNode v ↔ (sph o).M.IsNode v := by
      rcases fin2_cases o with rfl | rfl
      · rw [hsph0, cs0.hnode_iff v]; constructor
        · intro hn
          obtain ⟨c, hc, hlc⟩ := ((out.hΓ_props top).2.2.2.2.2.2.1 v).mpr ⟨by rwa [hsph0, cs0.hD_eq] at hvD, hn⟩
          exact ⟨c, Or.inl (hΓ1_on_out2 top c hc).1, hlc⟩
        · rintro ⟨z, _, hlz⟩; exact ⟨z, hlz⟩
      · rw [hsph1, cs1.hnode_iff v]; constructor
        · intro hn
          obtain ⟨c, hc, hlc⟩ := ((out.hΓ_props top).2.2.2.2.2.2.2 v).mpr ⟨by rwa [hsph1, cs1.hD_eq] at hvD, hn⟩
          exact ⟨c, Or.inl (hΓ2_on_out1 top c hc).1, hlc⟩
        · rintro ⟨z, _, hlz⟩; exact ⟨z, hlz⟩
    exact ⟨(extra.hM_out_node_iff v hvO).symm.trans (hM_out_iff_M.trans hM_iff_sph), hM_iff_sph⟩
  -- Build the two-hole host rendition via `planarBand_build_host`:
  obtain ⟨ho⟩ := planarBand_build_host T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 R_crop guards
    out extra cs0 cs1 hcs0_ports hcs1_ports sph hsph0 hsph1 Vout Eout rfl rfl hIO_covV hIO_disjE hIO_covE
    hnodes_lt hcells_nd_S hcells_edisj_S hports0_app hports1_app hΓ1_on_out2 hΓ2_on_out1
    hVout_in_band hM_in_band hport_on_open
  exact ⟨{
    Vout := Vout, Eout := Eout, sph := sph
    hVout_def := rfl, hEout_def := rfl
    hD0_eq := cs0.hD_eq, hD1_eq := cs1.hD_eq
    hports0_eq := hcs0_ports, hports1_eq := hcs1_ports
    Vout_sub := hVout_sub, Eout_sub := hEout_sub, contact := hcontact
    ports_Vout := fun o v hv => by rcases fin2_cases o with rfl | rfl; exact Or.inl (Or.inr hv); exact Or.inr hv
    sph_Z := hsph_Z, cells_Eout := hcells_Eout, Vout_meet := hVout_meet
    sites_out := hsites_out, top_disj := htop_disj, foreign := hforeign
    enclose := henclose, enclose_out := henclose_out
    hsite_enter := hsite_enter, hpath_miss_top := hpath_miss_top
    hpath_in_lvl0 := hpath_in_lvl0, hnode_Og_iff := hnode_Og_iff
    htopList0_eq := cs0.htopList_eq, htopList1_eq := cs1.htopList_eq
    host := ho.host, hole := ho.hole, host_rend := ho.host_rend
    host_euler := ho.host_euler, host_orient := ho.host_orient
    hole_inj := ho.hole_inj, hole_disj := ho.hole_disj, host_ordinary := ho.host_ordinary
    rev := ho.rev, hrev0 := ho.hrev0, hrev1 := ho.hrev1
    hole_ports := ho.hole_ports, hole_verts := ho.hole_verts, hole_edges := ho.hole_edges }⟩

end PlanarBundle

end MinorDecomp
