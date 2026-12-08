module

public import MinorDecomp.Society.CapSetup
import Mathlib.Data.Sym.Sym2
import MinorDecomp.Wram.FastArithHook

/-!
# Mixed cylindrical rendition for Lemma 8.7 (Steps 2b–3)

This file builds the mixed cylindrical rendition `R_M` and its exterior disk drawing `D_ext` on the
mixed society `(M_graph, Ω)` for **Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

> Exchange all exterior pieces for their originals and run `Disk` on the society with this auxiliary
> graph. It is cross-free: a cross transfers through the attachment vertices to the drawing with the
> auxiliary graph before the exchanges, which is vortex-free. Every vertex of the auxiliary graph
> belongs to the returned node set. To see this, fix a cross in `J`. Each path uses an edge of `H`:
> a path avoiding `H` tracks a disk arc separating the other path's alternating ends. The open
> vortex lies on one side of that arc. Four disjoint end segments therefore link `C` to `Ω` outside
> `H` and transfer through the exchanges. After three deletions the surviving auxiliary graph can
> reach `Ω` by one of these segments. No omitted component on at most three attachment vertices can
> contain a vertex of that graph.
>
> In the plane incidence drawing returned by `Disk`, the auxiliary graph's vertices are nodes and
> its edges are original edges. If an auxiliary copy shares a cell with two boundary nodes with
> parallel real edges, separate the copies as parallel arcs, preserving their assigned cells.
> Contract the inner cycle to a hub and keep one spoke per vertex of `C`. Open its hub stars,
> restore `H` in the inner disk and erase the auxiliary edges, retaining their boundary arcs in the
> face map. This is a cylinder of the mixed graph `M` in which only the remaining pieces are still
> represented by their bounded replacements.

## Main definitions and results

* `MixedCylinder I`: packages `B_cap`, its 4-linked and 4-neighbour properties, the peeled
  `ExteriorDiskDrawing` `D_ext` on `V_ext = B_cap \ C'` with inner boundary cycle `some C`, and the
  mixed cylindrical rendition `R_M` of `(M_graph, Ω)` with vortex `(H, C)` of depth `≤ d`.
* `build_mixed_cylinder_of_bag`: constructs a `MixedCylinder I`.
-/

namespace MinorDecomp

/-! ## Section 1: Graph-level helpers on `G_cap` and `M_graph` -/

@[expose] public section

namespace LiftInput

/-- Decidable predicate selecting edges of `M_graph` that come from `c_H.edges`. -/
noncomputable def isVortexEdgeM (I : LiftInput) (j : Fin I.M_graph.m) : Bool := by
  classical
  let kept := (List.finRange I.J.m).filter I.keepMEdge
  exact if h : j.1 < kept.length then decide ((kept[j.1]'h).1 ∈ I.cH.edges) else false

/-- The list of edge indices of `M_graph` owned by the vortex `c_H`. -/
noncomputable def cE_M (I : LiftInput) : List ℕ :=
  ((List.finRange I.M_graph.m).filter I.isVortexEdgeM).map Fin.val

end LiftInput

end

public section

namespace LiftInput

/-- Edge lookup for indices `< mKeepEdges.length` in `M_graph`. -/
theorem M_graph_edge_of_lt_kept (I : LiftInput) (j : Fin I.M_graph.m)
    (hj : j.1 < ((List.finRange I.J.m).filter I.keepMEdge).length) :
    I.M_graph.edge j = I.J.edge (((List.finRange I.J.m).filter I.keepMEdge)[j.1]'hj) := by
  have hlen : I.C_M_graph.edges.length = ((List.finRange I.J.m).filter I.keepMEdge).length := by
    simp [C_M_graph, mKeepEdges]
  have hget : I.M_graph.edges[j.1]'j.2 = I.C_M_graph.edges[j.1]'(by omega) := by
    unfold M_graph assemble
    exact List.getElem_append_left (by omega)
  change I.M_graph.edges[j.1]'j.2 = _
  rw [hget]
  simp only [C_M_graph, mKeepEdges, List.getElem_map]

/-- Characterization of `isVortexEdgeM j = true`. -/
theorem isVortexEdgeM_eq_true_iff (I : LiftInput) (j : Fin I.M_graph.m) :
    I.isVortexEdgeM j = true ↔
      ∃ h : j.1 < ((List.finRange I.J.m).filter I.keepMEdge).length,
        (((List.finRange I.J.m).filter I.keepMEdge)[j.1]'h).1 ∈ I.cH.edges := by
  classical
  unfold isVortexEdgeM
  dsimp only
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Membership in `cE_M`. -/
theorem mem_cE_M_iff (I : LiftInput) (j : ℕ) :
    j ∈ I.cE_M ↔ ∃ hj : j < I.M_graph.m, I.isVortexEdgeM ⟨j, hj⟩ = true := by
  simp only [cE_M, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e.2, he⟩
  · rintro ⟨hj, he⟩; exact ⟨⟨j, hj⟩, he, rfl⟩

/-- Every edge of `M_graph` NOT in `cE_M` is literally an edge of `G_cap`. -/
theorem nonvortex_M_edge_in_G_cap (I : LiftInput) (j : Fin I.M_graph.m)
    (hj : j.1 ∉ I.cE_M) :
    I.M_graph.edge j ∈ I.G_cap.edges := by
  have hnotv : I.isVortexEdgeM j = false := by
    cases hb : I.isVortexEdgeM j
    · rfl
    · exfalso; exact hj ((I.mem_cE_M_iff j.1).mpr ⟨j.2, hb⟩)
  let kept := (List.finRange I.J.m).filter I.keepMEdge
  by_cases hlt : j.1 < kept.length
  · have hnotcH : (kept[j.1]'hlt).1 ∉ I.cH.edges := by
      intro hcH
      have htrue := (I.isVortexEdgeM_eq_true_iff j).mpr ⟨hlt, hcH⟩
      rw [hnotv] at htrue; cases htrue
    have hkm : I.keepMEdge (kept[j.1]'hlt) = true :=
      (List.mem_filter.mp (List.getElem_mem hlt)).2
    have hkc : I.keepCapEdge (kept[j.1]'hlt) = true :=
      (I.keepCapEdge_eq_true_iff _).mpr ⟨hnotcH, (I.keepMEdge_eq_true_iff _).mp hkm⟩
    rw [I.M_graph_edge_of_lt_kept j hlt]
    apply List.mem_append_left
    simp only [C_cap_graph, List.mem_append]
    left; left; left; left; left
    simp only [capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨kept[j.1]'hlt, hkc, rfl⟩
  · have hlen : I.C_M_graph.edges.length = kept.length := by simp [C_M_graph, mKeepEdges, kept]
    have hge : I.C_M_graph.edges.length ≤ j.1 := by omega
    have hmem_flat : I.M_graph.edge j ∈
        (List.finRange I.kExt).flatMap (fun i =>
          (I.PGext i).graph.edges.map fun e =>
            (assembleEmb I.C_M_graph I.portsExt I.PGext i e.1,
             assembleEmb I.C_M_graph I.portsExt I.PGext i e.2)) := by
      have hget : I.M_graph.edges[j.1]'j.2 =
          ((List.finRange I.kExt).flatMap (fun i =>
            (I.PGext i).graph.edges.map fun e =>
              (assembleEmb I.C_M_graph I.portsExt I.PGext i e.1,
               assembleEmb I.C_M_graph I.portsExt I.PGext i e.2)))[j.1 - I.C_M_graph.edges.length]'(by
            have hm : j.1 < I.M_graph.edges.length := j.2
            unfold M_graph assemble at hm; rw [List.length_append] at hm; omega) := by
        unfold M_graph assemble
        exact List.getElem_append_right hge
      change I.M_graph.edges[j.1]'j.2 ∈ _
      rw [hget]
      exact List.getElem_mem _
    unfold G_cap assemble
    apply List.mem_append_right
    rw [I.assembleEmb_PG_eq]
    exact hmem_flat

/-- Every vertex of `c_H.verts \ C` is isolated in `G_cap`: no edge of `G_cap` is incident to it. -/
theorem cH_interior_not_in_G_cap_edge (I : LiftInput) {u : ℕ}
    (hu : u ∈ I.cH.verts) (huC : u ∉ I.C) {e : ℕ × ℕ} (he : e ∈ I.G_cap.edges) :
    e.1 ≠ u ∧ e.2 ≠ u := by
  have hu_lt : u < I.J.n := (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.2.1 u hu
  have hu_not_node : ¬ I.R_J.map.IsNode u := fun hN =>
    huC (I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.1 _ I.cH_mem u hu hN)
  have h1 : ∀ w, (w = e.1 ∨ w = e.2) → w ≠ u := by
    intro w hw hwu
    subst w
    unfold G_cap assemble at he
    rw [List.mem_append] at he
    rcases he with hC | hP
    · simp only [C_cap_graph, List.mem_append] at hC
      rcases hC with ((((h | h) | h) | h) | h) | h
      · simp only [capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h
        obtain ⟨eJ, hk, rfl⟩ := h
        have hnotcH : eJ.1 ∉ I.cH.edges := ((I.keepCapEdge_eq_true_iff eJ).mp hk).1
        obtain ⟨cIdx, hcE, _⟩ := I.hRJ_rend.2.2.2.2.2.2.2.2.1 eJ.1 eJ.2
        have hne_c : cIdx ≠ ⟨I.R_J.center, I.hRJ_cyl.1⟩ := fun heq => by
          rw [heq] at hcE; exact hnotcH hcE
        obtain ⟨_, he1, he2⟩ := I.hRJ_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem cIdx.2) eJ.1 hcE
        have hu_in_c : u ∈ I.R_J.cells[cIdx].verts := by
          rcases hw with h' | h'
          · exact h' ▸ he1
          · exact h' ▸ he2
        exact hu_not_node (I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.2 cIdx ⟨I.R_J.center, I.hRJ_cyl.1⟩ hne_c u hu_in_c hu)
      · simp only [ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨t, rfl⟩ := h
        have huΩ : u ∈ I.Ω := by
          rcases hw with h' | h' <;> rw [h'] <;> exact List.getElem_mem _
        obtain ⟨r, _, pos, _, _, hlab⟩ := I.hRJ_rend.2.2.2.1.2
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp huΩ
        exact hu_not_node ⟨I.R_J.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab ⟨idx, hidx⟩⟩
      · simp only [CRimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        rcases hw with h' | h' <;> exact huC (h' ▸ List.getElem_mem _)
      · simp only [C'RimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        rcases hw with h' | h' <;> dsimp only at h' <;> omega
      · simp only [spoke1Edges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        rcases hw with h' | h'
        · dsimp only at h'; omega
        · exact huC (h' ▸ List.getElem_mem _)
      · simp only [spoke2Edges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        rcases hw with h' | h'
        · dsimp only at h'; omega
        · exact huC (h' ▸ List.getElem_mem _)
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
      obtain ⟨j, ep, hep, rfl⟩ := hP
      have hvalid := (I.PGext j).valid ep hep
      have hpt : ∃ x < (I.PGext j).graph.n, assembleEmb I.C_cap_graph I.portsExt I.PGext j x = u := by
        rcases hw with h' | h'
        · exact ⟨ep.1, hvalid.1, h'.symm⟩
        · exact ⟨ep.2, hvalid.2, h'.symm⟩
      obtain ⟨x, _, hxu⟩ := hpt
      by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
      · obtain ⟨p, hp_mem, rfl⟩ := hp
        rw [assembleEmb_port j hp_mem] at hxu
        have hext : I.IsExteriorPiece I.extList[j] := (I.mem_extList_iff _).mp (List.getElem_mem j.2)
        have hp_lt := (I.P_J I.extList[j]).portVert_lt p hp_mem
        have hp_emb := I.A_J.emb_port I.extList[j] p hp_mem
        rw [← hxu] at hu huC
        have hmem := (hext.2 _ hp_lt (hp_emb.symm ▸ hu)).2
        rw [hp_emb] at hmem
        exact huC hmem
      · rw [assembleEmb_priv j hp] at hxu
        have hoff : I.C_cap_graph.n ≤ assembleOffset I.C_cap_graph I.portsExt I.PGext j :=
          Nat.le_add_right _ _
        change I.J.n + I.C.length ≤ _ at hoff
        omega
  exact ⟨h1 e.1 (Or.inl rfl), h1 e.2 (Or.inr rfl)⟩

/-- Every vertex of `C'` is isolated in `M_graph`. -/
theorem C'_not_in_M_graph_edge (I : LiftInput) {u : ℕ} (hu : u ∈ I.C')
    {e : ℕ × ℕ} (he : e ∈ I.M_graph.edges) : e.1 ≠ u ∧ e.2 ≠ u := by
  obtain ⟨hu1, hu2⟩ := I.mem_C'_iff.mp hu
  have h1 : ∀ w, (w = e.1 ∨ w = e.2) → w ≠ u := by
    intro w hw hwu
    subst w
    unfold M_graph assemble at he
    rw [List.mem_append] at he
    rcases he with hC | hP
    · simp only [C_M_graph, mKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hC
      obtain ⟨eJ, _, rfl⟩ := hC
      have hv : (I.J.edge eJ).1 < I.J.n ∧ (I.J.edge eJ).2 < I.J.n := I.hSJ.1 _ (List.getElem_mem eJ.2)
      rcases hw with h' | h' <;> omega
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
      obtain ⟨j, ep, hep, rfl⟩ := hP
      have hvalid := (I.PGext j).valid ep hep
      have hpt : ∃ x < (I.PGext j).graph.n, assembleEmb I.C_M_graph I.portsExt I.PGext j x = u := by
        rcases hw with h' | h'
        · exact ⟨ep.1, hvalid.1, h'.symm⟩
        · exact ⟨ep.2, hvalid.2, h'.symm⟩
      obtain ⟨x, _, hxu⟩ := hpt
      by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
      · obtain ⟨p, hp_mem, rfl⟩ := hp
        rw [assembleEmb_port j hp_mem] at hxu
        have hp_lt : p < I.J.n := I.A_J.R_lt p (I.A_J.ports_subset _ hp_mem)
        omega
      · rw [assembleEmb_priv j hp] at hxu
        have hoff : I.C_M_graph.n ≤ assembleOffset I.C_M_graph I.portsExt I.PGext j :=
          Nat.le_add_right _ _
        change I.J.n + I.C.length ≤ _ at hoff
        omega
  exact ⟨h1 e.1 (Or.inl rfl), h1 e.2 (Or.inr rfl)⟩

/-- Exact `G_cap`-neighbours of `C'[r] = J.n + r`. -/
theorem G_cap_adj_C'_iff (I : LiftInput) (r : Fin I.C.length) (v : ℕ) :
    I.G_cap.adj.Adj (I.C'[r.1]'(by rw [I.C'_length]; exact r.2)) v ↔
      v = I.C[r] ∨
      v = I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)) ∨
      v = I.C'[(r.1 + I.C.length - 1) % I.C.length]'(by
        have hC4 := I.four_le_Ω_and_C.2; rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) ∨
      v = I.C'[(r.1 + 1) % I.C.length]'(by
        have hC4 := I.four_le_Ω_and_C.2; rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) := by
  have hC4 := I.four_le_Ω_and_C.2
  have hr_lt : r.1 < I.C.length := r.2
  rw [I.C'_get r,
    I.C'_get ⟨(r.1 + I.C.length - 1) % I.C.length, Nat.mod_lt _ (by omega)⟩,
    I.C'_get ⟨(r.1 + 1) % I.C.length, Nat.mod_lt _ (by omega)⟩]
  dsimp only
  constructor
  · rintro ⟨_, e, he, hjoins⟩
    unfold G_cap assemble at he
    rw [List.mem_append] at he
    rcases he with hC | hP
    · simp only [C_cap_graph, List.mem_append] at hC
      rcases hC with ((((h | h) | h) | h) | h) | h
      · simp only [capKeepEdges, List.mem_map] at h
        obtain ⟨eJ, _, rfl⟩ := h
        have hv : (I.J.edge eJ).1 < I.J.n ∧ (I.J.edge eJ).2 < I.J.n := I.hSJ.1 _ (List.getElem_mem eJ.2)
        rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      · simp only [ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨t, rfl⟩ := h
        have h1 : I.Ω[t] < I.J.n := I.hSJ.2.2 _ (List.getElem_mem t.2)
        have h2 : I.Ω[(t.1 + 1) % I.Ω.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.1; omega)) < I.J.n :=
          I.hSJ.2.2 _ (List.getElem_mem _)
        rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
      · simp only [CRimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r', rfl⟩ := h
        have h1 : I.C[r'] < I.J.n := I.C_lt (List.getElem_mem r'.2)
        have h2 : I.C[(r'.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) < I.J.n :=
          I.C_lt (List.getElem_mem _)
        rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩ <;> omega
      · simp only [C'RimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r', rfl⟩ := h
        have hr'_lt : r'.1 < I.C.length := r'.2
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2
          have hr' : r'.1 = r.1 := by omega
          right; right; right; rw [← h2, hr']
        · dsimp only at h1 h2
          have hm : (r'.1 + 1) % I.C.length = r.1 := by omega
          have hr' : r'.1 = (r.1 + I.C.length - 1) % I.C.length := by
            by_cases h0 : r.1 = 0
            · rw [h0] at hm ⊢
              have hlt' : r'.1 + 1 = I.C.length := by
                by_cases hlt : r'.1 + 1 < I.C.length
                · rw [Nat.mod_eq_of_lt hlt] at hm; omega
                · omega
              rw [show 0 + I.C.length - 1 = I.C.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              omega
            · have hlt : r'.1 + 1 < I.C.length := by
                by_contra hge
                have : r'.1 + 1 = I.C.length := by omega
                rw [this, Nat.mod_self] at hm; omega
              rw [Nat.mod_eq_of_lt hlt] at hm
              rw [show r.1 + I.C.length - 1 = I.C.length + (r.1 - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
              omega
          right; right; left; rw [← h1, hr']
      · simp only [spoke1Edges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r', rfl⟩ := h
        have hc : I.C[r'] < I.J.n := I.C_lt (List.getElem_mem r'.2)
        rcases hjoins with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hr' : r' = r := Fin.ext (by omega)
          left; rw [← h2, hr']
        · dsimp only at h2; omega
      · simp only [spoke2Edges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r', rfl⟩ := h
        have hc : I.C[(r'.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) < I.J.n :=
          I.C_lt (List.getElem_mem _)
        rcases hjoins with ⟨h1, h2⟩ | ⟨_, h2⟩
        · dsimp only at h1 h2
          have hr' : r'.1 = r.1 := by omega
          right; left; rw [← h2]; simp [hr']
        · dsimp only at h2; omega
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
      obtain ⟨j, ep, hep, rfl⟩ := hP
      have hvalid := (I.PGext j).valid ep hep
      have hpt : ∃ x < (I.PGext j).graph.n,
          assembleEmb I.C_cap_graph I.portsExt I.PGext j x = I.J.n + r.1 := by
        rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨ep.1, hvalid.1, h1⟩
        · exact ⟨ep.2, hvalid.2, h2⟩
      obtain ⟨x, _, hxu⟩ := hpt
      by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
      · obtain ⟨p, hp_mem, rfl⟩ := hp
        rw [assembleEmb_port j hp_mem] at hxu
        have hp_lt : p < I.J.n := I.A_J.R_lt p (I.A_J.ports_subset _ hp_mem)
        omega
      · rw [assembleEmb_priv j hp] at hxu
        have hoff : I.C_cap_graph.n ≤ assembleOffset I.C_cap_graph I.portsExt I.PGext j :=
          Nat.le_add_right _ _
        change I.J.n + I.C.length ≤ _ at hoff
        omega
  · intro hv
    rcases hv with rfl | rfl | rfl | rfl
    · have hltC : I.C[r] < I.J.n := I.C_lt (List.getElem_mem r.2)
      refine ⟨by omega, (I.J.n + r.1, I.C[r]), ?_, Or.inl ⟨rfl, rfl⟩⟩
      apply List.mem_append_left; simp only [C_cap_graph, List.mem_append]
      left; right
      simp only [spoke1Edges, List.mem_map, List.mem_finRange, true_and]; exact ⟨r, rfl⟩
    · have hltC : I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) < I.J.n :=
        I.C_lt (List.getElem_mem _)
      refine ⟨by omega,
        (I.J.n + r.1, I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega))), ?_, Or.inl ⟨rfl, rfl⟩⟩
      apply List.mem_append_left; simp only [C_cap_graph, List.mem_append]
      right
      simp only [spoke2Edges, List.mem_map, List.mem_finRange, true_and]; exact ⟨r, rfl⟩
    · let r' : Fin I.C.length := ⟨(r.1 + I.C.length - 1) % I.C.length, Nat.mod_lt _ (by omega)⟩
      have hsucc : (r'.1 + 1) % I.C.length = r.1 := by
        dsimp only [r']
        rw [Nat.mod_add_mod, show r.1 + I.C.length - 1 + 1 = r.1 + I.C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
      have hne : I.J.n + r.1 ≠ I.J.n + r'.1 := by
        intro heq; have hr_eq : r.1 = r'.1 := by omega
        dsimp only [r'] at hr_eq
        by_cases h0 : r.1 = 0
        · rw [h0, show 0 + I.C.length - 1 = I.C.length - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hr_eq
          omega
        · rw [show r.1 + I.C.length - 1 = I.C.length + (r.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at hr_eq
          omega
      refine ⟨hne, (I.J.n + r'.1, I.J.n + (r'.1 + 1) % I.C.length), ?_, Or.inr ⟨rfl, by rw [hsucc]⟩⟩
      apply List.mem_append_left; simp only [C_cap_graph, List.mem_append]
      left; left; right
      simp only [C'RimEdges, List.mem_map, List.mem_finRange, true_and]; exact ⟨r', rfl⟩
    · have hne : I.J.n + r.1 ≠ I.J.n + (r.1 + 1) % I.C.length := by
        intro heq; have hm : r.1 = (r.1 + 1) % I.C.length := by omega
        by_cases hlast : r.1 + 1 < I.C.length
        · rw [Nat.mod_eq_of_lt hlast] at hm; omega
        · have : r.1 + 1 = I.C.length := by omega
          rw [this, Nat.mod_self] at hm; omega
      refine ⟨hne, (I.J.n + r.1, I.J.n + (r.1 + 1) % I.C.length), ?_, Or.inl ⟨rfl, rfl⟩⟩
      apply List.mem_append_left; simp only [C_cap_graph, List.mem_append]
      left; left; right
      simp only [C'RimEdges, List.mem_map, List.mem_finRange, true_and]; exact ⟨r, rfl⟩

/-- Consecutive vertices of `C` are adjacent in `G_cap`. -/
theorem G_cap_adj_C_step (I : LiftInput) (r : Fin I.C.length) :
    I.G_cap.adj.Adj I.C[r] (I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega))) := by
  have hC4 := I.four_le_Ω_and_C.2
  have hr_lt : r.1 < I.C.length := r.2
  have hne : I.C[r] ≠ I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) := by
    intro heq
    have hm := (List.Nodup.getElem_inj_iff I.C_nodup).mp heq
    by_cases hlt : r.1 + 1 < I.C.length
    · rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · have : r.1 + 1 = I.C.length := by omega
      rw [this, Nat.mod_self] at hm; omega
  refine ⟨hne, (I.C[r], I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega))), ?_, Or.inl ⟨rfl, rfl⟩⟩
  apply List.mem_append_left; simp only [C_cap_graph, List.mem_append]
  left; left; left; right
  simp only [CRimEdges, List.mem_map, List.mem_finRange, true_and]; exact ⟨r, rfl⟩

end LiftInput

end

/-! ## Section 2: `B_cap` keeps `C ∪ C'` and drops `c_H.verts \ C` -/

/-- First entry into `B` along a walk in `K` starting outside `B` and ending in `B`. -/
private theorem first_hit_in_bag {K : Graph} (hK : K.IsValid) {B : Finset ℕ} {a b : ℕ}
    (ha_lt : a < K.n) (ha_notB : a ∉ B) (hbB : b ∈ B) (w : K.adj.Walk a b) :
    ∃ z ∈ w.support, z ∈ omittedCompNbrs K B a := by
  induction w with
  | nil => exact absurd hbB ha_notB
  | @cons x y c hxy q ih =>
    have hy_lt : y < K.n := (hK.adj_lt hxy).2
    by_cases hyB : y ∈ B
    · refine ⟨y, by simp, (mem_omittedCompNbrs_iff ⟨ha_lt, ha_notB⟩).mpr
        ⟨hyB, x, ⟨ha_lt, ha_notB⟩, SimpleGraph.Reachable.refl _, hxy⟩⟩
    · obtain ⟨z, hz_supp, hz_nbr⟩ := ih hy_lt hyB hbB
      have hstep : (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ B}).Adj
          ⟨x, ha_lt, ha_notB⟩ ⟨y, hy_lt, hyB⟩ := hxy
      rw [← omittedCompNbrs_eq_of_reachable ⟨ha_lt, ha_notB⟩ ⟨hy_lt, hyB⟩ hstep.reachable] at hz_nbr
      exact ⟨z, by simp [hz_supp], hz_nbr⟩

/-- Every vertex of `C ∪ C'` lies in the 4-linked bag `B_cap` of `(G_cap, Ω)`. -/
public theorem CC'_subset_B_cap (I : LiftInput) {B_cap : Finset ℕ}
    (hB_link : IsLinkedBag I.G_cap I.Ω.toFinset B_cap 4) :
    (∀ v ∈ I.C, v ∈ B_cap) ∧ (∀ v ∈ I.C', v ∈ B_cap) := by
  classical
  have hC4 := I.four_le_Ω_and_C.2
  let m := I.C.length
  let pos : Fin (2 * m) → ℕ := fun i =>
    if i.1 % 2 = 0 then I.C[i.1 / 2]'(by have := i.2; omega)
    else I.C'[i.1 / 2]'(by have := i.2; rw [I.C'_length]; omega)
  have hpos_inj : Function.Injective pos := by
    intro a b hab
    have hdisj : ∀ x ∈ I.C, ∀ y ∈ I.C', x ≠ y := (List.nodup_append.mp I.CC'_nodup).2.2
    dsimp only [pos] at hab
    split_ifs at hab with ha hb hb
    · have := (List.Nodup.getElem_inj_iff I.C_nodup).mp hab; exact Fin.ext (by omega)
    · exact absurd hab (hdisj _ (List.getElem_mem _) _ (List.getElem_mem _))
    · exact absurd hab.symm (hdisj _ (List.getElem_mem _) _ (List.getElem_mem _))
    · have := (List.Nodup.getElem_inj_iff I.C'_nodup).mp hab; exact Fin.ext (by omega)
  have hstep1 : ∀ i : Fin (2 * m),
      I.G_cap.adj.Adj (pos i) (pos ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hi : i.1 < 2 * m := i.2
    dsimp only [pos]
    by_cases hev : i.1 % 2 = 0
    · have hlt : i.1 + 1 < 2 * m := by omega
      have hodd : (i.1 + 1) % (2 * m) % 2 ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hdiv : (i.1 + 1) % (2 * m) / 2 = i.1 / 2 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp only [hev, hodd, ↓reduceIte]
      have hadj := (I.G_cap_adj_C'_iff ⟨i.1 / 2, by omega⟩ I.C[i.1 / 2]).mpr (Or.inl rfl)
      have hEq : I.C'[(i.1 + 1) % (2 * m) / 2]'(by rw [I.C'_length]; omega) =
          I.C'[i.1 / 2]'(by rw [I.C'_length]; omega) := by simp [hdiv]
      rw [hEq]; exact hadj.symm
    · have hev2 : (i.1 + 1) % (2 * m) % 2 = 0 := by
        by_cases hlt : i.1 + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : i.1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self]
      have hdiv : (i.1 + 1) % (2 * m) / 2 = (i.1 / 2 + 1) % m := by
        by_cases hlt : i.1 + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : i.1 / 2 + 1 < m)]; omega
        · have : i.1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self, show i.1 / 2 + 1 = m by omega, Nat.mod_self]
      have hdiv_lt : (i.1 + 1) % (2 * m) / 2 < m := by rw [hdiv]; exact Nat.mod_lt _ (by omega)
      simp only [hev, hev2, ↓reduceIte]
      have hadj := (I.G_cap_adj_C'_iff ⟨i.1 / 2, by omega⟩
        (I.C[(i.1 / 2 + 1) % m]'(Nat.mod_lt _ (by omega)))).mpr (Or.inr (Or.inl rfl))
      have hEq : I.C[(i.1 + 1) % (2 * m) / 2]'hdiv_lt =
          I.C[(i.1 / 2 + 1) % m]'(Nat.mod_lt _ (by omega)) := by simp [hdiv]
      rw [hEq]; exact hadj
  have hstep2 : ∀ i : Fin (2 * m),
      I.G_cap.adj.Adj (pos i) (pos ⟨(i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hi : i.1 < 2 * m := i.2
    dsimp only [pos]
    by_cases hev : i.1 % 2 = 0
    · have hev2 : (i.1 + 2) % (2 * m) % 2 = 0 := by
        by_cases hlt : i.1 + 2 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : i.1 + 2 = 2 * m := by omega
          rw [this, Nat.mod_self]
      have hdiv : (i.1 + 2) % (2 * m) / 2 = (i.1 / 2 + 1) % m := by
        by_cases hlt : i.1 + 2 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : i.1 / 2 + 1 < m)]; omega
        · have : i.1 + 2 = 2 * m := by omega
          rw [this, Nat.mod_self, show i.1 / 2 + 1 = m by omega, Nat.mod_self]
      have hdiv_lt : (i.1 + 2) % (2 * m) / 2 < m := by rw [hdiv]; exact Nat.mod_lt _ (by omega)
      simp only [hev, hev2, ↓reduceIte]
      have hadj := I.G_cap_adj_C_step ⟨i.1 / 2, by omega⟩
      have hEq : I.C[(i.1 + 2) % (2 * m) / 2]'hdiv_lt =
          I.C[(i.1 / 2 + 1) % m]'(Nat.mod_lt _ (by omega)) := by simp [hdiv]
      rw [hEq]; exact hadj
    · have hodd2 : (i.1 + 2) % (2 * m) % 2 ≠ 0 := by
        by_cases hlt : i.1 + 2 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : i.1 + 2 = 2 * m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]; decide
      have hdiv : (i.1 + 2) % (2 * m) / 2 = (i.1 / 2 + 1) % m := by
        by_cases hlt : i.1 + 2 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : i.1 / 2 + 1 < m)]; omega
        · have : i.1 + 2 = 2 * m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
            show i.1 / 2 + 1 = m by omega, Nat.mod_self]
      have hdiv_lt : (i.1 + 2) % (2 * m) / 2 < m := by rw [hdiv]; exact Nat.mod_lt _ (by omega)
      simp only [hev, hodd2, ↓reduceIte]
      have hadj := (I.G_cap_adj_C'_iff ⟨i.1 / 2, by omega⟩
        (I.C'[(i.1 / 2 + 1) % m]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega)))).mpr
        (Or.inr (Or.inr (Or.inr rfl)))
      have hEq : I.C'[(i.1 + 2) % (2 * m) / 2]'(by rw [I.C'_length]; exact hdiv_lt) =
          I.C'[(i.1 / 2 + 1) % m]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) := by simp [hdiv]
      rw [hEq]; exact hadj
  have hmem_pos : ∀ a : Fin (2 * m), pos a ∈ B_cap := by
    intro a
    have ha_div : a.1 / 2 < I.C.length := by have := a.2; omega
    by_contra hnotB
    have ha_lt : pos a < I.G_cap.n := by
      have hctx := (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap).ctx_lt
      dsimp only [pos]
      split_ifs
      · exact hctx _ (Finset.mem_range.mpr (by
          change I.C[a.1 / 2]'ha_div < I.J.n + I.C.length
          have := I.C_lt (List.getElem_mem ha_div); omega))
      · exact hctx _ (Finset.mem_range.mpr (by
          change I.C'[a.1 / 2]'(by rw [I.C'_length]; exact ha_div) < I.J.n + I.C.length
          rw [I.C'_get ⟨a.1 / 2, ha_div⟩]; dsimp only; omega))
    let N := omittedCompNbrs I.G_cap B_cap (pos a)
    have hN_card : N.card ≤ 3 := Nat.lt_succ_iff.mp (hB_link.2.2.1 (pos a) ha_lt hnotB)
    have hN_sub : N ⊆ B_cap := fun x hx => (Finset.mem_filter.mp hx).1
    obtain ⟨P, hdisj⟩ := I.cap_has_four_disjoint_paths
    have hex_avoid : ∃ t : Fin 4, ∀ v ∈ (P t).walk.support, v ∉ N := by
      by_contra hall
      push Not at hall
      choose f hf_supp hf_N using hall
      have hf_inj : Function.Injective f := by
        intro t₁ t₂ heq
        by_contra hne
        exact hdisj t₁ t₂ hne (f t₁) (hf_supp t₁) (heq ▸ hf_supp t₂)
      have hle : 4 ≤ N.card := by
        have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4))) (t := N)
          f (fun t _ => hf_N t) (fun t₁ _ t₂ _ h => hf_inj h)
        simpa using this
      omega
    obtain ⟨t, ht_avoid⟩ := hex_avoid
    have hst_C : (P t).start ∈ I.C := List.mem_toFinset.mp (P t).start_mem
    obtain ⟨r, hr, hCr⟩ := List.mem_iff_getElem.mp hst_C
    let b : Fin (2 * m) := ⟨2 * r, by omega⟩
    have hpos_b : pos b = (P t).start := by
      dsimp only [pos, b]
      simp [Nat.mul_mod_right, hCr]
    have ha_notN : pos a ∉ N := fun h => hnotB (hN_sub h)
    have hb_notN : pos b ∉ N := by
      rw [hpos_b]; exact ht_avoid _ (P t).walk.start_mem_support
    obtain ⟨w₁, hw₁⟩ := cap_connected_after_three_deletions hC4 hpos_inj hstep1 hstep2 hN_card ha_notN hb_notN
    let w : I.G_cap.adj.Walk (pos a) (P t).finish := (w₁.copy rfl hpos_b).append (P t).walk
    have hw_avoid : ∀ v ∈ w.support, v ∉ N := by
      intro v hv
      have hmem := SimpleGraph.Walk.support_append (w₁.copy rfl hpos_b) (P t).walk ▸ hv
      rcases List.mem_append.mp hmem with h1 | h2
      · rw [SimpleGraph.Walk.support_copy] at h1; exact hw₁ v h1
      · exact ht_avoid v (List.mem_of_mem_tail h2)
    have hfin_B : (P t).finish ∈ B_cap := hB_link.1 (P t).finish_mem
    obtain ⟨z, hz_supp, hz_N⟩ := first_hit_in_bag I.G_cap_isValid ha_lt hnotB hfin_B w
    exact hw_avoid z hz_supp hz_N
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
    have := hmem_pos ⟨2 * r, by omega⟩
    dsimp only [pos] at this; simpa [Nat.mul_mod_right] using this
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [I.C'_length] at hr
    have := hmem_pos ⟨2 * r + 1, by omega⟩
    dsimp only [pos] at this
    have h1 : (2 * r + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * r + 1) / 2 = r := by omega
    simp only [h1, ↓reduceIte, h2] at this
    exact this

/-- Every vertex of `c_H.verts \ C` is omitted from `B_cap`. -/
public theorem cH_interior_not_mem_B_cap (I : LiftInput) {B_cap : Finset ℕ}
    (hB_4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U I.Ω.toFinset →
      4 ≤ (torsoNbrs I.G_cap B_cap U).card)
    {u : ℕ} (hu : u ∈ I.cH.verts) (huC : u ∉ I.C) : u ∉ B_cap := by
  intro huB
  have huΩ : u ∉ I.Ω := by
    intro hΩ
    obtain ⟨r, _, pos, _, _, hlab⟩ := I.hRJ_rend.2.2.2.1.2
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hΩ
    exact huC (I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.1 _ I.cH_mem _ hu
      ⟨I.R_J.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab ⟨idx, hidx⟩⟩)
  have h4 := hB_4 {u} (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr huB)
    (Finset.disjoint_singleton_left.mpr (by simpa using huΩ))
  have hempty : torsoNbrs I.G_cap B_cap {u} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [torsoNbrs, Finset.mem_filter, Finset.mem_singleton] at hw
    obtain ⟨_, _, _, rfl, _, _, _, hadj⟩ := hw
    rcases hadj with hdir | ⟨w₁, _, _, _, _, h1, _⟩
    · obtain ⟨_, e, he, hjoins⟩ := hdir
      obtain ⟨h1, h2⟩ := I.cH_interior_not_in_G_cap_edge hu huC he
      rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact h1 ha
      · exact h2 hb
    · obtain ⟨_, e, he, hjoins⟩ := h1
      obtain ⟨h1', h2'⟩ := I.cH_interior_not_in_G_cap_edge hu huC he
      rcases hjoins with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact h2' hb
      · exact h1' ha
  rw [hempty, Finset.card_empty] at h4
  omega

/-- Exact torso neighbours of `C'[r]` inside `B_cap`. -/
public theorem setTorso_adj_C'_iff (I : LiftInput) {B_cap : Finset ℕ}
    (hC_sub : ∀ v ∈ I.C, v ∈ B_cap) (hC'_sub : ∀ v ∈ I.C', v ∈ B_cap)
    (r : Fin I.C.length) (v : ℕ) (hv : v ∈ B_cap) :
    (setTorso I.G_cap B_cap).Adj (I.C'[r.1]'(by rw [I.C'_length]; exact r.2)) v ↔
      v = I.C[r] ∨
      v = I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)) ∨
      v = I.C'[(r.1 + I.C.length - 1) % I.C.length]'(by
        have hC4 := I.four_le_Ω_and_C.2; rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) ∨
      v = I.C'[(r.1 + 1) % I.C.length]'(by
        have hC4 := I.four_le_Ω_and_C.2; rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) := by
  have hrB : I.C'[r.1]'(by rw [I.C'_length]; exact r.2) ∈ B_cap := hC'_sub _ (List.getElem_mem _)
  constructor
  · rintro ⟨_, _, _, hdir | ⟨w₁, hw₁, _, _, _, h1, _⟩⟩
    · exact (I.G_cap_adj_C'_iff r v).mp hdir
    · exfalso
      have hnbr := (I.G_cap_adj_C'_iff r w₁).mp h1.symm
      rcases hnbr with rfl | rfl | rfl | rfl
      · exact hw₁.2 (hC_sub _ (List.getElem_mem _))
      · exact hw₁.2 (hC_sub _ (List.getElem_mem _))
      · exact hw₁.2 (hC'_sub _ (List.getElem_mem _))
      · exact hw₁.2 (hC'_sub _ (List.getElem_mem _))
  · intro hv_cases
    have hadj := (I.G_cap_adj_C'_iff r v).mpr hv_cases
    exact ⟨hadj.ne, hrB, hv, Or.inl hadj⟩

/-! ## Section 3: Vortex transaction depth and dummy vertices -/

/-- Every transaction in `(M_graph, c_H.verts, cE_M, C)` transfers to `(J, c_H.verts, c_H.edges, C)`
and therefore has order at most `I.d`. -/
private theorem vortex_M_transactions_le_d (I : LiftInput) (T : Transaction)
    (hT : T.IsTransactionIn I.M_graph {v | v ∈ I.cH.verts} {j | j ∈ I.cE_M} I.C) :
    T.paths.length ≤ I.d := by
  let kept := (List.finRange I.J.m).filter I.keepMEdge
  let mapEdge : ℕ → ℕ := fun j =>
    if h : j < kept.length then (kept[j]'h).1 else 0
  let mapPath : Path → Path := fun P => ⟨P.verts, P.edges.map mapEdge⟩
  let T' : Transaction := ⟨T.paths.map mapPath⟩
  have hT' : T'.IsTransactionIn I.J {v | v ∈ I.cH.verts} {j | j ∈ I.cH.edges} I.C := by
    obtain ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩ := hT
    refine ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩
    · intro P' hP'
      simp only [T', List.mem_map] at hP'
      obtain ⟨P, hP, rfl⟩ := hP'
      obtain ⟨⟨hne, hnd, hlen, hV, hedges⟩, hinner⟩ := hpaths P hP
      refine ⟨⟨hne, hnd, by simp [mapPath, hlen], hV, ?_⟩, hinner⟩
      intro i
      have hi : i.1 < P.edges.length := by simpa [mapPath] using i.2
      obtain ⟨hm, hcEM, hjoins⟩ := hedges ⟨i.1, hi⟩
      obtain ⟨_, hisv⟩ := (I.mem_cE_M_iff _).mp hcEM
      obtain ⟨hlt, hcHJ⟩ := (I.isVortexEdgeM_eq_true_iff ⟨P.edges[i.1]'hi, hm⟩).mp hisv
      have hmeq : mapEdge (P.edges[i.1]'hi) = (kept[P.edges[i.1]'hi]'hlt).1 := by
        dsimp only [mapEdge]
        split_ifs with h'
        · rfl
        · exact (h' hlt).elim
      have hget : (mapPath P).edges[i] = (kept[P.edges[i.1]'hi]'hlt).1 := by
        simp only [mapPath, Fin.getElem_fin, List.getElem_map]; exact hmeq
      refine ⟨by rw [hget]; exact (kept[P.edges[i.1]'hi]'hlt).2, by rw [hget]; exact hcHJ, ?_⟩
      have hedge_eq : I.J.edge ⟨(mapPath P).edges[i], by rw [hget]; exact (kept[P.edges[i.1]'hi]'hlt).2⟩ =
          I.M_graph.edge ⟨P.edges[i.1]'hi, hm⟩ := by
        rw [I.M_graph_edge_of_lt_kept ⟨P.edges[i.1]'hi, hm⟩ hlt]
        congr 1; exact Fin.ext hget
      rw [hedge_eq]; exact hjoins
    · intro i j hij v hvi hvj
      have hi : i.1 < T.paths.length := by simpa [T'] using i.2
      have hj : j.1 < T.paths.length := by simpa [T'] using j.2
      have hvi' : v ∈ T.paths[i.1].verts := by simpa [T', mapPath] using hvi
      have hvj' : v ∈ T.paths[j.1].verts := by simpa [T', mapPath] using hvj
      exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun h => hij (Fin.ext (congrArg (Fin.val : Fin T.paths.length → ℕ) h))) v hvi' hvj'
    · intro P' hP'
      simp only [T', List.mem_map] at hP'
      obtain ⟨P, hP, rfl⟩ := hP'
      exact hends P hP
  have hle := I.hRJ_depth I.cH I.cH_mem I.four_le_Ω_and_C.2 T' hT'
  simpa [T'] using hle

/-- Old private vertices of exterior `P_J` pieces are isolated in `G_cap`. -/
private theorem oldExtPriv_not_in_G_cap_edge (I : LiftInput) {w : ℕ}
    (hw_lt : w < I.J.n) (j0 : Fin I.kExt) (x0 : ℕ) (hx0 : x0 < (I.PJext j0).graph.n)
    (hxw : I.A_J.emb I.extList[j0] x0 = w) (hwR : w ∉ I.R)
    {e : ℕ × ℕ} (he : e ∈ I.G_cap.edges) : e.1 ≠ w ∧ e.2 ≠ w := by
  have h1 : ∀ u, (u = e.1 ∨ u = e.2) → u ≠ w := by
    intro u hu huw
    subst u
    unfold LiftInput.G_cap assemble at he
    rw [List.mem_append] at he
    rcases he with hC | hP
    · simp only [LiftInput.C_cap_graph, List.mem_append] at hC
      rcases hC with ((((h | h) | h) | h) | h) | h
      · simp only [LiftInput.capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h
        obtain ⟨eJ, hk, rfl⟩ := h
        have hnoext := ((I.keepCapEdge_eq_true_iff eJ).mp hk).2
        rcases I.A_J.edge_cover eJ with ⟨be, hbe⟩ | ⟨i, f, hif⟩
        · have hR := I.A_J.base_edges_in_R _ (List.getElem_mem be.2)
          have heq := I.A_J.baseEdge_eq be; rw [hbe] at heq
          rcases hu with h' | h'
          · exact hwR (h' ▸ heq ▸ hR.1)
          · exact hwR (h' ▸ heq ▸ hR.2)
        · have hne : i ≠ I.extList[j0] := fun h => by subst h; exact hnoext j0 f hif
          have hfv := (I.P_J i).valid _ (List.getElem_mem f.2)
          have heq := I.A_J.pieceEdge_eq i f; rw [hif] at heq
          rcases hu with h' | h'
          · exact hwR (hxw ▸ I.A_J.private_disjoint _ _ hne.symm x0 hx0 _ hfv.1
              (hxw.trans (h'.trans (congrArg Prod.fst heq))))
          · exact hwR (hxw ▸ I.A_J.private_disjoint _ _ hne.symm x0 hx0 _ hfv.2
              (hxw.trans (h'.trans (congrArg Prod.snd heq))))
      · simp only [LiftInput.ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨t, rfl⟩ := h
        rcases hu with h' | h'
        · exact hwR (I.hΩR (List.mem_toFinset.mpr (h' ▸ List.getElem_mem _)))
        · exact hwR (I.hΩR (List.mem_toFinset.mpr (h' ▸ List.getElem_mem _)))
      · simp only [LiftInput.CRimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        have hwC : w ∈ I.C := by rcases hu with h' | h' <;> exact h' ▸ List.getElem_mem _
        have hext : I.IsExteriorPiece I.extList[j0] := (I.mem_extList_iff _).mp (List.getElem_mem j0.2)
        have hmem := (hext.2 x0 hx0 (hxw.symm ▸ (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 w hwC)).1
        rw [hxw] at hmem; exact hwR (I.A_J.ports_subset _ hmem)
      · simp only [LiftInput.C'RimEdges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h; rcases hu with h' | h' <;> dsimp only at h' <;> omega
      · simp only [LiftInput.spoke1Edges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        rcases hu with h' | h'
        · dsimp only at h'; omega
        · have hwC : w ∈ I.C := h' ▸ List.getElem_mem _
          have hext : I.IsExteriorPiece I.extList[j0] := (I.mem_extList_iff _).mp (List.getElem_mem j0.2)
          have hmem := (hext.2 x0 hx0 (hxw.symm ▸ (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 w hwC)).1
          rw [hxw] at hmem; exact hwR (I.A_J.ports_subset _ hmem)
      · simp only [LiftInput.spoke2Edges, List.mem_map, List.mem_finRange, true_and] at h
        obtain ⟨r, rfl⟩ := h
        rcases hu with h' | h'
        · dsimp only at h'; omega
        · have hwC : w ∈ I.C := h' ▸ List.getElem_mem _
          have hext : I.IsExteriorPiece I.extList[j0] := (I.mem_extList_iff _).mp (List.getElem_mem j0.2)
          have hmem := (hext.2 x0 hx0 (hxw.symm ▸ (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 w hwC)).1
          rw [hxw] at hmem; exact hwR (I.A_J.ports_subset _ hmem)
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
      obtain ⟨j, ep, hep, rfl⟩ := hP
      have hvalid := (I.PGext j).valid ep hep
      have hpt : ∃ x < (I.PGext j).graph.n, assembleEmb I.C_cap_graph I.portsExt I.PGext j x = w := by
        rcases hu with h' | h'
        · exact ⟨ep.1, hvalid.1, h'.symm⟩
        · exact ⟨ep.2, hvalid.2, h'.symm⟩
      obtain ⟨x, _, hxw'⟩ := hpt
      by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
      · obtain ⟨p, hp_mem, rfl⟩ := hp
        rw [assembleEmb_port j hp_mem] at hxw'
        exact hwR (hxw' ▸ I.A_J.ports_subset _ hp_mem)
      · rw [assembleEmb_priv j hp] at hxw'
        have hoff : I.C_cap_graph.n ≤ assembleOffset I.C_cap_graph I.portsExt I.PGext j :=
          Nat.le_add_right _ _
        change I.J.n + I.C.length ≤ _ at hoff
        omega
  exact ⟨h1 e.1 (Or.inl rfl), h1 e.2 (Or.inr rfl)⟩

/-- Old private vertices of exterior `P_J` pieces are omitted from `B_cap`. -/
private theorem oldExtPriv_not_mem_B_cap (I : LiftInput) {B_cap : Finset ℕ}
    (hB_4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U I.Ω.toFinset →
      4 ≤ (torsoNbrs I.G_cap B_cap U).card)
    {w : ℕ} (hw_lt : w < I.J.n) (j0 : Fin I.kExt) (x0 : ℕ) (hx0 : x0 < (I.PJext j0).graph.n)
    (hxw : I.A_J.emb I.extList[j0] x0 = w) (hwR : w ∉ I.R) : w ∉ B_cap := by
  intro hwB
  have hwΩ : w ∉ I.Ω := fun hΩ => hwR (I.hΩR (List.mem_toFinset.mpr hΩ))
  have h4 := hB_4 {w} (Finset.singleton_nonempty w) (Finset.singleton_subset_iff.mpr hwB)
    (Finset.disjoint_singleton_left.mpr (by simpa using hwΩ))
  have hempty : torsoNbrs I.G_cap B_cap {w} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [torsoNbrs, Finset.mem_filter, Finset.mem_singleton] at hz
    obtain ⟨_, _, _, rfl, _, _, _, hadj⟩ := hz
    rcases hadj with hdir | ⟨w₁, _, _, _, _, h1, _⟩
    · obtain ⟨_, e, he, hjoins⟩ := hdir
      obtain ⟨h1, h2⟩ := oldExtPriv_not_in_G_cap_edge I hw_lt j0 x0 hx0 hxw hwR he
      rcases hjoins with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact h1 ha
      · exact h2 hb
    · obtain ⟨_, e, he, hjoins⟩ := h1
      obtain ⟨h1', h2'⟩ := oldExtPriv_not_in_G_cap_edge I hw_lt j0 x0 hx0 hxw hwR he
      rcases hjoins with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact h2' hb
      · exact h1' ha
  rw [hempty, Finset.card_empty] at h4
  omega

/-- Construct and verify the `PieceGroup` partition of `(M_graph, Ω)` off `V_ext = B_cap \ C'`
and `c_H` for `claim_8_A_rendition`. -/
private theorem build_mixed_groups (I : LiftInput) (B_cap : Finset ℕ)
    (hB_link : IsLinkedBag I.G_cap I.Ω.toFinset B_cap 4)
    (hB_4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U I.Ω.toFinset →
      4 ≤ (torsoNbrs I.G_cap B_cap U).card)
    (hC_sub : ∀ v ∈ I.C, v ∈ B_cap) (hC'_sub : ∀ v ∈ I.C', v ∈ B_cap) :
    let V_ext := B_cap \ I.C'.toFinset
    let E_ext : SimpleGraph ℕ :=
      { Adj := fun u v => u ∈ V_ext ∧ v ∈ V_ext ∧ (setTorso I.G_cap B_cap).Adj u v
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, h⟩ => (setTorso I.G_cap B_cap).loopless.irrefl _ h⟩ }
    ∃ groups : List PieceGroup,
      (∀ g ∈ groups, g.ports.card ≤ 3 ∧ g.ports ⊆ V_ext ∧
        ∀ u ∈ g.ports, ∀ v ∈ g.ports, u ≠ v → E_ext.Adj u v) ∧
      (∀ i j : Fin groups.length, i ≠ j →
        groups[i].ports.card = 3 → groups[i].ports ≠ groups[j].ports) ∧
      (∀ g ∈ groups,
        (∀ v ∈ g.ports, v ∈ g.verts) ∧ (∀ v ∈ g.verts, v < I.M_graph.n) ∧
        (∀ j ∈ g.edges, ∃ h : j < I.M_graph.m,
          (I.M_graph.edge ⟨j, h⟩).1 ∈ g.verts ∧ (I.M_graph.edge ⟨j, h⟩).2 ∈ g.verts) ∧
        (∀ v ∈ g.verts, v ∈ V_ext → v ∈ g.ports)) ∧
      (∀ j < I.M_graph.m,
        (∃ i : Fin groups.length, j ∈ groups[i].edges ∧
          (∀ i' : Fin groups.length, j ∈ groups[i'].edges → i' = i) ∧
          (∀ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) → j ∉ cE)) ∨
        (∃ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) ∧ j ∈ cE ∧
          ∀ i : Fin groups.length, j ∉ groups[i].edges)) ∧
      (∀ v < I.M_graph.n,
        v ∈ V_ext ∨ (∃ g ∈ groups, v ∈ g.verts) ∨
        (∃ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) ∧ v ∈ cV)) ∧
      (∀ i j : Fin groups.length, i ≠ j →
        ∀ v ∈ groups[i].verts, v ∈ groups[j].verts → v ∈ V_ext) ∧
      (∀ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) →
        ∀ g ∈ groups, ∀ v ∈ g.verts, v ∈ cV → v ∈ V_ext) ∧
      (∀ g ∈ groups, ∀ v ∈ g.verts,
        (v ∈ I.C' ∨ (v < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
          I.A_J.emb I.extList[j] x = v ∧ v ∉ I.R)) →
        g.ports = ∅ ∧ g.edges = []) ∧
      (∀ g ∈ groups,
        (∀ w ∈ g.verts, w ∉ V_ext →
          ¬ (w ∈ I.C' ∨ (w < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
            I.A_J.emb I.extList[j] x = w ∧ w ∉ I.R)) →
          omittedCompNbrs I.G_cap B_cap w = g.ports) ∧
        (∀ j ∈ g.edges, ∃ h : j < I.M_graph.m,
          ((I.M_graph.edge ⟨j, h⟩).1 ∉ V_ext ∧ omittedCompNbrs I.G_cap B_cap (I.M_graph.edge ⟨j, h⟩).1 = g.ports) ∨
          ((I.M_graph.edge ⟨j, h⟩).2 ∉ V_ext ∧ omittedCompNbrs I.G_cap B_cap (I.M_graph.edge ⟨j, h⟩).2 = g.ports) ∨
          g.ports = {(I.M_graph.edge ⟨j, h⟩).1, (I.M_graph.edge ⟨j, h⟩).2})) := by
  classical
  intro V_ext E_ext
  have hV_n : ∀ v ∈ V_ext, v < I.M_graph.n := fun v hv => by
    rw [← I.G_cap_n_eq_M_graph_n]
    exact Finset.mem_range.mp (hB_link.2.1 (Finset.mem_sdiff.mp hv).1)
  have hC_sub_Vext : ∀ v ∈ I.C, v ∈ V_ext := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hC_sub v hv, fun h =>
      (List.nodup_append.mp I.CC'_nodup).2.2 v hv v (List.mem_toFinset.mp h) rfl⟩
  let isDummy : ℕ → Prop := fun w =>
    w ∈ I.C' ∨ (w < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
      I.A_J.emb I.extList[j] x = w ∧ w ∉ I.R)
  have hdummy_not_cH : ∀ w, isDummy w → w ∉ I.cH.verts := by
    rintro w (hC' | ⟨_, j0, x0, hx0, hxw, hwR⟩) hwcH
    · have h1 : w < I.J.n := (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.2.1 w hwcH
      have h2 := (I.mem_C'_iff.mp hC').1
      omega
    · have hext : I.IsExteriorPiece I.extList[j0] := (I.mem_extList_iff _).mp (List.getElem_mem j0.2)
      have hmem := (hext.2 x0 hx0 (hxw.symm ▸ hwcH)).1
      rw [hxw] at hmem; exact hwR (I.A_J.ports_subset _ hmem)
  have hV_ext_non_dummy : ∀ v ∈ V_ext, ¬ isDummy v := by
    intro v hv hdv
    rcases hdv with hC' | ⟨hlt, j0, x0, hx0, hxw, hvR⟩
    · exact (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hC')
    · exact oldExtPriv_not_mem_B_cap I hB_4 hlt j0 x0 hx0 hxw hvR (Finset.mem_sdiff.mp hv).1
  have homit_sub_Vext : ∀ w, w < I.G_cap.n → w ∉ B_cap →
      omittedCompNbrs I.G_cap B_cap w ⊆ V_ext := by
    intro w hw hwn x hx
    obtain ⟨hxB, w', hw', _, hadj⟩ := (mem_omittedCompNbrs_iff ⟨hw, hwn⟩).mp hx
    refine Finset.mem_sdiff.mpr ⟨hxB, fun hxC' => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxC')
    rw [I.C'_length] at hr
    have hnbr := (I.G_cap_adj_C'_iff ⟨r, hr⟩ w').mp hadj.symm
    rcases hnbr with rfl | rfl | rfl | rfl
    · exact hw'.2 (hC_sub _ (List.getElem_mem _))
    · exact hw'.2 (hC_sub _ (List.getElem_mem _))
    · exact hw'.2 (hC'_sub _ (List.getElem_mem _))
    · exact hw'.2 (hC'_sub _ (List.getElem_mem _))
  have homit_clique : ∀ w, w < I.G_cap.n → w ∉ B_cap →
      ∀ a ∈ omittedCompNbrs I.G_cap B_cap w, ∀ b ∈ omittedCompNbrs I.G_cap B_cap w,
        a ≠ b → E_ext.Adj a b := by
    intro w hw hwn a ha b hb hab
    have haV := homit_sub_Vext w hw hwn ha
    have hbV := homit_sub_Vext w hw hwn hb
    obtain ⟨haB, w₁, hw₁, hr₁, h1⟩ := (mem_omittedCompNbrs_iff ⟨hw, hwn⟩).mp ha
    obtain ⟨hbB, w₂, hw₂, hr₂, h2⟩ := (mem_omittedCompNbrs_iff ⟨hw, hwn⟩).mp hb
    exact ⟨haV, hbV, hab, haB, hbB, Or.inr ⟨w₁, hw₁, w₂, hw₂, hr₁.symm.trans hr₂, h1, h2⟩⟩
  let compKey : ℕ → Finset ℕ := fun w => omittedCompNbrs I.G_cap B_cap w
  have hedge_off_Vext : ∀ j : Fin I.M_graph.m, j.1 ∉ I.cE_M →
      let u := (I.M_graph.edge j).1
      let v := (I.M_graph.edge j).2
      (u ∉ V_ext →
        u ∉ B_cap ∧ u ∉ I.cH.verts ∧ ¬ isDummy u ∧
        (v ∈ V_ext → v ∈ compKey u) ∧
        (v ∉ V_ext → v ∉ B_cap ∧ v ∉ I.cH.verts ∧ ¬ isDummy v ∧ compKey v = compKey u)) ∧
      (v ∉ V_ext →
        v ∉ B_cap ∧ v ∉ I.cH.verts ∧ ¬ isDummy v ∧
        (u ∈ V_ext → u ∈ compKey v) ∧
        (u ∉ V_ext → u ∉ B_cap ∧ u ∉ I.cH.verts ∧ ¬ isDummy u ∧ compKey u = compKey v)) := by
    intro j hj
    have hmemG : I.M_graph.edge j ∈ I.G_cap.edges := I.nonvortex_M_edge_in_G_cap j hj
    have hmemM : I.M_graph.edge j ∈ I.M_graph.edges := List.getElem_mem j.2
    have hval := I.M_graph_isValid _ hmemM
    have hnotDummy : ∀ x, (x = (I.M_graph.edge j).1 ∨ x = (I.M_graph.edge j).2) → ¬ isDummy x := by
      rintro x hx (hC' | ⟨hlt, j0, x0, hx0, hxw, hxR⟩)
      · obtain ⟨h1, h2⟩ := I.C'_not_in_M_graph_edge hC' hmemM
        rcases hx with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      · obtain ⟨h1, h2⟩ := oldExtPriv_not_in_G_cap_edge I hlt j0 x0 hx0 hxw hxR hmemG
        rcases hx with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
    have hnotcH : ∀ x, (x = (I.M_graph.edge j).1 ∨ x = (I.M_graph.edge j).2) →
        x ∉ V_ext → x ∉ I.cH.verts := by
      intro x hx hxV hxcH
      have hxC : x ∉ I.C := fun hC => hxV (hC_sub_Vext x hC)
      obtain ⟨h1, h2⟩ := I.cH_interior_not_in_G_cap_edge hxcH hxC hmemG
      rcases hx with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    have hstep : ∀ a b, ((a = (I.M_graph.edge j).1 ∧ b = (I.M_graph.edge j).2) ∨
        (a = (I.M_graph.edge j).2 ∧ b = (I.M_graph.edge j).1)) →
        a ∉ V_ext →
        a ∉ B_cap ∧ a ∉ I.cH.verts ∧ ¬ isDummy a ∧
        (b ∈ V_ext → b ∈ compKey a) ∧
        (b ∉ V_ext → b ∉ B_cap ∧ b ∉ I.cH.verts ∧ ¬ isDummy b ∧ compKey b = compKey a) := by
      intro a b hab haV
      have ha_is : a = (I.M_graph.edge j).1 ∨ a = (I.M_graph.edge j).2 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hb_is : b = (I.M_graph.edge j).1 ∨ b = (I.M_graph.edge j).2 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      have haD := hnotDummy a ha_is
      have haB : a ∉ B_cap := fun hB => haV (Finset.mem_sdiff.mpr ⟨hB, fun hC' => haD (Or.inl (List.mem_toFinset.mp hC'))⟩)
      have hacH := hnotcH a ha_is haV
      have haG : a < I.G_cap.n := by
        rw [I.G_cap_n_eq_M_graph_n]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hval.1
        · exact hval.2
      have hbG : b < I.G_cap.n := by
        rw [I.G_cap_n_eq_M_graph_n]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hval.2
        · exact hval.1
      refine ⟨haB, hacH, haD, ?_, ?_⟩
      · intro hbV
        have hne : a ≠ b := fun h => haV (h ▸ hbV)
        have hadjG : I.G_cap.adj.Adj a b := ⟨hne, I.M_graph.edge j, hmemG, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩⟩
        exact (mem_omittedCompNbrs_iff ⟨haG, haB⟩).mpr
          ⟨(Finset.mem_sdiff.mp hbV).1, a, ⟨haG, haB⟩, SimpleGraph.Reachable.refl _, hadjG⟩
      · intro hbV
        have hbD := hnotDummy b hb_is
        have hbB : b ∉ B_cap := fun hB => hbV (Finset.mem_sdiff.mpr ⟨hB, fun hC' => hbD (Or.inl (List.mem_toFinset.mp hC'))⟩)
        have hbcH := hnotcH b hb_is hbV
        refine ⟨hbB, hbcH, hbD, ?_⟩
        by_cases hne : a = b
        · subst hne; rfl
        · have hadjG : I.G_cap.adj.Adj b a := ⟨Ne.symm hne, I.M_graph.edge j, hmemG, by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩⟩
          have hr : (I.G_cap.adj.induce {x : ℕ | x < I.G_cap.n ∧ x ∉ B_cap}).Reachable
              ⟨b, hbG, hbB⟩ ⟨a, haG, haB⟩ := SimpleGraph.Adj.reachable hadjG
          exact omittedCompNbrs_eq_of_reachable ⟨hbG, hbB⟩ ⟨haG, haB⟩ hr
    exact ⟨hstep _ _ (Or.inl ⟨rfl, rfl⟩), hstep _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  -- Define the four disjoint bands of `PieceGroup`s.
  let offVerts : List ℕ := (List.range I.M_graph.n).filter fun w =>
    decide (w ∉ B_cap ∧ w ∉ I.cH.verts ∧ ¬ isDummy w)
  let compKeys : List (Finset ℕ) := (offVerts.map compKey).dedup
  have hcompKeys_nd : compKeys.Nodup := List.nodup_dedup _
  let mkComp (N : Finset ℕ) : PieceGroup :=
    { ports := N
      verts := N.toList ++ offVerts.filter (fun w => decide (compKey w = N))
      edges := ((List.finRange I.M_graph.m).filter fun j =>
        decide (j.1 ∉ I.cE_M ∧
          (((I.M_graph.edge j).1 ∉ V_ext ∧ compKey (I.M_graph.edge j).1 = N) ∨
           ((I.M_graph.edge j).2 ∉ V_ext ∧ compKey (I.M_graph.edge j).2 = N)))).map Fin.val }
  let extPairEdges : List (Fin I.M_graph.m) := (List.finRange I.M_graph.m).filter fun j =>
    decide (j.1 ∉ I.cE_M ∧ (I.M_graph.edge j).1 ∈ V_ext ∧ (I.M_graph.edge j).2 ∈ V_ext ∧
      (I.M_graph.edge j).1 ≠ (I.M_graph.edge j).2)
  let extPairs : List (Sym2 ℕ) := (extPairEdges.map fun j => s((I.M_graph.edge j).1, (I.M_graph.edge j).2)).dedup
  have hextPairs_nd : extPairs.Nodup := List.nodup_dedup _
  let mkPair (e : Sym2 ℕ) : PieceGroup :=
    { ports := e.toFinset
      verts := e.toFinset.toList
      edges := (extPairEdges.filter fun j =>
        decide (s((I.M_graph.edge j).1, (I.M_graph.edge j).2) = e)).map Fin.val }
  let extLoopEdges : List (Fin I.M_graph.m) := (List.finRange I.M_graph.m).filter fun j =>
    decide (j.1 ∉ I.cE_M ∧ (I.M_graph.edge j).1 ∈ V_ext ∧ (I.M_graph.edge j).2 ∈ V_ext ∧
      (I.M_graph.edge j).1 = (I.M_graph.edge j).2)
  let extLoops : List ℕ := (extLoopEdges.map fun j => (I.M_graph.edge j).1).dedup
  have hextLoops_nd : extLoops.Nodup := List.nodup_dedup _
  let mkLoop (u : ℕ) : PieceGroup :=
    { ports := {u}
      verts := [u]
      edges := (extLoopEdges.filter fun j => decide ((I.M_graph.edge j).1 = u)).map Fin.val }
  let dummyVertsList : List ℕ := (List.range I.M_graph.n).filter fun w => decide (isDummy w)
  let dummyGroup : PieceGroup := { ports := ∅, verts := dummyVertsList, edges := [] }
  -- Use a uniform `Fin N_tot → PieceGroup` indexing so lookups NEVER need `getElem_append`!
  let nC := compKeys.length
  let nP := extPairs.length
  let nL := extLoops.length
  let N_tot := nC + nP + nL + 1
  let grpAt : Fin N_tot → PieceGroup := fun idx =>
    if h1 : idx.1 < nC then mkComp (compKeys[idx.1]'h1)
    else if h2 : idx.1 < nC + nP then mkPair (extPairs[idx.1 - nC]'(by omega))
    else if h3 : idx.1 < nC + nP + nL then mkLoop (extLoops[idx.1 - (nC + nP)]'(by omega))
    else dummyGroup
  obtain ⟨groups, hgroups_def⟩ : ∃ gs : List PieceGroup, gs = (List.finRange N_tot).map grpAt := ⟨_, rfl⟩
  have hgroups_len : groups.length = N_tot := by rw [hgroups_def]; simp
  have hgroups_get : ∀ i : Fin groups.length, groups[i] = grpAt ⟨i.1, hgroups_len ▸ i.2⟩ := fun i => by
    have : groups[i.1]'i.2 = ((List.finRange N_tot).map grpAt)[i.1]'(hgroups_def ▸ i.2) := by
      simp only [hgroups_def]
    simpa [Fin.getElem_fin] using this
  have hgroups_mem : ∀ g, g ∈ groups ↔ ∃ idx : Fin N_tot, grpAt idx = g := fun g => by
    rw [hgroups_def]; simp
  -- 1. `hgrp_ports`
  have hgrp_ports : ∀ g ∈ groups, g.ports.card ≤ 3 ∧ g.ports ⊆ V_ext ∧
      ∀ u ∈ g.ports, ∀ v ∈ g.ports, u ≠ v → E_ext.Adj u v := by
    intro g hg
    obtain ⟨idx, rfl⟩ := (hgroups_mem g).mp hg
    dsimp only [grpAt]
    split_ifs with h1 h2 h3
    · have hN := List.getElem_mem h1
      simp only [compKeys, List.mem_dedup, List.mem_map, offVerts, List.mem_filter,
        List.mem_range, decide_eq_true_eq] at hN
      obtain ⟨w, ⟨hw, hwB, _, _⟩, hkw⟩ := hN
      have hwG : w < I.G_cap.n := I.G_cap_n_eq_M_graph_n.symm ▸ hw
      dsimp only [mkComp]; rw [← hkw]
      exact ⟨Nat.lt_succ_iff.mp (hB_link.2.2.1 w hwG hwB), homit_sub_Vext w hwG hwB,
        homit_clique w hwG hwB⟩
    · have he := List.getElem_mem (show idx.1 - nC < nP by omega)
      simp only [extPairs, List.mem_dedup, List.mem_map, extPairEdges, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at he
      obtain ⟨j, ⟨hj, huV, hvV, hne⟩, hse⟩ := he
      dsimp only [mkPair]; rw [← hse]
      have hcard : (s((I.M_graph.edge j).1, (I.M_graph.edge j).2)).toFinset.card = 2 := by
        rw [Sym2.toFinset_mk_eq, Finset.card_pair hne]
      have hsub : (s((I.M_graph.edge j).1, (I.M_graph.edge j).2)).toFinset ⊆ V_ext := by
        intro x hx; rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      have hadj : E_ext.Adj (I.M_graph.edge j).1 (I.M_graph.edge j).2 := by
        have hmemG := I.nonvortex_M_edge_in_G_cap j hj
        refine ⟨huV, hvV, hne, (Finset.mem_sdiff.mp huV).1, (Finset.mem_sdiff.mp hvV).1,
          Or.inl ⟨hne, I.M_graph.edge j, hmemG, Or.inl ⟨rfl, rfl⟩⟩⟩
      refine ⟨by rw [hcard]; omega, hsub, fun a ha b hb hab => ?_⟩
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim
    · have hu := List.getElem_mem (show idx.1 - (nC + nP) < nL by omega)
      simp only [extLoops, List.mem_dedup, List.mem_map, extLoopEdges, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hu
      obtain ⟨j, ⟨_, huV, _, _⟩, h1e⟩ := hu
      dsimp only [mkLoop]; rw [← h1e]
      refine ⟨by simp, Finset.singleton_subset_iff.mpr huV, fun a ha b hb hab => ?_⟩
      simp only [Finset.mem_singleton] at ha hb
      exact (hab (ha.trans hb.symm)).elim
    · exact ⟨by simp [dummyGroup], Finset.empty_subset _, fun _ h => by simp [dummyGroup] at h⟩
  -- 2. `hgrp_tri_nodup`
  have hgrp_tri_nodup : ∀ i j : Fin groups.length, i ≠ j →
      groups[i].ports.card = 3 → groups[i].ports ≠ groups[j].ports := by
    intro i j hij hcard3 heq
    have hlt_nC : ∀ idx : Fin N_tot, (grpAt idx).ports.card = 3 → idx.1 < nC := by
      intro idx hk
      by_cases h1 : idx.1 < nC
      · exact h1
      · by_cases h2 : idx.1 < nC + nP
        · exfalso
          simp only [grpAt, h1, h2, ↓reduceDIte, mkPair] at hk
          have he := List.getElem_mem (show idx.1 - nC < nP by omega)
          simp only [extPairs, List.mem_dedup, List.mem_map, extPairEdges, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq] at he
          obtain ⟨e, ⟨_, _, _, hne⟩, hse⟩ := he
          rw [← hse, Sym2.toFinset_mk_eq, Finset.card_pair hne] at hk; omega
        · by_cases h3 : idx.1 < nC + nP + nL
          · exfalso; simp only [grpAt, h1, h2, h3, ↓reduceDIte, mkLoop, Finset.card_singleton] at hk; omega
          · exfalso; simp only [grpAt, h1, h2, h3, ↓reduceDIte, dummyGroup, Finset.card_empty] at hk; omega
    let ii : Fin N_tot := ⟨i.1, hgroups_len ▸ i.2⟩
    let jj : Fin N_tot := ⟨j.1, hgroups_len ▸ j.2⟩
    have hi_lt : ii.1 < nC := hlt_nC ii (by rw [← hgroups_get i]; exact hcard3)
    have hj_lt : jj.1 < nC := hlt_nC jj (by rw [← hgroups_get j, ← heq]; exact hcard3)
    rw [hgroups_get i, hgroups_get j] at heq
    change (grpAt ii).ports = (grpAt jj).ports at heq
    simp only [grpAt, hi_lt, hj_lt, ↓reduceDIte, mkComp] at heq
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hcompKeys_nd).mp heq))
  -- 3. `hgrp_cell`
  have hgrp_cell : ∀ g ∈ groups,
      (∀ v ∈ g.ports, v ∈ g.verts) ∧ (∀ v ∈ g.verts, v < I.M_graph.n) ∧
      (∀ j ∈ g.edges, ∃ h : j < I.M_graph.m,
        (I.M_graph.edge ⟨j, h⟩).1 ∈ g.verts ∧ (I.M_graph.edge ⟨j, h⟩).2 ∈ g.verts) ∧
      (∀ v ∈ g.verts, v ∈ V_ext → v ∈ g.ports) := by
    intro g hg
    have hgP := hgrp_ports g hg
    obtain ⟨idx, rfl⟩ := (hgroups_mem g).mp hg
    dsimp only [grpAt] at hgP ⊢
    split_ifs at hgP ⊢ with h1 h2 h3
    · dsimp only [mkComp] at hgP ⊢
      refine ⟨fun v hv => List.mem_append_left _ (Finset.mem_toList.mpr hv), ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with ha | hb
        · exact hV_n v (hgP.2.1 (Finset.mem_toList.mp ha))
        · simp only [offVerts, List.mem_filter, List.mem_range, decide_eq_true_eq] at hb; exact hb.1.1
      · intro j hj
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
        obtain ⟨e, ⟨he_notv, he_end⟩, rfl⟩ := hj
        have hval := I.M_graph_isValid _ (List.getElem_mem e.2)
        refine ⟨e.2, ?_, ?_⟩
        · by_cases h1V : (I.M_graph.edge e).1 ∈ V_ext
          · rcases he_end with ⟨h1n, _⟩ | ⟨h2n, hk2⟩
            · exact (h1n h1V).elim
            · have hmemN := (hedge_off_Vext e he_notv).2 h2n |>.2.2.2.1 h1V
              exact List.mem_append_left _ (Finset.mem_toList.mpr (hk2 ▸ hmemN))
          · have hk1 : compKey (I.M_graph.edge e).1 = compKeys[idx.1]'h1 := by
              rcases he_end with ⟨_, hk⟩ | ⟨h2n, hk2⟩
              · exact hk
              · exact ((hedge_off_Vext e he_notv).2 h2n |>.2.2.2.2 h1V).2.2.2.trans hk2
            obtain ⟨h1B, h1cH, h1D, _, _⟩ := (hedge_off_Vext e he_notv).1 h1V
            apply List.mem_append_right
            simp only [offVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨⟨hval.1, h1B, h1cH, h1D⟩, hk1⟩
        · by_cases h2V : (I.M_graph.edge e).2 ∈ V_ext
          · rcases he_end with ⟨h1n, hk1⟩ | ⟨h2n, _⟩
            · have hmemN := (hedge_off_Vext e he_notv).1 h1n |>.2.2.2.1 h2V
              exact List.mem_append_left _ (Finset.mem_toList.mpr (hk1 ▸ hmemN))
            · exact (h2n h2V).elim
          · have hk2 : compKey (I.M_graph.edge e).2 = compKeys[idx.1]'h1 := by
              rcases he_end with ⟨h1n, hk1⟩ | ⟨_, hk⟩
              · exact ((hedge_off_Vext e he_notv).1 h1n |>.2.2.2.2 h2V).2.2.2.trans hk1
              · exact hk
            obtain ⟨h2B, h2cH, h2D, _, _⟩ := (hedge_off_Vext e he_notv).2 h2V
            apply List.mem_append_right
            simp only [offVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨⟨hval.2, h2B, h2cH, h2D⟩, hk2⟩
      · intro v hv hvV
        rcases List.mem_append.mp hv with ha | hb
        · exact Finset.mem_toList.mp ha
        · simp only [offVerts, List.mem_filter, decide_eq_true_eq] at hb
          exact (hb.1.2.1 (Finset.mem_sdiff.mp hvV).1).elim
    · dsimp only [mkPair] at hgP ⊢
      refine ⟨fun v hv => Finset.mem_toList.mpr hv,
        fun v hv => hV_n v (hgP.2.1 (Finset.mem_toList.mp hv)), ?_,
        fun v hv _ => Finset.mem_toList.mp hv⟩
      intro j hj
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨e, ⟨_, hsym⟩, rfl⟩ := hj
      refine ⟨e.2, ?_, ?_⟩
      · rw [Finset.mem_toList, ← hsym, Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _
      · rw [Finset.mem_toList, ← hsym, Sym2.mem_toFinset]; exact Sym2.mem_mk_right _ _
    · dsimp only [mkLoop] at hgP ⊢
      refine ⟨fun v hv => by simp [Finset.mem_singleton.mp hv],
        fun v hv => hV_n v (hgP.2.1 (by simp at hv; simp [hv])), ?_,
        fun v hv _ => by simp at hv; simp [hv]⟩
      intro j hj
      simp only [List.mem_map, List.mem_filter, extLoopEdges, List.mem_finRange, true_and,
        decide_eq_true_eq] at hj
      obtain ⟨e, ⟨⟨_, _, _, hloop⟩, h1e⟩, rfl⟩ := hj
      exact ⟨e.2, by simp [h1e], by simp [← hloop, h1e]⟩
    · refine ⟨fun _ h => by simp [dummyGroup] at h,
        fun v hv => by simp only [dummyGroup, dummyVertsList, List.mem_filter, List.mem_range] at hv; exact hv.1,
        fun _ h => by simp [dummyGroup] at h,
        fun v hv hvV => by
          simp only [dummyGroup, dummyVertsList, List.mem_filter, decide_eq_true_eq] at hv
          exact (hV_ext_non_dummy v hvV hv.2).elim⟩
  -- 4. `hpart_edges`
  have hpart_edges : ∀ j < I.M_graph.m,
      (∃ i : Fin groups.length, j ∈ groups[i].edges ∧
        (∀ i' : Fin groups.length, j ∈ groups[i'].edges → i' = i) ∧
        (∀ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) → j ∉ cE)) ∨
      (∃ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) ∧ j ∈ cE ∧
        ∀ i : Fin groups.length, j ∉ groups[i].edges) := by
    intro j hj
    by_cases hjc : j ∈ I.cE_M
    · refine Or.inr ⟨I.cH.verts, I.cE_M, rfl, hjc, fun i hmem => ?_⟩
      let ii : Fin N_tot := ⟨i.1, hgroups_len ▸ i.2⟩
      rw [hgroups_get i] at hmem; change j ∈ (grpAt ii).edges at hmem; dsimp only [grpAt] at hmem
      split_ifs at hmem with h1 h2 h3
      · simp only [mkComp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
        obtain ⟨e, ⟨hnot, _⟩, heq⟩ := hmem; exact hnot (heq ▸ hjc)
      · simp only [mkPair, List.mem_map, List.mem_filter, extPairEdges, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
        obtain ⟨e, ⟨⟨hnot, _⟩, _⟩, heq⟩ := hmem; exact hnot (heq ▸ hjc)
      · simp only [mkLoop, List.mem_map, List.mem_filter, extLoopEdges, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
        obtain ⟨e, ⟨⟨hnot, _⟩, _⟩, heq⟩ := hmem; exact hnot (heq ▸ hjc)
      · simp [dummyGroup] at hmem
    · left
      let e : Fin I.M_graph.m := ⟨j, hj⟩
      have hval := I.M_graph_isValid _ (List.getElem_mem hj)
      by_cases hboth : (I.M_graph.edge e).1 ∈ V_ext ∧ (I.M_graph.edge e).2 ∈ V_ext
      · by_cases hne : (I.M_graph.edge e).1 ≠ (I.M_graph.edge e).2
        · have he_pe : e ∈ extPairEdges := by
            simp only [extPairEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨hjc, hboth.1, hboth.2, hne⟩
          have hs_mem : s((I.M_graph.edge e).1, (I.M_graph.edge e).2) ∈ extPairs :=
            List.mem_dedup.mpr (List.mem_map.mpr ⟨e, he_pe, rfl⟩)
          obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hs_mem
          let idx : Fin groups.length := ⟨nC + k, by rw [hgroups_len]; omega⟩
          refine ⟨idx, ?_, ?_, fun _ _ hEq => by cases hEq; exact hjc⟩
          · rw [hgroups_get idx]
            simp only [grpAt, idx, show ¬ nC + k < nC by omega, show nC + k < nC + nP by omega,
              ↓reduceDIte, Nat.add_sub_cancel_left, mkPair, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨e, ⟨he_pe, hgetk.symm⟩, rfl⟩
          · intro i' hi'
            let ii' : Fin N_tot := ⟨i'.1, hgroups_len ▸ i'.2⟩
            rw [hgroups_get i'] at hi'; change j ∈ (grpAt ii').edges at hi'; dsimp only [grpAt] at hi'
            split_ifs at hi' with h1 h2 h3
            · simp only [mkComp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
              obtain ⟨e', ⟨_, ha | hb⟩, heq⟩ := hi'
              · have : e' = e := Fin.ext heq; subst this; exact (ha.1 hboth.1).elim
              · have : e' = e := Fin.ext heq; subst this; exact (hb.1 hboth.2).elim
            · simp only [mkPair, List.mem_map, List.mem_filter, decide_eq_true_eq] at hi'
              obtain ⟨e', ⟨_, hsym⟩, heq⟩ := hi'
              have : e' = e := Fin.ext heq; subst this
              have hk_eq := (List.Nodup.getElem_inj_iff hextPairs_nd).mp (hsym.symm.trans hgetk.symm)
              exact Fin.ext (by dsimp only [idx, ii'] at hk_eq h1 h2 ⊢; omega)
            · simp only [mkLoop, List.mem_map, List.mem_filter, extLoopEdges, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
              obtain ⟨e', ⟨⟨_, _, _, hloop⟩, _⟩, heq⟩ := hi'
              have : e' = e := Fin.ext heq; subst this; exact (hne hloop).elim
            · simp [dummyGroup] at hi'
        · push Not at hne
          have he_le : e ∈ extLoopEdges := by
            simp only [extLoopEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨hjc, hboth.1, hboth.2, hne⟩
          have hu_mem : (I.M_graph.edge e).1 ∈ extLoops :=
            List.mem_dedup.mpr (List.mem_map.mpr ⟨e, he_le, rfl⟩)
          obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hu_mem
          let idx : Fin groups.length := ⟨nC + nP + k, by rw [hgroups_len]; omega⟩
          refine ⟨idx, ?_, ?_, fun _ _ hEq => by cases hEq; exact hjc⟩
          · rw [hgroups_get idx]
            simp only [grpAt, idx, show ¬ nC + nP + k < nC by omega, show ¬ nC + nP + k < nC + nP by omega,
              show nC + nP + k < nC + nP + nL by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
              mkLoop, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨e, ⟨he_le, hgetk.symm⟩, rfl⟩
          · intro i' hi'
            let ii' : Fin N_tot := ⟨i'.1, hgroups_len ▸ i'.2⟩
            rw [hgroups_get i'] at hi'; change j ∈ (grpAt ii').edges at hi'; dsimp only [grpAt] at hi'
            split_ifs at hi' with h1 h2 h3
            · simp only [mkComp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
              obtain ⟨e', ⟨_, ha | hb⟩, heq⟩ := hi'
              · have : e' = e := Fin.ext heq; subst this; exact (ha.1 hboth.1).elim
              · have : e' = e := Fin.ext heq; subst this; exact (hb.1 hboth.2).elim
            · simp only [mkPair, List.mem_map, List.mem_filter, extPairEdges, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
              obtain ⟨e', ⟨⟨_, _, _, hne'⟩, _⟩, heq⟩ := hi'
              have : e' = e := Fin.ext heq; subst this; exact (hne' hne).elim
            · simp only [mkLoop, List.mem_map, List.mem_filter, decide_eq_true_eq] at hi'
              obtain ⟨e', ⟨_, h1eq⟩, heq⟩ := hi'
              have : e' = e := Fin.ext heq; subst this
              have hk_eq := (List.Nodup.getElem_inj_iff hextLoops_nd).mp (h1eq.symm.trans hgetk.symm)
              exact Fin.ext (by dsimp only [idx, ii'] at hk_eq h1 h2 h3 ⊢; omega)
            · simp [dummyGroup] at hi'
      · have hex_off : ∃ w, (w = (I.M_graph.edge e).1 ∨ w = (I.M_graph.edge e).2) ∧
            w < I.M_graph.n ∧ w ∉ V_ext ∧ w ∉ B_cap ∧ w ∉ I.cH.verts ∧ ¬ isDummy w := by
          by_cases h1V : (I.M_graph.edge e).1 ∈ V_ext
          · have h2V : (I.M_graph.edge e).2 ∉ V_ext := fun h2 => hboth ⟨h1V, h2⟩
            obtain ⟨h2B, h2cH, h2D, _, _⟩ := (hedge_off_Vext e hjc).2 h2V
            exact ⟨_, Or.inr rfl, hval.2, h2V, h2B, h2cH, h2D⟩
          · obtain ⟨h1B, h1cH, h1D, _, _⟩ := (hedge_off_Vext e hjc).1 h1V
            exact ⟨_, Or.inl rfl, hval.1, h1V, h1B, h1cH, h1D⟩
        obtain ⟨w, hw_end, hw_lt, hwV, hwB, hwcH, hwD⟩ := hex_off
        have hw_off : w ∈ offVerts := by
          simp only [offVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hw_lt, hwB, hwcH, hwD⟩
        have hN_mem : compKey w ∈ compKeys :=
          List.mem_dedup.mpr (List.mem_map.mpr ⟨w, hw_off, rfl⟩)
        obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hN_mem
        have hk' : k < nC := hk
        let idx : Fin groups.length := ⟨k, by rw [hgroups_len]; omega⟩
        refine ⟨idx, ?_, ?_, fun _ _ hEq => by cases hEq; exact hjc⟩
        · rw [hgroups_get idx]
          simp only [grpAt, idx, hk', ↓reduceDIte, mkComp, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq]
          refine ⟨e, ⟨hjc, ?_⟩, rfl⟩
          rcases hw_end with rfl | rfl
          · exact Or.inl ⟨hwV, hgetk.symm⟩
          · exact Or.inr ⟨hwV, hgetk.symm⟩
        · intro i' hi'
          let ii' : Fin N_tot := ⟨i'.1, hgroups_len ▸ i'.2⟩
          rw [hgroups_get i'] at hi'; change j ∈ (grpAt ii').edges at hi'; dsimp only [grpAt] at hi'
          split_ifs at hi' with h1 h2 h3
          · simp only [mkComp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
            obtain ⟨e', ⟨_, ha | hb⟩, heq⟩ := hi'
            · have : e' = e := Fin.ext heq; subst this
              have hkey_eq : compKey (I.M_graph.edge e).1 = compKey w := by
                rcases hw_end with rfl | rfl
                · rfl
                · exact ((hedge_off_Vext e hjc).2 hwV |>.2.2.2.2 ha.1).2.2.2
              have hk_eq := (List.Nodup.getElem_inj_iff hcompKeys_nd).mp
                (ha.2.symm.trans (hkey_eq.trans hgetk.symm))
              exact Fin.ext (by dsimp only [idx, ii'] at hk_eq ⊢; exact hk_eq)
            · have : e' = e := Fin.ext heq; subst this
              have hkey_eq : compKey (I.M_graph.edge e).2 = compKey w := by
                rcases hw_end with rfl | rfl
                · exact ((hedge_off_Vext e hjc).1 hwV |>.2.2.2.2 hb.1).2.2.2
                · rfl
              have hk_eq := (List.Nodup.getElem_inj_iff hcompKeys_nd).mp
                (hb.2.symm.trans (hkey_eq.trans hgetk.symm))
              exact Fin.ext (by dsimp only [idx, ii'] at hk_eq ⊢; exact hk_eq)
          · simp only [mkPair, List.mem_map, List.mem_filter, extPairEdges, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
            obtain ⟨e', ⟨⟨_, h1V, h2V, _⟩, _⟩, heq⟩ := hi'
            have : e' = e := Fin.ext heq; subst this; exact (hboth ⟨h1V, h2V⟩).elim
          · simp only [mkLoop, List.mem_map, List.mem_filter, extLoopEdges, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
            obtain ⟨e', ⟨⟨_, h1V, h2V, _⟩, _⟩, heq⟩ := hi'
            have : e' = e := Fin.ext heq; subst this; exact (hboth ⟨h1V, h2V⟩).elim
          · simp [dummyGroup] at hi'
  -- 5. `hpart_verts`
  have hpart_verts : ∀ v < I.M_graph.n,
      v ∈ V_ext ∨ (∃ g ∈ groups, v ∈ g.verts) ∨
      (∃ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) ∧ v ∈ cV) := by
    intro v hv
    by_cases hvV : v ∈ V_ext
    · exact Or.inl hvV
    · by_cases hvcH : v ∈ I.cH.verts
      · exact Or.inr (Or.inr ⟨I.cH.verts, I.cE_M, rfl, hvcH⟩)
      · right; left
        by_cases hvD : isDummy v
        · let idx : Fin N_tot := ⟨nC + nP + nL, by omega⟩
          refine ⟨grpAt idx, (hgroups_mem _).mpr ⟨idx, rfl⟩, ?_⟩
          simp only [grpAt, idx, show ¬ nC + nP + nL < nC by omega,
            show ¬ nC + nP + nL < nC + nP by omega, lt_irrefl, ↓reduceDIte,
            dummyGroup, dummyVertsList, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hv, hvD⟩
        · have hvB : v ∉ B_cap := fun hB => hvV (Finset.mem_sdiff.mpr ⟨hB, fun hC' => hvD (Or.inl (List.mem_toFinset.mp hC'))⟩)
          have hv_off : v ∈ offVerts := by
            simp only [offVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨hv, hvB, hvcH, hvD⟩
          have hN_mem : compKey v ∈ compKeys :=
            List.mem_dedup.mpr (List.mem_map.mpr ⟨v, hv_off, rfl⟩)
          obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hN_mem
          have hk' : k < nC := hk
          let idx : Fin N_tot := ⟨k, by omega⟩
          refine ⟨grpAt idx, (hgroups_mem _).mpr ⟨idx, rfl⟩, ?_⟩
          simp only [grpAt, idx, hk', ↓reduceDIte, mkComp]
          apply List.mem_append_right
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨hv_off, hgetk.symm⟩
  -- 6. `hdisj_gg`
  have hdisj_gg : ∀ i j : Fin groups.length, i ≠ j →
      ∀ v ∈ groups[i].verts, v ∈ groups[j].verts → v ∈ V_ext := by
    intro i j hij v hvi hvj
    by_contra hvV
    have hmem_loc : ∀ k : Fin groups.length, v ∈ groups[k].verts →
        (∃ hk : k.1 < nC, ¬ isDummy v ∧ compKey v = compKeys[k.1]'hk) ∨
        (k.1 = nC + nP + nL ∧ isDummy v) := by
      intro k hvk
      let kk : Fin N_tot := ⟨k.1, hgroups_len ▸ k.2⟩
      have hsub : groups[k].ports ⊆ V_ext := (hgrp_ports _ (List.getElem_mem k.2)).2.1
      rw [hgroups_get k] at hvk hsub
      change v ∈ (grpAt kk).verts at hvk
      change (grpAt kk).ports ⊆ V_ext at hsub
      dsimp only [grpAt] at hvk hsub
      split_ifs at hvk hsub with h1 h2 h3
      · dsimp only [mkComp] at hvk hsub
        rcases List.mem_append.mp hvk with ha | hb
        · exact (hvV (hsub (Finset.mem_toList.mp ha))).elim
        · simp only [offVerts, List.mem_filter, decide_eq_true_eq] at hb
          exact Or.inl ⟨h1, hb.1.2.2.2, hb.2⟩
      · dsimp only [mkPair] at hvk hsub
        exact (hvV (hsub (Finset.mem_toList.mp hvk))).elim
      · dsimp only [mkLoop] at hvk hsub
        simp only [List.mem_singleton] at hvk
        exact (hvV (hsub (by simp [hvk]))).elim
      · simp only [dummyGroup, dummyVertsList, List.mem_filter, decide_eq_true_eq] at hvk
        have hk_lt : kk.1 < N_tot := kk.2
        exact Or.inr ⟨by dsimp only [kk] at h1 h2 h3 hk_lt ⊢; omega, hvk.2⟩
    rcases hmem_loc i hvi with ⟨hi_lt, hi_nd, hi_key⟩ | ⟨hi_d, hi_isd⟩ <;>
      rcases hmem_loc j hvj with ⟨hj_lt, hj_nd, hj_key⟩ | ⟨hj_d, hj_isd⟩
    · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hcompKeys_nd).mp (hi_key.symm.trans hj_key)))
    · exact hi_nd hj_isd
    · exact hj_nd hi_isd
    · exact hij (Fin.ext (hi_d.trans hj_d.symm))
  -- 7. `hdisj_gv`
  have hdisj_gv : ∀ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) →
      ∀ g ∈ groups, ∀ v ∈ g.verts, v ∈ cV → v ∈ V_ext := by
    intro cV cE hEq g hg v hvg hvcV
    cases hEq
    have hsub := (hgrp_ports g hg).2.1
    obtain ⟨idx, rfl⟩ := (hgroups_mem g).mp hg
    dsimp only [grpAt] at hvg hsub
    split_ifs at hvg hsub with h1 h2 h3
    · dsimp only [mkComp] at hvg hsub
      rcases List.mem_append.mp hvg with ha | hb
      · exact hsub (Finset.mem_toList.mp ha)
      · simp only [offVerts, List.mem_filter, decide_eq_true_eq] at hb
        exact (hb.1.2.2.1 hvcV).elim
    · dsimp only [mkPair] at hvg hsub; exact hsub (Finset.mem_toList.mp hvg)
    · dsimp only [mkLoop] at hvg hsub; simp only [List.mem_singleton] at hvg; exact hsub (by simp [hvg])
    · simp only [dummyGroup, dummyVertsList, List.mem_filter, decide_eq_true_eq] at hvg
      exact (hdummy_not_cH v hvg.2 hvcV).elim
  -- 8. `hdummy_grp`
  have hdummy_grp : ∀ g ∈ groups, ∀ v ∈ g.verts, isDummy v → g.ports = ∅ ∧ g.edges = [] := by
    intro g hg v hvg hvD
    have hsub := (hgrp_ports g hg).2.1
    have hvV : v ∉ V_ext := fun h => hV_ext_non_dummy v h hvD
    obtain ⟨idx, rfl⟩ := (hgroups_mem g).mp hg
    dsimp only [grpAt] at hvg hsub ⊢
    split_ifs at hvg hsub ⊢ with h1 h2 h3
    · dsimp only [mkComp] at hvg hsub
      rcases List.mem_append.mp hvg with ha | hb
      · exact (hvV (hsub (Finset.mem_toList.mp ha))).elim
      · simp only [offVerts, List.mem_filter, decide_eq_true_eq] at hb
        exact (hb.1.2.2.2 hvD).elim
    · dsimp only [mkPair] at hvg hsub; exact (hvV (hsub (Finset.mem_toList.mp hvg))).elim
    · dsimp only [mkLoop] at hvg hsub; simp only [List.mem_singleton] at hvg
      exact (hvV (hsub (by simp [hvg]))).elim
    · exact ⟨rfl, rfl⟩
  -- 9. `hgrp_struct`
  have hgrp_struct : ∀ g ∈ groups,
      (∀ w ∈ g.verts, w ∉ V_ext → ¬ isDummy w → omittedCompNbrs I.G_cap B_cap w = g.ports) ∧
      (∀ j ∈ g.edges, ∃ h : j < I.M_graph.m,
        ((I.M_graph.edge ⟨j, h⟩).1 ∉ V_ext ∧ omittedCompNbrs I.G_cap B_cap (I.M_graph.edge ⟨j, h⟩).1 = g.ports) ∨
        ((I.M_graph.edge ⟨j, h⟩).2 ∉ V_ext ∧ omittedCompNbrs I.G_cap B_cap (I.M_graph.edge ⟨j, h⟩).2 = g.ports) ∨
        g.ports = {(I.M_graph.edge ⟨j, h⟩).1, (I.M_graph.edge ⟨j, h⟩).2}) := by
    intro g hg
    have hsub := (hgrp_ports g hg).2.1
    obtain ⟨idx, rfl⟩ := (hgroups_mem g).mp hg
    dsimp only [grpAt] at hsub ⊢
    split_ifs at hsub ⊢ with h1 h2 h3
    · refine ⟨fun w hw hwV _ => ?_, fun j hj => ?_⟩
      · dsimp only [mkComp] at hw
        rcases List.mem_append.mp hw with ha | hb
        · exact (hwV (hsub (Finset.mem_toList.mp ha))).elim
        · simp only [List.mem_filter, decide_eq_true_eq] at hb
          exact hb.2
      · simp only [mkComp, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
        obtain ⟨e, ⟨_, h1e | h2e⟩, rfl⟩ := hj
        · exact ⟨e.2, Or.inl h1e⟩
        · exact ⟨e.2, Or.inr (Or.inl h2e)⟩
    · refine ⟨fun w hw hwV _ => (hwV (hsub (Finset.mem_toList.mp hw))).elim, fun j hj => ?_⟩
      simp only [mkPair, List.mem_map, List.mem_filter, extPairEdges, List.mem_finRange, true_and,
        decide_eq_true_eq] at hj
      obtain ⟨e, ⟨_, heq⟩, rfl⟩ := hj
      refine ⟨e.2, Or.inr (Or.inr ?_)⟩
      dsimp only [mkPair]; rw [← heq]; ext x; simp [Sym2.mem_toFinset]
    · refine ⟨fun w hw hwV _ => ?_, fun j hj => ?_⟩
      · simp only [mkLoop, List.mem_singleton] at hw
        exact (hwV (hsub (by simp [mkLoop, hw]))).elim
      · simp only [mkLoop, List.mem_map, List.mem_filter, extLoopEdges, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj
        obtain ⟨e, ⟨⟨_, _, _, hloop⟩, hu⟩, rfl⟩ := hj
        refine ⟨e.2, Or.inr (Or.inr ?_)⟩
        dsimp only [mkLoop]; rw [← hloop, hu]; simp
    · refine ⟨fun w hw _ hnd => ?_, fun j hj => by simp [dummyGroup] at hj⟩
      simp only [dummyGroup, dummyVertsList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hw
      exact (hnd hw.2).elim
  exact ⟨groups, hgrp_ports, hgrp_tri_nodup, hgrp_cell, hpart_edges, hpart_verts,
    hdisj_gg, hdisj_gv, hdummy_grp, hgrp_struct⟩

/-! ## Section 4: `MixedCylinder` structure and `build_mixed_cylinder_of_bag` -/

@[expose] public section

/-- The mixed cylindrical rendition `R_M` and its peeled exterior disk drawing `D_ext` on the
mixed society `(M_graph, Ω)` (Lemma 8.7, Steps 2b–3). -/
structure MixedCylinder (I : LiftInput) where
  /-- The 4-linked bag `B_cap` of the capped society `(G_cap, Ω)`. -/
  B_cap : Finset ℕ
  /-- `B_cap` is 4-linked to `Ω` in `G_cap`. -/
  hB_link : IsLinkedBag I.G_cap I.Ω.toFinset B_cap 4
  /-- Every nonempty `U ⊆ B_cap \ Ω` has at least four neighbours in the capped torso. -/
  hB_4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U I.Ω.toFinset →
    4 ≤ (torsoNbrs I.G_cap B_cap U).card
  /-- All vortex boundary society vertices `C` lie in `B_cap`. -/
  hC_sub : ∀ v ∈ I.C, v ∈ B_cap
  /-- All cap society vertices `C'` lie in `B_cap`. -/
  hC'_sub : ∀ v ∈ I.C', v ∈ B_cap
  /-- The peeled exterior disk drawing on `V_ext = B_cap \ C'` with inner vortex boundary `some C`.
  -/
  D_ext : ExteriorDiskDrawing (setTorso I.G_cap B_cap) B_cap I.Ω (B_cap \ I.C'.toFinset)
    { Adj := fun u v => u ∈ B_cap \ I.C'.toFinset ∧ v ∈ B_cap \ I.C'.toFinset ∧
        (setTorso I.G_cap B_cap).Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => (setTorso I.G_cap B_cap).loopless.irrefl _ h⟩ }
    (some I.C)
  /-- The mixed cylindrical rendition `R_M` of `(M_graph, Ω)`. -/
  R_M : Rendition
  /-- `R_M` is a valid rendition of `(M_graph, Ω)`. -/
  hRM_rend : R_M.IsRendition ⟨I.M_graph, I.Ω⟩
  /-- `R_M` is cylindrical. -/
  hRM_cyl : R_M.IsCylindrical
  /-- `R_M` has depth at most `I.d`. -/
  hRM_depth : R_M.DepthAtMost ⟨I.M_graph, I.Ω⟩ I.d
  /-- The nodes of `R_M` are precisely `V_ext = B_cap \ C'`. -/
  hRM_nodes : ∀ v, R_M.map.IsNode v ↔ v ∈ B_cap \ I.C'.toFinset
  /-- The vortex cell of `R_M` has terminals `C`, vertices `c_H.verts`, and edges `cE_M`. -/
  hRM_vortex :
    (R_M.cells[R_M.center]'hRM_cyl.1).ports = I.C ∧
    (R_M.cells[R_M.center]'hRM_cyl.1).verts = I.cH.verts ∧
    (R_M.cells[R_M.center]'hRM_cyl.1).edges = I.cE_M
  /-- The terminals of every non-vortex cell of `R_M` form a clique in `E_ext`. -/
  hRM_ord_clique : ∀ i : Fin R_M.cells.length, i.1 ≠ R_M.center →
    ∀ u ∈ R_M.cells[i].ports, ∀ v ∈ R_M.cells[i].ports, u ≠ v →
      (setTorso I.G_cap B_cap).Adj u v
  /-- Every vertex of `c_H.verts` in `B_cap` belongs to `C`. -/
  hRM_cH_cap : ∀ v ∈ I.cH.verts, v ∈ B_cap → v ∈ I.C
  /-- Every non-vortex cell containing a vertex of `C'` or an old private vertex of an exterior
  `P_J` piece has no terminals and no edges. -/
  hRM_dummy_isolated : ∀ i : Fin R_M.cells.length, i.1 ≠ R_M.center →
    ∀ v ∈ R_M.cells[i].verts,
      (v ∈ I.C' ∨ (v < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
        I.A_J.emb I.extList[j] x = v ∧ v ∉ I.R)) →
      R_M.cells[i].ports = [] ∧ R_M.cells[i].edges = []
  /-- Every vertex of `V_ext` is non-dummy. -/
  hV_ext_non_dummy : ∀ v ∈ B_cap \ I.C'.toFinset,
    v ∉ I.C' ∧ ¬ (v < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
      I.A_J.emb I.extList[j] x = v ∧ v ∉ I.R)

/-- Exterior node set `V_ext = B_cap \ C'`. -/
def MixedCylinder.V_ext {I : LiftInput} (M : MixedCylinder I) : Finset ℕ :=
  M.B_cap \ I.C'.toFinset

/-- Simple exterior frame graph `E_ext = (setTorso G_cap B_cap)|_{V_ext}`. -/
def MixedCylinder.E_ext {I : LiftInput} (M : MixedCylinder I) : SimpleGraph ℕ where
  Adj u v := u ∈ M.V_ext ∧ v ∈ M.V_ext ∧ (setTorso I.G_cap M.B_cap).Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => (setTorso I.G_cap M.B_cap).loopless.irrefl _ h⟩

end

public section

/-- Build a `MixedCylinder I` whose 4-linked bag equals a supplied `B_cap` satisfying
`IsLinkedBag` and the 4-neighbour guarantee, together with exact omitted-component / pair terminal
structure on every non-vortex cell of `M.R_M`. -/
theorem build_mixed_cylinder_of_bag (I : LiftInput) (B_cap : Finset ℕ)
    (hB_link : IsLinkedBag I.G_cap I.Ω.toFinset B_cap 4)
    (hB_4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U I.Ω.toFinset →
      4 ≤ (torsoNbrs I.G_cap B_cap U).card) :
    ∃ M : MixedCylinder I, M.B_cap = B_cap ∧
      ∀ i : Fin M.R_M.cells.length, i.1 ≠ M.R_M.center →
        (∀ w ∈ M.R_M.cells[i].verts, w ∉ M.V_ext →
          ¬ (w ∈ I.C' ∨ (w < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
            I.A_J.emb I.extList[j] x = w ∧ w ∉ I.R)) →
          omittedCompNbrs I.G_cap B_cap w = M.R_M.cells[i].ports.toFinset) ∧
        (∀ j ∈ M.R_M.cells[i].edges, ∃ h : j < I.M_graph.m,
          ((I.M_graph.edge ⟨j, h⟩).1 ∉ M.V_ext ∧
            omittedCompNbrs I.G_cap B_cap (I.M_graph.edge ⟨j, h⟩).1 = M.R_M.cells[i].ports.toFinset) ∨
          ((I.M_graph.edge ⟨j, h⟩).2 ∉ M.V_ext ∧
            omittedCompNbrs I.G_cap B_cap (I.M_graph.edge ⟨j, h⟩).2 = M.R_M.cells[i].ports.toFinset) ∨
          M.R_M.cells[i].ports.toFinset = {(I.M_graph.edge ⟨j, h⟩).1, (I.M_graph.edge ⟨j, h⟩).2}) := by
  classical
  obtain ⟨hΩ4, hC4⟩ := I.four_le_Ω_and_C
  obtain ⟨hC_sub, hC'_sub⟩ := CC'_subset_B_cap I hB_link
  have hC'_disj_Ω : ∀ v ∈ I.C', v ∉ I.Ω := fun v hv hΩ => by
    have h1 := (I.mem_C'_iff.mp hv).1
    have h2 : v < I.J.n := I.hSJ.2.2 v hΩ
    omega
  have hC_adj : ∀ r : Fin I.C.length,
      (setTorso I.G_cap B_cap).Adj I.C[r]
        (I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega))) := fun r => by
    have hdir := I.G_cap_adj_C_step r
    exact ⟨hdir.ne, hC_sub _ (List.getElem_mem _), hC_sub _ (List.getElem_mem _), Or.inl hdir⟩
  have hC'_nbrs := setTorso_adj_C'_iff I hC_sub hC'_sub
  obtain ⟨D_cap⟩ := torso_exteriorDiskDrawing I.S_cap_isValid hΩ4 hB_link I.cap_not_hasProperCross
  have h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_cap → Disjoint U I.Ω.toFinset →
      4 ≤ (simpleNbrs (setTorso I.G_cap B_cap) B_cap U).card := fun U hUne hUB hUΩ => by
    have heq : simpleNbrs (setTorso I.G_cap B_cap) B_cap U = torsoNbrs I.G_cap B_cap U := by
      ext v; simp [simpleNbrs, torsoNbrs]
    rw [heq]; exact hB_4 U hUne hUB hUΩ
  obtain ⟨D_ext⟩ := peel_cap_to_inner_face D_cap h4_simple hC4 I.C'_length I.CC'_nodup
    hC_sub hC'_sub hC'_disj_Ω hC_adj hC'_nbrs
  let V_ext := B_cap \ I.C'.toFinset
  have hV_n : ∀ v ∈ V_ext, v < I.M_graph.n := fun v hv => by
    rw [← I.G_cap_n_eq_M_graph_n]
    exact Finset.mem_range.mp (hB_link.2.1 (Finset.mem_sdiff.mp hv).1)
  have hRM_cH_cap : ∀ v ∈ I.cH.verts, v ∈ B_cap → v ∈ I.C := fun v hv hvB => by
    by_contra hvC; exact cH_interior_not_mem_B_cap I hB_4 hv hvC hvB
  obtain ⟨groups, hgrp_ports, hgrp_tri_nodup, hgrp_cell, hpart_edges, hpart_verts,
    hdisj_gg, hdisj_gv, hdummy_grp, hgrp_struct⟩ := build_mixed_groups I B_cap hB_link hB_4 hC_sub hC'_sub
  have hvortex_some : ∀ cList, some I.C = some cList →
      ∃ cV cE, some (I.cH.verts, I.cE_M) = some (cV, cE) ∧
        (∀ v ∈ cList, v ∈ cV) ∧ (∀ v ∈ cV, v < I.M_graph.n) ∧
        (∀ j ∈ cE, ∃ h : j < I.M_graph.m,
          (I.M_graph.edge ⟨j, h⟩).1 ∈ cV ∧ (I.M_graph.edge ⟨j, h⟩).2 ∈ cV) ∧
        (∀ v ∈ cV, v ∈ V_ext → v ∈ cList) := by
    intro cList hEq; cases hEq
    refine ⟨I.cH.verts, I.cE_M, rfl, (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1, ?_, ?_, ?_⟩
    · intro v hv
      have hvJ : v < I.J.n := (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.2.1 v hv
      exact (assemble_assembly I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M).ctx_lt v
        (Finset.mem_range.mpr (by change v < I.J.n + I.C.length; omega))
    · intro j hj
      obtain ⟨hm, hisv⟩ := (I.mem_cE_M_iff j).mp hj
      obtain ⟨hlt, hcHJ⟩ := (I.isVortexEdgeM_eq_true_iff ⟨j, hm⟩).mp hisv
      refine ⟨hm, ?_⟩
      rw [I.M_graph_edge_of_lt_kept ⟨j, hm⟩ hlt]
      obtain ⟨_, h1, h2⟩ := I.hRJ_rend.2.2.2.2.2.2.2.1 _ I.cH_mem _ hcHJ
      exact ⟨h1, h2⟩
    · intro v hv hvV
      exact hRM_cH_cap v hv (Finset.mem_sdiff.mp hvV).1
  obtain ⟨R_M, hRM_rend, hRM_nodes, hRM_len, hRM_grp, _, hRM_vortex_ex⟩ :=
    claim_8_A_rendition I.S_M_isValid D_ext h4_simple hV_n groups hgrp_ports hgrp_tri_nodup
      hgrp_cell (some (I.cH.verts, I.cE_M)) (fun h => by cases h) hvortex_some
      hpart_edges hpart_verts hdisj_gg hdisj_gv
  obtain ⟨cV, cE, hvx_eq, hcenter_eq, hRM_cyl, _, hvx_p, hvx_v, hvx_e⟩ :=
    hRM_vortex_ex I.C rfl
  cases hvx_eq
  have hRM_vortex : (R_M.cells[R_M.center]'hRM_cyl.1).ports = I.C ∧
      (R_M.cells[R_M.center]'hRM_cyl.1).verts = I.cH.verts ∧
      (R_M.cells[R_M.center]'hRM_cyl.1).edges = I.cE_M := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hcenter_eq]; exact hvx_p
    · simp only [hcenter_eq]; exact hvx_v
    · simp only [hcenter_eq]; exact hvx_e
  have hRM_depth : R_M.DepthAtMost ⟨I.M_graph, I.Ω⟩ I.d := by
    intro c hc h4c T hT
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkc : k = R_M.center
    · subst hkc
      rw [hRM_vortex.1, hRM_vortex.2.1, hRM_vortex.2.2] at hT
      exact vortex_M_transactions_le_d I T hT
    · have hle3 : R_M.cells[k].ports.length ≤ 3 := hRM_cyl.2 ⟨k, hk⟩ hkc
      omega
  have hRM_len' : R_M.cells.length = groups.length + 1 := by simpa using hRM_len
  have hRM_ord_clique : ∀ i : Fin R_M.cells.length, i.1 ≠ R_M.center →
      ∀ u ∈ R_M.cells[i].ports, ∀ v ∈ R_M.cells[i].ports, u ≠ v →
        (setTorso I.G_cap B_cap).Adj u v := by
    intro i hi u hu v hv huv
    have hi_lt : i.1 < groups.length := by have := i.2; omega
    obtain ⟨_, hpf, _, _, _⟩ := hRM_grp ⟨i.1, hi_lt⟩
    have hu' : u ∈ groups[i.1].ports := by
      have h1 : R_M.cells[i.1].ports.toFinset = groups[i.1].ports := by simpa using hpf
      rw [← h1]; exact List.mem_toFinset.mpr (by simpa using hu)
    have hv' : v ∈ groups[i.1].ports := by
      have h1 : R_M.cells[i.1].ports.toFinset = groups[i.1].ports := by simpa using hpf
      rw [← h1]; exact List.mem_toFinset.mpr (by simpa using hv)
    exact ((hgrp_ports _ (List.getElem_mem hi_lt)).2.2 u hu' v hv' huv).2.2
  have hRM_dummy_isolated : ∀ i : Fin R_M.cells.length, i.1 ≠ R_M.center →
      ∀ v ∈ R_M.cells[i].verts,
        (v ∈ I.C' ∨ (v < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
          I.A_J.emb I.extList[j] x = v ∧ v ∉ I.R)) →
        R_M.cells[i].ports = [] ∧ R_M.cells[i].edges = [] := by
    intro i hi v hv hvD
    have hi_lt : i.1 < groups.length := by have := i.2; omega
    obtain ⟨_, _, hpl, hvv, hve⟩ := hRM_grp ⟨i.1, hi_lt⟩
    have hv' : v ∈ groups[i.1].verts := by
      rw [Fin.getElem_fin] at hv
      rwa [hvv] at hv
    obtain ⟨hp0, he0⟩ := hdummy_grp _ (List.getElem_mem hi_lt) v hv' hvD
    have hpl' : R_M.cells[i].ports.length = groups[i.1].ports.card := by simpa using hpl
    have hve' : R_M.cells[i].edges = groups[i.1].edges := by simpa using hve
    exact ⟨List.eq_nil_iff_length_eq_zero.mpr (by rw [hpl', hp0]; simp), hve'.trans he0⟩
  have hV_ext_non_dummy : ∀ v ∈ V_ext,
      v ∉ I.C' ∧ ¬ (v < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
        I.A_J.emb I.extList[j] x = v ∧ v ∉ I.R) := by
    intro v hv
    refine ⟨fun hC' => (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hC'), ?_⟩
    rintro ⟨hlt, j0, x0, hx0, hxw, hvR⟩
    exact oldExtPriv_not_mem_B_cap I hB_4 hlt j0 x0 hx0 hxw hvR (Finset.mem_sdiff.mp hv).1
  refine ⟨⟨B_cap, hB_link, hB_4, hC_sub, hC'_sub, D_ext, R_M, hRM_rend, hRM_cyl, hRM_depth,
    hRM_nodes, hRM_vortex, hRM_ord_clique, hRM_cH_cap, hRM_dummy_isolated, hV_ext_non_dummy⟩, rfl, ?_⟩
  intro i hi
  dsimp only at i hi
  have hi_lt : i.1 < groups.length := by have := i.2; omega
  obtain ⟨_, hpf, _, hvv, hve⟩ := hRM_grp ⟨i.1, hi_lt⟩
  have hpf' : R_M.cells[i].ports.toFinset = groups[i.1].ports := by simpa using hpf
  have hvv' : R_M.cells[i].verts = groups[i.1].verts := by simpa using hvv
  have hve' : R_M.cells[i].edges = groups[i.1].edges := by simpa using hve
  obtain ⟨hsw, hse⟩ := hgrp_struct _ (List.getElem_mem hi_lt)
  refine ⟨fun w hw hwV hnd => ?_, fun j hj => ?_⟩
  · rw [hpf']; exact hsw w (hvv' ▸ hw) hwV hnd
  · rw [hpf']; exact hse j (hve' ▸ hj)

end

end MinorDecomp
