module

public import MinorDecomp.Nest.SphereSplitHost
public import MinorDecomp.Nest.ChildCylinder
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Child-Cylinder Extraction on Cut Sphere Maps (`SphereSplitChild`)

Builds on `SphereSplitHost` and `ChildCylinder` to provide `extractSphereChildCylinder`: given a
refined sphere `NodeMap` `M` with opening face `f_open`, surface cells `surfCells`, top cycle
`Γ_top`, and `s_c` nested cycles `(D i, Γ_sub i)` inside `Γ_top`, builds a standalone traced
cylindrical rendition and nest (`SphereChildOutput`) with exact `M`-level vertex/edge
characterizations.
-/

namespace MinorDecomp

public section

/-- If `a ≠ b` are consecutive `M`-nodes along a simple cycle `D` whose edges are covered by
`surfCells` and the edge leaving `a` lies in `surfCells[k]`, then both `D.verts[a]` and
`D.verts[b]` are distinct terminals of `surfCells[k]`. -/
theorem cycle_consecutive_nodes_ports {G : Graph} {M : NodeMap}
    {surfCells : List Cell}
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin surfCells.length, e ∈ surfCells[k].edges)
    {a b : Fin D.verts.length} (hab : a ≠ b)
    (ha_M : M.IsNode D.verts[a]) (hb_M : M.IsNode D.verts[b])
    (hmid_M : ∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
      ¬ M.IsNode (D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ hD.1)))
    {k : Fin surfCells.length} (he_orig : D.edges[a.1]'(hD.2.1.symm ▸ a.2) ∈ surfCells[k].edges) :
    D.verts[a] ∈ surfCells[k].ports ∧ D.verts[b] ∈ surfCells[k].ports ∧ D.verts[a] ≠ D.verts[b] := by
  obtain ⟨hlt, h1, h2⟩ := hcell_edges _ (List.getElem_mem k.2) _ he_orig
  have hJ := hD.edge_joins ⟨a.1, hD.2.1.symm ▸ a.2⟩
  simp only [Fin.getElem_fin] at hJ
  have ha_in_k : D.verts[a] ∈ surfCells[k].verts := by
    have hEq : G.edge ⟨D.edges[a.1]'(hD.2.1.symm ▸ a.2), hD.edge_lt ⟨a.1, hD.2.1.symm ▸ a.2⟩⟩ =
        G.edge ⟨D.edges[a.1]'(hD.2.1.symm ▸ a.2), hlt⟩ := rfl
    rw [hEq] at hJ
    rcases hJ with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h' ▸ h1; exact h' ▸ h2]
  have hne_ab : D.verts[a] ≠ D.verts[b] := fun heq =>
    hab (Fin.ext ((List.Nodup.getElem_inj_iff hD.2.2.1).mp heq))
  have hwalk : ∀ d, d ≤ (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
      D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ hD.1) ∈ surfCells[k].verts ∧
      (d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
        D.edges[(a.1 + d) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1) ∈ surfCells[k].edges) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h0 : (a.1 + 0) % D.verts.length = a.1 := by rw [Nat.add_zero, Nat.mod_eq_of_lt a.2]
      have hv0 : D.verts[(a.1 + 0) % D.verts.length]'(Nat.mod_lt _ hD.1) ∈ surfCells[k].verts := by
        have heq : D.verts[(a.1 + 0) % D.verts.length]'(Nat.mod_lt _ hD.1) = D.verts[a] := by congr 1
        exact heq ▸ ha_in_k
      have he0 : D.edges[(a.1 + 0) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1) ∈ surfCells[k].edges := by
        have heq : D.edges[(a.1 + 0) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1) =
            D.edges[a.1]'(hD.2.1.symm ▸ a.2) := by congr 1
        exact heq ▸ he_orig
      exact ⟨hv0, fun _ => he0⟩
    | succ d ih =>
      intro hd_le
      have hed' := (ih (by omega)).2 (by omega)
      obtain ⟨hlt', h1', h2'⟩ := hcell_edges _ (List.getElem_mem k.2) _ hed'
      have hJ' := hD.edge_joins ⟨(a.1 + d) % D.verts.length, hD.2.1.symm ▸ Nat.mod_lt _ hD.1⟩
      simp only [Fin.getElem_fin] at hJ'
      have hmod : ((a.1 + d) % D.verts.length + 1) % D.verts.length =
          (a.1 + (d + 1)) % D.verts.length := by rw [Nat.mod_add_mod, Nat.add_assoc]
      have hvd : D.verts[(a.1 + (d + 1)) % D.verts.length]'(Nat.mod_lt _ hD.1) ∈ surfCells[k].verts := by
        have hEq : G.edge ⟨D.edges[(a.1 + d) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1),
            hD.edge_lt ⟨(a.1 + d) % D.verts.length, hD.2.1.symm ▸ Nat.mod_lt _ hD.1⟩⟩ =
            G.edge ⟨D.edges[(a.1 + d) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1), hlt'⟩ := rfl
        rw [hEq] at hJ'
        have hv_step : D.verts[((a.1 + d) % D.verts.length + 1) % D.verts.length]'(Nat.mod_lt _ hD.1) ∈
            surfCells[k].verts := by
          rcases hJ' with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact h' ▸ h2'; exact h' ▸ h1']
        have heq : D.verts[(a.1 + (d + 1)) % D.verts.length]'(Nat.mod_lt _ hD.1) =
            D.verts[((a.1 + d) % D.verts.length + 1) % D.verts.length]'(Nat.mod_lt _ hD.1) := by
          congr 1; exact hmod.symm
        exact heq ▸ hv_step
      refine ⟨hvd, fun hd_lt => ?_⟩
      obtain ⟨k', hek'⟩ := hD_cov
        (D.edges[(a.1 + (d + 1)) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1))
        (List.getElem_mem (hD.2.1.symm ▸ Nat.mod_lt _ hD.1))
      by_cases hkeq : k' = k
      · exact hkeq ▸ hek'
      · obtain ⟨hlt2, h12, h22⟩ := hcell_edges _ (List.getElem_mem k'.2) _ hek'
        have hJ2 := hD.edge_joins ⟨(a.1 + (d + 1)) % D.verts.length, hD.2.1.symm ▸ Nat.mod_lt _ hD.1⟩
        simp only [Fin.getElem_fin] at hJ2
        have hvd2 : D.verts[(a.1 + (d + 1)) % D.verts.length]'(Nat.mod_lt _ hD.1) ∈ surfCells[k'].verts := by
          have hEq : G.edge ⟨D.edges[(a.1 + (d + 1)) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1),
              hD.edge_lt ⟨(a.1 + (d + 1)) % D.verts.length, hD.2.1.symm ▸ Nat.mod_lt _ hD.1⟩⟩ =
              G.edge ⟨D.edges[(a.1 + (d + 1)) % D.verts.length]'(hD.2.1.symm ▸ Nat.mod_lt _ hD.1), hlt2⟩ := rfl
          rw [hEq] at hJ2
          rcases hJ2 with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h' ▸ h12; exact h' ▸ h22]
        exact (hmid_M (d + 1) (by omega) hd_lt (hcell_sh k' k hkeq _ hvd2 hvd)).elim
  have hstep := (hwalk _ (le_refl _)).1
  have hidx_b : (a.1 + (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1)) % D.verts.length = b.1 := by
    split_ifs with hlt
    · rw [show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
    · rw [show a.1 + (b.1 + D.verts.length - a.1) = b.1 + D.verts.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  have hb_in_k : D.verts[b] ∈ surfCells[k].verts := by
    have heq : D.verts[b] =
        D.verts[(a.1 + (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1)) % D.verts.length]'(Nat.mod_lt _ hD.1) := by
      simp only [Fin.getElem_fin]; congr 1; exact hidx_b.symm
    exact heq ▸ hstep
  exact ⟨hcell_np _ (List.getElem_mem k.2) _ ha_in_k ha_M,
         hcell_np _ (List.getElem_mem k.2) _ hb_in_k hb_M, hne_ab⟩

/-- Output of `extractSphereChildCylinder`: a standalone child society `S_c`, embedding `emb`,
traced cylindrical rendition `(R_c, T_c, arcChoice_c)`, nest `C_c`, and exact `M`-level
characterizations of `H_c` and each cycle's `innerSubgraph`. -/
structure SphereChildOutput (G : Graph) (M : NodeMap) (f_open : Fin M.F)
    (surfCells : List Cell) (cellFace : Fin surfCells.length → Fin M.F)
    (Γ_top : List (Fin M.F)) (V_ctr E_ctr : List ℕ) (revBdry : Bool)
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ_sub : Fin s_c → List (Fin M.F)) where
  H_c : Subgraph
  Ω_c : List ℕ
  S_c : Society
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  R_c : Rendition
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  T_c : TracedMap S_c R_c
  arcChoice_c : Fin R_c.cells.length → Bool
  C_c : Fin s_c → Cycle
  hN_c : T_c.IsNest hR_c C_c
  hS_c : S_c.IsValid
  hH_sub : H_c.IsSubgraphOf G
  hΩ_eq : Ω_c = if revBdry then (Γ_top.map fun c => (M.lab c).getD 0).reverse
                 else Γ_top.map fun c => (M.lab c).getD 0
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hCc_eq : ∀ i : Fin s_c, C_c i = pullCycle vInv eInv (D i)
  hH_verts : ∀ v, v ∈ H_c.verts ↔
    (∃ z : Fin M.F, (onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z) ∧ M.lab z = some v) ∨
    v ∈ V_ctr ∨
    ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ v ∈ surfCells[k].verts
  hH_edges : ∀ e, e ∈ H_c.edges ↔
    e ∈ E_ctr ∨
    ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ e ∈ surfCells[k].edges
  hIV_M : ∀ (i : Fin s_c) (u : ℕ), u < S_c.graph.n →
    (u ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
      (emb.vEmb u ∈ (D i).verts ∧ M.IsNode (emb.vEmb u)) ∨
      emb.vEmb u ∈ V_ctr ∨
      (∃ k : Fin surfCells.length,
        onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
        M.SameFaceSide (Γ_sub i) (cellFace k) f_open ∧
        emb.vEmb u ∈ surfCells[k].verts) ∨
      (∃ z : Fin M.F,
        onChosenSide M.toMap Γ_top f_open z ∧
        M.lab z = some (emb.vEmb u) ∧
        M.SameFaceSide (Γ_sub i) z f_open))
  hIE_M : ∀ (i : Fin s_c) (e : ℕ), e < S_c.graph.m →
    (e ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
      emb.eEmb e ∈ E_ctr ∨
      ∃ k : Fin surfCells.length,
        onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
        M.SameFaceSide (Γ_sub i) (cellFace k) f_open ∧
        emb.eEmb e ∈ surfCells[k].edges)

/-- Extract a standalone child cylinder (`SphereChildOutput`) from a refined sphere `NodeMap` `M`
by cutting along `Γ_top` (keeping the `f_open` side) and tracing `s_c` nested cycles `(D i, Γ_sub i)`. -/
theorem extractSphereChildCylinder {G : Graph} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (f_open : Fin M.F)
    (hM_nodes_lt : ∀ v, M.IsNode v → v < G.n)
    (surfCells : List Cell)
    (cellFace : Fin surfCells.length → Fin M.F)
    (isRef : Fin surfCells.length → Bool)
    (refs : ∀ k : Fin surfCells.length, isRef k = true → CellRefinement M surfCells[k])
    (hcell_faceA : ∀ (k : Fin surfCells.length) (hk : isRef k = true), (refs k hk).faceA = cellFace k)
    (hcell_ord : ∀ c ∈ surfCells, c.ports.length ≤ 3)
    (hcell_nd : ∀ c ∈ surfCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < G.n))
    (hcell_bdry : ∀ k : Fin surfCells.length, isRef k = false →
      surfCells[k].ports.length = 2 ∧ M.AppearsAround (cellFace k) surfCells[k].ports)
    (hcell_faces_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ¬ M.SameFace (cellFace k₁) (cellFace k₂) ∧
      (∀ h₁ : isRef k₁ = true, ¬ M.SameFace (refs k₁ h₁).faceB (cellFace k₂)) ∧
      (∀ h₂ : isRef k₂ = true, ¬ M.SameFace (cellFace k₁) (refs k₂ h₂).faceB) ∧
      (∀ (h₁ : isRef k₁ = true) (h₂ : isRef k₂ = true), ¬ M.SameFace (refs k₁ h₁).faceB (refs k₂ h₂).faceB))
    (hcell_ne_open : ∀ k : Fin surfCells.length,
      ¬ M.SameFace (cellFace k) f_open ∧
      (∀ hk : isRef k = true, ¬ M.SameFace (refs k hk).faceB f_open))
    (hcell_chords_disj : ∀ (k₁ k₂ : Fin surfCells.length) (h₁ : isRef k₁ = true) (h₂ : isRef k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁ h₁).chord a b) ((refs k₂ h₂).chord a' b'))
    (hcell_edges : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcell_edisj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ → ∀ e, e ∈ surfCells[k₁].edges → e ∉ surfCells[k₂].edges)
    (hcell_np : ∀ c ∈ surfCells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcell_sh : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ∀ v ∈ surfCells[k₁].verts, v ∈ surfCells[k₂].verts → M.IsNode v)
    (ports_ctr V_ctr E_ctr : List ℕ)
    (hctr_nd : ports_ctr.Nodup)
    (hctr_ports_sub : ∀ v ∈ ports_ctr, v ∈ V_ctr)
    (hctr_V_lt : ∀ v ∈ V_ctr, v < G.n)
    (hctr_app : M.AppearsAround f_open ports_ctr)
    (hctr_edges : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (hctr_edisj : ∀ e ∈ E_ctr, ∀ c ∈ surfCells, e ∉ c.edges)
    (hctr_np : ∀ v ∈ V_ctr, M.IsNode v → v ∈ ports_ctr)
    (hctr_meet_surf : ∀ c ∈ surfCells, ∀ v ∈ V_ctr, v ∈ c.verts → v ∈ ports_ctr)
    (Γ_top : List (Fin M.F))
    (hΓtop_cyc : M.IsCycle Γ_top)
    (hΓtop_lab : ∀ c ∈ Γ_top, ∃ v, M.lab c = some v)
    (revBdry : Bool)
    {s_c : ℕ} (D : Fin s_c → Cycle) (Γ_sub : Fin s_c → List (Fin M.F))
    (hD_cyc : ∀ i : Fin s_c, (D i).IsCycleIn G)
    (hD_cov : ∀ i : Fin s_c, ∀ e ∈ (D i).edges,
      ∃ k : Fin surfCells.length, onChosenSide M.toMap Γ_top f_open (cellFace k) ∧ e ∈ surfCells[k].edges)
    (hD_two_cells : ∀ i : Fin s_c, ∃ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ ∧
      onChosenSide M.toMap Γ_top f_open (cellFace k₁) ∧
      onChosenSide M.toMap Γ_top f_open (cellFace k₂) ∧
      (∃ e ∈ (D i).edges, e ∈ surfCells[k₁].edges) ∧
      (∃ e ∈ (D i).edges, e ∈ surfCells[k₂].edges))
    (hD_disj : ∀ i j : Fin s_c, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hD_miss_top : ∀ i : Fin s_c, ∀ v ∈ (D i).verts, ∀ c ∈ Γ_top, M.lab c ≠ some v)
    (hD_no_bdry_cell : ∀ i : Fin s_c, ∀ k : Fin surfCells.length, isRef k = false →
      ∀ e ∈ (D i).edges, e ∉ surfCells[k].edges)
    (hΓ_cyc : ∀ i : Fin s_c, M.IsCycle (Γ_sub i))
    (hΓ_lab : ∀ i : Fin s_c, ∀ c ∈ Γ_sub i, ∃ v, M.lab c = some v)
    (hΓ_in : ∀ i : Fin s_c, ∀ c ∈ Γ_sub i,
      onChosenSide M.toMap Γ_top f_open c ∧ onChosenSide M.toMap Γ_top f_open (M.t2 c))
    (hΓ_nodes : ∀ i : Fin s_c, ∀ v, (∃ c ∈ Γ_sub i, M.lab c = some v) ↔ v ∈ (D i).verts ∧ M.IsNode v)
    (hΓ_sep : ∀ i : Fin s_c, ∀ c ∈ Γ_top,
      ¬ M.SameFaceSide (Γ_sub i) f_open c ∧ ¬ M.SameFaceSide (Γ_sub i) f_open (M.t2 c))
    (hΓ_nested : ∀ i j : Fin s_c, i < j → ∀ c ∈ Γ_sub i, M.SameFaceSide (Γ_sub j) c f_open)
    (hΓ_match : ∀ i : Fin s_c, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M.IsNode (D i).verts[a] → M.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1))) →
      ∀ (k : Fin surfCells.length) (hk : isRef k = true),
        (D i).edges[a.1]'((hD_cyc i).2.1.symm ▸ a.2) ∈ surfCells[k].edges →
        M.OnCycle (Γ_sub i) ((refs k hk).chord (D i).verts[a] (D i).verts[b])) :
    Nonempty (SphereChildOutput G M f_open surfCells cellFace Γ_top V_ctr E_ctr revBdry D Γ_sub) := by
  classical
  obtain ⟨h⟩ := buildSphereChildHost hM hχ f_open hM_nodes_lt surfCells cellFace isRef refs
    hcell_faceA hcell_ord hcell_nd hcell_bdry hcell_faces_disj hcell_ne_open hcell_chords_disj
    hcell_edges hcell_edisj hcell_np hcell_sh ports_ctr V_ctr E_ctr hctr_nd hctr_ports_sub
    hctr_V_lt hctr_app hctr_edges hctr_edisj hctr_np hctr_meet_surf Γ_top hΓtop_cyc hΓtop_lab revBdry
  let M_c := M.splitSide hM hχ Γ_top hΓtop_cyc f_open
  let outer_c : Fin M_c.F := M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open
  have hopen_in : onChosenSide M.toMap Γ_top f_open f_open := Relation.EqvGen.refl _
  let center_c : Fin M_c.F := M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl hopen_in)
  let Γ_c : Fin s_c → List (Fin M_c.F) := fun i =>
    (Γ_sub i).pmap (fun c hc =>
      M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open c (Or.inl (hΓ_in i c hc).1)) (fun _ h => h)
  have hΓc_props := fun i => NodeMap.splitSide_liftCycle_props hM hχ hΓtop_cyc (hΓ_cyc i) (hΓ_in i)
  obtain ⟨c0, hc0_or, hc0_in, hbout⟩ := Map.splitSide_bdry_mirror_flag hM.1 hχ hΓtop_cyc f_open
  have hD_V_Hc : ∀ i : Fin s_c, ∀ v ∈ (D i).verts, v ∈ h.H_c.verts := by
    intro i v hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    have he_idx : idx < (D i).edges.length := (hD_cyc i).2.1.symm ▸ hidx
    obtain ⟨k, hkin, hek⟩ := hD_cov i _ (List.getElem_mem he_idx)
    obtain ⟨hlt, h1, h2⟩ := hcell_edges _ (List.getElem_mem k.2) _ hek
    have hJ := (hD_cyc i).edge_joins ⟨idx, he_idx⟩
    simp only [Fin.getElem_fin] at hJ
    have hv_in_k : (D i).verts[idx]'hidx ∈ surfCells[k].verts := by
      have hEq : G.edge ⟨(D i).edges[idx]'he_idx, (hD_cyc i).edge_lt ⟨idx, he_idx⟩⟩ =
          G.edge ⟨(D i).edges[idx]'he_idx, hlt⟩ := rfl
      rw [hEq] at hJ
      rcases hJ with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h' ▸ h1; exact h' ▸ h2]
    exact (h.hH_verts _).mpr (Or.inr (Or.inr ⟨k, hkin, hv_in_k⟩))
  have hD_E_Hc : ∀ i : Fin s_c, ∀ e ∈ (D i).edges, e ∈ h.H_c.edges := by
    intro i e he
    obtain ⟨k, hkin, hek⟩ := hD_cov i e he
    exact (h.hH_edges e).mpr (Or.inr ⟨k, hkin, hek⟩)
  have hD_avoids_ctr : ∀ i : Fin s_c, ∀ e ∈ (D i).edges, e ∉ h.c_ctr.edges := by
    intro i e he hec
    rw [h.hc_ctr_edges] at hec
    obtain ⟨k, _, hek⟩ := hD_cov i e he
    exact hctr_edisj e hec _ (List.getElem_mem k.2) hek
  have hD_two_ord : ∀ i : Fin s_c, ∃ j₁ j₂ : Fin h.ordCells.length, j₁ ≠ j₂ ∧
      (∃ e ∈ (D i).edges, e ∈ h.ordCells[j₁].edges) ∧
      (∃ e ∈ (D i).edges, e ∈ h.ordCells[j₂].edges) := by
    intro i
    obtain ⟨k₁, k₂, hkne, hk1_in, hk2_in, ⟨e₁, he₁D, he₁k⟩, ⟨e₂, he₂D, he₂k⟩⟩ := hD_two_cells i
    obtain ⟨j₁, rfl⟩ := h.horigK_surj k₁ hk1_in
    obtain ⟨j₂, rfl⟩ := h.horigK_surj k₂ hk2_in
    refine ⟨j₁, j₂, fun hjeq => hkne (congrArg h.origK hjeq),
      ⟨e₁, he₁D, by rw [h.hord_get j₁]; exact he₁k⟩,
      ⟨e₂, he₂D, by rw [h.hord_get j₂]; exact he₂k⟩⟩
  have hD_int_cells : ∀ i : Fin s_c, ∀ j : Fin h.ordCells.length,
      (∃ e ∈ (D i).edges, e ∈ h.ordCells[j].edges) → h.isInt j = true := by
    intro i j ⟨e, heD, hej⟩
    have he_orig : e ∈ surfCells[h.origK j].edges := by rwa [h.hord_get j] at hej
    have hr : isRef (h.origK j) = true := by
      cases hrf : isRef (h.origK j) with
      | true => rfl
      | false => exact (hD_no_bdry_cell i (h.origK j) hrf e heD he_orig).elim
    apply (h.hisInt_iff j).mpr
    refine ⟨hr, ?_⟩
    by_contra hnotB
    have hA_in : onChosenSide M.toMap Γ_top f_open (refs (h.origK j) hr).faceA :=
      (hcell_faceA (h.origK j) hr).symm ▸ h.horigK_in j
    have h2 : surfCells[h.origK j].ports.length = 2 := by
      by_contra hne2
      exact hnotB ((refs (h.origK j) hr).faceB_eq_of_ne_two hne2 ▸ hA_in)
    have hD_cov_all : ∀ e' ∈ (D i).edges, ∃ k : Fin surfCells.length, e' ∈ surfCells[k].edges :=
      fun e' he' => let ⟨k, _, hk⟩ := hD_cov i e' he'; ⟨k, hk⟩
    have hD_two_all : ∃ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ ∧
        (∃ e' ∈ (D i).edges, e' ∈ surfCells[k₁].edges) ∧
        (∃ e' ∈ (D i).edges, e' ∈ surfCells[k₂].edges) := by
      obtain ⟨k₁, k₂, hne, _, _, h1, h2'⟩ := hD_two_cells i; exact ⟨k₁, k₂, hne, h1, h2'⟩
    obtain ⟨v, hvD, hvp⟩ := cycle_hits_port_of_two_cells hcell_edges hcell_edisj hcell_np hcell_sh
      (hD_cyc i) hD_cov_all hD_two_all ⟨e, heD, he_orig⟩
    obtain ⟨z, hzΓ, hlz⟩ := twoPort_split_ports_on_cycle hM hΓtop_cyc
      (hcell_nd _ (List.getElem_mem (h.origK j).2)).1 h2 (refs (h.origK j) hr) hA_in hnotB v hvp
    exact hD_miss_top i v hvD z hzΓ hlz
  have hD_node_iff : ∀ i : Fin s_c, ∀ v ∈ (D i).verts, M_c.IsNode v ↔ M.IsNode v := by
    intro i v hv; constructor
    · rintro ⟨z, hlz⟩; exact ⟨_, hlz⟩
    · intro hn
      obtain ⟨c, hc, hlc⟩ := (hΓ_nodes i v).mpr ⟨hv, hn⟩
      exact (NodeMap.splitSide_isNode_iff hM hχ hΓtop_cyc v).mpr ⟨c, Or.inl (hΓ_in i c hc).1, hlc⟩
  have hΓc_lab_some : ∀ i : Fin s_c, ∀ c ∈ Γ_c i, ∃ v, M_c.lab c = some v := by
    intro i c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
    obtain ⟨v, hv⟩ := hΓ_lab i c' hc'
    refine ⟨v, ?_⟩
    change M.lab (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open _) = some v
    rw [Map.splitOut_splitIn]; exact hv
  have hΓc_nodes : ∀ i : Fin s_c, ∀ v,
      (∃ c ∈ Γ_c i, M_c.lab c = some v) ↔ v ∈ (D i).verts ∧ M_c.IsNode v := by
    intro i v
    have hmem_map : (∃ c ∈ Γ_c i, M_c.lab c = some v) ↔ (∃ c ∈ Γ_sub i, M.lab c = some v) := by
      have h1 : some v ∈ (Γ_c i).map M_c.lab ↔ some v ∈ (Γ_sub i).map M.lab := by
        rw [(hΓc_props i).2.1]
      simpa [List.mem_map] using h1
    rw [hmem_map, hΓ_nodes i v]
    exact ⟨fun ⟨hv, hn⟩ => ⟨hv, (hD_node_iff i v hv).mpr hn⟩,
           fun ⟨hv, hn⟩ => ⟨hv, (hD_node_iff i v hv).mp hn⟩⟩
  have hΓc_sep : ∀ i : Fin s_c, ¬ M_c.SameFaceSide (Γ_c i) center_c outer_c := by
    intro i hco
    have hbo := (hΓc_props i).2.2.2.2 c0 hc0_in hbout
    have hcc0 := ((hΓc_props i).2.2.2.1 f_open c0 hopen_in hc0_in).mp
      (Relation.EqvGen.trans _ _ _ hco hbo)
    have hsep0 := hΓ_sep i (Γ_top[0]'hΓtop_cyc.1) (List.getElem_mem hΓtop_cyc.1)
    rcases hc0_or with rfl | rfl
    · exact hsep0.1 hcc0
    · exact hsep0.2 hcc0
  have hΓc_nested : ∀ i j : Fin s_c, i < j → ∀ c ∈ Γ_c i, M_c.SameFaceSide (Γ_c j) c center_c := by
    intro i j hij c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
    exact ((hΓc_props j).2.2.2.1 c' f_open (hΓ_in i c' hc').1 hopen_in).mpr (hΓ_nested i j hij c' hc')
  have hΓc_match : ∀ i : Fin s_c, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M_c.IsNode (D i).verts[a] → M_c.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M_c.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1))) →
      ∀ (j : Fin h.ordCells.length) (hj : h.isInt j = true),
        (D i).edges[a.1]'((hD_cyc i).2.1.symm ▸ a.2) ∈ h.ordCells[j].edges →
        M_c.OnCycle (Γ_c i) ((h.intRef j hj).chord (D i).verts[a] (D i).verts[b]) := by
    intro i a b hab ha_n hb_n hmid j hj hej
    have ha_M : M.IsNode (D i).verts[a] := (hD_node_iff i _ (List.getElem_mem a.2)).mp ha_n
    have hb_M : M.IsNode (D i).verts[b] := (hD_node_iff i _ (List.getElem_mem b.2)).mp hb_n
    have hmid_M : ∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1)) :=
      fun d hd0 hdlt hn => hmid d hd0 hdlt ((hD_node_iff i _ (List.getElem_mem _)).mpr hn)
    have hr : isRef (h.origK j) = true := ((h.hisInt_iff j).mp hj).1
    have he_orig : (D i).edges[a.1]'((hD_cyc i).2.1.symm ▸ a.2) ∈ surfCells[h.origK j].edges := by
      rwa [h.hord_get j] at hej
    have honM := hΓ_match i a b hab ha_M hb_M hmid_M (h.origK j) hr he_orig
    have hports_ab := cycle_consecutive_nodes_ports hcell_edges hcell_np hcell_sh (hD_cyc i)
      (fun e' he' => let ⟨k, _, hk⟩ := hD_cov i e' he'; ⟨k, hk⟩) hab ha_M hb_M hmid_M he_orig
    obtain ⟨hch_in, hch_eq⟩ := h.hint_chord_eq j hj hr _ hports_ab.1 _ hports_ab.2.1 hports_ab.2.2
    rw [hch_eq]
    exact ((hΓc_props i).2.2.1 _).mpr (by rw [Map.splitOut_splitIn]; exact honM)
  obtain ⟨cc⟩ := buildChildCylinder h.hH_sub h.hΩ_nd h.hΩ_sub outer_c center_c h.c_ctr h.ordCells
    h.hc_ctr_face h.hR_host h.hord_le3 h.isInt h.hbdry_two h.intRef h.hint_faceA h.hint_ne_outer
    h.hint_ne_center h.hint_ne_bdry h.hint_faces_disj h.hint_chords_disj D Γ_c
    (fun i => ⟨hD_cyc i, hD_V_Hc i, hD_E_Hc i⟩) hD_disj hD_avoids_ctr hD_two_ord hD_int_cells
    (fun i => (hΓc_props i).1) hΓc_lab_some hΓc_nodes hΓc_sep hΓc_nested hΓc_match
  have hord_f_eq : ∀ (j : Fin h.ordCells.length) (hfj : h.ordCells[j].face < M_c.F),
      (⟨h.ordCells[j].face, hfj⟩ : Fin M_c.F) =
        M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (h.origK j)) (Or.inl (h.horigK_in j)) :=
    fun j hfj => Fin.ext (congrArg Cell.face (h.hord_get j))
  refine ⟨⟨h.H_c, h.Ω_c, cc.S_c, cc.emb, cc.vInv, cc.eInv, cc.R_c, cc.hR_c, cc.hCyl_c, cc.T_c,
    cc.arcChoice_c, cc.C_c, cc.hN_c, cc.hS_c, h.hH_sub, h.hΩ_eq,
    cc.hv_left, cc.hv_right, cc.he_left, cc.he_right, cc.hCc_eq, h.hH_verts, h.hH_edges, ?_, ?_⟩⟩
  · intro i u hu
    rw [cc.hinner_verts i u hu, h.hc_ctr_verts]
    refine or_congr ⟨fun ⟨hv, hn⟩ => ⟨hv, (hD_node_iff i _ hv).mp hn⟩,
                      fun ⟨hv, hn⟩ => ⟨hv, (hD_node_iff i _ hv).mpr hn⟩⟩
      (or_congr_right (or_congr ?_ ?_))
    · constructor
      · rintro ⟨j, hfj, hsfs, hvj⟩
        rw [hord_f_eq j hfj] at hsfs
        refine ⟨h.origK j, h.horigK_in j, ((hΓc_props i).2.2.2.1 _ _ (h.horigK_in j) hopen_in).mp hsfs, ?_⟩
        rwa [h.hord_get j] at hvj
      · rintro ⟨k, hkin, hsfs, hvk⟩
        obtain ⟨j, rfl⟩ := h.horigK_surj k hkin
        have hfj : h.ordCells[j].face < M_c.F := by rw [h.hord_get j]; exact (M.toMap.splitIn ..).2
        refine ⟨j, hfj, ?_, by rw [h.hord_get j]; exact hvk⟩
        rw [hord_f_eq j hfj]
        exact ((hΓc_props i).2.2.2.1 _ _ hkin hopen_in).mpr hsfs
    · constructor
      · rintro ⟨z, hlz, hsfs⟩
        have hnot_bdry : ¬ M_c.SameFace z outer_c := fun hsf =>
          hΓc_sep i (Relation.EqvGen.trans _ _ _ hsfs.symm
            ((Map.onChosenSide_of_sameFace hsf).mp (Relation.EqvGen.refl _)).symm)
        have hz_in : onChosenSide M.toMap Γ_top f_open (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open z) := by
          by_contra hnot
          exact hnot_bdry ((Map.splitSide_bdryFace_iff hM.1 hχ hΓtop_cyc z).mpr hnot).symm
        have hzeq : z = M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open
            (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open z) (Or.inl hz_in) :=
          Map.splitOut_injective hM.1 hχ hΓtop_cyc (by rw [Map.splitOut_splitIn])
        rw [hzeq] at hsfs
        exact ⟨M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open z, hz_in, hlz,
          ((hΓc_props i).2.2.2.1 _ _ hz_in hopen_in).mp hsfs⟩
      · rintro ⟨z, hzin, hlz, hsfs⟩
        refine ⟨M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open z (Or.inl hzin), ?_,
          ((hΓc_props i).2.2.2.1 _ _ hzin hopen_in).mpr hsfs⟩
        change M.lab (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open _) = some (cc.emb.vEmb u)
        rw [Map.splitOut_splitIn]; exact hlz
  · intro i e he
    rw [cc.hinner_edges i e he, h.hc_ctr_edges]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, hfj, hsfs, hej⟩
      rw [hord_f_eq j hfj] at hsfs
      refine ⟨h.origK j, h.horigK_in j, ((hΓc_props i).2.2.2.1 _ _ (h.horigK_in j) hopen_in).mp hsfs, ?_⟩
      rwa [h.hord_get j] at hej
    · rintro ⟨k, hkin, hsfs, hek⟩
      obtain ⟨j, rfl⟩ := h.horigK_surj k hkin
      have hfj : h.ordCells[j].face < M_c.F := by rw [h.hord_get j]; exact (M.toMap.splitIn ..).2
      refine ⟨j, hfj, ?_, by rw [h.hord_get j]; exact hek⟩
      rw [hord_f_eq j hfj]
      exact ((hΓc_props i).2.2.2.1 _ _ hkin hopen_in).mpr hsfs

end

end MinorDecomp
