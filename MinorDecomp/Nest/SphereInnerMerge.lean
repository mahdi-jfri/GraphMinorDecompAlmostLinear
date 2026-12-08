module

public import MinorDecomp.Nest.SphereSplitChild
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Inner-Merge Disk Cut for Child-Cylinder Extraction (`SphereInnerMerge`)

Provides `cutInnerMergeDisk`: given a refined sphere `NodeMap` `M` with opening face `f_open`,
outer face `outer_ref`, inner merge cycle `Γ_m`, top cycle `Γ_top`, and `s_hi` upper cycles
`(D i, Γ_sub i)` strictly between `Γ_m` and `Γ_top`, cuts `M` along `Γ_m` (keeping the
`outer_ref` side), installs the merged center cell `(ports_m, V_ctr, E_ctr)` on the cut boundary
face `f_m`, and delegates to `extractSphereChildCylinder`, returning `InnerMergeOutput` with exact
`M`-level characterizations of `H_c` and each cycle's `innerSubgraph`.
-/

namespace MinorDecomp

public section

/-- Output of `cutInnerMergeDisk`: a standalone child cylinder built after cutting `M` along an
inner merge cycle `Γ_m` (keeping the `outer_ref` side of `Γ_m`, with merged center `(V_ctr, E_ctr)`),
then cutting along `Γ_top`, with exact `M`-level characterizations of `H_c` and each cycle's
`innerSubgraph`. -/
structure InnerMergeOutput (G : Graph) (M : NodeMap) (f_open outer_ref : Fin M.F)
    (surfCells : List Cell) (cellFace : Fin surfCells.length → Fin M.F)
    (Γ_m Γ_top : List (Fin M.F)) (V_ctr E_ctr : List ℕ) (revBdry : Bool)
    {s_hi : ℕ} (D : Fin s_hi → Cycle) (Γ_sub : Fin s_hi → List (Fin M.F)) where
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
  C_c : Fin s_hi → Cycle
  hN_c : T_c.IsNest hR_c C_c
  hS_c : S_c.IsValid
  hH_sub : H_c.IsSubgraphOf G
  hΩ_eq : Ω_c = if revBdry then (Γ_top.map fun c => (M.lab c).getD 0).reverse
                 else Γ_top.map fun c => (M.lab c).getD 0
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hCc_eq : ∀ i : Fin s_hi, C_c i = pullCycle vInv eInv (D i)
  hH_verts : ∀ v, v ∈ H_c.verts ↔
    (∃ z : Fin M.F, onChosenSide M.toMap Γ_m outer_ref z ∧
      (onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z) ∧ M.lab z = some v) ∨
    v ∈ V_ctr ∨
    ∃ k : Fin surfCells.length,
      onChosenSide M.toMap Γ_m outer_ref (cellFace k) ∧
      onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
      v ∈ surfCells[k].verts
  hH_edges : ∀ e, e ∈ H_c.edges ↔
    e ∈ E_ctr ∨
    ∃ k : Fin surfCells.length,
      onChosenSide M.toMap Γ_m outer_ref (cellFace k) ∧
      onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
      e ∈ surfCells[k].edges
  hIV_M : ∀ (i : Fin s_hi) (u : ℕ), u < S_c.graph.n →
    (u ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
      (emb.vEmb u ∈ (D i).verts ∧ M.IsNode (emb.vEmb u)) ∨
      emb.vEmb u ∈ V_ctr ∨
      (∃ k : Fin surfCells.length,
        onChosenSide M.toMap Γ_m outer_ref (cellFace k) ∧
        onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
        M.SameFaceSide (Γ_sub i) (cellFace k) f_open ∧
        emb.vEmb u ∈ surfCells[k].verts) ∨
      (∃ z : Fin M.F,
        onChosenSide M.toMap Γ_m outer_ref z ∧
        onChosenSide M.toMap Γ_top f_open z ∧
        M.lab z = some (emb.vEmb u) ∧
        M.SameFaceSide (Γ_sub i) z f_open))
  hIE_M : ∀ (i : Fin s_hi) (e : ℕ), e < S_c.graph.m →
    (e ∈ (T_c.innerSubgraph arcChoice_c (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
      emb.eEmb e ∈ E_ctr ∨
      ∃ k : Fin surfCells.length,
        onChosenSide M.toMap Γ_m outer_ref (cellFace k) ∧
        onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
        M.SameFaceSide (Γ_sub i) (cellFace k) f_open ∧
        emb.eEmb e ∈ surfCells[k].edges)

end

private def cellRefWithFace {M : NodeMap} {c : Cell} (f : ℕ) (ref : CellRefinement M c) :
    CellRefinement M ⟨c.ports, c.verts, c.edges, f⟩ where
  faceA := ref.faceA
  faceB := ref.faceB
  chord := ref.chord
  faceB_eq_of_ne_two := ref.faceB_eq_of_ne_two
  faceA_ne_faceB_of_two := ref.faceA_ne_faceB_of_two
  port_in_faceA := ref.port_in_faceA
  port_in_faceB := ref.port_in_faceB
  chord_lab := ref.chord_lab
  chord_t0 := ref.chord_t0
  chord_sameFace_faceA := ref.chord_sameFace_faceA
  chord_t2_faceB_of_two := ref.chord_t2_faceB_of_two
  chord_sameEdge_iff := ref.chord_sameEdge_iff
  tri_boundary := ref.tri_boundary
  tri_t2_ne := ref.tri_t2_ne

/-- Bundled filtered surface cells and lifted `CellRefinement`s on `M_m = M.splitSide ... Γ_m outer_ref`,
kept opaque to `cutInnerMergeDisk` so `isDefEq` does not unfold `List.pmap` or `CellRefinement.splitSide`. -/
private structure InnerMergeCells (G : Graph) {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (outer_ref : Fin M.F) (surfCells : List Cell) (cellFace : Fin surfCells.length → Fin M.F)
    (isRef : Fin surfCells.length → Bool)
    (refs : ∀ k : Fin surfCells.length, isRef k = true → CellRefinement M surfCells[k])
    (Γ_m : List (Fin M.F)) (hΓm_cyc : M.IsCycle Γ_m) where
  surfCells_m : List Cell
  origM : Fin surfCells_m.length → Fin surfCells.length
  cellFace_m : Fin surfCells_m.length → Fin (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).F
  isRef_m : Fin surfCells_m.length → Bool
  refs_m : ∀ j : Fin surfCells_m.length, isRef_m j = true →
    CellRefinement (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref) surfCells_m[j]
  ports_m : List ℕ
  horigM_in : ∀ j : Fin surfCells_m.length, onChosenSide M.toMap Γ_m outer_ref (cellFace (origM j))
  horigM_inj : Function.Injective origM
  horigM_surj : ∀ k : Fin surfCells.length, onChosenSide M.toMap Γ_m outer_ref (cellFace k) →
    ∃ j : Fin surfCells_m.length, origM j = k
  hget_m : ∀ j : Fin surfCells_m.length,
    surfCells_m[j] = ⟨surfCells[origM j].ports, surfCells[origM j].verts, surfCells[origM j].edges,
      (M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (cellFace (origM j)) (Or.inl (horigM_in j))).1⟩
  hcellFace_m : ∀ j : Fin surfCells_m.length,
    cellFace_m j = M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (cellFace (origM j)) (Or.inl (horigM_in j))
  hisRefM_iff : ∀ j : Fin surfCells_m.length, isRef_m j = true ↔
    ∃ hr : isRef (origM j) = true, onChosenSide M.toMap Γ_m outer_ref (refs (origM j) hr).faceB
  hrefM_faceA : ∀ (j : Fin surfCells_m.length) (hj : isRef_m j = true), (refs_m j hj).faceA = cellFace_m j
  hord_m : ∀ c ∈ surfCells_m, c.ports.length ≤ 3
  hnd_m : ∀ c ∈ surfCells_m, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < G.n)
  hbdry_m : ∀ j : Fin surfCells_m.length, isRef_m j = false →
    surfCells_m[j].ports.length = 2 ∧
    (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).AppearsAround (cellFace_m j) surfCells_m[j].ports
  hfaces_disj_m : ∀ j₁ j₂ : Fin surfCells_m.length, j₁ ≠ j₂ →
    ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameFace (cellFace_m j₁) (cellFace_m j₂) ∧
    (∀ h₁ : isRef_m j₁ = true, ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameFace (refs_m j₁ h₁).faceB (cellFace_m j₂)) ∧
    (∀ h₂ : isRef_m j₂ = true, ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameFace (cellFace_m j₁) (refs_m j₂ h₂).faceB) ∧
    (∀ (h₁ : isRef_m j₁ = true) (h₂ : isRef_m j₂ = true),
      ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameFace (refs_m j₁ h₁).faceB (refs_m j₂ h₂).faceB)
  hne_open_m : ∀ j : Fin surfCells_m.length,
    ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameFace (cellFace_m j)
      (M.toMap.splitBdryFlag hM.1 hχ Γ_m hΓm_cyc outer_ref) ∧
    (∀ hj : isRef_m j = true,
      ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameFace (refs_m j hj).faceB
        (M.toMap.splitBdryFlag hM.1 hχ Γ_m hΓm_cyc outer_ref))
  hchords_disj_m : ∀ (j₁ j₂ : Fin surfCells_m.length) (h₁ : isRef_m j₁ = true) (h₂ : isRef_m j₂ = true),
    j₁ ≠ j₂ →
    ∀ a ∈ surfCells_m[j₁].ports, ∀ b ∈ surfCells_m[j₁].ports, a ≠ b →
    ∀ a' ∈ surfCells_m[j₂].ports, ∀ b' ∈ surfCells_m[j₂].ports, a' ≠ b' →
      ¬ (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).SameEdge ((refs_m j₁ h₁).chord a b) ((refs_m j₂ h₂).chord a' b')
  hchord_eq_m : ∀ (j : Fin surfCells_m.length) (hj : isRef_m j = true) (hr : isRef (origM j) = true),
    ∀ a ∈ surfCells[origM j].ports, ∀ b ∈ surfCells[origM j].ports, a ≠ b →
      ∃ hch_in : onChosenSide M.toMap Γ_m outer_ref ((refs (origM j) hr).chord a b),
        (refs_m j hj).chord a b =
          M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref ((refs (origM j) hr).chord a b) (Or.inl hch_in)
  hedges_m : ∀ c ∈ surfCells_m, ∀ e ∈ c.edges,
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts
  hedisj_m : ∀ j₁ j₂ : Fin surfCells_m.length, j₁ ≠ j₂ → ∀ e, e ∈ surfCells_m[j₁].edges → e ∉ surfCells_m[j₂].edges
  hnp_m : ∀ c ∈ surfCells_m, ∀ v ∈ c.verts,
    (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).IsNode v → v ∈ c.ports
  hsh_m : ∀ j₁ j₂ : Fin surfCells_m.length, j₁ ≠ j₂ →
    ∀ v ∈ surfCells_m[j₁].verts, v ∈ surfCells_m[j₂].verts →
      (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).IsNode v
  hpm_nd : ports_m.Nodup
  hpm_app : (M.splitSide hM hχ Γ_m hΓm_cyc outer_ref).AppearsAround
    (M.toMap.splitBdryFlag hM.1 hχ Γ_m hΓm_cyc outer_ref) ports_m
  hpm_mem : ∀ v, v ∈ ports_m ↔ ∃ c ∈ Γ_m, M.lab c = some v

private theorem buildInnerMergeCells {G : Graph} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (outer_ref : Fin M.F)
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
    (Γ_m : List (Fin M.F))
    (hΓm_cyc : M.IsCycle Γ_m)
    (hΓm_lab : ∀ c ∈ Γ_m, ∃ v, M.lab c = some v) :
    Nonempty (InnerMergeCells G hM hχ outer_ref surfCells cellFace isRef refs Γ_m hΓm_cyc) := by
  classical
  let M_m := M.splitSide hM hχ Γ_m hΓm_cyc outer_ref
  let f_m : Fin M_m.F := M.toMap.splitBdryFlag hM.1 hχ Γ_m hΓm_cyc outer_ref
  let keepM : List (Fin surfCells.length) :=
    (List.finRange surfCells.length).filter (fun k => decide (onChosenSide M.toMap Γ_m outer_ref (cellFace k)))
  have hkeepM_nd : keepM.Nodup := (List.nodup_finRange _).filter _
  have hkeepM_mem : ∀ k : Fin surfCells.length,
      k ∈ keepM ↔ onChosenSide M.toMap Γ_m outer_ref (cellFace k) := by
    intro k; simp [keepM]
  let surfCells_m : List Cell :=
    keepM.pmap (fun k hk =>
      let fk := M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (cellFace k) (Or.inl ((hkeepM_mem k).mp hk))
      ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges, fk.1⟩) (fun _ h => h)
  have hlen_m : surfCells_m.length = keepM.length := List.length_pmap
  let origM (j : Fin surfCells_m.length) : Fin surfCells.length := keepM[j.1]'(hlen_m ▸ j.2)
  have horigM_in : ∀ j : Fin surfCells_m.length, onChosenSide M.toMap Γ_m outer_ref (cellFace (origM j)) :=
    fun j => (hkeepM_mem _).mp (List.getElem_mem (hlen_m ▸ j.2))
  have horigM_inj : Function.Injective origM := fun j₁ j₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hkeepM_nd).mp heq)
  have horigM_surj : ∀ k : Fin surfCells.length, onChosenSide M.toMap Γ_m outer_ref (cellFace k) →
      ∃ j : Fin surfCells_m.length, origM j = k := by
    intro k hkin
    obtain ⟨j, hj, hkeq⟩ := List.mem_iff_getElem.mp ((hkeepM_mem k).mpr hkin)
    exact ⟨⟨j, hlen_m.symm ▸ hj⟩, hkeq⟩
  have hget_m : ∀ j : Fin surfCells_m.length,
      surfCells_m[j] = ⟨surfCells[origM j].ports, surfCells[origM j].verts, surfCells[origM j].edges,
        (M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (cellFace (origM j)) (Or.inl (horigM_in j))).1⟩ :=
    fun j => List.getElem_pmap ..
  let cellFace_m : Fin surfCells_m.length → Fin M_m.F := fun j =>
    M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (cellFace (origM j)) (Or.inl (horigM_in j))
  let isRef_m : Fin surfCells_m.length → Bool := fun j =>
    if h : isRef (origM j) = true then decide (onChosenSide M.toMap Γ_m outer_ref (refs (origM j) h).faceB)
    else false
  have hisRefM_iff : ∀ j : Fin surfCells_m.length, isRef_m j = true ↔
      ∃ hr : isRef (origM j) = true, onChosenSide M.toMap Γ_m outer_ref (refs (origM j) hr).faceB := by
    intro j; dsimp only [isRef_m]
    by_cases hr : isRef (origM j) = true
    · rw [dite_eq_left hr, decide_eq_true_eq]; exact ⟨fun h => ⟨hr, h⟩, fun ⟨_, h⟩ => h⟩
    · rw [dite_eq_right hr]; exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => (hr h).elim⟩
  let refs_m : ∀ j : Fin surfCells_m.length, isRef_m j = true → CellRefinement M_m surfCells_m[j] := fun j hj =>
    let hr := ((hisRefM_iff j).mp hj).1
    let hB := ((hisRefM_iff j).mp hj).2
    let hA : onChosenSide M.toMap Γ_m outer_ref (refs (origM j) hr).faceA :=
      (hcell_faceA (origM j) hr).symm ▸ horigM_in j
    (cellRefWithFace _ ((refs (origM j) hr).splitSide hM hχ hΓm_cyc hA hB)).cast (hget_m j).symm
  have hrefM_faceA : ∀ j hj, (refs_m j hj).faceA = cellFace_m j := by
    intro j hj; dsimp only [refs_m, cellFace_m]
    rw [CellRefinement.cast_faceA]; dsimp only [cellRefWithFace]
    rw [CellRefinement.splitSide_faceA]
    exact Map.splitOut_injective hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hcell_faceA _ _)
  have hrefM_faceB : ∀ j hj, (refs_m j hj).faceB =
      M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref
        (refs (origM j) ((hisRefM_iff j).mp hj).1).faceB (Or.inl ((hisRefM_iff j).mp hj).2) := by
    intro j hj; dsimp only [refs_m]
    rw [CellRefinement.cast_faceB]; dsimp only [cellRefWithFace]
    rw [CellRefinement.splitSide_faceB]
  let ports_m : List ℕ := Γ_m.map fun c => (M.lab c).getD 0
  obtain ⟨hpm_len, hpm_nd, _, hpm_get, hpm_mem⟩ := cycle_nodeList_props hM hΓm_cyc hΓm_lab
  have hpm_app : M_m.AppearsAround f_m ports_m :=
    NodeMap.splitSide_appearsAround_bdry hM hχ hΓm_cyc ports_m hpm_len hpm_get
  refine ⟨⟨surfCells_m, origM, cellFace_m, isRef_m, refs_m, ports_m,
    horigM_in, horigM_inj, horigM_surj, hget_m, fun _ => rfl, hisRefM_iff, hrefM_faceA,
    fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgj := hget_m ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgj
      have hp : (surfCells_m[j]'hj).ports = surfCells[origM ⟨j, hj⟩].ports := by rw [hgj]; rfl
      rw [hp]; exact hcell_ord _ (List.getElem_mem (origM ⟨j, hj⟩).2),
    fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgj := hget_m ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgj
      have hnd := hcell_nd _ (List.getElem_mem (origM ⟨j, hj⟩).2)
      rw [hgj]; exact hnd,
    fun j hj => by
      rw [hget_m j]; dsimp only [isRef_m] at hj
      by_cases hr : isRef (origM j) = true
      · rw [dite_eq_left hr] at hj
        have hnotB := decide_eq_false_iff_not.mp hj
        have hA_in : onChosenSide M.toMap Γ_m outer_ref (refs (origM j) hr).faceA :=
          (hcell_faceA (origM j) hr).symm ▸ horigM_in j
        have h2 : surfCells[origM j].ports.length = 2 := by
          by_contra hne2; exact hnotB ((refs (origM j) hr).faceB_eq_of_ne_two hne2 ▸ hA_in)
        have happ := NodeMap.splitSide_cell_appearsAround hM hχ hΓm_cyc (refs (origM j) hr)
          (hcell_ord _ (List.getElem_mem (origM j).2)) (hcell_nd _ (List.getElem_mem (origM j).2)).1 hA_in
        have hfeq : M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (refs (origM j) hr).faceA (Or.inl hA_in) =
            cellFace_m j :=
          Map.splitOut_injective hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hcell_faceA _ _)
        exact ⟨h2, hfeq ▸ happ⟩
      · have hb := hcell_bdry (origM j) (Bool.eq_false_iff.mpr hr)
        exact ⟨hb.1, NodeMap.splitSide_appearsAround_inSide hM hχ hΓm_cyc (horigM_in j) hb.2⟩,
    fun j₁ j₂ hne => by
      have hkne : origM j₁ ≠ origM j₂ := fun h => hne (horigM_inj h)
      have hd := hcell_faces_disj _ _ hkne
      refine ⟨fun h => ?_, fun h₁ h => ?_, fun h₂ h => ?_, fun h₁ h₂ h => ?_⟩
      · have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn]; exact horigM_in j₁)).mp h
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.1 hM_sf
      · rw [hrefM_faceB j₁ h₁] at h
        have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn]; exact ((hisRefM_iff j₁).mp h₁).2)).mp h
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.2.1 _ hM_sf
      · rw [hrefM_faceB j₂ h₂] at h
        have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn]; exact horigM_in j₁)).mp h
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.2.2.1 _ hM_sf
      · rw [hrefM_faceB j₁ h₁, hrefM_faceB j₂ h₂] at h
        have hM_sf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn]; exact ((hisRefM_iff j₁).mp h₁).2)).mp h
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hM_sf; exact hd.2.2.2 _ _ hM_sf,
    fun j => ⟨fun h => by
        have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓm_cyc _).mp h.symm
        rw [Map.splitOut_splitIn] at hnot; exact hnot (horigM_in j),
      fun hj h => by
        rw [hrefM_faceB j hj] at h
        have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓm_cyc _).mp h.symm
        rw [Map.splitOut_splitIn] at hnot; exact hnot ((hisRefM_iff j).mp hj).2⟩,
    fun j₁ j₂ h₁ h₂ hne a ha b hb hab a' ha' b' hb' hab' hse => by
      have hkne : origM j₁ ≠ origM j₂ := fun h => hne (horigM_inj h)
      have ha1 : a ∈ surfCells[origM j₁].ports := by rwa [hget_m j₁] at ha
      have hb1 : b ∈ surfCells[origM j₁].ports := by rwa [hget_m j₁] at hb
      have ha2 : a' ∈ surfCells[origM j₂].ports := by rwa [hget_m j₂] at ha'
      have hb2 : b' ∈ surfCells[origM j₂].ports := by rwa [hget_m j₂] at hb'
      dsimp only [refs_m] at hse
      rw [CellRefinement.cast_chord, CellRefinement.cast_chord] at hse
      dsimp only [cellRefWithFace] at hse
      rw [CellRefinement.splitSide_chord hM hχ hΓm_cyc _ _ _ ha1 hb1 hab,
          CellRefinement.splitSide_chord hM hχ hΓm_cyc _ _ _ ha2 hb2 hab'] at hse
      have hseM := (Map.splitSide_sameEdge_iff hM.1 hχ hΓm_cyc _ _).mp hse
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hseM
      exact hcell_chords_disj _ _ _ _ hkne a ha1 b hb1 hab a' ha2 b' hb2 hab' hseM,
    fun j hj hr a ha b hb hab => by
      dsimp only [refs_m]; rw [CellRefinement.cast_chord]; dsimp only [cellRefWithFace]
      have hA : onChosenSide M.toMap Γ_m outer_ref (refs (origM j) hr).faceA :=
        (hcell_faceA (origM j) hr).symm ▸ horigM_in j
      have hB : onChosenSide M.toMap Γ_m outer_ref (refs (origM j) hr).faceB :=
        ((hisRefM_iff j).mp hj).2
      exact ⟨(Map.onChosenSide_of_sameFace ((refs (origM j) hr).chord_sameFace_faceA a ha b hb hab)).mpr hA,
        CellRefinement.splitSide_chord hM hχ hΓm_cyc (refs (origM j) hr) hA hB ha hb hab⟩,
    fun c hc e he => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgj := hget_m ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgj
      rw [hgj] at he ⊢; exact hcell_edges _ (List.getElem_mem (origM ⟨j, hj⟩).2) e he,
    fun j₁ j₂ hne e he1 he2 => by
      rw [hget_m j₁] at he1; rw [hget_m j₂] at he2
      exact hcell_edisj _ _ (fun h => hne (horigM_inj h)) e he1 he2,
    fun c hc v hv ⟨z, hlz⟩ => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgj := hget_m ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgj
      rw [hgj] at hv ⊢; exact hcell_np _ (List.getElem_mem (origM ⟨j, hj⟩).2) v hv ⟨_, hlz⟩,
    fun j₁ j₂ hne v hv1 hv2 => by
      rw [hget_m j₁] at hv1; rw [hget_m j₂] at hv2
      have hkne : origM j₁ ≠ origM j₂ := fun h => hne (horigM_inj h)
      have hnM := hcell_sh _ _ hkne v hv1 hv2
      have hvp := hcell_np _ (List.getElem_mem (origM j₁).2) v hv1 hnM
      by_cases hr : isRef (origM j₁) = true
      · obtain ⟨w, hwf, hlw⟩ := (refs (origM j₁) hr).port_in_faceA v hvp
        have hwin : onChosenSide M.toMap Γ_m outer_ref w :=
          (Map.onChosenSide_of_sameFace hwf).mpr ((hcell_faceA _ hr).symm ▸ horigM_in j₁)
        exact (NodeMap.splitSide_isNode_iff hM hχ hΓm_cyc v).mpr ⟨w, Or.inl hwin, hlw⟩
      · have happ := (hcell_bdry (origM j₁) (Bool.eq_false_iff.mpr hr)).2
        obtain ⟨r, hfr, pos, _, _, hlab⟩ := happ
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvp
        exact (NodeMap.splitSide_isNode_iff hM hχ hΓm_cyc _).mpr ⟨M.faceStep^[pos ⟨idx, hidx⟩] r,
          Or.inl ((Map.onChosenSide_of_sameFace (hfr.trans (M.toMap.sameFace_faceStep_iterate r _))).mp (horigM_in j₁)),
          hlab ⟨idx, hidx⟩⟩,
    hpm_nd, hpm_app, hpm_mem⟩⟩

public section

/-- Inner-merge cut (used in Lemma 10.8 to merge the surviving disk inside `D_{2x}` into a single
center cell): cuts `M` along `Γ_m` keeping the `outer_ref` side, installs `(ports_m, V_ctr, E_ctr)`
on the new opening face `f_m`, lifts `Γ_top` and the upper cycles `(D i, Γ_sub i)` into `M_m`, and
delegates to `extractSphereChildCylinder`. -/
theorem cutInnerMergeDisk {G : Graph} {M : NodeMap}
    (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (f_open outer_ref : Fin M.F)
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
    (Γ_m : List (Fin M.F))
    (hΓm_cyc : M.IsCycle Γ_m)
    (hΓm_lab : ∀ c ∈ Γ_m, ∃ v, M.lab c = some v)
    (V_ctr E_ctr : List ℕ)
    (hctr_ports_sub : ∀ c ∈ Γ_m, ∀ v, M.lab c = some v → v ∈ V_ctr)
    (hctr_V_lt : ∀ v ∈ V_ctr, v < G.n)
    (hctr_edges : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (hctr_edisj : ∀ e ∈ E_ctr, ∀ k : Fin surfCells.length,
      onChosenSide M.toMap Γ_m outer_ref (cellFace k) → e ∉ surfCells[k].edges)
    (hctr_np : ∀ v ∈ V_ctr,
      (∃ z : Fin M.F, (onChosenSide M.toMap Γ_m outer_ref z ∨ M.OnCycle Γ_m z) ∧ M.lab z = some v) →
      ∃ c ∈ Γ_m, M.lab c = some v)
    (hctr_meet_surf : ∀ k : Fin surfCells.length,
      onChosenSide M.toMap Γ_m outer_ref (cellFace k) →
      ∀ v ∈ V_ctr, v ∈ surfCells[k].verts → ∃ c ∈ Γ_m, M.lab c = some v)
    (Γ_top : List (Fin M.F))
    (hΓtop_cyc : M.IsCycle Γ_top)
    (hΓtop_lab : ∀ c ∈ Γ_top, ∃ v, M.lab c = some v)
    (hΓtop_in_m : ∀ c ∈ Γ_top,
      onChosenSide M.toMap Γ_m outer_ref c ∧ onChosenSide M.toMap Γ_m outer_ref (M.t2 c))
    (hΓm_in_top : ∀ c ∈ Γ_m,
      onChosenSide M.toMap Γ_top f_open c ∧ onChosenSide M.toMap Γ_top f_open (M.t2 c))
    (revBdry : Bool)
    {s_hi : ℕ} (D : Fin s_hi → Cycle) (Γ_sub : Fin s_hi → List (Fin M.F))
    (hD_cyc : ∀ i : Fin s_hi, (D i).IsCycleIn G)
    (hD_cov : ∀ i : Fin s_hi, ∀ e ∈ (D i).edges,
      ∃ k : Fin surfCells.length,
        onChosenSide M.toMap Γ_m outer_ref (cellFace k) ∧
        onChosenSide M.toMap Γ_top f_open (cellFace k) ∧
        e ∈ surfCells[k].edges)
    (hD_two_cells : ∀ i : Fin s_hi, ∃ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ ∧
      onChosenSide M.toMap Γ_m outer_ref (cellFace k₁) ∧
      onChosenSide M.toMap Γ_top f_open (cellFace k₁) ∧
      onChosenSide M.toMap Γ_m outer_ref (cellFace k₂) ∧
      onChosenSide M.toMap Γ_top f_open (cellFace k₂) ∧
      (∃ e ∈ (D i).edges, e ∈ surfCells[k₁].edges) ∧
      (∃ e ∈ (D i).edges, e ∈ surfCells[k₂].edges))
    (hD_disj : ∀ i j : Fin s_hi, i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts})
    (hD_miss_top : ∀ i : Fin s_hi, ∀ v ∈ (D i).verts, ∀ c ∈ Γ_top, M.lab c ≠ some v)
    (hD_miss_m : ∀ i : Fin s_hi, ∀ v ∈ (D i).verts, ∀ c ∈ Γ_m, M.lab c ≠ some v)
    (hD_no_bdry_cell : ∀ i : Fin s_hi, ∀ k : Fin surfCells.length, isRef k = false →
      ∀ e ∈ (D i).edges, e ∉ surfCells[k].edges)
    (hΓ_cyc : ∀ i : Fin s_hi, M.IsCycle (Γ_sub i))
    (hΓ_lab : ∀ i : Fin s_hi, ∀ c ∈ Γ_sub i, ∃ v, M.lab c = some v)
    (hΓ_in_m : ∀ i : Fin s_hi, ∀ c ∈ Γ_sub i,
      onChosenSide M.toMap Γ_m outer_ref c ∧ onChosenSide M.toMap Γ_m outer_ref (M.t2 c))
    (hΓ_in_top : ∀ i : Fin s_hi, ∀ c ∈ Γ_sub i,
      onChosenSide M.toMap Γ_top f_open c ∧ onChosenSide M.toMap Γ_top f_open (M.t2 c))
    (hΓ_nodes : ∀ i : Fin s_hi, ∀ v, (∃ c ∈ Γ_sub i, M.lab c = some v) ↔ v ∈ (D i).verts ∧ M.IsNode v)
    (hΓm_in_sub : ∀ i : Fin s_hi, ∀ c ∈ Γ_m,
      M.SameFaceSide (Γ_sub i) c f_open ∧ M.SameFaceSide (Γ_sub i) (M.t2 c) f_open)
    (hΓ_sep : ∀ i : Fin s_hi, ∀ c ∈ Γ_top,
      ¬ M.SameFaceSide (Γ_sub i) f_open c ∧ ¬ M.SameFaceSide (Γ_sub i) f_open (M.t2 c))
    (hΓ_nested : ∀ i j : Fin s_hi, i < j → ∀ c ∈ Γ_sub i, M.SameFaceSide (Γ_sub j) c f_open)
    (hΓ_match : ∀ i : Fin s_hi, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M.IsNode (D i).verts[a] → M.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1))) →
      ∀ (k : Fin surfCells.length) (hk : isRef k = true),
        (D i).edges[a.1]'((hD_cyc i).2.1.symm ▸ a.2) ∈ surfCells[k].edges →
        M.OnCycle (Γ_sub i) ((refs k hk).chord (D i).verts[a] (D i).verts[b])) :
    Nonempty (InnerMergeOutput G M f_open outer_ref surfCells cellFace Γ_m Γ_top V_ctr E_ctr revBdry D Γ_sub) := by
  classical
  obtain ⟨mc⟩ := buildInnerMergeCells hM hχ outer_ref surfCells cellFace isRef refs hcell_faceA
    hcell_ord hcell_nd hcell_bdry hcell_faces_disj hcell_chords_disj hcell_edges hcell_edisj
    hcell_np hcell_sh Γ_m hΓm_cyc hΓm_lab
  let M_m := M.splitSide hM hχ Γ_m hΓm_cyc outer_ref
  have hMm_val : M_m.IsValid := NodeMap.splitSide_isValid (side := outer_ref) hM hχ hΓm_cyc
  have hMm_chi : M_m.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two hM hχ hΓm_cyc
  let f_m : Fin M_m.F := M.toMap.splitBdryFlag hM.1 hχ Γ_m hΓm_cyc outer_ref
  obtain ⟨cm0, hcm0_or, hcm0_in, hmbout⟩ := Map.splitSide_bdry_mirror_flag hM.1 hχ hΓm_cyc outer_ref
  have hcm0_in_top : onChosenSide M.toMap Γ_top f_open cm0 := by
    have h0 := hΓm_in_top (Γ_m[0]'hΓm_cyc.1) (List.getElem_mem hΓm_cyc.1)
    rcases hcm0_or with rfl | rfl; exact h0.1; exact h0.2
  have hcm0_in_sub : ∀ i : Fin s_hi, M.SameFaceSide (Γ_sub i) cm0 f_open := fun i => by
    have h0 := hΓm_in_sub i (Γ_m[0]'hΓm_cyc.1) (List.getElem_mem hΓm_cyc.1)
    rcases hcm0_or with rfl | rfl; exact h0.1; exact h0.2
  have hbdry_lab_in_Vctr : ∀ (z : Fin M_m.F), M_m.SameFace z f_m →
      ∀ v, M_m.lab z = some v → v ∈ V_ctr := by
    intro z hsf v hlz
    have hnot_in : ¬ onChosenSide M.toMap Γ_m outer_ref (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref z) :=
      (Map.splitSide_bdryFace_iff hM.1 hχ hΓm_cyc z).mp hsf.symm
    have hon : M.OnCycle Γ_m (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref z) :=
      (Map.splitOut_mem hM.1 hχ hΓm_cyc z).resolve_left hnot_in
    obtain ⟨c, hcΓ, hse⟩ := hon
    have hlab_on : ∀ u : Fin M.F, M.SameVertex c u ∨ M.SameVertex (M.t0 c) u →
        M.lab u = some v → ∃ w ∈ Γ_m, M.lab w = some v := by
      intro u hu hlu
      rcases hu with h1 | h2
      · exact ⟨c, hcΓ, (hM.lab_eq_of_sameVertex h1).trans hlu⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcΓ
        have hnext := hΓm_cyc.2.2.2 ⟨idx, hidx⟩
        exact ⟨Γ_m[(idx + 1) % Γ_m.length]'(Nat.mod_lt _ hΓm_cyc.1), List.getElem_mem _,
          (hM.lab_eq_of_sameVertex (hnext.symm.trans h2)).trans hlu⟩
    have hex : ∃ w ∈ Γ_m, M.lab w = some v := by
      rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
      · exact hlab_on c (Or.inl (M.toMap.sameVertex_refl _)) (h ▸ hlz)
      · exact hlab_on (M.t0 c) (Or.inr (M.toMap.sameVertex_refl _)) (h ▸ hlz)
      · exact hlab_on (M.t2 c) (Or.inl (M.toMap.sameVertex_t2 _)) (h ▸ hlz)
      · exact hlab_on (M.t0 (M.t2 c)) (Or.inr (by rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 _)) (h ▸ hlz)
    obtain ⟨w, hwΓ, hlw⟩ := hex
    exact hctr_ports_sub w hwΓ v hlw
  let Γ_top_m : List (Fin M_m.F) :=
    Γ_top.pmap (fun c hc =>
      M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref c (Or.inl (hΓtop_in_m c hc).1)) (fun _ h => h)
  have hΓtop_m_props := NodeMap.splitSide_liftCycle_props hM hχ hΓm_cyc hΓtop_cyc hΓtop_in_m
  let Γ_sub_m : Fin s_hi → List (Fin M_m.F) := fun i =>
    (Γ_sub i).pmap (fun c hc =>
      M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref c (Or.inl (hΓ_in_m i c hc).1)) (fun _ h => h)
  have hΓsub_m_props := fun i => NodeMap.splitSide_liftCycle_props hM hχ hΓm_cyc (hΓ_cyc i) (hΓ_in_m i)
  have htop_side_iff : ∀ (z : Fin M.F) (hz : onChosenSide M.toMap Γ_m outer_ref z),
      onChosenSide M_m.toMap Γ_top_m f_m (M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref z (Or.inl hz)) ↔
      onChosenSide M.toMap Γ_top f_open z := by
    intro z hz
    have hfm_cm0 := hΓtop_m_props.2.2.2.2 cm0 hcm0_in hmbout
    constructor
    · intro h
      have hz_cm0 := (hΓtop_m_props.2.2.2.1 z cm0 hz hcm0_in).mp
        (Relation.EqvGen.trans _ _ _ h hfm_cm0)
      exact Relation.EqvGen.trans _ _ _ hz_cm0 hcm0_in_top
    · intro h
      have hz_cm0 : M.SameFaceSide Γ_top z cm0 := Relation.EqvGen.trans _ _ _ h hcm0_in_top.symm
      exact Relation.EqvGen.trans _ _ _ ((hΓtop_m_props.2.2.2.1 z cm0 hz hcm0_in).mpr hz_cm0) hfm_cm0.symm
  have hsub_side_iff : ∀ (i : Fin s_hi) (z : Fin M.F) (hz : onChosenSide M.toMap Γ_m outer_ref z),
      M_m.SameFaceSide (Γ_sub_m i) (M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref z (Or.inl hz)) f_m ↔
      M.SameFaceSide (Γ_sub i) z f_open := by
    intro i z hz
    have hfm_cm0 := (hΓsub_m_props i).2.2.2.2 cm0 hcm0_in hmbout
    constructor
    · intro h
      have hz_cm0 := ((hΓsub_m_props i).2.2.2.1 z cm0 hz hcm0_in).mp
        (Relation.EqvGen.trans _ _ _ h hfm_cm0)
      exact Relation.EqvGen.trans _ _ _ hz_cm0 (hcm0_in_sub i)
    · intro h
      have hz_cm0 : M.SameFaceSide (Γ_sub i) z cm0 := Relation.EqvGen.trans _ _ _ h (hcm0_in_sub i).symm
      exact Relation.EqvGen.trans _ _ _ (((hΓsub_m_props i).2.2.2.1 z cm0 hz hcm0_in).mpr hz_cm0) hfm_cm0.symm
  have hMm_node_iff : ∀ i : Fin s_hi, ∀ v ∈ (D i).verts, M_m.IsNode v ↔ M.IsNode v := by
    intro i v hv; constructor
    · rintro ⟨z, hlz⟩; exact ⟨_, hlz⟩
    · intro hn
      obtain ⟨c, hc, hlc⟩ := (hΓ_nodes i v).mpr ⟨hv, hn⟩
      exact (NodeMap.splitSide_isNode_iff hM hχ hΓm_cyc v).mpr ⟨c, Or.inl (hΓ_in_m i c hc).1, hlc⟩
  have hD_no_bdry_m : ∀ i : Fin s_hi, ∀ j : Fin mc.surfCells_m.length, mc.isRef_m j = false →
      ∀ e ∈ (D i).edges, e ∉ mc.surfCells_m[j].edges := by
    intro i j hj e heD hej
    have he_orig : e ∈ surfCells[mc.origM j].edges := by rwa [mc.hget_m j] at hej
    by_cases hr : isRef (mc.origM j) = true
    · have hnotB : ¬ onChosenSide M.toMap Γ_m outer_ref (refs (mc.origM j) hr).faceB := fun hB => by
        have := (mc.hisRefM_iff j).mpr ⟨hr, hB⟩; rw [hj] at this; exact Bool.noConfusion this
      have hA_in : onChosenSide M.toMap Γ_m outer_ref (refs (mc.origM j) hr).faceA :=
        (hcell_faceA (mc.origM j) hr).symm ▸ mc.horigM_in j
      have h2 : surfCells[mc.origM j].ports.length = 2 := by
        by_contra hne2; exact hnotB ((refs (mc.origM j) hr).faceB_eq_of_ne_two hne2 ▸ hA_in)
      have hD_cov_all : ∀ e' ∈ (D i).edges, ∃ k : Fin surfCells.length, e' ∈ surfCells[k].edges :=
        fun e' he' => let ⟨k, _, _, hk⟩ := hD_cov i e' he'; ⟨k, hk⟩
      have hD_two_all : ∃ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ ∧
          (∃ e' ∈ (D i).edges, e' ∈ surfCells[k₁].edges) ∧
          (∃ e' ∈ (D i).edges, e' ∈ surfCells[k₂].edges) := by
        obtain ⟨k₁, k₂, hne, _, _, _, _, h1, h2'⟩ := hD_two_cells i; exact ⟨k₁, k₂, hne, h1, h2'⟩
      obtain ⟨v, hvD, hvp⟩ := cycle_hits_port_of_two_cells hcell_edges hcell_edisj hcell_np hcell_sh
        (hD_cyc i) hD_cov_all hD_two_all ⟨e, heD, he_orig⟩
      obtain ⟨z, hzΓ, hlz⟩ := twoPort_split_ports_on_cycle hM hΓm_cyc
        (hcell_nd _ (List.getElem_mem (mc.origM j).2)).1 h2 (refs (mc.origM j) hr) hA_in hnotB v hvp
      exact hD_miss_m i v hvD z hzΓ hlz
    · exact hD_no_bdry_cell i (mc.origM j) (Bool.eq_false_iff.mpr hr) e heD he_orig
  have hΓm_match : ∀ i : Fin s_hi, ∀ (a b : Fin (D i).verts.length), a ≠ b →
      M_m.IsNode (D i).verts[a] → M_m.IsNode (D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M_m.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1))) →
      ∀ (j : Fin mc.surfCells_m.length) (hj : mc.isRef_m j = true),
        (D i).edges[a.1]'((hD_cyc i).2.1.symm ▸ a.2) ∈ mc.surfCells_m[j].edges →
        M_m.OnCycle (Γ_sub_m i) ((mc.refs_m j hj).chord (D i).verts[a] (D i).verts[b]) := by
    intro i a b hab ha_n hb_n hmid j hj hej
    have ha_M := (hMm_node_iff i _ (List.getElem_mem a.2)).mp ha_n
    have hb_M := (hMm_node_iff i _ (List.getElem_mem b.2)).mp hb_n
    have hmid_M : ∀ d, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (D i).verts.length - a.1) →
        ¬ M.IsNode ((D i).verts[(a.1 + d) % (D i).verts.length]'(Nat.mod_lt _ (hD_cyc i).1)) :=
      fun d hd0 hdlt hn => hmid d hd0 hdlt ((hMm_node_iff i _ (List.getElem_mem _)).mpr hn)
    have hr := ((mc.hisRefM_iff j).mp hj).1
    have he_orig : (D i).edges[a.1]'((hD_cyc i).2.1.symm ▸ a.2) ∈ surfCells[mc.origM j].edges := by
      rwa [mc.hget_m j] at hej
    have honM := hΓ_match i a b hab ha_M hb_M hmid_M (mc.origM j) hr he_orig
    have hports_ab := cycle_consecutive_nodes_ports hcell_edges hcell_np hcell_sh (hD_cyc i)
      (fun e' he' => let ⟨k, _, _, hk⟩ := hD_cov i e' he'; ⟨k, hk⟩) hab ha_M hb_M hmid_M he_orig
    obtain ⟨hch_in, hch_eq⟩ := mc.hchord_eq_m j hj hr _ hports_ab.1 _ hports_ab.2.1 hports_ab.2.2
    rw [hch_eq]
    exact ((hΓsub_m_props i).2.2.1 _).mpr (by rw [Map.splitOut_splitIn]; exact honM)
  obtain ⟨out⟩ := extractSphereChildCylinder hMm_val hMm_chi f_m
    (fun v ⟨z, hlz⟩ => hM_nodes_lt v ⟨_, hlz⟩)
    mc.surfCells_m mc.cellFace_m mc.isRef_m mc.refs_m mc.hrefM_faceA
    mc.hord_m mc.hnd_m mc.hbdry_m mc.hfaces_disj_m mc.hne_open_m mc.hchords_disj_m
    mc.hedges_m mc.hedisj_m mc.hnp_m mc.hsh_m
    mc.ports_m V_ctr E_ctr mc.hpm_nd
    (fun v hv => let ⟨c, hc, hlc⟩ := (mc.hpm_mem v).mp hv; hctr_ports_sub c hc v hlc)
    hctr_V_lt mc.hpm_app hctr_edges
    (fun e he c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgj := mc.hget_m ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgj
      rw [hgj]; exact hctr_edisj e he (mc.origM ⟨j, hj⟩) (mc.horigM_in ⟨j, hj⟩))
    (fun v hv hn => (mc.hpm_mem v).mpr (hctr_np v hv ((NodeMap.splitSide_isNode_iff hM hχ hΓm_cyc v).mp hn)))
    (fun c hc v hv hvc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hgj := mc.hget_m ⟨j, hj⟩; simp only [Fin.getElem_fin] at hgj
      rw [hgj] at hvc
      exact (mc.hpm_mem v).mpr (hctr_meet_surf (mc.origM ⟨j, hj⟩) (mc.horigM_in ⟨j, hj⟩) v hv hvc))
    Γ_top_m hΓtop_m_props.1
    (fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
      obtain ⟨v, hv⟩ := hΓtop_lab c' hc'
      exact ⟨v, by change M.lab (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref _) = some v; rw [Map.splitOut_splitIn]; exact hv⟩)
    revBdry D Γ_sub_m hD_cyc
    (fun i e he => by
      obtain ⟨k, hkm, hkt, hek⟩ := hD_cov i e he
      obtain ⟨j, rfl⟩ := mc.horigM_surj k hkm
      exact ⟨j, by rw [mc.hcellFace_m j]; exact (htop_side_iff _ hkm).mpr hkt, by rw [mc.hget_m j]; exact hek⟩)
    (fun i => by
      obtain ⟨k₁, k₂, hkne, h1m, h1t, h2m, h2t, ⟨e₁, he₁D, he₁k⟩, ⟨e₂, he₂D, he₂k⟩⟩ := hD_two_cells i
      obtain ⟨j₁, rfl⟩ := mc.horigM_surj k₁ h1m
      obtain ⟨j₂, rfl⟩ := mc.horigM_surj k₂ h2m
      exact ⟨j₁, j₂, fun h => hkne (congrArg mc.origM h),
        by rw [mc.hcellFace_m j₁]; exact (htop_side_iff _ h1m).mpr h1t,
        by rw [mc.hcellFace_m j₂]; exact (htop_side_iff _ h2m).mpr h2t,
        ⟨e₁, he₁D, by rw [mc.hget_m j₁]; exact he₁k⟩,
        ⟨e₂, he₂D, by rw [mc.hget_m j₂]; exact he₂k⟩⟩)
    hD_disj
    (fun i v hv c hc hlc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
      change M.lab (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref _) = some v at hlc
      rw [Map.splitOut_splitIn] at hlc
      exact hD_miss_top i v hv c' hc' hlc)
    hD_no_bdry_m
    (fun i => (hΓsub_m_props i).1)
    (fun i c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
      obtain ⟨v, hv⟩ := hΓ_lab i c' hc'
      exact ⟨v, by change M.lab (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref _) = some v; rw [Map.splitOut_splitIn]; exact hv⟩)
    (fun i c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
      have h1 := (htop_side_iff c' (hΓ_in_m i c' hc').1).mpr (hΓ_in_top i c' hc').1
      have ht2_eq : M_m.t2 (M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref c' (Or.inl (hΓ_in_m i c' hc').1)) =
          M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (M.t2 c') (Or.inl (hΓ_in_m i c' hc').2) :=
        Map.splitOut_injective hM.1 hχ hΓm_cyc (by
          change M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref ((M.toMap.splitSide hM.1 hχ Γ_m hΓm_cyc outer_ref).t2 _) = _
          rw [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn])
      exact ⟨h1, ht2_eq ▸ (htop_side_iff (M.t2 c') (hΓ_in_m i c' hc').2).mpr (hΓ_in_top i c' hc').2⟩)
    (fun i v => by
      have hmem : (∃ c ∈ Γ_sub_m i, M_m.lab c = some v) ↔ (∃ c ∈ Γ_sub i, M.lab c = some v) := by
        have h1 : some v ∈ (Γ_sub_m i).map M_m.lab ↔ some v ∈ (Γ_sub i).map M.lab := by
          rw [(hΓsub_m_props i).2.1]
        simpa [List.mem_map] using h1
      rw [hmem, hΓ_nodes i v]
      exact ⟨fun ⟨hv, hn⟩ => ⟨hv, (hMm_node_iff i v hv).mpr hn⟩,
             fun ⟨hv, hn⟩ => ⟨hv, (hMm_node_iff i v hv).mp hn⟩⟩)
    (fun i c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
      have ht2_eq : M_m.t2 (M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref c' (Or.inl (hΓtop_in_m c' hc').1)) =
          M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref (M.t2 c') (Or.inl (hΓtop_in_m c' hc').2) :=
        Map.splitOut_injective hM.1 hχ hΓm_cyc (by
          change M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref ((M.toMap.splitSide hM.1 hχ Γ_m hΓm_cyc outer_ref).t2 _) = _
          rw [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn])
      refine ⟨fun h => (hΓ_sep i c' hc').1 ((hsub_side_iff i c' (hΓtop_in_m c' hc').1).mp h.symm).symm,
              fun h => ?_⟩
      rw [ht2_eq] at h
      exact (hΓ_sep i c' hc').2 ((hsub_side_iff i (M.t2 c') (hΓtop_in_m c' hc').2).mp h.symm).symm)
    (fun i j hij c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_pmap.mp hc
      exact (hsub_side_iff j c' (hΓ_in_m i c' hc').1).mpr (hΓ_nested i j hij c' hc'))
    hΓm_match
  have hΩ_m_eq : (Γ_top_m.map fun c => (M_m.lab c).getD 0) = Γ_top.map fun c => (M.lab c).getD 0 := by
    have hmap := hΓtop_m_props.2.1
    calc (Γ_top_m.map fun c => (M_m.lab c).getD 0)
        = (Γ_top_m.map M_m.lab).map (fun o => o.getD 0) := by rw [List.map_map]; rfl
      _ = (Γ_top.map M.lab).map (fun o => o.getD 0) := by rw [hmap]
      _ = Γ_top.map fun c => (M.lab c).getD 0 := by rw [List.map_map]; rfl
  refine ⟨⟨out.H_c, out.Ω_c, out.S_c, out.emb, out.vInv, out.eInv, out.R_c, out.hR_c, out.hCyl_c,
    out.T_c, out.arcChoice_c, out.C_c, out.hN_c, out.hS_c, out.hH_sub,
    by rw [out.hΩ_eq, hΩ_m_eq],
    out.hv_left, out.hv_right, out.he_left, out.he_right, out.hCc_eq, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    rw [out.hH_verts v]
    constructor
    · rintro (⟨z, hz_cond, hlz⟩ | hvc | ⟨j, hjt, hvj⟩)
      · by_cases hbd : M_m.SameFace z f_m
        · exact Or.inr (Or.inl (hbdry_lab_in_Vctr z hbd v hlz))
        · have hz_in : onChosenSide M.toMap Γ_m outer_ref (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref z) := by
            by_contra hnot; exact hbd ((Map.splitSide_bdryFace_iff hM.1 hχ hΓm_cyc z).mpr hnot).symm
          have hzeq : z = M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref
              (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref z) (Or.inl hz_in) :=
            Map.splitOut_injective hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn])
          rcases hz_cond with hs | hon
          · rw [hzeq] at hs
            exact Or.inl ⟨_, hz_in, Or.inl ((htop_side_iff _ hz_in).mp hs), hlz⟩
          · exact Or.inl ⟨_, hz_in, Or.inr (hΓtop_m_props.2.2.1 z |>.mp hon), hlz⟩
      · exact Or.inr (Or.inl hvc)
      · rw [mc.hcellFace_m j] at hjt
        refine Or.inr (Or.inr ⟨mc.origM j, mc.horigM_in j, (htop_side_iff _ (mc.horigM_in j)).mp hjt, ?_⟩)
        rwa [mc.hget_m j] at hvj
    · rintro (⟨z, hzm, hzt, hlz⟩ | hvc | ⟨k, hkm, hkt, hvk⟩)
      · refine Or.inl ⟨M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref z (Or.inl hzm), ?_, ?_⟩
        · rcases hzt with h1 | h2
          · exact Or.inl ((htop_side_iff z hzm).mpr h1)
          · exact Or.inr ((hΓtop_m_props.2.2.1 _).mpr (by rw [Map.splitOut_splitIn]; exact h2))
        · change M.lab (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref _) = some v
          rw [Map.splitOut_splitIn]; exact hlz
      · exact Or.inr (Or.inl hvc)
      · obtain ⟨j, rfl⟩ := mc.horigM_surj k hkm
        exact Or.inr (Or.inr ⟨j, by rw [mc.hcellFace_m j]; exact (htop_side_iff _ hkm).mpr hkt, by rw [mc.hget_m j]; exact hvk⟩)
  · intro e
    rw [out.hH_edges e]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, hjt, hej⟩
      rw [mc.hcellFace_m j] at hjt
      refine ⟨mc.origM j, mc.horigM_in j, (htop_side_iff _ (mc.horigM_in j)).mp hjt, ?_⟩
      rwa [mc.hget_m j] at hej
    · rintro ⟨k, hkm, hkt, hek⟩
      obtain ⟨j, rfl⟩ := mc.horigM_surj k hkm
      exact ⟨j, by rw [mc.hcellFace_m j]; exact (htop_side_iff _ hkm).mpr hkt, by rw [mc.hget_m j]; exact hek⟩
  · intro i u hu
    rw [out.hIV_M i u hu]
    constructor
    · rintro (⟨hv, hn⟩ | hvc | ⟨j, hjt, hsfs, hvj⟩ | ⟨z, hzt, hlz, hsfs⟩)
      · exact Or.inl ⟨hv, (hMm_node_iff i _ hv).mp hn⟩
      · exact Or.inr (Or.inl hvc)
      · rw [mc.hcellFace_m j] at hjt hsfs
        refine Or.inr (Or.inr (Or.inl ⟨mc.origM j, mc.horigM_in j, (htop_side_iff _ (mc.horigM_in j)).mp hjt,
          (hsub_side_iff i _ (mc.horigM_in j)).mp hsfs, ?_⟩))
        rwa [mc.hget_m j] at hvj
      · by_cases hbd : M_m.SameFace z f_m
        · exact Or.inr (Or.inl (hbdry_lab_in_Vctr z hbd _ hlz))
        · have hz_in : onChosenSide M.toMap Γ_m outer_ref (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref z) := by
            by_contra hnot; exact hbd ((Map.splitSide_bdryFace_iff hM.1 hχ hΓm_cyc z).mpr hnot).symm
          have hzeq : z = M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref
              (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref z) (Or.inl hz_in) :=
            Map.splitOut_injective hM.1 hχ hΓm_cyc (by rw [Map.splitOut_splitIn])
          rw [hzeq] at hzt hsfs
          exact Or.inr (Or.inr (Or.inr ⟨_, hz_in, (htop_side_iff _ hz_in).mp hzt, hlz,
            (hsub_side_iff i _ hz_in).mp hsfs⟩))
    · rintro (⟨hv, hn⟩ | hvc | ⟨k, hkm, hkt, hsfs, hvk⟩ | ⟨z, hzm, hzt, hlz, hsfs⟩)
      · exact Or.inl ⟨hv, (hMm_node_iff i _ hv).mpr hn⟩
      · exact Or.inr (Or.inl hvc)
      · obtain ⟨j, rfl⟩ := mc.horigM_surj k hkm
        exact Or.inr (Or.inr (Or.inl ⟨j, by rw [mc.hcellFace_m j]; exact (htop_side_iff _ hkm).mpr hkt,
          by rw [mc.hcellFace_m j]; exact (hsub_side_iff i _ hkm).mpr hsfs,
          by rw [mc.hget_m j]; exact hvk⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨M.toMap.splitIn hM.1 hχ Γ_m hΓm_cyc outer_ref z (Or.inl hzm),
          (htop_side_iff z hzm).mpr hzt, ?_, (hsub_side_iff i z hzm).mpr hsfs⟩))
        change M.lab (M.toMap.splitOut hM.1 hχ Γ_m hΓm_cyc outer_ref _) = some (out.emb.vEmb u)
        rw [Map.splitOut_splitIn]; exact hlz
  · intro i e he
    rw [out.hIE_M i e he]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, hjt, hsfs, hej⟩
      rw [mc.hcellFace_m j] at hjt hsfs
      refine ⟨mc.origM j, mc.horigM_in j, (htop_side_iff _ (mc.horigM_in j)).mp hjt,
        (hsub_side_iff i _ (mc.horigM_in j)).mp hsfs, ?_⟩
      rwa [mc.hget_m j] at hej
    · rintro ⟨k, hkm, hkt, hsfs, hek⟩
      obtain ⟨j, rfl⟩ := mc.horigM_surj k hkm
      exact ⟨j, by rw [mc.hcellFace_m j]; exact (htop_side_iff _ hkm).mpr hkt,
        by rw [mc.hcellFace_m j]; exact (hsub_side_iff i _ hkm).mpr hsfs,
        by rw [mc.hget_m j]; exact hek⟩

end

end MinorDecomp
