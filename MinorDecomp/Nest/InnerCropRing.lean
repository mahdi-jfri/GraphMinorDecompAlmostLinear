module

public import MinorDecomp.Nest.InnerCrop
import MinorDecomp.Maps.Surfaces
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Restricting a traced cylinder at a cycle (`InnerCropRing`)

Given a traced cylindrical rendition `(S, R, T, hN)` and a nest cycle `g : Fin s`, this file
constructs a cycle restriction `RingCropData T hR arcChoice hN g` (`cropAtRing_of_parts`,
`cropAtRing_exists_full`), cutting `T.map` along the
positively oriented full trace `Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))`
via `CycleSplit.lean` (`NodeMap.splitSide`) into:

1. the **outer annulus map `M_out_g`** carrying `S.sites` on its outer face, `Ω_g` on its simple
   cut boundary face `hole_out`, and all outer non-vortex cells of `R` untouched;
2. the **inner society `(S_g, emb_g, R_g, T_g, arcChoice_g)`** on `I(C_g)` with boundary `Ω_g`,
   its `g`-cycle nest `C_sub` (`C_0, …, C_{g-1}` pulled back via `emb_g`), and exact inner/outer
   subgraph correspondence for every `j < g`.

Used by **Lemma 10.7** (`lem:band-step`) to run Lemma 10.6 on the inner
society at `C_g` while retaining `M_out_g` untouched.
-/

namespace MinorDecomp

/-! ## 1. Helper lemmas on `Γ_g`, `Ω_g`, and `shrunkFace` -/

private theorem shrunkFace_appearsAround {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    (i : Fin R.cells.length) :
    T.map.AppearsAround (T.shrunkFace arcChoice i) R.cells[i].ports := by
  by_cases hi : i.1 = R.center
  · simp only [TracedMap.shrunkFace, dite_eq_left hi]
    have hlt : R.center < R.cells.length := hi ▸ i.2
    have hfin : i = ⟨R.center, hlt⟩ := Fin.ext hi
    rw [hfin]
    exact T.center_appears hlt
  · have hnd := (hR.cell_props (List.getElem_mem i.2)).1
    have hle : R.cells[i].ports.length ≤ 3 := hCyl.2 i hi
    exact NodeMap.appearsAround_of_ports_le_three T.valid hle hnd fun p hp =>
      let ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hp
      ⟨z, hzf.symm, hlz⟩

private theorem shrunkFace_ne_outer {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (i : Fin R.cells.length) :
    ¬ T.map.SameFace (T.shrunkFace arcChoice i) T.outerFlag := by
  unfold TracedMap.shrunkFace
  split_ifs with h1 h2
  · exact fun h => T.outer_ne_center h.symm
  · exact (T.cell_ne_outer i h1).2
  · exact (T.cell_ne_outer i h1).1

private theorem shrunkFace_disj {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {i j : Fin R.cells.length} (hij : i ≠ j) :
    ¬ T.map.SameFace (T.shrunkFace arcChoice i) (T.shrunkFace arcChoice j) := by
  unfold TracedMap.shrunkFace
  by_cases hi : i.1 = R.center <;> by_cases hj : j.1 = R.center
  · exact (hij (Fin.ext (hi.trans hj.symm))).elim
  · simp only [dite_eq_left hi, dite_eq_right hj]
    split_ifs
    · exact fun h => (T.cell_ne_center j hj).2 h.symm
    · exact fun h => (T.cell_ne_center j hj).1 h.symm
  · simp only [dite_eq_right hi, dite_eq_left hj]
    split_ifs
    · exact (T.cell_ne_center i hi).2
    · exact (T.cell_ne_center i hi).1
  · simp only [dite_eq_right hi, dite_eq_right hj]
    have hd := T.cells_face_disjoint i j hi hj hij
    split_ifs
    · exact hd.2.2.2
    · exact hd.2.2.1
    · exact hd.2.1
    · exact hd.1

private theorem lab_onCycle_mem_trackNodes {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) {z : Fin T.map.F} {v : ℕ}
    (hon : T.map.OnCycle Γ z) (hlz : T.map.lab z = some v) :
    v ∈ T.trackNodes Γ := by
  obtain ⟨c, hc, hse⟩ := hon
  rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
  · exact ⟨c, hc, h ▸ hlz⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨Γ[(k + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1), List.getElem_mem _,
      (T.valid.lab_eq_of_sameVertex (hΓ.2.2.2 ⟨k, hk⟩)).symm.trans (h ▸ hlz)⟩
  · exact ⟨c, hc, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 c)).trans (h ▸ hlz)⟩
  · have hct02 : T.map.lab (T.map.t0 (T.map.t2 c)) = some v := h ▸ hlz
    rw [T.valid.1.t0_t2] at hct02
    have hct0 : T.map.lab (T.map.t0 c) = some v :=
      (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 (T.map.t0 c))).trans hct02
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨Γ[(k + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1), List.getElem_mem _,
      (T.valid.lab_eq_of_sameVertex (hΓ.2.2.2 ⟨k, hk⟩)).symm.trans hct0⟩

private theorem onDiskSide_or_onOuterSide_posTrace {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s) :
    let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
    T.map.IsCycle Γ_g ∧ T.SeparatesCenter Γ_g ∧
    (∀ z : Fin T.map.F, T.onDiskSide Γ_g z ↔ T.onDiskSide (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) z) ∧
    (∀ z : Fin T.map.F, T.onOuterSide Γ_g z ↔ T.onOuterSide (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) z) ∧
    (∀ v, v ∈ T.trackNodes Γ_g ↔ v ∈ T.trackNodes (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) := by
  intro Γ_g
  let F := T.fullTrace hR (hN.grounded g) (hN.avoids_center g)
  have hF_cyc : T.map.IsCycle F := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
  have hΓ_cyc : T.map.IsCycle Γ_g := T.posTrace_isCycle hF_cyc
  have hΓ_sep : T.SeparatesCenter Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff F T.centerFlag T.outerFlag).mp h)
  refine ⟨hΓ_cyc, hΓ_sep,
    fun z => T.posTrace_sameFaceSide_iff F z T.centerFlag,
    fun z => T.posTrace_sameFaceSide_iff F z T.outerFlag,
    fun v => ⟨fun ⟨c, hc, hlc⟩ => lab_onCycle_mem_trackNodes T hF_cyc
        ((T.posTrace_onCycle_iff F c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩) hlc,
      fun ⟨d, hd, hld⟩ => lab_onCycle_mem_trackNodes T hΓ_cyc
        ((T.posTrace_onCycle_iff F d).mpr ⟨d, hd, T.map.toMap.sameEdge_refl d⟩) hld⟩⟩

/-! ## 2. Outer annulus `M_out_g` -/

private theorem buildOuterAnnulus {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab = Ω_g.map some) :
    let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
    ∃ (M_out : NodeMap) (outer_out hole_out : Fin M_out.F) (outerCells : List Cell),
      M_out.IsValid ∧ M_out.eulerChar = 2 ∧ M_out.IsOrientable ∧
      M_out.AppearsAround outer_out S.sites ∧
      M_out.IsSimpleFace hole_out ∧
      M_out.faceLabs hole_out = Ω_g.map some ∧
      ¬ M_out.SameFace outer_out hole_out ∧
      (∀ v, M_out.IsNode v → v ∈ (T.outerSubgraph arcChoice Γ_g).verts) ∧
      (∀ c ∈ outerCells, c.ports.length ≤ 3) ∧
      (∀ c ∈ outerCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
        (∀ v ∈ c.verts, v ∈ (T.outerSubgraph arcChoice Γ_g).verts) ∧
        ∃ h : c.face < M_out.F, M_out.AppearsAround ⟨c.face, h⟩ c.ports ∧
          ¬ M_out.SameFace ⟨c.face, h⟩ outer_out ∧ ¬ M_out.SameFace ⟨c.face, h⟩ hole_out) ∧
      (∀ i j : Fin outerCells.length, i ≠ j →
        ∀ (hi : outerCells[i].face < M_out.F) (hj : outerCells[j].face < M_out.F),
          ¬ M_out.SameFace ⟨outerCells[i].face, hi⟩ ⟨outerCells[j].face, hj⟩) ∧
      (∀ c ∈ outerCells, ∀ e ∈ c.edges,
        ∃ h : e < S.graph.m, e ∈ (T.outerSubgraph arcChoice Γ_g).edges ∧
          (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts) ∧
      (∀ e ∈ (T.outerSubgraph arcChoice Γ_g).edges,
        ∃ i : Fin outerCells.length, e ∈ outerCells[i].edges ∧
          ∀ i' : Fin outerCells.length, e ∈ outerCells[i'].edges → i' = i) ∧
      (∀ v ∈ (T.outerSubgraph arcChoice Γ_g).verts, M_out.IsNode v ∨ ∃ c ∈ outerCells, v ∈ c.verts) ∧
      (∀ c ∈ outerCells, ∀ v ∈ c.verts, M_out.IsNode v → v ∈ c.ports) ∧
      (∀ i j : Fin outerCells.length, i ≠ j →
        ∀ v ∈ outerCells[i].verts, v ∈ outerCells[j].verts → M_out.IsNode v) ∧
      (∀ v ∈ (T.outerSubgraph arcChoice Γ_g).verts, M_out.IsNode v ↔ R.map.IsNode v) ∧
      (∀ (r_next : Fin s), g < r_next →
        let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
        ∃ Γ_r_out : List (Fin M_out.F),
          (∀ c ∈ Γ_r_out, ¬ M_out.SameFace hole_out c ∧ ¬ M_out.SameFace hole_out (M_out.t2 c)) ∧
          ¬ M_out.SameFaceSide Γ_r_out hole_out outer_out ∧
          (∀ z : Fin M_out.F, M_out.SameFaceSide Γ_r_out z outer_out →
            ∀ v, M_out.lab z = some v → v ∈ (T.outerSubgraph arcChoice Γ_r).verts) ∧
          (∀ z : Fin M_out.F, ¬ M_out.SameFaceSide Γ_r_out z outer_out →
            ∀ v, M_out.lab z = some v → v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
          (∀ k : Fin outerCells.length, ∀ hf : outerCells[k].face < M_out.F,
            ¬ M_out.SameFaceSide Γ_r_out ⟨outerCells[k].face, hf⟩ outer_out →
              (∀ v ∈ outerCells[k].verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
              (∀ e ∈ outerCells[k].edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges))) := by
  classical
  intro Γ_g
  obtain ⟨hΓ_cyc, hΓ_sep, _, _, _⟩ := onDiskSide_or_onOuterSide_posTrace T hR hN g
  let M_out := T.map.splitSide T.valid T.sphere Γ_g hΓ_cyc T.outerFlag
  have hM_val : M_out.IsValid := NodeMap.splitSide_isValid T.valid T.sphere hΓ_cyc
  have hM_chi : M_out.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two T.valid T.sphere hΓ_cyc
  have hM_ori : M_out.IsOrientable := Map.isOrientable_of_eulerChar_eq_two hM_val.1 hM_chi
  let hole_out : Fin M_out.F := T.map.toMap.splitBdryFlag T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
  have hout_in : onChosenSide T.map.toMap Γ_g T.outerFlag T.outerFlag := Relation.EqvGen.refl _
  let outer_out : Fin M_out.F := T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag T.outerFlag (Or.inl hout_in)
  have hM_outer : M_out.AppearsAround outer_out S.sites :=
    NodeMap.splitSide_appearsAround_inSide T.valid T.sphere hΓ_cyc hout_in T.outer_appears
  have hhole_s : M_out.IsSimpleFace hole_out := Map.splitSide_bdryFace_isSimple T.valid.1 T.sphere hΓ_cyc
  have hhole_labs : M_out.faceLabs hole_out = Ω_g.map some :=
    NodeMap.splitSide_faceLabs_bdry T.valid T.sphere hΓ_cyc T.outerFlag Ω_g hΩ_labs
  have hne_oh : ¬ M_out.SameFace outer_out hole_out := fun h =>
    (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc outer_out).mp h.symm
      (by rw [Map.splitOut_splitIn]; exact hout_in)
  have hM_nodes : ∀ v, M_out.IsNode v → v ∈ (T.outerSubgraph arcChoice Γ_g).verts := by
    intro v hv
    obtain ⟨z, hz, hlab⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hv
    rcases hz with ho | hon
    · exact Or.inr ⟨z, hlab, ho⟩
    · exact Or.inl (Or.inl (lab_onCycle_mem_trackNodes T hΓ_cyc hon hlab))
  let outerIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter fun i => decide (T.onOuterSide Γ_g (T.shrunkFace arcChoice i))
  have houterIdxs_nd : outerIdxs.Nodup := (List.nodup_finRange R.cells.length).filter _
  have houterIdxs_mem : ∀ i : Fin R.cells.length, i ∈ outerIdxs ↔ T.onOuterSide Γ_g (T.shrunkFace arcChoice i) :=
    fun i => by simp [outerIdxs]
  let mkOuterCell : Fin R.cells.length → Cell := fun i =>
    if hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i) then
      Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
        (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
          (T.shrunkFace arcChoice i) (Or.inl hi)).1
    else R.cells[i]
  let outerCells : List Cell := outerIdxs.map mkOuterCell
  have hget_oc : ∀ (k : Fin outerCells.length),
      let i := outerIdxs[k.1]'(by simpa [outerCells] using k.2)
      ∃ hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i),
        outerCells[k] = Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
          (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
            (T.shrunkFace arcChoice i) (Or.inl hi)).1 := by
    intro k
    have hk : k.1 < outerIdxs.length := by simpa [outerCells] using k.2
    have hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice (outerIdxs[k.1]'hk)) :=
      (houterIdxs_mem _).mp (List.getElem_mem hk)
    refine ⟨hi, ?_⟩
    have h1 : outerCells[k.1]'k.2 = mkOuterCell (outerIdxs[k.1]'hk) := List.getElem_map _
    change outerCells[k.1]'k.2 = _
    rw [h1]; dsimp only [mkOuterCell]; rw [dite_eq_left hi]
  have hmem_oc : ∀ c ∈ outerCells, ∃ (i : Fin R.cells.length) (hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i)),
      c = Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
        (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
          (T.shrunkFace arcChoice i) (Or.inl hi)).1 := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hi, heq⟩ := hget_oc ⟨k, hk⟩
    exact ⟨outerIdxs[k]'(by simpa [outerCells] using hk), hi, heq⟩
  refine ⟨M_out, outer_out, hole_out, outerCells, hM_val, hM_chi, hM_ori, hM_outer, hhole_s,
    hhole_labs, hne_oh, hM_nodes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
    have hne_ctr : i.1 ≠ R.center := fun hctr => by
      have hsf : T.shrunkFace arcChoice i = T.centerFlag := by simp [TracedMap.shrunkFace, hctr]
      rw [hsf] at hi; exact hΓ_sep hi
    exact hCyl.2 i hne_ctr
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
    have hcp := hR.cell_props (List.getElem_mem i.2)
    let f_in : Fin M_out.F := T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag (T.shrunkFace arcChoice i) (Or.inl hi)
    refine ⟨hcp.1, hcp.2.1, fun v hv => Or.inl (Or.inr ⟨i, hi, hv⟩), f_in.2, ?_, ?_, ?_⟩
    · exact NodeMap.splitSide_appearsAround_inSide T.valid T.sphere hΓ_cyc hi
        (shrunkFace_appearsAround T hR hCyl arcChoice i)
    · intro hsf
      have hsf' : M_out.SameFace f_in outer_out := hsf
      have h1 := (Map.splitSide_sameFace_inSide T.valid.1 T.sphere hΓ_cyc
        (by dsimp only [f_in]; rw [Map.splitOut_splitIn]; exact hi)).mp hsf'
      dsimp only [f_in, outer_out] at h1
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at h1
      exact shrunkFace_ne_outer T arcChoice i h1
    · intro hsf
      have hsf' : M_out.SameFace f_in hole_out := hsf
      exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc f_in).mp hsf'.symm
        (by dsimp only [f_in]; rw [Map.splitOut_splitIn]; exact hi)
  · intro k₁ k₂ hne h1 h2
    obtain ⟨hi₁, heq₁⟩ := hget_oc k₁
    obtain ⟨hi₂, heq₂⟩ := hget_oc k₂
    have hk1 : k₁.1 < outerIdxs.length := by simpa [outerCells] using k₁.2
    have hk2 : k₂.1 < outerIdxs.length := by simpa [outerCells] using k₂.2
    have hine : outerIdxs[k₁.1]'hk1 ≠ outerIdxs[k₂.1]'hk2 := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff houterIdxs_nd).mp h))
    have hf1 : (⟨outerCells[k₁].face, h1⟩ : Fin M_out.F) =
        T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
          (T.shrunkFace arcChoice (outerIdxs[k₁.1]'hk1)) (Or.inl hi₁) :=
      Fin.ext (congrArg Cell.face heq₁)
    have hf2 : (⟨outerCells[k₂].face, h2⟩ : Fin M_out.F) =
        T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
          (T.shrunkFace arcChoice (outerIdxs[k₂.1]'hk2)) (Or.inl hi₂) :=
      Fin.ext (congrArg Cell.face heq₂)
    rw [hf1, hf2]
    intro hsf
    have hsf0 := (Map.splitSide_sameFace_inSide T.valid.1 T.sphere hΓ_cyc
      (by rw [Map.splitOut_splitIn]; exact hi₁)).mp hsf
    rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf0
    exact shrunkFace_disj T arcChoice hine hsf0
  · intro c hc e he
    obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
    obtain ⟨hlt, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) he
    exact ⟨hlt, ⟨i, hi, he⟩, h1, h2⟩
  · rintro e ⟨i, hi, he⟩
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((houterIdxs_mem i).mpr hi)
    have hk' : k < outerCells.length := by simpa [outerCells] using hk
    obtain ⟨_, heq⟩ := hget_oc ⟨k, hk'⟩
    refine ⟨⟨k, hk'⟩, ?_, ?_⟩
    · rw [heq]; simpa [hki] using he
    · intro k' he'
      obtain ⟨_, heq'⟩ := hget_oc k'
      rw [heq'] at he'
      have hk'_lt : k'.1 < outerIdxs.length := by simpa [outerCells] using k'.2
      have hlt := (hR.edge_ends_in_cell (List.getElem_mem i.2) he).1
      have heq_idx : outerIdxs[k'.1]'hk'_lt = i :=
        (Rendition.cellOfEdge_unique hR hlt he').trans (Rendition.cellOfEdge_unique hR hlt he).symm
      exact Fin.ext ((List.Nodup.getElem_inj_iff houterIdxs_nd).mp (heq_idx.trans hki.symm))
  · rintro v ((⟨c, hc, hlc⟩ | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzo⟩)
    · left
      exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr
        ⟨c, Or.inr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩, hlc⟩
    · right
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((houterIdxs_mem i).mpr hi)
      have hk' : k < outerCells.length := by simpa [outerCells] using hk
      obtain ⟨_, heq⟩ := hget_oc ⟨k, hk'⟩
      refine ⟨outerCells[k]'hk', List.getElem_mem hk', ?_⟩
      change v ∈ outerCells[(⟨k, hk'⟩ : Fin outerCells.length)].verts
      rw [heq]; simpa [hki] using hvi
    · left
      exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩
  · intro c hc v hv hn
    obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
    obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hn
    exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv ((T.isNode_iff v).mp ⟨z, hlz⟩)
  · intro k₁ k₂ hne v hv1 hv2
    obtain ⟨hi₁, heq₁⟩ := hget_oc k₁
    obtain ⟨hi₂, heq₂⟩ := hget_oc k₂
    rw [heq₁] at hv1; rw [heq₂] at hv2
    have hk1 : k₁.1 < outerIdxs.length := by simpa [outerCells] using k₁.2
    have hk2 : k₂.1 < outerIdxs.length := by simpa [outerCells] using k₂.2
    have hine : outerIdxs[k₁.1]'hk1 ≠ outerIdxs[k₂.1]'hk2 := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff houterIdxs_nd).mp h))
    have hnv : R.map.IsNode v := hR.shared_vert_is_node hine hv1 hv2
    have hv_port : v ∈ R.cells[outerIdxs[k₁.1]'hk1].ports :=
      hR.node_in_cell_is_port (List.getElem_mem _) hv1 hnv
    obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice (outerIdxs[k₁.1]'hk1) hv_port
    have hz_out : T.onOuterSide Γ_g z :=
      Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hi₁
    exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hz_out, hlz⟩
  · intro v hvO
    constructor
    · intro hv
      obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hv
      exact (T.isNode_iff v).mp ⟨z, hlz⟩
    · intro hnv
      rcases hvO with (⟨c, hc, hlc⟩ | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzo⟩
      · exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr
          ⟨c, Or.inr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩, hlc⟩
      · have hvp : v ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hvi hnv
        obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hvp
        have hzo : T.onOuterSide Γ_g z :=
          Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hi
        exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩
      · exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩
  · intro r_next hg_lt
    let F_g := T.fullTrace hR (hN.grounded g) (hN.avoids_center g)
    let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hFg_cyc : T.map.IsCycle F_g := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
    have hΓr_cyc : T.map.IsCycle Γ_r := T.fullTrace_isCycle hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hdisj_gr := T.fullTrace_disjoint hR (hN.grounded g) (hN.avoids_center g)
      (hN.grounded r_next) (hN.avoids_center r_next) (hN.disjoint g r_next (ne_of_lt hg_lt))
    have hΓr_in : ∀ c ∈ Γ_r, T.onOuterSide Γ_g c ∧ T.onOuterSide Γ_g (T.map.t2 c) := by
      intro c hc
      have hc_out_Fg : T.onOuterSide F_g c :=
        T.onOuterSide_outer_cycle_of_nested hΓr_cyc (hN.separates r_next) hdisj_gr.2 (hN.nested g r_next hg_lt) hc
      have hc_out : T.onOuterSide Γ_g c := (T.posTrace_sameFaceSide_iff F_g c T.outerFlag).mpr hc_out_Fg
      have hnot_on : ¬ T.map.OnCycle Γ_g c := by
        rintro ⟨e, he, hse⟩
        obtain ⟨d, hd, hsed⟩ := (T.posTrace_onCycle_iff F_g c).mp ⟨e, he, hse⟩
        exact hdisj_gr.2 d hd c hc hsed
      have hc_t2 : T.onOuterSide Γ_g (T.map.t2 c) :=
        Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) hc_out
      exact ⟨hc_out, hc_t2⟩
    let splitIn := T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
    let splitOut := T.map.toMap.splitOut T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
    let Γ_r_out : List (Fin M_out.F) := Γ_r.pmap (fun c hc => splitIn c (Or.inl (hΓr_in c hc).1)) (fun _ h => h)
    have hsfs_iff : ∀ (a b : Fin T.map.F) (ha : T.onOuterSide Γ_g a) (hb : T.onOuterSide Γ_g b),
        M_out.SameFaceSide Γ_r_out (splitIn a (Or.inl ha)) (splitIn b (Or.inl hb)) ↔
          T.map.SameFaceSide Γ_r a b := fun a b ha hb =>
      ⟨splitSide_sameFaceSide_inSide T.valid.1 T.sphere hΓ_cyc T.outerFlag hΓr_in ha hb,
       splitSide_sameFaceSide_inSide_of T.valid.1 T.sphere hΓ_cyc T.outerFlag hΓr_in ha hb⟩
    have hnot_on_out : ∀ z : Fin M_out.F, ¬ T.map.OnCycle Γ_r (splitOut z) → ¬ M_out.OnCycle Γ_r_out z := by
      intro z hno ⟨d, hd, hse⟩
      rcases List.mem_pmap.mp hd with ⟨c, hc, rfl⟩
      have hse' : T.map.SameEdge c (splitOut z) := by
        rcases (M_out.toMap.sameEdge_iff hM_val.1).mp hse with h | h | h | h
        · have h1 := congrArg splitOut h; dsimp only [splitOut, splitIn] at h1
          rw [Map.splitOut_splitIn] at h1; exact (show splitOut z = c from h1) ▸ T.map.toMap.sameEdge_refl c
        · have h1 := congrArg splitOut h; dsimp only [splitOut, splitIn, M_out, NodeMap.splitSide] at h1
          rw [Map.splitSide_t0_out, Map.splitOut_splitIn] at h1
          exact (show splitOut z = T.map.t0 c from h1) ▸ T.map.toMap.sameEdge_t0 c
        · have h1 := congrArg splitOut h; dsimp only [splitOut, splitIn, M_out, NodeMap.splitSide] at h1
          rw [Map.splitSide_t2_out, Map.splitOut_splitIn] at h1
          exact (show splitOut z = T.map.t2 c from h1) ▸ T.map.toMap.sameEdge_t2 c
        · have h1 := congrArg splitOut h; dsimp only [splitOut, splitIn, M_out, NodeMap.splitSide] at h1
          rw [Map.splitSide_t0_out, Map.splitSide_t2_out, Map.splitOut_splitIn] at h1
          exact (show splitOut z = T.map.t0 (T.map.t2 c) from h1) ▸
            (T.map.toMap.sameEdge_t2 c).trans (T.map.toMap.sameEdge_t0 _)
      exact hno ⟨c, hc, hse'⟩
    have hΓ_r_out_off : ∀ c ∈ Γ_r_out, ¬ M_out.SameFace hole_out c ∧ ¬ M_out.SameFace hole_out (M_out.t2 c) := by
      intro c hc
      rcases List.mem_pmap.mp hc with ⟨c0, hc0, rfl⟩
      refine ⟨?_, ?_⟩
      · intro hsf
        exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc _).mp hsf
          (by dsimp only [splitIn]; rw [Map.splitOut_splitIn]; exact (hΓr_in c0 hc0).1)
      · intro hsf
        exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc _).mp hsf
          (by dsimp only [M_out, NodeMap.splitSide, splitIn]; rw [Map.splitSide_t2_out, Map.splitOut_splitIn]; exact (hΓr_in c0 hc0).2)
    have hsep_ho : ¬ M_out.SameFaceSide Γ_r_out hole_out outer_out := by
      have hΓg_pos : 0 < Γ_g.length := hΓ_cyc.1
      let c0 := normCycleFlag T.map.toMap Γ_g T.outerFlag ⟨0, hΓg_pos⟩
      have hc0_in : T.onOuterSide Γ_g c0 := by
        dsimp only [c0, normCycleFlag]; split_ifs with h0
        · exact h0
        · obtain ⟨_, _, hcov⟩ := T.map.toMap.cycle_two_sides T.valid.1 T.sphere hΓ_cyc
          rcases hcov (Γ_g[0]'hΓg_pos) (List.getElem_mem hΓg_pos) T.outerFlag with h1 | h2
          · exact absurd h1.symm h0
          · exact h2.symm
      have hc0_on : T.map.OnCycle Γ_g c0 := by
        dsimp only [c0, normCycleFlag]; split_ifs
        · exact ⟨Γ_g[0]'hΓg_pos, List.getElem_mem hΓg_pos, T.map.toMap.sameEdge_refl _⟩
        · exact ⟨Γ_g[0]'hΓg_pos, List.getElem_mem hΓg_pos, T.map.toMap.sameEdge_t2 _⟩
      have hc0_t2_not : ¬ T.onOuterSide Γ_g (T.map.t2 c0) := by
        obtain ⟨_, hsep_e, _⟩ := T.map.toMap.cycle_two_sides T.valid.1 T.sphere hΓ_cyc
        intro h2
        have h12 : T.map.SameFaceSide Γ_g c0 (T.map.t2 c0) := Relation.EqvGen.trans _ T.outerFlag _ hc0_in h2.symm
        dsimp only [c0, normCycleFlag] at h12; split_ifs at h12
        · exact hsep_e _ (List.getElem_mem hΓg_pos) h12
        · rw [T.valid.1.t2_t2] at h12; exact hsep_e _ (List.getElem_mem hΓg_pos) h12.symm
      have hc0_not_r : ¬ T.map.OnCycle Γ_r c0 := by
        rintro ⟨d, hd, hse⟩
        obtain ⟨e, he, hse_e⟩ := (T.posTrace_onCycle_iff F_g c0).mp hc0_on
        exact hdisj_gr.2 e he d hd (hse_e.trans hse.symm)
      have hc0_disk_r : T.onDiskSide Γ_r c0 := by
        obtain ⟨e, he, hse_e⟩ := (T.posTrace_onCycle_iff F_g c0).mp hc0_on
        have he_disk : T.onDiskSide Γ_r e := hN.nested g r_next hg_lt e he
        have hnot_e : ¬ T.map.OnCycle Γ_r e := fun ⟨d, hd, hsed⟩ => hdisj_gr.2 e he d hd hsed.symm
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse_e with h | h | h | h
        · exact h ▸ he_disk
        · exact h ▸ Relation.EqvGen.trans _ e _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) he_disk
        · exact h ▸ Relation.EqvGen.trans _ e _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_e⟩))) he_disk
        · have h1 := Relation.EqvGen.trans _ e _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_e⟩))) he_disk
          exact h ▸ Relation.EqvGen.trans _ (T.map.t2 e) _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h1
      have hstep_c0 : M_out.SameFaceSide Γ_r_out (splitIn c0 (Or.inl hc0_in)) (M_out.t2 (splitIn c0 (Or.inl hc0_in))) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on_out _ (by dsimp only [splitOut, splitIn]; rw [Map.splitOut_splitIn]; exact hc0_not_r)⟩)
      have ht2_hole : M_out.SameFace hole_out (M_out.t2 (splitIn c0 (Or.inl hc0_in))) :=
        (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc _).mpr
          (by dsimp only [M_out, NodeMap.splitSide, splitIn]; rw [Map.splitSide_t2_out, Map.splitOut_splitIn]; exact hc0_t2_not)
      have hhole_c0 : M_out.SameFaceSide Γ_r_out hole_out (splitIn c0 (Or.inl hc0_in)) :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp ht2_hole).mono fun _ _ hf => Or.inl hf) hstep_c0.symm
      intro hho
      have hc0_out_r : T.onOuterSide Γ_r c0 :=
        (hsfs_iff c0 T.outerFlag hc0_in hout_in).mp (Relation.EqvGen.trans _ hole_out _ hhole_c0.symm hho)
      exact hN.separates r_next (Relation.EqvGen.trans _ c0 _ hc0_disk_r.symm hc0_out_r)
    have htwo_sides_r : ∀ w : Fin T.map.F, ¬ T.onOuterSide Γ_r w → T.onDiskSide Γ_r w := by
      intro w hnot
      have hΓr_pos : 0 < Γ_r.length := hΓr_cyc.1
      obtain ⟨_, _, hcov⟩ := T.map.toMap.cycle_two_sides T.valid.1 T.sphere hΓr_cyc
      rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) T.centerFlag with hc1 | hc2
      · rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) T.outerFlag with ho1 | ho2
        · exact (hN.separates r_next (Relation.EqvGen.trans _ _ _ hc1 ho1.symm)).elim
        · rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) w with hw1 | hw2
          · exact Relation.EqvGen.trans _ _ _ hw1 hc1.symm
          · exact (hnot (Relation.EqvGen.trans _ _ _ hw2 ho2.symm)).elim
      · rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) T.outerFlag with ho1 | ho2
        · rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) w with hw1 | hw2
          · exact (hnot (Relation.EqvGen.trans _ _ _ hw1 ho1.symm)).elim
          · exact Relation.EqvGen.trans _ _ _ hw2 hc2.symm
        · exact (hN.separates r_next (Relation.EqvGen.trans _ _ _ hc2 ho2.symm)).elim
    refine ⟨Γ_r_out, hΓ_r_out_off, hsep_ho, ?_, ?_, ?_⟩
    · intro z hzo v hlv
      by_cases hzh : M_out.SameFace hole_out z
      · exact (hsep_ho (Relation.EqvGen.trans _ z _ ((Map.sameFace_iff_eqvGen.mp hzh).mono fun _ _ hf => Or.inl hf) hzo)).elim
      · have hz_in : T.onOuterSide Γ_g (splitOut z) :=
          Classical.byContradiction fun hno => hzh ((Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc z).mpr hno)
        have hz_eq : z = splitIn (splitOut z) (Or.inl hz_in) :=
          Map.splitOut_injective T.valid.1 T.sphere hΓ_cyc (by rw [Map.splitOut_splitIn])
        have htr : T.onOuterSide Γ_r (splitOut z) :=
          (hsfs_iff (splitOut z) T.outerFlag hz_in hout_in).mp (hz_eq ▸ hzo)
        exact Or.inr ⟨splitOut z, hlv, htr⟩
    · intro z hnot v hlv
      by_cases hzh : M_out.SameFace hole_out z
      · have hnot_in : ¬ T.onOuterSide Γ_g (splitOut z) :=
          (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc z).mp hzh
        have hon_g : T.map.OnCycle Γ_g (splitOut z) :=
          (Map.splitOut_mem T.valid.1 T.sphere hΓ_cyc z).resolve_left hnot_in
        have hv_tr : v ∈ T.trackNodes Γ_g := lab_onCycle_mem_trackNodes T hΓ_cyc hon_g hlv
        have hv_Fg : v ∈ T.trackNodes F_g := (onDiskSide_or_onOuterSide_posTrace T hR hN g).2.2.2.2 v |>.mp hv_tr
        exact (hN.fullTrace_inner_mono arcChoice (le_of_lt hg_lt)).1 (Or.inl (Or.inl hv_Fg))
      · have hz_in : T.onOuterSide Γ_g (splitOut z) :=
          Classical.byContradiction fun hno => hzh ((Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc z).mpr hno)
        have hz_eq : z = splitIn (splitOut z) (Or.inl hz_in) :=
          Map.splitOut_injective T.valid.1 T.sphere hΓ_cyc (by rw [Map.splitOut_splitIn])
        have hnot_out : ¬ T.onOuterSide Γ_r (splitOut z) := fun h =>
          hnot (hz_eq.symm ▸ (hsfs_iff (splitOut z) T.outerFlag hz_in hout_in).mpr h)
        exact Or.inr ⟨splitOut z, hlv, htwo_sides_r (splitOut z) hnot_out⟩
    · intro k hf hnot
      obtain ⟨hi, heq⟩ := hget_oc k
      have hk : k.1 < outerIdxs.length := by simpa [outerCells] using k.2
      let i := outerIdxs[k.1]'hk
      have hf_eq : (⟨outerCells[k].face, hf⟩ : Fin M_out.F) = splitIn (T.shrunkFace arcChoice i) (Or.inl hi) :=
        Fin.ext (congrArg Cell.face heq)
      have hnot_out : ¬ T.onOuterSide Γ_r (T.shrunkFace arcChoice i) := fun h =>
        hnot (hf_eq.symm ▸ (hsfs_iff (T.shrunkFace arcChoice i) T.outerFlag hi hout_in).mpr h)
      have hd : T.onDiskSide Γ_r (T.shrunkFace arcChoice i) := htwo_sides_r _ hnot_out
      have hV : outerCells[k].verts = R.cells[i].verts := by rw [heq]
      have hE : outerCells[k].edges = R.cells[i].edges := by rw [heq]
      exact ⟨fun v hv => Or.inl (Or.inr ⟨i, hd, hV ▸ hv⟩), fun e he => ⟨i, hd, hE ▸ he⟩⟩

/-- Packaged outer annulus data at cycle `g`, parameterized over any outer peeled map `M_out`
and its outer cells `outerCells`. -/
public structure OuterAnnulusData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ) where
  M_out : NodeMap
  outer_out : Fin M_out.F
  hole_out : Fin M_out.F
  outerCells : List Cell
  hvalid : M_out.IsValid
  hchi : M_out.eulerChar = 2
  hori : M_out.IsOrientable
  houter : M_out.AppearsAround outer_out S.sites
  hhole_simple : M_out.IsSimpleFace hole_out
  hhole_labs : M_out.faceLabs hole_out = Ω_g.map some
  houter_ne_hole : ¬ M_out.SameFace outer_out hole_out
  hnodes : ∀ v, M_out.IsNode v →
    v ∈ (T.outerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts
  hord : ∀ c ∈ outerCells, c.ports.length ≤ 3
  hprops : ∀ c ∈ outerCells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
    (∀ v ∈ c.verts, v ∈ (T.outerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts) ∧
    ∃ h : c.face < M_out.F, M_out.AppearsAround ⟨c.face, h⟩ c.ports ∧
      ¬ M_out.SameFace ⟨c.face, h⟩ outer_out ∧ ¬ M_out.SameFace ⟨c.face, h⟩ hole_out
  hdisj : ∀ i j : Fin outerCells.length, i ≠ j →
    ∀ (hi : outerCells[i].face < M_out.F) (hj : outerCells[j].face < M_out.F),
      ¬ M_out.SameFace ⟨outerCells[i].face, hi⟩ ⟨outerCells[j].face, hj⟩
  hedges : ∀ c ∈ outerCells, ∀ e ∈ c.edges,
    ∃ h : e < S.graph.m, e ∈ (T.outerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).edges ∧
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts
  hcov : ∀ e ∈ (T.outerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).edges,
    ∃ i : Fin outerCells.length, e ∈ outerCells[i].edges ∧
      ∀ i' : Fin outerCells.length, e ∈ outerCells[i'].edges → i' = i
  hverts : ∀ v ∈ (T.outerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts,
    M_out.IsNode v ∨ ∃ c ∈ outerCells, v ∈ c.verts
  hnode_port : ∀ c ∈ outerCells, ∀ v ∈ c.verts, M_out.IsNode v → v ∈ c.ports
  hshared : ∀ i j : Fin outerCells.length, i ≠ j →
    ∀ v ∈ outerCells[i].verts, v ∈ outerCells[j].verts → M_out.IsNode v
  hnode_iff : ∀ v ∈ (T.outerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts,
    M_out.IsNode v ↔ R.map.IsNode v
  hrings : ∀ (r_next : Fin s), g < r_next →
    let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
    ∃ Γ_r_out : List (Fin M_out.F),
      (∀ c ∈ Γ_r_out, ¬ M_out.SameFace hole_out c ∧ ¬ M_out.SameFace hole_out (M_out.t2 c)) ∧
      ¬ M_out.SameFaceSide Γ_r_out hole_out outer_out ∧
      (∀ z : Fin M_out.F, M_out.SameFaceSide Γ_r_out z outer_out →
        ∀ v, M_out.lab z = some v → v ∈ (T.outerSubgraph arcChoice Γ_r).verts) ∧
      (∀ z : Fin M_out.F, ¬ M_out.SameFaceSide Γ_r_out z outer_out →
        ∀ v, M_out.lab z = some v → v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
      (∀ k : Fin outerCells.length, ∀ hf : outerCells[k].face < M_out.F,
        ¬ M_out.SameFaceSide Γ_r_out ⟨outerCells[k].face, hf⟩ outer_out →
          (∀ v ∈ outerCells[k].verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
          (∀ e ∈ outerCells[k].edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges))

/-- Transport an `OuterAnnulusData` along any `NodeMapIso` (for instance onto `cropOuterMapDet`). -/
public def OuterAnnulusData.ofIso {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {g : Fin s} {Ω_g : List ℕ}
    (out : OuterAnnulusData T hR arcChoice hN g Ω_g)
    {M_out' : NodeMap} (φ : NodeMapIso out.M_out M_out') :
    OuterAnnulusData T hR arcChoice hN g Ω_g :=
  let mapCell (c : Cell) : Cell :=
    if h : c.face < out.M_out.F then ⟨c.ports, c.verts, c.edges, (φ.e ⟨c.face, h⟩).1⟩ else c
  let outerCells' : List Cell := out.outerCells.map mapCell
  have hmc : ∀ c ∈ out.outerCells, ∃ h : c.face < out.M_out.F,
      mapCell c = ⟨c.ports, c.verts, c.edges, (φ.e ⟨c.face, h⟩).1⟩ := fun c hc => by
    have hf : c.face < out.M_out.F := (out.hprops c hc).2.2.2.1
    exact ⟨hf, dite_eq_left hf⟩
  { M_out := M_out'
    outer_out := φ.e out.outer_out
    hole_out := φ.e out.hole_out
    outerCells := outerCells'
    hvalid := φ.isValid_of out.hvalid
    hchi := φ.eulerChar_eq.trans out.hchi
    hori := φ.isOrientable_iff.mpr out.hori
    houter := (φ.appearsAround_iff _ _).mpr out.houter
    hhole_simple := (φ.isSimpleFace_iff _).mpr out.hhole_simple
    hhole_labs := (φ.faceLabs_eq _).trans out.hhole_labs
    houter_ne_hole := fun h => out.houter_ne_hole ((φ.sameFace_iff _ _).mp h)
    hnodes := fun v hv => out.hnodes v ((φ.isNode_iff v).mp hv)
    hord := fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, heq⟩ := hmc c0 hc0
      rw [heq]; exact out.hord c0 hc0
    hprops := fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hf, heq⟩ := hmc c0 hc0
      obtain ⟨hnd, hpv, hvv, _, happ, hno, hnh⟩ := out.hprops c0 hc0
      rw [heq]
      refine ⟨hnd, hpv, hvv, (φ.e ⟨c0.face, hf⟩).2, (φ.appearsAround_iff _ _).mpr happ,
        fun h => hno ((φ.sameFace_iff _ _).mp h), fun h => hnh ((φ.sameFace_iff _ _).mp h)⟩
    hdisj := fun i j hij hi hj => by
      have hi0 : i.1 < out.outerCells.length := by simpa [outerCells'] using i.2
      have hj0 : j.1 < out.outerCells.length := by simpa [outerCells'] using j.2
      obtain ⟨hfi, heqi⟩ := hmc _ (List.getElem_mem hi0)
      obtain ⟨hfj, heqj⟩ := hmc _ (List.getElem_mem hj0)
      have hgi : outerCells'[i] = mapCell (out.outerCells[i.1]'hi0) := List.getElem_map _
      have hgj : outerCells'[j] = mapCell (out.outerCells[j.1]'hj0) := List.getElem_map _
      have hfeq_i : (⟨outerCells'[i].face, hi⟩ : Fin M_out'.F) = φ.e ⟨(out.outerCells[i.1]'hi0).face, hfi⟩ :=
        Fin.ext ((congrArg Cell.face hgi).trans (congrArg Cell.face heqi))
      have hfeq_j : (⟨outerCells'[j].face, hj⟩ : Fin M_out'.F) = φ.e ⟨(out.outerCells[j.1]'hj0).face, hfj⟩ :=
        Fin.ext ((congrArg Cell.face hgj).trans (congrArg Cell.face heqj))
      rw [hfeq_i, hfeq_j]
      exact fun h => out.hdisj ⟨i.1, hi0⟩ ⟨j.1, hj0⟩ (fun h' => hij (Fin.ext (Fin.mk.inj h'))) hfi hfj
        ((φ.sameFace_iff _ _).mp h)
    hedges := fun c hc e he => by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, heq⟩ := hmc c0 hc0
      rw [heq] at he ⊢
      exact out.hedges c0 hc0 e he
    hcov := fun e he => by
      obtain ⟨i, hei, huniq⟩ := out.hcov e he
      have hi' : i.1 < outerCells'.length := by simp [outerCells']
      obtain ⟨_, heqi⟩ := hmc _ (List.getElem_mem i.2)
      refine ⟨⟨i.1, hi'⟩, ?_, fun i' hi'e => ?_⟩
      · change e ∈ (outerCells'[i.1]'hi').edges
        rw [List.getElem_map, heqi]; exact hei
      · have hi'0 : i'.1 < out.outerCells.length := by simpa [outerCells'] using i'.2
        obtain ⟨_, heqi'⟩ := hmc _ (List.getElem_mem hi'0)
        have h1 : e ∈ (out.outerCells[i'.1]'hi'0).edges := by
          have : outerCells'[i'] = mapCell (out.outerCells[i'.1]'hi'0) := List.getElem_map _
          rwa [this, heqi'] at hi'e
        have hu := huniq ⟨i'.1, hi'0⟩ h1
        exact Fin.ext (Fin.mk.inj hu)
    hverts := fun v hv => by
      rcases out.hverts v hv with hn | ⟨c0, hc0, hvc⟩
      · exact Or.inl ((φ.isNode_iff v).mpr hn)
      · obtain ⟨_, heq⟩ := hmc c0 hc0
        exact Or.inr ⟨mapCell c0, List.mem_map_of_mem hc0, by rw [heq]; exact hvc⟩
    hnode_port := fun c hc v hvc hnv => by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, heq⟩ := hmc c0 hc0
      rw [heq] at hvc ⊢
      exact out.hnode_port c0 hc0 v hvc ((φ.isNode_iff v).mp hnv)
    hshared := fun i j hij v hvi hvj => by
      have hi0 : i.1 < out.outerCells.length := by simpa [outerCells'] using i.2
      have hj0 : j.1 < out.outerCells.length := by simpa [outerCells'] using j.2
      obtain ⟨_, heqi⟩ := hmc _ (List.getElem_mem hi0)
      obtain ⟨_, heqj⟩ := hmc _ (List.getElem_mem hj0)
      have hgi : outerCells'[i] = mapCell (out.outerCells[i.1]'hi0) := List.getElem_map _
      have hgj : outerCells'[j] = mapCell (out.outerCells[j.1]'hj0) := List.getElem_map _
      rw [hgi, heqi] at hvi; rw [hgj, heqj] at hvj
      exact (φ.isNode_iff v).mpr (out.hshared ⟨i.1, hi0⟩ ⟨j.1, hj0⟩
        (fun h' => hij (Fin.ext (Fin.mk.inj h'))) v hvi hvj)
    hnode_iff := fun v hv => (φ.isNode_iff v).trans (out.hnode_iff v hv)
    hrings := fun r_next hr => by
      obtain ⟨Γ_r_out, hmiss, hsep, hout_r, hin_r, hcells_r⟩ := out.hrings r_next hr
      refine ⟨Γ_r_out.map φ.e, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        exact ⟨fun h => (hmiss c0 hc0).1 ((φ.sameFace_iff _ _).mp h),
          fun h => (hmiss c0 hc0).2 ((φ.sameFace_iff _ _).mp (by rwa [← φ.map_t2]))⟩
      · exact fun h => hsep ((φ.sameFaceSide_iff _ _ _).mp h)
      · intro z hzs v hlv
        have hzs0 := (φ.sameFaceSide_iff _ (φ.e.symm z) out.outer_out).mp (by simpa [NodeMapIso.e] using hzs)
        have hlv0 : out.M_out.lab (φ.e.symm z) = some v := by
          rw [← φ.map_lab, Equiv.apply_symm_apply]; exact hlv
        exact hout_r (φ.e.symm z) hzs0 v hlv0
      · intro z hzs v hlv
        have hzs0 : ¬ out.M_out.SameFaceSide Γ_r_out (φ.e.symm z) out.outer_out :=
          fun h => hzs (by simpa [NodeMapIso.e] using (φ.sameFaceSide_iff _ (φ.e.symm z) out.outer_out).mpr h)
        have hlv0 : out.M_out.lab (φ.e.symm z) = some v := by
          rw [← φ.map_lab, Equiv.apply_symm_apply]; exact hlv
        exact hin_r (φ.e.symm z) hzs0 v hlv0
      · intro k hf hnot
        have hk0 : k.1 < out.outerCells.length := by simpa [outerCells'] using k.2
        obtain ⟨hfk, heqk⟩ := hmc _ (List.getElem_mem hk0)
        have hgk : outerCells'[k] = mapCell (out.outerCells[k.1]'hk0) := List.getElem_map _
        have hfeq : (⟨outerCells'[k].face, hf⟩ : Fin M_out'.F) = φ.e ⟨(out.outerCells[k.1]'hk0).face, hfk⟩ :=
          Fin.ext ((congrArg Cell.face hgk).trans (congrArg Cell.face heqk))
        have hnot0 : ¬ out.M_out.SameFaceSide Γ_r_out ⟨(out.outerCells[k.1]'hk0).face, hfk⟩ out.outer_out :=
          fun h => hnot (hfeq ▸ (φ.sameFaceSide_iff _ _ _).mpr h)
        have hres := hcells_r ⟨k.1, hk0⟩ hfk hnot0
        rw [hgk, heqk]; exact hres }

public theorem buildOuterAnnulus_data {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab = Ω_g.map some) :
    Nonempty (OuterAnnulusData T hR arcChoice hN g Ω_g) := by
  obtain ⟨M_out, outer_out, hole_out, outerCells, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18⟩ := buildOuterAnnulus T hR hCyl arcChoice hN g Ω_g hΩ_labs
  exact ⟨⟨M_out, outer_out, hole_out, outerCells, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18⟩⟩

/-! ## 3. Inner society `S_g` and cylindrical rendition `R_g` -/

public structure InnerSocData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ) where
  hΓ_cyc : T.map.IsCycle (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
  hΓ_sep : T.SeparatesCenter (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
  S_g : Society
  hS_g : S_g.IsValid
  emb : SocietyEmbed S_g S.graph
    (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts
    (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).edges Ω_g
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  hv_left : ∀ u < S_g.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts,
    emb.vEmb (vInv v) = v ∧ vInv v < S_g.graph.n
  he_left : ∀ i < S_g.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).edges,
    emb.eEmb (eInv e) = e ∧ eInv e < S_g.graph.m
  R_g : Rendition
  hR_g : R_g.IsRendition S_g
  hCyl_g : R_g.IsCylindrical
  hRg_center : R_g.center = 0
  castIn : Fin (T.map.toMap.splitSide T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).F → Fin R_g.map.F
  castOut : Fin R_g.map.F → Fin (T.map.toMap.splitSide T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).F
  hcast_left_inv : ∀ z, castOut (castIn z) = z
  hcast_right_inv : ∀ z, castIn (castOut z) = z
  hcast_t0 : ∀ z, R_g.map.t0 (castIn z) = castIn ((T.map.toMap.splitSide T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).t0 z)
  hcast_t2 : ∀ z, R_g.map.t2 (castIn z) = castIn ((T.map.toMap.splitSide T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).t2 z)
  hcast_lab : ∀ z, R_g.map.lab (castIn z) = (T.map.lab (T.map.toMap.splitOut T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag z)).map vInv
  hcast_sf : ∀ a b, R_g.map.SameFace (castIn a) (castIn b) ↔ (T.map.toMap.splitSide T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).SameFace a b
  hcast_se : ∀ a b, R_g.map.SameEdge (castIn a) (castIn b) ↔ (T.map.toMap.splitSide T.valid.1 T.sphere
    (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).SameEdge a b
  hcast_sfs : ∀ L a b, R_g.map.SameFaceSide (L.map castIn) (castIn a) (castIn b) ↔
    (T.map.toMap.splitSide T.valid.1 T.sphere
      (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).SameFaceSide L a b
  hRg_outer : R_g.outer =
    (castIn (T.map.toMap.splitBdryFlag T.valid.1 T.sphere
      (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag)).1
  origIdx : Fin R_g.cells.length → Fin R.cells.length
  horig_inj : Function.Injective origIdx
  horig_disk : ∀ k, T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
    (T.shrunkFace arcChoice (origIdx k))
  horig_surj : ∀ i : Fin R.cells.length,
    T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) (T.shrunkFace arcChoice i) →
    ∃ k, origIdx k = i
  horig_zero : ∀ h0 : 0 < R_g.cells.length, (origIdx ⟨0, h0⟩).1 = R.center
  horig_ne_ctr : ∀ k, k.1 ≠ 0 → (origIdx k).1 ≠ R.center
  hcell_face : ∀ k, R_g.cells[k].face =
    (castIn (T.map.toMap.splitIn T.valid.1 T.sphere
      (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag
      (T.shrunkFace arcChoice (origIdx k)) (Or.inl (horig_disk k)))).1
  hcell_ports : ∀ k, R_g.cells[k].ports = R.cells[origIdx k].ports.map vInv
  hcell_verts : ∀ k, R_g.cells[k].verts = R.cells[origIdx k].verts.map vInv
  hcell_edges : ∀ k, R_g.cells[k].edges = R.cells[origIdx k].edges.map eInv
  hMin_node_in : ∀ v, (T.map.splitSide T.valid T.sphere
      (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag).IsNode v →
    v ∈ (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts

/-- Build `InnerSocData` from any inner society compaction `(S_g, emb, vInv, eInv)` and any
inner peeled map `M_in'` isomorphic to `T.map.splitSide ... T.centerFlag` (such as P1's
`compactSocietyDet` and `cropInnerMapDet`). -/
public noncomputable def buildInnerSoc_of_parts {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab = Ω_g.map some)
    (S_g : Society) (hS_g : S_g.IsValid)
    (emb : SocietyEmbed S_g S.graph
      (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts
      (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).edges Ω_g)
    (vInv eInv : ℕ → ℕ)
    (hv_left : ∀ u < S_g.graph.n, vInv (emb.vEmb u) = u)
    (hv_right : ∀ v ∈ (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).verts,
      emb.vEmb (vInv v) = v ∧ vInv v < S_g.graph.n)
    (he_left : ∀ i < S_g.graph.m, eInv (emb.eEmb i) = i)
    (he_right : ∀ e ∈ (T.innerSubgraph arcChoice (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))).edges,
      emb.eEmb (eInv e) = e ∧ eInv e < S_g.graph.m)
    (hΓ_cyc : T.map.IsCycle (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))))
    {M_in' : NodeMap}
    (φ_in : NodeMapIso (T.map.splitSide T.valid T.sphere
      (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) hΓ_cyc T.centerFlag) M_in') :
    InnerSocData T hR arcChoice hN g Ω_g := by
  classical
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  have hΓ_sep : T.SeparatesCenter Γ_g := (onDiskSide_or_onOuterSide_posTrace T hR hN g).2.1
  let I_g := T.innerSubgraph arcChoice Γ_g
  let M_in := T.map.splitSide T.valid T.sphere Γ_g hΓ_cyc T.centerFlag
  have hMin_val : M_in.IsValid := NodeMap.splitSide_isValid T.valid T.sphere hΓ_cyc
  have hMin_chi : M_in.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two T.valid T.sphere hΓ_cyc
  let f_in_bdry : Fin M_in.F := T.map.toMap.splitBdryFlag T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
  have hctr_in : T.onDiskSide Γ_g T.centerFlag := Relation.EqvGen.refl _
  let ctrIdx : Fin R.cells.length := ⟨R.center, hCyl.1⟩
  let otherInnerIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter fun i =>
      decide (i.1 ≠ R.center ∧ T.onDiskSide Γ_g (T.shrunkFace arcChoice i))
  let innerIdxs : List (Fin R.cells.length) := ctrIdx :: otherInnerIdxs
  have hinnerIdxs_nd : innerIdxs.Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h => by simp [otherInnerIdxs, ctrIdx] at h, (List.nodup_finRange _).filter _⟩
  have hinnerIdxs_mem : ∀ i : Fin R.cells.length, i ∈ innerIdxs ↔ T.onDiskSide Γ_g (T.shrunkFace arcChoice i) := by
    intro i; simp only [innerIdxs, List.mem_cons, otherInnerIdxs, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨_, hd⟩)
      · simp [TracedMap.shrunkFace, ctrIdx]; exact hctr_in
      · exact hd
    · intro hd
      by_cases h : i.1 = R.center
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ⟨h, hd⟩
  let mkInCell : Fin R.cells.length → Cell := fun i =>
    if hi : T.onDiskSide Γ_g (T.shrunkFace arcChoice i) then
      Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
        (φ_in.e (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
          (T.shrunkFace arcChoice i) (Or.inl hi))).1
    else R.cells[i]
  let inCells_host : List Cell := innerIdxs.map mkInCell
  have hlen_ic : inCells_host.length = innerIdxs.length := List.length_map _
  let R_in_host : Rendition := ⟨M_in', (φ_in.e f_in_bdry).1, inCells_host, 0⟩
  have hget_ic : ∀ (k : Fin inCells_host.length),
      let i := innerIdxs[k.1]'(by simpa [inCells_host] using k.2)
      ∃ hi : T.onDiskSide Γ_g (T.shrunkFace arcChoice i),
        inCells_host[k] = Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
          (φ_in.e (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
            (T.shrunkFace arcChoice i) (Or.inl hi))).1 := by
    intro k
    have hk : k.1 < innerIdxs.length := by simpa [inCells_host] using k.2
    have hi : T.onDiskSide Γ_g (T.shrunkFace arcChoice (innerIdxs[k.1]'hk)) :=
      (hinnerIdxs_mem _).mp (List.getElem_mem hk)
    refine ⟨hi, ?_⟩
    have h1 : inCells_host[k.1]'k.2 = mkInCell (innerIdxs[k.1]'hk) := List.getElem_map _
    change inCells_host[k.1]'k.2 = _
    rw [h1]; dsimp only [mkInCell]; rw [dite_eq_left hi]
  have hmem_ic : ∀ c ∈ inCells_host, ∃ (i : Fin R.cells.length) (hi : T.onDiskSide Γ_g (T.shrunkFace arcChoice i)),
      c = Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
        (φ_in.e (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
          (T.shrunkFace arcChoice i) (Or.inl hi))).1 := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hi, heq⟩ := hget_ic ⟨k, hk⟩
    exact ⟨innerIdxs[k]'(by simpa [inCells_host] using hk), hi, heq⟩
  have hMin_node_in : ∀ v, M_in.IsNode v → v ∈ I_g.verts := by
    intro v hv
    obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hv
    rcases hz with hd | hon
    · exact Or.inr ⟨z, hlz, hd⟩
    · exact Or.inl (Or.inl (lab_onCycle_mem_trackNodes T hΓ_cyc hon hlz))
  have hR_in_host : R_in_host.IsRenditionOn S.graph I_g.verts I_g.edges Ω_g := by
    refine ⟨φ_in.isValid_of hMin_val, φ_in.eulerChar_eq.trans hMin_chi,
      fun v hv => hMin_node_in v ((φ_in.isNode_iff v).mp hv), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨(φ_in.e f_in_bdry).2, (φ_in.appearsAround_iff f_in_bdry Ω_g).mpr
        (NodeMap.splitSide_appearsAround_bdry T.valid T.sphere hΓ_cyc Ω_g
          (by have := congrArg List.length hΩ_labs; simp at this; exact this.symm) fun idx => ?_)⟩
      have hlen : Ω_g.length = Γ_g.length := by
        have := congrArg List.length hΩ_labs; simp at this; exact this.symm
      have hget := congrArg (fun l => l[idx.1]?) hΩ_labs
      have hidx_lt : idx.1 < Γ_g.length := idx.2
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hidx_lt),
        List.getElem?_eq_getElem (by rw [List.length_map, hlen]; exact hidx_lt)] at hget
      simpa [List.getElem_map] using hget
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := hmem_ic c hc
      have hcp := hR.cell_props (List.getElem_mem i.2)
      let fin_i := T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag (T.shrunkFace arcChoice i) (Or.inl hi)
      exact ⟨hcp.1, hcp.2.1, fun v hv => Or.inl (Or.inr ⟨i, hi, hv⟩), (φ_in.e fin_i).2,
        (φ_in.appearsAround_iff fin_i _).mpr
          (NodeMap.splitSide_appearsAround_inSide T.valid T.sphere hΓ_cyc hi
            (shrunkFace_appearsAround T hR hCyl arcChoice i))⟩
    · intro c hc hcf _ hsf
      obtain ⟨i, hi, rfl⟩ := hmem_ic c hc
      let fin_i : Fin M_in.F := T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag (T.shrunkFace arcChoice i) (Or.inl hi)
      have h1 : M_in.SameFace f_in_bdry fin_i := (φ_in.sameFace_iff f_in_bdry fin_i).mp hsf.symm
      exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc fin_i).mp h1
        (by dsimp only [fin_i]; rw [Map.splitOut_splitIn]; exact hi)
    · intro k₁ k₂ hne h1 h2
      obtain ⟨hi₁, heq₁⟩ := hget_ic k₁
      obtain ⟨hi₂, heq₂⟩ := hget_ic k₂
      have hk1 : k₁.1 < innerIdxs.length := hlen_ic ▸ k₁.2
      have hk2 : k₂.1 < innerIdxs.length := hlen_ic ▸ k₂.2
      have hine : innerIdxs[k₁.1]'hk1 ≠ innerIdxs[k₂.1]'hk2 := fun h =>
        hne (Fin.ext ((List.Nodup.getElem_inj_iff hinnerIdxs_nd).mp h))
      have hf1 : (⟨inCells_host[k₁].face, h1⟩ : Fin M_in'.F) =
          φ_in.e (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
            (T.shrunkFace arcChoice (innerIdxs[k₁.1]'hk1)) (Or.inl hi₁)) :=
        Fin.ext (congrArg Cell.face heq₁)
      have hf2 : (⟨inCells_host[k₂].face, h2⟩ : Fin M_in'.F) =
          φ_in.e (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
            (T.shrunkFace arcChoice (innerIdxs[k₂.1]'hk2)) (Or.inl hi₂)) :=
        Fin.ext (congrArg Cell.face heq₂)
      change ¬ M_in'.SameFace ⟨inCells_host[k₁].face, h1⟩ ⟨inCells_host[k₂].face, h2⟩
      rw [hf1, hf2]
      intro hsf
      have hsf_in := (φ_in.sameFace_iff _ _).mp hsf
      have hsf0 := (Map.splitSide_sameFace_inSide T.valid.1 T.sphere hΓ_cyc
        (by rw [Map.splitOut_splitIn]; exact hi₁)).mp hsf_in
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf0
      exact shrunkFace_disj T arcChoice hine hsf0
    · intro c hc e he
      obtain ⟨i, hi, rfl⟩ := hmem_ic c hc
      obtain ⟨hlt, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) he
      exact ⟨hlt, ⟨i, hi, he⟩, h1, h2⟩
    · rintro e ⟨i, hi, he⟩
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((hinnerIdxs_mem i).mpr hi)
      have hk' : k < inCells_host.length := by simpa [inCells_host] using hk
      obtain ⟨_, heq⟩ := hget_ic ⟨k, hk'⟩
      refine ⟨⟨k, hk'⟩, ?_, ?_⟩
      · change e ∈ inCells_host[(⟨k, hk'⟩ : Fin inCells_host.length)].edges
        rw [heq]; simpa [hki] using he
      · intro k' he'
        obtain ⟨_, heq'⟩ := hget_ic k'
        change e ∈ inCells_host[k'].edges at he'
        rw [heq'] at he'
        have hk'_lt : k'.1 < innerIdxs.length := hlen_ic ▸ k'.2
        have hlt := (hR.edge_ends_in_cell (List.getElem_mem i.2) he).1
        have heq_idx : innerIdxs[k'.1]'hk'_lt = i :=
          (Rendition.cellOfEdge_unique hR hlt he').trans (Rendition.cellOfEdge_unique hR hlt he).symm
        exact Fin.ext ((List.Nodup.getElem_inj_iff hinnerIdxs_nd).mp (heq_idx.trans hki.symm))
    · rintro v ((⟨c, hc, hlc⟩ | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzd⟩)
      · left; exact (φ_in.isNode_iff v).mpr
          ((NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr
            ⟨c, Or.inr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩, hlc⟩)
      · right
        obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((hinnerIdxs_mem i).mpr hi)
        have hk' : k < inCells_host.length := by simpa [inCells_host] using hk
        obtain ⟨_, heq⟩ := hget_ic ⟨k, hk'⟩
        refine ⟨inCells_host[k]'hk', List.getElem_mem hk', ?_⟩
        change v ∈ inCells_host[(⟨k, hk'⟩ : Fin inCells_host.length)].verts
        rw [heq]; simpa [hki] using hvi
      · left; exact (φ_in.isNode_iff v).mpr
          ((NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzd, hlz⟩)
    · intro c hc v hv hn
      obtain ⟨i, hi, rfl⟩ := hmem_ic c hc
      obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp ((φ_in.isNode_iff v).mp hn)
      exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv ((T.isNode_iff v).mp ⟨z, hlz⟩)
    · intro k₁ k₂ hne v hv1 hv2
      obtain ⟨hi₁, heq₁⟩ := hget_ic k₁
      obtain ⟨hi₂, heq₂⟩ := hget_ic k₂
      change v ∈ inCells_host[k₁].verts at hv1; change v ∈ inCells_host[k₂].verts at hv2
      rw [heq₁] at hv1; rw [heq₂] at hv2
      have hk1 : k₁.1 < innerIdxs.length := hlen_ic ▸ k₁.2
      have hk2 : k₂.1 < innerIdxs.length := hlen_ic ▸ k₂.2
      have hine : innerIdxs[k₁.1]'hk1 ≠ innerIdxs[k₂.1]'hk2 := fun h =>
        hne (Fin.ext ((List.Nodup.getElem_inj_iff hinnerIdxs_nd).mp h))
      have hnv : R.map.IsNode v := hR.shared_vert_is_node hine hv1 hv2
      have hv_port : v ∈ R.cells[innerIdxs[k₁.1]'hk1].ports :=
        hR.node_in_cell_is_port (List.getElem_mem _) hv1 hnv
      obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice (innerIdxs[k₁.1]'hk1) hv_port
      have hz_disk : T.onDiskSide Γ_g z :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hi₁
      exact (φ_in.isNode_iff v).mpr
        ((NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hz_disk, hlz⟩)
  let R_g : Rendition := R_in_host.relabel vInv eInv
  have hR_g : R_g.IsRendition S_g :=
    Rendition.relabel_pullback_isRendition emb hS_g hv_left hv_right he_right hR_in_host
  have hlen_Rg : R_g.cells.length = innerIdxs.length := by
    simp [R_g, Rendition.relabel, R_in_host, inCells_host]
  let origIdx (k : Fin R_g.cells.length) : Fin R.cells.length := innerIdxs[k.1]'(hlen_Rg ▸ k.2)
  have horig_disk : ∀ k, T.onDiskSide Γ_g (T.shrunkFace arcChoice (origIdx k)) :=
    fun k => (hinnerIdxs_mem _).mp (List.getElem_mem (hlen_Rg ▸ k.2))
  have horig_ne_ctr : ∀ k : Fin R_g.cells.length, k.1 ≠ 0 → (origIdx k).1 ≠ R.center := by
    intro k hk0
    cases mk : k.1 with
    | zero => exact (hk0 mk).elim
    | succ m =>
      have hk_lt : k.1 < innerIdxs.length := hlen_Rg ▸ k.2
      rw [mk] at hk_lt
      have hm : m < otherInnerIdxs.length := Nat.lt_of_succ_lt_succ hk_lt
      have hmem := List.getElem_mem hm
      have hfilt : otherInnerIdxs[m]'hm ∈ otherInnerIdxs := hmem
      simp only [otherInnerIdxs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hfilt
      have hval : origIdx k = otherInnerIdxs[m]'hm := by
        simp only [origIdx, innerIdxs, mk, List.getElem_cons_succ]
      rw [hval]; exact hfilt.1
  have hcell_eq : ∀ k : Fin R_g.cells.length,
      R_g.cells[k] = Cell.mk (R.cells[origIdx k].ports.map vInv)
        (R.cells[origIdx k].verts.map vInv) (R.cells[origIdx k].edges.map eInv)
        (φ_in.e (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.centerFlag
          (T.shrunkFace arcChoice (origIdx k)) (Or.inl (horig_disk k)))).1 := by
    intro k
    have hk_in : k.1 < inCells_host.length := by simpa [inCells_host] using hlen_Rg ▸ k.2
    obtain ⟨hi, heq⟩ := hget_ic ⟨k.1, hk_in⟩
    have h1 : R_g.cells[k.1]'k.2 = Cell.mk ((inCells_host[k.1]'hk_in).ports.map vInv)
      ((inCells_host[k.1]'hk_in).verts.map vInv) ((inCells_host[k.1]'hk_in).edges.map eInv)
      (inCells_host[k.1]'hk_in).face := List.getElem_map _
    change R_g.cells[k.1]'k.2 = _
    rw [h1]
    have h2 : inCells_host[k.1]'hk_in = inCells_host[(⟨k.1, hk_in⟩ : Fin inCells_host.length)] := rfl
    rw [h2, heq]
  have hCyl_g : R_g.IsCylindrical := by
    refine ⟨by simp [R_g, Rendition.relabel, R_in_host, inCells_host, innerIdxs], fun k hk0 => ?_⟩
    rw [hcell_eq k]; dsimp only; rw [List.length_map]
    exact hCyl.2 (origIdx k) (horig_ne_ctr k hk0)
  exact {
    hΓ_cyc := hΓ_cyc, hΓ_sep := hΓ_sep, S_g := S_g, hS_g := hS_g, emb := emb,
    vInv := vInv, eInv := eInv, hv_left := hv_left, hv_right := hv_right,
    he_left := he_left, he_right := he_right, R_g := R_g, hR_g := hR_g, hCyl_g := hCyl_g,
    hRg_center := rfl,
    castIn := φ_in.e, castOut := φ_in.e.symm,
    hcast_left_inv := fun z => Equiv.symm_apply_apply φ_in.e z,
    hcast_right_inv := fun z => Equiv.apply_symm_apply φ_in.e z,
    hcast_t0 := fun z => φ_in.map_t0 z,
    hcast_t2 := fun z => φ_in.map_t2 z,
    hcast_lab := fun z => congrArg (Option.map vInv) (φ_in.map_lab z),
    hcast_sf := fun a b => φ_in.sameFace_iff a b,
    hcast_se := fun a b => φ_in.sameEdge_iff a b,
    hcast_sfs := fun L a b => φ_in.sameFaceSide_iff L a b,
    hRg_outer := rfl,
    origIdx := origIdx,
    horig_inj := fun k₁ k₂ h => Fin.ext ((List.Nodup.getElem_inj_iff hinnerIdxs_nd).mp h),
    horig_disk := horig_disk,
    horig_surj := fun i hi => by
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((hinnerIdxs_mem i).mpr hi)
      exact ⟨⟨k, hlen_Rg.symm ▸ hk⟩, hki⟩,
    horig_zero := fun _ => rfl,
    horig_ne_ctr := horig_ne_ctr,
    hcell_face := fun k => congrArg Cell.face (hcell_eq k),
    hcell_ports := fun k => congrArg Cell.ports (hcell_eq k),
    hcell_verts := fun k => congrArg Cell.verts (hcell_eq k),
    hcell_edges := fun k => congrArg Cell.edges (hcell_eq k),
    hMin_node_in := hMin_node_in }

private noncomputable def buildInnerSoc {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab = Ω_g.map some)
    (hΩ_nd : Ω_g.Nodup)
    (hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))) :
    InnerSocData T hR arcChoice hN g Ω_g :=
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  have hΓ_cyc : T.map.IsCycle Γ_g := (onDiskSide_or_onOuterSide_posTrace T hR hN g).1
  have hΓ_sep : T.SeparatesCenter Γ_g := (onDiskSide_or_onOuterSide_posTrace T hR hN g).2.1
  have hI_sub := (T.inner_outer_partition hR hCyl arcChoice hΓ_cyc hΓ_sep).1
  let I_g := T.innerSubgraph arcChoice Γ_g
  have hΩ_in_I : ∀ v ∈ Ω_g, v ∈ I_g.verts := fun v hv => Or.inl (Or.inl ((hΩ_track v).mp hv))
  let socBundle := Subgraph.toSocietyEmbed S.graph I_g hI_sub Ω_g hΩ_nd hΩ_in_I
  buildInnerSoc_of_parts T hR hCyl arcChoice hN g Ω_g hΩ_labs
    socBundle.1 socBundle.2.2.2.1 socBundle.2.1 socBundle.2.2.1.1 socBundle.2.2.1.2
    socBundle.2.2.2.2.1 socBundle.2.2.2.2.2.1 socBundle.2.2.2.2.2.2.1 socBundle.2.2.2.2.2.2.2
    hΓ_cyc (NodeMapIso.refl _)

/-! ## 4. Inner traced map `T_g` (refining only boundary 2-terminal cells) -/

public structure InnerTracedData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g) where
  T_g : TracedMap D.S_g D.R_g
  arcChoice_g : Fin D.R_g.cells.length → Bool
  toMg : ∀ z : Fin T.map.F,
    T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) z → Fin T_g.map.F
  hlab_toMg : ∀ z hz, T_g.map.lab (toMg z hz) = (T.map.lab z).map D.vInv
  hse_toMg : ∀ a ha b hb, T_g.map.SameEdge (toMg a ha) (toMg b hb) ↔ T.map.SameEdge a b
  ht2_toMg : ∀ z hz hz2, T_g.map.t2 (toMg z hz) = toMg (T.map.t2 z) hz2
  hctr_toMg : T_g.centerFlag = toMg T.centerFlag (Relation.EqvGen.refl _)
  hchord_nonbdry : ∀ (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0),
    (R.cells[D.origIdx k].ports.length ≠ 2 ∨
      (T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
        (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA ∧
       T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
        (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB)) →
    ∀ a b, D.emb.vEmb a ∈ R.cells[D.origIdx k].ports →
      D.emb.vEmb b ∈ R.cells[D.origIdx k].ports → D.emb.vEmb a ≠ D.emb.vEmb b →
      ∀ hch_d : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
        ((T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).chord (D.emb.vEmb a) (D.emb.vEmb b)),
      (T_g.cellData k (D.hRg_center.symm ▸ hk0)).chord a b =
        toMg ((T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).chord (D.emb.vEmb a) (D.emb.vEmb b)) hch_d
  hsfs_in : ∀ (Γ_old : List (Fin T.map.F))
    (hΓ_in : ∀ c ∈ Γ_old,
      T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) c ∧
      T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) (T.map.t2 c)),
    let Γ_g' := Γ_old.pmap (fun c hc => toMg c (hΓ_in c hc).1) (fun _ h => h)
    (∀ a b ha hb, T_g.map.SameFaceSide Γ_g' (toMg a ha) (toMg b hb) ↔ T.map.SameFaceSide Γ_old a b) ∧
    (∀ k : Fin D.R_g.cells.length,
      T_g.map.SameFaceSide Γ_g' (T_g.shrunkFace arcChoice_g k)
        (toMg (T.shrunkFace arcChoice (D.origIdx k)) (D.horig_disk k))) ∧
    (∀ z : Fin T.map.F, ∀ hz : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) z,
      T.map.OnCycle (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) z →
      ¬ T.map.OnCycle Γ_old z →
      ¬ T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) (T.map.t2 z) →
      T_g.onOuterSide Γ_g' (toMg z hz))
  hflag_old_disk : ∀ (z0 : Fin D.R_g.map.F),
    let w := T.map.toMap.splitOut T.valid.1 T.sphere
      (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag (D.castOut z0)
    (∀ hw : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) w,
      (⟨z0.1, Nat.lt_of_lt_of_le z0.2 T_g.hF⟩ : Fin T_g.map.F) = toMg w hw) ∧
    (¬ T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) w →
      T_g.map.SameFace T_g.outerFlag ⟨z0.1, Nat.lt_of_lt_of_le z0.2 T_g.hF⟩)

private noncomputable def buildNonBdryCellRef {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g)
    (M_g : NodeMap) (hFg : D.R_g.map.F ≤ M_g.F)
    (toMg : ∀ z : Fin T.map.F,
      T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) z → Fin M_g.F)
    (htoMg_def : ∀ z hz, toMg z hz =
      ⟨(D.castIn (T.map.toMap.splitIn T.valid.1 T.sphere
        (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag z (Or.inl hz))).1,
       Nat.lt_of_lt_of_le (D.castIn _).2 hFg⟩)
    (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0)
    (hAB : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
        (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA ∧
      T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
        (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB)
    (hlab_toMg : ∀ z hz, M_g.lab (toMg z hz) = (T.map.lab z).map D.vInv)
    (ht0_toMg : ∀ z hz hz0, M_g.t0 (toMg z hz) = toMg (T.map.t0 z) hz0)
    (ht2_toMg : ∀ z hz hz2, M_g.t2 (toMg z hz) = toMg (T.map.t2 z) hz2)
    (ht2_lift : ∀ z : Fin D.R_g.map.F,
      M_g.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hFg⟩ = ⟨(D.R_g.map.t2 z).1, Nat.lt_of_lt_of_le (D.R_g.map.t2 z).2 hFg⟩)
    (hse_toMg : ∀ a ha b hb, M_g.SameEdge (toMg a ha) (toMg b hb) ↔ T.map.SameEdge a b)
    (huntA : (∀ v : Fin D.R_g.map.F,
        M_g.SameFace (toMg (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA hAB.1)
          ⟨v.1, Nat.lt_of_lt_of_le v.2 hFg⟩ ↔
        D.R_g.map.SameFace (D.castIn (T.map.toMap.splitIn T.valid.1 T.sphere
          (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag
          (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA (Or.inl hAB.1))) v) ∧
      ∀ z : Fin M_g.F,
        M_g.SameFace (toMg (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA hAB.1) z →
        ∃ v : Fin D.R_g.map.F, z = ⟨v.1, Nat.lt_of_lt_of_le v.2 hFg⟩ ∧
          D.R_g.map.SameFace (D.castIn (T.map.toMap.splitIn T.valid.1 T.sphere
            (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag
            (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA (Or.inl hAB.1))) v)
    (huntB : ∀ v : Fin D.R_g.map.F,
      M_g.SameFace (toMg (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB hAB.2)
        ⟨v.1, Nat.lt_of_lt_of_le v.2 hFg⟩ ↔
      D.R_g.map.SameFace (D.castIn (T.map.toMap.splitIn T.valid.1 T.sphere
        (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag
        (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB (Or.inl hAB.2))) v) :
    CellRefinement M_g D.R_g.cells[k] := by
  classical
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  let I_g := T.innerSubgraph arcChoice Γ_g
  let M_in : Map := T.map.toMap.splitSide T.valid.1 T.sphere (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag
  let f_in_bdry : Fin M_in.F := T.map.toMap.splitBdryFlag T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag
  let liftM (z : Fin D.R_g.map.F) : Fin M_g.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hFg⟩
  let i := D.origIdx k
  let hi := D.horig_ne_ctr k hk0
  let cr := T.cellData i hi
  have hports_len : D.R_g.cells[k].ports.length = R.cells[i].ports.length := by
    rw [D.hcell_ports k, List.length_map]
  have hport_mem_iff : ∀ u, u ∈ D.R_g.cells[k].ports ↔ ∃ v ∈ R.cells[i].ports, D.vInv v = u := fun u => by
    rw [D.hcell_ports k, List.mem_map]
  have hport_emb : ∀ u ∈ D.R_g.cells[k].ports, D.emb.vEmb u ∈ R.cells[i].ports := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := (hport_mem_iff u).mp hu
    have hvI : v ∈ I_g.verts := Or.inl (Or.inr ⟨i, D.horig_disk k, (hR.cell_props (List.getElem_mem i.2)).2.1 v hv⟩)
    rwa [(D.hv_right v hvI).1]
  have hch_disk : ∀ a ∈ R.cells[i].ports, ∀ b ∈ R.cells[i].ports, a ≠ b → T.onDiskSide Γ_g (cr.chord a b) :=
    fun a ha b hb hab =>
      Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (cr.chord_sameFace_faceA a ha b hb hab)).mono
        fun _ _ hf => Or.inl hf) hAB.1
  have hsfA : ∀ b hb, M_g.SameFace (toMg cr.faceA hAB.1) (toMg b hb) ↔ T.map.SameFace cr.faceA b := fun b hb => by
    rw [htoMg_def b hb]
    refine (huntA.1 _).trans ((D.hcast_sf _ _).trans ?_)
    rw [Map.splitSide_sameFace_inSide T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitOut_splitIn]; exact hAB.1),
      Map.splitOut_splitIn, Map.splitOut_splitIn]
  have hsfB : ∀ b hb, M_g.SameFace (toMg cr.faceB hAB.2) (toMg b hb) ↔ T.map.SameFace cr.faceB b := fun b hb => by
    rw [htoMg_def b hb]
    refine (huntB _).trans ((D.hcast_sf _ _).trans ?_)
    rw [Map.splitSide_sameFace_inSide T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitOut_splitIn]; exact hAB.2),
      Map.splitOut_splitIn, Map.splitOut_splitIn]
  exact
    { faceA := toMg cr.faceA hAB.1
      faceB := toMg cr.faceB hAB.2
      chord := fun a b =>
        if h : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b then
          toMg (cr.chord (D.emb.vEmb a) (D.emb.vEmb b)) (hch_disk _ h.1 _ h.2.1 h.2.2)
        else toMg cr.faceA hAB.1
      faceB_eq_of_ne_two := fun hne2 => by
        have hEq := cr.faceB_eq_of_ne_two (hports_len ▸ hne2)
        rw [htoMg_def, htoMg_def]
        exact congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
          (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hEq))
      faceA_ne_faceB_of_two := fun h2 => by
        rw [hsfA cr.faceB hAB.2]
        exact cr.faceA_ne_faceB_of_two (hports_len ▸ h2)
      port_in_faceA := fun u hu => by
        have hv := hport_emb u hu
        have hu_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 u ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 u hu)
        obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceA (D.emb.vEmb u) hv
        have hz_d : T.onDiskSide Γ_g z :=
          Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hAB.1
        exact ⟨toMg z hz_d, ((hsfA z hz_d).mpr hzf.symm).symm,
          by rw [hlab_toMg z hz_d, hlz, Option.map_some, D.hv_left u hu_lt]⟩
      port_in_faceB := fun u hu => by
        have hv := hport_emb u hu
        have hu_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 u ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 u hu)
        obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceB (D.emb.vEmb u) hv
        have hz_d : T.onDiskSide Γ_g z :=
          Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hAB.2
        exact ⟨toMg z hz_d, ((hsfB z hz_d).mpr hzf.symm).symm,
          by rw [hlab_toMg z hz_d, hlz, Option.map_some, D.hv_left u hu_lt]⟩
      chord_lab := fun a ha b hb hab => by
        have ha_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a ha)
        have hb_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b hb)
        have hcond : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨hport_emb a ha, hport_emb b hb, fun h => hab (D.emb.hv_inj ha_lt hb_lt h)⟩
        have hcl := cr.chord_lab _ hcond.1 _ hcond.2.1 hcond.2.2
        have ht0_d : T.onDiskSide Γ_g (T.map.t0 (cr.chord (D.emb.vEmb a) (D.emb.vEmb b))) :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
            (hch_disk _ hcond.1 _ hcond.2.1 hcond.2.2)
        have heq_ch : (if h : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b then
            toMg (cr.chord (D.emb.vEmb a) (D.emb.vEmb b)) (hch_disk _ h.1 _ h.2.1 h.2.2)
            else toMg cr.faceA hAB.1) = toMg (cr.chord (D.emb.vEmb a) (D.emb.vEmb b)) (hch_disk _ hcond.1 _ hcond.2.1 hcond.2.2) :=
          dite_eq_left hcond
        rw [heq_ch]
        exact ⟨by rw [hlab_toMg, hcl.1, Option.map_some, D.hv_left a ha_lt],
          by rw [ht0_toMg _ _ ht0_d, hlab_toMg, hcl.2, Option.map_some, D.hv_left b hb_lt]⟩
      chord_t0 := fun a ha b hb hab => by
        have ha_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a ha)
        have hb_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b hb)
        have hc1 : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨hport_emb a ha, hport_emb b hb, fun h => hab (D.emb.hv_inj ha_lt hb_lt h)⟩
        have hc2 : D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ≠ D.emb.vEmb a :=
          ⟨hc1.2.1, hc1.1, hc1.2.2.symm⟩
        rw [dite_eq_left hc1, dite_eq_left hc2]
        have ht0_d : T.onDiskSide Γ_g (T.map.t0 (cr.chord (D.emb.vEmb a) (D.emb.vEmb b))) :=
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
            (hch_disk _ hc1.1 _ hc1.2.1 hc1.2.2)
        rw [ht0_toMg _ _ ht0_d, htoMg_def, htoMg_def]
        exact congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
          (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact cr.chord_t0 _ hc1.1 _ hc1.2.1 hc1.2.2))
      chord_sameFace_faceA := fun a ha b hb hab => by
        have ha_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a ha)
        have hb_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b hb)
        have hc1 : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨hport_emb a ha, hport_emb b hb, fun h => hab (D.emb.hv_inj ha_lt hb_lt h)⟩
        rw [dite_eq_left hc1]
        exact ((hsfA _ _).mpr (cr.chord_sameFace_faceA _ hc1.1 _ hc1.2.1 hc1.2.2).symm).symm
      chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
        have ha_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a ha)
        have hb_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b hb)
        have hc1 : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨hport_emb a ha, hport_emb b hb, fun h => hab (D.emb.hv_inj ha_lt hb_lt h)⟩
        rw [dite_eq_left hc1]
        have ht2_fB := cr.chord_t2_faceB_of_two (hports_len ▸ h2) _ hc1.1 _ hc1.2.1 hc1.2.2
        have ht2_d : T.onDiskSide Γ_g (T.map.t2 (cr.chord (D.emb.vEmb a) (D.emb.vEmb b))) :=
          Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp ht2_fB).mono fun _ _ hf => Or.inl hf) hAB.2
        rw [ht2_toMg _ _ ht2_d]
        exact ((hsfB _ _).mpr ht2_fB.symm).symm
      chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
        have ha_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a ha)
        have hb_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b hb)
        have ha'_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a' ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a' ha')
        have hb'_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b' ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b' hb')
        have hc1 : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨hport_emb a ha, hport_emb b hb, fun h => hab (D.emb.hv_inj ha_lt hb_lt h)⟩
        have hc2 : D.emb.vEmb a' ∈ R.cells[i].ports ∧ D.emb.vEmb b' ∈ R.cells[i].ports ∧ D.emb.vEmb a' ≠ D.emb.vEmb b' :=
          ⟨hport_emb a' ha', hport_emb b' hb', fun h => hab' (D.emb.hv_inj ha'_lt hb'_lt h)⟩
        rw [dite_eq_left hc1, dite_eq_left hc2, hse_toMg, cr.chord_sameEdge_iff _ hc1.1 _ hc1.2.1 hc1.2.2 _ hc2.1 _ hc2.2.1 hc2.2.2]
        exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨D.emb.hv_inj ha_lt ha'_lt h1, D.emb.hv_inj hb_lt hb'_lt h2⟩)
            (fun ⟨h1, h2⟩ => Or.inr ⟨D.emb.hv_inj ha_lt hb'_lt h1, D.emb.hv_inj hb_lt ha'_lt h2⟩),
          fun h => h.elim (fun ⟨rfl, rfl⟩ => Or.inl ⟨rfl, rfl⟩) (fun ⟨rfl, rfl⟩ => Or.inr ⟨rfl, rfl⟩)⟩
      tri_boundary := fun h3 z hz => by
        obtain ⟨w_rg, rfl, hw_rg⟩ := huntA.2 z hz.symm
        let w_in := D.castOut w_rg
        have hw_rg_eq : w_rg = D.castIn w_in := (D.hcast_right_inv w_rg).symm
        have hw_rg' : M_in.SameFace (T.map.toMap.splitIn T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag cr.faceA (Or.inl hAB.1)) w_in :=
          (D.hcast_sf _ _).mp (hw_rg_eq ▸ hw_rg)
        have hw_disk : T.onDiskSide Γ_g (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag w_in) := by
          by_contra hnot
          have hbd := (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc w_in).mpr hnot
          exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mp (hbd.trans hw_rg'.symm)
            (by rw [Map.splitOut_splitIn]; exact hAB.1)
        have hw_sf : T.map.SameFace (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag w_in) cr.faceA := by
          have := (Map.splitSide_sameFace_inSide T.valid.1 T.sphere D.hΓ_cyc
            (by rw [Map.splitOut_splitIn]; exact hAB.1)).mp hw_rg'
          rw [Map.splitOut_splitIn] at this; exact this.symm
        obtain ⟨a0, ha0, b0, hb0, hab0, hse0⟩ := cr.tri_boundary (hports_len ▸ h3) _ hw_sf
        have ha0I : a0 ∈ I_g.verts := Or.inl (Or.inr ⟨i, D.horig_disk k, (hR.cell_props (List.getElem_mem i.2)).2.1 a0 ha0⟩)
        have hb0I : b0 ∈ I_g.verts := Or.inl (Or.inr ⟨i, D.horig_disk k, (hR.cell_props (List.getElem_mem i.2)).2.1 b0 hb0⟩)
        have hc1 : D.emb.vEmb (D.vInv a0) ∈ R.cells[i].ports ∧ D.emb.vEmb (D.vInv b0) ∈ R.cells[i].ports ∧
            D.emb.vEmb (D.vInv a0) ≠ D.emb.vEmb (D.vInv b0) := by
          rw [(D.hv_right a0 ha0I).1, (D.hv_right b0 hb0I).1]; exact ⟨ha0, hb0, hab0⟩
        refine ⟨D.vInv a0, (hport_mem_iff _).mpr ⟨a0, ha0, rfl⟩, D.vInv b0, (hport_mem_iff _).mpr ⟨b0, hb0, rfl⟩,
          fun h => hab0 (by rw [← (D.hv_right a0 ha0I).1, ← (D.hv_right b0 hb0I).1, h]), ?_⟩
        rw [dite_eq_left hc1]
        have hw_eq : liftM w_rg = toMg (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag w_in) hw_disk := by
          rw [htoMg_def, hw_rg_eq]
          exact congrArg (fun x => liftM (D.castIn x))
            (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitOut_splitIn]))
        change M_g.SameEdge (liftM w_rg) _
        rw [hw_eq, hse_toMg]
        simpa only [(D.hv_right a0 ha0I).1, (D.hv_right b0 hb0I).1] using hse0
      tri_t2_ne := fun h3 a ha b hb hab => by
        have ha_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 a ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 a ha)
        have hb_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 b ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 b hb)
        have hc1 : D.emb.vEmb a ∈ R.cells[i].ports ∧ D.emb.vEmb b ∈ R.cells[i].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨hport_emb a ha, hport_emb b hb, fun h => hab (D.emb.hv_inj ha_lt hb_lt h)⟩
        rw [dite_eq_left hc1]
        let ch_f := cr.chord (D.emb.vEmb a) (D.emb.vEmb b)
        by_cases ht2d : T.onDiskSide Γ_g (T.map.t2 ch_f)
        · rw [ht2_toMg ch_f (hch_disk _ hc1.1 _ hc1.2.1 hc1.2.2) ht2d]
          intro hsf
          exact cr.tri_t2_ne (hports_len ▸ h3) _ hc1.1 _ hc1.2.1 hc1.2.2 (((hsfA _ ht2d).mp hsf.symm).symm)
        · intro hsf
          have ht2_l : M_g.t2 (toMg ch_f (hch_disk _ hc1.1 _ hc1.2.1 hc1.2.2)) =
              liftM (D.castIn (M_in.t2 (T.map.toMap.splitIn T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag ch_f (Or.inl (hch_disk _ hc1.1 _ hc1.2.1 hc1.2.2))))) := by
            rw [htoMg_def]
            exact (ht2_lift _).trans (congrArg liftM (D.hcast_t2 _))
          rw [ht2_l] at hsf
          have h1 := (D.hcast_sf _ _).mp ((huntA.1 _).mp hsf.symm)
          have hbd : M_in.SameFace f_in_bdry
              (M_in.t2 (T.map.toMap.splitIn T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag ch_f (Or.inl (hch_disk _ hc1.1 _ hc1.2.1 hc1.2.2)))) :=
            (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mpr
              (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn]; exact ht2d)
          exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mp (hbd.trans h1.symm)
            (by rw [Map.splitOut_splitIn]; exact hAB.1) }

private theorem cellRefinement_cast_eq {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂) (r : CellRefinement M c₁) :
    (h ▸ r).faceA = r.faceA ∧ (h ▸ r).faceB = r.faceB ∧ ∀ a b, (h ▸ r).chord a b = r.chord a b := by
  subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Indices in `D.R_g.cells` of 2-terminal boundary cells whose two sides straddle `Γ_g`. -/
public noncomputable def innerBdryKs {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g) : List (Fin D.R_g.cells.length) := by
  classical
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  exact (List.finRange D.R_g.cells.length).filter fun k =>
    if hk0 : k.1 = 0 then false
    else
      let i := D.origIdx k
      let cr := T.cellData i (D.horig_ne_ctr k hk0)
      decide (R.cells[i].ports.length = 2 ∧ ¬ (T.onDiskSide Γ_g cr.faceA ∧ T.onDiskSide Γ_g cr.faceB))

/-- Boundary 2-terminal cells of `D.R_g` to be refined when forming `T_g`. -/
@[expose] public noncomputable def innerBdryCells {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g) : List Cell :=
  (innerBdryKs T hR arcChoice hN g D).map fun k => D.R_g.cells[k]

/-- Faces of `innerBdryCells` inside `D.R_g.map`. -/
@[expose] public noncomputable def innerBdryFaces {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g) :
    Fin (innerBdryCells T hR arcChoice hN g D).length → Fin D.R_g.map.F := fun p =>
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  let k := (innerBdryKs T hR arcChoice hN g D)[p.1]'(by simpa [innerBdryCells] using p.2)
  D.castIn (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g D.hΓ_cyc T.centerFlag
    (T.shrunkFace arcChoice (D.origIdx k)) (Or.inl (D.horig_disk k)))

/-- Build `InnerTracedData` from any explicit `TwoPortRefinement` of `innerBdryCells`
(for example, deterministic 2-terminal cell refinement). Its `T_g.map` equals `ref.M'`. -/
public noncomputable def buildInnerTraced_of_ref {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g)
    (ref : TwoPortRefinement D.R_g.map
      (innerBdryCells T hR arcChoice hN g D) (innerBdryFaces T hR arcChoice hN g D)) :
    InnerTracedData T hR arcChoice hN g D := by
  classical
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  let I_g := T.innerSubgraph arcChoice Γ_g
  let M_in : Map := T.map.toMap.splitSide T.valid.1 T.sphere (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag
  let splitIn (z : Fin T.map.F) (hz : T.onDiskSide Γ_g z) : Fin M_in.F :=
    T.map.toMap.splitIn T.valid.1 T.sphere (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) D.hΓ_cyc T.centerFlag z (Or.inl hz)
  let f_in_bdry : Fin M_in.F := T.map.toMap.splitBdryFlag T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag
  have hctr_in : T.onDiskSide Γ_g T.centerFlag := Relation.EqvGen.refl _
  let f_in_ctr : Fin M_in.F := splitIn T.centerFlag hctr_in
  let isBdryTwo (k : Fin D.R_g.cells.length) : Bool :=
    if hk0 : k.1 = 0 then false
    else
      let i := D.origIdx k
      let cr := T.cellData i (D.horig_ne_ctr k hk0)
      decide (R.cells[i].ports.length = 2 ∧ ¬ (T.onDiskSide Γ_g cr.faceA ∧ T.onDiskSide Γ_g cr.faceB))
  let bdryKs : List (Fin D.R_g.cells.length) := innerBdryKs T hR arcChoice hN g D
  have hbdryKs_eq : bdryKs = (List.finRange D.R_g.cells.length).filter isBdryTwo := by
    simp only [bdryKs, innerBdryKs, isBdryTwo, Γ_g]
  have hbdryKs_nd : bdryKs.Nodup := hbdryKs_eq ▸ (List.nodup_finRange _).filter _
  let bdryCells : List Cell := bdryKs.map fun k => D.R_g.cells[k]
  let bdryFaces : Fin bdryCells.length → Fin D.R_g.map.F := innerBdryFaces T hR arcChoice hN g D
  have hcell_face_eq : ∀ k : Fin D.R_g.cells.length,
      (⟨D.R_g.cells[k].face, (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.2.1⟩ : Fin D.R_g.map.F) =
      D.castIn (splitIn (T.shrunkFace arcChoice (D.origIdx k)) (D.horig_disk k)) :=
    fun k => Fin.ext (D.hcell_face k)
  let M_g := ref.M'
  let hFg := ref.hF
  let bdryRefs := ref.refs
  have hMg_val := ref.valid
  have hMg_chi := ref.euler
  have hMg_lab := ref.lab_old
  have hMg_node := ref.isNode_iff
  have hMg_t0 := ref.t0_old
  have hMg_t2 := ref.t2_old
  have hMg_se := ref.sameEdge_old
  have hMg_unt := ref.untouched
  have hMg_ne_unt := ref.refs_ne_untouched
  have hMg_ne_tl := ref.faces_disjoint
  have hMg_ch_old := ref.chord_not_sameEdge_old
  have hMg_ch_tl := ref.chords_disjoint
  have hMg_sfs := ref.sfs_old_iff
  have hMg_face_sfs := ref.sfs_face
  let liftM (z : Fin D.R_g.map.F) : Fin M_g.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hFg⟩
  let toMg (z : Fin T.map.F) (hz : T.onDiskSide Γ_g z) : Fin M_g.F :=
    liftM (D.castIn (splitIn z hz))
  have hlab_toMg : ∀ z hz, M_g.lab (toMg z hz) = (T.map.lab z).map D.vInv := fun z hz => by
    refine (hMg_lab _).trans ((D.hcast_lab (splitIn z hz)).trans ?_)
    rw [Map.splitOut_splitIn]
  have ht0_toMg : ∀ z hz hz0, M_g.t0 (toMg z hz) = toMg (T.map.t0 z) hz0 := fun z hz hz0 => by
    refine (hMg_t0 _).trans ?_
    change liftM (D.R_g.map.t0 (D.castIn (splitIn z hz))) = liftM (D.castIn (splitIn (T.map.t0 z) hz0))
    rw [D.hcast_t0 (splitIn z hz)]
    exact congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
      (by rw [Map.splitSide_t0_out, Map.splitOut_splitIn, Map.splitOut_splitIn]))
  have ht2_toMg : ∀ z hz hz2, M_g.t2 (toMg z hz) = toMg (T.map.t2 z) hz2 := fun z hz hz2 => by
    refine (hMg_t2 _).trans ?_
    change liftM (D.R_g.map.t2 (D.castIn (splitIn z hz))) = liftM (D.castIn (splitIn (T.map.t2 z) hz2))
    rw [D.hcast_t2 (splitIn z hz)]
    exact congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
      (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn]))
  have hse_toMg : ∀ a ha b hb, M_g.SameEdge (toMg a ha) (toMg b hb) ↔ T.map.SameEdge a b := by
    intro a ha b hb
    refine (hMg_se _ _).trans ((D.hcast_se (splitIn a ha) (splitIn b hb)).trans ?_)
    have hS := Map.splitSide_isClosed (side := T.centerFlag) T.valid.1 T.sphere D.hΓ_cyc
    rw [M_in.sameEdge_iff hS, T.map.toMap.sameEdge_iff T.valid.1]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (by have := congrArg (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag) h; rwa [Map.splitOut_splitIn, Map.splitOut_splitIn] at this)
      · exact Or.inr (Or.inl (by have := congrArg (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag) h; rwa [Map.splitSide_t0_out, Map.splitOut_splitIn, Map.splitOut_splitIn] at this))
      · exact Or.inr (Or.inr (Or.inl (by have := congrArg (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag) h; rwa [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn] at this)))
      · exact Or.inr (Or.inr (Or.inr (by have := congrArg (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag) h; rwa [Map.splitSide_t0_out, Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn] at this)))
    · rintro (h | h | h | h)
      · exact Or.inl (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact h))
      · exact Or.inr (Or.inl (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitSide_t0_out, Map.splitOut_splitIn, Map.splitOut_splitIn]; exact h)))
      · exact Or.inr (Or.inr (Or.inl (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn]; exact h))))
      · exact Or.inr (Or.inr (Or.inr (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitSide_t0_out, Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn]; exact h))))
  have hunt_of_not_bdry : ∀ u : Fin T.map.F, (hu : T.onDiskSide Γ_g u) →
      (∀ p : Fin bdryCells.length, ¬ T.map.SameFace (T.shrunkFace arcChoice (D.origIdx (bdryKs[p.1]'(by simpa [bdryCells] using p.2)))) u) →
      (∀ p : Fin bdryCells.length, ¬ D.R_g.map.SameFace (bdryFaces p) (D.castIn (splitIn u hu))) := by
    intro u hu hnot p hsf
    have hp : p.1 < bdryKs.length := by simpa [bdryCells] using p.2
    have hsf' := (D.hcast_sf _ _).mp hsf
    have h1 := (Map.splitSide_sameFace_inSide T.valid.1 T.sphere D.hΓ_cyc
      (by rw [Map.splitOut_splitIn]; exact D.horig_disk (bdryKs[p.1]'hp))).mp hsf'
    rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at h1
    exact hnot p h1
  have hsf_toMg : ∀ a ha b hb,
      (∀ p : Fin bdryCells.length, ¬ T.map.SameFace (T.shrunkFace arcChoice (D.origIdx (bdryKs[p.1]'(by simpa [bdryCells] using p.2)))) a) →
      (M_g.SameFace (toMg a ha) (toMg b hb) ↔ T.map.SameFace a b) := by
    intro a ha b hb hnot
    refine ((hMg_unt _ (hunt_of_not_bdry a ha hnot)).1 _).trans ((D.hcast_sf _ _).trans ?_)
    rw [Map.splitSide_sameFace_inSide T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitOut_splitIn]; exact ha),
      Map.splitOut_splitIn, Map.splitOut_splitIn]
  have hnonbdry_disk : ∀ (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0), isBdryTwo k = false →
      let cr := T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)
      T.onDiskSide Γ_g cr.faceA ∧ T.onDiskSide Γ_g cr.faceB := by
    intro k hk0 hnb
    have hd := D.horig_disk k
    by_cases h2 : R.cells[D.origIdx k].ports.length = 2
    · dsimp only [isBdryTwo] at hnb
      rw [dite_eq_right hk0, decide_eq_false_iff_not] at hnb
      exact not_not.mp fun h => hnb ⟨h2, h⟩
    · have hBA := (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB_eq_of_ne_two h2
      have hsfA : T.shrunkFace arcChoice (D.origIdx k) = (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA := by
        unfold TracedMap.shrunkFace; rw [dite_eq_right (D.horig_ne_ctr k hk0)]
        split_ifs
        · exact hBA
        · rfl
      rw [hsfA] at hd; exact ⟨hd, hBA.symm ▸ hd⟩
  have hnonbdry_unt : ∀ (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0), isBdryTwo k = false →
      let cr := T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)
      (∀ p : Fin bdryCells.length,
        ¬ T.map.SameFace (T.shrunkFace arcChoice (D.origIdx (bdryKs[p.1]'(by simpa [bdryCells] using p.2)))) cr.faceA ∧
        ¬ T.map.SameFace (T.shrunkFace arcChoice (D.origIdx (bdryKs[p.1]'(by simpa [bdryCells] using p.2)))) cr.faceB) := by
    intro k hk0 hnb; dsimp only; intro p
    have hp : p.1 < bdryKs.length := by simpa [bdryCells] using p.2
    let kp := bdryKs[p.1]'hp
    have hkp_b : isBdryTwo kp = true := by
      have hm : kp ∈ bdryKs := List.getElem_mem hp; rw [hbdryKs_eq] at hm; simp only [List.mem_filter, List.mem_finRange, true_and] at hm; exact hm
    have hkne : kp ≠ k := fun h => by rw [h, hnb] at hkp_b; exact Bool.noConfusion hkp_b
    have hkp0 : kp.1 ≠ 0 := fun h0 => by
      dsimp only [isBdryTwo] at hkp_b; rw [dite_eq_left h0] at hkp_b; exact Bool.noConfusion hkp_b
    have hd := T.cells_face_disjoint (D.origIdx kp) (D.origIdx k) (D.horig_ne_ctr kp hkp0) (D.horig_ne_ctr k hk0)
      (fun h => hkne (D.horig_inj h))
    unfold TracedMap.shrunkFace; rw [dite_eq_right (D.horig_ne_ctr kp hkp0)]
    split_ifs
    · exact ⟨hd.2.2.1, hd.2.2.2⟩
    · exact ⟨hd.1, hd.2.1⟩
  have hctr_unt : ∀ p : Fin bdryCells.length,
      ¬ T.map.SameFace (T.shrunkFace arcChoice (D.origIdx (bdryKs[p.1]'(by simpa [bdryCells] using p.2)))) T.centerFlag := by
    intro p
    have hp : p.1 < bdryKs.length := by simpa [bdryCells] using p.2
    let kp := bdryKs[p.1]'hp
    have hkp_b : isBdryTwo kp = true := by
      have hm : kp ∈ bdryKs := List.getElem_mem hp; rw [hbdryKs_eq] at hm; simp only [List.mem_filter, List.mem_finRange, true_and] at hm; exact hm
    have hkp0 : kp.1 ≠ 0 := fun h0 => by
      dsimp only [isBdryTwo] at hkp_b; rw [dite_eq_left h0] at hkp_b; exact Bool.noConfusion hkp_b
    unfold TracedMap.shrunkFace; rw [dite_eq_right (D.horig_ne_ctr kp hkp0)]
    split_ifs
    · exact (T.cell_ne_center _ (D.horig_ne_ctr kp hkp0)).2
    · exact (T.cell_ne_center _ (D.horig_ne_ctr kp hkp0)).1
  have hbdry_unt : ∀ p : Fin bdryCells.length, ¬ D.R_g.map.SameFace (bdryFaces p) (D.castIn f_in_bdry) := by
    intro p hsf
    have hp : p.1 < bdryKs.length := by simpa [bdryCells] using p.2
    have hsf' := (D.hcast_sf _ _).mp hsf
    exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mp hsf'.symm
      (by rw [Map.splitOut_splitIn]; exact D.horig_disk (bdryKs[p.1]'hp))
  have hbc_eq : ∀ (p : Fin bdryCells.length) (k : Fin D.R_g.cells.length),
      bdryKs[p.1]'(by simpa [bdryCells] using p.2) = k → bdryCells[p] = D.R_g.cells[k] := by
    intro p k hpk
    have h1 : bdryCells[p.1]'p.2 = D.R_g.cells[bdryKs[p.1]'(by simpa [bdryCells] using p.2)] := List.getElem_map _
    exact h1.trans (congrArg (fun x : Fin D.R_g.cells.length => D.R_g.cells[x.1]'x.2) hpk)
  let cellData_g : ∀ k : Fin D.R_g.cells.length, k.1 ≠ 0 → CellRefinement M_g D.R_g.cells[k] := fun k hk0 =>
    if hb : isBdryTwo k = true then
      have hk_mem : k ∈ bdryKs := by rw [hbdryKs_eq]; simp [hb]
      let p_idx := bdryKs.idxOf k
      have hp_lt : p_idx < bdryCells.length := by simpa [bdryCells] using List.idxOf_lt_length_iff.mpr hk_mem
      have hcell_eq : bdryCells[p_idx]'hp_lt = D.R_g.cells[k] := hbc_eq ⟨p_idx, hp_lt⟩ k (List.getElem_idxOf _)
      hcell_eq ▸ bdryRefs ⟨p_idx, hp_lt⟩
    else
      have hnb : isBdryTwo k = false := Bool.eq_false_iff.mpr hb
      have hAB := hnonbdry_disk k hk0 hnb
      have hunt := hnonbdry_unt k hk0 hnb
      buildNonBdryCellRef T hR arcChoice hN g D M_g hFg toMg (fun _ _ => rfl) k hk0 hAB
        hlab_toMg ht0_toMg ht2_toMg hMg_t2 hse_toMg
        ⟨(hMg_unt _ (hunt_of_not_bdry _ hAB.1 (fun p => (hunt p).1))).1,
         (hMg_unt _ (hunt_of_not_bdry _ hAB.1 (fun p => (hunt p).1))).2.1⟩
        (hMg_unt _ (hunt_of_not_bdry _ hAB.2 (fun p => (hunt p).2))).1
  have hcd_bdry_eq : ∀ (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0) (hb : isBdryTwo k = true),
      ∃ p : Fin bdryCells.length, bdryKs[p.1]'(by simpa [bdryCells] using p.2) = k ∧
        (cellData_g k hk0).faceA = (bdryRefs p).faceA ∧
        (cellData_g k hk0).faceB = (bdryRefs p).faceB ∧
        ∀ a b, (cellData_g k hk0).chord a b = (bdryRefs p).chord a b := by
    intro k hk0 hb
    have hk_mem : k ∈ bdryKs := by rw [hbdryKs_eq]; simp [hb]
    let p_idx := bdryKs.idxOf k
    have hp_lt : p_idx < bdryCells.length := by simpa [bdryCells] using List.idxOf_lt_length_iff.mpr hk_mem
    have hkp : bdryKs[p_idx]'(by simpa [bdryCells] using hp_lt) = k := List.getElem_idxOf _
    refine ⟨⟨p_idx, hp_lt⟩, hkp, ?_, ?_, ?_⟩
    · dsimp only [cellData_g]; rw [dite_eq_left hb]; exact (cellRefinement_cast_eq _ _).1
    · dsimp only [cellData_g]; rw [dite_eq_left hb]; exact (cellRefinement_cast_eq _ _).2.1
    · intro a b; dsimp only [cellData_g]; rw [dite_eq_left hb]; exact (cellRefinement_cast_eq _ _).2.2 a b
  have hcd_nonbdry_chord_old : ∀ (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0) (hb : ¬ isBdryTwo k = true) (a b : ℕ),
      ∃ z : Fin D.R_g.map.F, (cellData_g k hk0).chord a b = liftM z := by
    intro k hk0 hb a b
    dsimp only [cellData_g]; rw [dite_eq_right hb]; dsimp only [buildNonBdryCellRef]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  let T_g : TracedMap D.S_g D.R_g := {
    map := M_g
    valid := hMg_val
    sphere := hMg_chi
    hF := hFg
    lab_old := hMg_lab
    isNode_iff := hMg_node
    outerFlag := liftM (D.castIn f_in_bdry)
    outer_appears := by
      have ho := D.hR_g.2.2.2.1
      have hfo : D.castIn f_in_bdry = ⟨D.R_g.outer, ho.1⟩ := Fin.ext D.hRg_outer.symm
      exact (hMg_unt (D.castIn f_in_bdry) hbdry_unt).2.2 D.S_g.sites (hfo ▸ ho.2)
    centerFlag := liftM (D.castIn f_in_ctr)
    center_appears := fun h0 => by
      have h0' : 0 < D.R_g.cells.length := D.hRg_center ▸ h0
      have hcp := (D.hR_g.cell_props (List.getElem_mem h0')).2.2.2
      have hfc : D.castIn f_in_ctr = ⟨D.R_g.cells[0].face, hcp.1⟩ := by
        have hce : (⟨D.R_g.cells[0].face, hcp.1⟩ : Fin D.R_g.map.F) =
            D.castIn (splitIn (T.shrunkFace arcChoice (D.origIdx ⟨0, h0'⟩)) (D.horig_disk ⟨0, h0'⟩)) :=
          hcell_face_eq ⟨0, h0'⟩
        rw [hce]
        exact congrArg D.castIn (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
          (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; simp [TracedMap.shrunkFace, D.horig_zero h0']))
      have hfin : D.R_g.cells[D.R_g.center]'h0 = D.R_g.cells[0]'h0' := by simp only [D.hRg_center]
      rw [hfin]
      exact (hMg_unt (D.castIn f_in_ctr) (hunt_of_not_bdry T.centerFlag hctr_in hctr_unt)).2.2
        _ (hfc ▸ hcp.2)
    outer_ne_center := fun h => by
      have h1 := (D.hcast_sf _ _).mp (((hMg_unt (D.castIn f_in_bdry) hbdry_unt).1 (D.castIn f_in_ctr)).mp h)
      exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc f_in_ctr).mp h1
        (by rw [Map.splitOut_splitIn]; exact hctr_in)
    cellData := fun k hk => cellData_g k (D.hRg_center ▸ hk)
    cell_ne_outer := fun k hk => by
      have hk0 : k.1 ≠ 0 := D.hRg_center ▸ hk
      by_cases hb : isBdryTwo k = true
      · obtain ⟨p, _, hfA, hfB, _⟩ := hcd_bdry_eq k hk0 hb
        rw [hfA, hfB]
        exact hMg_ne_unt p (D.castIn f_in_bdry) hbdry_unt
      · have hnb : isBdryTwo k = false := Bool.eq_false_iff.mpr hb
        have hAB := hnonbdry_disk k hk0 hnb
        dsimp only [cellData_g]; rw [dite_eq_right hb]
        constructor
        · intro h
          have h1 := (D.hcast_sf _ _).mp (((hMg_unt (D.castIn f_in_bdry) hbdry_unt).1 _).mp h.symm)
          exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mp h1 (by rw [Map.splitOut_splitIn]; exact hAB.1)
        · intro h
          have h1 := (D.hcast_sf _ _).mp (((hMg_unt (D.castIn f_in_bdry) hbdry_unt).1 _).mp h.symm)
          exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mp h1 (by rw [Map.splitOut_splitIn]; exact hAB.2)
    cell_ne_center := fun k hk => by
      have hk0 : k.1 ≠ 0 := D.hRg_center ▸ hk
      by_cases hb : isBdryTwo k = true
      · obtain ⟨p, _, hfA, hfB, _⟩ := hcd_bdry_eq k hk0 hb
        rw [hfA, hfB]
        exact hMg_ne_unt p (D.castIn f_in_ctr) (hunt_of_not_bdry T.centerFlag hctr_in hctr_unt)
      · have hnb : isBdryTwo k = false := Bool.eq_false_iff.mpr hb
        have hAB := hnonbdry_disk k hk0 hnb
        have hunt := hnonbdry_unt k hk0 hnb
        dsimp only [cellData_g]; rw [dite_eq_right hb]
        change ¬ M_g.SameFace (toMg _ hAB.1) (toMg T.centerFlag hctr_in) ∧
          ¬ M_g.SameFace (toMg _ hAB.2) (toMg T.centerFlag hctr_in)
        rw [hsf_toMg _ hAB.1 _ hctr_in (fun p => (hunt p).1), hsf_toMg _ hAB.2 _ hctr_in (fun p => (hunt p).2)]
        exact T.cell_ne_center (D.origIdx k) (D.horig_ne_ctr k hk0)
    cells_face_disjoint := fun k₁ k₂ hk1 hk2 hne => by
      have hk1' : k₁.1 ≠ 0 := D.hRg_center ▸ hk1
      have hk2' : k₂.1 ≠ 0 := D.hRg_center ▸ hk2
      by_cases hb1 : isBdryTwo k₁ = true <;> by_cases hb2 : isBdryTwo k₂ = true
      · obtain ⟨p₁, hp1, hfA1, hfB1, _⟩ := hcd_bdry_eq k₁ hk1' hb1
        obtain ⟨p₂, hp2, hfA2, hfB2, _⟩ := hcd_bdry_eq k₂ hk2' hb2
        rw [hfA1, hfB1, hfA2, hfB2]
        exact hMg_ne_tl p₁ p₂
          (fun h => hne (hp1.symm.trans ((congrArg (fun q : Fin bdryCells.length => bdryKs[q.1]'(by simpa [bdryCells] using q.2)) h).trans hp2)))
      · obtain ⟨p₁, _, hfA1, hfB1, _⟩ := hcd_bdry_eq k₁ hk1' hb1
        have hnb2 : isBdryTwo k₂ = false := Bool.eq_false_iff.mpr hb2
        have hAB2 := hnonbdry_disk k₂ hk2' hnb2
        have hunt2 := hnonbdry_unt k₂ hk2' hnb2
        rw [hfA1, hfB1]; dsimp only [cellData_g]; rw [dite_eq_right hb2]
        have hA := hMg_ne_unt p₁ _ (hunt_of_not_bdry _ hAB2.1 (fun p => (hunt2 p).1))
        have hB := hMg_ne_unt p₁ _ (hunt_of_not_bdry _ hAB2.2 (fun p => (hunt2 p).2))
        exact ⟨hA.1, hB.1, hA.2, hB.2⟩
      · have hnb1 : isBdryTwo k₁ = false := Bool.eq_false_iff.mpr hb1
        have hAB1 := hnonbdry_disk k₁ hk1' hnb1
        have hunt1 := hnonbdry_unt k₁ hk1' hnb1
        obtain ⟨p₂, _, hfA2, hfB2, _⟩ := hcd_bdry_eq k₂ hk2' hb2
        rw [hfA2, hfB2]; dsimp only [cellData_g]; rw [dite_eq_right hb1]
        have hA := hMg_ne_unt p₂ _ (hunt_of_not_bdry _ hAB1.1 (fun p => (hunt1 p).1))
        have hB := hMg_ne_unt p₂ _ (hunt_of_not_bdry _ hAB1.2 (fun p => (hunt1 p).2))
        exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
      · have hnb1 : isBdryTwo k₁ = false := Bool.eq_false_iff.mpr hb1
        have hnb2 : isBdryTwo k₂ = false := Bool.eq_false_iff.mpr hb2
        have hAB1 := hnonbdry_disk k₁ hk1' hnb1
        have hAB2 := hnonbdry_disk k₂ hk2' hnb2
        have hunt1 := hnonbdry_unt k₁ hk1' hnb1
        dsimp only [cellData_g]; rw [dite_eq_right hb1, dite_eq_right hb2]
        change ¬ M_g.SameFace (toMg _ hAB1.1) (toMg _ hAB2.1) ∧
          ¬ M_g.SameFace (toMg _ hAB1.1) (toMg _ hAB2.2) ∧
          ¬ M_g.SameFace (toMg _ hAB1.2) (toMg _ hAB2.1) ∧
          ¬ M_g.SameFace (toMg _ hAB1.2) (toMg _ hAB2.2)
        rw [hsf_toMg _ hAB1.1 _ hAB2.1 (fun p => (hunt1 p).1),
          hsf_toMg _ hAB1.1 _ hAB2.2 (fun p => (hunt1 p).1),
          hsf_toMg _ hAB1.2 _ hAB2.1 (fun p => (hunt1 p).2),
          hsf_toMg _ hAB1.2 _ hAB2.2 (fun p => (hunt1 p).2)]
        exact T.cells_face_disjoint (D.origIdx k₁) (D.origIdx k₂) (D.horig_ne_ctr k₁ hk1') (D.horig_ne_ctr k₂ hk2')
          (fun h => hne (D.horig_inj h))
    chords_disjoint_cells := fun k₁ k₂ hk1 hk2 hne a ha b hb hab a' ha' b' hb' hab' => by
      have hk1' : k₁.1 ≠ 0 := D.hRg_center ▸ hk1
      have hk2' : k₂.1 ≠ 0 := D.hRg_center ▸ hk2
      by_cases hb1 : isBdryTwo k₁ = true <;> by_cases hb2 : isBdryTwo k₂ = true
      · obtain ⟨p₁, hp1, _, _, hch1⟩ := hcd_bdry_eq k₁ hk1' hb1
        obtain ⟨p₂, hp2, _, _, hch2⟩ := hcd_bdry_eq k₂ hk2' hb2
        rw [hch1, hch2]
        have hbc1 := hbc_eq p₁ k₁ hp1
        have hbc2 := hbc_eq p₂ k₂ hp2
        exact hMg_ch_tl p₁ p₂
          (fun h => hne (hp1.symm.trans ((congrArg (fun q : Fin bdryCells.length => bdryKs[q.1]'(by simpa [bdryCells] using q.2)) h).trans hp2)))
          a (hbc1.symm ▸ ha) b (hbc1.symm ▸ hb) hab a' (hbc2.symm ▸ ha') b' (hbc2.symm ▸ hb') hab'
      · obtain ⟨p₁, hp1, _, _, hch1⟩ := hcd_bdry_eq k₁ hk1' hb1
        obtain ⟨z, hz⟩ := hcd_nonbdry_chord_old k₂ hk2' hb2 a' b'
        rw [hch1, hz]
        have hbc1 := hbc_eq p₁ k₁ hp1
        exact hMg_ch_old p₁ a (hbc1.symm ▸ ha) b (hbc1.symm ▸ hb) hab z
      · obtain ⟨p₂, hp2, _, _, hch2⟩ := hcd_bdry_eq k₂ hk2' hb2
        obtain ⟨z, hz⟩ := hcd_nonbdry_chord_old k₁ hk1' hb1 a b
        rw [hch2, hz]
        have hbc2 := hbc_eq p₂ k₂ hp2
        exact fun h => hMg_ch_old p₂ a' (hbc2.symm ▸ ha') b' (hbc2.symm ▸ hb') hab' z h.symm
      · dsimp only [cellData_g]; rw [dite_eq_right hb1, dite_eq_right hb2]
        dsimp only [buildNonBdryCellRef]
        have hpe : ∀ (k : Fin D.R_g.cells.length) (u : ℕ), u ∈ D.R_g.cells[k].ports →
            D.emb.vEmb u ∈ R.cells[D.origIdx k].ports ∧ u < D.S_g.graph.n := fun k u hu => by
          have hu_lt := (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.1 u ((D.hR_g.cell_props (List.getElem_mem k.2)).2.1 u hu)
          rw [D.hcell_ports k, List.mem_map] at hu
          obtain ⟨v, hv, rfl⟩ := hu
          have hvI : v ∈ I_g.verts := Or.inl (Or.inr ⟨D.origIdx k, D.horig_disk k, (hR.cell_props (List.getElem_mem _)).2.1 v hv⟩)
          exact ⟨(D.hv_right v hvI).1.symm ▸ hv, hu_lt⟩
        have hc1 : D.emb.vEmb a ∈ R.cells[D.origIdx k₁].ports ∧ D.emb.vEmb b ∈ R.cells[D.origIdx k₁].ports ∧ D.emb.vEmb a ≠ D.emb.vEmb b :=
          ⟨(hpe k₁ a ha).1, (hpe k₁ b hb).1, fun h => hab (D.emb.hv_inj (hpe k₁ a ha).2 (hpe k₁ b hb).2 h)⟩
        have hc2 : D.emb.vEmb a' ∈ R.cells[D.origIdx k₂].ports ∧ D.emb.vEmb b' ∈ R.cells[D.origIdx k₂].ports ∧ D.emb.vEmb a' ≠ D.emb.vEmb b' :=
          ⟨(hpe k₂ a' ha').1, (hpe k₂ b' hb').1, fun h => hab' (D.emb.hv_inj (hpe k₂ a' ha').2 (hpe k₂ b' hb').2 h)⟩
        have hch_disk : ∀ (k : Fin D.R_g.cells.length) (hk0 : k.1 ≠ 0) (hb : ¬ isBdryTwo k = true) (u v : ℕ),
            u ∈ R.cells[D.origIdx k].ports → v ∈ R.cells[D.origIdx k].ports → u ≠ v →
            T.onDiskSide Γ_g ((T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).chord u v) := fun k hk0 hb u v hu hv huv =>
          Relation.EqvGen.trans _ _ _
            ((Map.sameFace_iff_eqvGen.mp ((T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).chord_sameFace_faceA u hu v hv huv)).mono
              fun _ _ hf => Or.inl hf)
            (hnonbdry_disk k hk0 (Bool.eq_false_iff.mpr hb)).1
        rw [dite_eq_left hc1, dite_eq_left hc2]
        intro hse
        have hse' := (hse_toMg _ (hch_disk k₁ hk1' hb1 _ _ hc1.1 hc1.2.1 hc1.2.2)
          _ (hch_disk k₂ hk2' hb2 _ _ hc2.1 hc2.2.1 hc2.2.2)).mp hse
        exact T.chords_disjoint_cells (D.origIdx k₁) (D.origIdx k₂) (D.horig_ne_ctr k₁ hk1') (D.horig_ne_ctr k₂ hk2')
          (fun h => hne (D.horig_inj h)) _ hc1.1 _ hc1.2.1 hc1.2.2 _ hc2.1 _ hc2.2.1 hc2.2.2 hse' }
  let arcChoice_g : Fin D.R_g.cells.length → Bool := fun k => arcChoice (D.origIdx k)
  exact {
    T_g := T_g, arcChoice_g := arcChoice_g, toMg := toMg,
    hlab_toMg := hlab_toMg, hse_toMg := hse_toMg, ht2_toMg := ht2_toMg, hctr_toMg := rfl,
    hchord_nonbdry := fun k hk0 hnb a b ha hb hab hch_d => by
      have hnb_b : isBdryTwo k = false := by
        dsimp only [isBdryTwo]; rw [dite_eq_right hk0, decide_eq_false_iff_not]
        rintro ⟨h2, hnot⟩; exact hnot (hnb.resolve_left (fun h => h h2))
      change (cellData_g k hk0).chord a b = _
      dsimp only [cellData_g]
      rw [dite_eq_right (Bool.eq_false_iff.mp hnb_b)]
      dsimp only [buildNonBdryCellRef]
      rw [dite_eq_left ⟨ha, hb, hab⟩]
    hsfs_in := fun Γ_old hΓ_in => by
      let Γ_in : List (Fin M_in.F) := Γ_old.pmap
        (fun c hc => splitIn c (hΓ_in c hc).1)
        (fun _ h => h)
      let Γ_rg : List (Fin D.R_g.map.F) := Γ_in.map D.castIn
      have hmap_eq : Γ_old.pmap (fun c hc => toMg c (hΓ_in c hc).1) (fun _ h => h) = Γ_rg.map liftM := by
        apply List.ext_getElem
        · simp [Γ_rg, Γ_in]
        · intro m _ _; simp [Γ_rg, Γ_in, toMg]
      refine ⟨fun a b ha hb => ?_, fun k => ?_, fun z hz _ hnot_Γ hnot_t2 => ?_⟩
      · rw [hmap_eq]; dsimp only [toMg]
        rw [hMg_sfs Γ_rg, D.hcast_sfs]
        exact ⟨splitSide_sameFaceSide_inSide T.valid.1 T.sphere D.hΓ_cyc T.centerFlag hΓ_in ha hb,
          splitSide_sameFaceSide_inSide_of T.valid.1 T.sphere D.hΓ_cyc T.centerFlag hΓ_in ha hb⟩
      · by_cases hk0 : k.1 = 0
        · have h1 : T_g.shrunkFace arcChoice_g k = toMg T.centerFlag hctr_in := by
            simp [TracedMap.shrunkFace, T_g, D.hRg_center, hk0, toMg, f_in_ctr]
          have h2 : T.shrunkFace arcChoice (D.origIdx k) = T.centerFlag := by
            have hk_eq : k = ⟨0, D.hRg_center ▸ D.hCyl_g.1⟩ := Fin.ext hk0
            have h0 : (D.origIdx k).1 = R.center := hk_eq ▸ D.horig_zero (D.hRg_center ▸ D.hCyl_g.1)
            simp [TracedMap.shrunkFace, h0]
          rw [h1]
          have heq : toMg (T.shrunkFace arcChoice (D.origIdx k)) (D.horig_disk k) = toMg T.centerFlag hctr_in :=
            congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
              (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact h2))
          rw [heq]; exact Relation.EqvGen.refl _
        · by_cases hb : isBdryTwo k = true
          · obtain ⟨p, hp, hfA, hfB, _⟩ := hcd_bdry_eq k hk0 hb
            have hpair := hMg_face_sfs p Γ_rg
            have hbf_eq : liftM (bdryFaces p) = toMg (T.shrunkFace arcChoice (D.origIdx k)) (D.horig_disk k) :=
              congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
                (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hp]))
            rw [hmap_eq, ← hbf_eq]; unfold TracedMap.shrunkFace
            rw [dite_eq_right (D.hRg_center.symm ▸ hk0)]
            split_ifs
            · change M_g.SameFaceSide _ (cellData_g k hk0).faceB _
              rw [hfB]; exact hpair.2
            · change M_g.SameFaceSide _ (cellData_g k hk0).faceA _
              rw [hfA]; exact hpair.1
          · have heq : T_g.shrunkFace arcChoice_g k = toMg (T.shrunkFace arcChoice (D.origIdx k)) (D.horig_disk k) := by
              have hsf1 : T_g.shrunkFace arcChoice_g k =
                  if arcChoice_g k = true then (cellData_g k hk0).faceB else (cellData_g k hk0).faceA := by
                unfold TracedMap.shrunkFace; rw [dite_eq_right (D.hRg_center.symm ▸ hk0)]
              have hsf2 : T.shrunkFace arcChoice (D.origIdx k) =
                  if arcChoice (D.origIdx k) = true then (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB
                  else (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA := by
                unfold TracedMap.shrunkFace; rw [dite_eq_right (D.horig_ne_ctr k hk0)]
              rw [hsf1]; dsimp only [arcChoice_g, cellData_g]; rw [dite_eq_right hb]; dsimp only [buildNonBdryCellRef]
              split_ifs with ha
              · exact congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
                  (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hsf2, ite_eq_left ha]))
              · exact congrArg (fun x => liftM (D.castIn x)) (Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc
                  (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hsf2, ite_eq_right ha]))
            rw [heq]; exact Relation.EqvGen.refl _
      · have hnot_on : ¬ M_g.OnCycle (Γ_old.pmap (fun c hc => toMg c (hΓ_in c hc).1) (fun _ h => h)) (toMg z hz) := by
          rintro ⟨f, hf, hse⟩
          obtain ⟨d, hd, rfl⟩ := List.mem_pmap.mp hf
          exact hnot_Γ ⟨d, hd, (hse_toMg d (hΓ_in d hd).1 z hz).mp hse⟩
        have hstep : M_g.SameFaceSide (Γ_old.pmap (fun c hc => toMg c (hΓ_in c hc).1) (fun _ h => h))
            (toMg z hz) (M_g.t2 (toMg z hz)) :=
          Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)
        have ht2_eq : M_g.t2 (toMg z hz) = liftM (D.castIn (M_in.t2 (splitIn z hz))) :=
          (hMg_t2 _).trans (congrArg liftM (D.hcast_t2 (splitIn z hz)))
        have ht2_bdry : M_in.SameFace f_in_bdry (M_in.t2 (splitIn z hz)) :=
          (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc _).mpr
            (by rw [Map.splitSide_t2_out, Map.splitOut_splitIn]; exact hnot_t2)
        have hsf_Mg : M_g.SameFace T_g.outerFlag (M_g.t2 (toMg z hz)) := by
          rw [ht2_eq]
          exact ((hMg_unt (D.castIn f_in_bdry) hbdry_unt).1 _).mpr ((D.hcast_sf _ _).mpr ht2_bdry)
        exact Relation.EqvGen.trans _ _ _ hstep ((Map.sameFace_iff_eqvGen.mp hsf_Mg.symm).mono fun _ _ hf => Or.inl hf)
    hflag_old_disk := fun z0 => by
      let z0' : Fin M_in.F := D.castOut z0
      refine ⟨fun hw => ?_, fun hnot => ?_⟩
      · have h1 : z0' = splitIn (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag z0') hw :=
          Map.splitOut_injective T.valid.1 T.sphere D.hΓ_cyc (by rw [Map.splitOut_splitIn])
        exact congrArg liftM ((D.hcast_right_inv z0).symm.trans (congrArg D.castIn h1))
      · have hbd := (Map.splitSide_bdryFace_iff T.valid.1 T.sphere D.hΓ_cyc z0').mpr hnot
        have hz0_eq : z0 = D.castIn z0' := (D.hcast_right_inv z0).symm
        rw [hz0_eq]
        exact ((hMg_unt (D.castIn f_in_bdry) hbdry_unt).1 (D.castIn z0')).mpr ((D.hcast_sf _ _).mpr hbd) }

private theorem buildInnerTraced_exists {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g) :
    Nonempty (InnerTracedData T hR arcChoice hN g D) := by
  classical
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  let isBdryTwo (k : Fin D.R_g.cells.length) : Bool :=
    if hk0 : k.1 = 0 then false
    else
      let i := D.origIdx k
      let cr := T.cellData i (D.horig_ne_ctr k hk0)
      decide (R.cells[i].ports.length = 2 ∧ ¬ (T.onDiskSide Γ_g cr.faceA ∧ T.onDiskSide Γ_g cr.faceB))
  let bdryKs := innerBdryKs T hR arcChoice hN g D
  have hbdryKs_eq : bdryKs = (List.finRange D.R_g.cells.length).filter isBdryTwo := by
    simp only [bdryKs, innerBdryKs, isBdryTwo, Γ_g]
  have hbdryKs_nd : bdryKs.Nodup := hbdryKs_eq ▸ (List.nodup_finRange _).filter _
  let bdryCells := innerBdryCells T hR arcChoice hN g D
  let bdryFaces := innerBdryFaces T hR arcChoice hN g D
  have hcell_face_eq : ∀ k : Fin D.R_g.cells.length,
      (⟨D.R_g.cells[k].face, (D.hR_g.cell_props (List.getElem_mem k.2)).2.2.2.1⟩ : Fin D.R_g.map.F) =
      D.castIn (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g D.hΓ_cyc T.centerFlag
        (T.shrunkFace arcChoice (D.origIdx k)) (Or.inl (D.horig_disk k))) :=
    fun k => Fin.ext (D.hcell_face k)
  have hbdry_cs : ∀ p : Fin bdryCells.length,
      bdryCells[p].ports.length = 2 ∧ bdryCells[p].ports.Nodup ∧ D.R_g.map.AppearsAround (bdryFaces p) bdryCells[p].ports := by
    intro p
    have hp : p.1 < bdryKs.length := by simpa [bdryCells, innerBdryCells] using p.2
    let k := bdryKs[p.1]'hp
    have hget_c : bdryCells[p] = D.R_g.cells[k] := List.getElem_map _
    have hk_mem : k ∈ bdryKs := List.getElem_mem hp
    rw [hbdryKs_eq] at hk_mem
    simp only [List.mem_filter, List.mem_finRange, true_and] at hk_mem
    have hk0 : k.1 ≠ 0 := fun h0 => by
      dsimp only [isBdryTwo] at hk_mem; rw [dite_eq_left h0] at hk_mem; exact Bool.noConfusion hk_mem
    have h2 : R.cells[D.origIdx k].ports.length = 2 := by
      dsimp only [isBdryTwo] at hk_mem; rw [dite_eq_right hk0, decide_eq_true_eq] at hk_mem; exact hk_mem.1
    have hcp := D.hR_g.cell_props (List.getElem_mem k.2)
    rw [hget_c]
    refine ⟨by rw [D.hcell_ports k, List.length_map]; exact h2, hcp.1, ?_⟩
    have hfe : bdryFaces p = ⟨D.R_g.cells[k].face, hcp.2.2.2.1⟩ := (hcell_face_eq k).symm
    rw [hfe]; exact hcp.2.2.2.2
  have hbdry_disj : ∀ p₁ p₂ : Fin bdryCells.length, p₁ ≠ p₂ → ¬ D.R_g.map.SameFace (bdryFaces p₁) (bdryFaces p₂) := by
    intro p₁ p₂ hne
    have hp1 : p₁.1 < bdryKs.length := by simpa [bdryCells, innerBdryCells] using p₁.2
    have hp2 : p₂.1 < bdryKs.length := by simpa [bdryCells, innerBdryCells] using p₂.2
    have hkne : bdryKs[p₁.1]'hp1 ≠ bdryKs[p₂.1]'hp2 := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hbdryKs_nd).mp h))
    rw [show bdryFaces p₁ = _ from (hcell_face_eq _).symm, show bdryFaces p₂ = _ from (hcell_face_eq _).symm]
    exact D.hR_g.2.2.2.2.2.2.1 _ _ hkne _ _
  obtain ⟨ref⟩ := exists_twoPortRefinement bdryCells D.hR_g.1 D.hR_g.2.1 bdryFaces hbdry_cs hbdry_disj
  exact ⟨buildInnerTraced_of_ref T hR arcChoice hN g D ref⟩

private noncomputable def buildInnerTraced {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g) :
    InnerTracedData T hR arcChoice hN g D :=
  Classical.choice (buildInnerTraced_exists T hR arcChoice hN g D)

/-! ## 5. Inner cycle grounding and exact `fullTrace` correspondence -/

private theorem innerRing_in_Ig {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s) (j : Fin g.1) :
    let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
    let I_g := T.innerSubgraph arcChoice Γ_g
    let j' : Fin s := ⟨j.1, lt_trans j.2 g.2⟩
    (∀ v ∈ (C j').verts, v ∈ I_g.verts ∧ v ∉ (T.outerSubgraph arcChoice Γ_g).verts ∧ v ∉ (C g).verts) ∧
    (∀ e ∈ (C j').edges, e ∈ I_g.edges) ∧
    (∀ i : Fin R.cells.length, (∃ e ∈ (C j').edges, e ∈ R.cells[i].edges) →
      T.onDiskSide Γ_g (T.shrunkFace arcChoice i) ∧
      (∀ hi : i.1 ≠ R.center, R.cells[i].ports.length = 2 →
        T.onDiskSide Γ_g (T.cellData i hi).faceA ∧ T.onDiskSide Γ_g (T.cellData i hi).faceB)) := by
  classical
  intro Γ_g I_g j'
  obtain ⟨hΓ_cyc, hΓ_sep, _, houter_iff, htrack_iff⟩ := onDiskSide_or_onOuterSide_posTrace T hR hN g
  have hsep := T.lemma_10_3_part1 hR hCyl arcChoice hN (show j' < g from j.2)
  have hOg_eq : (T.outerSubgraph arcChoice Γ_g).verts =
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts := by
    ext v; simp [TracedMap.outerSubgraph, Γ_g, houter_iff, htrack_iff]
  have hOg_e_eq : (T.outerSubgraph arcChoice Γ_g).edges =
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).edges := by
    ext e; simp [TracedMap.outerSubgraph, Γ_g, houter_iff]
  obtain ⟨_, _, _, hIO_v, _, hIO_e, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓ_cyc hΓ_sep
  have hv_ok : ∀ v ∈ (C j').verts, v ∈ I_g.verts ∧ v ∉ (T.outerSubgraph arcChoice Γ_g).verts ∧ v ∉ (C g).verts := by
    intro v hv
    have hdisj := Set.disjoint_left.mp hsep.1 (Or.inr hv)
    have hnot_Og : v ∉ (T.outerSubgraph arcChoice Γ_g).verts ∧ v ∉ (C g).verts := by
      rw [hOg_eq]; exact ⟨fun h => hdisj (Or.inl h), fun h => hdisj (Or.inr h)⟩
    have hv_lt : v < S.graph.n := (hN.grounded j').1.2.2.2.2.1 v hv
    exact ⟨(show v ∈ I_g.verts ∪ (T.outerSubgraph arcChoice Γ_g).verts from hIO_v ▸ hv_lt).resolve_right hnot_Og.1,
      hnot_Og.1, hnot_Og.2⟩
  have he_ok : ∀ e ∈ (C j').edges, e ∈ I_g.edges := by
    intro e he
    have hnot_Og : e ∉ (T.outerSubgraph arcChoice Γ_g).edges := by
      rw [hOg_e_eq]; exact fun h => Set.disjoint_left.mp hsep.2 (Or.inr he) (Or.inl h)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have he_lt := ((hN.grounded j').1.2.2.2.2.2 ⟨k, hk⟩).1
    exact (show (C j').edges[k]'hk ∈ I_g.edges ∪ (T.outerSubgraph arcChoice Γ_g).edges from hIO_e ▸ he_lt).resolve_right hnot_Og
  refine ⟨hv_ok, he_ok, fun i ⟨e, heC, hei⟩ => ?_⟩
  obtain ⟨i', hi'_d, hei'⟩ := he_ok e heC
  have hlt := (hR.edge_ends_in_cell (List.getElem_mem i.2) hei).1
  have hi_eq : i = i' := (Rendition.cellOfEdge_unique hR hlt hei).trans (Rendition.cellOfEdge_unique hR hlt hei').symm
  have hi_d : T.onDiskSide Γ_g (T.shrunkFace arcChoice i) := hi_eq ▸ hi'_d
  refine ⟨hi_d, fun hi h2 => ?_⟩
  have hch_not_on : ∀ a ∈ R.cells[i].ports, ∀ b ∈ R.cells[i].ports, a ≠ b →
      ¬ T.map.OnCycle Γ_g ((T.cellData i hi).chord a b) := by
    intro a ha b hb hab hon
    have hport_in_Cg : ∀ p ∈ R.cells[i].ports, p ∈ (C g).verts := by
      intro p hp
      have hmem2 : p = a ∨ p = b := by
        rcases hps : R.cells[i].ports with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
        · rw [hps] at h2; simp at h2
        · rw [hps] at h2; simp at h2
        · rw [hps] at ha hb hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hp
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hp with rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
        · rw [hps] at h2; simp at h2
      have hcl := (T.cellData i hi).chord_lab a ha b hb hab
      have hp_tr : p ∈ T.trackNodes Γ_g := by
        rcases hmem2 with rfl | rfl
        · exact lab_onCycle_mem_trackNodes T hΓ_cyc hon hcl.1
        · exact lab_onCycle_mem_trackNodes T hΓ_cyc
            (let ⟨c, hc, hse⟩ := hon; ⟨c, hc, hse.trans (T.map.toMap.sameEdge_t0 _)⟩) hcl.2
      exact T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g) ((htrack_iff p).mp hp_tr)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heC
    have hk_v : k < (C j').verts.length := (hN.grounded j').1.2.1 ▸ hk
    have hcell_k : Rendition.cycleCellAt hR (hN.grounded j').1 k = i := by
      rw [Rendition.cycleCellAt_eq_of_lt hR (hN.grounded j').1 hk_v]
      exact (Rendition.cellOfEdge_unique hR hlt hei).symm
    obtain ⟨i₁, i₂, hi12, ⟨e₁, he1C, he1i⟩, ⟨e₂, he2C, he2i⟩⟩ := (hN.grounded j').2.2
    have hex_other : ∃ m < (C j').verts.length, Rendition.cycleCellAt hR (hN.grounded j').1 m ≠ i := by
      by_cases h1 : i₁ = i
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he2C
        have hmv : m < (C j').verts.length := (hN.grounded j').1.2.1 ▸ hm
        refine ⟨m, hmv, fun heq => hi12 (h1.trans (heq.symm.trans ?_))⟩
        rw [Rendition.cycleCellAt_eq_of_lt hR (hN.grounded j').1 hmv]
        exact (Rendition.cellOfEdge_unique hR (hR.edge_ends_in_cell (List.getElem_mem i₂.2) he2i).1 he2i).symm
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he1C
        have hmv : m < (C j').verts.length := (hN.grounded j').1.2.1 ▸ hm
        refine ⟨m, hmv, fun heq => h1 (heq.symm.trans ?_).symm⟩
        rw [Rendition.cycleCellAt_eq_of_lt hR (hN.grounded j').1 hmv]
        exact (Rendition.cellOfEdge_unique hR (hR.edge_ends_in_cell (List.getElem_mem i₁.2) he1i).1 he1i).symm
    obtain ⟨m, hm, hcm⟩ := hex_other
    let L := (C j').verts.length
    have hL_pos : 0 < L := (hN.grounded j').1.1
    have hex_d : ∃ d, Rendition.cycleCellAt hR (hN.grounded j').1 (k + d) ≠ i := by
      refine ⟨(m + L - k) % L, ?_⟩
      have hmod : (k + (m + L - k) % L) % L = m % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : k + (m + L - k) = m + L := by omega
        rw [this, Nat.add_mod_right]
      rwa [Rendition.cycleCellAt_congr hR (hN.grounded j').1 hmod]
    let d0 := Nat.find hex_d
    have hd0_ne : Rendition.cycleCellAt hR (hN.grounded j').1 (k + d0) ≠ i := Nat.find_spec hex_d
    have hd0_pos : 0 < d0 := by
      by_contra h0; push Not at h0
      have : d0 = 0 := by omega
      rw [this, Nat.add_zero] at hd0_ne; exact hd0_ne hcell_k
    have hprev : Rendition.cycleCellAt hR (hN.grounded j').1 (k + (d0 - 1)) = i := by
      by_contra hne; exact Nat.find_min hex_d (by omega : d0 - 1 < d0) hne
    let v_sw := (C j').verts[(k + d0) % L]'(Nat.mod_lt _ hL_pos)
    have hv_in_i : v_sw ∈ R.cells[i].verts := by
      have hm2 := (Rendition.cycleCellAt_ends_mem hR (hN.grounded j').1 (k + (d0 - 1))).2
      have hce : R.cells[Rendition.cycleCellAt hR (hN.grounded j').1 (k + (d0 - 1))] = R.cells[i] :=
        congrArg (fun x : Fin R.cells.length => R.cells[x.1]'x.2) hprev
      have hmod : (k + (d0 - 1) + 1) % (C j').verts.length = (k + d0) % L := by dsimp only [L]; congr 1; omega
      rw [hce] at hm2; simpa [v_sw, hmod] using hm2
    have hv_in_nxt : v_sw ∈ R.cells[Rendition.cycleCellAt hR (hN.grounded j').1 (k + d0)].verts :=
      (Rendition.cycleCellAt_ends_mem hR (hN.grounded j').1 (k + d0)).1
    have hv_node : R.map.IsNode v_sw := hR.shared_vert_is_node hd0_ne.symm hv_in_i hv_in_nxt
    have hv_port : v_sw ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hv_in_i hv_node
    exact (hv_ok v_sw (List.getElem_mem _)).2.2 (hport_in_Cg v_sw hv_port)
  rcases hps : R.cells[i].ports with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [hps] at h2; simp at h2
  · rw [hps] at h2; simp at h2
  · have hab : a ≠ b := by
      have hnd : R.cells[i].ports.Nodup := (hR.cell_props (List.getElem_mem i.2)).1
      rw [hps] at hnd; simpa using hnd
    have ha : a ∈ R.cells[i].ports := by rw [hps]; simp
    have hb : b ∈ R.cells[i].ports := by rw [hps]; simp
    have hch_fA := (T.cellData i hi).chord_sameFace_faceA a ha b hb hab
    have hch_fB := (T.cellData i hi).chord_t2_faceB_of_two h2 a ha b hb hab
    have hAB_same : T.map.SameFaceSide Γ_g (T.cellData i hi).faceA (T.cellData i hi).faceB :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hch_fA.symm).mono fun _ _ hf => Or.inl hf)
          (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hch_not_on a ha b hb hab⟩)))
        ((Map.sameFace_iff_eqvGen.mp hch_fB).mono fun _ _ hf => Or.inl hf)
    unfold TracedMap.shrunkFace at hi_d; rw [dite_eq_right hi] at hi_d
    split_ifs at hi_d
    · exact ⟨Relation.EqvGen.trans _ _ _ hAB_same hi_d, hi_d⟩
    · exact ⟨hi_d, Relation.EqvGen.trans _ _ _ hAB_same.symm hi_d⟩
  · rw [hps] at h2; simp at h2

private theorem innerRing_fullTrace_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ} (D : InnerSocData T hR arcChoice hN g Ω_g)
    (IT : InnerTracedData T hR arcChoice hN g D) (j : Fin g.1) :
    let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
    let j' : Fin s := ⟨j.1, lt_trans j.2 g.2⟩
    let Cj_sub := pullCycle D.vInv D.eInv (C j')
    ∃ (hG : Rendition.IsGrounded D.S_g D.R_g Cj_sub) (hAv : Rendition.AvoidsCenter D.R_g Cj_sub)
      (hFT_in : ∀ c ∈ T.fullTrace hR (hN.grounded j') (hN.avoids_center j'),
        T.onDiskSide Γ_g c ∧ T.onDiskSide Γ_g (T.map.t2 c)),
      IT.T_g.fullTrace D.hR_g hG hAv =
        (T.fullTrace hR (hN.grounded j') (hN.avoids_center j')).pmap
          (fun c hc => IT.toMg c (hFT_in c hc).1) (fun _ h => h) := by
  classical
  intro Γ_g j' Cj_sub
  obtain ⟨_, _, hdisk_iff, _, _⟩ := onDiskSide_or_onOuterSide_posTrace T hR hN g
  have hsub := innerRing_in_Ig T hR hCyl arcChoice hN g j
  let I_g := T.innerSubgraph arcChoice Γ_g
  have hGj := hN.grounded j'
  have hCyc : Cj_sub.IsCycleIn D.S_g.graph :=
    pullCycle_isCycleIn D.emb D.hS_g D.hv_right D.he_right hGj.1 (fun v hv => (hsub.1 v hv).1) hsub.2.1
  have hG : Rendition.IsGrounded D.S_g D.R_g Cj_sub := by
    refine ⟨hCyc, fun e he c hc hec => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hce := D.hcell_edges ⟨k, hk⟩
      change e ∈ D.R_g.cells[(⟨k, hk⟩ : Fin D.R_g.cells.length)].edges at hec
      rw [hce, List.mem_map] at hec
      obtain ⟨e0, he0, rfl⟩ := hec
      obtain ⟨e1, he1C, he1_eq⟩ := List.mem_map.mp he
      have he0I : e0 ∈ I_g.edges := ⟨D.origIdx ⟨k, hk⟩, D.horig_disk ⟨k, hk⟩, he0⟩
      have he_eq : e0 = e1 := by rw [← (D.he_right e0 he0I).1, ← (D.he_right e1 (hsub.2.1 e1 he1C)).1, he1_eq]
      change D.R_g.cells[(⟨k, hk⟩ : Fin D.R_g.cells.length)].ports.length ≤ 3
      rw [D.hcell_ports ⟨k, hk⟩, List.length_map]
      exact hGj.2.1 e1 he1C (R.cells[D.origIdx ⟨k, hk⟩]) (List.getElem_mem _) (he_eq ▸ he0)
    · obtain ⟨i₁, i₂, hi12, ⟨e₁, he1C, he1i⟩, ⟨e₂, he2C, he2i⟩⟩ := hGj.2.2
      obtain ⟨k₁, hk1⟩ := D.horig_surj i₁ (hsub.2.2 i₁ ⟨e₁, he1C, he1i⟩).1
      obtain ⟨k₂, hk2⟩ := D.horig_surj i₂ (hsub.2.2 i₂ ⟨e₂, he2C, he2i⟩).1
      refine ⟨k₁, k₂, fun h => hi12 (hk1.symm.trans ((congrArg D.origIdx h).trans hk2)),
        ⟨D.eInv e₁, List.mem_map_of_mem he1C, by
          change D.eInv e₁ ∈ D.R_g.cells[k₁].edges
          rw [D.hcell_edges k₁]; exact List.mem_map_of_mem (hk1.symm ▸ he1i)⟩,
        ⟨D.eInv e₂, List.mem_map_of_mem he2C, by
          change D.eInv e₂ ∈ D.R_g.cells[k₂].edges
          rw [D.hcell_edges k₂]; exact List.mem_map_of_mem (hk2.symm ▸ he2i)⟩⟩
  have hAv : Rendition.AvoidsCenter D.R_g Cj_sub := by
    intro h0 e he hec
    have h0' : 0 < D.R_g.cells.length := D.hRg_center ▸ h0
    have hfin : D.R_g.cells[D.R_g.center]'h0 = D.R_g.cells[(⟨0, h0'⟩ : Fin D.R_g.cells.length)] := by
      simp only [D.hRg_center, Fin.getElem_fin]
    rw [hfin, D.hcell_edges ⟨0, h0'⟩, List.mem_map] at hec
    obtain ⟨e0, he0, rfl⟩ := hec
    obtain ⟨e1, he1C, he1_eq⟩ := List.mem_map.mp he
    have he0I : e0 ∈ I_g.edges := ⟨D.origIdx ⟨0, h0'⟩, D.horig_disk ⟨0, h0'⟩, he0⟩
    have he_eq : e0 = e1 := by rw [← (D.he_right e0 he0I).1, ← (D.he_right e1 (hsub.2.1 e1 he1C)).1, he1_eq]
    have hctr_eq : D.origIdx ⟨0, h0'⟩ = ⟨R.center, hCyl.1⟩ := Fin.ext (D.horig_zero h0')
    have hce_ctr : R.cells[D.origIdx ⟨0, h0'⟩] = R.cells[R.center]'hCyl.1 :=
      congrArg (fun x : Fin R.cells.length => R.cells[x.1]'x.2) hctr_eq
    exact hN.avoids_center j' hCyl.1 e1 he1C (he_eq ▸ (hce_ctr ▸ he0))
  have hFT_in : ∀ c ∈ T.fullTrace hR (hN.grounded j') (hN.avoids_center j'),
      T.onDiskSide Γ_g c ∧ T.onDiskSide Γ_g (T.map.t2 c) := by
    intro c hc
    have hd1 : T.onDiskSide Γ_g c := (hdisk_iff c).mpr (hN.nested j' g j.2 c hc)
    have hnot_on : ¬ T.map.OnCycle Γ_g c := by
      rintro ⟨d, hd, hse⟩
      have hdisj := T.fullTrace_disjoint hR (hN.grounded j') (hN.avoids_center j') (hN.grounded g) (hN.avoids_center g)
        (hN.disjoint j' g (fun h => by have := congrArg Fin.val h; dsimp only [j'] at this; omega))
      obtain ⟨d', hd', hse'⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨d, hd, hse⟩
      exact hdisj.2 c hc d' hd' hse'.symm
    exact ⟨hd1, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) hd1⟩
  refine ⟨hG, hAv, hFT_in, ?_⟩
  let F_old := T.fullTrace hR (hN.grounded j') (hN.avoids_center j')
  have hnode_Cj : ∀ v ∈ (C j').verts, D.R_g.map.IsNode (D.vInv v) ↔ R.map.IsNode v := by
    intro v hv
    have hvI := hsub.1 v hv
    constructor
    · rintro ⟨z, hz⟩
      let z' := D.castOut z
      have hz_eq : z = D.castIn z' := (D.hcast_right_inv z).symm
      rw [hz_eq, D.hcast_lab, Option.map_eq_some_iff] at hz
      obtain ⟨v', hv', heq⟩ := hz
      have hv'I := D.hMin_node_in v' ⟨z', hv'⟩
      have hveq : v' = v := by rw [← (D.hv_right v' hv'I).1, ← (D.hv_right v hvI.1).1, heq]
      obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere D.hΓ_cyc v).mp ⟨z', hveq ▸ hv'⟩
      exact (T.isNode_iff v).mp ⟨w, hlw⟩
    · intro hnv
      obtain ⟨w, hlw⟩ := (T.isNode_iff v).mpr hnv
      have hw_d : T.onDiskSide Γ_g w :=
        (T.two_sides_dichotomy D.hΓ_cyc D.hΓ_sep w).1.resolve_right fun ho => hvI.2.1 (Or.inr ⟨w, hlw, ho⟩)
      obtain ⟨z, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere D.hΓ_cyc v).mpr ⟨w, Or.inl hw_d, hlw⟩
      let z' : Fin (T.map.toMap.splitSide T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag).F := z
      have hlz' : T.map.lab (T.map.toMap.splitOut T.valid.1 T.sphere _ D.hΓ_cyc T.centerFlag z') = some v := hlz
      exact ⟨D.castIn z', (D.hcast_lab z').trans (by rw [hlz']; rfl)⟩
  have hps_eq : (nodePositions D.R_g Cj_sub).map Fin.val = (nodePositions R (C j')).map Fin.val := by
    unfold nodePositions
    have hlen_v : Cj_sub.verts.length = (C j').verts.length := List.length_map _
    have haux : ∀ (n : ℕ) (p : Fin n → Bool) (q : ℕ → Bool),
        (∀ i : Fin n, p i = q i.1) →
        ((List.finRange n).filter p).map Fin.val = (List.range n).filter q := by
      intro n
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro p q hpq
        rw [List.finRange_succ_last, List.filter_append, List.map_append, List.range_succ, List.filter_append]
        congr 1
        · rw [List.filter_map, List.map_map]
          exact ih (fun i => p i.castSucc) q (fun i => hpq i.castSucc)
        · by_cases hqn : q n = true <;> simp [hqn, show p (Fin.last n) = q n from hpq (Fin.last n)]
    rw [haux _ _ (fun idx => if h : idx < (C j').verts.length then decide (R.map.IsNode ((C j').verts[idx]'h)) else false)
        (fun i => by
          have hi : i.1 < (C j').verts.length := hlen_v ▸ i.2
          simp only [dite_eq_left hi, decide_eq_decide]
          have hget : Cj_sub.verts[i.1]'i.2 = D.vInv ((C j').verts[i.1]'hi) := List.getElem_map _
          rw [hget]; exact hnode_Cj _ (List.getElem_mem hi)),
      haux _ _ (fun idx => if h : idx < (C j').verts.length then decide (R.map.IsNode ((C j').verts[idx]'h)) else false)
        (fun i => by simp [i.2]), hlen_v]
  have hps_len : (nodePositions D.R_g Cj_sub).length = (nodePositions R (C j')).length := by
    have := congrArg List.length hps_eq; simpa using this
  apply List.ext_getElem
  · simp only [TracedMap.fullTrace, List.length_ofFn, List.length_pmap, hps_len]
  · intro idx h1 h2
    have hidx_g : idx < (nodePositions D.R_g Cj_sub).length := by simpa [TracedMap.fullTrace] using h1
    have hidx_o : idx < (nodePositions R (C j')).length := hps_len ▸ hidx_g
    have hval_eq : ∀ m (hm : m < (nodePositions D.R_g Cj_sub).length),
        ((nodePositions D.R_g Cj_sub)[m]'hm).1 = ((nodePositions R (C j'))[m]'(hps_len ▸ hm)).1 := by
      intro m hm
      have h := congrArg (fun l => l[m]?) hps_eq
      rw [List.getElem?_eq_getElem (by simp [hm]), List.getElem?_eq_getElem (by simp [hps_len ▸ hm])] at h
      simpa [List.getElem_map] using Option.some.inj h
    let a_g := (nodePositions D.R_g Cj_sub)[idx]'hidx_g
    let b_g := (nodePositions D.R_g Cj_sub)[(idx + 1) % (nodePositions D.R_g Cj_sub).length]'(Nat.mod_lt _ (by omega))
    let a_o := (nodePositions R (C j'))[idx]'hidx_o
    let b_o := (nodePositions R (C j'))[(idx + 1) % (nodePositions R (C j')).length]'(Nat.mod_lt _ (by omega))
    have ha_eq : a_g.1 = a_o.1 := hval_eq idx hidx_g
    have hb_eq : b_g.1 = b_o.1 := by
      have h1 := hval_eq ((idx + 1) % (nodePositions D.R_g Cj_sub).length) (Nat.mod_lt _ (by omega))
      have hmod : (idx + 1) % (nodePositions D.R_g Cj_sub).length = (idx + 1) % (nodePositions R (C j')).length := by
        rw [hps_len]
      exact h1.trans (congrArg (fun q : Fin (C j').verts.length => q.1) (by
        congr 1))
    let k := Rendition.cycleCellAt D.hR_g hG.1 a_g.1
    let i := Rendition.cycleCellAt hR hGj.1 a_o.1
    have he_a_o : (C j').edges[a_o.1]'(by rw [hGj.1.2.1]; exact a_o.2) ∈ R.cells[i].edges := by
      have hce : R.cells[Rendition.cellOfEdge hR (hGj.1.edge_lt ⟨a_o.1, hGj.1.2.1.symm ▸ a_o.2⟩)] = R.cells[i] :=
        congrArg (fun x : Fin R.cells.length => R.cells[x.1]'x.2) (Rendition.cycleCellAt_eq_of_lt hR hGj.1 a_o.2).symm
      exact hce ▸ Rendition.cellOfEdge_mem hR (hGj.1.edge_lt ⟨a_o.1, hGj.1.2.1.symm ▸ a_o.2⟩)
    have horig_k : D.origIdx k = i := by
      have he_a_g : Cj_sub.edges[a_g.1]'(by rw [hG.1.2.1]; exact a_g.2) ∈ D.R_g.cells[k].edges := by
        have hce : D.R_g.cells[Rendition.cellOfEdge D.hR_g (hG.1.edge_lt ⟨a_g.1, hG.1.2.1.symm ▸ a_g.2⟩)] = D.R_g.cells[k] :=
          congrArg (fun x : Fin D.R_g.cells.length => D.R_g.cells[x.1]'x.2) (Rendition.cycleCellAt_eq_of_lt D.hR_g hG.1 a_g.2).symm
        exact hce ▸ Rendition.cellOfEdge_mem D.hR_g (hG.1.edge_lt ⟨a_g.1, hG.1.2.1.symm ▸ a_g.2⟩)
      have he_map : Cj_sub.edges[a_g.1]'(by rw [hG.1.2.1]; exact a_g.2) =
          D.eInv ((C j').edges[a_o.1]'(by rw [hGj.1.2.1]; exact a_o.2)) := by
        have h1 : Cj_sub.edges[a_g.1]'(by rw [hG.1.2.1]; exact a_g.2) =
            D.eInv ((C j').edges[a_g.1]'(by rw [hGj.1.2.1, ha_eq]; exact a_o.2)) := List.getElem_map _
        rw [h1]; exact congrArg D.eInv (by congr 1)
      rw [he_map, D.hcell_edges k, List.mem_map] at he_a_g
      obtain ⟨e0, he0, he0_eq⟩ := he_a_g
      have he0I : e0 ∈ I_g.edges := ⟨D.origIdx k, D.horig_disk k, he0⟩
      have he1I : (C j').edges[a_o.1]'(by rw [hGj.1.2.1]; exact a_o.2) ∈ I_g.edges := hsub.2.1 _ (List.getElem_mem _)
      have heq0 : e0 = (C j').edges[a_o.1]'(by rw [hGj.1.2.1]; exact a_o.2) := by
        rw [← (D.he_right e0 he0I).1, ← (D.he_right _ he1I).1, he0_eq]
      have hlt_e := (hR.edge_ends_in_cell (List.getElem_mem i.2) he_a_o).1
      exact (Rendition.cellOfEdge_unique hR hlt_e (heq0 ▸ he0)).trans (Rendition.cellOfEdge_unique hR hlt_e he_a_o).symm
    have hcell_ki : R.cells[D.origIdx k] = R.cells[i] :=
      congrArg (fun x : Fin R.cells.length => R.cells[x.1]'x.2) horig_k
    have hk_ne_ctr : k.1 ≠ D.R_g.center := by
      intro hctr
      have hlt : D.R_g.center < D.R_g.cells.length := hctr ▸ k.2
      have hce := Rendition.cycleCellAt_eq_of_lt D.hR_g hG.1 a_g.2
      have hm := Rendition.cellOfEdge_mem D.hR_g (hG.1.edge_lt ⟨a_g.1, hG.1.2.1.symm ▸ a_g.2⟩)
      have hfin : D.R_g.cells[Rendition.cellOfEdge D.hR_g (hG.1.edge_lt ⟨a_g.1, hG.1.2.1.symm ▸ a_g.2⟩)] =
          D.R_g.cells[D.R_g.center]'hlt :=
        congrArg (fun x : Fin D.R_g.cells.length => D.R_g.cells[x.1]'x.2)
          (hce.symm.trans (Fin.ext hctr : k = ⟨D.R_g.center, hlt⟩))
      exact hAv hlt _ (List.getElem_mem _) (hfin ▸ hm)
    have hk0 : k.1 ≠ 0 := D.hRg_center ▸ hk_ne_ctr
    have hnb_k : R.cells[D.origIdx k].ports.length ≠ 2 ∨
        (T.onDiskSide Γ_g (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceA ∧
         T.onDiskSide Γ_g (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).faceB) := by
      by_cases h2 : R.cells[D.origIdx k].ports.length = 2
      · right
        have he_orig : (C j').edges[a_o.1]'(by rw [hGj.1.2.1]; exact a_o.2) ∈ R.cells[D.origIdx k].edges :=
          hcell_ki.symm ▸ he_a_o
        exact (hsub.2.2 (D.origIdx k) ⟨_, List.getElem_mem _, he_orig⟩).2 (D.horig_ne_ctr k hk0) h2
      · exact Or.inl h2
    have hget_L : (IT.T_g.fullTrace D.hR_g hG hAv)[idx]'h1 =
        (IT.T_g.cellData k hk_ne_ctr).chord (Cj_sub.verts[a_g.1]'a_g.2) (Cj_sub.verts[b_g.1]'b_g.2) := by
      simp [TracedMap.fullTrace, a_g, b_g, k]
    have hget_R : (F_old.pmap (fun c hc => IT.toMg c (hFT_in c hc).1) (fun _ h => h))[idx]'h2 =
        IT.toMg (F_old[idx]'(by simpa [F_old, TracedMap.fullTrace] using hidx_o)) (hFT_in _ (List.getElem_mem _)).1 :=
      List.getElem_pmap _ _ _
    rw [hget_L, hget_R]
    have hF_get : F_old[idx]'(by simpa [F_old, TracedMap.fullTrace] using hidx_o) =
        (T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).chord ((C j').verts[a_o.1]'a_o.2) ((C j').verts[b_o.1]'b_o.2) := by
      have h1' : F_old[idx]'(by simpa [F_old, TracedMap.fullTrace] using hidx_o) =
          (T.cellData i (by rw [← horig_k]; exact D.horig_ne_ctr k hk0)).chord ((C j').verts[a_o.1]'a_o.2) ((C j').verts[b_o.1]'b_o.2) := by
        simp [F_old, TracedMap.fullTrace, a_o, b_o, i]
      rw [h1']
      have heq_cd : ∀ (i₁ i₂ : Fin R.cells.length) (h₁ : i₁.1 ≠ R.center) (h₂ : i₂.1 ≠ R.center),
          i₁ = i₂ → (T.cellData i₁ h₁).chord = (T.cellData i₂ h₂).chord := by
        rintro _ _ _ _ rfl; rfl
      exact congrFun (congrFun (heq_cd i (D.origIdx k) _ _ horig_k.symm) _) _
    have hva : Cj_sub.verts[a_g.1]'a_g.2 = D.vInv ((C j').verts[a_o.1]'a_o.2) := by
      have h1' : Cj_sub.verts[a_g.1]'a_g.2 = D.vInv ((C j').verts[a_g.1]'(ha_eq ▸ a_o.2)) := List.getElem_map _
      rw [h1']; exact congrArg D.vInv (by congr 1)
    have hvb : Cj_sub.verts[b_g.1]'b_g.2 = D.vInv ((C j').verts[b_o.1]'b_o.2) := by
      have h1' : Cj_sub.verts[b_g.1]'b_g.2 = D.vInv ((C j').verts[b_g.1]'(hb_eq ▸ b_o.2)) := List.getElem_map _
      rw [h1']; exact congrArg D.vInv (by congr 1)
    have hva_emb : D.emb.vEmb (Cj_sub.verts[a_g.1]'a_g.2) = (C j').verts[a_o.1]'a_o.2 :=
      hva ▸ (D.hv_right _ (hsub.1 _ (List.getElem_mem a_o.2)).1).1
    have hvb_emb : D.emb.vEmb (Cj_sub.verts[b_g.1]'b_g.2) = (C j').verts[b_o.1]'b_o.2 :=
      hvb ▸ (D.hv_right _ (hsub.1 _ (List.getElem_mem b_o.2)).1).1
    have ha_port : (C j').verts[a_o.1]'a_o.2 ∈ R.cells[D.origIdx k].ports := by
      have ha_node : R.map.IsNode ((C j').verts[a_o.1]'a_o.2) := by
        have hm := List.getElem_mem hidx_o
        unfold nodePositions at hm; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        exact hm
      have ha_in := (Rendition.cycleCellAt_ends_mem hR hGj.1 a_o.1).1
      have ha_in' : (C j').verts[a_o.1]'a_o.2 ∈ R.cells[i].verts := by
        simpa [Nat.mod_eq_of_lt a_o.2] using ha_in
      exact hR.node_in_cell_is_port (List.getElem_mem _) (hcell_ki.symm ▸ ha_in') ha_node
    have hge2 := hGj.cycleNodes_length_ge_two hR
    have hnp_ge2 : 2 ≤ (nodePositions R (C j')).length := by
      have hmap : ((nodePositions R (C j')).map fun p => (C j').verts[p.1]'p.2) = Rendition.cycleNodes R (C j') := by
        unfold nodePositions Rendition.cycleNodes
        have hfl := List.filter_map (f := fun p : Fin (C j').verts.length => (C j').verts[p.1]'p.2)
          (p := fun v => decide (R.map.IsNode v)) (l := List.finRange (C j').verts.length)
        have hlv : List.map (fun p : Fin (C j').verts.length => (C j').verts[p.1]'p.2)
            (List.finRange (C j').verts.length) = (C j').verts := by
          apply List.ext_getElem <;> simp
        rw [hlv] at hfl
        exact hfl.symm
      have := congrArg List.length hmap; simp at this; omega
    have hidx_ne : idx ≠ (idx + 1) % (nodePositions R (C j')).length := by
      by_cases h : idx + 1 < (nodePositions R (C j')).length
      · rw [Nat.mod_eq_of_lt h]; omega
      · have : idx + 1 = (nodePositions R (C j')).length := by omega
        rw [this, Nat.mod_self]; omega
    have hnd_np : (nodePositions R (C j')).Nodup := (List.nodup_finRange _).filter _
    have hne_pos : a_o.1 ≠ b_o.1 := fun h => hidx_ne ((List.Nodup.getElem_inj_iff hnd_np).mp (Fin.ext h))
    have hab_v_ne : (C j').verts[a_o.1]'a_o.2 ≠ (C j').verts[b_o.1]'b_o.2 :=
      fun h => hne_pos ((List.Nodup.getElem_inj_iff hGj.1.2.2.1).mp h)
    -- Walk along `C j'` from `a_o` to `b_o` without hitting any intermediate node, so every edge is in cell `i`!
    have hb_port : (C j').verts[b_o.1]'b_o.2 ∈ R.cells[D.origIdx k].ports := by
      have hb_node : R.map.IsNode ((C j').verts[b_o.1]'b_o.2) := by
        have hm := List.getElem_mem (show (idx + 1) % (nodePositions R (C j')).length < (nodePositions R (C j')).length from Nat.mod_lt _ (by omega))
        unfold nodePositions at hm; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        exact hm
      let L := (C j').verts.length
      let dist := (b_o.1 + L - a_o.1) % L
      have hmono : ∀ u v : Fin (nodePositions R (C j')).length, u < v →
          ((nodePositions R (C j'))[u]).1 < ((nodePositions R (C j'))[v]).1 := by
        have hpair := (List.pairwise_lt_finRange L).filter
          (fun p : Fin L => decide (R.map.IsNode ((C j').verts[p.1]'p.2)))
        exact fun u v huv => (List.pairwise_iff_getElem.mp hpair) u.1 v.1 u.2 v.2 huv
      have hwalk_same : ∀ d, d < dist → Rendition.cycleCellAt hR hGj.1 (a_o.1 + d) = i := by
        intro d; induction d with
        | zero => intro _; simp [i]
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          by_contra hne
          let pos := (a_o.1 + (d + 1)) % L
          have hpos_lt : pos < L := Nat.mod_lt _ hGj.1.1
          have hce_p : R.cells[Rendition.cycleCellAt hR hGj.1 (a_o.1 + d)] = R.cells[i] :=
            congrArg (fun x : Fin R.cells.length => R.cells[x.1]'x.2) hprev
          have hv_in_i := hce_p ▸ (Rendition.cycleCellAt_ends_mem hR hGj.1 (a_o.1 + d)).2
          have hv_in_n := (Rendition.cycleCellAt_ends_mem hR hGj.1 (a_o.1 + (d + 1))).1
          have hv_nd : R.map.IsNode ((C j').verts[pos]'hpos_lt) :=
            hR.shared_vert_is_node (Ne.symm hne) (by simpa [pos, Nat.add_assoc] using hv_in_i) (by simpa [pos] using hv_in_n)
          obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp
            (show (⟨pos, hpos_lt⟩ : Fin L) ∈ nodePositions R (C j') by unfold nodePositions; simp [hv_nd])
          have hval_r : ((nodePositions R (C j'))[r]'hr).1 = pos := congrArg Fin.val hreq
          have hdist_lt : dist < L := Nat.mod_lt _ hGj.1.1
          by_cases hlast : idx + 1 < (nodePositions R (C j')).length
          · have hb_get : b_o = (nodePositions R (C j'))[idx + 1]'hlast := by simp [b_o, Nat.mod_eq_of_lt hlast]
            have hab_lt : a_o.1 < b_o.1 := by
              rw [hb_get]; exact hmono ⟨idx, hidx_o⟩ ⟨idx + 1, hlast⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx))
            have hdist_eq : dist = b_o.1 - a_o.1 := by
              dsimp only [dist]; have : b_o.1 + L - a_o.1 = (b_o.1 - a_o.1) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hpos_eq : pos = a_o.1 + (d + 1) := Nat.mod_eq_of_lt (by omega)
            by_cases hr1 : r ≤ idx
            · have : ((nodePositions R (C j'))[r]'hr).1 ≤ a_o.1 := by
                by_cases heq : r = idx
                · subst heq; exact le_refl _
                · exact le_of_lt (hmono ⟨r, hr⟩ ⟨idx, hidx_o⟩ (Fin.mk_lt_mk.mpr (by omega)))
              omega
            · have : b_o.1 ≤ ((nodePositions R (C j'))[r]'hr).1 := by
                rw [hb_get]
                by_cases heq : r = idx + 1
                · subst heq; exact le_refl _
                · exact le_of_lt (hmono ⟨idx + 1, hlast⟩ ⟨r, hr⟩ (Fin.mk_lt_mk.mpr (by omega)))
              omega
          · have hidx_last : idx + 1 = (nodePositions R (C j')).length := by omega
            have hb_get : b_o = (nodePositions R (C j'))[0]'(by omega) := by simp [b_o, hidx_last]
            have hba_lt : b_o.1 < a_o.1 := by
              rw [hb_get]; exact hmono ⟨0, by omega⟩ ⟨idx, hidx_o⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hdist_eq : dist = b_o.1 + L - a_o.1 := Nat.mod_eq_of_lt (by omega)
            have hrange : a_o.1 < pos ∨ pos < b_o.1 := by
              by_cases hwrap : a_o.1 + (d + 1) < L
              · left; rw [show pos = a_o.1 + (d + 1) from Nat.mod_eq_of_lt hwrap]; omega
              · right; have : pos = a_o.1 + (d + 1) - L := by
                  dsimp only [pos]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
            rcases hrange with hgt | hlt
            · have : ((nodePositions R (C j'))[r]'hr).1 ≤ a_o.1 := by
                by_cases heq : r = idx
                · subst heq; exact le_refl _
                · exact le_of_lt (hmono ⟨r, hr⟩ ⟨idx, hidx_o⟩ (Fin.mk_lt_mk.mpr (by omega)))
              omega
            · have : b_o.1 ≤ ((nodePositions R (C j'))[r]'hr).1 := by
                rw [hb_get]
                by_cases heq : r = 0
                · subst heq; exact le_refl _
                · exact le_of_lt (hmono ⟨0, by omega⟩ ⟨r, hr⟩ (Fin.mk_lt_mk.mpr (by omega)))
              omega
      have hdist_pos : 0 < dist := by
        dsimp only [dist]
        by_cases hab_ord : a_o.1 ≤ b_o.1
        · have : b_o.1 + L - a_o.1 = (b_o.1 - a_o.1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hlast_cell := hwalk_same (dist - 1) (by omega)
      have hce_l : R.cells[Rendition.cycleCellAt hR hGj.1 (a_o.1 + (dist - 1))] = R.cells[i] :=
        congrArg (fun x : Fin R.cells.length => R.cells[x.1]'x.2) hlast_cell
      have hb_in := hce_l ▸ (Rendition.cycleCellAt_ends_mem hR hGj.1 (a_o.1 + (dist - 1))).2
      have hmod_b : (a_o.1 + (dist - 1) + 1) % (C j').verts.length = b_o.1 := by
        have h1' : a_o.1 + (dist - 1) + 1 = a_o.1 + dist := by omega
        rw [h1']
        have h2' : (a_o.1 + (b_o.1 + L - a_o.1)) % L = b_o.1 := by
          have : a_o.1 + (b_o.1 + L - a_o.1) = b_o.1 + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b_o.2]
        simpa [L, dist, Nat.add_mod] using h2'
      have hb_in' : (C j').verts[b_o.1]'b_o.2 ∈ R.cells[i].verts := by simpa [hmod_b] using hb_in
      exact hR.node_in_cell_is_port (List.getElem_mem _) (hcell_ki.symm ▸ hb_in') hb_node
    have hch_d : T.onDiskSide Γ_g ((T.cellData (D.origIdx k) (D.horig_ne_ctr k hk0)).chord
        (D.emb.vEmb (Cj_sub.verts[a_g.1]'a_g.2)) (D.emb.vEmb (Cj_sub.verts[b_g.1]'b_g.2))) := by
      rw [hva_emb, hvb_emb, ← hF_get]; exact (hFT_in _ (List.getElem_mem _)).1
    have hstep := IT.hchord_nonbdry k hk0 hnb_k (Cj_sub.verts[a_g.1]'a_g.2) (Cj_sub.verts[b_g.1]'b_g.2)
      (hva_emb ▸ ha_port) (hvb_emb ▸ hb_port) (by rw [hva_emb, hvb_emb]; exact hab_v_ne) hch_d
    have hcd_eq : (IT.T_g.cellData k hk_ne_ctr).chord = (IT.T_g.cellData k (D.hRg_center.symm ▸ hk0)).chord := rfl
    rw [hcd_eq, hstep]
    congr 1
    rw [hva_emb, hvb_emb, hF_get]

/-! ## 6. The cycle restriction (`cropAtRing_of_parts`, `cropAtRing_exists_full`) -/

public section

/-- **Restrict a traced cylinder at cycle `g`:** splits `(S, R, T, hN)` along the positively
oriented full trace `Γ_g` of `C g`, returning both the outer annulus `M_out_g` and the inner society
`(S_g, R_g, T_g, hN_g)` on `I(C_g)` with exact correspondence of all inner/outer subgraphs for
cycles `0, …, g - 1`. -/
private theorem cropAtRing_subgraphs_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    {Ω_g : List ℕ}
    (hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))))
    (D : InnerSocData T hR arcChoice hN g Ω_g) (IT : InnerTracedData T hR arcChoice hN g D)
    (C_sub : Fin g.1 → Cycle) (hN_g : IT.T_g.IsNest D.hR_g C_sub)
    (hFT_in : ∀ (j : Fin g.1) (c : Fin T.map.F),
      c ∈ T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩) →
      T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) c ∧
      T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) (T.map.t2 c))
    (hFT_eq : ∀ j : Fin g.1,
      IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j) =
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)).pmap
          (fun c hc => IT.toMg c (hFT_in j c hc).1) (fun _ h => h))
    (hsfs_eq : ∀ (j : Fin g.1) (a b : Fin T.map.F)
      (ha : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) a)
      (hb : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) b),
      IT.T_g.map.SameFaceSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) (IT.toMg a ha) (IT.toMg b hb) ↔
        T.map.SameFaceSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) a b)
    (hsfs_outer_eq : ∀ (j : Fin g.1) (a : Fin T.map.F)
      (ha : T.onDiskSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) a),
      IT.T_g.onOuterSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) (IT.toMg a ha) ↔
        T.onOuterSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) a) :
    (∀ (j : Fin g.1) (u : ℕ), u < D.S_g.graph.n →
      (u ∈ (IT.T_g.innerSubgraph IT.arcChoice_g (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))).verts ↔
        D.emb.vEmb u ∈ (T.innerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).verts)) ∧
    (∀ (j : Fin g.1) (i : ℕ), i < D.S_g.graph.m →
      (i ∈ (IT.T_g.innerSubgraph IT.arcChoice_g (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))).edges ↔
        D.emb.eEmb i ∈ (T.innerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).edges)) ∧
    (∀ (j : Fin g.1) (u : ℕ), u < D.S_g.graph.n →
      (u ∈ (IT.T_g.outerSubgraph IT.arcChoice_g (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))).verts ↔
        D.emb.vEmb u ∈ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).verts)) ∧
    (∀ (j : Fin g.1) (i : ℕ), i < D.S_g.graph.m →
      (i ∈ (IT.T_g.outerSubgraph IT.arcChoice_g (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))).edges ↔
        D.emb.eEmb i ∈ (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).edges)) := by
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  let I_g := T.innerSubgraph arcChoice Γ_g
  obtain ⟨hΓ_cyc, hΓ_sep, hdisk_iff, _, _⟩ := onDiskSide_or_onOuterSide_posTrace T hR hN g
  have hctr_in : T.onDiskSide Γ_g T.centerFlag := Relation.EqvGen.refl _
  have hsf_side_eq : ∀ (j : Fin g.1) (k : Fin D.R_g.cells.length),
      (IT.T_g.onDiskSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) (IT.T_g.shrunkFace IT.arcChoice_g k) ↔
        T.onDiskSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))
          (T.shrunkFace arcChoice (D.origIdx k))) ∧
      (IT.T_g.onOuterSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) (IT.T_g.shrunkFace IT.arcChoice_g k) ↔
        T.onOuterSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))
          (T.shrunkFace arcChoice (D.origIdx k))) := by
    intro j k
    have hsf_sfs : IT.T_g.map.SameFaceSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))
        (IT.T_g.shrunkFace IT.arcChoice_g k) (IT.toMg (T.shrunkFace arcChoice (D.origIdx k)) (D.horig_disk k)) := by
      rw [hFT_eq j]; exact (IT.hsfs_in _ (hFT_in j)).2.1 k
    exact ⟨⟨fun h => (hsfs_eq j _ T.centerFlag (D.horig_disk k) hctr_in).mp
          (IT.hctr_toMg ▸ Relation.EqvGen.trans _ _ _ hsf_sfs.symm h),
        fun h => Relation.EqvGen.trans _ _ _ hsf_sfs (IT.hctr_toMg.symm ▸ (hsfs_eq j _ T.centerFlag (D.horig_disk k) hctr_in).mpr h)⟩,
      ⟨fun h => (hsfs_outer_eq j _ (D.horig_disk k)).mp (Relation.EqvGen.trans _ _ _ hsf_sfs.symm h),
        fun h => Relation.EqvGen.trans _ _ _ hsf_sfs ((hsfs_outer_eq j _ (D.horig_disk k)).mpr h)⟩⟩
  have htrack_eq : ∀ (j : Fin g.1) (u : ℕ), u < D.S_g.graph.n →
      (u ∈ IT.T_g.trackNodes (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) ↔
        D.emb.vEmb u ∈ T.trackNodes (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))) := by
    intro j u hu
    constructor
    · rintro ⟨f, hf, hlf⟩
      rw [hFT_eq j, List.mem_pmap] at hf
      obtain ⟨c, hc, rfl⟩ := hf
      rw [IT.hlab_toMg c (hFT_in j c hc).1, Option.map_eq_some_iff] at hlf
      obtain ⟨v, hlv, rfl⟩ := hlf
      have hvI := (innerRing_in_Ig T hR hCyl arcChoice hN g j).1 v (T.trackNodes_fullTrace_subset hR _ _ ⟨c, hc, hlv⟩)
      rw [(D.hv_right v hvI.1).1]; exact ⟨c, hc, hlv⟩
    · rintro ⟨c, hc, hlc⟩
      exact ⟨IT.toMg c (hFT_in j c hc).1, by rw [hFT_eq j]; exact List.mem_pmap.mpr ⟨c, hc, rfl⟩,
        by rw [IT.hlab_toMg c (hFT_in j c hc).1, hlc, Option.map_some, D.hv_left u hu]⟩
  have hflag_side_disk : ∀ (j : Fin g.1) (u : ℕ), u < D.S_g.graph.n →
      u ∉ IT.T_g.trackNodes (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) →
      ((∃ z : Fin IT.T_g.map.F, IT.T_g.map.lab z = some u ∧
          IT.T_g.onDiskSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) z) ↔
       (∃ w : Fin T.map.F, T.map.lab w = some (D.emb.vEmb u) ∧
         T.onDiskSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) w)) := by
    intro j u hu hnt_g
    let FT_g := IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)
    let F_old := T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
    have hFT_g_cyc := IT.T_g.fullTrace_isCycle D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)
    have hF_old_cyc := T.fullTrace_isCycle hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
    constructor
    · rintro ⟨z, hlz, hzd⟩
      obtain ⟨z0, hlz0⟩ := (IT.T_g.isNode_iff u).mp ⟨z, hlz⟩
      let z0_lift : Fin IT.T_g.map.F := ⟨z0.1, Nat.lt_of_lt_of_le z0.2 IT.T_g.hF⟩
      have hlz0' : IT.T_g.map.lab z0_lift = some u := (IT.T_g.lab_old z0).trans hlz0
      have hz0_d : IT.T_g.onDiskSide FT_g z0_lift :=
        Relation.EqvGen.trans _ z _ (IT.T_g.non_track_node_same_side D.hR_g D.hCyl_g IT.arcChoice_g hFT_g_cyc hnt_g hlz0' hlz) hzd
      let M_in : Map := T.map.toMap.splitSide T.valid.1 T.sphere Γ_g D.hΓ_cyc T.centerFlag
      let z0' : Fin M_in.F := D.castOut z0
      let w := T.map.toMap.splitOut T.valid.1 T.sphere Γ_g D.hΓ_cyc T.centerFlag z0'
      have hlw : T.map.lab w = some (D.emb.vEmb u) := by
        have hz0_eq : z0 = D.castIn z0' := (D.hcast_right_inv z0).symm
        rw [hz0_eq, D.hcast_lab, Option.map_eq_some_iff] at hlz0
        obtain ⟨v, hlv, heq⟩ := hlz0
        have hvI := D.hMin_node_in v ⟨z0', hlv⟩
        rwa [← heq, (D.hv_right v hvI).1]
      have hw_d : T.onDiskSide Γ_g w := by
        by_contra hnot
        have hsf_o := (IT.hflag_old_disk z0).2 hnot
        have hz0_out : IT.T_g.onOuterSide FT_g z0_lift :=
          (Map.sameFace_iff_eqvGen.mp hsf_o.symm).mono fun _ _ hf => Or.inl hf
        exact (IT.T_g.two_sides_dichotomy hFT_g_cyc (hN_g.separates j) z0_lift).2 ⟨hz0_d, hz0_out⟩
      have heq_l : z0_lift = IT.toMg w hw_d := (IT.hflag_old_disk z0).1 hw_d
      exact ⟨w, hlw, (hsfs_eq j w T.centerFlag hw_d hctr_in).mp (IT.hctr_toMg ▸ heq_l ▸ hz0_d)⟩
    · rintro ⟨w, hlw, hwd⟩
      have hdisj := T.fullTrace_disjoint hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
        (hN.grounded g) (hN.avoids_center g)
        (hN.disjoint ⟨j.1, lt_trans j.2 g.2⟩ g (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
      have hw_dg : T.onDiskSide Γ_g w :=
        (hdisk_iff w).mpr (T.onDiskSide_mono_of_nested hF_old_cyc (hN.separates ⟨j.1, lt_trans j.2 g.2⟩)
          (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) (hN.separates g) hdisj.2 (hN.nested _ g j.2) hwd)
      exact ⟨IT.toMg w hw_dg, by rw [IT.hlab_toMg w hw_dg, hlw, Option.map_some, D.hv_left u hu],
        by show IT.T_g.map.SameFaceSide _ _ IT.T_g.centerFlag; rw [IT.hctr_toMg]; exact (hsfs_eq j w T.centerFlag hw_dg hctr_in).mpr hwd⟩
  have hflag_side_outer : ∀ (j : Fin g.1) (u : ℕ), u < D.S_g.graph.n →
      u ∉ IT.T_g.trackNodes (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) →
      ((∃ z : Fin IT.T_g.map.F, IT.T_g.map.lab z = some u ∧
          IT.T_g.onOuterSide (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)) z) ↔
       (∃ w : Fin T.map.F, T.map.lab w = some (D.emb.vEmb u) ∧
         T.onOuterSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) w)) := by
    intro j u hu hnt_g
    let FT_g := IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)
    let F_old := T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
    have hFT_g_cyc := IT.T_g.fullTrace_isCycle D.hR_g (hN_g.grounded j) (hN_g.avoids_center j)
    have hF_old_cyc := T.fullTrace_isCycle hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
    constructor
    · rintro ⟨z, hlz, hzo⟩
      obtain ⟨z0, hlz0⟩ := (IT.T_g.isNode_iff u).mp ⟨z, hlz⟩
      let z0_lift : Fin IT.T_g.map.F := ⟨z0.1, Nat.lt_of_lt_of_le z0.2 IT.T_g.hF⟩
      have hlz0' : IT.T_g.map.lab z0_lift = some u := (IT.T_g.lab_old z0).trans hlz0
      have hz0_o : IT.T_g.onOuterSide FT_g z0_lift :=
        Relation.EqvGen.trans _ z _ (IT.T_g.non_track_node_same_side D.hR_g D.hCyl_g IT.arcChoice_g hFT_g_cyc hnt_g hlz0' hlz) hzo
      let M_in : Map := T.map.toMap.splitSide T.valid.1 T.sphere Γ_g D.hΓ_cyc T.centerFlag
      let z0' : Fin M_in.F := D.castOut z0
      let w := T.map.toMap.splitOut T.valid.1 T.sphere Γ_g D.hΓ_cyc T.centerFlag z0'
      have hlw : T.map.lab w = some (D.emb.vEmb u) := by
        have hz0_eq : z0 = D.castIn z0' := (D.hcast_right_inv z0).symm
        rw [hz0_eq, D.hcast_lab, Option.map_eq_some_iff] at hlz0
        obtain ⟨v, hlv, heq⟩ := hlz0
        have hvI := D.hMin_node_in v ⟨z0', hlv⟩
        rwa [← heq, (D.hv_right v hvI).1]
      by_cases hwd : T.onDiskSide Γ_g w
      · exact ⟨w, hlw, (hsfs_outer_eq j w hwd).mp ((IT.hflag_old_disk z0).1 hwd ▸ hz0_o)⟩
      · have hw_not_d : ¬ T.onDiskSide F_old w := fun hd => by
          have hdisj := T.fullTrace_disjoint hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
            (hN.grounded g) (hN.avoids_center g)
            (hN.disjoint ⟨j.1, lt_trans j.2 g.2⟩ g (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
          exact hwd ((hdisk_iff w).mpr (T.onDiskSide_mono_of_nested hF_old_cyc (hN.separates ⟨j.1, lt_trans j.2 g.2⟩)
            (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) (hN.separates g) hdisj.2 (hN.nested _ g j.2) hd))
        exact ⟨w, hlw, (T.two_sides_dichotomy hF_old_cyc (hN.separates ⟨j.1, lt_trans j.2 g.2⟩) w).1.resolve_left hw_not_d⟩
    · rintro ⟨w, hlw, hwo⟩
      have hvI : D.emb.vEmb u ∈ I_g.verts := (D.emb.hv_img _).mpr ⟨u, hu, rfl⟩
      by_cases htr : D.emb.vEmb u ∈ T.trackNodes Γ_g
      · have hu_site : u ∈ D.S_g.sites := by
          have hmem : D.emb.vEmb u ∈ D.S_g.sites.map D.emb.vEmb := D.emb.hsites.symm ▸ (hΩ_track _).mpr htr
          obtain ⟨u', hu', heq⟩ := List.mem_map.mp hmem
          exact (D.emb.hv_inj (D.hS_g.2.2 u' hu') hu heq) ▸ hu'
        obtain ⟨r, hsf_r, pos, _, _, hlab_r⟩ := IT.T_g.outer_appears
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu_site
        exact ⟨IT.T_g.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab_r ⟨idx, hidx⟩,
          (Map.sameFace_iff_eqvGen.mp (hsf_r.trans (IT.T_g.map.toMap.sameFace_faceStep_iterate r _)).symm).mono
            fun _ _ hf => Or.inl hf⟩
      · have hnot_o : ¬ T.onOuterSide Γ_g w := fun hwo_g => by
          have hIO := (T.inner_outer_partition hR hCyl arcChoice hΓ_cyc hΓ_sep).2.2.1
          have hmem : D.emb.vEmb u ∈ I_g.verts ∩ (T.outerSubgraph arcChoice Γ_g).verts := ⟨hvI, Or.inr ⟨w, hlw, hwo_g⟩⟩
          rw [hIO] at hmem; exact htr hmem
        have hw_dg : T.onDiskSide Γ_g w := (T.two_sides_dichotomy hΓ_cyc hΓ_sep w).1.resolve_right hnot_o
        exact ⟨IT.toMg w hw_dg, by rw [IT.hlab_toMg w hw_dg, hlw, Option.map_some, D.hv_left u hu],
          (hsfs_outer_eq j w hw_dg).mpr hwo⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j u hu
    by_cases htr : u ∈ IT.T_g.trackNodes (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))
    · exact ⟨fun _ => Or.inl (Or.inl ((htrack_eq j u hu).mp htr)), fun _ => Or.inl (Or.inl htr)⟩
    · have htr' : D.emb.vEmb u ∉ T.trackNodes (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) :=
        fun h => htr ((htrack_eq j u hu).mpr h)
      constructor
      · rintro ((h | ⟨k, hkd, huk⟩) | ⟨z, hlz, hzd⟩)
        · exact (htr h).elim
        · rw [D.hcell_verts k, List.mem_map] at huk
          obtain ⟨v, hv, rfl⟩ := huk
          have hvI : v ∈ I_g.verts := Or.inl (Or.inr ⟨D.origIdx k, D.horig_disk k, hv⟩)
          rw [(D.hv_right v hvI).1]
          exact Or.inl (Or.inr ⟨D.origIdx k, (hsf_side_eq j k).1.mp hkd, hv⟩)
        · exact Or.inr ((hflag_side_disk j u hu htr).mp ⟨z, hlz, hzd⟩)
      · rintro ((h | ⟨i, hid, hvi⟩) | ⟨w, hlw, hwd⟩)
        · exact (htr' h).elim
        · have hdisj := T.fullTrace_disjoint hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
            (hN.grounded g) (hN.avoids_center g)
            (hN.disjoint ⟨j.1, lt_trans j.2 g.2⟩ g (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
          have hi_dg : T.onDiskSide Γ_g (T.shrunkFace arcChoice i) :=
            (hdisk_iff _).mpr (T.onDiskSide_mono_of_nested (T.fullTrace_isCycle hR _ _) (hN.separates _)
              (T.fullTrace_isCycle hR _ _) (hN.separates g) hdisj.2 (hN.nested _ g j.2) hid)
          obtain ⟨k, hki⟩ := D.horig_surj i hi_dg
          refine Or.inl (Or.inr ⟨k, (hsf_side_eq j k).1.mpr (hki.symm ▸ hid), ?_⟩)
          have hce : R.cells[D.origIdx k] = R.cells[i] := congrArg (fun x : Fin R.cells.length => R.cells[x]) hki
          rw [D.hcell_verts k, hce]; exact List.mem_map.mpr ⟨D.emb.vEmb u, hvi, D.hv_left u hu⟩
        · exact Or.inr ((hflag_side_disk j u hu htr).mpr ⟨w, hlw, hwd⟩)
  · intro j e he
    constructor
    · rintro ⟨k, hkd, hek⟩
      rw [D.hcell_edges k, List.mem_map] at hek
      obtain ⟨e0, he0, rfl⟩ := hek
      have he0I : e0 ∈ I_g.edges := ⟨D.origIdx k, D.horig_disk k, he0⟩
      rw [(D.he_right e0 he0I).1]
      exact ⟨D.origIdx k, (hsf_side_eq j k).1.mp hkd, he0⟩
    · rintro ⟨i, hid, hei⟩
      have hdisj := T.fullTrace_disjoint hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)
        (hN.grounded g) (hN.avoids_center g)
        (hN.disjoint ⟨j.1, lt_trans j.2 g.2⟩ g (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
      have hi_dg : T.onDiskSide Γ_g (T.shrunkFace arcChoice i) :=
        (hdisk_iff _).mpr (T.onDiskSide_mono_of_nested (T.fullTrace_isCycle hR _ _) (hN.separates _)
          (T.fullTrace_isCycle hR _ _) (hN.separates g) hdisj.2 (hN.nested _ g j.2) hid)
      obtain ⟨k, hki⟩ := D.horig_surj i hi_dg
      refine ⟨k, (hsf_side_eq j k).1.mpr (hki.symm ▸ hid), ?_⟩
      have hce : R.cells[D.origIdx k] = R.cells[i] := congrArg (fun x : Fin R.cells.length => R.cells[x]) hki
      rw [D.hcell_edges k, hce]; exact List.mem_map.mpr ⟨D.emb.eEmb e, hei, D.he_left e he⟩
  · intro j u hu
    by_cases htr : u ∈ IT.T_g.trackNodes (IT.T_g.fullTrace D.hR_g (hN_g.grounded j) (hN_g.avoids_center j))
    · exact ⟨fun _ => Or.inl (Or.inl ((htrack_eq j u hu).mp htr)), fun _ => Or.inl (Or.inl htr)⟩
    · have htr' : D.emb.vEmb u ∉ T.trackNodes (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) :=
        fun h => htr ((htrack_eq j u hu).mpr h)
      constructor
      · rintro ((h | ⟨k, hko, huk⟩) | ⟨z, hlz, hzo⟩)
        · exact (htr h).elim
        · rw [D.hcell_verts k, List.mem_map] at huk
          obtain ⟨v, hv, rfl⟩ := huk
          have hvI : v ∈ I_g.verts := Or.inl (Or.inr ⟨D.origIdx k, D.horig_disk k, hv⟩)
          rw [(D.hv_right v hvI).1]
          exact Or.inl (Or.inr ⟨D.origIdx k, (hsf_side_eq j k).2.mp hko, hv⟩)
        · exact Or.inr ((hflag_side_outer j u hu htr).mp ⟨z, hlz, hzo⟩)
      · rintro ((h | ⟨i, hio, hvi⟩) | ⟨w, hlw, hwo⟩)
        · exact (htr' h).elim
        · by_cases hi_dg : T.onDiskSide Γ_g (T.shrunkFace arcChoice i)
          · obtain ⟨k, hki⟩ := D.horig_surj i hi_dg
            refine Or.inl (Or.inr ⟨k, (hsf_side_eq j k).2.mpr (hki.symm ▸ hio), ?_⟩)
            have hce : R.cells[D.origIdx k] = R.cells[i] := congrArg (fun x : Fin R.cells.length => R.cells[x]) hki
            rw [D.hcell_verts k, hce]; exact List.mem_map.mpr ⟨D.emb.vEmb u, hvi, D.hv_left u hu⟩
          · have hi_og : T.onOuterSide Γ_g (T.shrunkFace arcChoice i) :=
              (T.two_sides_dichotomy hΓ_cyc hΓ_sep _).1.resolve_left hi_dg
            have hIO := (T.inner_outer_partition hR hCyl arcChoice hΓ_cyc hΓ_sep).2.2.1
            have hmem_tr : D.emb.vEmb u ∈ T.trackNodes Γ_g := by
              rw [← hIO]; exact ⟨(D.emb.hv_img _).mpr ⟨u, hu, rfl⟩, Or.inl (Or.inr ⟨i, hi_og, hvi⟩)⟩
            have hu_site : u ∈ D.S_g.sites := by
              have hmem : D.emb.vEmb u ∈ D.S_g.sites.map D.emb.vEmb := D.emb.hsites.symm ▸ (hΩ_track _).mpr hmem_tr
              obtain ⟨u', hu', heq⟩ := List.mem_map.mp hmem
              exact (D.emb.hv_inj (D.hS_g.2.2 u' hu') hu heq) ▸ hu'
            obtain ⟨r, hsf_r, pos, _, _, hlab_r⟩ := IT.T_g.outer_appears
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu_site
            exact Or.inr ⟨IT.T_g.map.faceStep^[pos ⟨idx, hidx⟩] r, hlab_r ⟨idx, hidx⟩,
              (Map.sameFace_iff_eqvGen.mp (hsf_r.trans (IT.T_g.map.toMap.sameFace_faceStep_iterate r _)).symm).mono
                fun _ _ hf => Or.inl hf⟩
        · exact Or.inr ((hflag_side_outer j u hu htr).mpr ⟨w, hlw, hwo⟩)
  · intro j e he
    constructor
    · rintro ⟨k, hko, hek⟩
      rw [D.hcell_edges k, List.mem_map] at hek
      obtain ⟨e0, he0, rfl⟩ := hek
      have he0I : e0 ∈ I_g.edges := ⟨D.origIdx k, D.horig_disk k, he0⟩
      rw [(D.he_right e0 he0I).1]
      exact ⟨D.origIdx k, (hsf_side_eq j k).2.mp hko, he0⟩
    · rintro ⟨i, hio, hei⟩
      obtain ⟨i', hi'_d, hei'⟩ := (D.emb.he_img _).mpr ⟨e, he, rfl⟩
      have hlt := (hR.edge_ends_in_cell (List.getElem_mem i.2) hei).1
      have hi_eq : i = i' := (Rendition.cellOfEdge_unique hR hlt hei).trans (Rendition.cellOfEdge_unique hR hlt hei').symm
      obtain ⟨k, hki⟩ := D.horig_surj i (hi_eq ▸ hi'_d)
      refine ⟨k, (hsf_side_eq j k).2.mpr (hki.symm ▸ hio), ?_⟩
      have hce : R.cells[D.origIdx k] = R.cells[i] := congrArg (fun x : Fin R.cells.length => R.cells[x]) hki
      rw [D.hcell_edges k, hce]; exact List.mem_map.mpr ⟨D.emb.eEmb e, hei, D.he_left e he⟩

/-- Assemble a `RingCropData` from any outer annulus `out`, inner society/rendition `D`,
and inner traced map `IT`. Every data field (`M_out`, `outer_out`, `hole_out`, `outerCells`,
`S_g`, `emb`, `vInv`, `eInv`, `R_g`, `T_g`, `arcChoice_g`, `C_sub`) is taken verbatim from
`(out, D, IT)`. -/
noncomputable def cropAtRing_of_parts {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab = Ω_g.map some)
    (hΩ_cyc : CyclicSublist Ω_g (T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)))
    (hΩ_nd : Ω_g.Nodup)
    (hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))))
    (out : OuterAnnulusData T hR arcChoice hN g Ω_g)
    (D : InnerSocData T hR arcChoice hN g Ω_g)
    (IT : InnerTracedData T hR arcChoice hN g D) :
    RingCropData T hR arcChoice hN g :=
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  have hΓ_cyc : T.map.IsCycle Γ_g := D.hΓ_cyc
  let C_sub : Fin g.1 → Cycle := fun j => pullCycle D.vInv D.eInv (C ⟨j.1, lt_trans j.2 g.2⟩)
  have hFT := fun j : Fin g.1 => innerRing_fullTrace_eq T hR hCyl arcChoice hN g D IT j
  have hCsub_g : ∀ j : Fin g.1, Rendition.IsGrounded D.S_g D.R_g (C_sub j) := fun j => (hFT j).choose
  have hCsub_av : ∀ j : Fin g.1, Rendition.AvoidsCenter D.R_g (C_sub j) := fun j => (hFT j).choose_spec.choose
  have hFT_in : ∀ (j : Fin g.1) (c : Fin T.map.F),
      c ∈ T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩) →
      T.onDiskSide Γ_g c ∧ T.onDiskSide Γ_g (T.map.t2 c) := fun j => (hFT j).choose_spec.choose_spec.choose
  have hFT_eq : ∀ j : Fin g.1,
      IT.T_g.fullTrace D.hR_g (hCsub_g j) (hCsub_av j) =
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)).pmap
          (fun c hc => IT.toMg c (hFT_in j c hc).1) (fun _ h => h) := fun j => (hFT j).choose_spec.choose_spec.choose_spec
  have hctr_in : T.onDiskSide Γ_g T.centerFlag := Relation.EqvGen.refl _
  have hsfs_eq : ∀ (j : Fin g.1) (a b : Fin T.map.F) (ha : T.onDiskSide Γ_g a) (hb : T.onDiskSide Γ_g b),
      IT.T_g.map.SameFaceSide (IT.T_g.fullTrace D.hR_g (hCsub_g j) (hCsub_av j)) (IT.toMg a ha) (IT.toMg b hb) ↔
        T.map.SameFaceSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) a b := by
    intro j a b ha hb
    rw [hFT_eq j]
    exact (IT.hsfs_in _ (hFT_in j)).1 a b ha hb
  have hsfs_outer_eq : ∀ (j : Fin g.1) (a : Fin T.map.F) (ha : T.onDiskSide Γ_g a),
      IT.T_g.onOuterSide (IT.T_g.fullTrace D.hR_g (hCsub_g j) (hCsub_av j)) (IT.toMg a ha) ↔
        T.onOuterSide (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩) (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩)) a := by
    classical
    intro j a ha
    let j' : Fin s := ⟨j.1, lt_trans j.2 g.2⟩
    let F_old := T.fullTrace hR (hN.grounded j') (hN.avoids_center j')
    have hΓg_pos : 0 < Γ_g.length := hΓ_cyc.1
    let c0 := normCycleFlag T.map.toMap Γ_g T.centerFlag ⟨0, hΓg_pos⟩
    have hc0_in : T.onDiskSide Γ_g c0 := by
      dsimp only [c0, normCycleFlag]; split_ifs with h0
      · exact h0
      · obtain ⟨_, _, hcov⟩ := T.map.toMap.cycle_two_sides T.valid.1 T.sphere hΓ_cyc
        rcases hcov Γ_g[0] (List.getElem_mem hΓg_pos) T.centerFlag with h1 | h2
        · exact absurd h1.symm h0
        · exact h2.symm
    have hc0_on : T.map.OnCycle Γ_g c0 := by
      dsimp only [c0, normCycleFlag]; split_ifs
      · exact ⟨Γ_g[0], List.getElem_mem hΓg_pos, T.map.toMap.sameEdge_refl _⟩
      · exact ⟨Γ_g[0], List.getElem_mem hΓg_pos, T.map.toMap.sameEdge_t2 _⟩
    have hdisj := T.fullTrace_disjoint hR (hN.grounded j') (hN.avoids_center j') (hN.grounded g) (hN.avoids_center g)
      (hN.disjoint j' g (fun h => by have := congrArg Fin.val h; dsimp only [j'] at this; omega))
    have hc0_not_F : ¬ T.map.OnCycle F_old c0 := by
      rintro ⟨d, hd, hse⟩
      obtain ⟨e, he, hse_e⟩ := (T.posTrace_onCycle_iff _ c0).mp hc0_on
      exact hdisj.2 d hd e he (hse.trans hse_e.symm)
    have hc0_t2_not : ¬ T.onDiskSide Γ_g (T.map.t2 c0) := by
      obtain ⟨_, hsep_e, _⟩ := T.map.toMap.cycle_two_sides T.valid.1 T.sphere hΓ_cyc
      intro h2
      have h12 : T.map.SameFaceSide Γ_g c0 (T.map.t2 c0) := Relation.EqvGen.trans _ T.centerFlag _ hc0_in h2.symm
      dsimp only [c0, normCycleFlag] at h12; split_ifs at h12
      · exact hsep_e _ (List.getElem_mem hΓg_pos) h12
      · rw [T.valid.1.t2_t2] at h12; exact hsep_e _ (List.getElem_mem hΓg_pos) h12.symm
    have hc0_out_T : T.onOuterSide F_old c0 := by
      obtain ⟨e, he, hse_e⟩ := (T.posTrace_onCycle_iff _ c0).mp hc0_on
      have he_out := T.onOuterSide_outer_cycle_of_nested
        (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)) (hN.separates g)
        hdisj.2 (hN.nested j' g j.2) he
      have hnot_e : ¬ T.map.OnCycle F_old e := fun ⟨d, hd, hsed⟩ => hdisj.2 d hd e he hsed
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse_e with h | h | h | h
      · exact h ▸ he_out
      · exact h ▸ Relation.EqvGen.trans _ e _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) he_out
      · exact h ▸ Relation.EqvGen.trans _ e _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_e⟩))) he_out
      · have h1 := Relation.EqvGen.trans _ e _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_e⟩))) he_out
        exact h ▸ Relation.EqvGen.trans _ (T.map.t2 e) _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h1
    have hc0_out_Tg : IT.T_g.onOuterSide (IT.T_g.fullTrace D.hR_g (hCsub_g j) (hCsub_av j)) (IT.toMg c0 hc0_in) := by
      rw [hFT_eq j]
      exact (IT.hsfs_in _ (hFT_in j)).2.2 c0 hc0_in hc0_on hc0_not_F hc0_t2_not
    constructor
    · intro h
      have h1 := Relation.EqvGen.trans _ IT.T_g.outerFlag _ h hc0_out_Tg.symm
      exact Relation.EqvGen.trans _ c0 _ ((hsfs_eq j a c0 ha hc0_in).mp h1) hc0_out_T
    · intro h
      have h1 := Relation.EqvGen.trans _ T.outerFlag _ h hc0_out_T.symm
      exact Relation.EqvGen.trans _ (IT.toMg c0 hc0_in) _ ((hsfs_eq j a c0 ha hc0_in).mpr h1) hc0_out_Tg
  have hN_g : IT.T_g.IsNest D.hR_g C_sub := {
    grounded := hCsub_g
    avoids_center := hCsub_av
    disjoint := fun i j hij => by
      rw [Set.disjoint_left]; intro u hui huj
      obtain ⟨v1, hv1, rfl⟩ := List.mem_map.mp hui
      obtain ⟨v2, hv2, heq⟩ := List.mem_map.mp huj
      have hveq : v1 = v2 := by
        rw [← (D.hv_right v1 ((innerRing_in_Ig T hR hCyl arcChoice hN g i).1 v1 hv1).1).1,
          ← (D.hv_right v2 ((innerRing_in_Ig T hR hCyl arcChoice hN g j).1 v2 hv2).1).1, heq]
      exact Set.disjoint_left.mp (hN.disjoint ⟨i.1, lt_trans i.2 g.2⟩ ⟨j.1, lt_trans j.2 g.2⟩
        (fun h => hij (Fin.ext (congrArg (fun x : Fin s => x.1) h)))) hv1 (hveq ▸ hv2)
    separates := fun j h => hN.separates ⟨j.1, lt_trans j.2 g.2⟩
      ((hsfs_outer_eq j T.centerFlag hctr_in).mp (IT.hctr_toMg ▸ h))
    nested := fun i j hij c hc => by
      rw [hFT_eq i, List.mem_pmap] at hc
      obtain ⟨c0, hc0, rfl⟩ := hc
      show IT.T_g.map.SameFaceSide _ _ IT.T_g.centerFlag
      rw [IT.hctr_toMg]
      exact (hsfs_eq j c0 T.centerFlag (hFT_in i c0 hc0).1 hctr_in).mpr
        (hN.nested ⟨i.1, lt_trans i.2 g.2⟩ ⟨j.1, lt_trans j.2 g.2⟩ hij c0 hc0) }
  have hsub := cropAtRing_subgraphs_iff T hR hCyl arcChoice hN g hΩ_track D IT C_sub hN_g hFT_in hFT_eq hsfs_eq hsfs_outer_eq
  { Γ_g := Γ_g, Ω_g := Ω_g, hΓ_eq := rfl, hΩ_labs := hΩ_labs, hΩ_cyc := hΩ_cyc,
    hΩ_nd := hΩ_nd, hΩ_track := hΩ_track,
    M_out := out.M_out, outer_out := out.outer_out, hole_out := out.hole_out,
    hM_out_valid := out.hvalid, hM_out_chi := out.hchi, hM_out_ori := out.hori,
    hM_out_outer := out.houter, hM_out_hole_simple := out.hhole_simple,
    hM_out_hole_labs := out.hhole_labs, hM_out_outer_ne_hole := out.houter_ne_hole,
    hM_out_nodes := out.hnodes,
    outerCells := out.outerCells,
    houterCells_ord := out.hord,
    houterCells_props := out.hprops,
    houterCells_disj := out.hdisj,
    houterCells_edges := out.hedges,
    houterCells_cov := out.hcov,
    houterCells_verts := out.hverts,
    houterCells_node_port := out.hnode_port,
    houterCells_shared := out.hshared,
    S_g := D.S_g, hS_g := D.hS_g, emb := D.emb, vInv := D.vInv, eInv := D.eInv,
    hv_left := D.hv_left, hv_right := D.hv_right, he_left := D.he_left, he_right := D.he_right,
    R_g := D.R_g, hR_g := D.hR_g, hCyl_g := D.hCyl_g, T_g := IT.T_g, arcChoice_g := IT.arcChoice_g,
    C_sub := C_sub, hC_sub := fun _ => rfl, hN_g := hN_g,
    hinner_verts_iff := hsub.1, hinner_edges_iff := hsub.2.1,
    houter_verts_iff := hsub.2.2.1, houter_edges_iff := hsub.2.2.2 }

/-- Outer-cycle side data on `rc.M_out`: for every nest cycle `r_next > g`, `rc.M_out` carries a
lifted trace `Γ_r_out` strictly off `rc.hole_out` that separates `rc.hole_out` from `rc.outer_out`
and classifies labels and `rc.outerCells` into `O(Γ_{r_next})` and `I(Γ_{r_next})`. -/
@[expose] def RingCropOuterRings {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g) : Prop :=
  ∀ (r_next : Fin s), g < r_next →
    let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
    ∃ Γ_r_out : List (Fin rc.M_out.F),
      (∀ c ∈ Γ_r_out, ¬ rc.M_out.SameFace rc.hole_out c ∧ ¬ rc.M_out.SameFace rc.hole_out (rc.M_out.t2 c)) ∧
      ¬ rc.M_out.SameFaceSide Γ_r_out rc.hole_out rc.outer_out ∧
      (∀ z : Fin rc.M_out.F, rc.M_out.SameFaceSide Γ_r_out z rc.outer_out →
        ∀ v, rc.M_out.lab z = some v → v ∈ (T.outerSubgraph arcChoice Γ_r).verts) ∧
      (∀ z : Fin rc.M_out.F, ¬ rc.M_out.SameFaceSide Γ_r_out z rc.outer_out →
        ∀ v, rc.M_out.lab z = some v → v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
      (∀ k : Fin rc.outerCells.length, ∀ hf : rc.outerCells[k].face < rc.M_out.F,
        ¬ rc.M_out.SameFaceSide Γ_r_out ⟨rc.outerCells[k].face, hf⟩ rc.outer_out →
          (∀ v ∈ rc.outerCells[k].verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
          (∀ e ∈ rc.outerCells[k].edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges))

theorem cropAtRing_of_parts_fields {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab = Ω_g.map some)
    (hΩ_cyc : CyclicSublist Ω_g (T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)))
    (hΩ_nd : Ω_g.Nodup)
    (hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))))
    (out : OuterAnnulusData T hR arcChoice hN g Ω_g)
    (D : InnerSocData T hR arcChoice hN g Ω_g)
    (IT : InnerTracedData T hR arcChoice hN g D) :
    let rc := cropAtRing_of_parts T hR hCyl arcChoice hN g Ω_g hΩ_labs hΩ_cyc hΩ_nd hΩ_track out D IT
    rc.M_out = out.M_out ∧ rc.outerCells = out.outerCells ∧
    rc.S_g = D.S_g ∧ rc.vInv = D.vInv ∧ rc.eInv = D.eInv ∧ rc.R_g = D.R_g ∧
    (∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, rc.M_out.IsNode v ↔ R.map.IsNode v) ∧
    RingCropOuterRings T hR arcChoice hN g rc := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, out.hnode_iff, out.hrings⟩

/-- **A cycle restriction at `C_g` exists**, with exact `R.map.IsNode` equivalence on `O(Γ_g)` and
`RingCropOuterRings` for every outer nest cycle `r_next > g`. -/
theorem cropAtRing_exists_full {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s) :
    ∃ rc : RingCropData T hR arcChoice hN g,
      (∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, rc.M_out.IsNode v ↔ R.map.IsNode v) ∧
      RingCropOuterRings T hR arcChoice hN g rc := by
  classical
  let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
  obtain ⟨Ω_g, hΩ_labs, hΩ_cyc⟩ := T.posTrace_fullTrace_verts_cyclicSublist hR (hN.grounded g) (hN.avoids_center g)
  have hΩ_nd : Ω_g.Nodup := hΩ_cyc.nodup (T.orientedVerts_nodup hR (hN.grounded g) (hN.avoids_center g))
  have hΩ_track : ∀ v, v ∈ Ω_g ↔ v ∈ T.trackNodes Γ_g := by
    intro v; constructor
    · intro hv
      obtain ⟨c, hc, hlc⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map_of_mem hv)
      exact ⟨c, hc, hlc⟩
    · rintro ⟨c, hc, hlc⟩
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp (hΩ_labs ▸ List.mem_map.mpr ⟨c, hc, hlc⟩)
      exact (Option.some.inj hu_eq) ▸ hu
  obtain ⟨out⟩ := buildOuterAnnulus_data T hR hCyl arcChoice hN g Ω_g hΩ_labs
  let D := buildInnerSoc T hR hCyl arcChoice hN g Ω_g hΩ_labs hΩ_nd hΩ_track
  let IT := buildInnerTraced T hR arcChoice hN g D
  exact ⟨cropAtRing_of_parts T hR hCyl arcChoice hN g Ω_g hΩ_labs hΩ_cyc hΩ_nd hΩ_track out D IT,
    out.hnode_iff, out.hrings⟩

end

end MinorDecomp
