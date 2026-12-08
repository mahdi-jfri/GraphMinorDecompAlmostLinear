module

public import MinorDecomp.Nest.InnerCrop
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Child traced-map builder (`ChildTraced`)

Step 1 of `ChildCylinder`: given a child subgraph `H_c`, boundary `Ω_c`, and a sphere `NodeMap`
`M_c` realizing a cylindrical rendition on `(H_c, Ω_c)` with already-refined interior cells and
unrefined 2-terminal boundary cells, compacts `(H_c, Ω_c)` to a standalone society `S_c`, refines
the boundary 2-terminal cells via `refineTwoPortList`, and constructs the traced map
`T_c : TracedMap S_c R_c`.
-/

namespace MinorDecomp

private theorem liftRelabel_cellRefinement {M_c M_tr : NodeMap} {c : Cell}
    (cr : CellRefinement M_c c) (vInv eInv : ℕ → ℕ)
    (hV_inj : Set.InjOn vInv {v | v ∈ c.ports})
    (hF : M_c.F ≤ M_tr.F)
    (hlab : ∀ z : Fin M_c.F, M_tr.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = (M_c.lab z).map vInv)
    (ht0 : ∀ z : Fin M_c.F, M_tr.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M_c.t0 z).1, Nat.lt_of_lt_of_le (M_c.t0 z).2 hF⟩)
    (ht2 : ∀ z : Fin M_c.F, M_tr.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M_c.t2 z).1, Nat.lt_of_lt_of_le (M_c.t2 z).2 hF⟩)
    (hse : ∀ a b : Fin M_c.F,
      M_tr.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔
        M_c.SameEdge a b)
    (hsfA : ∀ w : Fin M_c.F,
      M_tr.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩
        ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ↔ M_c.SameFace cr.faceA w)
    (hsfA_mem : ∀ z : Fin M_tr.F,
      M_tr.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ z →
        ∃ w : Fin M_c.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M_c.SameFace cr.faceA w)
    (hsfB : ∀ w : Fin M_c.F,
      M_tr.SameFace ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩
        ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ↔ M_c.SameFace cr.faceB w)
    (vEmb : ℕ → ℕ) (hright : ∀ v ∈ c.ports, vEmb (vInv v) = v) :
    let c' : Cell := ⟨c.ports.map vInv, c.verts.map vInv, c.edges.map eInv, c.face⟩
    ∃ cr' : CellRefinement M_tr c',
      cr'.faceA = ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ ∧
      cr'.faceB = ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩ ∧
      (∀ a b, cr'.chord a b = ⟨(cr.chord (vEmb a) (vEmb b)).1, Nat.lt_of_lt_of_le (cr.chord (vEmb a) (vEmb b)).2 hF⟩) := by
  intro c'
  let liftF (z : Fin M_c.F) : Fin M_tr.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩
  have hport_emb : ∀ u ∈ c'.ports, vEmb u ∈ c.ports ∧ vInv (vEmb u) = u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [hright v hv]; exact ⟨hv, rfl⟩
  have hlen : c'.ports.length = c.ports.length := List.length_map _
  let cr' : CellRefinement M_tr c' := {
    faceA := liftF cr.faceA
    faceB := liftF cr.faceB
    chord := fun a b => liftF (cr.chord (vEmb a) (vEmb b))
    faceB_eq_of_ne_two := fun h => congrArg liftF (cr.faceB_eq_of_ne_two (hlen ▸ h))
    faceA_ne_faceB_of_two := fun h hsf =>
      cr.faceA_ne_faceB_of_two (hlen ▸ h) ((hsfA cr.faceB).mp hsf)
    port_in_faceA := fun u hu => by
      obtain ⟨hv, hvu⟩ := hport_emb u hu
      obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceA (vEmb u) hv
      exact ⟨liftF z, ((hsfA z).mpr hzf.symm).symm, by rw [hlab z, hlz, Option.map_some, hvu]⟩
    port_in_faceB := fun u hu => by
      obtain ⟨hv, hvu⟩ := hport_emb u hu
      obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceB (vEmb u) hv
      exact ⟨liftF z, ((hsfB z).mpr hzf.symm).symm, by rw [hlab z, hlz, Option.map_some, hvu]⟩
    chord_lab := fun a ha b hb hab => by
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      obtain ⟨h1, h2⟩ := cr.chord_lab _ ha_p _ hb_p hne
      exact ⟨by rw [hlab, h1, Option.map_some, ha_inv],
        by rw [ht0, hlab, h2, Option.map_some, hb_inv]⟩
    chord_t0 := fun a ha b hb hab => by
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      rw [ht0]; exact congrArg liftF (cr.chord_t0 _ ha_p _ hb_p hne)
    chord_sameFace_faceA := fun a ha b hb hab => by
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      exact ((hsfA _).mpr (cr.chord_sameFace_faceA _ ha_p _ hb_p hne).symm).symm
    chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      rw [ht2]
      exact ((hsfB _).mpr (cr.chord_t2_faceB_of_two (hlen ▸ h2) _ ha_p _ hb_p hne).symm).symm
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      obtain ⟨ha'_p, ha'_inv⟩ := hport_emb a' ha'
      obtain ⟨hb'_p, hb'_inv⟩ := hport_emb b' hb'
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      have hne' : vEmb a' ≠ vEmb b' := fun h => hab' (by rw [← ha'_inv, ← hb'_inv, h])
      rw [hse, cr.chord_sameEdge_iff _ ha_p _ hb_p hne _ ha'_p _ hb'_p hne']
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨by rw [← ha_inv, ← ha'_inv, h1], by rw [← hb_inv, ← hb'_inv, h2]⟩
        · right; exact ⟨by rw [← ha_inv, ← hb'_inv, h1], by rw [← hb_inv, ← ha'_inv, h2]⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    tri_boundary := fun h3 z hz => by
      obtain ⟨w, rfl, hw⟩ := hsfA_mem z hz.symm
      obtain ⟨a0, ha0, b0, hb0, hab0, hse0⟩ := cr.tri_boundary (hlen ▸ h3) w hw.symm
      refine ⟨vInv a0, List.mem_map_of_mem ha0, vInv b0, List.mem_map_of_mem hb0,
        fun h => hab0 (hV_inj ha0 hb0 h), ?_⟩
      change M_tr.SameEdge (liftF w) (liftF (cr.chord (vEmb (vInv a0)) (vEmb (vInv b0))))
      rw [hright a0 ha0, hright b0 hb0, hse]
      exact hse0
    tri_t2_ne := fun h3 a ha b hb hab hsf => by
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      rw [ht2] at hsf
      exact cr.tri_t2_ne (hlen ▸ h3) _ ha_p _ hb_p hne ((hsfA _).mp hsf.symm).symm }
  exact ⟨cr', rfl, rfl, fun _ _ => rfl⟩

private theorem cellRefinement_cast_eq_cc {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂)
    (r : CellRefinement M c₁) :
    (h ▸ r).faceA = r.faceA ∧ (h ▸ r).faceB = r.faceB ∧
    ∀ a b, (h ▸ r).chord a b = r.chord a b := by
  subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩


public section

structure ChildTracedData {G : Graph} (H_c : Subgraph) (Ω_c : List ℕ)
    (M_c : NodeMap) (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k]) where
  S_c : Society
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  R_c : Rendition
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  T_c : TracedMap S_c R_c
  hF_tr : M_c.F ≤ T_c.map.F
  hS_c : S_c.IsValid
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hRc_center : R_c.center = 0
  hRc_len : R_c.cells.length = 1 + ordCells.length
  hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
    R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩
  hRc_cell_succ : ∀ k : Fin ordCells.length,
    R_c.cells[k.1 + 1]'(by omega) =
      ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩
  hlab_lift : ∀ z : Fin M_c.F, T_c.map.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ = (M_c.lab z).map vInv
  hMtr_se : ∀ a b : Fin M_c.F,
    T_c.map.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ M_c.SameEdge a b
  hctr_eq : T_c.centerFlag = ⟨centerF.1, Nat.lt_of_lt_of_le centerF.2 hF_tr⟩
  houter_eq : T_c.outerFlag = ⟨outerF.1, Nat.lt_of_lt_of_le outerF.2 hF_tr⟩
  hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v
  hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u
  hMtr_sfs : ∀ (Γ : List (Fin M_c.F)) (a b : Fin M_c.F),
    T_c.map.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ M_c.SameFaceSide Γ a b
  hchord_int : ∀ (j : Fin R_c.cells.length) (hj : j.1 ≠ R_c.center) (hk : isInt ⟨j.1 - 1, by omega⟩ = true) (a b : ℕ),
    (T_c.cellData j hj).chord a b =
      ⟨((intRef ⟨j.1 - 1, by omega⟩ hk).chord (emb.vEmb a) (emb.vEmb b)).1,
        Nat.lt_of_lt_of_le ((intRef ⟨j.1 - 1, by omega⟩ hk).chord (emb.vEmb a) (emb.vEmb b)).2 hF_tr⟩
  hshrunk_faceA : ∀ (Γ : List (Fin M_c.F)) (k : Fin ordCells.length) (hfk : ordCells[k].face < M_c.F),
    T_c.map.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      (T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by omega⟩)
      ⟨ordCells[k].face, Nat.lt_of_lt_of_le hfk hF_tr⟩

end

/-- Intermediate bundle after Step 1–2 (compacting `(H_c, Ω_c)` to `R_c` and refining all
boundary 2-terminal cells via `refineTwoPortList`). -/
private structure ChildBdryRefData {G : Graph} (H_c : Subgraph) (Ω_c : List ℕ)
    (M_c : NodeMap) (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (isInt : Fin ordCells.length → Bool) where
  S_c : Society
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  R_c : Rendition
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  hS_c : S_c.IsValid
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hRc_center : R_c.center = 0
  hRc_outer : R_c.outer = outerF.1
  hRc_mapF : R_c.map.F = M_c.F
  hRc_map_lab : ∀ z : Fin M_c.F, R_c.map.lab ⟨z.1, hRc_mapF.symm ▸ z.2⟩ = (M_c.lab z).map vInv
  htoR_sf : ∀ u v : Fin M_c.F,
    R_c.map.SameFace ⟨u.1, hRc_mapF.symm ▸ u.2⟩ ⟨v.1, hRc_mapF.symm ▸ v.2⟩ ↔ M_c.SameFace u v
  htoR_se : ∀ u v : Fin M_c.F,
    R_c.map.SameEdge ⟨u.1, hRc_mapF.symm ▸ u.2⟩ ⟨v.1, hRc_mapF.symm ▸ v.2⟩ ↔ M_c.SameEdge u v
  htoR_t0 : ∀ z : Fin M_c.F, (R_c.map.t0 ⟨z.1, hRc_mapF.symm ▸ z.2⟩).1 = (M_c.t0 z).1
  htoR_t2 : ∀ z : Fin M_c.F, (R_c.map.t2 ⟨z.1, hRc_mapF.symm ▸ z.2⟩).1 = (M_c.t2 z).1
  htoR_sfs : ∀ (Γ : List (Fin M_c.F)) (u v : Fin M_c.F),
    R_c.map.SameFaceSide (Γ.map fun z => ⟨z.1, hRc_mapF.symm ▸ z.2⟩)
      ⟨u.1, hRc_mapF.symm ▸ u.2⟩ ⟨v.1, hRc_mapF.symm ▸ v.2⟩ ↔ M_c.SameFaceSide Γ u v
  hRc_len : R_c.cells.length = 1 + ordCells.length
  hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
    R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩
  hRc_cell_succ : ∀ k : Fin ordCells.length,
    R_c.cells[k.1 + 1]'(by omega) =
      ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩
  hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v
  hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u
  bdryKs : List (Fin ordCells.length)
  hbdryKs_mem : ∀ k : Fin ordCells.length, k ∈ bdryKs ↔ isInt k = false
  bdryCells : List Cell
  hbdry_len : bdryCells.length = bdryKs.length
  hbdry_get : ∀ p : Fin bdryCells.length,
    bdryCells[p] = R_c.cells[(bdryKs[p.1]'(hbdry_len ▸ p.2)).1 + 1]'(by omega)
  bdryFaces : Fin bdryCells.length → Fin R_c.map.F
  hbdry_face : ∀ p : Fin bdryCells.length,
    (bdryFaces p).1 = ordCells[bdryKs[p.1]'(hbdry_len ▸ p.2)].face
  M_tr : NodeMap
  hF_tr : R_c.map.F ≤ M_tr.F
  bdryRefs : ∀ i : Fin bdryCells.length, CellRefinement M_tr bdryCells[i]
  hMtr_val : M_tr.IsValid
  hMtr_chi : M_tr.eulerChar = 2
  hMtr_lab : ∀ z : Fin R_c.map.F, M_tr.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ = R_c.map.lab z
  hMtr_node : ∀ v, M_tr.IsNode v ↔ R_c.map.IsNode v
  hMtr_t0 : ∀ z : Fin R_c.map.F, M_tr.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ =
    ⟨(R_c.map.t0 z).1, Nat.lt_of_lt_of_le (R_c.map.t0 z).2 hF_tr⟩
  hMtr_t2 : ∀ z : Fin R_c.map.F, M_tr.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ =
    ⟨(R_c.map.t2 z).1, Nat.lt_of_lt_of_le (R_c.map.t2 z).2 hF_tr⟩
  hMtr_se : ∀ a b : Fin R_c.map.F,
    M_tr.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ R_c.map.SameEdge a b
  hMtr_unt : ∀ u : Fin R_c.map.F, (∀ i : Fin bdryCells.length, ¬ R_c.map.SameFace (bdryFaces i) u) →
    (∀ v : Fin R_c.map.F,
      M_tr.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF_tr⟩ ↔ R_c.map.SameFace u v) ∧
    (∀ z : Fin M_tr.F, M_tr.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ z →
      ∃ w : Fin R_c.map.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF_tr⟩ ∧ R_c.map.SameFace u w) ∧
    (∀ ω : List ℕ, R_c.map.AppearsAround u ω → M_tr.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ ω)
  hMtr_ne_unt : ∀ (i : Fin bdryCells.length) (u : Fin R_c.map.F),
    (∀ j : Fin bdryCells.length, ¬ R_c.map.SameFace (bdryFaces j) u) →
    ¬ M_tr.SameFace (bdryRefs i).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ ∧
    ¬ M_tr.SameFace (bdryRefs i).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩
  hMtr_ne_tl : ∀ i j : Fin bdryCells.length, i ≠ j →
    ¬ M_tr.SameFace (bdryRefs i).faceA (bdryRefs j).faceA ∧
    ¬ M_tr.SameFace (bdryRefs i).faceA (bdryRefs j).faceB ∧
    ¬ M_tr.SameFace (bdryRefs i).faceB (bdryRefs j).faceA ∧
    ¬ M_tr.SameFace (bdryRefs i).faceB (bdryRefs j).faceB
  hMtr_ch_old : ∀ (i : Fin bdryCells.length),
    ∀ a ∈ bdryCells[i].ports, ∀ b ∈ bdryCells[i].ports, a ≠ b →
    ∀ z : Fin R_c.map.F, ¬ M_tr.SameEdge ((bdryRefs i).chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩
  hMtr_ch_tl : ∀ (i j : Fin bdryCells.length), i ≠ j →
    ∀ a ∈ bdryCells[i].ports, ∀ b ∈ bdryCells[i].ports, a ≠ b →
    ∀ a' ∈ bdryCells[j].ports, ∀ b' ∈ bdryCells[j].ports, a' ≠ b' →
      ¬ M_tr.SameEdge ((bdryRefs i).chord a b) ((bdryRefs j).chord a' b')
  hMtr_sfs : ∀ (Γ : List (Fin R_c.map.F)) (a b : Fin R_c.map.F),
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ R_c.map.SameFaceSide Γ a b
  hMtr_face_sfs : ∀ (i : Fin bdryCells.length) (Γ : List (Fin R_c.map.F)),
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      (bdryRefs i).faceA ⟨(bdryFaces i).1, Nat.lt_of_lt_of_le (bdryFaces i).2 hF_tr⟩ ∧
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      (bdryRefs i).faceB ⟨(bdryFaces i).1, Nat.lt_of_lt_of_le (bdryFaces i).2 hF_tr⟩

/-- Indices in `ordCells` of unrefined 2-terminal boundary cells (`isInt k = false`). -/
@[expose] public def childBdryKs {ordCells : List Cell} (isInt : Fin ordCells.length → Bool) :
    List (Fin ordCells.length) :=
  (List.finRange ordCells.length).filter fun k => !isInt k

/-- Relabeled boundary 2-terminal cells of the child rendition to be refined. -/
@[expose] public def childBdryCells (vInv eInv : ℕ → ℕ) (ordCells : List Cell)
    (isInt : Fin ordCells.length → Bool) : List Cell :=
  (childBdryKs isInt).map fun k =>
    ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩

/-- Faces of `childBdryCells` inside `((Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).relabel vInv eInv).map`. -/
@[expose] public def childBdryFaces {G : Graph} {H_c : Subgraph} {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF : Fin M_c.F) (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (vInv eInv : ℕ → ℕ) (isInt : Fin ordCells.length → Bool) :
    Fin (childBdryCells vInv eInv ordCells isInt).length →
      Fin ((Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).relabel vInv eInv).map.F := fun p =>
  let k := (childBdryKs isInt)[p.1]'(by simpa [childBdryCells] using p.2)
  ⟨ordCells[k].face, (hR_host.2.2.2.2.1 ordCells[k] (List.mem_cons_of_mem c_ctr (List.getElem_mem k.2))).2.2.2.1⟩

private def buildChildBdryRef_of_refine {G : Graph} {H_c : Subgraph}
    {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (S_c : Society) (emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c)
    (vInv eInv : ℕ → ℕ)
    (hS_c : S_c.IsValid)
    (hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u)
    (hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i)
    (he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    (ref : TwoPortRefinement ((Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).relabel vInv eInv).map
      (childBdryCells vInv eInv ordCells isInt)
      (childBdryFaces outerF c_ctr ordCells hR_host vInv eInv isInt)) :
    ChildBdryRefData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt := by
  let R_host : Rendition := ⟨M_c, outerF.1, c_ctr :: ordCells, 0⟩
  let R_c : Rendition := R_host.relabel vInv eInv
  have hR_c : R_c.IsRendition S_c :=
    Rendition.relabel_pullback_isRendition emb hS_c hv_left hv_right he_right hR_host
  have hRc_len : R_c.cells.length = 1 + ordCells.length := by
    simp [R_c, Rendition.relabel, R_host]; omega
  have hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
      R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩ :=
    fun _ => rfl
  have hRc_cell_succ : ∀ k : Fin ordCells.length,
      R_c.cells[k.1 + 1]'(by omega) =
        ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩ :=
    fun k => by simp [R_c, Rendition.relabel, R_host]
  have hRc_ctr : R_c.center = 0 := rfl
  have hCyl_c : R_c.IsCylindrical := by
    refine ⟨by omega, fun j hj => ?_⟩
    have hj0 : j.1 ≠ 0 := by rw [← hRc_ctr]; exact hj
    let k : Fin ordCells.length := ⟨j.1 - 1, by omega⟩
    have hjk : j.1 = k.1 + 1 := by dsimp only [k]; omega
    have hget : R_c.cells[j] = R_c.cells[k.1 + 1]'(by omega) := by simp only [Fin.getElem_fin, hjk]
    rw [hget, hRc_cell_succ k]; simp only [List.length_map]
    exact hord_le3 ordCells[k] (List.getElem_mem k.2)
  let bdryKs : List (Fin ordCells.length) := childBdryKs isInt
  let bdryCells : List Cell := childBdryCells vInv eInv ordCells isInt
  let bdryFaces : Fin bdryCells.length → Fin R_c.map.F := childBdryFaces outerF c_ctr ordCells hR_host vInv eInv isInt
  have hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v := by
    intro v hv; constructor
    · rintro ⟨z, hz⟩
      simp only [R_c, Rendition.relabel, R_host, Option.map_eq_some_iff] at hz
      obtain ⟨w, hlw, hvw⟩ := hz
      have hwV : w ∈ H_c.verts := hR_host.2.2.1 w ⟨z, hlw⟩
      have hweq : w = v := by rw [← (hv_right w hwV).1, ← (hv_right v hv).1, hvw]
      exact ⟨z, hweq ▸ hlw⟩
    · rintro ⟨z, hlv⟩; exact ⟨z, by simp [R_c, Rendition.relabel, R_host, hlv]⟩
  have hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u := by
    intro u ⟨z, hz⟩
    simp only [R_c, Rendition.relabel, R_host, Option.map_eq_some_iff] at hz
    obtain ⟨v, hlv, hvu⟩ := hz; exact ⟨z, v, hlv, hvu⟩
  exact ⟨S_c, emb, vInv, eInv, R_c, hR_c, hCyl_c, hS_c, hv_left, hv_right, he_left, he_right,
    rfl, rfl, rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun Γ u v => (congrArg (fun l => M_c.SameFaceSide l u v)
      (List.ext_getElem (List.length_map _) fun i hi1 hi2 => (List.getElem_map _).trans (Fin.ext rfl))).to_iff,
    hRc_len, hRc_cell_zero, hRc_cell_succ, hnode_pull, hnode_Rc,
    bdryKs, fun k => by simp [bdryKs, childBdryKs], bdryCells, List.length_map _,
    fun p => by
      have hp : p.1 < bdryKs.length := by simpa [bdryCells, childBdryCells] using p.2
      have h1 : bdryCells[p.1]'p.2 =
          ⟨ordCells[bdryKs[p.1]'hp].ports.map vInv, ordCells[bdryKs[p.1]'hp].verts.map vInv,
           ordCells[bdryKs[p.1]'hp].edges.map eInv, ordCells[bdryKs[p.1]'hp].face⟩ :=
        List.getElem_map _
      exact h1.trans (hRc_cell_succ (bdryKs[p.1]'hp)).symm,
    bdryFaces, fun _ => rfl, ref.M', ref.hF, ref.refs, ref.valid, ref.euler, ref.lab_old, ref.isNode_iff,
    ref.t0_old, ref.t2_old, ref.sameEdge_old, ref.untouched, ref.refs_ne_untouched, ref.faces_disjoint,
    ref.chord_not_sameEdge_old, ref.chords_disjoint, ref.sfs_old_iff, ref.sfs_face⟩

private theorem buildChildBdryRef_aux {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_nd : Ω_c.Nodup) (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (hbdry_two : ∀ k : Fin ordCells.length, isInt k = false → ordCells[k].ports.length = 2) :
    Nonempty (ChildBdryRefData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt) := by
  classical
  let socBundle := Subgraph.toSocietyEmbed G H_c hH_c Ω_c hΩ_nd hΩ_sub
  let S_c := socBundle.1
  let emb := socBundle.2.1
  let vInv := socBundle.2.2.1.1
  let eInv := socBundle.2.2.1.2
  have hS_c : S_c.IsValid := socBundle.2.2.2.1
  have hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u := socBundle.2.2.2.2.1
  have hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n := socBundle.2.2.2.2.2.1
  have he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i := socBundle.2.2.2.2.2.2.1
  have he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m := socBundle.2.2.2.2.2.2.2
  let R_host : Rendition := ⟨M_c, outerF.1, c_ctr :: ordCells, 0⟩
  let R_c : Rendition := R_host.relabel vInv eInv
  have hR_c : R_c.IsRendition S_c :=
    Rendition.relabel_pullback_isRendition emb hS_c hv_left hv_right he_right hR_host
  have hRc_cell_succ : ∀ k : Fin ordCells.length,
      R_c.cells[k.1 + 1]'(by simp [R_c, Rendition.relabel, R_host]) =
        ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩ :=
    fun k => by simp [R_c, Rendition.relabel, R_host]
  let bdryKs : List (Fin ordCells.length) := childBdryKs isInt
  have hbdryKs_nd : bdryKs.Nodup := (List.nodup_finRange _).filter _
  let bdryCells : List Cell := childBdryCells vInv eInv ordCells isInt
  have hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F := fun k =>
    (hR_host.2.2.2.2.1 ordCells[k] (List.mem_cons_of_mem c_ctr (List.getElem_mem k.2))).2.2.2.1
  let bdryFaces : Fin bdryCells.length → Fin R_c.map.F := childBdryFaces outerF c_ctr ordCells hR_host vInv eInv isInt
  have hbdry_cs : ∀ p : Fin bdryCells.length,
      bdryCells[p].ports.length = 2 ∧ bdryCells[p].ports.Nodup ∧ R_c.map.AppearsAround (bdryFaces p) bdryCells[p].ports := by
    intro p
    have hp : p.1 < bdryKs.length := by simpa [bdryCells, childBdryCells] using p.2
    let k := bdryKs[p.1]'hp
    have hk_false : isInt k = false := by
      have hm := List.getElem_mem hp
      simp only [bdryKs, childBdryKs, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hm
      exact hm
    have hget_c : bdryCells[p] = R_c.cells[k.1 + 1]'(by simp [R_c, Rendition.relabel, R_host]) :=
      (List.getElem_map _).trans (hRc_cell_succ k).symm
    have hcp := hR_c.cell_props (List.getElem_mem (show k.1 + 1 < R_c.cells.length by simp [R_c, Rendition.relabel, R_host]))
    rw [hget_c]
    refine ⟨?_, hcp.1, ?_⟩
    · rw [hRc_cell_succ k]; simp only [List.length_map]; exact hbdry_two k hk_false
    · have hf_eq : bdryFaces p = ⟨(R_c.cells[k.1 + 1]'(by simp [R_c, Rendition.relabel, R_host])).face, hcp.2.2.2.1⟩ := by
        apply Fin.ext; dsimp only [bdryFaces, childBdryFaces]; rw [hRc_cell_succ k]
      rw [hf_eq]; exact hcp.2.2.2.2
  have hbdry_disj : ∀ p₁ p₂ : Fin bdryCells.length, p₁ ≠ p₂ → ¬ R_c.map.SameFace (bdryFaces p₁) (bdryFaces p₂) := by
    intro p₁ p₂ hne
    have hp1 : p₁.1 < bdryKs.length := by simpa [bdryCells, childBdryCells] using p₁.2
    have hp2 : p₂.1 < bdryKs.length := by simpa [bdryCells, childBdryCells] using p₂.2
    have hkne : bdryKs[p₁.1]'hp1 ≠ bdryKs[p₂.1]'hp2 := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hbdryKs_nd).mp h))
    have hne_rc : (⟨(bdryKs[p₁.1]'hp1).1 + 1, by simp only [List.length_cons]; exact Nat.succ_lt_succ (bdryKs[p₁.1]'hp1).2⟩ : Fin (c_ctr :: ordCells).length) ≠
        ⟨(bdryKs[p₂.1]'hp2).1 + 1, by simp only [List.length_cons]; exact Nat.succ_lt_succ (bdryKs[p₂.1]'hp2).2⟩ := fun h =>
      hkne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    exact hR_host.2.2.2.2.2.2.1 _ _ hne_rc (hord_f_lt _) (hord_f_lt _)
  obtain ⟨ref⟩ := exists_twoPortRefinement bdryCells hR_c.1 hR_c.2.1 bdryFaces hbdry_cs hbdry_disj
  exact ⟨buildChildBdryRef_of_refine outerF centerF c_ctr ordCells hR_host hord_le3 isInt
    S_c emb vInv eInv hS_c hv_left hv_right he_left he_right ref⟩


public section

private noncomputable def buildChildTraced_of_bdryRef {G : Graph} {H_c : Subgraph}
    {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hc_ctr_face : c_ctr.face = centerF.1)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (hint_faceA : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (hfk : ordCells[k].face < M_c.F),
      M_c.SameFace (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩)
    (hint_ne_outer : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA outerF ∧ ¬ M_c.SameFace (intRef k hk).faceB outerF)
    (hint_ne_center : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA centerF ∧ ¬ M_c.SameFace (intRef k hk).faceB centerF)
    (hint_ne_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = true)
      (j : Fin ordCells.length), isInt j = false → ∀ (hj : ordCells[j].face < M_c.F),
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceA ∧
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceB)
    (hint_faces_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceB ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceB)
    (hint_chords_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ ordCells[k₁].ports, ∀ b ∈ ordCells[k₁].ports, a ≠ b →
      ∀ a' ∈ ordCells[k₂].ports, ∀ b' ∈ ordCells[k₂].ports, a' ≠ b' →
        ¬ M_c.SameEdge ((intRef k₁ hk₁).chord a b) ((intRef k₂ hk₂).chord a' b'))
    (b : ChildBdryRefData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt) :
    ChildTracedData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt intRef := by
  classical
  have hF_tr : M_c.F ≤ b.M_tr.F := b.hRc_mapF ▸ b.hF_tr
  let toR (z : Fin M_c.F) : Fin b.R_c.map.F := ⟨z.1, b.hRc_mapF.symm ▸ z.2⟩
  let liftF (z : Fin M_c.F) : Fin b.M_tr.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩
  have htoR_sf := b.htoR_sf
  have htoR_se := b.htoR_se
  have htoR_t0 := b.htoR_t0
  have htoR_t2 := b.htoR_t2
  have htoR_sfs := b.htoR_sfs
  have hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F := fun k =>
    (hR_host.2.2.2.2.1 ordCells[k] (List.mem_cons_of_mem c_ctr (List.getElem_mem k.2))).2.2.2.1
  have hbdry_face_eq : ∀ p : Fin b.bdryCells.length,
      b.bdryFaces p = toR ⟨ordCells[b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)].face, hord_f_lt _⟩ :=
    fun p => Fin.ext (b.hbdry_face p)
  have hlab_lift : ∀ z : Fin M_c.F, b.M_tr.lab (liftF z) = (M_c.lab z).map b.vInv := fun z =>
    (b.hMtr_lab (toR z)).trans (b.hRc_map_lab z)
  have hMtr_t0' : ∀ z : Fin M_c.F, b.M_tr.t0 (liftF z) = liftF (M_c.t0 z) := fun z =>
    (b.hMtr_t0 (toR z)).trans (Fin.ext (htoR_t0 z))
  have hMtr_t2' : ∀ z : Fin M_c.F, b.M_tr.t2 (liftF z) = liftF (M_c.t2 z) := fun z =>
    (b.hMtr_t2 (toR z)).trans (Fin.ext (htoR_t2 z))
  have hMtr_se' : ∀ u v : Fin M_c.F, b.M_tr.SameEdge (liftF u) (liftF v) ↔ M_c.SameEdge u v := fun u v =>
    (b.hMtr_se (toR u) (toR v)).trans (htoR_se u v)
  have hMtr_sfs' : ∀ (Γ : List (Fin M_c.F)) (u v : Fin M_c.F),
      b.M_tr.SameFaceSide (Γ.map liftF) (liftF u) (liftF v) ↔ M_c.SameFaceSide Γ u v := fun Γ u v => by
    have hmap : Γ.map liftF = (Γ.map toR).map (fun z : Fin b.R_c.map.F => ⟨z.1, Nat.lt_of_lt_of_le z.2 b.hF_tr⟩) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact (b.hMtr_sfs (Γ.map toR) (toR u) (toR v)).trans (htoR_sfs Γ u v)
  have hbdry_not_outer : ∀ p : Fin b.bdryCells.length, ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR outerF) := fun p => by
    rw [hbdry_face_eq p, htoR_sf]
    exact hR_host.2.2.2.2.2.1 _ (List.mem_cons_of_mem c_ctr (List.getElem_mem (b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)).2)) _ outerF.2
  have hbdry_not_ctr : ∀ p : Fin b.bdryCells.length, ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR centerF) := fun p => by
    rw [hbdry_face_eq p, htoR_sf]
    have h0ne : (⟨(b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)).1 + 1, by simp⟩ : Fin (c_ctr :: ordCells).length) ≠ ⟨0, by simp⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hdisj := hR_host.2.2.2.2.2.2.1 _ _ h0ne (hord_f_lt _) (hc_ctr_face.symm ▸ centerF.2)
    have hcf : (⟨(c_ctr :: ordCells)[0].face, hc_ctr_face.symm ▸ centerF.2⟩ : Fin M_c.F) = centerF :=
      Fin.ext hc_ctr_face
    change ¬ M_c.SameFace ⟨ordCells[b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)].face, hord_f_lt _⟩
      ⟨(c_ctr :: ordCells)[0].face, hc_ctr_face.symm ▸ centerF.2⟩ at hdisj
    rw [hcf] at hdisj; exact hdisj
  have hbdry_not_int : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (p : Fin b.bdryCells.length),
      ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR (intRef k hk).faceA) ∧
      ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR (intRef k hk).faceB) := fun k hk p => by
    rw [hbdry_face_eq p, htoR_sf, htoR_sf]
    have hj_false : isInt (b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)) = false :=
      (b.hbdryKs_mem _).mp (List.getElem_mem (b.hbdry_len ▸ p.2))
    exact hint_ne_bdry k hk _ hj_false (hord_f_lt _)
  have hV_inj_cell : ∀ (k : Fin ordCells.length), Set.InjOn b.vInv {v | v ∈ ordCells[k].ports} := by
    intro k v₁ hv₁ v₂ hv₂ hab
    have h1V := (hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v₁
      ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.1 v₁ hv₁)
    have h2V := (hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v₂
      ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.1 v₂ hv₂)
    rw [← (b.hv_right v₁ h1V).1, ← (b.hv_right v₂ h2V).1, hab]
  have hright_cell : ∀ (k : Fin ordCells.length), ∀ v ∈ ordCells[k].ports, b.emb.vEmb (b.vInv v) = v := fun k v hv =>
    (b.hv_right v ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v
      ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.1 v hv))).1
  have hint_lifted : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ∃ cr' : CellRefinement b.M_tr (b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; omega)),
        cr'.faceA = liftF (intRef k hk).faceA ∧
        cr'.faceB = liftF (intRef k hk).faceB ∧
        ∀ x y, cr'.chord x y = liftF ((intRef k hk).chord (b.emb.vEmb x) (b.emb.vEmb y)) := by
    intro k hk
    have huntA := b.hMtr_unt (toR (intRef k hk).faceA) (fun p => (hbdry_not_int k hk p).1)
    have huntB := b.hMtr_unt (toR (intRef k hk).faceB) (fun p => (hbdry_not_int k hk p).2)
    obtain ⟨cr', hfA, hfB, hch⟩ := liftRelabel_cellRefinement (intRef k hk) b.vInv b.eInv
      (hV_inj_cell k) hF_tr hlab_lift hMtr_t0' hMtr_t2' hMtr_se'
      (fun v => (huntA.1 (toR v)).trans (htoR_sf _ _))
      (fun z hz => let ⟨w, hw, hsf⟩ := huntA.2.1 z hz; ⟨⟨w.1, b.hRc_mapF ▸ w.2⟩, hw, (htoR_sf _ _).mp hsf⟩)
      (fun v => (huntB.1 (toR v)).trans (htoR_sf _ _))
      b.emb.vEmb (hright_cell k)
    refine ⟨(b.hRc_cell_succ k).symm ▸ cr', ?_, ?_, ?_⟩
    · exact (cellRefinement_cast_eq_cc _ _).1.trans hfA
    · exact (cellRefinement_cast_eq_cc _ _).2.1.trans hfB
    · intro x y; exact ((cellRefinement_cast_eq_cc _ _).2.2 x y).trans (hch x y)
  have hcell_idx_eq : ∀ {x y : ℕ} (hx : x < b.R_c.cells.length) (hy : y < b.R_c.cells.length),
      x = y → b.R_c.cells[x]'hx = b.R_c.cells[y]'hy := fun _ _ h => by subst h; rfl
  let ordRef : ∀ k : Fin ordCells.length, CellRefinement b.M_tr (b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; omega)) := fun k =>
    if hk : isInt k = true then (hint_lifted k hk).choose
    else
      have hkf : isInt k = false := Bool.eq_false_iff.mpr hk
      have hkm : k ∈ b.bdryKs := (b.hbdryKs_mem k).mpr hkf
      let p : Fin b.bdryCells.length := ⟨b.bdryKs.idxOf k, by rw [b.hbdry_len]; exact List.idxOf_lt_length_iff.mpr hkm⟩
      have hcp : b.bdryCells[p] = b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; omega) := by
        have h2 : b.bdryKs[p.1]'(b.hbdry_len ▸ p.2) = k := List.getElem_idxOf _
        exact (b.hbdry_get p).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val h2)))
      hcp ▸ b.bdryRefs p
  have hordRef_int : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      (ordRef k).faceA = liftF (intRef k hk).faceA ∧
      (ordRef k).faceB = liftF (intRef k hk).faceB ∧
      ∀ x y, (ordRef k).chord x y = liftF ((intRef k hk).chord (b.emb.vEmb x) (b.emb.vEmb y)) := fun k hk => by
    dsimp only [ordRef]; rw [dite_eq_left hk]; exact (hint_lifted k hk).choose_spec
  have hordRef_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = false),
      ∃ p : Fin b.bdryCells.length, b.bdryKs[p.1]'(b.hbdry_len ▸ p.2) = k ∧
        (ordRef k).faceA = (b.bdryRefs p).faceA ∧
        (ordRef k).faceB = (b.bdryRefs p).faceB ∧
        ∀ x y, (ordRef k).chord x y = (b.bdryRefs p).chord x y := fun k hk => by
    have hnot : ¬ isInt k = true := by rw [hk]; exact Bool.noConfusion
    have hkm : k ∈ b.bdryKs := (b.hbdryKs_mem k).mpr hk
    let p : Fin b.bdryCells.length := ⟨b.bdryKs.idxOf k, by rw [b.hbdry_len]; exact List.idxOf_lt_length_iff.mpr hkm⟩
    have hkp : b.bdryKs[p.1]'(b.hbdry_len ▸ p.2) = k := List.getElem_idxOf _
    refine ⟨p, hkp, ?_, ?_, ?_⟩
    · dsimp only [ordRef]; rw [dite_eq_right hnot]; exact (cellRefinement_cast_eq_cc _ _).1
    · dsimp only [ordRef]; rw [dite_eq_right hnot]; exact (cellRefinement_cast_eq_cc _ _).2.1
    · intro x y; dsimp only [ordRef]; rw [dite_eq_right hnot]; exact (cellRefinement_cast_eq_cc _ _).2.2 x y
  let cellData_c : ∀ j : Fin b.R_c.cells.length, j.1 ≠ b.R_c.center → CellRefinement b.M_tr b.R_c.cells[j] := fun j hj =>
    have hj0 : j.1 ≠ 0 := by rw [← b.hRc_center]; exact hj
    have hidx : (j.1 - 1) + 1 = j.1 := by omega
    have hjk : b.R_c.cells[(j.1 - 1) + 1]'(by have := b.hRc_len; omega) = b.R_c.cells[j] := hcell_idx_eq _ j.2 hidx
    hjk ▸ ordRef ⟨j.1 - 1, by have := b.hRc_len; omega⟩
  have hcd_eq : ∀ (j : Fin b.R_c.cells.length) (hj : j.1 ≠ b.R_c.center),
      let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; omega⟩
      (cellData_c j hj).faceA = (ordRef k).faceA ∧
      (cellData_c j hj).faceB = (ordRef k).faceB ∧
      ∀ x y, (cellData_c j hj).chord x y = (ordRef k).chord x y := fun j hj => by
    dsimp only [cellData_c]; exact cellRefinement_cast_eq_cc _ _
  have houter_rc : toR outerF = ⟨b.R_c.outer, b.hR_c.outer_appears.1⟩ := Fin.ext b.hRc_outer.symm
  have hctr_rc : ∀ h0 : b.R_c.center < b.R_c.cells.length,
      toR centerF = ⟨(b.R_c.cells[b.R_c.center]'h0).face,
        (b.hR_c.cell_props (List.getElem_mem h0)).2.2.2.1⟩ := fun h0 => by
    apply Fin.ext; dsimp only [toR]
    rw [hcell_idx_eq h0 (by have := b.hRc_len; omega) b.hRc_center, b.hRc_cell_zero]
    exact hc_ctr_face.symm
  let T_c : TracedMap b.S_c b.R_c := {
    map := b.M_tr
    valid := b.hMtr_val
    sphere := b.hMtr_chi
    hF := b.hF_tr
    lab_old := b.hMtr_lab
    isNode_iff := b.hMtr_node
    outerFlag := liftF outerF
    outer_appears := (b.hMtr_unt (toR outerF) hbdry_not_outer).2.2 b.S_c.sites (houter_rc ▸ b.hR_c.outer_appears.2)
    centerFlag := liftF centerF
    center_appears := fun h0 =>
      (b.hMtr_unt (toR centerF) hbdry_not_ctr).2.2 _ (hctr_rc h0 ▸ (b.hR_c.cell_props (List.getElem_mem h0)).2.2.2.2)
    outer_ne_center := fun h => by
      have h1 := (htoR_sf outerF centerF).mp (((b.hMtr_unt (toR outerF) hbdry_not_outer).1 (toR centerF)).mp h)
      have hcf : (⟨c_ctr.face, hc_ctr_face.symm ▸ centerF.2⟩ : Fin M_c.F) = centerF := Fin.ext hc_ctr_face
      have hne := hR_host.2.2.2.2.2.1 c_ctr List.mem_cons_self (hc_ctr_face.symm ▸ centerF.2) outerF.2
      rw [hcf] at hne; exact hne h1.symm
    cellData := cellData_c
    cell_ne_outer := fun j hj => by
      obtain ⟨hfA, hfB, _⟩ := hcd_eq j hj
      rw [hfA, hfB]
      let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; omega⟩
      rcases hk : isInt k with _ | _
      · obtain ⟨p, _, hpA, hpB, _⟩ := hordRef_bdry k hk
        rw [hpA, hpB]; exact b.hMtr_ne_unt p (toR outerF) hbdry_not_outer
      · obtain ⟨hiA, hiB, _⟩ := hordRef_int k hk
        rw [hiA, hiB,
          (b.hMtr_unt (toR (intRef k hk).faceA) (fun p => (hbdry_not_int k hk p).1)).1 (toR outerF),
          (b.hMtr_unt (toR (intRef k hk).faceB) (fun p => (hbdry_not_int k hk p).2)).1 (toR outerF),
          htoR_sf, htoR_sf]
        exact hint_ne_outer k hk
    cell_ne_center := fun j hj => by
      obtain ⟨hfA, hfB, _⟩ := hcd_eq j hj
      rw [hfA, hfB]
      let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; omega⟩
      rcases hk : isInt k with _ | _
      · obtain ⟨p, _, hpA, hpB, _⟩ := hordRef_bdry k hk
        rw [hpA, hpB]; exact b.hMtr_ne_unt p (toR centerF) hbdry_not_ctr
      · obtain ⟨hiA, hiB, _⟩ := hordRef_int k hk
        rw [hiA, hiB,
          (b.hMtr_unt (toR (intRef k hk).faceA) (fun p => (hbdry_not_int k hk p).1)).1 (toR centerF),
          (b.hMtr_unt (toR (intRef k hk).faceB) (fun p => (hbdry_not_int k hk p).2)).1 (toR centerF),
          htoR_sf, htoR_sf]
        exact hint_ne_center k hk
    cells_face_disjoint := fun j₁ j₂ hj₁ hj₂ hne => by
      obtain ⟨hfA1, hfB1, _⟩ := hcd_eq j₁ hj₁
      obtain ⟨hfA2, hfB2, _⟩ := hcd_eq j₂ hj₂
      rw [hfA1, hfB1, hfA2, hfB2]
      let k₁ : Fin ordCells.length := ⟨j₁.1 - 1, by have := b.hRc_len; omega⟩
      let k₂ : Fin ordCells.length := ⟨j₂.1 - 1, by have := b.hRc_len; omega⟩
      have hkne : k₁ ≠ k₂ := fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; have hc := b.hRc_center; change j₁.1 - 1 = j₂.1 - 1 at hv; omega))
      rcases hk1 : isInt k₁ with _ | _ <;> rcases hk2 : isInt k₂ with _ | _
      · obtain ⟨p₁, hp1, hA1, hB1, _⟩ := hordRef_bdry k₁ hk1
        obtain ⟨p₂, hp2, hA2, hB2, _⟩ := hordRef_bdry k₂ hk2
        rw [hA1, hB1, hA2, hB2]
        exact b.hMtr_ne_tl p₁ p₂ fun hp => hkne (hp1.symm.trans ((congrArg (fun q : Fin b.bdryCells.length => b.bdryKs[q.1]'(b.hbdry_len ▸ q.2)) hp).trans hp2))
      · obtain ⟨p₁, _, hA1, hB1, _⟩ := hordRef_bdry k₁ hk1
        obtain ⟨hA2, hB2, _⟩ := hordRef_int k₂ hk2
        rw [hA1, hB1, hA2, hB2]
        have h1 := b.hMtr_ne_unt p₁ (toR (intRef k₂ hk2).faceA) (fun p => (hbdry_not_int k₂ hk2 p).1)
        have h2 := b.hMtr_ne_unt p₁ (toR (intRef k₂ hk2).faceB) (fun p => (hbdry_not_int k₂ hk2 p).2)
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      · obtain ⟨hA1, hB1, _⟩ := hordRef_int k₁ hk1
        obtain ⟨p₂, _, hA2, hB2, _⟩ := hordRef_bdry k₂ hk2
        rw [hA1, hB1, hA2, hB2]
        have h1 := b.hMtr_ne_unt p₂ (toR (intRef k₁ hk1).faceA) (fun p => (hbdry_not_int k₁ hk1 p).1)
        have h2 := b.hMtr_ne_unt p₂ (toR (intRef k₁ hk1).faceB) (fun p => (hbdry_not_int k₁ hk1 p).2)
        exact ⟨fun h => h1.1 h.symm, fun h => h1.2 h.symm, fun h => h2.1 h.symm, fun h => h2.2 h.symm⟩
      · obtain ⟨hA1, hB1, _⟩ := hordRef_int k₁ hk1
        obtain ⟨hA2, hB2, _⟩ := hordRef_int k₂ hk2
        rw [hA1, hB1, hA2, hB2,
          (b.hMtr_unt (toR (intRef k₁ hk1).faceA) (fun p => (hbdry_not_int k₁ hk1 p).1)).1 (toR (intRef k₂ hk2).faceA),
          (b.hMtr_unt (toR (intRef k₁ hk1).faceA) (fun p => (hbdry_not_int k₁ hk1 p).1)).1 (toR (intRef k₂ hk2).faceB),
          (b.hMtr_unt (toR (intRef k₁ hk1).faceB) (fun p => (hbdry_not_int k₁ hk1 p).2)).1 (toR (intRef k₂ hk2).faceA),
          (b.hMtr_unt (toR (intRef k₁ hk1).faceB) (fun p => (hbdry_not_int k₁ hk1 p).2)).1 (toR (intRef k₂ hk2).faceB),
          htoR_sf, htoR_sf, htoR_sf, htoR_sf]
        exact hint_faces_disj k₁ k₂ hk1 hk2 hkne
    chords_disjoint_cells := fun j₁ j₂ hj₁ hj₂ hne x hx y hy hxy x' hx' y' hy' hxy' => by
      obtain ⟨_, _, hch1⟩ := hcd_eq j₁ hj₁
      obtain ⟨_, _, hch2⟩ := hcd_eq j₂ hj₂
      rw [hch1, hch2]
      let k₁ : Fin ordCells.length := ⟨j₁.1 - 1, by have := b.hRc_len; omega⟩
      let k₂ : Fin ordCells.length := ⟨j₂.1 - 1, by have := b.hRc_len; omega⟩
      have hkne : k₁ ≠ k₂ := fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; have hc := b.hRc_center; change j₁.1 - 1 = j₂.1 - 1 at hv; omega))
      have hget1 : b.R_c.cells[j₁] = b.R_c.cells[k₁.1 + 1]'(by have := b.hRc_len; omega) :=
        hcell_idx_eq j₁.2 _ (by have := b.hRc_center; dsimp only [k₁]; omega)
      have hget2 : b.R_c.cells[j₂] = b.R_c.cells[k₂.1 + 1]'(by have := b.hRc_len; omega) :=
        hcell_idx_eq j₂.2 _ (by have := b.hRc_center; dsimp only [k₂]; omega)
      have hport_in : ∀ (k : Fin ordCells.length) {u : ℕ}, u ∈ (b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; omega)).ports →
          b.emb.vEmb u ∈ ordCells[k].ports ∧ b.vInv (b.emb.vEmb u) = u := fun k u hu => by
        rw [b.hRc_cell_succ k, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        rw [hright_cell k v hv]; exact ⟨hv, rfl⟩
      rcases hk1 : isInt k₁ with _ | _ <;> rcases hk2 : isInt k₂ with _ | _
      · obtain ⟨p₁, hp1, _, _, hch_b1⟩ := hordRef_bdry k₁ hk1
        obtain ⟨p₂, hp2, _, _, hch_b2⟩ := hordRef_bdry k₂ hk2
        rw [hch_b1, hch_b2]
        have hbc1 : b.bdryCells[p₁] = b.R_c.cells[k₁.1 + 1]'(by have := b.hRc_len; omega) :=
          (b.hbdry_get p₁).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp1)))
        have hbc2 : b.bdryCells[p₂] = b.R_c.cells[k₂.1 + 1]'(by have := b.hRc_len; omega) :=
          (b.hbdry_get p₂).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp2)))
        exact b.hMtr_ch_tl p₁ p₂
          (fun hp => hkne (hp1.symm.trans ((congrArg (fun q : Fin b.bdryCells.length => b.bdryKs[q.1]'(b.hbdry_len ▸ q.2)) hp).trans hp2)))
          x (hbc1.symm ▸ hget1 ▸ hx) y (hbc1.symm ▸ hget1 ▸ hy) hxy
          x' (hbc2.symm ▸ hget2 ▸ hx') y' (hbc2.symm ▸ hget2 ▸ hy') hxy'
      · obtain ⟨p₁, hp1, _, _, hch_b1⟩ := hordRef_bdry k₁ hk1
        obtain ⟨_, _, hch_i2⟩ := hordRef_int k₂ hk2
        rw [hch_b1, hch_i2]
        have hbc1 : b.bdryCells[p₁] = b.R_c.cells[k₁.1 + 1]'(by have := b.hRc_len; omega) :=
          (b.hbdry_get p₁).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp1)))
        exact b.hMtr_ch_old p₁ x (hbc1.symm ▸ hget1 ▸ hx) y (hbc1.symm ▸ hget1 ▸ hy) hxy (toR _)
      · obtain ⟨_, _, hch_i1⟩ := hordRef_int k₁ hk1
        obtain ⟨p₂, hp2, _, _, hch_b2⟩ := hordRef_bdry k₂ hk2
        rw [hch_i1, hch_b2]
        have hbc2 : b.bdryCells[p₂] = b.R_c.cells[k₂.1 + 1]'(by have := b.hRc_len; omega) :=
          (b.hbdry_get p₂).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp2)))
        exact fun h => b.hMtr_ch_old p₂ x' (hbc2.symm ▸ hget2 ▸ hx') y' (hbc2.symm ▸ hget2 ▸ hy') hxy' (toR _) h.symm
      · obtain ⟨_, _, hch_i1⟩ := hordRef_int k₁ hk1
        obtain ⟨_, _, hch_i2⟩ := hordRef_int k₂ hk2
        rw [hch_i1, hch_i2, hMtr_se']
        obtain ⟨hx1, hx1_i⟩ := hport_in k₁ (hget1 ▸ hx)
        obtain ⟨hy1, hy1_i⟩ := hport_in k₁ (hget1 ▸ hy)
        obtain ⟨hx2, hx2_i⟩ := hport_in k₂ (hget2 ▸ hx')
        obtain ⟨hy2, hy2_i⟩ := hport_in k₂ (hget2 ▸ hy')
        exact hint_chords_disj k₁ k₂ hk1 hk2 hkne
          _ hx1 _ hy1 (fun h => hxy (by rw [← hx1_i, ← hy1_i, h]))
          _ hx2 _ hy2 (fun h => hxy' (by rw [← hx2_i, ← hy2_i, h])) }
  refine ⟨b.S_c, b.emb, b.vInv, b.eInv, b.R_c, b.hR_c, b.hCyl_c, T_c, hF_tr,
    b.hS_c, b.hv_left, b.hv_right, b.he_left, b.he_right, b.hRc_center, b.hRc_len, b.hRc_cell_zero, b.hRc_cell_succ,
    hlab_lift, hMtr_se', rfl, rfl, b.hnode_pull, b.hnode_Rc, hMtr_sfs', ?_, ?_⟩
  · intro j hj hk x y
    exact ((hcd_eq j hj).2.2 x y).trans ((hordRef_int ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; omega⟩ hk).2.2 x y)
  · intro Γ k hfk
    have hsf_def : T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by have := b.hRc_len; omega⟩ = (ordRef k).faceA := by
      unfold TracedMap.shrunkFace
      have hne0 : k.1 + 1 ≠ b.R_c.center := by rw [b.hRc_center]; omega
      rw [dite_eq_right hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hcd_eq ⟨k.1 + 1, by have := b.hRc_len; omega⟩ hne0).1
    rw [hsf_def]
    rcases hk : isInt k with _ | _
    · obtain ⟨p, hp, hA, _, _⟩ := hordRef_bdry k hk
      rw [hA]
      have hmap : Γ.map liftF = (Γ.map toR).map (fun z : Fin b.R_c.map.F => ⟨z.1, Nat.lt_of_lt_of_le z.2 b.hF_tr⟩) := by
        rw [List.map_map]; rfl
      rw [hmap]
      have hfb := (b.hMtr_face_sfs p (Γ.map toR)).1
      have hbf_eq : (⟨(b.bdryFaces p).1, Nat.lt_of_lt_of_le (b.bdryFaces p).2 b.hF_tr⟩ : Fin b.M_tr.F) =
          liftF ⟨ordCells[k].face, hfk⟩ := by
        apply Fin.ext; dsimp only [liftF]
        exact (b.hbdry_face p).trans (congrArg (fun j : Fin ordCells.length => ordCells[j].face) hp)
      rwa [hbf_eq] at hfb
    · obtain ⟨hA, _, _⟩ := hordRef_int k hk
      rw [hA]
      exact (hMtr_sfs' Γ (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩).mpr
        ((Map.sameFace_iff_eqvGen.mp (hint_faceA k hk hfk)).mono fun _ _ hf => Or.inl hf)

/-- Build `ChildTracedData` from any explicit child-society compaction `(S_c, emb, vInv, eInv)`
(such as `compactSocietyDet`) and any explicit `TwoPortRefinement` of the unrefined 2-terminal
boundary cells (such as deterministic 2-terminal refinement). Its `S_c`, `emb`, `vInv`, `eInv`,
and `T_c.map` match those arguments verbatim. -/
noncomputable def buildChildTraced_of_refine {G : Graph} {H_c : Subgraph}
    {Ω_c : List ℕ}
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hc_ctr_face : c_ctr.face = centerF.1)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (hint_faceA : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (hfk : ordCells[k].face < M_c.F),
      M_c.SameFace (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩)
    (hint_ne_outer : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA outerF ∧ ¬ M_c.SameFace (intRef k hk).faceB outerF)
    (hint_ne_center : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA centerF ∧ ¬ M_c.SameFace (intRef k hk).faceB centerF)
    (hint_ne_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = true)
      (j : Fin ordCells.length), isInt j = false → ∀ (hj : ordCells[j].face < M_c.F),
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceA ∧
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceB)
    (hint_faces_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceB ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceB)
    (hint_chords_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ ordCells[k₁].ports, ∀ b ∈ ordCells[k₁].ports, a ≠ b →
      ∀ a' ∈ ordCells[k₂].ports, ∀ b' ∈ ordCells[k₂].ports, a' ≠ b' →
        ¬ M_c.SameEdge ((intRef k₁ hk₁).chord a b) ((intRef k₂ hk₂).chord a' b'))
    (S_c : Society) (emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c)
    (vInv eInv : ℕ → ℕ)
    (hS_c : S_c.IsValid)
    (hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u)
    (hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n)
    (he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i)
    (he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m)
    (ref : TwoPortRefinement ((Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).relabel vInv eInv).map
      (childBdryCells vInv eInv ordCells isInt)
      (childBdryFaces outerF c_ctr ordCells hR_host vInv eInv isInt)) :
    ChildTracedData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt intRef :=
  buildChildTraced_of_bdryRef outerF centerF c_ctr ordCells hc_ctr_face hR_host isInt intRef
    hint_faceA hint_ne_outer hint_ne_center hint_ne_bdry hint_faces_disj hint_chords_disj
    (buildChildBdryRef_of_refine outerF centerF c_ctr ordCells hR_host hord_le3 isInt
      S_c emb vInv eInv hS_c hv_left hv_right he_left he_right ref)

theorem buildChildTraced {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_nd : Ω_c.Nodup) (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hc_ctr_face : c_ctr.face = centerF.1)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (hbdry_two : ∀ k : Fin ordCells.length, isInt k = false → ordCells[k].ports.length = 2)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (hint_faceA : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (hfk : ordCells[k].face < M_c.F),
      M_c.SameFace (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩)
    (hint_ne_outer : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA outerF ∧ ¬ M_c.SameFace (intRef k hk).faceB outerF)
    (hint_ne_center : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA centerF ∧ ¬ M_c.SameFace (intRef k hk).faceB centerF)
    (hint_ne_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = true)
      (j : Fin ordCells.length), isInt j = false → ∀ (hj : ordCells[j].face < M_c.F),
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceA ∧
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceB)
    (hint_faces_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceB ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceB)
    (hint_chords_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ ordCells[k₁].ports, ∀ b ∈ ordCells[k₁].ports, a ≠ b →
      ∀ a' ∈ ordCells[k₂].ports, ∀ b' ∈ ordCells[k₂].ports, a' ≠ b' →
        ¬ M_c.SameEdge ((intRef k₁ hk₁).chord a b) ((intRef k₂ hk₂).chord a' b')) :
    Nonempty (ChildTracedData (G := G) H_c Ω_c M_c outerF centerF c_ctr ordCells isInt intRef) := by
  obtain ⟨b⟩ := buildChildBdryRef_aux hH_c hΩ_nd hΩ_sub outerF centerF c_ctr ordCells hR_host hord_le3 isInt hbdry_two
  exact ⟨buildChildTraced_of_bdryRef outerF centerF c_ctr ordCells hc_ctr_face hR_host isInt intRef
    hint_faceA hint_ne_outer hint_ne_center hint_ne_bdry hint_faces_disj hint_chords_disj b⟩

end

end MinorDecomp
