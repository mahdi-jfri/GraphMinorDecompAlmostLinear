module

public import MinorDecomp.Nest.Lemma107PlanarGiven
public import MinorDecomp.Nest.Lemma107PlanarSphere
import all MinorDecomp.Nest.Lemma107PlanarSphere
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Explicit Cut Spheres and Two-Hole Host from `M_ref` (`Lemma107PlanarGivenCut`)

Refines `cutPlanarOpeningSphere` and `planarBand_build_host` (`Lemma107PlanarSphere.lean`) so that
the resulting `CutOpeningSphere` and `PlanarHost` expose their exact `splitSide` maps, tracked
flags, filtered cell lists, and cell refinements:

* `cutPlanarOpeningSphere_explicit`: builds `cs : CutOpeningSphere` with `cs.sph.M = M.splitSide`,
  `fOpen`, `fOut`, `cells`, `refs`, `Γ`, and `ports` exposed explicitly.
* `planarHost_of_cuts_explicit`: builds `H : PlanarHost` from `(out, extra, cs0, cs1)` with
  `H.host.map = (M.splitSide Γ₁ outer).splitSide Γ₂' outer₁`, `H.host.outer`, `H.host.cells`,
  `H.hole`, and `H.rev = [false, true]` exposed explicitly.
-/

namespace MinorDecomp

public section

open Classical

set_option maxHeartbeats 600000 in
/-- **Explicit opening sphere cut from `M` along `Γ_other`:** identical to
`cutPlanarOpeningSphere`, while exposing `cs.sph.M = M.splitSide`, `fOpen`, `fOut`, `cells`,
`refs`, `Γ`, and `ports`. -/
theorem cutPlanarOpeningSphere_explicit {G : Graph} {n : ℕ} {M : NodeMap}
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
    (hmutual_open : ∀ i, ∀ z : Fin M.F, M.SameFaceSide (Γ i) z fOpen →
      onChosenSide M.toMap Γ_other fOut z) :
    ∃ cs : CutOpeningSphere G n M fOpen fOut surfCells surfRefs D Γ Γ_other,
      cs.sph.M = M.splitSide hM hχ Γ_other hΓother_cyc fOut ∧
      cs.sph.ports = ports ∧
      cs.sph.fOpen.1 = (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOpen
        (Or.inl hfOpen_on_out_other)).1 ∧
      cs.sph.fOut.1 = (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut fOut
        (Or.inl (Relation.EqvGen.refl _))).1 ∧
      (∀ i, (cs.sph.Γ i).map Fin.val = ((Γ i).pmap
        (fun c hc => M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut c
          (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)).map Fin.val) ∧
      ∃ (keep : List (Fin surfCells.length)),
        keep = (List.finRange surfCells.length).filter (fun k =>
          decide (onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA ∧
            onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB)) ∧
        ∃ hlen : cs.sph.cells.length = keep.length,
          ∀ j : Fin cs.sph.cells.length,
            let k := keep[j.1]'(hlen ▸ j.2)
            ∃ (hA : onChosenSide M.toMap Γ_other fOut (surfRefs k).faceA)
              (hB : onChosenSide M.toMap Γ_other fOut (surfRefs k).faceB),
              cs.sph.cells[j] =
                ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges,
                  (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut (surfRefs k).faceA (Or.inl hA)).1⟩ ∧
              (cs.sph.refs j).faceA.1 =
                (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut (surfRefs k).faceA (Or.inl hA)).1 ∧
              (cs.sph.refs j).faceB.1 =
                (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut (surfRefs k).faceB (Or.inl hB)).1 ∧
              (∀ a ∈ surfCells[k].ports, ∀ b ∈ surfCells[k].ports, a ≠ b →
                ∃ hch : onChosenSide M.toMap Γ_other fOut ((surfRefs k).chord a b),
                  ((cs.sph.refs j).chord a b).1 =
                    (M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut ((surfRefs k).chord a b)
                      (Or.inl hch)).1) := by
  classical
  let M₀ := M.splitSide hM hχ Γ_other hΓother_cyc fOut
  let splitIn := M.toMap.splitIn hM.1 hχ Γ_other hΓother_cyc fOut
  let splitOut := M.toMap.splitOut hM.1 hχ Γ_other hΓother_cyc fOut
  have hout_in : onChosenSide M.toMap Γ_other fOut fOut := Relation.EqvGen.refl _
  let fOpen₀ : Fin M₀.F := splitIn fOpen (Or.inl hfOpen_on_out_other)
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
  let Γ₀ : Fin (3 * n + 2) → List (Fin M₀.F) := fun i =>
    (Γ i).pmap (fun c hc => splitIn c (Or.inl (hΓ_on_out_other i c hc).1)) (fun _ h => h)
  obtain ⟨hΓ₀_props, hopen_cell_keep⟩ := cutOpening_lift_traces hM hχ fOpen fOut surfCells surfRefs
    hcell_nd D Γ hΓ_cyc hΓ_lab hΓ_sep D_other Γ_other hΓother_cyc hΓother_lab hD_disj_other
    hfOpen_on_out_other hΓ_on_out_other hΓother_on_out hmutual_open
  have hM₀_node_iff : ∀ v, M₀.IsNode v ↔
      ∃ z : Fin M.F, (onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z) ∧ M.lab z = some v :=
    fun v => NodeMap.splitSide_isNode_iff hM hχ hΓother_cyc v
  have hD_cell_keep : ∀ (i : Fin (3 * n + 2)) (e : ℕ), e ∈ (D i).edges →
      ∃ j : Fin cells₀.length, e ∈ cells₀[j].edges := by
    intro i e he
    obtain ⟨k, hk⟩ := hD_cov i e he
    have hk_in := cutOpening_D_cell_on_out hM fOut surfCells surfRefs hcell_edges hcell_np hcell_sh
      D Γ hD_cov hΓ_match Γ_other hΓ_on_out_other i e he k hk
    obtain ⟨j, hj⟩ := horig_surj k hk_in.1 hk_in.2
    refine ⟨j, ?_⟩; rw [hget₀_edges j]; simpa [hj] using hk
  have hso : ∀ {z : Fin M.F} {hz : onChosenSide M.toMap Γ_other fOut z ∨ M.OnCycle Γ_other z},
      splitOut (splitIn z hz) = z := fun {_ _} => Map.splitOut_splitIn hM.1 hχ hΓother_cyc _ _
  have hsf_splitIn : ∀ {a b : Fin M.F} (ha : onChosenSide M.toMap Γ_other fOut a)
      (hb : onChosenSide M.toMap Γ_other fOut b),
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
  obtain ⟨hinsideV_eq, hinsideE_eq, hcoreV_eq, hcoreE_eq, htopList_eq, hsite_out⟩ :=
    cutOpening_inside_eqs hM hχ fOpen fOut surfCells surfRefs D Γ Γ_other hΓother_cyc
      hfOpen_on_out_other hΓ_on_out_other hmutual_open sph rfl rfl rfl rfl (fun _ => rfl)
      orig horig_in horig_surj hopen_cell_keep (fun j => ⟨hget₀_verts j, hget₀_edges j⟩)
      href₀_fA (fun i => ⟨(hΓ₀_props i).2.1, (hΓ₀_props i).2.2.1, (hΓ₀_props i).2.2.2⟩)
  let cs : CutOpeningSphere G n M fOpen fOut surfCells surfRefs D Γ Γ_other := {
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
        (hget₀_edges j).trans (congrArg (fun idx : Fin surfCells.length => surfCells[idx].edges) hj),
        (hget₀_verts j).trans (congrArg (fun idx : Fin surfCells.length => surfCells[idx].verts) hj)⟩
    hinsideV_eq := hinsideV_eq, hinsideE_eq := hinsideE_eq
    hcoreV_eq := hcoreV_eq, hcoreE_eq := hcoreE_eq
    htopList_eq := htopList_eq, hsite_out := hsite_out }
  refine ⟨cs, rfl, rfl, rfl, rfl, fun _ => rfl, keep, rfl, hlen₀, ?_⟩
  intro j
  refine ⟨(horig_in j).1, (horig_in j).2, hget₀ j,
    congrArg Fin.val (href₀_fA j), congrArg Fin.val (href₀_fB j), ?_⟩
  intro a ha b hb hab
  obtain ⟨hch, heq⟩ := href₀_ch j ha hb hab
  exact ⟨hch, congrArg Fin.val heq⟩

private theorem buildPlanarHostBase_explicit {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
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
    let M₁ := M.splitSide hM hχ Γ₁ hΓ1_cyc outer
    let outer₁ : Fin M₁.F := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer outer
      (Or.inl (Relation.EqvGen.refl _))
    let hole₁₁ : Fin M₁.F := M.toMap.splitBdryFlag hM.1 hχ Γ₁ hΓ1_cyc outer
    let Γ₂' : List (Fin M₁.F) := Γ₂.pmap
      (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer c
        (Or.inl (hΓ2_on_out1 c hc).1)) (fun _ h => h)
    ∃ (hb : PlanarHostBase outer Ω surfCells surfRefs Γ₁ Γ₂)
      (hM1 : M₁.IsValid) (hχ1 : M₁.eulerChar = 2)
      (hΓ2' : M₁.IsCycle Γ₂')
      (hhole11_in2 : onChosenSide M₁.toMap Γ₂' outer₁ hole₁₁),
      let M₂ := M₁.splitSide hM1 hχ1 Γ₂' hΓ2' outer₁
      let outer₂ := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁ outer₁ (Or.inl (Relation.EqvGen.refl _))
      let hole₁₂ := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁ hole₁₁ (Or.inl hhole11_in2)
      let hole₂₂ := M₁.toMap.splitBdryFlag hM1.1 hχ1 Γ₂' hΓ2' outer₁
      let keepK : List (Fin surfCells.length) :=
        (List.finRange surfCells.length).filter fun k =>
          decide (onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA ∧
            onChosenSide M.toMap Γ₂ outer (surfRefs k).faceA)
      hb.M₂ = M₂ ∧
      hb.outer₂.1 = outer₂.1 ∧
      hb.hole₁₂.1 = hole₁₂.1 ∧
      hb.hole₂₂.1 = hole₂₂.1 ∧
      ∃ hlen : hb.outCells.length = keepK.length,
        ∀ j : Fin hb.outCells.length,
          let k := keepK[j.1]'(hlen ▸ j.2)
          ∃ (h1 : onChosenSide M.toMap Γ₁ outer (surfRefs k).faceA)
            (h2 : onChosenSide M₁.toMap Γ₂' outer₁
              (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs k).faceA (Or.inl h1))),
            hb.outCells[j] = ⟨surfCells[k].ports, surfCells[k].verts, surfCells[k].edges,
              (M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁
                (M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer (surfRefs k).faceA (Or.inl h1))
                (Or.inl h2)).1⟩ := by
  let M₁ := M.splitSide hM hχ Γ₁ hΓ1_cyc outer
  have hM1 : M₁.IsValid := NodeMap.splitSide_isValid hM hχ hΓ1_cyc
  have hχ1 : M₁.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two hM hχ hΓ1_cyc
  have hout_in1 : onChosenSide M.toMap Γ₁ outer outer := Relation.EqvGen.refl _
  let outer₁ : Fin M₁.F := M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer outer (Or.inl hout_in1)
  let hole₁₁ : Fin M₁.F := M.toMap.splitBdryFlag hM.1 hχ Γ₁ hΓ1_cyc outer
  let Ω₁ : List ℕ := Γ₁.map fun c => (M.lab c).getD 0
  let Ω₂_raw : List ℕ := Γ₂.map fun c => (M.lab c).getD 0
  let Ω₂ : List ℕ := Ω₂_raw.reverse
  have hΩ1_len : Ω₁.length = Γ₁.length := List.length_map _
  have hΩ1_get : ∀ i : Fin Γ₁.length, M.lab Γ₁[i] = some (Ω₁[i.1]'(hΩ1_len.symm ▸ i.2)) := fun i => by
    obtain ⟨v, hl⟩ := hΓ1_lab Γ₁[i] (List.getElem_mem i.2)
    rw [Fin.getElem_fin]; simp only [Ω₁, List.getElem_map]
    rw [show M.lab Γ₁[i.1] = some v from hl]; rfl
  have hΩ2_len : Ω₂_raw.length = Γ₂.length := List.length_map _
  have hΩ2_get : ∀ i : Fin Γ₂.length, M.lab Γ₂[i] = some (Ω₂_raw[i.1]'(hΩ2_len.symm ▸ i.2)) := fun i => by
    obtain ⟨v, hl⟩ := hΓ2_lab Γ₂[i] (List.getElem_mem i.2)
    rw [Fin.getElem_fin]; simp only [Ω₂_raw, List.getElem_map]
    rw [show M.lab Γ₂[i.1] = some v from hl]; rfl
  have houter₁ : M₁.AppearsAround outer₁ Ω :=
    NodeMap.splitSide_appearsAround_inSide hM hχ hΓ1_cyc hout_in1 houter
  have hhole₁₁ : M₁.AppearsAround hole₁₁ Ω₁ :=
    NodeMap.splitSide_appearsAround_bdry hM hχ hΓ1_cyc Ω₁ hΩ1_len hΩ1_get
  let Γ₂' : List (Fin M₁.F) :=
    Γ₂.pmap (fun c hc => M.toMap.splitIn hM.1 hχ Γ₁ hΓ1_cyc outer c
      (Or.inl (hΓ2_on_out1 c hc).1)) (fun _ h => h)
  have hΓ2'_props := NodeMap.splitSide_liftCycle_props hM hχ hΓ1_cyc hΓ2_cyc hΓ2_on_out1
  have hΓ2'_cyc : M₁.IsCycle Γ₂' := hΓ2'_props.1
  have hΓ2'_len : Ω₂_raw.length = Γ₂'.length := hΩ2_len.trans (List.length_pmap).symm
  have hΓ2'_get : ∀ i : Fin Γ₂'.length, M₁.lab Γ₂'[i] = some (Ω₂_raw[i.1]'(hΓ2'_len.symm ▸ i.2)) := fun i => by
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
  let hb : PlanarHostBase outer Ω surfCells surfRefs Γ₁ Γ₂ := {
    M₂ := M₂, outer₂ := outer₂, hole₁₂ := hole₁₂, hole₂₂ := hole₂₂
    hM₂ := hM2, hχ₂ := hχ2, hnode₂ := hM2_node_iff
    houter₂ := houter₂, hhole₁₂ := hhole₁₂, hhole₂₂ := hhole₂₂
    hne_o1 := hne_o1_2, hne_o2 := hne_o2_2, hne_12 := hne_12_2, hholes_disj := hholes_disj_2
    outCells := outCells, origK := origK, horigK_in := horigK_in, horigK_inj := horigK_inj,
    horigK_surj := horigK_surj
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
      dsimp only [outer₂] at hsf1; rw [hso2, hfaceM2_j j] at hsf1
      have ho1 : onChosenSide M.toMap Γ₁ outer (M.toMap.splitOut hM.1 hχ Γ₁ hΓ1_cyc outer outer₁) := by
        dsimp only [outer₁]; rw [hso1]; exact hout_in1
      have hsf0 := (Map.splitSide_sameFace_inSide hM.1 hχ hΓ1_cyc ho1).mp hsf1
      dsimp only [outer₁] at hsf0; rw [hso1, hso1] at hsf0
      exact hrefs_ne_outer (origK j) hsf0.symm
    hout_ne_h1 := fun j hf hsf => by
      rw [hout_feq j hf] at hsf
      have hh12 : onChosenSide M₁.toMap Γ₂' outer₁ (M₁.toMap.splitOut hM1.1 hχ1 Γ₂' hΓ2'_cyc outer₁ hole₁₂) := by
        dsimp only [hole₁₂]; rw [hso2]; exact hhole11_in2
      have hsf1 := (Map.splitSide_sameFace_inSide hM1.1 hχ1 hΓ2'_cyc hh12).mp hsf.symm
      dsimp only [hole₁₂] at hsf1; rw [hso2, hfaceM2_j j] at hsf1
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
      exact hrefs_faces_disj (origK j₁) (origK j₂) (fun h => hne (horigK_inj h)) hsf0 }
  refine ⟨hb, hM1, hχ1, hΓ2'_cyc, hhole11_in2, rfl, rfl, rfl, rfl, hout_len, fun j =>
    ⟨(horigK_in j).1, (hΓ2'_props.2.2.2.1 _ outer (horigK_in j).1 hout_in1).mpr (horigK_in j).2,
      hout_get j⟩⟩

set_option maxHeartbeats 600000 in
/-- **Explicit two-hole host rendition from `M_ref`:** builds `PlanarHost` by peeling `M_ref`
along `out.Γ1 top` and then along lifted `out.Γ2 top`, exposing the exact double-`splitSide`
map, outer flag, filtered host cells, hole cells, `hole`, and `rev = [false, true]`. -/
theorem planarHost_of_cuts_explicit {S : Society} {R : Rendition} (T : TracedMap S R)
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
    (sph : Fin BandKind.planar.openings → BandSphere S.graph n)
    (hsph0 : sph ⟨0, by decide⟩ = cs0.sph) (hsph1 : sph ⟨1, by decide⟩ = cs1.sph)
    (Vout Eout : Set ℕ)
    (hVout_def : Vout = {v | v ∈ (T.innerSubgraph arcChoice out.rc.Γ_g).verts ∧ v ∉ out.Z1 ∧
      v ∉ out.rc.emb.vEmb '' out.rect.V_rect} ∪ {v | v ∈ (sph ⟨0, by decide⟩).ports} ∪
      {v | v ∈ (sph ⟨1, by decide⟩).ports})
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
      v ∈ (sph ⟨0, by decide⟩).ports ∨ v ∈ (sph ⟨1, by decide⟩).ports)
    (hM_in_band : ∀ v, (out.rbm.rb.M_ref.IsNode v ∨ ∃ cl ∈ out.rbm.rb.surfCells, v ∈ cl.verts) →
      (v ∈ (T.outerSubgraph arcChoice out.rc.Γ_g).verts ∨ v ∈ out.rc.emb.vEmb '' out.rect.V_rect) ∧ v ∉ out.Z1)
    (hport_on_open : ∀ (o : Fin BandKind.planar.openings) (v : ℕ), v ∈ (sph o).ports →
      (o = ⟨0, by decide⟩ → ∀ z : Fin out.rbm.rb.M_ref.F, out.rbm.rb.M_ref.lab z = some v →
        out.rbm.rb.M_ref.SameFaceSide (out.Γ1 (BandSphere.top n)) z out.rbm.rb.f_open₁) ∧
      (o = ⟨1, by decide⟩ → ∀ z : Fin out.rbm.rb.M_ref.F, out.rbm.rb.M_ref.lab z = some v →
        out.rbm.rb.M_ref.SameFaceSide (out.Γ2 (BandSphere.top n)) z out.rbm.rb.f_open₂)) :
    ∃ (H : PlanarHost S out.Z1 Vout Eout sph)
      (hΓ1 : out.rbm.rb.M_ref.IsCycle (out.Γ1 (BandSphere.top n))),
      let M := out.rbm.rb.M_ref
      let outer := out.rbm.rb.outer_ref
      let Γ₁ := out.Γ1 (BandSphere.top n)
      let Γ₂ := out.Γ2 (BandSphere.top n)
      let M₁ := M.splitSide out.rbm.rb.hvalid out.rbm.rb.hchi Γ₁ hΓ1 outer
      let outer₁ : Fin M₁.F := M.toMap.splitIn out.rbm.rb.hvalid.1 out.rbm.rb.hchi Γ₁ hΓ1 outer outer
        (Or.inl (Relation.EqvGen.refl _))
      let hole₁₁ : Fin M₁.F := M.toMap.splitBdryFlag out.rbm.rb.hvalid.1 out.rbm.rb.hchi Γ₁ hΓ1 outer
      let Γ₂' : List (Fin M₁.F) := Γ₂.pmap
        (fun c hc => M.toMap.splitIn out.rbm.rb.hvalid.1 out.rbm.rb.hchi Γ₁ hΓ1 outer c
          (Or.inl (hΓ2_on_out1 (BandSphere.top n) c hc).1)) (fun _ h => h)
      ∃ (hM1 : M₁.IsValid) (hχ1 : M₁.eulerChar = 2)
        (hΓ2' : M₁.IsCycle Γ₂')
        (hhole11_in2 : onChosenSide M₁.toMap Γ₂' outer₁ hole₁₁),
        let M₂ := M₁.splitSide hM1 hχ1 Γ₂' hΓ2' outer₁
        let outer₂ := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁ outer₁ (Or.inl (Relation.EqvGen.refl _))
        let hole₁₂ := M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁ hole₁₁ (Or.inl hhole11_in2)
        let hole₂₂ := M₁.toMap.splitBdryFlag hM1.1 hχ1 Γ₂' hΓ2' outer₁
        let keepK : List (Fin out.rbm.rb.surfCells.length) :=
          (List.finRange out.rbm.rb.surfCells.length).filter fun k =>
            decide (onChosenSide M.toMap Γ₁ outer (out.rbm.rb.surfRefs k).faceA ∧
              onChosenSide M.toMap Γ₂ outer (out.rbm.rb.surfRefs k).faceA)
        H.host.map = M₂ ∧
        H.host.outer = outer₂.1 ∧
        H.host.center = 0 ∧
        H.rev = (fun o => o.1 != 0) ∧
        ∃ (outCells : List Cell) (hlen : outCells.length = keepK.length),
          H.host.cells = outCells ++
            [⟨(sph ⟨0, by decide⟩).topList, (sph ⟨0, by decide⟩).topList, [], hole₁₂.1⟩,
             ⟨(sph ⟨1, by decide⟩).topList.reverse, (sph ⟨1, by decide⟩).topList.reverse, [], hole₂₂.1⟩] ∧
          (H.hole ⟨0, by decide⟩).1 = outCells.length ∧
          (H.hole ⟨1, by decide⟩).1 = outCells.length + 1 ∧
          ∀ j : Fin outCells.length,
            let k := keepK[j.1]'(hlen ▸ j.2)
            ∃ (h1 : onChosenSide M.toMap Γ₁ outer (out.rbm.rb.surfRefs k).faceA)
              (h2 : onChosenSide M₁.toMap Γ₂' outer₁
                (M.toMap.splitIn out.rbm.rb.hvalid.1 out.rbm.rb.hchi Γ₁ hΓ1 outer
                  (out.rbm.rb.surfRefs k).faceA (Or.inl h1))),
              outCells[j] = ⟨out.rbm.rb.surfCells[k].ports, out.rbm.rb.surfCells[k].verts,
                out.rbm.rb.surfCells[k].edges,
                (M₁.toMap.splitIn hM1.1 hχ1 Γ₂' hΓ2' outer₁
                  (M.toMap.splitIn out.rbm.rb.hvalid.1 out.rbm.rb.hchi Γ₁ hΓ1 outer
                    (out.rbm.rb.surfRefs k).faceA (Or.inl h1))
                  (Or.inl h2)).1⟩ := by
  classical
  let rb := out.rbm.rb
  let M := rb.M_ref
  let top := BandSphere.top n
  let Γ₁ := out.Γ1 top
  let Γ₂ := out.Γ2 top
  have hΓ1_cyc := (out.hΓ_props top).1
  have hΓ2_cyc := (out.hΓ_props top).2.1
  have hΓ1_lab : ∀ c ∈ Γ₁, ∃ v, M.lab c = some v := fun c hc =>
    let ⟨v, _, hl⟩ := ((out.hΓ_props top).2.2.2.2.1 c hc).1; ⟨v, hl⟩
  have hΓ2_lab : ∀ c ∈ Γ₂, ∃ v, M.lab c = some v := fun c hc =>
    let ⟨v, _, hl⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c hc).1; ⟨v, hl⟩
  have hΓ12_disj_v : ∀ c₁ ∈ Γ₁, ∀ c₂ ∈ Γ₂, ¬ M.SameVertex c₁ c₂ := fun c₁ hc₁ c₂ hc₂ hsv => by
    obtain ⟨v₁, hv₁, hl₁⟩ := ((out.hΓ_props top).2.2.2.2.1 c₁ hc₁).1
    obtain ⟨v₂, hv₂, hl₂⟩ := ((out.hΓ_props top).2.2.2.2.2.1 c₂ hc₂).1
    exact Set.disjoint_left.mp (out.hD12_disj top top) hv₁
      (Option.some.inj (hl₁.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hsv).trans hl₂)) ▸ hv₂)
  obtain ⟨hb, hM1, hχ1, hΓ2'_cyc, hhole11_in2, hM2_eq, hou2_eq, hh12_eq, hh22_eq, hout_len, hout_get⟩ :=
    buildPlanarHostBase_explicit rb.hvalid rb.hchi rb.outer_ref rb.houter rb.surfCells rb.surfRefs
      rb.hcells_ord (fun cl hcl => (rb.hcells_nd cl hcl).1)
      (fun k₁ k₂ hne => (rb.hrefs_faces_disj k₁ k₂ hne).1) (fun k => (rb.hrefs_ne_spec k).1)
      Γ₁ Γ₂ hΓ1_cyc hΓ2_cyc hΓ1_lab hΓ2_lab hΓ12_disj_v (hΓ2_on_out1 top) (hΓ1_on_out2 top)
  let sph2 : Fin 2 → BandSphere S.graph n := fun o => sph ⟨o.1, o.2⟩
  have hsph2_0 : sph2 0 = cs0.sph := hsph0
  have hsph2_1 : sph2 1 = cs1.sph := hsph1
  let topL0 : List ℕ := (sph2 0).topList
  let topL1 : List ℕ := (sph2 1).topList.reverse
  have htopL0_eq : topL0 = (out.Γ1 top).map fun c => (M.lab c).getD 0 := by
    rw [show topL0 = (sph2 0).topList from rfl, hsph2_0]; exact cs0.htopList_eq
  have htopL1_eq : topL1 = ((out.Γ2 top).map fun c => (M.lab c).getD 0).reverse := by
    rw [show topL1 = (sph2 1).topList.reverse from rfl, hsph2_1]; exact congrArg List.reverse cs1.htopList_eq
  obtain ⟨_, hΩ1_nd, _, _, hΩ1_mem⟩ := cycle_nodeList_props rb.hvalid hΓ1_cyc hΓ1_lab
  obtain ⟨_, hΩ2_nd, _, _, hΩ2_mem⟩ := cycle_nodeList_props rb.hvalid hΓ2_cyc hΓ2_lab
  let holeCell0 : Cell := ⟨topL0, topL0, [], hb.hole₁₂.1⟩
  let holeCell1 : Cell := ⟨topL1, topL1, [], hb.hole₂₂.1⟩
  let host : Rendition := ⟨hb.M₂, hb.outer₂.1, hb.outCells ++ [holeCell0, holeCell1], 0⟩
  let hole : Fin BandKind.planar.openings → Fin host.cells.length := fun o =>
    if o.1 = 0 then ⟨hb.outCells.length, by simp [host]⟩
    else ⟨hb.outCells.length + 1, by simp [host]⟩
  have hhost_cells0 : host.cells[hole ⟨0, by decide⟩] = holeCell0 := by
    have h := List.getElem_append_right (as := hb.outCells) (bs := [holeCell0, holeCell1]) (i := hb.outCells.length) (le_refl _) (h₂ := by simp)
    simp only [Nat.sub_self, List.getElem_cons_zero] at h; exact h
  have hhost_cells1 : host.cells[hole ⟨1, by decide⟩] = holeCell1 := by
    have h := List.getElem_append_right (as := hb.outCells) (bs := [holeCell0, holeCell1]) (i := hb.outCells.length + 1) (Nat.le_succ _) (h₂ := by simp)
    simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at h; exact h
  have hcore0_of_out : ∀ v, v ∈ (sph2 0).coreV →
      ((∃ z : Fin M.F, (onChosenSide M.toMap Γ₁ rb.outer_ref z ∨ M.OnCycle Γ₁ z) ∧ M.lab z = some v) ∨
       ∃ k : Fin rb.surfCells.length, onChosenSide M.toMap Γ₁ rb.outer_ref (rb.surfRefs k).faceA ∧ v ∈ rb.surfCells[k].verts) →
      v ∈ (sph2 0).topList := fun v hcv hout => by
    rw [hsph2_0, cs0.hcoreV_eq] at hcv
    rw [hsph2_0, cs0.htopList_eq, hΩ1_mem]
    exact planarBand_core_of_out rb.hvalid rb.f_open₁ rb.outer_ref rb.surfCells rb.surfRefs
      rb.hcells_node_port rb.hcells_shared Γ₁ hΓ1_cyc (out.hsep top).2.1 v hcv hout
  have hcore1_of_out : ∀ v, v ∈ (sph2 1).coreV →
      ((∃ z : Fin M.F, (onChosenSide M.toMap Γ₂ rb.outer_ref z ∨ M.OnCycle Γ₂ z) ∧ M.lab z = some v) ∨
       ∃ k : Fin rb.surfCells.length, onChosenSide M.toMap Γ₂ rb.outer_ref (rb.surfRefs k).faceA ∧ v ∈ rb.surfCells[k].verts) →
      v ∈ (sph2 1).topList := fun v hcv hout => by
    rw [hsph2_1, cs1.hcoreV_eq] at hcv
    rw [hsph2_1, cs1.htopList_eq, hΩ2_mem]
    exact planarBand_core_of_out rb.hvalid rb.f_open₂ rb.outer_ref rb.surfCells rb.surfRefs
      rb.hcells_node_port rb.hcells_shared Γ₂ hΓ2_cyc (out.hsep top).2.2.2 v hcv hout
  have htop0_in_M2 : ∀ v ∈ topL0, hb.M₂.IsNode v := fun v hv => by
    rw [htopL0_eq, hΩ1_mem] at hv
    obtain ⟨c, hc, hlc⟩ := hv
    exact (hb.hnode₂ v).mpr ⟨c, Or.inr ⟨c, hc, M.toMap.sameEdge_refl c⟩, Or.inl (hΓ1_on_out2 top c hc).1, hlc⟩
  have htop1_in_M2 : ∀ v ∈ topL1, hb.M₂.IsNode v := fun v hv => by
    rw [htopL1_eq, List.mem_reverse, hΩ2_mem] at hv
    obtain ⟨c, hc, hlc⟩ := hv
    exact (hb.hnode₂ v).mpr ⟨c, Or.inl (hΓ2_on_out1 top c hc).1, Or.inr ⟨c, hc, M.toMap.sameEdge_refl c⟩, hlc⟩
  have hM2_in_hostV : ∀ v, hb.M₂.IsNode v → v ∈ bandHostV S.graph out.Z1 Vout sph2 := by
    intro v hv
    obtain ⟨z, hz1, hz2, hlz⟩ := (hb.hnode₂ v).mp hv
    have hlt : v < S.graph.n := hnodes_lt v ⟨z, hlz⟩
    have hband := hM_in_band v (Or.inl ⟨z, hlz⟩)
    refine ⟨hlt, hband.2, fun hvV => ?_, fun o hcv => ?_⟩
    · rcases hVout_in_band v hvV hband.1 with h0 | h1
      · have hsf := (hport_on_open ⟨0, by decide⟩ v h0).1 rfl z hlz
        rcases hz1 with h1' | hon1
        · exact (out.hsep top).2.1 (Relation.EqvGen.trans _ z _ hsf.symm h1')
        · obtain ⟨w, hwΓ, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid hΓ1_cyc hon1
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.1 w hwΓ).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          exact ((extra.hports_off_all top).1 v (by rwa [hsph0, hcs0_ports] at h0)).1 (hvu ▸ hu)
      · have hsf := (hport_on_open ⟨1, by decide⟩ v h1).2 rfl z hlz
        rcases hz2 with h2' | hon2
        · exact (out.hsep top).2.2.2 (Relation.EqvGen.trans _ z _ hsf.symm h2')
        · obtain ⟨w, hwΓ, hvw⟩ := exists_sameVertex_of_onCycle rb.hvalid hΓ2_cyc hon2
          obtain ⟨u, hu, hlu⟩ := ((out.hΓ_props top).2.2.2.2.2.1 w hwΓ).1
          have hvu : v = u := Option.some.inj (hlz.symm.trans ((rb.hvalid.lab_eq_of_sameVertex hvw).symm.trans hlu))
          exact ((extra.hports_off_all top).2 v (by rwa [hsph1, hcs1_ports] at h1)).2 (hvu ▸ hu)
    · rcases fin2_cases o with rfl | rfl
      · exact hcore0_of_out v hcv (Or.inl ⟨z, hz1, hlz⟩)
      · exact hcore1_of_out v hcv (Or.inl ⟨z, hz2, hlz⟩)
  have hcell_props_host := planarBand_host_cell_props T hR arcChoice hn hs hN hc_room P_paths
    radX₀ radY₀ radG1 radG2 guards out cs0 cs1 hcs0_ports hcs1_ports sph2 hsph2_0 hsph2_1 Vout
    hcells_nd_S hports0_app hports1_app
    (fun v hv hb' => hVout_in_band v hv hb') hM_in_band
    (fun o v hv => by
      have hp := hport_on_open ⟨o.1, o.2⟩ v hv
      exact ⟨fun h => hp.1 (Fin.ext (congrArg Fin.val h)),
             fun h => hp.2 (Fin.ext (congrArg Fin.val h))⟩)
    hb topL0 topL1 htopL0_eq htopL1_eq hΩ1_nd hΩ2_nd htop0_in_M2 htop1_in_M2 hM2_in_hostV
    hcore0_of_out hcore1_of_out
  have hhost_rend2 : host.IsBorderedRenditionOn S.graph (bandHostV S.graph out.Z1 Vout sph2)
      (bandHostE S.graph out.Z1 Eout sph2) S.sites :=
    planarBand_host_edges_and_rend T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2 guards
      out cs0 cs1 sph2 hsph2_0 hsph2_1 Vout Eout hVout_def hEout_def
      hIO_covV hIO_disjE hIO_covE hcells_edisj_S hM_in_band hb topL0 topL1
      htop0_in_M2 htop1_in_M2 hM2_in_hostV hcell_props_host (fun _ h => h) (fun _ h => List.mem_reverse.mpr h)
  have hhost_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph out.Z1 Vout sph)
      (bandHostE S.graph out.Z1 Eout sph) S.sites := by
    have hV : bandHostV S.graph out.Z1 Vout sph2 = bandHostV S.graph out.Z1 Vout sph := rfl
    have hE : bandHostE S.graph out.Z1 Eout sph2 = bandHostE S.graph out.Z1 Eout sph := rfl
    rw [← hV, ← hE]; exact hhost_rend2
  have hfin2 : ∀ o : Fin BandKind.planar.openings, o = ⟨0, by decide⟩ ∨ o = ⟨1, by decide⟩ := by
    rintro ⟨v, hv⟩; simp [BandKind.openings] at hv
    rcases (show v = 0 ∨ v = 1 by wr_omega) with rfl | rfl <;> simp
  let H : PlanarHost S out.Z1 Vout Eout sph := {
    host := host, hole := hole, rev := fun o => o.1 != 0
    host_rend := hhost_rend, host_euler := hb.hχ₂
    host_orient := ⟨fun _ => rfl, fun _ => Map.isOrientable_of_eulerChar_eq_two hb.hM₂.1 hb.hχ₂⟩
    hole_inj := fun o₁ o₂ h => by
      rcases hfin2 o₁ with rfl | rfl <;> rcases hfin2 o₂ with rfl | rfl
      · rfl
      · exfalso; have := congrArg Fin.val h; simp [hole] at this
      · exfalso; have := congrArg Fin.val h; simp [hole] at this
      · rfl
    hole_disj := fun o₁ o₂ hne h₁ h₂ z₁ z₂ hsf1 hsf2 hsv =>
      planarBand_host_hole_disj hb topL0 topL1 ⟨o₁.1, o₁.2⟩ ⟨o₂.1, o₂.2⟩
        (fun h => hne (Fin.ext (congrArg Fin.val h))) h₁ h₂ z₁ z₂ hsf1 hsf2 hsv
    host_ordinary := fun i hi => by
      have hilt : i.1 < hb.outCells.length := by
        have hlen : i.1 < hb.outCells.length + 2 := by simpa [host] using i.2
        by_contra hge
        by_cases h0 : i.1 = hb.outCells.length
        · exact hi ⟨0, by decide⟩ (Fin.ext (by simp [hole, h0]))
        · exact hi ⟨1, by decide⟩ (Fin.ext (by simp [hole]; wr_omega))
      have hci : host.cells[i] = hb.outCells[i.1]'hilt := by
        simp only [Fin.getElem_fin, host]; exact List.getElem_append_left hilt
      dsimp only [Cell.IsOrdinary]
      rw [hci, list_getElem_fin_eq hb.outCells i.1 hilt, hb.hout_ports ⟨i.1, hilt⟩]
      exact rb.hcells_ord _ (list_getElem_fin_mem _ _)
    hole_ports := fun o => by rcases hfin2 o with rfl | rfl; exact hhost_cells0 ▸ rfl; exact hhost_cells1 ▸ rfl
    hole_verts := fun o => by rcases hfin2 o with rfl | rfl; exact hhost_cells0 ▸ rfl; exact hhost_cells1 ▸ rfl
    hole_edges := fun o => by rcases hfin2 o with rfl | rfl; exact hhost_cells0 ▸ rfl; exact hhost_cells1 ▸ rfl }
  refine ⟨H, hΓ1_cyc, hM1, hχ1, hΓ2'_cyc, hhole11_in2, hM2_eq, hou2_eq, rfl, rfl,
    hb.outCells, hout_len, ?_, rfl, rfl, hout_get⟩
  exact congrArg (hb.outCells ++ ·) (by
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
    · exact congrArg (Cell.mk topL0 topL0 []) hh12_eq
    · exact congrArg (Cell.mk topL1 topL1 []) hh22_eq)

end

end MinorDecomp
