/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.InnerCropRing
import all MinorDecomp.Nest.Claim10A
import all MinorDecomp.Nest.BandAlgoLetterBuildMath
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The outer annulus of the restriction at `C_g`, as the letter programs compute it

The letter programs of Lemma 10.7 restrict the cylinder at the cycle `C_g` and keep the annulus
outside it: the flags on the outer side of the oriented trace `Γ_g`, read in increasing order
(`cropOuterMapDet`, `cropOuterCellsDet`). The outer annulus `OuterAnnulusData` is stated for any map
isomorphic to the split of the sphere along `Γ_g`. Here we build one whose map, outer flag, hole
flag and cells are exactly the ones the programs compute (`buildOuterAnnulus_det`).

We first build it on the split map `T.map.splitSide` itself (`buildOuterAnnulus_onSplit`), and
then move it along the isomorphism `peelMapDetIso` from the split map to the computed map.
Nothing here depends on the letter.
-/

namespace MinorDecomp.LetterKind

open MinorDecomp MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section


set_option maxHeartbeats 800000 in
/-- Build `OuterAnnulusData` directly on `T.map.splitSide ... T.outerFlag` so that transporting
along `(peelMapDetIso ...).symm` produces `cropOuterMapDet` and `cropOuterCellsDet` verbatim. -/
private noncomputable def buildOuterAnnulus_onSplit {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab =
      Ω_g.map some) :
    open Classical in
    let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
    let hΓ_cyc : T.map.IsCycle Γ_g := (onDiskSide_or_onOuterSide_posTrace T hR hN g).1
    { out : OuterAnnulusData T hR arcChoice hN g Ω_g //
      out.M_out = T.map.splitSide T.valid T.sphere Γ_g hΓ_cyc T.outerFlag ∧
      out.outer_out.1 = (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag T.outerFlag
        (Or.inl (Relation.EqvGen.refl _))).1 ∧
      out.hole_out.1 = (T.map.toMap.splitBdryFlag T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag).1 ∧
      out.outerCells = ((List.finRange R.cells.length).filter fun i =>
        decide (T.onOuterSide Γ_g (T.shrunkFace arcChoice i))).map fun i =>
          if hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i) then
            Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
              (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
                (T.shrunkFace arcChoice i) (Or.inl hi)).1
          else R.cells[i] } := by
  classical
  intro Γ_g hΓ_cyc
  let M_out := T.map.splitSide T.valid T.sphere Γ_g hΓ_cyc T.outerFlag
  let hole_out : Fin M_out.F := T.map.toMap.splitBdryFlag T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
  have hout_in : onChosenSide T.map.toMap Γ_g T.outerFlag T.outerFlag := Relation.EqvGen.refl _
  let outer_out : Fin M_out.F :=
    T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag T.outerFlag (Or.inl hout_in)
  let outerIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter fun i => decide (T.onOuterSide Γ_g (T.shrunkFace arcChoice i))
  have houterIdxs_nd : outerIdxs.Nodup := (List.nodup_finRange _).filter _
  have houterIdxs_mem : ∀ i : Fin R.cells.length, i ∈ outerIdxs ↔ T.onOuterSide Γ_g (T.shrunkFace arcChoice i) :=
    fun i => by simp [outerIdxs]
  let mkOuterCell : Fin R.cells.length → Cell := fun i =>
    if hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i) then
      Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
        (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
          (T.shrunkFace arcChoice i) (Or.inl hi)).1
    else R.cells[i]
  let outerCells : List Cell := outerIdxs.map mkOuterCell
  have hM_val : M_out.IsValid := NodeMap.splitSide_isValid T.valid T.sphere hΓ_cyc
  have hM_chi : M_out.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two T.valid T.sphere hΓ_cyc
  have hM_ori : M_out.IsOrientable := Map.isOrientable_of_eulerChar_eq_two hM_val.1 hM_chi
  have hget_oc : ∀ (k : Fin outerCells.length),
      let i := outerIdxs[k.1]'(by simpa [outerCells] using k.2)
      ∃ hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i),
        outerCells[k] = Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
          (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
            (T.shrunkFace arcChoice i) (Or.inl hi)).1 := fun k => by
    have hk : k.1 < outerIdxs.length := by simpa [outerCells] using k.2
    have hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice (outerIdxs[k.1]'hk)) :=
      (houterIdxs_mem _).mp (List.getElem_mem hk)
    refine ⟨hi, ?_⟩
    change (outerIdxs.map mkOuterCell)[k.1]'k.2 = _
    rw [List.getElem_map]; dsimp only [mkOuterCell]; rw [dite_eq_left hi]
  have hmem_oc : ∀ c ∈ outerCells, ∃ (i : Fin R.cells.length) (hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i)),
      c = Cell.mk R.cells[i].ports R.cells[i].verts R.cells[i].edges
        (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
          (T.shrunkFace arcChoice i) (Or.inl hi)).1 := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨hi, heq⟩ := hget_oc ⟨k, hk⟩
    exact ⟨outerIdxs[k]'(by simpa [outerCells] using hk), hi, heq⟩
  refine ⟨{
    M_out := M_out, outer_out := outer_out, hole_out := hole_out, outerCells := outerCells
    hvalid := hM_val, hchi := hM_chi, hori := hM_ori
    houter := NodeMap.splitSide_appearsAround_inSide T.valid T.sphere hΓ_cyc hout_in T.outer_appears
    hhole_simple := Map.splitSide_bdryFace_isSimple T.valid.1 T.sphere hΓ_cyc
    hhole_labs := NodeMap.splitSide_faceLabs_bdry T.valid T.sphere hΓ_cyc T.outerFlag Ω_g hΩ_labs
    houter_ne_hole := fun h =>
      (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc outer_out).mp h.symm
        (by rw [Map.splitOut_splitIn]; exact hout_in)
    hnodes := fun v hv => by
      obtain ⟨z, hz, hlab⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hv
      rcases hz with ho | hon
      · exact Or.inr ⟨z, hlab, ho⟩
      · exact Or.inl (Or.inl (lab_onCycle_mem_trackNodes T hΓ_cyc hon hlab))
    hord := fun c hc => by
      obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
      have hne_ctr : i.1 ≠ R.center := fun h => by
        have hsf : T.shrunkFace arcChoice i = T.centerFlag := by
          simp [TracedMap.shrunkFace, h]
        rw [hsf] at hi
        exact (onDiskSide_or_onOuterSide_posTrace T hR hN g).2.1 hi
      exact hCyl.2 i hne_ctr
    hprops := fun c hc => by
      obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
      obtain ⟨hnd, hpv, _, _, _⟩ := hR.cell_props (List.getElem_mem i.2)
      let f_in : Fin M_out.F := T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓ_cyc T.outerFlag
        (T.shrunkFace arcChoice i) (Or.inl hi)
      refine ⟨hnd, hpv, fun v hv => Or.inl (Or.inr ⟨i, hi, hv⟩), f_in.2,
        NodeMap.splitSide_appearsAround_inSide T.valid T.sphere hΓ_cyc hi
          (shrunkFace_appearsAround T hR hCyl arcChoice i),
        fun hsf => ?_, fun hsf => ?_⟩
      · change M_out.SameFace f_in outer_out at hsf
        have h1 := (Map.splitSide_sameFace_inSide T.valid.1 T.sphere hΓ_cyc
          (by dsimp only [f_in]; rw [Map.splitOut_splitIn]; exact hi)).mp hsf
        dsimp only [f_in, outer_out] at h1
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at h1
        exact shrunkFace_ne_outer T arcChoice i h1
      · exact (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc f_in).mp hsf.symm
          (by dsimp only [f_in]; rw [Map.splitOut_splitIn]; exact hi)
    hdisj := fun k₁ k₂ hne h1 h2 => by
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
    hedges := fun c hc e he => by
      obtain ⟨i, hi, rfl⟩ := hmem_oc c hc
      obtain ⟨hlt, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) he
      exact ⟨hlt, ⟨i, hi, he⟩, h1, h2⟩
    hcov := fun e ⟨i, hi, he⟩ => by
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((houterIdxs_mem i).mpr hi)
      have hk' : k < outerCells.length := by simpa [outerCells] using hk
      obtain ⟨_, heq⟩ := hget_oc ⟨k, hk'⟩
      refine ⟨⟨k, hk'⟩, by rw [heq]; simpa [hki] using he, fun k' he' => ?_⟩
      obtain ⟨_, heq'⟩ := hget_oc k'
      rw [heq'] at he'
      have hk'_lt : k'.1 < outerIdxs.length := by simpa [outerCells] using k'.2
      have hlt := (hR.edge_ends_in_cell (List.getElem_mem i.2) he).1
      have heq_idx : outerIdxs[k'.1]'hk'_lt = i :=
        (Rendition.cellOfEdge_unique hR hlt he').trans (Rendition.cellOfEdge_unique hR hlt he).symm
      exact Fin.ext ((List.Nodup.getElem_inj_iff houterIdxs_nd).mp (heq_idx.trans hki.symm))
    hverts := fun v hv => by
      rcases hv with (⟨c, hc, hlc⟩ | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzo⟩
      · exact Or.inl ((NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr
          ⟨c, Or.inr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩, hlc⟩)
      · obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((houterIdxs_mem i).mpr hi)
        have hk' : k < outerCells.length := by simpa [outerCells] using hk
        obtain ⟨_, heq⟩ := hget_oc ⟨k, hk'⟩
        exact Or.inr ⟨outerCells[k]'hk', List.getElem_mem hk', by
          change v ∈ outerCells[(⟨k, hk'⟩ : Fin outerCells.length)].verts; rw [heq]; simpa [hki] using hvi⟩
      · exact Or.inl ((NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩)
    hnode_port := fun c hc v hv hnv => by
      obtain ⟨i, _, rfl⟩ := hmem_oc c hc
      obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hnv
      exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv ((T.isNode_iff v).mp ⟨z, hlz⟩)
    hshared := fun k₁ k₂ hne v hv₁ hv₂ => by
      obtain ⟨hi₁, heq₁⟩ := hget_oc k₁; obtain ⟨_, heq₂⟩ := hget_oc k₂
      have hk1 : k₁.1 < outerIdxs.length := by simpa [outerCells] using k₁.2
      have hk2 : k₂.1 < outerIdxs.length := by simpa [outerCells] using k₂.2
      have hine : outerIdxs[k₁.1]'hk1 ≠ outerIdxs[k₂.1]'hk2 := fun h =>
        hne (Fin.ext ((List.Nodup.getElem_inj_iff houterIdxs_nd).mp h))
      rw [heq₁] at hv₁; rw [heq₂] at hv₂
      have hv_port := hR.node_in_cell_is_port (List.getElem_mem _) hv₁
        (hR.shared_vert_is_node hine hv₁ hv₂)
      obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice (outerIdxs[k₁.1]'hk1) hv_port
      have hzo : T.onOuterSide Γ_g z :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hi₁
      exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩
    hnode_iff := fun v hv => by
      constructor
      · intro hnv
        obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mp hnv
        exact (T.isNode_iff v).mp ⟨z, hlz⟩
      · intro hRv
        rcases hv with (⟨c, hc, hlc⟩ | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzo⟩
        · exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr
            ⟨c, Or.inr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩, hlc⟩
        · have hv_port := hR.node_in_cell_is_port (List.getElem_mem i.2) hvi hRv
          obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hv_port
          have hzo : T.onOuterSide Γ_g z :=
            Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ hf => Or.inl hf) hi
          exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩
        · exact (NodeMap.splitSide_isNode_iff T.valid T.sphere hΓ_cyc v).mpr ⟨z, Or.inl hzo, hlz⟩
    hrings := fun r_next hg_lt => by
      let F_g := T.fullTrace hR (hN.grounded g) (hN.avoids_center g)
      let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
      have hΓr_cyc : T.map.IsCycle Γ_r := T.fullTrace_isCycle hR (hN.grounded r_next) (hN.avoids_center r_next)
      have hdisj_gr := T.fullTrace_disjoint hR (hN.grounded g) (hN.avoids_center g)
        (hN.grounded r_next) (hN.avoids_center r_next) (hN.disjoint g r_next (ne_of_lt hg_lt))
      have hΓr_in : ∀ c ∈ Γ_r, T.onOuterSide Γ_g c ∧ T.onOuterSide Γ_g (T.map.t2 c) := fun c hc => by
        have hc_out : T.onOuterSide Γ_g c :=
          (T.posTrace_sameFaceSide_iff F_g c T.outerFlag).mpr
            (T.onOuterSide_outer_cycle_of_nested hΓr_cyc (hN.separates r_next) hdisj_gr.2 (hN.nested g r_next hg_lt) hc)
        have hnot_on : ¬ T.map.OnCycle Γ_g c := by
          rintro ⟨e, he, hse⟩
          obtain ⟨d, hd, hsed⟩ := (T.posTrace_onCycle_iff F_g c).mp ⟨e, he, hse⟩
          exact hdisj_gr.2 d hd c hc hsed
        exact ⟨hc_out, Relation.EqvGen.trans _ c _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))) hc_out⟩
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
        intro c hc; rcases List.mem_pmap.mp hc with ⟨c0, hc0, rfl⟩
        exact ⟨fun hsf => (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc _).mp hsf
            (by dsimp only [splitIn]; rw [Map.splitOut_splitIn]; exact (hΓr_in c0 hc0).1),
          fun hsf => (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc _).mp hsf
            (by dsimp only [M_out, NodeMap.splitSide, splitIn]; rw [Map.splitSide_t2_out, Map.splitOut_splitIn]; exact (hΓr_in c0 hc0).2)⟩
      have hsep_ho : ¬ M_out.SameFaceSide Γ_r_out hole_out outer_out := by
        have hΓg_pos : 0 < Γ_g.length := hΓ_cyc.1
        let c0 := normCycleFlag T.map.toMap Γ_g T.outerFlag ⟨0, hΓg_pos⟩
        have hc0_in : T.onOuterSide Γ_g c0 := normCycleFlag_inSide T.valid.1 T.sphere hΓ_cyc ⟨0, hΓg_pos⟩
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
        exact hN.separates r_next (Relation.EqvGen.trans _ c0 _ hc0_disk_r.symm
          ((hsfs_iff c0 T.outerFlag hc0_in hout_in).mp (Relation.EqvGen.trans _ hole_out _ hhole_c0.symm hho)))
      have htwo_sides_r : ∀ w : Fin T.map.F, ¬ T.onOuterSide Γ_r w → T.onDiskSide Γ_r w := by
        intro w hnot
        have hΓr_pos : 0 < Γ_r.length := hΓr_cyc.1
        obtain ⟨_, _, hcov⟩ := T.map.toMap.cycle_two_sides T.valid.1 T.sphere hΓr_cyc
        rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) T.centerFlag with hc1 | hc2 <;>
        rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) T.outerFlag with ho1 | ho2
        · exact (hN.separates r_next (Relation.EqvGen.trans _ _ _ hc1 ho1.symm)).elim
        · rcases hcov (Γ_r[0]'hΓr_pos) (List.getElem_mem hΓr_pos) w with hw1 | hw2
          · exact Relation.EqvGen.trans _ _ _ hw1 hc1.symm
          · exact (hnot (Relation.EqvGen.trans _ _ _ hw2 ho2.symm)).elim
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
          exact Or.inr ⟨splitOut z, hlv, (hsfs_iff (splitOut z) T.outerFlag hz_in hout_in).mp (hz_eq ▸ hzo)⟩
      · intro z hnot v hlv
        by_cases hzh : M_out.SameFace hole_out z
        · have hnot_in : ¬ T.onOuterSide Γ_g (splitOut z) :=
            (Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc z).mp hzh
          have hon_g : T.map.OnCycle Γ_g (splitOut z) :=
            (Map.splitOut_mem T.valid.1 T.sphere hΓ_cyc z).resolve_left hnot_in
          have hv_Fg : v ∈ T.trackNodes F_g :=
            ((onDiskSide_or_onOuterSide_posTrace T hR hN g).2.2.2.2 v).mp (lab_onCycle_mem_trackNodes T hΓ_cyc hon_g hlv)
          exact (hN.fullTrace_inner_mono arcChoice (le_of_lt hg_lt)).1 (Or.inl (Or.inl hv_Fg))
        · have hz_in : T.onOuterSide Γ_g (splitOut z) :=
            Classical.byContradiction fun hno => hzh ((Map.splitSide_bdryFace_iff T.valid.1 T.sphere hΓ_cyc z).mpr hno)
          have hz_eq : z = splitIn (splitOut z) (Or.inl hz_in) :=
            Map.splitOut_injective T.valid.1 T.sphere hΓ_cyc (by rw [Map.splitOut_splitIn])
          exact Or.inr ⟨splitOut z, hlv, htwo_sides_r (splitOut z) fun h =>
            hnot (hz_eq.symm ▸ (hsfs_iff (splitOut z) T.outerFlag hz_in hout_in).mpr h)⟩
      · intro k hf hnot
        obtain ⟨hi, heq⟩ := hget_oc k
        have hk : k.1 < outerIdxs.length := by simpa [outerCells] using k.2
        let i := outerIdxs[k.1]'hk
        have hf_eq : (⟨outerCells[k].face, hf⟩ : Fin M_out.F) = splitIn (T.shrunkFace arcChoice i) (Or.inl hi) :=
          Fin.ext (congrArg Cell.face heq)
        have hd : T.onDiskSide Γ_r (T.shrunkFace arcChoice i) := htwo_sides_r _ fun h =>
          hnot (hf_eq.symm ▸ (hsfs_iff (T.shrunkFace arcChoice i) T.outerFlag hi hout_in).mpr h)
        exact ⟨fun v hv => Or.inl (Or.inr ⟨i, hd, by rw [heq] at hv; exact hv⟩),
          fun e he => ⟨i, hd, by rw [heq] at he; exact he⟩⟩
  }, rfl, rfl, rfl, rfl⟩


/-- Transport `buildOuterAnnulus_onSplit` along `(peelMapDetIso ...).symm` to obtain an
`OuterAnnulusData` whose map, outer flag, hole flag, and outer cells match `cropOuterMapDet`
and `cropOuterCellsDet` verbatim. -/
theorem buildOuterAnnulus_det {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (Ω_g : List ℕ)
    (hΩ_labs : (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).map T.map.lab =
      Ω_g.map some) :
    let Γ_g := T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))
    let sideOut := lcSideMaskDet T.map.toMap Γ_g T.outerFlag
    let shrunkFlags := List.ofFn fun i : Fin R.cells.length => (T.shrunkFace arcChoice i).1
    ∃ out_det : OuterAnnulusData T hR arcChoice hN g Ω_g,
      out_det.M_out = concretePeelMap T.map (T.map.toMap.alignCycleToSide Γ_g T.outerFlag)
        (keptFlagsBySide T.map.toMap sideOut) ∧
      out_det.outer_out.1 = (keptFlagsBySide T.map.toMap sideOut).idxOf T.outerFlag ∧
      out_det.hole_out.1 = (keptFlagsBySide T.map.toMap sideOut).idxOf
        (T.map.t2 ((T.map.toMap.alignCycleToSide Γ_g T.outerFlag).getD 0 T.outerFlag)) ∧
      out_det.outerCells = cropOuterCellsDet R.cells shrunkFlags T.map.toMap sideOut := by
  classical
  intro Γ_g sideOut shrunkFlags
  have hΓg_cyc : T.map.IsCycle Γ_g := (onDiskSide_or_onOuterSide_posTrace T hR hN g).1
  have hsideOut : ∀ z : Fin T.map.F, sideOut.getD z.1 0 = 1 ↔ T.map.toMap.SameFaceSide Γ_g T.outerFlag z :=
    lcSideMaskDet_getD_eq_one T.map.toMap Γ_g T.outerFlag
  have hsideOut_out : ∀ z : Fin T.map.F, sideOut.getD z.1 0 = 1 ↔ T.onOuterSide Γ_g z := fun z =>
    (hsideOut z).trans ⟨fun h => h.symm, fun h => h.symm⟩
  obtain ⟨out_sp, hMout_sp, hout_sp_out, hout_sp_hole, hout_sp_cells⟩ :=
    buildOuterAnnulus_onSplit T hR hCyl arcChoice hN g Ω_g hΩ_labs
  let φ := peelMapDetIso T.valid T.sphere hΓg_cyc T.outerFlag sideOut hsideOut
  let M_sp := T.map.splitSide T.valid T.sphere Γ_g hΓg_cyc T.outerFlag
  let M_det := concretePeelMap T.map (T.map.toMap.alignCycleToSide Γ_g T.outerFlag)
    (keptFlagsBySide T.map.toMap sideOut)
  let out_det : OuterAnnulusData T hR arcChoice hN g Ω_g := out_sp.ofIso (hMout_sp ▸ φ.symm)
  have hcast_apply : ∀ (M0 : NodeMap) (hEq : M0 = M_sp) (x : Fin M0.F),
      ((hEq ▸ φ.symm : NodeMapIso M0 M_det).e x).1 =
        (keptFlagsBySide T.map.toMap sideOut).idxOf
          (T.map.toMap.splitOut T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag
            ⟨x.1, congrArg (fun N : NodeMap => N.F) hEq ▸ x.2⟩) := by
    intro M0 hEq x; subst hEq
    exact peelMapDetIso_symm_val T.valid T.sphere hΓg_cyc T.outerFlag sideOut hsideOut x
  refine ⟨out_det, rfl, ?_, ?_, ?_⟩
  · change ((hMout_sp ▸ φ.symm : NodeMapIso out_sp.M_out M_det).e out_sp.outer_out).1 = _
    rw [hcast_apply out_sp.M_out hMout_sp out_sp.outer_out]
    have hx : (⟨out_sp.outer_out.1, congrArg (fun N : NodeMap => N.F) hMout_sp ▸ out_sp.outer_out.2⟩ :
        Fin (T.map.toMap.splitSide T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag).F) =
        T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag T.outerFlag
          (Or.inl (Relation.EqvGen.refl _)) := Fin.ext hout_sp_out
    rw [hx, Map.splitOut_splitIn]
  · change ((hMout_sp ▸ φ.symm : NodeMapIso out_sp.M_out M_det).e out_sp.hole_out).1 = _
    rw [hcast_apply out_sp.M_out hMout_sp out_sp.hole_out]
    have hx : (⟨out_sp.hole_out.1, congrArg (fun N : NodeMap => N.F) hMout_sp ▸ out_sp.hole_out.2⟩ :
        Fin (T.map.toMap.splitSide T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag).F) =
        T.map.toMap.splitBdryFlag T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag := Fin.ext hout_sp_hole
    rw [hx]
    have hget : (T.map.toMap.alignCycleToSide Γ_g T.outerFlag).getD 0 T.outerFlag =
        normCycleFlag T.map.toMap Γ_g T.outerFlag ⟨0, hΓg_cyc.1⟩ := by
      have hpos : 0 < Γ_g.length := hΓg_cyc.1
      rw [List.getD_eq_getElem _ _ (by rw [Map.alignCycleToSide_length]; exact hpos)]
      simp only [Map.alignCycleToSide, normCycleFlag, List.getElem_map, Fin.getElem_fin]
      change (if T.map.SameFaceSide Γ_g T.outerFlag (Γ_g[0]'hpos) then Γ_g[0]'hpos else T.map.t2 (Γ_g[0]'hpos)) =
        (if onChosenSide T.map.toMap Γ_g T.outerFlag (Γ_g[0]'hpos) then Γ_g[0]'hpos else T.map.t2 (Γ_g[0]'hpos))
      by_cases h1' : T.map.SameFaceSide Γ_g T.outerFlag (Γ_g[0]'hpos)
      · have h2' : onChosenSide T.map.toMap Γ_g T.outerFlag (Γ_g[0]'hpos) :=
          Relation.EqvGen.symm _ _ h1'
        rw [ite_eq_left h1', ite_eq_left h2']
      · have h2' : ¬ onChosenSide T.map.toMap Γ_g T.outerFlag (Γ_g[0]'hpos) := fun h =>
          h1' (Relation.EqvGen.symm _ _ h)
        rw [ite_eq_right h1', ite_eq_right h2']
    rw [hget]
    simp [Map.splitBdryFlag, Map.splitOut_splitIn]
  · change out_sp.outerCells.map (fun c => if h : c.face < out_sp.M_out.F then
        ⟨c.ports, c.verts, c.edges, ((hMout_sp ▸ φ.symm : NodeMapIso out_sp.M_out M_det).e ⟨c.face, h⟩).1⟩
      else c) = cropOuterCellsDet R.cells shrunkFlags T.map.toMap sideOut
    have hF_eq : out_sp.M_out.F = M_sp.F := congrArg (fun N : NodeMap => N.F) hMout_sp
    have hmap_eq : ∀ c : Cell, (if h : c.face < out_sp.M_out.F then
        Cell.mk c.ports c.verts c.edges ((hMout_sp ▸ φ.symm : NodeMapIso out_sp.M_out M_det).e ⟨c.face, h⟩).1 else c) =
      (if h : c.face < M_sp.F then
        Cell.mk c.ports c.verts c.edges ((keptFlagsBySide T.map.toMap sideOut).idxOf
          (T.map.toMap.splitOut T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag ⟨c.face, h⟩)) else c) := fun c => by
      by_cases hc : c.face < M_sp.F
      · have hc0 : c.face < out_sp.M_out.F := hF_eq.symm ▸ hc
        rw [dite_eq_left hc0, dite_eq_left hc, hcast_apply out_sp.M_out hMout_sp ⟨c.face, hc0⟩]
      · have hc0 : ¬ c.face < out_sp.M_out.F := fun h => hc (hF_eq ▸ h)
        rw [dite_eq_right hc0, dite_eq_right hc]
    rw [List.map_congr_left (fun c _ => hmap_eq c), hout_sp_cells]
    unfold cropOuterCellsDet
    have hidxOf_val : ∀ z : Fin T.map.F, ((keptFlagsBySide T.map.toMap sideOut).map Fin.val).idxOf z.1 =
        (keptFlagsBySide T.map.toMap sideOut).idxOf z := by
      intro z
      induction (keptFlagsBySide T.map.toMap sideOut) with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.idxOf_cons]
        by_cases hza : a = z
        · subst hza; simp
        · have hne : a.1 ≠ z.1 := fun h => hza (Fin.ext h)
          simp [beq_false_of_ne hne, beq_false_of_ne hza, ih]
    have hrange : List.range R.cells.length = (List.finRange R.cells.length).map Fin.val := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    rw [hrange, List.filterMap_map, List.map_map]
    generalize List.finRange R.cells.length = l
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [List.filter_cons, List.filterMap_cons, Function.comp_apply]
      have hsf_eq : shrunkFlags.getD i.1 0 = (T.shrunkFace arcChoice i).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [shrunkFlags, i.2])]; simp [shrunkFlags]
      by_cases hi : T.onOuterSide Γ_g (T.shrunkFace arcChoice i)
      · have hs1 : (sideOut.getD (shrunkFlags.getD i.1 0) 0 == 1) = true := by
          rw [hsf_eq, beq_iff_eq]; exact (hsideOut_out _).mpr hi
        have hdec : decide (T.onOuterSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
            (T.shrunkFace arcChoice i)) = true := decide_eq_true hi
        rw [hdec, ite_eq_left rfl, List.map_cons, Function.comp_apply, dite_eq_left hi, hs1, ite_eq_left rfl]
        dsimp only
        rw [ih]
        congr 1
        have hlt : (T.map.toMap.splitIn T.valid.1 T.sphere (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
            hΓg_cyc T.outerFlag (T.shrunkFace arcChoice i) (Or.inl hi)).1 < M_sp.F :=
          (T.map.toMap.splitIn T.valid.1 T.sphere Γ_g hΓg_cyc T.outerFlag
            (T.shrunkFace arcChoice i) (Or.inl hi)).2
        rw [dite_eq_left hlt, List.getD_eq_getElem _ _ i.2, hsf_eq, hidxOf_val]
        congr 1
        exact congrArg ((keptFlagsBySide T.map.toMap sideOut).idxOf ·)
          (Map.splitOut_splitIn T.valid.1 T.sphere hΓg_cyc (T.shrunkFace arcChoice i) (Or.inl hi))
      · have hs0 : (sideOut.getD (shrunkFlags.getD i.1 0) 0 == 1) = false := by
          rw [hsf_eq, beq_eq_false_iff_ne]; exact fun h => hi ((hsideOut_out _).mp h)
        have hdec : decide (T.onOuterSide (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)))
            (T.shrunkFace arcChoice i)) = false := decide_eq_false hi
        rw [hdec, ite_eq_right Bool.false_ne_true, hs0, ite_eq_right Bool.false_ne_true]
        exact ih

end

end MinorDecomp.LetterKind
