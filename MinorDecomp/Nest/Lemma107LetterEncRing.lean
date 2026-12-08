module

public import MinorDecomp.Nest.Lemma107LetterMaps
public import MinorDecomp.Nest.Lemma107Full
import MinorDecomp.Wram.FastArithHook

/-!
# The cycles of the nest in the refined annulus

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026) asks that the closed inside of level `i`
lies in the inner graph of the cycle `C (g + i + 2)`. For a letter, the child sphere is pasted from
pieces of the refined annulus outside `C_g` and of refined rectangles inside `C_g`. Here we read a
later cycle `C_r` in the refined annulus (`letterAnn_ring`), from `RingCropOuterRings` and
the sides kept by the refinement (`LetterKeepsSides`). A list `Γ'` of flags splits the refined
annulus into the side of the outer face, whose labels are outside `C_r`, and the rest, whose
labels and cells are inside `C_r`.

We also move the inside of the trace of `C_g` used by the restriction into the inner graph of the
cycle `C_g` (`letterRc_inner_verts`, `letterRc_inner_edges`), as nest does in
`planarBand_outerRingEnclose_aux`.
-/

namespace MinorDecomp

@[expose] public section

section Ring

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s} (rc : RingCropData T hR arcChoice hN g)

/-- A vertex inside the trace of `C_g` used by the restricted graph is in the inner graph of the
cycle `C_g`. The trace of the restricted graph is the positive trace of the cycle
(`posTrace_onCycle_iff`, `posTrace_sameFaceSide_iff`). -/
theorem letterRc_inner_verts {v : ℕ} (hv : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts) :
    v ∈ (T.ringInner hR arcChoice hN g).verts := by
  rw [rc.hΓ_eq] at hv
  rcases hv with (⟨c, hc, hlc⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
  · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
    have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
    left; left
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · exact ⟨d, hd, h ▸ hlc⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      exact ⟨_, List.getElem_mem _,
        (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
    · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
      rw [T.valid.1.t0_t2] at h1
      exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
        ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
  · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
  · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩

/-- An edge inside the trace of `C_g` used by the restricted graph is in the inner graph of the
cycle `C_g`. -/
theorem letterRc_inner_edges {e : ℕ} (he : e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges) :
    e ∈ (T.ringInner hR arcChoice hN g).edges := by
  obtain ⟨idx, hd, he⟩ := he
  exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), he⟩

/-- A vertex of `Ω_g` is a track node of the trace of `C_g`, so it is in its inner graph. -/
theorem letterRc_Ω_inner {v : ℕ} (hv : v ∈ rc.Ω_g) :
    v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
  Or.inl (Or.inl ((rc.hΩ_track v).mp hv))

/-- **A later cycle in the refined annulus.** Take a cycle `C_r` with `g < r`. There is a list `Γ'`
of flags of the refined annulus such that the labels on the side of the outer face are in the
outer graph of `C_r`, and the labels off that side, and the cells whose face `faceA` is off that
side, are in the inner graph of `C_r`.

The list `Γ'` is the list `Γ_r_out` of `RingCropOuterRings` in the annulus before the
refinement. The refinement keeps the sides of old flags, every new flag is on the side of an old
flag with its label, and the face `faceA` of a refined cell is on the side of the face of the cell
(`LetterKeepsSides`). -/
theorem letterAnn_ring (hrings : RingCropOuterRings T hR arcChoice hN g rc)
    {ms : MultiCellStep (letterBM rc.M_out) rc.outerCells} (hms : LetterKeepsSides ms)
    (r : Fin s) (hgr : g < r) :
    ∃ Γ' : List (Fin ms.M'.F),
      (∀ z, ms.M'.SameFaceSide Γ' z (letterOuter rc ms) → ∀ v, ms.M'.lab z = some v →
        v ∈ (T.ringOuter hR arcChoice hN r).verts) ∧
      (∀ z, ¬ ms.M'.SameFaceSide Γ' z (letterOuter rc ms) → ∀ v, ms.M'.lab z = some v →
        v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
      ∀ τ : Fin rc.outerCells.length,
        ¬ ms.M'.SameFaceSide Γ' (ms.refs τ).faceA (letterOuter rc ms) →
        (∀ v ∈ rc.outerCells[τ].verts, v ∈ (T.ringInner hR arcChoice hN r).verts) ∧
        ∀ e ∈ rc.outerCells[τ].edges, e ∈ (T.ringInner hR arcChoice hN r).edges := by
  obtain ⟨Γr, -, -, htrue, hfalse, hcell⟩ := hrings r hgr
  obtain ⟨hold, href, hnew⟩ := hms
  refine ⟨Γr.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 ms.hF⟩, ?_, ?_, ?_⟩
  · intro z hz v hv
    obtain ⟨u, hzu, hlu⟩ := hnew Γr z
    have hu : rc.M_out.SameFaceSide Γr u rc.outer_out :=
      (hold Γr u rc.outer_out).mp (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzu) hz)
    exact htrue u hu v (hlu.symm.trans hv)
  · intro z hz v hv
    obtain ⟨u, hzu, hlu⟩ := hnew Γr z
    have hu : ¬ rc.M_out.SameFaceSide Γr u rc.outer_out := fun hu =>
      hz (Relation.EqvGen.trans _ _ _ hzu ((hold Γr u rc.outer_out).mpr hu))
    exact hfalse u hu v (hlu.symm.trans hv)
  · intro τ hτ
    have hf : rc.outerCells[τ].face < rc.M_out.F :=
      (rc.houterCells_props _ (List.getElem_mem τ.2)).2.2.2.choose
    refine hcell τ hf fun ho => hτ ?_
    exact Relation.EqvGen.trans _ _ _ (href Γr τ hf)
      ((hold Γr ⟨rc.outerCells[τ].face, hf⟩ rc.outer_out).mpr ho)

end Ring

end

end MinorDecomp
