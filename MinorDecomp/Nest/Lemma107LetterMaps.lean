module

public import MinorDecomp.Nest.Lemma107PlanarCore
public import MinorDecomp.Nest.CropFamily
public import MinorDecomp.Nest.OuterRingPreserve
import MinorDecomp.Wram.FastArithHook

/-!
# The refined annulus and the refined rectangle

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the level cycles in the
annulus outside `C_g` and in the rectangles. To trace a path of the graph as a path of a map, every
cell it crosses needs its chords. So we refine both maps, as nest does for the planar band:

- the annulus `rc.M_out`, whose hole is labelled by `Ω_g` (`letterAnnulus_props`);
- the rectangle `rectMapLift rc rect`, whose cap is labelled by its boundary
  (`letterRect_props`).

The refinement leaves the hole, the outer face and the cap alone, since no cell is drawn in them.
The cells of each map satisfy the hypotheses of `traceSimplePath_in_cells`
(`letterAnnulus_cells`, `letterRect_cells`). Unlike nest, we do not paste the two maps: for a
letter the paste is not a sphere.
-/

namespace MinorDecomp

@[expose] public section

/-- A node map as a base map without real edges. -/
def letterBM (M : NodeMap) : BaseMap := { toNodeMap := M, real := fun _ => false }

theorem letterBM_valid {M : NodeMap} (hM : M.IsValid) : (letterBM M).IsValid :=
  ⟨hM, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [letterBM] at h,
    fun _ _ h => by simp [letterBM] at h⟩

/-- **The refinement keeps the sides of old flags** (the facts of `MultiCellStepSfs`).
For every list `Γ` of old flags: two old flags are on the same side of `Γ` before and after the
refinement, the inner face of a refined cell is on the side of its old face, and every flag is on
the side of an old flag with the same label. -/
def LetterKeepsSides {M : BaseMap} {cs : List Cell} (ms : MultiCellStep M cs) : Prop :=
  (∀ (Γ : List (Fin M.F)) (a b : Fin M.F),
    ms.M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 ms.hF⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 ms.hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 ms.hF⟩ ↔
    M.SameFaceSide Γ a b) ∧
  (∀ (Γ : List (Fin M.F)) (k : Fin cs.length) (hf : cs[k].face < M.F),
    ms.M'.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 ms.hF⟩)
      (ms.refs k).faceA ⟨cs[k].face, Nat.lt_of_lt_of_le hf ms.hF⟩) ∧
  ∀ (Γ : List (Fin M.F)) (z : Fin ms.M'.F), ∃ u : Fin M.F,
    ms.M'.SameFaceSide (Γ.map fun w => ⟨w.1, Nat.lt_of_lt_of_le w.2 ms.hF⟩)
      z ⟨u.1, Nat.lt_of_lt_of_le u.2 ms.hF⟩ ∧ ms.M'.lab z = M.lab u

/-- A refinement that records the sides of old flags (`MultiCellStepSfs`) keeps them. -/
theorem letterKeepsSides_of_sfs {M : BaseMap} {cs : List Cell} (m : MultiCellStepSfs M cs) :
    LetterKeepsSides m.ms :=
  ⟨m.sfs_old_iff, m.sfs_ref_faceA, m.sfs_flag_to_old⟩

section Annulus

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s} (rc : RingCropData T hR arcChoice hN g)

/-- **The refined annulus keeps the sides of old flags.** The planar
`exists_refine_ordinaryCells_sfs` refines the cells of the annulus, and keeps the sides of every
list of old flags. -/
theorem letterRefineAnnulus_sides :
    ∃ ms : MultiCellStep (letterBM rc.M_out) rc.outerCells, LetterKeepsSides ms := by
  obtain ⟨m⟩ := exists_refine_ordinaryCells_sfs (letterBM_valid rc.hM_out_valid) rc.outerCells
    (fun c hc => let ⟨hnd, _, _, hf, happ, _, _⟩ := rc.houterCells_props c hc
      ⟨hnd, rc.houterCells_ord c hc, hf, happ⟩)
    rc.houterCells_disj
  exact ⟨m.ms, letterKeepsSides_of_sfs m⟩

/-- No cell of the annulus is drawn in its hole. -/
theorem letterAnnulus_hole_unt : ∀ c ∈ rc.outerCells, ∀ hc : c.face < (letterBM rc.M_out).F,
    ¬ (letterBM rc.M_out).SameFace ⟨c.face, hc⟩ rc.hole_out :=
  fun c hc _ => (rc.houterCells_props c hc).2.2.2.choose_spec.2.2

/-- No cell of the annulus is drawn in its outer face. -/
theorem letterAnnulus_outer_unt : ∀ c ∈ rc.outerCells, ∀ hc : c.face < (letterBM rc.M_out).F,
    ¬ (letterBM rc.M_out).SameFace ⟨c.face, hc⟩ rc.outer_out :=
  fun c hc _ => (rc.houterCells_props c hc).2.2.2.choose_spec.2.1

/-- The hole of the refined annulus. -/
def letterHole (ms : MultiCellStep (letterBM rc.M_out) rc.outerCells) : Fin ms.M'.F :=
  ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms.hF⟩

/-- The outer face of the refined annulus. -/
def letterOuter (ms : MultiCellStep (letterBM rc.M_out) rc.outerCells) : Fin ms.M'.F :=
  ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms.hF⟩

/-- **The refined annulus is a sphere with its hole and outer face.** The hole is simple and
labelled by `Ω_g`, the society vertices of `S` appear around the outer face, and the nodes are those
of the annulus. -/
theorem letterAnnulus_props (ms : MultiCellStep (letterBM rc.M_out) rc.outerCells) :
    ms.M'.toNodeMap.IsValid ∧ ms.M'.eulerChar = 2 ∧ ms.M'.IsOrientable ∧
    (∀ v, ms.M'.IsNode v ↔ rc.M_out.IsNode v) ∧
    ms.M'.IsSimpleFace (letterHole rc ms) ∧
    ms.M'.toNodeMap.faceLabs (letterHole rc ms) = rc.Ω_g.map some ∧
    ms.M'.AppearsAround (letterOuter rc ms) S.sites ∧
    ¬ ms.M'.SameFace (letterHole rc ms) (letterOuter rc ms) := by
  refine ⟨ms.valid.1, ms.euler.trans rc.hM_out_chi, ms.orient.mpr rc.hM_out_ori,
    ms.isNode_iff, ms.untouched_isSimpleFace (letterAnnulus_hole_unt rc) rc.hM_out_hole_simple,
    (ms.untouched_faceLabs (letterAnnulus_hole_unt rc)).trans rc.hM_out_hole_labs,
    ms.untouched_appears rc.outer_out (letterAnnulus_outer_unt rc) S.sites rc.hM_out_outer,
    fun h => rc.hM_out_outer_ne_hole ?_⟩
  exact ((ms.untouched_sameFace rc.hole_out (letterAnnulus_hole_unt rc) rc.outer_out).mp h).symm

/-- The chords of a cell of the refined annulus miss the hole and the outer face, on both of
their sides. -/
theorem letterAnnulus_chord_off (ms : MultiCellStep (letterBM rc.M_out) rc.outerCells)
    (i : Fin rc.outerCells.length) {a b : ℕ} (ha : a ∈ rc.outerCells[i].ports)
    (hb : b ∈ rc.outerCells[i].ports) (hab : a ≠ b) :
    ¬ ms.M'.SameFace (letterHole rc ms) ((ms.refs i).chord a b) ∧
    ¬ ms.M'.SameFace (letterHole rc ms) (ms.M'.t2 ((ms.refs i).chord a b)) ∧
    ¬ ms.M'.SameFace (letterOuter rc ms) ((ms.refs i).chord a b) ∧
    ¬ ms.M'.SameFace (letterOuter rc ms) (ms.M'.t2 ((ms.refs i).chord a b)) :=
  ⟨(ms.chord_off_untouched (letterAnnulus_hole_unt rc) i ha hb hab).1,
    (ms.chord_off_untouched (letterAnnulus_hole_unt rc) i ha hb hab).2,
    (ms.chord_off_untouched (letterAnnulus_outer_unt rc) i ha hb hab).1,
    (ms.chord_off_untouched (letterAnnulus_outer_unt rc) i ha hb hab).2⟩

/-- **The cells of the refined annulus can trace paths.** These are the hypotheses of
`traceSimplePath_in_cells` for the annulus, and every edge of the outer graph lies in a cell. -/
theorem letterAnnulus_cells (ms : MultiCellStep (letterBM rc.M_out) rc.outerCells) :
    (∀ c ∈ rc.outerCells, ∀ e ∈ c.edges, ∃ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts) ∧
    (∀ e, (∃ c ∈ rc.outerCells, e ∈ c.edges) →
      ∃ i : Fin rc.outerCells.length, e ∈ rc.outerCells[i].edges ∧
        ∀ i' : Fin rc.outerCells.length, e ∈ rc.outerCells[i'].edges → i' = i) ∧
    (∀ c ∈ rc.outerCells, ∀ v ∈ c.verts, ms.M'.IsNode v → v ∈ c.ports) ∧
    (∀ i j : Fin rc.outerCells.length, i ≠ j →
      ∀ v ∈ rc.outerCells[i].verts, v ∈ rc.outerCells[j].verts → ms.M'.IsNode v) ∧
    (∀ e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges, ∃ c ∈ rc.outerCells, e ∈ c.edges) := by
  refine ⟨fun c hc e he => ?_, fun e ⟨c, hc, he⟩ => ?_, fun c hc v hv hnode => ?_,
    fun i j hij v hvi hvj => ?_, fun e he => ?_⟩
  · obtain ⟨h, _, h1, h2⟩ := rc.houterCells_edges c hc e he
    exact ⟨h, h1, h2⟩
  · exact rc.houterCells_cov e (rc.houterCells_edges c hc e he).2.1
  · exact rc.houterCells_node_port c hc v hv ((ms.isNode_iff v).mp hnode)
  · exact (ms.isNode_iff v).mpr (rc.houterCells_shared i j hij v hvi hvj)
  · obtain ⟨i, hi, _⟩ := rc.houterCells_cov e he
    exact ⟨_, List.getElem_mem i.2, hi⟩

end Annulus

section Rect

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
  {Z_g : Finset ℕ} {m : ℕ} {hm : 4 ≤ m}
  {st : DrawnIsolatedStrip rc.S_g Z_g m (Nat.le_of_succ_le (Nat.le_of_succ_le hm))}
  (rect : RetainedRectData rc.S_g Z_g m hm st)

/-- **The refined rectangle.** Every cell of the rectangle, pushed to `S`, gets its chords. -/
theorem letterRefineRect :
    Nonempty (MultiCellStep (letterBM (rectMapLift rc rect)) (liftRectCells rc rect)) := by
  obtain ⟨hMr_val, _, _, _, _, _, _, _, _, hcsr_props, hcsr_disj, _⟩ := rectMapLift_props rc rect
  exact exists_refine_ordinaryCells (letterBM_valid hMr_val) _
    (fun c hc => let ⟨hnd, hle, _, _, hf, happ, _⟩ := hcsr_props c hc; ⟨hnd, hle, hf, happ⟩)
    hcsr_disj

/-- No cell of the rectangle is drawn in its cap. -/
theorem letterRect_cap_unt : ∀ c ∈ liftRectCells rc rect,
    ∀ hc : c.face < (letterBM (rectMapLift rc rect)).F,
    ¬ (letterBM (rectMapLift rc rect)).SameFace ⟨c.face, hc⟩ rect.f_rect := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _⟩ := rectMapLift_props rc rect
  exact fun c hc _ => (hcsr_props c hc).2.2.2.2.choose_spec.2

/-- The cap of the refined rectangle. -/
def letterCap (ms : MultiCellStep (letterBM (rectMapLift rc rect)) (liftRectCells rc rect)) :
    Fin ms.M'.F :=
  ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms.hF⟩

/-- **The refined rectangle is a sphere with its cap.** The cap is simple and labelled by the
boundary of the rectangle: `x1, inX, xR` on the `X` boundary, path `8n - 2`, then `yR, inY, y1` on
the `Y` boundary, then path `1`. -/
theorem letterRect_props
    (ms : MultiCellStep (letterBM (rectMapLift rc rect)) (liftRectCells rc rect)) :
    ms.M'.toNodeMap.IsValid ∧ ms.M'.eulerChar = 2 ∧ ms.M'.IsOrientable ∧
    (∀ v, ms.M'.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v) ∧
    ms.M'.IsSimpleFace (letterCap rc rect ms) ∧
    ms.M'.toNodeMap.faceLabs (letterCap rc rect ms) =
      ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++
       rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++
       [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some := by
  obtain ⟨_, hMr_chi, hMr_ori, hMr_simp, hMr_node, hMr_labs, _⟩ := rectMapLift_props rc rect
  exact ⟨ms.valid.1, ms.euler.trans hMr_chi, ms.orient.mpr hMr_ori,
    fun v => (ms.isNode_iff v).trans (hMr_node v),
    ms.untouched_isSimpleFace (letterRect_cap_unt rc rect) hMr_simp,
    (ms.untouched_faceLabs (letterRect_cap_unt rc rect)).trans hMr_labs⟩

/-- The chords of a cell of the refined rectangle miss its cap, on both of their sides. -/
theorem letterRect_chord_off
    (ms : MultiCellStep (letterBM (rectMapLift rc rect)) (liftRectCells rc rect))
    (i : Fin (liftRectCells rc rect).length) {a b : ℕ}
    (ha : a ∈ (liftRectCells rc rect)[i].ports) (hb : b ∈ (liftRectCells rc rect)[i].ports)
    (hab : a ≠ b) :
    ¬ ms.M'.SameFace (letterCap rc rect ms) ((ms.refs i).chord a b) ∧
    ¬ ms.M'.SameFace (letterCap rc rect ms) (ms.M'.t2 ((ms.refs i).chord a b)) :=
  ms.chord_off_untouched (letterRect_cap_unt rc rect) i ha hb hab

/-- **The cells of the refined rectangle can trace paths.** These are the hypotheses of
`traceSimplePath_in_cells` for the rectangle, and every edge of the rectangle lies in a cell. -/
theorem letterRect_cells
    (ms : MultiCellStep (letterBM (rectMapLift rc rect)) (liftRectCells rc rect)) :
    (∀ c ∈ liftRectCells rc rect, ∀ e ∈ c.edges, ∃ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ c.verts) ∧
    (∀ e, (∃ c ∈ liftRectCells rc rect, e ∈ c.edges) →
      ∃ i : Fin (liftRectCells rc rect).length, e ∈ (liftRectCells rc rect)[i].edges ∧
        ∀ i' : Fin (liftRectCells rc rect).length, e ∈ (liftRectCells rc rect)[i'].edges →
          i' = i) ∧
    (∀ c ∈ liftRectCells rc rect, ∀ v ∈ c.verts, ms.M'.IsNode v → v ∈ c.ports) ∧
    (∀ i j : Fin (liftRectCells rc rect).length, i ≠ j →
      ∀ v ∈ (liftRectCells rc rect)[i].verts, v ∈ (liftRectCells rc rect)[j].verts →
        ms.M'.IsNode v) ∧
    (∀ e ∈ rc.emb.eEmb '' rect.E_rect, ∃ c ∈ liftRectCells rc rect, e ∈ c.edges) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hce, hcov, _, hport, hshared⟩ :=
    rectMapLift_props rc rect
  refine ⟨fun c hc e he => ?_, fun e ⟨c, hc, he⟩ => ?_, fun c hc v hv hnode => ?_,
    fun i j hij v hvi hvj => ?_, fun e he => ?_⟩
  · obtain ⟨h, _, h1, h2⟩ := hce c hc e he
    exact ⟨h, h1, h2⟩
  · exact hcov e (hce c hc e he).2.1
  · exact hport c hc v hv ((ms.isNode_iff v).mp hnode)
  · exact (ms.isNode_iff v).mpr (hshared i j hij v hvi hvj)
  · obtain ⟨i, hi, _⟩ := hcov e he
    exact ⟨_, List.getElem_mem i.2, hi⟩

end Rect

end

end MinorDecomp
