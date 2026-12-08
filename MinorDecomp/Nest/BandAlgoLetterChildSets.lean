module

public import MinorDecomp.Nest.BandAlgoLetterChildRays
public import MinorDecomp.Nest.BandAlgoPlanarCertSpheresHelpers
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The sets of the child of a letter band at level `0` (Lemma 10.7)

The letter programs (crosscap and handle) build the child cylinder of their band at level `0`,
with no extra deletions and every vertex sent to the one opening. They read the core of the
sphere from masks that they compute from the traces of the levels, and the vortex of the child
from the outstanding masks. Here we show, for any letter, what these masks and sets are.

* Section 2 (any traced sphere `B`): the traces of the levels read back as flags
  (`lcFlagsFin_level`, `lcFlagsFin_topList`), the side mask of a level that the programs compute
  (`lcSideMask_level`), and the core masks built from it (`coreVTop_mask`, `coreETop_mask`,
  `coreE_level_mask`).
* Section 4 (any `BandSphereData`): at level `0`, the region is the outstanding graph
  (`regV_zero`, `regE_zero`), the center of the child is the outstanding graph
  (`ctrV_zero`, `ctrE_zero`), and the vortex of the child is the core together with the
  outstanding graph (`holeV_zero`, `holeE_zero`).
-/

namespace MinorDecomp

open MinorDecomp.LetterKind

public section

/-! ## 1. The core masks of a traced sphere -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-! The programs compute on their own copy `A` of the map of the sphere. We state the facts for
any `A` with `B.M = A`, so that no unfolding is needed to match the two. -/

/-- **A trace of the program, read back as flags**, is the trace of the sphere: the programs read
the trace of level `i` as a list of numbers and turn it back into flags (`lcFlagsFin`). -/
theorem lcFlagsFin_level {A : NodeMap} (hM : B.M = A) (i : Fin (3 * n + 2)) {Γraw : List ℕ}
    (hΓ : Γraw = (B.Γ i).map Fin.val) : (lcFlagsFin A Γraw).map Fin.val = (B.Γ i).map Fin.val := by
  subst hM hΓ
  rw [lcFlagsFin_map_val]

/-- **The labels of the top trace of the program** are the top list of the sphere. -/
theorem lcFlagsFin_topList {A : NodeMap} (hM : B.M = A) {Γraw : List ℕ}
    (hΓ : Γraw = (B.Γ (top n)).map Fin.val) :
    (lcFlagsFin A Γraw).map (fun z => A.labN z.1 - 1) = B.topList := by
  subst hM hΓ
  rw [lcFlagsFin_map_val]
  exact B.topList_eq_labN

/-- **The side mask of a level, as the letter programs compute it.** The programs turn the trace
of level `i` back into flags and mark the flags on the side of the opening face. This is the side
`onChosenSide` of the opening. -/
theorem lcSideMask_level {A : NodeMap} (hM : B.M = A) (i : Fin (3 * n + 2)) {Γraw : List ℕ}
    (hΓ : Γraw = (B.Γ i).map Fin.val) {fo : ℕ} (hfo : fo = B.fOpen.1) (z : Fin B.M.F) :
    (if h : fo < A.F then lcSideMaskDet A.toMap (lcFlagsFin A Γraw) ⟨fo, h⟩
      else []).getD z.1 0 = 1 ↔ onChosenSide B.M.toMap (B.Γ i) B.fOpen z := by
  subst hM hΓ hfo
  rw [dite_eq_left B.fOpen.2, lcFlagsFin_map_val, lcSideMaskDet_getD_eq_one]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **The core vertex mask of the top level**, as the letter programs compute it from the top
trace, is the mask of the core `coreV` (`bandCoreVertMaskDet_eq_setMask`). -/
theorem coreVTop_mask {A : NodeMap} (hM : B.M = A) {Γraw : List ℕ}
    (hΓ : Γraw = (B.Γ (top n)).map Fin.val) {fo : ℕ} (hfo : fo = B.fOpen.1) {faceAs : List ℕ}
    (hfA : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    bandCoreVertMaskDet G.n A
      (if h : fo < A.F then lcSideMaskDet A.toMap (lcFlagsFin A Γraw) ⟨fo, h⟩ else [])
      (lcOnCycleMaskDet A.toMap (lcFlagsFin A Γraw)) B.cells faceAs = setMask G.n B.coreV := by
  subst hM
  refine bandCoreVertMaskDet_eq_setMask B _ _ faceAs (B.lcSideMask_level rfl _ hΓ hfo)
    (fun z => ?_) hfA
  subst hΓ
  rw [lcFlagsFin_map_val]
  exact lcOnCycleMaskDet_getD_eq_one _ _ z

/-- **The core edge mask of the top level**, as the letter programs compute it, is the mask of
the core `coreE` (`bandCoreEdgeMaskDet_eq_setMask`). -/
theorem coreETop_mask {A : NodeMap} (hM : B.M = A) {Γraw : List ℕ}
    (hΓ : Γraw = (B.Γ (top n)).map Fin.val) {fo : ℕ} (hfo : fo = B.fOpen.1) {faceAs : List ℕ}
    (hfA : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    bandCoreEdgeMaskDet G.m
      (if h : fo < A.F then lcSideMaskDet A.toMap (lcFlagsFin A Γraw) ⟨fo, h⟩ else [])
      B.cells faceAs = setMask G.m B.coreE := by
  subst hM
  exact bandCoreEdgeMaskDet_eq_setMask B _ faceAs (B.lcSideMask_level rfl _ hΓ hfo) hfA

/-- **The core edge mask of level `i`**, as the letter programs compute it, marks the edges of the
cells whose first face is on the side of the opening (`bandCoreEdgeMaskDet_level`). -/
theorem coreE_level_mask {A : NodeMap} (hM : B.M = A) (i : Fin (3 * n + 2)) {Γraw : List ℕ}
    (hΓ : Γraw = (B.Γ i).map Fin.val) {fo : ℕ} (hfo : fo = B.fOpen.1) {faceAs : List ℕ}
    (hfA : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    ∀ e < G.m, ((bandCoreEdgeMaskDet G.m
      (if h : fo < A.F then lcSideMaskDet A.toMap (lcFlagsFin A Γraw) ⟨fo, h⟩ else [])
      B.cells faceAs).getD e 0 = 1 ↔
        ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ i) B.fOpen (B.refs k).faceA ∧
          e ∈ B.cells[k].edges) := by
  subst hM
  exact bandCoreEdgeMaskDet_level B i _ faceAs (B.lcSideMask_level rfl i hΓ hfo) hfA

end BandSphere

/-! ## 2. The sets of the child at level `0` -/

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- At level `0` the region of vertices is the outstanding set: no level is inside it. -/
theorem regV_zero : d.regV 0 = d.Vout := by
  ext v
  constructor
  · rintro (h | ⟨_, _, h, _⟩)
    · exact h
    · exact absurd h (lt_irrefl 0)
  · exact Or.inl

/-- At level `0` the region of edges is the outstanding set. -/
theorem regE_zero : d.regE 0 = d.Eout := by
  ext e
  constructor
  · rintro (h | ⟨_, _, h, _⟩)
    · exact h
    · exact absurd h (lt_irrefl 0)
  · exact Or.inl

/-- At level `0` the boundary cycle of a sphere is its set of opening nodes. -/
private theorem rimN_zero (o : Fin κ.openings) : (d.sph o).rimN 0 = {v | v ∈ (d.sph o).ports} :=
  ite_eq_left rfl

/-- **The center of the child at level `0`** is the outstanding vertex set, when no vertex is
deleted and every vertex goes to the opening `o`. An outstanding vertex on a cell of the sphere
is an opening node (`Vout_meet`), so it is on the boundary cycle. -/
theorem ctrV_zero (o : Fin κ.openings) {side : ℕ → Option (Fin κ.openings)}
    (hside : ∀ v, side v = some o) : d.ctrV 0 ∅ side o = d.Vout := by
  ext v
  constructor
  · rintro ⟨h, -⟩
    rwa [regV_zero] at h
  · intro hv
    refine ⟨(d.regV_zero).symm ▸ hv, Finset.notMem_empty v, hside v, fun k _ hvk => ?_⟩
    rw [rimN_zero]
    exact d.Vout_meet o v hv (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)

/-- **The center edges of the child at level `0`** are the outstanding edges, when no vertex is
deleted and every vertex goes to the opening `o`: no cell of the sphere has an outstanding edge
(`cells_Eout`). -/
theorem ctrE_zero (o : Fin κ.openings) {side : ℕ → Option (Fin κ.openings)}
    (hside : ∀ v, side v = some o) : d.ctrE 0 ∅ side o = d.Eout := by
  ext e
  constructor
  · rintro ⟨h, -⟩
    rwa [regE_zero] at h
  · intro he
    obtain ⟨h, -, -⟩ := d.Eout_sub e he
    exact ⟨(d.regE_zero).symm ▸ he, ⟨h, Finset.notMem_empty _, Finset.notMem_empty _, hside _⟩,
      fun k _ hek => d.cells_Eout o _ (List.getElem_mem k.2) e hek he⟩

/-- **The vortex vertices of the child at level `0`** are the core of the sphere together with
the outstanding vertices, when no vertex is deleted and every vertex goes to the opening `o`. -/
theorem holeV_zero (o : Fin κ.openings) {side : ℕ → Option (Fin κ.openings)}
    (hside : ∀ v, side v = some o) : d.holeV 0 ∅ side o = (d.sph o).coreV ∪ d.Vout := by
  ext v
  change ((v ∈ (d.sph o).coreV ∧ v ∉ d.regV 0) ∨ (v ∈ d.regV 0 ∧ v ∉ (∅ : Finset ℕ) ∧
    side v = some o)) ↔ v ∈ (d.sph o).coreV ∨ v ∈ d.Vout
  rw [regV_zero]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    exacts [Or.inl h, Or.inr h]
  · intro h
    by_cases hv : v ∈ d.Vout
    · exact Or.inr ⟨hv, Finset.notMem_empty v, hside v⟩
    · exact Or.inl ⟨h.resolve_right hv, hv⟩

/-- **The vortex edges of the child at level `0`** are the core edges of the sphere together with
the outstanding edges, when no vertex is deleted and every vertex goes to the opening `o`. -/
theorem holeE_zero (o : Fin κ.openings) {side : ℕ → Option (Fin κ.openings)}
    (hside : ∀ v, side v = some o) : d.holeE 0 ∅ side o = (d.sph o).coreE ∪ d.Eout := by
  ext e
  change ((e ∈ (d.sph o).coreE ∧ e ∉ d.regE 0) ∨ (e ∈ d.regE 0 ∧
    ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ (∅ : Finset ℕ) ∧
      (S.graph.edge ⟨e, h⟩).2 ∉ (∅ : Finset ℕ) ∧ side (S.graph.edge ⟨e, h⟩).1 = some o)) ↔
    e ∈ (d.sph o).coreE ∨ e ∈ d.Eout
  rw [regE_zero]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    exacts [Or.inl h, Or.inr h]
  · intro h
    by_cases he : e ∈ d.Eout
    · obtain ⟨hlt, -, -⟩ := d.Eout_sub e he
      exact Or.inr ⟨he, hlt, Finset.notMem_empty _, Finset.notMem_empty _, hside _⟩
    · exact Or.inl ⟨h.resolve_right he, he⟩

/-- The vortex vertices of the child at level `0` are vertices of the graph: a core vertex lies
inside the top level (`coreV_sub_insideV`), and an outstanding vertex is a vertex
(`Vout_sub`). -/
theorem lt_of_mem_holeV_zero (o : Fin κ.openings) {side : ℕ → Option (Fin κ.openings)}
    (hside : ∀ v, side v = some o) {v : ℕ} (hv : v ∈ d.holeV 0 ∅ side o) : v < S.graph.n := by
  rw [d.holeV_zero o hside] at hv
  rcases hv with hv | hv
  · exact (d.sph o).insideV_lt ((d.sph o).coreV_sub_insideV hv)
  · exact (d.Vout_sub v hv).1

/-- The vortex edges of the child at level `0` are edges of the graph: a core edge is an edge of
a cell (`cell_edges`), and an outstanding edge is an edge (`Eout_sub`). -/
theorem lt_of_mem_holeE_zero (o : Fin κ.openings) {side : ℕ → Option (Fin κ.openings)}
    (hside : ∀ v, side v = some o) {e : ℕ} (he : e ∈ d.holeE 0 ∅ side o) : e < S.graph.m := by
  rw [d.holeE_zero o hside] at he
  rcases he with ⟨k, -, hek⟩ | he
  · obtain ⟨h, -⟩ := (d.sph o).cell_edges _ (List.getElem_mem k.2) e hek
    exact h
  · obtain ⟨h, -⟩ := d.Eout_sub e he
    exact h

end BandSphereData

end

end MinorDecomp
