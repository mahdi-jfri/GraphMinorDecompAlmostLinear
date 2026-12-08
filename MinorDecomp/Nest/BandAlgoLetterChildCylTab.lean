module

public import MinorDecomp.Nest.BandAlgoLetterChildCyl
public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
public import MinorDecomp.Nest.BandAlgoLetterHostCert
public import MinorDecomp.Nest.BandAlgoLayersMaskMath
import all MinorDecomp.Nest.BandAlgoLayersMaskMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The tables of the child cylinder of a letter band (Lemma 10.7)

`BandSphereData.letterChildCylDet_eq_of_data` (`Nest/BandAlgoLetterChildCyl.lean`) asks that the
inputs of `letterChildCylDet` are closed forms read from the traced sphere of the opening. The
programs of both letters compute these inputs from their tables in the same way: they cut the
sphere map along the top trace by `lcPeelDet`, keep the cells whose first face is on the side of
the opening, and read the faces and chords of the kept cells through the table of the cut.

Here we show, for any band kind, that these computed inputs are the closed forms, once the tables
of the program are the parts of the sphere (`BandSphereData.letterChildCylDet_tab_eq`). The parts
are: the map, the opening face and the top trace of the sphere, its cells with their two faces and
chords, its level cycles, the core edge masks of its levels, and the masks of the vortex of the
child.

Two facts hold on their own and are used by the letter certificates: the core edge mask of a level
(`bandCoreEdgeMaskDet_level`) and the segment of a gap radial path at level `0`, which ends at its
cut (`BandSphereData.seg_zero`).
-/

namespace MinorDecomp

public section

/-! ## 1. Small facts -/

/-- Flags on the same face are on the same side of any cycle. -/
private theorem sameFaceSide_of_sameFace {M : Map} (Γ : List (Fin M.F)) {x u : Fin M.F}
    (h : M.SameFace x u) : M.SameFaceSide Γ x u :=
  (Map.sameFace_iff_eqvGen.mp h).mono fun _ _ h => Or.inl h

/-- The alignment of the program is the alignment of the proof. -/
private theorem alignCycleBySideDet_eq {M : Map} {C : List (Fin M.F)} {f_side : Fin M.F}
    {side : List ℕ} (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide C f_side z) :
    alignCycleBySideDet M C side = M.alignCycleToSide C f_side := by
  unfold alignCycleBySideDet Map.alignCycleToSide
  apply List.map_congr_left
  intro c _
  by_cases hc : M.SameFaceSide C f_side c
  · rw [ite_eq_left ((hside c).mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc ((hside c).mp h)), ite_eq_right hc]

/-- The ascending list of a mask is the ascending list of the set that it marks. -/
theorem ascCompactList_eq_l107ChildSetList {N : ℕ} {mask : List ℕ} {X : Set ℕ}
    (h : ∀ v < N, mask.getD v 0 ≠ 0 ↔ v ∈ X) :
    ascCompactList N mask = l107ChildSetList N X := by
  unfold ascCompactList l107ChildSetList
  apply List.filter_congr
  intro v hv
  rw [Bool.eq_iff_iff, bne_iff_ne]
  simp only [decide_eq_true_eq]
  exact h v (List.mem_range.mp hv)

/-- The ascending list of a mask is `setList` of the set that it marks. -/
theorem ascCompactList_eq_setList {N : ℕ} {mask : List ℕ} {X : Set ℕ}
    (h : ∀ v < N, mask.getD v 0 ≠ 0 ↔ v ∈ X) :
    ascCompactList N mask = setList N X := by
  rw [ascCompactList_eq_l107ChildSetList h, l107ChildSetList_eq_setList]

/-- **The core edge mask of a level**: `bandCoreEdgeMaskDet` with the side mask of the trace of
level `i` marks the edges of the cells whose first face is inside that trace. -/
theorem bandCoreEdgeMaskDet_level {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) (sideMask faceAs : List ℕ)
    (hside : ∀ z : Fin B.M.F, sideMask.getD z.1 0 = 1 ↔ onChosenSide B.M.toMap (B.Γ i) B.fOpen z)
    (hfaceAs : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    ∀ e < G.m, ((bandCoreEdgeMaskDet G.m sideMask B.cells faceAs).getD e 0 = 1 ↔
      ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ i) B.fOpen (B.refs k).faceA ∧
        e ∈ B.cells[k].edges) := by
  intro e he
  have hm0 : (List.replicate G.m 0).length = G.m := List.length_replicate
  unfold bandCoreEdgeMaskDet
  rw [foldl_cells_getD _ _ _ _ _ _ (by rw [hm0]; exact he)]
  have hrep : (List.replicate G.m 0).getD e 0 ≠ 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact he)]; simp
  simp only [hrep, false_or, List.mem_range]
  constructor
  · rintro ⟨k, hk, hs, hek⟩
    refine ⟨⟨k, hk⟩, (hside (B.refs ⟨k, hk⟩).faceA).mp (hfaceAs ⟨k, hk⟩ ▸ hs), ?_⟩
    rwa [List.getD_eq_getElem _ _ hk] at hek
  · rintro ⟨k, hs, hek⟩
    refine ⟨k.1, k.2, hfaceAs k ▸ (hside (B.refs k).faceA).mpr hs, ?_⟩
    rwa [List.getD_eq_getElem _ _ k.2]

/-! ## 2. The cut of the program at the top trace -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- The side mask of the cut of the program at the top trace reads the side of the opening. -/
theorem lcPeelDet_top_side (z : Fin B.M.F) :
    (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.1.getD z.1 0 = 1 ↔
      B.M.toMap.SameFaceSide (B.Γ (top n)) B.fOpen z :=
  LetterKind.lcSideMaskDet_getD_eq_one _ _ _ _

private theorem kept_eq :
    keptFlagsBySide B.M.toMap (lcSideMaskDet B.M.toMap (B.Γ (top n)) B.fOpen) = B.l107Peel0Kept :=
  keptFlagsBySide_congr _ fun z => by
    rw [LetterKind.lcSideMaskDet_getD_eq_one]
    exact (l107ChildSideMask_getD _ _ _ _).symm

/-- The map of the cut of the program at the top trace is `l107PeelMap 0`. -/
theorem lcPeelDet_top_map (hm : 0 ≤ 3 * n) :
    (lcPeelDet B.M (B.Γ (top n)) B.fOpen).1 = B.l107PeelMap 0 hm := by
  have hal := alignCycleBySideDet_eq (C := B.Γ (top n)) (f_side := B.fOpen)
    (LetterKind.lcSideMaskDet_getD_eq_one B.M.toMap (B.Γ (top n)) B.fOpen)
  simp only [lcPeelDet, hal, B.kept_eq]
  rfl

/-- A flag kept by the cut goes to its number in the table of the program. -/
theorem lcPeelDet_top_otn (hm : 0 ≤ 3 * n) (z : Fin B.M.F)
    (hz : B.M.toMap.SameFaceSide (B.Γ (top n)) B.fOpen z ∨
      B.M.toMap.SameFaceSide (B.Γ (top n)) B.fOpen (B.M.t2 z)) :
    (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.2.1.getD z.1 0 = (B.l107PeelOtn 0 hm z).1 := by
  have hmem : z ∈ B.l107Peel0Kept :=
    ((keptFlagsBySide_spec (B.Γ (top n)) B.fOpen B.l107Peel0Side
      (l107ChildSideMask_getD B.M (B.Γ (top n)) B.fOpen)).2 z).mpr hz
  have hmem' : z ∈ keptFlagsBySide B.M.toMap (lcSideMaskDet B.M.toMap (B.Γ (top n)) B.fOpen) := by
    rw [B.kept_eq]; exact hmem
  simp only [lcPeelDet]
  rw [Wall.oldToNewTable_getD_eq _ _ z hmem', B.kept_eq]
  unfold l107PeelOtn
  rw [dite_eq_left rfl, eq_comm]
  dsimp only
  exact l107IdxFin_val_of_mem _ hmem

/-- The center flag of the cut of the program is `l107PeelCenterF 0`. -/
theorem lcPeelDet_top_center (hm : 0 ≤ 3 * n) :
    (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.2.1.getD B.fOpen.1 0 =
      (B.l107PeelCenterF 0 hm).1 := by
  have hmem : B.fOpen ∈ B.l107Peel0Kept :=
    ((keptFlagsBySide_spec (B.Γ (top n)) B.fOpen B.l107Peel0Side
      (l107ChildSideMask_getD B.M (B.Γ (top n)) B.fOpen)).2 B.fOpen).mpr
      (Or.inl (Relation.EqvGen.refl _))
  rw [B.lcPeelDet_top_otn hm _ (Or.inl (Relation.EqvGen.refl _))]
  unfold l107PeelOtn l107PeelCenterF
  rw [dite_eq_left rfl, dite_eq_left rfl]

/-- The outer flag of the cut of the program is `l107PeelOuterF 0`. -/
theorem lcPeelDet_top_outer (hm : 0 ≤ 3 * n) :
    (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.2.2 = (B.l107PeelOuterF 0 hm).1 := by
  have hC := B.Γ_cyc (top n)
  have hC'0 : 0 < (B.M.toMap.alignCycleToSide (B.Γ (top n)) B.fOpen).length := by
    rw [Map.alignCycleToSide_length]; exact hC.1
  have hal := alignCycleBySideDet_eq (C := B.Γ (top n)) (f_side := B.fOpen)
    (LetterKind.lcSideMaskDet_getD_eq_one B.M.toMap (B.Γ (top n)) B.fOpen)
  have hside := Map.alignCycleToSide_on_side B.valid.1 B.sphere hC B.fOpen _
    (List.getElem_mem hC'0)
  rw [Map.alignCycleToSide_sameFaceSide_iff] at hside
  have hmem : B.M.t2 ((B.M.toMap.alignCycleToSide (B.Γ (top n)) B.fOpen)[0]'hC'0) ∈
      B.l107Peel0Kept :=
    ((keptFlagsBySide_spec (B.Γ (top n)) B.fOpen B.l107Peel0Side
      (l107ChildSideMask_getD B.M (B.Γ (top n)) B.fOpen)).2 _).mpr
      (Or.inr (by rw [(B.valid.1.2.1 _).2.2]; exact hside))
  simp only [lcPeelDet, hal, B.kept_eq, List.getD_eq_getElem _ _ hC'0]
  unfold l107PeelOuterF
  rw [dite_eq_left rfl, eq_comm]
  dsimp only
  exact l107IdxFin_val_of_mem _ hmem

/-- The opening list of the program, read along the top trace aligned to the side of the
opening, is `topList`. -/
theorem lcPeelDet_top_Ω :
    (alignCycleBySideDet B.M.toMap (B.Γ (top n)) (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.1).map
      (fun z => B.M.labN z.1 - 1) = B.topList := by
  unfold alignCycleBySideDet topList
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  have hlab : ∀ z : Fin B.M.F, B.M.labN z.1 - 1 = (B.M.lab z).getD 0 := by
    intro z
    rw [NodeMap.labN_val]
    cases B.M.lab z <;> simp [labCode]
  simp only [Function.comp_apply]
  split_ifs
  · exact hlab c
  · rw [hlab, (B.valid.2.1 c).2]

/-- The cells that the program keeps are those of `l107PeelSurvKs 0`. -/
theorem lcPeelDet_top_kept (hm : 0 ≤ 3 * n) (faceAs : List ℕ)
    (hfA : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    ((List.range B.cells.length).filter fun k =>
      decide ((lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.1.getD (faceAs.getD k 0) 0 = 1 ∧
        (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.2.1.getD (faceAs.getD k 0) 0 <
          (lcPeelDet B.M (B.Γ (top n)) B.fOpen).1.F)) =
      (B.l107PeelSurvKs 0).map Fin.val := by
  unfold l107PeelSurvKs
  symm
  rw [← List.map_id ((List.range B.cells.length).filter _)]
  refine LetterHostCert.finRange_filter_map _ _ _ _ (fun k => ?_) (fun _ _ => rfl)
  rw [hfA k]
  have hiff : B.outM 0 (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ↔
      ((lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.1.getD (B.refs k).faceA.1 0 = 1 ∧
        (lcPeelDet B.M (B.Γ (top n)) B.fOpen).2.2.1.getD (B.refs k).faceA.1 0 <
          (lcPeelDet B.M (B.Γ (top n)) B.fOpen).1.F) := by
    rw [B.lcPeelDet_top_side]
    constructor
    · rintro ⟨_, hin⟩
      have hs : B.M.toMap.SameFaceSide (B.Γ (top n)) B.fOpen (B.refs k).faceA := hin.symm
      refine ⟨hs, ?_⟩
      rw [B.lcPeelDet_top_otn hm _ (Or.inl hs), B.lcPeelDet_top_map hm]
      exact (B.l107PeelOtn 0 hm _).2
    · rintro ⟨hs, _⟩
      exact ⟨B.outM_zero _, hs.symm⟩
  exact Bool.eq_iff_iff.mpr (by simpa using hiff)

end BandSphere

/-! ## 3. The tables of the program -/

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- At level `0` a gap radial path ends at its cut: the boundary cycle of level `0` is the set of
opening nodes, and the cut is the first opening node on the radial path (`cut_opening`). -/
theorem rayEnd_zero {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) (hm : 0 ≤ 3 * n)
    (o : Fin κ.openings) (k : Fin (nG o)) : d.rayEnd hP hm o k = d.cut o k := by
  obtain ⟨hle, hin, _⟩ := d.rayEnd_spec hP hm o k
  rcases Nat.lt_or_ge (d.rayEnd hP hm o k) (d.cut o k) with hlt | hge
  · exfalso
    have hin' : (P (gap o k)).verts.getD (d.rayEnd hP hm o k) 0 ∈ (d.sph o).ports := by
      simpa [rimS] using hin
    exact (d.cut_opening o k).2.2 _ hlt o hin'
  · wr_omega

/-- **The segment of a gap radial path at level `0`** runs from its join to its cut. -/
theorem seg_zero {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) (hm : 0 ≤ 3 * n)
    (o : Fin κ.openings) (k : Fin (nG o)) :
    d.seg hP (m := 0) hm o k = (P (gap o k)).subpath (d.join o k) (d.cut o k) := by
  unfold seg
  rw [d.rayEnd_zero hP hm o k]

/-- **The child cylinder words of the program, from its tables.** The program cuts the map `A`
of the sphere along the top trace `Γfin` toward the opening face `fo` (`pl`), keeps the cells
whose first face is on that side (`keptIdxs`, `ordCells`), and marks a kept cell interior when
its second face is on that side too (`isInt`). When the tables are the parts of the sphere of
`o`, the words that `letterChildCylDet` writes from them are those of the child of
`l107ChildOf` at level `0`, with the vortex masks `holeVMask`, `holeEMask`, the center lists
`ctrV`, `ctrE` and the gap segments `P_c`. The kind enters only through `d.rev o = false`. -/
theorem letterChildCylDet_tab_eq {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    (hmq : 0 + 3 * n = 3 * n) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    (hA : d.IsAssign 0 Z₂ side) (o : Fin κ.openings) (hrev : d.rev o = false)
    {A : NodeMap} (hAM : (d.sph o).M = A) {Γfin : List (Fin A.F)}
    (hΓ : Γfin.map Fin.val = ((d.sph o).Γ (BandSphere.top n)).map Fin.val)
    {fo : ℕ} (hfo : fo = (d.sph o).fOpen.1)
    {cells : List Cell} (hcells : cells = (d.sph o).cells)
    {faceAs faceBs : List ℕ} {chord : ℕ → ℕ → ℕ → ℕ}
    (hfA : ∀ k : Fin (d.sph o).cells.length, faceAs.getD k.1 0 = ((d.sph o).refs k).faceA.1)
    (hfB : ∀ k : Fin (d.sph o).cells.length, faceBs.getD k.1 0 = ((d.sph o).refs k).faceB.1)
    (hch : ∀ k : Fin (d.sph o).cells.length, ∀ a ∈ (d.sph o).cells[k].ports,
      ∀ b ∈ (d.sph o).cells[k].ports, a ≠ b → chord k.1 a b = (((d.sph o).refs k).chord a b).1)
    {Ds : List Cycle}
    (hDs : ∀ i : Fin (3 * n), Ds.getD i.1 ⟨[], []⟩ = (d.sph o).D ⟨i.1, by wr_omega⟩)
    {coreE : List (List ℕ)}
    (hcoreE : ∀ i : Fin (3 * n), ∀ e < S.graph.m, (coreE.getD i.1 []).getD e 0 = 1 ↔
      ∃ k : Fin (d.sph o).cells.length, onChosenSide (d.sph o).M.toMap
        ((d.sph o).Γ ⟨i.1, by wr_omega⟩) (d.sph o).fOpen ((d.sph o).refs k).faceA ∧
        e ∈ (d.sph o).cells[k].edges)
    {holeVMask holeEMask : List ℕ}
    (hhV : ∀ v < S.graph.n, holeVMask.getD v 0 ≠ 0 ↔ v ∈ d.holeV 0 Z₂ side o)
    (hhE : ∀ e < S.graph.m, holeEMask.getD e 0 ≠ 0 ↔ e ∈ d.holeE 0 Z₂ side o)
    {opening ctrV ctrE : List ℕ} (hopen : opening = (d.sph o).ports)
    (hctrV : ctrV = setList S.graph.n (d.ctrV 0 Z₂ side o))
    (hctrE : ctrE = setList S.graph.m (d.ctrE 0 Z₂ side o))
    {P_c : List Path}
    (hP_c : P_c = List.ofFn fun k : Fin (nG o) =>
      pullPath (l107ChildVInv (ascCompactList S.graph.n holeVMask))
        (l107ChildEInv (ascCompactList S.graph.m holeEMask))
        ((P (gap o k)).subpath (d.join o k) (d.cut o k)))
    {pl : NodeMap × List ℕ × List ℕ × ℕ}
    (hpl : pl = if h : fo < A.F then lcPeelDet A Γfin ⟨fo, h⟩ else (A, [], [], 0))
    {keptIdxs : List ℕ}
    (hkept : keptIdxs = (List.range cells.length).filter fun k =>
      decide (pl.2.1.getD (faceAs.getD k 0) 0 = 1 ∧ pl.2.2.1.getD (faceAs.getD k 0) 0 < pl.1.F))
    {ordCells : List Cell}
    (hordc : ordCells = keptIdxs.map fun k =>
      let c := cells.getD k emptyCell
      Cell.mk c.ports c.verts c.edges (pl.2.2.1.getD (faceAs.getD k 0) 0))
    {isInt : Fin ordCells.length → Bool}
    (hisInt : ∀ j, isInt j = decide (pl.2.1.getD (faceBs.getD (keptIdxs.getD j.1 0) 0) 0 = 1))
    (hord_f_lt : ∀ j : Fin ordCells.length, ordCells[j].face < pl.1.F) :
    letterChildCylDet S.graph Ds coreE (ascCompactList S.graph.n holeVMask)
      (ascCompactList S.graph.m holeEMask)
      ((alignCycleBySideDet A.toMap Γfin pl.2.1).map fun z => A.labN z.1 - 1) opening ctrV ctrE
      pl.1 pl.2.2.2 (pl.2.2.1.getD fo 0) ordCells
      (keptIdxs.map fun k => pl.2.2.1.getD (faceAs.getD k 0) 0)
      (keptIdxs.map fun k => pl.2.2.1.getD (faceBs.getD k 0) 0)
      (fun j a b => pl.2.2.1.getD (chord (keptIdxs.getD j 0) a b) 0)
      isInt hord_f_lt (3 * n) P_c =
    encodeCylinder (d.l107ChildOf hmq hA o).some.ch.T_c (d.l107ChildOf hmq hA o).some.ch.hR_c
      (d.l107ChildOf hmq hA o).some.ch.arcChoice_c (d.l107ChildOf hmq hA o).some.ch.hN_c
      (d.childRay hP hmq (d.l107ChildOf hmq hA o).some.ch) := by
  subst hAM hfo hcells
  have hΓ' : Γfin = (d.sph o).Γ (BandSphere.top n) :=
    List.map_injective_iff.mpr Fin.val_injective hΓ
  subst hΓ'
  have hpl' : pl = lcPeelDet (d.sph o).M ((d.sph o).Γ (BandSphere.top n)) (d.sph o).fOpen := by
    rw [hpl, dite_eq_left (d.sph o).fOpen.2]
  subst hpl'
  have hm0 : 0 ≤ 3 * n := Nat.zero_le _
  have hkept' := (d.sph o).lcPeelDet_top_kept hm0 faceAs hfA
  rw [← hkept] at hkept'
  have hkget : ∀ j (hj : j < ((d.sph o).l107PeelSurvKs 0).length),
      keptIdxs.getD j 0 = ((d.sph o).l107PeelSurvKs 0)[j].1 := by
    intro j hj
    rw [hkept', List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  have hin : ∀ j (hj : j < ((d.sph o).l107PeelSurvKs 0).length),
      (d.sph o).M.toMap.SameFaceSide ((d.sph o).Γ (BandSphere.top n)) (d.sph o).fOpen
        ((d.sph o).refs ((d.sph o).l107PeelSurvKs 0)[j]).faceA :=
    fun j hj => (((d.sph o).l107PeelSurvKs_mem 0 _).mp (List.getElem_mem hj)).2.symm
  have hordc' : ordCells = (d.sph o).l107PeelOrdCells 0 hm0 := by
    rw [hordc, hkept', List.map_map]
    unfold BandSphere.l107PeelOrdCells
    apply List.map_congr_left
    intro k hk
    have hs := (((d.sph o).l107PeelSurvKs_mem 0 k).mp hk).2.symm
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ k.2, hfA k,
      (d.sph o).lcPeelDet_top_otn hm0 _ (Or.inl hs)]
    rfl
  refine d.letterChildCylDet_eq_of_data hP hmq o (d.l107ChildOf hmq hA o).some
    (ascCompactList_eq_l107ChildSetList hhV) (ascCompactList_eq_l107ChildSetList hhE)
    (by rw [hrev, ite_eq_right Bool.false_ne_true]; exact (d.sph o).lcPeelDet_top_Ω)
    (by rw [hopen]; unfold BandSphere.l107PeelCtrPorts; rw [ite_eq_left rfl]) hctrV hctrE
    ((d.sph o).lcPeelDet_top_map hm0) ((d.sph o).lcPeelDet_top_outer hm0)
    ((d.sph o).lcPeelDet_top_center hm0) hordc' ?_ ?_ ?_ ?_ hDs hcoreE ?_
  · -- interior cells
    intro j hj
    have hjS : j.1 < ((d.sph o).l107PeelSurvKs 0).length := by
      rwa [← (d.sph o).l107PeelOrdCells_length 0 hm0]
    rw [hisInt, hkget j hjS, hfB]
    unfold BandSphere.l107PeelIsInt
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rw [(d.sph o).lcPeelDet_top_side]
    exact ⟨fun h => ⟨(d.sph o).outM_zero _, h.symm⟩, fun h => h.2.symm⟩
  · -- first faces
    intro j hj _
    rw [List.getD_eq_getElem _ _ (by rw [hkept']; simpa using hj), List.getElem_map,
      ← List.getD_eq_getElem _ 0, hkget j hj, hfA, (d.sph o).lcPeelDet_top_otn hm0 _
        (Or.inl (hin j hj))]
  · -- second faces
    intro j hj hint
    rw [List.getD_eq_getElem _ _ (by rw [hkept']; simpa using hj), List.getElem_map,
      ← List.getD_eq_getElem _ 0, hkget j hj, hfB]
    unfold BandSphere.l107PeelIsInt at hint
    simp only [decide_eq_true_eq] at hint
    exact (d.sph o).lcPeelDet_top_otn hm0 _ (Or.inl hint.2.symm)
  · -- chords
    intro j hj _ a ha b hb hab
    rw [hkget j hj, hch _ a ha b hb hab]
    have hsf := ((d.sph o).refs ((d.sph o).l107PeelSurvKs 0)[j]).chord_sameFace_faceA a ha b hb hab
    exact (d.sph o).lcPeelDet_top_otn hm0 _
      (Or.inl (Relation.EqvGen.trans _ _ _ (hin j hj)
        (Relation.EqvGen.symm _ _ (sameFaceSide_of_sameFace _ hsf))))
  · -- the gap segments
    rw [hP_c]
    congr 1
    funext k
    rw [d.seg_zero hP hm0 o k]

end BandSphereData

end

end MinorDecomp
