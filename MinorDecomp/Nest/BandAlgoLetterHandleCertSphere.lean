module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertCells
public import MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
public import MinorDecomp.Nest.BandAlgoLetterSphereCert
public import MinorDecomp.Nest.BandAlgoLetterKindLemmas
public import MinorDecomp.Nest.Lemma107LetterHandleSides
public import MinorDecomp.Nest.Lemma107LetterGivenIso
import all MinorDecomp.Nest.InnerCrop
import all MinorDecomp.Nest.BandAlgoLetterSphereCert
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The traced sphere of the handle program (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) builds a traced sphere on the
child sphere of the cycle of pieces: the cells of the cycle, the level cycles, and a trace of each
level cycle. Nest gives one (`letterHandleSphere`) on the map of the cycle. The program works on its
own map, the pasted sphere `A_sph`, which the paste certificate ties to the map of the cycle by an
isomorphism `e` (`LetterHandlePasteCert`). Here we move the sphere of nest to `A_sph` along `e`, and
give it the traces of the program (`BandSphere.withDetTraces`). The result, `lhSph pc`, is a traced
sphere on the map of the program, and every record of the program reads it:

* its opening and outside faces, its cells, the two faces and the chords of each cell
  (`lhSph_fOpen_val`, `lhSph_fOut_val`, `lhSph_sphCells`, `lhSph_sphFaceAs`, `lhSph_sphFaceBs`,
  `lhSph_sphChord`), from `lhSphCells_cert`;
* its level cycles and their traces (`lhSph_D_getD`, `lhSph_lvΓ`), from
  `letterHandleSphereDet_D` and `withDetTraces_Γ`.

Moved back along the inverse of `e`, it is the sphere that `LetterHandleGiven.ofRingIso` asks
for (`lhSph_fo`, `lhSph_ft`, `lhSph_cells`, `lhSph_refs`, `lhSph_D`, `lhSph_ports`, `lhSph_top`).

Section 2 has the facts on moving a traced sphere that hold for any kind of band.
-/

namespace MinorDecomp

open MinorDecomp.Nest

public section

/-! ## 1. Moving a traced sphere to an isomorphic map -/

namespace NodeMapIso

/-- The inverse of an isomorphism undoes it. -/
theorem symm_e_apply {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (x : Fin M₁.F) :
    φ.symm.e (φ.e x) = x :=
  φ.toMapIso.equiv.symm_apply_apply x

/-- Moving a flag along an equality `M₁ = A` and then along `φ` gives the image under `φ` of the
same flag of `A`. -/
theorem ofEq_trans_e_of_heq {M₁ A A' : NodeMap} (hM : M₁ = A) (φ : NodeMapIso A A')
    {x : Fin M₁.F} {y : Fin A.F} (h : HEq x y) : ((ofEq hM).trans φ).e x = φ.e y := by
  subst hM
  cases h
  rfl

/-- Two refinements of a cell with the same faces and chords are equal. -/
private theorem cellRefinement_ext {M : NodeMap} {c : Cell} {r₁ r₂ : CellRefinement M c}
    (hA : r₁.faceA = r₂.faceA) (hB : r₁.faceB = r₂.faceB)
    (hch : ∀ a b, r₁.chord a b = r₂.chord a b) : r₁ = r₂ := by
  cases r₁
  cases r₂
  simp only at hA hB
  subst hA hB
  obtain rfl : _ = _ := funext₂ hch
  rfl

/-- A refinement moved along an equality `M₁ = A` and along `φ`, then back along the inverse of
`φ`, is the refinement we started with. -/
theorem symm_cellRefinement_ofEq_trans {M₁ A A' : NodeMap} (hM : M₁ = A) (φ : NodeMapIso A A')
    {c : Cell} (r : CellRefinement M₁ c) :
    HEq (φ.symm.cellRefinement (((ofEq hM).trans φ).cellRefinement r)) r := by
  subst hM
  exact heq_of_eq (cellRefinement_ext (φ.symm_e_apply _) (φ.symm_e_apply _)
    fun _ _ => φ.symm_e_apply _)

end NodeMapIso

/-- A map over `Fin b` read over `Fin a`, for `a = b`. -/
private theorem finRange_map_cast {a b : ℕ} (h : a = b) {α : Type*} (f : Fin b → α) :
    (List.finRange b).map f = (List.finRange a).map fun k => f (Fin.cast h k) := by
  subst h
  rfl

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n) {A A' : NodeMap} (hM : B.M = A)
  (φ : NodeMapIso A A') {cs : List Cell} {rs : ∀ k : Fin cs.length, CellRefinement A cs[k]}
  (hcs : B.cells = cs) (hrs : HEq B.refs rs)

include hrs in
/-- Let `B` be a traced sphere on a map equal to `A`, with cells `cs` and refinements `rs`. Moved
to `A'` along `φ`, its refinements are those of `rs` moved by `φ`. -/
theorem transportIso_ofEq_trans_refs (k : Fin B.cells.length) :
    ((B.transportIso ((NodeMapIso.ofEq hM).trans φ)).refs k).faceA =
        φ.e (rs (Fin.cast (congrArg List.length hcs) k)).faceA ∧
      ((B.transportIso ((NodeMapIso.ofEq hM).trans φ)).refs k).faceB =
        φ.e (rs (Fin.cast (congrArg List.length hcs) k)).faceB ∧
      ∀ a b, ((B.transportIso ((NodeMapIso.ofEq hM).trans φ)).refs k).chord a b =
        φ.e ((rs (Fin.cast (congrArg List.length hcs) k)).chord a b) := by
  subst hM hcs
  cases hrs
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

include hcs hrs in
/-- Moved to `A'` along `φ` and back along the inverse of `φ`, the refinements of `B` are `rs`. -/
theorem transportIso_ofEq_trans_refs_back :
    HEq (fun k : Fin (B.transportIso ((NodeMapIso.ofEq hM).trans φ)).cells.length =>
      φ.symm.cellRefinement ((B.transportIso ((NodeMapIso.ofEq hM).trans φ)).refs k)) rs := by
  subst hM hcs
  cases hrs
  exact heq_of_eq (funext fun k =>
    eq_of_heq (NodeMapIso.symm_cellRefinement_ofEq_trans rfl φ (B.refs k)))

end BandSphere

/-! ## 2. The traced sphere of the handle program -/

section Handle

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  {hrun : LetterHandleRunHit cc st run} (pc : LetterHandlePasteCert hrun)

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet letterRing8SkelDet

/-- The traced sphere that nest builds on the cycle of `pc` (`letterHandleSphere`). -/
@[expose] noncomputable def lhSphNest : BandSphere idx.S.graph idx.n :=
  (letterHandleSphere idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) (lhSetup hrun) pc.ch pc.X).choose

/-- The facts of `letterHandleSphere` on `lhSphNest pc`. -/
theorem lhSphNest_spec :
    (lhSphNest pc).M = pc.X.toChordRing.toRing.fin.A ∧
      HEq (lhSphNest pc).fOpen pc.X.toChordRing.toRing.fo ∧
      HEq (lhSphNest pc).fOut pc.X.toChordRing.toRing.ft ∧
      (lhSphNest pc).cells = pc.X.toChordRing.cells ∧
      HEq (lhSphNest pc).refs pc.X.toChordRing.cellRefs ∧
      (∀ i : Fin (3 * idx.n + 2), (lhSphNest pc).D i = (lhSetup hrun).cyc.D ⟨i.1, by wr_omega⟩) ∧
      (lhSphNest pc).ports = (lhSetup hrun).openPorts ∧
      ∀ w : Fin idx.n → ℕ,
        (∀ k, w k ∈ ((lhRadG idx k).subpath 0 ((lhSetup hrun).cyc.fg k)).verts ∧
          w k ∈ ((lhSetup hrun).cyc.D ⟨3 * idx.n + 1, by wr_omega⟩).verts ∧
          (lhSphNest pc).M.IsNode (w k)) →
        (List.ofFn w).Sublist (lhSphNest pc).topList :=
  (letterHandleSphere idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx) (lhSetup hrun) pc.ch pc.X).choose_spec

/-- The sphere of nest moved to the map of the program, along `e` of `pc`. -/
@[expose] noncomputable def lhSphMoved : BandSphere idx.S.graph idx.n :=
  (lhSphNest pc).transportIso ((NodeMapIso.ofEq (lhSphNest_spec pc).1).trans pc.e)

theorem lhSphMoved_cells : (lhSphMoved pc).cells = pc.X.toChordRing.cells :=
  (lhSphNest_spec pc).2.2.2.1

/-- The refinements of the moved sphere are those of the cycle moved by `e`. -/
theorem lhSphMoved_refs (k : Fin (lhSphNest pc).cells.length) :
    (((lhSphNest pc).transportIso ((NodeMapIso.ofEq (lhSphNest_spec pc).1).trans pc.e)).refs
        k).faceA =
        pc.e.e (pc.X.toChordRing.cellRefs (Fin.cast
          (congrArg List.length (lhSphNest_spec pc).2.2.2.1) k)).faceA ∧
      (((lhSphNest pc).transportIso ((NodeMapIso.ofEq (lhSphNest_spec pc).1).trans pc.e)).refs
        k).faceB =
        pc.e.e (pc.X.toChordRing.cellRefs (Fin.cast
          (congrArg List.length (lhSphNest_spec pc).2.2.2.1) k)).faceB ∧
      ∀ a b, (((lhSphNest pc).transportIso
          ((NodeMapIso.ofEq (lhSphNest_spec pc).1).trans pc.e)).refs k).chord a b =
        pc.e.e ((pc.X.toChordRing.cellRefs (Fin.cast
          (congrArg List.length (lhSphNest_spec pc).2.2.2.1) k)).chord a b) :=
  BandSphere.transportIso_ofEq_trans_refs (lhSphNest pc) (lhSphNest_spec pc).1 pc.e
    (lhSphNest_spec pc).2.2.2.1 (lhSphNest_spec pc).2.2.2.2.1 k

/-- The cells of the program are those of the moved sphere (`lhSphCells_cert`). -/
theorem lhSphMoved_sphCells : (lhSpD idx st).sphCells = (lhSphMoved pc).cells :=
  (lhSphCells_cert pc).1.trans (lhSphMoved_cells pc).symm

/-- The program reads the nodes of the moved sphere. -/
theorem lhSphMoved_isNode : ∀ v < idx.S.graph.n,
    lcIsNodeFn (lhSpD idx st).A_sph idx.S.graph.n v = true ↔ (lhSphMoved pc).M.IsNode v :=
  fun _ hv => LetterKind.lcIsNodeFn_spec _ _ hv

/-- The program reads the cell of each edge of the moved sphere. -/
theorem lhSphMoved_edgeCell : ∀ (k : Fin (lhSphMoved pc).cells.length),
    ∀ e ∈ (lhSphMoved pc).cells[k].edges,
      lcEdgeCellFn (lhSpD idx st).sphCells idx.S.graph.m e = k.1 := by
  intro k e he
  rw [lhSphMoved_sphCells pc]
  obtain ⟨hlt, -⟩ := (lhSphMoved pc).cell_edges _ (List.getElem_mem k.2) e he
  refine LetterKind.lcEdgeCellFn_eq _ _ hlt he fun k' hk' => ?_
  by_contra hne
  exact (lhSphMoved pc).cell_edisj k' k hne e hk' he

/-- The program reads the chords of the moved sphere (`lhSphCells_cert`, `lhSphMoved_refs`). -/
theorem lhSphMoved_chord : ∀ (k : Fin (lhSphMoved pc).cells.length),
    ∀ a ∈ (lhSphMoved pc).cells[k].ports, ∀ b ∈ (lhSphMoved pc).cells[k].ports, a ≠ b →
      (lhSpD idx st).sphChord k.1 a b = (((lhSphMoved pc).refs k).chord a b).1 := by
  intro k a ha b hb hab
  have hk : (lhSphMoved pc).cells[k] = pc.X.toChordRing.cells[Fin.cast
      (congrArg List.length (lhSphMoved_cells pc)) k] :=
    List.getElem_of_eq (lhSphMoved_cells pc) _
  exact ((lhSphCells_cert pc).2.2.2 _ a (hk ▸ ha) b (hk ▸ hb) hab).trans
    (congrArg Fin.val ((lhSphMoved_refs pc k).2.2 a b)).symm

/-- **The traced sphere of the handle program**: the sphere of nest moved to the map of the
program, with the traces of the program. -/
@[expose] noncomputable def lhSph : BandSphere idx.S.graph idx.n :=
  (lhSphMoved pc).withDetTraces (lcIsNodeFn (lhSpD idx st).A_sph idx.S.graph.n)
    (lcEdgeCellFn (lhSpD idx st).sphCells idx.S.graph.m) (lhSpD idx st).sphChord
    (lhSphMoved_isNode pc) (lhSphMoved_edgeCell pc) (lhSphMoved_chord pc)

/-! ### The facts that `LetterHandleGiven.ofRingIso` asks for -/

theorem lhSph_M : (lhSph pc).M = (lhSpD idx st).A_sph := rfl

theorem lhSph_fo : pc.e.symm.e (lhSph pc).fOpen = pc.X.toChordRing.toRing.fo :=
  (congrArg pc.e.symm.e (NodeMapIso.ofEq_trans_e_of_heq _ pc.e (lhSphNest_spec pc).2.1)).trans
    (pc.e.symm_e_apply _)

theorem lhSph_ft : pc.e.symm.e (lhSph pc).fOut = pc.X.toChordRing.toRing.ft :=
  (congrArg pc.e.symm.e (NodeMapIso.ofEq_trans_e_of_heq _ pc.e (lhSphNest_spec pc).2.2.1)).trans
    (pc.e.symm_e_apply _)

theorem lhSph_cells : (lhSph pc).cells = pc.X.toChordRing.cells :=
  (lhSphNest_spec pc).2.2.2.1

theorem lhSph_refs :
    HEq (fun k : Fin (lhSph pc).cells.length => pc.e.symm.cellRefinement ((lhSph pc).refs k))
      pc.X.toChordRing.cellRefs :=
  BandSphere.transportIso_ofEq_trans_refs_back (lhSphNest pc) (lhSphNest_spec pc).1 pc.e
    (lhSphNest_spec pc).2.2.2.1 (lhSphNest_spec pc).2.2.2.2.1

theorem lhSph_D (i : Fin (3 * idx.n + 2)) :
    (lhSph pc).D i = (lhSetup hrun).cyc.D ⟨i.1, by wr_omega⟩ :=
  (lhSphNest_spec pc).2.2.2.2.2.1 i

theorem lhSph_ports : (lhSph pc).ports = (lhSetup hrun).openPorts :=
  (lhSphNest_spec pc).2.2.2.2.2.2.1

/-- The contacts of the gap radial paths with the top level cycle lie on the top trace of the
program in gap order: they lie on the top level cycle in this order
(`LetterHandleSetup.gap_sublist`), and the trace of the program holds every such list
(`withDetTraces_topList`). -/
theorem lhSph_top (w : Fin idx.n → ℕ)
    (hw : ∀ k, w k ∈ ((idx.P (idx.gap k)).subpath 0 ((lhSetup hrun).cyc.fg k)).verts ∧
      w k ∈ ((lhSetup hrun).cyc.D ⟨3 * idx.n + 1, by wr_omega⟩).verts ∧ (lhSph pc).M.IsNode (w k)) :
    (List.ofFn w).Sublist (lhSph pc).topList := by
  refine BandSphere.withDetTraces_topList _ _ _ _ _ _ _ ?_ ?_
  · rw [show (lhSphMoved pc).D (BandSphere.top idx.n) = _ from lhSph_D pc (BandSphere.top idx.n)]
    exact (lhSetup hrun).gap_sublist ⟨3 * idx.n + 1, by wr_omega⟩ w fun k => ⟨(hw k).1, (hw k).2.1⟩
  · intro v hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact (hw k).2.2

/-! ### The records of the program read the sphere -/

theorem lhSph_fOpen_val : (lhSpD idx st).fOpen = (lhSph pc).fOpen.1 := by
  rw [← pc.hfo]
  exact congrArg Fin.val (NodeMapIso.ofEq_trans_e_of_heq _ pc.e (lhSphNest_spec pc).2.1).symm

theorem lhSph_fOut_val : (lhSpD idx st).fOut = (lhSph pc).fOut.1 := by
  rw [← pc.hft]
  exact congrArg Fin.val (NodeMapIso.ofEq_trans_e_of_heq _ pc.e (lhSphNest_spec pc).2.2.1).symm

theorem lhSph_sphCells : (lhSpD idx st).sphCells = (lhSph pc).cells :=
  lhSphMoved_sphCells pc

theorem lhSph_sphFaceAs : (lhSpD idx st).sphFaceAs =
    (List.finRange (lhSph pc).cells.length).map fun k => ((lhSph pc).refs k).faceA.1 := by
  rw [(lhSphCells_cert pc).2.1,
    finRange_map_cast (congrArg List.length (lhSphMoved_cells pc))]
  exact List.map_congr_left fun k _ => congrArg Fin.val (lhSphMoved_refs pc k).1.symm

theorem lhSph_sphFaceBs : (lhSpD idx st).sphFaceBs =
    (List.finRange (lhSph pc).cells.length).map fun k => ((lhSph pc).refs k).faceB.1 := by
  rw [(lhSphCells_cert pc).2.2.1,
    finRange_map_cast (congrArg List.length (lhSphMoved_cells pc))]
  exact List.map_congr_left fun k _ => congrArg Fin.val (lhSphMoved_refs pc k).2.1.symm

theorem lhSph_sphChord : ∀ (k : Fin (lhSph pc).cells.length),
    ∀ a ∈ (lhSph pc).cells[k].ports, ∀ b ∈ (lhSph pc).cells[k].ports, a ≠ b →
      (lhSpD idx st).sphChord k.1 a b = (((lhSph pc).refs k).chord a b).1 :=
  lhSphMoved_chord pc

theorem lhSpD_D_length : (lhSpD idx st).D.length = 3 * idx.n + 2 := by
  simp only [lhSpD, letterHandleSphereDet, List.length_map, List.length_range]

/-- The level cycles of the program are those of the sphere (`letterHandleSphereDet_D`). -/
theorem lhSph_D_getD (i : Fin (3 * idx.n + 2)) :
    (lhSpD idx st).D.getD i.1 ⟨[], []⟩ = (lhSph pc).D i :=
  (letterHandleSphereDet_D hrun (lhSetup hrun).cyc (lhRfA idx) (lhRfR idx st) i).trans
    (lhSph_D pc i).symm

theorem lhSpD_lv : (lhSpD idx st).lv = letterLevelsDet idx.S.graph idx.n (lhSpD idx st).A_sph
    (lhSpD idx st).fOpen (lhSpD idx st).sphCells (lhSpD idx st).sphFaceAs (lhSpD idx st).sphChord
    (lhSpD idx st).D := by
  simp only [lhSpD, letterHandleSphereDet]

theorem lhSpD_lvΓ_length : (lhSpD idx st).lv.Γ.length = 3 * idx.n + 2 := by
  rw [lhSpD_lv]
  simp only [letterLevelsDet, List.length_map, lhSpD_D_length]

/-- **The traces of the program are those of the sphere** (`withDetTraces_Γ`). -/
theorem lhSph_lvΓ (i : Fin (3 * idx.n + 2)) :
    (lhSpD idx st).lv.Γ.getD i.1 [] = ((lhSph pc).Γ i).map Fin.val := by
  have hi : i.1 < (lhSpD idx st).D.length := by rw [lhSpD_D_length]; exact i.2
  refine Eq.trans ?_ (BandSphere.withDetTraces_Γ (lhSphMoved pc) _ _ _ (lhSphMoved_isNode pc)
    (lhSphMoved_edgeCell pc) (lhSphMoved_chord pc) i).symm
  rw [lhSpD_lv]
  simp only [letterLevelsDet]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    ← List.getD_eq_getElem _ ⟨[], []⟩ hi]
  exact congrArg (fun D => traceCycleDet D _ _ _) (lhSph_D_getD pc i)

/-- The top trace of the program, as the host reads it. -/
theorem lhSph_lvΓ_top : (lhSpD idx st).lv.Γ.getD ((lhSpD idx st).lv.Γ.length - 1) [] =
    ((lhSph pc).Γ (BandSphere.top idx.n)).map Fin.val := by
  rw [lhSpD_lvΓ_length, show 3 * idx.n + 2 - 1 = (BandSphere.top idx.n).1 from rfl]
  exact lhSph_lvΓ pc _

end Handle

end

end MinorDecomp
