module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertDiag
public import MinorDecomp.Nest.BandAlgoLetterHandleCertOut
public import MinorDecomp.Nest.BandAlgoLetterChildSets
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The tables of the handle program are the parts of its sphere (Lemma 10.7)

The child cylinder of a handle band is written from the tables of the program: the map of the
sphere, its opening face, its cells with their faces and chords, its level cycles with their
traces, and the core masks of the levels. Here we show that these tables are the parts of the
traced sphere `lhSphW pc` of the program (the sphere of the pieces with the diagonal chords of
the program, `BandAlgoLetterHandleCertDiag`).

* Section 2 (any traced sphere): changing the diagonal chords keeps the parts that the child
  reads.
* Section 4: the core masks of the program (`letterLevelsDet`) in closed form.
* Section 5: each table of the program is the matching part of `lhSphW pc`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.LetterKind

public section

/-! ## 1. The diagonal chords and the parts of a sphere -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n) (diag : Fin B.cells.length → ℕ → Fin B.M.F)

theorem withDiagChords_M : (B.withDiagChords diag).M = B.M := rfl

theorem withDiagChords_fOpen_val : (B.withDiagChords diag).fOpen.1 = B.fOpen.1 := rfl

theorem withDiagChords_cells : (B.withDiagChords diag).cells = B.cells := rfl

theorem withDiagChords_ports : (B.withDiagChords diag).ports = B.ports := rfl

theorem withDiagChords_D (i : Fin (3 * n + 2)) : (B.withDiagChords diag).D i = B.D i := rfl

theorem withDiagChords_Γ_val (i : Fin (3 * n + 2)) :
    ((B.withDiagChords diag).Γ i).map Fin.val = (B.Γ i).map Fin.val := rfl

/-- A list of the first faces of the cells of `B` lists those of `B.withDiagChords diag`. -/
theorem withDiagChords_faceAs {faceAs : List ℕ}
    (h : ∀ k : Fin B.cells.length, faceAs.getD k.1 0 = (B.refs k).faceA.1) :
    ∀ k : Fin (B.withDiagChords diag).cells.length,
      faceAs.getD k.1 0 = ((B.withDiagChords diag).refs k).faceA.1 := h

/-- A list of the second faces of the cells of `B` lists those of `B.withDiagChords diag`. -/
theorem withDiagChords_faceBs {faceBs : List ℕ}
    (h : ∀ k : Fin B.cells.length, faceBs.getD k.1 0 = (B.refs k).faceB.1) :
    ∀ k : Fin (B.withDiagChords diag).cells.length,
      faceBs.getD k.1 0 = ((B.withDiagChords diag).refs k).faceB.1 := h

/-- A table of the chords of `B` between two different terminals is one of
`B.withDiagChords diag`: only the chords from a terminal to itself change. -/
theorem withDiagChords_chord {chord : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports, a ≠ b →
      chord k.1 a b = ((B.refs k).chord a b).1) :
    ∀ k : Fin (B.withDiagChords diag).cells.length,
      ∀ a ∈ (B.withDiagChords diag).cells[k].ports, ∀ b ∈ (B.withDiagChords diag).cells[k].ports,
        a ≠ b → chord k.1 a b = (((B.withDiagChords diag).refs k).chord a b).1 := by
  intro k a ha b hb hab
  simp only [withDiagChords, CellRefinement.withDiag, hab, ↓reduceIte]
  exact h k a ha b hb hab

end BandSphere

/-! ## 2. The core masks of the handle program -/

/-- An entry of a mapped list, inside the list. -/
private theorem getD_map_of_lt {α β : Type*} (f : α → β) {l : List α} {i : ℕ}
    (hi : i < l.length) (a : α) (b : β) : (l.map f).getD i b = f (l.getD i a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

/-- An entry of a list of values over `Fin n`. -/
private theorem getD_map_finRange {n : ℕ} (f : Fin n → ℕ) (k : Fin n) :
    ((List.finRange n).map f).getD k.1 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

section Handle

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  {hrun : LetterHandleRunHit cc st run} (pc : LetterHandlePasteCert hrun)

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet letterRing8SkelDet

/-- The side mask that the handle program computes from a trace `Γraw` (`letterLevelsDet`). -/
@[expose] noncomputable def lhSideDet (sp : LetterHandleSphereDet) (Γraw : List ℕ) : List ℕ :=
  if h : sp.fOpen < sp.A_sph.F then
    lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γraw) ⟨sp.fOpen, h⟩
  else []

/-- The core edge mask of level `i` of the program. -/
theorem lhSpD_coreE_getD (i : Fin (3 * idx.n + 2)) :
    (lhSpD idx st).lv.coreE.getD i.1 [] = bandCoreEdgeMaskDet idx.S.graph.m
      (lhSideDet (lhSpD idx st) ((lhSpD idx st).lv.Γ.getD i.1 []))
      (lhSpD idx st).sphCells (lhSpD idx st).sphFaceAs := by
  have hdef : (lhSpD idx st).lv.coreE = (List.range (3 * idx.n + 2)).map fun i =>
      bandCoreEdgeMaskDet idx.S.graph.m
        (((lhSpD idx st).lv.Γ.map (lhSideDet (lhSpD idx st))).getD i [])
        (lhSpD idx st).sphCells (lhSpD idx st).sphFaceAs := by
    rw [lhSpD_lv]
    rfl
  rw [hdef, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    getD_map_of_lt _ (by rw [lhSpD_lvΓ_length]; exact i.2) [] []]

/-- The core vertex mask of the top level of the program. -/
theorem lhSpD_coreVTop_def : (lhSpD idx st).lv.coreVTop = bandCoreVertMaskDet idx.S.graph.n
    (lhSpD idx st).A_sph (lhSideDet (lhSpD idx st) ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []))
    (lcOnCycleMaskDet (lhSpD idx st).A_sph.toMap
      (lcFlagsFin (lhSpD idx st).A_sph ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [])))
    (lhSpD idx st).sphCells (lhSpD idx st).sphFaceAs := by
  have hdef : (lhSpD idx st).lv.coreVTop = bandCoreVertMaskDet idx.S.graph.n
      (lhSpD idx st).A_sph
      (((lhSpD idx st).lv.Γ.map (lhSideDet (lhSpD idx st))).getD (3 * idx.n + 1) [])
      (lcOnCycleMaskDet (lhSpD idx st).A_sph.toMap
        (lcFlagsFin (lhSpD idx st).A_sph ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [])))
      (lhSpD idx st).sphCells (lhSpD idx st).sphFaceAs := by
    rw [lhSpD_lv]
    rfl
  rw [hdef, getD_map_of_lt _ (by rw [lhSpD_lvΓ_length]; wr_omega) [] []]

/-- The core edge mask of the top level of the program is the core edge mask of level `3n + 1`. -/
theorem lhSpD_coreETop_def :
    (lhSpD idx st).lv.coreETop = (lhSpD idx st).lv.coreE.getD (3 * idx.n + 1) [] := by
  rw [lhSpD_lv]
  rfl

/-! ## 3. The tables of the program on `lhSphW pc` -/

/-- The first faces of the program are those of the cells of the sphere. -/
private theorem lhSph_faceAs :
    ∀ k : Fin (lhSph pc).cells.length,
      (lhSpD idx st).sphFaceAs.getD k.1 0 = ((lhSph pc).refs k).faceA.1 := fun k => by
  rw [lhSph_sphFaceAs pc, getD_map_finRange]

/-- The second faces of the program are those of the cells of the sphere. -/
private theorem lhSph_faceBs :
    ∀ k : Fin (lhSph pc).cells.length,
      (lhSpD idx st).sphFaceBs.getD k.1 0 = ((lhSph pc).refs k).faceB.1 := fun k => by
  rw [lhSph_sphFaceBs pc, getD_map_finRange]

theorem lhSphW_M : (lhSphW pc).M = (lhSpD idx st).A_sph :=
  ((lhSph pc).withDiagChords_M (lhDiag pc)).trans (lhSph_M pc)

theorem lhSphW_fOpen : (lhSpD idx st).fOpen = (lhSphW pc).fOpen.1 :=
  (lhSph_fOpen_val pc).trans ((lhSph pc).withDiagChords_fOpen_val (lhDiag pc)).symm

theorem lhSphW_cells : (lhSpD idx st).sphCells = (lhSphW pc).cells :=
  (lhSph_sphCells pc).trans ((lhSph pc).withDiagChords_cells (lhDiag pc)).symm

theorem lhSphW_ports : (lhSphW pc).ports = (lhSetup hrun).openPorts :=
  ((lhSph pc).withDiagChords_ports (lhDiag pc)).trans (lhSph_ports pc)

theorem lhSphW_D (i : Fin (3 * idx.n + 2)) :
    (lhSpD idx st).D.getD i.1 ⟨[], []⟩ = (lhSphW pc).D i :=
  (lhSph_D_getD pc i).trans ((lhSph pc).withDiagChords_D (lhDiag pc) i).symm

/-- The traces of the program are those of the sphere (`lhSph_lvΓ`). -/
theorem lhSphW_lvΓ (i : Fin (3 * idx.n + 2)) :
    (lhSpD idx st).lv.Γ.getD i.1 [] = ((lhSphW pc).Γ i).map Fin.val :=
  (lhSph_lvΓ pc i).trans ((lhSph pc).withDiagChords_Γ_val (lhDiag pc) i).symm

theorem lhSphW_faceAs :
    ∀ k : Fin (lhSphW pc).cells.length,
      (lhSpD idx st).sphFaceAs.getD k.1 0 = ((lhSphW pc).refs k).faceA.1 :=
  (lhSph pc).withDiagChords_faceAs (lhDiag pc) (lhSph_faceAs pc)

theorem lhSphW_faceBs :
    ∀ k : Fin (lhSphW pc).cells.length,
      (lhSpD idx st).sphFaceBs.getD k.1 0 = ((lhSphW pc).refs k).faceB.1 :=
  (lhSph pc).withDiagChords_faceBs (lhDiag pc) (lhSph_faceBs pc)

theorem lhSphW_chord :
    ∀ k : Fin (lhSphW pc).cells.length,
      ∀ a ∈ (lhSphW pc).cells[k].ports, ∀ b ∈ (lhSphW pc).cells[k].ports, a ≠ b →
        (lhSpD idx st).sphChord k.1 a b = (((lhSphW pc).refs k).chord a b).1 :=
  (lhSph pc).withDiagChords_chord (lhDiag pc) (lhSph_sphChord pc)

/-- The top trace of the program, read back as flags, is the top trace of the sphere. -/
theorem lhSphW_Γtop :
    (lcFlagsFin (lhSpD idx st).A_sph ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [])).map Fin.val =
      ((lhSphW pc).Γ (BandSphere.top idx.n)).map Fin.val :=
  (lhSphW pc).lcFlagsFin_level (lhSphW_M pc) _ (lhSphW_lvΓ pc (BandSphere.top idx.n))

/-- The labels of the top trace of the program are the top list of the sphere. -/
theorem lhSphW_topList :
    (lcFlagsFin (lhSpD idx st).A_sph ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [])).map
      (fun z => (lhSpD idx st).A_sph.labN z.1 - 1) = (lhSphW pc).topList :=
  (lhSphW pc).lcFlagsFin_topList (lhSphW_M pc) (lhSphW_lvΓ pc (BandSphere.top idx.n))

/-- **The core vertex mask of the program** is the mask of the core of the sphere. -/
theorem lhSphW_coreVTop :
    (lhSpD idx st).lv.coreVTop = setMask idx.S.graph.n (lhSphW pc).coreV := by
  rw [lhSpD_coreVTop_def, lhSphW_cells pc]
  exact (lhSphW pc).coreVTop_mask (lhSphW_M pc) (lhSphW_lvΓ pc _) (lhSphW_fOpen pc)
    (lhSphW_faceAs pc)

/-- **The core edge mask of the program** is the mask of the core edges of the sphere. -/
theorem lhSphW_coreETop :
    (lhSpD idx st).lv.coreETop = setMask idx.S.graph.m (lhSphW pc).coreE := by
  rw [lhSpD_coreETop_def, show 3 * idx.n + 1 = (BandSphere.top idx.n).1 from rfl,
    lhSpD_coreE_getD, lhSphW_cells pc]
  exact (lhSphW pc).coreETop_mask (lhSphW_M pc) (lhSphW_lvΓ pc _) (lhSphW_fOpen pc)
    (lhSphW_faceAs pc)

/-- **The core edge mask of level `i` of the program** marks the edges of the cells of the sphere
whose first face is on the side of the opening. -/
theorem lhSphW_coreE (i : Fin (3 * idx.n + 2)) :
    ∀ e < idx.S.graph.m, (((lhSpD idx st).lv.coreE.getD i.1 []).getD e 0 = 1 ↔
      ∃ k : Fin (lhSphW pc).cells.length,
        onChosenSide (lhSphW pc).M.toMap ((lhSphW pc).Γ i) (lhSphW pc).fOpen
          ((lhSphW pc).refs k).faceA ∧ e ∈ (lhSphW pc).cells[k].edges) := by
  rw [lhSpD_coreE_getD, lhSphW_cells pc]
  exact (lhSphW pc).coreE_level_mask (lhSphW_M pc) i (lhSphW_lvΓ pc i) (lhSphW_fOpen pc)
    (lhSphW_faceAs pc)

end Handle

end

end MinorDecomp
