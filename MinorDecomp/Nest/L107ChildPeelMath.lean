module

public import MinorDecomp.Nest.L107ChildIsoMath
public import MinorDecomp.Nest.Lemma107BandChild
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic 1-Cut / 2-Cut Sphere Peeling (`L107ChildPeelMath`)

Computes the cut host sphere map `l107ChildPeelMap B m hm` for a `BandSphere B` at level `m ≤ 3 * n`
using `concretePeelMap` (1 peel along `Γ (top n)` when `m = 0`; 2 peels along `Γ (m - 1)` then
lifted `Γ (top n)` when `m > 0`), and proves all host-rendition, interior-refinement, and
cycle-trace properties by transporting `buildSphereChildHost` across `l107ChildPeelIsoSplit`.
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. Canonical side mask and congruence of `keptFlagsBySide` -/

@[expose] public section

/-- Canonical side mask on `M` for cycle `C` and side representative `f_side`: `1` on
`M.SameFaceSide C f_side z`, `0` otherwise. -/
noncomputable def l107ChildSideMask (M : NodeMap) (C : List (Fin M.F)) (f_side : Fin M.F) : List ℕ :=
  List.ofFn fun z : Fin M.F => if M.toMap.SameFaceSide C f_side z then 1 else 0

end

public section

theorem l107ChildSideMask_getD (M : NodeMap) (C : List (Fin M.F)) (f_side z : Fin M.F) :
    (l107ChildSideMask M C f_side).getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z := by
  unfold l107ChildSideMask
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  split_ifs with h <;> simp [h]

theorem keptFlagsBySide_congr (M : Map) {s₁ s₂ : List ℕ}
    (h : ∀ z : Fin M.F, s₁.getD z.1 0 = 1 ↔ s₂.getD z.1 0 = 1) :
    keptFlagsBySide M s₁ = keptFlagsBySide M s₂ := by
  unfold keptFlagsBySide
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq]
  rw [h z, h (M.t2 z)]

theorem keptFlagsBySide_length_le (M : Map) (side : List ℕ) :
    (keptFlagsBySide M side).length ≤ M.F := by
  unfold keptFlagsBySide
  calc ((List.finRange M.F).filter _).length
      ≤ (List.finRange M.F).length := List.length_filter_le _ _
    _ = M.F := List.length_finRange

/-! ## 2. Deterministic 1-cut (`m = 0`) and 2-cut (`m > 0`) definitions -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

@[expose] public section

/-- Step-1 peel data for `m > 0`: peel `B.M` along `B.Γ ⟨m - 1, _⟩` toward `B.fOut`. -/
noncomputable def l107Peel1Side (m : ℕ) (hm : m - 1 < 3 * n + 2) : List ℕ :=
  l107ChildSideMask B.M (B.Γ ⟨m - 1, hm⟩) B.fOut

noncomputable def l107Peel1Kept (m : ℕ) (hm : m - 1 < 3 * n + 2) : List (Fin B.M.F) :=
  keptFlagsBySide B.M.toMap (B.l107Peel1Side m hm)

noncomputable def l107Peel1Align (m : ℕ) (hm : m - 1 < 3 * n + 2) : List (Fin B.M.F) :=
  B.M.toMap.alignCycleToSide (B.Γ ⟨m - 1, hm⟩) B.fOut

noncomputable def l107Peel1Map (m : ℕ) (hm : m - 1 < 3 * n + 2) : NodeMap :=
  concretePeelMap B.M (B.l107Peel1Align m hm) (B.l107Peel1Kept m hm)

/-- Helper to safely index into `kept` as a `Fin kept.length` (defaulting to `0` if absent,
used only when membership is proved). -/
def l107IdxFin {α : Type*} [BEq α] (l : List α) (x : α) (hl : 0 < l.length) : Fin l.length :=
  if h : l.idxOf x < l.length then ⟨l.idxOf x, h⟩ else ⟨0, hl⟩

/-- Step-0 (single peel) kept list for `m = 0`: peel `B.M` along `B.Γ (top n)` toward `B.fOpen`. -/
noncomputable def l107Peel0Side : List ℕ :=
  l107ChildSideMask B.M (B.Γ (top n)) B.fOpen

noncomputable def l107Peel0Kept : List (Fin B.M.F) :=
  keptFlagsBySide B.M.toMap B.l107Peel0Side

noncomputable def l107Peel0Align : List (Fin B.M.F) :=
  B.M.toMap.alignCycleToSide (B.Γ (top n)) B.fOpen

noncomputable def l107Peel0Map : NodeMap :=
  concretePeelMap B.M B.l107Peel0Align B.l107Peel0Kept

end

lemma l107Peel0Kept_pos : 0 < B.l107Peel0Kept.length := by
  have hmem : B.fOpen ∈ B.l107Peel0Kept :=
    ((keptFlagsBySide_spec (B.Γ (top n)) B.fOpen B.l107Peel0Side
      (l107ChildSideMask_getD B.M (B.Γ (top n)) B.fOpen)).2 B.fOpen).mpr
      (Or.inl (Relation.EqvGen.refl _))
  exact List.length_pos_of_mem hmem

lemma l107Peel1Kept_pos (m : ℕ) (hm : m - 1 < 3 * n + 2) : 0 < (B.l107Peel1Kept m hm).length := by
  have hmem : B.fOut ∈ B.l107Peel1Kept m hm :=
    ((keptFlagsBySide_spec (B.Γ ⟨m - 1, hm⟩) B.fOut (B.l107Peel1Side m hm)
      (l107ChildSideMask_getD B.M (B.Γ ⟨m - 1, hm⟩) B.fOut)).2 B.fOut).mpr
      (Or.inl (Relation.EqvGen.refl _))
  exact List.length_pos_of_mem hmem

@[expose] public section

/-- Boundary face flag `f_m` on `l107Peel1Map` (the cut face of `Γ_{m-1}`). -/
noncomputable def l107Peel1Bdry (m : ℕ) (hm : m - 1 < 3 * n + 2) : Fin (B.l107Peel1Map m hm).F :=
  let C' := B.l107Peel1Align m hm
  have hpos : 0 < C'.length := by
    dsimp only [C', l107Peel1Align]; rw [Map.alignCycleToSide_length]; exact (B.Γ_cyc ⟨m - 1, hm⟩).1
  l107IdxFin (B.l107Peel1Kept m hm) (B.M.t2 (C'[0]'hpos)) (B.l107Peel1Kept_pos m hm)

/-- Lifted top cycle `Γ_top` on `l107Peel1Map`. -/
noncomputable def l107Peel1Top (m : ℕ) (hm : m - 1 < 3 * n + 2) : List (Fin (B.l107Peel1Map m hm).F) :=
  (B.Γ (top n)).map fun c => l107IdxFin (B.l107Peel1Kept m hm) c (B.l107Peel1Kept_pos m hm)

/-- Step-2 peel data for `m > 0`: peel `l107Peel1Map` along `l107Peel1Top` toward `l107Peel1Bdry`.
-/
noncomputable def l107Peel2Side (m : ℕ) (hm : m - 1 < 3 * n + 2) : List ℕ :=
  l107ChildSideMask (B.l107Peel1Map m hm) (B.l107Peel1Top m hm) (B.l107Peel1Bdry m hm)

noncomputable def l107Peel2Kept (m : ℕ) (hm : m - 1 < 3 * n + 2) :
    List (Fin (B.l107Peel1Map m hm).F) :=
  keptFlagsBySide (B.l107Peel1Map m hm).toMap (B.l107Peel2Side m hm)

noncomputable def l107Peel2Align (m : ℕ) (hm : m - 1 < 3 * n + 2) :
    List (Fin (B.l107Peel1Map m hm).F) :=
  (B.l107Peel1Map m hm).toMap.alignCycleToSide (B.l107Peel1Top m hm) (B.l107Peel1Bdry m hm)

noncomputable def l107Peel2Map (m : ℕ) (hm : m - 1 < 3 * n + 2) : NodeMap :=
  concretePeelMap (B.l107Peel1Map m hm) (B.l107Peel2Align m hm) (B.l107Peel2Kept m hm)

end

lemma l107Peel2Kept_pos (m : ℕ) (hm : m - 1 < 3 * n + 2) : 0 < (B.l107Peel2Kept m hm).length := by
  have hmem : B.l107Peel1Bdry m hm ∈ B.l107Peel2Kept m hm :=
    ((keptFlagsBySide_spec (B.l107Peel1Top m hm) (B.l107Peel1Bdry m hm) (B.l107Peel2Side m hm)
      (l107ChildSideMask_getD _ _ _)).2 _).mpr (Or.inl (Relation.EqvGen.refl _))
  exact List.length_pos_of_mem hmem

@[expose] public section

/-- Final cut host sphere map `M_c` for level `m ≤ 3 * n`. -/
noncomputable def l107PeelMap (m : ℕ) (hm : m ≤ 3 * n) : NodeMap :=
  if _ : m = 0 then B.l107Peel0Map else B.l107Peel2Map m (by wr_omega)

/-- Old-to-new flag map `Fin B.M.F → Fin (B.l107PeelMap m hm).F` (exact for all kept flags). -/
noncomputable def l107PeelOtn (m : ℕ) (hm : m ≤ 3 * n) (z : Fin B.M.F) : Fin (B.l107PeelMap m hm).F :=
  if h0 : m = 0 then
    (show B.l107Peel0Map.F = (B.l107PeelMap m hm).F by simp [l107PeelMap, h0]) ▸
      l107IdxFin B.l107Peel0Kept z B.l107Peel0Kept_pos
  else
    have hm1 : m - 1 < 3 * n + 2 := by wr_omega
    (show (B.l107Peel2Map m hm1).F = (B.l107PeelMap m hm).F by simp [l107PeelMap, h0]) ▸
      l107IdxFin (B.l107Peel2Kept m hm1)
        (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1))
        (B.l107Peel2Kept_pos m hm1)

/-- Outer boundary face flag of `l107PeelMap` (the cut face of `Γ (top n)`). -/
noncomputable def l107PeelOuterF (m : ℕ) (hm : m ≤ 3 * n) : Fin (B.l107PeelMap m hm).F :=
  if h0 : m = 0 then
    let C' := B.l107Peel0Align
    have hpos : 0 < C'.length := by
      dsimp only [C', l107Peel0Align]; rw [Map.alignCycleToSide_length]; exact (B.Γ_cyc (top n)).1
    (show B.l107Peel0Map.F = (B.l107PeelMap m hm).F by simp [l107PeelMap, h0]) ▸
      l107IdxFin B.l107Peel0Kept (B.M.t2 (C'[0]'hpos)) B.l107Peel0Kept_pos
  else
    have hm1 : m - 1 < 3 * n + 2 := by wr_omega
    let C' := B.l107Peel2Align m hm1
    have hpos : 0 < C'.length := by
      have h1 : C'.length = (B.l107Peel1Top m hm1).length := Map.alignCycleToSide_length ..
      have h2 : (B.l107Peel1Top m hm1).length = (B.Γ (top n)).length := List.length_map _
      rw [h1, h2]; exact (B.Γ_cyc (top n)).1
    (show (B.l107Peel2Map m hm1).F = (B.l107PeelMap m hm).F by simp [l107PeelMap, h0]) ▸
      l107IdxFin (B.l107Peel2Kept m hm1)
        ((B.l107Peel1Map m hm1).t2 (C'[0]'hpos)) (B.l107Peel2Kept_pos m hm1)

/-- Center face flag of `l107PeelMap` (`fOpen` for `m = 0`, `f_m` for `m > 0`). -/
noncomputable def l107PeelCenterF (m : ℕ) (hm : m ≤ 3 * n) : Fin (B.l107PeelMap m hm).F :=
  if h0 : m = 0 then
    (show B.l107Peel0Map.F = (B.l107PeelMap m hm).F by simp [l107PeelMap, h0]) ▸
      l107IdxFin B.l107Peel0Kept B.fOpen B.l107Peel0Kept_pos
  else
    have hm1 : m - 1 < 3 * n + 2 := by wr_omega
    (show (B.l107Peel2Map m hm1).F = (B.l107PeelMap m hm).F by simp [l107PeelMap, h0]) ▸
      l107IdxFin (B.l107Peel2Kept m hm1) (B.l107Peel1Bdry m hm1) (B.l107Peel2Kept_pos m hm1)

/-- Terminals of the center cell: `B.ports` for `m = 0`, labels along `B.Γ ⟨m - 1, _⟩` for `m > 0`.
-/
noncomputable def l107PeelCtrPorts (m : ℕ) (hm : m ≤ 3 * n) : List ℕ :=
  if m = 0 then B.ports
  else (B.Γ ⟨m - 1, by wr_omega⟩).map fun c => (B.M.lab c).getD 0

/-- Ascending list of indices of cells in `B.cells` that survive both cuts. -/
noncomputable def l107PeelSurvKs (m : ℕ) : List (Fin B.cells.length) :=
  (List.finRange B.cells.length).filter fun k =>
    decide (B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA)

/-- Surviving non-vortex cells in ascending `B.cells` order, with faces mapped to `l107PeelMap`. -/
noncomputable def l107PeelOrdCells (m : ℕ) (hm : m ≤ 3 * n) : List Cell :=
  (B.l107PeelSurvKs m).map fun k =>
    ⟨B.cells[k].ports, B.cells[k].verts, B.cells[k].edges, (B.l107PeelOtn m hm (B.refs k).faceA).1⟩

/-- Whether surviving cell `j` is an interior cell (both `faceA` and `faceB` kept). -/
noncomputable def l107PeelIsInt (m : ℕ) (hm : m ≤ 3 * n) (j : Fin (B.l107PeelOrdCells m hm).length) :
    Bool :=
  let k := (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
  decide (B.outM m (B.refs k).faceB ∧ B.inTop (B.refs k).faceB)

/-- Lifted cycle trace `Γ_{m + i}` on `l107PeelMap`. -/
noncomputable def l107PeelRingTrace (m q : ℕ) (hmq : m + q ≤ 3 * n) (i : Fin q) :
    List (Fin (B.l107PeelMap m (by wr_omega)).F) :=
  (B.Γ ⟨m + i.1, by wr_omega⟩).map (B.l107PeelOtn m (by wr_omega))

end

/-! ## 3. Basic helper lemmas for `l107IdxFin` and `l107PeelMap` -/

lemma l107IdxFin_val_of_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hl : 0 < l.length) (hx : x ∈ l) :
    (l107IdxFin l x hl).1 = l.idxOf x := by
  unfold l107IdxFin
  rw [dite_eq_left (List.idxOf_lt_length_of_mem hx)]

lemma l107PeelMap_F_le (m : ℕ) (hm : m ≤ 3 * n) : (B.l107PeelMap m hm).F ≤ B.M.F := by
  unfold l107PeelMap
  split_ifs with h0
  · exact keptFlagsBySide_length_le B.M.toMap B.l107Peel0Side
  · exact le_trans (keptFlagsBySide_length_le _ _) (keptFlagsBySide_length_le _ _)

lemma l107PeelSurvKs_mem (m : ℕ) (k : Fin B.cells.length) :
    k ∈ B.l107PeelSurvKs m ↔ B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA := by
  simp [l107PeelSurvKs]

lemma l107PeelSurvKs_nodup (m : ℕ) : (B.l107PeelSurvKs m).Nodup :=
  (List.nodup_finRange B.cells.length).filter _

lemma l107PeelOrdCells_length (m : ℕ) (hm : m ≤ 3 * n) :
    (B.l107PeelOrdCells m hm).length = (B.l107PeelSurvKs m).length :=
  List.length_map _

/-! ## 4. Bundled output of deterministic sphere peeling (`L107PeelHost`) -/

/-- All semantic properties of the deterministic 1-cut/2-cut host sphere map `l107PeelMap`,
matching `SphereChildHost` + lifted cycle traces, ready for deterministic `ChildTraced` and
`BandSphere.SphereChild`. -/
structure L107PeelHost (m q : ℕ) (hmq : m + q ≤ 3 * n) (V_ctr E_ctr : List ℕ) (rev : Bool) where
  H_c : Subgraph
  Ω_c : List ℕ
  intRef : ∀ j : Fin (B.l107PeelOrdCells m (by wr_omega)).length,
    B.l107PeelIsInt m (by wr_omega) j = true →
      CellRefinement (B.l107PeelMap m (by wr_omega)) (B.l107PeelOrdCells m (by wr_omega))[j]
  hH_sub : H_c.IsSubgraphOf G
  hΩ_eq : Ω_c = if rev then B.topList.reverse else B.topList
  hΩ_nd : Ω_c.Nodup
  hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts
  hR_host :
    let M_c := B.l107PeelMap m (by wr_omega)
    let c_ctr : Cell := ⟨B.l107PeelCtrPorts m (by wr_omega), V_ctr, E_ctr, (B.l107PeelCenterF m (by wr_omega)).1⟩
    (Rendition.mk M_c (B.l107PeelOuterF m (by wr_omega)).1 (c_ctr :: B.l107PeelOrdCells m (by wr_omega)) 0).IsRenditionOn
      G H_c.verts H_c.edges Ω_c
  hord_le3 : ∀ c ∈ B.l107PeelOrdCells m (by wr_omega), c.ports.length ≤ 3
  hbdry_two : ∀ j : Fin (B.l107PeelOrdCells m (by wr_omega)).length,
    B.l107PeelIsInt m (by wr_omega) j = false → (B.l107PeelOrdCells m (by wr_omega))[j].ports.length = 2
  hint_faceA_eq : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj : B.l107PeelIsInt m (by wr_omega) j = true),
    (intRef j hj).faceA =
      B.l107PeelOtn m (by wr_omega) (B.refs ((B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2))).faceA
  hint_faceB_eq : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj : B.l107PeelIsInt m (by wr_omega) j = true),
    (intRef j hj).faceB =
      B.l107PeelOtn m (by wr_omega) (B.refs ((B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2))).faceB
  hint_chord_eq : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj : B.l107PeelIsInt m (by wr_omega) j = true),
    let k := (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
    ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports, a ≠ b →
      (intRef j hj).chord a b = B.l107PeelOtn m (by wr_omega) ((B.refs k).chord a b)
  hint_ne_outer : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj : B.l107PeelIsInt m (by wr_omega) j = true),
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j hj).faceA (B.l107PeelOuterF m (by wr_omega)) ∧
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j hj).faceB (B.l107PeelOuterF m (by wr_omega))
  hint_ne_center : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj : B.l107PeelIsInt m (by wr_omega) j = true),
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j hj).faceA (B.l107PeelCenterF m (by wr_omega)) ∧
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j hj).faceB (B.l107PeelCenterF m (by wr_omega))
  hint_ne_bdry : ∀ (j₁ : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj₁ : B.l107PeelIsInt m (by wr_omega) j₁ = true)
      (j₂ : Fin (B.l107PeelOrdCells m (by wr_omega)).length),
    B.l107PeelIsInt m (by wr_omega) j₂ = false →
    ∀ (hfj₂ : (B.l107PeelOrdCells m (by wr_omega))[j₂].face < (B.l107PeelMap m (by wr_omega)).F),
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace ⟨(B.l107PeelOrdCells m (by wr_omega))[j₂].face, hfj₂⟩ (intRef j₁ hj₁).faceA ∧
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace ⟨(B.l107PeelOrdCells m (by wr_omega))[j₂].face, hfj₂⟩ (intRef j₁ hj₁).faceB
  hint_faces_disj : ∀ (j₁ j₂ : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj₁ : B.l107PeelIsInt m (by wr_omega) j₁ = true)
      (hj₂ : B.l107PeelIsInt m (by wr_omega) j₂ = true), j₁ ≠ j₂ →
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j₁ hj₁).faceA (intRef j₂ hj₂).faceA ∧
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j₁ hj₁).faceA (intRef j₂ hj₂).faceB ∧
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j₁ hj₁).faceB (intRef j₂ hj₂).faceA ∧
    ¬ (B.l107PeelMap m (by wr_omega)).SameFace (intRef j₁ hj₁).faceB (intRef j₂ hj₂).faceB
  hint_chords_disj : ∀ (j₁ j₂ : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hj₁ : B.l107PeelIsInt m (by wr_omega) j₁ = true)
      (hj₂ : B.l107PeelIsInt m (by wr_omega) j₂ = true), j₁ ≠ j₂ →
    ∀ a ∈ (B.l107PeelOrdCells m (by wr_omega))[j₁].ports, ∀ b ∈ (B.l107PeelOrdCells m (by wr_omega))[j₁].ports, a ≠ b →
    ∀ a' ∈ (B.l107PeelOrdCells m (by wr_omega))[j₂].ports, ∀ b' ∈ (B.l107PeelOrdCells m (by wr_omega))[j₂].ports, a' ≠ b' →
      ¬ (B.l107PeelMap m (by wr_omega)).SameEdge ((intRef j₁ hj₁).chord a b) ((intRef j₂ hj₂).chord a' b')
  hH_verts : ∀ v, v ∈ H_c.verts ↔
    (∃ z : Fin B.M.F, B.outM m z ∧ (B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z) ∧
      B.M.lab z = some v) ∨
    v ∈ V_ctr ∨
    ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧
      v ∈ B.cells[k].verts
  hH_edges : ∀ e, e ∈ H_c.edges ↔
    e ∈ E_ctr ∨
    ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧
      e ∈ B.cells[k].edges
  hD_cyc : ∀ i : Fin q,
    let D := B.D ⟨m + i.1, by wr_omega⟩
    D.IsCycleIn G ∧ (∀ v ∈ D.verts, v ∈ H_c.verts) ∧ (∀ e ∈ D.edges, e ∈ H_c.edges)
  hD_avoids_ctr : ∀ i : Fin q, ∀ e ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges, e ∉ E_ctr
  hD_two_cells : ∀ i : Fin q,
    ∃ j₁ j₂ : Fin (B.l107PeelOrdCells m (by wr_omega)).length, j₁ ≠ j₂ ∧
      (∃ e ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges, e ∈ (B.l107PeelOrdCells m (by wr_omega))[j₁].edges) ∧
      (∃ e ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges, e ∈ (B.l107PeelOrdCells m (by wr_omega))[j₂].edges)
  hD_int_cells : ∀ i : Fin q, ∀ j : Fin (B.l107PeelOrdCells m (by wr_omega)).length,
    (∃ e ∈ (B.D ⟨m + i.1, by wr_omega⟩).edges, e ∈ (B.l107PeelOrdCells m (by wr_omega))[j].edges) →
      B.l107PeelIsInt m (by wr_omega) j = true
  hD_disj : ∀ i j : Fin q, i ≠ j →
    Disjoint {v | v ∈ (B.D ⟨m + i.1, by wr_omega⟩).verts} {v | v ∈ (B.D ⟨m + j.1, by wr_omega⟩).verts}
  hΓ_cyc : ∀ i : Fin q, (B.l107PeelMap m (by wr_omega)).IsCycle (B.l107PeelRingTrace m q hmq i)
  hΓ_lab_some : ∀ i : Fin q, ∀ c ∈ B.l107PeelRingTrace m q hmq i,
    ∃ v, (B.l107PeelMap m (by wr_omega)).lab c = some v
  hΓ_nodes : ∀ i : Fin q, ∀ v,
    (∃ c ∈ B.l107PeelRingTrace m q hmq i, (B.l107PeelMap m (by wr_omega)).lab c = some v) ↔
      v ∈ (B.D ⟨m + i.1, by wr_omega⟩).verts ∧ (B.l107PeelMap m (by wr_omega)).IsNode v
  hΓ_sep : ∀ i : Fin q,
    ¬ (B.l107PeelMap m (by wr_omega)).SameFaceSide (B.l107PeelRingTrace m q hmq i)
        (B.l107PeelCenterF m (by wr_omega)) (B.l107PeelOuterF m (by wr_omega))
  hΓ_nested : ∀ i j : Fin q, i < j → ∀ c ∈ B.l107PeelRingTrace m q hmq i,
    (B.l107PeelMap m (by wr_omega)).SameFaceSide (B.l107PeelRingTrace m q hmq j) c
      (B.l107PeelCenterF m (by wr_omega))
  hΓ_match : ∀ i : Fin q,
    let D := B.D ⟨m + i.1, by wr_omega⟩
    ∀ (a b : Fin D.verts.length), a ≠ b →
      (B.l107PeelMap m (by wr_omega)).IsNode D.verts[a] →
      (B.l107PeelMap m (by wr_omega)).IsNode D.verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + D.verts.length - a.1) →
        ¬ (B.l107PeelMap m (by wr_omega)).IsNode (D.verts[(a.1 + d) % D.verts.length]'(Nat.mod_lt _ (B.D_cyc _).1))) →
      ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
        (hj : B.l107PeelIsInt m (by wr_omega) j = true),
        D.edges[a.1]'((B.D_cyc _).2.1.symm ▸ a.2) ∈ (B.l107PeelOrdCells m (by wr_omega))[j].edges →
        (B.l107PeelMap m (by wr_omega)).OnCycle (B.l107PeelRingTrace m q hmq i)
          ((intRef j hj).chord D.verts[a] D.verts[b])
  hNode_D : ∀ i : Fin q, ∀ v ∈ (B.D ⟨m + i.1, by wr_omega⟩).verts,
    (B.l107PeelMap m (by wr_omega)).IsNode v ↔ B.M.IsNode v
  hCell_sfs : ∀ (i : Fin q) (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length)
      (hfk : (B.l107PeelOrdCells m (by wr_omega))[j].face < (B.l107PeelMap m (by wr_omega)).F),
    let k := (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
    (B.l107PeelMap m (by wr_omega)).SameFaceSide (B.l107PeelRingTrace m q hmq i)
      ⟨(B.l107PeelOrdCells m (by wr_omega))[j].face, hfk⟩ (B.l107PeelCenterF m (by wr_omega)) ↔
      B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs k).faceA B.fOpen
  hFlag_sfs : ∀ (i : Fin q) (v : ℕ),
    (∃ z : Fin (B.l107PeelMap m (by wr_omega)).F,
      (B.l107PeelMap m (by wr_omega)).lab z = some v ∧
      (B.l107PeelMap m (by wr_omega)).SameFaceSide (B.l107PeelRingTrace m q hmq i) z
        (B.l107PeelCenterF m (by wr_omega))) ↔
    (∃ z : Fin B.M.F, B.outM m z ∧ B.inTop z ∧ B.M.lab z = some v ∧
      B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) z B.fOpen) ∨
    (∃ c ∈ B.l107PeelCtrPorts m (by wr_omega), c = v)

/-! ## 5. Transporting a `SphereChildHost` across `l107ChildPeelIsoSplit` -/

/-- Build an explicit bijection between two nodup index lists covering the same predicate. -/
private noncomputable def l107SurvEquiv {N L₁ L₂ : ℕ}
    (f₁ : Fin L₁ → Fin N) (f₂ : Fin L₂ → Fin N)
    (hinj₁ : Function.Injective f₁) (hinj₂ : Function.Injective f₂)
    (hiff : ∀ k : Fin N, (∃ i, f₁ i = k) ↔ (∃ j, f₂ j = k)) :
    Fin L₁ ≃ Fin L₂ :=
  { toFun := fun i => ((hiff (f₁ i)).mp ⟨i, rfl⟩).choose
    invFun := fun j => ((hiff (f₂ j)).mpr ⟨j, rfl⟩).choose
    left_inv := fun i => hinj₁ ((((hiff _).mpr ⟨_, rfl⟩).choose_spec).trans
      (((hiff (f₁ i)).mp ⟨i, rfl⟩).choose_spec))
    right_inv := fun j => hinj₂ ((((hiff _).mp ⟨_, rfl⟩).choose_spec).trans
      (((hiff (f₂ j)).mpr ⟨j, rfl⟩).choose_spec)) }

private lemma l107SurvEquiv_spec {N L₁ L₂ : ℕ}
    (f₁ : Fin L₁ → Fin N) (f₂ : Fin L₂ → Fin N)
    (hinj₁ : Function.Injective f₁) (hinj₂ : Function.Injective f₂)
    (hiff : ∀ k : Fin N, (∃ i, f₁ i = k) ↔ (∃ j, f₂ j = k)) (i : Fin L₁) :
    f₂ (l107SurvEquiv f₁ f₂ hinj₁ hinj₂ hiff i) = f₁ i :=
  ((hiff (f₁ i)).mp ⟨i, rfl⟩).choose_spec

/-- Helper: given a `SphereChildHost` on `M.splitSide ... Γ_top ... f_open`, transport it to
`M_c = concretePeelMap M Γ_top' kept` with non-vortex cells `ordCells` indexed via `survAt` and
explicit `intRef` via `CellRefinement.splitSide` + `iso.mapCellRefinement`. -/
theorem l107Peel_from_host {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (f_open : Fin M.F) (surfCells : List Cell) (cellFace : Fin surfCells.length → Fin M.F)
    (isRef : Fin surfCells.length → Bool)
    (refs : ∀ k : Fin surfCells.length, isRef k = true → CellRefinement M surfCells[k])
    (hcell_faceA : ∀ (k : Fin surfCells.length) (hk : isRef k = true), (refs k hk).faceA = cellFace k)
    (hcell_faces_disj : ∀ k₁ k₂ : Fin surfCells.length, k₁ ≠ k₂ →
      ¬ M.SameFace (cellFace k₁) (cellFace k₂) ∧
      (∀ h₁ : isRef k₁ = true, ¬ M.SameFace (refs k₁ h₁).faceB (cellFace k₂)) ∧
      (∀ h₂ : isRef k₂ = true, ¬ M.SameFace (cellFace k₁) (refs k₂ h₂).faceB) ∧
      (∀ (h₁ : isRef k₁ = true) (h₂ : isRef k₂ = true), ¬ M.SameFace (refs k₁ h₁).faceB (refs k₂ h₂).faceB))
    (hcell_ne_open : ∀ k : Fin surfCells.length,
      ¬ M.SameFace (cellFace k) f_open ∧
      (∀ hk : isRef k = true, ¬ M.SameFace (refs k hk).faceB f_open))
    (hcell_chords_disj : ∀ (k₁ k₂ : Fin surfCells.length) (h₁ : isRef k₁ = true) (h₂ : isRef k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ surfCells[k₁].ports, ∀ b ∈ surfCells[k₁].ports, a ≠ b →
      ∀ a' ∈ surfCells[k₂].ports, ∀ b' ∈ surfCells[k₂].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs k₁ h₁).chord a b) ((refs k₂ h₂).chord a' b'))
    (ports_ctr V_ctr E_ctr : List ℕ)
    (hctr_nd : ports_ctr.Nodup)
    (hctr_ports_sub : ∀ v ∈ ports_ctr, v ∈ V_ctr)
    (hctr_app : M.AppearsAround f_open ports_ctr)
    (hctr_np : ∀ v ∈ V_ctr, M.IsNode v → v ∈ ports_ctr)
    (Γ_top : List (Fin M.F)) (hΓtop_cyc : M.IsCycle Γ_top)
    (revBdry : Bool)
    (host : SphereChildHost G hM hχ f_open surfCells cellFace isRef refs Γ_top hΓtop_cyc V_ctr E_ctr revBdry)
    (side : List ℕ) (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.SameFaceSide Γ_top f_open z)
    (M_c : NodeMap)
    (hMc : M_c = concretePeelMap M (M.toMap.alignCycleToSide Γ_top f_open) (keptFlagsBySide M.toMap side))
    (otn : Fin M.F → Fin M_c.F)
    (hotn : ∀ z : Fin M.F, z ∈ keptFlagsBySide M.toMap side →
      (otn z).1 = (keptFlagsBySide M.toMap side).idxOf z)
    (outerF centerF : Fin M_c.F)
    (houterF : outerF = otn (M.t2 ((M.toMap.alignCycleToSide Γ_top f_open)[0]'(by
      rw [Map.alignCycleToSide_length]; exact hΓtop_cyc.1))))
    (hcenterF : centerF = otn f_open)
    (ordCells : List Cell)
    (survAt : Fin ordCells.length → Fin surfCells.length)
    (hsurvAt_inj : Function.Injective survAt)
    (hsurvAt_mem : ∀ k : Fin surfCells.length,
      (∃ j, survAt j = k) ↔ onChosenSide M.toMap Γ_top f_open (cellFace k))
    (hord_get : ∀ j : Fin ordCells.length,
      ordCells[j] = ⟨surfCells[survAt j].ports, surfCells[survAt j].verts,
        surfCells[survAt j].edges, (otn (cellFace (survAt j))).1⟩)
    (isInt : Fin ordCells.length → Bool)
    (hisInt : ∀ j : Fin ordCells.length, isInt j = true ↔
      ∃ hr : isRef (survAt j) = true, onChosenSide M.toMap Γ_top f_open (refs (survAt j) hr).faceB) :
    ∃ (iso : L107NodeMapIso (M.splitSide hM hχ Γ_top hΓtop_cyc f_open) M_c)
      (intRef : ∀ j : Fin ordCells.length, isInt j = true → CellRefinement M_c ordCells[j]),
      (∀ (z : Fin M.F) (hz : onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z),
        iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open z hz) = otn z) ∧
      iso.equiv (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open) = outerF ∧
      iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl (Relation.EqvGen.refl _))) = centerF ∧
      (Rendition.mk M_c outerF.1 (⟨ports_ctr, V_ctr, E_ctr, centerF.1⟩ :: ordCells) 0).IsRenditionOn
        G host.H_c.verts host.H_c.edges host.Ω_c ∧
      (∀ c ∈ ordCells, c.ports.length ≤ 3) ∧
      (∀ j : Fin ordCells.length, isInt j = false → ordCells[j].ports.length = 2) ∧
      (∀ (j : Fin ordCells.length) (hj : isInt j = true),
        ∃ hr : isRef (survAt j) = true,
          (intRef j hj).faceA = otn (refs (survAt j) hr).faceA ∧
          (intRef j hj).faceB = otn (refs (survAt j) hr).faceB ∧
          (∀ a ∈ surfCells[survAt j].ports, ∀ b ∈ surfCells[survAt j].ports, a ≠ b →
            (intRef j hj).chord a b = otn ((refs (survAt j) hr).chord a b))) ∧
      (∀ (j : Fin ordCells.length) (hj : isInt j = true),
        ¬ M_c.SameFace (intRef j hj).faceA outerF ∧ ¬ M_c.SameFace (intRef j hj).faceB outerF) ∧
      (∀ (j : Fin ordCells.length) (hj : isInt j = true),
        ¬ M_c.SameFace (intRef j hj).faceA centerF ∧ ¬ M_c.SameFace (intRef j hj).faceB centerF) ∧
      (∀ (j₁ : Fin ordCells.length) (hj₁ : isInt j₁ = true) (j₂ : Fin ordCells.length),
        isInt j₂ = false → ∀ (hfj₂ : ordCells[j₂].face < M_c.F),
        ¬ M_c.SameFace ⟨ordCells[j₂].face, hfj₂⟩ (intRef j₁ hj₁).faceA ∧
        ¬ M_c.SameFace ⟨ordCells[j₂].face, hfj₂⟩ (intRef j₁ hj₁).faceB) ∧
      (∀ (j₁ j₂ : Fin ordCells.length) (hj₁ : isInt j₁ = true) (hj₂ : isInt j₂ = true), j₁ ≠ j₂ →
        ¬ M_c.SameFace (intRef j₁ hj₁).faceA (intRef j₂ hj₂).faceA ∧
        ¬ M_c.SameFace (intRef j₁ hj₁).faceA (intRef j₂ hj₂).faceB ∧
        ¬ M_c.SameFace (intRef j₁ hj₁).faceB (intRef j₂ hj₂).faceA ∧
        ¬ M_c.SameFace (intRef j₁ hj₁).faceB (intRef j₂ hj₂).faceB) ∧
      (∀ (j₁ j₂ : Fin ordCells.length) (hj₁ : isInt j₁ = true) (hj₂ : isInt j₂ = true), j₁ ≠ j₂ →
        ∀ a ∈ ordCells[j₁].ports, ∀ b ∈ ordCells[j₁].ports, a ≠ b →
        ∀ a' ∈ ordCells[j₂].ports, ∀ b' ∈ ordCells[j₂].ports, a' ≠ b' →
          ¬ M_c.SameEdge ((intRef j₁ hj₁).chord a b) ((intRef j₂ hj₂).chord a' b')) := by
  subst hMc
  let kept := keptFlagsBySide M.toMap side
  let M_c := concretePeelMap M (M.toMap.alignCycleToSide Γ_top f_open) kept
  obtain ⟨iso, hiso_in, hiso_out, hiso_bdry⟩ := l107ChildPeelIsoSplit hM hχ hΓtop_cyc f_open side hside
  have hkept_mem := (keptFlagsBySide_spec Γ_top f_open side hside).2
  have hiso_in' : ∀ (z : Fin M.F) (hz : onChosenSide M.toMap Γ_top f_open z ∨ M.OnCycle Γ_top z),
      iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open z hz) = otn z := fun z hz => by
    apply Fin.ext
    rw [hiso_in z hz]
    have hzm : z ∈ kept := by
      let y := iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open z hz)
      have h1 := hiso_out y
      have h2 := congrArg (M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open)
        (iso.equiv.symm_apply_apply (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open z hz))
      have h3 : z = kept[y] := (Map.splitOut_splitIn ..).symm.trans (h2.symm.trans h1)
      rw [h3]; exact List.getElem_mem _
    exact (hotn z hzm).symm
  have hiso_bdry' : iso.equiv (M.toMap.splitBdryFlag hM.1 hχ Γ_top hΓtop_cyc f_open) = outerF := by
    apply Fin.ext
    rw [hiso_bdry, houterF]
    have hbm : M.t2 ((M.toMap.alignCycleToSide Γ_top f_open)[0]'(by
        rw [Map.alignCycleToSide_length]; exact hΓtop_cyc.1)) ∈ kept := by
      rw [hkept_mem]; right; rw [hM.1.t2_t2]
      exact (M.toMap.alignCycleToSide_sameFaceSide_iff Γ_top f_open _ _).mp
        (M.toMap.alignCycleToSide_on_side hM.1 hχ hΓtop_cyc f_open _ (List.getElem_mem _))
    exact (hotn _ hbm).symm
  have hiso_ctr' : iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open
      (Or.inl (Relation.EqvGen.refl _))) = centerF := by
    rw [hcenterF]; exact hiso_in' f_open (Or.inl (Relation.EqvGen.refl _))
  -- Bijection `σ : Fin ordCells.length ≃ Fin host.ordCells.length` matching `survAt j = host.origK (σ j)`:
  let f₁ := survAt
  have hf₁_inj : Function.Injective f₁ := hsurvAt_inj
  have hsurv_in : ∀ j : Fin ordCells.length, onChosenSide M.toMap Γ_top f_open (cellFace (f₁ j)) :=
    fun j => (hsurvAt_mem (f₁ j)).mp ⟨j, rfl⟩
  have hiff : ∀ k : Fin surfCells.length, (∃ j, f₁ j = k) ↔ (∃ j', host.origK j' = k) := by
    intro k; rw [hsurvAt_mem k]; constructor
    · exact fun hk => host.horigK_surj k hk
    · rintro ⟨j', rfl⟩; exact host.horigK_in j'
  let σ : Fin ordCells.length ≃ Fin host.ordCells.length :=
    l107SurvEquiv f₁ host.origK hf₁_inj host.horigK_inj hiff
  have hσ_eq : ∀ j : Fin ordCells.length, host.origK (σ j) = f₁ j :=
    l107SurvEquiv_spec f₁ host.origK hf₁_inj host.horigK_inj hiff
  have hord_get' : ∀ j : Fin ordCells.length,
      ordCells[j] = ⟨surfCells[f₁ j].ports, surfCells[f₁ j].verts, surfCells[f₁ j].edges,
        (otn (cellFace (f₁ j))).1⟩ := hord_get
  have hhost_get' : ∀ j : Fin ordCells.length,
      host.ordCells[σ j] = ⟨surfCells[f₁ j].ports, surfCells[f₁ j].verts, surfCells[f₁ j].edges,
        (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (f₁ j))
          (Or.inl (hsurv_in j))).1⟩ := fun j => by
    rw [host.hord_get (σ j)]; simp only [hσ_eq j]
  have hisInt_spec : ∀ j : Fin ordCells.length, isInt j = true ↔
      ∃ hr : isRef (f₁ j) = true, onChosenSide M.toMap Γ_top f_open (refs (f₁ j) hr).faceB := hisInt
  have hisInt_eq : ∀ j : Fin ordCells.length, isInt j = host.isInt (σ j) := fun j => by
    apply Bool.eq_iff_iff.mpr
    rw [hisInt_spec j, host.hisInt_iff (σ j), hσ_eq j]
  -- Direct `intRef` via `CellRefinement.splitSide` + `iso.mapCellRefinement`:
  let splitRef : ∀ j : Fin ordCells.length, isInt j = true →
      CellRefinement (M.splitSide hM hχ Γ_top hΓtop_cyc f_open) surfCells[f₁ j] := fun j hj =>
    have hsp := (hisInt_spec j).mp hj
    have hr : isRef (f₁ j) = true := hsp.1
    have hA_in : onChosenSide M.toMap Γ_top f_open (refs (f₁ j) hr).faceA := by
      rw [hcell_faceA (f₁ j) hr]; exact hsurv_in j
    (refs (f₁ j) hr).splitSide hM hχ hΓtop_cyc hA_in hsp.2
  let intRef : ∀ j : Fin ordCells.length, isInt j = true → CellRefinement M_c ordCells[j] := fun j hj =>
    (iso.mapCellRefinement (splitRef j hj) (otn (cellFace (f₁ j))).1).cast (hord_get' j).symm
  have hint_faceA_sp : ∀ (j : Fin ordCells.length) (hj : isInt j = true),
      (intRef j hj).faceA = iso.equiv (splitRef j hj).faceA := fun j hj => by
    dsimp only [intRef]; rw [CellRefinement.cast_faceA, L107NodeMapIso.mapCellRefinement_faceA]
  have hint_faceB_sp : ∀ (j : Fin ordCells.length) (hj : isInt j = true),
      (intRef j hj).faceB = iso.equiv (splitRef j hj).faceB := fun j hj => by
    dsimp only [intRef]; rw [CellRefinement.cast_faceB, L107NodeMapIso.mapCellRefinement_faceB]
  have hint_chord_sp : ∀ (j : Fin ordCells.length) (hj : isInt j = true) (a b : ℕ),
      (intRef j hj).chord a b = iso.equiv ((splitRef j hj).chord a b) := fun j hj a b => by
    dsimp only [intRef]; rw [CellRefinement.cast_chord, L107NodeMapIso.mapCellRefinement_chord]
  -- Transport `IsRenditionOn` and replace `host.c_ctr.ports` with `ports_ctr`:
  have hR_raw : (Rendition.mk M_c outerF.1 (⟨host.c_ctr.ports, V_ctr, E_ctr, centerF.1⟩ :: ordCells) 0).IsRenditionOn
      G host.H_c.verts host.H_c.edges host.Ω_c := by
    rw [← hiso_bdry']
    exact iso.isRenditionOn_transport host.hR_host
      (c_ctr₂ := ⟨host.c_ctr.ports, V_ctr, E_ctr, centerF.1⟩)
      rfl host.hc_ctr_verts.symm host.hc_ctr_edges.symm
      (fun hf => by
        have hfe : (⟨host.c_ctr.face, hf⟩ : Fin (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).F) =
            M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open f_open (Or.inl (Relation.EqvGen.refl _)) :=
          Fin.ext host.hc_ctr_face
        rw [hfe, hiso_ctr'])
      σ
      (fun j => by rw [hord_get' j, hhost_get' j])
      (fun j => by rw [hord_get' j, hhost_get' j])
      (fun j => by rw [hord_get' j, hhost_get' j])
      (fun j hf => by
        have hfe : (⟨host.ordCells[σ j].face, hf⟩ : Fin (M.splitSide hM hχ Γ_top hΓtop_cyc f_open).F) =
            M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (f₁ j))
              (Or.inl (hsurv_in j)) :=
          Fin.ext (congrArg Cell.face (hhost_get' j))
        rw [hfe, hiso_in']; exact congrArg Cell.face (hord_get' j))
  have hctr_app_c : M_c.AppearsAround centerF ports_ctr := by
    rw [← hiso_ctr']
    exact iso.appearsAround_iff.mpr
      (NodeMap.splitSide_appearsAround_inSide hM hχ hΓtop_cyc (Relation.EqvGen.refl _) hctr_app)
  have hMc_node_M : ∀ v, M_c.IsNode v → M.IsNode v := fun v hv => by
    obtain ⟨w, hlw⟩ := (iso.isNode_iff v).mp hv
    exact ⟨M.toMap.splitOut hM.1 hχ Γ_top hΓtop_cyc f_open w, hlw⟩
  have hR_trans : (Rendition.mk M_c outerF.1 (⟨ports_ctr, V_ctr, E_ctr, centerF.1⟩ :: ordCells) 0).IsRenditionOn
      G host.H_c.verts host.H_c.edges host.Ω_c := by
    refine ⟨hR_raw.1, hR_raw.2.1, hR_raw.2.2.1, hR_raw.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨hctr_nd, hctr_ports_sub, (hR_raw.2.2.2.2.1 _ List.mem_cons_self).2.2.1,
          ⟨centerF.2, hctr_app_c⟩⟩
      · exact hR_raw.2.2.2.2.1 c (List.mem_cons_of_mem _ hc')
    · intro c hc hcf ho
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR_raw.2.2.2.2.2.1 _ List.mem_cons_self hcf ho
      · exact hR_raw.2.2.2.2.2.1 c (List.mem_cons_of_mem _ hc') hcf ho
    · intro a b hab ha hb
      rcases a with ⟨_ | k₁, hk₁⟩ <;> rcases b with ⟨_ | k₂, hk₂⟩ <;>
        exact hR_raw.2.2.2.2.2.2.1 _ _ hab ha hb
    · intro c hc j hj
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR_raw.2.2.2.2.2.2.2.1 _ List.mem_cons_self j hj
      · exact hR_raw.2.2.2.2.2.2.2.1 c (List.mem_cons_of_mem _ hc') j hj
    · intro j hj
      obtain ⟨i, hi, hu⟩ := hR_raw.2.2.2.2.2.2.2.2.1 j hj
      refine ⟨i, by rcases i with ⟨_ | k, hk⟩ <;> exact hi, fun i' hi' =>
        hu i' (by rcases i' with ⟨_ | k, hk⟩ <;> exact hi')⟩
    · intro v hv
      rcases hR_raw.2.2.2.2.2.2.2.2.2.1 v hv with hn | ⟨c, hc, hvc⟩
      · exact Or.inl hn
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inr ⟨_, List.mem_cons_self, hvc⟩
        · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc', hvc⟩
    · intro c hc v hv hn
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hctr_np v hv (hMc_node_M v hn)
      · exact hR_raw.2.2.2.2.2.2.2.2.2.2.1 c (List.mem_cons_of_mem _ hc') v hv hn
    · intro a b hab v hva hvb
      exact hR_raw.2.2.2.2.2.2.2.2.2.2.2 a b hab v
        (by rcases a with ⟨_ | k, hk⟩ <;> exact hva)
        (by rcases b with ⟨_ | k, hk⟩ <;> exact hvb)
  have hface_iso : ∀ (j : Fin ordCells.length) (hf : ordCells[j].face < M_c.F),
      (⟨ordCells[j].face, hf⟩ : Fin M_c.F) =
        iso.equiv (M.toMap.splitIn hM.1 hχ Γ_top hΓtop_cyc f_open (cellFace (f₁ j))
          (Or.inl (hsurv_in j))) := fun j hf => by
    rw [hiso_in']; apply Fin.ext; exact congrArg Cell.face (hord_get' j)
  refine ⟨iso, intRef, hiso_in', hiso_bdry', hiso_ctr', hR_trans, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hp : ordCells[j].ports = host.ordCells[σ ⟨j, hj⟩].ports := by
      change ordCells[(⟨j, hj⟩ : Fin ordCells.length)].ports = _
      rw [hord_get' ⟨j, hj⟩, hhost_get' ⟨j, hj⟩]
    rw [hp]
    exact host.hord_le3 _ (List.getElem_mem (σ ⟨j, hj⟩).2)
  · intro j hj
    have := host.hbdry_two (σ j) ((hisInt_eq j).symm.trans hj)
    have hp : ordCells[j].ports = host.ordCells[σ j].ports := by rw [hord_get' j, hhost_get' j]
    rw [hp]; exact this
  · intro j hj
    have hsp := (hisInt_spec j).mp hj
    refine ⟨hsp.1, ?_, ?_, ?_⟩
    · rw [hint_faceA_sp j hj]; dsimp only [splitRef]; rw [CellRefinement.splitSide_faceA, hiso_in']
    · rw [hint_faceB_sp j hj]; dsimp only [splitRef]; rw [CellRefinement.splitSide_faceB, hiso_in']
    · intro a ha b hb hab
      rw [hint_chord_sp j hj a b]; dsimp only [splitRef]
      rw [CellRefinement.splitSide_chord hM hχ hΓtop_cyc _ _ _ ha hb hab, hiso_in']
  · intro j hj
    have hsp := (hisInt_spec j).mp hj
    rw [hint_faceA_sp j hj, hint_faceB_sp j hj, ← hiso_bdry']
    dsimp only [splitRef]
    rw [CellRefinement.splitSide_faceA, CellRefinement.splitSide_faceB]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓtop_cyc _).mp (iso.toIso.sameFace_iff.mpr h).symm
      rw [Map.splitOut_splitIn] at hnot
      exact hnot (by rw [hcell_faceA (f₁ j) hsp.1]; exact hsurv_in j)
    · have hnot := (Map.splitSide_bdryFace_iff hM.1 hχ hΓtop_cyc _).mp (iso.toIso.sameFace_iff.mpr h).symm
      rw [Map.splitOut_splitIn] at hnot; exact hnot hsp.2
  · intro j hj
    have hsp := (hisInt_spec j).mp hj
    rw [hint_faceA_sp j hj, hint_faceB_sp j hj, ← hiso_ctr']
    dsimp only [splitRef]
    rw [CellRefinement.splitSide_faceA, CellRefinement.splitSide_faceB]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn]; rw [hcell_faceA (f₁ j) hsp.1]; exact hsurv_in j)).mp
        (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hcell_faceA (f₁ j) hsp.1] at hsf
      exact (hcell_ne_open (f₁ j)).1 hsf
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn]; exact hsp.2)).mp (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf
      exact (hcell_ne_open (f₁ j)).2 hsp.1 hsf
  · intro j₁ hj₁ j₂ hj₂ hfj₂
    have hne : f₁ j₁ ≠ f₁ j₂ := fun h => by
      have heq := hf₁_inj h; subst heq; rw [hj₁] at hj₂; exact Bool.noConfusion hj₂
    have hsp₁ := (hisInt_spec j₁).mp hj₁
    have hd := hcell_faces_disj (f₁ j₁) (f₁ j₂) hne
    rw [hint_faceA_sp j₁ hj₁, hint_faceB_sp j₁ hj₁, hface_iso j₂ hfj₂]
    dsimp only [splitRef]
    rw [CellRefinement.splitSide_faceA, CellRefinement.splitSide_faceB]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn]; exact hsurv_in j₂)).mp
        (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hcell_faceA (f₁ j₁) hsp₁.1] at hsf
      exact hd.1 hsf.symm
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn]; exact hsurv_in j₂)).mp
        (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf
      exact hd.2.1 hsp₁.1 hsf.symm
  · intro j₁ j₂ hj₁ hj₂ hne
    have hkne : f₁ j₁ ≠ f₁ j₂ := fun h => hne (hf₁_inj h)
    have hsp₁ := (hisInt_spec j₁).mp hj₁
    have hsp₂ := (hisInt_spec j₂).mp hj₂
    have hd := hcell_faces_disj (f₁ j₁) (f₁ j₂) hkne
    rw [hint_faceA_sp j₁ hj₁, hint_faceB_sp j₁ hj₁, hint_faceA_sp j₂ hj₂, hint_faceB_sp j₂ hj₂]
    dsimp only [splitRef]
    rw [CellRefinement.splitSide_faceA, CellRefinement.splitSide_faceB,
        CellRefinement.splitSide_faceA, CellRefinement.splitSide_faceB]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn, hcell_faceA]; exact hsurv_in j₁)).mp
        (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hcell_faceA, hcell_faceA] at hsf
      exact hd.1 hsf
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn, hcell_faceA]; exact hsurv_in j₁)).mp
        (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hcell_faceA] at hsf
      exact hd.2.2.1 hsp₂.1 hsf
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn]; exact hsp₁.2)).mp (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn, hcell_faceA] at hsf
      exact hd.2.1 hsp₁.1 hsf
    · have hsf := (Map.splitSide_sameFace_inSide hM.1 hχ hΓtop_cyc
        (by rw [Map.splitOut_splitIn]; exact hsp₁.2)).mp (iso.toIso.sameFace_iff.mpr h)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf
      exact hd.2.2.2 hsp₁.1 hsp₂.1 hsf
  · intro j₁ j₂ hj₁ hj₂ hne a ha b hb hab a' ha' b' hb' hab' hse
    have hkne : f₁ j₁ ≠ f₁ j₂ := fun h => hne (hf₁_inj h)
    have hsp₁ := (hisInt_spec j₁).mp hj₁
    have hsp₂ := (hisInt_spec j₂).mp hj₂
    have ha1 : a ∈ surfCells[f₁ j₁].ports := by rwa [hord_get' j₁] at ha
    have hb1 : b ∈ surfCells[f₁ j₁].ports := by rwa [hord_get' j₁] at hb
    have ha2 : a' ∈ surfCells[f₁ j₂].ports := by rwa [hord_get' j₂] at ha'
    have hb2 : b' ∈ surfCells[f₁ j₂].ports := by rwa [hord_get' j₂] at hb'
    rw [hint_chord_sp j₁ hj₁, hint_chord_sp j₂ hj₂] at hse
    dsimp only [splitRef] at hse
    rw [CellRefinement.splitSide_chord hM hχ hΓtop_cyc _ _ _ ha1 hb1 hab,
        CellRefinement.splitSide_chord hM hχ hΓtop_cyc _ _ _ ha2 hb2 hab'] at hse
    have hseM := (Map.splitSide_sameEdge_iff hM.1 hχ hΓtop_cyc _ _).mp (iso.toIso.sameEdge_iff.mpr hse)
    rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hseM
    exact hcell_chords_disj _ _ hsp₁.1 hsp₂.1 hkne a ha1 b hb1 hab a' ha2 b' hb2 hab' hseM

end BandSphere

end

end MinorDecomp
