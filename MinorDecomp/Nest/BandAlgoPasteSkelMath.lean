/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandSurface
public import MinorDecomp.Nest.Lemma107LetterSkel
public import MinorDecomp.Surface.PasteWords
import all MinorDecomp.Nest.BandSurface
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Deterministic Band Skeletons: Table Formulas and `AA^R`, `AA`, `ABA^RB^R` (Lemma 10.7)

Pure deterministic constructions and exact mathematical correctness theorems for the band skeletons
of **Lemma 10.7** (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)):

1. **Table formulas for `NodeMap.subdivideEdge`** (`subdivideEdge_t0N`, `subdivideEdge_t1N`,
   `subdivideEdge_t2N`, `subdivideEdge_labN`) and sequential multi-edge subdivision (`subEdgesDet`,
   `subEdgesDet_F`, `subEdgesDet_emb_val`).
2. **All five deterministic band skeleton definitions** (`planarBandSkelDet`,
   `crosscapBandSkelDet`, `handleBandSkelDet`, `letterRing4SkelDet`, `letterRing8SkelDet`) and
   exact correctness theorems for the three surface skeletons (`planarBandSkelDet_spec`,
   `crosscapBandSkelDet_spec`, `handleBandSkelDet_spec`); the two prism skeletons and multi-face
   pasting are proved in `BandAlgoPasteMath.lean`.
-/

namespace MinorDecomp

/-! ## 1. Edge-Subdivision Table Formulas and `subEdgesDet` -/

@[expose] public section

/-- Build a labeled base `NodeMap` from a base `Map`, a vertex-class table `vCls : List ℕ`,
and a list of corner vertex labels `corners : List ℕ`. -/
abbrev mkBaseNodeMapDet (M : Map) (vCls corners : List ℕ) : NodeMap where
  toMap := M
  lab z := some (corners.getD (vCls.getD z.1 0) 0)

/-- Subdivide a list of edges of `M0` sequentially via `NodeMap.subdivideEdgeList`. -/
def subEdgesDet (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ)) :
    (M : NodeMap) × (Fin M0.F → Fin M.F) :=
  edges.foldl
    (fun ⟨M, emb⟩ ⟨x, vs⟩ =>
      ⟨M.subdivideEdgeList (emb x) vs, fun z => M.subListEmb (emb x) vs (emb z)⟩)
    ⟨M0, id⟩

end

public section

theorem subdivideEdge_t0N (M : Map) (x : Fin M.F) (z : ℕ) :
    (M.subdivideEdge x).t0N z =
      if z < M.F then
        (if z = x.1 then M.F
         else if z = (M.t0 x).1 then M.F + 1
         else if z = (M.t2 x).1 then M.F + 2
         else if z = (M.t0 (M.t2 x)).1 then M.F + 3
         else M.t0N z)
      else if z = M.F then x.1
      else if z = M.F + 1 then (M.t0 x).1
      else if z = M.F + 2 then (M.t2 x).1
      else if z = M.F + 3 then (M.t0 (M.t2 x)).1
      else 0 := by
  unfold Map.t0N
  by_cases hz : z < M.F
  · simp only [hz, show z < M.F + 4 by omega, dite_true, ite_true, Map.subdivideEdge]
    simp only [Fin.ext_iff, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3, Map.oldFlag]
    split_ifs <;> rfl
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, dite_true, dite_false, ite_false, Map.subdivideEdge, Map.oldFlag]
      split_ifs <;> first | rfl | omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> omega

theorem subdivideEdge_t1N (M : Map) (x : Fin M.F) (z : ℕ) :
    (M.subdivideEdge x).t1N z =
      if z < M.F then M.t1N z
      else if z = M.F then M.F + 1
      else if z = M.F + 1 then M.F
      else if z = M.F + 2 then M.F + 3
      else if z = M.F + 3 then M.F + 2
      else 0 := by
  unfold Map.t1N
  by_cases hz : z < M.F
  · simp [hz, show z < M.F + 4 by omega, Map.subdivideEdge, Map.oldFlag]
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, dite_true, dite_false, ite_false, Map.subdivideEdge,
        Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      split_ifs <;> first | rfl | omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> omega

theorem subdivideEdge_t2N (M : Map) (x : Fin M.F) (z : ℕ) :
    (M.subdivideEdge x).t2N z =
      if z < M.F then M.t2N z
      else if z = M.F then M.F + 2
      else if z = M.F + 1 then M.F + 3
      else if z = M.F + 2 then M.F
      else if z = M.F + 3 then M.F + 1
      else 0 := by
  unfold Map.t2N
  by_cases hz : z < M.F
  · simp [hz, show z < M.F + 4 by omega, Map.subdivideEdge, Map.extT2, Map.oldFlag]
  · by_cases h4 : z < M.F + 4
    · simp only [hz, h4, dite_true, dite_false, ite_false, Map.subdivideEdge, Map.extT2,
        Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      split_ifs <;> first | rfl | omega
    · simp only [hz, h4, dite_false, ite_false]
      split_ifs <;> omega

theorem subdivideEdge_labN (M : NodeMap) (x : Fin M.F) (v : ℕ) (z : ℕ) :
    (M.subdivideEdge x (some v)).labN z =
      if z < M.F then M.labN z
      else if z < M.F + 4 then v + 1
      else 0 := by
  unfold NodeMap.labN
  by_cases hz : z < M.F
  · simp [hz, show z < M.F + 4 by omega]
  · by_cases h4 : z < M.F + 4
    · simp [hz, h4, labCode]
    · simp [hz, h4]

theorem subdivideEdgeSeq_F (M : NodeMap) (x : Fin M.F) (vs : List ℕ) :
    (M.subdivideEdgeSeq x vs).F = M.F + 4 * vs.length := by
  induction vs generalizing M with
  | nil => simp [NodeMap.subdivideEdgeSeq]
  | cons v rest ih =>
    simp only [NodeMap.subdivideEdgeSeq, ih, NodeMap.subdivideEdge, Map.subdivideEdge,
      List.length_cons]
    omega

theorem subdivideEdgeList_F (M : NodeMap) (x : Fin M.F) (vs : List ℕ) :
    (M.subdivideEdgeList x vs).F = M.F + 4 * vs.length := by
  simp [NodeMap.subdivideEdgeList, subdivideEdgeSeq_F]

theorem subSeqEmb_val (M : NodeMap) (x : Fin M.F) (vs : List ℕ) (z : Fin M.F) :
    (M.subSeqEmb x vs z).1 = z.1 := by
  induction vs generalizing M with
  | nil => rfl
  | cons v rest ih =>
    simp only [NodeMap.subSeqEmb, ih]
    rfl

theorem subListEmb_val (M : NodeMap) (x : Fin M.F) (vs : List ℕ) (z : Fin M.F) :
    (M.subListEmb x vs z).1 = z.1 :=
  subSeqEmb_val M x vs.reverse z

theorem subEdgesDet_F (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ)) :
    (subEdgesDet M0 edges).1.F = M0.F + 4 * (edges.flatMap Prod.snd).length := by
  induction edges using List.reverseRecOn with
  | nil => simp [subEdgesDet]
  | append_singleton es p ih =>
    simp only [subEdgesDet, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append] at ih ⊢
    rw [subdivideEdgeList_F, ih]
    omega

theorem subEdgesDet_emb_val (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ)) (z : Fin M0.F) :
    ((subEdgesDet M0 edges).2 z).1 = z.1 := by
  induction edges using List.reverseRecOn with
  | nil => rfl
  | append_singleton es p ih =>
    unfold subEdgesDet at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (subListEmb_val _ _ _ _).trans ih

end

/-! ## 2. The Five Deterministic Band Skeletons -/

@[expose] public section

/-- Base `t1` tables of the five band skeletons (`planar`, `crosscap`, `handle`,
`letterRing4`, `letterRing8`). -/
def planarBaseT1 : List ℕ :=
  [13, 4, 23, 18, 1, 8, 16, 17, 5, 12, 19, 22, 9, 0, 20, 21, 6, 7, 3, 10, 14, 15, 11, 2]
def crosscapBaseT1 : List ℕ :=
  [13, 4, 23, 18, 1, 8, 16, 20, 5, 12, 22, 19, 9, 0, 17, 21, 6, 14, 3, 11, 7, 15, 10, 2]
def handleBaseT1 : List ℕ :=
  [29, 4, 39, 34, 1, 8, 32, 45, 5, 12, 47, 42, 9, 16, 40, 33, 13, 20, 35, 38, 17, 24, 36, 41,
   21, 28, 43, 46, 25, 0, 44, 37, 6, 15, 3, 18, 22, 31, 19, 2, 14, 23, 11, 26, 30, 7, 27, 10]
def letterRing4BaseT1 : List ℕ :=
  [13, 4, 32, 38, 1, 8, 36, 42, 5, 12, 40, 46, 9, 0, 44, 34, 29, 20, 33, 39, 17, 24, 37, 43,
   21, 28, 41, 47, 25, 16, 45, 35, 2, 18, 15, 31, 6, 22, 3, 19, 10, 26, 7, 23, 14, 30, 11, 27]
def letterRing8BaseT1 : List ℕ :=
  [29, 4, 64, 70, 1, 8, 68, 74, 5, 12, 72, 78, 9, 16, 76, 82, 13, 20, 80, 86, 17, 24, 84, 90,
   21, 28, 88, 94, 25, 0, 92, 66, 61, 36, 65, 71, 33, 40, 69, 75, 37, 44, 73, 79, 41, 48, 77,
   83, 45, 52, 81, 87, 49, 56, 85, 91, 53, 60, 89, 95, 57, 32, 93, 67, 2, 34, 31, 63, 6, 38,
   3, 35, 10, 42, 7, 39, 14, 46, 11, 43, 18, 50, 15, 47, 22, 54, 19, 51, 26, 58, 23, 55, 30,
   62, 27, 59]

/-- Vertex-class tables of the five band skeletons, mapping each base flag to its corner index. -/
def planarBaseVCls : List ℕ :=
  [0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 1, 2, 1, 2, 3, 0, 3, 0]
def crosscapBaseVCls : List ℕ :=
  [0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 1, 3, 1, 3, 2, 0, 2, 0]
def handleBaseVCls : List ℕ :=
  [0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 6, 5, 6,
   6, 7, 6, 7, 7, 0, 7, 0, 1, 4, 1, 4, 5, 0, 5, 0, 3, 6, 3, 6, 7, 2, 7, 2]
def letterRing4BaseVCls : List ℕ :=
  [0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 4, 5, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 7, 4,
   7, 4, 0, 4, 0, 4, 1, 5, 1, 5, 2, 6, 2, 6, 3, 7, 3, 7]
def letterRing8BaseVCls : List ℕ :=
  [0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 7, 0,
   7, 0, 8, 9, 8, 9, 9, 10, 9, 10, 10, 11, 10, 11, 11, 12, 11, 12, 12, 13, 12, 13, 13, 14, 13,
   14, 14, 15, 14, 15, 15, 8, 15, 8, 0, 8, 0, 8, 1, 9, 1, 9, 2, 10, 2, 10, 3, 11, 3, 11, 4,
   12, 4, 12, 5, 13, 5, 13, 6, 14, 6, 14, 7, 15, 7, 15]

/-- Build the canonical edge-subdivision list `[(0, l₀), (4, l₁), ...]` for `M0` from `edgeLabs`. -/
def mkEdgeSubList (M0 : NodeMap) (edgeLabs : List (List ℕ))
    (h : 4 * edgeLabs.length ≤ M0.F) : List (Fin M0.F × List ℕ) :=
  List.ofFn fun i : Fin edgeLabs.length => (⟨4 * i.1, by have := i.2; omega⟩, edgeLabs[i])

/-- Unified deterministic band skeleton builder: labels `baseMap` with `corners` via `vCls` and
subdivides edges `0, 4, 8, ...` by `edgeLabs`. -/
def mkBandSkelDet (baseMap : Map) (vCls corners : List ℕ) (edgeLabs : List (List ℕ))
    (h : 4 * edgeLabs.length ≤ baseMap.F) : NodeMap :=
  (subEdgesDet (mkBaseNodeMapDet baseMap vCls corners)
    (mkEdgeSubList (mkBaseNodeMapDet baseMap vCls corners) edgeLabs h)).1

/-- Deterministic planar band skeleton (`AA^R`), matching `planarBandSkeleton_full`. -/
def planarBandSkelDet (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ) : NodeMap :=
  mkBandSkelDet planarBaseMap planarBaseVCls [c0, c1, c2, c3]
    [inX, inG1, inY, inG2, inR, inL] (by simp)

/-- Deterministic crosscap band skeleton (`AA`), matching `crosscapBandSkeleton_full`. -/
def crosscapBandSkelDet (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ) : NodeMap :=
  mkBandSkelDet crosscapBaseMap crosscapBaseVCls [c0, c1, c2, c3]
    [inX, inG1, inY, inG2, inR, inL] (by simp)

/-- Deterministic handle band skeleton (`ABA^R B^R`), matching `handleBandSkeleton_full`. -/
def handleBandSkelDet (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (inX1 inG1 inX2 inG2 inY1 inG3 inY2 inG4 inR1 inL1 inR2 inL2 : List ℕ) : NodeMap :=
  mkBandSkelDet handleBaseMap handleBaseVCls [c0, c1, c2, c3, c4, c5, c6, c7]
    [inX1, inG1, inX2, inG2, inY1, inG3, inY2, inG4, inR1, inL1, inR2, inL2] (by simp)

/-- Deterministic 4-gon prism cycle skeleton, matching `letterRing4Skeleton`. -/
def letterRing4SkelDet (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3 : List ℕ) : NodeMap :=
  mkBandSkelDet letterRing4BaseMap letterRing4BaseVCls [a0, a1, a2, a3, b0, b1, b2, b3]
    [inI0, inI1, inI2, inI3, inO0, inO1, inO2, inO3, inR0, inR1, inR2, inR3] (by simp)

/-- Deterministic 8-gon prism cycle skeleton, matching `letterRing8Skeleton`. -/
def letterRing8SkelDet (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7
     inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7
     inR0 inR1 inR2 inR3 inR4 inR5 inR6 inR7 : List ℕ) : NodeMap :=
  mkBandSkelDet letterRing8BaseMap letterRing8BaseVCls
    [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
    [inI0, inI1, inI2, inI3, inI4, inI5, inI6, inI7,
     inO0, inO1, inO2, inO3, inO4, inO5, inO6, inO7,
     inR0, inR1, inR2, inR3, inR4, inR5, inR6, inR7] (by simp)

end

section SkeletonSpecs

private lemma mkBaseNodeMapDet_eq (M : Map) {K : ℕ} (vCls : Fin M.F → Fin K)
    (vClsL : List ℕ) (hv : ∀ z : Fin M.F, vClsL.getD z.1 0 = (vCls z).1)
    (cornersL : List ℕ) (hK : cornersL.length = K) :
    mkBaseNodeMapDet M vClsL cornersL =
      mkBaseNodeMap M vCls (fun i => cornersL[i.1]'(hK.symm ▸ i.2)) := by
  cases M with | mk F t0 t1 t2 =>
  simp only [mkBaseNodeMapDet, mkBaseNodeMap]
  congr 1
  funext z
  rw [hv z, List.getD_eq_getElem _ _ (hK.symm ▸ (vCls z).2)]

public section

/-- **Deterministic planar band skeleton theorem:** `planarBandSkelDet` satisfies every clause of
`planarBandSkeleton_full` (`Nest/BandSurface.lean`), with base face flags `0, 2, 16, 20`
preserved verbatim. -/
theorem planarBandSkelDet_spec (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ)
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup) :
    let B := planarBandSkelDet c0 c1 c2 c3 inX inG1 inY inG2 inR inL
    ∃ (f_outer f_rect f_open₁ f_open₂ : Fin B.F),
      f_outer.1 = 0 ∧ f_rect.1 = 2 ∧ f_open₁.1 = 16 ∧ f_open₂.1 = 20 ∧
      B.IsValid ∧ B.eulerChar = 2 ∧ B.IsOrientable ∧
      (∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL) ∧
      B.IsSimpleFace f_outer ∧ B.IsSimpleFace f_rect ∧
      B.IsSimpleFace f_open₁ ∧ B.IsSimpleFace f_open₂ ∧
      ¬ B.SameFace f_outer f_rect ∧ ¬ B.SameFace f_outer f_open₁ ∧ ¬ B.SameFace f_outer f_open₂ ∧
      ¬ B.SameFace f_rect f_open₁ ∧ ¬ B.SameFace f_rect f_open₂ ∧ ¬ B.SameFace f_open₁ f_open₂ ∧
      (∀ z₁ z₂, B.SameFace f_open₁ z₁ → B.SameFace f_open₂ z₂ → ¬ B.SameVertex z₁ z₂) ∧
      B.faceLabs f_outer = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some ∧
      B.faceLabs f_rect = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some ∧
      B.faceLabs f_open₁ = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some ∧
      B.faceLabs f_open₂ = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some ∧
      (∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect z ∨ B.SameFace f_open₁ z ∨ B.SameFace f_open₂ z) := by
  let cornersL : List ℕ := [c0, c1, c2, c3]
  let restL : List ℕ := inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 4 → ℕ := fun i => cornersL[i.1]
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 24, planarBaseVCls.getD z.1 0 = (pVCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet planarBaseMap planarBaseVCls cornersL =
      mkBaseNodeMap planarBaseMap pVCls corners :=
    mkBaseNodeMapDet_eq planarBaseMap pVCls planarBaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet planarBaseMap planarBaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet planarBaseMap planarBaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid planarBaseMap_isClosed pVCls planarBaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    rw [show M0 = mkBaseNodeMap planarBaseMap pVCls corners from hM0_eq]
    intro v; constructor
    · rintro ⟨z, hz⟩; simp only [Option.some.injEq] at hz; rw [← hz]; exact List.getElem_mem (pVCls z).2
    · intro hv; simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 24), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 24), inX), ((⟨4, by decide⟩ : Fin 24), inG1),
     ((⟨8, by decide⟩ : Fin 24), inY), ((⟨12, by decide⟩ : Fin 24), inG2),
     ((⟨16, by decide⟩ : Fin 24), inR), ((⟨20, by decide⟩ : Fin 24), inL)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := fun i => by fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hflags : ∀ a b : Fin 6, a ≠ b →
        let fa : Fin 24 := ⟨4 * a.1, by have := a.2; omega⟩
        let fb : Fin 24 := ⟨4 * b.1, by have := b.2; omega⟩
        fa ≠ fb ∧ fa ≠ planarBaseMap.t0 fb ∧ fa ≠ planarBaseMap.t2 fb ∧ fa ≠ planarBaseMap.t0 (planarBaseMap.t2 fb) := by decide
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 6 at this; omega⟩ : Fin 24) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 6 at this; omega⟩ : Fin 24) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact hflags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  have hM0_disj : ∀ z₁ z₂, M0.SameFace (⟨16, by decide⟩ : Fin 24) z₁ → M0.SameFace (⟨20, by decide⟩ : Fin 24) z₂ → ¬ M0.SameVertex z₁ z₂ := by
    intro z₁ z₂ h1 h2 hv
    have hchk : ∀ a b : Fin 24, pFCls ⟨16, by decide⟩ = pFCls a → pFCls ⟨20, by decide⟩ = pFCls b → pVCls a ≠ pVCls b := by decide
    exact hchk z₁ z₂ (planarBaseMap_fStep_quot.2 _ _ |>.mp h1) (planarBaseMap_fStep_quot.2 _ _ |>.mp h2)
      (planarBaseMap_vStep_quot.2 _ _ |>.mp hv)
  have hno_shared : ∀ p ∈ edges,
      ¬ (M0.SameFace (⟨16, by decide⟩ : Fin 24) p.1 ∧ M0.SameFace (⟨20, by decide⟩ : Fin 24) (M0.t2 p.1)) ∧
      ¬ (M0.SameFace (⟨20, by decide⟩ : Fin 24) p.1 ∧ M0.SameFace (⟨16, by decide⟩ : Fin 24) (M0.t2 p.1)) := by
    have hchk : ∀ a : Fin 6,
        let f : Fin 24 := ⟨4 * a.1, by have := a.2; omega⟩
        ¬ (pFCls ⟨16, by decide⟩ = pFCls f ∧ pFCls ⟨20, by decide⟩ = pFCls (planarBaseMap.t2 f)) ∧
        ¬ (pFCls ⟨20, by decide⟩ = pFCls f ∧ pFCls ⟨16, by decide⟩ = pFCls (planarBaseMap.t2 f)) := by decide
    intro p hp; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk6 : k < 6 := hk
    have h := hchk ⟨k, hk6⟩
    have hpk : edges[k].1 = (⟨4 * k, by omega⟩ : Fin 24) := Fin.ext (hidx_e ⟨k, hk⟩)
    rw [hpk]
    exact ⟨fun ⟨h1, h2⟩ => h.1 ⟨planarBaseMap_fStep_quot.2 _ _ |>.mp h1, planarBaseMap_fStep_quot.2 _ _ |>.mp h2⟩,
           fun ⟨h1, h2⟩ => h.2 ⟨planarBaseMap_fStep_quot.2 _ _ |>.mp h1, planarBaseMap_fStep_quot.2 _ _ |>.mp h2⟩⟩
  obtain ⟨hV, hχ, ho, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  have hdisj := subEdgesUpTo_faces_vertexDisjoint M0 hM0 edges (⟨16, by decide⟩ : Fin 24) (⟨20, by decide⟩ : Fin 24) hnd_e hfr_e hdisj_e hM0_disj hno_shared
  obtain ⟨hS0_0, hS0_2, hS0_16, hS0_20, hfl0_0, hfl0_2, hfl0_16, hfl0_20⟩ := planarBaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 24) hS0_0
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 24) hS0_2
  obtain ⟨hS_16, hL_16⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨16, by decide⟩ : Fin 24) hS0_16
  obtain ⟨hS_20, hL_20⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨20, by decide⟩ : Fin 24) hS0_20
  have ht0_div : ∀ z : Fin 24, (planarBaseMap.t0 z).1 / 4 = z.1 / 4 := by decide
  have ht2_div : ∀ z : Fin 24, (planarBaseMap.t2 z).1 / 4 = z.1 / 4 := by decide
  have ht0_v : ∀ z : Fin 24, z.1 % 4 = 0 → (planarBaseMap.t0 z).1 = z.1 + 1 := by decide
  have ht2_v : ∀ z : Fin 24, z.1 % 4 = 0 → (planarBaseMap.t2 z).1 = z.1 + 2 := by decide
  have ht02_v : ∀ z : Fin 24, z.1 % 4 = 0 → (planarBaseMap.t0 (planarBaseMap.t2 z)).1 = z.1 + 3 := by decide
  have hedges_eq : mkEdgeSubList M0 [inX, inG1, inY, inG2, inR, inL] (by simp [M0]) = edges := rfl
  intro B
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := by
    change (subEdgesDet M0 (mkEdgeSubList M0 _ _)).1 = _
    rw [hedges_eq]; rfl
  revert hB_eq
  clear_value B
  rintro rfl
  have hM0lab : ∀ z : Fin 24, M0.lab z = some (cornersL.getD (planarBaseVCls.getD z.1 0) 0) :=
    fun _ => rfl
  refine ⟨(subEdgesUpTo M0 edges).2 (⟨0, by decide⟩ : Fin 24), (subEdgesUpTo M0 edges).2 (⟨2, by decide⟩ : Fin 24),
    (subEdgesUpTo M0 edges).2 (⟨16, by decide⟩ : Fin 24), (subEdgesUpTo M0 edges).2 (⟨20, by decide⟩ : Fin 24),
    subEdgesDet_emb_val M0 edges _, subEdgesDet_emb_val M0 edges _,
    subEdgesDet_emb_val M0 edges _, subEdgesDet_emb_val M0 edges _,
    hV, hχ.trans planarBaseMap_eulerChar, ho.mpr planarBaseMap_isOrientable,
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    hS_0, hS_2, hS_16, hS_20,
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨22, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_16, hfl0_16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨7, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_20, hfl0_20]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨15, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · intro z
    obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    have h4 : ∀ w : Fin 24, pFCls w = pFCls ⟨0, by decide⟩ ∨ pFCls w = pFCls ⟨2, by decide⟩ ∨
        pFCls w = pFCls ⟨16, by decide⟩ ∨ pFCls w = pFCls ⟨20, by decide⟩ := by decide
    rcases h4 u with h | h | h | h
    · exact Or.inl (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)
    · exact Or.inr (Or.inl (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))
    · exact Or.inr (Or.inr (Or.inl (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))
    · exact Or.inr (Or.inr (Or.inr (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))

/-- **Deterministic crosscap band skeleton theorem:** `crosscapBandSkelDet` satisfies every clause
of `crosscapBandSkeleton_full` (`Nest/BandSurface.lean`), with base face flags `0, 2, 16`. -/
theorem crosscapBandSkelDet_spec (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ)
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup) :
    let B := crosscapBandSkelDet c0 c1 c2 c3 inX inG1 inY inG2 inR inL
    ∃ (f_outer f_rect f_open : Fin B.F),
      f_outer.1 = 0 ∧ f_rect.1 = 2 ∧ f_open.1 = 16 ∧
      B.IsValid ∧ B.eulerChar = 1 ∧ ¬ B.IsOrientable ∧
      (∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL) ∧
      B.IsSimpleFace f_outer ∧ B.IsSimpleFace f_rect ∧ B.IsSimpleFace f_open ∧
      ¬ B.SameFace f_outer f_rect ∧ ¬ B.SameFace f_outer f_open ∧ ¬ B.SameFace f_rect f_open ∧
      B.faceLabs f_outer = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some ∧
      B.faceLabs f_rect = ([c0] ++ inX ++ [c1] ++ inR ++ [c3] ++ inY.reverse ++ [c2] ++ inL).map some ∧
      B.faceLabs f_open = ([c1] ++ inR ++ [c3] ++ inG2 ++ [c0] ++ inL.reverse ++ [c2] ++ inG1.reverse).map some ∧
      (∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect z ∨ B.SameFace f_open z) := by
  let cornersL : List ℕ := [c0, c1, c2, c3]
  let restL : List ℕ := inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 4 → ℕ := fun i => cornersL[i.1]
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 24, crosscapBaseVCls.getD z.1 0 = (cVCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet crosscapBaseMap crosscapBaseVCls cornersL =
      mkBaseNodeMap crosscapBaseMap cVCls corners :=
    mkBaseNodeMapDet_eq crosscapBaseMap cVCls crosscapBaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet crosscapBaseMap crosscapBaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet crosscapBaseMap crosscapBaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid crosscapBaseMap_isClosed cVCls crosscapBaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    rw [show M0 = mkBaseNodeMap crosscapBaseMap cVCls corners from hM0_eq]
    intro v; constructor
    · rintro ⟨z, hz⟩; simp only [Option.some.injEq] at hz; rw [← hz]; exact List.getElem_mem (cVCls z).2
    · intro hv; simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 24), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 24), inX), ((⟨4, by decide⟩ : Fin 24), inG1),
     ((⟨8, by decide⟩ : Fin 24), inY), ((⟨12, by decide⟩ : Fin 24), inG2),
     ((⟨16, by decide⟩ : Fin 24), inR), ((⟨20, by decide⟩ : Fin 24), inL)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := fun i => by fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hflags : ∀ a b : Fin 6, a ≠ b →
        let fa : Fin 24 := ⟨4 * a.1, by have := a.2; omega⟩
        let fb : Fin 24 := ⟨4 * b.1, by have := b.2; omega⟩
        fa ≠ fb ∧ fa ≠ crosscapBaseMap.t0 fb ∧ fa ≠ crosscapBaseMap.t2 fb ∧ fa ≠ crosscapBaseMap.t0 (crosscapBaseMap.t2 fb) := by decide
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 6 at this; omega⟩ : Fin 24) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 6 at this; omega⟩ : Fin 24) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact hflags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, ho, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_2, hS0_16, hfl0_0, hfl0_2, hfl0_16⟩ := crosscapBaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 24) hS0_0
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 24) hS0_2
  obtain ⟨hS_16, hL_16⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨16, by decide⟩ : Fin 24) hS0_16
  have ht0_div : ∀ z : Fin 24, (crosscapBaseMap.t0 z).1 / 4 = z.1 / 4 := by decide
  have ht2_div : ∀ z : Fin 24, (crosscapBaseMap.t2 z).1 / 4 = z.1 / 4 := by decide
  have ht0_v : ∀ z : Fin 24, z.1 % 4 = 0 → (crosscapBaseMap.t0 z).1 = z.1 + 1 := by decide
  have ht2_v : ∀ z : Fin 24, z.1 % 4 = 0 → (crosscapBaseMap.t2 z).1 = z.1 + 2 := by decide
  have ht02_v : ∀ z : Fin 24, z.1 % 4 = 0 → (crosscapBaseMap.t0 (crosscapBaseMap.t2 z)).1 = z.1 + 3 := by decide
  have hedges_eq : mkEdgeSubList M0 [inX, inG1, inY, inG2, inR, inL] (by simp [M0]) = edges := rfl
  intro B
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := by
    change (subEdgesDet M0 (mkEdgeSubList M0 _ _)).1 = _
    rw [hedges_eq]; rfl
  revert hB_eq
  clear_value B
  rintro rfl
  have hM0lab : ∀ z : Fin 24, M0.lab z = some (cornersL.getD (crosscapBaseVCls.getD z.1 0) 0) :=
    fun _ => rfl
  refine ⟨(subEdgesUpTo M0 edges).2 (⟨0, by decide⟩ : Fin 24), (subEdgesUpTo M0 edges).2 (⟨2, by decide⟩ : Fin 24),
    (subEdgesUpTo M0 edges).2 (⟨16, by decide⟩ : Fin 24),
    subEdgesDet_emb_val M0 edges _, subEdgesDet_emb_val M0 edges _, subEdgesDet_emb_val M0 edges _,
    hV, hχ.trans crosscapBaseMap_eulerChar, fun h => crosscapBaseMap_not_isOrientable (ho.mp h),
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    hS_0, hS_2, hS_16,
    fun h => absurd (crosscapBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (crosscapBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (crosscapBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    ?_, ?_, ?_, ?_⟩
  · rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨11, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨22, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_16, hfl0_16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨14, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨21, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨7, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · intro z
    obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    have h3 : ∀ w : Fin 24, cFCls w = cFCls ⟨0, by decide⟩ ∨ cFCls w = cFCls ⟨2, by decide⟩ ∨
        cFCls w = cFCls ⟨16, by decide⟩ := by decide
    rcases h3 u with h | h | h
    · exact Or.inl (((hSF _ _).mpr (crosscapBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)
    · exact Or.inr (Or.inl (((hSF _ _).mpr (crosscapBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))
    · exact Or.inr (Or.inr (((hSF _ _).mpr (crosscapBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))

/-- **Deterministic handle band skeleton theorem:** `handleBandSkelDet` satisfies every clause of
`handleBandSkeleton_full` (`Nest/BandSurface.lean`), with base face flags `0, 2, 10, 32`. -/
theorem handleBandSkelDet_spec (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (inX1 inG1 inX2 inG2 inY1 inG3 inY2 inG4 inR1 inL1 inR2 inL2 : List ℕ)
    (hnd : ([c0, c1, c2, c3, c4, c5, c6, c7] ++
      inX1 ++ inG1 ++ inX2 ++ inG2 ++ inY1 ++ inG3 ++ inY2 ++ inG4 ++
      inR1 ++ inL1 ++ inR2 ++ inL2).Nodup) :
    let B := handleBandSkelDet c0 c1 c2 c3 c4 c5 c6 c7
      inX1 inG1 inX2 inG2 inY1 inG3 inY2 inG4 inR1 inL1 inR2 inL2
    ∃ (f_outer f_rect₁ f_rect₂ f_open : Fin B.F),
      f_outer.1 = 0 ∧ f_rect₁.1 = 2 ∧ f_rect₂.1 = 10 ∧ f_open.1 = 32 ∧
      B.IsValid ∧ B.eulerChar = 0 ∧ B.IsOrientable ∧
      (∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3, c4, c5, c6, c7] ++
        inX1 ++ inG1 ++ inX2 ++ inG2 ++ inY1 ++ inG3 ++ inY2 ++ inG4 ++
        inR1 ++ inL1 ++ inR2 ++ inL2) ∧
      B.IsSimpleFace f_outer ∧ B.IsSimpleFace f_rect₁ ∧ B.IsSimpleFace f_rect₂ ∧ B.IsSimpleFace f_open ∧
      ¬ B.SameFace f_outer f_rect₁ ∧ ¬ B.SameFace f_outer f_rect₂ ∧ ¬ B.SameFace f_outer f_open ∧
      ¬ B.SameFace f_rect₁ f_rect₂ ∧ ¬ B.SameFace f_rect₁ f_open ∧ ¬ B.SameFace f_rect₂ f_open ∧
      B.faceLabs f_outer =
        ([c0] ++ inX1 ++ [c1] ++ inG1 ++ [c2] ++ inX2 ++ [c3] ++ inG2 ++
         [c4] ++ inY1 ++ [c5] ++ inG3 ++ [c6] ++ inY2 ++ [c7] ++ inG4).map some ∧
      B.faceLabs f_rect₁ = ([c0] ++ inX1 ++ [c1] ++ inR1 ++ [c4] ++ inY1 ++ [c5] ++ inL1).map some ∧
      B.faceLabs f_rect₂ = ([c2] ++ inX2 ++ [c3] ++ inR2 ++ [c6] ++ inY2 ++ [c7] ++ inL2).map some ∧
      B.faceLabs f_open =
        ([c1] ++ inR1 ++ [c4] ++ inG2.reverse ++ [c3] ++ inR2 ++ [c6] ++ inG3.reverse ++
         [c5] ++ inL1 ++ [c0] ++ inG4.reverse ++ [c7] ++ inL2 ++ [c2] ++ inG1.reverse).map some ∧
      (∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect₁ z ∨ B.SameFace f_rect₂ z ∨ B.SameFace f_open z) := by
  let cornersL : List ℕ := [c0, c1, c2, c3, c4, c5, c6, c7]
  let restL : List ℕ := inX1 ++ inG1 ++ inX2 ++ inG2 ++ inY1 ++ inG3 ++ inY2 ++ inG4 ++ inR1 ++ inL1 ++ inR2 ++ inL2
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 8 → ℕ := fun i => cornersL[i.1]
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 48, handleBaseVCls.getD z.1 0 = (hVCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet handleBaseMap handleBaseVCls cornersL =
      mkBaseNodeMap handleBaseMap hVCls corners :=
    mkBaseNodeMapDet_eq handleBaseMap hVCls handleBaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet handleBaseMap handleBaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet handleBaseMap handleBaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid handleBaseMap_isClosed hVCls handleBaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    rw [show M0 = mkBaseNodeMap handleBaseMap hVCls corners from hM0_eq]
    intro v; constructor
    · rintro ⟨z, hz⟩; simp only [Option.some.injEq] at hz; rw [← hz]; exact List.getElem_mem (hVCls z).2
    · intro hv; simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨13, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨17, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨21, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨25, by decide⟩ : Fin 48), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 48), inX1), ((⟨4, by decide⟩ : Fin 48), inG1),
     ((⟨8, by decide⟩ : Fin 48), inX2), ((⟨12, by decide⟩ : Fin 48), inG2),
     ((⟨16, by decide⟩ : Fin 48), inY1), ((⟨20, by decide⟩ : Fin 48), inG3),
     ((⟨24, by decide⟩ : Fin 48), inY2), ((⟨28, by decide⟩ : Fin 48), inG4),
     ((⟨32, by decide⟩ : Fin 48), inR1), ((⟨36, by decide⟩ : Fin 48), inL1),
     ((⟨40, by decide⟩ : Fin 48), inR2), ((⟨44, by decide⟩ : Fin 48), inL2)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := fun i => by fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hflags : ∀ a b : Fin 12, a ≠ b →
        let fa : Fin 48 := ⟨4 * a.1, by have := a.2; omega⟩
        let fb : Fin 48 := ⟨4 * b.1, by have := b.2; omega⟩
        fa ≠ fb ∧ fa ≠ handleBaseMap.t0 fb ∧ fa ≠ handleBaseMap.t2 fb ∧ fa ≠ handleBaseMap.t0 (handleBaseMap.t2 fb) := by decide
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 12 at this; omega⟩ : Fin 48) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 12 at this; omega⟩ : Fin 48) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact hflags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, ho, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_2, hS0_10, hS0_32, hfl0_0, hfl0_2, hfl0_10, hfl0_32⟩ := handleBaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 48) hS0_0
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 48) hS0_2
  obtain ⟨hS_10, hL_10⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨10, by decide⟩ : Fin 48) hS0_10
  obtain ⟨hS_32, hL_32⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨32, by decide⟩ : Fin 48) hS0_32
  have ht0_div : ∀ z : Fin 48, (handleBaseMap.t0 z).1 / 4 = z.1 / 4 := by decide
  have ht2_div : ∀ z : Fin 48, (handleBaseMap.t2 z).1 / 4 = z.1 / 4 := by decide
  have ht0_v : ∀ z : Fin 48, z.1 % 4 = 0 → (handleBaseMap.t0 z).1 = z.1 + 1 := by decide
  have ht2_v : ∀ z : Fin 48, z.1 % 4 = 0 → (handleBaseMap.t2 z).1 = z.1 + 2 := by decide
  have ht02_v : ∀ z : Fin 48, z.1 % 4 = 0 → (handleBaseMap.t0 (handleBaseMap.t2 z)).1 = z.1 + 3 := by decide
  have hedges_eq : mkEdgeSubList M0 [inX1, inG1, inX2, inG2, inY1, inG3, inY2, inG4, inR1, inL1, inR2, inL2] (by simp [M0]) = edges := rfl
  intro B
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := by
    change (subEdgesDet M0 (mkEdgeSubList M0 _ _)).1 = _
    rw [hedges_eq]; rfl
  revert hB_eq
  clear_value B
  rintro rfl
  have hM0lab : ∀ z : Fin 48, M0.lab z = some (cornersL.getD (handleBaseVCls.getD z.1 0) 0) :=
    fun _ => rfl
  refine ⟨(subEdgesUpTo M0 edges).2 (⟨0, by decide⟩ : Fin 48), (subEdgesUpTo M0 edges).2 (⟨2, by decide⟩ : Fin 48),
    (subEdgesUpTo M0 edges).2 (⟨10, by decide⟩ : Fin 48), (subEdgesUpTo M0 edges).2 (⟨32, by decide⟩ : Fin 48),
    subEdgesDet_emb_val M0 edges _, subEdgesDet_emb_val M0 edges _,
    subEdgesDet_emb_val M0 edges _, subEdgesDet_emb_val M0 edges _,
    hV, hχ.trans handleBaseMap_eulerChar, ho.mpr handleBaseMap_isOrientable,
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    hS_0, hS_2, hS_10, hS_32,
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 48) 0 (by show 0 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 48) 1 (by show 1 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 48) 2 (by show 2 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 48) 3 (by show 3 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 48) 4 (by show 4 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 48) 5 (by show 5 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨24, by decide⟩ : Fin 48) 6 (by show 6 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨28, by decide⟩ : Fin 48) 7 (by show 7 < 12; decide) (Or.inl rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 48) 0 (by show 0 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨34, by decide⟩ : Fin 48) 8 (by show 8 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 48) 4 (by show 4 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨38, by decide⟩ : Fin 48) 9 (by show 9 < 12; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_10, hfl0_10]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 48) 2 (by show 2 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨42, by decide⟩ : Fin 48) 10 (by show 10 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨26, by decide⟩ : Fin 48) 6 (by show 6 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨46, by decide⟩ : Fin 48) 11 (by show 11 < 12; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hL_32, hfl0_32]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨32, by decide⟩ : Fin 48) 8 (by show 8 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨15, by decide⟩ : Fin 48) 3 (by show 3 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨40, by decide⟩ : Fin 48) 10 (by show 10 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨23, by decide⟩ : Fin 48) 5 (by show 5 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨36, by decide⟩ : Fin 48) 9 (by show 9 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨31, by decide⟩ : Fin 48) 7 (by show 7 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨44, by decide⟩ : Fin 48) 11 (by show 11 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨7, by decide⟩ : Fin 48) 1 (by show 1 < 12; decide) (Or.inr rfl)]
    simp only [hM0lab, edges, List.getElem_cons_zero, List.getElem_cons_succ, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · intro z
    obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    have h4 : ∀ w : Fin 48, hFCls w = hFCls ⟨0, by decide⟩ ∨ hFCls w = hFCls ⟨2, by decide⟩ ∨
        hFCls w = hFCls ⟨10, by decide⟩ ∨ hFCls w = hFCls ⟨32, by decide⟩ := by decide
    rcases h4 u with h | h | h | h
    · exact Or.inl (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)
    · exact Or.inr (Or.inl (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))
    · exact Or.inr (Or.inr (Or.inl (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))
    · exact Or.inr (Or.inr (Or.inr (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))

end

end SkeletonSpecs

end MinorDecomp
