module

public import MinorDecomp.Society.DiskRotEdit
public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Planarity.Spec
import Mathlib.Tactic.IntervalCases
import MinorDecomp.Wram.FastArithHook

/-!
# Small-boundary renditions, incidence bridge, and batch `PosRot` expansion

This file provides three foundational ingredients shared by the linear-time word-RAM algorithms for
**Lemma 8.3 (`Disk`)** and **Lemma 8.1 (`Cylinder`)** (Section 8 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)):

1. **Incidence-array bridge (`wram_incAssn_eq_planarity`):** for every simple graph `G`, the
   incidence arrays built by `MinorDecomp.Wram.incBuild` (`Wram.incAssn`) are definitionally equal
   to the input arrays expected by `MinorDecomp.Planarity.planaritySpec` (`Planarity.incArrays`).
2. **Small-boundary disk renditions (`smallDiskRendition`, `|Ω| ≤ 3`):** explicit 8-flag digon
   (`|Ω| ≤ 2`) and 12-flag 3-cycle (`|Ω| = 3`) sphere `PosRot`s giving a single-cell ordinary
   rendition on `B = Ω`, with proofs of `DiskBagGuarantees` and `DiskResult`.
3. **Batch surface-preserving expansion on `PosRot` (`addParallelSeq` and `addLoopSeq`):**
   iterated `PosRot.addParallel` and `PosRot.addLoopAfter`, proving sphere preservation, exact face
   tracking (old faces, pairwise-disjoint digons, pairwise-disjoint monogons, and loop buffers),
   and closed-form single-pass `flatMap` formulas for `rot` matching the linear-time word-RAM
   batch emitter.
-/

namespace MinorDecomp

open Planarity WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Equivalence of `Wram.incAssn` and `Planarity.incArrays` for simple graphs -/

private theorem zipIdx_eq_range_map {α : Type*} (l : List α) (d : α) :
    l.zipIdx = (List.range l.length).map fun j => (l.getD j d, j) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < l.length := by simpa using hi
  simp only [List.getElem_zipIdx, Nat.zero_add, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi']

private theorem wram_inc_aux (u : ℕ) (l : List ((ℕ × ℕ) × ℕ))
    (hnl : ∀ p ∈ l, p.1.1 ≠ p.1.2) :
    ((l.flatMap fun p => [(p.1.1, p.1.2, p.2), (p.1.2, p.1.1, p.2)]).filter fun t =>
      decide (t.1 = u)).map (fun t => (t.2.1, t.2.2)) =
    l.filterMap fun p =>
      if p.1.1 = u then some (p.1.2, p.2)
      else if p.1.2 = u then some (p.1.1, p.2)
      else none := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    have hne : p.1.1 ≠ p.1.2 := hnl p List.mem_cons_self
    have iht := ih (fun q hq => hnl q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.filterMap_cons]
    rw [iht]
    by_cases h1 : p.1.1 = u
    · have h2 : p.1.2 ≠ u := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : p.1.2 = u
      · simp [h1, h2]
      · simp [h1, h2]

public section

/-- For a simple graph `G`, `Wram.incidences G u` coincides list-for-list with
`Planarity.incidences G u`. -/
theorem wram_incidences_eq_planarity {G : Graph} (hG : G.IsSimple) (u : ℕ) :
    Wram.incidences G u = Planarity.incidences G u := by
  unfold Wram.incidences Wram.dirIncidences Planarity.incidences
  have hzip : G.edges.zipIdx = (List.range G.m).map fun j => (G.edges.getD j (0, 0), j) :=
    zipIdx_eq_range_map G.edges (0, 0)
  rw [hzip]
  have hnl : ∀ p ∈ (List.range G.m).map fun j => (G.edges.getD j (0, 0), j), p.1.1 ≠ p.1.2 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hjm : j < G.edges.length := List.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ hjm]
    exact hG.2.1 _ (List.getElem_mem hjm)
  have hfm := wram_inc_aux u ((List.range G.m).map fun j => (G.edges.getD j (0, 0), j)) hnl
  simpa only [List.flatMap_map, Function.comp_def] using hfm

/-- For a simple graph `G`, the separation-logic incidence assertion `Wram.incAssn o nb ed G`
produced by `Wram.incBuild` is equal to `Planarity.incArrays o nb ed G`. -/
theorem wram_incAssn_eq_planarity {G : Graph} (hG : G.IsSimple) (o nb ed : ℕ) :
    Wram.incAssn o nb ed G = Planarity.incArrays o nb ed G := by
  have hnbr : Wram.incNbrList G = Planarity.incNbrList G := by
    funext u; simp only [Wram.incNbrList, Planarity.incNbrList, wram_incidences_eq_planarity hG]
  have heid : Wram.incEidList G = Planarity.incEdgeList G := by
    funext u; simp only [Wram.incEidList, Planarity.incEdgeList, wram_incidences_eq_planarity hG]
  rw [Wram.incAssn_eq_lists, hnbr, heid]
  rfl

end

/-! ## Section 2: Small-boundary disk renditions (`|Ω| ≤ 3`) -/

@[expose] public section

/-- 8-flag sphere digon `PosRot` used for societies with `|Ω| ≤ 2`: two vertices `0, 1`, two
parallel edges `(0, 1)`, outer face `0` (corners `0, 1`), inner cell face `4` (corners `0, 1`). -/
def smallDigonRot : PosRot where
  n := 2
  m := 2
  ends := [(0, 1), (0, 1)]
  rot := [[0, 2], [3, 1]]

/-- 12-flag sphere 3-cycle `PosRot` used for societies with `|Ω| = 3`: three vertices `0, 1, 2`,
three edges `(0, 1), (1, 2), (2, 0)`, outer face `0` (corners `0, 1, 2`), inner cell face `1`
(corners `0, 1, 2`). -/
def smallTriRot : PosRot where
  n := 3
  m := 3
  ends := [(0, 1), (1, 2), (2, 0)]
  rot := [[0, 5], [2, 1], [4, 3]]

/-- Explicit single-cell vortex-free disk rendition of a society `S` with `|Ω| ≤ 3` on exact node
set `B = S.sites.toFinset`. -/
def smallDiskRendition (S : Society) : Rendition :=
  if S.sites.length ≤ 2 then
    { map := smallDigonRot.toNodeMap fun u => S.sites[u]?
      outer := 0
      cells := [{ ports := S.sites, verts := List.range S.graph.n, edges := List.range S.graph.m, face := 4 }]
      center := 0 }
  else
    { map := smallTriRot.toNodeMap fun u => S.sites[u]?
      outer := 0
      cells := [{ ports := S.sites, verts := List.range S.graph.n, edges := List.range S.graph.m, face := 1 }]
      center := 0 }

end

private theorem smallDigonRot_isValid : smallDigonRot.IsValid := by
  refine ⟨by decide, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro e he; simp [smallDigonRot] at he; rcases he with rfl; decide
  · intro u hu; dsimp [smallDigonRot] at hu; interval_cases u <;> decide
  · intro u hu d hd
    dsimp [smallDigonRot] at hu
    interval_cases u <;> (simp [smallDigonRot] at hd; rcases hd with rfl | rfl <;> decide)
  · decide

private theorem smallTriRot_isValid : smallTriRot.IsValid := by
  refine ⟨by decide, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro e he; simp [smallTriRot] at he; rcases he with rfl | rfl | rfl <;> decide
  · intro u hu; dsimp [smallTriRot] at hu; interval_cases u <;> decide
  · intro u hu d hd
    dsimp [smallTriRot] at hu
    interval_cases u <;> (simp [smallTriRot] at hd; rcases hd with rfl | rfl <;> decide)
  · decide

private theorem smallDigonRot_closed_euler :
    smallDigonRot.toMap.IsClosed ∧ smallDigonRot.toMap.eulerChar = 2 ∧
    ¬ smallDigonRot.toMap.SameFace ⟨0, by decide⟩ ⟨4, by decide⟩ := by
  have hinv : ∀ x : Fin smallDigonRot.toMap.F, smallDigonRot.toMap.t0 (smallDigonRot.toMap.t0 x) = x ∧
      smallDigonRot.toMap.t1 (smallDigonRot.toMap.t1 x) = x ∧
      smallDigonRot.toMap.t2 (smallDigonRot.toMap.t2 x) = x := fun x => by
    rcases x with ⟨x, hx⟩; dsimp [PosRot.toMap, smallDigonRot] at hx
    interval_cases x <;> exact ⟨Fin.ext (by decide +revert), Fin.ext (by decide +revert), Fin.ext (by decide +revert)⟩
  have hne : ∀ x : Fin smallDigonRot.toMap.F, smallDigonRot.toMap.t0 x ≠ x ∧ smallDigonRot.toMap.t1 x ≠ x ∧
      smallDigonRot.toMap.t2 x ≠ x := fun x => by
    rcases x with ⟨x, hx⟩; dsimp [PosRot.toMap, smallDigonRot] at hx
    interval_cases x <;> exact ⟨fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert),
      fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert),
      fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert)⟩
  have hcomm : ∀ x : Fin smallDigonRot.toMap.F, smallDigonRot.toMap.t0 (smallDigonRot.toMap.t2 x) =
      smallDigonRot.toMap.t2 (smallDigonRot.toMap.t0 x) ∧
      smallDigonRot.toMap.t0 x ≠ smallDigonRot.toMap.t2 x := fun x => by
    rcases x with ⟨x, hx⟩; dsimp [PosRot.toMap, smallDigonRot] at hx
    interval_cases x <;> exact ⟨Fin.ext (by decide +revert), fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert)⟩
  have hconn : ∀ x y : Fin 8, Relation.EqvGen smallDigonRot.toMap.step x y := by
    have h0 : ∀ x : Fin 8, Relation.EqvGen smallDigonRot.toMap.step ⟨0, by decide⟩ x := by
      have s03 : smallDigonRot.toMap.step ⟨0, by decide⟩ ⟨3, by decide⟩ := Or.inl (by decide)
      have s01 : smallDigonRot.toMap.step ⟨0, by decide⟩ ⟨1, by decide⟩ := Or.inr (Or.inr (by decide))
      have s05 : smallDigonRot.toMap.step ⟨0, by decide⟩ ⟨5, by decide⟩ := Or.inr (Or.inl (by decide))
      have s14 : smallDigonRot.toMap.step ⟨1, by decide⟩ ⟨4, by decide⟩ := Or.inr (Or.inl (by decide))
      have s32 : smallDigonRot.toMap.step ⟨3, by decide⟩ ⟨2, by decide⟩ := Or.inr (Or.inr (by decide))
      have s36 : smallDigonRot.toMap.step ⟨3, by decide⟩ ⟨6, by decide⟩ := Or.inr (Or.inl (by decide))
      have s47 : smallDigonRot.toMap.step ⟨4, by decide⟩ ⟨7, by decide⟩ := Or.inl (by decide)
      intro x; fin_cases x
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ s01
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s03) (Relation.EqvGen.rel _ _ s32)
      · exact Relation.EqvGen.rel _ _ s03
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s01) (Relation.EqvGen.rel _ _ s14)
      · exact Relation.EqvGen.rel _ _ s05
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s03) (Relation.EqvGen.rel _ _ s36)
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ s01) (Relation.EqvGen.rel _ _ s14))
          (Relation.EqvGen.rel _ _ s47)
    intro x y; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h0 x)) (h0 y)
  have hCl : smallDigonRot.toMap.IsClosed := ⟨by decide, hinv, hne, hcomm, hconn⟩
  let vCls : Fin 8 → Fin 2 := fun z => ⟨if z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 4 ∨ z.1 = 5 then 0 else 1, by split_ifs <;> decide⟩
  let eCls : Fin 8 → Fin 2 := fun z => ⟨z.1 / 4, by wr_omega⟩
  let fCls : Fin 8 → Fin 2 := fun z => ⟨if z.1 = 0 ∨ z.1 = 3 ∨ z.1 = 5 ∨ z.1 = 6 then 0 else 1, by split_ifs <;> decide⟩
  have hv_card : Nat.card (Quot smallDigonRot.toMap.vStep) = 2 := by
    let toF : Quot smallDigonRot.toMap.vStep → Fin 2 := Quot.lift vCls (by
      intro a b h; rcases h with rfl | rfl <;> revert a <;> decide)
    let ofF : Fin 2 → Quot smallDigonRot.toMap.vStep := fun i =>
      if i.1 = 0 then Quot.mk _ ⟨0, by decide⟩ else Quot.mk _ ⟨2, by decide⟩
    have hEqv : Quot smallDigonRot.toMap.vStep ≃ Fin 2 :=
      { toFun := toF, invFun := ofF
        left_inv := Quot.ind (fun z => by
          have hz : ∀ a : Fin 8, ofF (vCls a) = Quot.mk smallDigonRot.toMap.vStep a := by
            have e01 : smallDigonRot.toMap.SameVertex ⟨0, by decide⟩ ⟨1, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e05 : smallDigonRot.toMap.SameVertex ⟨0, by decide⟩ ⟨5, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e54 : smallDigonRot.toMap.SameVertex ⟨5, by decide⟩ ⟨4, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e23 : smallDigonRot.toMap.SameVertex ⟨2, by decide⟩ ⟨3, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e27 : smallDigonRot.toMap.SameVertex ⟨2, by decide⟩ ⟨7, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e76 : smallDigonRot.toMap.SameVertex ⟨7, by decide⟩ ⟨6, by decide⟩ := Quot.sound (Or.inr (by decide))
            intro a; fin_cases a
            · rfl
            · exact e01
            · rfl
            · exact e23
            · exact e05.trans e54
            · exact e05
            · exact e27.trans e76
            · exact e27
          exact hz z)
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr hEqv, Nat.card_fin]
  have he_card : Nat.card (Quot smallDigonRot.toMap.eStep) = 2 := by
    let toF : Quot smallDigonRot.toMap.eStep → Fin 2 := Quot.lift eCls (by
      intro a b h; rcases h with rfl | rfl <;> revert a <;> decide)
    let ofF : Fin 2 → Quot smallDigonRot.toMap.eStep := fun i =>
      if i.1 = 0 then Quot.mk _ ⟨0, by decide⟩ else Quot.mk _ ⟨4, by decide⟩
    have hEqv : Quot smallDigonRot.toMap.eStep ≃ Fin 2 :=
      { toFun := toF, invFun := ofF
        left_inv := Quot.ind (fun z => by
          have hz : ∀ a : Fin 8, ofF (eCls a) = Quot.mk smallDigonRot.toMap.eStep a := by
            have e01 : smallDigonRot.toMap.SameEdge ⟨0, by decide⟩ ⟨1, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e03 : smallDigonRot.toMap.SameEdge ⟨0, by decide⟩ ⟨3, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e32 : smallDigonRot.toMap.SameEdge ⟨3, by decide⟩ ⟨2, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e45 : smallDigonRot.toMap.SameEdge ⟨4, by decide⟩ ⟨5, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e47 : smallDigonRot.toMap.SameEdge ⟨4, by decide⟩ ⟨7, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e76 : smallDigonRot.toMap.SameEdge ⟨7, by decide⟩ ⟨6, by decide⟩ := Quot.sound (Or.inr (by decide))
            intro a; fin_cases a
            · rfl
            · exact e01
            · exact e03.trans e32
            · exact e03
            · rfl
            · exact e45
            · exact e47.trans e76
            · exact e47
          exact hz z)
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr hEqv, Nat.card_fin]
  have hf_inv : ∀ a b : Fin 8, smallDigonRot.toMap.fStep a b → fCls a = fCls b := by
    intro a b h; rcases h with rfl | rfl <;> revert a <;> decide
  have hf_card : Nat.card (Quot smallDigonRot.toMap.fStep) = 2 := by
    let toF : Quot smallDigonRot.toMap.fStep → Fin 2 := Quot.lift fCls hf_inv
    let ofF : Fin 2 → Quot smallDigonRot.toMap.fStep := fun i =>
      if i.1 = 0 then Quot.mk _ ⟨0, by decide⟩ else Quot.mk _ ⟨4, by decide⟩
    have hEqv : Quot smallDigonRot.toMap.fStep ≃ Fin 2 :=
      { toFun := toF, invFun := ofF
        left_inv := Quot.ind (fun z => by
          have hz : ∀ a : Fin 8, ofF (fCls a) = Quot.mk smallDigonRot.toMap.fStep a := by
            have f03 : smallDigonRot.toMap.SameFace ⟨0, by decide⟩ ⟨3, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f05 : smallDigonRot.toMap.SameFace ⟨0, by decide⟩ ⟨5, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f36 : smallDigonRot.toMap.SameFace ⟨3, by decide⟩ ⟨6, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f41 : smallDigonRot.toMap.SameFace ⟨4, by decide⟩ ⟨1, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f47 : smallDigonRot.toMap.SameFace ⟨4, by decide⟩ ⟨7, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f12 : smallDigonRot.toMap.SameFace ⟨1, by decide⟩ ⟨2, by decide⟩ := Quot.sound (Or.inl (by decide))
            intro a; fin_cases a
            · rfl
            · exact f41
            · exact f41.trans f12
            · exact f03
            · rfl
            · exact f05
            · exact f03.trans f36
            · exact f47
          exact hz z)
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr hEqv, Nat.card_fin]
  have hχ : smallDigonRot.toMap.eulerChar = 2 := by
    unfold Map.eulerChar; rw [hv_card, he_card, hf_card]; decide
  have hnsf : ¬ smallDigonRot.toMap.SameFace ⟨0, by decide⟩ ⟨4, by decide⟩ := fun h => by
    have hval := congrArg (fun q => (Quot.lift fCls hf_inv q).1) h
    simp [fCls] at hval
  exact ⟨hCl, hχ, hnsf⟩

private theorem smallTriRot_closed_euler :
    smallTriRot.toMap.IsClosed ∧ smallTriRot.toMap.eulerChar = 2 ∧
    ¬ smallTriRot.toMap.SameFace ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hinv : ∀ x : Fin smallTriRot.toMap.F, smallTriRot.toMap.t0 (smallTriRot.toMap.t0 x) = x ∧
      smallTriRot.toMap.t1 (smallTriRot.toMap.t1 x) = x ∧
      smallTriRot.toMap.t2 (smallTriRot.toMap.t2 x) = x := fun x => by
    rcases x with ⟨x, hx⟩; dsimp [PosRot.toMap, smallTriRot] at hx
    interval_cases x <;> exact ⟨Fin.ext (by decide +revert), Fin.ext (by decide +revert), Fin.ext (by decide +revert)⟩
  have hne : ∀ x : Fin smallTriRot.toMap.F, smallTriRot.toMap.t0 x ≠ x ∧ smallTriRot.toMap.t1 x ≠ x ∧
      smallTriRot.toMap.t2 x ≠ x := fun x => by
    rcases x with ⟨x, hx⟩; dsimp [PosRot.toMap, smallTriRot] at hx
    interval_cases x <;> exact ⟨fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert),
      fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert),
      fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert)⟩
  have hcomm : ∀ x : Fin smallTriRot.toMap.F, smallTriRot.toMap.t0 (smallTriRot.toMap.t2 x) =
      smallTriRot.toMap.t2 (smallTriRot.toMap.t0 x) ∧
      smallTriRot.toMap.t0 x ≠ smallTriRot.toMap.t2 x := fun x => by
    rcases x with ⟨x, hx⟩; dsimp [PosRot.toMap, smallTriRot] at hx
    interval_cases x <;> exact ⟨Fin.ext (by decide +revert), fun h => absurd (congrArg Fin.val h) (by clear h; decide +revert)⟩
  have hconn : ∀ x y : Fin 12, Relation.EqvGen smallTriRot.toMap.step x y := by
    have h0 : ∀ x : Fin 12, Relation.EqvGen smallTriRot.toMap.step ⟨0, by decide⟩ x := by
      have r01 : Relation.EqvGen smallTriRot.toMap.step ⟨0, by decide⟩ ⟨1, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (by decide)))
      have r03 : Relation.EqvGen smallTriRot.toMap.step ⟨0, by decide⟩ ⟨3, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inl (by decide))
      have r32 : Relation.EqvGen smallTriRot.toMap.step ⟨3, by decide⟩ ⟨2, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (by decide)))
      have r34 : Relation.EqvGen smallTriRot.toMap.step ⟨3, by decide⟩ ⟨4, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by decide)))
      have r45 : Relation.EqvGen smallTriRot.toMap.step ⟨4, by decide⟩ ⟨5, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (by decide)))
      have r47 : Relation.EqvGen smallTriRot.toMap.step ⟨4, by decide⟩ ⟨7, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inl (by decide))
      have r76 : Relation.EqvGen smallTriRot.toMap.step ⟨7, by decide⟩ ⟨6, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (by decide)))
      have r78 : Relation.EqvGen smallTriRot.toMap.step ⟨7, by decide⟩ ⟨8, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by decide)))
      have r89 : Relation.EqvGen smallTriRot.toMap.step ⟨8, by decide⟩ ⟨9, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (by decide)))
      have r8_11 : Relation.EqvGen smallTriRot.toMap.step ⟨8, by decide⟩ ⟨11, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inl (by decide))
      have r11_10 : Relation.EqvGen smallTriRot.toMap.step ⟨11, by decide⟩ ⟨10, by decide⟩ := Relation.EqvGen.rel _ _ (Or.inr (Or.inr (by decide)))
      have r04 := Relation.EqvGen.trans _ _ _ r03 r34
      have r07 := Relation.EqvGen.trans _ _ _ r04 r47
      have r08 := Relation.EqvGen.trans _ _ _ r07 r78
      have r0_11 := Relation.EqvGen.trans _ _ _ r08 r8_11
      intro x; fin_cases x
      · exact Relation.EqvGen.refl _
      · exact r01
      · exact Relation.EqvGen.trans _ _ _ r03 r32
      · exact r03
      · exact r04
      · exact Relation.EqvGen.trans _ _ _ r04 r45
      · exact Relation.EqvGen.trans _ _ _ r07 r76
      · exact r07
      · exact r08
      · exact Relation.EqvGen.trans _ _ _ r08 r89
      · exact Relation.EqvGen.trans _ _ _ r0_11 r11_10
      · exact r0_11
    intro x y; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h0 x)) (h0 y)
  have hCl : smallTriRot.toMap.IsClosed := ⟨by decide, hinv, hne, hcomm, hconn⟩
  let vCls : Fin 12 → Fin 3 := fun z => ⟨smallTriRot.origin (z.1 / 2), by fin_cases z <;> decide⟩
  let eCls : Fin 12 → Fin 3 := fun z => ⟨z.1 / 4, by wr_omega⟩
  let fCls : Fin 12 → Fin 2 := fun z =>
    ⟨if z.1 = 0 ∨ z.1 = 3 ∨ z.1 = 4 ∨ z.1 = 7 ∨ z.1 = 8 ∨ z.1 = 11 then 0 else 1, by split_ifs <;> decide⟩
  have hv_card : Nat.card (Quot smallTriRot.toMap.vStep) = 3 := by
    let toF : Quot smallTriRot.toMap.vStep → Fin 3 := Quot.lift vCls (by
      intro a b h; rcases h with rfl | rfl <;> revert a <;> decide)
    let ofF : Fin 3 → Quot smallTriRot.toMap.vStep := fun i =>
      if i.1 = 0 then Quot.mk _ ⟨0, by decide⟩
      else if i.1 = 1 then Quot.mk _ ⟨4, by decide⟩
      else Quot.mk _ ⟨8, by decide⟩
    have hEqv : Quot smallTriRot.toMap.vStep ≃ Fin 3 :=
      { toFun := toF, invFun := ofF
        left_inv := Quot.ind (fun z => by
          have hz : ∀ a : Fin 12, ofF (vCls a) = Quot.mk smallTriRot.toMap.vStep a := by
            have v01 : smallTriRot.toMap.SameVertex ⟨0, by decide⟩ ⟨1, by decide⟩ := Quot.sound (Or.inr (by decide))
            have v0_11 : smallTriRot.toMap.SameVertex ⟨0, by decide⟩ ⟨11, by decide⟩ := Quot.sound (Or.inl (by decide))
            have v11_10 : smallTriRot.toMap.SameVertex ⟨11, by decide⟩ ⟨10, by decide⟩ := Quot.sound (Or.inr (by decide))
            have v45 : smallTriRot.toMap.SameVertex ⟨4, by decide⟩ ⟨5, by decide⟩ := Quot.sound (Or.inr (by decide))
            have v43 : smallTriRot.toMap.SameVertex ⟨4, by decide⟩ ⟨3, by decide⟩ := Quot.sound (Or.inl (by decide))
            have v32 : smallTriRot.toMap.SameVertex ⟨3, by decide⟩ ⟨2, by decide⟩ := Quot.sound (Or.inr (by decide))
            have v89 : smallTriRot.toMap.SameVertex ⟨8, by decide⟩ ⟨9, by decide⟩ := Quot.sound (Or.inr (by decide))
            have v87 : smallTriRot.toMap.SameVertex ⟨8, by decide⟩ ⟨7, by decide⟩ := Quot.sound (Or.inl (by decide))
            have v76 : smallTriRot.toMap.SameVertex ⟨7, by decide⟩ ⟨6, by decide⟩ := Quot.sound (Or.inr (by decide))
            intro a; fin_cases a
            · rfl
            · exact v01
            · exact v43.trans v32
            · exact v43
            · rfl
            · exact v45
            · exact v87.trans v76
            · exact v87
            · rfl
            · exact v89
            · exact v0_11.trans v11_10
            · exact v0_11
          exact hz z)
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr hEqv, Nat.card_fin]
  have he_card : Nat.card (Quot smallTriRot.toMap.eStep) = 3 := by
    let toF : Quot smallTriRot.toMap.eStep → Fin 3 := Quot.lift eCls (by
      intro a b h; rcases h with rfl | rfl <;> revert a <;> decide)
    let ofF : Fin 3 → Quot smallTriRot.toMap.eStep := fun i =>
      if i.1 = 0 then Quot.mk _ ⟨0, by decide⟩
      else if i.1 = 1 then Quot.mk _ ⟨4, by decide⟩
      else Quot.mk _ ⟨8, by decide⟩
    have hEqv : Quot smallTriRot.toMap.eStep ≃ Fin 3 :=
      { toFun := toF, invFun := ofF
        left_inv := Quot.ind (fun z => by
          have hz : ∀ a : Fin 12, ofF (eCls a) = Quot.mk smallTriRot.toMap.eStep a := by
            have e01 : smallTriRot.toMap.SameEdge ⟨0, by decide⟩ ⟨1, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e03 : smallTriRot.toMap.SameEdge ⟨0, by decide⟩ ⟨3, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e32 : smallTriRot.toMap.SameEdge ⟨3, by decide⟩ ⟨2, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e45 : smallTriRot.toMap.SameEdge ⟨4, by decide⟩ ⟨5, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e47 : smallTriRot.toMap.SameEdge ⟨4, by decide⟩ ⟨7, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e76 : smallTriRot.toMap.SameEdge ⟨7, by decide⟩ ⟨6, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e89 : smallTriRot.toMap.SameEdge ⟨8, by decide⟩ ⟨9, by decide⟩ := Quot.sound (Or.inr (by decide))
            have e8_11 : smallTriRot.toMap.SameEdge ⟨8, by decide⟩ ⟨11, by decide⟩ := Quot.sound (Or.inl (by decide))
            have e11_10 : smallTriRot.toMap.SameEdge ⟨11, by decide⟩ ⟨10, by decide⟩ := Quot.sound (Or.inr (by decide))
            intro a; fin_cases a
            · rfl
            · exact e01
            · exact e03.trans e32
            · exact e03
            · rfl
            · exact e45
            · exact e47.trans e76
            · exact e47
            · rfl
            · exact e89
            · exact e8_11.trans e11_10
            · exact e8_11
          exact hz z)
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr hEqv, Nat.card_fin]
  have hf_inv : ∀ a b : Fin 12, smallTriRot.toMap.fStep a b → fCls a = fCls b := by
    intro a b h; rcases h with rfl | rfl <;> revert a <;> decide
  have hf_card : Nat.card (Quot smallTriRot.toMap.fStep) = 2 := by
    let toF : Quot smallTriRot.toMap.fStep → Fin 2 := Quot.lift fCls hf_inv
    let ofF : Fin 2 → Quot smallTriRot.toMap.fStep := fun i =>
      if i.1 = 0 then Quot.mk _ ⟨0, by decide⟩ else Quot.mk _ ⟨1, by decide⟩
    have hEqv : Quot smallTriRot.toMap.fStep ≃ Fin 2 :=
      { toFun := toF, invFun := ofF
        left_inv := Quot.ind (fun z => by
          have hz : ∀ a : Fin 12, ofF (fCls a) = Quot.mk smallTriRot.toMap.fStep a := by
            have f03 : smallTriRot.toMap.SameFace ⟨0, by decide⟩ ⟨3, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f34 : smallTriRot.toMap.SameFace ⟨3, by decide⟩ ⟨4, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f47 : smallTriRot.toMap.SameFace ⟨4, by decide⟩ ⟨7, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f78 : smallTriRot.toMap.SameFace ⟨7, by decide⟩ ⟨8, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f8_11 : smallTriRot.toMap.SameFace ⟨8, by decide⟩ ⟨11, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f12 : smallTriRot.toMap.SameFace ⟨1, by decide⟩ ⟨2, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f25 : smallTriRot.toMap.SameFace ⟨2, by decide⟩ ⟨5, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f56 : smallTriRot.toMap.SameFace ⟨5, by decide⟩ ⟨6, by decide⟩ := Quot.sound (Or.inl (by decide))
            have f69 : smallTriRot.toMap.SameFace ⟨6, by decide⟩ ⟨9, by decide⟩ := Quot.sound (Or.inr (by decide))
            have f9_10 : smallTriRot.toMap.SameFace ⟨9, by decide⟩ ⟨10, by decide⟩ := Quot.sound (Or.inl (by decide))
            intro a; fin_cases a
            · rfl
            · rfl
            · exact f12
            · exact f03
            · exact f03.trans f34
            · exact f12.trans f25
            · exact (f12.trans f25).trans f56
            · exact (f03.trans f34).trans f47
            · exact ((f03.trans f34).trans f47).trans f78
            · exact ((f12.trans f25).trans f56).trans f69
            · exact (((f12.trans f25).trans f56).trans f69).trans f9_10
            · exact (((f03.trans f34).trans f47).trans f78).trans f8_11
          exact hz z)
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Nat.card_congr hEqv, Nat.card_fin]
  have hχ : smallTriRot.toMap.eulerChar = 2 := by
    unfold Map.eulerChar; rw [hv_card, he_card, hf_card]; decide
  have hnsf : ¬ smallTriRot.toMap.SameFace ⟨0, by decide⟩ ⟨1, by decide⟩ := fun h => by
    have hval := congrArg (fun q => (Quot.lift fCls hf_inv q).1) h
    simp [fCls] at hval
  exact ⟨hCl, hχ, hnsf⟩

public section

/-- For any valid society `S` with `|Ω| ≤ 3`, `B = S.sites.toFinset` satisfies `DiskBagGuarantees`. -/
theorem smallDisk_bagGuarantees {S : Society} (hS : S.IsValid) (hle : S.sites.length ≤ 3) :
    DiskBagGuarantees S S.sites.toFinset := by
  classical
  have hB_card : S.sites.toFinset.card ≤ 3 := by
    rw [List.toFinset_card_of_nodup hS.2.1]; exact hle
  refine ⟨⟨Finset.Subset.rfl, fun v hv => Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv)),
    fun w _ _ => ?_, fun X hX _ => ?_⟩, fun U ⟨u, hu⟩ hUsub hUdisj =>
      absurd (hUsub hu) (Finset.disjoint_left.mp hUdisj hu)⟩
  · have hsub : omittedCompNbrs S.graph S.sites.toFinset w ⊆ S.sites.toFinset :=
      Finset.filter_subset _ _
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (by wr_omega)
  · let eX : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
    refine ⟨fun i => ⟨(eX i).1, (eX i).1, (eX i).2, hX (eX i).2,
      SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩, fun i j hij v hv1 hv2 => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv1 hv2
    exact hij (eX.injective (Subtype.ext (hv1.symm.trans hv2)))

/-- `smallDiskRendition S` satisfies `DiskResult S S.sites.toFinset` whenever `S.IsValid` and
`S.sites.length ≤ 3`. -/
theorem smallDiskRendition_result {S : Society} (hS : S.IsValid) (hle : S.sites.length ≤ 3) :
    DiskResult S S.sites.toFinset (some (smallDiskRendition S)) := by
  have hinj : ∀ u v a, S.sites[u]? = some a → S.sites[v]? = some a → u = v := fun u v a hu hv => by
    obtain ⟨hu', hgu⟩ := List.getElem?_eq_some_iff.mp hu
    obtain ⟨hv', hgv⟩ := List.getElem?_eq_some_iff.mp hv
    exact (List.Nodup.getElem_inj_iff hS.2.1).mp (hgu.trans hgv.symm)
  by_cases hle2 : S.sites.length ≤ 2
  · have hR : smallDiskRendition S =
        { map := smallDigonRot.toNodeMap fun u => S.sites[u]?
          outer := 0
          cells := [{ ports := S.sites, verts := List.range S.graph.n, edges := List.range S.graph.m, face := 4 }]
          center := 0 } := by simp [smallDiskRendition, hle2]
    rw [hR]
    obtain ⟨hCl, hχ, hnsf⟩ := smallDigonRot_closed_euler
    have hMv : (smallDigonRot.toNodeMap fun u => S.sites[u]?).IsValid :=
      smallDigonRot.toNodeMap_isValid smallDigonRot_isValid hCl (fun u _ v _ a hu hv => hinj u v a hu hv)
    have hfl0 : smallDigonRot.toMap.faceLength ⟨0, by decide⟩ = 2 := by
      have hper : smallDigonRot.toMap.faceStep^[2] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos := hCl.faceLength_pos ⟨0, by decide⟩
      have hle' := Nat.le_of_dvd (by decide) hdvd
      have hne1 : smallDigonRot.toMap.faceLength ⟨0, by decide⟩ ≠ 1 := fun h => by
        have := smallDigonRot.toMap.faceStep_iterate_faceLength ⟨0, by decide⟩
        rw [h, Function.iterate_one] at this; exact absurd this (by decide)
      unfold Map.faceLength at hpos hne1 ⊢; wr_omega
    have hfl4 : smallDigonRot.toMap.faceLength ⟨4, by decide⟩ = 2 := by
      have hper : smallDigonRot.toMap.faceStep^[2] ⟨4, by decide⟩ = ⟨4, by decide⟩ := by decide
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos := hCl.faceLength_pos ⟨4, by decide⟩
      have hle' := Nat.le_of_dvd (by decide) hdvd
      have hne1 : smallDigonRot.toMap.faceLength ⟨4, by decide⟩ ≠ 1 := fun h => by
        have := smallDigonRot.toMap.faceStep_iterate_faceLength ⟨4, by decide⟩
        rw [h, Function.iterate_one] at this; exact absurd this (by decide)
      unfold Map.faceLength at hpos hne1 ⊢; wr_omega
    have hnodes : ∀ v, (smallDigonRot.toNodeMap fun u => S.sites[u]?).IsNode v ↔ v ∈ S.sites.toFinset := by
      intro v; constructor
      · rintro ⟨z, hz⟩
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hz
        exact List.mem_toFinset.mpr (hget ▸ List.getElem_mem hlt)
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
        have hi2 : i < 2 := by wr_omega
        interval_cases i
        · exact ⟨⟨0, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega⟩, by
            simp only [PosRot.toNodeMap, show smallDigonRot.origin (0 / 2) = 0 by decide]; simp [hi]⟩
        · exact ⟨⟨2, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega⟩, by
            simp only [PosRot.toNodeMap, show smallDigonRot.origin (2 / 2) = 1 by decide]; simp [hi]⟩
    have happ0 : (smallDigonRot.toNodeMap fun u => S.sites[u]?).AppearsAround
        ⟨0, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega⟩ S.sites := by
      refine ⟨⟨0, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega⟩,
        Map.sameFace_refl _ _, fun i => i.1, fun _ _ h => h,
        fun i => by change i.1 < smallDigonRot.toMap.faceLength ⟨0, by decide⟩; rw [hfl0]; wr_omega, fun i => ?_⟩
      rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := by wr_omega
      interval_cases i
      · simp only [PosRot.toNodeMap, Function.iterate_zero, id_eq,
          show smallDigonRot.origin (0 / 2) = 0 by decide]; simp [hi]
      · simp only [PosRot.toNodeMap, Function.iterate_one]
        change S.sites[smallDigonRot.origin ((smallDigonRot.toMap.faceStep ⟨0, by decide⟩).1 / 2)]? = some S.sites[1]
        rw [show smallDigonRot.origin ((smallDigonRot.toMap.faceStep ⟨0, by decide⟩).1 / 2) = 1 by decide]
        simp [hi]
    have happ4 : (smallDigonRot.toNodeMap fun u => S.sites[u]?).AppearsAround
        ⟨4, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega⟩ S.sites := by
      refine ⟨⟨4, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega⟩,
        Map.sameFace_refl _ _, fun i => i.1, fun _ _ h => h,
        fun i => by change i.1 < smallDigonRot.toMap.faceLength ⟨4, by decide⟩; rw [hfl4]; wr_omega, fun i => ?_⟩
      rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := by wr_omega
      interval_cases i
      · simp only [PosRot.toNodeMap, Function.iterate_zero, id_eq,
          show smallDigonRot.origin (4 / 2) = 0 by decide]; simp [hi]
      · simp only [PosRot.toNodeMap, Function.iterate_one]
        change S.sites[smallDigonRot.origin ((smallDigonRot.toMap.faceStep ⟨4, by decide⟩).1 / 2)]? = some S.sites[1]
        rw [show smallDigonRot.origin ((smallDigonRot.toMap.faceStep ⟨4, by decide⟩).1 / 2) = 1 by decide]
        simp [hi]
    refine ⟨⟨hMv, hχ, fun v hv => hS.2.2 v (List.mem_toFinset.mp ((hnodes v).mp hv)),
      ⟨by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega, happ0⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hnodes, fun _ => ⟨rfl, rfl⟩, fun h => by wr_omega⟩
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc
      exact ⟨hS.2.1, fun v hv => List.mem_range.mpr (hS.2.2 v hv),
        fun v hv => List.mem_range.mp hv,
        ⟨by dsimp [PosRot.toNodeMap, PosRot.toMap, smallDigonRot]; wr_omega, happ4⟩⟩
    · intro c hc hcF hoF; simp only [List.mem_singleton] at hc; subst hc
      exact fun h => hnsf h.symm
    · intro i j hij; have hi' := i.2; have hj' := j.2; simp only [List.length_singleton] at hi' hj'
      exact absurd (Fin.ext (by wr_omega)) hij
    · intro c hc j hj; simp only [List.mem_singleton] at hc; subst hc
      have hjm : j < S.graph.m := List.mem_range.mp hj
      have hend := hS.1 _ (List.getElem_mem hjm)
      exact ⟨hjm, List.mem_range.mpr hend.1, List.mem_range.mpr hend.2⟩
    · intro j hjm
      refine ⟨⟨0, by simp⟩, List.mem_range.mpr hjm, fun i' _ => Fin.ext (by have h := i'.2; simp only [List.length_singleton] at h; change i'.1 = 0; wr_omega)⟩
    · intro v hv; exact Or.inr ⟨_, List.mem_singleton_self _, List.mem_range.mpr hv⟩
    · intro c hc v _ hvN; simp only [List.mem_singleton] at hc; subst hc
      exact List.mem_toFinset.mp ((hnodes v).mp hvN)
    · intro i j hij; have hi' := i.2; have hj' := j.2; simp only [List.length_singleton] at hi' hj'
      exact absurd (Fin.ext (by wr_omega)) hij
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hle
  · have h3 : S.sites.length = 3 := by wr_omega
    have hR : smallDiskRendition S =
        { map := smallTriRot.toNodeMap fun u => S.sites[u]?
          outer := 0
          cells := [{ ports := S.sites, verts := List.range S.graph.n, edges := List.range S.graph.m, face := 1 }]
          center := 0 } := by simp [smallDiskRendition, hle2]
    rw [hR]
    obtain ⟨hCl, hχ, hnsf⟩ := smallTriRot_closed_euler
    have hMv : (smallTriRot.toNodeMap fun u => S.sites[u]?).IsValid :=
      smallTriRot.toNodeMap_isValid smallTriRot_isValid hCl (fun u _ v _ a hu hv => hinj u v a hu hv)
    have hfl0 : smallTriRot.toMap.faceLength ⟨0, by decide⟩ = 3 := by
      have hper : smallTriRot.toMap.faceStep^[3] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos := hCl.faceLength_pos ⟨0, by decide⟩
      have hle' := Nat.le_of_dvd (by decide) hdvd
      have hne1 : smallTriRot.toMap.faceLength ⟨0, by decide⟩ ≠ 1 := fun h => by
        have := smallTriRot.toMap.faceStep_iterate_faceLength ⟨0, by decide⟩
        rw [h, Function.iterate_one] at this; exact absurd this (by decide)
      have hne2 : smallTriRot.toMap.faceLength ⟨0, by decide⟩ ≠ 2 := fun h => by
        have := smallTriRot.toMap.faceStep_iterate_faceLength ⟨0, by decide⟩
        rw [h] at this; exact absurd this (by decide)
      unfold Map.faceLength at hpos hne1 hne2 ⊢; wr_omega
    have hfl1 : smallTriRot.toMap.faceLength ⟨1, by decide⟩ = 3 := by
      have hper : smallTriRot.toMap.faceStep^[3] ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos := hCl.faceLength_pos ⟨1, by decide⟩
      have hle' := Nat.le_of_dvd (by decide) hdvd
      have hne1 : smallTriRot.toMap.faceLength ⟨1, by decide⟩ ≠ 1 := fun h => by
        have := smallTriRot.toMap.faceStep_iterate_faceLength ⟨1, by decide⟩
        rw [h, Function.iterate_one] at this; exact absurd this (by decide)
      have hne2 : smallTriRot.toMap.faceLength ⟨1, by decide⟩ ≠ 2 := fun h => by
        have := smallTriRot.toMap.faceStep_iterate_faceLength ⟨1, by decide⟩
        rw [h] at this; exact absurd this (by decide)
      unfold Map.faceLength at hpos hne1 hne2 ⊢; wr_omega
    have hnodes : ∀ v, (smallTriRot.toNodeMap fun u => S.sites[u]?).IsNode v ↔ v ∈ S.sites.toFinset := by
      intro v; constructor
      · rintro ⟨z, hz⟩
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hz
        exact List.mem_toFinset.mpr (hget ▸ List.getElem_mem hlt)
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
        have hi3 : i < 3 := by wr_omega
        interval_cases i
        · exact ⟨⟨0, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩, by
            simp only [PosRot.toNodeMap, show smallTriRot.origin (0 / 2) = 0 by decide]; simp [hi]⟩
        · exact ⟨⟨4, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩, by
            simp only [PosRot.toNodeMap, show smallTriRot.origin (4 / 2) = 1 by decide]; simp [hi]⟩
        · exact ⟨⟨8, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩, by
            simp only [PosRot.toNodeMap, show smallTriRot.origin (8 / 2) = 2 by decide]; simp [hi]⟩
    have happ0 : (smallTriRot.toNodeMap fun u => S.sites[u]?).AppearsAround
        ⟨0, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩ S.sites := by
      refine ⟨⟨0, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩,
        Map.sameFace_refl _ _, fun i => i.1, fun _ _ h => h,
        fun i => by change i.1 < smallTriRot.toMap.faceLength ⟨0, by decide⟩; rw [hfl0]; wr_omega, fun i => ?_⟩
      rcases i with ⟨i, hi⟩
      have hi3 : i < 3 := by wr_omega
      interval_cases i
      · simp only [PosRot.toNodeMap, Function.iterate_zero, id_eq,
          show smallTriRot.origin (0 / 2) = 0 by decide]; simp [hi]
      · simp only [PosRot.toNodeMap, Function.iterate_one]
        change S.sites[smallTriRot.origin ((smallTriRot.toMap.faceStep ⟨0, by decide⟩).1 / 2)]? = some S.sites[1]
        rw [show smallTriRot.origin ((smallTriRot.toMap.faceStep ⟨0, by decide⟩).1 / 2) = 1 by decide]
        simp [hi]
      · simp only [PosRot.toNodeMap]
        change S.sites[smallTriRot.origin ((smallTriRot.toMap.faceStep^[2] ⟨0, by decide⟩).1 / 2)]? = some S.sites[2]
        rw [show smallTriRot.origin ((smallTriRot.toMap.faceStep^[2] ⟨0, by decide⟩).1 / 2) = 2 by decide]
        simp [hi]
    have happ1 : (smallTriRot.toNodeMap fun u => S.sites[u]?).AppearsAround
        ⟨1, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩ S.sites := by
      refine ⟨⟨1, by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega⟩,
        Map.sameFace_refl _ _, fun i => i.1, fun _ _ h => h,
        fun i => by change i.1 < smallTriRot.toMap.faceLength ⟨1, by decide⟩; rw [hfl1]; wr_omega, fun i => ?_⟩
      rcases i with ⟨i, hi⟩
      have hi3 : i < 3 := by wr_omega
      interval_cases i
      · simp only [PosRot.toNodeMap, Function.iterate_zero, id_eq,
          show smallTriRot.origin (1 / 2) = 0 by decide]; simp [hi]
      · simp only [PosRot.toNodeMap, Function.iterate_one]
        change S.sites[smallTriRot.origin ((smallTriRot.toMap.faceStep ⟨1, by decide⟩).1 / 2)]? = some S.sites[1]
        rw [show smallTriRot.origin ((smallTriRot.toMap.faceStep ⟨1, by decide⟩).1 / 2) = 1 by decide]
        simp [hi]
      · simp only [PosRot.toNodeMap]
        change S.sites[smallTriRot.origin ((smallTriRot.toMap.faceStep^[2] ⟨1, by decide⟩).1 / 2)]? = some S.sites[2]
        rw [show smallTriRot.origin ((smallTriRot.toMap.faceStep^[2] ⟨1, by decide⟩).1 / 2) = 2 by decide]
        simp [hi]
    refine ⟨⟨hMv, hχ, fun v hv => hS.2.2 v (List.mem_toFinset.mp ((hnodes v).mp hv)),
      ⟨by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega, happ0⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hnodes, fun _ => ⟨rfl, rfl⟩, fun h => by wr_omega⟩
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc
      exact ⟨hS.2.1, fun v hv => List.mem_range.mpr (hS.2.2 v hv),
        fun v hv => List.mem_range.mp hv,
        ⟨by dsimp [PosRot.toNodeMap, PosRot.toMap, smallTriRot]; wr_omega, happ1⟩⟩
    · intro c hc hcF hoF; simp only [List.mem_singleton] at hc; subst hc
      exact fun h => hnsf h.symm
    · intro i j hij; have hi' := i.2; have hj' := j.2; simp only [List.length_singleton] at hi' hj'
      exact absurd (Fin.ext (by wr_omega)) hij
    · intro c hc j hj; simp only [List.mem_singleton] at hc; subst hc
      have hjm : j < S.graph.m := List.mem_range.mp hj
      have hend := hS.1 _ (List.getElem_mem hjm)
      exact ⟨hjm, List.mem_range.mpr hend.1, List.mem_range.mpr hend.2⟩
    · intro j hjm
      refine ⟨⟨0, by simp⟩, List.mem_range.mpr hjm, fun i' _ => Fin.ext (by have h := i'.2; simp only [List.length_singleton] at h; change i'.1 = 0; wr_omega)⟩
    · intro v hv; exact Or.inr ⟨_, List.mem_singleton_self _, List.mem_range.mpr hv⟩
    · intro c hc v _ hvN; simp only [List.mem_singleton] at hc; subst hc
      exact List.mem_toFinset.mp ((hnodes v).mp hvN)
    · intro i j hij; have hi' := i.2; have hj' := j.2; simp only [List.length_singleton] at hi' hj'
      exact absurd (Fin.ext (by wr_omega)) hij
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hle

/-- Explicit word encoding of `smallDiskRendition S` when `S.sites.length ≤ 2`. -/
theorem smallDiskRendition_encode_le2 {S : Society} (hle : S.sites.length ≤ 2) :
    let l0 := labCode S.sites[0]?
    let l1 := labCode S.sites[1]?
    (smallDiskRendition S).encode =
      [8,
       3, 2, 1, 0, 7, 6, 5, 4,
       5, 4, 7, 6, 1, 0, 3, 2,
       1, 0, 3, 2, 5, 4, 7, 6,
       l0, l0, l1, l1, l0, l0, l1, l1,
       0, 1] ++
      encList S.sites ++ encList (List.range S.graph.n) ++ encList (List.range S.graph.m) ++ [4, 0] := by
  have hR : smallDiskRendition S =
      { map := smallDigonRot.toNodeMap (fun u => S.sites[u]?)
        outer := 0
        cells := [{ ports := S.sites
                    verts := List.range S.graph.n
                    edges := List.range S.graph.m
                    face := 4 }]
        center := 0 } := by
    simp [smallDiskRendition, hle]
  rw [hR]
  have hmap : smallDigonRot.toMap.encode =
      [8, 3, 2, 1, 0, 7, 6, 5, 4, 5, 4, 7, 6, 1, 0, 3, 2, 1, 0, 3, 2, 5, 4, 7, 6] := by decide
  have h4 : (List.ofFn fun x : Fin smallDigonRot.toMap.F =>
      labCode (S.sites[smallDigonRot.origin (x.1 / 2)]?)) =
      [labCode S.sites[0]?, labCode S.sites[0]?, labCode S.sites[1]?, labCode S.sites[1]?,
       labCode S.sites[0]?, labCode S.sites[0]?, labCode S.sites[1]?, labCode S.sites[1]?] := by
    have hF : smallDigonRot.toMap.F = 8 := rfl
    refine List.ext_getElem (by simp [hF]) fun i hi _ => ?_
    simp only [List.length_ofFn, hF] at hi
    simp only [List.getElem_ofFn]
    interval_cases i <;>
      simp [show smallDigonRot.origin 0 = 0 by decide, show smallDigonRot.origin 1 = 1 by decide,
        show smallDigonRot.origin 2 = 0 by decide, show smallDigonRot.origin 3 = 1 by decide]
  simp only [Rendition.encode, NodeMap.encode, PosRot.toNodeMap, hmap, h4, Cell.encode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp [List.append_assoc]

/-- Explicit word encoding of `smallDiskRendition S` when `S.sites.length = 3`. -/
theorem smallDiskRendition_encode_eq3 {S : Society} (h3 : S.sites.length = 3) :
    let l0 := labCode S.sites[0]?
    let l1 := labCode S.sites[1]?
    let l2 := labCode S.sites[2]?
    (smallDiskRendition S).encode =
      [12,
       3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8,
       11, 10, 5, 4, 3, 2, 9, 8, 7, 6, 1, 0,
       1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
       l0, l0, l1, l1, l1, l1, l2, l2, l2, l2, l0, l0,
       0, 1] ++
      encList S.sites ++ encList (List.range S.graph.n) ++ encList (List.range S.graph.m) ++ [1, 0] := by
  have hnot2 : ¬ S.sites.length ≤ 2 := by wr_omega
  have hR : smallDiskRendition S =
      { map := smallTriRot.toNodeMap (fun u => S.sites[u]?)
        outer := 0
        cells := [{ ports := S.sites
                    verts := List.range S.graph.n
                    edges := List.range S.graph.m
                    face := 1 }]
        center := 0 } := by
    simp [smallDiskRendition, hnot2]
  rw [hR]
  have hmap : smallTriRot.toMap.encode =
      [12, 3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8,
       11, 10, 5, 4, 3, 2, 9, 8, 7, 6, 1, 0,
       1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] := by decide
  have h4 : (List.ofFn fun x : Fin smallTriRot.toMap.F =>
      labCode (S.sites[smallTriRot.origin (x.1 / 2)]?)) =
      [labCode S.sites[0]?, labCode S.sites[0]?, labCode S.sites[1]?, labCode S.sites[1]?,
       labCode S.sites[1]?, labCode S.sites[1]?, labCode S.sites[2]?, labCode S.sites[2]?,
       labCode S.sites[2]?, labCode S.sites[2]?, labCode S.sites[0]?, labCode S.sites[0]?] := by
    have hF : smallTriRot.toMap.F = 12 := rfl
    refine List.ext_getElem (by simp [hF]) fun i hi _ => ?_
    simp only [List.length_ofFn, hF] at hi
    simp only [List.getElem_ofFn]
    interval_cases i <;>
      simp [show smallTriRot.origin 0 = 0 by decide, show smallTriRot.origin 1 = 1 by decide,
        show smallTriRot.origin 2 = 1 by decide, show smallTriRot.origin 3 = 2 by decide,
        show smallTriRot.origin 4 = 2 by decide, show smallTriRot.origin 5 = 0 by decide]
  simp only [Rendition.encode, NodeMap.encode, PosRot.toNodeMap, hmap, h4, Cell.encode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp [List.append_assoc]

end

/-! ## Section 3: Batch `PosRot` expansion (`addParallelSeq` and `addLoopSeq`) -/

@[expose] public section

namespace PosRot

/-- Iterated `PosRot.addParallel` over a list of original darts `ds`. -/
def addParallelSeq (P : PosRot) (ds : List ℕ) : PosRot :=
  ds.foldl PosRot.addParallel P

/-- Iterated `PosRot.addLoopAfter` over a list of anchor darts `ls`. -/
def addLoopSeq (P : PosRot) (ls : List ℕ) : PosRot :=
  ls.foldl PosRot.addLoopAfter P

/-- New `p1` darts spliced immediately before dart `d` by `addParallelSeq P ds`. -/
def parBeforeDarts (m0 : ℕ) (ds : List ℕ) (d : ℕ) : List ℕ :=
  (ds.zipIdx.filter fun p => twin p.1 = d).map fun p => 2 * (m0 + p.2) + 1

/-- New `p0` darts spliced immediately after dart `d` by `addParallelSeq P ds` (in reverse order
of `ds`, since each `spliceAfter` inserts immediately after `d`). -/
def parAfterDarts (m0 : ℕ) (ds : List ℕ) (d : ℕ) : List ℕ :=
  ((ds.zipIdx.filter fun p => p.1 = d).map fun p => 2 * (m0 + p.2)).reverse

/-- New loop dart pairs `[p0, p1]` spliced immediately after dart `d` by `addLoopSeq P ls`
(in reverse order of `ls`). -/
def loopAfterDarts (m0 : ℕ) (ls : List ℕ) (d : ℕ) : List ℕ :=
  ((ls.zipIdx.filter fun p => p.1 = d).reverse).flatMap fun p =>
    [2 * (m0 + p.2), 2 * (m0 + p.2) + 1]

/-- Entry-dart substitution tracking old even flags through `addParallelSeq P ds`: maps `z` to the
last `p1` copy spliced before `z` (if any `ds[i]` has `twin ds[i] = z`), or leaves `z` unchanged. -/
def parEnter (m0 : ℕ) : List ℕ → ℕ → ℕ
  | [], z => z
  | d :: ds, z =>
      let z1 := if z = twin d then 2 * m0 + 1 else z
      parEnter (m0 + 1) ds z1

end PosRot

end

private theorem spliceAfter_flatMap (l : List ℕ)
    (f : ℕ → List ℕ) (d : ℕ) (ins : List ℕ) (hnd : l.Nodup) (hd : d ∈ l)
    (hself : ∀ x ∈ l, ∀ y ∈ f x, y = d ↔ x = d ∧ y = d)
    (hf_d : ∀ pre suf, f d = pre ++ d :: suf → d ∉ pre) :
    ∀ pre suf, f d = pre ++ d :: suf →
      spliceAfter (l.flatMap f) d ins =
        l.flatMap fun x => if x = d then pre ++ d :: (ins ++ suf) else f x := by
  induction l with
  | nil => cases hd
  | cons a t ih =>
    intro pre suf hfd
    simp only [List.nodup_cons] at hnd
    have hself_t : ∀ x ∈ t, ∀ y ∈ f x, y = d ↔ x = d ∧ y = d :=
      fun x hx => hself x (List.mem_cons_of_mem _ hx)
    by_cases had : a = d
    · subst had
      have hnot_t : ∀ x ∈ t, x ≠ a := fun x hx h => hnd.1 (h ▸ hx)
      have hmap_t : (t.flatMap fun x => if x = a then pre ++ a :: (ins ++ suf) else f x) = t.flatMap f := by
        apply List.flatMap_congr; intro x hx; simp [hnot_t x hx]
      simp only [List.flatMap_cons, ↓reduceIte, hmap_t]
      rw [hfd, List.append_assoc, List.cons_append]
      rw [spliceAfter_eq_split ins pre (suf ++ t.flatMap f) (hf_d pre suf hfd)]
      simp [List.append_assoc]
    · have hd_t : d ∈ t := (List.mem_cons.mp hd).resolve_left (Ne.symm had)
      have hnot_fa : d ∉ f a := fun h => had ((hself a List.mem_cons_self d h).mp rfl).1
      have hsp_app : ∀ xs ys : List ℕ, d ∉ xs → spliceAfter (xs ++ ys) d ins = xs ++ spliceAfter ys d ins := by
        intro xs ys hnx; induction xs with
        | nil => rfl
        | cons u us ihu =>
          have hne : u ≠ d := fun h => hnx (h ▸ List.mem_cons_self)
          simp only [List.cons_append, spliceAfter, hne, ↓reduceIte]
          congr 1; exact ihu (fun h => hnx (List.mem_cons_of_mem _ h))
      simp only [List.flatMap_cons, had, ↓reduceIte]
      rw [hsp_app (f a) (t.flatMap f) hnot_fa, ih hnd.2 hd_t hself_t pre suf hfd]

private theorem spliceBefore_flatMap (l : List ℕ)
    (f : ℕ → List ℕ) (d : ℕ) (ins : List ℕ) (hnd : l.Nodup) (hd : d ∈ l)
    (hself : ∀ x ∈ l, ∀ y ∈ f x, y = d ↔ x = d ∧ y = d)
    (hf_d : ∀ pre suf, f d = pre ++ d :: suf → d ∉ pre) :
    ∀ pre suf, f d = pre ++ d :: suf →
      spliceBefore (l.flatMap f) d ins =
        l.flatMap fun x => if x = d then pre ++ ins ++ d :: suf else f x := by
  induction l with
  | nil => cases hd
  | cons a t ih =>
    intro pre suf hfd
    simp only [List.nodup_cons] at hnd
    have hself_t : ∀ x ∈ t, ∀ y ∈ f x, y = d ↔ x = d ∧ y = d :=
      fun x hx => hself x (List.mem_cons_of_mem _ hx)
    by_cases had : a = d
    · subst had
      have hnot_t : ∀ x ∈ t, x ≠ a := fun x hx h => hnd.1 (h ▸ hx)
      have hmap_t : (t.flatMap fun x => if x = a then pre ++ ins ++ a :: suf else f x) = t.flatMap f := by
        apply List.flatMap_congr; intro x hx; simp [hnot_t x hx]
      simp only [List.flatMap_cons, ↓reduceIte, hmap_t]
      rw [hfd, List.append_assoc, List.cons_append]
      rw [spliceBefore_eq_split ins pre (suf ++ t.flatMap f) (hf_d pre suf hfd)]
      simp [List.append_assoc]
    · have hd_t : d ∈ t := (List.mem_cons.mp hd).resolve_left (Ne.symm had)
      have hnot_fa : d ∉ f a := fun h => had ((hself a List.mem_cons_self d h).mp rfl).1
      have hsp_app : ∀ xs ys : List ℕ, d ∉ xs → spliceBefore (xs ++ ys) d ins = xs ++ spliceBefore ys d ins := by
        intro xs ys hnx; induction xs with
        | nil => rfl
        | cons u us ihu =>
          have hne : u ≠ d := fun h => hnx (h ▸ List.mem_cons_self)
          simp only [List.cons_append, spliceBefore, hne, ↓reduceIte]
          congr 1; exact ihu (fun h => hnx (List.mem_cons_of_mem _ h))
      simp only [List.flatMap_cons, had, ↓reduceIte]
      rw [hsp_app (f a) (t.flatMap f) hnot_fa, ih hnd.2 hd_t hself_t pre suf hfd]

private theorem parBeforeDarts_concat (m0 : ℕ) (ds : List ℕ) (d0 d : ℕ) :
    PosRot.parBeforeDarts m0 (ds ++ [d0]) d =
      PosRot.parBeforeDarts m0 ds d ++ (if twin d0 = d then [2 * (m0 + ds.length) + 1] else []) := by
  unfold PosRot.parBeforeDarts
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

private theorem parAfterDarts_concat (m0 : ℕ) (ds : List ℕ) (d0 d : ℕ) :
    PosRot.parAfterDarts m0 (ds ++ [d0]) d =
      (if d0 = d then [2 * (m0 + ds.length)] else []) ++ PosRot.parAfterDarts m0 ds d := by
  unfold PosRot.parAfterDarts
  rw [List.zipIdx_append, List.filter_append, List.map_append, List.reverse_append]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

private theorem loopAfterDarts_concat (m0 : ℕ) (ls : List ℕ) (d0 d : ℕ) :
    PosRot.loopAfterDarts m0 (ls ++ [d0]) d =
      (if d0 = d then [2 * (m0 + ls.length), 2 * (m0 + ls.length) + 1] else []) ++
        PosRot.loopAfterDarts m0 ls d := by
  unfold PosRot.loopAfterDarts
  rw [List.zipIdx_append, List.filter_append, List.reverse_append, List.flatMap_append]
  simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

public theorem PosRot.parEnter_concat (m0 : ℕ) (ds : List ℕ) (d0 z : ℕ) :
    PosRot.parEnter m0 (ds ++ [d0]) z =
      if PosRot.parEnter m0 ds z = twin d0 then 2 * (m0 + ds.length) + 1 else PosRot.parEnter m0 ds z := by
  induction ds generalizing m0 z with
  | nil => simp [PosRot.parEnter]
  | cons a t ih =>
    simp only [List.cons_append, PosRot.parEnter, List.length_cons]
    rw [ih (m0 + 1) _]
    have hadd : m0 + 1 + t.length = m0 + (t.length + 1) := by wr_omega
    simp only [hadd]
    rfl

public theorem PosRot.parEnter_lt {m0 : ℕ} {ds : List ℕ} {z : ℕ} (hz : z < 2 * m0) :
    PosRot.parEnter m0 ds z < 2 * (m0 + ds.length) := by
  induction ds generalizing m0 z with
  | nil => simpa [PosRot.parEnter] using hz
  | cons d t ih =>
    simp only [PosRot.parEnter, List.length_cons]
    have hz1 : (if z = twin d then 2 * m0 + 1 else z) < 2 * (m0 + 1) := by split_ifs <;> wr_omega
    have := ih hz1
    wr_omega

namespace PosRot

public section

/-- Batch `addParallelSeq` preserves validity, closedness, Euler characteristic, vertex count,
and has exact edge count, `ends`, `origin`, and `rot` lists. -/
theorem addParallelSeq_basic {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    (ds : List ℕ) (hds : ∀ d ∈ ds, d < 2 * P.m ∧ P.origin d ≠ P.target d) :
    let P' := P.addParallelSeq ds
    P'.IsValid ∧ P'.toMap.IsClosed ∧ P'.toMap.eulerChar = P.toMap.eulerChar ∧
    P'.n = P.n ∧ P'.m = P.m + ds.length ∧
    P'.ends = P.ends ++ ds.map (fun d => (P.origin d, P.target d)) ∧
    (∀ z < 2 * P.m, P'.origin z = P.origin z) ∧
    (∀ u < P.n, P'.rot.getD u [] =
      (P.rot.getD u []).flatMap fun d => parBeforeDarts P.m ds d ++ [d] ++ parAfterDarts P.m ds d) := by
  induction ds using List.reverseRecOn with
  | nil =>
    refine ⟨hP, hCl, rfl, rfl, rfl, by simp [addParallelSeq], fun _ _ => rfl, fun u _ => ?_⟩
    simp [addParallelSeq, parBeforeDarts, parAfterDarts]
  | append_singleton ds d0 ih =>
    have hds_pre : ∀ d ∈ ds, d < 2 * P.m ∧ P.origin d ≠ P.target d :=
      fun d hd => hds d (List.mem_append_left _ hd)
    have hd0 : d0 < 2 * P.m ∧ P.origin d0 ≠ P.target d0 :=
      hds d0 (List.mem_append_right _ (List.mem_singleton_self d0))
    obtain ⟨hP1, hCl1, hχ1, hn1, hm1, hends1, horig1, hrot1⟩ := ih hds_pre
    wr_set P1 := P.addParallelSeq ds
    have hP'_eq : P.addParallelSeq (ds ++ [d0]) = P1.addParallel d0 := by
      simp [addParallelSeq, P1]
    have hd0_1 : d0 < 2 * P1.m := by wr_omega
    have htw0_1 : twin d0 < 2 * P.m := twin_lt hd0.1
    have horig_d0 : P1.origin d0 = P.origin d0 := horig1 d0 hd0.1
    have htarg_d0 : P1.target d0 = P.target d0 := horig1 (twin d0) htw0_1
    have hne_1 : P1.origin d0 ≠ P1.target d0 := by rw [horig_d0, htarg_d0]; exact hd0.2
    obtain ⟨hP2, hCl2, hχ2⟩ := P1.addParallel_sphere hP1 hCl1 hd0_1 hne_1
    rw [hP'_eq]
    refine ⟨hP2, hCl2, hχ2.trans hχ1, hn1, by dsimp [addParallel]; simp; wr_omega, ?_, ?_, ?_⟩
    · simp only [addParallel, hends1, List.map_append, List.map_singleton, List.append_assoc,
        horig_d0, htarg_d0]
    · intro z hz
      have hz1 : z < 2 * P1.m := by wr_omega
      have hlen1 : P1.ends.length = P1.m := hP1.ends_len
      have he1 : z / 2 < P1.ends.length := by wr_omega
      have he2 : z / 2 < (P1.ends ++ [(P1.origin d0, P1.target d0)]).length := by simp; wr_omega
      have hstep : (P1.addParallel d0).origin z = P1.origin z := by
        change (if z % 2 = 0 then ((P1.ends ++ [(P1.origin d0, P1.target d0)]).getD (z / 2) (0, 0)).1
          else ((P1.ends ++ [(P1.origin d0, P1.target d0)]).getD (z / 2) (0, 0)).2) =
          if z % 2 = 0 then (P1.ends.getD (z / 2) (0, 0)).1 else (P1.ends.getD (z / 2) (0, 0)).2
        rw [list_getD_eq_getElem _ _ _ he2, list_getD_eq_getElem _ _ _ he1, List.getElem_append_left he1]
      exact hstep.trans (horig1 z hz)
    · intro u hu
      have hu1 : u < P1.n := by wr_omega
      have hlen_r : u < (P1.addParallel d0).rot.length := by simp [addParallel, hP1.rot_len, hu1]
      have hrot_step : (P1.addParallel d0).rot.getD u [] =
          if u = P.origin d0 then spliceAfter (P1.rot.getD u []) d0 [2 * (P.m + ds.length)]
          else if u = P.target d0 then spliceBefore (P1.rot.getD u []) (twin d0) [2 * (P.m + ds.length) + 1]
          else P1.rot.getD u [] := by
        rw [list_getD_eq_getElem _ _ _ hlen_r]
        simp only [addParallel, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, horig_d0, htarg_d0, hm1]
        have hu1' : u < P1.rot.length := by rw [hP1.rot_len]; exact hu1
        split_ifs <;> rw [list_getD_eq_getElem _ _ _ hu1']
      rw [hrot_step, hrot1 u hu]
      let f : ℕ → List ℕ := fun d => parBeforeDarts P.m ds d ++ [d] ++ parAfterDarts P.m ds d
      have hmem_ge : ∀ x y, y ∈ parBeforeDarts P.m ds x ∨ y ∈ parAfterDarts P.m ds x → 2 * P.m ≤ y := by
        intro x y hy
        rcases hy with hy | hy
        · simp only [parBeforeDarts, List.mem_map] at hy
          obtain ⟨p, _, rfl⟩ := hy; wr_omega
        · simp only [parAfterDarts, List.mem_reverse, List.mem_map] at hy
          obtain ⟨p, _, rfl⟩ := hy; wr_omega
      have hnd_u : (P.rot.getD u []).Nodup := P.rot_nodup hP hu
      split_ifs with h1 h2
      · have hd0_mem : d0 ∈ P.rot.getD u [] := h1 ▸ P.mem_rot_of_lt hP hd0.1
        have hself : ∀ x ∈ P.rot.getD u [], ∀ y ∈ f x, y = d0 ↔ x = d0 ∧ y = d0 := by
          intro x _ y hy
          constructor
          · intro hEq; subst hEq
            simp only [f, List.mem_append, List.mem_singleton] at hy
            rcases hy with (h | rfl) | h
            · exact absurd (hmem_ge x y (Or.inl h)) (by wr_omega)
            · exact ⟨rfl, rfl⟩
            · exact absurd (hmem_ge x y (Or.inr h)) (by wr_omega)
          · exact fun h => h.2
        have hfd : f d0 = parBeforeDarts P.m ds d0 ++ d0 :: parAfterDarts P.m ds d0 := by
          simp [f, List.append_assoc]
        have hnot_pre : d0 ∉ parBeforeDarts P.m ds d0 := fun h =>
          absurd (hmem_ge d0 d0 (Or.inl h)) (by wr_omega)
        rw [spliceAfter_flatMap (P.rot.getD u []) f d0 [2 * (P.m + ds.length)] hnd_u hd0_mem
          hself (fun pre suf h => by
            intro hmem
            have hnd_fd : (f d0).Nodup := by
              have hnd1 := P1.rot_nodup hP1 hu1
              rw [hrot1 u hu] at hnd1
              have hsub : (f d0).Sublist ((P.rot.getD u []).flatMap f) := by
                obtain ⟨a, b, hab⟩ := List.append_of_mem hd0_mem
                rw [hab, List.flatMap_append, List.flatMap_cons]
                exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
              exact hnd1.sublist hsub
            rw [h] at hnd_fd
            exact (List.nodup_append.mp hnd_fd).2.2 _ hmem _ List.mem_cons_self rfl) _ _ hfd]
        apply List.flatMap_congr; intro x hx
        have htw_ne : twin d0 ≠ x := fun h => by
          have := congrArg P.origin h
          rw [show P.origin (twin d0) = P.target d0 from rfl, (hP.rot_mem u hu x hx).2, h1] at this
          exact hd0.2 this.symm
        rw [parBeforeDarts_concat, parAfterDarts_concat]
        simp only [htw_ne, ↓reduceIte, List.append_nil]
        by_cases hx' : x = d0
        · subst hx'; simp [List.append_assoc]
        · have hxne : d0 ≠ x := Ne.symm hx'
          simp [f, hx', hxne]
      · have htw_mem : twin d0 ∈ P.rot.getD u [] := h2 ▸ P.mem_rot_of_lt hP htw0_1
        have hself : ∀ x ∈ P.rot.getD u [], ∀ y ∈ f x, y = twin d0 ↔ x = twin d0 ∧ y = twin d0 := by
          intro x _ y hy
          constructor
          · intro hEq; subst hEq
            simp only [f, List.mem_append, List.mem_singleton] at hy
            rcases hy with (h | rfl) | h
            · exact absurd (hmem_ge x (twin d0) (Or.inl h)) (by wr_omega)
            · exact ⟨rfl, rfl⟩
            · exact absurd (hmem_ge x (twin d0) (Or.inr h)) (by wr_omega)
          · exact fun h => h.2
        have hfd : f (twin d0) = parBeforeDarts P.m ds (twin d0) ++ twin d0 :: parAfterDarts P.m ds (twin d0) := by
          simp [f, List.append_assoc]
        have hnot_pre : twin d0 ∉ parBeforeDarts P.m ds (twin d0) := fun h =>
          absurd (hmem_ge _ _ (Or.inl h)) (by wr_omega)
        rw [spliceBefore_flatMap (P.rot.getD u []) f (twin d0) [2 * (P.m + ds.length) + 1] hnd_u htw_mem
          hself (fun pre suf h => by
            intro hmem
            have hnd_fd : (f (twin d0)).Nodup := by
              have hnd1 := P1.rot_nodup hP1 hu1
              rw [hrot1 u hu] at hnd1
              have hsub : (f (twin d0)).Sublist ((P.rot.getD u []).flatMap f) := by
                obtain ⟨a, b, hab⟩ := List.append_of_mem htw_mem
                rw [hab, List.flatMap_append, List.flatMap_cons]
                exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
              exact hnd1.sublist hsub
            rw [h] at hnd_fd
            exact (List.nodup_append.mp hnd_fd).2.2 (twin d0) hmem (twin d0) List.mem_cons_self rfl) _ _ hfd]
        apply List.flatMap_congr; intro x hx
        have hd0_ne : d0 ≠ x := fun h => by
          have := (hP.rot_mem u hu x hx).2
          rw [← h] at this; exact h1 this.symm
        rw [parBeforeDarts_concat, parAfterDarts_concat]
        simp only [hd0_ne, ↓reduceIte, List.nil_append]
        by_cases hx' : x = twin d0
        · subst hx'; simp [List.append_assoc]
        · have hxne : twin d0 ≠ x := Ne.symm hx'
          simp [f, hx', hxne]
      · apply List.flatMap_congr; intro x hx
        have hd0_ne : d0 ≠ x := fun h => h1 ((hP.rot_mem u hu x hx).2.symm.trans (congrArg P.origin h.symm))
        have htw_ne : twin d0 ≠ x := fun h => h2 ((hP.rot_mem u hu x hx).2.symm.trans (congrArg P.origin h.symm))
        rw [parBeforeDarts_concat, parAfterDarts_concat]
        simp [hd0_ne, htw_ne]

/-- Exact face tracking of `addParallelSeq P ds`:
1. Every new edge `P.m + i` (`i < ds.length`) bounds a digon face `f_i = 4 * (P.m + i)` of
   `faceLength = 2` with corner 0 at `P.origin ds[i]` and corner 1 at `P.target ds[i]`.
2. Distinct new digons `f_i, f_j` (`i ≠ j`) are in distinct faces.
3. If `ds[i]` does not recur at any `j > i`, then `f_i` contains the even flag `2 * twin ds[i]`.
4. Every old even flag `2 * z` (`z < 2 * P.m`) maps via `parEnter P.m ds z` to a flag with the
   same origin, commuting with `faceStep` (`faceLength` and corner origins preserved), disjoint
   from every new digon `f_i`, and preserving `SameFace` on old even flags. -/
theorem addParallelSeq_faces {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    (ds : List ℕ) (hds : ∀ d ∈ ds, d < 2 * P.m ∧ P.origin d ≠ P.target d) :
    let P' := P.addParallelSeq ds
    let hm : P'.m = P.m + ds.length := (P.addParallelSeq_basic hP hCl ds hds).2.2.2.2.1
    let fDig : Fin ds.length → Fin P'.toMap.F := fun i =>
      ⟨4 * (P.m + i.1), by dsimp [toMap]; wr_omega⟩
    let ent : ∀ z < 2 * P.m, Fin P'.toMap.F := fun z hz =>
      ⟨2 * parEnter P.m ds z, by dsimp [toMap]; have := parEnter_lt (m0 := P.m) (ds := ds) hz; wr_omega⟩
    (∀ i : Fin ds.length,
      P'.toMap.faceLength (fDig i) = 2 ∧
      P'.origin ((fDig i).1 / 2) = P.origin ds[i] ∧
      P'.origin ((P'.toMap.faceStep (fDig i)).1 / 2) = P.target ds[i] ∧
      ((∀ j : Fin ds.length, i.1 < j.1 → ds[j] ≠ ds[i]) →
        P'.toMap.SameFace (fDig i) ⟨2 * twin ds[i], by
          dsimp [toMap]; have := twin_lt (hds _ (List.getElem_mem i.2)).1; wr_omega⟩)) ∧
    (∀ i j : Fin ds.length, i ≠ j → ¬ P'.toMap.SameFace (fDig i) (fDig j)) ∧
    (∀ z (hz : z < 2 * P.m),
      P'.origin (parEnter P.m ds z) = P.origin z ∧
      P'.toMap.faceStep (ent z hz) = ent (P.nextDart (twin z)) (P.nextDart_lt hP (twin_lt hz)) ∧
      (∀ i : Fin ds.length, ¬ P'.toMap.SameFace (fDig i) (ent z hz))) := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro P' hm fDig ent
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun z hz => ?_⟩
    refine ⟨rfl, ?_, fun i => Fin.elim0 i⟩
    apply Fin.ext
    simpa [P', addParallelSeq, ent, parEnter] using congrArg Fin.val (P.toMap_faceStep_even hP z hz)
  | append_singleton ds d0 ih =>
    have hds_pre : ∀ d ∈ ds, d < 2 * P.m ∧ P.origin d ≠ P.target d :=
      fun d hd => hds d (List.mem_append_left _ hd)
    have hd0 : d0 < 2 * P.m ∧ P.origin d0 ≠ P.target d0 :=
      hds d0 (List.mem_append_right _ (List.mem_singleton_self d0))
    obtain ⟨hP1, hCl1, _, _, hm1, _, horig1, _⟩ := P.addParallelSeq_basic hP hCl ds hds_pre
    obtain ⟨hDig1, hDisj1, hOld1⟩ := ih hds_pre
    wr_set P1 := P.addParallelSeq ds
    have hP'_eq : P.addParallelSeq (ds ++ [d0]) = P1.addParallel d0 := by
      simp [addParallelSeq, P1]
    have hd0_1 : d0 < 2 * P1.m := by wr_omega
    have hne_1 : P1.origin d0 ≠ P1.target d0 := by
      unfold target; rw [horig1 d0 hd0.1, horig1 (twin d0) (twin_lt hd0.1)]; exact hd0.2
    have hP2 := (P1.addParallel_sphere hP1 hCl1 hd0_1 hne_1).1
    have hCl2 := (P1.addParallel_sphere hP1 hCl1 hd0_1 hne_1).2.1
    obtain ⟨hf1_new, hf2_new, hfl_new, hstep_new⟩ := P1.addParallel_faces hP1 hCl1 hd0_1 hne_1
    -- Helper: lift any even-flag cycle of `P1` via `enter_step` to `P1.addParallel d0`.
    let enter1 : ℕ → ℕ := fun z => if z = twin d0 then 2 * P1.m + 1 else z
    let lift1 : ∀ z < 2 * P1.m, Fin (P1.addParallel d0).toMap.F := fun z hz =>
      ⟨2 * enter1 z, by dsimp [addParallel, toMap, enter1]; split_ifs <;> wr_omega⟩
    have hlift1_step : ∀ (z : ℕ) (hz : z < 2 * P1.m),
        (P1.addParallel d0).toMap.faceStep (lift1 z hz) =
          lift1 (P1.nextDart (twin z)) (P1.nextDart_lt hP1 (twin_lt hz)) := fun z hz =>
      (hstep_new z hz).2.1
    have hlift1_iter : ∀ (k : ℕ) (z : ℕ) (hz : z < 2 * P1.m),
        ∃ z_k, ∃ hzk : z_k < 2 * P1.m,
          P1.toMap.faceStep^[k] ⟨2 * z, by dsimp [toMap]; wr_omega⟩ = ⟨2 * z_k, by dsimp [toMap]; wr_omega⟩ ∧
          (P1.addParallel d0).toMap.faceStep^[k] (lift1 z hz) = lift1 z_k hzk := by
      intro k
      induction k with
      | zero => intro z hz; exact ⟨z, hz, rfl, rfl⟩
      | succ k ihk =>
        intro z hz
        obtain ⟨zk, hzk, h1, h2⟩ := ihk z hz
        refine ⟨P1.nextDart (twin zk), P1.nextDart_lt hP1 (twin_lt hzk), ?_, ?_⟩
        · rw [Function.iterate_succ_apply', h1, P1.toMap_faceStep_even hP1 zk hzk]
        · rw [Function.iterate_succ_apply', h2, hlift1_step zk hzk]
    have hlift1_inj : ∀ z₁ (hz₁ : z₁ < 2 * P1.m) z₂ (hz₂ : z₂ < 2 * P1.m),
        lift1 z₁ hz₁ = lift1 z₂ hz₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ h
      have hv := congrArg Fin.val h; dsimp only [lift1, enter1] at hv
      split_ifs at hv with h1 h2 <;> wr_omega
    have hlift1_fl : ∀ z (hz : z < 2 * P1.m),
        (P1.addParallel d0).toMap.faceLength (lift1 z hz) = P1.toMap.faceLength ⟨2 * z, by dsimp [toMap]; wr_omega⟩ := by
      intro z hz
      unfold Map.faceLength
      rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro k
      obtain ⟨zk, hzk, h1, h2⟩ := hlift1_iter k z hz
      change (P1.addParallel d0).toMap.faceStep^[k] (lift1 z hz) = lift1 z hz ↔
        P1.toMap.faceStep^[k] ⟨2 * z, _⟩ = ⟨2 * z, _⟩
      rw [h1, h2]
      constructor
      · intro h; exact Fin.ext (by dsimp only; have := hlift1_inj _ hzk _ hz h; wr_omega)
      · intro h; have hzEq : zk = z := by have := congrArg Fin.val h; dsimp at this; wr_omega
        subst hzEq; rfl
    have hlift1_sameFace : ∀ z₁ (hz₁ : z₁ < 2 * P1.m) z₂ (hz₂ : z₂ < 2 * P1.m),
        (P1.addParallel d0).toMap.SameFace (lift1 z₁ hz₁) (lift1 z₂ hz₂) →
        P1.toMap.SameFace ⟨2 * z₁, by dsimp [toMap]; wr_omega⟩ ⟨2 * z₂, by dsimp [toMap]; wr_omega⟩ := by
      intro z₁ hz₁ z₂ hz₂ hsf
      rcases (hCl2.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨zk, hzk, h1, h2⟩ := hlift1_iter k z₁ hz₁
        rw [h2] at hk
        have hzEq := hlift1_inj _ hzk _ hz₂ hk
        subst hzEq
        rw [← h1]; exact P1.toMap.sameFace_faceStep_iterate _ k
      · exfalso
        -- Odd orbit stays odd, while `lift1 z₂` is even.
        have hstep_odd : ∀ (w : Fin (P1.addParallel d0).toMap.F), w.1 % 2 = 1 →
            ((P1.addParallel d0).toMap.faceStep w).1 % 2 = 1 := by
          intro w hw
          have hltw : w.1 / 2 < 2 * (P1.addParallel d0).m := by have := w.2; dsimp [toMap] at *; wr_omega
          have hw' : w = ⟨2 * (w.1 / 2) + 1, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          have ht0w : (P1.addParallel d0).toMap.t0 w = ⟨2 * twin (w.1 / 2), by dsimp [toMap]; have := twin_lt hltw; wr_omega⟩ := by
            conv_lhs => rw [hw']; exact (P1.addParallel d0).toMap_t0_odd _ hltw
          change ((P1.addParallel d0).toMap.t1 ((P1.addParallel d0).toMap.t0 w)).1 % 2 = 1
          rw [ht0w, (P1.addParallel d0).toMap_t1_even hP2 _ (twin_lt hltw)]; dsimp only; wr_omega
        have ht0_odd : ((P1.addParallel d0).toMap.t0 (lift1 z₁ hz₁)).1 % 2 = 1 := by
          dsimp [lift1, toMap]; wr_omega
        have hiter_odd : ∀ m, ((P1.addParallel d0).toMap.faceStep^[m] ((P1.addParallel d0).toMap.t0 (lift1 z₁ hz₁))).1 % 2 = 1 := by
          intro m; induction m with
          | zero => exact ht0_odd
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hstep_odd _ ihm
        have hmod := hiter_odd k
        rw [hk] at hmod; dsimp [lift1] at hmod; wr_omega
    -- Now assemble the 3 claims for `ds ++ [d0]`!
    intro P' hm fDig ent
    -- Bridge `P'` with `P1.addParallel d0` using `hP'_eq`.
    have hcast : ∀ (n1 n2 : ℕ) (h1 : n1 < P'.toMap.F) (h2 : n2 < (P1.addParallel d0).toMap.F),
        n1 = n2 →
        (P'.toMap.faceLength ⟨n1, h1⟩ = (P1.addParallel d0).toMap.faceLength ⟨n2, h2⟩) ∧
        (P'.toMap.faceStep ⟨n1, h1⟩).1 = ((P1.addParallel d0).toMap.faceStep ⟨n2, h2⟩).1 := by
      suffices ∀ (Q : PosRot), Q = P1.addParallel d0 →
          ∀ (n1 n2 : ℕ) (h1 : n1 < Q.toMap.F) (h2 : n2 < (P1.addParallel d0).toMap.F),
            n1 = n2 →
            (Q.toMap.faceLength ⟨n1, h1⟩ = (P1.addParallel d0).toMap.faceLength ⟨n2, h2⟩) ∧
            (Q.toMap.faceStep ⟨n1, h1⟩).1 = ((P1.addParallel d0).toMap.faceStep ⟨n2, h2⟩).1 from
        this P' hP'_eq
      rintro Q rfl n1 n2 h1 h2 rfl; exact ⟨rfl, rfl⟩
    have hsf_cast : ∀ (n1 n2 : ℕ) (h1 : n1 < P'.toMap.F) (h2 : n2 < P'.toMap.F)
        (h1' : n1 < (P1.addParallel d0).toMap.F) (h2' : n2 < (P1.addParallel d0).toMap.F),
        P'.toMap.SameFace ⟨n1, h1⟩ ⟨n2, h2⟩ ↔
          (P1.addParallel d0).toMap.SameFace ⟨n1, h1'⟩ ⟨n2, h2'⟩ := by
      suffices ∀ (Q : PosRot), Q = P1.addParallel d0 →
          ∀ (n1 n2 : ℕ) (h1 : n1 < Q.toMap.F) (h2 : n2 < Q.toMap.F)
            (h1' : n1 < (P1.addParallel d0).toMap.F) (h2' : n2 < (P1.addParallel d0).toMap.F),
            Q.toMap.SameFace ⟨n1, h1⟩ ⟨n2, h2⟩ ↔
              (P1.addParallel d0).toMap.SameFace ⟨n1, h1'⟩ ⟨n2, h2'⟩ from
        this P' hP'_eq
      rintro Q rfl n1 n2 h1 h2 h1' h2'; exact Iff.rfl
    have hdig_lt : ∀ (i : Fin (ds ++ [d0]).length), i.1 < ds.length →
        let d_i := 2 * (P.m + i.1)
        d_i < 2 * P1.m ∧ enter1 d_i = d_i := fun i hi => by
      have htw_lt : twin d0 < 2 * P.m := twin_lt hd0.1
      refine ⟨by wr_omega, ?_⟩
      dsimp only [enter1]; split_ifs <;> wr_omega
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 < ds.length
      · let i1 : Fin ds.length := ⟨i.1, hi⟩
        have hget_i : (ds ++ [d0])[i] = ds[i1] := by
          simp only [Fin.getElem_fin, i1]; exact List.getElem_append_left hi
        obtain ⟨hfl_i1, horig0_i1, horig1_i1, htw_i1⟩ := hDig1 i1
        have hd_i : 2 * (P.m + i.1) < 2 * P1.m := by wr_omega
        have hent_i : enter1 (2 * (P.m + i.1)) = 2 * (P.m + i.1) := (hdig_lt i hi).2
        have hfDig_eq : (fDig i).1 = (lift1 (2 * (P.m + i.1)) hd_i).1 := by
          dsimp [fDig, lift1]; rw [hent_i]; wr_omega
        obtain ⟨hfl_c, hstep_c⟩ := hcast _ _ (fDig i).2 (lift1 (2 * (P.m + i.1)) hd_i).2 hfDig_eq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hfl_c, hlift1_fl _ hd_i]
          have heq1 : (⟨2 * (2 * (P.m + i.1)), by dsimp [toMap]; wr_omega⟩ : Fin P1.toMap.F) =
              ⟨4 * (P.m + i1.1), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp only [i1]; wr_omega)
          rw [heq1]; exact hfl_i1
        · rw [hget_i, show (fDig i).1 / 2 = 2 * (P.m + i.1) by dsimp [fDig]; wr_omega]
          change (P.addParallelSeq (ds ++ [d0])).origin (2 * (P.m + i.1)) = P.origin ds[i1]
          rw [hP'_eq]
          have hor_eq : P1.origin (2 * (P.m + i.1)) = P.origin ds[i1] := by
            dsimp only [P1]
            simpa [show 4 * (P.m + i1.1) / 2 = 2 * (P.m + i.1) by dsimp only [i1]; wr_omega] using horig0_i1
          have hstep_o : (P1.addParallel d0).origin (2 * (P.m + i.1)) = P1.origin (2 * (P.m + i.1)) := by
            simpa [enter1, hent_i] using (hstep_new (2 * (P.m + i.1)) hd_i).1
          exact hstep_o.trans hor_eq
        · rw [hget_i, hstep_c, hlift1_step _ hd_i]
          dsimp only [lift1]
          rw [show 2 * enter1 (P1.nextDart (twin (2 * (P.m + i.1)))) / 2 =
              enter1 (P1.nextDart (twin (2 * (P.m + i.1)))) by wr_omega]
          change (P.addParallelSeq (ds ++ [d0])).origin _ = P.target ds[i1]
          rw [hP'_eq, (hstep_new _ (P1.nextDart_lt hP1 (twin_lt hd_i))).1]
          have hfs1 : (P1.toMap.faceStep ⟨4 * (P.m + i1.1), by dsimp [toMap]; wr_omega⟩).1 / 2 =
              P1.nextDart (twin (2 * (P.m + i.1))) := by
            have h1 := congrArg Fin.val (P1.toMap_faceStep_even hP1 (2 * (P.m + i.1)) hd_i)
            have h2 : (⟨2 * (2 * (P.m + i.1)), by dsimp [toMap]; wr_omega⟩ : Fin P1.toMap.F) =
                ⟨4 * (P.m + i1.1), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp only [i1]; wr_omega)
            rw [h2] at h1; dsimp only at h1; rw [h1]; wr_omega
          rw [← hfs1]; exact horig1_i1
        · intro hlast
          have hlast1 : ∀ j : Fin ds.length, i1.1 < j.1 → ds[j] ≠ ds[i1] := fun j hij => by
            have := hlast ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩ hij
            simpa [List.getElem_append_left j.2, List.getElem_append_left hi, i1] using this
          have hne_d0 : d0 ≠ ds[i1] := by
            have := hlast ⟨ds.length, by simp⟩ hi
            simpa [List.getElem_append_right (le_refl _), List.getElem_append_left hi, i1] using this
          have htw_ne : twin ds[i1] ≠ twin d0 := fun h => hne_d0 (by rw [← twin_invol d0, ← h, twin_invol])
          have hsf1 := htw_i1 hlast1
          have htw_lt1 : twin ds[i1] < 2 * P1.m := by
            have := twin_lt (hds_pre _ (List.getElem_mem hi)).1
            dsimp only [Fin.getElem_fin, i1]; wr_omega
          have hent_tw : enter1 (twin ds[i1]) = twin ds[i1] := by dsimp only [enter1]; rw [ite_eq_right (fun h => absurd h htw_ne)]
          -- Lift `SameFace` from `P1` to `P1.addParallel d0` along the even-flag orbit!
          rcases (hCl1.sameFace_iff_orbits).mp hsf1 with ⟨k, hk⟩ | ⟨k, hk⟩
          · obtain ⟨zk, hzk, h1, h2⟩ := hlift1_iter k (2 * (P.m + i.1)) hd_i
            have hEq1 : (⟨2 * (2 * (P.m + i.1)), by dsimp [toMap]; wr_omega⟩ : Fin P1.toMap.F) =
                ⟨4 * (P.m + i1.1), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp only [i1]; wr_omega)
            rw [hEq1, hk] at h1
            have hzk_eq : zk = twin ds[i1] := by
              have h := congrArg Fin.val h1
              dsimp only [Fin.getElem_fin] at h ⊢; wr_omega
            have hF_tw : 2 * twin (ds ++ [d0])[i] < (P1.addParallel d0).toMap.F := by
              dsimp [addParallel, toMap]; have := twin_lt (hds _ (List.getElem_mem i.2)).1; wr_omega
            have hFi : (fDig i).1 < (P1.addParallel d0).toMap.F := by
              dsimp [fDig, addParallel, toMap]; wr_omega
            rw [hsf_cast _ _ _ _ hFi hF_tw]
            have hgoal1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
                lift1 (2 * (P.m + i.1)) hd_i := Fin.ext hfDig_eq
            have hval2 : 2 * twin (ds ++ [d0])[i] = 2 * enter1 zk := by
              rw [hget_i, hzk_eq, hent_tw]
            have hgoal2 : (⟨2 * twin (ds ++ [d0])[i], hF_tw⟩ :
                Fin (P1.addParallel d0).toMap.F) = lift1 zk hzk :=
              Fin.ext hval2
            rw [hgoal1, hgoal2, ← h2]
            exact (P1.addParallel d0).toMap.sameFace_faceStep_iterate _ k
          · exfalso
            have ht0_odd : (P1.toMap.t0 ⟨4 * (P.m + i1.1), by dsimp [toMap]; wr_omega⟩).1 % 2 = 1 := by
              dsimp [toMap]; wr_omega
            have hstep_odd : ∀ (w : Fin P1.toMap.F), w.1 % 2 = 1 → (P1.toMap.faceStep w).1 % 2 = 1 := by
              intro w hw
              have hltw : w.1 / 2 < 2 * P1.m := by have := w.2; dsimp [toMap] at *; wr_omega
              have hw' : w = ⟨2 * (w.1 / 2) + 1, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
              have ht0w : P1.toMap.t0 w = ⟨2 * twin (w.1 / 2), by dsimp [toMap]; have := twin_lt hltw; wr_omega⟩ := by
                conv_lhs => rw [hw']; exact P1.toMap_t0_odd _ hltw
              change (P1.toMap.t1 (P1.toMap.t0 w)).1 % 2 = 1
              rw [ht0w, P1.toMap_t1_even hP1 _ (twin_lt hltw)]; dsimp only; wr_omega
            have hiter_odd : ∀ m, (P1.toMap.faceStep^[m] (P1.toMap.t0 ⟨4 * (P.m + i1.1), by dsimp [toMap]; wr_omega⟩)).1 % 2 = 1 := by
              intro m; induction m with
              | zero => exact ht0_odd
              | succ m ihm => rw [Function.iterate_succ_apply']; exact hstep_odd _ ihm
            have hmod := hiter_odd k; rw [hk] at hmod; dsimp at hmod; wr_omega
      · have hi_eq : i.1 = ds.length := by have := i.2; simp at this; wr_omega
        have hget_i : (ds ++ [d0])[i] = d0 := by
          simp only [Fin.getElem_fin, hi_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        have hfDig_eq : (fDig i).1 = 2 * (2 * P1.m) := by dsimp [fDig]; wr_omega
        obtain ⟨hfl_c, hstep_c⟩ := hcast _ _ (fDig i).2 (by dsimp [addParallel, toMap]; wr_omega) hfDig_eq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hfl_c]; exact hfl_new
        · rw [hget_i, show (fDig i).1 / 2 = 2 * P1.m by wr_omega]
          change (P.addParallelSeq (ds ++ [d0])).origin (2 * P1.m) = P.origin d0
          rw [hP'_eq]
          have hlen1 : P1.ends.length = P1.m := hP1.ends_len
          have hlt1 : P1.m < (P1.ends ++ [(P1.origin d0, P1.target d0)]).length := by simp [hlen1]
          have hor_p0 : (P1.addParallel d0).origin (2 * P1.m) = P1.origin d0 := by
            change (if (2 * P1.m) % 2 = 0 then ((P1.ends ++ [(P1.origin d0, P1.target d0)]).getD ((2 * P1.m) / 2) (0, 0)).1
              else ((P1.ends ++ [(P1.origin d0, P1.target d0)]).getD ((2 * P1.m) / 2) (0, 0)).2) = P1.origin d0
            rw [show (2 * P1.m) % 2 = 0 by wr_omega, show (2 * P1.m) / 2 = P1.m by wr_omega]
            simp only [↓reduceIte]
            rw [list_getD_eq_getElem _ _ _ hlt1, List.getElem_append_right (le_of_eq hlen1)]; simp [hlen1]
          exact hor_p0.trans (horig1 d0 hd0.1)
        · rw [hget_i, hstep_c, hf1_new]
          change (P.addParallelSeq (ds ++ [d0])).origin (2 * twin d0 / 2) = P.target d0
          rw [hP'_eq, show 2 * twin d0 / 2 = twin d0 by wr_omega]
          have htw_lt : twin d0 < 2 * P.m := twin_lt hd0.1
          have hlen1 : P1.ends.length = P1.m := hP1.ends_len
          have he1 : twin d0 / 2 < P1.ends.length := by wr_omega
          have he2 : twin d0 / 2 < (P1.ends ++ [(P1.origin d0, P1.target d0)]).length := by simp; wr_omega
          have hor_tw : (P1.addParallel d0).origin (twin d0) = P1.origin (twin d0) := by
            change (if (twin d0) % 2 = 0 then ((P1.ends ++ [(P1.origin d0, P1.target d0)]).getD (twin d0 / 2) (0, 0)).1
              else ((P1.ends ++ [(P1.origin d0, P1.target d0)]).getD (twin d0 / 2) (0, 0)).2) =
              if (twin d0) % 2 = 0 then (P1.ends.getD (twin d0 / 2) (0, 0)).1 else (P1.ends.getD (twin d0 / 2) (0, 0)).2
            rw [list_getD_eq_getElem _ _ _ he2, list_getD_eq_getElem _ _ _ he1, List.getElem_append_left he1]
          exact hor_tw.trans (horig1 (twin d0) htw_lt)
        · intro _
          have hFi : (fDig i).1 < (P1.addParallel d0).toMap.F := by dsimp [fDig, addParallel, toMap]; wr_omega
          rw [hsf_cast _ _ _ _ hFi
            (by dsimp [addParallel, toMap]; have := twin_lt (hds _ (List.getElem_mem i.2)).1; wr_omega)]
          have h1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
              ⟨2 * (2 * P1.m), by dsimp [addParallel, toMap]; wr_omega⟩ := Fin.ext hfDig_eq
          have h2 : (⟨2 * twin (ds ++ [d0])[i], by
                dsimp [addParallel, toMap]; have := twin_lt (hds _ (List.getElem_mem i.2)).1; wr_omega⟩ :
              Fin (P1.addParallel d0).toMap.F) = ⟨2 * twin d0, by dsimp [addParallel, toMap]; have := twin_lt hd0_1; wr_omega⟩ :=
            Fin.ext (by dsimp only; rw [hget_i])
          rw [h1, h2, ← hf1_new]
          exact (P1.addParallel d0).toMap.sameFace_faceStep _
    · intro i j hij
      have hFi : (fDig i).1 < (P1.addParallel d0).toMap.F := by
        have hi2 : i.1 < ds.length + 1 := by simpa using i.2
        dsimp [fDig, addParallel, toMap]; wr_omega
      have hFj : (fDig j).1 < (P1.addParallel d0).toMap.F := by
        have hj2 : j.1 < ds.length + 1 := by simpa using j.2
        dsimp [fDig, addParallel, toMap]; wr_omega
      rw [hsf_cast _ _ _ _ hFi hFj]
      by_cases hi : i.1 < ds.length <;> by_cases hj : j.1 < ds.length
      · have hdi : 2 * (P.m + i.1) < 2 * P1.m := by wr_omega
        have hdj : 2 * (P.m + j.1) < 2 * P1.m := by wr_omega
        have he1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
            lift1 (2 * (P.m + i.1)) hdi := Fin.ext (by dsimp [fDig, lift1]; rw [(hdig_lt i hi).2]; wr_omega)
        have he2 : (⟨(fDig j).1, hFj⟩ : Fin (P1.addParallel d0).toMap.F) =
            lift1 (2 * (P.m + j.1)) hdj := Fin.ext (by dsimp [fDig, lift1]; rw [(hdig_lt j hj).2]; wr_omega)
        rw [he1, he2]
        intro hsf
        have hsf1 := hlift1_sameFace _ hdi _ hdj hsf
        have h1' : (⟨2 * (2 * (P.m + i.1)), by dsimp [toMap]; wr_omega⟩ : Fin P1.toMap.F) =
            ⟨4 * (P.m + i.1), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
        have h2' : (⟨2 * (2 * (P.m + j.1)), by dsimp [toMap]; wr_omega⟩ : Fin P1.toMap.F) =
            ⟨4 * (P.m + j.1), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
        rw [h1', h2'] at hsf1
        exact hDisj1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) hsf1
      · have hj_eq : j.1 = ds.length := by have := j.2; simp at this; wr_omega
        have hdi : 2 * (P.m + i.1) < 2 * P1.m := by wr_omega
        have he1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
            lift1 (2 * (P.m + i.1)) hdi := Fin.ext (by dsimp [fDig, lift1]; rw [(hdig_lt i hi).2]; wr_omega)
        have he2 : (⟨(fDig j).1, hFj⟩ : Fin (P1.addParallel d0).toMap.F) =
            ⟨2 * (2 * P1.m), by dsimp [addParallel, toMap]; wr_omega⟩ := Fin.ext (by dsimp [fDig]; wr_omega)
        rw [he1, he2]; exact fun h => (hstep_new (2 * (P.m + i.1)) hdi).2.2 h.symm
      · have hi_eq : i.1 = ds.length := by have := i.2; simp at this; wr_omega
        have hdj : 2 * (P.m + j.1) < 2 * P1.m := by wr_omega
        have he1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
            ⟨2 * (2 * P1.m), by dsimp [addParallel, toMap]; wr_omega⟩ := Fin.ext (by dsimp [fDig]; wr_omega)
        have he2 : (⟨(fDig j).1, hFj⟩ : Fin (P1.addParallel d0).toMap.F) =
            lift1 (2 * (P.m + j.1)) hdj := Fin.ext (by dsimp [fDig, lift1]; rw [(hdig_lt j hj).2]; wr_omega)
        rw [he1, he2]; exact (hstep_new (2 * (P.m + j.1)) hdj).2.2
      · have hi_eq : i.1 = ds.length := by have := i.2; simp at this; wr_omega
        have hj_eq : j.1 = ds.length := by have := j.2; simp at this; wr_omega
        exact absurd (Fin.ext (hi_eq.trans hj_eq.symm)) hij
    · intro z hz
      have hpe_lt : parEnter P.m ds z < 2 * P1.m := by
        rw [hm1]; exact parEnter_lt hz
      have hpe_concat : parEnter P.m (ds ++ [d0]) z = enter1 (parEnter P.m ds z) := by
        rw [parEnter_concat]; simp [enter1, hm1]
      obtain ⟨ho1, hst1, hnsf1⟩ := hOld1 z hz
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [P']; rw [hP'_eq, hpe_concat]
        exact (hstep_new (parEnter P.m ds z) hpe_lt).1.trans ho1
      · have hent_eq : (ent z hz).1 = (lift1 (parEnter P.m ds z) hpe_lt).1 := by
          dsimp [ent, lift1]; rw [hpe_concat]
        obtain ⟨_, hstep_c⟩ := hcast _ _ (ent z hz).2 (lift1 (parEnter P.m ds z) hpe_lt).2 hent_eq
        apply Fin.ext
        rw [hstep_c, hlift1_step _ hpe_lt]
        have hnxt1 : P1.nextDart (twin (parEnter P.m ds z)) = parEnter P.m ds (P.nextDart (twin z)) := by
          have h1 := congrArg Fin.val hst1
          have h2 := congrArg Fin.val (P1.toMap_faceStep_even hP1 (parEnter P.m ds z) hpe_lt)
          dsimp only [P1] at h2 ⊢
          dsimp only at h1 h2
          have h12 : 2 * (P.addParallelSeq ds).nextDart (twin (parEnter P.m ds z)) =
              2 * parEnter P.m ds (P.nextDart (twin z)) := h2.symm.trans h1
          wr_omega
        dsimp only [lift1, ent]
        rw [hnxt1, parEnter_concat]; simp [enter1, hm1]
      · intro i
        have hFi : (fDig i).1 < (P1.addParallel d0).toMap.F := by
          have hi2 : i.1 < ds.length + 1 := by simpa using i.2
          dsimp [fDig, addParallel, toMap]; wr_omega
        have hFz : (ent z hz).1 < (P1.addParallel d0).toMap.F := by
          dsimp [ent, addParallel, toMap]; have := parEnter_lt (m0 := P.m) (ds := ds ++ [d0]) hz; simp at this; wr_omega
        rw [hsf_cast _ _ _ _ hFi hFz]
        have hent_fin : (⟨(ent z hz).1, hFz⟩ : Fin (P1.addParallel d0).toMap.F) = lift1 (parEnter P.m ds z) hpe_lt :=
          Fin.ext (by dsimp [ent, lift1]; rw [hpe_concat])
        rw [hent_fin]
        by_cases hi : i.1 < ds.length
        · have hdi : 2 * (P.m + i.1) < 2 * P1.m := by wr_omega
          have he1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
              lift1 (2 * (P.m + i.1)) hdi := Fin.ext (by dsimp [fDig, lift1]; rw [(hdig_lt i hi).2]; wr_omega)
          rw [he1]
          intro hsf
          have hsf1 := hlift1_sameFace _ hdi _ hpe_lt hsf
          have h1' : (⟨2 * (2 * (P.m + i.1)), by dsimp [toMap]; wr_omega⟩ : Fin P1.toMap.F) =
              ⟨4 * (P.m + i.1), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
          rw [h1'] at hsf1
          exact hnsf1 ⟨i.1, hi⟩ hsf1
        · have hi_eq : i.1 = ds.length := by have := i.2; simp at this; wr_omega
          have he1 : (⟨(fDig i).1, hFi⟩ : Fin (P1.addParallel d0).toMap.F) =
              ⟨2 * (2 * P1.m), by dsimp [addParallel, toMap]; wr_omega⟩ := Fin.ext (by dsimp [fDig]; wr_omega)
          rw [he1]; exact (hstep_new (parEnter P.m ds z) hpe_lt).2.2

/-- Batch `addLoopSeq` preserves validity, closedness, Euler characteristic, vertex count,
and has exact edge count, `ends`, `origin`, and `rot` lists. -/
theorem addLoopSeq_basic {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    (ls : List ℕ) (hls : ∀ d ∈ ls, d < 2 * P.m) :
    let P' := P.addLoopSeq ls
    P'.IsValid ∧ P'.toMap.IsClosed ∧ P'.toMap.eulerChar = P.toMap.eulerChar ∧
    P'.n = P.n ∧ P'.m = P.m + ls.length ∧
    P'.ends = P.ends ++ ls.map (fun d => (P.origin d, P.origin d)) ∧
    (∀ z < 2 * P.m, P'.origin z = P.origin z) ∧
    (∀ u < P.n, P'.rot.getD u [] =
      (P.rot.getD u []).flatMap fun d => d :: loopAfterDarts P.m ls d) := by
  induction ls using List.reverseRecOn with
  | nil =>
    refine ⟨hP, hCl, rfl, rfl, rfl, by simp [addLoopSeq], fun _ _ => rfl, fun u _ => ?_⟩
    simp [addLoopSeq, loopAfterDarts]
  | append_singleton ls d0 ih =>
    have hls_pre : ∀ d ∈ ls, d < 2 * P.m := fun d hd => hls d (List.mem_append_left _ hd)
    have hd0 : d0 < 2 * P.m := hls d0 (List.mem_append_right _ (List.mem_singleton_self d0))
    obtain ⟨hP1, hCl1, hχ1, hn1, hm1, hends1, horig1, hrot1⟩ := ih hls_pre
    wr_set P1 := P.addLoopSeq ls
    have hP'_eq : P.addLoopSeq (ls ++ [d0]) = P1.addLoopAfter d0 := by
      simp [addLoopSeq, P1]
    have hd0_1 : d0 < 2 * P1.m := by wr_omega
    have horig_d0 : P1.origin d0 = P.origin d0 := horig1 d0 hd0
    obtain ⟨hP2, hCl2, hχ2⟩ := P1.addLoopAfter_sphere hP1 hCl1 hd0_1
    rw [hP'_eq]
    refine ⟨hP2, hCl2, hχ2.trans hχ1, hn1, by simp [addLoopAfter]; wr_omega, ?_, ?_, ?_⟩
    · simp only [addLoopAfter, hends1, List.map_append, List.map_singleton, List.append_assoc, horig_d0]
    · intro z hz
      have hlen1 : P1.ends.length = P1.m := hP1.ends_len
      have he1 : z / 2 < P1.ends.length := by wr_omega
      have he2 : z / 2 < (P1.ends ++ [(P1.origin d0, P1.origin d0)]).length := by simp; wr_omega
      have hstep : (P1.addLoopAfter d0).origin z = P1.origin z := by
        change (if z % 2 = 0 then ((P1.ends ++ [(P1.origin d0, P1.origin d0)]).getD (z / 2) (0, 0)).1
          else ((P1.ends ++ [(P1.origin d0, P1.origin d0)]).getD (z / 2) (0, 0)).2) =
          if z % 2 = 0 then (P1.ends.getD (z / 2) (0, 0)).1 else (P1.ends.getD (z / 2) (0, 0)).2
        rw [list_getD_eq_getElem _ _ _ he2, list_getD_eq_getElem _ _ _ he1, List.getElem_append_left he1]
      exact hstep.trans (horig1 z hz)
    · intro u hu
      have hu1 : u < P1.n := by wr_omega
      have hlen_r : u < (P1.addLoopAfter d0).rot.length := by simp [addLoopAfter, hP1.rot_len, hu1]
      have hrot_step : (P1.addLoopAfter d0).rot.getD u [] =
          if u = P.origin d0 then
            spliceAfter (P1.rot.getD u []) d0 [2 * (P.m + ls.length), 2 * (P.m + ls.length) + 1]
          else P1.rot.getD u [] := by
        rw [list_getD_eq_getElem _ _ _ hlen_r]
        simp only [addLoopAfter, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, horig_d0, hm1]
        have hu1' : u < P1.rot.length := by rw [hP1.rot_len]; exact hu1
        split_ifs <;> rw [list_getD_eq_getElem _ _ _ hu1']
      rw [hrot_step, hrot1 u hu]
      let f : ℕ → List ℕ := fun d => d :: loopAfterDarts P.m ls d
      have hmem_ge : ∀ x y, y ∈ loopAfterDarts P.m ls x → 2 * P.m ≤ y := by
        intro x y hy
        simp only [loopAfterDarts, List.mem_flatMap, List.mem_reverse, List.mem_cons,
          List.not_mem_nil, or_false] at hy
        obtain ⟨p, _, rfl | rfl⟩ := hy <;> wr_omega
      split_ifs with h1
      · have hd0_mem : d0 ∈ P.rot.getD u [] := h1 ▸ P.mem_rot_of_lt hP hd0
        have hself : ∀ x ∈ P.rot.getD u [], ∀ y ∈ f x, y = d0 ↔ x = d0 ∧ y = d0 := by
          intro x _ y hy
          constructor
          · intro hEq; subst hEq
            simp only [f, List.mem_cons] at hy
            rcases hy with rfl | h
            · exact ⟨rfl, rfl⟩
            · exact absurd (hmem_ge x y h) (by wr_omega)
          · exact fun h => h.2
        have hfd : f d0 = [] ++ d0 :: loopAfterDarts P.m ls d0 := rfl
        rw [spliceAfter_flatMap (P.rot.getD u []) f d0 [2 * (P.m + ls.length), 2 * (P.m + ls.length) + 1]
          (P.rot_nodup hP hu) hd0_mem hself (fun pre suf h => by
            intro hmem
            have hnd_fd : (f d0).Nodup := by
              have hnd1 := P1.rot_nodup hP1 hu1
              rw [hrot1 u hu] at hnd1
              have hsub : (f d0).Sublist ((P.rot.getD u []).flatMap f) := by
                obtain ⟨a, b, hab⟩ := List.append_of_mem hd0_mem
                rw [hab, List.flatMap_append, List.flatMap_cons]
                exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
              exact hnd1.sublist hsub
            rw [h] at hnd_fd
            exact (List.nodup_append.mp hnd_fd).2.2 d0 hmem d0 List.mem_cons_self rfl) _ _ hfd]
        apply List.flatMap_congr; intro x _
        rw [loopAfterDarts_concat]
        by_cases hx' : x = d0
        · subst hx'; simp
        · have hxne : d0 ≠ x := Ne.symm hx'
          simp [f, hx', hxne]
      · apply List.flatMap_congr; intro x hx
        have hd0_ne : d0 ≠ x := fun h => h1 ((hP.rot_mem u hu x hx).2.symm.trans (congrArg P.origin h.symm))
        rw [loopAfterDarts_concat]; simp [hd0_ne]

/-- Exact face tracking of `addLoopSeq P ls`:
1. Every new loop `i < ls.length` creates a monogon face `fMono i = 4 * (P.m + i) + 2` of
   `faceLength = 1` with `origin = P.origin ls[i]`.
2. Distinct new monogons `fMono i, fMono j` (`i ≠ j`) are in distinct faces.
3. Every old face `f` of `P` avoiding `{2 * twin d | d ∈ ls}` is completely untouched (`faceStep`,
   `faceLength`, `SameFace`) and disjoint from every new monogon. -/
theorem addLoopSeq_faces {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    (ls : List ℕ) (hls : ∀ d ∈ ls, d < 2 * P.m) :
    let P' := P.addLoopSeq ls
    let hm : P'.m = P.m + ls.length := (P.addLoopSeq_basic hP hCl ls hls).2.2.2.2.1
    let fMono : Fin ls.length → Fin P'.toMap.F := fun i =>
      ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩
    let emb : Fin P.toMap.F → Fin P'.toMap.F := fun z =>
      ⟨z.1, by have := z.2; dsimp [toMap] at *; wr_omega⟩
    (∀ i : Fin ls.length,
      P'.toMap.faceLength (fMono i) = 1 ∧
      P'.origin ((fMono i).1 / 2) = P.origin ls[i]) ∧
    (∀ i j : Fin ls.length, i ≠ j → ¬ P'.toMap.SameFace (fMono i) (fMono j)) ∧
    (∀ f : Fin P.toMap.F,
      (∀ (d : ℕ) (hd : d ∈ ls), ¬ P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt (hls d hd); wr_omega⟩ f) →
      (∀ k, P'.toMap.faceStep^[k] (emb f) = emb (P.toMap.faceStep^[k] f)) ∧
      P'.toMap.faceLength (emb f) = P.toMap.faceLength f ∧
      (∀ i : Fin ls.length, ¬ P'.toMap.SameFace (fMono i) (emb f)) ∧
      ∀ g : Fin P.toMap.F, P'.toMap.SameFace (emb f) (emb g) ↔ P.toMap.SameFace f g) := by
  induction ls using List.reverseRecOn with
  | nil =>
    intro P' hm fMono emb
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun f _ => ?_⟩
    exact ⟨fun _ => rfl, rfl, fun i => Fin.elim0 i, fun _ => Iff.rfl⟩
  | append_singleton ls d0 ih =>
    have hls_pre : ∀ d ∈ ls, d < 2 * P.m := fun d hd => hls d (List.mem_append_left _ hd)
    have hd0 : d0 < 2 * P.m := hls d0 (List.mem_append_right _ (List.mem_singleton_self d0))
    obtain ⟨hP1, hCl1, _, _, hm1, _, horig1, _⟩ := P.addLoopSeq_basic hP hCl ls hls_pre
    obtain ⟨hMono1, hDisj1, hOld1⟩ := ih hls_pre
    wr_set P1 := P.addLoopSeq ls
    have hP'_eq : P.addLoopSeq (ls ++ [d0]) = P1.addLoopAfter d0 := by simp [addLoopSeq, P1]
    have hd0_1 : d0 < 2 * P1.m := by wr_omega
    obtain ⟨horig_new, hfix_new, hfl_new, hunt_new⟩ := P1.addLoopAfter_faces hP1 hCl1 hd0_1
    -- Helper: `2 * twin d0` is NEVER in any previous monogon `fMono1 i` because every `fMono1 i` has
    -- `faceLength = 1` (single flag `4 * (P.m + i) + 2` and its `t0`-partner `4 * (P.m + i) + 3`),
    -- whereas `2 * twin d0 < 4 * P.m`!
    have hmono1_avoid_tw0 : ∀ i : Fin ls.length,
        ¬ P1.toMap.SameFace ⟨2 * twin d0, by dsimp [toMap]; have := twin_lt hd0_1; wr_omega⟩
          ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ := by
      intro i hsf
      have hfl_i := (hMono1 i).1
      have hfix_i : P1.toMap.faceStep ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ =
          ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ := by
        have := P1.toMap.faceStep_iterate_faceLength ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩
        rwa [hfl_i, Function.iterate_one] at this
      have hiter_i : ∀ k, P1.toMap.faceStep^[k] ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ =
          ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, hfix_i]
      have ht0_fix : P1.toMap.faceStep (P1.toMap.t0 ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩) =
          P1.toMap.t0 ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ := by
        have ht1 := congrArg P1.toMap.t1 hfix_i
        change P1.toMap.t1 (P1.toMap.t1 (P1.toMap.t0 _)) = P1.toMap.t1 _ at ht1
        rw [hCl1.t1_t1] at ht1
        change P1.toMap.t1 (P1.toMap.t0 (P1.toMap.t0 _)) = _
        rw [hCl1.t0_t0]; exact ht1.symm
      have hiter_t0 : ∀ k, P1.toMap.faceStep^[k] (P1.toMap.t0 ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩) =
          P1.toMap.t0 ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, ht0_fix]
      rcases (hCl1.sameFace_iff_orbits).mp hsf.symm with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hiter_i k] at hk
        have := congrArg Fin.val hk; dsimp at this; have := twin_lt hd0; wr_omega
      · rw [hiter_t0 k] at hk
        have hval := congrArg Fin.val hk
        dsimp [toMap] at hval; have := twin_lt hd0; wr_omega
    -- Also, if an old flag `f` of `P` avoids `{2 * twin d | d ∈ ls ++ [d0]}`, then `emb1 f` avoids `2 * twin d0` in `P1`!
    have hold_avoid_tw0 : ∀ f : Fin P.toMap.F,
        (∀ (d : ℕ) (hd : d ∈ ls ++ [d0]), ¬ P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt (hls d hd); wr_omega⟩ f) →
        ¬ P1.toMap.SameFace ⟨2 * twin d0, by dsimp [toMap]; have := twin_lt hd0_1; wr_omega⟩
          ⟨f.1, by have := f.2; dsimp [toMap] at *; wr_omega⟩ := by
      intro f hnf hsf
      have hnf_pre : ∀ (d : ℕ) (hd : d ∈ ls), ¬ P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt (hls_pre d hd); wr_omega⟩ f :=
        fun d hd => hnf d (List.mem_append_left _ hd)
      have hiff := (hOld1 f hnf_pre).2.2.2 ⟨2 * twin d0, by dsimp [toMap]; have := twin_lt hd0; wr_omega⟩
      exact hnf d0 (List.mem_append_right _ (List.mem_singleton_self d0)) (hiff.mp hsf.symm).symm
    suffices hQ : ∀ (Q : PosRot) (hmQ : Q.m = P.m + (ls ++ [d0]).length), Q = P1.addLoopAfter d0 →
        let fMono : Fin (ls ++ [d0]).length → Fin Q.toMap.F := fun i =>
          ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩
        let emb : Fin P.toMap.F → Fin Q.toMap.F := fun z =>
          ⟨z.1, by have := z.2; dsimp [toMap] at *; wr_omega⟩
        (∀ i : Fin (ls ++ [d0]).length,
          Q.toMap.faceLength (fMono i) = 1 ∧
          Q.origin ((fMono i).1 / 2) = P.origin (ls ++ [d0])[i]) ∧
        (∀ i j : Fin (ls ++ [d0]).length, i ≠ j → ¬ Q.toMap.SameFace (fMono i) (fMono j)) ∧
        (∀ f : Fin P.toMap.F,
          (∀ (d : ℕ) (hd : d ∈ ls ++ [d0]), ¬ P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt (hls d hd); wr_omega⟩ f) →
          (∀ k, Q.toMap.faceStep^[k] (emb f) = emb (P.toMap.faceStep^[k] f)) ∧
          Q.toMap.faceLength (emb f) = P.toMap.faceLength f ∧
          (∀ i : Fin (ls ++ [d0]).length, ¬ Q.toMap.SameFace (fMono i) (emb f)) ∧
          ∀ g : Fin P.toMap.F, Q.toMap.SameFace (emb f) (emb g) ↔ P.toMap.SameFace f g) by
      exact hQ (P.addLoopSeq (ls ++ [d0])) (P.addLoopSeq_basic hP hCl (ls ++ [d0]) hls).2.2.2.2.1 hP'_eq
    intro Q hmQ hEq
    subst hEq
    intro fMono emb
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 < ls.length
      · let i1 : Fin ls.length := ⟨i.1, hi⟩
        have hget : (ls ++ [d0])[i] = ls[i1] := by simp only [Fin.getElem_fin, i1]; exact List.getElem_append_left hi
        obtain ⟨hfl_i, horig_i⟩ := hMono1 i1
        have hunt_i := hunt_new ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ (hmono1_avoid_tw0 i1)
        refine ⟨hunt_i.2.1.trans hfl_i, ?_⟩
        rw [hget]
        have hlen1 : P1.ends.length = P1.m := hP1.ends_len
        have he1 : (4 * (P.m + i.1) + 2) / 2 / 2 < P1.ends.length := by wr_omega
        have he2 : (4 * (P.m + i.1) + 2) / 2 / 2 < (P1.ends ++ [(P1.origin d0, P1.origin d0)]).length := by simp; wr_omega
        have hor_step : (P1.addLoopAfter d0).origin ((fMono i).1 / 2) = P1.origin ((4 * (P.m + i.1) + 2) / 2) := by
          dsimp only [fMono]
          change (if _ % 2 = 0 then ((P1.ends ++ [(P1.origin d0, P1.origin d0)]).getD _ (0, 0)).1
            else ((P1.ends ++ [(P1.origin d0, P1.origin d0)]).getD _ (0, 0)).2) =
            if _ % 2 = 0 then (P1.ends.getD _ (0, 0)).1 else (P1.ends.getD _ (0, 0)).2
          rw [list_getD_eq_getElem _ _ _ he2, list_getD_eq_getElem _ _ _ he1, List.getElem_append_left he1]
        exact hor_step.trans horig_i
      · have hi_eq : i.1 = ls.length := by have := i.2; simp at this; wr_omega
        have hget : (ls ++ [d0])[i] = d0 := by
          simp only [Fin.getElem_fin, hi_eq, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        have hf_eq : fMono i = ⟨2 * (2 * P1.m + 1), by dsimp [addLoopAfter, toMap]; wr_omega⟩ :=
          Fin.ext (by dsimp [fMono]; wr_omega)
        refine ⟨by rw [hf_eq]; exact hfl_new, ?_⟩
        rw [hget, show (fMono i).1 / 2 = 2 * P1.m + 1 by dsimp [fMono]; wr_omega]
        exact horig_new.trans (horig1 d0 hd0)
    · intro i j hij
      by_cases hi : i.1 < ls.length <;> by_cases hj : j.1 < ls.length
      · have hunt_i := hunt_new ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ (hmono1_avoid_tw0 ⟨i.1, hi⟩)
        intro hsf
        exact hDisj1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          ((hunt_i.2.2.2 ⟨4 * (P.m + j.1) + 2, by dsimp [toMap]; wr_omega⟩).mp hsf)
      · have hj_eq : j.1 = ls.length := by have := j.2; simp at this; wr_omega
        have hunt_i := hunt_new ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩ (hmono1_avoid_tw0 ⟨i.1, hi⟩)
        have hfj : fMono j = ⟨2 * (2 * P1.m + 1), by dsimp [addLoopAfter, toMap]; wr_omega⟩ :=
          Fin.ext (by dsimp [fMono]; wr_omega)
        rw [hfj]; exact fun h => hunt_i.2.2.1 h.symm
      · have hi_eq : i.1 = ls.length := by have := i.2; simp at this; wr_omega
        have hunt_j := hunt_new ⟨4 * (P.m + j.1) + 2, by dsimp [toMap]; wr_omega⟩ (hmono1_avoid_tw0 ⟨j.1, hj⟩)
        have hfi : fMono i = ⟨2 * (2 * P1.m + 1), by dsimp [addLoopAfter, toMap]; wr_omega⟩ :=
          Fin.ext (by dsimp [fMono]; wr_omega)
        rw [hfi]; exact hunt_j.2.2.1
      · have hi_eq : i.1 = ls.length := by have := i.2; simp at this; wr_omega
        have hj_eq : j.1 = ls.length := by have := j.2; simp at this; wr_omega
        exact absurd (Fin.ext (hi_eq.trans hj_eq.symm)) hij
    · intro f hnf
      have hnf_pre : ∀ (d : ℕ) (hd : d ∈ ls), ¬ P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt (hls_pre d hd); wr_omega⟩ f :=
        fun d hd => hnf d (List.mem_append_left _ hd)
      obtain ⟨hstep1, hfl1, hnsf1, hiff1⟩ := hOld1 f hnf_pre
      have hunt_f := hunt_new ⟨f.1, by have := f.2; dsimp [toMap] at *; wr_omega⟩ (hold_avoid_tw0 f hnf)
      refine ⟨fun k => ?_, hunt_f.2.1.trans hfl1, ?_, ?_⟩
      · have h1 := hunt_f.1 k
        have h2 := hstep1 k
        exact h1.trans (Fin.ext (by dsimp [emb]; exact congrArg Fin.val h2))
      · intro i
        by_cases hi : i.1 < ls.length
        · intro hsf
          exact hnsf1 ⟨i.1, hi⟩ ((hunt_f.2.2.2 ⟨4 * (P.m + i.1) + 2, by dsimp [toMap]; wr_omega⟩).mp hsf.symm).symm
        · have hi_eq : i.1 = ls.length := by have := i.2; simp at this; wr_omega
          have hfi : fMono i = ⟨2 * (2 * P1.m + 1), by dsimp [addLoopAfter, toMap]; wr_omega⟩ :=
            Fin.ext (by dsimp [fMono]; wr_omega)
          rw [hfi]; exact hunt_f.2.2.1
      · intro g
        exact (hunt_f.2.2.2 ⟨g.1, by have := g.2; dsimp [toMap] at *; wr_omega⟩).trans (hiff1 g)

end

end PosRot

end MinorDecomp
