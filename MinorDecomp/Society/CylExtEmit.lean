module

public import MinorDecomp.Society.CylExtBuild
public import MinorDecomp.Society.DiskAlgoPlan
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Exterior expansion plan, map expansion, and cell emission

This file implements the second half of the exterior cylindrical rendition builder for **Lemma 8.1
(Cylinder)** (`lem:promised-cylinder`) using the `P_0` planar rotation system
and outer/inner boundary cycle darts produced by `MinorDecomp/Society/CylExtBuild.lean`:

1. **Pure exterior expansion plan (`cylPlan`, `cylPlan_valid`)**:
   - `cylExtNonLoopGraph` collects all exterior non-loop edges of `T` mapped to `[0, nExt)` alongside
     their original edge indices `cylExtNonLoopIds`.
   - `cylRecs2Sorted` radix-sorts `dart2RecsPrefix P_0 (2 * P_0.m) ++ edge2RecsPrefix C_ext C_ext.m`
     via `sortRecs2` (`DiskAlgoParts4.lean`), placing every `P_0`-dart record before all matching
     exterior edge records.
   - `cylScanCells2` emits one 2-terminal single-edge digon cell per exterior non-loop edge, and
     `cylScanLoops` emits one 1-terminal single-loop monogon cell per exterior loop edge.
   - `cylPlan_valid` discharges all hypotheses of `cylOutputRendition_valid` (`CylExtMath.lean`),
     yielding `R.IsRendition ⟨T, Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω_T⟩ d` with linear
     encoding length.
2. **Word-RAM procedures**:
   - `cylBuildExtNonLoops`: builds `C_ext.encode` and `extOrigE` in one scan over `T.edges`.
   - `cylExtractC2Darts`: scans `recs2Sorted`, extracting the parallel-edge dart list `ds`.
   - `cylExtractLoopDarts`: scans `T.edges`, extracting the loop anchor dart list `ls`.
   - `cylComputeFlag` and `cylExpandAndMap`: expands `P_0` by `(ds, ls)` using `diskBuildExpAdj`,
     `buildExpandedRot`, `buildNextPrevOrig`, and `emitPosRotNodeMap` (`DiskAlgoPlan.lean`),
     emits `R_T.map.encode ++ [R_T.outer]`, and records the vortex face flag `f_in`.
   - `cylEmitDigonCells`, `cylEmitLoopCells`, and `cylEmitAllCells`: emits the vortex cell `c_H`,
     all 2-terminal digons (9 words each), all 1-terminal monogons (7 words each), and
     `center := 0`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MinorDecomp.Planarity

namespace MinorDecomp

section

private lemma ite_pos' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma free_split_ce (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  change Assn.list a (List.replicate (m + n) 0) =
    Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate n 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_split_1ce (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  simp [Assn.free, Assn.list]

private lemma block_merge_ce {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma edgeCells_get_fst_ce {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j]'(by rw [length_edgeCells]; wr_omega) = (es.getD j (0, 0)).1 := by
  rw [List.getD_eq_getElem _ _ hj]
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.succ_add, Nat.add_succ, List.getElem_cons_succ]
      exact ih hk

private lemma edgeCells_get_snd_ce {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j + 1]'(by rw [length_edgeCells]; wr_omega) = (es.getD j (0, 0)).2 := by
  rw [List.getD_eq_getElem _ _ hj]
  induction es generalizing j with
  | nil => simp at hj
  | cons p tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.succ_add, Nat.add_succ, List.getElem_cons_succ]
      exact ih hk

private lemma padList_set_one_ce {cap : ℕ} {xs : List ℕ} (h : xs.length < cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) := by
  unfold Wram.padList
  have hne : ¬ xs.length < xs.length := Nat.lt_irrefl _
  rw [List.set_append, ite_neg' hne, Nat.sub_self,
    show cap - xs.length = (cap - (xs.length + 1)) + 1 by wr_omega,
    List.replicate_succ, List.set_cons_zero, List.length_append, List.length_singleton,
    List.append_assoc, List.singleton_append]

private lemma padList_set_two_ce {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length < cap) (u v : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) u).set
      (es.length + es.length + 1) v =
    Wram.padList (cap + cap) (edgeCells (es ++ [(u, v)])) := by
  have h1 := Wram.padList_set_two h u v
  simpa [edgeCells, List.flatMap_append] using h1

private lemma bufDart_lt_two_m_ce {P_0 : PosRot} (hP0 : P_0.IsValid) {u : ℕ} (hu : u < P_0.n) :
    bufDart P_0 u < 2 * P_0.m := by
  have hpos := hP0.deg_pos u hu
  have hmem : bufDart P_0 u ∈ P_0.rot.getD u [] := by
    unfold bufDart; rw [List.getD_eq_getElem _ _ hpos]; exact List.getElem_mem hpos
  exact (hP0.rot_mem u hu _ hmem).1

private lemma parEnter_lt_two_mPar_ce {m0 : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2 * m0)
    {z : ℕ} (hz : z < 2 * m0) :
    PosRot.parEnter m0 ds z < 2 * (m0 + ds.length) := by
  induction ds generalizing m0 z with
  | nil => simp [PosRot.parEnter]; exact hz
  | cons d tl ih =>
    unfold PosRot.parEnter
    have hd_lt : d < 2 * m0 := hds d List.mem_cons_self
    have htl : ∀ x ∈ tl, x < 2 * (m0 + 1) := fun x hx => by
      have := hds x (List.mem_cons_of_mem _ hx); wr_omega
    have h1 : (if z = twin d then 2 * m0 + 1 else z) < 2 * (m0 + 1) := by
      split_ifs <;> wr_omega
    have := ih htl h1
    simp only [List.length_cons]; wr_omega

/-! ## Section 1: Pure exterior expansion plan and validity -/

/-- Original edge indices `j < k` of exterior non-loop edges of `T`. -/
def cylExtNonLoopIds (T : Graph) (ehMark : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filterMap fun j =>
    if ehMark.getD j 0 = 0 then
      let e := T.edges.getD j (0, 0)
      if e.1 ≠ e.2 then some j else none
    else none

/-- Exterior non-loop subgraph `C_ext` on `[0, nExt)`. -/
def cylExtNonLoopGraph (T : Graph) (ehMark vNew : List ℕ) (nExt : ℕ) : Graph :=
  ⟨nExt, extNonLoopEdgesPrefix T ehMark vNew T.m⟩

theorem length_cylExtNonLoopIds_eq (T : Graph) (ehMark vNew : List ℕ) (k : ℕ) :
    (cylExtNonLoopIds T ehMark k).length = (extNonLoopEdgesPrefix T ehMark vNew k).length := by
  induction k with
  | zero => simp [cylExtNonLoopIds, extNonLoopEdgesPrefix]
  | succ k ih =>
    unfold cylExtNonLoopIds extNonLoopEdgesPrefix at ih ⊢
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.length_append, List.length_append]
    dsimp only; split_ifs <;> simp only [List.length_nil, List.length_singleton, ih]

theorem cylExtNonLoopIds_length_le (T : Graph) (ehMark : List ℕ) (k : ℕ) :
    (cylExtNonLoopIds T ehMark k).length ≤ k := by
  rw [length_cylExtNonLoopIds_eq T ehMark [] k]
  exact extNonLoopEdgesPrefix_length_le T ehMark [] k

theorem cylExtNonLoopGraph_edge_eq (T : Graph) (ehMark vNew : List ℕ)
    {k : ℕ} {i : ℕ} (hi : i < (cylExtNonLoopIds T ehMark k).length) :
    let j := (cylExtNonLoopIds T ehMark k)[i]'hi
    (extNonLoopEdgesPrefix T ehMark vNew k)[i]'(by rw [← length_cylExtNonLoopIds_eq]; exact hi) =
      (vNew.getD (T.edges.getD j (0, 0)).1 0, vNew.getD (T.edges.getD j (0, 0)).2 0) := by
  induction k generalizing i with
  | zero => simp [cylExtNonLoopIds] at hi
  | succ k ih =>
    have hstep1 : cylExtNonLoopIds T ehMark (k + 1) =
        cylExtNonLoopIds T ehMark k ++
          (if ehMark.getD k 0 = 0 then
            if (T.edges.getD k (0, 0)).1 ≠ (T.edges.getD k (0, 0)).2 then [k] else []
           else []) := by
      unfold cylExtNonLoopIds
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      dsimp only; split_ifs <;> rfl
    have hstep2 : extNonLoopEdgesPrefix T ehMark vNew (k + 1) =
        extNonLoopEdgesPrefix T ehMark vNew k ++
          (if ehMark.getD k 0 = 0 then
            if (T.edges.getD k (0, 0)).1 ≠ (T.edges.getD k (0, 0)).2 then
              [(vNew.getD (T.edges.getD k (0, 0)).1 0, vNew.getD (T.edges.getD k (0, 0)).2 0)]
            else []
           else []) := by
      unfold extNonLoopEdgesPrefix
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      dsimp only; split_ifs <;> rfl
    have hlen := length_cylExtNonLoopIds_eq T ehMark vNew k
    by_cases hm : ehMark.getD k 0 = 0
    · by_cases hne : (T.edges.getD k (0, 0)).1 ≠ (T.edges.getD k (0, 0)).2
      · rw [ite_pos' hm, ite_pos' hne] at hstep1 hstep2
        by_cases hilt : i < (cylExtNonLoopIds T ehMark k).length
        · have heq1 : (cylExtNonLoopIds T ehMark (k + 1))[i]'hi = (cylExtNonLoopIds T ehMark k)[i]'hilt := by
            simp only [hstep1]; rw [List.getElem_append_left hilt]
          have heq2 : (extNonLoopEdgesPrefix T ehMark vNew (k + 1))[i]'(by rw [← length_cylExtNonLoopIds_eq]; exact hi) =
              (extNonLoopEdgesPrefix T ehMark vNew k)[i]'(hlen ▸ hilt) := by
            simp only [hstep2]; rw [List.getElem_append_left (hlen ▸ hilt)]
          dsimp only; rw [heq1, heq2]; exact ih hilt
        · have hieq : i = (cylExtNonLoopIds T ehMark k).length := by
            rw [hstep1, List.length_append, List.length_singleton] at hi; wr_omega
          have heq1 : (cylExtNonLoopIds T ehMark (k + 1))[i]'hi = k := by
            simp only [hstep1]; rw [List.getElem_append_right (by wr_omega)]; simp [hieq]
          have heq2 : (extNonLoopEdgesPrefix T ehMark vNew (k + 1))[i]'(by rw [← length_cylExtNonLoopIds_eq]; exact hi) =
              (vNew.getD (T.edges.getD k (0, 0)).1 0, vNew.getD (T.edges.getD k (0, 0)).2 0) := by
            simp only [hstep2]; rw [List.getElem_append_right (by wr_omega)]; simp [hieq, hlen]
          dsimp only; rw [heq1, heq2]
      · rw [ite_pos' hm, ite_neg' hne, List.append_nil] at hstep1 hstep2
        have hi' : i < (cylExtNonLoopIds T ehMark k).length := hstep1 ▸ hi
        have heq1 : (cylExtNonLoopIds T ehMark (k + 1))[i]'hi = (cylExtNonLoopIds T ehMark k)[i]'hi' := by
          simp only [hstep1]
        have heq2 : (extNonLoopEdgesPrefix T ehMark vNew (k + 1))[i]'(by rw [← length_cylExtNonLoopIds_eq]; exact hi) =
            (extNonLoopEdgesPrefix T ehMark vNew k)[i]'(hlen ▸ hi') := by
          simp only [hstep2]
        dsimp only; rw [heq1, heq2]; exact ih hi'
    · rw [ite_neg' hm, List.append_nil] at hstep1 hstep2
      have hi' : i < (cylExtNonLoopIds T ehMark k).length := hstep1 ▸ hi
      have heq1 : (cylExtNonLoopIds T ehMark (k + 1))[i]'hi = (cylExtNonLoopIds T ehMark k)[i]'hi' := by
        simp only [hstep1]
      have heq2 : (extNonLoopEdgesPrefix T ehMark vNew (k + 1))[i]'(by rw [← length_cylExtNonLoopIds_eq]; exact hi) =
          (extNonLoopEdgesPrefix T ehMark vNew k)[i]'(hlen ▸ hi') := by
        simp only [hstep2]
      dsimp only; rw [heq1, heq2]; exact ih hi'

theorem cylExtNonLoopIds_nodup (T : Graph) (ehMark : List ℕ) (k : ℕ) :
    (cylExtNonLoopIds T ehMark k).Nodup := by
  induction k with
  | zero => simp [cylExtNonLoopIds]
  | succ k ih =>
    have hstep : cylExtNonLoopIds T ehMark (k + 1) =
        cylExtNonLoopIds T ehMark k ++
          (if ehMark.getD k 0 = 0 then
            if (T.edges.getD k (0, 0)).1 ≠ (T.edges.getD k (0, 0)).2 then [k] else []
           else []) := by
      unfold cylExtNonLoopIds
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      dsimp only; split_ifs <;> rfl
    rw [hstep]
    split_ifs with hm hne
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      simp only [cylExtNonLoopIds, List.mem_filterMap, List.mem_range] at hx
      obtain ⟨j, hj, hsome⟩ := hx
      split_ifs at hsome; injection hsome with hEq; wr_omega
    · rw [List.append_nil]; exact ih
    · rw [List.append_nil]; exact ih

theorem mem_cylExtNonLoopIds_iff (T : Graph) (ehMark : List ℕ) (k j : ℕ) :
    j ∈ cylExtNonLoopIds T ehMark k ↔
      j < k ∧ ehMark.getD j 0 = 0 ∧ (T.edges.getD j (0, 0)).1 ≠ (T.edges.getD j (0, 0)).2 := by
  simp only [cylExtNonLoopIds, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j', hj', hsome⟩
    split_ifs at hsome with hm hne
    injection hsome with hEq; subst hEq; exact ⟨hj', hm, hne⟩
  · rintro ⟨hj, hm, hne⟩
    exact ⟨j, hj, by rw [ite_pos' hm, ite_pos' hne]⟩

/-- Unsorted width-3 records matching `P_0` darts (kind 0) with exterior non-loop edges (kind 2). -/
def cylRecs2Raw (P_0 : PosRot) (C_ext : Graph) : List (List ℕ) :=
  dart2RecsPrefix P_0 (2 * P_0.m) ++ edge2RecsPrefix C_ext C_ext.m

/-- Radix-sorted width-3 records (`(lo, hi)` lexicographic, dart records before edge records). -/
def cylRecs2Sorted (nExt : ℕ) (P_0 : PosRot) (C_ext : Graph) : List (List ℕ) :=
  countSortList nExt 0 (countSortList nExt 1 (cylRecs2Raw P_0 C_ext))

/-- Linear scan of `recs` emitting one 2-terminal single-edge digon cell per kind-2 record, paired
with the most recently seen kind-0 `P_0` dart `curD`. -/
def cylScanCells2 (vOld origE : List ℕ) : List (List ℕ) → ℕ → List (Cell × ℕ)
  | [], _ => []
  | r :: tl, curD =>
    if r.getD 2 0 % 3 = 0 then
      cylScanCells2 vOld origE tl (r.getD 2 0 / 3)
    else
      let u := vOld.getD (r.getD 0 0) 0
      let v := vOld.getD (r.getD 1 0) 0
      let e := origE.getD (r.getD 2 0 / 3) 0
      ({ ports := [u, v], verts := [u, v], edges := [e], face := 0 }, curD) ::
        cylScanCells2 vOld origE tl curD

/-- Linear scan of `0 .. k - 1` emitting one 1-terminal single-loop monogon cell per exterior loop.
-/
def cylScanLoops (T : Graph) (ehMark vNew : List ℕ) (k : ℕ) : List (Cell × ℕ) :=
  (List.range k).filterMap fun j =>
    if ehMark.getD j 0 = 0 then
      let e := T.edges.getD j (0, 0)
      if e.1 = e.2 then
        some ({ ports := [e.1], verts := [e.1], edges := [j], face := 0 }, vNew.getD e.1 0)
      else none
    else none

/-- The exterior expansion plan for `(T, Ω_T, A)` from `P_0`. -/
def cylPlan (T : Graph) (ehMark vOld vNew : List ℕ) (nExt : ℕ) (P_0 : PosRot) :
    DiskExpansionPlan where
  cells3 := []
  cells2 := cylScanCells2 vOld (cylExtNonLoopIds T ehMark T.m)
    (cylRecs2Sorted nExt P_0 (cylExtNonLoopGraph T ehMark vNew nExt)) 0
  cells10 := cylScanLoops T ehMark vNew T.m

/-- Parallel dart list extracted by scanning `recs` with initial `curD`. -/
def cylScanDarts (recs : List (List ℕ)) (curD : ℕ) : List ℕ :=
  match recs with
  | [] => []
  | r :: tl =>
    if r.getD 2 0 % 3 = 0 then cylScanDarts tl (r.getD 2 0 / 3)
    else curD :: cylScanDarts tl curD

/-- Prefix version of `cylScanDarts` for Word-RAM loop verification. -/
def cylScanDartsPrefix (recs : List (List ℕ)) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | i + 1 =>
    let (acc, curD) := cylScanDartsPrefix recs i
    let r := recs.getD i []
    if r.getD 2 0 % 3 = 0 then (acc, r.getD 2 0 / 3)
    else (acc ++ [curD], curD)

theorem cylScanDartsPrefix_full_aux (recs : List (List ℕ)) (k : ℕ) (hk : k ≤ recs.length) :
    (cylScanDartsPrefix recs k).1 ++ cylScanDarts (recs.drop k) (cylScanDartsPrefix recs k).2 =
    cylScanDarts recs 0 := by
  induction k with
  | zero => simp [cylScanDartsPrefix]
  | succ k ih =>
    have hk' : k < recs.length := by wr_omega
    have hdrop : recs.drop k = recs[k]'hk' :: recs.drop (k + 1) := List.drop_eq_getElem_cons hk'
    have hget : recs.getD k [] = recs[k]'hk' := List.getD_eq_getElem _ _ hk'
    have hih := ih (by wr_omega)
    rw [hdrop, cylScanDarts] at hih
    simp only [cylScanDartsPrefix, hget]
    split_ifs at hih ⊢ with h0
    · exact hih
    · simpa [List.append_assoc] using hih

theorem cylScanDartsPrefix_full (recs : List (List ℕ)) :
    (cylScanDartsPrefix recs recs.length).1 = cylScanDarts recs 0 := by
  have h := cylScanDartsPrefix_full_aux recs recs.length (le_refl _)
  simpa [cylScanDarts] using h

theorem cylScanCells2_map_snd (vOld origE : List ℕ) (recs : List (List ℕ)) (curD : ℕ) :
    (cylScanCells2 vOld origE recs curD).map Prod.snd = cylScanDarts recs curD := by
  induction recs generalizing curD with
  | nil => rfl
  | cons r tl ih =>
    simp only [cylScanCells2, cylScanDarts]
    split_ifs <;> simp [ih]

theorem cylScanDarts_length_le (recs : List (List ℕ)) (curD : ℕ) :
    (cylScanDarts recs curD).length ≤ recs.length := by
  induction recs generalizing curD with
  | nil => simp [cylScanDarts]
  | cons r tl ih =>
    simp only [cylScanDarts, List.length_cons]
    split_ifs
    · exact le_trans (ih _) (Nat.le_succ _)
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)

theorem cylScanDartsPrefix_length_le (recs : List (List ℕ)) (k : ℕ) :
    (cylScanDartsPrefix recs k).1.length ≤ k := by
  induction k with
  | zero => simp [cylScanDartsPrefix]
  | succ k ih =>
    simp only [cylScanDartsPrefix]
    split_ifs <;> simp only [List.length_append, List.length_singleton] <;> wr_omega

theorem cylScanCells2_length (vOld origE : List ℕ) (recs : List (List ℕ)) (curD : ℕ) :
    (cylScanCells2 vOld origE recs curD).length = (cylScanDarts recs curD).length := by
  rw [← cylScanCells2_map_snd vOld origE recs curD, List.length_map]

theorem cylScanLoops_length_le (T : Graph) (ehMark vNew : List ℕ) (k : ℕ) :
    (cylScanLoops T ehMark vNew k).length ≤ k := by
  induction k with
  | zero => simp [cylScanLoops]
  | succ k ih =>
    simp only [cylScanLoops, List.range_succ, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

/-- Every non-loop exterior edge `e < C_ext.m` produces exactly one kind-2 record in `edge2RecsPrefix`. -/
private theorem edge2RecsPrefix_cylExt_props {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    {ehMark vNew vOld : List ℕ} {nExt : ℕ}
    (hS : (Society.mk T Ω_T).IsValid) (hA : A.IsValid T Ω_T d)
    (hvOld_vNew : ∀ v ∈ cylExtVerts T A, vNew.getD v 0 < nExt ∧ vOld.getD (vNew.getD v 0) 0 = v)
    (hehMark : ∀ j < T.m, ehMark.getD j 0 = 0 ↔ j ∉ A.insideEdges) :
    let C_ext := cylExtNonLoopGraph T ehMark vNew nExt
    (edge2RecsPrefix C_ext C_ext.m).length = C_ext.m ∧
    (∀ r ∈ edge2RecsPrefix C_ext C_ext.m,
      r.getD 2 0 % 3 = 2 ∧ r.getD 2 0 / 3 < C_ext.m ∧
      r.getD 0 0 < r.getD 1 0 ∧ r.getD 1 0 < nExt) ∧
    (edge2RecsPrefix C_ext C_ext.m).map (fun r => r.getD 2 0 / 3) = List.range C_ext.m := by
  intro C_ext
  have hedge_ext : ∀ j (hj : j < T.m), j ∉ A.insideEdges →
      (T.edges.getD j (0, 0)).1 ∈ cylExtVerts T A ∧ (T.edges.getD j (0, 0)).2 ∈ cylExtVerts T A := by
    intro j hj hnot
    have hlt := hS.1 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    constructor
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.1, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hnot (List.mem_toFinset.mp (hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        (Or.inl ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.2, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hnot (List.mem_toFinset.mp (hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        (Or.inr ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
  have hC_ne_lt : ∀ e < C_ext.m,
      (C_ext.edges.getD e (0, 0)).1 ≠ (C_ext.edges.getD e (0, 0)).2 ∧
      (C_ext.edges.getD e (0, 0)).1 < nExt ∧ (C_ext.edges.getD e (0, 0)).2 < nExt := by
    intro e he
    have he' : e < (cylExtNonLoopIds T ehMark T.m).length := by
      rw [length_cylExtNonLoopIds_eq T ehMark vNew T.m]; exact he
    have hget := cylExtNonLoopGraph_edge_eq T ehMark vNew he'
    wr_set j := (cylExtNonLoopIds T ehMark T.m)[e]'he'
    have hj_mem : j ∈ cylExtNonLoopIds T ehMark T.m := List.getElem_mem he'
    obtain ⟨hj_lt, hmk0, hne_T⟩ := (mem_cylExtNonLoopIds_iff T ehMark T.m j).mp hj_mem
    have ⟨h1e, h2e⟩ := hedge_ext j hj_lt ((hehMark j hj_lt).mp hmk0)
    have h1 := hvOld_vNew _ h1e
    have h2 := hvOld_vNew _ h2e
    have hCget : C_ext.edges.getD e (0, 0) =
        (vNew.getD (T.edges.getD j (0, 0)).1 0, vNew.getD (T.edges.getD j (0, 0)).2 0) := by
      rw [List.getD_eq_getElem _ _ he]; exact hget
    rw [hCget]
    refine ⟨fun hEq => hne_T (by dsimp only at hEq; rw [← h1.2, ← h2.2, hEq]), h1.1, h2.1⟩
  have hmap : ∀ k ≤ C_ext.m,
      (edge2RecsPrefix C_ext k).map (fun r => r.getD 2 0 / 3) = List.range k := by
    intro k hk
    induction k with
    | zero => simp [edge2RecsPrefix]
    | succ k ih =>
      have hne := (hC_ne_lt k (by wr_omega)).1
      have hstep : edge2RecsPrefix C_ext (k + 1) = edge2RecsPrefix C_ext k ++
          (if (C_ext.edges.getD k (0, 0)).2 < (C_ext.edges.getD k (0, 0)).1 then
            [[(C_ext.edges.getD k (0, 0)).2, (C_ext.edges.getD k (0, 0)).1, 3 * k + 2]]
           else [[(C_ext.edges.getD k (0, 0)).1, (C_ext.edges.getD k (0, 0)).2, 3 * k + 2]]) := by
        unfold edge2RecsPrefix
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only; rw [ite_neg' hne]
      rw [hstep, List.map_append, ih (by wr_omega), List.range_succ]
      have hdiv : (3 * k + 2) / 3 = k := by wr_omega
      split_ifs <;> simp only [List.map_singleton, List.getD_cons_succ, List.getD_cons_zero, hdiv]
  refine ⟨by have h := congrArg List.length (hmap C_ext.m (le_refl _)); simpa using h, ?_,
    hmap C_ext.m (le_refl _)⟩
  intro r hr
  simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨e, he, hr'⟩ := hr
  have ⟨hne, h1lt, h2lt⟩ := hC_ne_lt e he
  rw [ite_neg' hne] at hr'
  split_ifs at hr' with hlt <;> simp only [List.mem_singleton] at hr' <;> subst hr'
  · exact ⟨by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega,
      by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega,
      by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega,
      by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega⟩
  · exact ⟨by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega,
      by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega,
      by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega,
      by simp only [List.getD_cons_succ, List.getD_cons_zero]; wr_omega⟩

/-- Key invariant of `cylScanCells2` on a sorted list where every kind-2 record is preceded by a
matching kind-0 record with the same `(r[0], r[1])`. -/
private theorem cylScanCells2_props {vOld origE : List ℕ} {P_0 : PosRot}
    (recs : List (List ℕ)) (curD : ℕ)
    (hcur : ∀ r ∈ recs, r.getD 2 0 % 3 ≠ 0 →
      (∃ r0 ∈ recs, r0.getD 2 0 % 3 = 0 ∧ r0.getD 0 0 = r.getD 0 0 ∧ r0.getD 1 0 = r.getD 1 0) ∨
      (curD < 2 * P_0.m ∧ P_0.origin curD = r.getD 0 0 ∧ P_0.target curD = r.getD 1 0 ∧
        ∀ b ∈ recs, P_0.origin curD < b.getD 0 0 ∨
          (P_0.origin curD = b.getD 0 0 ∧ P_0.target curD ≤ b.getD 1 0)))
    (hsorted : recs.Pairwise fun a b =>
      a.getD 0 0 < b.getD 0 0 ∨
      (a.getD 0 0 = b.getD 0 0 ∧ (a.getD 1 0 < b.getD 1 0 ∨
        (a.getD 1 0 = b.getD 1 0 ∧ (a.getD 2 0 % 3 = 0 ∨ b.getD 2 0 % 3 ≠ 0)))))
    (h0_ok : ∀ r ∈ recs, r.getD 2 0 % 3 = 0 →
      r.getD 2 0 / 3 < 2 * P_0.m ∧ P_0.origin (r.getD 2 0 / 3) = r.getD 0 0 ∧
      P_0.target (r.getD 2 0 / 3) = r.getD 1 0) :
    ∀ p ∈ cylScanCells2 vOld origE recs curD,
      p.2 < 2 * P_0.m ∧
      ∃ r ∈ recs, r.getD 2 0 % 3 ≠ 0 ∧
        P_0.origin p.2 = r.getD 0 0 ∧ P_0.target p.2 = r.getD 1 0 ∧
        p.1 = { ports := [vOld.getD (r.getD 0 0) 0, vOld.getD (r.getD 1 0) 0],
                verts := [vOld.getD (r.getD 0 0) 0, vOld.getD (r.getD 1 0) 0],
                edges := [origE.getD (r.getD 2 0 / 3) 0], face := 0 } := by
  induction recs generalizing curD with
  | nil => intro p hp; simp [cylScanCells2] at hp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hsorted
    obtain ⟨ha_tl, htl_s⟩ := hsorted
    simp only [cylScanCells2]
    by_cases ha0 : a.getD 2 0 % 3 = 0
    · simp only [ha0, ↓reduceIte]
      have ⟨hd_lt, hd_o, hd_t⟩ := h0_ok a List.mem_cons_self ha0
      have hle_tl : ∀ b ∈ tl, P_0.origin (a.getD 2 0 / 3) < b.getD 0 0 ∨
          (P_0.origin (a.getD 2 0 / 3) = b.getD 0 0 ∧ P_0.target (a.getD 2 0 / 3) ≤ b.getD 1 0) := by
        intro b hb; rw [hd_o, hd_t]
        rcases ha_tl b hb with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by wr_omega⟩
        · exact Or.inr ⟨h1, by wr_omega⟩
      have hsub := ih (a.getD 2 0 / 3)
        (fun r hr hr_ne => by
          rcases hcur r (List.mem_cons_of_mem _ hr) hr_ne with ⟨r0, hr0_m, hr0_0, hr0_k0, hr0_k1⟩ | ⟨_, hco, hct, hle_all⟩
          · rcases List.mem_cons.mp hr0_m with rfl | hr0_tl
            · exact Or.inr ⟨hd_lt, hd_o.trans hr0_k0, hd_t.trans hr0_k1, hle_tl⟩
            · exact Or.inl ⟨r0, hr0_tl, hr0_0, hr0_k0, hr0_k1⟩
          · have ha_r := ha_tl r hr
            have hc_a := hle_all a List.mem_cons_self
            have hk0 : a.getD 0 0 = r.getD 0 0 := by wr_omega
            have hk1 : a.getD 1 0 = r.getD 1 0 := by wr_omega
            exact Or.inr ⟨hd_lt, hd_o.trans hk0, hd_t.trans hk1, hle_tl⟩)
        htl_s
        (fun r hr => h0_ok r (List.mem_cons_of_mem _ hr))
      intro p hp
      obtain ⟨hp2, r, hr, hrest⟩ := hsub p hp
      exact ⟨hp2, r, List.mem_cons_of_mem _ hr, hrest⟩
    · simp only [ha0, ↓reduceIte]
      have hcur_a : curD < 2 * P_0.m ∧ P_0.origin curD = a.getD 0 0 ∧ P_0.target curD = a.getD 1 0 := by
        rcases hcur a List.mem_cons_self ha0 with ⟨r0, hr0_m, hr0_0, hr0_k0, hr0_k1⟩ | hok
        · exfalso
          rcases List.mem_cons.mp hr0_m with rfl | hr0_tl
          · exact ha0 hr0_0
          · rcases ha_tl r0 hr0_tl with h1 | ⟨_, h2 | ⟨_, h3 | h3⟩⟩
            · wr_omega
            · wr_omega
            · exact ha0 h3
            · exact h3 hr0_0
        · exact ⟨hok.1, hok.2.1, hok.2.2.1⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_tl
      · exact ⟨hcur_a.1, a, List.mem_cons_self, ha0, hcur_a.2.1, hcur_a.2.2, rfl⟩
      · have hsub := ih curD
          (fun r hr hr_ne => by
            rcases hcur r (List.mem_cons_of_mem _ hr) hr_ne with ⟨r0, hr0_m, hr0_0, hr0_k0, hr0_k1⟩ | hok
            · rcases List.mem_cons.mp hr0_m with rfl | hr0_tl
              · exact absurd hr0_0 ha0
              · exact Or.inl ⟨r0, hr0_tl, hr0_0, hr0_k0, hr0_k1⟩
            · exact Or.inr ⟨hok.1, hok.2.1, hok.2.2.1, fun b hb => hok.2.2.2 b (List.mem_cons_of_mem _ hb)⟩)
          htl_s
          (fun r hr => h0_ok r (List.mem_cons_of_mem _ hr))
        obtain ⟨hp2, r, hr, hrest⟩ := hsub p hp_tl
        exact ⟨hp2, r, List.mem_cons_of_mem _ hr, hrest⟩

/-- Edge-index correspondence between `cylScanCells2` and the kind-2 records of `recs`. -/
private theorem cylScanCells2_edges_map (vOld origE : List ℕ) (recs : List (List ℕ)) (curD : ℕ) :
    (cylScanCells2 vOld origE recs curD).map (fun p => p.1.edges) =
    (recs.filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).map fun r => [origE.getD (r.getD 2 0 / 3) 0] := by
  induction recs generalizing curD with
  | nil => simp [cylScanCells2]
  | cons r tl ih =>
    simp only [cylScanCells2, List.filter_cons]
    by_cases h0 : r.getD 2 0 % 3 = 0
    · rw [ite_pos' h0, decide_eq_false (not_not.mpr h0)]
      exact ih _
    · rw [ite_neg' h0, decide_eq_true h0]
      simp [ih]

/-- **Main pure validity & size theorem** for `cylPlan` + `cylOutputRendition`. -/
theorem cylPlan_valid {T : Graph} {Ω_T : List ℕ} {d : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω_T).IsValid) (hΩ4 : 4 ≤ Ω_T.length) (hA : A.IsValid T Ω_T d)
    {nExt : ℕ} {vOldArr vNewArr ehMark : List ℕ}
    (hvOld_mem : ∀ i < nExt, vOldArr.getD i 0 ∈ cylExtVerts T A)
    (hvNew_vOld : ∀ i < nExt, vNewArr.getD (vOldArr.getD i 0) 0 = i)
    (hvOld_vNew : ∀ v ∈ cylExtVerts T A, vNewArr.getD v 0 < nExt ∧ vOldArr.getD (vNewArr.getD v 0) 0 = v)
    (hehMark : ∀ j < T.m, ehMark.getD j 0 = 0 ↔ j ∉ A.insideEdges)
    {P_0 : PosRot}
    (hP0_props : CylP0Props T Ω_T d A nExt (fun i => vOldArr.getD i 0) (fun v => vNewArr.getD v 0) P_0)
    {isEven_out : Bool} {d_out : ℕ} (hd_out : d_out < 2 * P_0.m)
    (hf_out0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = Ω_T.length ∧
      ∀ i : Fin Ω_T.length, vOldArr.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = Ω_T[i])
    {isEven_in : Bool} {d_in : ℕ} (hd_in : d_in < 2 * P_0.m)
    (hf_in0 :
      let f_in0 : Fin P_0.toMap.F :=
        if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_in0 = A.rim.length ∧
      ∀ i : Fin A.rim.length, vOldArr.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_in0).1 / 2)) 0 = A.rim[i])
    (hf_ne0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven_out then ⟨2 * d_out, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_out + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      let f_in0 : Fin P_0.toMap.F :=
        if isEven_in then ⟨2 * d_in, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_in + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      ¬ P_0.toMap.SameFace f_out0 f_in0) :
    let plan := cylPlan T ehMark vOldArr vNewArr nExt P_0
    let R := cylOutputRendition nExt (fun i => vOldArr.getD i 0) P_0 plan isEven_out d_out isEven_in d_in A
    R.IsRendition ⟨T, Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω_T⟩ d ∧
    (∀ d ∈ diskParDarts P_0 nExt plan, d < 2 * P_0.m) ∧
    (∀ d ∈ diskLoopDarts P_0 plan, d < 2 * P_0.m) ∧
    (diskFinalRot P_0 nExt plan).IsValid ∧
    (diskFinalRot P_0 nExt plan).n = nExt ∧
    (diskFinalRot P_0 nExt plan).m = P_0.m + (diskParDarts P_0 nExt plan).length + (diskLoopDarts P_0 plan).length ∧
    (∀ u < nExt, (diskFinalRot P_0 nExt plan).rot.getD u [] =
      (P_0.rot.getD u []).flatMap (dartExpList P_0.m (diskParDarts P_0 nExt plan) (diskLoopDarts P_0 plan))) ∧
    R.encode.length ≤ 1 + 16 * (P_0.m + nExt + 2 * T.m) + 10 * T.m +
      A.rim.length + A.insideVerts.length + A.insideEdges.length + 10 := by
  intro plan R
  obtain ⟨hP0, hCl0, hχ0, hP0_n, hP0_ll, hP0_adj, _⟩ := hP0_props
  wr_set C_ext := cylExtNonLoopGraph T ehMark vNewArr nExt
  wr_set origE := cylExtNonLoopIds T ehMark T.m
  wr_set raw := cylRecs2Raw P_0 C_ext
  wr_set recs2S := cylRecs2Sorted nExt P_0 C_ext
  have horigE_len : origE.length = C_ext.m := length_cylExtNonLoopIds_eq T ehMark vNewArr T.m
  have hedge_ext : ∀ j (hj : j < T.m), j ∉ A.insideEdges →
      (T.edges.getD j (0, 0)).1 ∈ cylExtVerts T A ∧ (T.edges.getD j (0, 0)).2 ∈ cylExtVerts T A := by
    intro j hj hnot
    have hlt := hS.1 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    constructor
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.1, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hnot (List.mem_toFinset.mp (hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        (Or.inl ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt.2, fun h => ?_⟩
      obtain ⟨hW, hnC⟩ := Finset.mem_sdiff.mp h
      exact hnot (List.mem_toFinset.mp (hA.2.2.2.2.2.2.2.2.2.2.1 ⟨j, hj⟩
        (Or.inr ⟨hW, fun hc => hnC (List.mem_toFinset.mpr hc)⟩)))
  obtain ⟨he2_len, he2_ok, he2_map⟩ := edge2RecsPrefix_cylExt_props hS hA hvOld_vNew hehMark
  have hd2_ok : ∀ r ∈ dart2RecsPrefix P_0 (2 * P_0.m),
      r.getD 2 0 % 3 = 0 ∧ r.getD 2 0 / 3 < 2 * P_0.m ∧
      P_0.origin (r.getD 2 0 / 3) = r.getD 0 0 ∧ P_0.target (r.getD 2 0 / 3) = r.getD 1 0 ∧
      r.getD 0 0 < nExt ∧ r.getD 1 0 < nExt := by
    intro r hr
    simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨d0, hd0, hr'⟩ := hr
    split_ifs at hr' with hlt
    · simp only [List.mem_singleton] at hr'; subst hr'
      have ho : P_0.origin d0 < nExt := hP0_n ▸ P_0.origin_lt hP0 hd0
      have ht : P_0.target d0 < nExt := hP0_n ▸ P_0.origin_lt hP0 (twin_lt hd0)
      refine ⟨by simp, by simp; wr_omega, by simp, by simp, by simpa using ho, by simpa using ht⟩
    · simp at hr'
  have hraw_keys : ∀ r ∈ raw, r.getD 0 0 < nExt ∧ r.getD 1 0 < nExt := by
    intro r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · exact ⟨(hd2_ok r hr1).2.2.2.2.1, (hd2_ok r hr1).2.2.2.2.2⟩
    · have h := he2_ok r hr2; exact ⟨by wr_omega, h.2.2.2⟩
  have hperm1 : (countSortList nExt 1 raw).Perm raw :=
    countSortList_perm (fun r hr => (hraw_keys r hr).2)
  have hperm2 : recs2S.Perm raw :=
    (countSortList_perm (fun r hr => (hraw_keys r (hperm1.subset hr)).1)).trans hperm1
  have hraw_pw : raw.Pairwise fun a b => a.getD 2 0 % 3 = 0 ∨ b.getD 2 0 % 3 ≠ 0 := by
    unfold raw cylRecs2Raw
    rw [List.pairwise_append]
    refine ⟨List.pairwise_iff_getElem.mpr (fun _ _ hi _ _ => Or.inl (hd2_ok _ (List.getElem_mem hi)).1),
            List.pairwise_iff_getElem.mpr (fun _ _ _ hj _ => Or.inr (by have := (he2_ok _ (List.getElem_mem hj)).1; wr_omega)),
            fun a ha _ _ => Or.inl (hd2_ok a ha).1⟩
  have hrecs_sorted := countSortList_stable (B := nExt) (kf := 0)
    (countSortList_stable (B := nExt) (kf := 1) hraw_pw)
  have h0_ok_s : ∀ r ∈ recs2S, r.getD 2 0 % 3 = 0 →
      r.getD 2 0 / 3 < 2 * P_0.m ∧ P_0.origin (r.getD 2 0 / 3) = r.getD 0 0 ∧
      P_0.target (r.getD 2 0 / 3) = r.getD 1 0 := by
    intro r hr h0
    rcases List.mem_append.mp (hperm2.subset hr) with hr1 | hr2
    · exact ⟨(hd2_ok r hr1).2.1, (hd2_ok r hr1).2.2.1, (hd2_ok r hr1).2.2.2.1⟩
    · have := (he2_ok r hr2).1; wr_omega
  have hrec2_decode : ∀ r ∈ edge2RecsPrefix C_ext C_ext.m,
      let e := r.getD 2 0 / 3
      ∃ he : e < origE.length,
        let j := origE[e]'he
        ∃ hj : j < T.m, j ∉ A.insideEdges ∧
          r.getD 0 0 < r.getD 1 0 ∧ r.getD 1 0 < nExt ∧
          Joins (T.edge ⟨j, hj⟩) (vOldArr.getD (r.getD 0 0) 0) (vOldArr.getD (r.getD 1 0) 0) ∧
          vOldArr.getD (r.getD 0 0) 0 ≠ vOldArr.getD (r.getD 1 0) 0 := by
    intro r hr
    simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨e, he, hr'⟩ := hr
    have he' : e < origE.length := horigE_len ▸ he
    have hget := cylExtNonLoopGraph_edge_eq T ehMark vNewArr he'
    wr_set j := origE[e]'he'
    obtain ⟨hj_lt, hmk0, hne_T⟩ := (mem_cylExtNonLoopIds_iff T ehMark T.m j).mp (List.getElem_mem he')
    have hj_not := (hehMark j hj_lt).mp hmk0
    have ⟨h1e, h2e⟩ := hedge_ext j hj_lt hj_not
    have h1 := hvOld_vNew _ h1e
    have h2 := hvOld_vNew _ h2e
    have hCget : C_ext.edges.getD e (0, 0) =
        (vNewArr.getD (T.edges.getD j (0, 0)).1 0, vNewArr.getD (T.edges.getD j (0, 0)).2 0) := by
      rw [List.getD_eq_getElem _ _ he]; exact hget
    have hne_c : (C_ext.edges.getD e (0, 0)).1 ≠ (C_ext.edges.getD e (0, 0)).2 := by
      rw [hCget]; intro hEq; dsimp only at hEq; exact hne_T (by rw [← h1.2, ← h2.2, hEq])
    rw [ite_neg' hne_c] at hr'
    have hTe : T.edge ⟨j, hj_lt⟩ = T.edges.getD j (0, 0) := (List.getD_eq_getElem _ _ hj_lt).symm
    split_ifs at hr' with hlt <;> simp only [List.mem_singleton] at hr' <;> subst hr'
    · have hdiv : (3 * e + 2) / 3 = e := by wr_omega
      refine ⟨by simpa [hdiv] using he', ?_⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv]
      refine ⟨hj_lt, hj_not, by wr_omega, by rw [hCget]; exact h1.1, ?_, by rw [hCget, h1.2, h2.2]; exact hne_T.symm⟩
      change Joins (T.edge ⟨j, hj_lt⟩) _ _
      rw [hCget, h1.2, h2.2, hTe]; exact Or.inr ⟨rfl, rfl⟩
    · have hdiv : (3 * e + 2) / 3 = e := by wr_omega
      refine ⟨by simpa [hdiv] using he', ?_⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv]
      refine ⟨hj_lt, hj_not, by wr_omega, by rw [hCget]; exact h2.1, ?_, by rw [hCget, h1.2, h2.2]; exact hne_T⟩
      change Joins (T.edge ⟨j, hj_lt⟩) _ _
      rw [hCget, h1.2, h2.2, hTe]; exact Or.inl ⟨rfl, rfl⟩
  have hcur_ex : ∀ r ∈ recs2S, r.getD 2 0 % 3 ≠ 0 →
      ∃ r0 ∈ recs2S, r0.getD 2 0 % 3 = 0 ∧ r0.getD 0 0 = r.getD 0 0 ∧ r0.getD 1 0 = r.getD 1 0 := by
    intro r hr hrne
    have hr2 : r ∈ edge2RecsPrefix C_ext C_ext.m := by
      rcases List.mem_append.mp (hperm2.subset hr) with hr1 | hr2
      · exact absurd (hd2_ok r hr1).1 hrne
      · exact hr2
    obtain ⟨he, hj_lt, hj_not, hlt, h1lt, hjoin, hne_v⟩ := hrec2_decode r hr2
    have hadj : ExtEdgeAdj T A (vOldArr.getD (r.getD 0 0) 0) (vOldArr.getD (r.getD 1 0) 0) :=
      ⟨hne_v, ⟨origE[r.getD 2 0 / 3]'he, hj_lt⟩, fun h => hj_not (List.mem_toFinset.mp h), hjoin⟩
    obtain ⟨d0, hd0, ho0, ht0⟩ := hP0_adj _ (by wr_omega) _ h1lt (Or.inl hadj)
    have hr0_raw : [r.getD 0 0, r.getD 1 0, 3 * d0] ∈ raw := by
      apply List.mem_append_left
      simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range]
      exact ⟨d0, hd0, by rw [ho0, ht0, ite_pos' hlt]; exact List.mem_singleton.mpr rfl⟩
    exact ⟨[r.getD 0 0, r.getD 1 0, 3 * d0], hperm2.mem_iff.mpr hr0_raw, by simp, by simp, by simp⟩
  have hc2_scan := cylScanCells2_props (vOld := vOldArr) (origE := origE) (P_0 := P_0) recs2S 0
    (fun r hr hrne => Or.inl (hcur_ex r hr hrne)) hrecs_sorted h0_ok_s
  have hc2_ok : ∀ p ∈ plan.cells2,
      p.2 < 2 * P_0.m ∧ p.1.ports.length = 2 ∧ p.1.verts = p.1.ports ∧
      p.1.ports.getD 0 0 = vOldArr.getD (P_0.origin p.2) 0 ∧
      p.1.ports.getD 1 0 = vOldArr.getD (P_0.target p.2) 0 ∧
      ∃ j : Fin T.m, p.1.edges = [j.1] ∧ j.1 ∉ A.insideEdges.toFinset ∧
        Joins (T.edge j) (p.1.ports.getD 0 0) (p.1.ports.getD 1 0) := by
    intro p hp
    obtain ⟨hp2, r, hr, hrne, horig, htgt, hp1⟩ := hc2_scan p hp
    have hr2 : r ∈ edge2RecsPrefix C_ext C_ext.m := by
      rcases List.mem_append.mp (hperm2.subset hr) with hr1 | hr2
      · exact absurd (hd2_ok r hr1).1 hrne
      · exact hr2
    obtain ⟨he, hj_lt, hj_not, _, _, hjoin, _⟩ := hrec2_decode r hr2
    refine ⟨hp2, by rw [hp1]; rfl, by rw [hp1], by rw [hp1, horig]; rfl, by rw [hp1, htgt]; rfl,
      ⟨origE[r.getD 2 0 / 3]'he, hj_lt⟩, ?_, fun h => hj_not (List.mem_toFinset.mp h), ?_⟩
    · rw [hp1]; dsimp only; rw [List.getD_eq_getElem _ _ he]
    · rw [hp1]; simpa using hjoin
  have hc10_ok : ∀ p ∈ plan.cells10,
      p.2 < nExt ∧ p.1.ports = [vOldArr.getD p.2 0] ∧ p.1.verts = [vOldArr.getD p.2 0] ∧
      ∃ j : Fin T.m, p.1.edges = [j.1] ∧ j.1 ∉ A.insideEdges.toFinset ∧
        T.edge j = (vOldArr.getD p.2 0, vOldArr.getD p.2 0) := by
    intro p hp
    simp only [plan, cylPlan, cylScanLoops, List.mem_filterMap, List.mem_range] at hp
    obtain ⟨j, hj, hsome⟩ := hp
    split_ifs at hsome with hmk0 heq
    injection hsome with hEq; subst hEq
    have hj_not := (hehMark j hj).mp hmk0
    have ⟨h1e, _⟩ := hedge_ext j hj hj_not
    have h1 := hvOld_vNew _ h1e
    refine ⟨h1.1, by dsimp only; rw [h1.2], by dsimp only; rw [h1.2], ⟨j, hj⟩, rfl,
      fun h => hj_not (List.mem_toFinset.mp h), ?_⟩
    have hget : T.edge ⟨j, hj⟩ = T.edges.getD j (0, 0) := (List.getD_eq_getElem _ _ hj).symm
    dsimp only; rw [hget, h1.2]; exact Prod.ext rfl heq.symm
  -- Edge partition: `plan.cells2.map (·.1.edges)` is a permutation of `origE.map ([·])`,
  -- and `plan.cells10.map (·.1.edges)` is the exterior loops in increasing order!
  have hc2_edges_perm : (plan.cells2.map fun p => p.1.edges).Perm (origE.map fun j => [j]) := by
    change (cylScanCells2 vOldArr origE recs2S 0).map (fun p => p.1.edges) |>.Perm (origE.map fun j => [j])
    rw [cylScanCells2_edges_map]
    have hfilt_perm : (recs2S.filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).Perm (edge2RecsPrefix C_ext C_ext.m) := by
      have hp := hperm2.filter (fun r => decide (r.getD 2 0 % 3 ≠ 0))
      refine hp.trans ?_
      unfold raw cylRecs2Raw; rw [List.filter_append]
      have hd0 : (dart2RecsPrefix P_0 (2 * P_0.m)).filter (fun r => decide (r.getD 2 0 % 3 ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro r hr; exact (by rw [decide_eq_true_eq]; exact not_not.mpr (hd2_ok r hr).1)
      have he1 : (edge2RecsPrefix C_ext C_ext.m).filter (fun r => decide (r.getD 2 0 % 3 ≠ 0)) =
          edge2RecsPrefix C_ext C_ext.m := by
        rw [List.filter_eq_self]; intro r hr; have h := (he2_ok r hr).1; exact decide_eq_true (by wr_omega)
      rw [hd0, he1, List.nil_append]
    refine (hfilt_perm.map _).trans ?_
    have heq_map : (edge2RecsPrefix C_ext C_ext.m).map (fun r => [origE.getD (r.getD 2 0 / 3) 0]) =
        ((edge2RecsPrefix C_ext C_ext.m).map fun r => r.getD 2 0 / 3).map (fun e => [origE.getD e 0]) := by
      rw [List.map_map]; rfl
    rw [heq_map, he2_map, ← horigE_len]
    have hrange : (List.range origE.length).map (fun e => [origE.getD e 0]) = origE.map (fun j => [j]) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hi]
    rw [hrange]
  have hc2_len_eq : plan.cells2.length = origE.length := by
    have := hc2_edges_perm.length_eq; simpa using this
  have hc2_edges_nd : (plan.cells2.map fun p => p.1.edges).Nodup :=
    hc2_edges_perm.nodup_iff.mpr ((cylExtNonLoopIds_nodup T ehMark T.m).map fun _ _ h => by simpa using h)
  have hc10_edges_nd : (plan.cells10.map fun p => p.1.edges).Nodup := by
    have haux : ∀ k, ((cylScanLoops T ehMark vNewArr k).map fun p => p.1.edges).Nodup := by
      intro k; induction k with
      | zero => simp [cylScanLoops]
      | succ k ih =>
        have hstep : cylScanLoops T ehMark vNewArr (k + 1) =
            cylScanLoops T ehMark vNewArr k ++
              (if ehMark.getD k 0 = 0 then
                if (T.edges.getD k (0, 0)).1 = (T.edges.getD k (0, 0)).2 then
                  [({ ports := [(T.edges.getD k (0, 0)).1], verts := [(T.edges.getD k (0, 0)).1],
                      edges := [k], face := 0 }, vNewArr.getD (T.edges.getD k (0, 0)).1 0)]
                else []
               else []) := by
          unfold cylScanLoops
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
          dsimp only; split_ifs <;> rfl
        rw [hstep, List.map_append]
        split_ifs
        · simp only [List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨ih, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
          subst hxy
          simp only [List.mem_singleton] at hy; subst hy
          simp only [List.mem_map, cylScanLoops, List.mem_filterMap, List.mem_range] at hx
          obtain ⟨p, ⟨j, hj, hsome⟩, hpe⟩ := hx
          split_ifs at hsome; injection hsome with hEq; subst hEq
          simp only [List.cons.injEq, and_true] at hpe; wr_omega
        · rw [List.map_nil, List.append_nil]; exact ih
        · rw [List.map_nil, List.append_nil]; exact ih
    exact haux T.m
  have hedges_part : ∀ j < T.m, j ∉ A.insideEdges.toFinset →
      ∃! i : Fin (plan.cells2.length + plan.cells10.length),
        if h : i.1 < plan.cells2.length then j ∈ (plan.cells2[i.1]'h).1.edges
        else j ∈ (plan.cells10[i.1 - plan.cells2.length]'(by wr_omega)).1.edges := by
    intro j hj hj_not
    have hmk0 : ehMark.getD j 0 = 0 := (hehMark j hj).mpr (fun h => hj_not (List.mem_toFinset.mpr h))
    by_cases hne : (T.edges.getD j (0, 0)).1 ≠ (T.edges.getD j (0, 0)).2
    · have hj_orig : j ∈ origE := (mem_cylExtNonLoopIds_iff T ehMark T.m j).mpr ⟨hj, hmk0, hne⟩
      have hj_map : [j] ∈ plan.cells2.map (fun p => p.1.edges) :=
        hc2_edges_perm.mem_iff.mpr (List.mem_map.mpr ⟨j, hj_orig, rfl⟩)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj_map
      have hidx2 : idx < plan.cells2.length := by simpa using hidx
      have hedge_eq : (plan.cells2[idx]'hidx2).1.edges = [j] := by simpa using hget
      refine ⟨⟨idx, by wr_omega⟩, by simp [hidx2, hedge_eq], fun i' hi' => ?_⟩
      by_cases hi2 : i'.1 < plan.cells2.length
      · simp only [hi2, ↓reduceDIte] at hi'
        obtain ⟨_, _, _, _, _, j0, hj0_eq, _, _⟩ := hc2_ok _ (List.getElem_mem hi2)
        rw [hj0_eq, List.mem_singleton] at hi'; subst hi'
        have hEq_el : (plan.cells2.map fun p => p.1.edges)[i'.1]'(by simpa using hi2) =
            (plan.cells2.map fun p => p.1.edges)[idx]'hidx := by simp [hj0_eq, hedge_eq]
        exact Fin.ext ((List.Nodup.getElem_inj_iff hc2_edges_nd).mp hEq_el)
      · exfalso
        simp only [hi2, ↓reduceDIte] at hi'
        obtain ⟨_, _, _, j0, hj0_eq, _, hloop⟩ := hc10_ok _ (List.getElem_mem _)
        rw [hj0_eq, List.mem_singleton] at hi'; subst hi'
        have hgetT : T.edge j0 = T.edges.getD j0.1 (0, 0) := (List.getD_eq_getElem _ _ j0.2).symm
        rw [hgetT] at hloop; exact hne (by rw [hloop])
    · push Not at hne
      have hp_mem : (Cell.mk [(T.edges.getD j (0, 0)).1] [(T.edges.getD j (0, 0)).1] [j] 0,
          vNewArr.getD (T.edges.getD j (0, 0)).1 0) ∈ plan.cells10 := by
        simp only [plan, cylPlan, cylScanLoops, List.mem_filterMap, List.mem_range]
        exact ⟨j, hj, by rw [ite_pos' hmk0, ite_pos' hne]⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp_mem
      have hedge_eq : (plan.cells10[idx]'hidx).1.edges = [j] := by rw [hget]
      refine ⟨⟨plan.cells2.length + idx, by wr_omega⟩, ?_, fun i' hi' => ?_⟩
      · have hnotlt : ¬ plan.cells2.length + idx < plan.cells2.length := by wr_omega
        simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, hedge_eq, List.mem_singleton]
      · by_cases hi2 : i'.1 < plan.cells2.length
        · exfalso
          simp only [hi2, ↓reduceDIte] at hi'
          obtain ⟨_, _, _, _, _, j0, hj0_eq, _, _⟩ := hc2_ok _ (List.getElem_mem hi2)
          rw [hj0_eq, List.mem_singleton] at hi'; subst hi'
          have hj_mem2 : [j0.1] ∈ plan.cells2.map (fun p => p.1.edges) :=
            List.mem_map.mpr ⟨_, List.getElem_mem hi2, hj0_eq⟩
          have hj_orig := List.mem_map.mp (hc2_edges_perm.mem_iff.mp hj_mem2)
          obtain ⟨j1, hj1_m, hj1_eq⟩ := hj_orig
          simp only [List.cons.injEq, and_true] at hj1_eq; subst hj1_eq
          exact ((mem_cylExtNonLoopIds_iff T ehMark T.m j0.1).mp hj1_m).2.2 hne
        · simp only [hi2, ↓reduceDIte] at hi'
          obtain ⟨_, _, _, j0, hj0_eq, _, _⟩ := hc10_ok _ (List.getElem_mem _)
          rw [hj0_eq, List.mem_singleton] at hi'; subst hi'
          have hEq_el : (plan.cells10.map fun p => p.1.edges)[i'.1 - plan.cells2.length]'(by simp; wr_omega) =
              (plan.cells10.map fun p => p.1.edges)[idx]'(by simp [hidx]) := by simp [hj0_eq, hedge_eq]
          have hidx_eq := (List.Nodup.getElem_inj_iff hc10_edges_nd).mp hEq_el
          exact Fin.ext (by dsimp only; wr_omega)
  have hvalid := cylOutputRendition_valid hS hΩ4 hA hvOld_mem hvNew_vOld hvOld_vNew
    hP0 hCl0 hχ0 hP0_n hP0_ll hd_out hf_out0 hd_in hf_in0 hf_ne0 rfl hc2_ok hc10_ok hedges_part
  have hfin := diskFinalRot_basic hP0 hCl0 hP0_n hP0_ll
    (fun p hp => (hc2_ok p hp).1) (fun p hp => (hc10_ok p hp).1)
  have hds_lt : ∀ d ∈ diskParDarts P_0 nExt plan, d < 2 * P_0.m := by
    intro d hd; rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1; exact (hc2_ok p hp).1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      exact bufDart_lt_two_m_ce hP0 (hP0_n ▸ List.mem_range.mp hu)
  have hls_lt : ∀ d ∈ diskLoopDarts P_0 plan, d < 2 * P_0.m := by
    intro d hd; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact bufDart_lt_two_m_ce hP0 (hP0_n ▸ (hc10_ok p hp).1)
  -- Encode length bound
  have hmap_len : R.map.encode.length = 1 + 16 * (diskFinalRot P_0 nExt plan).m :=
    posRot_toNodeMap_encode_length ..
  have hc2_le : plan.cells2.length ≤ T.m := hc2_len_eq ▸ cylExtNonLoopIds_length_le T ehMark T.m
  have hc10_le : plan.cells10.length ≤ T.m := cylScanLoops_length_le T ehMark vNewArr T.m
  have hds_len : (diskParDarts P_0 nExt plan).length = plan.cells2.length + nExt := by
    simp [diskParDarts]
  have hls_len : (diskLoopDarts P_0 plan).length = plan.cells10.length := by
    simp [diskLoopDarts]
  have hcell2_enc : ∀ c ∈ (plan.cells2.zipIdx.map fun p =>
        Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + p.2))),
      c.encode.length = 9 := by
    intro c hc
    obtain ⟨⟨p, q⟩, hmem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
    dsimp only at hi hget
    obtain ⟨_, hplen, hv_eq, _, _, j0, he_eq, _, _⟩ := hc2_ok p (hget ▸ List.getElem_mem hi)
    simp [Cell.encode, encList, hv_eq, hplen, he_eq]
  have hcell10_enc : ∀ c ∈ (plan.cells10.zipIdx.map fun p =>
        Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + (diskParDarts P_0 nExt plan).length + p.2) + 2)),
      c.encode.length = 7 := by
    intro c hc
    obtain ⟨⟨p, q⟩, hmem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
    dsimp only at hi hget
    obtain ⟨_, hp_eq, hv_eq, j0, he_eq, _, _⟩ := hc10_ok p (hget ▸ List.getElem_mem hi)
    simp [Cell.encode, encList, hp_eq, hv_eq, he_eq]
  have hflat_le : ∀ (xs : List Cell) (k : ℕ),
      (∀ x ∈ xs, x.encode.length ≤ k) → (xs.flatMap Cell.encode).length ≤ k * xs.length := by
    intro xs k hf
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hf a List.mem_cons_self
      have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      rw [Nat.mul_succ]; wr_omega
  have hc2_flat := hflat_le
    (plan.cells2.zipIdx.map fun p => Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + p.2)))
    9 (fun c hc => le_of_eq (hcell2_enc c hc))
  have hc10_flat := hflat_le
    (plan.cells10.zipIdx.map fun p =>
      Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + (diskParDarts P_0 nExt plan).length + p.2) + 2))
    7 (fun c hc => le_of_eq (hcell10_enc c hc))
  have hR_enc : R.encode.length ≤ 1 + 16 * (P_0.m + nExt + 2 * T.m) + 10 * T.m +
      A.rim.length + A.insideVerts.length + A.insideEdges.length + 10 := by
    have hmfin_eq := hfin.2.2.2.2.1
    simp only [Rendition.encode, List.length_append, List.length_cons, List.length_nil, hmap_len]
    have hcells_eq : R.cells = Cell.mk A.rim A.insideVerts A.insideEdges
          (diskOuterFlag P_0 nExt plan isEven_in d_in) ::
        ((plan.cells2.zipIdx.map fun p => Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + p.2))) ++
         (plan.cells10.zipIdx.map fun p =>
           Cell.mk p.1.1.ports p.1.1.verts p.1.1.edges (4 * (P_0.m + (diskParDarts P_0 nExt plan).length + p.2) + 2))) := by
      simp [R, cylOutputRendition, diskOutputCells, plan, cylPlan]
    rw [hcells_eq, List.flatMap_cons, List.flatMap_append, List.length_append, List.length_append]
    have hcH_len : (Cell.mk A.rim A.insideVerts A.insideEdges
        (diskOuterFlag P_0 nExt plan isEven_in d_in)).encode.length =
        4 + A.rim.length + A.insideVerts.length + A.insideEdges.length := by
      simp [Cell.encode, encList]; wr_omega
    rw [hcH_len]
    simp only [List.length_map, List.length_zipIdx] at hc2_flat hc10_flat
    have htot_e : plan.cells2.length + plan.cells10.length ≤ T.m := by
      -- Every edge `j < T.m` is either a non-loop exterior edge or a loop exterior edge, never both!
      have hdisj : ∀ k, (cylExtNonLoopIds T ehMark k).length + (cylScanLoops T ehMark vNewArr k).length ≤ k := by
        intro k; induction k with
        | zero => simp [cylExtNonLoopIds, cylScanLoops]
        | succ k ih =>
          simp only [cylExtNonLoopIds, cylScanLoops, List.range_succ, List.filterMap_append,
            List.filterMap_cons, List.filterMap_nil, List.length_append] at ih ⊢
          split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega
      rw [hc2_len_eq]; exact hdisj T.m
    wr_omega
  exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2, hds_lt, hls_lt,
    hfin.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.2, hR_enc⟩

/-! ## Section 2: `cylBuildExtNonLoops` — build `C_ext.encode` and `extOrigE` -/

/-- Scan `T.edges` once: for each exterior non-loop edge `j` (`ehMark[j] == 0 ∧ u ≠ v`),
write `(vNew[u], vNew[v])` into `outG + 2 + 2 * cnt` and `j` into `outOrigE + cnt`. Writes
header `(nExt, cnt)` at `outG`, returning `cnt = C_ext.m`. -/
wram_def cylBuildExtNonLoops (tPtr, ehMark, vNew, nExt, outG, outOrigE) {
  tM := mem[tPtr + 1]
  cnt := 0
  for j in 0 .. tM {
    mk := mem[ehMark + j]
    if mk == 0 {
      u := mem[tPtr + 2 + j + j]
      v := mem[tPtr + 2 + j + j + 1]
      if u == v {
        u := 0; v := 0; mk := 0
      } else {
        nu := mem[vNew + u]
        nv := mem[vNew + v]
        mem[outG + 2 + cnt + cnt] := nu
        mem[outG + 2 + cnt + cnt + 1] := nv
        mem[outOrigE + cnt] := j
        cnt := cnt + 1
        nu := 0; nv := 0; u := 0; v := 0; mk := 0
      }
    } else {
      mk := 0
    }
  }
  mem[outG] := nExt
  mem[outG + 1] := cnt
  return cnt
}

def cylBuildExtNonLoopsSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ) where
  pre := fun (T, ehMark, vNew, nExt) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (outG : ℕ) (outOE : ℕ),
    ⌜args = [tPtr, ehPtr, vnPtr, nExt, outG, outOE] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      outG + 2 + 2 * T.m < 2 ^ w ∧ outOE + T.m < 2 ^ w ∧ nExt < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.free outG (2 + 2 * T.m) * Assn.free outOE T.m
  post := fun (T, ehMark, vNew, nExt) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (outG : ℕ) (outOE : ℕ),
    let C_ext := cylExtNonLoopGraph T ehMark vNew nExt
    let origE := cylExtNonLoopIds T ehMark T.m
    ⌜args = [tPtr, ehPtr, vnPtr, nExt, outG, outOE] ∧
      v = C_ext.m ∧ C_ext.m ≤ T.m ∧ origE.length = C_ext.m⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list outG C_ext.encode *
    Assn.free (outG + C_ext.encode.length) (2 * T.m - 2 * C_ext.m) *
    Assn.list outOE origE * Assn.free (outOE + C_ext.m) (T.m - C_ext.m)

theorem cylBuildExtNonLoops_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylBuildExtNonLoops) :
    Meets w p f ((cylBuildExtNonLoopsSpec w).withCost fun x _ => 125 * x.1.m + 55) := by
  sep_enter ⟨T, ehMark, vNew, nExt⟩ with hT hehL hvnL htFit hehFit hvnFit houtG houtOE hnExt hw2
  sep_apply Wram.list_encode_eq tPtr T
  have ht2 : tPtr + 1 + 1 = tPtr + 2 := by wr_omega
  rw [ht2]
  have houtG_sp : Assn.free outG (2 + 2 * T.m) =
      (outG ↦ 0) * (outG + 1 ↦ 0) * Assn.free (outG + 2) (T.m + T.m) := by
    rw [free_split_ce, show Assn.free outG 2 = (outG ↦ 0) * (outG + 1 ↦ 0) by simp [Assn.free, Assn.list],
      show 2 * T.m = T.m + T.m by wr_omega]
  sep_apply houtG_sp
  sep_apply (show Assn.free (outG + 2) (T.m + T.m) =
      Assn.list (outG + 2) (Wram.padList (T.m + T.m) (edgeCells (extNonLoopEdgesPrefix T ehMark vNew 0))) by
    simp [Assn.free, Wram.padList, edgeCells, extNonLoopEdgesPrefix])
  sep_apply (show Assn.free outOE T.m =
      Assn.list outOE (Wram.padList T.m (cylExtNonLoopIds T ehMark 0)) by
    simp [Assn.free, Wram.padList, cylExtNonLoopIds])
  sep_step -- tM
  sep_step -- cnt := 0
  sep_for fun j =>
    ⟨[tPtr, ehPtr, vnPtr, nExt, outG, outOE, T.m,
      (extNonLoopEdgesPrefix T ehMark vNew j).length, j, 0, 0, 0, 0, 0],
     j ≤ T.m, 110 * (T.m - j) + 25,
     [tPtr ↦ T.n, tPtr + 1 ↦ T.m, Assn.list (tPtr + 2) (edgeCells T.edges),
      Assn.list ehPtr ehMark, Assn.list vnPtr vNew,
      outG ↦ 0, outG + 1 ↦ 0,
      Assn.list (outG + 2) (Wram.padList (T.m + T.m) (edgeCells (extNonLoopEdgesPrefix T ehMark vNew j))),
      Assn.list outOE (Wram.padList T.m (cylExtNonLoopIds T ehMark j))]⟩
  · have hle := extNonLoopEdgesPrefix_length_le T ehMark vNew j
    have hlen_id := length_cylExtNonLoopIds_eq T ehMark vNew j
    have hpadE_len : (Wram.padList (T.m + T.m)
        (edgeCells (extNonLoopEdgesPrefix T ehMark vNew j))).length = T.m + T.m :=
      Wram.length_padList (by rw [length_edgeCells]; wr_omega)
    have hpadO_len : (Wram.padList T.m (cylExtNonLoopIds T ehMark j)).length = T.m :=
      Wram.length_padList (by wr_omega)
    have htE_len : (edgeCells T.edges).length = T.m + T.m := length_edgeCells _
    have hget1 : (edgeCells T.edges)[j + j]'(by wr_omega) = (T.edges.getD j (0, 0)).1 :=
      edgeCells_get_fst_ce hhi
    have hget2 : (edgeCells T.edges)[j + j + 1]'(by wr_omega) = (T.edges.getD j (0, 0)).2 :=
      edgeCells_get_snd_ce hhi
    have he_lt := hT _ (List.getElem_mem hhi)
    have he1_lt : (T.edges.getD j (0, 0)).1 < T.n := by rw [List.getD_eq_getElem _ _ hhi]; exact he_lt.1
    have he2_lt : (T.edges.getD j (0, 0)).2 < T.n := by rw [List.getD_eq_getElem _ _ hhi]; exact he_lt.2
    have hmk_get : ehMark[j]'(by wr_omega) = ehMark.getD j 0 := (List.getD_eq_getElem ehMark 0 (by wr_omega)).symm
    sep_step -- mk
    sep_step -- if mk == 0
    · have hmk0 : ehMark.getD j 0 = 0 := by rw [← hmk_get]; exact hcond
      sep_step; rw [hget1] at hu; subst hu
      sep_step; rw [hget2] at hv; subst hv
      sep_step -- if u == v
      · have hstepE : extNonLoopEdgesPrefix T ehMark vNew (j + 1) = extNonLoopEdgesPrefix T ehMark vNew j := by
          unfold extNonLoopEdgesPrefix
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ite_pos' hmk0, ite_neg' (not_not.mpr hcond_1)]; simp
        have hstepO : cylExtNonLoopIds T ehMark (j + 1) = cylExtNonLoopIds T ehMark j := by
          unfold cylExtNonLoopIds
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ite_pos' hmk0, ite_neg' (not_not.mpr hcond_1)]; simp
        sep_run
      · have hu_lt' : (T.edges.getD j (0, 0)).1 < vNew.length := by rw [hvnL]; exact he1_lt
        have hv_lt' : (T.edges.getD j (0, 0)).2 < vNew.length := by rw [hvnL]; exact he2_lt
        have hnu_eq : vNew[(T.edges.getD j (0, 0)).1]'hu_lt' =
            vNew.getD (T.edges.getD j (0, 0)).1 0 := (List.getD_eq_getElem vNew 0 hu_lt').symm
        have hnv_eq : vNew[(T.edges.getD j (0, 0)).2]'hv_lt' =
            vNew.getD (T.edges.getD j (0, 0)).2 0 := (List.getD_eq_getElem vNew 0 hv_lt').symm
        sep_step; rw [hnu_eq] at hnu; subst hnu
        sep_step; rw [hnv_eq] at hnv; subst hnv
        have hstepE : extNonLoopEdgesPrefix T ehMark vNew (j + 1) =
            extNonLoopEdgesPrefix T ehMark vNew j ++
              [(vNew.getD (T.edges.getD j (0, 0)).1 0, vNew.getD (T.edges.getD j (0, 0)).2 0)] := by
          unfold extNonLoopEdgesPrefix
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ite_pos' hmk0, ite_pos' hcond_1]
        have hstepO : cylExtNonLoopIds T ehMark (j + 1) = cylExtNonLoopIds T ehMark j ++ [j] := by
          unfold cylExtNonLoopIds
          rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            ite_pos' hmk0, ite_pos' hcond_1]
        sep_step; sep_step; sep_step; sep_step; sep_run
        · exact (padList_set_two_ce (by wr_omega) _ _).trans
            (congrArg (fun ps => Wram.padList (T.m + T.m) (edgeCells ps)) hstepE.symm)
        · rw [← hlen_id]
          exact (padList_set_one_ce (by wr_omega) j).trans
            (congrArg (Wram.padList T.m) hstepO.symm)
    · have hmk_ne : ehMark.getD j 0 ≠ 0 := by rw [← hmk_get]; exact hcond
      have hstepE : extNonLoopEdgesPrefix T ehMark vNew (j + 1) = extNonLoopEdgesPrefix T ehMark vNew j := by
        unfold extNonLoopEdgesPrefix
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          ite_neg' hmk_ne]; simp
      have hstepO : cylExtNonLoopIds T ehMark (j + 1) = cylExtNonLoopIds T ehMark j := by
        unfold cylExtNonLoopIds
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          ite_neg' hmk_ne]; simp
      sep_run
  · sep_apply (show (tPtr ↦ T.n) * (tPtr + 1 ↦ T.m) * Assn.list (tPtr + 2) (edgeCells T.edges) =
        Assn.list tPtr T.encode by rw [Wram.list_encode_eq tPtr T, ht2])
    sep_step -- mem[outG] := nExt
    sep_step -- mem[outG + 1] := cnt
    wr_set C_ext := cylExtNonLoopGraph T ehMark vNew nExt
    wr_set origE := cylExtNonLoopIds T ehMark T.m
    have hCm_le : C_ext.m ≤ T.m := extNonLoopEdgesPrefix_length_le T ehMark vNew T.m
    have horigE_len : origE.length = C_ext.m := length_cylExtNonLoopIds_eq T ehMark vNew T.m
    have hCenc_len : C_ext.encode.length = 2 + 2 * C_ext.m := graph_encode_length C_ext
    have hCm_eq : (extNonLoopEdgesPrefix T ehMark vNew T.m).length = C_ext.m := rfl
    have hG_sp : (outG ↦ nExt) * (outG + 1 ↦ (extNonLoopEdgesPrefix T ehMark vNew T.m).length) *
        Assn.list (outG + 2) (Wram.padList (T.m + T.m) (edgeCells (extNonLoopEdgesPrefix T ehMark vNew T.m))) =
        Assn.list outG C_ext.encode * Assn.free (outG + C_ext.encode.length) (2 * T.m - 2 * C_ext.m) := by
      rw [hCm_eq]
      change (outG ↦ nExt) * (outG + 1 ↦ C_ext.m) *
        Assn.list (outG + 2) (Wram.padList (T.m + T.m) (edgeCells C_ext.edges)) = _
      rw [Wram.padList, Assn.list_append, length_edgeCells, Wram.list_encode_eq outG C_ext,
        show outG + 1 + 1 = outG + 2 by wr_omega, hCenc_len]
      have h1 : outG + 2 + (C_ext.edges.length + C_ext.edges.length) = outG + (2 + 2 * C_ext.m) := by
        change outG + 2 + (C_ext.m + C_ext.m) = _; wr_omega
      have h2 : T.m + T.m - (C_ext.edges.length + C_ext.edges.length) = 2 * T.m - 2 * C_ext.m := by
        change T.m + T.m - (C_ext.m + C_ext.m) = _; wr_omega
      rw [h1, h2]; change _ = _ * Assn.list _ _; ac_rfl
    have hO_sp : Assn.list outOE (Wram.padList T.m origE) =
        Assn.list outOE origE * Assn.free (outOE + C_ext.m) (T.m - C_ext.m) := by
      rw [Wram.padList, Assn.list_append, horigE_len]; rfl
    sep_apply hG_sp
    sep_apply hO_sp
    sep_step -- return cnt

/-! ## Section 3: `cylExtractC2Darts` and `cylExtractLoopDarts` -/

/-- Scan width-3 sorted records `recs[0..n2)`: on kind-0 update `curD := tag / 3`, on kind-2
append `curD` to `dst`. Returns `nC2 = (cylScanDarts recs 0).length`. -/
wram_def cylExtractC2Darts (rp, n2, dst) {
  curD := 0
  cnt := 0
  for i in 0 .. n2 {
    tag := mem[rp + i + i + i + 2]
    if tag % 3 == 0 {
      curD := tag / 3
    } else {
      mem[dst + cnt] := curD
      cnt := cnt + 1
    }
    tag := 0
  }
  return cnt
}

def cylExtractC2DartsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun recs args => ⨆ (rp : ℕ) (dst : ℕ),
    ⌜args = [rp, recs.length, dst] ∧ Uniform 3 recs ∧
      rp + 3 * recs.length + 3 < 2 ^ w ∧ dst + recs.length < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.free dst recs.length
  post := fun recs args v => ⨆ (rp : ℕ) (dst : ℕ),
    let ds := cylScanDarts recs 0
    ⌜args = [rp, recs.length, dst] ∧ v = ds.length ∧ ds.length ≤ recs.length⌝ *
    Assn.list rp recs.flatten * Assn.list dst ds * Assn.free (dst + ds.length) (recs.length - ds.length)

private lemma flatten_getElem_three {L : List (List ℕ)} (hU : Uniform 3 L)
    {i j : ℕ} (hi : i < L.length) (hj : j < 3)
    (h : 3 * i + j < L.flatten.length) :
    L.flatten[3 * i + j]'h = (L.getD i []).getD j 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    have ha : a.length = 3 := hU a List.mem_cons_self
    have htl : Uniform 3 tl := fun r hr => hU r (List.mem_cons_of_mem _ hr)
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getD_cons_zero]
      rw [List.getElem_append_left (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      simp only [List.flatten_cons, List.getD_cons_succ]
      rw [List.getElem_append_right (by wr_omega)]
      have hidx : 3 * (k + 1) + j - a.length = 3 * k + j := by wr_omega
      simp only [hidx]
      exact ih htl hk (by simp only [List.flatten_cons, List.length_append] at h; wr_omega)

theorem cylExtractC2Darts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylExtractC2Darts) :
    Meets w p f ((cylExtractC2DartsSpec w).withCost fun recs _ => 80 * recs.length + 35) := by
  sep_enter recs with hU hrp hdst hw3
  have hfl : recs.flatten.length = 3 * recs.length := by have := hU.length_flatten; wr_omega
  sep_apply (show Assn.free dst recs.length =
      Assn.list dst (Wram.padList recs.length (cylScanDartsPrefix recs 0).1) by
    simp [Assn.free, Wram.padList, cylScanDartsPrefix])
  sep_step -- curD := 0
  sep_step -- cnt := 0
  sep_for fun i =>
    ⟨[rp, recs.length, dst, (cylScanDartsPrefix recs i).2, (cylScanDartsPrefix recs i).1.length, i, 0],
     i ≤ recs.length, 65 * (recs.length - i) + 15,
     [Assn.list rp recs.flatten,
      Assn.list dst (Wram.padList recs.length (cylScanDartsPrefix recs i).1)]⟩
  · have hle := cylScanDartsPrefix_length_le recs i
    have hpad_len : (Wram.padList recs.length (cylScanDartsPrefix recs i).1).length = recs.length :=
      Wram.length_padList (by wr_omega)
    have hget : recs.flatten[i + i + i + 2]'(by wr_omega) = (recs.getD i []).getD 2 0 := by
      have h1 := flatten_getElem_three hU hhi (j := 2) (by wr_omega) (by wr_omega)
      simpa only [show 3 * i + 2 = i + i + i + 2 by wr_omega] using h1
    sep_step; rw [hget] at htag; subst htag
    sep_step -- if tag % 3 == 0
    · have hstep : cylScanDartsPrefix recs (i + 1) =
          ((cylScanDartsPrefix recs i).1, (recs.getD i []).getD 2 0 / 3) := by
        rw [cylScanDartsPrefix]; dsimp only; rw [ite_pos' hcond]
      sep_run
    · have hstep : cylScanDartsPrefix recs (i + 1) =
          ((cylScanDartsPrefix recs i).1 ++ [(cylScanDartsPrefix recs i).2],
           (cylScanDartsPrefix recs i).2) := by
        rw [cylScanDartsPrefix]; dsimp only; rw [ite_neg' hcond]
      sep_step; sep_step; sep_run
      · rw [hstep]; exact padList_set_one_ce (by wr_omega) _
  · rw [cylScanDartsPrefix_full]
    have hle := cylScanDarts_length_le recs 0
    sep_apply (show Assn.list dst (Wram.padList recs.length (cylScanDarts recs 0)) =
        Assn.list dst (cylScanDarts recs 0) *
        Assn.free (dst + (cylScanDarts recs 0).length) (recs.length - (cylScanDarts recs 0).length) by
      rw [Wram.padList, Assn.list_append]; rfl)
    sep_step -- return cnt

/-- Scan `T.edges` once: for each exterior loop `j` (`ehMark[j] == 0 ∧ u == v`),
write `bufDart P_0 (vNew[u]) = p0Rot[p0Off[vNew[u]]]` into `dst`. Returns `nC10`. -/
wram_def cylExtractLoopDarts (tPtr, ehMark, vNew, p0Off, p0Rot, dst) {
  tM := mem[tPtr + 1]
  cnt := 0
  for j in 0 .. tM {
    mk := mem[ehMark + j]
    if mk == 0 {
      u := mem[tPtr + 2 + j + j]
      v := mem[tPtr + 2 + j + j + 1]
      if u == v {
        nu := mem[vNew + u]
        off := mem[p0Off + nu]
        d := mem[p0Rot + off]
        mem[dst + cnt] := d
        cnt := cnt + 1
        nu := 0; off := 0; d := 0; u := 0; v := 0; mk := 0
      } else {
        u := 0; v := 0; mk := 0
      }
    } else {
      mk := 0
    }
  }
  return cnt
}

def cylExtractLoopDartsSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × PosRot) where
  pre := fun (T, ehMark, vNew, P_0) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (dst : ℕ),
    ⌜args = [tPtr, ehPtr, vnPtr, p0Off, p0Rot, dst] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ vNew.length = T.n ∧ P_0.IsValid ∧
      (∀ j < T.m, ehMark.getD j 0 = 0 → (T.edges.getD j (0, 0)).1 = (T.edges.getD j (0, 0)).2 →
        vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n) ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧ vnPtr + T.n < 2 ^ w ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧ dst + T.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.free dst T.m
  post := fun (T, ehMark, vNew, P_0) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (vnPtr : ℕ) (p0Off : ℕ) (p0Rot : ℕ) (dst : ℕ),
    let ls := (cylScanLoops T ehMark vNew T.m).map fun p => bufDart P_0 p.2
    ⌜args = [tPtr, ehPtr, vnPtr, p0Off, p0Rot, dst] ∧ v = ls.length ∧ ls.length ≤ T.m⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list vnPtr vNew *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dst ls * Assn.free (dst + ls.length) (T.m - ls.length)

theorem cylExtractLoopDarts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylExtractLoopDarts) :
    Meets w p f ((cylExtractLoopDartsSpec w).withCost fun x _ => 125 * x.1.m + 45) := by
  sep_enter ⟨T, ehMark, vNew, P_0⟩ with hT hehL hvnL hP0 hloop_lt htFit hehFit hvnFit hpO hpR hdst hw2
  sep_apply Wram.list_encode_eq tPtr T
  have ht2 : tPtr + 1 + 1 = tPtr + 2 := by wr_omega
  rw [ht2]
  have hlo : (posRotOffsets P_0).length = P_0.n + 1 := by rw [posRotOffsets, length_offsets]
  have hlt : P_0.rot.flatten.length = 2 * P_0.m := by rw [hP0.rot_perm.length_eq, List.length_range]
  have hflat := posRot_flatten_eq_targets hP0
  have hstart_tot := posRot_start_eq_two_m hP0
  let pref (k : ℕ) : List ℕ := (cylScanLoops T ehMark vNew k).map fun p => bufDart P_0 p.2
  sep_apply (show Assn.free dst T.m = Assn.list dst (Wram.padList T.m (pref 0)) by
    simp [Assn.free, Wram.padList, pref, cylScanLoops])
  sep_step -- tM
  sep_step -- cnt := 0
  sep_for fun j =>
    ⟨[tPtr, ehPtr, vnPtr, p0Off, p0Rot, dst, T.m, (pref j).length, j, 0, 0, 0, 0, 0, 0],
     j ≤ T.m, 110 * (T.m - j) + 20,
     [tPtr ↦ T.n, tPtr + 1 ↦ T.m, Assn.list (tPtr + 2) (edgeCells T.edges),
      Assn.list ehPtr ehMark, Assn.list vnPtr vNew,
      Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
      Assn.list dst (Wram.padList T.m (pref j))]⟩
  · have hle : (pref j).length ≤ j := by simp only [pref, List.length_map]; exact cylScanLoops_length_le ..
    have hpad_len : (Wram.padList T.m (pref j)).length = T.m := Wram.length_padList (by wr_omega)
    have htE_len : (edgeCells T.edges).length = T.m + T.m := length_edgeCells _
    have hget1 : (edgeCells T.edges)[j + j]'(by wr_omega) = (T.edges.getD j (0, 0)).1 :=
      edgeCells_get_fst_ce hhi
    have hget2 : (edgeCells T.edges)[j + j + 1]'(by wr_omega) = (T.edges.getD j (0, 0)).2 :=
      edgeCells_get_snd_ce hhi
    have he_lt := hT _ (List.getElem_mem hhi)
    have he1_lt : (T.edges.getD j (0, 0)).1 < T.n := by rw [List.getD_eq_getElem _ _ hhi]; exact he_lt.1
    have hmk_get : ehMark[j]'(by wr_omega) = ehMark.getD j 0 := (List.getD_eq_getElem ehMark 0 (by wr_omega)).symm
    sep_step -- mk
    sep_step -- if mk == 0
    · have hmk0 : ehMark.getD j 0 = 0 := by rw [← hmk_get]; exact hcond
      sep_step; rw [hget1] at hu; subst hu
      sep_step; rw [hget2] at hv; subst hv
      sep_step -- if u == v
      · have hnu_lt : vNew.getD (T.edges.getD j (0, 0)).1 0 < P_0.n := hloop_lt j hhi hmk0 hcond_1
        have hnu_get : vNew[(T.edges.getD j (0, 0)).1]'(by wr_omega) =
            vNew.getD (T.edges.getD j (0, 0)).1 0 := (List.getD_eq_getElem vNew 0 (by wr_omega)).symm
        wr_set nuv := vNew.getD (T.edges.getD j (0, 0)).1 0
        have hoff_get : (posRotOffsets P_0)[nuv]'(by wr_omega) = start (fun v => P_0.rot.getD v []) nuv := by
          rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
        have hpos_deg : 0 < (P_0.rot.getD nuv []).length := hP0.deg_pos nuv hnu_lt
        have hoff_lt : start (fun v => P_0.rot.getD v []) nuv < 2 * P_0.m := by
          have h1 : start (fun v => P_0.rot.getD v []) nuv + (P_0.rot.getD nuv []).length ≤ 2 * P_0.m := by
            rw [← start_succ, ← hstart_tot]; exact start_mono _ (by wr_omega)
          wr_omega
        have hd_get : P_0.rot.flatten[start (fun v => P_0.rot.getD v []) nuv]'
            (by rw [hlt]; exact hoff_lt) = bufDart P_0 nuv := by
          have h1 : P_0.rot.flatten.getD (start (fun v => P_0.rot.getD v []) nuv + 0) 0 =
              (P_0.rot.getD nuv []).getD 0 0 := by
            rw [hflat]; exact targets_getD hnu_lt hpos_deg
          rw [Nat.add_zero] at h1
          rw [← List.getD_eq_getElem _ 0, h1]; rfl
        have hstep : pref (j + 1) = pref j ++ [bufDart P_0 nuv] := by
          simp only [pref, cylScanLoops, List.range_succ, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil, ite_pos' hmk0, ite_pos' hcond_1, List.map_append, List.map_singleton]
          rfl
        sep_step; rw [hnu_get] at hnu; subst hnu
        sep_step; rw [hoff_get] at hoff; subst hoff
        sep_step; rw [hd_get] at hd; subst hd
        sep_step; sep_step; sep_run
        exact (padList_set_one_ce (by wr_omega) _).trans (congrArg (Wram.padList T.m) hstep.symm)
      · have hstep : pref (j + 1) = pref j := by
          simp only [pref, cylScanLoops, List.range_succ, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil, ite_pos' hmk0, ite_neg' hcond_1, List.append_nil]
        sep_run
    · have hmk_ne : ehMark.getD j 0 ≠ 0 := by rw [← hmk_get]; exact hcond
      have hstep : pref (j + 1) = pref j := by
        simp only [pref, cylScanLoops, List.range_succ, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, ite_neg' hmk_ne, List.append_nil]
      sep_run
  · sep_apply (show (tPtr ↦ T.n) * (tPtr + 1 ↦ T.m) * Assn.list (tPtr + 2) (edgeCells T.edges) =
        Assn.list tPtr T.encode by rw [Wram.list_encode_eq tPtr T, ht2])
    have hle : (pref T.m).length ≤ T.m := by simp only [pref, List.length_map]; exact cylScanLoops_length_le ..
    sep_apply (show Assn.list dst (Wram.padList T.m (pref T.m)) =
        Assn.list dst (pref T.m) * Assn.free (dst + (pref T.m).length) (T.m - (pref T.m).length) by
      rw [Wram.padList, Assn.list_append]; rfl)
    sep_step -- return cnt

/-! ## Section 4: `cylComputeFlag` and `cylExpandAndMap` -/

/-- Compute `diskOuterFlag P_0 nExt plan isEven d0` in `P_fin` from `(p0Next, parEnt, pFinPrev)`. -/
wram_def cylComputeFlag (p0Next, parEnt, pFinPrev, d0, isEven) {
  if isEven == 1 {
    pe := mem[parEnt + d0]
    return pe + pe
  } else {
    dn := mem[p0Next + d0]
    pe := mem[parEnt + dn]
    pr := mem[pFinPrev + pe]
    return pr + pr + 1
  }
}

def cylComputeFlagSpec (w : ℕ) : Spec (PosRot × List ℕ × PosRot × ℕ × Bool) where
  pre := fun (P_0, ds, P_fin, d0, isEven) args =>
    ⨆ (p0Next : ℕ) (parEnt : ℕ) (pFinPrev : ℕ),
    ⌜args = [p0Next, parEnt, pFinPrev, d0, isEven.toNat] ∧
      P_0.IsValid ∧ P_fin.IsValid ∧ P_0.m + ds.length ≤ P_fin.m ∧
      d0 < 2 * P_0.m ∧ (∀ d ∈ ds, d < 2 * P_0.m) ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ parEnt + 2 * P_0.m < 2 ^ w ∧
      pFinPrev + 2 * P_fin.m < 2 ^ w ∧ 4 * P_fin.m + 4 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.list pFinPrev (posRotPrevList P_fin)
  post := fun (P_0, ds, P_fin, d0, isEven) args v =>
    ⨆ (p0Next : ℕ) (parEnt : ℕ) (pFinPrev : ℕ),
    ⌜args = [p0Next, parEnt, pFinPrev, d0, isEven.toNat] ∧
      v = (if isEven then 2 * PosRot.parEnter P_0.m ds d0
           else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d0)) + 1)⌝ *
    Assn.list p0Next (posRotNextList P_0) *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.list pFinPrev (posRotPrevList P_fin)

theorem cylComputeFlag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylComputeFlag) :
    Meets w p f ((cylComputeFlagSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨P_0, ds, P_fin, d0, isEven⟩ with
    hP0 hPfin hm_le hd0 hds hpN hparE hpFP h4m hw2
  have hln0 : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hlpe : ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)).length = 2 * P_0.m := by simp
  have hlpr : (posRotPrevList P_fin).length = 2 * P_fin.m := by simp [posRotPrevList]
  sep_step -- if isEven == 1
  · have htr : isEven = true := by cases isEven; simp at hcond; rfl
    subst htr
    have hpe_get : ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds))[d0]'(by wr_omega) =
        PosRot.parEnter P_0.m ds d0 := by simp
    have hpe_lt : PosRot.parEnter P_0.m ds d0 < 2 * (P_0.m + ds.length) :=
      parEnter_lt_two_mPar_ce hds hd0
    sep_step; rw [hpe_get] at hpe; subst hpe
    sep_step -- return pe + pe
    simp only [↓reduceIte]; wr_omega
  · have hfl : isEven = false := by cases isEven; rfl; simp at hcond
    subst hfl
    have hdn_get : (posRotNextList P_0)[d0]'(by wr_omega) = P_0.nextDart d0 := by simp [posRotNextList]
    have hdn_lt : P_0.nextDart d0 < 2 * P_0.m := P_0.nextDart_lt hP0 hd0
    have hpe_get : ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds))[P_0.nextDart d0]'(by wr_omega) =
        PosRot.parEnter P_0.m ds (P_0.nextDart d0) := by simp
    have hpe_lt : PosRot.parEnter P_0.m ds (P_0.nextDart d0) < 2 * (P_0.m + ds.length) :=
      parEnter_lt_two_mPar_ce hds hdn_lt
    have hpr_get : (posRotPrevList P_fin)[PosRot.parEnter P_0.m ds (P_0.nextDart d0)]'(by wr_omega) =
        P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d0)) := by simp [posRotPrevList]
    have hpr_lt : P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d0)) < 2 * P_fin.m :=
      P_fin.prevDart_lt hPfin (by wr_omega)
    sep_step; rw [hdn_get] at hdn; subst hdn
    sep_step; rw [hpe_get] at hpe; subst hpe
    sep_step; rw [hpr_get] at hpr; subst hpr
    sep_step -- return pr + pr + 1

/-- Emit `R_T.map.encode ++ [f_out]` at `outPtr` and store `f_in` at `finSlot`. -/
wram_def cylEmitMapAndFlags (emitMapP flagP : ℕ)
    (p0Next, parEnt, pFinNext, pFinPrev, pFinOrig, origV, mFin, dOut, evOut, dIn, evIn, outPtr, finSlot) {
  pOut := emitMapP(pFinNext, pFinPrev, pFinOrig, origV, mFin, outPtr)
  fOut := flagP(p0Next, parEnt, pFinPrev, dOut, evOut)
  mem[pOut] := fOut
  fIn := flagP(p0Next, parEnt, pFinPrev, dIn, evIn)
  mem[finSlot] := fIn
  return pOut + 1
}

def cylEmitMapAndFlagsSpec (w : ℕ) :
    Spec (PosRot × List ℕ × PosRot × List ℕ × ℕ × Bool × ℕ × Bool) where
  pre := fun (P_0, ds, P_fin, origV, dOut, evOut, dIn, evIn) args =>
    ⨆ (p0Next : ℕ) (parEnt : ℕ) (pFinNext : ℕ) (pFinPrev : ℕ) (pFinOrig : ℕ)
      (ovPtr : ℕ) (outPtr : ℕ) (finSlot : ℕ),
    ⌜args = [p0Next, parEnt, pFinNext, pFinPrev, pFinOrig, ovPtr, P_fin.m,
             dOut, evOut.toNat, dIn, evIn.toNat, outPtr, finSlot] ∧
      P_0.IsValid ∧ P_fin.IsValid ∧ P_0.m + ds.length ≤ P_fin.m ∧
      P_fin.n = origV.length ∧ dOut < 2 * P_0.m ∧ dIn < 2 * P_0.m ∧
      (∀ d ∈ ds, d < 2 * P_0.m) ∧ (∀ v ∈ origV, v + 1 < 2 ^ w) ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ parEnt + 2 * P_0.m < 2 ^ w ∧
      pFinNext + 2 * P_fin.m < 2 ^ w ∧ pFinPrev + 2 * P_fin.m < 2 ^ w ∧
      pFinOrig + 2 * P_fin.m < 2 ^ w ∧ ovPtr + origV.length < 2 ^ w ∧
      outPtr + 2 + 16 * P_fin.m < 2 ^ w ∧ finSlot < 2 ^ w ∧ 4 * P_fin.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.list pFinNext (posRotNextList P_fin) * Assn.list pFinPrev (posRotPrevList P_fin) *
    Assn.list pFinOrig (posRotOrigList P_fin) * Assn.list ovPtr origV *
    Assn.free outPtr (2 + 16 * P_fin.m) * (finSlot ↦ 0)
  post := fun (P_0, ds, P_fin, origV, dOut, evOut, dIn, evIn) args v =>
    ⨆ (p0Next : ℕ) (parEnt : ℕ) (pFinNext : ℕ) (pFinPrev : ℕ) (pFinOrig : ℕ)
      (ovPtr : ℕ) (outPtr : ℕ) (finSlot : ℕ),
    let nm := P_fin.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)
    let outerFl := if evOut then 2 * PosRot.parEnter P_0.m ds dOut
                   else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart dOut)) + 1
    let innerFl := if evIn then 2 * PosRot.parEnter P_0.m ds dIn
                   else 2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart dIn)) + 1
    ⌜args = [p0Next, parEnt, pFinNext, pFinPrev, pFinOrig, ovPtr, P_fin.m,
             dOut, evOut.toNat, dIn, evIn.toNat, outPtr, finSlot] ∧
      v = outPtr + nm.encode.length + 1⌝ *
    Assn.list p0Next (posRotNextList P_0) *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds)) *
    Assn.list pFinNext (posRotNextList P_fin) * Assn.list pFinPrev (posRotPrevList P_fin) *
    Assn.list pFinOrig (posRotOrigList P_fin) * Assn.list ovPtr origV *
    Assn.list outPtr nm.encode *
    (outPtr + nm.encode.length ↦ outerFl) * (finSlot ↦ innerFl)

theorem cylEmitMapAndFlags_meets {w : ℕ} {p : Program} {f emitMapP flagP : ℕ}
    (hproc : p.procs[f]? = some (cylEmitMapAndFlags emitMapP flagP))
    (hemitM : Meets w p emitMapP ((emitPosRotNodeMapSpec w).withCost fun x _ => 850 * x.1.m + 200))
    (hflag : Meets w p flagP ((cylComputeFlagSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((cylEmitMapAndFlagsSpec w).withCost fun x _ => 850 * x.2.2.1.m + 420) := by
  sep_enter ⟨P_0, ds, P_fin, origV, dOut, evOut, dIn, evIn⟩ with
    hP0 hPfin hpar_le hPn_ov hdOut hdIn hds hovW hp0N hparE hpFN hpFP hpFG hovP hout hfinS h4mF hw4
  have hnm_len : (P_fin.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)).encode.length =
      1 + 16 * P_fin.m := posRot_toNodeMap_encode_length ..
  have hout_split : Assn.free outPtr (2 + 16 * P_fin.m) =
      Assn.free outPtr (1 + 16 * P_fin.m) * (outPtr + (1 + 16 * P_fin.m) ↦ 0) := by
    rw [show 2 + 16 * P_fin.m = (1 + 16 * P_fin.m) + 1 by wr_omega, free_split_ce, free_split_1ce]
  sep_apply hout_split
  sep_step from (P_fin, origV) -- pOut := emitMapP(...)
  subst pOut
  sep_step from (P_0, ds, P_fin, dOut, evOut) -- fOut := flagP(...)
  sep_step -- mem[pOut] := fOut
  sep_step from (P_0, ds, P_fin, dIn, evIn) -- fIn := flagP(...)
  sep_step -- mem[finSlot] := fIn
  sep_apply (show (outPtr + (1 + 16 * P_fin.m) ↦ fOut) =
      (outPtr + (P_fin.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)).encode.length ↦ fOut) by
    rw [hnm_len])
  sep_step -- return pOut + 1

/-- Run `buildExpandedRot` and `buildNextPrevOrig` from prebuilt expansion adjacency tables. -/
wram_def cylExpandRotCore (expRotP bldP : ℕ)
    (p0Off, p0Rot, nExt, m0, dsLen, lsLen, bO, lO, aO, pFinOff) {
  mPar := m0 + dsLen
  mFin := mPar + lsLen
  m02 := m0 + m0
  pFinRot := pFinOff + nExt + 1
  pFinNext := pFinRot + mFin + mFin
  pFinPrev := pFinNext + mFin + mFin
  pFinOrig := pFinPrev + mFin + mFin
  x := expRotP(p0Off, p0Rot, nExt, bO, bO + m02 + 1, lO, lO + m02 + 1, aO, aO + m02 + 1, mPar, pFinOff, pFinRot)
  x := bldP(pFinOff, pFinRot, nExt, pFinNext, pFinPrev, pFinOrig)
  return 0
}

def cylExpandRotCoreSpec (w : ℕ) : Spec (PosRot × List ℕ × List ℕ × PosRot) where
  pre := fun (P_0, ds, ls, P_fin) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (bO : ℕ) (lO : ℕ) (aO : ℕ) (pFO : ℕ),
    let mFin := P_0.m + ds.length + ls.length
    let pFR := pFO + (P_0.n + 1)
    let pFN := pFR + 2 * mFin
    let pFP := pFN + 2 * mFin
    let pFG := pFP + 2 * mFin
    ⌜args = [p0Off, p0Rot, P_0.n, P_0.m, ds.length, ls.length, bO, lO, aO, pFO] ∧
      P_0.IsValid ∧ P_fin.IsValid ∧ P_fin.n = P_0.n ∧ P_fin.m = mFin ∧
      (∀ d ∈ ds, d < 2 * P_0.m) ∧ (∀ d ∈ ls, d < 2 * P_0.m) ∧
      (∀ u < P_0.n, P_fin.rot.getD u [] = (P_0.rot.getD u []).flatMap (dartExpList P_0.m ds ls)) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      bO + 2 * P_0.m + 1 + ds.length < 2 ^ w ∧ lO + 2 * P_0.m + 1 + ls.length < 2 ^ w ∧
      aO + 2 * P_0.m + 1 + ds.length < 2 ^ w ∧
      pFG + 2 * mFin < 2 ^ w ∧ 4 * mFin + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.adj bO (bO + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)) *
    Assn.adj lO (lO + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)) *
    Assn.adj aO (aO + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)) *
    Assn.free pFO (P_0.n + 1) * Assn.free pFR (2 * mFin) *
    Assn.free pFN (2 * mFin) * Assn.free pFP (2 * mFin) * Assn.free pFG (2 * mFin)
  post := fun (P_0, ds, ls, P_fin) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (bO : ℕ) (lO : ℕ) (aO : ℕ) (pFO : ℕ),
    let mFin := P_0.m + ds.length + ls.length
    let pFR := pFO + (P_0.n + 1)
    let pFN := pFR + 2 * mFin
    let pFP := pFN + 2 * mFin
    let pFG := pFP + 2 * mFin
    ⌜args = [p0Off, p0Rot, P_0.n, P_0.m, ds.length, ls.length, bO, lO, aO, pFO] ∧ v = 0⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.adj bO (bO + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)) *
    Assn.adj lO (lO + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)) *
    Assn.adj aO (aO + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)) *
    Assn.list pFO (posRotOffsets P_fin) * Assn.list pFR P_fin.rot.flatten *
    Assn.list pFN (posRotNextList P_fin) * Assn.list pFP (posRotPrevList P_fin) *
    Assn.list pFG (posRotOrigList P_fin)

theorem cylExpandRotCore_meets {w : ℕ} {p : Program} {f expRotP bldP : ℕ}
    (hproc : p.procs[f]? = some (cylExpandRotCore expRotP bldP))
    (hexpR : Meets w p expRotP ((buildExpandedRotSpec w).withCost fun x _ =>
      90 * x.1.n + 460 * x.1.m + 140 * x.2.2.2.m + 60))
    (hbld : Meets w p bldP ((buildNextPrevOrigSpec w).withCost fun P _ => 100 * P.n + 185 * P.m + 55)) :
    Meets w p f ((cylExpandRotCoreSpec w).withCost fun x _ =>
      250 * x.1.n + 850 * x.1.m + 400 * x.2.1.length + 400 * x.2.2.1.length + 250) := by
  sep_enter ⟨P_0, ds, ls, P_fin⟩ with
    hP0 hPfin hPn_fin hPm_fin hds hls hrot_fin hp0Off hp0Rot hbO hlO haO hpFG h4mF hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExpandRotCoreSpec w).post (P_0, ds, ls, P_fin)
        [p0Off, p0Rot, P_0.n, P_0.m, ds.length, ls.length, bO, lO, aO, pFO] o.value) = postFn
  wr_set mPar := P_0.m + ds.length
  wr_set mFin := mPar + ls.length
  sep_step; subst hmPar_1
  sep_step; subst hmFin_1
  sep_step; have hm02_eq : m02 = 2 * P_0.m := by wr_omega
  sep_step; have hpFR_eq : pFinRot = pFO + (P_0.n + 1) := by wr_omega
  sep_step; have hpFN_eq : pFinNext = pFO + (P_0.n + 1) + 2 * mFin := by wr_omega
  sep_step; have hpFP_eq : pFinPrev = pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin := by wr_omega
  sep_step; have hpFG_eq : pFinOrig = pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin := by wr_omega
  rw [hpFR_eq, hpFN_eq, hpFP_eq, hpFG_eq]
  sep_apply (show Assn.free pFO (P_0.n + 1) = Assn.free pFO (P_fin.n + 1) by rw [hPn_fin])
  sep_apply (show Assn.free (pFO + (P_0.n + 1)) (2 * mFin) = Assn.free (pFO + (P_0.n + 1)) (2 * P_fin.m) by rw [hPm_fin])
  sep_apply (show Assn.free (pFO + (P_0.n + 1) + 2 * mFin) (2 * mFin) =
      Assn.free (pFO + (P_0.n + 1) + 2 * mFin) (2 * P_fin.m) by rw [hPm_fin])
  sep_apply (show Assn.free (pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin) (2 * mFin) =
      Assn.free (pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin) (2 * P_fin.m) by rw [hPm_fin])
  sep_apply (show Assn.free (pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin) (2 * mFin) =
      Assn.free (pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin) (2 * P_fin.m) by rw [hPm_fin])
  sep_step from (P_0, ds, ls, P_fin) -- expRotP
  sep_step from P_fin -- bldP
  subst hPost
  sep_step -- return 0

/-- Expand `P_0` by `(ds, ls)` into `P_fin` inside `scr`, returning `pFinOff`. -/
wram_def cylExpandRot (expAdjP coreP : ℕ)
    (p0Off, p0Rot, nExt, m0, dsPtr, dsLen, lsPtr, lsLen, scr) {
  m02 := m0 + m0
  bO := scr + 4 * dsLen + 2 * lsLen
  lO := bO + m02 + 1 + dsLen
  aO := lO + m02 + 1 + lsLen
  pFinOff := expAdjP(m0, dsPtr, dsLen, lsPtr, lsLen, scr)
  x := coreP(p0Off, p0Rot, nExt, m0, dsLen, lsLen, bO, lO, aO, pFinOff)
  return pFinOff
}

def cylExpandRotSpec (w : ℕ) : Spec (PosRot × List ℕ × List ℕ × PosRot) where
  pre := fun (P_0, ds, ls, P_fin) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (dsPtr : ℕ) (lsPtr : ℕ) (scr : ℕ),
    let mPar := P_0.m + ds.length
    let mFin := mPar + ls.length
    ⌜args = [p0Off, p0Rot, P_0.n, P_0.m, dsPtr, ds.length, lsPtr, ls.length, scr] ∧
      P_0.IsValid ∧ P_fin.IsValid ∧ P_fin.n = P_0.n ∧ P_fin.m = mFin ∧
      (∀ d ∈ ds, d < 2 * P_0.m) ∧ (∀ d ∈ ls, d < 2 * P_0.m) ∧
      (∀ u < P_0.n, P_fin.rot.getD u [] = (P_0.rot.getD u []).flatMap (dartExpList P_0.m ds ls)) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      dsPtr + ds.length < 2 ^ w ∧ lsPtr + ls.length < 2 ^ w ∧
      scr + diskExpandSpace P_0.n P_0.m ds.length ls.length < 2 ^ w ∧
      4 * mFin + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.free scr (diskExpandSpace P_0.n P_0.m ds.length ls.length)
  post := fun (P_0, ds, ls, P_fin) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (dsPtr : ℕ) (lsPtr : ℕ) (scr : ℕ),
    let mFin := P_0.m + ds.length + ls.length
    let pFO := scr + diskExpAdjSpace P_0.m ds.length ls.length
    let pFR := pFO + (P_0.n + 1)
    let pFN := pFR + 2 * mFin
    let pFP := pFN + 2 * mFin
    let pFG := pFP + 2 * mFin
    ⌜args = [p0Off, p0Rot, P_0.n, P_0.m, dsPtr, ds.length, lsPtr, ls.length, scr] ∧ v = pFO⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.block scr (diskExpAdjSpace P_0.m ds.length ls.length) *
    Assn.list pFO (posRotOffsets P_fin) * Assn.list pFR P_fin.rot.flatten *
    Assn.list pFN (posRotNextList P_fin) * Assn.list pFP (posRotPrevList P_fin) *
    Assn.list pFG (posRotOrigList P_fin)

private lemma cylExpandRot_collapse_adj {P_0 : PosRot} {ds ls : List ℕ} {scr bOV lOV aOV : ℕ}
    (hds : ∀ d ∈ ds, d < 2 * P_0.m) (hls : ∀ d ∈ ls, d < 2 * P_0.m)
    (hbOV : bOV = scr + 4 * ds.length + 2 * ls.length)
    (hlOV : lOV = bOV + (2 * P_0.m + 1 + ds.length))
    (haOV : aOV = lOV + (2 * P_0.m + 1 + ls.length)) :
    Assn.block scr (4 * ds.length + 2 * ls.length) *
    Assn.adj bOV (bOV + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)) *
    Assn.adj lOV (lOV + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)) *
    Assn.adj aOV (aOV + 2 * P_0.m + 1) (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)) ≤
    Assn.block scr (diskExpAdjSpace P_0.m ds.length ls.length) := by
  have hbef_len : (parBeforePairs P_0.m ds ds.length).length = ds.length := by simp [parBeforePairs]
  have haft_len : (parAfterPairs P_0.m ds ds.length).length = ds.length := by simp [parAfterPairs]
  have hlp_len : (loopAfterPairs ls ls.length).length = ls.length := by simp [loopAfterPairs]
  have hbef_keys : ∀ x ∈ parBeforePairs P_0.m ds ds.length, x.1 < 2 * P_0.m := by
    intro x hx; simp only [parBeforePairs, List.take_length, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hmem : p.1 ∈ ds := by
      have := List.mem_zipIdx_iff_getElem?.mp hp; obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp this
      exact hget ▸ List.getElem_mem hlt
    exact twin_lt (hds p.1 hmem)
  have haft_keys : ∀ x ∈ parAfterPairs P_0.m ds ds.length, x.1 < 2 * P_0.m := by
    intro x hx; simp only [parAfterPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx; dsimp only
    have hi : ds.length - 1 - t < ds.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi]; exact hds _ (List.getElem_mem hi)
  have hlp_keys : ∀ x ∈ loopAfterPairs ls ls.length, x.1 < 2 * P_0.m := by
    intro x hx; simp only [loopAfterPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx; dsimp only
    have hi : ls.length - 1 - t < ls.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hi]; exact hls _ (List.getElem_mem hi)
  have hadj_blk : ∀ (o n tot : ℕ) (G : ℕ → List ℕ), start G n = tot →
      Assn.adj o (o + n + 1) n G ≤ Assn.block o (n + 1 + tot) := fun o n tot G hst => by
    rw [← adj_eq]
    calc Assn.list o (offsets n G) * Assn.list (o + n + 1) (targets n G)
        ≤ Assn.block o (n + 1) * Assn.block (o + n + 1) tot :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets n G))
            (Assn.list_le_block (by rw [length_targets, hst]))
      _ = Assn.block o (n + 1 + tot) := block_merge_ce (by wr_omega)
  have hb1 := hadj_blk bOV (2 * P_0.m) ds.length (adjOf (parBeforePairs P_0.m ds ds.length))
    (by rw [start_adjOf_eq hbef_keys, hbef_len])
  have hb2 := hadj_blk lOV (2 * P_0.m) ls.length (adjOf (loopAfterPairs ls ls.length))
    (by rw [start_adjOf_eq hlp_keys, hlp_len])
  have hb3 := hadj_blk aOV (2 * P_0.m) ds.length (adjOf (parAfterPairs P_0.m ds ds.length))
    (by rw [start_adjOf_eq haft_keys, haft_len])
  calc _ ≤ Assn.block scr (4 * ds.length + 2 * ls.length) *
      Assn.block bOV (2 * P_0.m + 1 + ds.length) *
      Assn.block lOV (2 * P_0.m + 1 + ls.length) *
      Assn.block aOV (2 * P_0.m + 1 + ds.length) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hb1) hb2) hb3
    _ = Assn.block scr (diskExpAdjSpace P_0.m ds.length ls.length) := by
        rw [block_merge_ce (by wr_omega), block_merge_ce (by wr_omega), block_merge_ce (by wr_omega)]
        congr 1; unfold diskExpAdjSpace; wr_omega

theorem cylExpandRot_meets {w : ℕ} {p : Program} {f expAdjP coreP : ℕ}
    (hproc : p.procs[f]? = some (cylExpandRot expAdjP coreP))
    (hexpA : Meets w p expAdjP ((diskBuildExpAdjSpec w).withCost fun x _ =>
      2000 * x.1 + 1000 * x.2.1.length + 600 * x.2.2.length + 1500))
    (hcore : Meets w p coreP ((cylExpandRotCoreSpec w).withCost fun x _ =>
      250 * x.1.n + 850 * x.1.m + 400 * x.2.1.length + 400 * x.2.2.1.length + 250)) :
    Meets w p f ((cylExpandRotSpec w).withCost fun x _ =>
      250 * x.1.n + 2900 * x.1.m + 1500 * x.2.1.length + 1100 * x.2.2.1.length + 1900) := by
  sep_enter ⟨P_0, ds, ls, P_fin⟩ with
    hP0 hPfin hPn_fin hPm_fin hds hls hrot_fin hp0Off hp0Rot hdsP hlsP hscr h4mF hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExpandRotSpec w).post (P_0, ds, ls, P_fin)
        [p0Off, p0Rot, P_0.n, P_0.m, dsPtr, ds.length, lsPtr, ls.length, scr] o.value) = postFn
  wr_set mPar := P_0.m + ds.length
  wr_set mFin := mPar + ls.length
  have hscr' : scr + (P_0.n + 14 * P_0.m + 14 * ds.length + 11 * ls.length + 4) < 2 ^ w := hscr
  wr_set bOV := scr + 4 * ds.length + 2 * ls.length
  wr_set lOV := bOV + (2 * P_0.m + 1 + ds.length)
  wr_set aOV := lOV + (2 * P_0.m + 1 + ls.length)
  wr_set pFOV := scr + diskExpAdjSpace P_0.m ds.length ls.length
  have hscr_split : Assn.free scr (diskExpandSpace P_0.n P_0.m ds.length ls.length) =
      Assn.free scr (diskExpAdjSpace P_0.m ds.length ls.length) *
      Assn.free pFOV (P_0.n + 1) *
      Assn.free (pFOV + (P_0.n + 1)) (2 * mFin) *
      Assn.free (pFOV + (P_0.n + 1) + 2 * mFin) (2 * mFin) *
      Assn.free (pFOV + (P_0.n + 1) + 2 * mFin + 2 * mFin) (2 * mFin) *
      Assn.free (pFOV + (P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin) (2 * mFin) := by
    have hsp : diskExpandSpace P_0.n P_0.m ds.length ls.length =
        diskExpAdjSpace P_0.m ds.length ls.length +
        ((P_0.n + 1) + (2 * mFin + (2 * mFin + (2 * mFin + 2 * mFin)))) := by
      unfold diskExpandSpace diskExpAdjSpace; dsimp only [mFin, mPar]; wr_omega
    rw [hsp]; repeat rw [free_split_ce]
    simp only [pFOV]; ac_rfl
  have hscr_adj : scr + diskExpAdjSpace P_0.m ds.length ls.length < 2 ^ w := by
    unfold diskExpAdjSpace; wr_omega
  have hscr_b : bOV + 2 * P_0.m + 1 + ds.length < 2 ^ w := by dsimp only [bOV]; wr_omega
  have hscr_l : lOV + 2 * P_0.m + 1 + ls.length < 2 ^ w := by dsimp only [lOV, bOV]; wr_omega
  have hscr_a : aOV + 2 * P_0.m + 1 + ds.length < 2 ^ w := by dsimp only [aOV, lOV, bOV]; wr_omega
  have hscr_end : pFOV + (P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin + 2 * mFin < 2 ^ w := by
    dsimp only [pFOV, mFin, mPar]; unfold diskExpAdjSpace; wr_omega
  sep_apply hscr_split
  sep_step; have hm02_eq : m02 = 2 * P_0.m := by wr_omega
  sep_step; have hbO_eq : bO = bOV := by wr_omega
  sep_step; have hlO_eq : lO = lOV := by wr_omega
  sep_step; have haO_eq : aO = aOV := by wr_omega
  sep_step from (P_0.m, ds, ls) -- pFinOff := expAdjP(...)
  subst pFinOff
  rw [hbO_eq, hlO_eq, haO_eq]
  sep_step from (P_0, ds, ls, P_fin) -- x := coreP(...)
  sep_apply (cylExpandRot_collapse_adj hds hls rfl rfl rfl)
  subst hPost
  sep_step -- return pFinOff

/-- Expand `P_0` by `(ds, ls)` into `P_fin`, emit `R_T.map.encode` and `R_T.outer` at `outPtr`,
write the inner vortex face flag `f_in` into `mem[finSlot]`, collapse all expansion scratch into
`Assn.block`, and return `outPtr + R_T.map.encode.length + 1`. -/
wram_def cylExpandAndMap (expWrapP emitFlagsP : ℕ)
    (p0Off, p0Rot, p0Next, nExt, m0, dOut, evOut, dIn, evIn, origV, dsPtr, dsLen, lsPtr, lsLen,
     parEnt, scr, outPtr, finSlot) {
  mFin := m0 + dsLen + lsLen
  pFinOff := expWrapP(p0Off, p0Rot, nExt, m0, dsPtr, dsLen, lsPtr, lsLen, scr)
  pFinNext := pFinOff + nExt + 1 + mFin + mFin
  pFinPrev := pFinNext + mFin + mFin
  pFinOrig := pFinPrev + mFin + mFin
  r := emitFlagsP(p0Next, parEnt, pFinNext, pFinPrev, pFinOrig, origV, mFin, dOut, evOut, dIn, evIn, outPtr, finSlot)
  return r
}

/-- Parameter bundle for `cylExpandAndMapSpec`. -/
structure CylExpandData where
  P_0 : PosRot
  ds : List ℕ
  ls : List ℕ
  P_fin : PosRot
  origV : List ℕ
  dOut : ℕ
  evOut : Bool
  dIn : ℕ
  evIn : Bool

/-- Bundled read-only arrays for `cylExpandAndMap` (keeps frame matching tiny). -/
def cylExpRoA (p0Off p0Rot dsPtr lsPtr : ℕ) (P_0 : PosRot) (ds ls : List ℕ) : Assn :=
  Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list dsPtr ds * Assn.list lsPtr ls

/-- Bundled read-only flag/label arrays for `cylExpandAndMap`. -/
def cylExpRoB (p0Next ovPtr parEnt : ℕ) (P_0 : PosRot) (origV ds : List ℕ) : Assn :=
  Assn.list p0Next (posRotNextList P_0) * Assn.list ovPtr origV *
    Assn.list parEnt ((List.range (2 * P_0.m)).map (PosRot.parEnter P_0.m ds))

def cylExpandAndMapSpec (w : ℕ) : Spec CylExpandData where
  pre := fun x args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (ovPtr : ℕ) (dsPtr : ℕ) (lsPtr : ℕ)
      (parEnt : ℕ) (scr : ℕ) (outPtr : ℕ) (finSlot : ℕ),
    let mPar := x.P_0.m + x.ds.length
    let mFin := mPar + x.ls.length
    ⌜args = [p0Off, p0Rot, p0Next, x.P_0.n, x.P_0.m, x.dOut, x.evOut.toNat, x.dIn, x.evIn.toNat, ovPtr,
             dsPtr, x.ds.length, lsPtr, x.ls.length, parEnt, scr, outPtr, finSlot] ∧
      x.P_0.IsValid ∧ x.P_fin.IsValid ∧ x.P_fin.n = x.P_0.n ∧ x.P_fin.m = mFin ∧
      x.P_0.n = x.origV.length ∧ x.dOut < 2 * x.P_0.m ∧ x.dIn < 2 * x.P_0.m ∧
      (∀ d ∈ x.ds, d < 2 * x.P_0.m) ∧ (∀ d ∈ x.ls, d < 2 * x.P_0.m) ∧
      (∀ u < x.P_0.n, x.P_fin.rot.getD u [] = (x.P_0.rot.getD u []).flatMap (dartExpList x.P_0.m x.ds x.ls)) ∧
      (∀ v ∈ x.origV, v + 1 < 2 ^ w) ∧
      p0Off + x.P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * x.P_0.m < 2 ^ w ∧ p0Next + 2 * x.P_0.m < 2 ^ w ∧
      ovPtr + x.origV.length < 2 ^ w ∧ dsPtr + x.ds.length < 2 ^ w ∧ lsPtr + x.ls.length < 2 ^ w ∧
      parEnt + 2 * x.P_0.m < 2 ^ w ∧
      scr + diskExpandSpace x.P_0.n x.P_0.m x.ds.length x.ls.length < 2 ^ w ∧
      outPtr + 2 + 16 * mFin < 2 ^ w ∧ finSlot < 2 ^ w ∧ 4 * mFin + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 x.ds x.ls *
    cylExpRoB p0Next ovPtr parEnt x.P_0 x.origV x.ds *
    Assn.free scr (diskExpandSpace x.P_0.n x.P_0.m x.ds.length x.ls.length) *
    Assn.free outPtr (2 + 16 * mFin) * (finSlot ↦ 0)
  post := fun x args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (ovPtr : ℕ) (dsPtr : ℕ) (lsPtr : ℕ)
      (parEnt : ℕ) (scr : ℕ) (outPtr : ℕ) (finSlot : ℕ),
    let nm := x.P_fin.toNodeMap (fun u => if u < x.origV.length then some (x.origV.getD u 0) else none)
    let outerFl := if x.evOut then 2 * PosRot.parEnter x.P_0.m x.ds x.dOut
                   else 2 * x.P_fin.prevDart (PosRot.parEnter x.P_0.m x.ds (x.P_0.nextDart x.dOut)) + 1
    let innerFl := if x.evIn then 2 * PosRot.parEnter x.P_0.m x.ds x.dIn
                   else 2 * x.P_fin.prevDart (PosRot.parEnter x.P_0.m x.ds (x.P_0.nextDart x.dIn)) + 1
    ⌜args = [p0Off, p0Rot, p0Next, x.P_0.n, x.P_0.m, x.dOut, x.evOut.toNat, x.dIn, x.evIn.toNat, ovPtr,
             dsPtr, x.ds.length, lsPtr, x.ls.length, parEnt, scr, outPtr, finSlot] ∧
      v = outPtr + nm.encode.length + 1⌝ *
    cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 x.ds x.ls *
    cylExpRoB p0Next ovPtr parEnt x.P_0 x.origV x.ds *
    Assn.block scr (diskExpandSpace x.P_0.n x.P_0.m x.ds.length x.ls.length) *
    Assn.list outPtr nm.encode *
    (outPtr + nm.encode.length ↦ outerFl) * (finSlot ↦ innerFl)

private lemma cylExpandAndMap_collapse {P_0 P_fin : PosRot} {ds ls : List ℕ} {scr : ℕ}
    (hPfin : P_fin.IsValid) (hPn_fin : P_fin.n = P_0.n)
    (hPm_fin : P_fin.m = P_0.m + ds.length + ls.length) :
    let mFin := P_0.m + ds.length + ls.length
    let pFO := scr + diskExpAdjSpace P_0.m ds.length ls.length
    let pFR := pFO + (P_0.n + 1)
    let pFN := pFR + 2 * mFin
    let pFP := pFN + 2 * mFin
    let pFG := pFP + 2 * mFin
    Assn.block scr (diskExpAdjSpace P_0.m ds.length ls.length) *
    Assn.list pFO (posRotOffsets P_fin) * Assn.list pFR P_fin.rot.flatten *
    Assn.list pFN (posRotNextList P_fin) * Assn.list pFP (posRotPrevList P_fin) *
    Assn.list pFG (posRotOrigList P_fin) ≤
    Assn.block scr (diskExpandSpace P_0.n P_0.m ds.length ls.length) := by
  dsimp only
  wr_set pFO := scr + diskExpAdjSpace P_0.m ds.length ls.length
  wr_set mFin := P_0.m + ds.length + ls.length
  have hb4 := Assn.list_le_block (a := pFO) (l := posRotOffsets P_fin) (n := P_0.n + 1)
    (by rw [posRotOffsets, length_offsets, hPn_fin])
  have hb5 := Assn.list_le_block (a := pFO + (P_0.n + 1)) (l := P_fin.rot.flatten) (n := 2 * mFin)
    (by rw [hPfin.rot_perm.length_eq, List.length_range, hPm_fin])
  have hb6 := Assn.list_le_block (a := pFO + (P_0.n + 1) + 2 * mFin) (l := posRotNextList P_fin) (n := 2 * mFin)
    (by simp [posRotNextList, hPm_fin, mFin])
  have hb7 := Assn.list_le_block (a := pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin) (l := posRotPrevList P_fin) (n := 2 * mFin)
    (by simp [posRotPrevList, hPm_fin, mFin])
  have hb8 := Assn.list_le_block (a := pFO + (P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin) (l := posRotOrigList P_fin) (n := 2 * mFin)
    (by simp [posRotOrigList, hPm_fin, mFin])
  calc _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hb4) hb5) hb6) hb7) hb8
    _ = _ := by
      rw [block_merge_ce (by wr_omega), block_merge_ce (by wr_omega), block_merge_ce (by wr_omega),
        block_merge_ce (by wr_omega), block_merge_ce (by wr_omega)]
      congr 1; unfold diskExpandSpace diskExpAdjSpace; dsimp only [mFin]; wr_omega

theorem cylExpandAndMap_meets {w : ℕ} {p : Program} {f expWrapP emitFlagsP : ℕ}
    (hproc : p.procs[f]? = some (cylExpandAndMap expWrapP emitFlagsP))
    (hexpW : Meets w p expWrapP ((cylExpandRotSpec w).withCost fun x _ =>
      250 * x.1.n + 2900 * x.1.m + 1500 * x.2.1.length + 1100 * x.2.2.1.length + 1900))
    (hemitF : Meets w p emitFlagsP ((cylEmitMapAndFlagsSpec w).withCost fun x _ =>
      850 * x.2.2.1.m + 420)) :
    Meets w p f ((cylExpandAndMapSpec w).withCost fun x _ =>
      250 * x.P_0.n + 3800 * x.P_0.m + 2400 * x.ds.length + 2000 * x.ls.length + 2500) := by
  sep_enter x with
    hP0 hPfin hPn_fin hPm_fin hPn_ov hdOut hdIn hds hls hrot_fin hovW
    hp0Off hp0Rot hp0Next hovP hdsP hlsP hparE hscr hout hfinS h4mF hw4
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylExpandAndMapSpec w).post x
        [p0Off, p0Rot, p0Next, x.P_0.n, x.P_0.m, x.dOut, x.evOut.toNat, x.dIn, x.evIn.toNat, ovPtr,
         dsPtr, x.ds.length, lsPtr, x.ls.length, parEnt, scr, outPtr, finSlot] o.value) = postFn
  wr_set mFin := x.P_0.m + x.ds.length + x.ls.length
  have hscr' : scr + (x.P_0.n + 14 * x.P_0.m + 14 * x.ds.length + 11 * x.ls.length + 4) < 2 ^ w := hscr
  have hscr_end : scr + diskExpAdjSpace x.P_0.m x.ds.length x.ls.length + (x.P_0.n + 1) +
      2 * mFin + 2 * mFin + 2 * mFin + 2 * mFin < 2 ^ w := by
    unfold diskExpAdjSpace; dsimp only [mFin]; wr_omega
  sep_step; subst hmFin_1 -- mFin
  sep_apply (show cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 x.ds x.ls =
      Assn.list p0Off (posRotOffsets x.P_0) * Assn.list p0Rot x.P_0.rot.flatten *
      Assn.list dsPtr x.ds * Assn.list lsPtr x.ls from rfl)
  sep_step from (x.P_0, x.ds, x.ls, x.P_fin) -- pFinOff := expWrapP(...)
  subst pFinOff
  sep_apply (show Assn.list p0Off (posRotOffsets x.P_0) * Assn.list p0Rot x.P_0.rot.flatten *
      Assn.list dsPtr x.ds * Assn.list lsPtr x.ls =
      cylExpRoA p0Off p0Rot dsPtr lsPtr x.P_0 x.ds x.ls from rfl)
  sep_step; sep_step; sep_step -- pFinNext, pFinPrev, pFinOrig
  have hfn : pFinNext = scr + diskExpAdjSpace x.P_0.m x.ds.length x.ls.length + (x.P_0.n + 1) + 2 * mFin := by wr_omega
  have hfp : pFinPrev = scr + diskExpAdjSpace x.P_0.m x.ds.length x.ls.length + (x.P_0.n + 1) + 2 * mFin + 2 * mFin := by wr_omega
  have hfg : pFinOrig = scr + diskExpAdjSpace x.P_0.m x.ds.length x.ls.length + (x.P_0.n + 1) + 2 * mFin + 2 * mFin + 2 * mFin := by wr_omega
  rw [hfn, hfp, hfg]
  sep_apply (show cylExpRoB p0Next ovPtr parEnt x.P_0 x.origV x.ds =
      Assn.list p0Next (posRotNextList x.P_0) * Assn.list ovPtr x.origV *
      Assn.list parEnt ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m x.ds)) from rfl)
  sep_apply (show Assn.free outPtr (2 + 16 * mFin) = Assn.free outPtr (2 + 16 * x.P_fin.m) by rw [hPm_fin])
  have hpar_le : x.P_0.m + x.ds.length ≤ x.P_fin.m := by wr_omega
  sep_step from (x.P_0, x.ds, x.P_fin, x.origV, x.dOut, x.evOut, x.dIn, x.evIn) -- r := emitFlagsP(...)
  sep_apply (show Assn.list p0Next (posRotNextList x.P_0) * Assn.list ovPtr x.origV *
      Assn.list parEnt ((List.range (2 * x.P_0.m)).map (PosRot.parEnter x.P_0.m x.ds)) =
      cylExpRoB p0Next ovPtr parEnt x.P_0 x.origV x.ds from rfl)
  sep_apply (cylExpandAndMap_collapse hPfin hPn_fin hPm_fin)
  subst hPost
  sep_step -- return r

/-! ## Section 5: `cylEmitDigonCells`, `cylEmitLoopCells`, and `cylEmitAllCells` -/

/-- Encoded flat list of 2-terminal single-edge digon cells from `recs` starting at cell index `q`.
-/
def cylDigonCellsEnc (vOld origE : List ℕ) (m0 : ℕ) : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: tl, q =>
    if r.getD 2 0 % 3 = 0 then cylDigonCellsEnc vOld origE m0 tl q
    else
      let u := vOld.getD (r.getD 0 0) 0
      let v := vOld.getD (r.getD 1 0) 0
      let e := origE.getD (r.getD 2 0 / 3) 0
      [2, u, v, 2, u, v, 1, e, 4 * (m0 + q)] ++ cylDigonCellsEnc vOld origE m0 tl (q + 1)

theorem cylDigonCellsEnc_eq_flatMap (vOld origE : List ℕ) (m0 : ℕ) (recs : List (List ℕ)) (curD q : ℕ) :
    ((cylScanCells2 vOld origE recs curD).zipIdx q |>.map fun p =>
        { p.1.1 with face := 4 * (m0 + p.2) }).flatMap Cell.encode =
    cylDigonCellsEnc vOld origE m0 recs q := by
  induction recs generalizing curD q with
  | nil => simp [cylScanCells2, cylDigonCellsEnc]
  | cons r tl ih =>
    simp only [cylScanCells2, cylDigonCellsEnc]
    split_ifs with h0
    · exact ih _ q
    · simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, Cell.encode, encList,
        List.length_cons, List.length_nil, List.cons_append, List.nil_append]
      rw [ih curD (q + 1)]

/-- Prefix version of `cylDigonCellsEnc` for Word-RAM loop verification. -/
def cylDigonEncPrefix (vOld origE : List ℕ) (m0 : ℕ) (recs : List (List ℕ)) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | i + 1 =>
    let (acc, q) := cylDigonEncPrefix vOld origE m0 recs i
    let r := recs.getD i []
    if r.getD 2 0 % 3 = 0 then (acc, q)
    else
      let u := vOld.getD (r.getD 0 0) 0
      let v := vOld.getD (r.getD 1 0) 0
      let e := origE.getD (r.getD 2 0 / 3) 0
      (acc ++ [2, u, v, 2, u, v, 1, e, 4 * (m0 + q)], q + 1)

theorem cylDigonEncPrefix_len (vOld origE : List ℕ) (m0 : ℕ) (recs : List (List ℕ)) (k : ℕ) :
    (cylDigonEncPrefix vOld origE m0 recs k).1.length = 9 * (cylDigonEncPrefix vOld origE m0 recs k).2 := by
  induction k with
  | zero => simp [cylDigonEncPrefix]
  | succ k ih =>
    simp only [cylDigonEncPrefix]
    split_ifs
    · exact ih
    · simp only [List.length_append, List.length_cons, List.length_nil]; wr_omega

theorem cylDigonEncPrefix_full_aux (vOld origE : List ℕ) (m0 : ℕ) (recs : List (List ℕ))
    (k : ℕ) (hk : k ≤ recs.length) :
    (cylDigonEncPrefix vOld origE m0 recs k).1 ++
      cylDigonCellsEnc vOld origE m0 (recs.drop k) (cylDigonEncPrefix vOld origE m0 recs k).2 =
    cylDigonCellsEnc vOld origE m0 recs 0 := by
  induction k with
  | zero => simp [cylDigonEncPrefix]
  | succ k ih =>
    have hk' : k < recs.length := by wr_omega
    have hdrop : recs.drop k = recs[k]'hk' :: recs.drop (k + 1) := List.drop_eq_getElem_cons hk'
    have hget : recs.getD k [] = recs[k]'hk' := List.getD_eq_getElem _ _ hk'
    have hih := ih (by wr_omega)
    rw [hdrop, cylDigonCellsEnc] at hih
    simp only [cylDigonEncPrefix, hget]
    split_ifs at hih ⊢
    · exact hih
    · simpa [List.append_assoc] using hih

theorem cylDigonEncPrefix_full (vOld origE : List ℕ) (m0 : ℕ) (recs : List (List ℕ)) :
    (cylDigonEncPrefix vOld origE m0 recs recs.length).1 = cylDigonCellsEnc vOld origE m0 recs 0 := by
  have h := cylDigonEncPrefix_full_aux vOld origE m0 recs recs.length (le_refl _)
  simpa [cylDigonCellsEnc] using h

theorem cylDigonEncPrefix_cnt_eq (vOld origE : List ℕ) (m0 : ℕ) (recs : List (List ℕ)) (k : ℕ) :
    (cylDigonEncPrefix vOld origE m0 recs k).2 = (cylScanDartsPrefix recs k).1.length := by
  induction k with
  | zero => simp [cylDigonEncPrefix, cylScanDartsPrefix]
  | succ k ih =>
    simp only [cylDigonEncPrefix, cylScanDartsPrefix]
    split_ifs <;> simp [ih]

/-- Emit all 2-terminal single-edge digon cells (9 words each) into `outPtr ..`, returning
`9 * nC2`. -/
wram_def cylEmitDigonCells (rp, n2, origV, origE, m0, outPtr) {
  pos := 0
  q := 0
  for i in 0 .. n2 {
    tag := mem[rp + i + i + i + 2]
    if tag % 3 == 0 {
      tag := 0
    } else {
      u := mem[origV + mem[rp + i + i + i]]
      v := mem[origV + mem[rp + i + i + i + 1]]
      e := mem[origE + tag / 3]
      p := outPtr + pos
      mem[p] := 2; mem[p + 1] := u; mem[p + 2] := v
      mem[p + 3] := 2; mem[p + 4] := u; mem[p + 5] := v
      mem[p + 6] := 1; mem[p + 7] := e
      mem[p + 8] := 4 * (m0 + q)
      pos := pos + 9
      q := q + 1
      u := 0; v := 0; e := 0; p := 0; tag := 0
    }
  }
  return pos
}

def cylEmitDigonCellsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × List ℕ × ℕ) where
  pre := fun (recs, origV, origE, m0) args =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (outPtr : ℕ),
    let out := cylDigonCellsEnc origV origE m0 recs 0
    ⌜args = [rp, recs.length, ovPtr, oePtr, m0, outPtr] ∧
      Uniform 3 recs ∧
      (∀ r ∈ recs, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length) ∧
      (∀ r ∈ recs, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < origE.length) ∧
      rp + 3 * recs.length + 3 < 2 ^ w ∧ ovPtr + origV.length < 2 ^ w ∧
      oePtr + origE.length < 2 ^ w ∧ outPtr + out.length + 1 < 2 ^ w ∧
      4 * (m0 + recs.length) + 4 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.free outPtr out.length
  post := fun (recs, origV, origE, m0) args v =>
    ⨆ (rp : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (outPtr : ℕ),
    let out := cylDigonCellsEnc origV origE m0 recs 0
    ⌜args = [rp, recs.length, ovPtr, oePtr, m0, outPtr] ∧ v = out.length⌝ *
    Assn.list rp recs.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.list outPtr out

theorem cylEmitDigonCells_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylEmitDigonCells) :
    Meets w p f ((cylEmitDigonCellsSpec w).withCost fun x _ => 220 * x.1.length + 40) := by
  sep_enter ⟨recs, origV, origE, m0⟩ with hU hkeys htagE hrp hov hoe hout h4m hw9
  have hfl : recs.flatten.length = 3 * recs.length := by have := hU.length_flatten; wr_omega
  wr_set outFull := cylDigonCellsEnc origV origE m0 recs 0
  have hfull_eq := cylDigonEncPrefix_full origV origE m0 recs
  have hmono : ∀ k ≤ recs.length, (cylDigonEncPrefix origV origE m0 recs k).1.length ≤ outFull.length := by
    intro k hk
    have h := congrArg List.length (cylDigonEncPrefix_full_aux origV origE m0 recs k hk)
    rw [List.length_append] at h; dsimp only [outFull]; wr_omega
  sep_apply (show Assn.free outPtr outFull.length =
      Assn.list outPtr (cylDigonEncPrefix origV origE m0 recs 0).1 *
      Assn.free (outPtr + (cylDigonEncPrefix origV origE m0 recs 0).1.length)
        (outFull.length - (cylDigonEncPrefix origV origE m0 recs 0).1.length) by
    simp [cylDigonEncPrefix])
  sep_step -- pos := 0
  sep_step -- q := 0
  sep_for fun i =>
    ⟨[rp, recs.length, ovPtr, oePtr, m0, outPtr,
      (cylDigonEncPrefix origV origE m0 recs i).1.length,
      (cylDigonEncPrefix origV origE m0 recs i).2, i, 0, 0, 0, 0, 0],
     i ≤ recs.length, 200 * (recs.length - i) + 15,
     [Assn.list rp recs.flatten, Assn.list ovPtr origV, Assn.list oePtr origE,
      Assn.list outPtr (cylDigonEncPrefix origV origE m0 recs i).1,
      Assn.free (outPtr + (cylDigonEncPrefix origV origE m0 recs i).1.length)
        (outFull.length - (cylDigonEncPrefix origV origE m0 recs i).1.length)]⟩
  · have hlen_i := cylDigonEncPrefix_len origV origE m0 recs i
    have hle_i := hmono i (by wr_omega)
    have hle_s := hmono (i + 1) (by wr_omega)
    have hq_le : (cylDigonEncPrefix origV origE m0 recs i).2 ≤ i := by
      rw [cylDigonEncPrefix_cnt_eq]; exact cylScanDartsPrefix_length_le recs i
    have hri_mem : recs.getD i [] ∈ recs := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hget0 : recs.flatten[i + i + i]'(by wr_omega) = (recs.getD i []).getD 0 0 := by
      have h1 := flatten_getElem_three hU hhi (j := 0) (by wr_omega) (by wr_omega)
      simpa only [show 3 * i + 0 = i + i + i by wr_omega] using h1
    have hget1 : recs.flatten[i + i + i + 1]'(by wr_omega) = (recs.getD i []).getD 1 0 := by
      have h1 := flatten_getElem_three hU hhi (j := 1) (by wr_omega) (by wr_omega)
      simpa only [show 3 * i + 1 = i + i + i + 1 by wr_omega] using h1
    have hget2 : recs.flatten[i + i + i + 2]'(by wr_omega) = (recs.getD i []).getD 2 0 := by
      have h1 := flatten_getElem_three hU hhi (j := 2) (by wr_omega) (by wr_omega)
      simpa only [show 3 * i + 2 = i + i + i + 2 by wr_omega] using h1
    sep_step; rw [hget2] at htag; subst htag
    sep_step -- if tag % 3 == 0
    · have hstep : cylDigonEncPrefix origV origE m0 recs (i + 1) =
          cylDigonEncPrefix origV origE m0 recs i := by
        rw [cylDigonEncPrefix]; dsimp only; rw [ite_pos' hcond]
      sep_apply (show Assn.list outPtr (cylDigonEncPrefix origV origE m0 recs i).1 =
          Assn.list outPtr (cylDigonEncPrefix origV origE m0 recs (i + 1)).1 by rw [hstep])
      sep_apply (show Assn.free (outPtr + (cylDigonEncPrefix origV origE m0 recs i).1.length)
            (outFull.length - (cylDigonEncPrefix origV origE m0 recs i).1.length) =
          Assn.free (outPtr + (cylDigonEncPrefix origV origE m0 recs (i + 1)).1.length)
            (outFull.length - (cylDigonEncPrefix origV origE m0 recs (i + 1)).1.length) by rw [hstep])
      sep_run
    · have hk01 := hkeys _ hri_mem
      have hke := htagE _ hri_mem hcond
      have hstep : cylDigonEncPrefix origV origE m0 recs (i + 1) =
          ((cylDigonEncPrefix origV origE m0 recs i).1 ++
            [2, origV.getD ((recs.getD i []).getD 0 0) 0, origV.getD ((recs.getD i []).getD 1 0) 0,
             2, origV.getD ((recs.getD i []).getD 0 0) 0, origV.getD ((recs.getD i []).getD 1 0) 0,
             1, origE.getD ((recs.getD i []).getD 2 0 / 3) 0,
             4 * (m0 + (cylDigonEncPrefix origV origE m0 recs i).2)],
           (cylDigonEncPrefix origV origE m0 recs i).2 + 1) := by
        rw [cylDigonEncPrefix]; dsimp only; rw [ite_neg' hcond]
      have hlen_s : (cylDigonEncPrefix origV origE m0 recs (i + 1)).1.length =
          (cylDigonEncPrefix origV origE m0 recs i).1.length + 9 := by
        rw [hstep]; simp
      wr_set base := outPtr + (cylDigonEncPrefix origV origE m0 recs i).1.length
      have hsp9 : Assn.free base (outFull.length - (cylDigonEncPrefix origV origE m0 recs i).1.length) =
          (base ↦ 0) * (base + 1 ↦ 0) * (base + 2 ↦ 0) * (base + 3 ↦ 0) * (base + 4 ↦ 0) *
          (base + 5 ↦ 0) * (base + 6 ↦ 0) * (base + 7 ↦ 0) * (base + 8 ↦ 0) *
          Assn.free (base + 9) (outFull.length - ((cylDigonEncPrefix origV origE m0 recs i).1.length + 9)) := by
        have hrem : outFull.length - (cylDigonEncPrefix origV origE m0 recs i).1.length =
            9 + (outFull.length - ((cylDigonEncPrefix origV origE m0 recs i).1.length + 9)) := by wr_omega
        rw [hrem, free_split_ce]
        have h9 : Assn.free base 9 =
            (base ↦ 0) * (base + 1 ↦ 0) * (base + 2 ↦ 0) * (base + 3 ↦ 0) * (base + 4 ↦ 0) *
            (base + 5 ↦ 0) * (base + 6 ↦ 0) * (base + 7 ↦ 0) * (base + 8 ↦ 0) := by
          simp [Assn.free, Assn.list]; ac_rfl
        rw [h9]
      sep_apply hsp9
      have hu_eq : origV[recs.flatten[i + i + i]'(by wr_omega)]'(by rw [hget0]; exact hk01.1) =
          origV.getD ((recs.getD i []).getD 0 0) 0 := by
        rw [← List.getD_eq_getElem _ 0, hget0]
      have hv_eq : origV[recs.flatten[i + i + i + 1]'(by wr_omega)]'(by rw [hget1]; exact hk01.2) =
          origV.getD ((recs.getD i []).getD 1 0) 0 := by
        rw [← List.getD_eq_getElem _ 0, hget1]
      have he_eq : origE[(recs.getD i []).getD 2 0 / 3]'hke =
          origE.getD ((recs.getD i []).getD 2 0 / 3) 0 := (List.getD_eq_getElem origE 0 hke).symm
      sep_step; rw [hu_eq] at hu; subst hu
      sep_step; rw [hv_eq] at hv; subst hv
      sep_step; rw [he_eq] at he; subst he
      sep_step -- p
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hmerge9 : Assn.list outPtr (cylDigonEncPrefix origV origE m0 recs i).1 *
          (base ↦ 2) * (base + 1 ↦ origV.getD ((recs.getD i []).getD 0 0) 0) *
          (base + 2 ↦ origV.getD ((recs.getD i []).getD 1 0) 0) *
          (base + 3 ↦ 2) * (base + 4 ↦ origV.getD ((recs.getD i []).getD 0 0) 0) *
          (base + 5 ↦ origV.getD ((recs.getD i []).getD 1 0) 0) *
          (base + 6 ↦ 1) * (base + 7 ↦ origE.getD ((recs.getD i []).getD 2 0 / 3) 0) *
          (base + 8 ↦ 4 * (m0 + (cylDigonEncPrefix origV origE m0 recs i).2)) =
          Assn.list outPtr (cylDigonEncPrefix origV origE m0 recs (i + 1)).1 := by
        rw [hstep, Assn.list_append]
        simp only [Assn.list, base, Nat.add_assoc]; ac_rfl
      sep_apply hmerge9
      have hbase9 : base + 9 = outPtr + (cylDigonEncPrefix origV origE m0 recs (i + 1)).1.length := by
        rw [hlen_s]; wr_omega
      sep_apply (show Assn.free (base + 9) (outFull.length - ((cylDigonEncPrefix origV origE m0 recs i).1.length + 9)) =
          Assn.free (outPtr + (cylDigonEncPrefix origV origE m0 recs (i + 1)).1.length)
            (outFull.length - (cylDigonEncPrefix origV origE m0 recs (i + 1)).1.length) by
        rw [hbase9, hlen_s])
      sep_run
  · rw [hfull_eq, Nat.sub_self]
    sep_apply (show Assn.free (outPtr + outFull.length) 0 = 1 by simp [Assn.free])
    sep_step -- return pos

/-- Encoded flat list of 1-terminal single-loop monogon cells from `0 .. k - 1` at base `mPar`. -/
def cylLoopCellsEnc (T : Graph) (ehMark : List ℕ) (mPar : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | j + 1 =>
    let (acc, q) := cylLoopCellsEnc T ehMark mPar j
    if ehMark.getD j 0 = 0 then
      let e := T.edges.getD j (0, 0)
      if e.1 = e.2 then (acc ++ [1, e.1, 1, e.1, 1, j, 4 * (mPar + q) + 2], q + 1)
      else (acc, q)
    else (acc, q)

theorem cylLoopCellsEnc_cnt_eq (T : Graph) (ehMark vNew : List ℕ) (mPar k : ℕ) :
    (cylLoopCellsEnc T ehMark mPar k).2 = (cylScanLoops T ehMark vNew k).length := by
  induction k with
  | zero => simp [cylLoopCellsEnc, cylScanLoops]
  | succ k ih =>
    rw [cylLoopCellsEnc]
    unfold cylScanLoops at ih ⊢
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.length_append]
    dsimp only; split_ifs <;> simp only [List.length_nil, List.length_singleton, ih, Nat.add_zero]

theorem cylLoopCellsEnc_eq_flatMap (T : Graph) (ehMark vNew : List ℕ) (mPar k : ℕ) :
    ((cylScanLoops T ehMark vNew k).zipIdx.map fun p =>
        { p.1.1 with face := 4 * (mPar + p.2) + 2 }).flatMap Cell.encode =
    (cylLoopCellsEnc T ehMark mPar k).1 := by
  induction k with
  | zero => simp [cylLoopCellsEnc, cylScanLoops]
  | succ k ih =>
    have hstep1 : cylScanLoops T ehMark vNew (k + 1) =
        cylScanLoops T ehMark vNew k ++
          (if ehMark.getD k 0 = 0 then
            if (T.edges.getD k (0, 0)).1 = (T.edges.getD k (0, 0)).2 then
              [({ ports := [(T.edges.getD k (0, 0)).1], verts := [(T.edges.getD k (0, 0)).1],
                  edges := [k], face := 0 }, vNew.getD (T.edges.getD k (0, 0)).1 0)]
            else []
           else []) := by
      unfold cylScanLoops
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      dsimp only; split_ifs <;> rfl
    rw [hstep1, cylLoopCellsEnc]; dsimp only
    split_ifs with hmk0 heq
    · rw [List.zipIdx_append, List.map_append, List.flatMap_append, ih,
        ← cylLoopCellsEnc_cnt_eq T ehMark vNew mPar k]
      simp [Cell.encode, encList]
    · rw [List.append_nil]; exact ih
    · rw [List.append_nil]; exact ih

/-- Emit all 1-terminal single-loop monogon cells (7 words each) into `outPtr ..`, returning
`7 * nC10`. -/
wram_def cylEmitLoopCells (tPtr, ehMark, mPar, outPtr) {
  tM := mem[tPtr + 1]
  pos := 0
  q := 0
  for j in 0 .. tM {
    mk := mem[ehMark + j]
    if mk == 0 {
      u := mem[tPtr + 2 + j + j]
      v := mem[tPtr + 2 + j + j + 1]
      if u == v {
        p := outPtr + pos
        mem[p] := 1; mem[p + 1] := u
        mem[p + 2] := 1; mem[p + 3] := u
        mem[p + 4] := 1; mem[p + 5] := j
        mem[p + 6] := 4 * (mPar + q) + 2
        pos := pos + 7
        q := q + 1
        p := 0; u := 0; v := 0; mk := 0
      } else {
        u := 0; v := 0; mk := 0
      }
    } else {
      mk := 0
    }
  }
  return pos
}

def cylEmitLoopCellsSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (T, ehMark, mPar) args =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (outPtr : ℕ),
    let out := (cylLoopCellsEnc T ehMark mPar T.m).1
    ⌜args = [tPtr, ehPtr, mPar, outPtr] ∧
      T.IsValid ∧ ehMark.length = T.m ∧
      tPtr + T.encode.length < 2 ^ w ∧ ehPtr + T.m < 2 ^ w ∧
      outPtr + out.length + 1 < 2 ^ w ∧ 4 * (mPar + T.m) + 4 < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.free outPtr out.length
  post := fun (T, ehMark, mPar) args v =>
    ⨆ (tPtr : ℕ) (ehPtr : ℕ) (outPtr : ℕ),
    let out := (cylLoopCellsEnc T ehMark mPar T.m).1
    ⌜args = [tPtr, ehPtr, mPar, outPtr] ∧ v = out.length⌝ *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark * Assn.list outPtr out

theorem cylEmitLoopCells_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylEmitLoopCells) :
    Meets w p f ((cylEmitLoopCellsSpec w).withCost fun x _ => 210 * x.1.m + 45) := by
  sep_enter ⟨T, ehMark, mPar⟩ with hT hehL htFit hehFit hout h4m hw7
  sep_apply Wram.list_encode_eq tPtr T
  have ht2 : tPtr + 1 + 1 = tPtr + 2 := by wr_omega
  rw [ht2]
  wr_set outFull := (cylLoopCellsEnc T ehMark mPar T.m).1
  have hmono : ∀ a b, a ≤ b → (cylLoopCellsEnc T ehMark mPar a).1.length ≤ (cylLoopCellsEnc T ehMark mPar b).1.length := by
    intro a b hab; induction b with
    | zero =>
      have h0 : a = 0 := by wr_omega
      rw [h0]
    | succ b ih =>
      by_cases hle : a ≤ b
      · refine le_trans (ih hle) ?_
        rw [cylLoopCellsEnc]; dsimp only
        split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> wr_omega
      · have heq : a = b + 1 := by wr_omega
        rw [heq]
  sep_apply (show Assn.free outPtr outFull.length =
      Assn.list outPtr (cylLoopCellsEnc T ehMark mPar 0).1 *
      Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar 0).1.length)
        (outFull.length - (cylLoopCellsEnc T ehMark mPar 0).1.length) by
    simp [cylLoopCellsEnc])
  sep_step -- tM
  sep_step -- pos := 0
  sep_step -- q := 0
  sep_for fun j =>
    ⟨[tPtr, ehPtr, mPar, outPtr, T.m,
      (cylLoopCellsEnc T ehMark mPar j).1.length,
      (cylLoopCellsEnc T ehMark mPar j).2, j, 0, 0, 0, 0],
     j ≤ T.m, 190 * (T.m - j) + 15,
     [tPtr ↦ T.n, tPtr + 1 ↦ T.m, Assn.list (tPtr + 2) (edgeCells T.edges),
      Assn.list ehPtr ehMark,
      Assn.list outPtr (cylLoopCellsEnc T ehMark mPar j).1,
      Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar j).1.length)
        (outFull.length - (cylLoopCellsEnc T ehMark mPar j).1.length)]⟩
  · have hle_j : (cylLoopCellsEnc T ehMark mPar j).1.length ≤ outFull.length := hmono j T.m (by wr_omega)
    have hle_s : (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length ≤ outFull.length := hmono (j + 1) T.m (by wr_omega)
    have hq_le : (cylLoopCellsEnc T ehMark mPar j).2 ≤ j := by
      rw [cylLoopCellsEnc_cnt_eq T ehMark [] mPar j]; exact cylScanLoops_length_le ..
    have htE_len : (edgeCells T.edges).length = T.m + T.m := length_edgeCells _
    have hget1 : (edgeCells T.edges)[j + j]'(by wr_omega) = (T.edges.getD j (0, 0)).1 :=
      edgeCells_get_fst_ce hhi
    have hget2 : (edgeCells T.edges)[j + j + 1]'(by wr_omega) = (T.edges.getD j (0, 0)).2 :=
      edgeCells_get_snd_ce hhi
    have hmk_get : ehMark[j]'(by wr_omega) = ehMark.getD j 0 := (List.getD_eq_getElem ehMark 0 (by wr_omega)).symm
    sep_step -- mk
    sep_step -- if mk == 0
    · have hmk0 : ehMark.getD j 0 = 0 := by rw [← hmk_get]; exact hcond
      sep_step; rw [hget1] at hu; subst hu
      sep_step; rw [hget2] at hv; subst hv
      sep_step -- if u == v
      · have hstep : cylLoopCellsEnc T ehMark mPar (j + 1) =
            ((cylLoopCellsEnc T ehMark mPar j).1 ++
              [1, (T.edges.getD j (0, 0)).1, 1, (T.edges.getD j (0, 0)).1, 1, j,
               4 * (mPar + (cylLoopCellsEnc T ehMark mPar j).2) + 2],
             (cylLoopCellsEnc T ehMark mPar j).2 + 1) := by
          rw [cylLoopCellsEnc]; dsimp only; rw [ite_pos' hmk0, ite_pos' hcond_1]
        have hlen_s : (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length =
            (cylLoopCellsEnc T ehMark mPar j).1.length + 7 := by rw [hstep]; simp
        wr_set base := outPtr + (cylLoopCellsEnc T ehMark mPar j).1.length
        have hsp7 : Assn.free base (outFull.length - (cylLoopCellsEnc T ehMark mPar j).1.length) =
            (base ↦ 0) * (base + 1 ↦ 0) * (base + 2 ↦ 0) * (base + 3 ↦ 0) * (base + 4 ↦ 0) *
            (base + 5 ↦ 0) * (base + 6 ↦ 0) *
            Assn.free (base + 7) (outFull.length - ((cylLoopCellsEnc T ehMark mPar j).1.length + 7)) := by
          have hrem : outFull.length - (cylLoopCellsEnc T ehMark mPar j).1.length =
              7 + (outFull.length - ((cylLoopCellsEnc T ehMark mPar j).1.length + 7)) := by wr_omega
          rw [hrem, free_split_ce]
          have h7 : Assn.free base 7 =
              (base ↦ 0) * (base + 1 ↦ 0) * (base + 2 ↦ 0) * (base + 3 ↦ 0) *
              (base + 4 ↦ 0) * (base + 5 ↦ 0) * (base + 6 ↦ 0) := by
            simp [Assn.free, Assn.list]; ac_rfl
          rw [h7]
        sep_apply hsp7
        sep_step -- p
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        have hmerge7 : Assn.list outPtr (cylLoopCellsEnc T ehMark mPar j).1 *
            (base ↦ 1) * (base + 1 ↦ (T.edges.getD j (0, 0)).1) *
            (base + 2 ↦ 1) * (base + 3 ↦ (T.edges.getD j (0, 0)).1) *
            (base + 4 ↦ 1) * (base + 5 ↦ j) *
            (base + 6 ↦ 4 * (mPar + (cylLoopCellsEnc T ehMark mPar j).2) + 2) =
            Assn.list outPtr (cylLoopCellsEnc T ehMark mPar (j + 1)).1 := by
          rw [hstep, Assn.list_append]
          simp only [Assn.list, base, Nat.add_assoc]; ac_rfl
        sep_apply hmerge7
        have hbase7 : base + 7 = outPtr + (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length := by
          rw [hlen_s]; wr_omega
        sep_apply (show Assn.free (base + 7) (outFull.length - ((cylLoopCellsEnc T ehMark mPar j).1.length + 7)) =
            Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length)
              (outFull.length - (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length) by
          rw [hbase7, hlen_s])
        sep_run
      · have hstep : cylLoopCellsEnc T ehMark mPar (j + 1) = cylLoopCellsEnc T ehMark mPar j := by
          rw [cylLoopCellsEnc]; dsimp only; rw [ite_pos' hmk0, ite_neg' hcond_1]
        sep_apply (show Assn.list outPtr (cylLoopCellsEnc T ehMark mPar j).1 =
            Assn.list outPtr (cylLoopCellsEnc T ehMark mPar (j + 1)).1 by rw [hstep])
        sep_apply (show Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar j).1.length)
              (outFull.length - (cylLoopCellsEnc T ehMark mPar j).1.length) =
            Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length)
              (outFull.length - (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length) by rw [hstep])
        sep_run
    · have hmk_ne : ehMark.getD j 0 ≠ 0 := by rw [← hmk_get]; exact hcond
      have hstep : cylLoopCellsEnc T ehMark mPar (j + 1) = cylLoopCellsEnc T ehMark mPar j := by
        rw [cylLoopCellsEnc]; dsimp only; rw [ite_neg' hmk_ne]
      sep_apply (show Assn.list outPtr (cylLoopCellsEnc T ehMark mPar j).1 =
          Assn.list outPtr (cylLoopCellsEnc T ehMark mPar (j + 1)).1 by rw [hstep])
      sep_apply (show Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar j).1.length)
            (outFull.length - (cylLoopCellsEnc T ehMark mPar j).1.length) =
          Assn.free (outPtr + (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length)
            (outFull.length - (cylLoopCellsEnc T ehMark mPar (j + 1)).1.length) by rw [hstep])
      sep_run
  · sep_apply (show (tPtr ↦ T.n) * (tPtr + 1 ↦ T.m) * Assn.list (tPtr + 2) (edgeCells T.edges) =
        Assn.list tPtr T.encode by rw [Wram.list_encode_eq tPtr T, ht2])
    rw [Nat.sub_self]
    sep_apply (show Assn.free (outPtr + outFull.length) 0 = 1 by simp [Assn.free])
    sep_step -- return pos

/-- Emit the single vortex cell `c_H` (`A_pad.rim, A_pad.insideVerts, ehFilt, fIn`) at `dst`,
returning `dst + c_H.encode.length`. -/
wram_def cylEmitVortexCell (copyP : ℕ) (aPtr, ehFiltPtr, ehFiltLen, fIn, dst) {
  cLen := mem[aPtr]
  rePtr := aPtr + 1 + cLen
  reLen := mem[rePtr]
  wPtr := rePtr + 1 + reLen
  wLen := mem[wPtr]
  p := dst
  x := copyP(aPtr, p, cLen + 1)
  p := p + cLen + 1
  x := copyP(wPtr, p, wLen + 1)
  p := p + wLen + 1
  mem[p] := ehFiltLen
  x := copyP(ehFiltPtr, p + 1, ehFiltLen)
  p := p + 1 + ehFiltLen
  mem[p] := fIn
  return p + 1
}

def cylEmitVortexCellSpec (w : ℕ) : Spec (RimAnswer × List ℕ × ℕ) where
  pre := fun (A_pad, ehFilt, fIn) args =>
    ⨆ (aPtr : ℕ) (ehFPtr : ℕ) (dst : ℕ),
    let cH : Cell := { ports := A_pad.rim, verts := A_pad.insideVerts, edges := ehFilt, face := fIn }
    ⌜args = [aPtr, ehFPtr, ehFilt.length, fIn, dst] ∧
      aPtr + A_pad.encode.length < 2 ^ w ∧ ehFPtr + ehFilt.length < 2 ^ w ∧
      dst + cH.encode.length + 1 < 2 ^ w ∧ fIn < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list aPtr A_pad.encode * Assn.list ehFPtr ehFilt *
    Assn.free dst cH.encode.length
  post := fun (A_pad, ehFilt, fIn) args v =>
    ⨆ (aPtr : ℕ) (ehFPtr : ℕ) (dst : ℕ),
    let cH : Cell := { ports := A_pad.rim, verts := A_pad.insideVerts, edges := ehFilt, face := fIn }
    ⌜args = [aPtr, ehFPtr, ehFilt.length, fIn, dst] ∧ v = dst + cH.encode.length⌝ *
    Assn.list aPtr A_pad.encode * Assn.list ehFPtr ehFilt *
    Assn.list dst cH.encode

theorem cylEmitVortexCell_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (cylEmitVortexCell copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((cylEmitVortexCellSpec w).withCost fun x _ =>
      let (A_pad, ehFilt, _) := x
      40 * (A_pad.rim.length + A_pad.insideVerts.length + ehFilt.length) + 180) := by
  sep_enter ⟨A_pad, ehFilt, fIn⟩ with haFit hehFFit hdstFit hfIn hw2
  wr_set cH : Cell := { ports := A_pad.rim, verts := A_pad.insideVerts, edges := ehFilt, face := fIn }
  have hcH_enc : cH.encode = encList A_pad.rim ++ encList A_pad.insideVerts ++ (ehFilt.length :: ehFilt) ++ [fIn] := by
    simp [cH, Cell.encode, encList]
  have hcH_len : cH.encode.length =
      (A_pad.rim.length + 1) + (A_pad.insideVerts.length + 1) + 1 + ehFilt.length + 1 := by
    rw [hcH_enc]; simp [encList]; wr_omega
  have hA_len : A_pad.encode.length =
      (A_pad.rim.length + 1) + (A_pad.rimEdges.length + 1) +
      (A_pad.insideVerts.length + 1) + (A_pad.insideEdges.length + 1) := by
    simp [RimAnswer.encode, encList]; wr_omega
  have hA_split : Assn.list aPtr A_pad.encode =
      Assn.list aPtr (encList A_pad.rim) *
      Assn.list (aPtr + 1 + A_pad.rim.length) (encList A_pad.rimEdges) *
      Assn.list (aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length) (encList A_pad.insideVerts) *
      Assn.list (aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length + 1 + A_pad.insideVerts.length)
        (encList A_pad.insideEdges) := by
    unfold RimAnswer.encode
    rw [Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, encList, List.length_cons]
    have h1 : aPtr + (A_pad.rim.length + 1) = aPtr + 1 + A_pad.rim.length := by wr_omega
    have h2 : aPtr + (A_pad.rim.length + 1 + (A_pad.rimEdges.length + 1)) =
        aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length := by wr_omega
    have h3 : aPtr + (A_pad.rim.length + 1 + (A_pad.rimEdges.length + 1) + (A_pad.insideVerts.length + 1)) =
        aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length + 1 + A_pad.insideVerts.length := by wr_omega
    rw [h1, h2, h3]
  obtain ⟨p2, hp2⟩ : ∃ x, x = dst + (A_pad.rim.length + 1) := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ x, x = p2 + (A_pad.insideVerts.length + 1) := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ x, x = p3 + 1 + ehFilt.length := ⟨_, rfl⟩
  have hdst_split : Assn.free dst cH.encode.length =
      Assn.free dst (A_pad.rim.length + 1) *
      Assn.free p2 (A_pad.insideVerts.length + 1) *
      (p3 ↦ 0) *
      Assn.free (p3 + 1) ehFilt.length *
      (p4 ↦ 0) := by
    have hbl : cH.encode.length =
        (A_pad.rim.length + 1) + ((A_pad.insideVerts.length + 1) + (1 + (ehFilt.length + 1))) := by wr_omega
    rw [hbl]; repeat rw [free_split_ce]
    repeat rw [free_split_1ce]
    rw [hp2.symm, hp3.symm, show p3 + 1 + ehFilt.length = p4 from hp4.symm]; ac_rfl
  have hl_rim : (encList A_pad.rim).length = A_pad.rim.length + 1 := by simp [encList]
  have hl_re : (encList A_pad.rimEdges).length = A_pad.rimEdges.length + 1 := by simp [encList]
  have hl_w : (encList A_pad.insideVerts).length = A_pad.insideVerts.length + 1 := by simp [encList]
  sep_apply hA_split
  sep_apply hdst_split
  sep_step; simp only [encList, List.getElem_cons_zero] at hcLen; subst hcLen
  sep_step -- rePtr
  sep_step; simp only [encList, List.getElem_cons_zero] at hreLen; subst hreLen
  sep_step -- wPtr
  sep_step; simp only [encList, List.getElem_cons_zero] at hwLen; subst hwLen
  sep_step -- p := dst
  sep_apply (show Assn.free dst (A_pad.rim.length + 1) = Assn.list dst (List.replicate (A_pad.rim.length + 1) 0) from rfl)
  sep_step from (encList A_pad.rim, List.replicate (A_pad.rim.length + 1) 0)
  sep_step -- p := p + cLen + 1
  sep_apply (show Assn.free p2 (A_pad.insideVerts.length + 1) = Assn.list p2 (List.replicate (A_pad.insideVerts.length + 1) 0) from rfl)
  sep_step from (encList A_pad.insideVerts, List.replicate (A_pad.insideVerts.length + 1) 0)
  sep_step -- p := p + wLen + 1
  sep_step -- mem[p] := ehFiltLen
  sep_apply (show Assn.free (p3 + 1) ehFilt.length = Assn.list (p3 + 1) (List.replicate ehFilt.length 0) from rfl)
  sep_step from (ehFilt, List.replicate ehFilt.length 0)
  sep_step -- p := p + 1 + ehFiltLen
  sep_step -- mem[p] := fIn
  sep_apply hA_split.symm
  have hmerge_cH :
      Assn.list dst (encList A_pad.rim) *
      Assn.list p2 (encList A_pad.insideVerts) *
      (p3 ↦ ehFilt.length) *
      Assn.list (p3 + 1) ehFilt *
      (p4 ↦ fIn) = Assn.list dst cH.encode := by
    rw [hcH_enc]
    simp only [Assn.list, Assn.list_append, List.length_append, List.length_cons, hl_rim, hl_w]
    rw [hp2.symm, show dst + (A_pad.rim.length + 1 + (A_pad.insideVerts.length + 1)) = p3 by wr_omega,
      show dst + (A_pad.rim.length + 1 + (A_pad.insideVerts.length + 1) + (ehFilt.length + 1)) = p4 by wr_omega]
    ac_rfl
  sep_apply hmerge_cH
  sep_step -- return p + 1
  rw [hcH_len]; wr_omega

/-- Emit all 2-terminal digons, all 1-terminal monogons, and the trailing `center := 0` word at
`dst`, returning `dst + d2Out.length + d10Out.length + 1`. -/
wram_def cylEmitDigLoop (digP loopP : ℕ)
    (rp2, n2, origV, origE, tPtr, ehMark, m0, mPar, dst) {
  d2 := digP(rp2, n2, origV, origE, m0, dst)
  d10 := loopP(tPtr, ehMark, mPar, dst + d2)
  mem[dst + d2 + d10] := 0
  return dst + d2 + d10 + 1
}

/-- Bundled read-only arrays for `cylEmitDigLoop` (keeps frame matching to 1 atom in callers). -/
def cylDigLoopRoAssn (rp2 ovPtr oePtr tPtr ehPtr : ℕ)
    (recs2 : List (List ℕ)) (origV origE : List ℕ) (T : Graph) (ehMark : List ℕ) : Assn :=
  Assn.list rp2 recs2.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.list tPtr T.encode * Assn.list ehPtr ehMark

def cylEmitDigLoopSpec (w : ℕ) :
    Spec (List (List ℕ) × List ℕ × List ℕ × Graph × List ℕ × ℕ × ℕ) where
  pre := fun (recs2, origV, origE, T, ehMark, m0, mPar) args =>
    ⨆ (rp2 : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (tPtr : ℕ) (ehPtr : ℕ) (dst : ℕ),
    let tail := cylDigonCellsEnc origV origE m0 recs2 0 ++ (cylLoopCellsEnc T ehMark mPar T.m).1 ++ [0]
    ⌜args = [rp2, recs2.length, ovPtr, oePtr, tPtr, ehPtr, m0, mPar, dst] ∧
      T.IsValid ∧ ehMark.length = T.m ∧ Uniform 3 recs2 ∧
      (∀ r ∈ recs2, r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length) ∧
      (∀ r ∈ recs2, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < origE.length) ∧
      rp2 + 3 * recs2.length + 3 < 2 ^ w ∧ ovPtr + origV.length < 2 ^ w ∧
      oePtr + origE.length < 2 ^ w ∧ tPtr + T.encode.length < 2 ^ w ∧
      ehPtr + T.m < 2 ^ w ∧ dst + tail.length + 1 < 2 ^ w ∧
      4 * (m0 + recs2.length) + 4 < 2 ^ w ∧ 4 * (mPar + T.m) + 4 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2 origV origE T ehMark *
    Assn.free dst tail.length
  post := fun (recs2, origV, origE, T, ehMark, m0, mPar) args v =>
    ⨆ (rp2 : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (tPtr : ℕ) (ehPtr : ℕ) (dst : ℕ),
    let tail := cylDigonCellsEnc origV origE m0 recs2 0 ++ (cylLoopCellsEnc T ehMark mPar T.m).1 ++ [0]
    ⌜args = [rp2, recs2.length, ovPtr, oePtr, tPtr, ehPtr, m0, mPar, dst] ∧
      v = dst + tail.length⌝ *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2 origV origE T ehMark *
    Assn.list dst tail

theorem cylEmitDigLoop_meets {w : ℕ} {p : Program} {f digP loopP : ℕ}
    (hp : p.procs[f]? = some (cylEmitDigLoop digP loopP))
    (hdig : Meets w p digP ((cylEmitDigonCellsSpec w).withCost fun x _ => 220 * x.1.length + 40))
    (hloop : Meets w p loopP ((cylEmitLoopCellsSpec w).withCost fun x _ => 210 * x.1.m + 45)) :
    Meets w p f ((cylEmitDigLoopSpec w).withCost fun x _ =>
      220 * x.1.length + 210 * x.2.2.2.1.m + 150) := by
  sep_enter ⟨recs2, origV, origE, T, ehMark, m0, mPar⟩ with
    hT hehL hU hkeys htagE hrp hov hoe htFit hehFit hdstFit h4m0 h4mP hw9
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylEmitDigLoopSpec w).post (recs2, origV, origE, T, ehMark, m0, mPar)
        [rp2, recs2.length, ovPtr, oePtr, tPtr, ehPtr, m0, mPar, dst] o.value) = postFn
  wr_set d2Out := cylDigonCellsEnc origV origE m0 recs2 0
  wr_set d10Out := (cylLoopCellsEnc T ehMark mPar T.m).1
  have hlen_t : (d2Out ++ d10Out ++ [0]).length = d2Out.length + (d10Out.length + 1) := by
    simp only [List.length_append, List.length_singleton]; wr_omega
  have hd2_fit : dst + d2Out.length + 1 < 2 ^ w := by rw [hlen_t] at hdstFit; wr_omega
  have hd10_fit : dst + d2Out.length + d10Out.length + 1 < 2 ^ w := by rw [hlen_t] at hdstFit; wr_omega
  dsimp only [d2Out, d10Out] at hd2_fit hd10_fit
  sep_apply (show cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2 origV origE T ehMark =
      Assn.list rp2 recs2.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
      Assn.list tPtr T.encode * Assn.list ehPtr ehMark from rfl)
  have hsp : Assn.free dst (d2Out ++ d10Out ++ [0]).length =
      Assn.free dst d2Out.length * Assn.free (dst + d2Out.length) d10Out.length *
      (dst + d2Out.length + d10Out.length ↦ 0) := by
    rw [hlen_t, free_split_ce, free_split_ce, free_split_1ce]; ac_rfl
  sep_apply hsp
  sep_step from (recs2, origV, origE, m0) -- d2 := digP(...)
  subst d2
  sep_step from (T, ehMark, mPar) -- d10 := loopP(...)
  subst d10
  sep_step -- mem[dst + d2 + d10] := 0
  sep_apply (show Assn.list rp2 recs2.flatten * Assn.list ovPtr origV * Assn.list oePtr origE *
      Assn.list tPtr T.encode * Assn.list ehPtr ehMark =
      cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr recs2 origV origE T ehMark from rfl)
  sep_apply (show Assn.list dst d2Out * Assn.list (dst + d2Out.length) d10Out *
      (dst + d2Out.length + d10Out.length ↦ 0) = Assn.list dst (d2Out ++ d10Out ++ [0]) by
    rw [Assn.list_append, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one, List.length_append]
    rw [show dst + (d2Out.length + d10Out.length) = dst + d2Out.length + d10Out.length by wr_omega])
  subst hPost
  sep_step -- return dst + d2 + d10 + 1

/-- Emit `R_T.cells.length`, the vortex cell `c_H` (`A.rim, A.insideVerts, A.insideEdges, f_in`),
all 2-terminal digons, all 1-terminal monogons, and `center := 0` at `cntPtr`, returning the end
pointer. -/
wram_def cylEmitAllCells (vortP digLoopP : ℕ)
    (aPtr, ehFiltPtr, ehFiltLen, fIn, rp2, n2, origV, origE, tPtr, ehMark,
     m0, mPar, nC2, nC10, cntPtr) {
  mem[cntPtr] := 1 + nC2 + nC10
  p := vortP(aPtr, ehFiltPtr, ehFiltLen, fIn, cntPtr + 1)
  endP := digLoopP(rp2, n2, origV, origE, tPtr, ehMark, m0, mPar, p)
  return endP
}

/-- Parameter bundle for `cylEmitAllCellsSpec`. -/
structure CylEmitCellsData where
  A_pad : RimAnswer
  ehFilt : List ℕ
  fIn : ℕ
  recs2 : List (List ℕ)
  origV : List ℕ
  origE : List ℕ
  T : Graph
  ehMark : List ℕ
  m0 : ℕ
  mPar : ℕ

/-- Flat cell body emitted by `cylEmitAllCells` (vortex cell, 2-terminal digons, 1-terminal loops).
-/
def cylEmitCellsBody (x : CylEmitCellsData) : List ℕ :=
  (Cell.mk x.A_pad.rim x.A_pad.insideVerts x.ehFilt x.fIn).encode ++
    cylDigonCellsEnc x.origV x.origE x.m0 x.recs2 0 ++
    (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).1

def cylEmitAllCellsSpec (w : ℕ) : Spec CylEmitCellsData where
  pre := fun x args =>
    ⨆ (aPtr : ℕ) (ehFPtr : ℕ) (rp2 : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (tPtr : ℕ) (ehPtr : ℕ) (cntPtr : ℕ),
    let nC2 := (cylScanDarts x.recs2 0).length
    let nC10 := (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).2
    let body := cylEmitCellsBody x
    ⌜args = [aPtr, ehFPtr, x.ehFilt.length, x.fIn, rp2, x.recs2.length, ovPtr, oePtr, tPtr, ehPtr,
             x.m0, x.mPar, nC2, nC10, cntPtr] ∧
      x.T.IsValid ∧ x.ehMark.length = x.T.m ∧ Uniform 3 x.recs2 ∧
      (∀ r ∈ x.recs2, r.getD 0 0 < x.origV.length ∧ r.getD 1 0 < x.origV.length) ∧
      (∀ r ∈ x.recs2, r.getD 2 0 % 3 ≠ 0 → r.getD 2 0 / 3 < x.origE.length) ∧
      aPtr + x.A_pad.encode.length < 2 ^ w ∧ ehFPtr + x.ehFilt.length < 2 ^ w ∧
      rp2 + 3 * x.recs2.length + 3 < 2 ^ w ∧ ovPtr + x.origV.length < 2 ^ w ∧
      oePtr + x.origE.length < 2 ^ w ∧ tPtr + x.T.encode.length < 2 ^ w ∧
      ehPtr + x.T.m < 2 ^ w ∧ cntPtr + 2 + body.length + 1 < 2 ^ w ∧
      1 + nC2 + nC10 < 2 ^ w ∧ x.fIn < 2 ^ w ∧
      4 * (x.m0 + x.recs2.length) + 4 < 2 ^ w ∧ 4 * (x.mPar + x.T.m) + 4 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    Assn.list aPtr x.A_pad.encode * Assn.list ehFPtr x.ehFilt *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr x.recs2 x.origV x.origE x.T x.ehMark *
    Assn.free cntPtr (2 + body.length)
  post := fun x args v =>
    ⨆ (aPtr : ℕ) (ehFPtr : ℕ) (rp2 : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (tPtr : ℕ) (ehPtr : ℕ) (cntPtr : ℕ),
    let nC2 := (cylScanDarts x.recs2 0).length
    let nC10 := (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).2
    let body := cylEmitCellsBody x
    ⌜args = [aPtr, ehFPtr, x.ehFilt.length, x.fIn, rp2, x.recs2.length, ovPtr, oePtr, tPtr, ehPtr,
             x.m0, x.mPar, nC2, nC10, cntPtr] ∧
      v = cntPtr + 2 + body.length⌝ *
    Assn.list aPtr x.A_pad.encode * Assn.list ehFPtr x.ehFilt *
    cylDigLoopRoAssn rp2 ovPtr oePtr tPtr ehPtr x.recs2 x.origV x.origE x.T x.ehMark *
    Assn.list cntPtr ((1 + nC2 + nC10) :: body ++ [0])

theorem cylEmitAllCells_meets {w : ℕ} {p : Program} {f vortP digLoopP : ℕ}
    (hp : p.procs[f]? = some (cylEmitAllCells vortP digLoopP))
    (hvort : Meets w p vortP ((cylEmitVortexCellSpec w).withCost fun x _ =>
      let (A_pad, ehFilt, _) := x
      40 * (A_pad.rim.length + A_pad.insideVerts.length + ehFilt.length) + 180))
    (hdigL : Meets w p digLoopP ((cylEmitDigLoopSpec w).withCost fun x _ =>
      220 * x.1.length + 210 * x.2.2.2.1.m + 150)) :
    Meets w p f ((cylEmitAllCellsSpec w).withCost fun x _ =>
      40 * (x.A_pad.rim.length + x.A_pad.insideVerts.length + x.ehFilt.length) +
        220 * x.recs2.length + 210 * x.T.m + 400) := by
  sep_enter x with
    hT hehL hU hkeys htagE haFit hehFFit hrp hov hoe htFit hehFit hcntFit hnC hfIn h4m0 h4mP hw9
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylEmitAllCellsSpec w).post x
        [aPtr, ehFPtr, x.ehFilt.length, x.fIn, rp2, x.recs2.length, ovPtr, oePtr, tPtr, ehPtr,
         x.m0, x.mPar, (cylScanDarts x.recs2 0).length, (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).2, cntPtr]
        o.value) = postFn
  wr_set cH : Cell := Cell.mk x.A_pad.rim x.A_pad.insideVerts x.ehFilt x.fIn
  wr_set tail := cylDigonCellsEnc x.origV x.origE x.m0 x.recs2 0 ++
    (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).1 ++ [0]
  have hbl : 2 + (cylEmitCellsBody x).length = 1 + (cH.encode.length + tail.length) := by
    simp [cylEmitCellsBody, cH, tail]; wr_omega
  have htail_pos : 1 ≤ tail.length := by simp only [tail, List.length_append, List.length_singleton]; wr_omega
  have hcH_fit : cntPtr + 1 + cH.encode.length + 1 < 2 ^ w := by wr_omega
  have htail_fit : cntPtr + 1 + cH.encode.length + tail.length + 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.free cntPtr (2 + (cylEmitCellsBody x).length) =
      (cntPtr ↦ 0) * Assn.free (cntPtr + 1) cH.encode.length *
      Assn.free (cntPtr + 1 + cH.encode.length) tail.length by
    rw [hbl, free_split_ce, free_split_1ce, free_split_ce]; ac_rfl)
  sep_step -- mem[cntPtr] := 1 + nC2 + nC10
  sep_step from (x.A_pad, x.ehFilt, x.fIn) -- p := vortP(...)
  subst p_1
  sep_step from (x.recs2, x.origV, x.origE, x.T, x.ehMark, x.m0, x.mPar) -- endP := digLoopP(...)
  subst endP
  sep_apply (show
      (cntPtr ↦ 1 + (cylScanDarts x.recs2 0).length + (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).2) *
      Assn.list (cntPtr + 1) cH.encode * Assn.list (cntPtr + 1 + cH.encode.length) tail =
      Assn.list cntPtr ((1 + (cylScanDarts x.recs2 0).length + (cylLoopCellsEnc x.T x.ehMark x.mPar x.T.m).2) ::
        cylEmitCellsBody x ++ [0]) by
    have hcat : cylEmitCellsBody x ++ [0] = cH.encode ++ tail := by
      simp [cylEmitCellsBody, cH, tail, List.append_assoc]
    rw [List.cons_append, Assn.list_cons, hcat]
    conv_rhs => rw [Assn.list_append]
    ac_rfl)
  subst hPost
  sep_step -- return endP
  dsimp only [cH, tail] at hbl; wr_omega

end

end MinorDecomp
