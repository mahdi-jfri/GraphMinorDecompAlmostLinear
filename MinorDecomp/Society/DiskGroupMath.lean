module

public import MinorDecomp.Society.DiskAlgoParts3
public import MinorDecomp.Society.CompactAlgoMath
public import MinorDecomp.TreeDecomp.CountSort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Radix-sort cell grouping and plan validity for `Disk` (Lemma 8.3)

This file defines the exact pure record lists and run-grouping scans executed by
`MinorDecomp/Society/DiskAlgoParts4.lean` using `countSortRec` (`MinorDecomp/TreeDecomp/CountSort.lean`)
and proves that the resulting `DiskExpansionPlan` (`diskGroupPlan`) satisfies every hypothesis of
`diskOutputRendition_valid` (`MinorDecomp/Society/DiskBuildMath.lean`):

1. **Family 3 (`G3`):** width-4 records `[s0, s1, s2, 2 * z]` (canonical triangular faces off `f_out`)
   and `[s0, s1, s2, 2 * c + 1]` (3-terminal components), radix-sorted on fields `2, 1, 0` with keys
   `< nB`.
2. **Family 2 (`G2`, `T2`):** width-3 records `[u, v, 3 * d]` (directed darts of `P_0` with `u < v`),
   `[a, b, 3 * c + 1]` (2-terminal components), and `[a, b, 3 * j + 2]` (non-loop true edges in
   `C_B`), radix-sorted on fields `1, 0` with keys `< nB`.
3. **Family 1/0 (`G0`, `G1`, `T1`):** width-2 records `[0, 3 * c]` (0-terminal components),
   `[u, 3 * c + 1]` (1-terminal components), and `[u, 3 * j + 2]` (self-loop true edges in `C_B`),
   counting-sorted on field `0` with keys `< nB`.
4. **`diskGroupPlan_valid`:** shows `diskOutputRendition` on `diskGroupPlan` satisfies
   `R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R`, together with
   explicit linear size bounds on `P_fin.m` and `R.encode.length`.
-/

namespace MinorDecomp

open Planarity WordRAM WordRAM.Std

@[expose] public section

/-! ## Section 1: Pure record lists for the three radix-sort passes -/

theorem length_sort3 (a b c : ℕ) : (sort3 a b c).length = 3 := by
  obtain ⟨s0, s1, s2, h, _⟩ := sort3_spec a b c
  rw [h]; rfl

/-- Width-4 component records `[s0, s1, s2, 2 * c + 1]` for all 3-terminal components `c < numC`. -/
def comp3RecsPrefix (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun c =>
    if (N c).length = 3 then
      [sort3 (embR.getD ((N c).getD 0 0) 0)
             (embR.getD ((N c).getD 1 0) 0)
             (embR.getD ((N c).getD 2 0) 0) ++ [2 * c + 1]]
    else []

/-- Full raw width-4 record table for 3-terminal grouping: face records followed by 3-terminal
components. -/
def recs3Raw (triRecs : List (List ℕ)) (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) : List (List ℕ) :=
  triRecs ++ comp3RecsPrefix N embR numC

/-- 3-pass stable radix sort of `recs3Raw` by `(field 0, field 1, field 2)` over `0 .. nB - 1`. -/
def recs3Sorted (nB : ℕ) (triRecs : List (List ℕ)) (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) :
    List (List ℕ) :=
  countSortList nB 0 (countSortList nB 1 (countSortList nB 2 (recs3Raw triRecs numC N embR)))

/-- Width-3 dart records `[u, v, 3 * d]` for all darts `d < k` of `P_0` with `origin d < target d`. -/
def dart2RecsPrefix (P_0 : PosRot) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun d =>
    let u := P_0.origin d
    let v := P_0.target d
    if u < v then [[u, v, 3 * d]] else []

/-- Width-3 component records `[lo, hi, 3 * c + 1]` for all 2-terminal components `c < k`. -/
def comp2RecsPrefix (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun c =>
    if (N c).length = 2 then
      let a := embR.getD ((N c).getD 0 0) 0
      let b := embR.getD ((N c).getD 1 0) 0
      if b < a then [[b, a, 3 * c + 1]] else [[a, b, 3 * c + 1]]
    else []

/-- Width-3 induced non-loop edge records `[lo, hi, 3 * j + 2]` for `j < k`. -/
def edge2RecsPrefix (C_B : Graph) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun j =>
    let e := C_B.edges.getD j (0, 0)
    if e.1 = e.2 then []
    else if e.2 < e.1 then [[e.2, e.1, 3 * j + 2]]
    else [[e.1, e.2, 3 * j + 2]]

/-- Full raw width-3 record table for 2-terminal grouping: darts, then 2-terminal components, then
true edges. -/
def recs2Raw (P_0 : PosRot) (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) (C_B : Graph) :
    List (List ℕ) :=
  dart2RecsPrefix P_0 (2 * P_0.m) ++ comp2RecsPrefix N embR numC ++ edge2RecsPrefix C_B C_B.m

/-- 2-pass stable radix sort of `recs2Raw` by `(field 0, field 1)` over `0 .. nB - 1`. -/
def recs2Sorted (nB : ℕ) (P_0 : PosRot) (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) (C_B : Graph) :
    List (List ℕ) :=
  countSortList nB 0 (countSortList nB 1 (recs2Raw P_0 numC N embR C_B))

/-- Width-2 records `[0, 3 * c]` for all 0-terminal components `c < k`. -/
def comp0RecsPrefix (N : ℕ → List ℕ) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun c =>
    if (N c).length = 0 then [[0, 3 * c]] else []

/-- Width-2 records `[u, 3 * c + 1]` for all 1-terminal components `c < k`. -/
def comp1RecsPrefix (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun c =>
    if (N c).length = 1 then [[embR.getD ((N c).getD 0 0) 0, 3 * c + 1]] else []

/-- Width-2 records `[u, 3 * j + 2]` for all self-loop edges `j < k` in `C_B`. -/
def loop1RecsPrefix (C_B : Graph) (k : ℕ) : List (List ℕ) :=
  (List.range k).flatMap fun j =>
    let e := C_B.edges.getD j (0, 0)
    if e.1 = e.2 then [[e.1, 3 * j + 2]] else []

/-- Full raw width-2 record table for 1/0-terminal grouping: 0-terminal comps, then 1-terminal
comps, then loops. -/
def recs10Raw (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) (C_B : Graph) : List (List ℕ) :=
  comp0RecsPrefix N numC ++ comp1RecsPrefix N embR numC ++ loop1RecsPrefix C_B C_B.m

/-- 1-pass stable counting sort of `recs10Raw` by `field 0` over `0 .. nB - 1`. -/
def recs10Sorted (nB numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) (C_B : Graph) : List (List ℕ) :=
  countSortList nB 0 (recs10Raw numC N embR C_B)

/-! ## Section 2: Exact run-end and linear-scan models -/

/-- Run-end index `j` (`i ≤ j ≤ recs.length`) for a maximal contiguous run of width-4 odd-tag
component records starting at `i` with the same `(s0, s1, s2)` key. -/
def runEnd3 (recs : List (List ℕ)) (i : ℕ) : ℕ :=
  let r0 := recs.getD i []
  let s0 := r0.getD 0 0
  let s1 := r0.getD 1 0
  let s2 := r0.getD 2 0
  let rec go (j : ℕ) : ℕ :=
    if _ : j < recs.length then
      let r := recs.getD j []
      if r.getD 0 0 = s0 ∧ r.getD 1 0 = s1 ∧ r.getD 2 0 = s2 ∧ r.getD 3 0 % 2 = 1 then
        go (j + 1)
      else j
    else j
  termination_by recs.length - j
  go i

/-- Run-end index `j` (`i ≤ j ≤ recs.length`) for a maximal contiguous run of width-3 records
starting at `i` with the same `(a, b)` key and `tag % 3` kind. -/
def runEnd2 (recs : List (List ℕ)) (i : ℕ) : ℕ :=
  let r0 := recs.getD i []
  let a := r0.getD 0 0
  let b := r0.getD 1 0
  let kd := r0.getD 2 0 % 3
  let rec go (j : ℕ) : ℕ :=
    if _ : j < recs.length then
      let r := recs.getD j []
      if r.getD 0 0 = a ∧ r.getD 1 0 = b ∧ r.getD 2 0 % 3 = kd then
        go (j + 1)
      else j
    else j
  termination_by recs.length - j
  go i

/-- Run-end index `j` (`i ≤ j ≤ recs.length`) for a maximal contiguous run of width-2 records
starting at `i` with the same `u` key and `tag % 3` kind. -/
def runEnd10 (recs : List (List ℕ)) (i : ℕ) : ℕ :=
  let r0 := recs.getD i []
  let u := r0.getD 0 0
  let kd := r0.getD 1 0 % 3
  let rec go (j : ℕ) : ℕ :=
    if _ : j < recs.length then
      let r := recs.getD j []
      if r.getD 0 0 = u ∧ r.getD 1 0 % 3 = kd then
        go (j + 1)
      else j
    else j
  termination_by recs.length - j
  go i

theorem runEnd3_go_bounds (recs : List (List ℕ)) (s0 s1 s2 j : ℕ) (hj : j ≤ recs.length) :
    j ≤ runEnd3.go recs s0 s1 s2 j ∧ runEnd3.go recs s0 s1 s2 j ≤ recs.length ∧
    (∀ t, j ≤ t → t < runEnd3.go recs s0 s1 s2 j →
      (recs.getD t []).getD 0 0 = s0 ∧ (recs.getD t []).getD 1 0 = s1 ∧
      (recs.getD t []).getD 2 0 = s2 ∧ (recs.getD t []).getD 3 0 % 2 = 1) ∧
    (runEnd3.go recs s0 s1 s2 j = recs.length ∨
      ¬ ((recs.getD (runEnd3.go recs s0 s1 s2 j) []).getD 0 0 = s0 ∧
         (recs.getD (runEnd3.go recs s0 s1 s2 j) []).getD 1 0 = s1 ∧
         (recs.getD (runEnd3.go recs s0 s1 s2 j) []).getD 2 0 = s2 ∧
         (recs.getD (runEnd3.go recs s0 s1 s2 j) []).getD 3 0 % 2 = 1)) := by
  unfold runEnd3.go
  by_cases hlt : j < recs.length
  · simp only [hlt, ↓reduceDIte]
    by_cases hcond : (recs.getD j []).getD 0 0 = s0 ∧ (recs.getD j []).getD 1 0 = s1 ∧
        (recs.getD j []).getD 2 0 = s2 ∧ (recs.getD j []).getD 3 0 % 2 = 1
    · simp only [hcond, and_self, ↓reduceIte]
      have ih := runEnd3_go_bounds recs s0 s1 s2 (j + 1) (by wr_omega)
      refine ⟨by wr_omega, ih.2.1, fun t h1 h2 => ?_, ih.2.2.2⟩
      by_cases htj : t = j
      · subst htj; exact hcond
      · exact ih.2.2.1 t (by wr_omega) h2
    · rw [ite_neg' hcond]
      exact ⟨le_rfl, hj, fun t h1 h2 => by wr_omega, Or.inr hcond⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨le_rfl, hj, fun t h1 h2 => by wr_omega, Or.inl (by wr_omega)⟩
termination_by recs.length - j

theorem runEnd3_gt {recs : List (List ℕ)} {i : ℕ} (hi : i < recs.length)
    (hodd : (recs.getD i []).getD 3 0 % 2 = 1) :
    i < runEnd3 recs i ∧ runEnd3 recs i ≤ recs.length := by
  unfold runEnd3; dsimp only; unfold runEnd3.go
  simp only [hi, ↓reduceDIte, hodd, and_self, ↓reduceIte]
  have hb := runEnd3_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
    ((recs.getD i []).getD 2 0) (i + 1) (by wr_omega)
  exact ⟨by wr_omega, hb.2.1⟩

theorem runEnd2_go_bounds (recs : List (List ℕ)) (a b kd j : ℕ) (hj : j ≤ recs.length) :
    j ≤ runEnd2.go recs a b kd j ∧ runEnd2.go recs a b kd j ≤ recs.length ∧
    (∀ t, j ≤ t → t < runEnd2.go recs a b kd j →
      (recs.getD t []).getD 0 0 = a ∧ (recs.getD t []).getD 1 0 = b ∧
      (recs.getD t []).getD 2 0 % 3 = kd) ∧
    (runEnd2.go recs a b kd j = recs.length ∨
      ¬ ((recs.getD (runEnd2.go recs a b kd j) []).getD 0 0 = a ∧
         (recs.getD (runEnd2.go recs a b kd j) []).getD 1 0 = b ∧
         (recs.getD (runEnd2.go recs a b kd j) []).getD 2 0 % 3 = kd)) := by
  unfold runEnd2.go
  by_cases hlt : j < recs.length
  · simp only [hlt, ↓reduceDIte]
    by_cases hcond : (recs.getD j []).getD 0 0 = a ∧ (recs.getD j []).getD 1 0 = b ∧
        (recs.getD j []).getD 2 0 % 3 = kd
    · simp only [hcond, and_self, ↓reduceIte]
      have ih := runEnd2_go_bounds recs a b kd (j + 1) (by wr_omega)
      refine ⟨by wr_omega, ih.2.1, fun t h1 h2 => ?_, ih.2.2.2⟩
      by_cases htj : t = j
      · subst htj; exact hcond
      · exact ih.2.2.1 t (by wr_omega) h2
    · rw [ite_neg' hcond]
      exact ⟨le_rfl, hj, fun t h1 h2 => by wr_omega, Or.inr hcond⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨le_rfl, hj, fun t h1 h2 => by wr_omega, Or.inl (by wr_omega)⟩
termination_by recs.length - j

theorem runEnd2_gt {recs : List (List ℕ)} {i : ℕ} (hi : i < recs.length) :
    i < runEnd2 recs i ∧ runEnd2 recs i ≤ recs.length := by
  unfold runEnd2; dsimp only; unfold runEnd2.go
  simp only [hi, ↓reduceDIte, and_self, ↓reduceIte]
  have hb := runEnd2_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
    ((recs.getD i []).getD 2 0 % 3) (i + 1) (by wr_omega)
  exact ⟨by wr_omega, hb.2.1⟩

theorem runEnd10_go_bounds (recs : List (List ℕ)) (u kd j : ℕ) (hj : j ≤ recs.length) :
    j ≤ runEnd10.go recs u kd j ∧ runEnd10.go recs u kd j ≤ recs.length ∧
    (∀ t, j ≤ t → t < runEnd10.go recs u kd j →
      (recs.getD t []).getD 0 0 = u ∧ (recs.getD t []).getD 1 0 % 3 = kd) ∧
    (runEnd10.go recs u kd j = recs.length ∨
      ¬ ((recs.getD (runEnd10.go recs u kd j) []).getD 0 0 = u ∧
         (recs.getD (runEnd10.go recs u kd j) []).getD 1 0 % 3 = kd)) := by
  unfold runEnd10.go
  by_cases hlt : j < recs.length
  · simp only [hlt, ↓reduceDIte]
    by_cases hcond : (recs.getD j []).getD 0 0 = u ∧ (recs.getD j []).getD 1 0 % 3 = kd
    · simp only [hcond, and_self, ↓reduceIte]
      have ih := runEnd10_go_bounds recs u kd (j + 1) (by wr_omega)
      refine ⟨by wr_omega, ih.2.1, fun t h1 h2 => ?_, ih.2.2.2⟩
      by_cases htj : t = j
      · subst htj; exact hcond
      · exact ih.2.2.1 t (by wr_omega) h2
    · rw [ite_neg' hcond]
      exact ⟨le_rfl, hj, fun t h1 h2 => by wr_omega, Or.inr hcond⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨le_rfl, hj, fun t h1 h2 => by wr_omega, Or.inl (by wr_omega)⟩
termination_by recs.length - j

theorem runEnd10_gt {recs : List (List ℕ)} {i : ℕ} (hi : i < recs.length) :
    i < runEnd10 recs i ∧ runEnd10 recs i ≤ recs.length := by
  unfold runEnd10; dsimp only; unfold runEnd10.go
  simp only [hi, ↓reduceDIte, and_self, ↓reduceIte]
  have hb := runEnd10_go_bounds recs ((recs.getD i []).getD 0 0)
    ((recs.getD i []).getD 1 0 % 3) (i + 1) (by wr_omega)
  exact ⟨by wr_omega, hb.2.1⟩

/-- Slice `recs[i .. j)` (`j - i` elements starting at index `i`). -/
def listSlice {α : Type*} (xs : List α) (i j : ℕ) : List α :=
  (xs.drop i).take (j - i)

/-- Build the 3-terminal cell for a contiguous run `recs[i .. j)` of odd-tag component records
paired with triangular-face dart `curZ`. Terminals are ordered along `evenFaceNext` around `curZ`.
-/
def mkCell3 (P_0 : PosRot) (origV : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i j curZ : ℕ) : Cell :=
  let z1 := evenFaceNext P_0 curZ
  let z2 := evenFaceNext P_0 z1
  let ps := [origV.getD (P_0.origin curZ) 0, origV.getD (P_0.origin z1) 0, origV.getD (P_0.origin z2) 0]
  let cs := (listSlice recs i j).map fun r => r.getD 3 0 / 2
  { ports := ps, verts := ps ++ cs.flatMap V, edges := cs.flatMap E, face := 0 }

/-- Linear scan of `recs3Sorted` producing `(Cell, z)` pairs for `plan.cells3`. -/
def scanCells3 (P_0 : PosRot) (origV : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curZ : ℕ) : List (Cell × ℕ) :=
  if hi : i < recs.length then
    let tag := (recs.getD i []).getD 3 0
    if hodd : tag % 2 = 1 then
      let j := runEnd3 recs i
      have _ : recs.length - j < recs.length - i := by
        have := (runEnd3_gt hi hodd).1; wr_omega
      (mkCell3 P_0 origV V E recs i j curZ, curZ) :: scanCells3 P_0 origV V E recs j curZ
    else
      scanCells3 P_0 origV V E recs (i + 1) (tag / 2)
  else []
termination_by recs.length - i

/-- Parallel key list `(s0, s1, s2)` emitted by `scanCells3`. -/
def scanKeys3 (recs : List (List ℕ)) (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  if hi : i < recs.length then
    let r := recs.getD i []
    if hodd : r.getD 3 0 % 2 = 1 then
      let j := runEnd3 recs i
      have _ : recs.length - j < recs.length - i := by
        have := (runEnd3_gt hi hodd).1; wr_omega
      (r.getD 0 0, r.getD 1 0, r.getD 2 0) :: scanKeys3 recs j
    else
      scanKeys3 recs (i + 1)
  else []
termination_by recs.length - i

/-- Build the 2-terminal cell for a contiguous run `recs[i .. j)` of `kind ∈ {1, 2}` records. -/
def mkCell2 (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i j : ℕ) : Cell :=
  let r0 := recs.getD i []
  let a := r0.getD 0 0
  let b := r0.getD 1 0
  let kd := r0.getD 2 0 % 3
  let ps := [origV.getD a 0, origV.getD b 0]
  let ids := (listSlice recs i j).map fun r => r.getD 2 0 / 3
  if kd = 1 then
    { ports := ps, verts := ps ++ ids.flatMap V, edges := ids.flatMap E, face := 0 }
  else
    { ports := ps, verts := ps, edges := ids.map fun e => origE.getD e 0, face := 0 }

/-- Linear scan of `recs2Sorted` producing `(Cell, d)` pairs for `plan.cells2`. -/
def scanCells2 (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curD : ℕ) : List (Cell × ℕ) :=
  if hi : i < recs.length then
    let tag := (recs.getD i []).getD 2 0
    if tag % 3 = 0 then
      scanCells2 origV origE V E recs (i + 1) (tag / 3)
    else
      let j := runEnd2 recs i
      have _ : recs.length - j < recs.length - i := by
        have := (runEnd2_gt hi).1; wr_omega
      (mkCell2 origV origE V E recs i j, curD) :: scanCells2 origV origE V E recs j curD
  else []
termination_by recs.length - i

/-- Parallel key list `(a, b, kd)` emitted by `scanCells2`. -/
def scanKeys2 (recs : List (List ℕ)) (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  if hi : i < recs.length then
    let r := recs.getD i []
    if r.getD 2 0 % 3 = 0 then
      scanKeys2 recs (i + 1)
    else
      let j := runEnd2 recs i
      have _ : recs.length - j < recs.length - i := by
        have := (runEnd2_gt hi).1; wr_omega
      (r.getD 0 0, r.getD 1 0, r.getD 2 0 % 3) :: scanKeys2 recs j
  else []
termination_by recs.length - i

/-- Pass-1 linear scan of `recs2Sorted` extracting only the `curD` dart list (`c2Dart`). -/
def scanC2Darts (recs : List (List ℕ)) (i curD : ℕ) : List ℕ :=
  if hi : i < recs.length then
    let tag := (recs.getD i []).getD 2 0
    if tag % 3 = 0 then
      scanC2Darts recs (i + 1) (tag / 3)
    else
      let j := runEnd2 recs i
      have _ : recs.length - j < recs.length - i := by
        have := (runEnd2_gt hi).1; wr_omega
      curD :: scanC2Darts recs j curD
  else []
termination_by recs.length - i

/-- Build the 1-terminal or 0-terminal cell for a contiguous run `recs[i .. j)` of width-2 records.
-/
def mkCell10 (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i j : ℕ) : Cell :=
  let r0 := recs.getD i []
  let u := r0.getD 0 0
  let kd := r0.getD 1 0 % 3
  let ids := (listSlice recs i j).map fun r => r.getD 1 0 / 3
  if kd = 0 then
    { ports := [], verts := ids.flatMap V, edges := ids.flatMap E, face := 0 }
  else if kd = 1 then
    let ps := [origV.getD u 0]
    { ports := ps, verts := ps ++ ids.flatMap V, edges := ids.flatMap E, face := 0 }
  else
    let ps := [origV.getD u 0]
    { ports := ps, verts := ps, edges := ids.map fun e => origE.getD e 0, face := 0 }

/-- Linear scan of `recs10Sorted` producing `(Cell, u)` pairs for `plan.cells10`. -/
def scanCells10 (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i : ℕ) : List (Cell × ℕ) :=
  if hi : i < recs.length then
    let u := (recs.getD i []).getD 0 0
    let j := runEnd10 recs i
    have _ : recs.length - j < recs.length - i := by
      have := (runEnd10_gt hi).1; wr_omega
    (mkCell10 origV origE V E recs i j, u) :: scanCells10 origV origE V E recs j
  else []
termination_by recs.length - i

/-- Parallel key list `(u, kd)` emitted by `scanCells10`. -/
def scanKeys10 (recs : List (List ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  if hi : i < recs.length then
    let r := recs.getD i []
    let j := runEnd10 recs i
    have _ : recs.length - j < recs.length - i := by
      have := (runEnd10_gt hi).1; wr_omega
    (r.getD 0 0, r.getD 1 0 % 3) :: scanKeys10 recs j
  else []
termination_by recs.length - i

/-- Pass-1 linear scan of `recs10Sorted` extracting only the anchor vertex list (`c10Anch`). -/
def scanC10Anch (recs : List (List ℕ)) (i : ℕ) : List ℕ :=
  if hi : i < recs.length then
    let u := (recs.getD i []).getD 0 0
    let j := runEnd10 recs i
    have _ : recs.length - j < recs.length - i := by
      have := (runEnd10_gt hi).1; wr_omega
    u :: scanC10Anch recs j
  else []
termination_by recs.length - i

/-- Complete `DiskExpansionPlan` produced by the three radix-sort grouping scans. -/
def diskGroupPlan (nB : ℕ) (P_0 : PosRot) (origV origE embR : List ℕ)
    (numC : ℕ) (N V E : ℕ → List ℕ) (C_B : Graph) (triRecs : List (List ℕ)) :
    DiskExpansionPlan where
  cells3 := scanCells3 P_0 origV V E (recs3Sorted nB triRecs numC N embR) 0 0
  cells2 := scanCells2 origV origE V E (recs2Sorted nB P_0 numC N embR C_B) 0 0
  cells10 := scanCells10 origV origE V E (recs10Sorted nB numC N embR C_B) 0

/-! ## Section 3: Length, uniformity, and lexicographic-order lemmas -/

theorem length_comp3RecsPrefix_le (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) :
    (comp3RecsPrefix N embR k).length ≤ k := by
  induction k with
  | zero => simp [comp3RecsPrefix]
  | succ k ih =>
    simp only [comp3RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_comp3RecsPrefix (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) :
    Uniform 4 (comp3RecsPrefix N embR k) := by
  intro r hr; simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all [length_sort3]

theorem length_dart2RecsPrefix_le (P_0 : PosRot) (k : ℕ) :
    (dart2RecsPrefix P_0 k).length ≤ k := by
  induction k with
  | zero => simp [dart2RecsPrefix]
  | succ k ih =>
    simp only [dart2RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_dart2RecsPrefix (P_0 : PosRot) (k : ℕ) :
    Uniform 3 (dart2RecsPrefix P_0 k) := by
  intro r hr; simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨d, _, hd⟩ := hr; split_ifs at hd <;> simp_all

theorem length_comp2RecsPrefix_le (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) :
    (comp2RecsPrefix N embR k).length ≤ k := by
  induction k with
  | zero => simp [comp2RecsPrefix]
  | succ k ih =>
    simp only [comp2RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_comp2RecsPrefix (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) :
    Uniform 3 (comp2RecsPrefix N embR k) := by
  intro r hr; simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all

theorem length_edge2RecsPrefix_le (C_B : Graph) (k : ℕ) :
    (edge2RecsPrefix C_B k).length ≤ k := by
  induction k with
  | zero => simp [edge2RecsPrefix]
  | succ k ih =>
    simp only [edge2RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_edge2RecsPrefix (C_B : Graph) (k : ℕ) :
    Uniform 3 (edge2RecsPrefix C_B k) := by
  intro r hr; simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨j, _, hj⟩ := hr; split_ifs at hj <;> simp_all

theorem length_comp0RecsPrefix_le (N : ℕ → List ℕ) (k : ℕ) :
    (comp0RecsPrefix N k).length ≤ k := by
  induction k with
  | zero => simp [comp0RecsPrefix]
  | succ k ih =>
    simp only [comp0RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_comp0RecsPrefix (N : ℕ → List ℕ) (k : ℕ) :
    Uniform 2 (comp0RecsPrefix N k) := by
  intro r hr; simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all

theorem length_comp1RecsPrefix_le (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) :
    (comp1RecsPrefix N embR k).length ≤ k := by
  induction k with
  | zero => simp [comp1RecsPrefix]
  | succ k ih =>
    simp only [comp1RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_comp1RecsPrefix (N : ℕ → List ℕ) (embR : List ℕ) (k : ℕ) :
    Uniform 2 (comp1RecsPrefix N embR k) := by
  intro r hr; simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all

theorem length_loop1RecsPrefix_le (C_B : Graph) (k : ℕ) :
    (loop1RecsPrefix C_B k).length ≤ k := by
  induction k with
  | zero => simp [loop1RecsPrefix]
  | succ k ih =>
    simp only [loop1RecsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> wr_omega

theorem uniform_loop1RecsPrefix (C_B : Graph) (k : ℕ) :
    Uniform 2 (loop1RecsPrefix C_B k) := by
  intro r hr; simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨j, _, hj⟩ := hr; split_ifs at hj <;> simp_all

theorem length_scanCells3_le (P_0 : PosRot) (origV : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curZ : ℕ) :
    (scanCells3 P_0 origV V E recs i curZ).length ≤
      ((recs.drop i).filter fun r => decide (r.getD 3 0 % 2 = 1)).length := by
  unfold scanCells3
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    by_cases hodd : (recs.getD i []).getD 3 0 % 2 = 1
    · simp only [hodd, ↓reduceDIte, List.length_cons]
      have hgt := runEnd3_gt hi hodd
      have ih := length_scanCells3_le P_0 origV V E recs (runEnd3 recs i) curZ
      have hsplit : recs.drop i = listSlice recs i (runEnd3 recs i) ++ recs.drop (runEnd3 recs i) := by
        unfold listSlice
        have h1 := (List.take_append_drop (runEnd3 recs i - i) (recs.drop i)).symm
        rw [List.drop_drop, show i + (runEnd3 recs i - i) = runEnd3 recs i by wr_omega] at h1
        exact h1
      have hmem : recs[i]'hi ∈ listSlice recs i (runEnd3 recs i) := by
        unfold listSlice
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show runEnd3 recs i - i ≠ 0 by wr_omega)
        rw [hk, List.drop_eq_getElem_cons hi, List.take_succ_cons]; exact List.mem_cons_self
      have hpos : 1 ≤ ((listSlice recs i (runEnd3 recs i)).filter fun r => decide (r.getD 3 0 % 2 = 1)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, decide_eq_true (by rwa [← List.getD_eq_getElem _ _ hi])⟩)
      rw [hsplit, List.filter_append, List.length_append]; wr_omega
    · simp only [hodd, ↓reduceDIte]
      have ih := length_scanCells3_le P_0 origV V E recs (i + 1) ((recs.getD i []).getD 3 0 / 2)
      rw [List.drop_eq_getElem_cons hi, List.filter_cons]
      have hfalse : decide ((recs[i]'hi).getD 3 0 % 2 = 1) = false := by
        rw [decide_eq_false_iff_not, ← List.getD_eq_getElem _ _ hi]; exact hodd
      rw [hfalse]; exact ih
  · simp only [hi, ↓reduceDIte, List.length_nil]; wr_omega
termination_by recs.length - i

theorem length_scanCells2_le (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i curD : ℕ) :
    (scanCells2 origV origE V E recs i curD).length ≤
      ((recs.drop i).filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).length := by
  unfold scanCells2
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    by_cases h0 : (recs.getD i []).getD 2 0 % 3 = 0
    · simp only [h0, ↓reduceIte]
      have ih := length_scanCells2_le origV origE V E recs (i + 1) ((recs.getD i []).getD 2 0 / 3)
      rw [List.drop_eq_getElem_cons hi, List.filter_cons]
      have hfalse : decide ((recs[i]'hi).getD 2 0 % 3 ≠ 0) = false := by
        rw [decide_eq_false_iff_not, not_not, ← List.getD_eq_getElem _ _ hi]; exact h0
      rw [hfalse]; exact ih
    · simp only [h0, ↓reduceIte, List.length_cons]
      have hgt := runEnd2_gt hi
      have ih := length_scanCells2_le origV origE V E recs (runEnd2 recs i) curD
      have hsplit : recs.drop i = listSlice recs i (runEnd2 recs i) ++ recs.drop (runEnd2 recs i) := by
        unfold listSlice
        have h1 := (List.take_append_drop (runEnd2 recs i - i) (recs.drop i)).symm
        rw [List.drop_drop, show i + (runEnd2 recs i - i) = runEnd2 recs i by wr_omega] at h1
        exact h1
      have hmem : recs[i]'hi ∈ listSlice recs i (runEnd2 recs i) := by
        unfold listSlice
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show runEnd2 recs i - i ≠ 0 by wr_omega)
        rw [hk, List.drop_eq_getElem_cons hi, List.take_succ_cons]; exact List.mem_cons_self
      have hpos : 1 ≤ ((listSlice recs i (runEnd2 recs i)).filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, decide_eq_true (by rwa [← List.getD_eq_getElem _ _ hi])⟩)
      rw [hsplit, List.filter_append, List.length_append]; wr_omega
  · simp only [hi, ↓reduceDIte, List.length_nil]; wr_omega
termination_by recs.length - i

theorem length_scanCells10_le (origV origE : List ℕ) (V E : ℕ → List ℕ)
    (recs : List (List ℕ)) (i : ℕ) :
    (scanCells10 origV origE V E recs i).length ≤ recs.length - i := by
  unfold scanCells10
  split_ifs with hi
  · have hgt := runEnd10_gt hi
    have ih := length_scanCells10_le origV origE V E recs (runEnd10 recs i)
    simp only [List.length_cons]; wr_omega
  · simp
termination_by recs.length - i

/-- Lexicographic order on width-4 records `(f0, f1, f2, f3 % 2)`. -/
def Lex3 (a b : List ℕ) : Prop :=
  a.getD 0 0 < b.getD 0 0 ∨
  (a.getD 0 0 = b.getD 0 0 ∧ a.getD 1 0 < b.getD 1 0) ∨
  (a.getD 0 0 = b.getD 0 0 ∧ a.getD 1 0 = b.getD 1 0 ∧ a.getD 2 0 < b.getD 2 0) ∨
  (a.getD 0 0 = b.getD 0 0 ∧ a.getD 1 0 = b.getD 1 0 ∧ a.getD 2 0 = b.getD 2 0 ∧
    a.getD 3 0 % 2 ≤ b.getD 3 0 % 2)

/-- Lexicographic order on width-3 records `(f0, f1, f2 % 3)`. -/
def Lex2 (a b : List ℕ) : Prop :=
  a.getD 0 0 < b.getD 0 0 ∨
  (a.getD 0 0 = b.getD 0 0 ∧ a.getD 1 0 < b.getD 1 0) ∨
  (a.getD 0 0 = b.getD 0 0 ∧ a.getD 1 0 = b.getD 1 0 ∧ a.getD 2 0 % 3 ≤ b.getD 2 0 % 3)

/-- Lexicographic order on width-2 records `(f0, f1 % 3)`. -/
def Lex10 (a b : List ℕ) : Prop :=
  a.getD 0 0 < b.getD 0 0 ∨
  (a.getD 0 0 = b.getD 0 0 ∧ a.getD 1 0 % 3 ≤ b.getD 1 0 % 3)

theorem recs3Sorted_pairwise {nB : ℕ} {triRecs : List (List ℕ)}
    (htri_even : ∀ r ∈ triRecs, r.getD 3 0 % 2 = 0)
    (numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) :
    (recs3Sorted nB triRecs numC N embR).Pairwise Lex3 := by
  have hcomp_odd : ∀ r ∈ comp3RecsPrefix N embR numC, r.getD 3 0 % 2 = 1 := by
    intro r hr; simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨c, _, hc⟩ := hr; split_ifs at hc with h3
    · simp only [List.mem_singleton] at hc; subst hc
      have h3l : (sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
          (embR.getD ((N c).getD 2 0) 0)).length = 3 := length_sort3 ..
      rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero]; wr_omega
    · simp at hc
  have hraw : (recs3Raw triRecs numC N embR).Pairwise fun a b => a.getD 3 0 % 2 ≤ b.getD 3 0 % 2 := by
    unfold recs3Raw; rw [List.pairwise_append]
    exact ⟨List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [htri_even _ (List.getElem_mem hi)]; wr_omega,
           List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [hcomp_odd _ (List.getElem_mem hj)]; wr_omega,
           fun a ha b _ => by rw [htri_even a ha]; wr_omega⟩
  have h0 := countSortList_stable (B := nB) (kf := 0)
    (countSortList_stable (B := nB) (kf := 1) (countSortList_stable (B := nB) (kf := 2) hraw))
  refine h0.imp fun {a b} h => ?_
  rcases h with h0 | ⟨h0, h1 | ⟨h1, h2 | ⟨h2, ht⟩⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, ht⟩))

theorem recs2Sorted_pairwise (nB : ℕ) (P_0 : PosRot) (numC : ℕ) (N : ℕ → List ℕ)
    (embR : List ℕ) (C_B : Graph) :
    (recs2Sorted nB P_0 numC N embR C_B).Pairwise Lex2 := by
  have hd_mod : ∀ r ∈ dart2RecsPrefix P_0 (2 * P_0.m), r.getD 2 0 % 3 = 0 := by
    intro r hr; simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨d, _, hd⟩ := hr; split_ifs at hd <;> simp_all
  have hc_mod : ∀ r ∈ comp2RecsPrefix N embR numC, r.getD 2 0 % 3 = 1 := by
    intro r hr; simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all
  have he_mod : ∀ r ∈ edge2RecsPrefix C_B C_B.m, r.getD 2 0 % 3 = 2 := by
    intro r hr; simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨j, _, hj⟩ := hr; split_ifs at hj <;> simp_all
  have hraw : (recs2Raw P_0 numC N embR C_B).Pairwise fun a b => a.getD 2 0 % 3 ≤ b.getD 2 0 % 3 := by
    unfold recs2Raw; rw [List.pairwise_append, List.pairwise_append]
    exact ⟨⟨List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [hd_mod _ (List.getElem_mem hi), hd_mod _ (List.getElem_mem hj)],
            List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [hc_mod _ (List.getElem_mem hi), hc_mod _ (List.getElem_mem hj)],
            fun a ha b hb => by rw [hd_mod a ha, hc_mod b hb]; wr_omega⟩,
           List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [he_mod _ (List.getElem_mem hi), he_mod _ (List.getElem_mem hj)],
           fun a ha b hb => by
             rw [he_mod b hb]; rcases List.mem_append.mp ha with h1 | h2
             · rw [hd_mod a h1]; wr_omega
             · rw [hc_mod a h2]; wr_omega⟩
  have h0 := countSortList_stable (B := nB) (kf := 0) (countSortList_stable (B := nB) (kf := 1) hraw)
  refine h0.imp fun {a b} h => ?_
  rcases h with h0 | ⟨h0, h1 | ⟨h1, ht⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · exact Or.inr (Or.inr ⟨h0, h1, ht⟩)

theorem recs10Sorted_pairwise (nB numC : ℕ) (N : ℕ → List ℕ) (embR : List ℕ) (C_B : Graph) :
    (recs10Sorted nB numC N embR C_B).Pairwise Lex10 := by
  have h0_mod : ∀ r ∈ comp0RecsPrefix N numC, r.getD 1 0 % 3 = 0 := by
    intro r hr; simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all
  have h1_mod : ∀ r ∈ comp1RecsPrefix N embR numC, r.getD 1 0 % 3 = 1 := by
    intro r hr; simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨c, _, hc⟩ := hr; split_ifs at hc <;> simp_all
  have h2_mod : ∀ r ∈ loop1RecsPrefix C_B C_B.m, r.getD 1 0 % 3 = 2 := by
    intro r hr; simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨j, _, hj⟩ := hr; split_ifs at hj <;> simp_all
  have hraw : (recs10Raw numC N embR C_B).Pairwise fun a b => a.getD 1 0 % 3 ≤ b.getD 1 0 % 3 := by
    unfold recs10Raw; rw [List.pairwise_append, List.pairwise_append]
    exact ⟨⟨List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [h0_mod _ (List.getElem_mem hi), h0_mod _ (List.getElem_mem hj)],
            List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [h1_mod _ (List.getElem_mem hi), h1_mod _ (List.getElem_mem hj)],
            fun a ha b hb => by rw [h0_mod a ha, h1_mod b hb]; wr_omega⟩,
           List.pairwise_iff_getElem.mpr fun i j hi hj _ => by rw [h2_mod _ (List.getElem_mem hi), h2_mod _ (List.getElem_mem hj)],
           fun a ha b hb => by
             rw [h2_mod b hb]; rcases List.mem_append.mp ha with h1 | h2
             · rw [h0_mod a h1]; wr_omega
             · rw [h1_mod a h2]; wr_omega⟩
  exact countSortList_stable (B := nB) (kf := 0) hraw

/-! ## Section 4: Key-indexed characterization of `scanCells3`, `scanCells2`, `scanCells10` -/

private theorem mem_listSlice_iff {α : Type*} {xs : List α} {i j : ℕ} (hi : i ≤ j) (hj : j ≤ xs.length)
    {x : α} :
    x ∈ listSlice xs i j ↔ ∃ t, i ≤ t ∧ t < j ∧ ∃ ht : t < xs.length, xs[t]'ht = x := by
  unfold listSlice
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlt : k < j - i := by simp at hk; wr_omega
    have hik : i + k < xs.length := by wr_omega
    exact ⟨i + k, by wr_omega, by wr_omega, hik, by rw [List.getElem_take, List.getElem_drop]⟩
  · rintro ⟨t, h1, h2, ht, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨t - i, by simp; wr_omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]; congr 1; wr_omega

/-- Full characterization of `scanCells3` paired with `scanKeys3`. -/
private theorem scanCells3_char {P_0 : PosRot} {origV : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} (hpw : recs.Pairwise Lex3)
    (hface_ex : ∀ r ∈ recs, r.getD 3 0 % 2 = 1 →
      ∃ rf ∈ recs, rf.getD 0 0 = r.getD 0 0 ∧ rf.getD 1 0 = r.getD 1 0 ∧
        rf.getD 2 0 = r.getD 2 0 ∧ rf.getD 3 0 % 2 = 0)
    (i curZ : ℕ) (hi_le : i ≤ recs.length)
    (hcur : ∀ (_hi : i < recs.length), (recs.getD i []).getD 3 0 % 2 = 1 →
      ∃ rf ∈ recs, rf.getD 0 0 = (recs.getD i []).getD 0 0 ∧
        rf.getD 1 0 = (recs.getD i []).getD 1 0 ∧
        rf.getD 2 0 = (recs.getD i []).getD 2 0 ∧
        rf.getD 3 0 = 2 * curZ)
    (hno_prev : ∀ t < i, ∀ _hi : i < recs.length, (recs.getD i []).getD 3 0 % 2 = 1 →
      (recs.getD t []).getD 3 0 % 2 = 1 →
      ¬ ((recs.getD t []).getD 0 0 = (recs.getD i []).getD 0 0 ∧
         (recs.getD t []).getD 1 0 = (recs.getD i []).getD 1 0 ∧
         (recs.getD t []).getD 2 0 = (recs.getD i []).getD 2 0)) :
    let out := scanCells3 P_0 origV V E recs i curZ
    let ks := scanKeys3 recs i
    out.length = ks.length ∧ ks.Nodup ∧
    (∀ k, k ∈ ks ↔ ∃ t, i ≤ t ∧ t < recs.length ∧
      (recs.getD t []).getD 0 0 = k.1 ∧ (recs.getD t []).getD 1 0 = k.2.1 ∧
      (recs.getD t []).getD 2 0 = k.2.2 ∧ (recs.getD t []).getD 3 0 % 2 = 1) ∧
    ∀ (idx : ℕ) (hidx : idx < out.length) (hidxk : idx < ks.length),
      let k := ks[idx]'hidxk
      let p := out[idx]'hidx
      (∃ rf ∈ recs, rf.getD 0 0 = k.1 ∧ rf.getD 1 0 = k.2.1 ∧ rf.getD 2 0 = k.2.2 ∧
        rf.getD 3 0 = 2 * p.2) ∧
      let z1 := evenFaceNext P_0 p.2
      let z2 := evenFaceNext P_0 z1
      let ps := [origV.getD (P_0.origin p.2) 0, origV.getD (P_0.origin z1) 0, origV.getD (P_0.origin z2) 0]
      p.1.ports = ps ∧
      (∀ v, v ∈ p.1.verts ↔ v ∈ ps ∨ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧
        r.getD 2 0 = k.2.2 ∧ r.getD 3 0 % 2 = 1 ∧ v ∈ V (r.getD 3 0 / 2)) ∧
      (∀ e, e ∈ p.1.edges ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧
        r.getD 2 0 = k.2.2 ∧ r.getD 3 0 % 2 = 1 ∧ e ∈ E (r.getD 3 0 / 2)) := by
  have hpw_idx := List.pairwise_iff_getElem.mp hpw
  have hlex : ∀ t₁ t₂, t₁ < t₂ → t₂ < recs.length → Lex3 (recs.getD t₁ []) (recs.getD t₂ []) := fun t₁ t₂ h12 h2 => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ h2]; exact hpw_idx t₁ t₂ (by wr_omega) h2 h12
  unfold scanCells3 scanKeys3
  by_cases hi : i < recs.length
  swap
  · simp only [hi, ↓reduceDIte]
    exact ⟨rfl, List.nodup_nil, fun k => ⟨by simp, fun ⟨t, h1, h2, _⟩ => by wr_omega⟩,
      fun _ hidx _ => by simp at hidx⟩
  simp only [hi, ↓reduceDIte]
  by_cases hodd : (recs.getD i []).getD 3 0 % 2 = 1
  · simp only [hodd, ↓reduceDIte]
    wr_set j := runEnd3 recs i
    have hgt := runEnd3_gt hi hodd
    have hgb := runEnd3_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
      ((recs.getD i []).getD 2 0) i (by wr_omega)
    wr_set s0 := (recs.getD i []).getD 0 0
    wr_set s1 := (recs.getD i []).getD 1 0
    wr_set s2 := (recs.getD i []).getD 2 0
    have hj_def : runEnd3.go recs s0 s1 s2 i = j := rfl
    rw [hj_def] at hgb
    have hge_ne : ∀ t, j ≤ t → t < recs.length →
        ¬ ((recs.getD t []).getD 0 0 = s0 ∧ (recs.getD t []).getD 1 0 = s1 ∧
           (recs.getD t []).getD 2 0 = s2) := by
      intro t ht1 ht2 hsame
      rcases hgb.2.2.2 with hjeq | hjne
      · wr_omega
      · have hjlt : j < recs.length := by wr_omega
        have hli := hlex i j hgt.1 hjlt
        have hlt_j : (recs.getD j []).getD 0 0 = s0 ∧ (recs.getD j []).getD 1 0 = s1 ∧
            (recs.getD j []).getD 2 0 = s2 := by
          by_cases htj : t = j
          · subst htj; exact hsame
          · have hljt := hlex j t (by wr_omega) ht2
            unfold Lex3 at hli hljt; rcases hsame with ⟨a, b, c⟩; exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
        unfold Lex3 at hli
        have hodd_j : (recs.getD j []).getD 3 0 % 2 = 1 := by
          rcases hli with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> wr_omega
        exact hjne ⟨hlt_j.1, hlt_j.2.1, hlt_j.2.2, hodd_j⟩
    have hcur_next : ∀ (hj : j < recs.length), (recs.getD j []).getD 3 0 % 2 = 1 →
        ∃ rf ∈ recs, rf.getD 0 0 = (recs.getD j []).getD 0 0 ∧
          rf.getD 1 0 = (recs.getD j []).getD 1 0 ∧
          rf.getD 2 0 = (recs.getD j []).getD 2 0 ∧ rf.getD 3 0 = 2 * curZ := by
      intro hj hodd_j; exfalso
      obtain ⟨rf, hrf_m, hrf0, hrf1, hrf2, hrf_ev⟩ := hface_ex (recs[j]'hj) (List.getElem_mem hj)
        (by rw [← List.getD_eq_getElem _ _ hj]; exact hodd_j)
      obtain ⟨tf, htf, hrf_eq⟩ := List.mem_iff_getElem.mp hrf_m
      have hrf_gd : recs.getD tf [] = rf := by rw [List.getD_eq_getElem _ _ htf, hrf_eq]
      have htf_lt : tf < j := by
        by_contra hge; push Not at hge
        by_cases hteq : tf = j
        · subst hteq; rw [List.getD_eq_getElem _ _ hj, hrf_eq] at hodd_j; wr_omega
        · have hl := hlex j tf (by wr_omega) htf; rw [hrf_gd, List.getD_eq_getElem _ _ hj] at hl
          unfold Lex3 at hl
          rw [← List.getD_eq_getElem recs [] hj] at hrf0 hrf1 hrf2
          rcases hl with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;>
            ((try rw [← List.getD_eq_getElem recs [] hj] at h); wr_omega)
      have hkey_ne := hge_ne j le_rfl hj
      have hli := hlex i j hgt.1 hj
      by_cases hti : tf < i
      · have hlti := hlex tf i hti hi
        rw [hrf_gd] at hlti; rw [List.getD_eq_getElem _ _ hj] at hkey_ne
        unfold Lex3 at hli hlti; rw [List.getD_eq_getElem _ _ hj] at hli
        apply hkey_ne; exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · have hrun := hgb.2.2.1 tf (by wr_omega) htf_lt; rw [hrf_gd] at hrun; wr_omega
    have hno_prev_next : ∀ t < j, ∀ hj : j < recs.length, (recs.getD j []).getD 3 0 % 2 = 1 →
        (recs.getD t []).getD 3 0 % 2 = 1 →
        ¬ ((recs.getD t []).getD 0 0 = (recs.getD j []).getD 0 0 ∧
           (recs.getD t []).getD 1 0 = (recs.getD j []).getD 1 0 ∧
           (recs.getD t []).getD 2 0 = (recs.getD j []).getD 2 0) := by
      intro t ht hj _ _ hsame
      have hkey_ne := hge_ne j le_rfl hj
      by_cases hti : t < i
      · have hlti := hlex t i hti hi; have hlij := hlex i j hgt.1 hj
        unfold Lex3 at hlti hlij; apply hkey_ne; exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · have hrun := hgb.2.2.1 t (by wr_omega) ht
        exact hkey_ne ⟨by wr_omega, by wr_omega, by wr_omega⟩
    have _ : recs.length - j < recs.length - i := by wr_omega
    obtain ⟨ih_len, ih_nd, ih_mem, ih_get⟩ :=
      scanCells3_char (P_0 := P_0) (origV := origV) (V := V) (E := E) hpw hface_ex j curZ hgt.2 hcur_next hno_prev_next
    have hslice_iff : ∀ r, r ∈ listSlice recs i j ↔
        r ∈ recs ∧ r.getD 0 0 = s0 ∧ r.getD 1 0 = s1 ∧ r.getD 2 0 = s2 ∧ r.getD 3 0 % 2 = 1 := by
      intro r; constructor
      · intro hr
        obtain ⟨t, ht1, ht2, ht_lt, rfl⟩ := (mem_listSlice_iff (by wr_omega) hgt.2).mp hr
        have hmt := hgb.2.2.1 t ht1 ht2; rw [List.getD_eq_getElem _ _ ht_lt] at hmt
        exact ⟨List.getElem_mem ht_lt, hmt⟩
      · rintro ⟨hrm, h0, h1, h2, h3⟩
        obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hrm
        have ht1 : i ≤ t := by
          by_contra hlt; push Not at hlt
          apply hno_prev t hlt hi hodd (by rwa [List.getD_eq_getElem _ _ ht_lt])
          rw [List.getD_eq_getElem _ _ ht_lt]; exact ⟨h0, h1, h2⟩
        have ht2 : t < j := by
          by_contra hge; push Not at hge
          apply hge_ne t hge ht_lt; rw [List.getD_eq_getElem _ _ ht_lt]; exact ⟨h0, h1, h2⟩
        exact (mem_listSlice_iff (by wr_omega) hgt.2).mpr ⟨t, ht1, ht2, ht_lt, rfl⟩
    have hnot_in_tl : (s0, s1, s2) ∉ scanKeys3 recs j := by
      intro hm; obtain ⟨t, ht1, ht2, h0, h1, h2, _⟩ := (ih_mem (s0, s1, s2)).mp hm
      exact hge_ne t ht1 ht2 ⟨h0, h1, h2⟩
    dsimp only [j] at ih_len ih_nd ih_mem ih_get hnot_in_tl
    refine ⟨by simp only [List.length_cons, ih_len], List.nodup_cons.mpr ⟨hnot_in_tl, ih_nd⟩, ?_, ?_⟩
    · intro k; simp only [List.mem_cons, ih_mem]
      constructor
      · rintro (rfl | ⟨t, ht1, ht2, hm⟩)
        · exact ⟨i, le_rfl, hi, rfl, rfl, rfl, hodd⟩
        · exact ⟨t, by wr_omega, ht2, hm⟩
      · rintro ⟨t, ht1, ht2, h0, h1, h2, h3⟩
        by_cases htj : t < j
        · left; have hrun := hgb.2.2.1 t ht1 htj; dsimp only [s0, s1, s2] at hrun
          exact Prod.ext (by dsimp only; wr_omega) (Prod.ext (by dsimp only; wr_omega) (by dsimp only; wr_omega))
        · right; exact ⟨t, by wr_omega, ht2, h0, h1, h2, h3⟩
    · intro idx hidx hidxk
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero]
        refine ⟨hcur hi hodd, rfl, ?_, ?_⟩
        · intro v; simp only [mkCell3, List.mem_append, List.mem_flatMap, List.mem_map]
          constructor
          · rintro (hp | ⟨_, ⟨r, hr, rfl⟩, hv⟩)
            · exact Or.inl hp
            · obtain ⟨hrm, h0, h1, h2, h3⟩ := (hslice_iff r).mp hr
              exact Or.inr ⟨r, hrm, h0, h1, h2, h3, hv⟩
          · rintro (hp | ⟨r, hrm, h0, h1, h2, h3, hv⟩)
            · exact Or.inl hp
            · exact Or.inr ⟨r.getD 3 0 / 2, ⟨r, (hslice_iff r).mpr ⟨hrm, h0, h1, h2, h3⟩, rfl⟩, hv⟩
        · intro e; simp only [mkCell3, List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
            obtain ⟨hrm, h0, h1, h2, h3⟩ := (hslice_iff r).mp hr
            exact ⟨r, hrm, h0, h1, h2, h3, he⟩
          · rintro ⟨r, hrm, h0, h1, h2, h3, he⟩
            exact ⟨r.getD 3 0 / 2, ⟨r, (hslice_iff r).mpr ⟨hrm, h0, h1, h2, h3⟩, rfl⟩, he⟩
      | succ idx' =>
        simp only [List.getElem_cons_succ]
        exact ih_get idx' (by simp at hidx; wr_omega) (by simp at hidxk; wr_omega)
  · -- Face record (`tag % 2 = 0`): updates `curZ := tag / 2`, advances `i + 1`.
      simp only [hodd, ↓reduceDIte]
      have hev : (recs.getD i []).getD 3 0 % 2 = 0 := by wr_omega
      have hcur_next : ∀ (hi1 : i + 1 < recs.length), (recs.getD (i + 1) []).getD 3 0 % 2 = 1 →
          ∃ rf ∈ recs, rf.getD 0 0 = (recs.getD (i + 1) []).getD 0 0 ∧
            rf.getD 1 0 = (recs.getD (i + 1) []).getD 1 0 ∧
            rf.getD 2 0 = (recs.getD (i + 1) []).getD 2 0 ∧
            rf.getD 3 0 = 2 * ((recs.getD i []).getD 3 0 / 2) := by
        intro hi1 hodd1
        obtain ⟨rf, hrf_m, hrf0, hrf1, hrf2, hrf_ev⟩ := hface_ex (recs[i + 1]'hi1) (List.getElem_mem hi1)
          (by rw [← List.getD_eq_getElem _ _ hi1]; exact hodd1)
        obtain ⟨tf, htf, hrf_eq⟩ := List.mem_iff_getElem.mp hrf_m
        have hrf_gd : recs.getD tf [] = rf := by rw [List.getD_eq_getElem _ _ htf, hrf_eq]
        have htf_le : tf ≤ i := by
          by_contra hgt; push Not at hgt
          by_cases hteq : tf = i + 1
          · subst hteq; rw [List.getD_eq_getElem _ _ hi1, hrf_eq] at hodd1; wr_omega
          · have hl := hlex (i + 1) tf (by wr_omega) htf; rw [hrf_gd, List.getD_eq_getElem _ _ hi1] at hl
            unfold Lex3 at hl
            rw [← List.getD_eq_getElem recs [] hi1] at hrf0 hrf1 hrf2
            rcases hl with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;>
              ((try rw [← List.getD_eq_getElem recs [] hi1] at h); wr_omega)
        have hsame_i : (recs.getD i []).getD 0 0 = (recs.getD (i + 1) []).getD 0 0 ∧
            (recs.getD i []).getD 1 0 = (recs.getD (i + 1) []).getD 1 0 ∧
            (recs.getD i []).getD 2 0 = (recs.getD (i + 1) []).getD 2 0 := by
          rw [← List.getD_eq_getElem recs [] hi1] at hrf0 hrf1 hrf2
          by_cases htfi : tf = i
          · subst htfi; rw [hrf_gd]; exact ⟨hrf0, hrf1, hrf2⟩
          · have hl1 := hlex tf i (by wr_omega) hi; have hl2 := hlex i (i + 1) (by wr_omega) hi1
            rw [hrf_gd] at hl1
            unfold Lex3 at hl1 hl2
            rcases hl1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩ <;>
            rcases hl2 with g1 | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, _⟩ <;>
              exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
        refine ⟨recs[i]'hi, List.getElem_mem hi, ?_, ?_, ?_, ?_⟩
        · rw [← List.getD_eq_getElem recs [] hi]; exact hsame_i.1
        · rw [← List.getD_eq_getElem recs [] hi]; exact hsame_i.2.1
        · rw [← List.getD_eq_getElem recs [] hi]; exact hsame_i.2.2
        · rw [← List.getD_eq_getElem recs [] hi]; wr_omega
      have hno_prev_next : ∀ t < i + 1, ∀ hi1 : i + 1 < recs.length, (recs.getD (i + 1) []).getD 3 0 % 2 = 1 →
          (recs.getD t []).getD 3 0 % 2 = 1 →
          ¬ ((recs.getD t []).getD 0 0 = (recs.getD (i + 1) []).getD 0 0 ∧
             (recs.getD t []).getD 1 0 = (recs.getD (i + 1) []).getD 1 0 ∧
             (recs.getD t []).getD 2 0 = (recs.getD (i + 1) []).getD 2 0) := by
        intro t ht hi1 _ hodd_t hsame
        by_cases hti : t = i
        · subst hti; wr_omega
        · have hl1 := hlex t i (by wr_omega) hi; have hl2 := hlex i (i + 1) (by wr_omega) hi1
          unfold Lex3 at hl1 hl2
          rcases hl1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> wr_omega
      obtain ⟨ih_len, ih_nd, ih_mem, ih_get⟩ :=
        scanCells3_char hpw hface_ex (i + 1) ((recs.getD i []).getD 3 0 / 2) (by wr_omega) hcur_next hno_prev_next
      refine ⟨ih_len, ih_nd, fun k => ?_, ih_get⟩
      rw [ih_mem]
      constructor
      · rintro ⟨t, ht1, ht2, hm⟩; exact ⟨t, by wr_omega, ht2, hm⟩
      · rintro ⟨t, ht1, ht2, h0, h1, h2, h3⟩
        by_cases hti : t = i
        · subst hti; wr_omega
        · exact ⟨t, by wr_omega, ht2, h0, h1, h2, h3⟩
termination_by recs.length - i

/-- Full characterization of `scanCells2` paired with `scanKeys2`. -/
private theorem scanCells2_char {origV origE : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} (hpw : recs.Pairwise Lex2)
    (hdart_ex : ∀ r ∈ recs, r.getD 2 0 % 3 ≠ 0 →
      ∃ rd ∈ recs, rd.getD 0 0 = r.getD 0 0 ∧ rd.getD 1 0 = r.getD 1 0 ∧ rd.getD 2 0 % 3 = 0)
    (i curD : ℕ) (hi_le : i ≤ recs.length)
    (hcur : ∀ (_hi : i < recs.length), (recs.getD i []).getD 2 0 % 3 ≠ 0 →
      ∃ rd ∈ recs, rd.getD 0 0 = (recs.getD i []).getD 0 0 ∧
        rd.getD 1 0 = (recs.getD i []).getD 1 0 ∧ rd.getD 2 0 = 3 * curD)
    (hno_prev : ∀ t < i, ∀ _hi : i < recs.length, (recs.getD i []).getD 2 0 % 3 ≠ 0 →
      ¬ ((recs.getD t []).getD 0 0 = (recs.getD i []).getD 0 0 ∧
         (recs.getD t []).getD 1 0 = (recs.getD i []).getD 1 0 ∧
         (recs.getD t []).getD 2 0 % 3 = (recs.getD i []).getD 2 0 % 3)) :
    let out := scanCells2 origV origE V E recs i curD
    let ks := scanKeys2 recs i
    out.length = ks.length ∧ ks.Nodup ∧
    (∀ k, k ∈ ks ↔ k.2.2 ≠ 0 ∧ ∃ t, i ≤ t ∧ t < recs.length ∧
      (recs.getD t []).getD 0 0 = k.1 ∧ (recs.getD t []).getD 1 0 = k.2.1 ∧
      (recs.getD t []).getD 2 0 % 3 = k.2.2) ∧
    ∀ (idx : ℕ) (hidx : idx < out.length) (hidxk : idx < ks.length),
      let k := ks[idx]'hidxk
      let p := out[idx]'hidx
      (k.2.2 = 1 ∨ k.2.2 = 2) ∧
      (∃ rd ∈ recs, rd.getD 0 0 = k.1 ∧ rd.getD 1 0 = k.2.1 ∧ rd.getD 2 0 = 3 * p.2) ∧
      let ps := [origV.getD k.1 0, origV.getD k.2.1 0]
      p.1.ports = ps ∧
      (k.2.2 = 1 →
        (∀ v, v ∈ p.1.verts ↔ v ∈ ps ∨ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧
          r.getD 2 0 % 3 = 1 ∧ v ∈ V (r.getD 2 0 / 3)) ∧
        (∀ e, e ∈ p.1.edges ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧
          r.getD 2 0 % 3 = 1 ∧ e ∈ E (r.getD 2 0 / 3))) ∧
      (k.2.2 = 2 →
        p.1.verts = ps ∧
        (∀ e, e ∈ p.1.edges ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧
          r.getD 2 0 % 3 = 2 ∧ e = origE.getD (r.getD 2 0 / 3) 0)) := by
  have hpw_idx := List.pairwise_iff_getElem.mp hpw
  have hlex : ∀ t₁ t₂, t₁ < t₂ → t₂ < recs.length → Lex2 (recs.getD t₁ []) (recs.getD t₂ []) := fun t₁ t₂ h12 h2 => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ h2]; exact hpw_idx t₁ t₂ (by wr_omega) h2 h12
  unfold scanCells2 scanKeys2
  by_cases hi : i < recs.length
  swap
  · simp only [hi, ↓reduceDIte]
    exact ⟨rfl, List.nodup_nil, fun k => ⟨by simp, fun ⟨_, t, h1, h2, _⟩ => by wr_omega⟩,
      fun _ hidx _ => by simp at hidx⟩
  simp only [hi, ↓reduceDIte]
  by_cases h0 : (recs.getD i []).getD 2 0 % 3 = 0
  · simp only [h0, ↓reduceIte] -- Dart record (`tag % 3 = 0`): updates `curD := tag / 3`, advances `i + 1`.
    have hcur_next : ∀ (hi1 : i + 1 < recs.length), (recs.getD (i + 1) []).getD 2 0 % 3 ≠ 0 →
        ∃ rd ∈ recs, rd.getD 0 0 = (recs.getD (i + 1) []).getD 0 0 ∧
          rd.getD 1 0 = (recs.getD (i + 1) []).getD 1 0 ∧
          rd.getD 2 0 = 3 * ((recs.getD i []).getD 2 0 / 3) := by
      intro hi1 hne1
      obtain ⟨rd, hrd_m, hrd0, hrd1, hrd_z⟩ := hdart_ex (recs[i + 1]'hi1) (List.getElem_mem hi1)
        (by rw [← List.getD_eq_getElem _ _ hi1]; exact hne1)
      obtain ⟨td, htd, hrd_eq⟩ := List.mem_iff_getElem.mp hrd_m
      have hrd_gd : recs.getD td [] = rd := by rw [List.getD_eq_getElem _ _ htd, hrd_eq]
      have htd_le : td ≤ i := by
        by_contra hgt; push Not at hgt
        by_cases hteq : td = i + 1
        · subst hteq; rw [List.getD_eq_getElem _ _ hi1, hrd_eq] at hne1; wr_omega
        · have hl := hlex (i + 1) td (by wr_omega) htd; rw [hrd_gd, List.getD_eq_getElem _ _ hi1] at hl
          unfold Lex2 at hl
          rw [← List.getD_eq_getElem recs [] hi1] at hrd0 hrd1
          rcases hl with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> ((try rw [← List.getD_eq_getElem recs [] hi1] at h); wr_omega)
      have hsame_i : (recs.getD i []).getD 0 0 = (recs.getD (i + 1) []).getD 0 0 ∧
          (recs.getD i []).getD 1 0 = (recs.getD (i + 1) []).getD 1 0 := by
        rw [← List.getD_eq_getElem recs [] hi1] at hrd0 hrd1
        by_cases htdi : td = i
        · subst htdi; rw [hrd_gd]; exact ⟨hrd0, hrd1⟩
        · have hl1 := hlex td i (by wr_omega) hi; have hl2 := hlex i (i + 1) (by wr_omega) hi1
          rw [hrd_gd] at hl1
          unfold Lex2 at hl1 hl2
          rcases hl1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;>
          rcases hl2 with g1 | ⟨g1, g2⟩ | ⟨g1, g2, _⟩ <;>
            exact ⟨by wr_omega, by wr_omega⟩
      refine ⟨recs[i]'hi, List.getElem_mem hi, ?_, ?_, ?_⟩
      · rw [← List.getD_eq_getElem recs [] hi]; exact hsame_i.1
      · rw [← List.getD_eq_getElem recs [] hi]; exact hsame_i.2
      · rw [← List.getD_eq_getElem recs [] hi]; wr_omega
    have hno_prev_next : ∀ t < i + 1, ∀ hi1 : i + 1 < recs.length, (recs.getD (i + 1) []).getD 2 0 % 3 ≠ 0 →
        ¬ ((recs.getD t []).getD 0 0 = (recs.getD (i + 1) []).getD 0 0 ∧
           (recs.getD t []).getD 1 0 = (recs.getD (i + 1) []).getD 1 0 ∧
           (recs.getD t []).getD 2 0 % 3 = (recs.getD (i + 1) []).getD 2 0 % 3) := by
      intro t ht hi1 hne1 hsame
      by_cases hti : t = i
      · subst hti; wr_omega
      · have hl1 := hlex t i (by wr_omega) hi; have hl2 := hlex i (i + 1) (by wr_omega) hi1
        unfold Lex2 at hl1 hl2; rcases hl1 with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> wr_omega
    obtain ⟨ih_len, ih_nd, ih_mem, ih_get⟩ :=
      scanCells2_char hpw hdart_ex (i + 1) ((recs.getD i []).getD 2 0 / 3) (by wr_omega) hcur_next hno_prev_next
    refine ⟨ih_len, ih_nd, fun k => ?_, ih_get⟩
    rw [ih_mem]
    constructor
    · rintro ⟨hk0, t, ht1, ht2, hm⟩; exact ⟨hk0, t, by wr_omega, ht2, hm⟩
    · rintro ⟨hk0, t, ht1, ht2, h1, h2, h3⟩
      by_cases hti : t = i
      · subst hti; exact absurd (h3.symm.trans h0) hk0
      · exact ⟨hk0, t, by wr_omega, ht2, h1, h2, h3⟩
  · simp only [h0, ↓reduceIte] -- Non-dart run `[i, j)` of `(a, b, kd)` with `kd ∈ {1, 2}`!
    wr_set j := runEnd2 recs i
    have hgt := runEnd2_gt hi
    have hgb := runEnd2_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0)
      ((recs.getD i []).getD 2 0 % 3) i (by wr_omega)
    wr_set a := (recs.getD i []).getD 0 0
    wr_set b := (recs.getD i []).getD 1 0
    wr_set kd := (recs.getD i []).getD 2 0 % 3
    have hj_def : runEnd2.go recs a b kd i = j := rfl
    rw [hj_def] at hgb
    have hge_ne : ∀ t, j ≤ t → t < recs.length →
        ¬ ((recs.getD t []).getD 0 0 = a ∧ (recs.getD t []).getD 1 0 = b ∧
           (recs.getD t []).getD 2 0 % 3 = kd) := by
      intro t ht1 ht2 hsame
      rcases hgb.2.2.2 with hjeq | hjne
      · wr_omega
      · have hjlt : j < recs.length := by wr_omega
        have hli := hlex i j hgt.1 hjlt
        by_cases htj : t = j
        · subst htj; exact hjne hsame
        · have hljt := hlex j t (by wr_omega) ht2
          unfold Lex2 at hli hljt; rcases hsame with ⟨ha, hb, hk⟩
          exact hjne ⟨by wr_omega, by wr_omega, by wr_omega⟩
    have hcur_next : ∀ (hj : j < recs.length), (recs.getD j []).getD 2 0 % 3 ≠ 0 →
        ∃ rd ∈ recs, rd.getD 0 0 = (recs.getD j []).getD 0 0 ∧
          rd.getD 1 0 = (recs.getD j []).getD 1 0 ∧ rd.getD 2 0 = 3 * curD := by
      intro hj hne_j
      -- Either `recs[j]` has the SAME `(a, b)` (e.g. `kd = 1` followed by `kd' = 2`), so `curD` STILL matches!
      -- Or `recs[j]` has a DIFFERENT `(a', b')`, which is IMPOSSIBLE because its dart record `rd` would have to lie in `(i, j)`!
      by_cases hsame_ab : (recs.getD j []).getD 0 0 = a ∧ (recs.getD j []).getD 1 0 = b
      · obtain ⟨rd, hrd_m, hrd0, hrd1, hrd_t⟩ := hcur hi h0
        exact ⟨rd, hrd_m, by wr_omega, by wr_omega, hrd_t⟩
      · exfalso
        obtain ⟨rd, hrd_m, hrd0, hrd1, hrd_z⟩ := hdart_ex (recs[j]'hj) (List.getElem_mem hj)
          (by rw [← List.getD_eq_getElem _ _ hj]; exact hne_j)
        obtain ⟨td, htd, hrd_eq⟩ := List.mem_iff_getElem.mp hrd_m
        have hrd_gd : recs.getD td [] = rd := by rw [List.getD_eq_getElem _ _ htd, hrd_eq]
        have htd_lt : td < j := by
          by_contra hge; push Not at hge
          by_cases hteq : td = j
          · subst hteq; rw [List.getD_eq_getElem _ _ hj, hrd_eq] at hne_j; wr_omega
          · have hl := hlex j td (by wr_omega) htd; rw [hrd_gd, List.getD_eq_getElem _ _ hj] at hl
            unfold Lex2 at hl
            rw [← List.getD_eq_getElem recs [] hj] at hrd0 hrd1
            rcases hl with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> ((try rw [← List.getD_eq_getElem recs [] hj] at h); wr_omega)
        have hli := hlex i j hgt.1 hj
        by_cases hti : td < i
        · have hlti := hlex td i hti hi; rw [hrd_gd] at hlti
          rw [← List.getD_eq_getElem recs [] hj] at hrd0 hrd1
          unfold Lex2 at hli hlti; apply hsame_ab
          rcases hlti with h1 | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;>
          rcases hli with g1 | ⟨g1, g2⟩ | ⟨g1, g2, _⟩ <;>
            exact ⟨by wr_omega, by wr_omega⟩
        · have hrun := hgb.2.2.1 td (by wr_omega) htd_lt; rw [hrd_gd] at hrun
          exact absurd (hrun.2.2.symm.trans hrd_z) h0
    have hno_prev_next : ∀ t < j, ∀ hj : j < recs.length, (recs.getD j []).getD 2 0 % 3 ≠ 0 →
        ¬ ((recs.getD t []).getD 0 0 = (recs.getD j []).getD 0 0 ∧
           (recs.getD t []).getD 1 0 = (recs.getD j []).getD 1 0 ∧
           (recs.getD t []).getD 2 0 % 3 = (recs.getD j []).getD 2 0 % 3) := by
      intro t ht hj _ hsame
      have hne_j := hge_ne j le_rfl hj
      by_cases hti : t < i
      · have hlti := hlex t i hti hi; have hlij := hlex i j hgt.1 hj
        unfold Lex2 at hlti hlij; apply hne_j; exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · have hrun := hgb.2.2.1 t (by wr_omega) ht; apply hne_j; exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
    have _ : recs.length - j < recs.length - i := by wr_omega
    obtain ⟨ih_len, ih_nd, ih_mem, ih_get⟩ :=
      scanCells2_char (origV := origV) (origE := origE) (V := V) (E := E) hpw hdart_ex j curD hgt.2 hcur_next hno_prev_next
    have hslice_iff : ∀ r, r ∈ listSlice recs i j ↔
        r ∈ recs ∧ r.getD 0 0 = a ∧ r.getD 1 0 = b ∧ r.getD 2 0 % 3 = kd := by
      intro r; constructor
      · intro hr
        obtain ⟨t, ht1, ht2, ht_lt, rfl⟩ := (mem_listSlice_iff (by wr_omega) hgt.2).mp hr
        have hmt := hgb.2.2.1 t ht1 ht2; rw [List.getD_eq_getElem _ _ ht_lt] at hmt
        exact ⟨List.getElem_mem ht_lt, hmt⟩
      · rintro ⟨hrm, h1, h2, h3⟩
        obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hrm
        have ht1 : i ≤ t := by
          by_contra hlt; push Not at hlt
          apply hno_prev t hlt hi h0; rw [List.getD_eq_getElem _ _ ht_lt]; exact ⟨h1, h2, h3⟩
        have ht2 : t < j := by
          by_contra hge; push Not at hge
          apply hge_ne t hge ht_lt; rw [List.getD_eq_getElem _ _ ht_lt]; exact ⟨h1, h2, h3⟩
        exact (mem_listSlice_iff (by wr_omega) hgt.2).mpr ⟨t, ht1, ht2, ht_lt, rfl⟩
    have hnot_in_tl : (a, b, kd) ∉ scanKeys2 recs j := by
      intro hm; obtain ⟨_, t, ht1, ht2, h1, h2, h3⟩ := (ih_mem (a, b, kd)).mp hm
      exact hge_ne t ht1 ht2 ⟨h1, h2, h3⟩
    dsimp only [j] at ih_len ih_nd ih_mem ih_get hnot_in_tl
    refine ⟨by simp only [List.length_cons, ih_len], List.nodup_cons.mpr ⟨hnot_in_tl, ih_nd⟩, ?_, ?_⟩
    · intro k; simp only [List.mem_cons, ih_mem]
      constructor
      · rintro (rfl | ⟨hk0, t, ht1, ht2, hm⟩)
        · exact ⟨h0, i, le_rfl, hi, rfl, rfl, rfl⟩
        · exact ⟨hk0, t, by wr_omega, ht2, hm⟩
      · rintro ⟨hk0, t, ht1, ht2, h1, h2, h3⟩
        by_cases htj : t < j
        · left; have hrun := hgb.2.2.1 t ht1 htj; dsimp only [a, b, kd] at hrun
          exact Prod.ext (by dsimp only; wr_omega) (Prod.ext (by dsimp only; wr_omega) (by dsimp only; wr_omega))
        · right; exact ⟨hk0, t, by wr_omega, ht2, h1, h2, h3⟩
    · intro idx hidx hidxk
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hkd12 : kd = 1 ∨ kd = 2 := by
          have hlt3 : kd < 3 := Nat.mod_lt _ (by decide)
          rcases Nat.eq_zero_or_pos kd with h | h
          · exact absurd h h0
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt3) with h1 | h2
            · left; exact Nat.le_antisymm (Nat.le_of_lt_succ h1) h
            · exact Or.inr h2
        refine ⟨hkd12, hcur hi h0, by unfold mkCell2; dsimp only; split_ifs <;> rfl, ?_, ?_⟩
        · intro hkd1
          change kd = 1 at hkd1
          have hmk : mkCell2 origV origE V E recs i j =
              { ports := [origV.getD a 0, origV.getD b 0],
                verts := [origV.getD a 0, origV.getD b 0] ++
                  ((listSlice recs i j).map fun r => r.getD 2 0 / 3).flatMap V,
                edges := ((listSlice recs i j).map fun r => r.getD 2 0 / 3).flatMap E,
                face := 0 } := by unfold mkCell2; dsimp only; rw [ite_pos' hkd1]
          rw [hmk]; constructor
          · intro v; simp only [List.mem_append, List.mem_flatMap, List.mem_map]
            constructor
            · rintro (hp | ⟨_, ⟨r, hr, rfl⟩, hv⟩)
              · exact Or.inl hp
              · obtain ⟨hrm, h1, h2, h3⟩ := (hslice_iff r).mp hr
                exact Or.inr ⟨r, hrm, h1, h2, h3.trans hkd1, hv⟩
            · rintro (hp | ⟨r, hrm, h1, h2, h3, hv⟩)
              · exact Or.inl hp
              · exact Or.inr ⟨r.getD 2 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2, h3.trans hkd1.symm⟩, rfl⟩, hv⟩
          · intro e; simp only [List.mem_flatMap, List.mem_map]
            constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
              obtain ⟨hrm, h1, h2, h3⟩ := (hslice_iff r).mp hr
              exact ⟨r, hrm, h1, h2, h3.trans hkd1, he⟩
            · rintro ⟨r, hrm, h1, h2, h3, he⟩
              exact ⟨r.getD 2 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2, h3.trans hkd1.symm⟩, rfl⟩, he⟩
        · intro hkd2
          change kd = 2 at hkd2
          have hmk : mkCell2 origV origE V E recs i j =
              { ports := [origV.getD a 0, origV.getD b 0],
                verts := [origV.getD a 0, origV.getD b 0],
                edges := ((listSlice recs i j).map fun r => r.getD 2 0 / 3).map fun e => origE.getD e 0,
                face := 0 } := by unfold mkCell2; dsimp only; rw [ite_neg' (show kd ≠ 1 by rw [hkd2]; decide)]
          rw [hmk]; refine ⟨rfl, fun e => ?_⟩
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
            obtain ⟨hrm, h1, h2, h3⟩ := (hslice_iff r).mp hr
            exact ⟨r, hrm, h1, h2, h3.trans hkd2, rfl⟩
          · rintro ⟨r, hrm, h1, h2, h3, rfl⟩
            exact ⟨r.getD 2 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2, h3.trans hkd2.symm⟩, rfl⟩, rfl⟩
      | succ idx' =>
        simp only [List.getElem_cons_succ]
        exact ih_get idx' (by simp at hidx; wr_omega) (by simp at hidxk; wr_omega)
termination_by recs.length - i

/-- Full characterization of `scanCells10` paired with `scanKeys10`. -/
private theorem scanCells10_char {origV origE : List ℕ} {V E : ℕ → List ℕ}
    {recs : List (List ℕ)} (hpw : recs.Pairwise Lex10)
    (i : ℕ) (hi_le : i ≤ recs.length)
    (hno_prev : ∀ t < i, ∀ _hi : i < recs.length,
      ¬ ((recs.getD t []).getD 0 0 = (recs.getD i []).getD 0 0 ∧
         (recs.getD t []).getD 1 0 % 3 = (recs.getD i []).getD 1 0 % 3)) :
    let out := scanCells10 origV origE V E recs i
    let ks := scanKeys10 recs i
    out.length = ks.length ∧ ks.Nodup ∧
    (∀ k, k ∈ ks ↔ ∃ t, i ≤ t ∧ t < recs.length ∧
      (recs.getD t []).getD 0 0 = k.1 ∧ (recs.getD t []).getD 1 0 % 3 = k.2) ∧
    ∀ (idx : ℕ) (hidx : idx < out.length) (hidxk : idx < ks.length),
      let k := ks[idx]'hidxk
      let p := out[idx]'hidx
      p.2 = k.1 ∧
      (k.2 = 0 →
        p.1.ports = [] ∧
        (∀ v, v ∈ p.1.verts ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 0 ∧ v ∈ V (r.getD 1 0 / 3)) ∧
        (∀ e, e ∈ p.1.edges ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 0 ∧ e ∈ E (r.getD 1 0 / 3))) ∧
      (k.2 = 1 →
        p.1.ports = [origV.getD k.1 0] ∧
        (∀ v, v ∈ p.1.verts ↔ v = origV.getD k.1 0 ∨
          ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 1 ∧ v ∈ V (r.getD 1 0 / 3)) ∧
        (∀ e, e ∈ p.1.edges ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 1 ∧ e ∈ E (r.getD 1 0 / 3))) ∧
      (k.2 = 2 →
        p.1.ports = [origV.getD k.1 0] ∧ p.1.verts = [origV.getD k.1 0] ∧
        (∀ e, e ∈ p.1.edges ↔ ∃ r ∈ recs, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 2 ∧
          e = origE.getD (r.getD 1 0 / 3) 0)) := by
  have hpw_idx := List.pairwise_iff_getElem.mp hpw
  have hlex : ∀ t₁ t₂, t₁ < t₂ → t₂ < recs.length → Lex10 (recs.getD t₁ []) (recs.getD t₂ []) := fun t₁ t₂ h12 h2 => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ h2]; exact hpw_idx t₁ t₂ (by wr_omega) h2 h12
  unfold scanCells10 scanKeys10
  by_cases hi : i < recs.length
  · simp only [hi, ↓reduceDIte]
    wr_set j := runEnd10 recs i
    have hgt := runEnd10_gt hi
    have hgb := runEnd10_go_bounds recs ((recs.getD i []).getD 0 0) ((recs.getD i []).getD 1 0 % 3) i (by wr_omega)
    wr_set u := (recs.getD i []).getD 0 0
    wr_set kd := (recs.getD i []).getD 1 0 % 3
    have hj_def : runEnd10.go recs u kd i = j := rfl
    rw [hj_def] at hgb
    have hge_ne : ∀ t, j ≤ t → t < recs.length →
        ¬ ((recs.getD t []).getD 0 0 = u ∧ (recs.getD t []).getD 1 0 % 3 = kd) := by
      intro t ht1 ht2 hsame
      rcases hgb.2.2.2 with hjeq | hjne
      · wr_omega
      · have hjlt : j < recs.length := by wr_omega
        have hli := hlex i j hgt.1 hjlt
        by_cases htj : t = j
        · subst htj; exact hjne hsame
        · have hljt := hlex j t (by wr_omega) ht2
          unfold Lex10 at hli hljt; rcases hsame with ⟨hu, hk⟩
          exact hjne ⟨by wr_omega, by wr_omega⟩
    have hno_prev_next : ∀ t < j, ∀ hj : j < recs.length,
        ¬ ((recs.getD t []).getD 0 0 = (recs.getD j []).getD 0 0 ∧
           (recs.getD t []).getD 1 0 % 3 = (recs.getD j []).getD 1 0 % 3) := by
      intro t ht hj hsame
      have hne_j := hge_ne j le_rfl hj
      by_cases hti : t < i
      · have hlti := hlex t i hti hi; have hlij := hlex i j hgt.1 hj
        unfold Lex10 at hlti hlij; apply hne_j; exact ⟨by wr_omega, by wr_omega⟩
      · have hrun := hgb.2.2.1 t (by wr_omega) ht; apply hne_j; exact ⟨by wr_omega, by wr_omega⟩
    have _ : recs.length - j < recs.length - i := by wr_omega
    obtain ⟨ih_len, ih_nd, ih_mem, ih_get⟩ :=
      scanCells10_char (origV := origV) (origE := origE) (V := V) (E := E) hpw j hgt.2 hno_prev_next
    have hslice_iff : ∀ r, r ∈ listSlice recs i j ↔
        r ∈ recs ∧ r.getD 0 0 = u ∧ r.getD 1 0 % 3 = kd := by
      intro r; constructor
      · intro hr
        obtain ⟨t, ht1, ht2, ht_lt, rfl⟩ := (mem_listSlice_iff (by wr_omega) hgt.2).mp hr
        have hmt := hgb.2.2.1 t ht1 ht2; rw [List.getD_eq_getElem _ _ ht_lt] at hmt
        exact ⟨List.getElem_mem ht_lt, hmt⟩
      · rintro ⟨hrm, h1, h2⟩
        obtain ⟨t, ht_lt, rfl⟩ := List.mem_iff_getElem.mp hrm
        have ht1 : i ≤ t := by
          by_contra hlt; push Not at hlt
          apply hno_prev t hlt hi; rw [List.getD_eq_getElem _ _ ht_lt]; exact ⟨h1, h2⟩
        have ht2 : t < j := by
          by_contra hge; push Not at hge
          apply hge_ne t hge ht_lt; rw [List.getD_eq_getElem _ _ ht_lt]; exact ⟨h1, h2⟩
        exact (mem_listSlice_iff (by wr_omega) hgt.2).mpr ⟨t, ht1, ht2, ht_lt, rfl⟩
    have hnot_in_tl : (u, kd) ∉ scanKeys10 recs j := by
      intro hm; obtain ⟨t, ht1, ht2, h1, h2⟩ := (ih_mem (u, kd)).mp hm
      exact hge_ne t ht1 ht2 ⟨h1, h2⟩
    dsimp only [j] at ih_len ih_nd ih_mem ih_get hnot_in_tl
    refine ⟨by simp only [List.length_cons, ih_len], List.nodup_cons.mpr ⟨hnot_in_tl, ih_nd⟩, ?_, ?_⟩
    · intro k; simp only [List.mem_cons, ih_mem]
      constructor
      · rintro (rfl | ⟨t, ht1, ht2, hm⟩)
        · exact ⟨i, le_rfl, hi, rfl, rfl⟩
        · exact ⟨t, by wr_omega, ht2, hm⟩
      · rintro ⟨t, ht1, ht2, h1, h2⟩
        by_cases htj : t < j
        · left; have hrun := hgb.2.2.1 t ht1 htj; dsimp only [u, kd] at hrun
          exact Prod.ext (by wr_omega) (by wr_omega)
        · right; exact ⟨t, by wr_omega, ht2, h1, h2⟩
    · intro idx hidx hidxk
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero]
        refine ⟨trivial, ?_, ?_, ?_⟩
        · intro hkd0
          change kd = 0 at hkd0
          have hmk : mkCell10 origV origE V E recs i j =
              { ports := [],
                verts := ((listSlice recs i j).map fun r => r.getD 1 0 / 3).flatMap V,
                edges := ((listSlice recs i j).map fun r => r.getD 1 0 / 3).flatMap E,
                face := 0 } := by unfold mkCell10; dsimp only; rw [ite_pos' hkd0]
          rw [hmk]; refine ⟨rfl, ?_, ?_⟩
          · intro v; simp only [List.mem_flatMap, List.mem_map]
            constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, hv⟩
              obtain ⟨hrm, h1, h2⟩ := (hslice_iff r).mp hr; exact ⟨r, hrm, h1, h2.trans hkd0, hv⟩
            · rintro ⟨r, hrm, h1, h2, hv⟩
              exact ⟨r.getD 1 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2.trans hkd0.symm⟩, rfl⟩, hv⟩
          · intro e; simp only [List.mem_flatMap, List.mem_map]
            constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
              obtain ⟨hrm, h1, h2⟩ := (hslice_iff r).mp hr; exact ⟨r, hrm, h1, h2.trans hkd0, he⟩
            · rintro ⟨r, hrm, h1, h2, he⟩
              exact ⟨r.getD 1 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2.trans hkd0.symm⟩, rfl⟩, he⟩
        · intro hkd1
          change kd = 1 at hkd1
          have hmk : mkCell10 origV origE V E recs i j =
              { ports := [origV.getD u 0],
                verts := [origV.getD u 0] ++ ((listSlice recs i j).map fun r => r.getD 1 0 / 3).flatMap V,
                edges := ((listSlice recs i j).map fun r => r.getD 1 0 / 3).flatMap E,
                face := 0 } := by
            unfold mkCell10; dsimp only; rw [ite_neg' (show kd ≠ 0 by rw [hkd1]; decide), ite_pos' hkd1]
          rw [hmk]; refine ⟨rfl, ?_, ?_⟩
          · intro v; simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map]
            constructor
            · rintro (rfl | ⟨_, ⟨r, hr, rfl⟩, hv⟩)
              · exact Or.inl rfl
              · obtain ⟨hrm, h1, h2⟩ := (hslice_iff r).mp hr; exact Or.inr ⟨r, hrm, h1, h2.trans hkd1, hv⟩
            · rintro (rfl | ⟨r, hrm, h1, h2, hv⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨r.getD 1 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2.trans hkd1.symm⟩, rfl⟩, hv⟩
          · intro e; simp only [List.mem_flatMap, List.mem_map]
            constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
              obtain ⟨hrm, h1, h2⟩ := (hslice_iff r).mp hr; exact ⟨r, hrm, h1, h2.trans hkd1, he⟩
            · rintro ⟨r, hrm, h1, h2, he⟩
              exact ⟨r.getD 1 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2.trans hkd1.symm⟩, rfl⟩, he⟩
        · intro hkd2
          change kd = 2 at hkd2
          have hmk : mkCell10 origV origE V E recs i j =
              { ports := [origV.getD u 0],
                verts := [origV.getD u 0],
                edges := ((listSlice recs i j).map fun r => r.getD 1 0 / 3).map fun e => origE.getD e 0,
                face := 0 } := by
            unfold mkCell10; dsimp only
            rw [ite_neg' (show kd ≠ 0 by rw [hkd2]; decide), ite_neg' (show kd ≠ 1 by rw [hkd2]; decide)]
          rw [hmk]; refine ⟨rfl, rfl, fun e => ?_⟩
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
            obtain ⟨hrm, h1, h2⟩ := (hslice_iff r).mp hr; exact ⟨r, hrm, h1, h2.trans hkd2, rfl⟩
          · rintro ⟨r, hrm, h1, h2, rfl⟩
            exact ⟨r.getD 1 0 / 3, ⟨r, (hslice_iff r).mpr ⟨hrm, h1, h2.trans hkd2.symm⟩, rfl⟩, rfl⟩
      | succ idx' =>
        simp only [List.getElem_cons_succ]
        exact ih_get idx' (by simp at hidx; wr_omega) (by simp at hidxk; wr_omega)
  · simp only [hi, ↓reduceDIte]
    refine ⟨rfl, List.nodup_nil, fun k => ⟨by simp, fun ⟨t, h1, h2, _⟩ => by wr_omega⟩,
      fun _ hidx _ => by simp at hidx⟩
termination_by recs.length - i

/-! ## Section 5: Connecting `Wram.IsCompOff`, `subGraph`, and `omittedCompNbrs` -/

theorem omittedCompNbrs_eq_N_toFinset {G : Graph} (hG : G.IsValid) {B : Finset ℕ}
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (B : Set ℕ) numC L N)
    {w : ℕ} (hw : w < G.n) (hwB : w ∉ B) :
    omittedCompNbrs G B w = (N (L.getD w 0)).toFinset := by
  obtain ⟨_, _, _, hLnotX, hLreach, _, _, hN⟩ := hComp
  have hc : L.getD w 0 < numC := hLnotX w hw hwB
  ext x
  rw [mem_omittedCompNbrs_iff ⟨hw, hwB⟩, List.mem_toFinset, (hN (L.getD w 0) hc).2 x]
  constructor
  · rintro ⟨hxB, u, ⟨hu, huB⟩, hreach, hux⟩
    have hx_lt : x < G.n := by
      rcases hux with ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hG e he).2
      · exact (hG e he).1
    have hLu : L.getD u 0 = L.getD w 0 := (hLreach u hu huB w hw hwB).mpr hreach.symm
    exact ⟨hx_lt, hxB, u, hu, huB, hLu, hux⟩
  · rintro ⟨_, hxB, u, hu, huB, hLu, hux⟩
    exact ⟨hxB, u, ⟨hu, huB⟩, (hLreach w hw hwB u hu huB).mp hLu.symm, hux⟩

theorem sort3_eq_iff_toFinset {a b c x y z : ℕ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    sort3 a b c = sort3 x y z ↔ ({a, b, c} : Finset ℕ) = {x, y, z} := by
  obtain ⟨a0, a1, a2, ha_eq, ha01, ha12, ha_set⟩ := sort3_spec a b c
  obtain ⟨x0, x1, x2, hx_eq, hx01, hx12, hx_set⟩ := sort3_spec x y z
  rw [ha_eq, hx_eq]
  have ha_card : ({a0, a1, a2} : Finset ℕ).card = 3 := by
    rw [ha_set, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hx_card : ({x0, x1, x2} : Finset ℕ).card = 3 := by
    rw [hx_set, Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have ha_lt01 : a0 < a1 := by
    by_contra h; have heq : a0 = a1 := by wr_omega
    subst heq; have hle : ({a0, a0, a2} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_idem]; exact (Finset.card_insert_le ..).trans (by simp)
    wr_omega
  have ha_lt12 : a1 < a2 := by
    by_contra h; have heq : a1 = a2 := by wr_omega
    subst heq; have hle : ({a0, a1, a1} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
    wr_omega
  have hx_lt01 : x0 < x1 := by
    by_contra h; have heq : x0 = x1 := by wr_omega
    subst heq; have hle : ({x0, x0, x2} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_idem]; exact (Finset.card_insert_le ..).trans (by simp)
    wr_omega
  have hx_lt12 : x1 < x2 := by
    by_contra h; have heq : x1 = x2 := by wr_omega
    subst heq; have hle : ({x0, x1, x1} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
    wr_omega
  constructor
  · intro heq; injection heq with h0 htl; injection htl with h1 htl; injection htl with h2 _
    rw [← ha_set, ← hx_set, h0, h1, h2]
  · intro hset
    have hset' : ({a0, a1, a2} : Finset ℕ) = {x0, x1, x2} := ha_set.trans (hset.trans hx_set.symm)
    have ha0m : a0 ∈ ({x0, x1, x2} : Finset ℕ) := hset' ▸ by simp
    have ha1m : a1 ∈ ({x0, x1, x2} : Finset ℕ) := hset' ▸ by simp
    have ha2m : a2 ∈ ({x0, x1, x2} : Finset ℕ) := hset' ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha0m ha1m ha2m
    rcases ha0m with rfl | rfl | rfl <;> rcases ha1m with rfl | rfl | rfl <;>
      rcases ha2m with rfl | rfl | rfl <;> first | rfl | wr_omega

private theorem sort3_eq_triple {s0 s1 s2 a b c : ℕ} :
    sort3 a b c = [s0, s1, s2] ↔
      (sort3 a b c).getD 0 0 = s0 ∧ (sort3 a b c).getD 1 0 = s1 ∧ (sort3 a b c).getD 2 0 = s2 := by
  have hl := length_sort3 a b c
  cases h : sort3 a b c with
  | nil => simp [h] at hl
  | cons x0 l1 =>
    cases l1 with
    | nil => simp [h] at hl
    | cons x1 l2 =>
      cases l2 with
      | nil => simp [h] at hl
      | cons x2 l3 =>
        cases l3 with
        | nil => simp
        | cons _ _ => simp [h] at hl

theorem sort3_self {a b c : ℕ} (h01 : a ≤ b) (h12 : b ≤ c) :
    sort3 a b c = [a, b, c] := by
  unfold sort3; dsimp only; split_ifs <;> first | rfl | wr_omega

private theorem sort3_eq_of_set_eq {a b c s0 s1 s2 : ℕ} (h01 : s0 ≤ s1) (h12 : s1 ≤ s2)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hset : ({a, b, c} : Finset ℕ) = {s0, s1, s2}) :
    sort3 a b c = [s0, s1, s2] := by
  have hcard : ({s0, s1, s2} : Finset ℕ).card = 3 := by
    rw [← hset, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hs01 : s0 ≠ s1 := by
    intro h; subst h
    have : ({s0, s0, s2} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_idem]; exact (Finset.card_insert_le ..).trans (by simp)
    wr_omega
  have hs12 : s1 ≠ s2 := by
    intro h; subst h
    have : ({s0, s1, s1} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
    wr_omega
  have hs20 : s2 ≠ s0 := by wr_omega
  rw [← sort3_self h01 h12]
  exact (sort3_eq_iff_toFinset hab hbc hca hs01 hs12 hs20).mpr hset

private theorem sort3_mem_set {a b c x : ℕ} (hx : x ∈ sort3 a b c) :
    x = a ∨ x = b ∨ x = c := by
  obtain ⟨s0, s1, s2, hs, _, _, hset⟩ := sort3_spec a b c
  rw [hs] at hx
  have hmem : x ∈ ({s0, s1, s2} : Finset ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  rw [hset] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-! ## Section 6: Main validity theorem `diskGroupPlan_valid` and linear size bounds -/

lemma finset_triple_cyc (a b c : ℕ) :
    ({a, b, c} : Finset ℕ) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem cells_ok_of_classification {S : Society} (hS : S.IsValid) {B : Finset ℕ}
    (hB_lt : ∀ v ∈ B, v < S.graph.n) {rawCells : List Cell}
    (hraw_cls : ∀ c ∈ rawCells,
      (∃ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) ∧ IsCompGroupCell S B N_s c) ∨
      (∃ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) ∧ IsTrueAdjCell S e c))
    (hraw_comp : ∀ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) →
      ∃! i : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i])
    (hraw_true : ∀ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
      s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
      ∃! i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i]) :
    (∀ c ∈ rawCells,
      (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < S.graph.n) ∧
      (∀ e ∈ c.edges, ∃ he : e < S.graph.m, (S.graph.edge ⟨e, he⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, he⟩).2 ∈ c.verts) ∧
      (∀ v ∈ c.verts, v ∈ B → v ∈ c.ports)) ∧
    (∀ e < S.graph.m, ∃! i : Fin rawCells.length, e ∈ rawCells[i].edges) ∧
    (∀ v < S.graph.n, v ∈ B ∨ ∃ c ∈ rawCells, v ∈ c.verts) ∧
    (∀ i j : Fin rawCells.length, i ≠ j → ∀ v, v ∈ rawCells[i].verts → v ∈ rawCells[j].verts → v ∈ B) ∧
    (∀ c ∈ rawCells,
      (∃ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) ∧ IsCompGroupCell S B N_s c) ∨
      (∃ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) ∧ IsTrueAdjCell S e c)) ∧
    (∀ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) →
      ∃! i : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i]) ∧
    (∀ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
      s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
      ∃! i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i]) := by
  classical
  have hreach_eq : ∀ u v (hu : u < S.graph.n ∧ u ∉ B) (hv : v < S.graph.n ∧ v ∉ B),
      (S.graph.adj.induce {x | x < S.graph.n ∧ x ∉ B}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      omittedCompNbrs S.graph B u = omittedCompNbrs S.graph B v := fun u v hu hv hr => by
    ext x; simp only [omittedCompNbrs, Finset.mem_filter]
    exact ⟨fun ⟨hxB, _, w', hw', hr', ha⟩ => ⟨hxB, hv, w', hw', hr.symm.trans hr', ha⟩,
           fun ⟨hxB, _, w', hw', hr', ha⟩ => ⟨hxB, hu, w', hw', hr.trans hr', ha⟩⟩
  refine ⟨?_, ?_, ?_, ?_, hraw_cls, hraw_comp, hraw_true⟩
  · intro c hc
    rcases hraw_cls c hc with ⟨N_s, ⟨w, hw, hwB, hNw⟩, hcg⟩ | ⟨e, ⟨j0, h1B, h2B, he_eq⟩, hta⟩
    · have hNs_B : ∀ v ∈ N_s, v ∈ B := fun v hv => by
        rw [← hNw] at hv; exact (Finset.mem_filter.mp hv).1
      refine ⟨fun v hv => (hcg.2.1 v).mpr (Or.inl (hcg.1 ▸ List.mem_toFinset.mpr hv)),
              fun v hv => by rcases (hcg.2.1 v).mp hv with h | ⟨hlt, _, _⟩; exact hB_lt v (hNs_B v h); exact hlt,
              fun j hj => ?_,
              fun v hv hvB => List.mem_toFinset.mp (hcg.1.symm ▸ by rcases (hcg.2.1 v).mp hv with h | ⟨_, hnb, _⟩; exact h; exact (hnb hvB).elim)⟩
      obtain ⟨hj_lt, ⟨h1B', hN1⟩ | ⟨h2B', hN2⟩⟩ := (hcg.2.2 j).mp hj
      · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
        refine ⟨hj_lt, (hcg.2.1 _).mpr (Or.inr ⟨he_lt.1, h1B', hN1⟩), (hcg.2.1 _).mpr ?_⟩
        by_cases h2B' : (S.graph.edge ⟨j, hj_lt⟩).2 ∈ B
        · left; rw [← hN1]; simp only [omittedCompNbrs, Finset.mem_filter]
          refine ⟨h2B', ⟨he_lt.1, h1B'⟩, (S.graph.edge ⟨j, hj_lt⟩).1, ⟨he_lt.1, h1B'⟩,
            SimpleGraph.Reachable.refl _,
            ⟨fun h => h1B' (h ▸ h2B'), S.graph.edge ⟨j, hj_lt⟩, List.getElem_mem hj_lt, Or.inl ⟨rfl, rfl⟩⟩⟩
        · right; refine ⟨he_lt.2, h2B', ?_⟩
          by_cases heq : (S.graph.edge ⟨j, hj_lt⟩).1 = (S.graph.edge ⟨j, hj_lt⟩).2
          · rwa [← heq]
          · rw [← hN1]
            exact (hreach_eq _ _ ⟨he_lt.1, h1B'⟩ ⟨he_lt.2, h2B'⟩
              (SimpleGraph.Adj.reachable ⟨heq, S.graph.edge ⟨j, hj_lt⟩, List.getElem_mem hj_lt, Or.inl ⟨rfl, rfl⟩⟩)).symm
      · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
        refine ⟨hj_lt, (hcg.2.1 _).mpr ?_, (hcg.2.1 _).mpr (Or.inr ⟨he_lt.2, h2B', hN2⟩)⟩
        by_cases h1B' : (S.graph.edge ⟨j, hj_lt⟩).1 ∈ B
        · left; rw [← hN2]; simp only [omittedCompNbrs, Finset.mem_filter]
          refine ⟨h1B', ⟨he_lt.2, h2B'⟩, (S.graph.edge ⟨j, hj_lt⟩).2, ⟨he_lt.2, h2B'⟩,
            SimpleGraph.Reachable.refl _,
            ⟨fun h => h2B' (h ▸ h1B'), S.graph.edge ⟨j, hj_lt⟩, List.getElem_mem hj_lt, Or.inr ⟨rfl, rfl⟩⟩⟩
        · right; refine ⟨he_lt.1, h1B', ?_⟩
          by_cases heq : (S.graph.edge ⟨j, hj_lt⟩).1 = (S.graph.edge ⟨j, hj_lt⟩).2
          · rwa [heq]
          · rw [← hN2]
            exact hreach_eq _ _ ⟨he_lt.1, h1B'⟩ ⟨he_lt.2, h2B'⟩
              (SimpleGraph.Adj.reachable ⟨heq, S.graph.edge ⟨j, hj_lt⟩, List.getElem_mem hj_lt, Or.inl ⟨rfl, rfl⟩⟩)
    · refine ⟨fun v hv => (hta.2.1 v).mpr ((hta.1 v).mp hv),
              fun v hv => (by
                have hve := (hta.2.1 v).mp hv; rw [← he_eq, Sym2.mem_iff] at hve
                rcases hve with rfl | rfl
                · exact hB_lt _ h1B
                · exact hB_lt _ h2B),
              fun j hj => (by
                obtain ⟨hj_lt, hsym⟩ := (hta.2.2 j).mp hj
                exact ⟨hj_lt, (hta.2.1 _).mpr (hsym ▸ Sym2.mem_mk_left ..),
                  (hta.2.1 _).mpr (hsym ▸ Sym2.mem_mk_right ..)⟩),
              fun v hv _ => (hta.1 v).mpr ((hta.2.1 v).mp hv)⟩
  · intro e he
    have he_lt := hS.1 _ (List.getElem_mem he)
    by_cases h1B : (S.graph.edge ⟨e, he⟩).1 ∈ B
    · by_cases h2B : (S.graph.edge ⟨e, he⟩).2 ∈ B
      · obtain ⟨i, hi_ta, hi_uniq⟩ := hraw_true s((S.graph.edge ⟨e, he⟩).1, (S.graph.edge ⟨e, he⟩).2) ⟨⟨e, he⟩, h1B, h2B, rfl⟩
        refine ⟨i, (hi_ta.2.2 e).mpr ⟨he, rfl⟩, fun j hj => hi_uniq j ?_⟩
        rcases hraw_cls _ (List.getElem_mem j.2) with ⟨N_s, _, hcg⟩ | ⟨e', _, hta'⟩
        · exfalso; obtain ⟨_, ⟨h1nb, _⟩ | ⟨h2nb, _⟩⟩ := (hcg.2.2 e).mp hj
          · exact h1nb h1B
          · exact h2nb h2B
        · obtain ⟨_, hsym⟩ := (hta'.2.2 e).mp hj; rwa [hsym]
      · wr_set N_s := omittedCompNbrs S.graph B (S.graph.edge ⟨e, he⟩).2
        obtain ⟨i, hi_cg, hi_uniq⟩ := hraw_comp N_s ⟨_, he_lt.2, h2B, rfl⟩
        refine ⟨i, (hi_cg.2.2 e).mpr ⟨he, Or.inr ⟨h2B, rfl⟩⟩, fun j hj => hi_uniq j ?_⟩
        rcases hraw_cls _ (List.getElem_mem j.2) with ⟨N_s', _, hcg'⟩ | ⟨e', ⟨j0, h1B', h2B', heq'⟩, hta'⟩
        · obtain ⟨_, ⟨h1nb, _⟩ | ⟨_, hN2⟩⟩ := (hcg'.2.2 e).mp hj
          · exact (h1nb h1B).elim
          · rwa [← hN2] at hcg'
        · exfalso; obtain ⟨_, hsym⟩ := (hta'.2.2 e).mp hj
          have : (S.graph.edge ⟨e, he⟩).2 ∈ e' := hsym ▸ Sym2.mem_mk_right ..
          rw [← heq', Sym2.mem_iff] at this; rcases this with h | h <;> exact h2B (h ▸ by assumption)
    · wr_set N_s := omittedCompNbrs S.graph B (S.graph.edge ⟨e, he⟩).1
      obtain ⟨i, hi_cg, hi_uniq⟩ := hraw_comp N_s ⟨_, he_lt.1, h1B, rfl⟩
      refine ⟨i, (hi_cg.2.2 e).mpr ⟨he, Or.inl ⟨h1B, rfl⟩⟩, fun j hj => hi_uniq j ?_⟩
      rcases hraw_cls _ (List.getElem_mem j.2) with ⟨N_s', _, hcg'⟩ | ⟨e', ⟨j0, h1B', h2B', heq'⟩, hta'⟩
      · obtain ⟨_, ⟨_, hN1⟩ | ⟨h2B, hN2⟩⟩ := (hcg'.2.2 e).mp hj
        · rwa [← hN1] at hcg'
        · have hEqN : N_s = N_s' := by
            rw [← hN2]; dsimp only [N_s]
            by_cases heq : (S.graph.edge ⟨e, he⟩).1 = (S.graph.edge ⟨e, he⟩).2
            · rw [heq]
            · exact hreach_eq _ _ ⟨he_lt.1, h1B⟩ ⟨he_lt.2, h2B⟩
                (SimpleGraph.Adj.reachable ⟨heq, S.graph.edge ⟨e, he⟩, List.getElem_mem he, Or.inl ⟨rfl, rfl⟩⟩)
          rwa [hEqN]
      · exfalso; obtain ⟨_, hsym⟩ := (hta'.2.2 e).mp hj
        have : (S.graph.edge ⟨e, he⟩).1 ∈ e' := hsym ▸ Sym2.mem_mk_left ..
        rw [← heq', Sym2.mem_iff] at this; rcases this with h | h <;> exact h1B (h ▸ by assumption)
  · intro v hv
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · right; obtain ⟨i, hi_cg, _⟩ := hraw_comp (omittedCompNbrs S.graph B v) ⟨v, hv, hvB, rfl⟩
      exact ⟨rawCells[i], List.getElem_mem i.2, (hi_cg.2.1 v).mpr (Or.inr ⟨hv, hvB, rfl⟩)⟩
  · intro i j hij v hvi hvj
    by_contra hvB
    rcases hraw_cls _ (List.getElem_mem i.2) with ⟨Ni, hNi, hcgi⟩ | ⟨ei, ⟨ji, h1i, h2i, hei⟩, htai⟩
    · rcases hraw_cls _ (List.getElem_mem j.2) with ⟨Nj, hNj, hcgj⟩ | ⟨ej, ⟨jj, h1j, h2j, hej⟩, htaj⟩
      · have hv_ni : v < S.graph.n ∧ omittedCompNbrs S.graph B v = Ni := by
          rcases (hcgi.2.1 v).mp hvi with hm | ⟨hlt, _, hEq⟩
          · obtain ⟨w, _, _, hNw⟩ := hNi; rw [← hNw] at hm; exact absurd (Finset.mem_filter.mp hm).1 hvB
          · exact ⟨hlt, hEq⟩
        have hv_nj : omittedCompNbrs S.graph B v = Nj := by
          rcases (hcgj.2.1 v).mp hvj with hm | ⟨_, _, hEq⟩
          · obtain ⟨w, _, _, hNw⟩ := hNj; rw [← hNw] at hm; exact absurd (Finset.mem_filter.mp hm).1 hvB
          · exact hEq
        have hEqN : Ni = Nj := hv_ni.2.symm.trans hv_nj
        subst hEqN
        obtain ⟨k, _, hk_uniq⟩ := hraw_comp Ni hNi
        exact hij ((hk_uniq i hcgi).trans (hk_uniq j hcgj).symm)
      · have hve := (htaj.2.1 v).mp hvj; rw [← hej, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl <;> exact hvB (by assumption)
    · have hve := (htai.2.1 v).mp hvi; rw [← hei, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl <;> exact hvB (by assumption)

/-- Bundled setup facts for `diskGroupPlan_valid`, with `plan`, `r3S`, `r2S`, `r10S`,
`k3S`, `k2S`, `k10S` held as opaque parameters so downstream lemmas stay fast and modular. -/
structure DiskGroupSetup (S : Society) (B : Finset ℕ) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (origV origE embR : List ℕ) (C_B : Graph) (P_0 : PosRot) (isEven : Bool) (d_0 : ℕ)
    (triRecs : List (List ℕ)) (plan : DiskExpansionPlan)
    (r3S r2S r10S : List (List ℕ)) (k3S k2S : List (ℕ × ℕ × ℕ)) (k10S : List (ℕ × ℕ))
    (vNew : ℕ → ℕ) : Prop where
  hS : S.IsValid
  hΩ4 : 4 ≤ S.sites.length
  hB : IsLinkedBag S.graph S.sites.toFinset B 4
  hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N
  hP0 : P_0.IsValid
  hCl0 : P_0.toMap.IsClosed
  hχ0 : P_0.toMap.eulerChar = 2
  hP0_n : P_0.n = origV.length
  hP0_edge : ∀ e < P_0.m,
    (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
    ((S.graph.torso B).Adj (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                           (origV.getD (P_0.ends.getD e (0, 0)).2 0) ∨
      ConsecutiveOnSites S.sites (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                                 (origV.getD (P_0.ends.getD e (0, 0)).2 0))
  hd_0 : d_0 < 2 * P_0.m
  hf_out0 :
    let f_out0 : Fin P_0.toMap.F :=
      if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
      else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
    P_0.toMap.faceLength f_out0 = S.sites.length ∧
    ∀ i : Fin S.sites.length,
      origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = S.sites[i]
  hB_lt : ∀ v ∈ B, v < S.graph.n
  hvOld_mem : ∀ i < origV.length, origV.getD i 0 ∈ B
  hvNew_vOld : ∀ i < origV.length, vNew (origV.getD i 0) = i
  hvOld_vNew : ∀ v ∈ B, vNew v < origV.length ∧ origV.getD (vNew v) 0 = v
  hembR_eq : ∀ v ∈ B, embR.getD v 0 = vNew v
  hNc_le3 : ∀ c < numC, (N c).length ≤ 3
  hNc_sub_B : ∀ c < numC, ∀ x ∈ N c, x ∈ B
  hCB_m : C_B.m = origE.length
  hCB_edge_spec : ∀ j < C_B.m,
    ∃ hjOrig : origE.getD j 0 < S.graph.m,
      (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 ∈ B ∧
      (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 ∈ B ∧
      (C_B.edges.getD j (0, 0)).1 = vNew (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 ∧
      (C_B.edges.getD j (0, 0)).2 = vNew (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2
  hmem_origE : ∀ j (hj : j < S.graph.m),
    (S.graph.edge ⟨j, hj⟩).1 ∈ B → (S.graph.edge ⟨j, hj⟩).2 ∈ B → j ∈ origE
  hrecs3_keys : ∀ r ∈ recs3Raw triRecs numC N embR,
    r.getD 0 0 < origV.length ∧ r.getD 1 0 < origV.length ∧ r.getD 2 0 < origV.length
  hrecs3_perm : r3S.Perm (recs3Raw triRecs numC N embR)
  hrecs2_perm : r2S.Perm (recs2Raw P_0 numC N embR C_B)
  hrecs10_keys : ∀ r ∈ recs10Raw numC N embR C_B, r.getD 0 0 < origV.length
  hrecs10_perm : r10S.Perm (recs10Raw numC N embR C_B)
  htri_corners_nd : ∀ z (hz : z < 2 * P_0.m),
    P_0.toMap.faceLength ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ = 3 →
    P_0.origin z ≠ P_0.origin (evenFaceNext P_0 z) ∧
    P_0.origin (evenFaceNext P_0 z) ≠ P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)) ∧
    P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)) ≠ P_0.origin z
  hc3_len : plan.cells3.length = k3S.length
  hk3_nd : k3S.Nodup
  hk3_mem : ∀ k : ℕ × ℕ × ℕ, k ∈ k3S ↔
    ∃ t, 0 ≤ t ∧ t < r3S.length ∧
      (r3S.getD t []).getD 0 0 = k.1 ∧ (r3S.getD t []).getD 1 0 = k.2.1 ∧
      (r3S.getD t []).getD 2 0 = k.2.2 ∧ (r3S.getD t []).getD 3 0 % 2 = 1
  hc3_get : ∀ idx (hidx : idx < plan.cells3.length) (hidxK : idx < k3S.length),
    let k := k3S[idx]'hidxK
    let p := plan.cells3[idx]'hidx
    (∃ rf ∈ r3S, rf.getD 0 0 = k.1 ∧ rf.getD 1 0 = k.2.1 ∧ rf.getD 2 0 = k.2.2 ∧ rf.getD 3 0 = 2 * p.2) ∧
    p.1.ports = [origV.getD (P_0.origin p.2) 0, origV.getD (P_0.origin (evenFaceNext P_0 p.2)) 0,
      origV.getD (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 p.2))) 0] ∧
    (∀ v, v ∈ p.1.verts ↔ v ∈ [origV.getD (P_0.origin p.2) 0,
      origV.getD (P_0.origin (evenFaceNext P_0 p.2)) 0,
      origV.getD (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 p.2))) 0] ∨
      ∃ r ∈ r3S, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧ r.getD 2 0 = k.2.2 ∧
        r.getD 3 0 % 2 = 1 ∧ v ∈ pieceVerts L S.graph.n numC (r.getD 3 0 / 2)) ∧
    (∀ e, e ∈ p.1.edges ↔
      ∃ r ∈ r3S, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧ r.getD 2 0 = k.2.2 ∧
        r.getD 3 0 % 2 = 1 ∧ e ∈ pieceEdgeIds S.graph L numC (r.getD 3 0 / 2))
  hc2_len : plan.cells2.length = k2S.length
  hk2_nd : k2S.Nodup
  hk2_mem : ∀ k : ℕ × ℕ × ℕ, k ∈ k2S ↔
    k.2.2 ≠ 0 ∧ ∃ t, 0 ≤ t ∧ t < r2S.length ∧
      (r2S.getD t []).getD 0 0 = k.1 ∧ (r2S.getD t []).getD 1 0 = k.2.1 ∧
      (r2S.getD t []).getD 2 0 % 3 = k.2.2
  hc2_get : ∀ idx (hidx : idx < plan.cells2.length) (hidxK : idx < k2S.length),
    let k := k2S[idx]'hidxK
    let p := plan.cells2[idx]'hidx
    (k.2.2 = 1 ∨ k.2.2 = 2) ∧
    (∃ rd ∈ r2S, rd.getD 0 0 = k.1 ∧ rd.getD 1 0 = k.2.1 ∧ rd.getD 2 0 = 3 * p.2) ∧
    p.1.ports = [origV.getD k.1 0, origV.getD k.2.1 0] ∧
    (k.2.2 = 1 →
      (∀ v, v ∈ p.1.verts ↔ v ∈ [origV.getD k.1 0, origV.getD k.2.1 0] ∨
        ∃ r ∈ r2S, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧ r.getD 2 0 % 3 = 1 ∧
          v ∈ pieceVerts L S.graph.n numC (r.getD 2 0 / 3)) ∧
      (∀ e, e ∈ p.1.edges ↔
        ∃ r ∈ r2S, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧ r.getD 2 0 % 3 = 1 ∧
          e ∈ pieceEdgeIds S.graph L numC (r.getD 2 0 / 3))) ∧
    (k.2.2 = 2 →
      p.1.verts = [origV.getD k.1 0, origV.getD k.2.1 0] ∧
      (∀ e, e ∈ p.1.edges ↔
        ∃ r ∈ r2S, r.getD 0 0 = k.1 ∧ r.getD 1 0 = k.2.1 ∧ r.getD 2 0 % 3 = 2 ∧
          e = origE.getD (r.getD 2 0 / 3) 0))
  hc10_len : plan.cells10.length = k10S.length
  hk10_nd : k10S.Nodup
  hk10_mem : ∀ k : ℕ × ℕ, k ∈ k10S ↔
    ∃ t, 0 ≤ t ∧ t < r10S.length ∧
      (r10S.getD t []).getD 0 0 = k.1 ∧ (r10S.getD t []).getD 1 0 % 3 = k.2
  hc10_get : ∀ idx (hidx : idx < plan.cells10.length) (hidxK : idx < k10S.length),
    let k := k10S[idx]'hidxK
    let p := plan.cells10[idx]'hidx
    p.2 = k.1 ∧
    (k.2 = 0 → p.1.ports = [] ∧
      (∀ v, v ∈ p.1.verts ↔
        ∃ r ∈ r10S, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 0 ∧ v ∈ pieceVerts L S.graph.n numC (r.getD 1 0 / 3)) ∧
      (∀ e, e ∈ p.1.edges ↔
        ∃ r ∈ r10S, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 0 ∧ e ∈ pieceEdgeIds S.graph L numC (r.getD 1 0 / 3))) ∧
    (k.2 = 1 → p.1.ports = [origV.getD k.1 0] ∧
      (∀ v, v ∈ p.1.verts ↔ v = origV.getD k.1 0 ∨
        ∃ r ∈ r10S, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 1 ∧ v ∈ pieceVerts L S.graph.n numC (r.getD 1 0 / 3)) ∧
      (∀ e, e ∈ p.1.edges ↔
        ∃ r ∈ r10S, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 1 ∧ e ∈ pieceEdgeIds S.graph L numC (r.getD 1 0 / 3))) ∧
    (k.2 = 2 → p.1.ports = [origV.getD k.1 0] ∧
      p.1.verts = [origV.getD k.1 0] ∧
      (∀ e, e ∈ p.1.edges ↔
        ∃ r ∈ r10S, r.getD 0 0 = k.1 ∧ r.getD 1 0 % 3 = 2 ∧ e = origE.getD (r.getD 1 0 / 3) 0))
  hdec3_odd : ∀ r ∈ r3S, r.getD 3 0 % 2 = 1 →
    let c := r.getD 3 0 / 2
    c < numC ∧ (N c).length = 3 ∧
    sort3 (vNew ((N c).getD 0 0)) (vNew ((N c).getD 1 0)) (vNew ((N c).getD 2 0)) =
      [r.getD 0 0, r.getD 1 0, r.getD 2 0]
  hdec3_ev : ∀ rf ∈ r3S, ∀ z, rf.getD 3 0 = 2 * z →
    ∃ hz : z < 2 * P_0.m,
      let f_T : Fin P_0.toMap.F := ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_T = 3 ∧ ¬ P_0.toMap.SameFace f_out0 f_T ∧
      sort3 (P_0.origin z) (P_0.origin (evenFaceNext P_0 z))
        (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z))) = [rf.getD 0 0, rf.getD 1 0, rf.getD 2 0]
  hdec2_0 : ∀ rd ∈ r2S, ∀ d, rd.getD 2 0 = 3 * d →
    d < 2 * P_0.m ∧ P_0.origin d = rd.getD 0 0 ∧ P_0.target d = rd.getD 1 0 ∧ rd.getD 0 0 < rd.getD 1 0
  hdec2_1 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 1 →
    let c := r.getD 2 0 / 3
    c < numC ∧ (N c).length = 2 ∧ (N c).toFinset = {origV.getD (r.getD 0 0) 0, origV.getD (r.getD 1 0) 0}
  hdec2_2 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 2 →
    let j := r.getD 2 0 / 3
    j < C_B.m ∧ ∃ hjOrig : origE.getD j 0 < S.graph.m,
      s((S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1, (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2) =
        s(origV.getD (r.getD 0 0) 0, origV.getD (r.getD 1 0) 0)
  hdec10_0 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 0 →
    let c := r.getD 1 0 / 3
    c < numC ∧ (N c).length = 0 ∧ r.getD 0 0 = 0
  hdec10_1 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 1 →
    let c := r.getD 1 0 / 3
    c < numC ∧ (N c).length = 1 ∧ (N c).toFinset = {origV.getD (r.getD 0 0) 0}
  hdec10_2 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 2 →
    let j := r.getD 1 0 / 3
    j < C_B.m ∧ ∃ hjOrig : origE.getD j 0 < S.graph.m,
      s((S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1, (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2) =
        s(origV.getD (r.getD 0 0) 0, origV.getD (r.getD 0 0) 0)

set_option maxHeartbeats 600000 in
theorem mkDiskGroupSetup {S : Society} (hS : S.IsValid) (hΩ4 : 4 ≤ S.sites.length)
    {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {M_B : List ℕ} (hMB_len : M_B.length = S.graph.n) (hMB_set : Wram.markSet M_B = (B : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N)
    {origV origE embR : List ℕ} {C_B : Graph}
    (horigV : origV = Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0)))
    (horigE : origE = Wram.subOrigE S.graph (fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0)))
    (hCB : C_B = Wram.inducedGraph S.graph M_B)
    (hembR : embR = embRListStep origV S.graph.n origV.length)
    {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hχ0 : P_0.toMap.eulerChar = 2)
    (hP0_n : P_0.n = origV.length)
    (hP0_edge : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                             (origV.getD (P_0.ends.getD e (0, 0)).2 0) ∨
        ConsecutiveOnSites S.sites (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                                   (origV.getD (P_0.ends.getD e (0, 0)).2 0)))
    (hP0_simple : ∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
      s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
      s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hP0_complete : ∀ u < origV.length, ∀ v < origV.length,
      ((S.graph.torso B).Adj (origV.getD u 0) (origV.getD v 0) ∨
        ConsecutiveOnSites S.sites (origV.getD u 0) (origV.getD v 0)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v)
    {isEven : Bool} {d_0 : ℕ} (hd_0 : d_0 < 2 * P_0.m)
    (hf_out0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = S.sites.length ∧
      ∀ i : Fin S.sites.length,
        origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = S.sites[i]) :
    let nB := origV.length
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let isOutArr := outerMarkPrefix P_0 d_0 isEven S.sites.length
    let triRecs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
    let plan := diskGroupPlan nB P_0 origV origE embR numC N V E C_B triRecs
    let r3S := recs3Sorted nB triRecs numC N embR
    let r2S := recs2Sorted nB P_0 numC N embR C_B
    let r10S := recs10Sorted nB numC N embR C_B
    DiskGroupSetup S B numC L N origV origE embR C_B P_0 isEven d_0 triRecs plan
      r3S r2S r10S (scanKeys3 r3S 0) (scanKeys2 r2S 0) (scanKeys10 r10S 0)
      (Wram.subNewId (fun v => decide (M_B.getD v 0 ≠ 0))) := by
  intro nB V E isOutArr triRecs plan r3S r2S r10S
  wr_set vOld : ℕ → ℕ := fun i => origV.getD i 0
  wr_set vNew : ℕ → ℕ := Wram.subNewId (fun v => decide (M_B.getD v 0 ≠ 0))
  have hP_iff : ∀ v, v ∈ B ↔ v < S.graph.n ∧ M_B.getD v 0 ≠ 0 := by
    intro v; have : v ∈ (B : Set ℕ) ↔ v ∈ Wram.markSet M_B := by rw [hMB_set]
    simpa [Wram.markSet, hMB_len] using this
  have hvOld_mem : ∀ i < nB, vOld i ∈ B := fun i hi => by
    have hi' : i < (Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0))).length := by
      rwa [← horigV]
    have h1 := Wram.subOrigV_getD_lt_and_pred hi'
    rw [hP_iff]; dsimp only [vOld]; rw [horigV]; exact ⟨h1.1, by simpa using h1.2⟩
  have hvNew_vOld : ∀ i < nB, vNew (vOld i) = i := fun i hi => by
    have hi' : i < (Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0))).length := by
      rwa [← horigV]
    dsimp only [vNew, vOld]; rw [horigV]
    exact Wram.subNewId_subOrigV_getD hi'
  have hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v := fun v hvB => by
    obtain ⟨hv, hM⟩ := (hP_iff v).mp hvB
    dsimp only [vNew, vOld, nB]; rw [horigV]
    exact ⟨Wram.subNewId_lt hv (by simpa using hM), Wram.subOrigV_getD_subNewId hv (by simpa using hM)⟩
  have hnB_pos : 0 < nB := by
    have h0 : 0 < S.sites.length := by wr_omega
    have hv0 : S.sites[0]'h0 ∈ B := hB.1 (List.mem_toFinset.mpr (List.getElem_mem h0))
    have := (hvOld_vNew _ hv0).1; wr_omega
  have hembR_eq : ∀ v ∈ B, embR.getD v 0 = vNew v := fun v hvB => by
    obtain ⟨hvn, hvo⟩ := hvOld_vNew v hvB
    have hnd : origV.Nodup := horigV ▸ Wram.subOrigV_nodup ..
    have hlt : ∀ i < origV.length, origV.getD i 0 < S.graph.n := fun i hi => ((hP_iff _).mp (hvOld_mem i hi)).1
    have h := embRListStep_getD_of_nodup hnd hlt le_rfl hvn
    rw [← hembR] at h; dsimp only [vOld] at hvo; rwa [hvo] at h
  -- `N c` bounds and `B`-membership for every `c < numC`:
  have hNc_le3 : ∀ c < numC, (N c).length ≤ 3 := by
    intro c hc
    obtain ⟨w, hw, hwB, hLw⟩ := hComp.2.2.2.2.2.1 c hc
    have hcard := hB.2.2.1 w hw hwB
    have hEq := omittedCompNbrs_eq_N_toFinset hS.1 hComp hw hwB
    rw [hLw] at hEq
    have hnd := (hComp.2.2.2.2.2.2.2 c hc).1
    rw [hEq, List.toFinset_card_of_nodup hnd] at hcard; wr_omega
  have hNc_sub_B : ∀ c < numC, ∀ x ∈ N c, x ∈ B := fun c hc x hx =>
    (((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx).2.1
  -- Key `< nB` bounds for all three radix-sort passes:
  have htri_props := triFaceRecs_props hP0 hCl0 hd_0 hf_out0.1
  have htri_keys : ∀ r ∈ triRecs, r.getD 0 0 < nB ∧ r.getD 1 0 < nB ∧ r.getD 2 0 < nB ∧ r.getD 3 0 % 2 = 0 := by
    intro r hr
    obtain ⟨s0, s1, s2, z, hz, hr_eq, _, _, _, _, hset⟩ := htri_props.1 r hr
    have hlt_s : ∀ x ∈ ({s0, s1, s2} : Finset ℕ), x < nB := fun x hx => by
      rw [← hset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 hz
      · have h1 := toMap_faceStep_iterate_even hP0 hz 1
        have hf1 : (P_0.toMap.faceStep ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 = evenFaceNext P_0 z := by
          have : P_0.toMap.faceStep ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ =
              P_0.toMap.faceStep^[1] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := rfl
          rw [this, h1]; dsimp; wr_omega
        rw [hf1]; dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 (evenFaceNext_lt hP0 hz)
      · have h2 := toMap_faceStep_iterate_even hP0 hz 2
        have hf2 : (P_0.toMap.faceStep^[2] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 =
            evenFaceNext P_0 (evenFaceNext P_0 z) := by rw [h2]; dsimp; wr_omega
        rw [hf2]; dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 (evenFaceNext_lt hP0 (evenFaceNext_lt hP0 hz))
    subst hr_eq
    refine ⟨hlt_s s0 (by simp), hlt_s s1 (by simp), hlt_s s2 (by simp), by simp⟩
  have hrecs3_keys : ∀ r ∈ recs3Raw triRecs numC N embR,
      r.getD 0 0 < nB ∧ r.getD 1 0 < nB ∧ r.getD 2 0 < nB := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact ⟨(htri_keys r h1).1, (htri_keys r h1).2.1, (htri_keys r h1).2.2.1⟩
    · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, hc, hr_c⟩ := h2; split_ifs at hr_c with h3
      · simp only [List.mem_singleton] at hr_c; subst hr_c
        have hlt_x : ∀ k < 3, embR.getD ((N c).getD k 0) 0 < nB := fun k hk => by
          have hm : (N c).getD k 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hB' := hNc_sub_B c hc _ hm
          rw [hembR_eq _ hB']; exact (hvOld_vNew _ hB').1
        have hlen3 := length_sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
          (embR.getD ((N c).getD 2 0) 0)
        have hlt_s : ∀ x ∈ sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
            (embR.getD ((N c).getD 2 0) 0), x < nB := fun x hx => by
          rcases sort3_mem_set hx with rfl | rfl | rfl
          · exact hlt_x 0 (by wr_omega)
          · exact hlt_x 1 (by wr_omega)
          · exact hlt_x 2 (by wr_omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; exact hlt_s _ (List.getElem_mem _)
        · rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; exact hlt_s _ (List.getElem_mem _)
        · rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; exact hlt_s _ (List.getElem_mem _)
      · simp at hr_c
  have hrecs3_perm : (recs3Sorted nB triRecs numC N embR).Perm (recs3Raw triRecs numC N embR) := by
    have p2 := countSortList_perm (B := nB) (kf := 2) (fun r hr => (hrecs3_keys r hr).2.2)
    have p1 := countSortList_perm (B := nB) (kf := 1) (fun r hr => (hrecs3_keys r (p2.mem_iff.mp hr)).2.1)
    have p0 := countSortList_perm (B := nB) (kf := 0) (fun r hr => (hrecs3_keys r (p2.mem_iff.mp (p1.mem_iff.mp hr))).1)
    exact p0.trans (p1.trans p2)
  have hCB_valid : C_B.IsValid := by
    rw [hCB]; exact Wram.inducedGraph_isValid hS.1 M_B
  have hCB_n : C_B.n = nB := by
    have hm : Wram.markPred M_B = fun v => decide (M_B.getD v 0 ≠ 0) := by
      funext v; simp [Wram.markPred]
    rw [hCB, Wram.inducedGraph, Wram.subGraph]; simp [nB, horigV, hm]
  have hrecs2_keys : ∀ r ∈ recs2Raw P_0 numC N embR C_B, r.getD 0 0 < nB ∧ r.getD 1 0 < nB := by
    intro r hr; rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, hd, hr_d⟩ := h1; split_ifs at hr_d with hlt
        · simp only [List.mem_singleton] at hr_d; subst hr_d
          dsimp only [nB]; rw [← hP0_n]
          exact ⟨P_0.origin_lt hP0 hd, P_0.origin_lt hP0 (twin_lt hd)⟩
        · simp at hr_d
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hr_c⟩ := h2; split_ifs at hr_c with h2l hba
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
            hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1)]
          exact ⟨(hvOld_vNew _ (hNc_sub_B c hc _ hm1)).1, (hvOld_vNew _ (hNc_sub_B c hc _ hm0)).1⟩
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
            hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1)]
          exact ⟨(hvOld_vNew _ (hNc_sub_B c hc _ hm0)).1, (hvOld_vNew _ (hNc_sub_B c hc _ hm1)).1⟩
        · simp at hr_c
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hr_j⟩ := h3
      have he_m : C_B.edges.getD j (0, 0) ∈ C_B.edges := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hlt := hCB_valid _ he_m
      rw [hCB_n] at hlt
      split_ifs at hr_j
      · simp at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j; exact ⟨hlt.2, hlt.1⟩
      · simp only [List.mem_singleton] at hr_j; subst hr_j; exact ⟨hlt.1, hlt.2⟩
  have hrecs2_perm : (recs2Sorted nB P_0 numC N embR C_B).Perm (recs2Raw P_0 numC N embR C_B) := by
    have p1 := countSortList_perm (B := nB) (kf := 1) (fun r hr => (hrecs2_keys r hr).2)
    have p0 := countSortList_perm (B := nB) (kf := 0) (fun r hr => (hrecs2_keys r (p1.mem_iff.mp hr)).1)
    exact p0.trans p1
  have hrecs10_keys : ∀ r ∈ recs10Raw numC N embR C_B, r.getD 0 0 < nB := by
    intro r hr; rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h0 | h1
      · simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at h0
        obtain ⟨c, _, hr_c⟩ := h0; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; exact hnB_pos
        · simp at hr_c
      · simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨c, hc, hr_c⟩ := h1; split_ifs at hr_c with h1l
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          rw [List.getD_cons_zero, hembR_eq _ (hNc_sub_B c hc _ hm0)]
          exact (hvOld_vNew _ (hNc_sub_B c hc _ hm0)).1
        · simp at hr_c
    · simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hr_j⟩ := h3
      have he_m : C_B.edges.getD j (0, 0) ∈ C_B.edges := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hlt := hCB_valid _ he_m
      rw [hCB_n] at hlt
      split_ifs at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j; exact hlt.1
      · simp at hr_j
  have hrecs10_perm : (recs10Sorted nB numC N embR C_B).Perm (recs10Raw numC N embR C_B) :=
    countSortList_perm (B := nB) (kf := 0) hrecs10_keys
  -- Two vertices in the same component's `N c` are adjacent in `S.graph.torso B`!
  have hNc_torso_adj : ∀ c < numC, ∀ x ∈ N c, ∀ y ∈ N c, x ≠ y → (S.graph.torso B).Adj x y := by
    intro c hc x hx y hy hxy
    obtain ⟨_, hxB, u₁, hu₁, hu₁B, hLu₁, hux₁⟩ := ((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx
    obtain ⟨_, hyB, u₂, hu₂, hu₂B, hLu₂, huy₂⟩ := ((hComp.2.2.2.2.2.2.2 c hc).2 y).mp hy
    have hreach := (hComp.2.2.2.2.1 u₁ hu₁ hu₁B u₂ hu₂ hu₂B).mp (hLu₁.trans hLu₂.symm)
    exact ⟨hxy, hxB, hyB, Or.inr ⟨u₁, ⟨hu₁, hu₁B⟩, u₂, ⟨hu₂, hu₂B⟩, hreach, hux₁, huy₂⟩⟩
  -- Induced edges `C_B.edge j` correspond to `origE[j]` in `S.graph` with both ends in `B`!
  have hCB_m : C_B.m = origE.length := by
    have he : Wram.inducedEdgePred M_B = fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0) := by
      funext e; simp [Wram.inducedEdgePred, Wram.markPred]
    rw [hCB, horigE, Wram.inducedGraph, Wram.subGraph_m, he]
  have hCB_edge_spec : ∀ j < C_B.m,
      let jOrig := origE.getD j 0
      ∃ hjOrig : jOrig < S.graph.m,
        (S.graph.edge ⟨jOrig, hjOrig⟩).1 ∈ B ∧ (S.graph.edge ⟨jOrig, hjOrig⟩).2 ∈ B ∧
        (C_B.edges.getD j (0, 0)).1 = vNew (S.graph.edge ⟨jOrig, hjOrig⟩).1 ∧
        (C_B.edges.getD j (0, 0)).2 = vNew (S.graph.edge ⟨jOrig, hjOrig⟩).2 := by
    intro j hj
    have hj' : j < origE.length := hCB_m ▸ hj
    have hmem : origE.getD j 0 ∈ origE := by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    rw [horigE, Wram.mem_subOrigE_iff] at hmem
    obtain ⟨hjOrig, hpred⟩ := hmem
    rw [← horigE] at hjOrig hpred
    simp only [decide_eq_true_eq] at hpred
    have he_m : S.graph.edges.getD (origE.getD j 0) (0, 0) ∈ S.graph.edges := by
      rw [List.getD_eq_getElem _ _ hjOrig]; exact List.getElem_mem hjOrig
    have hlt := hS.1 _ he_m
    have hgd : S.graph.edges.getD (origE.getD j 0) (0, 0) = S.graph.edge ⟨origE.getD j 0, hjOrig⟩ :=
      List.getD_eq_getElem _ _ hjOrig
    rw [hgd] at hlt hpred
    have h1B : (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 ∈ B := (hP_iff _).mpr ⟨hlt.1, hpred.1⟩
    have h2B : (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 ∈ B := (hP_iff _).mpr ⟨hlt.2, hpred.2⟩
    have hpred_eq : Wram.inducedEdgePred M_B = fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0) := by
      funext e; simp [Wram.inducedEdgePred, Wram.markPred]
    have hmpred_eq : Wram.markPred M_B = fun v => decide (M_B.getD v 0 ≠ 0) := by
      funext v; simp [Wram.markPred]
    refine ⟨hjOrig, h1B, h2B, ?_, ?_⟩ <;>
    · rw [hCB, Wram.inducedGraph, Wram.subGraph, Wram.subEdges, hpred_eq, hmpred_eq, ← horigE]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj'), List.getElem_map]
      simp only [Graph.edge, vNew]
      rw [List.getD_eq_getElem _ _ (by rwa [← List.getD_eq_getElem origE 0 hj'])]
      congr 1; simp only [List.getD_eq_getElem origE 0 hj']
  -- Helper: distinctness of the 3 corners of any length-3 face in `P_0` (since `P_0` is loopless).
  have htri_corners_nd : ∀ z (hz : z < 2 * P_0.m),
      P_0.toMap.faceLength ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ = 3 →
      let z1 := evenFaceNext P_0 z; let z2 := evenFaceNext P_0 z1
      P_0.origin z ≠ P_0.origin z1 ∧ P_0.origin z1 ≠ P_0.origin z2 ∧ P_0.origin z2 ≠ P_0.origin z := by
    intro z hz hfl3 z1 z2
    have hne : ∀ x (hx : x < 2 * P_0.m), P_0.origin x ≠ P_0.origin (evenFaceNext P_0 x) := fun x hx => by
      have hll := (hP0_edge (x / 2) (by wr_omega)).1
      have horg : P_0.origin (evenFaceNext P_0 x) = P_0.origin (twin x) :=
        P_0.nextDart_origin hP0 (twin_lt hx)
      rw [horg]; unfold PosRot.origin twin; rcases Nat.mod_two_eq_zero_or_one x with hm | hm
      · simp only [hm, show (x + 1) % 2 = 1 by wr_omega, show (x + 1) / 2 = x / 2 by wr_omega, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide]
        exact hll
      · simp only [hm, show (x - 1) % 2 = 0 by wr_omega, show (x - 1) / 2 = x / 2 by wr_omega, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide]
        exact hll.symm
    have hz1 := evenFaceNext_lt hP0 hz; have hz2 := evenFaceNext_lt hP0 hz1
    have h3eq : evenFaceNext P_0 z2 = z := by
      have hfix : P_0.toMap.faceStep^[3] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by rw [← hfl3]; exact Function.iterate_minimalPeriod
      rw [toMap_faceStep_iterate_even hP0 hz 3] at hfix
      have hval := congrArg Fin.val hfix; dsimp only [z2, z1]
      change 2 * evenFaceNext P_0 (evenFaceNext P_0 (evenFaceNext P_0 z)) = 2 * z at hval; wr_omega
    exact ⟨hne z hz, hne z1 hz1, by rw [← h3eq]; exact hne z2 hz2⟩
  -- Every 3-terminal component record in `recs3Sorted` has a matching triangular-face record in
  -- `triRecs`!
  have hface_ex3 : ∀ r ∈ recs3Sorted nB triRecs numC N embR, r.getD 3 0 % 2 = 1 →
      ∃ rf ∈ recs3Sorted nB triRecs numC N embR,
        rf.getD 0 0 = r.getD 0 0 ∧ rf.getD 1 0 = r.getD 1 0 ∧
        rf.getD 2 0 = r.getD 2 0 ∧ rf.getD 3 0 % 2 = 0 := by
    intro r hr hodd
    rw [hrecs3_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exfalso; have := (htri_keys r h1).2.2.2; wr_omega
    · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, hc, hr_c⟩ := h2; split_ifs at hr_c with h3
      · simp only [List.mem_singleton] at hr_c; subst hr_c
        wr_set x0 := (N c).getD 0 0; wr_set x1 := (N c).getD 1 0; wr_set x2 := (N c).getD 2 0
        have hm0 : x0 ∈ N c := by dsimp only [x0]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm1 : x1 ∈ N c := by dsimp only [x1]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm2 : x2 ∈ N c := by dsimp only [x2]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hnd := (hComp.2.2.2.2.2.2.2 c hc).1
        have h01 : x0 ≠ x1 := fun h => by
          dsimp only [x0, x1] at h; rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
          have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
        have h12 : x1 ≠ x2 := fun h => by
          dsimp only [x1, x2] at h; rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
          have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
        have h20 : x2 ≠ x0 := fun h => by
          dsimp only [x2, x0] at h; rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
          have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
        have hx0B := hNc_sub_B c hc x0 hm0; have hx1B := hNc_sub_B c hc x1 hm1; have hx2B := hNc_sub_B c hc x2 hm2
        obtain ⟨zT, hzT, hfl3, hnot_out, _, hlabs_set⟩ :=
          diskTestGraph_triple_faces hS hΩ4 hB hvOld_mem hvNew_vOld hvOld_vNew hP0 hCl0 hχ0 hP0_n
            hP0_edge hP0_simple hP0_complete hf_out0.1 hf_out0.2 hx0B hx1B hx2B
            (hNc_torso_adj c hc x0 hm0 x1 hm1 h01)
            (hNc_torso_adj c hc x1 hm1 x2 hm2 h12)
            (hNc_torso_adj c hc x2 hm2 x0 hm0 h20)
        obtain ⟨s0, s1, s2, z_min, hz_min, hrf_m, _, hset_s⟩ := htri_props.2 zT hzT hfl3 hnot_out
        obtain ⟨s0', s1', s2', z', _, hrf_eq', hs01', hs12', _, _, _⟩ := htri_props.1 _ hrf_m
        injection hrf_eq' with hs0e htl; injection htl with hs1e htl; injection htl with hs2e _
        have hs01 : s0 ≤ s1 := by wr_omega
        have hs12 : s1 ≤ s2 := by wr_omega
        have hstep1 : (P_0.toMap.faceStep ⟨2 * zT, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 = evenFaceNext P_0 zT := by
          have h1 := toMap_faceStep_iterate_even hP0 hzT 1
          have : P_0.toMap.faceStep ⟨2 * zT, by dsimp [PosRot.toMap]; wr_omega⟩ =
              P_0.toMap.faceStep^[1] ⟨2 * zT, by dsimp [PosRot.toMap]; wr_omega⟩ := rfl
          rw [this, h1]; dsimp; wr_omega
        have hstep2 : (P_0.toMap.faceStep^[2] ⟨2 * zT, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 =
            evenFaceNext P_0 (evenFaceNext P_0 zT) := by
          rw [toMap_faceStep_iterate_even hP0 hzT 2]; dsimp; wr_omega
        rw [hstep1, hstep2] at hset_s hlabs_set
        have ho0 : P_0.origin zT < nB := by dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 hzT
        have ho1 : P_0.origin (evenFaceNext P_0 zT) < nB := by
          dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 (evenFaceNext_lt hP0 hzT)
        have ho2 : P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 zT)) < nB := by
          dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 (evenFaceNext_lt hP0 (evenFaceNext_lt hP0 hzT))
        have hset_zT : ({P_0.origin zT, P_0.origin (evenFaceNext P_0 zT),
            P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 zT))} : Finset ℕ) =
            {vNew x0, vNew x1, vNew x2} := by
          have himg := congrArg (Finset.image vNew) hlabs_set
          simp only [Finset.image_insert, Finset.image_singleton, hvNew_vOld _ ho0, hvNew_vOld _ ho1,
            hvNew_vOld _ ho2] at himg
          exact himg
        have hne_v01 : vNew x0 ≠ vNew x1 := fun h => h01 (by rw [← (hvOld_vNew _ hx0B).2, ← (hvOld_vNew _ hx1B).2, h])
        have hne_v12 : vNew x1 ≠ vNew x2 := fun h => h12 (by rw [← (hvOld_vNew _ hx1B).2, ← (hvOld_vNew _ hx2B).2, h])
        have hne_v20 : vNew x2 ≠ vNew x0 := fun h => h20 (by rw [← (hvOld_vNew _ hx2B).2, ← (hvOld_vNew _ hx0B).2, h])
        have hsort_eq : sort3 (embR.getD x0 0) (embR.getD x1 0) (embR.getD x2 0) = [s0, s1, s2] := by
          rw [hembR_eq x0 hx0B, hembR_eq x1 hx1B, hembR_eq x2 hx2B]
          exact sort3_eq_of_set_eq hs01 hs12 hne_v01 hne_v12 hne_v20 (hset_zT.symm.trans hset_s)
        refine ⟨[s0, s1, s2, 2 * z_min], hrecs3_perm.mem_iff.mpr (List.mem_append_left _ hrf_m), ?_, ?_, ?_, by simp⟩
        · rw [hsort_eq]; rfl
        · rw [hsort_eq]; rfl
        · rw [hsort_eq]; rfl
      · simp at hr_c
  -- Every non-dart record in `recs2Sorted` has a matching dart record `[a, b, 3 * d]` in `dart2RecsPrefix`!
  have hdart_ex2 : ∀ r ∈ recs2Sorted nB P_0 numC N embR C_B, r.getD 2 0 % 3 ≠ 0 →
      ∃ rd ∈ recs2Sorted nB P_0 numC N embR C_B,
        rd.getD 0 0 = r.getD 0 0 ∧ rd.getD 1 0 = r.getD 1 0 ∧ rd.getD 2 0 % 3 = 0 := by
    intro r hr hne0
    rw [hrecs2_perm.mem_iff] at hr
    have hmk_dart : ∀ a b, a < nB → b < nB → a < b → (S.graph.torso B).Adj (vOld a) (vOld b) →
        ∃ rd ∈ recs2Sorted nB P_0 numC N embR C_B,
          rd.getD 0 0 = a ∧ rd.getD 1 0 = b ∧ rd.getD 2 0 % 3 = 0 := by
      intro a b ha hb hab hadj
      obtain ⟨d, hd, hdo, hdt⟩ := hP0_complete a ha b hb (Or.inl hadj)
      refine ⟨[a, b, 3 * d], hrecs2_perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ ?_)), rfl, rfl, by simp⟩
      simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range]
      exact ⟨d, hd, by rw [hdo, hdt, ite_pos' hab]; simp⟩
    rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exfalso; simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d, _, hr_d⟩ := h1; split_ifs at hr_d
        · simp only [List.mem_singleton] at hr_d; subst hr_d; simp at hne0
        · simp at hr_d
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hr_c⟩ := h2; split_ifs at hr_c with h2l hba
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have h0B := hNc_sub_B c hc _ hm0; have h1B := hNc_sub_B c hc _ hm1
          rw [hembR_eq _ h0B, hembR_eq _ h1B] at hba ⊢
          have hne : (N c).getD 1 0 ≠ (N c).getD 0 0 := fun h => by
            have := congrArg vNew h; wr_omega
          exact hmk_dart _ _ (hvOld_vNew _ h1B).1 (hvOld_vNew _ h0B).1 hba
            (by rw [(hvOld_vNew _ h1B).2, (hvOld_vNew _ h0B).2]; exact hNc_torso_adj c hc _ hm1 _ hm0 hne)
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have h0B := hNc_sub_B c hc _ hm0; have h1B := hNc_sub_B c hc _ hm1
          have hnd := (hComp.2.2.2.2.2.2.2 c hc).1
          have hne : (N c).getD 0 0 ≠ (N c).getD 1 0 := fun h => by
            rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
            have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
          rw [hembR_eq _ h0B, hembR_eq _ h1B] at hba ⊢
          have hlt : vNew ((N c).getD 0 0) < vNew ((N c).getD 1 0) := by
            have hne' : vNew ((N c).getD 0 0) ≠ vNew ((N c).getD 1 0) := fun h =>
              hne (by rw [← (hvOld_vNew _ h0B).2, ← (hvOld_vNew _ h1B).2, h])
            wr_omega
          exact hmk_dart _ _ (hvOld_vNew _ h0B).1 (hvOld_vNew _ h1B).1 hlt
            (by rw [(hvOld_vNew _ h0B).2, (hvOld_vNew _ h1B).2]; exact hNc_torso_adj c hc _ hm0 _ hm1 hne)
        · simp at hr_c
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hr_j⟩ := h3
      obtain ⟨hjOrig, h1B, h2B, he1, he2⟩ := hCB_edge_spec j hj
      split_ifs at hr_j with heq hlt
      · simp at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have hlt1 := (hvOld_vNew _ h1B).1; have hlt2 := (hvOld_vNew _ h2B).1
        rw [he1, he2] at hlt ⊢
        have hne : (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 ≠ (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 := fun h => by
          have := congrArg vNew h; wr_omega
        have hadj : (S.graph.torso B).Adj (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2
            (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 :=
          ⟨hne, h2B, h1B, Or.inl ⟨hne, S.graph.edge ⟨origE.getD j 0, hjOrig⟩, List.getElem_mem hjOrig, Or.inr ⟨rfl, rfl⟩⟩⟩
        exact hmk_dart _ _ hlt2 hlt1 hlt (by rwa [(hvOld_vNew _ h2B).2, (hvOld_vNew _ h1B).2])
      · simp only [List.mem_singleton] at hr_j; subst hr_j
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have hlt1 := (hvOld_vNew _ h1B).1; have hlt2 := (hvOld_vNew _ h2B).1
        rw [he1, he2] at heq hlt ⊢
        have hlt' : vNew (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 < vNew (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 := by wr_omega
        have hne : (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 ≠ (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 := fun h => by
          have := congrArg vNew h; wr_omega
        have hadj : (S.graph.torso B).Adj (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1
            (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 :=
          ⟨hne, h1B, h2B, Or.inl ⟨hne, S.graph.edge ⟨origE.getD j 0, hjOrig⟩, List.getElem_mem hjOrig, Or.inl ⟨rfl, rfl⟩⟩⟩
        exact hmk_dart _ _ hlt1 hlt2 hlt' (by rwa [(hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2])
  -- Invoke the three scan characterizations at `i = 0`!
  have hcur3_0 : ∀ (hi : 0 < (recs3Sorted nB triRecs numC N embR).length),
      ((recs3Sorted nB triRecs numC N embR).getD 0 []).getD 3 0 % 2 = 1 →
      ∃ rf ∈ recs3Sorted nB triRecs numC N embR,
        rf.getD 0 0 = ((recs3Sorted nB triRecs numC N embR).getD 0 []).getD 0 0 ∧
        rf.getD 1 0 = ((recs3Sorted nB triRecs numC N embR).getD 0 []).getD 1 0 ∧
        rf.getD 2 0 = ((recs3Sorted nB triRecs numC N embR).getD 0 []).getD 2 0 ∧
        rf.getD 3 0 = 2 * 0 := by
    intro hi hodd0; exfalso
    obtain ⟨rf, hrf_m, hrf0, hrf1, hrf2, hrf_ev⟩ :=
      hface_ex3 ((recs3Sorted nB triRecs numC N embR)[0]'hi) (List.getElem_mem hi)
        (by rw [← List.getD_eq_getElem _ _ hi]; exact hodd0)
    obtain ⟨tf, htf, hrf_eq⟩ := List.mem_iff_getElem.mp hrf_m
    cases tf with
    | zero => rw [List.getD_eq_getElem _ _ hi, hrf_eq] at hodd0; wr_omega
    | succ tf' =>
      have hl := List.pairwise_iff_getElem.mp (recs3Sorted_pairwise (fun r hr => (htri_keys r hr).2.2.2) numC N embR)
        0 (tf' + 1) hi htf (by wr_omega)
      rw [hrf_eq] at hl; unfold Lex3 at hl
      rw [← List.getD_eq_getElem (recs3Sorted nB triRecs numC N embR) [] hi] at hrf0 hrf1 hrf2
      rcases hl with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;>
        ((try rw [← List.getD_eq_getElem (recs3Sorted nB triRecs numC N embR) [] hi] at h); wr_omega)
  have hcur2_0 : ∀ (hi : 0 < (recs2Sorted nB P_0 numC N embR C_B).length),
      ((recs2Sorted nB P_0 numC N embR C_B).getD 0 []).getD 2 0 % 3 ≠ 0 →
      ∃ rd ∈ recs2Sorted nB P_0 numC N embR C_B,
        rd.getD 0 0 = ((recs2Sorted nB P_0 numC N embR C_B).getD 0 []).getD 0 0 ∧
        rd.getD 1 0 = ((recs2Sorted nB P_0 numC N embR C_B).getD 0 []).getD 1 0 ∧
        rd.getD 2 0 = 3 * 0 := by
    intro hi hne0; exfalso
    obtain ⟨rd, hrd_m, hrd0, hrd1, hrd_z⟩ :=
      hdart_ex2 ((recs2Sorted nB P_0 numC N embR C_B)[0]'hi) (List.getElem_mem hi)
        (by rw [← List.getD_eq_getElem _ _ hi]; exact hne0)
    obtain ⟨td, htd, hrd_eq⟩ := List.mem_iff_getElem.mp hrd_m
    cases td with
    | zero => rw [List.getD_eq_getElem _ _ hi, hrd_eq] at hne0; wr_omega
    | succ td' =>
      have hl := List.pairwise_iff_getElem.mp (recs2Sorted_pairwise nB P_0 numC N embR C_B)
        0 (td' + 1) hi htd (by wr_omega)
      rw [hrd_eq] at hl; unfold Lex2 at hl
      rw [← List.getD_eq_getElem (recs2Sorted nB P_0 numC N embR C_B) [] hi] at hrd0 hrd1
      rcases hl with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;>
        ((try rw [← List.getD_eq_getElem (recs2Sorted nB P_0 numC N embR C_B) [] hi] at h); wr_omega)
  obtain ⟨hc3_len, hk3_nd, hk3_mem, hc3_get⟩ :=
    scanCells3_char (P_0 := P_0) (origV := origV) (V := V) (E := E)
      (recs3Sorted_pairwise (fun r hr => (htri_keys r hr).2.2.2) numC N embR) hface_ex3 0 0 (Nat.zero_le _) hcur3_0 (by wr_omega)
  obtain ⟨hc2_len, hk2_nd, hk2_mem, hc2_get⟩ :=
    scanCells2_char (origV := origV) (origE := origE) (V := V) (E := E)
      (recs2Sorted_pairwise nB P_0 numC N embR C_B) hdart_ex2 0 0 (Nat.zero_le _) hcur2_0 (by wr_omega)
  obtain ⟨hc10_len, hk10_nd, hk10_mem, hc10_get⟩ :=
    scanCells10_char (origV := origV) (origE := origE) (V := V) (E := E)
      (recs10Sorted_pairwise nB numC N embR C_B) 0 (Nat.zero_le _) (by wr_omega)
  have hpl3 : scanCells3 P_0 origV V E (recs3Sorted nB triRecs numC N embR) 0 0 = plan.cells3 := rfl
  have hpl2 : scanCells2 origV origE V E (recs2Sorted nB P_0 numC N embR C_B) 0 0 = plan.cells2 := rfl
  have hpl10 : scanCells10 origV origE V E (recs10Sorted nB numC N embR C_B) 0 = plan.cells10 := rfl
  rw [hpl3] at hc3_len hc3_get
  rw [hpl2] at hc2_len hc2_get
  rw [hpl10] at hc10_len hc10_get
  clear hpl3 hpl2 hpl10
  -- Helper: decode every record in `recs3Sorted` / `recs2Sorted` / `recs10Sorted`!
  have hdec3_odd : ∀ r ∈ recs3Sorted nB triRecs numC N embR, r.getD 3 0 % 2 = 1 →
      let c := r.getD 3 0 / 2
      c < numC ∧ (N c).length = 3 ∧
      sort3 (vNew ((N c).getD 0 0)) (vNew ((N c).getD 1 0)) (vNew ((N c).getD 2 0)) =
        [r.getD 0 0, r.getD 1 0, r.getD 2 0] := by
    intro r hr hodd
    rw [hrecs3_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exfalso; have := (htri_keys r h1).2.2.2; wr_omega
    · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, hc, hr_c⟩ := h2; split_ifs at hr_c with h3
      · simp only [List.mem_singleton] at hr_c; subst hr_c
        have h3l : (sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
            (embR.getD ((N c).getD 2 0) 0)).length = 3 := length_sort3 ..
        have ht : (sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
            (embR.getD ((N c).getD 2 0) 0) ++ [2 * c + 1]).getD 3 0 = 2 * c + 1 := by
          rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero]
        have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm2 : (N c).getD 2 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hc_eq : (sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
            (embR.getD ((N c).getD 2 0) 0) ++ [2 * c + 1]).getD 3 0 / 2 = c := by rw [ht]; wr_omega
        refine ⟨by rw [hc_eq]; exact hc, by rw [hc_eq]; exact h3, ?_⟩
        rw [hc_eq, ← hembR_eq _ (hNc_sub_B c hc _ hm0), ← hembR_eq _ (hNc_sub_B c hc _ hm1),
          ← hembR_eq _ (hNc_sub_B c hc _ hm2), sort3_eq_triple]
        exact ⟨(List.getD_append _ _ _ _ (by wr_omega)).symm, (List.getD_append _ _ _ _ (by wr_omega)).symm,
               (List.getD_append _ _ _ _ (by wr_omega)).symm⟩
      · simp at hr_c
  have hdec3_ev : ∀ rf ∈ recs3Sorted nB triRecs numC N embR, ∀ z, rf.getD 3 0 = 2 * z →
      ∃ hz : z < 2 * P_0.m,
        let f_T : Fin P_0.toMap.F := ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_out0 : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_T = 3 ∧ ¬ P_0.toMap.SameFace f_out0 f_T ∧
        sort3 (P_0.origin z) (P_0.origin (evenFaceNext P_0 z))
          (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z))) = [rf.getD 0 0, rf.getD 1 0, rf.getD 2 0] := by
    intro rf hrf z htag
    rw [hrecs3_perm.mem_iff] at hrf
    rcases List.mem_append.mp hrf with h1 | h2
    · obtain ⟨s0, s1, s2, z', hz', hrf_eq, hs01, hs12, hfl', hno', hset'⟩ := htri_props.1 rf h1
      have htz : rf.getD 3 0 = 2 * z' := by rw [hrf_eq]; rfl
      have hzz : z' = z := by wr_omega
      subst hzz
      have hstep1 : (P_0.toMap.faceStep ⟨2 * z', by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 = evenFaceNext P_0 z' := by
        have h1 := toMap_faceStep_iterate_even hP0 hz' 1
        have : P_0.toMap.faceStep ⟨2 * z', by dsimp [PosRot.toMap]; wr_omega⟩ =
            P_0.toMap.faceStep^[1] ⟨2 * z', by dsimp [PosRot.toMap]; wr_omega⟩ := rfl
        rw [this, h1]; dsimp; wr_omega
      have hstep2 : (P_0.toMap.faceStep^[2] ⟨2 * z', by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 =
          evenFaceNext P_0 (evenFaceNext P_0 z') := by
        rw [toMap_faceStep_iterate_even hP0 hz' 2]; dsimp; wr_omega
      rw [hstep1, hstep2] at hset'
      obtain ⟨hne01, hne12, hne20⟩ := htri_corners_nd z' hz' hfl'
      refine ⟨hz', hfl', hno', ?_⟩
      rw [hrf_eq]; exact sort3_eq_of_set_eq hs01 hs12 hne01 hne12 hne20 hset'
    · exfalso; simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨c, _, hr_c⟩ := h2; split_ifs at hr_c with h3
      · simp only [List.mem_singleton] at hr_c; subst hr_c
        have h3l : (sort3 (embR.getD ((N c).getD 0 0) 0) (embR.getD ((N c).getD 1 0) 0)
            (embR.getD ((N c).getD 2 0) 0)).length = 3 := length_sort3 ..
        rw [List.getD_append_right _ _ _ _ (by wr_omega), h3l, Nat.sub_self, List.getD_cons_zero] at htag; wr_omega
      · simp at hr_c
  -- Helper: decode records in `recs2Sorted` and `recs10Sorted`!
  have hdec2_0 : ∀ rd ∈ recs2Sorted nB P_0 numC N embR C_B, ∀ d, rd.getD 2 0 = 3 * d →
      d < 2 * P_0.m ∧ P_0.origin d = rd.getD 0 0 ∧ P_0.target d = rd.getD 1 0 ∧ rd.getD 0 0 < rd.getD 1 0 := by
    intro rd hrd d htag; rw [hrecs2_perm.mem_iff] at hrd
    rcases List.mem_append.mp hrd with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨d', hd', hr_d⟩ := h1; split_ifs at hr_d with hlt
        · simp only [List.mem_singleton] at hr_d; subst hr_d
          simp only [List.getD_cons_zero, List.getD_cons_succ] at htag ⊢
          have : d' = d := by wr_omega
          subst this; exact ⟨hd', rfl, rfl, hlt⟩
        · simp at hr_d
      · exfalso; simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, _, hr_c⟩ := h2; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at htag; wr_omega
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at htag; wr_omega
        · simp at hr_c
    · exfalso; simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, _, hr_j⟩ := h3; split_ifs at hr_j
      · simp at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j; simp only [List.getD_cons_zero, List.getD_cons_succ] at htag; wr_omega
      · simp only [List.mem_singleton] at hr_j; subst hr_j; simp only [List.getD_cons_zero, List.getD_cons_succ] at htag; wr_omega
  have hdec2_1 : ∀ r ∈ recs2Sorted nB P_0 numC N embR C_B, r.getD 2 0 % 3 = 1 →
      let c := r.getD 2 0 / 3
      c < numC ∧ (N c).length = 2 ∧
      (N c).toFinset = {vOld (r.getD 0 0), vOld (r.getD 1 0)} := by
    intro r hr h1; rw [hrecs2_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h0 | h2
      · exfalso; simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h0
        obtain ⟨d, _, hr_d⟩ := h0; split_ifs at hr_d
        · simp only [List.mem_singleton] at hr_d; subst hr_d; simp only [List.getD_cons_zero, List.getD_cons_succ] at h1; wr_omega
        · simp at hr_d
      · simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h2
        obtain ⟨c, hc, hr_c⟩ := h2; split_ifs at hr_c with h2l hba
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have hc_eq : ([embR.getD ((N c).getD 1 0) 0, embR.getD ((N c).getD 0 0) 0, 3 * c + 1]).getD 2 0 / 3 = c := by
            simp; wr_omega
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          refine ⟨by rw [hc_eq]; exact hc, by rw [hc_eq]; exact h2l, ?_⟩
          rw [hc_eq]; simp only [List.getD_cons_zero, List.getD_cons_succ,
            hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1),
            (hvOld_vNew _ (hNc_sub_B c hc _ hm0)).2, (hvOld_vNew _ (hNc_sub_B c hc _ hm1)).2]
          cases hNc : N c with
          | nil => simp [hNc] at h2l
          | cons a0 tl =>
            cases tl with
            | nil => simp [hNc] at h2l
            | cons a1 tl2 =>
              cases tl2 with
              | nil => ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
              | cons _ _ => simp [hNc] at h2l
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have hc_eq : ([embR.getD ((N c).getD 0 0) 0, embR.getD ((N c).getD 1 0) 0, 3 * c + 1]).getD 2 0 / 3 = c := by
            simp; wr_omega
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          refine ⟨by rw [hc_eq]; exact hc, by rw [hc_eq]; exact h2l, ?_⟩
          rw [hc_eq]; simp only [List.getD_cons_zero, List.getD_cons_succ,
            hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1),
            (hvOld_vNew _ (hNc_sub_B c hc _ hm0)).2, (hvOld_vNew _ (hNc_sub_B c hc _ hm1)).2]
          cases hNc : N c with
          | nil => simp [hNc] at h2l
          | cons a0 tl =>
            cases tl with
            | nil => simp [hNc] at h2l
            | cons a1 tl2 =>
              cases tl2 with
              | nil => ext x; simp [Finset.mem_insert, Finset.mem_singleton]
              | cons _ _ => simp [hNc] at h2l
        · simp at hr_c
    · exfalso; simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, _, hr_j⟩ := h3; split_ifs at hr_j
      · simp at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j; simp only [List.getD_cons_zero, List.getD_cons_succ] at h1; wr_omega
      · simp only [List.mem_singleton] at hr_j; subst hr_j; simp only [List.getD_cons_zero, List.getD_cons_succ] at h1; wr_omega
  have hdec2_2 : ∀ r ∈ recs2Sorted nB P_0 numC N embR C_B, r.getD 2 0 % 3 = 2 →
      let j := r.getD 2 0 / 3
      j < C_B.m ∧ ∃ hjOrig : origE.getD j 0 < S.graph.m,
        s((S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1, (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2) =
          s(vOld (r.getD 0 0), vOld (r.getD 1 0)) := by
    intro r hr h2; rw [hrecs2_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h12 | h3
    · rcases List.mem_append.mp h12 with h0 | h1
      · exfalso; simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at h0
        obtain ⟨d, _, hr_d⟩ := h0; split_ifs at hr_d
        · simp only [List.mem_singleton] at hr_d; subst hr_d; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
        · simp at hr_d
      · exfalso; simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range] at h1
        obtain ⟨c, _, hr_c⟩ := h1; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
        · simp at hr_c
    · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range] at h3
      obtain ⟨j, hj, hr_j⟩ := h3
      obtain ⟨hjOrig, h1B, h2B, he1, he2⟩ := hCB_edge_spec j hj
      split_ifs at hr_j with heq hlt
      · simp at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j
        have hj_eq : ([(C_B.edges.getD j (0, 0)).2, (C_B.edges.getD j (0, 0)).1, 3 * j + 2]).getD 2 0 / 3 = j := by simp; wr_omega
        have hj_eq' : (3 * j + 2) / 3 = j := by wr_omega
        refine ⟨by rw [hj_eq]; exact hj, by rw [hj_eq]; exact hjOrig, ?_⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, hj_eq', he1, he2,
          (hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2, Sym2.eq_swap]
      · simp only [List.mem_singleton] at hr_j; subst hr_j
        have hj_eq : ([(C_B.edges.getD j (0, 0)).1, (C_B.edges.getD j (0, 0)).2, 3 * j + 2]).getD 2 0 / 3 = j := by simp; wr_omega
        have hj_eq' : (3 * j + 2) / 3 = j := by wr_omega
        refine ⟨by rw [hj_eq]; exact hj, by rw [hj_eq]; exact hjOrig, ?_⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, hj_eq', he1, he2,
          (hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2]
  have hdec10_0 : ∀ r ∈ recs10Sorted nB numC N embR C_B, r.getD 1 0 % 3 = 0 →
      let c := r.getD 1 0 / 3
      c < numC ∧ (N c).length = 0 ∧ r.getD 0 0 = 0 := by
    intro r hr h0; rw [hrecs10_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h01 | h2
    · rcases List.mem_append.mp h01 with hc0 | hc1
      · simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hc0
        obtain ⟨c, hc, hr_c⟩ := hc0; split_ifs at hr_c with hl0
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have : ([0, 3 * c]).getD 1 0 / 3 = c := by simp
          exact ⟨by rw [this]; exact hc, by rw [this]; exact hl0, rfl⟩
        · simp at hr_c
      · exfalso; simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hc1
        obtain ⟨c, _, hr_c⟩ := hc1; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0; wr_omega
        · simp at hr_c
    · exfalso; simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨j, _, hr_j⟩ := h2; split_ifs at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j; simp only [List.getD_cons_zero, List.getD_cons_succ] at h0; wr_omega
      · simp at hr_j
  have hdec10_1 : ∀ r ∈ recs10Sorted nB numC N embR C_B, r.getD 1 0 % 3 = 1 →
      let c := r.getD 1 0 / 3
      c < numC ∧ (N c).length = 1 ∧ (N c).toFinset = {vOld (r.getD 0 0)} := by
    intro r hr h1; rw [hrecs10_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h01 | h2
    · rcases List.mem_append.mp h01 with hc0 | hc1
      · exfalso; simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hc0
        obtain ⟨c, _, hr_c⟩ := hc0; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at h1; wr_omega
        · simp at hr_c
      · simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hc1
        obtain ⟨c, hc, hr_c⟩ := hc1; split_ifs at hr_c with hl1
        · simp only [List.mem_singleton] at hr_c; subst hr_c
          have hc_eq : ([embR.getD ((N c).getD 0 0) 0, 3 * c + 1]).getD 1 0 / 3 = c := by simp; wr_omega
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          refine ⟨by rw [hc_eq]; exact hc, by rw [hc_eq]; exact hl1, ?_⟩
          rw [hc_eq]; simp only [List.getD_cons_zero, hembR_eq _ (hNc_sub_B c hc _ hm0),
            (hvOld_vNew _ (hNc_sub_B c hc _ hm0)).2]
          cases hNc : N c with
          | nil => simp [hNc] at hl1
          | cons a0 tl =>
            cases tl with
            | nil => simp
            | cons _ _ => simp [hNc] at hl1
        · simp at hr_c
    · exfalso; simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h2
      obtain ⟨j, _, hr_j⟩ := h2; split_ifs at hr_j
      · simp only [List.mem_singleton] at hr_j; subst hr_j; simp only [List.getD_cons_zero, List.getD_cons_succ] at h1; wr_omega
      · simp at hr_j
  have hdec10_2 : ∀ r ∈ recs10Sorted nB numC N embR C_B, r.getD 1 0 % 3 = 2 →
      let j := r.getD 1 0 / 3
      j < C_B.m ∧ ∃ hjOrig : origE.getD j 0 < S.graph.m,
        s((S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1, (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2) =
          s(vOld (r.getD 0 0), vOld (r.getD 0 0)) := by
    intro r hr h2; rw [hrecs10_perm.mem_iff] at hr
    rcases List.mem_append.mp hr with h01 | h2'
    · rcases List.mem_append.mp h01 with hc0 | hc1
      · exfalso; simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range] at hc0
        obtain ⟨c, _, hr_c⟩ := hc0; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
        · simp at hr_c
      · exfalso; simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range] at hc1
        obtain ⟨c, _, hr_c⟩ := hc1; split_ifs at hr_c
        · simp only [List.mem_singleton] at hr_c; subst hr_c; simp only [List.getD_cons_zero, List.getD_cons_succ] at h2; wr_omega
        · simp at hr_c
    · simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range] at h2'
      obtain ⟨j, hj, hr_j⟩ := h2'
      obtain ⟨hjOrig, h1B, h2B, he1, he2⟩ := hCB_edge_spec j hj
      split_ifs at hr_j with heq
      · simp only [List.mem_singleton] at hr_j; subst hr_j
        have hj_eq : ([(C_B.edges.getD j (0, 0)).1, 3 * j + 2]).getD 1 0 / 3 = j := by simp; wr_omega
        have hj_eq' : (3 * j + 2) / 3 = j := by wr_omega
        refine ⟨by rw [hj_eq]; exact hj, by rw [hj_eq]; exact hjOrig, ?_⟩
        have h12 : (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2 = (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1 := by
          rw [← (hvOld_vNew _ h1B).2, ← (hvOld_vNew _ h2B).2, ← he1, ← he2, heq]
        simp only [List.getD_cons_zero, List.getD_cons_succ, hj_eq', he1, (hvOld_vNew _ h1B).2, h12]
      · simp at hr_j
  have hmem_origE : ∀ j (hj : j < S.graph.m),
      (S.graph.edge ⟨j, hj⟩).1 ∈ B → (S.graph.edge ⟨j, hj⟩).2 ∈ B → j ∈ origE := fun j hj h1B h2B => by
    rw [horigE, Wram.mem_subOrigE_iff]; refine ⟨hj, decide_eq_true ?_⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact ⟨((hP_iff _).mp h1B).2, ((hP_iff _).mp h2B).2⟩
  exact ⟨hS, hΩ4, hB, hComp, hP0, hCl0, hχ0, hP0_n, hP0_edge, hd_0, hf_out0,
    fun v hv => ((hP_iff v).mp hv).1, hvOld_mem, hvNew_vOld, hvOld_vNew, hembR_eq,
    hNc_le3, hNc_sub_B, hCB_m, hCB_edge_spec, hmem_origE,
    hrecs3_keys, hrecs3_perm, hrecs2_perm, hrecs10_keys, hrecs10_perm, htri_corners_nd,
    hc3_len, hk3_nd, hk3_mem, hc3_get, hc2_len, hk2_nd, hk2_mem, hc2_get,
    hc10_len, hk10_nd, hk10_mem, hc10_get,
    hdec3_odd, hdec3_ev, hdec2_0, hdec2_1, hdec2_2, hdec10_0, hdec10_1, hdec10_2⟩

/-! ## Section 7: Linear size bounds for `diskOutputRendition` on `diskGroupPlan` -/

theorem length_cell_encode (c : Cell) :
    c.encode.length = 4 + c.ports.length + c.verts.length + c.edges.length := by
  simp [Cell.encode, encList]; wr_omega

theorem length_rendition_encode (R : Rendition) :
    R.encode.length = R.map.encode.length + 3 + (R.cells.map fun c => c.encode.length).sum := by
  have hflat : (R.cells.flatMap Cell.encode).length = (R.cells.map fun c => c.encode.length).sum := by
    induction R.cells with
    | nil => simp
    | cons c cs ih => simp [List.flatMap_cons, ih]
  simp only [Rendition.encode, List.length_append, List.length_cons, List.length_nil, hflat]
  wr_omega

/-- Linear bound on `P_fin.m` and `R.encode.length` for `diskOutputRendition` on `diskGroupPlan`. -/
theorem diskGroupPlan_size_bounds {S : Society} {nB numC : ℕ} {P_0 : PosRot}
    {origV origE embR L : List ℕ} {N : ℕ → List ℕ} {C_B : Graph} {triRecs : List (List ℕ)}
    (hnB : nB ≤ S.graph.n) (hnumC : numC ≤ S.graph.n) (hCBm : C_B.m ≤ S.graph.m)
    (hP0m : P_0.m ≤ S.graph.m + 5 * S.graph.n)
    (hrecs3_perm : (recs3Sorted nB triRecs numC N embR).Perm (recs3Raw triRecs numC N embR))
    (hrecs2_perm : (recs2Sorted nB P_0 numC N embR C_B).Perm (recs2Raw P_0 numC N embR C_B))
    (hrecs10_perm : (recs10Sorted nB numC N embR C_B).Perm (recs10Raw numC N embR C_B))
    (htri_even : ∀ r ∈ triRecs, r.getD 3 0 % 2 = 0) :
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let plan := diskGroupPlan nB P_0 origV origE embR numC N V E C_B triRecs
    plan.cells3.length ≤ S.graph.n ∧
    plan.cells2.length ≤ S.graph.n + S.graph.m ∧
    plan.cells10.length ≤ S.graph.n + S.graph.m ∧
    (diskParDarts P_0 nB plan).length ≤ 2 * S.graph.n + S.graph.m ∧
    (diskLoopDarts P_0 plan).length ≤ S.graph.n + S.graph.m ∧
    P_0.m + (diskParDarts P_0 nB plan).length + (diskLoopDarts P_0 plan).length ≤
      8 * S.graph.n + 3 * S.graph.m := by
  intro V E plan
  have hc3 : plan.cells3.length ≤ numC := by
    have h1 := length_scanCells3_le P_0 origV V E (recs3Sorted nB triRecs numC N embR) 0 0
    simp only [List.drop_zero] at h1
    have h2 : ((recs3Sorted nB triRecs numC N embR).filter fun r => decide (r.getD 3 0 % 2 = 1)).length =
        ((recs3Raw triRecs numC N embR).filter fun r => decide (r.getD 3 0 % 2 = 1)).length :=
      (hrecs3_perm.filter _).length_eq
    have htri0 : (triRecs.filter fun r => decide (r.getD 3 0 % 2 = 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r hr; have := htri_even r hr; simp only [decide_eq_true_eq]; wr_omega
    have h3 : ((recs3Raw triRecs numC N embR).filter fun r => decide (r.getD 3 0 % 2 = 1)).length ≤ numC := by
      unfold recs3Raw; rw [List.filter_append, List.length_append, htri0, Nat.zero_add]
      exact (List.length_filter_le ..).trans (length_comp3RecsPrefix_le N embR numC)
    dsimp only [plan, diskGroupPlan]; wr_omega
  have hc2 : plan.cells2.length ≤ numC + C_B.m := by
    have h1 := length_scanCells2_le origV origE V E (recs2Sorted nB P_0 numC N embR C_B) 0 0
    simp only [List.drop_zero] at h1
    have h2 : ((recs2Sorted nB P_0 numC N embR C_B).filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).length =
        ((recs2Raw P_0 numC N embR C_B).filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).length :=
      (hrecs2_perm.filter _).length_eq
    have hd0 : ((dart2RecsPrefix P_0 (2 * P_0.m)).filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r hr; simp only [dart2RecsPrefix, List.mem_flatMap, List.mem_range] at hr
      obtain ⟨d, _, hd⟩ := hr; split_ifs at hd <;> simp_all
    have h3 : ((recs2Raw P_0 numC N embR C_B).filter fun r => decide (r.getD 2 0 % 3 ≠ 0)).length ≤ numC + C_B.m := by
      unfold recs2Raw; rw [List.filter_append, List.filter_append, List.length_append, List.length_append, hd0, Nat.zero_add]
      have ha := (List.length_filter_le (fun r : List ℕ => decide (r.getD 2 0 % 3 ≠ 0)) (comp2RecsPrefix N embR numC)).trans
        (length_comp2RecsPrefix_le N embR numC)
      have hb := (List.length_filter_le (fun r : List ℕ => decide (r.getD 2 0 % 3 ≠ 0)) (edge2RecsPrefix C_B C_B.m)).trans
        (length_edge2RecsPrefix_le C_B C_B.m)
      wr_omega
    dsimp only [plan, diskGroupPlan]; wr_omega
  have hc10 : plan.cells10.length ≤ numC + C_B.m := by
    have h1 := length_scanCells10_le origV origE V E (recs10Sorted nB numC N embR C_B) 0
    rw [Nat.sub_zero, hrecs10_perm.length_eq] at h1
    -- `comp0RecsPrefix` and `comp1RecsPrefix` are disjoint (a component can't have both length 0 and length 1)!
    have hdisj : ∀ m, (comp0RecsPrefix N m).length + (comp1RecsPrefix N embR m).length ≤ m := by
      intro m
      induction m with
      | zero => simp [comp0RecsPrefix, comp1RecsPrefix]
      | succ k ih =>
        have h0s : (comp0RecsPrefix N (k + 1)).length =
            (comp0RecsPrefix N k).length + (if (N k).length = 0 then 1 else 0) := by
          unfold comp0RecsPrefix; rw [List.range_succ, List.flatMap_append, List.length_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; split_ifs <;> simp
        have h1s : (comp1RecsPrefix N embR (k + 1)).length =
            (comp1RecsPrefix N embR k).length + (if (N k).length = 1 then 1 else 0) := by
          unfold comp1RecsPrefix; rw [List.range_succ, List.flatMap_append, List.length_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; split_ifs <;> simp
        rw [h0s, h1s]; split_ifs <;> wr_omega
    have hlen_raw : (recs10Raw numC N embR C_B).length ≤ numC + C_B.m := by
      unfold recs10Raw; rw [List.length_append, List.length_append]
      have := hdisj numC
      have := length_loop1RecsPrefix_le C_B C_B.m; wr_omega
    dsimp only [plan, diskGroupPlan]; wr_omega
  refine ⟨by wr_omega, by wr_omega, by wr_omega, ?_, ?_, ?_⟩
  · simp [diskParDarts]; wr_omega
  · simp [diskLoopDarts]; wr_omega
  · simp [diskParDarts, diskLoopDarts]; wr_omega

end

end MinorDecomp
