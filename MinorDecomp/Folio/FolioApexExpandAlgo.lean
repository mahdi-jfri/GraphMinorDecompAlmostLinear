/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Grid.ApexGridSpec
public import MinorDecomp.Wram.Incidence
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import MinorDecomp.Wram.SimpleShadow
import WordRAM.Sep.Tactic
import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastNames
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Marker-Stop Expansion and Single-Pass Join Scan (the apex-or-folio step of Lemma 14.1)

This file implements and verifies the marker-report expansion and single-pass join scan used in
our formalization's proof of Lemma 14.1 (`RootedMinor`, Section 14, which invokes
`[KPS, Theorem 3.8]`).

It provides:
1. **Constant-time edge classifier (`classifyApexEdge`, `classifyApexEdge_iff`):**
   For `p ≥ 2` and distinct branch indices `a, b < p^2 + 1`, determines in `O(1)` time whether
   `{a, b}` is an edge of `apexGrid p` and, if so, returns its exact index `< (apexGrid p).m`.
2. **Pure expansion and single-pass join scan (`expandBranchList`, `scanApexJoins`,
   `expandedApexModel_isAnswer`):**
   Given valid quotient branches `B : ℕ → List ℕ` of an `apexGrid p`-minor in `Q - X` (as returned
   by `BagQuery` on `apexGridBagFormula p`), expands marker `y` to the connected hidden suffix `U`,
   maps non-marker vertices back to `G` via `origV`, scans `G.edges` once to populate the joining
   edge indices, and proves `IsFolioApexAnswer b G X d p (1 :: M'.encode)`.
3. **Verified parameter-free Word-RAM module (`folioApexExpandMod`):**
   Executes the expansion and join scan in deterministic `O(G.n + G.m + p^2 + 1)` time with zero
   baked-in parameters (`folioApexExpandMod_noRand`, `folioApexExpandMod_names_nodup`,
   `folioApexExpandMod_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

namespace FolioApexExpand

/-! ## Section 1: Constant-time edge classifier for `apexGrid p` -/

/-- Exact number of edges of `apexGrid p`: `2 * p * (p - 1) + p * p`. -/
def apexEdgeCount (p : ℕ) : ℕ :=
  2 * (p * (p - 1)) + p * p

lemma apexEdgeCount_eq (p : ℕ) : apexEdgeCount p = (apexGrid p).m := by
  rw [apexGrid_m_eq, grid_m_eq]; rfl

/-- Constant-time classifier for pairs `(a, b)` of vertices of `apexGrid p`: returns the exact edge
index `< (apexGrid p).m` if `{a, b}` is an edge of `apexGrid p`, and `apexEdgeCount p` otherwise. -/
def classifyApexEdge (p a b : ℕ) : ℕ :=
  let pp := p * p
  let pm1 := p - 1
  let gridM := 2 * (p * pm1)
  let apexM := gridM + pp
  let lo := if b < a then b else a
  let hi := if b < a then a else b
  if hi = pp then
    if lo < pp then gridM + lo else apexM
  else
    let r1 := lo / p
    let c1 := lo % p
    let r2 := hi / p
    let c2 := hi % p
    if r1 = r2 ∧ c1 + 1 = c2 ∧ r1 < p ∧ c2 < p then
      r1 * pm1 + c1
    else if r1 + 1 = r2 ∧ c1 = c2 ∧ r2 < p ∧ c1 < p then
      p * pm1 + r1 * p + c1
    else
      apexM

lemma classifyApexEdge_symm (p a b : ℕ) :
    classifyApexEdge p a b = classifyApexEdge p b a := by
  unfold classifyApexEdge
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [hlt, Nat.not_lt.mpr (le_of_lt hlt)]
  · simp
  · simp [hgt, Nat.not_lt.mpr (le_of_lt hgt)]

/-- If `classifyApexEdge p a b < (apexGrid p).m`, then the corresponding edge of `apexGrid p`
joins `a` and `b`. -/
public theorem classifyApexEdge_sound {p a b : ℕ} (hp : 2 ≤ p)
    (ha : a < p * p + 1) (hb : b < p * p + 1)
    (hlt : classifyApexEdge p a b < (apexGrid p).m) :
    Joins ((apexGrid p).edge ⟨classifyApexEdge p a b, hlt⟩) a b := by
  have hp0 : 0 < p := by wr_omega
  have hlt' : classifyApexEdge p a b < apexEdgeCount p := apexEdgeCount_eq p ▸ hlt
  have hsym : ∀ x y, x ≤ y → x < p * p + 1 → y < p * p + 1 →
      (h : classifyApexEdge p x y < (apexGrid p).m) →
      Joins ((apexGrid p).edge ⟨classifyApexEdge p x y, h⟩) x y := by
    intro x y hxy hx hy h
    have hnot : ¬ y < x := Nat.not_lt.mpr hxy
    have hEq : classifyApexEdge p x y =
        if y = p * p then (if x < p * p then 2 * (p * (p - 1)) + x else apexEdgeCount p)
        else if x / p = y / p ∧ x % p + 1 = y % p ∧ x / p < p ∧ y % p < p then
          (x / p) * (p - 1) + x % p
        else if x / p + 1 = y / p ∧ x % p = y % p ∧ y / p < p ∧ x % p < p then
          p * (p - 1) + (x / p) * p + x % p
        else apexEdgeCount p := by
      simp [classifyApexEdge, hnot, apexEdgeCount]
    by_cases hypp : y = p * p
    · subst hypp
      by_cases hxpp : x < p * p
      · have hval : classifyApexEdge p x (p * p) = apexEdgeIdx p x := by
          rw [hEq]; simp only [↓reduceIte, hxpp, apexEdgeIdx, grid_m_eq]
        obtain ⟨hidx, hedge⟩ := apexGrid_edges_apex hxpp
        have hfin : (⟨classifyApexEdge p x (p * p), h⟩ : Fin (apexGrid p).m) = ⟨apexEdgeIdx p x, hidx⟩ :=
          Fin.ext hval
        rw [hfin, hedge]
        exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        have : classifyApexEdge p x (p * p) = apexEdgeCount p := by
          rw [hEq]; simp only [↓reduceIte, hxpp]
        rw [← apexEdgeCount_eq p] at h; wr_omega
    · have hylt : y < p * p := by wr_omega
      have hxlt : x < p * p := by wr_omega
      have hx_eq : gridVertex p (x / p) (x % p) = x := by
        unfold gridVertex; rw [mul_comm, Nat.div_add_mod]
      have hy_eq : gridVertex p (y / p) (y % p) = y := by
        unfold gridVertex; rw [mul_comm, Nat.div_add_mod]
      by_cases hH : x / p = y / p ∧ x % p + 1 = y % p ∧ x / p < p ∧ y % p < p
      · have hval : classifyApexEdge p x y = gridHorizIdx p (x / p) (x % p) := by
          rw [hEq, ite_eq_right hypp, ite_eq_left hH]; rfl
        obtain ⟨hg, hedgeG⟩ := grid_edges_horiz hH.2.2.1 (by wr_omega : x % p + 1 < p)
        obtain ⟨ha', hedgeA⟩ := apexGrid_edges_grid hg
        have hfin : (⟨classifyApexEdge p x y, h⟩ : Fin (apexGrid p).m) =
            ⟨gridHorizIdx p (x / p) (x % p), ha'⟩ := Fin.ext hval
        rw [hfin, hedgeA, hedgeG, hx_eq, hH.1, hH.2.1, hy_eq]
        exact Or.inl ⟨rfl, rfl⟩
      · by_cases hV : x / p + 1 = y / p ∧ x % p = y % p ∧ y / p < p ∧ x % p < p
        · have hval : classifyApexEdge p x y = gridVertIdx p (x / p) (x % p) := by
            rw [hEq, ite_eq_right hypp, ite_eq_right hH, ite_eq_left hV]; rfl
          obtain ⟨hg, hedgeG⟩ := grid_edges_vert (by wr_omega : x / p + 1 < p) hV.2.2.2
          obtain ⟨ha', hedgeA⟩ := apexGrid_edges_grid hg
          have hfin : (⟨classifyApexEdge p x y, h⟩ : Fin (apexGrid p).m) =
              ⟨gridVertIdx p (x / p) (x % p), ha'⟩ := Fin.ext hval
          rw [hfin, hedgeA, hedgeG, hx_eq, hV.1, hV.2.1, hy_eq]
          exact Or.inl ⟨rfl, rfl⟩
        · exfalso
          have : classifyApexEdge p x y = apexEdgeCount p := by
            rw [hEq, ite_eq_right hypp, ite_eq_right hH, ite_eq_right hV]
          rw [← apexEdgeCount_eq p] at h; wr_omega
  rcases le_total a b with hab | hba
  · exact hsym a b hab ha hb hlt
  · have hlt_ba : classifyApexEdge p b a < (apexGrid p).m := by
      rwa [classifyApexEdge_symm p b a]
    have hj := hsym b a hba hb ha hlt_ba
    have hfin : (⟨classifyApexEdge p a b, hlt⟩ : Fin (apexGrid p).m) =
        ⟨classifyApexEdge p b a, hlt_ba⟩ := Fin.ext (classifyApexEdge_symm p a b)
    rw [hfin]
    exact Or.symm hj

/-- Completeness of `classifyApexEdge`: for every edge `j` of `apexGrid p`, if `Joins ((apexGrid p).edge j) a b`
then `classifyApexEdge p a b = j.1`. -/
public theorem classifyApexEdge_complete {p a b : ℕ} (hp : 2 ≤ p)
    {j : Fin (apexGrid p).m} (hj : Joins ((apexGrid p).edge j) a b) :
    classifyApexEdge p a b = j.1 := by
  have hmain : ∀ x y, (apexGrid p).edge j = (x, y) → classifyApexEdge p x y = j.1 := by
    intro x y hedge
    have hmem : (x, y) ∈ (apexGrid p).edges := hedge ▸ List.getElem_mem j.2
    have hj_lt := j.2
    by_cases hjG : j.1 < (grid p p).m
    · have hj_eq : (apexGrid p).edge j = (grid p p).edge ⟨j.1, hjG⟩ := by
        obtain ⟨ha', heq⟩ := apexGrid_edges_grid hjG
        exact (congrArg (apexGrid p).edge (Fin.ext rfl : j = ⟨j.1, ha'⟩)).trans heq
      rw [hj_eq] at hedge
      have hgm := grid_m_eq p
      by_cases hjH : j.1 < p * (p - 1)
      · let r := j.1 / (p - 1)
        let c := j.1 % (p - 1)
        have hpm1 : 0 < p - 1 := by wr_omega
        have hr : r < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hc : c < p - 1 := Nat.mod_lt _ hpm1
        have hj_idx : gridHorizIdx p r c = j.1 := by
          unfold gridHorizIdx; exact Nat.div_add_mod' j.1 (p - 1)
        obtain ⟨hg, hgh⟩ := grid_edges_horiz hr (by wr_omega : c + 1 < p)
        have hfin : (⟨j.1, hjG⟩ : Fin (grid p p).m) = ⟨gridHorizIdx p r c, hg⟩ := Fin.ext hj_idx.symm
        rw [hfin, hgh] at hedge
        injection hedge with hx hy
        subst hx; subst hy
        have hxy_le : gridVertex p r c ≤ gridVertex p r (c + 1) := by unfold gridVertex; wr_omega
        have hnot : ¬ gridVertex p r (c + 1) < gridVertex p r c := Nat.not_lt.mpr hxy_le
        have hlt2 : gridVertex p r (c + 1) < p * p := gridVertex_lt hr (by wr_omega)
        have hdiv1 : gridVertex p r c / p = r := by
          unfold gridVertex
          rw [mul_comm r p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.add_zero]
        have hmod1 : gridVertex p r c % p = c := by
          unfold gridVertex
          rw [mul_comm r p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]
        have hdiv2 : gridVertex p r (c + 1) / p = r := by
          unfold gridVertex
          rw [mul_comm r p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.add_zero]
        have hmod2 : gridVertex p r (c + 1) % p = c + 1 := by
          unfold gridVertex
          rw [mul_comm r p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]
        simp only [classifyApexEdge, hnot, ↓reduceIte, Nat.ne_of_lt hlt2, hdiv1, hmod1, hdiv2, hmod2,
          hr, show c + 1 < p by wr_omega, and_self]
        exact hj_idx
      · have hmc : (p - 1) * p = p * (p - 1) := mul_comm _ _
        have hjV : j.1 - p * (p - 1) < (p - 1) * p := by wr_omega
        let t := j.1 - p * (p - 1)
        let r := t / p
        let c := t % p
        have hr : r < p - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hc : c < p := Nat.mod_lt _ (by wr_omega)
        have hj_idx : gridVertIdx p r c = j.1 := by
          unfold gridVertIdx
          have hdm : r * p + c = t := Nat.div_add_mod' t p
          wr_omega
        obtain ⟨hg, hgv⟩ := grid_edges_vert (by wr_omega : r + 1 < p) hc
        have hfin : (⟨j.1, hjG⟩ : Fin (grid p p).m) = ⟨gridVertIdx p r c, hg⟩ := Fin.ext hj_idx.symm
        rw [hfin, hgv] at hedge
        injection hedge with hx hy
        subst hx; subst hy
        have hxy_le : gridVertex p r c ≤ gridVertex p (r + 1) c := by
          unfold gridVertex; wr_nlinarith
        have hnot : ¬ gridVertex p (r + 1) c < gridVertex p r c := Nat.not_lt.mpr hxy_le
        have hlt2 : gridVertex p (r + 1) c < p * p := gridVertex_lt (by wr_omega) hc
        have hdiv1 : gridVertex p r c / p = r := by
          unfold gridVertex
          rw [mul_comm r p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hc, Nat.add_zero]
        have hmod1 : gridVertex p r c % p = c := by
          unfold gridVertex
          rw [mul_comm r p, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        have hdiv2 : gridVertex p (r + 1) c / p = r + 1 := by
          unfold gridVertex
          rw [mul_comm (r + 1) p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hc, Nat.add_zero]
        have hmod2 : gridVertex p (r + 1) c % p = c := by
          unfold gridVertex
          rw [mul_comm (r + 1) p, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        have hne_r : ¬ r = r + 1 := by wr_omega
        simp only [classifyApexEdge, hnot, ↓reduceIte, Nat.ne_of_lt hlt2, hdiv1, hmod1, hdiv2, hmod2,
          hne_r, false_and, show r + 1 < p by wr_omega, hc, and_self]
        exact hj_idx
    · let u := j.1 - (grid p p).m
      have hj_lt' : j.1 < (grid p p).m + p * p := apexGrid_m_eq p ▸ j.2
      have hu_lt : u < p * p := by dsimp only [u]; wr_omega
      have hj_idx : apexEdgeIdx p u = j.1 := by unfold apexEdgeIdx; dsimp only [u]; wr_omega
      obtain ⟨ha', hea⟩ := apexGrid_edges_apex hu_lt
      have hfin : j = ⟨apexEdgeIdx p u, ha'⟩ := Fin.ext hj_idx.symm
      rw [hfin, hea] at hedge
      injection hedge with hx hy
      subst hx; subst hy
      have hnot : ¬ p * p < u := Nat.not_lt.mpr (le_of_lt hu_lt)
      simp only [classifyApexEdge, hnot, ↓reduceIte, hu_lt]
      rw [← grid_m_eq p]; exact hj_idx
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hmain a b (Prod.ext h1 h2)
  · rw [classifyApexEdge_symm]
    exact hmain b a (Prod.ext h1 h2)

/-! ## Section 2: Pure marker-stop expansion & single-pass join scan -/

/-- Expand one quotient branch `bs`: replace `y` with `U`, map every other vertex `q` to `origV[q]`. -/
def expandBranch (origV U : List ℕ) (y : ℕ) (bs : List ℕ) : List ℕ :=
  bs.flatMap fun q => if q = y then U else [origV.getD q 0]

/-- Update the vertex-to-branch lookup table `brOf` with all vertices in `vs` assigned branch `b`. -/
def markBranch (brOf : List ℕ) (b : ℕ) (vs : List ℕ) : List ℕ :=
  vs.foldl (fun arr v => arr.set v b) brOf

/-- One edge step of the single-pass join scan over `G.edges`. -/
def joinScanStep (p : ℕ) (brOf : List ℕ) (joinE : List ℕ) (eIdx : ℕ) (e : ℕ × ℕ) : List ℕ :=
  let N := p * p + 1
  let apexM := apexEdgeCount p
  let bu := brOf.getD e.1 0
  let bv := brOf.getD e.2 0
  if bu < N ∧ bv < N ∧ bu ≠ bv then
    let idx := classifyApexEdge p bu bv
    if idx < apexM then joinE.set idx eIdx else joinE
  else joinE

/-- Run `joinScanStep` over the first `k` edges of `G`. -/
def scanApexJoinsPrefix (G : Graph) (p : ℕ) (brOf : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun je i => joinScanStep p brOf je i (G.edges.getD i (0, 0)))
    (List.replicate (apexEdgeCount p) G.m)

/-- The complete expanded `apexGrid p`-minor model constructed by expanding `B` and scanning
`G.edges` once. -/
def expandedApexModel (G : Graph) (origV U : List ℕ) (y p : ℕ) (B : ℕ → List ℕ) : MinorModel :=
  let N := p * p + 1
  let branches := (List.range N).map fun b => expandBranch origV U y (B b)
  let brOf := (List.range N).foldl (fun arr b => markBranch arr b (branches.getD b []))
    (List.replicate G.n N)
  { branch := branches, edge := scanApexJoinsPrefix G p brOf G.m }

/-- Hypothesis bundle describing a valid quotient `Q` of a component of `G - X` (with `X` restored)
and a valid `apexGrid p`-minor branch family `B` in `Q - X` (as returned by `BagQuery`). -/
structure ValidQuotientBranches (G Q : Graph) (X : List ℕ) (origV U : List ℕ) (y p : ℕ)
    (B : ℕ → List ℕ) : Prop where
  hp : 2 ≤ p
  hG : G.IsValid
  hQ : Q.IsValid
  hU_sub : ∀ u ∈ U, u < G.n
  hU_disj : ∀ u ∈ U, u ∉ X
  hU_conn : G.IsConnectedSet (U.toFinset : Set ℕ)
  horig_len : origV.length = Q.n
  horig_lt : ∀ q < Q.n, q ≠ y → origV.getD q 0 < G.n ∧ origV.getD q 0 ∉ U
  horig_inj : ∀ q₁ < Q.n, ∀ q₂ < Q.n, q₁ ≠ y → q₂ ≠ y → origV.getD q₁ 0 = origV.getD q₂ 0 → q₁ = q₂
  horig_X : ∀ q < Q.n, q ≠ y → (origV.getD q 0 ∈ X ↔ q ∈ (Finset.range Q.n).filter (fun v => origV.getD v 0 ∈ X))
  hQ_adj_old : ∀ q₁ q₂, q₁ ≠ y → q₂ ≠ y → Q.adj.Adj q₁ q₂ → G.adj.Adj (origV.getD q₁ 0) (origV.getD q₂ 0)
  hQ_adj_y : ∀ q, q ≠ y → Q.adj.Adj y q → ∃ u ∈ U, G.adj.Adj u (origV.getD q 0)
  hB_sub : ∀ b < p * p + 1, ∀ q ∈ B b, q < Q.n
  hB_nodup : ∀ b < p * p + 1, (B b).Nodup
  hB_conn : ∀ b < p * p + 1, Q.IsConnectedSet ((B b).toFinset : Set ℕ)
  hB_disjX : ∀ b < p * p + 1, ∀ q ∈ B b, q ≠ y → origV.getD q 0 ∉ X
  hB_disj : ∀ b₁ < p * p + 1, ∀ b₂ < p * p + 1, b₁ ≠ b₂ → Disjoint (B b₁).toFinset (B b₂).toFinset
  hB_join : ∀ j : Fin (apexGrid p).m,
    ∃ q₁ ∈ B ((apexGrid p).edge j).1, ∃ q₂ ∈ B ((apexGrid p).edge j).2, Q.adj.Adj q₁ q₂

private lemma markBranch_length (brOf : List ℕ) (b : ℕ) (vs : List ℕ) :
    (markBranch brOf b vs).length = brOf.length := by
  induction vs generalizing brOf with
  | nil => rfl
  | cons v tl ih =>
    change (markBranch (brOf.set v b) b tl).length = brOf.length
    rw [ih, List.length_set]

private lemma markBranch_getD {brOf : List ℕ} {b : ℕ} {vs : List ℕ} {v : ℕ}
    (hv : v < brOf.length) :
    (markBranch brOf b vs).getD v 0 = if v ∈ vs then b else brOf.getD v 0 := by
  induction vs generalizing brOf with
  | nil => simp [markBranch]
  | cons a tl ih =>
    simp only [markBranch, List.foldl_cons] at ih ⊢
    rw [ih (by simp [hv])]
    by_cases htl : v ∈ tl
    · simp [htl]
    · by_cases hva : v = a
      · subst hva
        simp only [htl, ↓reduceIte, List.mem_cons, true_or]
        exact getD_set_self hv
      · simp only [htl, ↓reduceIte, List.mem_cons, hva, false_or]
        exact getD_set_ne hva

private lemma scanApexJoinsPrefix_length (G : Graph) (p : ℕ) (brOf : List ℕ) (k : ℕ) :
    (scanApexJoinsPrefix G p brOf k).length = apexEdgeCount p := by
  induction k with
  | zero => simp [scanApexJoinsPrefix]
  | succ k ih =>
    have hstep : scanApexJoinsPrefix G p brOf (k + 1) =
        joinScanStep p brOf (scanApexJoinsPrefix G p brOf k) k (G.edges.getD k (0, 0)) := by
      simp [scanApexJoinsPrefix, List.range_succ]
    rw [hstep]
    unfold joinScanStep
    dsimp only
    split_ifs <;> simp [ih]

/-- Pure correctness of `expandedApexModel`: under `ValidQuotientBranches`, the expanded model
`M = expandedApexModel G origV U y p B` is a valid `apexGrid p`-minor model in `G - X`, so
`1 :: M.encode` satisfies `IsFolioApexAnswer b G X d p`. -/
public theorem expandedApexModel_isAnswer {b : ℕ × ℕ × ℕ → ℕ} {G Q : Graph} {X origV U : List ℕ}
    {y d p : ℕ} {B : ℕ → List ℕ}
    (hV : ValidQuotientBranches G Q X origV U y p B) :
    let M := expandedApexModel G origV U y p B
    M.IsModel (apexGrid p) G ∧
    (∀ x < (apexGrid p).n, Disjoint (M.branchSet x) (X.toFinset : Set ℕ)) ∧
    IsFolioApexAnswer b G X d p (1 :: M.encode) := by
  wr_set N := p * p + 1
  wr_set branches := (List.range N).map fun k => expandBranch origV U y (B k)
  wr_set brOf := (List.range N).foldl (fun arr k => markBranch arr k (branches.getD k []))
    (List.replicate G.n N)
  wr_set M := expandedApexModel G origV U y p B
  have hM_br : M.branch = branches := rfl
  have hM_ed : M.edge = scanApexJoinsPrefix G p brOf G.m := rfl
  have hbr_len : branches.length = N := by simp [branches]
  have hbr_getD : ∀ k < N, branches.getD k [] = expandBranch origV U y (B k) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [branches, hk])]
    simp [branches]
  have hmem_exp : ∀ k < N, ∀ v, v ∈ M.branchSet k ↔
      (∃ q ∈ B k, q ≠ y ∧ origV.getD q 0 = v) ∨ (y ∈ B k ∧ v ∈ U) := by
    intro k hk v
    simp only [MinorModel.branchSet, Set.mem_ofPred_eq, hM_br, hbr_getD k hk, expandBranch,
      List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hv⟩
      split_ifs at hv with hqy
      · exact Or.inr ⟨hqy ▸ hq, hv⟩
      · simp only [List.mem_singleton] at hv
        exact Or.inl ⟨q, hq, hqy, hv.symm⟩
    · rintro (⟨q, hq, hqy, rfl⟩ | ⟨hy, hv⟩)
      · exact ⟨q, hq, by simp [hqy]⟩
      · exact ⟨y, hy, by simp [hv]⟩
  have hsub : ∀ k < (apexGrid p).n, ∀ v ∈ M.branchSet k, v < G.n := by
    intro k hk v hv
    rcases (hmem_exp k hk v).mp hv with ⟨q, hq, hqy, rfl⟩ | ⟨_, hvU⟩
    · exact (hV.horig_lt q (hV.hB_sub k hk q hq) hqy).1
    · exact hV.hU_sub v hvU
  have hdisjX : ∀ k < (apexGrid p).n, Disjoint (M.branchSet k) (X.toFinset : Set ℕ) := by
    intro k hk
    rw [Set.disjoint_left]
    intro v hv hvX
    have hvX' : v ∈ X := List.mem_toFinset.mp hvX
    rcases (hmem_exp k hk v).mp hv with ⟨q, hq, hqy, rfl⟩ | ⟨_, hvU⟩
    · exact hV.hB_disjX k hk q hq hqy hvX'
    · exact hV.hU_disj v hvU hvX'
  have hdisj : ∀ k₁ < (apexGrid p).n, ∀ k₂ < (apexGrid p).n, k₁ ≠ k₂ →
      Disjoint (M.branchSet k₁) (M.branchSet k₂) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rcases (hmem_exp k₁ hk₁ v).mp hv1 with ⟨q₁, hq1, hq1y, rfl⟩ | ⟨hy1, hvU1⟩
    · rcases (hmem_exp k₂ hk₂ _).mp hv2 with ⟨q₂, hq2, hq2y, heq⟩ | ⟨_, hvU2⟩
      · have hqq := hV.horig_inj q₁ (hV.hB_sub k₁ hk₁ q₁ hq1) q₂ (hV.hB_sub k₂ hk₂ q₂ hq2) hq1y hq2y heq.symm
        subst hqq
        exact Finset.disjoint_left.mp (hV.hB_disj k₁ hk₁ k₂ hk₂ hne)
          (List.mem_toFinset.mpr hq1) (List.mem_toFinset.mpr hq2)
      · exact (hV.horig_lt q₁ (hV.hB_sub k₁ hk₁ q₁ hq1) hq1y).2 hvU2
    · rcases (hmem_exp k₂ hk₂ v).mp hv2 with ⟨q₂, hq2, hq2y, rfl⟩ | ⟨hy2, _⟩
      · exact (hV.horig_lt q₂ (hV.hB_sub k₂ hk₂ q₂ hq2) hq2y).2 hvU1
      · exact Finset.disjoint_left.mp (hV.hB_disj k₁ hk₁ k₂ hk₂ hne)
          (List.mem_toFinset.mpr hy1) (List.mem_toFinset.mpr hy2)
  have hconn : ∀ k < (apexGrid p).n, G.IsConnectedSet (M.branchSet k) := by
    intro k hk
    have hQc := hV.hB_conn k hk
    by_cases hyk : y ∈ B k
    · obtain ⟨⟨u₀, hu₀⟩⟩ := hV.hU_conn.nonempty
      have hu₀_in : u₀ ∈ M.branchSet k := (hmem_exp k hk u₀).mpr (Or.inr ⟨hyk, List.mem_toFinset.mp hu₀⟩)
      have hreachU : ∀ u (hu : u ∈ U),
          (G.adj.induce (M.branchSet k)).Reachable
            ⟨u, (hmem_exp k hk u).mpr (Or.inr ⟨hyk, hu⟩)⟩ ⟨u₀, hu₀_in⟩ := by
        intro u hu
        obtain ⟨w⟩ := hV.hU_conn.preconnected ⟨u, List.mem_toFinset.mpr hu⟩ ⟨u₀, hu₀⟩
        suffices ∀ {s t : (U.toFinset : Set ℕ)}
            (p : (G.adj.induce (U.toFinset : Set ℕ)).Walk s t),
            (G.adj.induce (M.branchSet k)).Reachable
              ⟨s.1, (hmem_exp k hk s.1).mpr (Or.inr ⟨hyk, List.mem_toFinset.mp s.2⟩)⟩
              ⟨t.1, (hmem_exp k hk t.1).mpr (Or.inr ⟨hyk, List.mem_toFinset.mp t.2⟩)⟩ from this w
        intro s t p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b _ hab _ ih =>
          have hstep : (G.adj.induce (M.branchSet k)).Adj
              ⟨a.1, (hmem_exp k hk a.1).mpr (Or.inr ⟨hyk, List.mem_toFinset.mp a.2⟩)⟩
              ⟨b.1, (hmem_exp k hk b.1).mpr (Or.inr ⟨hyk, List.mem_toFinset.mp b.2⟩)⟩ := hab
          exact hstep.reachable.trans ih
      have hreach_all : ∀ a : M.branchSet k,
          (G.adj.induce (M.branchSet k)).Reachable a ⟨u₀, hu₀_in⟩ := by
        intro a
        rcases (hmem_exp k hk a.1).mp a.2 with ⟨q, hq, hqy, hqv⟩ | ⟨_, haU⟩
        · obtain ⟨w⟩ := hQc.preconnected ⟨q, List.mem_toFinset.mpr hq⟩ ⟨y, List.mem_toFinset.mpr hyk⟩
          suffices ∀ {s t : ((B k).toFinset : Set ℕ)}
              (p : (Q.adj.induce ((B k).toFinset : Set ℕ)).Walk s t),
              t.1 = y → (hs : s.1 ≠ y) →
              (G.adj.induce (M.branchSet k)).Reachable
                ⟨origV.getD s.1 0, (hmem_exp k hk _).mpr (Or.inl ⟨s.1, List.mem_toFinset.mp s.2, hs, rfl⟩)⟩
                ⟨u₀, hu₀_in⟩ by
            have hr := this w rfl hqy
            have haeq : a = ⟨origV.getD q 0, (hmem_exp k hk _).mpr (Or.inl ⟨q, hq, hqy, rfl⟩)⟩ :=
              Subtype.ext hqv.symm
            exact haeq ▸ hr
          intro s t p
          induction p with
          | nil => intro ht hs; exact absurd ht hs
          | @cons s₁ s₂ _ hadj _ ih =>
            intro ht hs₁
            by_cases hs₂ : s₂.1 = y
            · have hadj_y : Q.adj.Adj y s₁.1 := by
                have h' : Q.adj.Adj s₁.1 s₂.1 := hadj; rw [hs₂] at h'; exact h'.symm
              obtain ⟨u, huU, hGadj⟩ := hV.hQ_adj_y s₁.1 hs₁ hadj_y
              have hstep : (G.adj.induce (M.branchSet k)).Adj
                  ⟨origV.getD s₁.1 0, (hmem_exp k hk _).mpr (Or.inl ⟨s₁.1, List.mem_toFinset.mp s₁.2, hs₁, rfl⟩)⟩
                  ⟨u, (hmem_exp k hk u).mpr (Or.inr ⟨hyk, huU⟩)⟩ := hGadj.symm
              exact hstep.reachable.trans (hreachU u huU)
            · have hGadj : G.adj.Adj (origV.getD s₁.1 0) (origV.getD s₂.1 0) :=
                hV.hQ_adj_old s₁.1 s₂.1 hs₁ hs₂ hadj
              have hstep : (G.adj.induce (M.branchSet k)).Adj
                  ⟨origV.getD s₁.1 0, (hmem_exp k hk _).mpr (Or.inl ⟨s₁.1, List.mem_toFinset.mp s₁.2, hs₁, rfl⟩)⟩
                  ⟨origV.getD s₂.1 0, (hmem_exp k hk _).mpr (Or.inl ⟨s₂.1, List.mem_toFinset.mp s₂.2, hs₂, rfl⟩)⟩ := hGadj
              exact hstep.reachable.trans (ih ht hs₂)
        · exact hreachU a.1 haU
      exact { nonempty := ⟨⟨u₀, hu₀_in⟩⟩, preconnected := fun a b => (hreach_all a).trans (hreach_all b).symm }
    · obtain ⟨⟨q₀, hq₀⟩⟩ := hQc.nonempty
      have hq₀y : q₀ ≠ y := fun h => hyk (h ▸ List.mem_toFinset.mp hq₀)
      have hv₀ : origV.getD q₀ 0 ∈ M.branchSet k :=
        (hmem_exp k hk _).mpr (Or.inl ⟨q₀, List.mem_toFinset.mp hq₀, hq₀y, rfl⟩)
      refine { nonempty := ⟨⟨origV.getD q₀ 0, hv₀⟩⟩, preconnected := fun a b => ?_ }
      rcases (hmem_exp k hk a.1).mp a.2 with ⟨qa, hqa, hqay, hqa_eq⟩ | ⟨hy, _⟩
      · rcases (hmem_exp k hk b.1).mp b.2 with ⟨qb, hqb, hqby, hqb_eq⟩ | ⟨hy, _⟩
        · obtain ⟨w⟩ := hQc.preconnected ⟨qa, List.mem_toFinset.mpr hqa⟩ ⟨qb, List.mem_toFinset.mpr hqb⟩
          suffices ∀ {s t : ((B k).toFinset : Set ℕ)}
              (p : (Q.adj.induce ((B k).toFinset : Set ℕ)).Walk s t),
              (G.adj.induce (M.branchSet k)).Reachable
                ⟨origV.getD s.1 0, (hmem_exp k hk _).mpr
                  (Or.inl ⟨s.1, List.mem_toFinset.mp s.2, fun h => hyk (h ▸ List.mem_toFinset.mp s.2), rfl⟩)⟩
                ⟨origV.getD t.1 0, (hmem_exp k hk _).mpr
                  (Or.inl ⟨t.1, List.mem_toFinset.mp t.2, fun h => hyk (h ▸ List.mem_toFinset.mp t.2), rfl⟩)⟩ by
            have ha' : a = ⟨origV.getD qa 0, (hmem_exp k hk _).mpr (Or.inl ⟨qa, hqa, hqay, rfl⟩)⟩ :=
              Subtype.ext hqa_eq.symm
            have hb' : b = ⟨origV.getD qb 0, (hmem_exp k hk _).mpr (Or.inl ⟨qb, hqb, hqby, rfl⟩)⟩ :=
              Subtype.ext hqb_eq.symm
            exact ha' ▸ hb' ▸ this w
          intro s t p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s₁ s₂ _ hadj _ ih =>
            have hs₁ : s₁.1 ≠ y := fun h => hyk (h ▸ List.mem_toFinset.mp s₁.2)
            have hs₂ : s₂.1 ≠ y := fun h => hyk (h ▸ List.mem_toFinset.mp s₂.2)
            have hstep : (G.adj.induce (M.branchSet k)).Adj
                ⟨origV.getD s₁.1 0, (hmem_exp k hk _).mpr (Or.inl ⟨s₁.1, List.mem_toFinset.mp s₁.2, hs₁, rfl⟩)⟩
                ⟨origV.getD s₂.1 0, (hmem_exp k hk _).mpr (Or.inl ⟨s₂.1, List.mem_toFinset.mp s₂.2, hs₂, rfl⟩)⟩ :=
              hV.hQ_adj_old s₁.1 s₂.1 hs₁ hs₂ hadj
            exact hstep.reachable.trans ih
        · exact absurd hy hyk
      · exact absurd hy hyk
  -- Now prove `brOf` maps every vertex in `M.branchSet k` to `k` and outside to `N`.
  have hbrOf_spec : ∀ m ≤ N,
      let arr := (List.range m).foldl (fun a k => markBranch a k (branches.getD k [])) (List.replicate G.n N)
      arr.length = G.n ∧
      (∀ v < G.n, (∀ k < m, v ∈ M.branchSet k → arr.getD v 0 = k) ∧
        ((∀ k < m, v ∉ M.branchSet k) → arr.getD v 0 = N)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simp, fun v hv => ⟨fun k hk => by wr_omega, fun _ => ?_⟩⟩
      rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
    | succ m ih =>
      intro hm
      obtain ⟨hlen, hget⟩ := ih (by wr_omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [markBranch_length, hlen], fun v hv => ?_⟩
      rw [markBranch_getD (by rw [hlen]; exact hv)]
      have hmem_m : v ∈ branches.getD m [] ↔ v ∈ M.branchSet m := Iff.rfl
      have hapex_n : (apexGrid p).n = N := rfl
      refine ⟨fun k hk hvk => ?_, fun hnot => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · have hnotm : v ∉ branches.getD m [] := fun h =>
            Set.disjoint_left.mp (hdisj k (by wr_omega) m (by wr_omega) (by wr_omega)) hvk h
          simp only [hnotm, ↓reduceIte]
          exact (hget v hv).1 k hlt hvk
        · simp only [hmem_m.mpr hvk, ↓reduceIte]
      · have hnotm : v ∉ branches.getD m [] := fun h => hnot m (Nat.lt_succ_self m) (hmem_m.mp h)
        simp only [hnotm, ↓reduceIte]
        exact (hget v hv).2 fun k hk => hnot k (Nat.lt_succ_of_lt hk)
  obtain ⟨hbrOf_len, hbrOf_get⟩ := hbrOf_spec N le_rfl
  have hbrOf_iff : ∀ v < G.n, ∀ k < N, brOf.getD v 0 = k ↔ v ∈ M.branchSet k := by
    intro v hv k hk
    constructor
    · intro heq
      by_contra hnot
      by_cases hex : ∃ k' < N, v ∈ M.branchSet k'
      · obtain ⟨k', hk', hvk'⟩ := hex
        have h1 : brOf.getD v 0 = k' := (hbrOf_get v hv).1 k' hk' hvk'
        rw [heq] at h1; subst h1; exact hnot hvk'
      · push Not at hex
        have h1 : brOf.getD v 0 = N := (hbrOf_get v hv).2 hex
        wr_omega
    · exact (hbrOf_get v hv).1 k hk
  -- Prove the join-scan invariant: after scanning `k ≤ G.m` edges, for each `j < apexM`,
  -- either `je[j] < k` and `G.edges[je[j]]` joins `M.branchSet e.1` and `M.branchSet e.2`,
  -- or `je[j] = G.m` and no edge `< k` joins them.
  have hscan_inv : ∀ k ≤ G.m,
      ∀ j : Fin (apexGrid p).m,
        (∃ hlt : (scanApexJoinsPrefix G p brOf k).getD j.1 0 < G.m,
          ∃ u ∈ M.branchSet ((apexGrid p).edge j).1,
          ∃ v ∈ M.branchSet ((apexGrid p).edge j).2,
            Joins (G.edge ⟨(scanApexJoinsPrefix G p brOf k).getD j.1 0, hlt⟩) u v) ∨
        ((scanApexJoinsPrefix G p brOf k).getD j.1 0 = G.m ∧ ∀ i < k,
          ∀ u ∈ M.branchSet ((apexGrid p).edge j).1,
          ∀ v ∈ M.branchSet ((apexGrid p).edge j).2,
            ¬ Joins (G.edges.getD i (0, 0)) u v) := by
    intro k
    induction k with
    | zero =>
      intro _ j
      right
      refine ⟨?_, fun i hi => by wr_omega⟩
      unfold scanApexJoinsPrefix
      rw [List.range_zero, List.foldl_nil,
        List.getD_eq_getElem _ _ (by rw [List.length_replicate, apexEdgeCount_eq]; exact j.2)]
      simp
    | succ k ih =>
      intro hk j
      have ihj := ih (by wr_omega) j
      have hlen_je : (scanApexJoinsPrefix G p brOf k).length = apexEdgeCount p :=
        scanApexJoinsPrefix_length G p brOf k
      have hstep_eq : scanApexJoinsPrefix G p brOf (k + 1) =
          joinScanStep p brOf (scanApexJoinsPrefix G p brOf k) k (G.edges.getD k (0, 0)) := by
        simp [scanApexJoinsPrefix, List.range_succ]
      rw [hstep_eq]
      wr_set e := G.edges.getD k (0, 0)
      have hGm : G.m = G.edges.length := rfl
      have he_mem : e ∈ G.edges := by
        dsimp only [e]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
      obtain ⟨he1, he2⟩ := hV.hG e he_mem
      unfold joinScanStep
      dsimp only
      by_cases hcond : brOf.getD e.1 0 < N ∧ brOf.getD e.2 0 < N ∧ brOf.getD e.1 0 ≠ brOf.getD e.2 0
      · rw [ite_eq_left hcond]
        wr_set idx := classifyApexEdge p (brOf.getD e.1 0) (brOf.getD e.2 0)
        by_cases hidx : idx < apexEdgeCount p
        · rw [ite_eq_left hidx]
          by_cases hjeq : j.1 = idx
          · left
            have hget_self : ((scanApexJoinsPrefix G p brOf k).set idx k).getD j.1 0 = k := by
              rw [hjeq, getD_set_self (by rw [hlen_je]; exact hidx)]
            have hlt_k : ((scanApexJoinsPrefix G p brOf k).set idx k).getD j.1 0 < G.m := by wr_omega
            refine ⟨hlt_k, ?_⟩
            have hj_fin : j = ⟨idx, apexEdgeCount_eq p ▸ hidx⟩ := Fin.ext hjeq
            have hjs := classifyApexEdge_sound hV.hp hcond.1 hcond.2.1 (apexEdgeCount_eq p ▸ hidx)
            rw [← hj_fin] at hjs
            have he1_in : e.1 ∈ M.branchSet (brOf.getD e.1 0) := (hbrOf_iff e.1 he1 _ hcond.1).mp rfl
            have he2_in : e.2 ∈ M.branchSet (brOf.getD e.2 0) := (hbrOf_iff e.2 he2 _ hcond.2.1).mp rfl
            have hedge_eq : G.edge ⟨((scanApexJoinsPrefix G p brOf k).set idx k).getD j.1 0, hlt_k⟩ = e := by
              have hfin' : (⟨((scanApexJoinsPrefix G p brOf k).set idx k).getD j.1 0, hlt_k⟩ : Fin G.m) =
                  ⟨k, by wr_omega⟩ := Fin.ext hget_self
              rw [hfin']; exact (List.getD_eq_getElem _ (0, 0) (by wr_omega)).symm
            rw [hedge_eq]
            rcases hjs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨e.1, h1 ▸ he1_in, e.2, h2 ▸ he2_in, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨e.2, h1 ▸ he2_in, e.1, h2 ▸ he1_in, Or.inr ⟨rfl, rfl⟩⟩
          · rw [getD_set_ne hjeq]
            rcases ihj with hleft | ⟨hgm, hno⟩
            · exact Or.inl hleft
            · right
              refine ⟨hgm, fun i hi u hu v hv hj_uv => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
              · exact hno i hlt u hu v hv hj_uv
              · have hev := apexGrid_isValid p _ (List.getElem_mem j.2)
                have hbu : brOf.getD u 0 = ((apexGrid p).edge j).1 :=
                  (hbrOf_iff u (hsub _ hev.1 u hu) _ hev.1).mpr hu
                have hbv : brOf.getD v 0 = ((apexGrid p).edge j).2 :=
                  (hbrOf_iff v (hsub _ hev.2 v hv) _ hev.2).mpr hv
                have hcl : idx = j.1 := by
                  rcases hj_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · dsimp only [idx]; rw [hbu, hbv]
                    exact classifyApexEdge_complete hV.hp (Or.inl ⟨rfl, rfl⟩)
                  · dsimp only [idx]; rw [hbv, hbu]
                    exact classifyApexEdge_complete hV.hp (Or.inr ⟨rfl, rfl⟩)
                exact hjeq hcl.symm
        · rw [ite_eq_right hidx]
          rcases ihj with hleft | ⟨hgm, hno⟩
          · exact Or.inl hleft
          · right
            refine ⟨hgm, fun i hi u hu v hv hj_uv => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hno i hlt u hu v hv hj_uv
            · have hev := apexGrid_isValid p _ (List.getElem_mem j.2)
              have hbu : brOf.getD u 0 = ((apexGrid p).edge j).1 :=
                (hbrOf_iff u (hsub _ hev.1 u hu) _ hev.1).mpr hu
              have hbv : brOf.getD v 0 = ((apexGrid p).edge j).2 :=
                (hbrOf_iff v (hsub _ hev.2 v hv) _ hev.2).mpr hv
              have hcl : idx = j.1 := by
                rcases hj_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · dsimp only [idx]; rw [hbu, hbv]
                  exact classifyApexEdge_complete hV.hp (Or.inl ⟨rfl, rfl⟩)
                · dsimp only [idx]; rw [hbv, hbu]
                  exact classifyApexEdge_complete hV.hp (Or.inr ⟨rfl, rfl⟩)
              exact hidx (hcl ▸ (apexEdgeCount_eq p).symm ▸ j.2)
      · rw [ite_eq_right hcond]
        rcases ihj with hleft | ⟨hgm, hno⟩
        · exact Or.inl hleft
        · right
          refine ⟨hgm, fun i hi u hu v hv hj_uv => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hno i hlt u hu v hv hj_uv
          · have hev := apexGrid_isValid p _ (List.getElem_mem j.2)
            have hne_e : ((apexGrid p).edge j).1 ≠ ((apexGrid p).edge j).2 :=
              (apexGrid_isSimple p).2.1 _ (List.getElem_mem j.2)
            have hbu : brOf.getD u 0 = ((apexGrid p).edge j).1 :=
              (hbrOf_iff u (hsub _ hev.1 u hu) _ hev.1).mpr hu
            have hbv : brOf.getD v 0 = ((apexGrid p).edge j).2 :=
              (hbrOf_iff v (hsub _ hev.2 v hv) _ hev.2).mpr hv
            rcases hj_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcond ⟨hbu ▸ hev.1, hbv ▸ hev.2, hbu ▸ hbv ▸ hne_e⟩
            · exact hcond ⟨hbv ▸ hev.2, hbu ▸ hev.1, hbv ▸ hbu ▸ hne_e.symm⟩
  -- Every edge `j` of `apexGrid p` has an actual edge in `G` joining the two expanded branches.
  have hjoin_exists : ∀ j : Fin (apexGrid p).m,
      ∃ i < G.m, ∃ u ∈ M.branchSet ((apexGrid p).edge j).1,
        ∃ v ∈ M.branchSet ((apexGrid p).edge j).2, Joins (G.edges.getD i (0, 0)) u v := by
    intro j
    have hev := apexGrid_isValid p _ (List.getElem_mem j.2)
    obtain ⟨q₁, hq1, q₂, hq2, hQadj⟩ := hV.hB_join j
    have hGadj : ∃ u ∈ M.branchSet ((apexGrid p).edge j).1,
        ∃ v ∈ M.branchSet ((apexGrid p).edge j).2, G.adj.Adj u v := by
      by_cases h1y : q₁ = y
      · subst h1y
        have h2y : q₂ ≠ q₁ := hQadj.ne.symm
        obtain ⟨u, huU, hadj⟩ := hV.hQ_adj_y q₂ h2y hQadj
        exact ⟨u, (hmem_exp _ hev.1 u).mpr (Or.inr ⟨hq1, huU⟩),
          origV.getD q₂ 0, (hmem_exp _ hev.2 _).mpr (Or.inl ⟨q₂, hq2, h2y, rfl⟩), hadj⟩
      · by_cases h2y : q₂ = y
        · subst h2y
          obtain ⟨u, huU, hadj⟩ := hV.hQ_adj_y q₁ h1y hQadj.symm
          exact ⟨origV.getD q₁ 0, (hmem_exp _ hev.1 _).mpr (Or.inl ⟨q₁, hq1, h1y, rfl⟩),
            u, (hmem_exp _ hev.2 u).mpr (Or.inr ⟨hq2, huU⟩), hadj.symm⟩
        · exact ⟨origV.getD q₁ 0, (hmem_exp _ hev.1 _).mpr (Or.inl ⟨q₁, hq1, h1y, rfl⟩),
            origV.getD q₂ 0, (hmem_exp _ hev.2 _).mpr (Or.inl ⟨q₂, hq2, h2y, rfl⟩),
            hV.hQ_adj_old q₁ q₂ h1y h2y hQadj⟩
    obtain ⟨u, hu, v, hv, _, e', he', hj'⟩ := hGadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
    exact ⟨i, hi, u, hu, v, hv, by rwa [List.getD_eq_getElem _ _ hi]⟩
  have hModel : M.IsModel (apexGrid p) G := by
    refine ⟨hbr_len, by rw [hM_ed, scanApexJoinsPrefix_length, apexEdgeCount_eq],
      hsub, hconn, hdisj, fun j => ?_⟩
    rcases hscan_inv G.m le_rfl j with hok | ⟨_, hno⟩
    · exact hok
    · exfalso
      obtain ⟨i, hi, u, hu, v, hv, hj'⟩ := hjoin_exists j
      exact hno i hi u hu v hv hj'
  exact ⟨hModel, hdisjX, Or.inr ⟨M, rfl, hModel, hdisjX⟩⟩

/-! ## Section 3: Verified parameter-free Word-RAM procedures and module `folioApexExpandMod` -/

/-- Constant-time Word-RAM implementation of `classifyApexEdge p a b`. -/
wram_def folioApexClassifyApexEdge (p, a, b) {
  pp := p * p
  pm1 := p - 1
  gridM := 2 * (p * pm1)
  apexM := gridM + pp
  lo := a
  hi := b
  if b < a {
    lo := b
    hi := a
  } else {
    skip
  }
  if hi == pp {
    if lo < pp {
      return gridM + lo
    } else {
      return apexM
    }
  } else {
    r1 := lo / p
    c1 := lo % p
    r2 := hi / p
    c2 := hi % p
    if r1 == r2 {
      if c1 + 1 == c2 {
        if r1 < p {
          if c2 < p {
            return r1 * pm1 + c1
          } else {
            return apexM
          }
        } else {
          return apexM
        }
      } else {
        return apexM
      }
    } else {
      if r1 + 1 == r2 {
        if c1 == c2 {
          if r2 < p {
            if c1 < p {
              return p * pm1 + r1 * p + c1
            } else {
              return apexM
            }
          } else {
            return apexM
          }
        } else {
          return apexM
        }
      } else {
        return apexM
      }
    }
  }
}

/-- Fill `dst[0..len-1] := val`. -/
wram_def folioApexFillArr (dst, len, val) {
  for i in 0 .. len {
    mem[dst + i] := val
  }
  return 0
}

/-- Append `uPtr[0..uLen-1]` at `dst`, marking `brOf[u] := b`, and return `dst + uLen`. -/
wram_def folioApexCopySuffix (uPtr, uLen, b, brOf, dst) {
  for k in 0 .. uLen {
    u := mem[uPtr + k]
    mem[dst + k] := u
    mem[brOf + u] := b
    skip
  }
  return dst + uLen
}

/-- Expand branch `b` (stored at `bVerts[bOff[b] .. bOff[b+1]-1]`) into `encList (expandBranch ...)`
at `dst`, updating `brOf`, and returning `dst + 1 + (expandBranch ...).length`. -/
wram_def folioApexExpandOneBranch (copyP : ℕ) (bOff, bVerts, origV, uPtr, uLen, y, brOf, b, dst) {
  lo := mem[bOff + b]
  hi := mem[bOff + b + 1]
  cur := dst + 1
  for j in lo .. hi {
    q := mem[bVerts + j]
    if q == y {
      cur := copyP(uPtr, uLen, b, brOf, cur)
      skip
    } else {
      v := mem[origV + q]
      mem[cur] := v
      mem[brOf + v] := b
      cur := cur + 1
      skip
    }
  }
  mem[dst] := cur - (dst + 1)
  return cur
}

/-- Expand all `N` branches into `encLists branches` at `dst`, returning the end pointer. -/
wram_def folioApexExpandAllBranches (expOneP : ℕ) (bOff, bVerts, origV, uPtr, uLen, y, brOf, N, dst) {
  mem[dst] := N
  cur := dst + 1
  for b in 0 .. N {
    cur := expOneP(bOff, bVerts, origV, uPtr, uLen, y, brOf, b, cur)
    skip
  }
  return cur
}

/-- Scan `G.edges` once and write each discovered joining edge into `joinEdge[0..apexM-1]`. -/
wram_def folioApexScanApexJoins (classP : ℕ) (g, p, N, apexM, brOf, joinEdge) {
  m := mem[g + 1]
  for e in 0 .. m {
    u := mem[g + 2 + e + e]
    v := mem[g + 2 + e + e + 1]
    bu := mem[brOf + u]
    bv := mem[brOf + v]
    if bu < N {
      if bv < N {
        if bu == bv {
          skip
        } else {
          idx := classP(p, bu, bv)
          if idx < apexM {
            mem[joinEdge + idx] := e
          } else {
            skip
          }
        }
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return 0
}

/-- Phase 1 of `folioApexExpandApexModel`: initialize `brOf[0..n-1] := N`, write tag `1`, and expand
all `N` branches into `out + 1`, returning `cur = out + 1 + (encLists branches).length`. -/
wram_def folioApexExpandBranchesPhase (fillP expAllP : ℕ) (g, bOff, bVerts, origV, uPtr, uLen, y, p, brOf, out) {
  n := mem[g]
  pp := p * p
  N := pp + 1
  _z1 := fillP(brOf, n, N)
  mem[out] := 1
  cur := expAllP(bOff, bVerts, origV, uPtr, uLen, y, brOf, N, out + 1)
  return cur
}

/-- Phase 2 of `folioApexExpandApexModel`: write `apexM`, initialize `joinEdge[0..apexM-1] := m`,
and scan `G.edges` once, returning `cur + 1 + apexM`. -/
wram_def folioApexExpandJoinsPhase (fillP scanP : ℕ) (g, p, brOf, cur) {
  m := mem[g + 1]
  pp := p * p
  N := pp + 1
  apexM := 2 * (p * (p - 1)) + pp
  mem[cur] := apexM
  _z2 := fillP(cur + 1, apexM, m)
  _z3 := scanP(g, p, N, apexM, brOf, cur + 1)
  return cur + 1 + apexM
}

/-- Top-level marker-stop expansion and join scan (the apex-or-folio step of Lemma 14.1):
writes `1 :: (expandedApexModel G origV U y p B).encode` at `out`, using `G.n` scratch words
at `brOf`, and returns `out + 1 + (expandedApexModel G origV U y p B).encode.length`. -/
wram_def folioApexExpandApexModel (phase1P phase2P : ℕ) (g, bOff, bVerts, origV, uPtr, uLen, y, p, brOf, out) {
  cur := phase1P(g, bOff, bVerts, origV, uPtr, uLen, y, p, brOf, out)
  endP := phase2P(g, p, brOf, cur)
  return endP
}

/-! ### Specifications -/

def folioApexClassifyApexEdgeSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, a, b) args =>
    ⌜args = [p, a, b] ∧ 2 ≤ p ∧ 3 * p * p + 4 < 2 ^ w ∧ a < p * p + 1 ∧ b < p * p + 1⌝ *
    $ (120 : ℤ)
  post := fun (p, a, b) args v =>
    ⌜args = [p, a, b] ∧ v = classifyApexEdge p a b⌝

def folioApexFillArrSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (dst, len, val) args =>
    ⌜args = [dst, len, val] ∧ 10 < 2 ^ w ∧ val < 2 ^ w ∧ dst + len < 2 ^ w⌝ *
    Assn.free dst len * $ ((35 * len + 30 : ℕ) : ℤ)
  post := fun (dst, len, val) args _ =>
    ⌜args = [dst, len, val]⌝ * Assn.list dst (List.replicate len val)

def folioApexCopySuffixSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun (U, b, brOf) args => ⨆ (uPtr : ℕ) (brOfP : ℕ) (dst : ℕ),
    ⌜args = [uPtr, U.length, b, brOfP, dst] ∧ 10 < 2 ^ w ∧ b < 2 ^ w ∧
      (∀ u ∈ U, u < brOf.length) ∧ uPtr + U.length < 2 ^ w ∧
      brOfP + brOf.length < 2 ^ w ∧ dst + U.length < 2 ^ w⌝ *
    Assn.list uPtr U * Assn.list brOfP brOf * Assn.free dst U.length *
    $ ((45 * U.length + 30 : ℕ) : ℤ)
  post := fun (U, b, brOf) args ret => ⨆ (uPtr : ℕ) (brOfP : ℕ) (dst : ℕ),
    ⌜args = [uPtr, U.length, b, brOfP, dst] ∧ ret = dst + U.length⌝ *
    Assn.list uPtr U * Assn.list brOfP (markBranch brOf b U) * Assn.list dst U

def folioApexExpandOneBranchSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (N, B, origV, U, y, brOf, b) args =>
    ⨆ (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (dst : ℕ),
    let expB := expandBranch origV U y (B b)
    ⌜args = [bOff, bVerts, origVP, uPtr, U.length, y, brOfP, b, dst] ∧
      10 < 2 ^ w ∧ b < N ∧ N < 2 ^ w ∧ y < 2 ^ w ∧
      (∀ q ∈ B b, q < origV.length) ∧
      (∀ q ∈ B b, q ≠ y → origV.getD q 0 < brOf.length) ∧
      (∀ u ∈ U, u < brOf.length) ∧
      bOff + N + 1 < 2 ^ w ∧ bVerts + start B N < 2 ^ w ∧
      origVP + origV.length < 2 ^ w ∧ uPtr + U.length < 2 ^ w ∧
      brOfP + brOf.length < 2 ^ w ∧ dst + 1 + expB.length < 2 ^ w⌝ *
    Assn.adj bOff bVerts N B * Assn.list origVP origV * Assn.list uPtr U *
    Assn.list brOfP brOf * Assn.free dst (1 + expB.length) *
    $ ((65 * (B b).length + 55 * expB.length + 60 : ℕ) : ℤ)
  post := fun (N, B, origV, U, y, brOf, b) args ret =>
    ⨆ (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (dst : ℕ),
    let expB := expandBranch origV U y (B b)
    ⌜args = [bOff, bVerts, origVP, uPtr, U.length, y, brOfP, b, dst] ∧
      ret = dst + 1 + expB.length⌝ *
    Assn.adj bOff bVerts N B * Assn.list origVP origV * Assn.list uPtr U *
    Assn.list brOfP (markBranch brOf b expB) * Assn.list dst (encList expB)

/-- Total word length of `encLists ((List.range N).map (fun b => expandBranch origV U y (B b)))`. -/
def expandedBranchesEncLen (origV U : List ℕ) (y N : ℕ) (B : ℕ → List ℕ) : ℕ :=
  (encLists ((List.range N).map fun b => expandBranch origV U y (B b))).length

def folioApexExpandAllBranchesSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (N, B, origV, U, y, brOf) args =>
    ⨆ (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (dst : ℕ),
    let totLen := expandedBranchesEncLen origV U y N B
    ⌜args = [bOff, bVerts, origVP, uPtr, U.length, y, brOfP, N, dst] ∧
      10 < 2 ^ w ∧ N < 2 ^ w ∧ y < 2 ^ w ∧
      (∀ b < N, ∀ q ∈ B b, q < origV.length) ∧
      (∀ b < N, ∀ q ∈ B b, q ≠ y → origV.getD q 0 < brOf.length) ∧
      (∀ u ∈ U, u < brOf.length) ∧
      bOff + N + 1 < 2 ^ w ∧ bVerts + start B N < 2 ^ w ∧
      origVP + origV.length < 2 ^ w ∧ uPtr + U.length < 2 ^ w ∧
      brOfP + brOf.length < 2 ^ w ∧ dst + totLen < 2 ^ w⌝ *
    Assn.adj bOff bVerts N B * Assn.list origVP origV * Assn.list uPtr U *
    Assn.list brOfP brOf * Assn.free dst totLen *
    $ ((65 * start B N + 55 * totLen + 110 * N + 60 : ℕ) : ℤ)
  post := fun (N, B, origV, U, y, brOf) args ret =>
    ⨆ (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (dst : ℕ),
    let branches := (List.range N).map fun b => expandBranch origV U y (B b)
    let brOf' := (List.range N).foldl (fun arr b => markBranch arr b (branches.getD b [])) brOf
    ⌜args = [bOff, bVerts, origVP, uPtr, U.length, y, brOfP, N, dst] ∧
      ret = dst + (encLists branches).length⌝ *
    Assn.adj bOff bVerts N B * Assn.list origVP origV * Assn.list uPtr U *
    Assn.list brOfP brOf' * Assn.list dst (encLists branches)

def folioApexScanApexJoinsSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (G, p, brOf) args => ⨆ (g : ℕ) (brOfP : ℕ) (jeP : ℕ),
    ⌜args = [g, p, p * p + 1, apexEdgeCount p, brOfP, jeP] ∧
      2 ≤ p ∧ G.IsValid ∧ brOf.length = G.n ∧
      3 * p * p + 4 < 2 ^ w ∧
      g + G.encode.length < 2 ^ w ∧ brOfP + G.n < 2 ^ w ∧
      jeP + apexEdgeCount p < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list brOfP brOf *
    Assn.list jeP (List.replicate (apexEdgeCount p) G.m) *
    $ ((220 * G.m + 50 : ℕ) : ℤ)
  post := fun (G, p, brOf) args _ => ⨆ (g : ℕ) (brOfP : ℕ) (jeP : ℕ),
    ⌜args = [g, p, p * p + 1, apexEdgeCount p, brOfP, jeP]⌝ *
    Assn.list g G.encode * Assn.list brOfP brOf *
    Assn.list jeP (scanApexJoinsPrefix G p brOf G.m)

/-- Total output length `1 + (expandedApexModel G origV U y p B).encode.length`. -/
public def folioApexExpandOutLen (G : Graph) (origV U : List ℕ) (y p : ℕ) (B : ℕ → List ℕ) : ℕ :=
  1 + (expandedApexModel G origV U y p B).encode.length

/-- Step budget of `folioApexExpandApexModel`. -/
public def folioApexExpandCost (G : Graph) (origV U : List ℕ) (y p : ℕ) (B : ℕ → List ℕ) : ℕ :=
  65 * start B (p * p + 1) + 55 * expandedBranchesEncLen origV U y (p * p + 1) B +
  35 * G.n + 220 * G.m + 220 * (p * p + 1) + 35 * apexEdgeCount p + 350

/-- Complete specification of `folioApexExpandApexModel` (the apex-or-folio step of Lemma 14.1):
writes `1 :: M.encode` (where `M = expandedApexModel G origV U y p B`) contiguously at `out`,
preserving trailing free memory `r`, and returns `out + 1 + M.encode.length`. -/
public def folioApexExpandApexModelSpec (w : ℕ) :
    Spec (Graph × Graph × List ℕ × List ℕ × List ℕ × ℕ × ℕ × (ℕ → List ℕ) × ℕ) where
  pre := fun (G, Q, X, origV, U, y, p, B, r) args =>
    ⨆ (g : ℕ) (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (out : ℕ),
    let outLen := folioApexExpandOutLen G origV U y p B
    ⌜args = [g, bOff, bVerts, origVP, uPtr, U.length, y, p, brOfP, out] ∧
      ValidQuotientBranches G Q X origV U y p B ∧
      3 * p * p + 4 < 2 ^ w ∧ y < 2 ^ w ∧
      g + G.encode.length < 2 ^ w ∧
      bOff + (p * p + 1) + 1 < 2 ^ w ∧ bVerts + start B (p * p + 1) < 2 ^ w ∧
      origVP + origV.length < 2 ^ w ∧ uPtr + U.length < 2 ^ w ∧
      brOfP + G.n < 2 ^ w ∧ out + outLen + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.adj bOff bVerts (p * p + 1) B *
    Assn.list origVP origV * Assn.list uPtr U *
    Assn.free brOfP G.n * Assn.free out (outLen + r) *
    $ (folioApexExpandCost G origV U y p B : ℤ)
  post := fun (G, _Q, X, origV, U, y, p, B, r) args ret =>
    ⨆ (g : ℕ) (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (out : ℕ),
    let M := expandedApexModel G origV U y p B
    ⌜args = [g, bOff, bVerts, origVP, uPtr, U.length, y, p, brOfP, out] ∧
      ret = out + 1 + M.encode.length ∧
      M.IsModel (apexGrid p) G ∧
      (∀ x < (apexGrid p).n, Disjoint (M.branchSet x) (X.toFinset : Set ℕ))⌝ *
    Assn.list g G.encode * Assn.adj bOff bVerts (p * p + 1) B *
    Assn.list origVP origV * Assn.list uPtr U *
    Assn.block brOfP G.n * Assn.list out (1 :: M.encode) * Assn.free ret r

/-! ### Verification of every procedure -/

theorem folioApexClassifyApexEdge_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexClassifyApexEdge) :
    Meets w prog f (folioApexClassifyApexEdgeSpec w) := by
  sep_enter ⟨p, a, b⟩ with hp2 h3p ha hb
  dsimp only [folioApexClassifyApexEdgeSpec]
  have hpm1 : p - 1 ≤ p := Nat.sub_le p 1
  have hgridM : 2 * (p * (p - 1)) ≤ 2 * (p * p) := by wr_nlinarith
  have h3p' : 3 * (p * p) + 4 < 2 ^ w := by wr_nlinarith
  have hapexM : 2 * (p * (p - 1)) + p * p < 2 ^ w := by wr_omega
  have hpp_lt : p * p < 2 ^ w := by wr_omega
  have hp_pos : 0 < p := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hgridM_1 hapexM_1
  sep_step -- if b < a
  · sep_step; sep_step; sep_step -- lo := b; hi := a
    have hcl : classifyApexEdge p a b =
        if a = p * p then (if b < p * p then 2 * (p * (p - 1)) + b else 2 * (p * (p - 1)) + p * p)
        else if b / p = a / p ∧ b % p + 1 = a % p ∧ b / p < p ∧ a % p < p then
          (b / p) * (p - 1) + b % p
        else if b / p + 1 = a / p ∧ b % p = a % p ∧ a / p < p ∧ b % p < p then
          p * (p - 1) + (b / p) * p + b % p
        else 2 * (p * (p - 1)) + p * p := by
      simp [classifyApexEdge, hcond]
    rw [hcl]
    sep_step -- if hi == pp
    · rw [ite_eq_left hcond_1]
      sep_step -- if lo < pp
      rw [ite_eq_left hcond_2]; sep_run
    · rw [ite_eq_right hcond_1]
      have hd1 : b / p < p := Nat.div_lt_of_lt_mul (by wr_omega)
      have hm1 : b % p < p := Nat.mod_lt b hp_pos
      have hd2 : a / p < p := Nat.div_lt_of_lt_mul (by wr_omega)
      have hm2 : a % p < p := Nat.mod_lt a hp_pos
      sep_step; sep_step; sep_step; sep_step
      sep_step -- if r1 == r2
      · sep_step -- if c1 + 1 == c2
        · sep_step -- if r1 < p
          sep_step -- if c2 < p
          rw [ite_eq_left (show b / p = a / p ∧ b % p + 1 = a % p ∧ b / p < p ∧ a % p < p from
            ⟨hcond_2, hcond_3, hcond_4, hcond_5⟩)]
          have : b / p * (p - 1) + b % p < 2 ^ w := by wr_nlinarith
          sep_run
        · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
          sep_run
      · sep_step -- if r1 + 1 == r2
        · sep_step -- if c1 == c2
          · sep_step -- if r2 < p
            sep_step -- if c1 < p
            rw [ite_eq_right (by wr_omega),
              ite_eq_left (show b / p + 1 = a / p ∧ b % p = a % p ∧ a / p < p ∧ b % p < p from
                ⟨hcond_3, hcond_4, hcond_5, hcond_6⟩)]
            have : p * (p - 1) + b / p * p + b % p < 2 ^ w := by wr_nlinarith
            sep_run
          · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
            sep_run
        · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
          sep_run
  · sep_step -- skip
    have hcl : classifyApexEdge p a b =
        if b = p * p then (if a < p * p then 2 * (p * (p - 1)) + a else 2 * (p * (p - 1)) + p * p)
        else if a / p = b / p ∧ a % p + 1 = b % p ∧ a / p < p ∧ b % p < p then
          (a / p) * (p - 1) + a % p
        else if a / p + 1 = b / p ∧ a % p = b % p ∧ b / p < p ∧ a % p < p then
          p * (p - 1) + (a / p) * p + a % p
        else 2 * (p * (p - 1)) + p * p := by
      simp [classifyApexEdge, show ¬ b < a by wr_omega]
    rw [hcl]
    sep_step -- if hi == pp
    · rw [ite_eq_left hcond_1]
      sep_step -- if lo < pp
      · rw [ite_eq_left hcond_2]; sep_run
      · rw [ite_eq_right (by wr_omega)]; sep_run
    · rw [ite_eq_right hcond_1]
      have hd1 : a / p < p := Nat.div_lt_of_lt_mul (by wr_omega)
      have hm1 : a % p < p := Nat.mod_lt a hp_pos
      have hd2 : b / p < p := Nat.div_lt_of_lt_mul (by wr_omega)
      have hm2 : b % p < p := Nat.mod_lt b hp_pos
      sep_step; sep_step; sep_step; sep_step
      sep_step -- if r1 == r2
      · sep_step -- if c1 + 1 == c2
        · sep_step -- if r1 < p
          sep_step -- if c2 < p
          rw [ite_eq_left (show a / p = b / p ∧ a % p + 1 = b % p ∧ a / p < p ∧ b % p < p from
            ⟨hcond_2, hcond_3, hcond_4, hcond_5⟩)]
          have : a / p * (p - 1) + a % p < 2 ^ w := by wr_nlinarith
          sep_run
        · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
          sep_run
      · sep_step -- if r1 + 1 == r2
        · sep_step -- if c1 == c2
          · sep_step -- if r2 < p
            sep_step -- if c1 < p
            rw [ite_eq_right (by wr_omega),
              ite_eq_left (show a / p + 1 = b / p ∧ a % p = b % p ∧ b / p < p ∧ a % p < p from
                ⟨hcond_3, hcond_4, hcond_5, hcond_6⟩)]
            have : p * (p - 1) + a / p * p + a % p < 2 ^ w := by wr_nlinarith
            sep_run
          · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
            sep_run
        · rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
          sep_run

theorem folioApexFillArr_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexFillArr) :
    Meets w prog f (folioApexFillArrSpec w) := by
  sep_enter ⟨dst, len, val⟩ with h10 hval hdst
  let st (k : ℕ) : List ℕ := List.replicate k val ++ List.replicate (len - k) 0
  sep_apply (show Assn.free dst len = Assn.list dst (st 0) by simp [st, Assn.free])
  sep_for fun i =>
    ⟨[dst, len, val, i], i ≤ len, 20 * (len - i) + 10, [Assn.list dst (st i)]⟩
  · have hlen : (st i).length = len := by simp [st]; wr_omega
    sep_step
    unfold st
    rw [List.set_append, List.length_replicate,
      show len - i = (len - (i + 1)) + 1 by wr_omega,
      List.replicate_succ (n := len - (i + 1)),
      List.replicate_succ' (n := i)]
    simp
  · have hfin : st len = List.replicate len val := by simp [st]
    rw [hfin]; sep_run

theorem folioApexCopySuffix_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexCopySuffix) :
    Meets w prog f (folioApexCopySuffixSpec w) := by
  sep_enter ⟨U, b, brOf⟩ with h10 hb hUlt huPtr hbrOfP hdst
  sep_apply (show Assn.free dst U.length =
      Assn.list dst (U.take 0) * Assn.free (dst + 0) (U.length - 0) by simp)
  sep_apply (show Assn.list brOfP brOf = Assn.list brOfP (markBranch brOf b (U.take 0)) by
    simp [markBranch])
  sep_for (fun k (u_t : ℕ) =>
    ⟨[uPtr, U.length, b, brOfP, dst, k, u_t], k ≤ U.length, 32 * (U.length - k) + 10,
      [Assn.list uPtr U,
       Assn.list brOfP (markBranch brOf b (U.take k)),
       Assn.list dst (U.take k),
       Assn.free (dst + k) (U.length - k)]⟩)
    with u_t
  · have hsp : U.length - k = 1 + (U.length - (k + 1)) := by wr_omega
    have hu_lt : U[k]'hhi < brOf.length := hUlt _ (List.getElem_mem hhi)
    have hblen : (markBranch brOf b (U.take k)).length = brOf.length := markBranch_length _ _ _
    rw [hsp]
    sep_apply (Assn.free_add (dst + k) 1 (U.length - (k + 1)))
    sep_step -- u := mem[uPtr + k]
    sep_step -- mem[dst + k] := u
    sep_step -- mem[brOf + u] := b
    have hlist : Assn.list dst (U.take k) * Assn.list (dst + k) ((List.replicate 1 0).set 0 (U[k]'hhi)) =
        Assn.list dst (U.take (k + 1)) := by
      have hl : (U.take k).length = k := by simp [Nat.min_eq_left (by wr_omega : k ≤ U.length)]
      rw [show dst + k = dst + (U.take k).length by rw [hl], ← Assn.list_append]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]; rfl
    have hbr : (markBranch brOf b (U.take k)).set (U[k]'hhi) b = markBranch brOf b (U.take (k + 1)) := by
      simp only [markBranch, List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hbr, show dst + k + 1 = dst + (k + 1) by wr_omega]
    sep_apply hlist
    sep_run
  · rw [Nat.sub_self, Assn.free_zero, List.take_length]
    sep_run

theorem folioApexExpandOneBranch_meets {w : ℕ} {prog : Program} {f fCopy : ℕ}
    (hp : prog.procs[f]? = some (folioApexExpandOneBranch fCopy))
    (hCopy : Meets w prog fCopy (folioApexCopySuffixSpec w)) :
    Meets w prog f (folioApexExpandOneBranchSpec w) := by
  sep_enter ⟨N, B, origV, U, y, brOf, b⟩ with h10 hb hN hy hBq horigLt hUlt hbOff hbVerts horigP huPtr hbrOfP hdst
  sep_apply (adj_eq bOff bVerts N B).symm
  have hlo := length_offsets N B
  have hO0 : (offsets N B)[b]'(by wr_omega) = start B b := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets N B)[b + 1]'(by wr_omega) = start B b + (B b).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  wr_set expB := expandBranch origV U y (B b)
  let pref (r : ℕ) : List ℕ := expandBranch origV U y ((B b).take r)
  let suff (r : ℕ) : List ℕ := expandBranch origV U y ((B b).drop r)
  have hps : ∀ r, pref r ++ suff r = expB := fun r => by
    dsimp only [pref, suff, expB, expandBranch]
    rw [← List.flatMap_append, List.take_append_drop]
  have hps_len : ∀ r, (pref r).length + (suff r).length = expB.length := fun r => by
    rw [← List.length_append, hps r]
  sep_apply (Assn.free_add dst 1 expB.length)
  sep_step -- lo := mem[bOff + b]
  sep_step -- hi := mem[bOff + b + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  sep_step -- cur := dst + 1
  sep_apply (show Assn.free (dst + 1) expB.length =
      Assn.list (dst + 1) (pref (start B b - start B b)) *
      Assn.free (dst + 1 + (pref (start B b - start B b)).length) (suff (start B b - start B b)).length by
    simp [pref, suff, expandBranch, expB])
  sep_apply (show Assn.list brOfP brOf = Assn.list brOfP (markBranch brOf b (pref (start B b - start B b))) by
    simp [pref, expandBranch, markBranch])
  have hcur0 : dst + 1 = dst + 1 + (pref (start B b - start B b)).length := by
    simp [pref, expandBranch]
  have hsuff0_len : (suff (start B b - start B b)).length = expB.length := by
    simp [suff, expandBranch, expB]
  sep_for (fun j (t : ℕ × ℕ) =>
    let r := j - start B b
    ⟨[bOff, bVerts, origVP, uPtr, U.length, y, brOfP, b, dst,
      start B b, start B b + (B b).length, dst + 1 + (pref r).length, j, t.1, t.2],
      start B b ≤ j,
      55 * (start B b + (B b).length - j) + 55 * (suff r).length + 20,
      [Assn.list bOff (offsets N B),
       Assn.list bVerts (targets N B),
       Assn.list origVP origV,
       Assn.list uPtr U,
       Assn.list brOfP (markBranch brOf b (pref r)),
       Assn.list dst (List.replicate 1 0),
       Assn.list (dst + 1) (pref r),
       Assn.free (dst + 1 + (pref r).length) (suff r).length]⟩)
    with ⟨q_t, v_t⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start B b + r := ⟨j - start B b, by wr_omega⟩
    have hr : r < (B b).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start B b + r + 1 - start B b = r + 1 by wr_omega]
    have hltb : (targets N B).length = start B N := length_targets _ _
    have hsu := start_succ B b
    have hsn := start_mono B (show b + 1 ≤ N by wr_omega)
    have hNB : (targets N B)[start B b + r]'(by wr_omega) = (B b)[r]'hr := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hb hr, List.getD_eq_getElem _ _ hr]
    have hq_mem : (B b)[r]'hr ∈ B b := List.getElem_mem hr
    have hq_lt : (B b)[r]'hr < origV.length := hBq _ hq_mem
    have hblen : (markBranch brOf b (pref r)).length = brOf.length := markBranch_length _ _ _
    have hps_r := hps_len r
    have hsuff_step : suff r =
        (if (B b)[r]'hr = y then U else [origV.getD ((B b)[r]'hr) 0]) ++ suff (r + 1) := by
      dsimp only [suff, expandBranch]
      rw [List.drop_eq_getElem_cons hr, List.flatMap_cons]
    have hpref_step : pref (r + 1) =
        pref r ++ (if (B b)[r]'hr = y then U else [origV.getD ((B b)[r]'hr) 0]) := by
      dsimp only [pref, expandBranch]
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton]
    sep_step -- q := mem[bVerts + j]
    rw [hNB] at hq; subst hq
    sep_step -- if q == y
    · simp only [hcond, ↓reduceIte] at hsuff_step hpref_step
      have hsp : (suff r).length = U.length + (suff (r + 1)).length := by
        rw [hsuff_step, List.length_append]
      rw [hsp]
      sep_apply (Assn.free_add' (dst + 1 + (pref r).length) U.length (suff (r + 1)).length)
      sep_step -- cur := copyP(...)
      have hlist : Assn.list (dst + 1) (pref r) * Assn.list (dst + 1 + (pref r).length) U =
          Assn.list (dst + 1) (pref (r + 1)) := by
        rw [← Assn.list_append, hpref_step]
      have hbr : markBranch (markBranch brOf b (pref r)) b U = markBranch brOf b (pref (r + 1)) := by
        rw [hpref_step]; simp [markBranch, List.foldl_append]
      have hcur : dst + 1 + (pref r).length + U.length = dst + 1 + (pref (r + 1)).length := by
        rw [hpref_step, List.length_append]; wr_omega
      rw [hbr, hcur]
      sep_apply hlist
      sep_run
    · simp only [hcond, ↓reduceIte] at hsuff_step hpref_step
      have hsp : (suff r).length = 1 + (suff (r + 1)).length := by
        rw [hsuff_step, List.length_append]; simp
      have hv_lt : origV.getD ((B b)[r]'hr) 0 < brOf.length := horigLt _ hq_mem hcond
      rw [hsp]
      sep_apply (Assn.free_add (dst + 1 + (pref r).length) 1 (suff (r + 1)).length)
      sep_step -- v := mem[origV + q]
      have hgetV : origV[(B b)[r]'hr]'hq_lt = origV.getD ((B b)[r]'hr) 0 := (List.getD_eq_getElem _ _ _).symm
      rw [hgetV] at hv; subst hv
      sep_step -- mem[cur] := v
      sep_step -- mem[brOf + v] := b
      sep_step -- cur := cur + 1
      have hlist : Assn.list (dst + 1) (pref r) *
          Assn.list (dst + 1 + (pref r).length) ((List.replicate 1 0).set 0 (origV.getD ((B b)[r]'hr) 0)) =
          Assn.list (dst + 1) (pref (r + 1)) := by
        rw [← Assn.list_append, hpref_step]; rfl
      have hbr : (markBranch brOf b (pref r)).set (origV.getD ((B b)[r]'hr) 0) b =
          markBranch brOf b (pref (r + 1)) := by
        rw [hpref_step]; simp [markBranch, List.foldl_append]
      have hcur : dst + 1 + (pref r).length + 1 = dst + 1 + (pref (r + 1)).length := by
        rw [hpref_step, List.length_append]; simp; wr_omega
      rw [hbr, hcur]
      sep_apply hlist
      sep_run
  · rw [Nat.add_sub_cancel_left]
    have hpf : pref (B b).length = expB := by simp [pref, expB]
    have hsf : (suff (B b).length).length = 0 := by simp [suff, expandBranch]
    rw [hpf, hsf, Assn.free_zero]
    sep_step -- mem[dst] := cur - (dst + 1)
    rw [show dst + 1 + expB.length - (dst + 1) = expB.length by wr_omega]
    have hcomb : Assn.list dst ((List.replicate 1 0).set 0 expB.length) * Assn.list (dst + 1) expB =
        Assn.list dst (encList expB) := by
      simp [encList, Assn.list]
    sep_apply (adj_eq bOff bVerts N B)
    sep_apply hcomb
    sep_run

theorem folioApexExpandAllBranches_meets {w : ℕ} {prog : Program} {f fExpOne : ℕ}
    (hp : prog.procs[f]? = some (folioApexExpandAllBranches fExpOne))
    (hExpOne : Meets w prog fExpOne (folioApexExpandOneBranchSpec w)) :
    Meets w prog f (folioApexExpandAllBranchesSpec w) := by
  sep_enter ⟨N, B, origV, U, y, brOf⟩ with h10 hN hy hBq horigLt hUlt hbOff hbVerts horigP huPtr hbrOfP hdst
  let branches := (List.range N).map fun b => expandBranch origV U y (B b)
  let prefEnc (k : ℕ) : List ℕ :=
    N :: ((List.range k).flatMap fun b => encList (expandBranch origV U y (B b)))
  let suffEnc (k : ℕ) : List ℕ :=
    (List.range (N - k)).flatMap fun i => encList (expandBranch origV U y (B (k + i)))
  let brAt (k : ℕ) : List ℕ :=
    (List.range k).foldl (fun arr b => markBranch arr b (branches.getD b [])) brOf
  have hbrAt_len : ∀ k, (brAt k).length = brOf.length := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [brAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, markBranch_length]
      exact ih
  have hsuff0 : (prefEnc 0).length + (suffEnc 0).length = expandedBranchesEncLen origV U y N B := by
    simp [prefEnc, suffEnc, expandedBranchesEncLen, encLists, List.flatMap_map]; wr_omega
  have hsplit : ∀ k < N, suffEnc k = encList (expandBranch origV U y (B k)) ++ suffEnc (k + 1) := by
    intro k hk
    dsimp only [suffEnc]
    rw [show N - k = (N - (k + 1)) + 1 by wr_omega, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, Nat.add_zero]
    congr 1
    refine List.flatMap_congr fun i _ => ?_
    rw [show k + (i + 1) = k + 1 + i by wr_omega]
  have hlenEq : ∀ k ≤ N, (prefEnc k).length + (suffEnc k).length = expandedBranchesEncLen origV U y N B := by
    intro k hk
    induction k with
    | zero => exact hsuff0
    | succ k ih =>
      have hk' : k < N := by wr_omega
      have h1 := ih (by wr_omega)
      have h2 : (prefEnc (k + 1)).length = (prefEnc k).length + (encList (expandBranch origV U y (B k))).length := by
        simp [prefEnc, List.range_succ]; wr_omega
      have h3 : (suffEnc k).length = (encList (expandBranch origV U y (B k))).length + (suffEnc (k + 1)).length := by
        rw [hsplit k hk', List.length_append]
      wr_omega
  have htot_pos : 1 ≤ expandedBranchesEncLen origV U y N B := by
    unfold expandedBranchesEncLen encLists; simp
  rw [show expandedBranchesEncLen origV U y N B = 1 + (suffEnc 0).length by simp [prefEnc] at hsuff0; wr_omega]
  sep_apply (Assn.free_add dst 1 (suffEnc 0).length)
  sep_step -- mem[dst] := N
  sep_step -- cur := dst + 1
  sep_apply (show Assn.list dst ((List.replicate 1 0).set 0 N) = Assn.list dst (prefEnc 0) by rfl)
  sep_apply (show Assn.free (dst + 1) (suffEnc 0).length =
      Assn.free (dst + (prefEnc 0).length) (suffEnc 0).length by rfl)
  sep_apply (show Assn.list brOfP brOf = Assn.list brOfP (brAt 0) by rfl)
  sep_for fun b =>
    ⟨[bOff, bVerts, origVP, uPtr, U.length, y, brOfP, N, dst, dst + (prefEnc b).length, b],
      b ≤ N,
      65 * (start B N - start B b) + 55 * (suffEnc b).length + 95 * (N - b) + 15,
      [Assn.adj bOff bVerts N B,
       Assn.list origVP origV,
       Assn.list uPtr U,
       Assn.list brOfP (brAt b),
       Assn.list dst (prefEnc b),
       Assn.free (dst + (prefEnc b).length) (suffEnc b).length]⟩
  · have hsp : (suffEnc b).length = (1 + (expandBranch origV U y (B b)).length) + (suffEnc (b + 1)).length := by
      rw [hsplit b (by wr_omega), List.length_append, encList]; simp; wr_omega
    have hlt_eq := hlenEq b (by wr_omega)
    have hsu := start_succ B b
    have hsn := start_mono B (show b + 1 ≤ N by wr_omega)
    have hbrlen := hbrAt_len b
    -- branch vertices are valid indices into `origV`
    have hBq_b : ∀ q ∈ B b, q < origV.length := hBq b hhi
    have horigLt_b : ∀ q ∈ B b, q ≠ y → origV.getD q 0 < (brAt b).length :=
      fun q hq hqy => hbrlen ▸ horigLt b hhi q hq hqy
    have hUlt_b : ∀ u ∈ U, u < (brAt b).length := fun u hu => hbrlen ▸ hUlt u hu
    rw [hsp]
    sep_apply (Assn.free_add' (dst + (prefEnc b).length) (1 + (expandBranch origV U y (B b)).length) (suffEnc (b + 1)).length)
    sep_step -- cur := expOneP(...)
    have hlist : Assn.list dst (prefEnc b) *
        Assn.list (dst + (prefEnc b).length) (encList (expandBranch origV U y (B b))) =
        Assn.list dst (prefEnc (b + 1)) := by
      rw [← Assn.list_append]
      congr 1; simp [prefEnc, List.range_succ]
    have hbr_step : markBranch (brAt b) b (expandBranch origV U y (B b)) = brAt (b + 1) := by
      have hgetB : branches.getD b [] = expandBranch origV U y (B b) := by
        rw [List.getD_eq_getElem _ _ (by simp [branches, hhi])]; simp [branches]
      simp only [brAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hgetB]
    have hcur : dst + (prefEnc b).length + 1 + (expandBranch origV U y (B b)).length =
        dst + (prefEnc (b + 1)).length := by
      simp [prefEnc, encList, List.range_succ]; wr_omega
    rw [hbr_step, show dst + (prefEnc b).length + (1 + (expandBranch origV U y (B b)).length) =
        dst + (prefEnc (b + 1)).length by wr_omega]
    sep_apply hlist
    sep_run
  · have hsfN : (suffEnc N).length = 0 := by simp [suffEnc]
    have hpfN : prefEnc N = encLists branches := by
      simp [prefEnc, encLists, branches, List.flatMap_map]
    rw [hsfN, Assn.free_zero, hpfN]
    sep_run

theorem folioApexScanApexJoins_meets {w : ℕ} {prog : Program} {f fClass : ℕ}
    (hp : prog.procs[f]? = some (folioApexScanApexJoins fClass))
    (hClass : Meets w prog fClass (folioApexClassifyApexEdgeSpec w)) :
    Meets w prog f (folioApexScanApexJoinsSpec w) := by
  sep_enter ⟨G, p, brOf⟩ with hp2 hG hbrLen h3p hg hbrOfP hjeP
  have hGenc : G.encode = G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2] := rfl
  have hGenc_len : G.encode.length = 2 + 2 * G.m := by
    rw [hGenc]
    have hfm : (G.edges.flatMap fun e => [e.1, e.2]).length = 2 * G.m := by
      change (G.edges.flatMap fun e => [e.1, e.2]).length = 2 * G.edges.length
      induction G.edges with
      | nil => simp
      | cons hd tl ih => simp [ih]; wr_omega
    simp [hfm]; wr_omega
  have hm_lt : G.m < 2 ^ w := by wr_omega
  have hgetM : G.encode[1]'(by wr_omega) = G.m := rfl
  sep_step -- m := mem[g + 1]
  rw [hgetM] at hm; subst hm
  sep_apply (show Assn.list jeP (List.replicate (apexEdgeCount p) G.m) =
      Assn.list jeP (scanApexJoinsPrefix G p brOf 0) by rfl)
  sep_for (fun e (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[g, p, p * p + 1, apexEdgeCount p, brOfP, jeP, G.m, e, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      e ≤ G.m, 210 * (G.m - e) + 15,
      [Assn.list g G.encode,
       Assn.list brOfP brOf,
       Assn.list jeP (scanApexJoinsPrefix G p brOf e)]⟩)
    with ⟨u_t, v_t, bu_t, bv_t, idx_t⟩
  · have hje_len : (scanApexJoinsPrefix G p brOf e).length = apexEdgeCount p :=
      scanApexJoinsPrefix_length G p brOf e
    have hstep : scanApexJoinsPrefix G p brOf (e + 1) =
        joinScanStep p brOf (scanApexJoinsPrefix G p brOf e) e (G.edges.getD e (0, 0)) := by
      simp [scanApexJoinsPrefix, List.range_succ]
    rw [hstep]
    have hgetE : ∀ k (hk : k < G.m),
        G.encode[k + k + 2]'(by wr_omega) = (G.edges.getD k (0, 0)).1 ∧
        G.encode[k + k + 3]'(by wr_omega) = (G.edges.getD k (0, 0)).2 := by
      intro k hk
      rw [List.getD_eq_getElem _ _ hk]
      have hfm_get : ∀ (es : List (ℕ × ℕ)) (i : ℕ) (hi : i < es.length),
          (es.flatMap fun x => [x.1, x.2])[2 * i]'(by
            have : (es.flatMap fun x => [x.1, x.2]).length = 2 * es.length := by
              clear hi; induction es with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
            wr_omega) = (es[i]'hi).1 ∧
          (es.flatMap fun x => [x.1, x.2])[2 * i + 1]'(by
            have : (es.flatMap fun x => [x.1, x.2]).length = 2 * es.length := by
              clear hi; induction es with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
            wr_omega) = (es[i]'hi).2 := by
        intro es
        induction es with
        | nil => intro _ hi; simp at hi
        | cons hd tl ih =>
          intro i hi
          cases i with
          | zero => simp
          | succ i =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            have := ih i (by simp at hi; wr_omega)
            simpa [show 2 * (i + 1) = (2 * i) + 2 by wr_omega,
              show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by wr_omega] using this
      obtain ⟨h1, h2⟩ := hfm_get G.edges k hk
      constructor
      · simpa [hGenc, show k + k + 2 = (2 * k) + 2 by wr_omega] using h1
      · simpa [hGenc, show k + k + 3 = (2 * k + 1) + 2 by wr_omega] using h2
    obtain ⟨hgetU, hgetV⟩ := hgetE e hhi
    have he_mem : G.edges.getD e (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    obtain ⟨hu_lt, hv_lt⟩ := hG _ he_mem
    sep_step -- u := mem[g + 2 + e + e]
    sep_step -- v := mem[g + 2 + e + e + 1]
    rw [hgetU] at hu; rw [hgetV] at hv; subst hu hv
    sep_step -- bu := mem[brOf + u]
    sep_step -- bv := mem[brOf + v]
    have hbu_eq : brOf[(G.edges.getD e (0, 0)).1]'(by wr_omega) = brOf.getD (G.edges.getD e (0, 0)).1 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hbv_eq : brOf[(G.edges.getD e (0, 0)).2]'(by wr_omega) = brOf.getD (G.edges.getD e (0, 0)).2 0 :=
      (List.getD_eq_getElem _ _ _).symm
    rw [hbu_eq] at hbu; rw [hbv_eq] at hbv; subst hbu hbv
    unfold joinScanStep
    dsimp only
    sep_step -- if bu < N
    · sep_step -- if bv < N
      · sep_step -- if bu == bv
        · rw [ite_eq_right (by wr_omega)]; sep_run
        · rw [ite_eq_left (show brOf.getD (G.edges.getD e (0, 0)).1 0 < p * p + 1 ∧
            brOf.getD (G.edges.getD e (0, 0)).2 0 < p * p + 1 ∧
            brOf.getD (G.edges.getD e (0, 0)).1 0 ≠ brOf.getD (G.edges.getD e (0, 0)).2 0 from
              ⟨hcond, hcond_1, hcond_2⟩)]
          sep_step -- idx := classP(p, bu, bv)
          subst hidx
          sep_step -- if idx < apexM
          · rw [ite_eq_left hcond_3]
            sep_step -- mem[joinEdge + idx] := e
          · rw [ite_eq_right (by wr_omega)]
            sep_run
      · rw [ite_eq_right (by wr_omega)]; sep_run
    · rw [ite_eq_right (by wr_omega)]; sep_run
  · sep_run

def folioApexExpandBranchesPhaseSpec (w : ℕ) :
    Spec (Graph × Graph × List ℕ × List ℕ × List ℕ × ℕ × ℕ × (ℕ → List ℕ) × ℕ) where
  pre := fun (G, Q, X, origV, U, y, p, B, r2) args =>
    ⨆ (g : ℕ) (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (out : ℕ),
    let brLen := expandedBranchesEncLen origV U y (p * p + 1) B
    ⌜args = [g, bOff, bVerts, origVP, uPtr, U.length, y, p, brOfP, out] ∧
      ValidQuotientBranches G Q X origV U y p B ∧
      3 * p * p + 4 < 2 ^ w ∧ y < 2 ^ w ∧
      g + G.encode.length < 2 ^ w ∧
      bOff + (p * p + 1) + 1 < 2 ^ w ∧ bVerts + start B (p * p + 1) < 2 ^ w ∧
      origVP + origV.length < 2 ^ w ∧ uPtr + U.length < 2 ^ w ∧
      brOfP + G.n < 2 ^ w ∧ out + 1 + brLen + r2 < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.adj bOff bVerts (p * p + 1) B *
    Assn.list origVP origV * Assn.list uPtr U *
    Assn.free brOfP G.n * Assn.free out (1 + brLen + r2) *
    $ ((65 * start B (p * p + 1) + 55 * brLen + 35 * G.n + 110 * (p * p + 1) + 160 : ℕ) : ℤ)
  post := fun (G, _Q, _X, origV, U, y, p, B, r2) args ret =>
    ⨆ (g : ℕ) (bOff : ℕ) (bVerts : ℕ) (origVP : ℕ) (uPtr : ℕ) (brOfP : ℕ) (out : ℕ),
    let N := p * p + 1
    let branches := (List.range N).map fun b => expandBranch origV U y (B b)
    let brOf := (List.range N).foldl (fun arr b => markBranch arr b (branches.getD b []))
      (List.replicate G.n N)
    ⌜args = [g, bOff, bVerts, origVP, uPtr, U.length, y, p, brOfP, out] ∧
      ret = out + 1 + (encLists branches).length⌝ *
    Assn.list g G.encode * Assn.adj bOff bVerts N B *
    Assn.list origVP origV * Assn.list uPtr U *
    Assn.list brOfP brOf * Assn.list out (1 :: encLists branches) * Assn.free ret r2

def folioApexExpandJoinsPhaseSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × ℕ) where
  pre := fun (G, p, brOf, r) args => ⨆ (g : ℕ) (brOfP : ℕ) (cur : ℕ),
    let apexM := apexEdgeCount p
    ⌜args = [g, p, brOfP, cur] ∧
      2 ≤ p ∧ G.IsValid ∧ brOf.length = G.n ∧
      3 * p * p + 4 < 2 ^ w ∧
      g + G.encode.length < 2 ^ w ∧ brOfP + G.n < 2 ^ w ∧
      cur + 1 + apexM + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list brOfP brOf * Assn.free cur (1 + apexM + r) *
    $ ((220 * G.m + 35 * apexM + 160 : ℕ) : ℤ)
  post := fun (G, p, brOf, r) args ret => ⨆ (g : ℕ) (brOfP : ℕ) (cur : ℕ),
    let apexM := apexEdgeCount p
    ⌜args = [g, p, brOfP, cur] ∧ ret = cur + 1 + apexM⌝ *
    Assn.list g G.encode * Assn.list brOfP brOf *
    Assn.list cur (apexM :: scanApexJoinsPrefix G p brOf G.m) * Assn.free ret r

theorem folioApexExpandBranchesPhase_meets {w : ℕ} {prog : Program} {f fFill fExpAll : ℕ}
    (hp : prog.procs[f]? = some (folioApexExpandBranchesPhase fFill fExpAll))
    (hFill : Meets w prog fFill (folioApexFillArrSpec w))
    (hExpAll : Meets w prog fExpAll (folioApexExpandAllBranchesSpec w)) :
    Meets w prog f (folioApexExpandBranchesPhaseSpec w) := by
  sep_enter ⟨G, Q, X, origV, U, y, p, B, r2⟩ with hV h3p hy hg hbOff hbVerts horigP huPtr hbrOfP hout
  have h10 : 10 < 2 ^ w := by have := hV.hp; wr_nlinarith
  have hGenc : G.encode = G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2] := rfl
  have hGenc_len : 2 ≤ G.encode.length := by rw [hGenc]; simp
  wr_set N := p * p + 1
  wr_set branches := (List.range N).map fun b => expandBranch origV U y (B b)
  have hlenB : (encLists branches).length = expandedBranchesEncLen origV U y N B := rfl
  have hsplit : 1 + expandedBranchesEncLen origV U y N B + r2 =
      1 + (expandedBranchesEncLen origV U y N B + r2) := by wr_omega
  rw [hsplit]
  sep_apply (Assn.free_add out 1 _)
  sep_step -- n := mem[g]
  have hgn : G.encode[0]'(by wr_omega) = G.n := rfl
  rw [hgn] at hn; subst hn
  sep_step -- pp := p * p
  sep_step -- N := pp + 1
  have hN_eq : N_1 = N := hN_1
  rw [hN_eq]
  sep_step -- _z1 := fillP(brOf, n, N)
  sep_step -- mem[out] := 1
  sep_apply (Assn.free_add' (out + 1) (expandedBranchesEncLen origV U y N B) r2)
  have hBq : ∀ b < N, ∀ q ∈ B b, q < origV.length := fun b hb q hq =>
    hV.horig_len.symm ▸ hV.hB_sub b hb q hq
  have horigLt : ∀ b < N, ∀ q ∈ B b, q ≠ y → origV.getD q 0 < (List.replicate G.n N).length :=
    fun b hb q hq hqy => by rw [List.length_replicate]; exact (hV.horig_lt q (hV.hB_sub b hb q hq) hqy).1
  have hUlt : ∀ u ∈ U, u < (List.replicate G.n N).length :=
    fun u hu => by rw [List.length_replicate]; exact hV.hU_sub u hu
  sep_step -- cur := expAllP(...)
  have hcomb :
      Assn.list out ((List.replicate 1 0).set 0 1) *
      Assn.list (out + 1) (encLists branches) =
      Assn.list out (1 :: encLists branches) := by
    simp [Assn.list]
  rw [← hlenB, ← hcur]
  sep_apply hcomb
  sep_run

theorem folioApexExpandJoinsPhase_meets {w : ℕ} {prog : Program} {f fFill fScan : ℕ}
    (hp : prog.procs[f]? = some (folioApexExpandJoinsPhase fFill fScan))
    (hFill : Meets w prog fFill (folioApexFillArrSpec w))
    (hScan : Meets w prog fScan (folioApexScanApexJoinsSpec w)) :
    Meets w prog f (folioApexExpandJoinsPhaseSpec w) := by
  sep_enter ⟨G, p, brOf, r⟩ with hp2 hG hbrLen h3p hg hbrOfP hcur
  have h10 : 10 < 2 ^ w := by wr_nlinarith
  have hGenc : G.encode = G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2] := rfl
  have hGenc_len : 2 ≤ G.encode.length := by rw [hGenc]; simp
  wr_set N := p * p + 1
  wr_set apexM := apexEdgeCount p
  have hpm1 : p - 1 ≤ p := Nat.sub_le p 1
  have h3p' : 3 * (p * p) + 4 < 2 ^ w := by wr_nlinarith
  have hgridM : 2 * (p * (p - 1)) ≤ 2 * (p * p) := by wr_nlinarith
  have hapex_lt : apexM < 2 ^ w := by dsimp only [apexM, apexEdgeCount]; wr_omega
  have hsplit : 1 + apexM + r = 1 + (apexM + r) := by wr_omega
  rw [hsplit]
  sep_apply (Assn.free_add cur 1 (apexM + r))
  sep_step -- m := mem[g + 1]
  have hgm : G.encode[1]'(by wr_omega) = G.m := rfl
  rw [hgm] at hm; subst hm
  sep_step -- pp := p * p
  sep_step -- N := pp + 1
  sep_step -- apexM := 2 * (p * (p - 1)) + pp
  have hN_eq : N_1 = N := hN_1
  have hapex_eq : apexM_1 = apexM := hapexM_1
  rw [hN_eq, hapex_eq]
  sep_step -- mem[cur] := apexM
  sep_apply (Assn.free_add' (cur + 1) apexM r)
  sep_step -- _z2 := fillP(cur + 1, apexM, m)
  sep_step -- _z3 := scanP(g, p, N, apexM, brOf, cur + 1)
  have hcomb :
      Assn.list cur ((List.replicate 1 0).set 0 apexM) *
      Assn.list (cur + 1) (scanApexJoinsPrefix G p brOf G.m) =
      Assn.list cur (apexM :: scanApexJoinsPrefix G p brOf G.m) := by
    simp [Assn.list]
  sep_apply hcomb
  sep_run

theorem folioApexExpandApexModel_meets {w : ℕ} {prog : Program} {f fP1 fP2 : ℕ}
    (hp : prog.procs[f]? = some (folioApexExpandApexModel fP1 fP2))
    (hP1 : Meets w prog fP1 (folioApexExpandBranchesPhaseSpec w))
    (hP2 : Meets w prog fP2 (folioApexExpandJoinsPhaseSpec w)) :
    Meets w prog f (folioApexExpandApexModelSpec w) := by
  sep_enter ⟨G, Q, X, origV, U, y, p, B, r⟩ with hV h3p hy hg hbOff hbVerts horigP huPtr hbrOfP hout
  wr_set N := p * p + 1
  wr_set apexM := apexEdgeCount p
  wr_set branches := (List.range N).map fun b => expandBranch origV U y (B b)
  wr_set brOf := (List.range N).foldl (fun arr b => markBranch arr b (branches.getD b []))
    (List.replicate G.n N)
  wr_set M := expandedApexModel G origV U y p B
  have hM_enc : M.encode = encLists branches ++ (apexM :: scanApexJoinsPrefix G p brOf G.m) := by
    unfold MinorModel.encode encList
    change encLists branches ++
      ((scanApexJoinsPrefix G p brOf G.m).length :: scanApexJoinsPrefix G p brOf G.m) = _
    rw [scanApexJoinsPrefix_length]
  have hlenB : (encLists branches).length = expandedBranchesEncLen origV U y N B := rfl
  have houtLen : folioApexExpandOutLen G origV U y p B =
      1 + expandedBranchesEncLen origV U y N B + 1 + apexM := by
    unfold folioApexExpandOutLen
    rw [hM_enc, List.length_append, List.length_cons, scanApexJoinsPrefix_length, hlenB]
    wr_omega
  have hsplit : folioApexExpandOutLen G origV U y p B + r =
      1 + expandedBranchesEncLen origV U y N B + (1 + apexM + r) := by wr_omega
  have hout1 : out + 1 + expandedBranchesEncLen origV U y (p * p + 1) B + (1 + apexM + r) < 2 ^ w := by
    dsimp only [N] at houtLen; wr_omega
  rw [hsplit]
  sep_step -- cur := phase1P(...)
  have hp2 : 2 ≤ p := hV.hp
  have hGvalid : G.IsValid := hV.hG
  have hbrOf_len : brOf.length = G.n := by
    have : ∀ k, ((List.range k).foldl (fun arr b => markBranch arr b (branches.getD b []))
        (List.replicate G.n N)).length = G.n := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, markBranch_length]
        exact ih
    exact this N
  dsimp only [brOf, branches, N] at hbrOf_len
  have hcur_lt : cur + 1 + apexEdgeCount p + r < 2 ^ w := by
    rw [hcur]
    have h1 : (encLists (List.map (fun b ↦ expandBranch origV U y (B b)) (List.range (p * p + 1)))).length =
        expandedBranchesEncLen origV U y N B := rfl
    dsimp only [apexM] at houtLen
    wr_omega
  sep_step -- endP := phase2P(...)
  have hbrBlk : Assn.list brOfP brOf ≤ Assn.block brOfP G.n := Assn.list_le_block hbrOf_len
  have hcomb :
      Assn.list out (1 :: encLists branches) *
      Assn.list (out + 1 + (encLists branches).length) (apexM :: scanApexJoinsPrefix G p brOf G.m) =
      Assn.list out (1 :: M.encode) := by
    rw [hM_enc]
    have h1 : (1 :: encLists branches).length = 1 + (encLists branches).length := by simp; wr_omega
    rw [show out + 1 + (encLists branches).length = out + (1 :: encLists branches).length by wr_omega,
      ← Assn.list_append]
    rfl
  obtain ⟨hMod, hDisjX, _⟩ := expandedApexModel_isAnswer (b := fun _ => 0) (d := 0) hV
  have hM_len : M.encode.length = (encLists branches).length + 1 + apexM := by
    rw [hM_enc, List.length_append, List.length_cons, scanApexJoinsPrefix_length]; wr_omega
  have hend_eq : endP = out + 1 + (expandedApexModel G origV U y p B).encode.length := by
    rw [hendP, hcur]
    dsimp only [M, branches, apexM, N] at hM_len
    wr_omega
  dsimp only [folioApexExpandCost]
  sep_apply hbrBlk
  sep_apply hcomb
  sep_run

/-- Deterministic linkable module exporting the apex-or-folio marker-stop expansion and single-pass
join scan (`folioApexExpandApexModel`). -/
public def folioApexExpandMod : Module String :=
  ⟨[("folioApexClassifyApexEdge", fun _ => folioApexClassifyApexEdge),
    ("folioApexFillArr", fun _ => folioApexFillArr),
    ("folioApexCopySuffix", fun _ => folioApexCopySuffix),
    ("folioApexExpandOneBranch", fun idx => folioApexExpandOneBranch (idx "folioApexCopySuffix")),
    ("folioApexExpandAllBranches", fun idx => folioApexExpandAllBranches (idx "folioApexExpandOneBranch")),
    ("folioApexScanApexJoins", fun idx => folioApexScanApexJoins (idx "folioApexClassifyApexEdge")),
    ("folioApexExpandBranchesPhase", fun idx =>
      folioApexExpandBranchesPhase (idx "folioApexFillArr") (idx "folioApexExpandAllBranches")),
    ("folioApexExpandJoinsPhase", fun idx =>
      folioApexExpandJoinsPhase (idx "folioApexFillArr") (idx "folioApexScanApexJoins")),
    ("folioApexExpandApexModel", fun idx =>
      folioApexExpandApexModel (idx "folioApexExpandBranchesPhase") (idx "folioApexExpandJoinsPhase"))]⟩

public theorem folioApexExpandMod_noRand : folioApexExpandMod.NoRand := by
  unfold folioApexExpandMod; wram_no_rand

public theorem folioApexExpandMod_names_nodup : folioApexExpandMod.names.Nodup := by
  fast_names_nodup

/-- Every program linking `folioApexExpandMod` meets `folioApexExpandApexModelSpec` at
`"folioApexExpandApexModel"`. -/
public theorem folioApexExpandMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (h : folioApexExpandMod.Placed prog idx) :
    Meets w prog (idx "folioApexExpandApexModel") (folioApexExpandApexModelSpec w) := by
  have hClass := folioApexClassifyApexEdge_meets (w := w) (h "folioApexClassifyApexEdge" (fun _ => folioApexClassifyApexEdge) (by first | mem_step | simp [folioApexExpandMod]))
  have hFill := folioApexFillArr_meets (w := w) (h "folioApexFillArr" (fun _ => folioApexFillArr) (by first | mem_step | simp [folioApexExpandMod]))
  have hCopy := folioApexCopySuffix_meets (w := w) (h "folioApexCopySuffix" (fun _ => folioApexCopySuffix) (by first | mem_step | simp [folioApexExpandMod]))
  have hExpOne := folioApexExpandOneBranch_meets (w := w) (h "folioApexExpandOneBranch" (fun i =>
    folioApexExpandOneBranch (i "folioApexCopySuffix")) (by first | mem_step | simp [folioApexExpandMod])) hCopy
  have hExpAll := folioApexExpandAllBranches_meets (w := w) (h "folioApexExpandAllBranches" (fun i =>
    folioApexExpandAllBranches (i "folioApexExpandOneBranch")) (by first | mem_step | simp [folioApexExpandMod])) hExpOne
  have hScan := folioApexScanApexJoins_meets (w := w) (h "folioApexScanApexJoins" (fun i =>
    folioApexScanApexJoins (i "folioApexClassifyApexEdge")) (by first | mem_step | simp [folioApexExpandMod])) hClass
  have hP1 := folioApexExpandBranchesPhase_meets (w := w) (h "folioApexExpandBranchesPhase" (fun i =>
    folioApexExpandBranchesPhase (i "folioApexFillArr") (i "folioApexExpandAllBranches")) (by first | mem_step | simp [folioApexExpandMod])) hFill hExpAll
  have hP2 := folioApexExpandJoinsPhase_meets (w := w) (h "folioApexExpandJoinsPhase" (fun i =>
    folioApexExpandJoinsPhase (i "folioApexFillArr") (i "folioApexScanApexJoins")) (by first | mem_step | simp [folioApexExpandMod])) hFill hScan
  exact folioApexExpandApexModel_meets (w := w) (h "folioApexExpandApexModel" (fun i =>
    folioApexExpandApexModel (i "folioApexExpandBranchesPhase") (i "folioApexExpandJoinsPhase"))
    (by first | mem_step | simp [folioApexExpandMod])) hP1 hP2

end FolioApexExpand

end

end MinorDecomp
