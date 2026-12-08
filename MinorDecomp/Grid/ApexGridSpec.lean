module

public import MinorDecomp.Grid.ApexGrid
public import MinorDecomp.Folio.GenericFolioSpec
public import WordRAM.Module
public import Mathlib.Computability.Partrec
import MinorDecomp.Wram.FastArithHook

/-!
# Explicit routing, low-degree certificate, and Word-RAM specification for `[KPS, Lemma 5.7]`

This file provides the pure combinatorial foundations and Word-RAM specification for the
deterministic `O_{h, p}(G.size + 1)` algorithm of `[KPS, Lemma 5.7]` (`arXiv:2404.03958v1`,
pp. 39–41; used in the rows-or-clique step of Lemma 14.1 of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)):

1. **Grid & apex edge indexing (`gridHorizIdx`, `gridVertIdx`, `apexEdgeIdx`)**: exact `getElem`
   formulas for `(grid q q).edges` and `(apexGrid q).edges`.
2. **Explicit concentric U-turn routing (`explicitGridBranch`, `explicitGridEdges`)**: replaces
   the non-constructive `nested_grid_spans` call in `lemma_9_3` with an explicit 3-segment
   concentric U-turn for each adjacent group pair `(g, g + 1)`, supporting both direct (`tr = 0`)
   and transposed (`tr = 1`) orientations, and proving `explicitGridModel_isModel`.
3. **Explicit top-apex lifting (`explicitTopApexModel`)**: expands each `grid q q` branch through
   `M.branch`, appends its downward star path in `M.branchSet (q * q) \ {u}`, and reads each
   joining edge directly from `M.edge`, proving `IsTopApexGrid G p u M'` and the output size bound
   `apexGridOutCap`.
4. **Low-degree `K_h` certificate (`completeGraph_minor_of_lowDeg_apexTree`)**: proves that if the
   BFS spanning tree `T₀` of `M.branchSet (q * q)` has every node of degree `< max 2 (p^4)` in the
   pruned tree `T`, then `(completeGraph h).HasMinor G`.
5. **Word-RAM specification and module contract (`ApexGridInput`, `IsApexGridOutput`,
   `apexGridSpec`, `apexGridOrderSpec`, `ApexGridContract`)**.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Shared computable parameters for `[KPS, Lemma 5.7]` -/

/-- Branching threshold `d = max 2 (p^4)` for the apex tree dichotomy. -/
def agDeg (p : ℕ) : ℕ := max 2 (p ^ 4)

/-- Side length of the spaced subset `Y` inside `grid q q`. -/
def agSide (h p : ℕ) : ℕ := Nat.sqrt (agDeg p * ktw18MatchingBound (max 2 h)) + 1

/-- Margin `max p (ktw18Margin (max 2 h))` around the boundary of `grid q q`. -/
def agMargin (h p : ℕ) : ℕ := max p (ktw18Margin (max 2 h))

/-- Spacing `ktw18Spacing (max 2 h)` between points of `Y`. -/
def agSpacing (h : ℕ) : ℕ := ktw18Spacing (max 2 h)

/-- Number of spaced attachment points `|Y| = side^2`. -/
def agNumY (h p : ℕ) : ℕ := agSide h p * agSide h p

lemma apexGridOrder_eq (h p : ℕ) :
    apexGridOrder h p = 2 * agMargin h p + agSide h p * agSpacing h + 1 := rfl

lemma agDeg_ge_two (p : ℕ) : 2 ≤ agDeg p := le_max_left _ _

lemma agDeg_ge_p4 (p : ℕ) : p ^ 4 ≤ agDeg p := le_max_right _ _

lemma agSide_pos (h p : ℕ) : 0 < agSide h p := Nat.succ_pos _

lemma agNumY_pos (h p : ℕ) : 0 < agNumY h p := Nat.mul_pos (agSide_pos h p) (agSide_pos h p)

lemma agSide_sq_ge (h p : ℕ) : agDeg p * ktw18MatchingBound (max 2 h) ≤ agNumY h p := by
  have hlt := Nat.lt_succ_sqrt (agDeg p * ktw18MatchingBound (max 2 h))
  rw [Nat.succ_eq_add_one] at hlt
  unfold agNumY agSide; wr_omega

/-- Coordinates `(r, c)` of the `idx`-th spaced point in `Y` (`idx < agNumY h p`). -/
def agCoordY (h p idx : ℕ) : ℕ × ℕ :=
  (agMargin h p + (idx / agSide h p) * agSpacing h,
   agMargin h p + (idx % agSide h p) * agSpacing h)

lemma agCoordY_box {h p idx : ℕ} (hidx : idx < agNumY h p) :
    let mgn := agMargin h p
    let q := apexGridOrder h p
    mgn ≤ (agCoordY h p idx).1 ∧ (agCoordY h p idx).1 + mgn < q ∧
    mgn ≤ (agCoordY h p idx).2 ∧ (agCoordY h p idx).2 + mgn < q := by
  have hs := agSide_pos h p
  have hdiv : idx / agSide h p < agSide h p := Nat.div_lt_of_lt_mul hidx
  have hmod : idx % agSide h p < agSide h p := Nat.mod_lt idx hs
  have h1 : (idx / agSide h p) * agSpacing h + agSpacing h ≤ agSide h p * agSpacing h := by
    have := Nat.mul_le_mul_right (agSpacing h) hdiv; wr_linarith
  have h2 : (idx % agSide h p) * agSpacing h + agSpacing h ≤ agSide h p * agSpacing h := by
    have := Nat.mul_le_mul_right (agSpacing h) hmod; wr_linarith
  dsimp only [agCoordY]
  rw [apexGridOrder_eq]
  have hsp : 0 < agSpacing h := by unfold agSpacing ktw18Spacing; wr_omega
  wr_omega

lemma agCoordY_sep {h p idx₁ idx₂ : ℕ} (_h₁ : idx₁ < agNumY h p) (_h₂ : idx₂ < agNumY h p)
    (hne : idx₁ ≠ idx₂) :
    agSpacing h ≤ max (natDist (agCoordY h p idx₁).1 (agCoordY h p idx₂).1)
                      (natDist (agCoordY h p idx₁).2 (agCoordY h p idx₂).2) := by
  wr_set side := agSide h p
  wr_set spc := agSpacing h
  have hpair_ne : idx₁ / side ≠ idx₂ / side ∨ idx₁ % side ≠ idx₂ % side := by
    by_contra hc; push Not at hc
    exact hne (by rw [← Nat.div_add_mod idx₁ side, ← Nat.div_add_mod idx₂ side, hc.1, hc.2])
  dsimp only [agCoordY, natDist]
  rcases hpair_ne with h1 | h2
  · refine le_trans ?_ (le_max_left _ _)
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hm := Nat.mul_le_mul_right spc hlt; rw [Nat.succ_mul] at hm; dsimp only [side, spc] at hm; wr_omega
    · have hm := Nat.mul_le_mul_right spc hgt; rw [Nat.succ_mul] at hm; dsimp only [side, spc] at hm; wr_omega
  · refine le_trans ?_ (le_max_right _ _)
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hm := Nat.mul_le_mul_right spc hlt; rw [Nat.succ_mul] at hm; dsimp only [side, spc] at hm; wr_omega
    · have hm := Nat.mul_le_mul_right spc hgt; rw [Nat.succ_mul] at hm; dsimp only [side, spc] at hm; wr_omega

lemma agCoordY_inj {h p idx₁ idx₂ : ℕ} (h₁ : idx₁ < agNumY h p) (h₂ : idx₂ < agNumY h p)
    (hEq : agCoordY h p idx₁ = agCoordY h p idx₂) : idx₁ = idx₂ := by
  by_contra hne
  have hsep := agCoordY_sep h₁ h₂ hne
  rw [hEq] at hsep
  simp only [natDist, Nat.sub_self, max_self] at hsep
  unfold agSpacing ktw18Spacing at hsep; wr_omega

/-- Grid vertex index of `agCoordY h p idx` in `grid (apexGridOrder h p) (apexGridOrder h p)`. -/
def agCellY (h p idx : ℕ) : ℕ :=
  gridVertex (apexGridOrder h p) (agCoordY h p idx).1 (agCoordY h p idx).2

lemma agCellY_lt {h p idx : ℕ} (hidx : idx < agNumY h p) :
    agCellY h p idx < apexGridOrder h p * apexGridOrder h p := by
  have hbox := agCoordY_box hidx
  exact gridVertex_lt (by wr_omega) (by wr_omega)

lemma agCellY_inj {h p idx₁ idx₂ : ℕ} (h₁ : idx₁ < agNumY h p) (h₂ : idx₂ < agNumY h p)
    (hEq : agCellY h p idx₁ = agCellY h p idx₂) : idx₁ = idx₂ := by
  have hb1 := agCoordY_box h₁; have hb2 := agCoordY_box h₂
  have ⟨hr, hc⟩ := gridVertex_inj (by wr_omega) (by wr_omega) hEq
  exact agCoordY_inj h₁ h₂ (Prod.ext hr hc)

/-! ## Section 2: Exact edge indexing in `grid q q` and `apexGrid q` -/

/-- Edge index of horizontal edge `((r, c), (r, c + 1))` in `grid q q`. -/
def gridHorizIdx (q r c : ℕ) : ℕ := r * (q - 1) + c

/-- Edge index of vertical edge `((r, c), (r + 1, c))` in `grid q q`. -/
def gridVertIdx (q r c : ℕ) : ℕ := q * (q - 1) + r * q + c

/-- Edge index of apex edge `(y, q * q)` in `apexGrid q`. -/
def apexEdgeIdx (q y : ℕ) : ℕ := (grid q q).m + y

private lemma flatMap_range_length {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = k) :
    ((List.range n).flatMap f).length = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n)]
    ring

private lemma flatMap_range_getElem {α : Type*} (n : ℕ) {k i j : ℕ} (f : ℕ → List α)
    (hf : ∀ t < n, (f t).length = k) (hi : i < n) (hj : j < k) :
    ((List.range n).flatMap f)[i * k + j]'(by
      rw [flatMap_range_length n k f hf]
      have hmul := Nat.mul_le_mul_right k hi
      rw [Nat.succ_mul] at hmul; wr_omega) = (f i)[j]'(by rw [hf i hi]; exact hj) := by
  induction n with
  | zero => wr_omega
  | succ n ih =>
    have hpre : ((List.range n).flatMap f).length = n * k :=
      flatMap_range_length n k f (fun t ht => hf t (Nat.lt_succ_of_lt ht))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hidx : i * k + j < ((List.range n).flatMap f).length := by
        rw [hpre]; have hmul := Nat.mul_le_mul_right k hlt; rw [Nat.succ_mul] at hmul; wr_omega
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [List.getElem_append_left hidx]
      exact ih (fun t ht => hf t (Nat.lt_succ_of_lt ht)) hlt
    · simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [List.getElem_append_right (by rw [hpre]; wr_omega)]
      have hsub : i * k + j - ((List.range i).flatMap f).length = j := by rw [hpre]; wr_omega
      simp only [hsub]

lemma grid_m_eq (q : ℕ) : (grid q q).m = 2 * (q * (q - 1)) := by
  change (grid q q).edges.length = 2 * (q * (q - 1))
  unfold grid
  rw [List.length_append,
    flatMap_range_length q (q - 1) _ (fun _ _ => by simp),
    flatMap_range_length (q - 1) q _ (fun _ _ => by simp)]
  ring

lemma grid_edges_horiz {q r c : ℕ} (hr : r < q) (hc : c + 1 < q) :
    ∃ hlt : gridHorizIdx q r c < (grid q q).m,
      (grid q q).edge ⟨gridHorizIdx q r c, hlt⟩ = (gridVertex q r c, gridVertex q r (c + 1)) := by
  have h1 : gridHorizIdx q r c < q * (q - 1) := by
    unfold gridHorizIdx
    have hmul := Nat.mul_le_mul_right (q - 1) hr
    rw [Nat.succ_mul] at hmul; wr_omega
  have hlt : gridHorizIdx q r c < (grid q q).m := by rw [grid_m_eq]; wr_omega
  refine ⟨hlt, ?_⟩
  let L1 := (List.range q).flatMap fun i => (List.range (q - 1)).map fun j =>
    (gridVertex q i j, gridVertex q i (j + 1))
  let L2 := (List.range (q - 1)).flatMap fun i => (List.range q).map fun j =>
    (gridVertex q i j, gridVertex q (i + 1) j)
  have hlt' : gridHorizIdx q r c < (L1 ++ L2).length := hlt
  change (L1 ++ L2)[gridHorizIdx q r c]'hlt' = _
  have hlen1 : L1.length = q * (q - 1) := flatMap_range_length q (q - 1) _ (fun _ _ => by simp)
  rw [List.getElem_append_left (by wr_omega)]
  have hg := flatMap_range_getElem q (k := q - 1)
    (fun i => (List.range (q - 1)).map fun j => (gridVertex q i j, gridVertex q i (j + 1)))
    (fun _ _ => by simp) hr (by wr_omega : c < q - 1)
  simpa [L1, gridHorizIdx] using hg

lemma grid_edges_vert {q r c : ℕ} (hr : r + 1 < q) (hc : c < q) :
    ∃ hlt : gridVertIdx q r c < (grid q q).m,
      (grid q q).edge ⟨gridVertIdx q r c, hlt⟩ = (gridVertex q r c, gridVertex q (r + 1) c) := by
  have h1 : r * q + c < (q - 1) * q := by
    have hmul := Nat.mul_le_mul_right q (show r + 1 ≤ q - 1 by wr_omega)
    rw [Nat.succ_mul] at hmul; wr_omega
  have hlt : gridVertIdx q r c < (grid q q).m := by
    rw [grid_m_eq]; unfold gridVertIdx; wr_nlinarith
  refine ⟨hlt, ?_⟩
  let L1 := (List.range q).flatMap fun i => (List.range (q - 1)).map fun j =>
    (gridVertex q i j, gridVertex q i (j + 1))
  let L2 := (List.range (q - 1)).flatMap fun i => (List.range q).map fun j =>
    (gridVertex q i j, gridVertex q (i + 1) j)
  have hlt' : gridVertIdx q r c < (L1 ++ L2).length := hlt
  change (L1 ++ L2)[gridVertIdx q r c]'hlt' = _
  have hlen1 : L1.length = q * (q - 1) := flatMap_range_length q (q - 1) _ (fun _ _ => by simp)
  rw [List.getElem_append_right (by unfold gridVertIdx; wr_omega)]
  have hsub : gridVertIdx q r c - L1.length = r * q + c := by rw [hlen1]; unfold gridVertIdx; wr_omega
  have hg := flatMap_range_getElem (q - 1) (k := q)
    (fun i => (List.range q).map fun j => (gridVertex q i j, gridVertex q (i + 1) j))
    (fun _ _ => by simp) (by wr_omega : r < q - 1) hc
  simp only [L2, hsub]
  simpa using hg

lemma apexGrid_m_eq (q : ℕ) : (apexGrid q).m = (grid q q).m + q * q := by
  change (apexGrid q).edges.length = (grid q q).edges.length + q * q
  simp [apexGrid]

lemma apexGrid_edges_grid {q j : ℕ} (hj : j < (grid q q).m) :
    ∃ hlt : j < (apexGrid q).m, (apexGrid q).edge ⟨j, hlt⟩ = (grid q q).edge ⟨j, hj⟩ := by
  have hlt : j < (apexGrid q).m := by rw [apexGrid_m_eq]; wr_omega
  refine ⟨hlt, ?_⟩
  have hlt' : j < ((grid q q).edges ++ (List.range (q * q)).map fun y => (y, q * q)).length := hlt
  change ((grid q q).edges ++ (List.range (q * q)).map fun y => (y, q * q))[j]'hlt' = (grid q q).edges[j]'hj
  exact List.getElem_append_left hj

lemma apexGrid_edges_apex {q y : ℕ} (hy : y < q * q) :
    ∃ hlt : apexEdgeIdx q y < (apexGrid q).m,
      (apexGrid q).edge ⟨apexEdgeIdx q y, hlt⟩ = (y, q * q) := by
  have hlt : apexEdgeIdx q y < (apexGrid q).m := by rw [apexGrid_m_eq]; unfold apexEdgeIdx; wr_omega
  refine ⟨hlt, ?_⟩
  have hlt' : apexEdgeIdx q y < ((grid q q).edges ++ (List.range (q * q)).map fun v => (v, q * q)).length := hlt
  change ((grid q q).edges ++ (List.range (q * q)).map fun v => (v, q * q))[apexEdgeIdx q y]'hlt' = (y, q * q)
  rw [List.getElem_append_right (by unfold apexEdgeIdx Graph.m; exact Nat.le_add_right _ _)]
  have hsub : apexEdgeIdx q y - (grid q q).edges.length = y := by unfold apexEdgeIdx Graph.m; wr_omega
  simp [hsub]

/-! ## Section 3: Explicit concentric U-turn routing on `grid q q` -/

/-- Alternating slot position within group `i` (`0 ≤ j < p`). -/
def agPos (p i j : ℕ) : ℕ :=
  if i % 2 = 0 then j else p - 1 - j

/-- Alternating linear slot `0 .. p^2 - 1` of grid vertex `(i, j)`. -/
def agSlot (p i j : ℕ) : ℕ :=
  i * p + agPos p i j

lemma agPos_lt {p i j : ℕ} (hj : j < p) : agPos p i j < p := by
  unfold agPos; split_ifs <;> wr_omega

lemma agSlot_lt {p i j : ℕ} (hi : i < p) (hj : j < p) : agSlot p i j < p * p :=
  gridVertex_lt hi (agPos_lt hj)

lemma agSlot_inj {p i₁ j₁ i₂ j₂ : ℕ} (_hi₁ : i₁ < p) (hj₁ : j₁ < p) (_hi₂ : i₂ < p) (hj₂ : j₂ < p)
    (hEq : agSlot p i₁ j₁ = agSlot p i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have ⟨hi, hp⟩ := gridVertex_inj (agPos_lt hj₁) (agPos_lt hj₂) hEq
  subst hi
  unfold agPos at hp
  split_ifs at hp <;> exact ⟨rfl, by wr_omega⟩

/-- Orientation-aware coordinate mapping `(r, c) ↦ gridVertex q r c` (when `tr = 0`)
or `gridVertex q c r` (when `tr ≠ 0`). -/
def agOrientCell (q tr r c : ℕ) : ℕ :=
  if tr = 0 then gridVertex q r c else gridVertex q c r

/-- Explicit list of `(r, c)` coordinates in the branch of vertex `(i, j)` of `grid p p`,
given sorted marked rows `R` (`R.length = p * p`), column interval `[c₁, c₂]`:
1. core horizontal segment `{(a, c) | c₁ ≤ c ≤ c₂}`,
2. vertical downward stem along `c₁` to `R[sl + 1] - 1` (if `kPos + 1 < p`),
3. concentric U-turn connector of depth `δ = p - kPos` to group `i + 1` (if `i + 1 < p`). -/
def explicitBranchCoords (p c₁ c₂ : ℕ) (R : List ℕ) (i j : ℕ) : List (ℕ × ℕ) :=
  let kPos := agPos p i j
  let sl := i * p + kPos
  let a := R.getD sl 0
  let core := (List.range (c₂ + 1 - c₁)).map fun t => (a, c₁ + t)
  let stem :=
    if kPos + 1 < p then
      let aNext := R.getD (sl + 1) 0
      (List.range (aNext - 1 - a)).map fun t => (a + 1 + t, c₁)
    else []
  let uturn :=
    if i + 1 < p then
      let b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
      let δ := p - kPos
      if i % 2 = 0 then
        ((List.range δ).map fun t => (a, c₂ + 1 + t)) ++
        ((List.range (b - a)).map fun t => (a + 1 + t, c₂ + δ)) ++
        ((List.range (δ - 1)).map fun t => (b, c₂ + δ - 1 - t))
      else
        ((List.range δ).map fun t => (a, c₁ - 1 - t)) ++
        ((List.range (b - a)).map fun t => (a + 1 + t, c₁ - δ)) ++
        ((List.range (δ - 1)).map fun t => (b, c₁ - δ + 1 + t))
    else []
  core ++ stem ++ uturn

/-- Explicit list of `grid q q` vertex indices for branch `(i, j)` under orientation `tr`. -/
def explicitBranchCells (q p c₁ c₂ tr : ℕ) (R : List ℕ) (i j : ℕ) : List ℕ :=
  (explicitBranchCoords p c₁ c₂ R i j).map fun rc => agOrientCell q tr rc.1 rc.2

/-- Explicit joining edge index in `grid q q` for horizontal edge `((i, j), (i, j + 1))` of `grid p p`. -/
def explicitHorizJoinIdx (q p c₁ tr : ℕ) (R : List ℕ) (i j : ℕ) : ℕ :=
  let row' := if i % 2 = 0 then R.getD (i * p + j + 1) 0 else R.getD (i * p + (p - 1 - j)) 0
  if tr = 0 then gridVertIdx q (row' - 1) c₁ else gridHorizIdx q c₁ (row' - 1)

/-- Explicit joining edge index in `grid q q` for vertical edge `((i, j), (i + 1, j))` of `grid p p`. -/
def explicitVertJoinIdx (q p c₁ c₂ tr : ℕ) (R : List ℕ) (i j : ℕ) : ℕ :=
  let kPos := agPos p i j
  let b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
  if i % 2 = 0 then
    if tr = 0 then gridHorizIdx q b c₂ else gridVertIdx q c₂ b
  else
    if tr = 0 then gridHorizIdx q b (c₁ - 1) else gridVertIdx q (c₁ - 1) b

/-- Explicit `grid p p` minor model in `grid q q` (branches and edge indices). -/
def explicitGridModel (q p c₁ c₂ tr : ℕ) (R : List ℕ) : MinorModel where
  branch := (List.range p).flatMap fun i => (List.range p).map fun j =>
    explicitBranchCells q p c₁ c₂ tr R i j
  edge :=
    ((List.range p).flatMap fun i => (List.range (p - 1)).map fun j =>
      explicitHorizJoinIdx q p c₁ tr R i j) ++
    ((List.range (p - 1)).flatMap fun i => (List.range p).map fun j =>
      explicitVertJoinIdx q p c₁ c₂ tr R i j)

/-- Helper: `c₁ ≤ c₂` and `p ≤ c₁` and `c₂ + p < q` and `R` is strictly increasing of length `p * p`
in `[0, q - 1]`. -/
def ValidMarkedRows (q p c₁ c₂ : ℕ) (R : List ℕ) : Prop :=
  1 ≤ p ∧ p ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ + p < q ∧
  R.length = p * p ∧ R.Pairwise (· < ·) ∧ ∀ r ∈ R, r < q

lemma validMarkedRows_lt {q p c₁ c₂ : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c₁ c₂ R)
    {s₁ s₂ : ℕ} (h12 : s₁ < s₂) (hs₂ : s₂ < p * p) :
    R.getD s₁ 0 < R.getD s₂ 0 := by
  have hs₁ : s₁ < R.length := by rw [hR.2.2.2.2.1]; wr_omega
  have hs₂' : s₂ < R.length := by rw [hR.2.2.2.2.1]; wr_omega
  rw [List.getD_eq_getElem _ _ hs₁, List.getD_eq_getElem _ _ hs₂']
  exact List.pairwise_iff_getElem.mp hR.2.2.2.2.2.1 s₁ s₂ hs₁ hs₂' h12

lemma validMarkedRows_getD_lt {q p c₁ c₂ : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c₁ c₂ R)
    {s : ℕ} (hs : s < p * p) : R.getD s 0 < q := by
  have hs' : s < R.length := by rw [hR.2.2.2.2.1]; exact hs
  rw [List.getD_eq_getElem _ _ hs']
  exact hR.2.2.2.2.2.2 _ (List.getElem_mem hs')

/-- Every coordinate in `explicitBranchCoords` lies inside `[0, q) × [0, q)`. -/
lemma explicitBranchCoords_bounds {q p c₁ c₂ : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c₁ c₂ R)
    {i j : ℕ} (hi : i < p) (hj : j < p) {rc : ℕ × ℕ}
    (hmem : rc ∈ explicitBranchCoords p c₁ c₂ R i j) :
    rc.1 < q ∧ rc.2 < q := by
  have ⟨hp1, hpc₁, hc₁₂, hc₂p, _, _, _⟩ := hR
  have hkPos : agPos p i j < p := agPos_lt hj
  have hsl : i * p + agPos p i j < p * p := agSlot_lt hi hj
  have ha : R.getD (i * p + agPos p i j) 0 < q := validMarkedRows_getD_lt hR hsl
  simp only [explicitBranchCoords, List.mem_append, List.mem_map, List.mem_range] at hmem
  rcases hmem with (⟨t, ht, rfl⟩ | hstem) | hut
  · exact ⟨ha, by wr_omega⟩
  · split_ifs at hstem with hkp
    · simp only [List.mem_map, List.mem_range] at hstem
      rcases hstem with ⟨t, ht, rfl⟩
      have hsl' : i * p + agPos p i j + 1 < p * p := by
        have := gridVertex_lt hi hkp; unfold gridVertex at this; wr_omega
      have haN := validMarkedRows_getD_lt hR hsl'
      exact ⟨by wr_omega, by wr_omega⟩
    · simp at hstem
  · split_ifs at hut with hi1 hev
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hut
      have hslB : (i + 1) * p + (p - 1 - agPos p i j) < p * p := gridVertex_lt hi1 (by wr_omega)
      have hb := validMarkedRows_getD_lt hR hslB
      rcases hut with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · exact ⟨ha, by wr_omega⟩
      · exact ⟨by wr_omega, by wr_omega⟩
      · exact ⟨hb, by wr_omega⟩
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hut
      have hslB : (i + 1) * p + (p - 1 - agPos p i j) < p * p := gridVertex_lt hi1 (by wr_omega)
      have hb := validMarkedRows_getD_lt hR hslB
      rcases hut with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · exact ⟨ha, by wr_omega⟩
      · exact ⟨by wr_omega, by wr_omega⟩
      · exact ⟨hb, by wr_omega⟩
    · simp at hut

/-- Classification of coordinates in `explicitBranchCoords`:
either in `[c₁, c₂]` (row in `[R[sl], R[sl+1])` if `kPos + 1 < p` else `= R[sl]`),
or in the U-turn region (when `i + 1 < p`, row in `[R[sl], R[(i+1)*p + (p-1-kPos)]]`,
column on the `i % 2` spare side at distance `≤ p - kPos`, with interior rows strictly at distance `p - kPos`). -/
private lemma explicitBranchCoords_nodup {q p c₁ c₂ : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c₁ c₂ R)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    (explicitBranchCoords p c₁ c₂ R i j).Nodup := by
  have ⟨hp1, hpc₁, hc₁₂, hc₂p, _, _, _⟩ := hR
  have hkPos : agPos p i j < p := agPos_lt hj
  have hsl : i * p + agPos p i j < p * p := agSlot_lt hi hj
  unfold explicitBranchCoords
  dsimp only
  wr_set kPos := agPos p i j
  wr_set sl := i * p + kPos
  wr_set a := R.getD sl 0
  wr_set core := (List.range (c₂ + 1 - c₁)).map fun t => (a, c₁ + t)
  wr_set stem := if kPos + 1 < p then (List.range (R.getD (sl + 1) 0 - 1 - a)).map fun t => (a + 1 + t, c₁) else []
  wr_set uturn :=
    if i + 1 < p then
      let b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
      let δ := p - kPos
      if i % 2 = 0 then
        ((List.range δ).map fun t => (a, c₂ + 1 + t)) ++
        ((List.range (b - a)).map fun t => (a + 1 + t, c₂ + δ)) ++
        ((List.range (δ - 1)).map fun t => (b, c₂ + δ - 1 - t))
      else
        ((List.range δ).map fun t => (a, c₁ - 1 - t)) ++
        ((List.range (b - a)).map fun t => (a + 1 + t, c₁ - δ)) ++
        ((List.range (δ - 1)).map fun t => (b, c₁ - δ + 1 + t))
    else []
  have hcore_nd : core.Nodup :=
    List.nodup_range.map fun t₁ t₂ h => by have := congrArg Prod.snd h; wr_omega
  have hstem_nd : stem.Nodup := by
    dsimp only [stem]; split_ifs
    · exact List.nodup_range.map fun t₁ t₂ h => by have := congrArg Prod.fst h; wr_omega
    · simp
  have hcs_disj : ∀ x ∈ core, x ∉ stem := by
    intro x hx hs
    simp only [core, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨t, _, rfl⟩
    dsimp only [stem] at hs; split_ifs at hs
    · simp only [List.mem_map, List.mem_range] at hs
      rcases hs with ⟨t', _, heq⟩; have := congrArg Prod.fst heq; wr_omega
    · simp at hs
  have hut_nd : uturn.Nodup := by
    dsimp only [uturn]
    split_ifs with hi1 hev
    · have hab : a < R.getD ((i + 1) * p + (p - 1 - kPos)) 0 :=
        validMarkedRows_lt hR (by
          have : sl < (i + 1) * p := by dsimp only [sl]; rw [Nat.succ_mul]; wr_omega
          wr_omega) (gridVertex_lt hi1 (by wr_omega))
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_range.map fun t₁ t₂ h => by have := congrArg Prod.snd h; wr_omega,
        List.nodup_range.map fun t₁ t₂ h => by have := congrArg Prod.fst h; wr_omega,
        fun x hx y hy hxy => by
          subst hxy; simp only [List.mem_map, List.mem_range] at hx hy
          rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; have := congrArg Prod.fst h; wr_omega⟩,
        List.nodup_range.map_on fun t₁ ht₁ t₂ ht₂ h => by
          rw [List.mem_range] at ht₁ ht₂; have := congrArg Prod.snd h; wr_omega,
        fun x hx y hy hxy => by
          subst hxy; simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
          rcases hy with ⟨t₂, ht₂, rfl⟩
          rcases hx with ⟨t₁, ht₁, h⟩ | ⟨t₁, ht₁, h⟩
          · have := congrArg Prod.fst h; wr_omega
          · have := congrArg Prod.snd h; wr_omega⟩
    · have hab : a < R.getD ((i + 1) * p + (p - 1 - kPos)) 0 :=
        validMarkedRows_lt hR (by
          have : sl < (i + 1) * p := by dsimp only [sl]; rw [Nat.succ_mul]; wr_omega
          wr_omega) (gridVertex_lt hi1 (by wr_omega))
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_range.map_on fun t₁ ht₁ t₂ ht₂ h => by
          rw [List.mem_range] at ht₁ ht₂; have := congrArg Prod.snd h; wr_omega,
        List.nodup_range.map fun t₁ t₂ h => by have := congrArg Prod.fst h; wr_omega,
        fun x hx y hy hxy => by
          subst hxy; simp only [List.mem_map, List.mem_range] at hx hy
          rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; have := congrArg Prod.fst h; wr_omega⟩,
        List.nodup_range.map fun t₁ t₂ h => by have := congrArg Prod.snd h; wr_omega,
        fun x hx y hy hxy => by
          subst hxy; simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
          rcases hy with ⟨t₂, ht₂, rfl⟩
          rcases hx with ⟨t₁, ht₁, h⟩ | ⟨t₁, ht₁, h⟩
          · have := congrArg Prod.fst h; wr_omega
          · have := congrArg Prod.snd h; wr_omega⟩
    · simp
  have hcs_in_mid : ∀ x ∈ core ++ stem, c₁ ≤ x.2 ∧ x.2 ≤ c₂ := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hc | hs
    · simp only [core, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨t, ht, rfl⟩; wr_omega
    · dsimp only [stem] at hs; split_ifs at hs
      · simp only [List.mem_map, List.mem_range] at hs
        rcases hs with ⟨t, _, rfl⟩; wr_omega
      · simp at hs
  have hut_out_mid : ∀ x ∈ uturn, x.2 < c₁ ∨ c₂ < x.2 := by
    intro x hx
    dsimp only [uturn] at hx
    split_ifs at hx with hi1 hev
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx
      rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;> right <;> wr_omega
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx
      rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;> left <;> wr_omega
    · simp at hx
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hcore_nd, hstem_nd, fun x hx y hy hxy => hcs_disj x hx (hxy ▸ hy)⟩, hut_nd,
    fun x hx y hy hxy => by
      subst hxy
      have h1 := hcs_in_mid x hx
      have h2 := hut_out_mid x hy
      wr_omega⟩

/-- Pairwise disjointness of `explicitBranchCoords` across distinct `(i₁, j₁) ≠ (i₂, j₂)`. -/
private lemma explicitBranchCoords_disjoint {q p c₁ c₂ : ℕ} {R : List ℕ}
    (hR : ValidMarkedRows q p c₁ c₂ R)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ < p) (hj₁ : j₁ < p) (hi₂ : i₂ < p) (hj₂ : j₂ < p)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) {rc : ℕ × ℕ}
    (h₁ : rc ∈ explicitBranchCoords p c₁ c₂ R i₁ j₁)
    (h₂ : rc ∈ explicitBranchCoords p c₁ c₂ R i₂ j₂) : False := by
  have ⟨hp1, hpc₁, hc₁₂, hc₂p, _, _, _⟩ := hR
  have hk1 := agPos_lt (i := i₁) hj₁
  have hk2 := agPos_lt (i := i₂) hj₂
  have hsl1 := agSlot_lt hi₁ hj₁
  have hsl2 := agSlot_lt hi₂ hj₂
  have hsl_ne : agSlot p i₁ j₁ ≠ agSlot p i₂ j₂ := fun h => by
    have ⟨ea, eb⟩ := agSlot_inj hi₁ hj₁ hi₂ hj₂ h
    exact hne (Prod.ext ea eb)
  -- Helper: split membership into core/stem (`c₁ ≤ rc.2 ≤ c₂`) vs uturn (`rc.2 < c₁ ∨ c₂ < rc.2`).
  have hcls : ∀ {i j : ℕ}, i < p → j < p → rc ∈ explicitBranchCoords p c₁ c₂ R i j →
      (c₁ ≤ rc.2 ∧ rc.2 ≤ c₂ ∧ R.getD (agSlot p i j) 0 ≤ rc.1 ∧
        (agPos p i j + 1 < p → rc.1 < R.getD (agSlot p i j + 1) 0) ∧
        (¬ agPos p i j + 1 < p → rc.1 = R.getD (agSlot p i j) 0)) ∨
      (i + 1 < p ∧
        ((i % 2 = 0 ∧ c₂ < rc.2 ∧ rc.2 ≤ c₂ + (p - agPos p i j) ∧
          (rc.1 = R.getD (agSlot p i j) 0 ∨ rc.1 = R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 ∨
            (R.getD (agSlot p i j) 0 < rc.1 ∧ rc.1 < R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 ∧
              rc.2 = c₂ + (p - agPos p i j)))) ∨
        (i % 2 ≠ 0 ∧ c₁ - (p - agPos p i j) ≤ rc.2 ∧ rc.2 < c₁ ∧
          (rc.1 = R.getD (agSlot p i j) 0 ∨ rc.1 = R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 ∨
            (R.getD (agSlot p i j) 0 < rc.1 ∧ rc.1 < R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 ∧
              rc.2 = c₁ - (p - agPos p i j)))))) := by
    intro i j hi hj hmem
    have hk := agPos_lt (i := i) hj
    simp only [explicitBranchCoords, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (⟨t, ht, hrc⟩ | hst) | hut
    · left; rw [← hrc]; refine ⟨by wr_omega, by wr_omega, le_rfl, ?_, fun _ => rfl⟩
      intro hkp
      have hsl' : agSlot p i j + 1 < p * p := by
        have := gridVertex_lt hi hkp; unfold agSlot gridVertex at *; wr_omega
      exact validMarkedRows_lt hR (Nat.lt_succ_self _) hsl'
    · left; split_ifs at hst with hkp
      · simp only [List.mem_map, List.mem_range] at hst
        rcases hst with ⟨t, ht, hrc⟩; rw [← hrc]
        refine ⟨le_rfl, hc₁₂, by unfold agSlot; wr_omega, fun _ => by unfold agSlot; wr_omega, fun h => (h hkp).elim⟩
      · simp at hst
    · right; split_ifs at hut with hi1 hev
      · refine ⟨hi1, Or.inl ?_⟩
        simp only [List.mem_append, List.mem_map, List.mem_range] at hut
        have hab : R.getD (agSlot p i j) 0 < R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 :=
          validMarkedRows_lt hR (by
            have : agSlot p i j < (i + 1) * p := by unfold agSlot; rw [Nat.succ_mul]; wr_omega
            wr_omega) (gridVertex_lt hi1 (by wr_omega))
        rcases hut with (⟨t, ht, hrc⟩ | ⟨t, ht, hrc⟩) | ⟨t, ht, hrc⟩
        · rw [← hrc]; exact ⟨hev, by wr_omega, by wr_omega, Or.inl rfl⟩
        · rw [← hrc]
          by_cases hlast : t + 1 = R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 - R.getD (agSlot p i j) 0
          · exact ⟨hev, by wr_omega, by wr_omega, Or.inr (Or.inl (by unfold agSlot at hlast hab; wr_omega))⟩
          · exact ⟨hev, by wr_omega, by wr_omega, Or.inr (Or.inr ⟨by unfold agSlot; wr_omega, by unfold agSlot at hlast hab; wr_omega, rfl⟩)⟩
        · rw [← hrc]; exact ⟨hev, by wr_omega, by wr_omega, Or.inr (Or.inl rfl)⟩
      · refine ⟨hi1, Or.inr ?_⟩
        simp only [List.mem_append, List.mem_map, List.mem_range] at hut
        have hab : R.getD (agSlot p i j) 0 < R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 :=
          validMarkedRows_lt hR (by
            have : agSlot p i j < (i + 1) * p := by unfold agSlot; rw [Nat.succ_mul]; wr_omega
            wr_omega) (gridVertex_lt hi1 (by wr_omega))
        rcases hut with (⟨t, ht, hrc⟩ | ⟨t, ht, hrc⟩) | ⟨t, ht, hrc⟩
        · rw [← hrc]; exact ⟨hev, by wr_omega, by wr_omega, Or.inl rfl⟩
        · rw [← hrc]
          by_cases hlast : t + 1 = R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 - R.getD (agSlot p i j) 0
          · exact ⟨hev, by wr_omega, by wr_omega, Or.inr (Or.inl (by unfold agSlot at hlast hab; wr_omega))⟩
          · exact ⟨hev, by wr_omega, by wr_omega, Or.inr (Or.inr ⟨by unfold agSlot; wr_omega, by unfold agSlot at hlast hab; wr_omega, rfl⟩)⟩
        · rw [← hrc]; exact ⟨hev, by wr_omega, by wr_omega, Or.inr (Or.inl rfl)⟩
      · simp at hut
  rcases hcls hi₁ hj₁ h₁ with ⟨_, _, hr1_lo, hr1_lt, hr1_eq⟩ | ⟨hi1', hut1⟩ <;>
    rcases hcls hi₂ hj₂ h₂ with ⟨_, _, hr2_lo, hr2_lt, hr2_eq⟩ | ⟨hi2', hut2⟩
  · -- Both in `[c₁, c₂]`: distinct slots ⇒ disjoint row intervals!
    rcases lt_or_gt_of_ne hsl_ne with hlt | hgt
    · by_cases hkp : agPos p i₁ j₁ + 1 < p
      · have h1 := hr1_lt hkp
        have hle : agSlot p i₁ j₁ + 1 ≤ agSlot p i₂ j₂ := hlt
        rcases eq_or_lt_of_le hle with heq | hlt'
        · rw [heq] at h1; wr_omega
        · have := validMarkedRows_lt hR hlt' hsl2; wr_omega
      · have h1 := hr1_eq hkp
        have := validMarkedRows_lt hR hlt hsl2; wr_omega
    · by_cases hkp : agPos p i₂ j₂ + 1 < p
      · have h2 := hr2_lt hkp
        have hle : agSlot p i₂ j₂ + 1 ≤ agSlot p i₁ j₁ := hgt
        rcases eq_or_lt_of_le hle with heq | hlt'
        · rw [heq] at h2; wr_omega
        · have := validMarkedRows_lt hR hlt' hsl1; wr_omega
      · have h2 := hr2_eq hkp
        have := validMarkedRows_lt hR hgt hsl1; wr_omega
  · rcases hut2 with ⟨_, hgt, _, _⟩ | ⟨_, _, hlt, _⟩ <;> wr_omega
  · rcases hut1 with ⟨_, hgt, _, _⟩ | ⟨_, _, hlt, _⟩ <;> wr_omega
  · -- Both in U-turns!
    have hrow_range : ∀ {i j : ℕ}, i < p → i + 1 < p → j < p →
        (rc.1 = R.getD (agSlot p i j) 0 ∨ rc.1 = R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 ∨
          (R.getD (agSlot p i j) 0 < rc.1 ∧ rc.1 < R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0)) →
        R.getD (agSlot p i j) 0 ≤ rc.1 ∧ rc.1 ≤ R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 := by
      intro i j hi hi1 hj hcases
      have hk := agPos_lt (i := i) hj
      have hab : R.getD (agSlot p i j) 0 < R.getD ((i + 1) * p + (p - 1 - agPos p i j)) 0 :=
        validMarkedRows_lt hR (by
          have : agSlot p i j < (i + 1) * p := by unfold agSlot; rw [Nat.succ_mul]; wr_omega
          wr_omega) (gridVertex_lt hi1 (by wr_omega))
      rcases hcases with h | h | ⟨h1, h2⟩ <;> wr_omega
    -- Same parity required; otherwise opposite sides of `[c₁, c₂]`!
    have hsame_par : i₁ % 2 = i₂ % 2 := by
      rcases hut1 with ⟨he1, hc1_gt, _, _⟩ | ⟨ho1, _, hc1_lt, _⟩ <;>
        rcases hut2 with ⟨he2, hc2_gt, _, _⟩ | ⟨ho2, _, hc2_lt, _⟩
      · wr_omega
      · wr_omega
      · wr_omega
      · wr_omega
    by_cases hi_eq : i₁ = i₂
    · subst hi_eq
      -- Same group `i₁`, distinct `k₁ ≠ k₂`: concentric nesting!
      have hk_ne : agPos p i₁ j₁ ≠ agPos p i₁ j₂ := fun h =>
        hsl_ne (by unfold agSlot; rw [h])
      have hnest : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → k₂ < p →
          R.getD (i₁ * p + k₁) 0 < R.getD (i₁ * p + k₂) 0 ∧
          R.getD (i₁ * p + k₂) 0 < R.getD ((i₁ + 1) * p + (p - 1 - k₂)) 0 ∧
          R.getD ((i₁ + 1) * p + (p - 1 - k₂)) 0 < R.getD ((i₁ + 1) * p + (p - 1 - k₁)) 0 := by
        intro k₁ k₂ h12 hk2
        refine ⟨validMarkedRows_lt hR (by wr_omega) (gridVertex_lt hi₁ hk2),
          validMarkedRows_lt hR (by rw [Nat.succ_mul]; wr_omega) (gridVertex_lt hi1' (by wr_omega)),
          validMarkedRows_lt hR (by wr_omega) (gridVertex_lt hi1' (by wr_omega))⟩
      rcases lt_or_gt_of_ne hk_ne with h12 | h21
      · obtain ⟨ha12, hab2, hb21⟩ := hnest h12 hk2
        rcases hut1 with ⟨he1, _, hc1_le, h1c⟩ | ⟨ho1, hc1_ge, _, h1c⟩ <;>
          rcases hut2 with ⟨he2, _, hc2_le, h2c⟩ | ⟨ho2, hc2_ge, _, h2c⟩
        · have hr2 := hrow_range hi₁ hi1' hj₂ (by rcases h2c with h | h | ⟨h1, h2, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h1, h2⟩))
          unfold agSlot at h1c hr2
          rcases h1c with h | h | ⟨_, _, hc1_eq⟩ <;> wr_omega
        · wr_omega
        · wr_omega
        · have hr2 := hrow_range hi₁ hi1' hj₂ (by rcases h2c with h | h | ⟨h1, h2, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h1, h2⟩))
          unfold agSlot at h1c hr2
          rcases h1c with h | h | ⟨_, _, hc1_eq⟩ <;> wr_omega
      · obtain ⟨ha21, hab1, hb12⟩ := hnest h21 hk1
        rcases hut1 with ⟨he1, _, hc1_le, h1c⟩ | ⟨ho1, hc1_ge, _, h1c⟩ <;>
          rcases hut2 with ⟨he2, _, hc2_le, h2c⟩ | ⟨ho2, hc2_ge, _, h2c⟩
        · have hr1 := hrow_range hi₁ hi1' hj₁ (by rcases h1c with h | h | ⟨h1, h2, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h1, h2⟩))
          unfold agSlot at h2c hr1
          rcases h2c with h | h | ⟨_, _, hc2_eq⟩ <;> wr_omega
        · wr_omega
        · wr_omega
        · have hr1 := hrow_range hi₁ hi1' hj₁ (by rcases h1c with h | h | ⟨h1, h2, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h1, h2⟩))
          unfold agSlot at h2c hr1
          rcases h2c with h | h | ⟨_, _, hc2_eq⟩ <;> wr_omega
    · -- Different groups of same parity ⇒ `i₁ + 2 ≤ i₂` or `i₂ + 2 ≤ i₁` ⇒ disjoint row ranges!
      have h1r : R.getD (agSlot p i₁ j₁) 0 ≤ rc.1 ∧ rc.1 ≤ R.getD ((i₁ + 1) * p + (p - 1 - agPos p i₁ j₁)) 0 := by
        rcases hut1 with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
        · exact hrow_range hi₁ hi1' hj₁ (by rcases hc with h | h | ⟨a, b, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨a, b⟩))
        · exact hrow_range hi₁ hi1' hj₁ (by rcases hc with h | h | ⟨a, b, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨a, b⟩))
      have h2r : R.getD (agSlot p i₂ j₂) 0 ≤ rc.1 ∧ rc.1 ≤ R.getD ((i₂ + 1) * p + (p - 1 - agPos p i₂ j₂)) 0 := by
        rcases hut2 with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
        · exact hrow_range hi₂ hi2' hj₂ (by rcases hc with h | h | ⟨a, b, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨a, b⟩))
        · exact hrow_range hi₂ hi2' hj₂ (by rcases hc with h | h | ⟨a, b, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨a, b⟩))
      rcases lt_or_gt_of_ne hi_eq with hlt | hgt
      · have hgap : i₁ + 2 ≤ i₂ := by wr_omega
        have hlt_sl : (i₁ + 1) * p + (p - 1 - agPos p i₁ j₁) < agSlot p i₂ j₂ := by
          unfold agSlot
          have : (i₁ + 2) * p ≤ i₂ * p := Nat.mul_le_mul_right p hgap
          have : (i₁ + 1) * p + p = (i₁ + 2) * p := by ring
          wr_omega
        have := validMarkedRows_lt hR hlt_sl hsl2; wr_omega
      · have hgap : i₂ + 2 ≤ i₁ := by wr_omega
        have hlt_sl : (i₂ + 1) * p + (p - 1 - agPos p i₂ j₂) < agSlot p i₁ j₁ := by
          unfold agSlot
          have : (i₂ + 2) * p ≤ i₁ * p := Nat.mul_le_mul_right p hgap
          have : (i₂ + 1) * p + p = (i₂ + 2) * p := by ring
          wr_omega
        have := validMarkedRows_lt hR hlt_sl hsl1; wr_omega

private lemma agOrientCell_lt {q tr r c : ℕ} (hr : r < q) (hc : c < q) :
    agOrientCell q tr r c < q * q := by
  unfold agOrientCell; split_ifs
  · exact gridVertex_lt hr hc
  · exact gridVertex_lt hc hr

private lemma agOrientCell_inj {q tr r₁ c₁ r₂ c₂ : ℕ}
    (hr₁ : r₁ < q) (hc₁ : c₁ < q) (hr₂ : r₂ < q) (hc₂ : c₂ < q)
    (hEq : agOrientCell q tr r₁ c₁ = agOrientCell q tr r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  unfold agOrientCell at hEq; split_ifs at hEq
  · exact gridVertex_inj hc₁ hc₂ hEq
  · exact (gridVertex_inj hr₁ hr₂ hEq).symm

private lemma agOrientCell_adj {q tr r₁ c₁ r₂ c₂ : ℕ}
    (hr₁ : r₁ < q) (hc₁ : c₁ < q) (hr₂ : r₂ < q) (hc₂ : c₂ < q)
    (hadj : (r₁ = r₂ ∧ (c₁ + 1 = c₂ ∨ c₂ + 1 = c₁)) ∨ (c₁ = c₂ ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁))) :
    (grid q q).adj.Adj (agOrientCell q tr r₁ c₁) (agOrientCell q tr r₂ c₂) := by
  unfold agOrientCell; split_ifs
  · rw [grid_adj_iff hr₁ hc₁ hr₂ hc₂]; exact hadj
  · rw [grid_adj_iff hc₁ hr₁ hc₂ hr₂]; exact hadj.symm

/-- Connectivity of each `explicitBranchCells` in `grid q q`. -/
private lemma explicitBranchCells_connected {q p c₁ c₂ tr : ℕ} {R : List ℕ}
    (hR : ValidMarkedRows q p c₁ c₂ R) {i j : ℕ} (hi : i < p) (hj : j < p) :
    (grid q q).IsConnectedSet {v | v ∈ explicitBranchCells q p c₁ c₂ tr R i j} := by
  have ⟨hp1, hpc₁, hc₁₂, hc₂p, _, _, _⟩ := hR
  wr_set kPos := agPos p i j
  have hkPos : kPos < p := agPos_lt hj
  wr_set sl := i * p + kPos
  have hsl : sl < p * p := agSlot_lt hi hj
  wr_set a := R.getD sl 0
  have ha : a < q := validMarkedRows_getD_lt hR hsl
  -- Helper: any coordinate chain `L` with adjacent consecutive steps gives a connected set in `grid q q`.
  have hchain : ∀ (L : List (ℕ × ℕ)), L ≠ [] →
      (∀ rc ∈ L, rc.1 < q ∧ rc.2 < q) →
      (∀ t (ht : t + 1 < L.length),
        ((L[t]'(by wr_omega)).1 = (L[t + 1]'ht).1 ∧ ((L[t]'(by wr_omega)).2 + 1 = (L[t + 1]'ht).2 ∨ (L[t + 1]'ht).2 + 1 = (L[t]'(by wr_omega)).2)) ∨
        ((L[t]'(by wr_omega)).2 = (L[t + 1]'ht).2 ∧ ((L[t]'(by wr_omega)).1 + 1 = (L[t + 1]'ht).1 ∨ (L[t + 1]'ht).1 + 1 = (L[t]'(by wr_omega)).1))) →
      (grid q q).IsConnectedSet {v | v ∈ L.map fun rc => agOrientCell q tr rc.1 rc.2} := by
    intro L hne hbd hadj
    apply isConnectedSet_of_chain (by simpa using hne)
    intro t ht
    rw [List.length_map] at ht
    simp only [List.getElem_map]
    have h1 := hbd _ (List.getElem_mem (by wr_omega : t < L.length))
    have h2 := hbd _ (List.getElem_mem ht)
    exact agOrientCell_adj h1.1 h1.2 h2.1 h2.2 (hadj t ht)
  -- Core segment is connected and contains `(a, c₁)` and `(a, c₂)`.
  wr_set coreL := (List.range (c₂ + 1 - c₁)).map fun t => (a, c₁ + t)
  have hcore_conn : (grid q q).IsConnectedSet {v | v ∈ coreL.map fun rc => agOrientCell q tr rc.1 rc.2} := by
    apply hchain coreL (by simp [coreL]; wr_omega)
    · intro rc hrc; simp only [coreL, List.mem_map, List.mem_range] at hrc
      rcases hrc with ⟨t, ht, rfl⟩; exact ⟨ha, by wr_omega⟩
    · intro t ht; dsimp only [coreL]
      rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
      exact Or.inl ⟨rfl, Or.inl (by wr_omega)⟩
  have ha_c1_in : agOrientCell q tr a c₁ ∈ coreL.map fun rc => agOrientCell q tr rc.1 rc.2 :=
    List.mem_map.mpr ⟨(a, c₁), List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), by simp⟩, rfl⟩
  have ha_c2_in : agOrientCell q tr a c₂ ∈ coreL.map fun rc => agOrientCell q tr rc.1 rc.2 :=
    List.mem_map.mpr ⟨(a, c₂), List.mem_map.mpr ⟨c₂ - c₁, List.mem_range.mpr (by wr_omega), by simp; wr_omega⟩, rfl⟩
  -- Core ++ stem is connected:
  wr_set stemL := if kPos + 1 < p then (List.range (R.getD (sl + 1) 0 - 1 - a)).map fun t => (a + 1 + t, c₁) else []
  have hcs_conn : (grid q q).IsConnectedSet {v | v ∈ (coreL ++ stemL).map fun rc => agOrientCell q tr rc.1 rc.2} := by
    by_cases hst_nil : stemL = []
    · rw [hst_nil, List.append_nil]; exact hcore_conn
    · have hkp : kPos + 1 < p := by by_contra h; simp [stemL, h] at hst_nil
      have hsl' : sl + 1 < p * p := by
        have := gridVertex_lt hi hkp; unfold gridVertex at this; wr_omega
      have haN := validMarkedRows_getD_lt hR hsl'
      have hlen_pos : 0 < R.getD (sl + 1) 0 - 1 - a := by
        by_contra h0
        have hz : R.getD (sl + 1) 0 - 1 - a = 0 := by wr_omega
        have : stemL = [] := by simp only [stemL, hkp, ↓reduceIte, hz]; rfl
        exact hst_nil this
      have hst_conn : (grid q q).IsConnectedSet {v | v ∈ stemL.map fun rc => agOrientCell q tr rc.1 rc.2} := by
        apply hchain stemL hst_nil
        · intro rc hrc; simp only [stemL, hkp, ↓reduceIte, List.mem_map, List.mem_range] at hrc
          rcases hrc with ⟨t, ht, rfl⟩; exact ⟨by wr_omega, by wr_omega⟩
        · intro t ht; simp only [stemL, hkp, ↓reduceIte]
          rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
          exact Or.inr ⟨rfl, Or.inl (by wr_omega)⟩
      have hst0_in : agOrientCell q tr (a + 1) c₁ ∈ stemL.map fun rc => agOrientCell q tr rc.1 rc.2 :=
        List.mem_map.mpr ⟨(a + 1, c₁), by
          simp only [stemL, hkp, ↓reduceIte, List.mem_map, List.mem_range]
          exact ⟨0, hlen_pos, rfl⟩, rfl⟩
      have hset_eq : {v | v ∈ (coreL ++ stemL).map fun rc => agOrientCell q tr rc.1 rc.2} =
          {v | v ∈ coreL.map fun rc => agOrientCell q tr rc.1 rc.2} ∪
          {v | v ∈ stemL.map fun rc => agOrientCell q tr rc.1 rc.2} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, List.map_append, List.mem_append]
      rw [hset_eq]
      exact isConnectedSet_union_of_adj hcore_conn hst_conn ha_c1_in hst0_in
        (agOrientCell_adj ha (by wr_omega) (by wr_omega) (by wr_omega) (Or.inr ⟨rfl, Or.inl rfl⟩))
  -- Finally attach U-turn (if `i + 1 < p`):
  wr_set utL :=
    if i + 1 < p then
      let b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
      let δ := p - kPos
      if i % 2 = 0 then
        ((List.range δ).map fun t => (a, c₂ + 1 + t)) ++
        ((List.range (b - a)).map fun t => (a + 1 + t, c₂ + δ)) ++
        ((List.range (δ - 1)).map fun t => (b, c₂ + δ - 1 - t))
      else
        ((List.range δ).map fun t => (a, c₁ - 1 - t)) ++
        ((List.range (b - a)).map fun t => (a + 1 + t, c₁ - δ)) ++
        ((List.range (δ - 1)).map fun t => (b, c₁ - δ + 1 + t))
    else []
  change (grid q q).IsConnectedSet {v | v ∈ ((coreL ++ stemL) ++ utL).map fun rc => agOrientCell q tr rc.1 rc.2}
  by_cases hi1 : i + 1 < p
  · wr_set b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
    wr_set δ := p - kPos
    have hb : b < q := validMarkedRows_getD_lt hR (gridVertex_lt hi1 (by wr_omega))
    have hab : a < b := validMarkedRows_lt hR (by
      have : sl < (i + 1) * p := by dsimp only [sl]; rw [Nat.succ_mul]; wr_omega
      wr_omega) (gridVertex_lt hi1 (by wr_omega))
    have hδ1 : 1 ≤ δ := by wr_omega
    have hset_eq : {v | v ∈ ((coreL ++ stemL) ++ utL).map fun rc => agOrientCell q tr rc.1 rc.2} =
        {v | v ∈ (coreL ++ stemL).map fun rc => agOrientCell q tr rc.1 rc.2} ∪
        {v | v ∈ utL.map fun rc => agOrientCell q tr rc.1 rc.2} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, List.map_append, List.mem_append]
    rw [hset_eq]
    by_cases hev : i % 2 = 0
    · wr_set A1 := (List.range δ).map fun t => (a, c₂ + 1 + t)
      wr_set A2 := (List.range (b - a)).map fun t => (a + 1 + t, c₂ + δ)
      wr_set A3 := (List.range (δ - 1)).map fun t => (b, c₂ + δ - 1 - t)
      have hut_eq : utL = A1 ++ A2 ++ A3 := by simp [utL, hi1, hev, A1, A2, A3, b, δ]
      have hA1_c : (grid q q).IsConnectedSet {v | v ∈ A1.map fun rc => agOrientCell q tr rc.1 rc.2} :=
        hchain A1 (by simp [A1]; wr_omega)
          (fun rc h => by simp only [A1, List.mem_map, List.mem_range] at h; rcases h with ⟨t, ht, rfl⟩; exact ⟨ha, by wr_omega⟩)
          (fun t ht => by
            simp only [A1, List.length_map, List.length_range] at ht
            dsimp only [A1]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
            exact Or.inl ⟨rfl, Or.inl (by wr_omega)⟩)
      have hA2_c : (grid q q).IsConnectedSet {v | v ∈ A2.map fun rc => agOrientCell q tr rc.1 rc.2} :=
        hchain A2 (by simp [A2]; wr_omega)
          (fun rc h => by simp only [A2, List.mem_map, List.mem_range] at h; rcases h with ⟨t, ht, rfl⟩; exact ⟨by wr_omega, by wr_omega⟩)
          (fun t ht => by
            simp only [A2, List.length_map, List.length_range] at ht
            dsimp only [A2]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
            exact Or.inr ⟨rfl, Or.inl (by wr_omega)⟩)
      have hA12_c : (grid q q).IsConnectedSet {v | v ∈ (A1 ++ A2).map fun rc => agOrientCell q tr rc.1 rc.2} := by
        have hse : {v | v ∈ (A1 ++ A2).map fun rc => agOrientCell q tr rc.1 rc.2} =
            {v | v ∈ A1.map fun rc => agOrientCell q tr rc.1 rc.2} ∪
            {v | v ∈ A2.map fun rc => agOrientCell q tr rc.1 rc.2} := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, List.map_append, List.mem_append]
        rw [hse]
        exact isConnectedSet_union_of_adj hA1_c hA2_c
          (List.mem_map.mpr ⟨(a, c₂ + δ), List.mem_map.mpr ⟨δ - 1, List.mem_range.mpr (by wr_omega), by simp; wr_omega⟩, rfl⟩)
          (List.mem_map.mpr ⟨(a + 1, c₂ + δ), List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), rfl⟩, rfl⟩)
          (agOrientCell_adj ha (by wr_omega) (by wr_omega) (by wr_omega) (Or.inr ⟨rfl, Or.inl rfl⟩))
      have hut_c : (grid q q).IsConnectedSet {v | v ∈ utL.map fun rc => agOrientCell q tr rc.1 rc.2} := by
        rw [hut_eq]
        by_cases hδ2 : 2 ≤ δ
        · have hA3_c : (grid q q).IsConnectedSet {v | v ∈ A3.map fun rc => agOrientCell q tr rc.1 rc.2} :=
            hchain A3 (by simp [A3]; wr_omega)
              (fun rc h => by simp only [A3, List.mem_map, List.mem_range] at h; rcases h with ⟨t, ht, rfl⟩; exact ⟨hb, by wr_omega⟩)
              (fun t ht => by
                simp only [A3, List.length_map, List.length_range] at ht
                dsimp only [A3]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
                exact Or.inl ⟨rfl, Or.inr (by wr_omega)⟩)
          have hse : {v | v ∈ (A1 ++ A2 ++ A3).map fun rc => agOrientCell q tr rc.1 rc.2} =
              {v | v ∈ (A1 ++ A2).map fun rc => agOrientCell q tr rc.1 rc.2} ∪
              {v | v ∈ A3.map fun rc => agOrientCell q tr rc.1 rc.2} := by
            ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, List.map_append, List.mem_append]
          rw [hse]
          exact isConnectedSet_union_of_adj hA12_c hA3_c
            (List.mem_map.mpr ⟨(b, c₂ + δ), List.mem_append_right _ (List.mem_map.mpr ⟨b - a - 1, List.mem_range.mpr (by wr_omega), by simp; wr_omega⟩), rfl⟩)
            (List.mem_map.mpr ⟨(b, c₂ + δ - 1), List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), by simp⟩, rfl⟩)
            (agOrientCell_adj hb (by wr_omega) hb (by wr_omega) (Or.inl ⟨rfl, Or.inr (by wr_omega)⟩))
        · have hA3_nil : A3 = [] := by simp [A3, show δ - 1 = 0 by wr_omega]
          simpa [hA3_nil] using hA12_c
      exact isConnectedSet_union_of_adj hcs_conn hut_c
        (by rw [List.map_append]; exact List.mem_append_left _ ha_c2_in)
        (by rw [hut_eq]; exact List.mem_map.mpr ⟨(a, c₂ + 1), List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), by simp⟩)), rfl⟩)
        (agOrientCell_adj ha (by wr_omega) ha (by wr_omega) (Or.inl ⟨rfl, Or.inl rfl⟩))
    · wr_set A1 := (List.range δ).map fun t => (a, c₁ - 1 - t)
      wr_set A2 := (List.range (b - a)).map fun t => (a + 1 + t, c₁ - δ)
      wr_set A3 := (List.range (δ - 1)).map fun t => (b, c₁ - δ + 1 + t)
      have hut_eq : utL = A1 ++ A2 ++ A3 := by simp [utL, hi1, hev, A1, A2, A3, b, δ]
      have hA1_c : (grid q q).IsConnectedSet {v | v ∈ A1.map fun rc => agOrientCell q tr rc.1 rc.2} :=
        hchain A1 (by simp [A1]; wr_omega)
          (fun rc h => by simp only [A1, List.mem_map, List.mem_range] at h; rcases h with ⟨t, ht, rfl⟩; exact ⟨ha, by wr_omega⟩)
          (fun t ht => by
            simp only [A1, List.length_map, List.length_range] at ht
            dsimp only [A1]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
            exact Or.inl ⟨rfl, Or.inr (by wr_omega)⟩)
      have hA2_c : (grid q q).IsConnectedSet {v | v ∈ A2.map fun rc => agOrientCell q tr rc.1 rc.2} :=
        hchain A2 (by simp [A2]; wr_omega)
          (fun rc h => by simp only [A2, List.mem_map, List.mem_range] at h; rcases h with ⟨t, ht, rfl⟩; exact ⟨by wr_omega, by wr_omega⟩)
          (fun t ht => by
            simp only [A2, List.length_map, List.length_range] at ht
            dsimp only [A2]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
            exact Or.inr ⟨rfl, Or.inl (by wr_omega)⟩)
      have hA12_c : (grid q q).IsConnectedSet {v | v ∈ (A1 ++ A2).map fun rc => agOrientCell q tr rc.1 rc.2} := by
        have hse : {v | v ∈ (A1 ++ A2).map fun rc => agOrientCell q tr rc.1 rc.2} =
            {v | v ∈ A1.map fun rc => agOrientCell q tr rc.1 rc.2} ∪
            {v | v ∈ A2.map fun rc => agOrientCell q tr rc.1 rc.2} := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, List.map_append, List.mem_append]
        rw [hse]
        exact isConnectedSet_union_of_adj hA1_c hA2_c
          (List.mem_map.mpr ⟨(a, c₁ - δ), List.mem_map.mpr ⟨δ - 1, List.mem_range.mpr (by wr_omega), by simp; wr_omega⟩, rfl⟩)
          (List.mem_map.mpr ⟨(a + 1, c₁ - δ), List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), rfl⟩, rfl⟩)
          (agOrientCell_adj ha (by wr_omega) (by wr_omega) (by wr_omega) (Or.inr ⟨rfl, Or.inl rfl⟩))
      have hut_c : (grid q q).IsConnectedSet {v | v ∈ utL.map fun rc => agOrientCell q tr rc.1 rc.2} := by
        rw [hut_eq]
        by_cases hδ2 : 2 ≤ δ
        · have hA3_c : (grid q q).IsConnectedSet {v | v ∈ A3.map fun rc => agOrientCell q tr rc.1 rc.2} :=
            hchain A3 (by simp [A3]; wr_omega)
              (fun rc h => by simp only [A3, List.mem_map, List.mem_range] at h; rcases h with ⟨t, ht, rfl⟩; exact ⟨hb, by wr_omega⟩)
              (fun t ht => by
                simp only [A3, List.length_map, List.length_range] at ht
                dsimp only [A3]; rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
                exact Or.inl ⟨rfl, Or.inl (by wr_omega)⟩)
          have hse : {v | v ∈ (A1 ++ A2 ++ A3).map fun rc => agOrientCell q tr rc.1 rc.2} =
              {v | v ∈ (A1 ++ A2).map fun rc => agOrientCell q tr rc.1 rc.2} ∪
              {v | v ∈ A3.map fun rc => agOrientCell q tr rc.1 rc.2} := by
            ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, List.map_append, List.mem_append]
          rw [hse]
          exact isConnectedSet_union_of_adj hA12_c hA3_c
            (List.mem_map.mpr ⟨(b, c₁ - δ), List.mem_append_right _ (List.mem_map.mpr ⟨b - a - 1, List.mem_range.mpr (by wr_omega), by simp; wr_omega⟩), rfl⟩)
            (List.mem_map.mpr ⟨(b, c₁ - δ + 1), List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), by simp⟩, rfl⟩)
            (agOrientCell_adj hb (by wr_omega) hb (by wr_omega) (Or.inl ⟨rfl, Or.inl (by wr_omega)⟩))
        · have hA3_nil : A3 = [] := by simp [A3, show δ - 1 = 0 by wr_omega]
          simpa [hA3_nil] using hA12_c
      exact isConnectedSet_union_of_adj hcs_conn hut_c
        (by rw [List.map_append]; exact List.mem_append_left _ ha_c1_in)
        (by rw [hut_eq]; exact List.mem_map.mpr ⟨(a, c₁ - 1), List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨0, List.mem_range.mpr (by wr_omega), by simp⟩)), rfl⟩)
        (agOrientCell_adj ha (by wr_omega) ha (by wr_omega) (Or.inl ⟨rfl, Or.inr (by wr_omega)⟩))
  · have hut_nil : utL = [] := by simp [utL, hi1]
    rw [hut_nil, List.append_nil]; exact hcs_conn

lemma explicitBranchCells_nodup {q p c₁ c₂ tr : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c₁ c₂ R)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    (explicitBranchCells q p c₁ c₂ tr R i j).Nodup := by
  unfold explicitBranchCells
  exact (explicitBranchCoords_nodup hR hi hj).map_on fun a ha b hb hEq => by
    have h1 := explicitBranchCoords_bounds hR hi hj ha
    have h2 := explicitBranchCoords_bounds hR hi hj hb
    have ⟨ea, eb⟩ := agOrientCell_inj h1.1 h1.2 h2.1 h2.2 hEq
    exact Prod.ext ea eb

/-- Every marked point `(R[agSlot p i j], c)` with `c₁ ≤ c ≤ c₂` lies in `explicitBranchCells`! -/
lemma explicitBranchCells_mem_mark {q p c₁ c₂ tr : ℕ} {R : List ℕ}
    {i j c : ℕ} (hc1 : c₁ ≤ c) (hc2 : c ≤ c₂) :
    agOrientCell q tr (R.getD (agSlot p i j) 0) c ∈ explicitBranchCells q p c₁ c₂ tr R i j := by
  refine List.mem_map.mpr ⟨(R.getD (agSlot p i j) 0, c), ?_, rfl⟩
  simp only [explicitBranchCoords, agSlot, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨c - c₁, by wr_omega, by simp; wr_omega⟩)

/-- **Main pure routing theorem**: `explicitGridModel q p c₁ c₂ tr R` is a valid `MinorModel` of
`grid p p` in `grid q q`, with pairwise disjoint `Nodup` branches. -/
theorem explicitGridModel_isModel {q p c₁ c₂ tr : ℕ} {R : List ℕ} (hR : ValidMarkedRows q p c₁ c₂ R) :
    (explicitGridModel q p c₁ c₂ tr R).IsModel (grid p p) (grid q q) ∧
    (∀ x < p * p, (explicitGridModel q p c₁ c₂ tr R).branch.getD x [] =
      explicitBranchCells q p c₁ c₂ tr R (x / p) (x % p)) ∧
    (∀ x < p * p, ((explicitGridModel q p c₁ c₂ tr R).branch.getD x []).Nodup) := by
  have ⟨hp1, hpc₁, hc₁₂, hc₂p, _, _, _⟩ := hR
  have hbr_len : (explicitGridModel q p c₁ c₂ tr R).branch.length = p * p :=
    flatMap_range_length p p _ (fun _ _ => by simp)
  have hbr_get : ∀ x < p * p, (explicitGridModel q p c₁ c₂ tr R).branch.getD x [] =
      explicitBranchCells q p c₁ c₂ tr R (x / p) (x % p) := by
    intro x hx
    have hi : x / p < p := Nat.div_lt_of_lt_mul hx
    have hj : x % p < p := Nat.mod_lt x (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by rw [hbr_len]; exact hx)]
    have hg := flatMap_range_getElem p (k := p)
      (fun i => (List.range p).map fun j => explicitBranchCells q p c₁ c₂ tr R i j)
      (fun _ _ => by simp) hi hj
    have hg' : ((List.range p).flatMap fun i => (List.range p).map fun j =>
        explicitBranchCells q p c₁ c₂ tr R i j)[x / p * p + x % p]'(by
          rw [flatMap_range_length p p _ (fun _ _ => by simp)]
          have hidx : x / p * p + x % p = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x p
          wr_omega) = explicitBranchCells q p c₁ c₂ tr R (x / p) (x % p) := by
      simpa using hg
    have hidx : x / p * p + x % p = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x p
    change ((List.range p).flatMap fun i => (List.range p).map fun j =>
      explicitBranchCells q p c₁ c₂ tr R i j)[x]'_ = _
    have hcongr : ((List.range p).flatMap fun i => (List.range p).map fun j =>
        explicitBranchCells q p c₁ c₂ tr R i j)[x]'(by rw [flatMap_range_length p p _ (fun _ _ => by simp)]; exact hx) =
      ((List.range p).flatMap fun i => (List.range p).map fun j =>
        explicitBranchCells q p c₁ c₂ tr R i j)[x / p * p + x % p]'(by
          rw [flatMap_range_length p p _ (fun _ _ => by simp)]; wr_omega) := by
      congr 1; exact hidx.symm
    exact hcongr.trans hg'
  have hedge_len : (explicitGridModel q p c₁ c₂ tr R).edge.length = (grid p p).m := by
    rw [grid_m_eq]
    unfold explicitGridModel
    rw [List.length_append,
      flatMap_range_length p (p - 1) _ (fun _ _ => by simp),
      flatMap_range_length (p - 1) p _ (fun _ _ => by simp)]
    ring
  refine ⟨⟨hbr_len, hedge_len, ?_, ?_, ?_, ?_⟩, hbr_get, fun x hx => ?_⟩
  · intro x hx v hv
    change v ∈ (explicitGridModel q p c₁ c₂ tr R).branch.getD x [] at hv
    rw [hbr_get x hx] at hv
    rcases List.mem_map.mp hv with ⟨rc, hrc, rfl⟩
    have hbd := explicitBranchCoords_bounds hR (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt x (by wr_omega)) hrc
    exact agOrientCell_lt hbd.1 hbd.2
  · intro x hx
    change (grid q q).IsConnectedSet {v | v ∈ (explicitGridModel q p c₁ c₂ tr R).branch.getD x []}
    rw [hbr_get x hx]
    exact explicitBranchCells_connected hR (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt x (by wr_omega))
  · intro x hx y hy hxy
    rw [Set.disjoint_left]
    intro v hv1 hv2
    change v ∈ (explicitGridModel q p c₁ c₂ tr R).branch.getD x [] at hv1
    change v ∈ (explicitGridModel q p c₁ c₂ tr R).branch.getD y [] at hv2
    rw [hbr_get x hx] at hv1; rw [hbr_get y hy] at hv2
    rcases List.mem_map.mp hv1 with ⟨rc1, hrc1, rfl⟩
    rcases List.mem_map.mp hv2 with ⟨rc2, hrc2, hEq⟩
    have hb1 := explicitBranchCoords_bounds hR (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt x (by wr_omega)) hrc1
    have hb2 := explicitBranchCoords_bounds hR (Nat.div_lt_of_lt_mul hy) (Nat.mod_lt y (by wr_omega)) hrc2
    have ⟨e1, e2⟩ := agOrientCell_inj hb2.1 hb2.2 hb1.1 hb1.2 hEq
    have hrc_eq : rc2 = rc1 := Prod.ext e1 e2
    subst hrc_eq
    have hp_ne : (x / p, x % p) ≠ (y / p, y % p) := fun h => by
      have h1 : x / p = y / p := congrArg Prod.fst h
      have h2 : x % p = y % p := congrArg Prod.snd h
      exact hxy (by rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, h1, h2])
    exact explicitBranchCoords_disjoint hR (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt x (by wr_omega))
      (Nat.div_lt_of_lt_mul hy) (Nat.mod_lt y (by wr_omega)) hp_ne hrc1 hrc2
  · intro eIdx
    -- Split `eIdx.1 < (grid p p).m` into horizontal (`< p * (p - 1)`) vs vertical (`≥ p * (p - 1)`).
    have he_m : eIdx.1 < 2 * (p * (p - 1)) := by rw [← grid_m_eq]; exact eIdx.2
    have hbr_ij : ∀ {i j : ℕ}, i < p → j < p →
        (explicitGridModel q p c₁ c₂ tr R).branchSet (gridVertex p i j) =
          {v | v ∈ explicitBranchCells q p c₁ c₂ tr R i j} := by
      intro i j hi hj
      ext v; change v ∈ (explicitGridModel q p c₁ c₂ tr R).branch.getD (gridVertex p i j) [] ↔ _
      rw [hbr_get _ (gridVertex_lt hi hj)]
      have hdiv : gridVertex p i j / p = i := by
        unfold gridVertex; rw [Nat.mul_comm i p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hj, Nat.add_zero]
      have hmod : gridVertex p i j % p = j := by
        unfold gridVertex; rw [Nat.mul_comm i p, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod]; rfl
    by_cases hhor : eIdx.1 < p * (p - 1)
    · have hp2 : 1 ≤ p - 1 := by
        by_contra h0; have : p - 1 = 0 := by wr_omega
        rw [this, Nat.mul_zero] at hhor; wr_omega
      wr_set i := eIdx.1 / (p - 1)
      wr_set j := eIdx.1 % (p - 1)
      have hi : i < p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj : j + 1 < p := by have := Nat.mod_lt eIdx.1 hp2; wr_omega
      have heIdx_eq : eIdx.1 = gridHorizIdx p i j := by
        unfold gridHorizIdx; dsimp only [i, j]; rw [Nat.mul_comm _ (p - 1)]; exact (Nat.div_add_mod eIdx.1 (p - 1)).symm
      obtain ⟨hlt_p, hedge_p⟩ := grid_edges_horiz hi hj
      have hedge_eq : (grid p p).edge eIdx = (gridVertex p i j, gridVertex p i (j + 1)) := by
        have hfin : eIdx = ⟨gridHorizIdx p i j, hlt_p⟩ := Fin.ext heIdx_eq
        rw [hfin, hedge_p]
      have hM_edge : (explicitGridModel q p c₁ c₂ tr R).edge.getD eIdx.1 0 = explicitHorizJoinIdx q p c₁ tr R i j := by
        rw [List.getD_eq_getElem _ _ (by rw [hedge_len]; exact eIdx.2)]
        unfold explicitGridModel
        have hlen1 : ((List.range p).flatMap fun i' => (List.range (p - 1)).map fun j' =>
            explicitHorizJoinIdx q p c₁ tr R i' j').length = p * (p - 1) :=
          flatMap_range_length p (p - 1) _ (fun _ _ => by simp)
        rw [List.getElem_append_left (by wr_omega)]
        have hg := flatMap_range_getElem (n := p) (k := p - 1)
          (fun i' => (List.range (p - 1)).map fun j' => explicitHorizJoinIdx q p c₁ tr R i' j')
          (fun _ _ => by simp) hi (by wr_omega : j < p - 1)
        convert hg using 2
        · exact heIdx_eq
        · simp
      rw [hedge_eq, hM_edge, hbr_ij hi (by wr_omega), hbr_ij hi hj]
      dsimp only [explicitHorizJoinIdx]
      -- Identify the lower-slot branch (`sl0`) and upper-slot branch (`sl0 + 1`)!
      have hpair_join : ∀ (r0 r1 : ℕ), r0 < r1 → r1 < q →
          ∃ hm : (if tr = 0 then gridVertIdx q (r1 - 1) c₁ else gridHorizIdx q c₁ (r1 - 1)) < (grid q q).m,
            Joins ((grid q q).edge ⟨if tr = 0 then gridVertIdx q (r1 - 1) c₁ else gridHorizIdx q c₁ (r1 - 1), hm⟩)
              (agOrientCell q tr (r1 - 1) c₁) (agOrientCell q tr r1 c₁) := by
        intro r0 r1 h01 hr1
        split_ifs with htr
        · obtain ⟨hm, he⟩ := grid_edges_vert (q := q) (r := r1 - 1) (c := c₁) (by wr_omega) (by wr_omega)
          refine ⟨hm, ?_⟩
          rw [he]; simp only [agOrientCell, htr, ↓reduceIte, show r1 - 1 + 1 = r1 by wr_omega]
          exact Or.inl ⟨rfl, rfl⟩
        · obtain ⟨hm, he⟩ := grid_edges_horiz (q := q) (r := c₁) (c := r1 - 1) (by wr_omega) (by wr_omega)
          refine ⟨hm, ?_⟩
          rw [he]; simp only [agOrientCell, htr, ↓reduceIte, show r1 - 1 + 1 = r1 by wr_omega]
          exact Or.inl ⟨rfl, rfl⟩
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte]
        wr_set a0 := R.getD (i * p + j) 0
        wr_set a1 := R.getD (i * p + j + 1) 0
        have ha01 : a0 < a1 := validMarkedRows_lt hR (Nat.lt_succ_self _) (gridVertex_lt hi hj)
        have ha1 : a1 < q := validMarkedRows_getD_lt hR (gridVertex_lt hi hj)
        obtain ⟨hm, hjn⟩ := hpair_join a0 a1 ha01 ha1
        refine ⟨hm, agOrientCell q tr (a1 - 1) c₁, ?_, agOrientCell q tr a1 c₁, ?_, hjn⟩
        · refine List.mem_map.mpr ⟨(a1 - 1, c₁), ?_, rfl⟩
          by_cases hadj1 : a1 = a0 + 1
          · simp only [explicitBranchCoords, agPos, hev, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl ⟨0, by wr_omega, Prod.ext (by change a0 = a1 - 1; wr_omega) (by wr_omega)⟩)
          · simp only [explicitBranchCoords, agPos, hev, ↓reduceIte, show j + 1 < p from hj,
              List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inr ⟨a1 - 1 - a0 - 1, by change a1 - 1 - a0 - 1 < a1 - 1 - a0; wr_omega,
              Prod.ext (by change a0 + 1 + (a1 - 1 - a0 - 1) = a1 - 1; wr_omega) rfl⟩)
        · have hmem := explicitBranchCells_mem_mark (q := q) (p := p) (R := R) (i := i) (j := j + 1) (le_refl c₁) hc₁₂ (tr := tr)
          simpa [agSlot, agPos, hev, a1, Nat.add_assoc] using hmem
      · simp only [hev, ↓reduceIte]
        wr_set a0 := R.getD (i * p + (p - 1 - (j + 1))) 0
        wr_set a1 := R.getD (i * p + (p - 1 - j)) 0
        have hsl_succ : i * p + (p - 1 - (j + 1)) + 1 = i * p + (p - 1 - j) := by wr_omega
        have ha01 : a0 < a1 := validMarkedRows_lt hR (by wr_omega) (gridVertex_lt hi (by wr_omega))
        have ha1 : a1 < q := validMarkedRows_getD_lt hR (gridVertex_lt hi (by wr_omega))
        obtain ⟨hm, hjn⟩ := hpair_join a0 a1 ha01 ha1
        refine ⟨hm, agOrientCell q tr a1 c₁, ?_, agOrientCell q tr (a1 - 1) c₁, ?_, Or.symm hjn⟩
        · have hmem := explicitBranchCells_mem_mark (q := q) (p := p) (R := R) (i := i) (j := j) (le_refl c₁) hc₁₂ (tr := tr)
          simpa [agSlot, agPos, hev, a1] using hmem
        · refine List.mem_map.mpr ⟨(a1 - 1, c₁), ?_, rfl⟩
          by_cases hadj1 : a1 = a0 + 1
          · simp only [explicitBranchCoords, agPos, hev, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl ⟨0, by wr_omega, Prod.ext (by change a0 = a1 - 1; wr_omega) (by wr_omega)⟩)
          · simp only [explicitBranchCoords, agPos, hev, ↓reduceIte, show p - 1 - (j + 1) + 1 < p by wr_omega,
              List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inr ⟨a1 - 1 - a0 - 1, by rw [hsl_succ]; change a1 - 1 - a0 - 1 < a1 - 1 - a0; wr_omega,
              Prod.ext (by change a0 + 1 + (a1 - 1 - a0 - 1) = a1 - 1; wr_omega) rfl⟩)
    · -- Vertical edge `((i, j), (i + 1, j))` of `grid p p`!
      have hp2 : 1 ≤ p - 1 := by
        by_contra h0; have : p - 1 = 0 := by wr_omega
        rw [this, Nat.mul_zero] at he_m; wr_omega
      wr_set rem := eIdx.1 - p * (p - 1)
      have hcomm : p * (p - 1) = (p - 1) * p := Nat.mul_comm p (p - 1)
      have hrem : rem < (p - 1) * p := by wr_omega
      wr_set i := rem / p
      wr_set j := rem % p
      have hdm : i * p + j = rem := by dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod rem p
      have hi1 : i + 1 < p := by
        have := Nat.div_lt_of_lt_mul (by rw [← hcomm] at hrem; exact hrem); wr_omega
      have hj : j < p := Nat.mod_lt rem (by wr_omega)
      have heIdx_eq : eIdx.1 = gridVertIdx p i j := by
        unfold gridVertIdx; wr_omega
      obtain ⟨hlt_p, hedge_p⟩ := grid_edges_vert hi1 hj
      have hedge_eq : (grid p p).edge eIdx = (gridVertex p i j, gridVertex p (i + 1) j) := by
        have hfin : eIdx = ⟨gridVertIdx p i j, hlt_p⟩ := Fin.ext heIdx_eq
        rw [hfin, hedge_p]
      have hM_edge : (explicitGridModel q p c₁ c₂ tr R).edge.getD eIdx.1 0 = explicitVertJoinIdx q p c₁ c₂ tr R i j := by
        rw [List.getD_eq_getElem _ _ (by rw [hedge_len]; exact eIdx.2)]
        let L1 := (List.range p).flatMap fun i' => (List.range (p - 1)).map fun j' =>
          explicitHorizJoinIdx q p c₁ tr R i' j'
        let L2 := (List.range (p - 1)).flatMap fun i' => (List.range p).map fun j' =>
          explicitVertJoinIdx q p c₁ c₂ tr R i' j'
        have hlt' : eIdx.1 < (L1 ++ L2).length := by
          change eIdx.1 < (explicitGridModel q p c₁ c₂ tr R).edge.length
          rw [hedge_len]; exact eIdx.2
        change (L1 ++ L2)[eIdx.1]'hlt' = explicitVertJoinIdx q p c₁ c₂ tr R i j
        have hlen1 : L1.length = p * (p - 1) := flatMap_range_length p (p - 1) _ (fun _ _ => by simp)
        rw [List.getElem_append_right (by wr_omega)]
        have hsub : eIdx.1 - L1.length = i * p + j := by rw [hlen1]; wr_omega
        have hg := flatMap_range_getElem (p - 1) (k := p)
          (fun i' => (List.range p).map fun j' => explicitVertJoinIdx q p c₁ c₂ tr R i' j')
          (fun _ _ => by simp) (by wr_omega : i < p - 1) hj
        simp only [L2, hsub]
        simpa using hg
      rw [hedge_eq, hM_edge, hbr_ij (by wr_omega) hj, hbr_ij hi1 hj]
      dsimp only [explicitVertJoinIdx]
      wr_set kPos := agPos p i j
      have hkPos : kPos < p := agPos_lt hj
      wr_set a := R.getD (i * p + kPos) 0
      wr_set b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
      wr_set δ := p - kPos
      have hab : a < b := validMarkedRows_lt hR (by
        have : i * p + kPos < (i + 1) * p := by rw [Nat.succ_mul]; wr_omega
        wr_omega) (gridVertex_lt hi1 (by wr_omega))
      have hb : b < q := validMarkedRows_getD_lt hR (gridVertex_lt hi1 (by wr_omega))
      have hpos_succ : agPos p (i + 1) j = p - 1 - kPos := by
        dsimp only [kPos, agPos]
        by_cases h : i % 2 = 0
        · have h1 : ¬ (i + 1) % 2 = 0 := by wr_omega
          simp [h, h1]
        · have h1 : (i + 1) % 2 = 0 := by wr_omega
          simp [h, h1]; wr_omega
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hEnd_in : agOrientCell q tr b (c₂ + 1) ∈ explicitBranchCells q p c₁ c₂ tr R i j := by
          refine List.mem_map.mpr ⟨(b, c₂ + 1), ?_, rfl⟩
          simp only [explicitBranchCoords, hi1, hev, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
          by_cases hδ1 : δ = 1
          · exact Or.inr (Or.inl (Or.inr ⟨b - a - 1, by change b - a - 1 < b - a; wr_omega,
              Prod.ext (by change a + 1 + (b - a - 1) = b; wr_omega) (by change c₂ + δ = c₂ + 1; wr_omega)⟩))
          · exact Or.inr (Or.inr ⟨δ - 2, by change δ - 2 < δ - 1; wr_omega,
              Prod.ext rfl (by change c₂ + δ - 1 - (δ - 2) = c₂ + 1; wr_omega)⟩)
        have hB_in : agOrientCell q tr b c₂ ∈ explicitBranchCells q p c₁ c₂ tr R (i + 1) j := by
          have hmem := explicitBranchCells_mem_mark (q := q) (p := p) (R := R) (i := i + 1) (j := j) hc₁₂ (le_refl c₂) (tr := tr)
          simpa [agSlot, hpos_succ, b] using hmem
        split_ifs with htr
        · obtain ⟨hm, he⟩ := grid_edges_horiz (q := q) (r := b) (c := c₂) hb (by wr_omega)
          refine ⟨hm, agOrientCell q tr b (c₂ + 1), hEnd_in, agOrientCell q tr b c₂, hB_in, ?_⟩
          rw [he]; simp only [agOrientCell, htr, ↓reduceIte]; exact Or.inr ⟨rfl, rfl⟩
        · obtain ⟨hm, he⟩ := grid_edges_vert (q := q) (r := c₂) (c := b) (by wr_omega) hb
          refine ⟨hm, agOrientCell q tr b (c₂ + 1), hEnd_in, agOrientCell q tr b c₂, hB_in, ?_⟩
          rw [he]; simp only [agOrientCell, htr, ↓reduceIte]; exact Or.inr ⟨rfl, rfl⟩
      · simp only [hev, ↓reduceIte]
        have hEnd_in : agOrientCell q tr b (c₁ - 1) ∈ explicitBranchCells q p c₁ c₂ tr R i j := by
          refine List.mem_map.mpr ⟨(b, c₁ - 1), ?_, rfl⟩
          simp only [explicitBranchCoords, hi1, hev, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
          by_cases hδ1 : δ = 1
          · exact Or.inr (Or.inl (Or.inr ⟨b - a - 1, by change b - a - 1 < b - a; wr_omega,
              Prod.ext (by change a + 1 + (b - a - 1) = b; wr_omega) (by change c₁ - δ = c₁ - 1; wr_omega)⟩))
          · exact Or.inr (Or.inr ⟨δ - 2, by change δ - 2 < δ - 1; wr_omega,
              Prod.ext rfl (by change c₁ - δ + 1 + (δ - 2) = c₁ - 1; wr_omega)⟩)
        have hB_in : agOrientCell q tr b c₁ ∈ explicitBranchCells q p c₁ c₂ tr R (i + 1) j := by
          have hmem := explicitBranchCells_mem_mark (q := q) (p := p) (R := R) (i := i + 1) (j := j) (le_refl c₁) hc₁₂ (tr := tr)
          simpa [agSlot, hpos_succ, b] using hmem
        split_ifs with htr
        · obtain ⟨hm, he⟩ := grid_edges_horiz (q := q) (r := b) (c := c₁ - 1) hb (by wr_omega)
          refine ⟨hm, agOrientCell q tr b (c₁ - 1), hEnd_in, agOrientCell q tr b c₁, hB_in, ?_⟩
          rw [he]; simp only [agOrientCell, htr, ↓reduceIte, show c₁ - 1 + 1 = c₁ by wr_omega]; exact Or.inl ⟨rfl, rfl⟩
        · obtain ⟨hm, he⟩ := grid_edges_vert (q := q) (r := c₁ - 1) (c := b) (by wr_omega) hb
          refine ⟨hm, agOrientCell q tr b (c₁ - 1), hEnd_in, agOrientCell q tr b c₁, hB_in, ?_⟩
          rw [he]; simp only [agOrientCell, htr, ↓reduceIte, show c₁ - 1 + 1 = c₁ by wr_omega]; exact Or.inl ⟨rfl, rfl⟩
  · rw [hbr_get x hx]
    exact explicitBranchCells_nodup hR (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt x (by wr_omega))

/-! ## Section 4: Explicit top-apex expansion and low-degree `K_h` certificate -/

/-- Explicit `MinorModel` of `grid p p` in `G` obtained by expanding each branch `x` of `Mgrid`
through `M.branch` and appending `star x`, and mapping each edge `e` of `Mgrid.edge` to
`M.edge.getD e 0`. -/
def explicitTopApexModel (p : ℕ) (M Mgrid : MinorModel) (star : Fin (p * p) → List ℕ) : MinorModel where
  branch := (List.finRange (p * p)).map fun x =>
    ((Mgrid.branch.getD x.1 []).flatMap fun y => M.branch.getD y []) ++ star x
  edge := Mgrid.edge.map fun e => M.edge.getD e 0

/-- Soundness of `explicitTopApexModel`: produces an explicit `IsTopApexGrid G p u M'` whose
branches are `Nodup` and total branch vertices are at most `G.n`. -/
theorem explicitTopApexModel_spec {q p : ℕ} {G : Graph} {M Mgrid : MinorModel} {u : ℕ}
    (hM : M.IsModel (apexGrid q) G) (hu_mem : u ∈ M.branchSet (q * q))
    (hM_nd : ∀ y < q * q + 1, (M.branch.getD y []).Nodup)
    (hMgrid : Mgrid.IsModel (grid p p) (grid q q))
    (hMgrid_nd : ∀ x < p * p, (Mgrid.branch.getD x []).Nodup)
    (cell : Fin (p * p) → Fin (q * q))
    (hcell_in : ∀ x, (cell x).1 ∈ Mgrid.branchSet x.1)
    (star : Fin (p * p) → List ℕ)
    (hstar_nd : ∀ x, (star x).Nodup)
    (hstar_sub : ∀ x, ∀ w ∈ star x, w ∈ M.branchSet (q * q) ∧ w ≠ u)
    (hstar_disj : ∀ x₁ x₂, x₁ ≠ x₂ → ∀ w, w ∈ star x₁ → w ∉ star x₂)
    (hstar_conn : ∀ x, G.IsConnectedSet ({v | v ∈ star x} ∪ M.branchSet (cell x).1))
    (hstar_uadj : ∀ x, ∃ v ∈ {v | v ∈ star x} ∪ M.branchSet (cell x).1, G.adj.Adj u v) :
    let M' := explicitTopApexModel p M Mgrid star
    IsTopApexGrid G p u M' ∧
    (∀ x < p * p, (M'.branch.getD x []).Nodup) ∧
    M'.branch.flatten.length ≤ G.n := by
  let M' := explicitTopApexModel p M Mgrid star
  have hbr_len : M'.branch.length = p * p := by simp [M', explicitTopApexModel]
  have hedge_len : M'.edge.length = (grid p p).m := by
    simp [M', explicitTopApexModel, hMgrid.2.1]
  have hbr_get : ∀ x : Fin (p * p), M'.branch.getD x.1 [] =
      ((Mgrid.branch.getD x.1 []).flatMap fun y => M.branch.getD y []) ++ star x := by
    intro x
    rw [List.getD_eq_getElem _ _ (by rw [hbr_len]; exact x.2)]
    simp [M', explicitTopApexModel]
  have hmem_B : ∀ (x : Fin (p * p)) (v : ℕ), v ∈ M'.branchSet x.1 ↔
      (∃ y ∈ Mgrid.branchSet x.1, v ∈ M.branchSet y) ∨ v ∈ star x := by
    intro x v
    change v ∈ M'.branch.getD x.1 [] ↔ _
    rw [hbr_get x, List.mem_append, List.mem_flatMap]
    rfl
  have hnd_each : ∀ x < p * p, (M'.branch.getD x []).Nodup := by
    intro x hx
    rw [hbr_get ⟨x, hx⟩, List.nodup_append]
    refine ⟨?_, hstar_nd ⟨x, hx⟩, fun v hv1 w hw2 hvw => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun y hy => hM_nd y (Nat.lt_succ_of_lt (hMgrid.2.2.1 x hx y hy)), ?_⟩
      exact (hMgrid_nd x hx).imp_of_mem fun {y₁ y₂} hy₁ hy₂ hne v hv1 hv2 =>
        Set.disjoint_left.mp (hM.2.2.2.2.1 y₁ (Nat.lt_succ_of_lt (hMgrid.2.2.1 x hx y₁ hy₁))
          y₂ (Nat.lt_succ_of_lt (hMgrid.2.2.1 x hx y₂ hy₂)) hne) hv1 hv2
    · subst hvw
      rcases List.mem_flatMap.mp hv1 with ⟨y, hy, hvy⟩
      have hy_lt := hMgrid.2.2.1 x hx y hy
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 y (Nat.lt_succ_of_lt hy_lt) (q * q) (Nat.lt_succ_self _)
        (Nat.ne_of_lt hy_lt)) hvy (hstar_sub ⟨x, hx⟩ v hw2).1
  have hM_grid_adj : ∀ {a b}, (grid q q).adj.Adj a b →
      ∃ va ∈ M.branchSet a, ∃ vb ∈ M.branchSet b, G.adj.Adj va vb := by
    intro a b hab
    rcases apexGrid_adj_grid hab with ⟨hne, e, he, hjoins⟩
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨j, hj, rfl⟩
    have hval := apexGrid_isValid q ((apexGrid q).edge ⟨j, hj⟩) (List.getElem_mem hj)
    obtain ⟨hm, va, hva, vb, hvb, hgj⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
    have hedge : (apexGrid q).edge ⟨j, hj⟩ = (apexGrid q).edges[j]'hj := rfl
    have hne' : ((apexGrid q).edge ⟨j, hj⟩).1 ≠ ((apexGrid q).edge ⟨j, hj⟩).2 := by
      rw [hedge]; rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro heq <;> exact hne (by wr_omega)
    have hvne : va ≠ vb := fun h => by
      subst h; exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ hval.1 _ hval.2 hne') hva hvb
    have hadj : G.adj.Adj va vb := ⟨hvne, G.edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hgj⟩
    rw [hedge] at hva hvb
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨va, h1 ▸ hva, vb, h2 ▸ hvb, hadj⟩
    · exact ⟨vb, h2 ▸ hvb, va, h1 ▸ hva, hadj.symm⟩
  have hsub_lt : ∀ x < p * p, ∀ v ∈ M'.branchSet x, v < G.n := by
    intro x hx v hv
    rcases (hmem_B ⟨x, hx⟩ v).mp hv with ⟨y, hy, hvy⟩ | hvs
    · exact hM.2.2.1 y (Nat.lt_succ_of_lt (hMgrid.2.2.1 x hx y hy)) v hvy
    · exact hM.2.2.1 (q * q) (Nat.lt_succ_self _) v (hstar_sub ⟨x, hx⟩ v hvs).1
  have hdisj : ∀ x₁ < p * p, ∀ x₂ < p * p, x₁ ≠ x₂ → Disjoint (M'.branchSet x₁) (M'.branchSet x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rcases (hmem_B ⟨x₁, hx₁⟩ v).mp hv₁ with ⟨y₁, hy₁, hvy₁⟩ | hvs₁ <;>
      rcases (hmem_B ⟨x₂, hx₂⟩ v).mp hv₂ with ⟨y₂, hy₂, hvy₂⟩ | hvs₂
    · have hyne : y₁ ≠ y₂ := fun h => by
        subst h; exact Set.disjoint_left.mp (hMgrid.2.2.2.2.1 x₁ hx₁ x₂ hx₂ hne) hy₁ hy₂
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 y₁ (Nat.lt_succ_of_lt (hMgrid.2.2.1 x₁ hx₁ y₁ hy₁))
        y₂ (Nat.lt_succ_of_lt (hMgrid.2.2.1 x₂ hx₂ y₂ hy₂)) hyne) hvy₁ hvy₂
    · have hy₁_lt := hMgrid.2.2.1 x₁ hx₁ y₁ hy₁
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 y₁ (Nat.lt_succ_of_lt hy₁_lt) (q * q) (Nat.lt_succ_self _)
        (Nat.ne_of_lt hy₁_lt)) hvy₁ (hstar_sub ⟨x₂, hx₂⟩ v hvs₂).1
    · have hy₂_lt := hMgrid.2.2.1 x₂ hx₂ y₂ hy₂
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 (q * q) (Nat.lt_succ_self _) y₂ (Nat.lt_succ_of_lt hy₂_lt)
        (Nat.ne_of_gt hy₂_lt)) (hstar_sub ⟨x₁, hx₁⟩ v hvs₁).1 hvy₂
    · exact hstar_disj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (fun h => hne (congrArg Fin.val h)) v hvs₁ hvs₂
  have hflat_len : M'.branch.flatten.length ≤ G.n := by
    have hflat_nd : M'.branch.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · rcases List.getElem_of_mem hl with ⟨x, hx, rfl⟩
        have hx' : x < p * p := by rwa [← hbr_len]
        have := hnd_each x hx'
        rwa [List.getD_eq_getElem _ _ hx] at this
      · rw [List.pairwise_iff_getElem]
        intro x₁ x₂ hx₁ hx₂ hlt v hv1 hv2
        have hx₁' : x₁ < p * p := by rwa [← hbr_len]
        have hx₂' : x₂ < p * p := by rwa [← hbr_len]
        have h1 : v ∈ M'.branchSet x₁ := by
          change v ∈ M'.branch.getD x₁ []; rwa [List.getD_eq_getElem _ _ hx₁]
        have h2 : v ∈ M'.branchSet x₂ := by
          change v ∈ M'.branch.getD x₂ []; rwa [List.getD_eq_getElem _ _ hx₂]
        exact Set.disjoint_left.mp (hdisj x₁ hx₁' x₂ hx₂' (Nat.ne_of_lt hlt)) h1 h2
    have hsub : M'.branch.flatten.toFinset ⊆ Finset.range G.n := by
      intro v hv
      rcases List.mem_flatten.mp (List.mem_toFinset.mp hv) with ⟨l, hl, hvl⟩
      rcases List.getElem_of_mem hl with ⟨x, hx, rfl⟩
      have hx' : x < p * p := by rwa [← hbr_len]
      have hvm : v ∈ M'.branchSet x := by
        change v ∈ M'.branch.getD x []; rwa [List.getD_eq_getElem _ _ hx]
      exact Finset.mem_range.mpr (hsub_lt x hx' v hvm)
    rw [← List.toFinset_card_of_nodup hflat_nd]
    exact (Finset.card_le_card hsub).trans (by simp)
  refine ⟨⟨hM.2.2.1 (q * q) (Nat.lt_succ_self _) u hu_mem, ⟨hbr_len, hedge_len, hsub_lt, ?_, hdisj, ?_⟩, ?_, ?_⟩,
    hnd_each, hflat_len⟩
  · -- Connectivity of each `M'.branchSet x`
    intro x hx
    let fx : Fin (p * p) := ⟨x, hx⟩
    have hconn_grid : G.IsConnectedSet {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y} := by
      have hMg := hMgrid.2.2.2.1 x hx
      obtain ⟨⟨y₀, hy₀⟩⟩ := hMg.nonempty
      have hy₀_lt := hMgrid.2.2.1 x hx y₀ hy₀
      obtain ⟨⟨v₀, hv₀⟩⟩ := (hM.2.2.2.1 y₀ (Nat.lt_succ_of_lt hy₀_lt)).nonempty
      refine { preconnected := ?_, nonempty := ⟨⟨v₀, ⟨y₀, hy₀, hv₀⟩⟩⟩ }
      intro ⟨a, ya, hya, hva⟩ ⟨b, yb, hyb, hvb⟩
      obtain ⟨w⟩ := hMg.preconnected ⟨ya, hya⟩ ⟨yb, hyb⟩
      have hlift : ∀ {s t : ↥(Mgrid.branchSet x)}
          (wk : ((grid q q).adj.induce (Mgrid.branchSet x)).Walk s t)
          {va vb : ℕ} (hva' : va ∈ M.branchSet s.1) (hvb' : vb ∈ M.branchSet t.1),
          (G.adj.induce {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y}).Reachable
            ⟨va, ⟨s.1, s.2, hva'⟩⟩ ⟨vb, ⟨t.1, t.2, hvb'⟩⟩ := by
        intro s t wk
        induction wk with
        | @nil u0 =>
          intro va vb hva' hvb'
          have hMc := hM.2.2.2.1 u0.1 (Nat.lt_succ_of_lt (hMgrid.2.2.1 x hx u0.1 u0.2))
          obtain ⟨w0⟩ := hMc.preconnected ⟨va, hva'⟩ ⟨vb, hvb'⟩
          let inc : G.adj.induce (M.branchSet u0.1) →g
              G.adj.induce {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y} :=
            ⟨fun z => ⟨z.1, ⟨u0.1, u0.2, z.2⟩⟩, fun hab => hab⟩
          exact ⟨w0.map inc⟩
        | @cons s₁ s₂ t hadj wk' ih =>
          intro va vb hva' hvb'
          obtain ⟨u₁, hu₁, u₂, hu₂, hGadj⟩ := hM_grid_adj hadj
          have hMc1 := hM.2.2.2.1 s₁.1 (Nat.lt_succ_of_lt (hMgrid.2.2.1 x hx s₁.1 s₁.2))
          obtain ⟨w1⟩ := hMc1.preconnected ⟨va, hva'⟩ ⟨u₁, hu₁⟩
          let inc1 : G.adj.induce (M.branchSet s₁.1) →g
              G.adj.induce {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y} :=
            ⟨fun z => ⟨z.1, ⟨s₁.1, s₁.2, z.2⟩⟩, fun hab => hab⟩
          have hr1 : (G.adj.induce {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y}).Reachable
              ⟨va, ⟨s₁.1, s₁.2, hva'⟩⟩ ⟨u₁, ⟨s₁.1, s₁.2, hu₁⟩⟩ := ⟨w1.map inc1⟩
          have hstep : (G.adj.induce {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y}).Adj
              ⟨u₁, ⟨s₁.1, s₁.2, hu₁⟩⟩ ⟨u₂, ⟨s₂.1, s₂.2, hu₂⟩⟩ := hGadj
          exact hr1.trans (SimpleGraph.Adj.reachable hstep |>.trans (ih hu₂ hvb'))
      exact hlift w hva hvb
    have hset_eq : M'.branchSet x =
        {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y} ∪
        ({v | v ∈ star fx} ∪ M.branchSet (cell fx).1) := by
      ext v
      rw [hmem_B fx v]
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | (h | h))
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl ⟨(cell fx).1, hcell_in fx, h⟩
    rw [hset_eq]
    obtain ⟨⟨v0, hv0⟩⟩ := (hM.2.2.2.1 (cell fx).1 (Nat.lt_succ_of_lt (cell fx).2)).nonempty
    let S1 : Set ℕ := {v | ∃ y ∈ Mgrid.branchSet x, v ∈ M.branchSet y}
    let S2 : Set ℕ := {v | v ∈ star fx} ∪ M.branchSet (cell fx).1
    have hv0_1 : v0 ∈ S1 := ⟨(cell fx).1, hcell_in fx, hv0⟩
    have hv0_2 : v0 ∈ S2 := Or.inr hv0
    refine { preconnected := ?_, nonempty := ⟨⟨v0, Or.inl hv0_1⟩⟩ }
    have hto0 : ∀ z : ↥(S1 ∪ S2), (G.adj.induce (S1 ∪ S2)).Reachable z ⟨v0, Or.inl hv0_1⟩ := by
      let f1 : G.adj.induce S1 →g G.adj.induce (S1 ∪ S2) := ⟨fun w => ⟨w.1, Or.inl w.2⟩, fun hab => hab⟩
      let f2 : G.adj.induce S2 →g G.adj.induce (S1 ∪ S2) := ⟨fun w => ⟨w.1, Or.inr w.2⟩, fun hab => hab⟩
      intro ⟨z, hz⟩
      rcases hz with hz1 | hz2
      · obtain ⟨wk⟩ := hconn_grid.preconnected ⟨z, hz1⟩ ⟨v0, hv0_1⟩
        exact ⟨wk.map f1⟩
      · obtain ⟨wk⟩ := (hstar_conn fx).preconnected ⟨z, hz2⟩ ⟨v0, hv0_2⟩
        exact ⟨wk.map f2⟩
    intro a b; exact (hto0 a).trans (hto0 b).symm
  · -- Joining edges of `M'`
    intro j
    obtain ⟨hmG, aG, haG, bG, hbG, hjnG⟩ := hMgrid.2.2.2.2.2 j
    wr_set eG := Mgrid.edge.getD j.1 0
    have hMe : M'.edge.getD j.1 0 = M.edge.getD eG 0 := by
      have hj' : j.1 < Mgrid.edge.length := by rw [hMgrid.2.1]; exact j.2
      change (Mgrid.edge.map fun e => M.edge.getD e 0).getD j.1 0 = M.edge.getD eG 0
      rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map]
      dsimp only [eG]
      rw [List.getD_eq_getElem _ _ hj']
    obtain ⟨hltA, hAe⟩ := apexGrid_edges_grid hmG
    obtain ⟨hm, va, hva, vb, hvb, hjn⟩ := hM.2.2.2.2.2 ⟨eG, hltA⟩
    rw [hAe] at hva hvb
    have hvP := grid_isValid p p ((grid p p).edge j) (List.getElem_mem j.2)
    have hMe' : (explicitTopApexModel p M Mgrid star).edge.getD j.1 0 = M.edge.getD eG 0 := hMe
    refine ⟨by rw [hMe']; exact hm, ?_⟩
    rcases hjnG with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
    · refine ⟨va, (hmem_B ⟨_, hvP.1⟩ va).mpr (Or.inl ⟨aG, haG, ha1 ▸ hva⟩),
              vb, (hmem_B ⟨_, hvP.2⟩ vb).mpr (Or.inl ⟨bG, hbG, hb2 ▸ hvb⟩), ?_⟩
      simpa only [hMe'] using hjn
    · have hjn' : Joins (G.edge ⟨M.edge.getD eG 0, hm⟩) vb va := Or.symm hjn
      refine ⟨vb, (hmem_B ⟨_, hvP.1⟩ vb).mpr (Or.inl ⟨aG, haG, hb1 ▸ hvb⟩),
              va, (hmem_B ⟨_, hvP.2⟩ va).mpr (Or.inl ⟨bG, hbG, ha2 ▸ hva⟩), ?_⟩
      simpa only [hMe'] using hjn'
  · -- `u ∉ M'.branchSet x`
    intro x hx hu_in
    rcases (hmem_B ⟨x, hx⟩ u).mp hu_in with ⟨y, hy, huy⟩ | hus
    · have hy_lt := hMgrid.2.2.1 x hx y hy
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 y (Nat.lt_succ_of_lt hy_lt) (q * q) (Nat.lt_succ_self _)
        (Nat.ne_of_lt hy_lt)) huy hu_mem
    · exact (hstar_sub ⟨x, hx⟩ u hus).2 rfl
  · -- `u` is adjacent to every `M'.branchSet x`
    intro x hx
    obtain ⟨v, hv, hadj⟩ := hstar_uadj ⟨x, hx⟩
    refine ⟨v, (hmem_B ⟨x, hx⟩ v).mpr ?_, hadj⟩
    rcases hv with hvs | hvc
    · exact Or.inr hvs
    · exact Or.inl ⟨(cell ⟨x, hx⟩).1, hcell_in ⟨x, hx⟩, hvc⟩

/-- Output-length bound for `IsApexGridOutput`: `1 + 1 + (1 + p^2 + n) + (1 + 2 * p * (p - 1))`. -/
def apexGridOutCap (p n : ℕ) : ℕ := n + 3 * p * p + 10

lemma explicitTopApexModel_encode_le {p : ℕ} {G : Graph} {M Mgrid : MinorModel}
    {star : Fin (p * p) → List ℕ}
    (hbr_len : (explicitTopApexModel p M Mgrid star).branch.length = p * p)
    (hedge_len : (explicitTopApexModel p M Mgrid star).edge.length = (grid p p).m)
    (hflat_le : (explicitTopApexModel p M Mgrid star).branch.flatten.length ≤ G.n) :
    (1 :: 0 :: (explicitTopApexModel p M Mgrid star).encode).length ≤ apexGridOutCap p G.n := by
  have henc_len : ∀ ls : List (List ℕ), (encLists ls).length = 1 + ls.length + ls.flatten.length := by
    intro ls
    simp only [encLists, List.length_cons, List.length_flatMap, List.length_flatten]
    have haux : ∀ m : List (List ℕ), (m.map fun l => (encList l).length).sum = m.length + (m.map List.length).sum := by
      intro m; induction m with
      | nil => simp
      | cons a t ih =>
        have h1 : (encList a).length = 1 + a.length := by simp [encList]; wr_omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, h1, ih]; wr_omega
    rw [haux]; wr_omega
  simp only [MinorModel.encode, List.length_cons, List.length_append, henc_len, encList, hbr_len,
    hedge_len, grid_m_eq, apexGridOutCap]
  have hpp : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have h3p : 3 * p * p = p * p + 2 * (p * p) := by ring
  wr_omega

/-- **Low-degree `K_h` certificate**: given a `RootedTree` `T₀` on `S_apex = (M.branch.getD (q*q) []).toFinset`
with parent edges in `G`, attachment vertices `attach : Fin (agNumY h p) → ℕ` in `S_apex` adjacent
to `M.branchSet (agCellY h p idx)`, and the condition that in the pruned tree `T = T_ext.pruneTo L`
every non-leaf vertex has `< agDeg p` children, then `(completeGraph h).HasMinor G`! -/
theorem completeGraph_minor_of_lowDeg_apexTree {h p : ℕ} {G : Graph} {M : MinorModel}
    (hh2 : 2 ≤ h) (_hp1 : 1 ≤ p)
    (hM : M.IsModel (apexGrid (apexGridOrder h p)) G)
    (T₀ : RootedTree)
    (hT₀_nodes : T₀.nodes = (M.branch.getD (apexGridOrder h p * apexGridOrder h p) []).toFinset)
    (hT₀_adj : ∀ v ∈ T₀.nodes, v ≠ T₀.root → G.adj.Adj v (T₀.par v))
    (attach : Fin (agNumY h p) → ℕ)
    (hattach_mem : ∀ idx, attach idx ∈ M.branchSet (apexGridOrder h p * apexGridOrder h p))
    (hattach_adj : ∀ idx, ∃ z ∈ M.branchSet (agCellY h p idx.1), G.adj.Adj (attach idx) z)
    (hlow : ∀ v ∈ T₀.nodes,
      ({c ∈ T₀.children v | ∃ idx : Fin (agNumY h p), T₀.isAnc c (attach idx)}).card +
      (Finset.univ.filter fun idx : Fin (agNumY h p) => attach idx = v).card < agDeg p) :
    (completeGraph h).HasMinor G := by
  classical
  wr_set q := apexGridOrder h p
  wr_set d := agDeg p
  wr_set k := ktw18MatchingBound h
  wr_set side := agSide h p
  wr_set mgn := agMargin h p
  wr_set spc := agSpacing h
  have hmax_h : max 2 h = h := max_eq_right hh2
  have hk_eq : ktw18MatchingBound (max 2 h) = k := by rw [hmax_h]
  have hmgn_ge : ktw18Margin h ≤ mgn := by dsimp only [mgn, agMargin]; rw [hmax_h]; exact le_max_right _ _
  have hspc_eq : spc = ktw18Spacing h := by dsimp only [spc, agSpacing]; rw [hmax_h]
  have hside_sq : d * k ≤ agNumY h p := by rw [← hk_eq]; exact agSide_sq_ge h p
  let S_apex : Finset ℕ := (M.branch.getD (q * q) []).toFinset
  have hT₀_S : T₀.nodes = S_apex := hT₀_nodes
  have hS_apex_coe : (↑S_apex : Set ℕ) = M.branchSet (q * q) := by
    ext v; simp [S_apex, MinorModel.branchSet]
  have hS_apex_lt : ∀ v ∈ S_apex, v < G.n := fun v hv =>
    hM.2.2.1 (q * q) (Nat.lt_succ_self _) v (by rwa [← hS_apex_coe, Finset.mem_coe])
  let leafOf : Fin (agNumY h p) → ℕ := fun idx => G.n + idx.1
  have hleafOf_inj : Function.Injective leafOf := fun a b hEq => Fin.ext (by dsimp only [leafOf] at hEq; wr_omega)
  let L : Finset ℕ := Finset.univ.image leafOf
  have hL_card : L.card = agNumY h p := by
    rw [Finset.card_image_of_injective _ hleafOf_inj, Finset.card_univ, Fintype.card_fin]
  have hL_ge : ∀ x ∈ L, G.n ≤ x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩; dsimp only [leafOf]; wr_omega
  have hS_disj_L : Disjoint S_apex L := by
    rw [Finset.disjoint_left]; intro v hv hL; have := hS_apex_lt v hv; have := hL_ge v hL; wr_omega
  let T_ext : RootedTree := {
    nodes := S_apex ∪ L
    root := T₀.root
    par := fun v =>
      if h : G.n ≤ v ∧ v - G.n < agNumY h p then attach ⟨v - G.n, h.2⟩ else T₀.par v
    depth := fun v =>
      if h : G.n ≤ v ∧ v - G.n < agNumY h p then T₀.depth (attach ⟨v - G.n, h.2⟩) + 1 else T₀.depth v
    root_mem := Finset.mem_union_left _ (hT₀_S ▸ T₀.root_mem)
    par_mem := fun v hv hne => by
      split_ifs with hh
      · exact Finset.mem_union_left _ (by rw [← Finset.mem_coe, hS_apex_coe]; exact hattach_mem _)
      · have hvS : v ∈ S_apex := by
          rcases Finset.mem_union.mp hv with hvS | hvL
          · exact hvS
          · rcases Finset.mem_image.mp hvL with ⟨idx, _, rfl⟩
            exact (hh ⟨by dsimp only [leafOf]; wr_omega, by dsimp only [leafOf]; wr_omega⟩).elim
        exact Finset.mem_union_left _ (hT₀_S ▸ T₀.par_mem v (hT₀_S ▸ hvS) hne)
    depth_par := fun v hv hne => by
      split_ifs with hh hh2'
      · have hat_lt : attach ⟨v - G.n, hh.2⟩ < G.n :=
          hM.2.2.1 (q * q) (Nat.lt_succ_self _) _ (hattach_mem _)
        wr_omega
      · wr_omega
      · have hvS : v ∈ S_apex := by
          rcases Finset.mem_union.mp hv with hvS | hvL
          · exact hvS
          · rcases Finset.mem_image.mp hvL with ⟨idx, _, rfl⟩
            exact (hh ⟨by dsimp only [leafOf]; wr_omega, by dsimp only [leafOf]; wr_omega⟩).elim
        have hpS : T₀.par v ∈ S_apex := hT₀_S ▸ T₀.par_mem v (hT₀_S ▸ hvS) hne
        have hp_lt := hS_apex_lt _ hpS
        wr_omega
      · have hvS : v ∈ S_apex := by
          rcases Finset.mem_union.mp hv with hvS | hvL
          · exact hvS
          · rcases Finset.mem_image.mp hvL with ⟨idx, _, rfl⟩
            exact (hh ⟨by dsimp only [leafOf]; wr_omega, by dsimp only [leafOf]; wr_omega⟩).elim
        exact T₀.depth_par v (hT₀_S ▸ hvS) hne
  }
  have hL_ne : L.Nonempty := ⟨leafOf ⟨0, agNumY_pos h p⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hL_sub_ext : L ⊆ T_ext.nodes := Finset.subset_union_right
  let T := T_ext.pruneTo L hL_sub_ext hL_ne
  have hL_sub_T : L ⊆ T.nodes := fun x hx => by
    dsimp only [T, RootedTree.pruneTo]; rw [Finset.mem_filter]
    exact ⟨hL_sub_ext hx, ⟨x, Finset.mem_inter.mpr ⟨T_ext.self_mem_subtree (hL_sub_ext hx), hx⟩⟩⟩
  have hT_root_nL : T.root ∉ L := fun hL => by
    have h1 := hS_apex_lt T₀.root (hT₀_S ▸ T₀.root_mem)
    have h2 := hL_ge T₀.root hL; wr_omega
  have hT_nonleaf_in_S : ∀ v ∈ T.nodes, v ∉ L → v ∈ S_apex := fun v hv hvL =>
    (Finset.mem_union.mp (Finset.mem_filter.mp hv).1).resolve_right hvL
  have hT_par_S : ∀ v ∈ S_apex, T_ext.par v = T₀.par v := fun v hv => by
    have hv_lt := hS_apex_lt v hv
    dsimp only [T_ext]; split_ifs with hh <;> [wr_omega; rfl]
  have hT_leaf_par : ∀ idx : Fin (agNumY h p), T.par (leafOf idx) = attach idx := fun idx => by
    change T_ext.par (G.n + idx.1) = attach idx
    dsimp only [T_ext]; split_ifs with hh
    · congr 1; exact Fin.ext (by show G.n + idx.1 - G.n = idx.1; wr_omega)
    · exfalso; exact hh ⟨by wr_omega, by wr_omega⟩
  have hT_leaf : ∀ x ∈ L, T.children x = ∅ := by
    intro x hx
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hc_par : T.par c = x := ((T.mem_children_iff).mp hc).2.2
    have hc_ext : c ∈ S_apex ∪ L := (Finset.mem_filter.mp ((T.mem_children_iff).mp hc).1).1
    have hpar_S : T.par c ∈ S_apex := by
      rcases Finset.mem_union.mp hc_ext with hcS | hcL
      · change T_ext.par c ∈ S_apex; rw [hT_par_S c hcS]
        exact hT₀_S ▸ T₀.par_mem c (hT₀_S ▸ hcS) ((T.mem_children_iff).mp hc).2.1
      · rcases Finset.mem_image.mp hcL with ⟨idx, _, rfl⟩
        rw [hT_leaf_par idx, ← Finset.mem_coe, hS_apex_coe]; exact hattach_mem idx
    rw [hc_par] at hpar_S
    exact Finset.disjoint_left.mp hS_disj_L hpar_S hx
  have hT_par_edge : ∀ v ∈ T.nodes, v ∉ L → v ≠ T.root → G.adj.Adj v (T.par v) := by
    intro v hv hvL hne
    have hvS := hT_nonleaf_in_S v hv hvL
    change G.adj.Adj v (T_ext.par v)
    rw [hT_par_S v hvS]
    exact hT₀_adj v (hT₀_S ▸ hvS) hne
  -- Bridge: `T_ext.isAnc c (leafOf idx)` for `c ∈ S_apex` implies `T₀.isAnc c (attach idx)`!
  have hisAnc_T0_of_ext : ∀ {a b : ℕ}, b ∈ S_apex → T_ext.isAnc a b → T₀.isAnc a b := by
    intro a b hb hanc
    have hgo : ∀ (fuel : ℕ) (x : ℕ), x ∈ S_apex → T_ext.depth x ≤ fuel →
        T_ext.isAncFuel fuel a x → T₀.isAnc a x := by
      intro fuel; induction fuel with
      | zero =>
        intro x hx _ hf
        rcases hf with rfl; exact T₀.isAnc_refl _
      | succ n ih =>
        intro x hx hd hf
        rcases hf with rfl | ⟨hne, hp⟩
        · exact T₀.isAnc_refl _
        · have hpS : T_ext.par x ∈ S_apex := by
            rw [hT_par_S x hx]; exact hT₀_S ▸ T₀.par_mem x (hT₀_S ▸ hx) hne
          have hdp : T_ext.depth (T_ext.par x) < T_ext.depth x :=
            T_ext.depth_par x (Finset.mem_union_left _ hx) hne
          have hrec := ih (T_ext.par x) hpS (by wr_omega) hp
          rw [hT_par_S x hx] at hrec
          exact T₀.isAnc_of_isAnc_par (hT₀_S ▸ hx) hne hrec
    exact hgo (T_ext.depth b) b hb (le_refl _) hanc
  -- Prove `(T.children v).card ≤ d` for every `v ∈ T.nodes \ L` from `hlow`!
  have hdeg : ∀ v ∈ T.nodes, v ∉ L → (T.children v).card ≤ d := by
    intro v hv hvL
    have hvS := hT_nonleaf_in_S v hv hvL
    let A := {c ∈ T₀.children v | ∃ idx : Fin (agNumY h p), T₀.isAnc c (attach idx)}
    let B := (Finset.univ.filter fun idx : Fin (agNumY h p) => attach idx = v).image leafOf
    have hsub : T.children v ⊆ A ∪ B := by
      intro c hc
      obtain ⟨hcT, hcne, hcpar⟩ := (T.mem_children_iff).mp hc
      have hc_ext : c ∈ S_apex ∪ L := (Finset.mem_filter.mp hcT).1
      rcases Finset.mem_union.mp hc_ext with hcS | hcL
      · apply Finset.mem_union_left
        rw [Finset.mem_filter]
        have hcpar0 : T₀.par c = v := by
          change T_ext.par c = v at hcpar; rwa [hT_par_S c hcS] at hcpar
        refine ⟨(T₀.mem_children_iff).mpr ⟨hT₀_S ▸ hcS, hcne, hcpar0⟩, ?_⟩
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hcT).2
        have hx_sub := (Finset.mem_inter.mp hx).1
        have hx_L := (Finset.mem_inter.mp hx).2
        rcases Finset.mem_image.mp hx_L with ⟨idx, _, rfl⟩
        refine ⟨idx, ?_⟩
        have hanc_leaf : T_ext.isAnc c (leafOf idx) := ((T_ext.mem_subtree_iff).mp hx_sub).2
        have hne_cl : c ≠ leafOf idx := fun h => by
          have := hS_apex_lt c hcS; have := hL_ge (leafOf idx) hx_L; wr_omega
        have hstep := (T_ext.isAnc_iff_eq_or_par (hL_sub_ext hx_L)).mp hanc_leaf
        rcases hstep with heq | ⟨_, hanc_par⟩
        · exact (hne_cl heq).elim
        · have hpeq : T_ext.par (leafOf idx) = attach idx := hT_leaf_par idx
          rw [hpeq] at hanc_par
          exact hisAnc_T0_of_ext (by rw [← Finset.mem_coe, hS_apex_coe]; exact hattach_mem idx) hanc_par
      · apply Finset.mem_union_right
        rcases Finset.mem_image.mp hcL with ⟨idx, _, rfl⟩
        refine Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [← hT_leaf_par idx]; exact hcpar
    have hcard_le : (T.children v).card ≤ A.card + B.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    have hB_card : B.card = (Finset.univ.filter fun idx : Fin (agNumY h p) => attach idx = v).card :=
      Finset.card_image_of_injective _ hleafOf_inj
    have hlt := hlow v (hT₀_S ▸ hvS)
    dsimp only [A, d] at hcard_le hlt ⊢
    wr_omega
  -- Now run the EXACT low-degree conclusion (`kps_claim_5_9` + `ktw18_lemma_4_3` + `gridPlusMatching_minor_of_apexModel`)!
  obtain ⟨P, a, b, hP_path, hP_disj⟩ :=
    RootedTree.kps_claim_5_9 d (agDeg_ge_two p) T.nodes.card T L rfl hL_sub_T hT_root_nL hT_leaf hdeg
  have hk_le : k ≤ L.card / d := by
    rw [hL_card]
    exact (Nat.le_div_iff_mul_le (by have := agDeg_ge_two p; wr_omega)).mpr (by rw [Nat.mul_comm]; exact hside_sq)
  have hidxA_ex : ∀ m : Fin k, ∃ idx : Fin (agNumY h p), a ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩ = leafOf idx := by
    intro m; rcases Finset.mem_image.mp (hP_path ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩).1 with ⟨idx, _, hEq⟩
    exact ⟨idx, hEq.symm⟩
  have hidxB_ex : ∀ m : Fin k, ∃ idx : Fin (agNumY h p), b ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩ = leafOf idx := by
    intro m; rcases Finset.mem_image.mp (hP_path ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩).2.1 with ⟨idx, _, hEq⟩
    exact ⟨idx, hEq.symm⟩
  choose idxA hidxA using hidxA_ex
  choose idxB hidxB using hidxB_ex
  let midP : Fin k → List ℕ := fun m => (P ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩).tail.dropLast
  let cellY : Fin (agNumY h p) → Fin (q * q) := fun idx => ⟨agCellY h p idx.1, agCellY_lt idx.2⟩
  have hcellY_inj : Function.Injective cellY := fun i₁ i₂ h => Fin.ext (agCellY_inj i₁.2 i₂.2 (congrArg Fin.val h))
  have hmid_props : ∀ m : Fin k,
      (∀ w ∈ midP m, w ∈ M.branchSet (q * q)) ∧
      G.IsConnectedSet ({v | v ∈ midP m} ∪ M.branchSet (cellY (idxA m)).1) ∧
      (∃ v ∈ {v | v ∈ midP m} ∪ M.branchSet (cellY (idxA m)).1,
        ∃ z ∈ M.branchSet (cellY (idxB m)).1, G.adj.Adj v z) := by
    intro m
    let mf : Fin (L.card / d) := ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩
    rcases hP_path mf with ⟨haL, hbL, hab_ne, hne, hhd, htl, hmem, hint, hstep⟩
    have hlen_ge3 : 3 ≤ (P mf).length := by
      by_contra hlt
      have hge2 : 2 ≤ (P mf).length := by
        cases hPe : P mf with
        | nil => exact (hne hPe).elim
        | cons x xs =>
          cases xs with
          | nil => rw [hPe] at hhd htl; simp at hhd htl; exact (hab_ne (hhd.symm.trans htl)).elim
          | cons _ _ => simp
      have hlen2 : (P mf).length = 2 := by wr_omega
      have hst0 := hstep 0 (by wr_omega)
      have h0 : (P mf)[0]'(by wr_omega) = a mf := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hhd; exact Option.some.inj hhd
      have h1 : (P mf)[1]'(by wr_omega) = b mf := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at htl
        simpa [hlen2] using Option.some.inj htl
      rw [h0, h1] at hst0
      rcases hst0 with ⟨hne1, hpar1⟩ | ⟨hne2, hpar2⟩
      · have hc : a mf ∈ T.children (b mf) := (T.mem_children_iff).mpr ⟨hL_sub_T haL, hne1, hpar1⟩
        rw [hT_leaf (b mf) hbL] at hc; exact Finset.notMem_empty _ hc
      · have hc : b mf ∈ T.children (a mf) := (T.mem_children_iff).mpr ⟨hL_sub_T hbL, hne2, hpar2⟩
        rw [hT_leaf (a mf) haL] at hc; exact Finset.notMem_empty _ hc
    have hmid_len : (midP m).length = (P mf).length - 2 := by
      dsimp only [midP, mf]; rw [List.length_dropLast, List.length_tail]; wr_omega
    have hmid_get : ∀ (j : ℕ) (hj : j < (midP m).length),
        (midP m)[j]'hj = (P mf)[j + 1]'(by wr_omega) := fun j hj => by
      dsimp only [midP, mf]; rw [List.getElem_dropLast, List.getElem_tail]
    have hmid_nL : ∀ w ∈ midP m, w ∈ T.nodes ∧ w ∉ L := by
      intro w hw; rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
      rw [hmid_get j hj]
      exact ⟨hmem _ (List.getElem_mem _), hint (j + 1) (by wr_omega) (by wr_omega) (by wr_omega)⟩
    have hmid_in_apex : ∀ w ∈ midP m, w ∈ M.branchSet (q * q) := by
      intro w hw; have ⟨hwT, hwnL⟩ := hmid_nL w hw
      have hwS := hT_nonleaf_in_S w hwT hwnL; rwa [← Finset.mem_coe, hS_apex_coe] at hwS
    have hmid_ne : midP m ≠ [] := fun hnil => by
      have hlen0 : (midP m).length = 0 := by rw [hnil]; rfl
      wr_omega
    have hmid_conn : G.IsConnectedSet {v | v ∈ midP m} := by
      apply isConnectedSet_of_chain hmid_ne
      intro j hj
      rw [hmid_get j (by wr_omega), hmid_get (j + 1) hj]
      have hst := hstep (j + 1) (by wr_omega)
      have h1T := hmem _ (List.getElem_mem (by wr_omega : j + 1 < (P mf).length))
      have h2T := hmem _ (List.getElem_mem (by wr_omega : j + 2 < (P mf).length))
      have h1nL := hint (j + 1) (by wr_omega) (by wr_omega) (by wr_omega)
      have h2nL := hint (j + 2) (by wr_omega) (by wr_omega) (by wr_omega)
      rcases hst with ⟨hne1, hpar1⟩ | ⟨hne2, hpar2⟩
      · exact hpar1 ▸ hT_par_edge _ h1T h1nL hne1
      · have hadj := hT_par_edge _ h2T h2nL hne2
        have hadj' : G.adj.Adj ((P mf)[j + 1 + 1]'(by wr_omega)) ((P mf)[j + 1]'(by wr_omega)) :=
          hpar2 ▸ hadj
        exact hadj'.symm
    have hmid_first : (midP m)[0]'(by wr_omega) = attach (idxA m) := by
      rw [hmid_get 0 (by wr_omega)]
      have hst0 := hstep 0 (by wr_omega)
      have h0 : (P mf)[0]'(by wr_omega) = a mf := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at hhd; exact Option.some.inj hhd
      rw [h0] at hst0
      rcases hst0 with ⟨_, hpar⟩ | ⟨hne2, hpar2⟩
      · rw [← hpar, hidxA m, hT_leaf_par]
      · have hc : (P mf)[1]'(by wr_omega) ∈ T.children (a mf) :=
          (T.mem_children_iff).mpr ⟨hmem _ (List.getElem_mem _), hne2, hpar2⟩
        rw [hT_leaf _ haL] at hc; exact (Finset.notMem_empty _ hc).elim
    have hmid_last : (midP m)[(midP m).length - 1]'(by wr_omega) = attach (idxB m) := by
      rw [hmid_get ((midP m).length - 1) (by wr_omega)]
      have heq_idx : (P mf)[(midP m).length - 1 + 1]'(by wr_omega) = (P mf)[(P mf).length - 2]'(by wr_omega) := by
        congr 1; wr_omega
      rw [heq_idx]
      have hstL := hstep ((P mf).length - 2) (by wr_omega)
      have hL_eq : (P mf)[(P mf).length - 2 + 1]'(by wr_omega) = b mf := by
        have h1 : (P mf)[(P mf).length - 2 + 1]'(by wr_omega) = (P mf)[(P mf).length - 1]'(by wr_omega) := by
          congr 1; wr_omega
        rw [h1]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)] at htl
        exact Option.some.inj htl
      rw [hL_eq] at hstL
      rcases hstL with ⟨hne1, hpar1⟩ | ⟨_, hpar2⟩
      · have hc : (P mf)[(P mf).length - 2]'(by wr_omega) ∈ T.children (b mf) :=
          (T.mem_children_iff).mpr ⟨hmem _ (List.getElem_mem _), hne1, hpar1⟩
        rw [hT_leaf _ hbL] at hc; exact (Finset.notMem_empty _ hc).elim
      · rw [← hpar2, hidxB m, hT_leaf_par]
    obtain ⟨zA, hzA_mem, hzA_adj⟩ := hattach_adj (idxA m)
    obtain ⟨zB, hzB_mem, hzB_adj⟩ := hattach_adj (idxB m)
    refine ⟨hmid_in_apex, ?_, ?_⟩
    · exact isConnectedSet_union_of_adj hmid_conn
        (hM.2.2.2.1 (cellY (idxA m)).1 (Nat.lt_succ_of_lt (cellY (idxA m)).2))
        (a := attach (idxA m)) (by rw [← hmid_first]; exact List.getElem_mem _)
        (b := zA) hzA_mem hzA_adj
    · exact ⟨attach (idxB m), Or.inl (by rw [← hmid_last]; exact List.getElem_mem _), zB, hzB_mem, hzB_adj⟩
  have hA_in_P : ∀ m : Fin k, leafOf (idxA m) ∈ P ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩ := fun m => by
    rw [← hidxA m]; exact List.mem_of_head? (hP_path _).2.2.2.2.1
  have hB_in_P : ∀ m : Fin k, leafOf (idxB m) ∈ P ⟨m.1, lt_of_lt_of_le m.2 hk_le⟩ := fun m => by
    rw [← hidxB m]; exact List.mem_of_getLast? (hP_path _).2.2.2.2.2.1
  have hAB_ne : ∀ m₁ m₂ : Fin k, idxA m₁ ≠ idxB m₂ := by
    intro m₁ m₂ hEq
    by_cases hm : m₁ = m₂
    · subst hm; have := (hP_path ⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩).2.2.1
      rw [hidxA m₁, hidxB m₁, hEq] at this; exact this rfl
    · exact hP_disj ⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩ ⟨m₂.1, lt_of_lt_of_le m₂.2 hk_le⟩
        (fun h => hm (Fin.ext (Fin.mk.inj h))) (leafOf (idxA m₁)) (hA_in_P m₁) (hEq ▸ hB_in_P m₂)
  have hAA_inj : Function.Injective idxA := fun m₁ m₂ hEq => by
    by_contra hne
    exact hP_disj ⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩ ⟨m₂.1, lt_of_lt_of_le m₂.2 hk_le⟩
      (fun h => hne (Fin.ext (Fin.mk.inj h))) (leafOf (idxA m₁)) (hA_in_P m₁) (hEq ▸ hA_in_P m₂)
  have hBB_inj : Function.Injective idxB := fun m₁ m₂ hEq => by
    by_contra hne
    exact hP_disj ⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩ ⟨m₂.1, lt_of_lt_of_le m₂.2 hk_le⟩
      (fun h => hne (Fin.ext (Fin.mk.inj h))) (leafOf (idxB m₁)) (hB_in_P m₁) (hEq ▸ hB_in_P m₂)
  have hmid_disj : ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → ∀ w, w ∈ midP m₁ → w ∉ midP m₂ := by
    intro m₁ m₂ hne w hw₁ hw₂
    exact hP_disj ⟨m₁.1, lt_of_lt_of_le m₁.2 hk_le⟩ ⟨m₂.1, lt_of_lt_of_le m₂.2 hk_le⟩
      (fun h => hne (Fin.ext (Fin.mk.inj h))) w
      (List.mem_of_mem_tail (List.mem_of_mem_dropLast hw₁))
      (List.mem_of_mem_tail (List.mem_of_mem_dropLast hw₂))
  let H_match : Graph := {
    n := q * q
    edges := (grid q q).edges ++ (List.finRange k).map (fun m => ((cellY (idxA m)).1, (cellY (idxB m)).1))
  }
  have hH_val : H_match.IsValid := by
    intro e he
    simp only [H_match, List.mem_append, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with hg | ⟨m, rfl⟩
    · exact grid_isValid q q e hg
    · exact ⟨(cellY (idxA m)).2, (cellY (idxB m)).2⟩
  have hKh_H : (completeGraph h).HasMinor H_match :=
    ktw18_lemma_4_3 hh2 (le_refl k) (R := q) (C := q) rfl
      (fun u v ⟨hne, e, he, hjoins⟩ => ⟨hne, e, List.mem_append_left _ he, hjoins⟩)
      (fun m => agCoordY h p (idxA m).1) (fun m => agCoordY h p (idxB m).1)
      (fun m => by have := agCoordY_box (idxA m).2; wr_omega)
      (fun m => by have := agCoordY_box (idxB m).2; wr_omega)
      (fun m₁ m₂ => by rw [← hspc_eq]; exact agCoordY_sep (idxA m₁).2 (idxB m₂).2 (fun h => hAB_ne m₁ m₂ (Fin.ext h)))
      (fun m₁ m₂ hne => by rw [← hspc_eq]; exact agCoordY_sep (idxA m₁).2 (idxA m₂).2 (fun h => hne (hAA_inj (Fin.ext h))))
      (fun m₁ m₂ hne => by rw [← hspc_eq]; exact agCoordY_sep (idxB m₁).2 (idxB m₂).2 (fun h => hne (hBB_inj (Fin.ext h))))
      (fun m => ⟨fun hEq => hAB_ne m m (hcellY_inj (Fin.ext hEq)),
        ((cellY (idxA m)).1, (cellY (idxB m)).1),
        by simp only [H_match, List.mem_append, List.mem_map, List.mem_finRange, true_and]; exact Or.inr ⟨m, rfl⟩,
        Or.inl ⟨rfl, rfl⟩⟩)
  have hH_G : H_match.HasMinor G :=
    gridPlusMatching_minor_of_apexModel hM (fun m => cellY (idxA m)) (fun m => cellY (idxB m))
      (hcellY_inj.comp hAA_inj) midP (fun m => (hmid_props m).1)
      (fun m => (hmid_props m).2.1) (fun m => (hmid_props m).2.2) hmid_disj
  have hKh_nl : ∀ e ∈ (completeGraph h).edges, e.1 ≠ e.2 := by
    intro e he
    simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    rcases he with ⟨a, _, b, _, hopt⟩
    split_ifs at hopt with hab
    simp only [Option.some.injEq] at hopt; subst hopt; wr_omega
  exact hasMinor_trans (completeGraph_isValid h) hKh_nl hH_val hKh_H hH_G

/-! ## Section 5: Word-RAM specification for `[KPS, Lemma 5.7]` -/

/-- Valid output of the `[KPS, Lemma 5.7]` Word-RAM algorithm:
either `[0]` certifying `(completeGraph h).HasMinor G`,
or `1 :: u :: M'.encode` certifying an explicit top-apex grid `IsTopApexGrid G p u M'`. -/
def IsApexGridOutput (h p : ℕ) (G : Graph) (out : List ℕ) : Prop :=
  (out = [0] ∧ (completeGraph h).HasMinor G) ∨
  (∃ u M', IsTopApexGrid G p u M' ∧ out = 1 :: u :: M'.encode)

/-- Named input for the `[KPS, Lemma 5.7]` Word-RAM algorithm: parameters `(h, p)`, valid graph `G`,
`apexGrid (apexGridOrder h p)`-minor model `M`, and trailing free-heap size `r`. -/
structure ApexGridInput where
  h : ℕ
  p : ℕ
  G : Graph
  M : MinorModel
  r : ℕ

/-- Computable scratch space bound (in words) for `apexGridMod`: linear in `G.n + G.m + 1`. -/
def apexGridWorkSpace (h p n m : ℕ) : ℕ :=
  let q := apexGridOrder h p
  let numY := agNumY h p
  let p4 := p ^ 4
  let p2 := p * p
  -- incG: (n + 1) + 2m + 2m
  -- inApex(n), bfsOrd(n), par(n), depth(n), vis(n)
  -- leafDeg(n), childHas(n), hasLeaf(n), repLeaf(n)
  -- attach(numY), coordR(numY), coordC(numY)
  -- starLeaf(p4), starChild(p4), rowWho(q), rowCnt(q), colWho(q), selIdx(p2), selRows(p2), meta(4)
  (10 * n + 4 * m + 1) + (3 * numY + 2 * p4 + 3 * q + 2 * p2 + 20)

/-- Computable linear-time/space factor `C(h, p)` for `apexGridMod` (`O_{h, p}(G.size + 1)`). -/
def apexGridTimeConst (h p : ℕ) : ℕ :=
  let q := apexGridOrder h p
  let numY := agNumY h p
  200 * q * q + 200 * numY + 200 * (p ^ 4) + 2000

/-- Computable time/space budget for runtime evaluation of `apexGridOrder h p`. -/
def apexGridOrderCost (h p : ℕ) : ℕ :=
  4 * agNumY h p + 2 * apexGridOrder h p * apexGridOrder h p + 40 * agSide h p + 350

/-- Word-RAM specification of the runtime evaluator for `apexGridOrder h p`:
given `[h, p, hp]`, writes `apexGridOrder h p` at `hp`, uses `[hp + 1, v)` with
`hp + 1 ≤ v ≤ hp + T_q (h, p)`, preserves `Assn.free v r`, and returns `v`. -/
def apexGridOrderSpec (w : ℕ) (T_q : ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (h, p, r) args => ⨆ hp : ℕ,
    ⌜args = [h, p, hp] ∧ hp + T_q (h, p) + r < 2 ^ w⌝ *
    Assn.free hp (T_q (h, p) + r) * $ (T_q (h, p) : ℤ)
  post := fun (h, p, r) args v => ⨆ hp : ℕ,
    ⌜args = [h, p, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_q (h, p)⌝ *
    (hp ↦ apexGridOrder h p) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

/-- Word-RAM specification for `[KPS, Lemma 5.7]` at machine word size `w` with computable
linear-time/space factor `C : ℕ × ℕ → ℕ` (used as `C (h, p) * (G.size + 1)`).

The parameters `(h, p)` are passed at run time. Given valid `G`, an
`apexGrid (apexGridOrder h p)`-minor model `M` in `G` (with duplicate-free branch lists), and a
bump-allocator heap pointer `hp`, the entry procedure writes a 2-word header `(outPtr, out.length)`
at `hp, hp + 1`, writes a valid `IsApexGridOutput h p G out` at `outPtr` inside `[hp + 2, v)`,
preserves `Assn.free v r`, and returns `v ≤ hp + C (h, p) * (G.size + 1)`. -/
def apexGridSpec (w : ℕ) (C : ℕ × ℕ → ℕ) : Spec ApexGridInput where
  pre := fun inp args =>
    let q := apexGridOrder inp.h inp.p
    let bud := C (inp.h, inp.p) * (inp.G.size + 1)
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (hp : ℕ),
    ⌜args = [inp.h, inp.p, gAddr, brOff, brVerts, clEdges, hp] ∧
      inp.G.IsValid ∧
      inp.M.IsModel (apexGrid q) inp.G ∧
      (∀ y < q * q + 1, (inp.M.branch.getD y []).Nodup) ∧
      gAddr + inp.G.encode.length < 2 ^ w ∧
      brOff + (q * q + 2) < 2 ^ w ∧
      brVerts + inp.G.n + 1 < 2 ^ w ∧
      clEdges + (apexGrid q).m + 1 < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list gAddr inp.G.encode *
    minorModelAssn brOff brVerts clEdges (q * q + 1) inp.M *
    Assn.free hp (bud + inp.r) * $ (bud : ℤ)
  post := fun inp args v =>
    let q := apexGridOrder inp.h inp.p
    let bud := C (inp.h, inp.p) * (inp.G.size + 1)
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (hp : ℕ)
      (outPtr : ℕ) (out : List ℕ),
    ⌜args = [inp.h, inp.p, gAddr, brOff, brVerts, clEdges, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + bud ∧
      IsApexGridOutput inp.h inp.p inp.G out⌝ *
    Assn.list gAddr inp.G.encode *
    minorModelAssn brOff brVerts clEdges (q * q + 1) inp.M *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v inp.r

/-- **Module contract of `[KPS, Lemma 5.7]`** (`arXiv:2404.03958v1`, pp. 39–41; used in the
rows-or-clique step of Lemma 14.1):

There are one deterministic `Module String` `mod` (independent of `h` and `p`), a computable
linear-time/space factor `C : ℕ × ℕ → ℕ`, and a computable evaluation budget `T_q : ℕ × ℕ → ℕ`
such that in every program placing `mod` and at every word size `w`:
1. `entry` meets `apexGridSpec w C` (computing either `[0]` certifying `K_h ≤_m G` or
   `1 :: u :: M'.encode` certifying an explicit top-apex grid `IsTopApexGrid G p u M'`, in
   time and space `C (h, p) * (G.size + 1)`), and
2. `orderEntry` meets `apexGridOrderSpec w T_q` (computing `apexGridOrder h p` at run time). -/
def ApexGridContract : Prop :=
  ∃ (C T_q : ℕ × ℕ → ℕ),
    Computable C ∧ Computable T_q ∧
    ∃ (mod : Module String) (entry orderEntry : String),
      mod.NoRand ∧ mod.names.Nodup ∧
      entry ∈ mod.names ∧ orderEntry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx entry) (apexGridSpec w C) ∧
        Meets w prog (idx orderEntry) (apexGridOrderSpec w T_q)

end

end MinorDecomp
