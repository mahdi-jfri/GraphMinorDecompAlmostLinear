module

public import MinorDecomp.Rim.Defs
public import MinorDecomp.Rim.MsoHelpers
public import MinorDecomp.Rim.PlanarOps
public import MinorDecomp.Rim.CyclePeel
public import MinorDecomp.Rim.GridBag
public import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Bridge.Wagner
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Claims 9.C and 9.D: Square-grid MSO₂ query, pocket lifting, and concentric perimeters

This file formalizes Section 9, Subsection "A grid perimeter and a safe centre" of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Simple quotient `Q = F / U` with suffix marker `y = F.n`** (`suffixQuotient`,
   `suffixQuotientLabelled`): contracts `U ⊆ V(F)` to a single vertex `y = F.n` with
   label `1` (leaving vertices of `U` as isolated vertices so original vertex IDs `< F.n` outside
   `U` are preserved identically) and keeps simple edges.
2. **Concentric square perimeters** (`hParam p = 8p² + 2p + 5`, `gridCenterRow p = 4p² + p + 2`,
   `ringVert`, `PhysicalPerimeter`, `exists_physicalPerimeter`).
3. **Claim 9.C (`squareGridQuery`, `squareGridQuery_sat_iff`, `lift_pocket_to_residual`):** the
   fixed MSO₂ query (`Mso.Formula 2 1 0 0 1 0`) selecting an `h × h` grid minor model, a perimeter
   cycle in the original graph `L`, the centre component `B` of `Q - V(L)` avoiding `y`, excluding
   `K_5` and `K_{3,3}` minors from `Q[B ∪ V(L)]` (equivalent to planarity by `wagnerStatement`), and
   reporting a centre-branch vertex `x`; plus lifting of the pocket `B` and all strictly inner
   branches back to `F`.
4. **Claim 9.D (`concentric_perimeters_separate`):** in every plane drawing of
   (any supergraph of) the pocket `P_pkt = G[B ∪ V(L)]`, the outer perimeter `L` and the centre
   branch lie on opposite sides of every intermediate concentric perimeter `K_r`
   (`1 ≤ r ≤ 4p² + p + 1`).
-/

namespace MinorDecomp

/-! ## Part 1: Simple quotient `Q = F / U` with suffix marker `y = F.n` -/

@[expose] public section

/-- Simple quotient graph `Q = F / U` (Section 9): vertex `F.n` is the suffix marker `y`
representing the contracted set `U`, vertices in `Finset.range F.n \ U` retain their original IDs,
vertices in `U` remain as isolated placeholders, and edges are deduplicated simple pairs `(a, b)`
with `a < b`. -/
noncomputable def suffixQuotient (F : Graph) (U : Finset ℕ) : Graph := by
  classical
  exact
    { n := F.n + 1
      edges :=
        (List.range (F.n + 1)).flatMap fun a =>
          (List.range (F.n + 1)).filterMap fun b =>
            if a < b ∧
              ((b < F.n ∧ a ∉ U ∧ b ∉ U ∧ F.adj.Adj a b) ∨
               (b = F.n ∧ a ∉ U ∧ ∃ u ∈ U, F.adj.Adj a u))
            then some (a, b) else none }

/-- The `(2, 1)`-labelled graph of `suffixQuotient F U`: vertex label `1` marks the suffix vertex
`y = F.n`, label `0` marks all other vertices, and all edges carry label `0`. -/
noncomputable def suffixQuotientLabelled (F : Graph) (U : Finset ℕ) : Mso.LabelledGraph where
  graph := suffixQuotient F U
  vLabel := List.ofFn fun v : Fin (F.n + 1) => if v.1 = F.n then 1 else 0
  eLabel := List.replicate (suffixQuotient F U).m 0

/-- Parameter `h = 8p² + 2p + 5` of the square-grid query (Section 9). -/
def hParam (p : ℕ) : ℕ := 8 * p * p + 2 * p + 5

/-- Centre row/column index `4p² + p + 2` of the `hParam p × hParam p` grid (`hParam p = 2c + 1`). -/
def gridCenterRow (p : ℕ) : ℕ := 4 * p * p + p + 2

/-- Length `4 * (h - 2r - 1)` of the `r`-th concentric square cycle in `grid h h`. -/
def ringLen (h r : ℕ) : ℕ := 4 * (h - 2 * r - 1)

/-- Grid coordinates `(row, col)` of the `k`-th vertex clockwise around the `r`-th concentric
square in `grid h h` (`k < ringLen h r`, `2 * r + 3 ≤ h`). -/
def ringCoord (h r k : ℕ) : ℕ × ℕ :=
  let s := h - 2 * r - 1
  if k < s then (r, r + k)
  else if k < 2 * s then (r + (k - s), r + s)
  else if k < 3 * s then (r + s, r + s - (k - 2 * s))
  else (r + s - (k - 3 * s), r)

/-- Grid vertex index of the `k`-th vertex clockwise around the `r`-th concentric square in
`grid h h`. -/
def ringVert (h r k : ℕ) : ℕ :=
  gridVertex h (ringCoord h r k).1 (ringCoord h r k).2

/-- A connected component `B` of `G - X`: `B` is disjoint from `X`, induced-connected in `G`, and
has no `G`-edge leaving `B` to outside `X`. -/
def IsComponentOff (G : Graph) (B X : Finset ℕ) : Prop :=
  Disjoint B X ∧
  G.IsConnectedSet (B : Set ℕ) ∧
  ∀ u ∈ B, ∀ v < G.n, v ∉ X → G.adj.Adj u v → v ∈ B

/-- A **perimeter cycle in the original graph** of the `r`-th concentric square of a `grid h h`
minor model `M` in `G` (Section 9): for each of the `ringLen h r` consecutive branches around the
`r`-th square, a nonempty simple path `seg k` inside that branch, with consecutive segments joined
by an edge of `G`. -/
structure PhysicalPerimeter (G : Graph) (h r : ℕ) (M : MinorModel) where
  seg : Fin (ringLen h r) → List ℕ
  seg_ne : ∀ k, seg k ≠ []
  seg_nodup : ∀ k, (seg k).Nodup
  seg_in_branch : ∀ k, ∀ v ∈ seg k, v ∈ M.branchSet (ringVert h r k.1)
  seg_adj : ∀ k, ∀ i (hi : i + 1 < (seg k).length),
    G.adj.Adj ((seg k)[i]'(by omega)) ((seg k)[i + 1]'hi)
  join_adj : ∀ k : Fin (ringLen h r),
    G.adj.Adj ((seg k).getLast (seg_ne k))
      ((seg ⟨(k.1 + 1) % ringLen h r, Nat.mod_lt _ (Fin.pos k)⟩).head (seg_ne _))

/-- Concatenated vertex list of a perimeter cycle in the original graph in cyclic order around the
square. -/
def PhysicalPerimeter.verts {G : Graph} {h r : ℕ} {M : MinorModel}
    (P : PhysicalPerimeter G h r M) : List ℕ :=
  (List.finRange (ringLen h r)).flatMap P.seg

/-- A valid witness for the square-grid query on `(Q, y)` reporting centre vertex `x`
(Section 9). -/
structure SquareGridHit (p : ℕ) (Q : Graph) (y x : ℕ) where
  M : MinorModel
  hM : M.IsModel (grid (hParam p) (hParam p)) Q
  L : PhysicalPerimeter Q (hParam p) 0 M
  B : Finset ℕ
  hB_sub : B ⊆ Finset.range Q.n
  hB_comp : IsComponentOff Q B L.verts.toFinset
  hB_center : ∀ v ∈ M.branchSet (gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)), v ∈ B
  hx_center : x ∈ M.branchSet (gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p))
  hno_y : y ∉ B ∧ y ∉ L.verts
  hplanar : (residualGraph Q (B ∪ L.verts.toFinset)).EmbedsIn 2 True

end

/-! ## Quotient graph properties -/

public section

theorem suffixQuotient_mem_edges_iff {F : Graph} {U : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ (suffixQuotient F U).edges ↔
      e.1 < e.2 ∧ e.2 < F.n + 1 ∧
      ((e.2 < F.n ∧ e.1 ∉ U ∧ e.2 ∉ U ∧ F.adj.Adj e.1 e.2) ∨
       (e.2 = F.n ∧ e.1 ∉ U ∧ ∃ u ∈ U, F.adj.Adj e.1 u)) := by
  classical
  simp only [suffixQuotient, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hc.1, hb, hc.2⟩
  · rintro ⟨hlt, hb, hc⟩
    exact ⟨e.1, by omega, e.2, hb, by simp [hlt, hc]⟩

theorem suffixQuotient_isSimple (F : Graph) (U : Finset ℕ) :
    (suffixQuotient F U).IsSimple := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hlt, hb, _⟩ := suffixQuotient_mem_edges_iff.mp he
    exact ⟨by change e.1 < F.n + 1; omega, hb⟩
  · intro e he
    obtain ⟨hlt, _, _⟩ := suffixQuotient_mem_edges_iff.mp he
    omega
  · -- Ordered pairs `(a, b)` with `a < b` from `List.range` have distinct unordered pairs `s(a, b)`.
    have hnd_edges : (suffixQuotient F U).edges.Nodup := by
      dsimp only [suffixQuotient]
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => ?_, ?_⟩
      · refine List.Nodup.filterMap ?_ List.nodup_range
        intro b₁ b₂ e h1 h2
        split_ifs at h1 h2
        · exact congrArg Prod.snd ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        · cases h2
        · cases h1
        · cases h1
      · refine List.nodup_range.imp_of_mem fun {a₁ a₂} _ _ hne => ?_
        intro e h1 h2
        rw [List.mem_filterMap] at h1 h2
        obtain ⟨b₁, _, hb1⟩ := h1; split_ifs at hb1; simp only [Option.some.injEq] at hb1
        obtain ⟨b₂, _, hb2⟩ := h2; split_ifs at hb2; simp only [Option.some.injEq] at hb2
        exact hne (congrArg Prod.fst (hb1.trans hb2.symm))
    rw [List.nodup_map_iff_inj_on hnd_edges]
    intro e₁ he₁ e₂ he₂ hEq
    have hlt1 := (suffixQuotient_mem_edges_iff.mp he₁).1
    have hlt2 := (suffixQuotient_mem_edges_iff.mp he₂).1
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega

theorem suffixQuotient_adj_iff {F : Graph} {U : Finset ℕ} {u v : ℕ} :
    (suffixQuotient F U).adj.Adj u v ↔
      (u < F.n ∧ v < F.n ∧ u ∉ U ∧ v ∉ U ∧ F.adj.Adj u v) ∨
      (u < F.n ∧ u ∉ U ∧ v = F.n ∧ ∃ w ∈ U, F.adj.Adj u w) ∨
      (v < F.n ∧ v ∉ U ∧ u = F.n ∧ ∃ w ∈ U, F.adj.Adj v w) := by
  constructor
  · rintro ⟨hne, e, he, hJ⟩
    obtain ⟨hlt, hb, hc⟩ := suffixQuotient_mem_edges_iff.mp he
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hc with ⟨hb', hu, hv, hadj⟩ | ⟨hb', hu, hex⟩
      · exact Or.inl ⟨by omega, hb', hu, hv, hadj⟩
      · exact Or.inr (Or.inl ⟨by omega, hu, hb', hex⟩)
    · rcases hc with ⟨hb', hv, hu, hadj⟩ | ⟨hb', hv, hex⟩
      · exact Or.inl ⟨hb', by omega, hu, hv, hadj.symm⟩
      · exact Or.inr (Or.inr ⟨by omega, hv, hb', hex⟩)
  · rintro (⟨hu, hv, huU, hvU, huv⟩ | ⟨hu, huU, rfl, w, hw, huw⟩ | ⟨hv, hvU, rfl, w, hw, hvw⟩)
    · have hne : u ≠ v := huv.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨hne, (u, v), suffixQuotient_mem_edges_iff.mpr ⟨hlt, by omega, Or.inl ⟨hv, huU, hvU, huv⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hne, (v, u), suffixQuotient_mem_edges_iff.mpr ⟨hgt, by omega, Or.inl ⟨hu, hvU, huU, huv.symm⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨by omega, (u, F.n), suffixQuotient_mem_edges_iff.mpr ⟨hu, by omega, Or.inr ⟨rfl, huU, w, hw, huw⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by omega, (v, F.n), suffixQuotient_mem_edges_iff.mpr ⟨hv, by omega, Or.inr ⟨rfl, hvU, w, hw, hvw⟩⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem suffixQuotient_not_adj_of_mem_U {F : Graph} {U : Finset ℕ}
    (hU : U ⊆ Finset.range F.n) {u v : ℕ} (hu : u ∈ U) :
    ¬ (suffixQuotient F U).adj.Adj u v := by
  have hult : u < F.n := Finset.mem_range.mp (hU hu)
  rw [suffixQuotient_adj_iff]
  rintro (⟨_, _, hu', _, _⟩ | ⟨_, hu', _, _⟩ | ⟨_, _, huEq, _⟩)
  · exact hu' hu
  · exact hu' hu
  · omega

theorem suffixQuotientLabelled_isValid (F : Graph) (U : Finset ℕ) :
    (suffixQuotientLabelled F U).IsValid 2 1 := by
  refine ⟨(suffixQuotient_isSimple F U).1, by simp [suffixQuotientLabelled, suffixQuotient],
    by simp [suffixQuotientLabelled], ?_, ?_⟩
  · intro c hc
    simp only [suffixQuotientLabelled, List.mem_ofFn] at hc
    obtain ⟨v, rfl⟩ := hc
    split_ifs <;> omega
  · intro c hc
    simp only [suffixQuotientLabelled, List.mem_replicate] at hc
    omega

theorem suffixQuotientLabelled_vLab_one_iff (F : Graph) (U : Finset ℕ) {v : ℕ}
    (hv : v < (suffixQuotientLabelled F U).vLabel.length) :
    (suffixQuotientLabelled F U).vLabel[v]'hv = 1 ↔ v = F.n := by
  simp only [suffixQuotientLabelled, List.getElem_ofFn]
  split_ifs with h <;> simp [h]

/-! ## Concentric grid cycles and perimeter cycles in the original graph -/

theorem hParam_eq (p : ℕ) : hParam p = 2 * gridCenterRow p + 1 := by
  unfold hParam gridCenterRow
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem hParam_ge_five (p : ℕ) : 5 ≤ hParam p := by
  unfold hParam; omega

theorem ringLen_pos {h r : ℕ} (hr : 2 * r + 3 ≤ h) : 8 ≤ ringLen h r := by
  unfold ringLen; omega

theorem ringCoord_bounds {h r k : ℕ} (hr : 2 * r + 3 ≤ h) (hk : k < ringLen h r) :
    r ≤ (ringCoord h r k).1 ∧ (ringCoord h r k).1 ≤ h - 1 - r ∧
    r ≤ (ringCoord h r k).2 ∧ (ringCoord h r k).2 ≤ h - 1 - r ∧
    ((ringCoord h r k).1 = r ∨ (ringCoord h r k).1 = h - 1 - r ∨
     (ringCoord h r k).2 = r ∨ (ringCoord h r k).2 = h - 1 - r) := by
  unfold ringLen at hk
  unfold ringCoord
  dsimp only
  split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem ringVert_lt {h r k : ℕ} (hr : 2 * r + 3 ≤ h) (hk : k < ringLen h r) :
    ringVert h r k < (grid h h).n := by
  have hb := ringCoord_bounds hr hk
  exact gridVertex_lt (by omega) (by omega)

theorem ringCoord_inj {h r k₁ k₂ : ℕ} (_hr : 2 * r + 3 ≤ h)
    (hk₁ : k₁ < ringLen h r) (hk₂ : k₂ < ringLen h r)
    (hEq : ringCoord h r k₁ = ringCoord h r k₂) : k₁ = k₂ := by
  unfold ringLen at hk₁ hk₂
  unfold ringCoord at hEq
  dsimp only at hEq
  split_ifs at hEq <;> simp only [Prod.mk.injEq] at hEq <;> omega

theorem ringVert_inj {h r k₁ k₂ : ℕ} (hr : 2 * r + 3 ≤ h)
    (hk₁ : k₁ < ringLen h r) (hk₂ : k₂ < ringLen h r)
    (hEq : ringVert h r k₁ = ringVert h r k₂) : k₁ = k₂ := by
  have hb1 := ringCoord_bounds hr hk₁
  have hb2 := ringCoord_bounds hr hk₂
  have hc := gridVertex_inj (by omega) (by omega) hEq
  exact ringCoord_inj hr hk₁ hk₂ (Prod.ext hc.1 hc.2)

theorem ringVert_adj {h r k : ℕ} (hr : 2 * r + 3 ≤ h) (hk : k < ringLen h r) :
    (grid h h).adj.Adj (ringVert h r k) (ringVert h r ((k + 1) % ringLen h r)) := by
  have hL : 8 ≤ ringLen h r := ringLen_pos hr
  let s := h - 2 * r - 1
  have hs : 2 ≤ s := by omega
  have hL4 : ringLen h r = 4 * s := rfl
  unfold ringVert ringCoord
  dsimp only
  by_cases hlast : k + 1 < 4 * s
  · rw [Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : k < s
    · by_cases h1' : k + 1 < s
      · simp only [show k < h - 2 * r - 1 from h1, show k + 1 < h - 2 * r - 1 from h1', ↓reduceIte]
        exact grid_adj_horiz (by omega) (by omega)
      · have hkEq : k + 1 = s := by omega
        simp only [show k < h - 2 * r - 1 from h1, show ¬ (k + 1 < h - 2 * r - 1) from h1',
          show k + 1 < 2 * (h - 2 * r - 1) by omega, ↓reduceIte]
        have hEq1 : r + (k + 1 - (h - 2 * r - 1)) = r := by omega
        have hEq2 : r + (h - 2 * r - 1) = r + k + 1 := by omega
        rw [hEq1, hEq2]
        exact grid_adj_horiz (by omega) (by omega)
    · by_cases h2 : k < 2 * s
      · by_cases h2' : k + 1 < 2 * s
        · simp only [show ¬ (k < h - 2 * r - 1) from h1, show k < 2 * (h - 2 * r - 1) from h2,
            show ¬ (k + 1 < h - 2 * r - 1) by omega, show k + 1 < 2 * (h - 2 * r - 1) from h2', ↓reduceIte]
          have hEq : r + (k + 1 - (h - 2 * r - 1)) = r + (k - (h - 2 * r - 1)) + 1 := by omega
          rw [hEq]
          exact grid_adj_vert (by omega) (by omega)
        · simp only [show ¬ (k < h - 2 * r - 1) from h1, show k < 2 * (h - 2 * r - 1) from h2,
            show ¬ (k + 1 < h - 2 * r - 1) by omega, show ¬ (k + 1 < 2 * (h - 2 * r - 1)) from h2',
            show k + 1 < 3 * (h - 2 * r - 1) by omega, ↓reduceIte]
          have hEq1 : r + (h - 2 * r - 1) = r + (k - (h - 2 * r - 1)) + 1 := by omega
          have hEq2 : r + (h - 2 * r - 1) - (k + 1 - 2 * (h - 2 * r - 1)) = r + (h - 2 * r - 1) := by omega
          rw [hEq2, hEq1]
          exact grid_adj_vert (by omega) (by omega)
      · by_cases h3 : k < 3 * s
        · by_cases h3' : k + 1 < 3 * s
          · simp only [show ¬ (k < h - 2 * r - 1) from h1, show ¬ (k < 2 * (h - 2 * r - 1)) from h2,
              show k < 3 * (h - 2 * r - 1) from h3, show ¬ (k + 1 < h - 2 * r - 1) by omega,
              show ¬ (k + 1 < 2 * (h - 2 * r - 1)) by omega, show k + 1 < 3 * (h - 2 * r - 1) from h3', ↓reduceIte]
            have hEq : r + (h - 2 * r - 1) - (k - 2 * (h - 2 * r - 1)) =
                r + (h - 2 * r - 1) - (k + 1 - 2 * (h - 2 * r - 1)) + 1 := by omega
            rw [hEq]
            exact (grid_adj_horiz (by omega) (by omega)).symm
          · simp only [show ¬ (k < h - 2 * r - 1) from h1, show ¬ (k < 2 * (h - 2 * r - 1)) from h2,
              show k < 3 * (h - 2 * r - 1) from h3, show ¬ (k + 1 < h - 2 * r - 1) by omega,
              show ¬ (k + 1 < 2 * (h - 2 * r - 1)) by omega, show ¬ (k + 1 < 3 * (h - 2 * r - 1)) from h3', ↓reduceIte]
            have hEq1 : r + (h - 2 * r - 1) - (k + 1 - 3 * (h - 2 * r - 1)) = r + (h - 2 * r - 1) := by omega
            have hEq2 : r + (h - 2 * r - 1) - (k - 2 * (h - 2 * r - 1)) = r + 1 := by omega
            rw [hEq1, hEq2]
            exact (grid_adj_horiz (by omega) (by omega)).symm
        · simp only [show ¬ (k < h - 2 * r - 1) from h1, show ¬ (k < 2 * (h - 2 * r - 1)) from h2,
            show ¬ (k < 3 * (h - 2 * r - 1)) from h3, show ¬ (k + 1 < h - 2 * r - 1) by omega,
            show ¬ (k + 1 < 2 * (h - 2 * r - 1)) by omega, show ¬ (k + 1 < 3 * (h - 2 * r - 1)) by omega, ↓reduceIte]
          have hEq : r + (h - 2 * r - 1) - (k - 3 * (h - 2 * r - 1)) =
              r + (h - 2 * r - 1) - (k + 1 - 3 * (h - 2 * r - 1)) + 1 := by omega
          rw [hEq]
          exact (grid_adj_vert (by omega) (by omega)).symm
  · have hEq : k + 1 = ringLen h r := by omega
    rw [hEq, Nat.mod_self]
    simp only [show ¬ (k < h - 2 * r - 1) by omega, show ¬ (k < 2 * (h - 2 * r - 1)) by omega,
      show ¬ (k < 3 * (h - 2 * r - 1)) by omega, show 0 < h - 2 * r - 1 by omega, ↓reduceIte, Nat.add_zero]
    have h1 : r + (h - 2 * r - 1) - (k - 3 * (h - 2 * r - 1)) = r + 1 := by omega
    rw [h1]
    exact (grid_adj_vert (by omega) (by omega)).symm

/-! ## Properties and existence of `PhysicalPerimeter` -/

theorem PhysicalPerimeter.verts_mem_iff {G : Graph} {h r : ℕ} {M : MinorModel}
    (P : PhysicalPerimeter G h r M) {v : ℕ} :
    v ∈ P.verts ↔ ∃ k : Fin (ringLen h r), v ∈ P.seg k := by
  simp [PhysicalPerimeter.verts]

theorem PhysicalPerimeter.verts_nodup {G : Graph} {h r : ℕ} {M : MinorModel}
    (hr : 2 * r + 3 ≤ h) (hM : M.IsModel (grid h h) G) (P : PhysicalPerimeter G h r M) :
    P.verts.Nodup := by
  unfold PhysicalPerimeter.verts
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => P.seg_nodup k, ?_⟩
  refine (List.nodup_finRange _).imp_of_mem fun {k₁ k₂} _ _ hne => ?_
  intro v hv1 hv2
  have hgv : ringVert h r k₁.1 ≠ ringVert h r k₂.1 := fun h =>
    hne (Fin.ext (ringVert_inj hr k₁.2 k₂.2 h))
  exact Set.disjoint_left.mp
    (hM.2.2.2.2.1 _ (ringVert_lt hr k₁.2) _ (ringVert_lt hr k₂.2) hgv)
    (P.seg_in_branch k₁ v hv1) (P.seg_in_branch k₂ v hv2)

theorem PhysicalPerimeter.verts_len_ge {G : Graph} {h r : ℕ} {M : MinorModel}
    (P : PhysicalPerimeter G h r M) :
    ringLen h r ≤ P.verts.length := by
  unfold PhysicalPerimeter.verts
  rw [List.length_flatMap]
  have hpos : ∀ k ∈ List.finRange (ringLen h r), 1 ≤ (P.seg k).length := fun k _ =>
    List.length_pos_of_ne_nil (P.seg_ne k)
  have hsum : ∀ l : List (Fin (ringLen h r)), (∀ k ∈ l, 1 ≤ (P.seg k).length) →
      l.length ≤ (l.map (fun k => (P.seg k).length)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih fun k hk => h k (List.mem_cons_of_mem a hk)
      omega
  have := hsum (List.finRange (ringLen h r)) hpos
  simpa using this

theorem PhysicalPerimeter.verts_sub_n {G : Graph} {h r : ℕ} {M : MinorModel}
    (hr : 2 * r + 3 ≤ h) (hM : M.IsModel (grid h h) G) (P : PhysicalPerimeter G h r M) :
    ∀ v ∈ P.verts, v < G.n := by
  intro v hv
  obtain ⟨k, hk⟩ := P.verts_mem_iff.mp hv
  exact hM.2.2.1 _ (ringVert_lt hr k.2) v (P.seg_in_branch k v hk)

/-- Helper: in any flatMap of nonempty lists, consecutive elements either stay in the same block or
cross from the last element of block `k` to the head of block `k + 1`. -/
private lemma flatMap_consecutive_adj {G : SimpleGraph ℕ}
    (ls : List (List ℕ)) (hne : ∀ l ∈ ls, l ≠ [])
    (hinner : ∀ l ∈ ls, ∀ i (hi : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'hi))
    (hbetween : ∀ k (hk : k + 1 < ls.length),
      G.Adj ((ls[k]'(by omega)).getLast (hne _ (List.getElem_mem (by omega))))
            ((ls[k + 1]'hk).head (hne _ (List.getElem_mem hk)))) :
    ∀ i (hi : i + 1 < ls.flatten.length),
      G.Adj (ls.flatten[i]'(by omega)) (ls.flatten[i + 1]'hi) := by
  induction ls with
  | nil => intro i hi; simp at hi
  | cons a tl ih =>
    intro i hi
    simp only [List.flatten_cons, List.length_append] at hi ⊢
    by_cases h1 : i + 1 < a.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hinner a (List.mem_cons_self ..) i h1
    · by_cases h2 : i < a.length
      · have hiEq : i = a.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hzero : i + 1 - a.length = 0 := by omega
        simp only [hzero]
        cases tl with
        | nil => simp at hi; omega
        | cons b tl' =>
          have hb_ne : b ≠ [] := hne b (List.mem_cons_of_mem a (List.mem_cons_self ..))
          have hpos_b : 0 < b.length := List.length_pos_of_ne_nil hb_ne
          simp only [List.flatten_cons, List.getElem_append_left hpos_b]
          have ha_last : a[i]'h2 = a.getLast (hne a (List.mem_cons_self ..)) := by
            rw [List.getLast_eq_getElem]; congr 1
          have hb_head : b[0]'hpos_b = b.head hb_ne := (List.head_eq_getElem_zero hb_ne).symm
          rw [ha_last, hb_head]
          exact hbetween 0 (by simp)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub : i + 1 - a.length = (i - a.length) + 1 := by omega
        simp only [hsub]
        exact ih (fun l hl => hne l (List.mem_cons_of_mem a hl))
          (fun l hl => hinner l (List.mem_cons_of_mem a hl))
          (fun k hk => hbetween (k + 1) (by simp; omega))
          (i - a.length) (by omega)

theorem PhysicalPerimeter.verts_cycle_adj {G : Graph} {h r : ℕ} {M : MinorModel}
    (hr : 2 * r + 3 ≤ h) (P : PhysicalPerimeter G h r M) :
    ∀ i : Fin P.verts.length,
      G.adj.Adj P.verts[i] (P.verts[(i.1 + 1) % P.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  have hL : 8 ≤ ringLen h r := ringLen_pos hr
  let ls : List (List ℕ) := (List.finRange (ringLen h r)).map P.seg
  have hflat : P.verts = ls.flatten := by simp [PhysicalPerimeter.verts, ls, List.flatMap]
  intro i
  by_cases hlast : i.1 + 1 < P.verts.length
  · simp only [Nat.mod_eq_of_lt hlast]
    have hstep := flatMap_consecutive_adj (G := G.adj) ls
      (fun l hl => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl; exact P.seg_ne k)
      (fun l hl => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl; exact P.seg_adj k)
      (fun k hk => by
        have hk' : k + 1 < ringLen h r := by simpa [ls] using hk
        have h1 : ls[k]'(by omega) = P.seg ⟨k, by omega⟩ := by simp [ls]
        have h2 : ls[k + 1]'hk = P.seg ⟨k + 1, hk'⟩ := by simp [ls]
        have hj := P.join_adj ⟨k, by omega⟩
        have hmod : (k + 1) % ringLen h r = k + 1 := Nat.mod_eq_of_lt hk'
        simpa [h1, h2, hmod] using hj)
      i.1 (by rw [← hflat]; exact hlast)
    simpa [hflat] using hstep
  · have hiEq : i.1 + 1 = P.verts.length := by have := i.2; omega
    simp only [hiEq, Nat.mod_self]
    have hne_v : P.verts ≠ [] := List.ne_nil_of_length_pos (by have := P.verts_len_ge; omega)
    have hhead : P.verts[0]'(by omega) = (P.seg ⟨0, by omega⟩).head (P.seg_ne _) := by
      have hls_ne : ls ≠ [] := by simp [ls]; omega
      have h0 : ls[0]'(by simp [ls]; omega) = P.seg ⟨0, by omega⟩ := by simp [ls]
      cases hls_eq : ls with
      | nil => exact (hls_ne hls_eq).elim
      | cons a tl =>
        have ha : a = P.seg ⟨0, by omega⟩ := by rw [← h0]; simp [hls_eq]
        have hpos : 0 < a.length := List.length_pos_of_ne_nil (ha ▸ P.seg_ne _)
        simp only [hflat, hls_eq, List.flatten_cons, List.getElem_append_left hpos]
        rw [← List.head_eq_getElem_zero (ha ▸ P.seg_ne _)]
        congr 1
    have hlast_eq : P.verts[i] = (P.seg ⟨ringLen h r - 1, by omega⟩).getLast (P.seg_ne _) := by
      have hlast_ls : ls.getLast (by simp [ls]; omega) = P.seg ⟨ringLen h r - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]; simp [ls]
      have hlast_flat : ∀ (l : List (List ℕ)) (hl : l ≠ []) (hne : ∀ x ∈ l, x ≠ []),
          l.flatten.getLast (by
            intro hemp
            cases l with
            | nil => exact hl rfl
            | cons x xs =>
              simp only [List.flatten_cons, List.append_eq_nil_iff] at hemp
              exact hne x (List.mem_cons_self ..) hemp.1) =
          (l.getLast hl).getLast (hne _ (List.getLast_mem hl)) := by
        intro l
        induction l with
        | nil => intro hl; exact (hl rfl).elim
        | cons x xs ih =>
          intro _ hne
          cases xs with
          | nil => simp
          | cons y ys =>
            have hne_tail : (y :: ys).flatten ≠ [] := by
              simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
              intro h; exact (hne y (List.mem_cons_of_mem x (List.mem_cons_self ..)) h).elim
            have h1 : (x :: y :: ys).flatten.getLast (by
                simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
                intro h; exact (hne x (List.mem_cons_self ..) h).elim) =
                (y :: ys).flatten.getLast hne_tail :=
              List.getLast_append_of_ne_nil _ hne_tail
            rw [h1]
            have h2 := ih (List.cons_ne_nil y ys) (fun z hz => hne z (List.mem_cons_of_mem x hz))
            simpa [List.getLast_cons_cons] using h2
      have hv_last : P.verts[i.1]'i.2 = P.verts.getLast hne_v := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [show P.verts[i] = P.verts[i.1]'i.2 from rfl, hv_last]
      have hstep := hlast_flat ls (by simp [ls]; omega)
        (fun l hl => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl; exact P.seg_ne k)
      simpa [hflat, hlast_ls] using hstep
    rw [hhead, hlast_eq]
    have hj := P.join_adj ⟨ringLen h r - 1, by omega⟩
    have hmod : (ringLen h r - 1 + 1) % ringLen h r = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using hj

/-- Any four vertices coming from four strictly increasing segments `k₁ < k₂ < k₃ < k₄` of a
perimeter cycle in the original graph `P` satisfy `Crosses P.verts v₁ v₃ v₂ v₄`. -/
theorem PhysicalPerimeter.crosses_of_four_segs {G : Graph} {h r : ℕ} {M : MinorModel}
    (hr : 2 * r + 3 ≤ h) (hM : M.IsModel (grid h h) G) (P : PhysicalPerimeter G h r M)
    {k₁ k₂ k₃ k₄ : Fin (ringLen h r)}
    (h12 : k₁.1 < k₂.1) (h23 : k₂.1 < k₃.1) (h34 : k₃.1 < k₄.1)
    {v₁ v₂ v₃ v₄ : ℕ}
    (hv₁ : v₁ ∈ P.seg k₁) (hv₂ : v₂ ∈ P.seg k₂) (hv₃ : v₃ ∈ P.seg k₃) (hv₄ : v₄ ∈ P.seg k₄) :
    Crosses P.verts v₁ v₃ v₂ v₄ := by
  have hnd := P.verts_nodup hr hM
  -- Show `P.verts.idxOf` is strictly increasing across strictly increasing segments.
  have hidx_lt : ∀ {ka kb : Fin (ringLen h r)} {a b : ℕ},
      ka.1 < kb.1 → a ∈ P.seg ka → b ∈ P.seg kb → P.verts.idxOf a < P.verts.idxOf b := by
    intro ka kb a b hlt ha hb
    -- Express `P.verts` as prefix ++ seg ka ++ mid ++ seg kb ++ suffix.
    have hidx_pos : ∀ {l : List (Fin (ringLen h r))} (hl : l.Nodup)
        (x y : Fin (ringLen h r)), x ∈ l → y ∈ l → l.idxOf x < l.idxOf y →
        ∀ u ∈ P.seg x, ∀ v ∈ P.seg y,
          (l.flatMap P.seg).Nodup →
          (l.flatMap P.seg).idxOf u < (l.flatMap P.seg).idxOf v := by
      intro l
      induction l with
      | nil => intro _ _ _ hx; simp at hx
      | cons c cs ih =>
        intro hl x y hx hy hxy u hu v hv hnd_fm
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons] at hnd_fm ⊢
        by_cases hxc : x = c
        · subst hxc
          have hyc : y ≠ x := fun h => by subst h; simp at hxy
          have hycs : y ∈ cs := (List.mem_cons.mp hy).resolve_left hyc
          have hu_in : u ∈ P.seg x := hu
          have hu_not_cs : u ∉ cs.flatMap P.seg := fun h =>
            (List.nodup_append.mp hnd_fm).2.2 u hu_in u h rfl
          have hv_not_x : v ∉ P.seg x := fun h =>
            (List.nodup_append.mp hnd_fm).2.2 v h v (List.mem_flatMap.mpr ⟨y, hycs, hv⟩) rfl
          rw [List.idxOf_append_of_mem hu_in, List.idxOf_append_of_notMem hv_not_x]
          have := List.idxOf_lt_length_iff.mpr hu_in
          omega
        · have hxcs : x ∈ cs := (List.mem_cons.mp hx).resolve_left hxc
          have hyc : y ≠ c := fun h => by subst h; simp at hxy
          have hycs : y ∈ cs := (List.mem_cons.mp hy).resolve_left hyc
          have hxy' : cs.idxOf x < cs.idxOf y := by
            rw [List.idxOf_cons_ne _ (Ne.symm hxc), List.idxOf_cons_ne _ (Ne.symm hyc)] at hxy; omega
          have hu_not_c : u ∉ P.seg c := fun h =>
            (List.nodup_append.mp hnd_fm).2.2 u h u (List.mem_flatMap.mpr ⟨x, hxcs, hu⟩) rfl
          have hv_not_c : v ∉ P.seg c := fun h =>
            (List.nodup_append.mp hnd_fm).2.2 v h v (List.mem_flatMap.mpr ⟨y, hycs, hv⟩) rfl
          rw [List.idxOf_append_of_notMem hu_not_c, List.idxOf_append_of_notMem hv_not_c]
          have := ih hl.2 x y hxcs hycs hxy' u hu v hv (List.nodup_append.mp hnd_fm).2.1
          omega
    apply hidx_pos (List.nodup_finRange _) ka kb (List.mem_finRange ka) (List.mem_finRange kb)
      (by simp [List.idxOf_finRange]; exact hlt) a ha b hb hnd
  have h1 := hidx_lt h12 hv₁ hv₂
  have h2 := hidx_lt h23 hv₂ hv₃
  have h3 := hidx_lt h34 hv₃ hv₄
  unfold Crosses CyclicBetween
  left
  have h13 : P.verts.idxOf v₁ < P.verts.idxOf v₃ := lt_trans h1 h2
  have h31 : ¬ P.verts.idxOf v₃ < P.verts.idxOf v₁ := by omega
  simp only [h13, h31, ↓reduceIte]
  exact ⟨⟨h1, h2⟩, Or.inl h3⟩

/-- Consecutive vertices along a `SimpleGraph.Walk`'s `support` are adjacent. -/
private lemma walk_adj_getElem_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∀ i (hi : i + 1 < w.support.length), G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w with
  | nil => intro i hi; simp at hi
  | @cons a b c hab rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      cases rest <;> simpa [SimpleGraph.Walk.support_cons] using hab
    | succ m =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih m (by simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi; omega)

/-- Every `grid h h` minor model `M` in `G` admits a perimeter cycle in the original graph around
every concentric square `r` with `2 * r + 3 ≤ h`. -/
theorem exists_physicalPerimeter {G : Graph} {h r : ℕ} {M : MinorModel}
    (hr : 2 * r + 3 ≤ h) (hM : M.IsModel (grid h h) G) :
    Nonempty (PhysicalPerimeter G h r M) := by
  classical
  -- For each consecutive pair `k, (k + 1) % L`, choose a joining edge `(b_k, a_{k+1})` in `G`.
  have hjoin_ex : ∀ k : Fin (ringLen h r),
      ∃ b ∈ M.branchSet (ringVert h r k.1),
        ∃ a ∈ M.branchSet (ringVert h r ((k.1 + 1) % ringLen h r)),
          G.adj.Adj b a := by
    intro k
    have hadj := ringVert_adj hr k.2
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, p, hp, q, hq, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
    have hlt1 := ringVert_lt hr k.2
    have hlt2 := ringVert_lt hr (Nat.mod_lt (k.1 + 1) (Fin.pos k))
    change p ∈ M.branchSet ((grid h h).edges[j]'hj).1 at hp
    change q ∈ M.branchSet ((grid h h).edges[j]'hj).2 at hq
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hp; rw [h2] at hq
      have hpq_ne : p ≠ q := fun h => Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt1 _ hlt2 hne) hp (h ▸ hq)
      exact ⟨p, hp, q, hq, ⟨hpq_ne, G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at hp; rw [h2] at hq
      have hqp_ne : q ≠ p := fun h => Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt1 _ hlt2 hne) hq (h ▸ hp)
      exact ⟨q, hq, p, hp, ⟨hqp_ne, G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  choose bEnd hbEnd aNext haNext hba_adj using hjoin_ex
  -- For each `k`, let `a_k` be the entry endpoint from the preceding step `prev(k)`.
  let prev (k : Fin (ringLen h r)) : Fin (ringLen h r) :=
    ⟨(k.1 + ringLen h r - 1) % ringLen h r, Nat.mod_lt _ (Fin.pos k)⟩
  have hprev_succ : ∀ k : Fin (ringLen h r), ((prev k).1 + 1) % ringLen h r = k.1 := by
    intro k
    have hk := k.2
    have hL := ringLen_pos hr
    dsimp only [prev]
    rw [Nat.mod_add_mod, show k.1 + ringLen h r - 1 + 1 = k.1 + ringLen h r by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hsucc_prev : ∀ k : Fin (ringLen h r),
      prev ⟨(k.1 + 1) % ringLen h r, Nat.mod_lt _ (Fin.pos k)⟩ = k := by
    intro k
    ext
    have hk := k.2
    have hL := ringLen_pos hr
    dsimp only [prev]
    by_cases hlast : k.1 + 1 < ringLen h r
    · rw [Nat.mod_eq_of_lt hlast, show k.1 + 1 + ringLen h r - 1 = k.1 + ringLen h r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hl : k.1 + 1 = ringLen h r := by omega
      rw [hl, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  -- Inside each branch `M.branchSet (ringVert h r k)`, take a simple path from `a_k` to `b_k`.
  have hpath_ex : ∀ k : Fin (ringLen h r),
      ∃ p : (G.adj.induce (M.branchSet (ringVert h r k.1))).Walk
          ⟨aNext (prev k), hprev_succ k ▸ haNext (prev k)⟩
          ⟨bEnd k, hbEnd k⟩, p.IsPath := fun k => by
    obtain ⟨w⟩ := (hM.2.2.2.1 _ (ringVert_lt hr k.2)).preconnected
      ⟨aNext (prev k), hprev_succ k ▸ haNext (prev k)⟩ ⟨bEnd k, hbEnd k⟩
    exact ⟨w.toPath.1, w.toPath.2⟩
  choose path hpath using hpath_ex
  let seg (k : Fin (ringLen h r)) : List ℕ := (path k).support.map Subtype.val
  have hseg_ne : ∀ k, seg k ≠ [] := fun k => by
    simp only [seg, ne_eq, List.map_eq_nil_iff]; exact SimpleGraph.Walk.support_ne_nil _
  refine ⟨⟨seg, hseg_ne, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    exact (hpath k).support_nodup.map Subtype.val_injective
  · intro k v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.2
  · intro k i hi
    have hi' : i + 1 < (path k).support.length := by simpa [seg] using hi
    have hadj := walk_adj_getElem_succ (path k) i hi'
    simpa [seg] using hadj
  · intro k
    have hlast : (seg k).getLast (hseg_ne k) = bEnd k := by
      dsimp only [seg]; rw [List.getLast_map, SimpleGraph.Walk.getLast_support]
    have hhead : (seg ⟨(k.1 + 1) % ringLen h r, Nat.mod_lt _ (Fin.pos k)⟩).head (hseg_ne _) = aNext k := by
      dsimp only [seg]; rw [List.head_map, SimpleGraph.Walk.head_support]; simp [hsucc_prev k]
    rw [hlast, hhead]
    exact hba_adj k

/-! ## Part 3: Claim 9.C — Square-grid MSO₂ query and pocket lifting -/

/-- Graph-theoretic helper: in a simple finite graph `(P, E_P)` (subset of a simple graph `Q`)
that is connected, if `a = b` has `E_P`-degree `0` then `P = {a}`; and if `a ≠ b` have
`E_P`-degree `1` while all other vertices of `P` have `E_P`-degree `2`, then `(P, E_P)` is a
simple path from `a` to `b`. -/
private lemma simplePath_of_deg_1_2 {Q : Graph} (hQ : Q.IsSimple)
    {P : Finset ℕ} {E_P : Finset ℕ}
    (hP_sub : P ⊆ Finset.range Q.n)
    (hEP_sub : E_P ⊆ Finset.range Q.m)
    (hEP_in : ∀ j ∈ E_P, ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 ∈ P ∧ (Q.edge ⟨j, hj⟩).2 ∈ P)
    (hconn : (edgeSubsetGraph Q E_P).IsConnectedSet (P : Set ℕ))
    {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P)
    (hdeg : ∀ v ∈ P,
      let deg := (E_P.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v).card
      if a = b then (v = a → deg = 0) ∧ (v ≠ a → deg = 2)
      else ((v = a ∨ v = b) → deg = 1) ∧ (v ≠ a → v ≠ b → deg = 2)) :
    ∃ (l : List ℕ) (hne : l ≠ []), l.Nodup ∧ l.toFinset = P ∧
      l.head hne = a ∧ l.getLast hne = b ∧
      ∀ i (hi : i + 1 < l.length), (edgeSubsetGraph Q E_P).adj.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
  classical
  -- Induction on `n = P.card`.
  suffices hrec : ∀ n (P : Finset ℕ) (E_P : Finset ℕ) (a b : ℕ),
      P.card = n →
      P ⊆ Finset.range Q.n → E_P ⊆ Finset.range Q.m →
      (∀ j ∈ E_P, ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 ∈ P ∧ (Q.edge ⟨j, hj⟩).2 ∈ P) →
      (edgeSubsetGraph Q E_P).IsConnectedSet (P : Set ℕ) →
      a ∈ P → b ∈ P →
      (∀ v ∈ P,
        let deg := (E_P.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v).card
        if a = b then (v = a → deg = 0) ∧ (v ≠ a → deg = 2)
        else ((v = a ∨ v = b) → deg = 1) ∧ (v ≠ a → v ≠ b → deg = 2)) →
      ∃ l : List ℕ, ∃ hne : l ≠ [], l.Nodup ∧ l.toFinset = P ∧
        l.head hne = a ∧ l.getLast hne = b ∧
        ∀ i (hi : i + 1 < l.length), (edgeSubsetGraph Q E_P).adj.Adj (l[i]'(by omega)) (l[i + 1]'hi) by
    exact hrec P.card P E_P a b rfl hP_sub hEP_sub hEP_in hconn ha hb hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P E_P a b hcard hP_sub hEP_sub hEP_in hconn ha hb hdeg
    by_cases hab : a = b
    · subst hab
      -- `a` has degree 0 in `E_P`, so connectivity forces `P = {a}`.
      have hP_eq : P = {a} := by
        ext v; simp only [Finset.mem_singleton]
        constructor
        · intro hv
          obtain ⟨q⟩ := hconn.preconnected ⟨a, ha⟩ ⟨v, hv⟩
          cases q with
          | nil => rfl
          | cons step _ =>
            exfalso
            obtain ⟨_, j, hjE, hJ⟩ := edgeSubsetGraph_adj_iff.mp step
            have hda := hdeg a ha; simp only [↓reduceIte, true_implies] at hda
            have hdeg0 := hda.1
            have hj_in : j.1 ∈ E_P.filter fun k => ∃ hk : k < Q.m, (Q.edge ⟨k, hk⟩).1 = a ∨ (Q.edge ⟨k, hk⟩).2 = a := by
              refine Finset.mem_filter.mpr ⟨hjE, j.2, ?_⟩
              rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
            have := Finset.card_pos.mpr ⟨j.1, hj_in⟩; omega
        · rintro rfl; exact ha
      exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a, by simp [hP_eq], rfl, rfl,
        fun i hi => by simp at hi⟩
    · -- `a ≠ b`: `a` has unique incident edge `j₀ ∈ E_P` to a unique neighbour `a' ∈ P \ {a}`.
      have hdeg_a : (E_P.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = a ∨ (Q.edge ⟨j, hj⟩).2 = a).card = 1 :=
        (by simp only [hab, ↓reduceIte] at hdeg; exact (hdeg a ha).1 (Or.inl rfl))
      obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hdeg_a
      have hj₀_mem : j₀ ∈ E_P.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = a ∨ (Q.edge ⟨j, hj⟩).2 = a := by
        rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
      obtain ⟨hj₀E, hj₀_lt, hj₀_inc⟩ := Finset.mem_filter.mp hj₀_mem
      obtain ⟨_, h1P, h2P⟩ := hEP_in j₀ hj₀E
      have hnl : (Q.edge ⟨j₀, hj₀_lt⟩).1 ≠ (Q.edge ⟨j₀, hj₀_lt⟩).2 := hQ.2.1 _ (List.getElem_mem hj₀_lt)
      let a' := if (Q.edge ⟨j₀, hj₀_lt⟩).1 = a then (Q.edge ⟨j₀, hj₀_lt⟩).2 else (Q.edge ⟨j₀, hj₀_lt⟩).1
      have ha'_ne : a ≠ a' := by dsimp [a']; split_ifs with h <;> rcases hj₀_inc with h1 | h2 <;> omega
      have ha'_P : a' ∈ P := by dsimp [a']; split_ifs <;> assumption
      have hj₀_joins : Joins (Q.edge ⟨j₀, hj₀_lt⟩) a a' := by
        dsimp [a']; split_ifs with h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨rfl, hj₀_inc.resolve_left h⟩
      have haa'_adj : (edgeSubsetGraph Q E_P).adj.Adj a a' :=
        edgeSubsetGraph_adj_iff.mpr ⟨ha'_ne, ⟨j₀, hj₀_lt⟩, hj₀E, hj₀_joins⟩
      -- Remove `a` from `P` and `j₀` from `E_P`.
      let P' := P.erase a
      let E' := E_P.erase j₀
      have hcard' : P'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem ha
      have ha'_P' : a' ∈ P' := Finset.mem_erase.mpr ⟨ha'_ne.symm, ha'_P⟩
      have hb_P' : b ∈ P' := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      have hE'_in : ∀ j ∈ E', ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 ∈ P' ∧ (Q.edge ⟨j, hj⟩).2 ∈ P' := by
        intro j hj
        obtain ⟨hj_ne, hjE⟩ := Finset.mem_erase.mp hj
        obtain ⟨hj_lt, h1, h2⟩ := hEP_in j hjE
        have hnot_a : (Q.edge ⟨j, hj_lt⟩).1 ≠ a ∧ (Q.edge ⟨j, hj_lt⟩).2 ≠ a := by
          constructor <;> intro hEq <;> apply hj_ne <;>
            exact Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_filter.mpr ⟨hjE, hj_lt, by tauto⟩)
        exact ⟨hj_lt, Finset.mem_erase.mpr ⟨hnot_a.1, h1⟩, Finset.mem_erase.mpr ⟨hnot_a.2, h2⟩⟩
      have hconn' : (edgeSubsetGraph Q E').IsConnectedSet (P' : Set ℕ) := by
        refine { nonempty := ⟨⟨a', ha'_P'⟩⟩, preconnected := fun x y => ?_ }
        -- Every `x ∈ P'` reaches `a'` in `(edgeSubsetGraph Q E')[P']`: take a simple path `x ~> a'` in `E_P`.
        have hreach_a' : ∀ z (hz : z ∈ P'),
            ((edgeSubsetGraph Q E').adj.induce (P' : Set ℕ)).Reachable ⟨z, hz⟩ ⟨a', ha'_P'⟩ := by
          intro z hz
          obtain ⟨w⟩ := hconn.preconnected ⟨z, Finset.mem_of_mem_erase hz⟩ ⟨a', ha'_P⟩
          let q := w.toPath.1
          have hq_path : q.IsPath := w.toPath.2
          -- `q` cannot visit `a` because `a` has degree 1 (only `j₀` to `a'`), so visiting `a` would revisit `a'`!
          have hq_no_a : ∀ u ∈ q.support, u.1 ≠ a := by
            intro u hu hua
            -- If `a` is in `q.support`, `a` is neither start (`z ≠ a`) nor end (`a' ≠ a`), so `a` has 2 distinct neighbours on `q`.
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hu
            have hz_ne : z ≠ a := (Finset.mem_erase.mp hz).1
            have hidx_pos : 0 < idx := by
              by_contra h0; have hEq : idx = 0 := by omega
              subst hEq
              have h0get : q.support[0]'(by simp) = ⟨z, Finset.mem_of_mem_erase hz⟩ := by
                cases q <;> simp
              rw [h0get] at hget
              exact hz_ne ((congrArg Subtype.val hget).trans hua)
            have hidx_lt : idx + 1 < q.support.length := by
              by_contra hge; have hEq : idx = q.support.length - 1 := by omega
              have hlast : q.support[idx]'hidx = ⟨a', ha'_P⟩ := by
                have := SimpleGraph.Walk.getLast_support q
                rw [List.getLast_eq_getElem] at this
                simp [hEq]
              rw [hlast] at hget
              exact ha'_ne (hua.symm.trans (congrArg Subtype.val hget).symm)
            have hadj1 := walk_adj_getElem_succ q (idx - 1) (by omega)
            have hadj2 := walk_adj_getElem_succ q idx hidx_lt
            have hsub1 : idx - 1 + 1 = idx := by omega
            have hnbr_eq : ∀ {w₁ : ℕ}, (edgeSubsetGraph Q E_P).adj.Adj a w₁ → w₁ = a' := by
              intro w₁ hw₁
              obtain ⟨hne₁, j₁, hj₁E, hJ₁⟩ := edgeSubsetGraph_adj_iff.mp hw₁
              have hj₁_eq : j₁.1 = j₀ := Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_filter.mpr ⟨hj₁E, j₁.2, by
                rcases hJ₁ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩)
              have hj₁_fin : j₁ = ⟨j₀, hj₀_lt⟩ := Fin.ext hj₁_eq
              rw [hj₁_fin] at hJ₁
              rcases hJ₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj₀_joins with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact h2.symm.trans h4
              · exact absurd (h1.symm.trans h3) ha'_ne
              · exact absurd (h2.symm.trans h4) ha'_ne
              · exact h1.symm.trans h3
            have he1 : (q.support[idx - 1]'(by omega)).1 = a' := by
              apply hnbr_eq
              have hEq : (q.support[idx - 1 + 1]'(by omega)).1 = a := by simp only [hsub1]; rw [hget, hua]
              have h1 : (edgeSubsetGraph Q E_P).adj.Adj (q.support[idx - 1 + 1]'(by omega)).1 (q.support[idx - 1]'(by omega)).1 := hadj1.symm
              rwa [hEq] at h1
            have he2 : (q.support[idx + 1]'hidx_lt).1 = a' := by
              apply hnbr_eq
              have hEq : (q.support[idx]'hidx).1 = a := by rw [hget, hua]
              have h2 : (edgeSubsetGraph Q E_P).adj.Adj (q.support[idx]'hidx).1 (q.support[idx + 1]'hidx_lt).1 := hadj2
              rwa [hEq] at h2
            have hnd_q := hq_path.support_nodup
            have hidx_eq := (List.Nodup.getElem_inj_iff hnd_q).mp (Subtype.ext (he1.trans he2.symm))
            omega
          -- Lift `q` into `P'` with edges in `E'`.
          have hlift : ∀ {u v : (P : Set ℕ)} (walk : ((edgeSubsetGraph Q E_P).adj.induce (P : Set ℕ)).Walk u v),
              (∀ w ∈ walk.support, w.1 ≠ a) →
              (hu : u.1 ∈ P') → (hv : v.1 ∈ P') →
              ((edgeSubsetGraph Q E').adj.induce (P' : Set ℕ)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
            intro u v walk
            induction walk with
            | nil => intro _ hu _; exact SimpleGraph.Reachable.refl _
            | @cons u v r huv rest ih =>
              intro hno hu hr'
              have hv_ne : v.1 ≠ a := hno v (by simp)
              have hv' : v.1 ∈ P' := Finset.mem_erase.mpr ⟨hv_ne, v.2⟩
              have hu_ne : u.1 ≠ a := hno u (by simp)
              obtain ⟨hne, j, hjE, hJ⟩ := edgeSubsetGraph_adj_iff.mp huv
              have hj_ne : j.1 ≠ j₀ := by
                intro hEq
                have hjfin : j = ⟨j₀, hj₀_lt⟩ := Fin.ext hEq
                rw [hjfin] at hJ
                rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj₀_joins with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact hu_ne (h1.symm.trans h3)
                · exact hv_ne (h2.symm.trans h4)
                · exact hv_ne (h1.symm.trans h3)
                · exact hu_ne (h2.symm.trans h4)
              have hadj' : ((edgeSubsetGraph Q E').adj.induce (P' : Set ℕ)).Adj ⟨u.1, hu⟩ ⟨v.1, hv'⟩ :=
                edgeSubsetGraph_adj_iff.mpr ⟨hne, j, Finset.mem_erase.mpr ⟨hj_ne, hjE⟩, hJ⟩
              exact hadj'.reachable.trans (ih (fun w hw => hno w (by simp [hw])) hv' hr')
          exact hlift q hq_no_a hz ha'_P'
        exact (hreach_a' x.1 x.2).trans (hreach_a' y.1 y.2).symm
      -- Verify degrees in `E'` on `P'` for `(a', b)`.
      have hdeg' : ∀ v ∈ P',
          let deg := (E'.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v).card
          if a' = b then (v = a' → deg = 0) ∧ (v ≠ a' → deg = 2)
          else ((v = a' ∨ v = b) → deg = 1) ∧ (v ≠ a' → v ≠ b → deg = 2) := by
        intro v hv
        have hv_ne_a : v ≠ a := (Finset.mem_erase.mp hv).1
        have hvP : v ∈ P := Finset.mem_of_mem_erase hv
        have hdv := hdeg v hvP
        simp only [hab, ↓reduceIte] at hdv
        -- Relate the filtered degree set in `E'` to that in `E_P`.
        let S_old := E_P.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v
        let S_new := E'.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v
        have hdv' : (v = a ∨ v = b → S_old.card = 1) ∧ (v ≠ a → v ≠ b → S_old.card = 2) := hdv
        have hS_eq : S_new = S_old.erase j₀ := by
          ext j; simp only [S_new, S_old, E', Finset.mem_filter, Finset.mem_erase]; exact and_assoc
        have hj₀_in_old : j₀ ∈ S_old ↔ v = a' := by
          simp only [S_old, Finset.mem_filter, hj₀E, true_and]
          constructor
          · rintro ⟨_, h1 | h2⟩ <;> rcases hj₀_joins with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact absurd (h1.symm.trans h3) hv_ne_a
            · exact h1.symm.trans h3
            · exact h2.symm.trans h4
            · exact absurd (h2.symm.trans h4) hv_ne_a
          · rintro rfl
            refine ⟨hj₀_lt, ?_⟩
            rcases hj₀_joins with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
        have hcard_rel : S_new.card = if v = a' then S_old.card - 1 else S_old.card := by
          rw [hS_eq]
          split_ifs with hva'
          · exact Finset.card_erase_of_mem (hj₀_in_old.mpr hva')
          · rw [Finset.erase_eq_of_notMem (mt hj₀_in_old.mp hva')]
        dsimp only
        change if a' = b then (v = a' → S_new.card = 0) ∧ (v ≠ a' → S_new.card = 2)
          else ((v = a' ∨ v = b) → S_new.card = 1) ∧ (v ≠ a' → v ≠ b → S_new.card = 2)
        rw [hcard_rel]
        by_cases ha'b : a' = b
        · subst ha'b
          simp only [↓reduceIte]
          by_cases hva' : v = a'
          · subst hva'
            simp only [↓reduceIte]
            exact ⟨fun _ => by have := hdv'.1 (Or.inr rfl); omega, fun h => (h rfl).elim⟩
          · simp only [hva', ↓reduceIte]
            exact ⟨fun h => h.elim, fun _ => hdv'.2 hv_ne_a hva'⟩
        · simp only [ha'b, ↓reduceIte]
          by_cases hva' : v = a'
          · subst hva'
            simp only [↓reduceIte]
            exact ⟨fun _ => by have := hdv'.2 hv_ne_a ha'b; omega, fun h _ => (h rfl).elim⟩
          · simp only [hva', ↓reduceIte]
            refine ⟨fun h => ?_, fun _ h2 => hdv'.2 hv_ne_a h2⟩
            rcases h with h1 | rfl
            · exact h1.elim
            · exact hdv'.1 (Or.inr rfl)
      obtain ⟨l', hl'_ne, hl'_nd, hl'_to, hl'_head, hl'_last, hl'_adj⟩ :=
        ih P'.card hcard' P' E' a' b rfl (Finset.Subset.trans (Finset.erase_subset _ _) hP_sub)
          (Finset.Subset.trans (Finset.erase_subset _ _) hEP_sub) hE'_in hconn' ha'_P' hb_P' hdeg'
      have ha_not_l' : a ∉ l' := by
        intro h; have : a ∈ P' := hl'_to ▸ List.mem_toFinset.mpr h
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨a :: l', List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not_l', hl'_nd⟩, ?_, rfl, ?_, ?_⟩
      · ext x; simp only [List.toFinset_cons, Finset.mem_insert, hl'_to, P', Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
      · simp [List.getLast_cons hl'_ne, hl'_last]
      · intro i hi
        cases i with
        | zero =>
          have hpos : 0 < l'.length := List.length_pos_of_ne_nil hl'_ne
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [← List.head_eq_getElem_zero hl'_ne, hl'_head]
          exact haa'_adj
        | succ m =>
          have hstep := hl'_adj m (by simp at hi; omega)
          obtain ⟨hne, j, hjE', hJ⟩ := edgeSubsetGraph_adj_iff.mp hstep
          exact edgeSubsetGraph_adj_iff.mpr ⟨hne, j, Finset.mem_of_mem_erase hjE', hJ⟩

/-! ### MSO₂ formula for the square-grid query -/

@[expose] public section

/-- Auxiliary MSO₂ predicate: vertex `x` is incident to at least `1` and at most `2` — specifically
exactly `2` — distinct edges of `Y`. -/
def Mso.Formula.degTwoInE {lv le nv ne nV nE : ℕ} (x : Fin nv) (Y : Fin nE) :
    Mso.Formula lv le nv ne nV nE :=
  .exE (.exE
    (.and (.eMem 1 Y)
      (.and (.eMem 0 Y)
        (.and (.neg (.eEq 1 0))
          (.and (.inc x 1)
            (.and (.inc x 0)
              (.allE (.imp (.and (.eMem 0 Y) (.inc x 0))
                (.or (.eEq 0 2) (.eEq 0 1))))))))))

/-- Auxiliary MSO₂ predicate: there is a unique edge `e ∈ Y` with one endpoint in `A` and the
other endpoint in `B` (where `A` and `B` are disjoint vertex sets). -/
def Mso.Formula.uniqueEdgeBetweenInE {lv le nv ne nV nE : ℕ} (A B : Fin nV) (Y : Fin nE) :
    Mso.Formula lv le nv ne nV nE :=
  .exE (.and (.eMem 0 Y)
    (.and (.exV (.and (.vMem 0 A) (.inc 0 0)))
      (.and (.exV (.and (.vMem 0 B) (.inc 0 0)))
        (.allE (.imp
          (.and (.eMem 0 Y)
            (.and (.exV (.and (.vMem 0 A) (.inc 0 0)))
              (.exV (.and (.vMem 0 B) (.inc 0 0)))))
          (.eEq 0 1))))))

/-- Auxiliary MSO₂ predicate: no edge `e ∈ Y` joins a vertex of `A` to a vertex of `B`. -/
def Mso.Formula.noEdgeBetweenInE {lv le nv ne nV nE : ℕ} (A B : Fin nV) (Y : Fin nE) :
    Mso.Formula lv le nv ne nV nE :=
  .allE (.neg (.and (.eMem 0 Y)
    (.and (.exV (.and (.vMem 0 A) (.inc 0 0)))
      (.exV (.and (.vMem 0 B) (.inc 0 0))))))

/-- Auxiliary MSO₂ predicate: `V_L ∩ B_k` is nonempty and connected using edges of `E_L` wholly
inside `B_k`. -/
def Mso.Formula.segConnectedInE {lv le nv ne nV nE : ℕ} (VL Bk : Fin nV) (EL : Fin nE) :
    Mso.Formula lv le nv ne nV nE :=
  .exVS (.and
    (.allV (.iff (.vMem 0 0) (.and (.vMem 0 VL.succ) (.vMem 0 Bk.succ))))
    (.vConnectedInE 0 EL))

/-- **Square-grid MSO₂ query** (Claim 9.C, Section 9):
a fixed MSO₂ formula over `(2, 1)`-labelled graphs (`vLabel = 1` marks the suffix vertex `y`) with
`1` free vertex-set variable `X` (reporting `{x}` for a centre-branch vertex `x`).

Quantifier layout inside `squareGridQuery p`:
- outer free vertex-set variable `X` (shifted to index `h² + 3`),
- `exVSN (h * h)` binds grid branches `B_0, …, B_{h² - 1}`,
- then `exVS` binds `V_L`, `exVS` binds `B`, `exVS` binds `Pkt = B ∪ V_L`, `exES` binds `E_L`.
Inside the body, vertex-set indices are:
- `0` = `Pkt`, `1` = `B`, `2` = `V_L`, `3 + i` = `B_i` (`i < h²`), `3 + h²` = `X`;
and edge-set index `0` = `E_L`. -/
def squareGridQuery (p : ℕ) : Mso.Formula 2 1 0 0 1 0 :=
  let h := hParam p
  let N := h * h
  let L := ringLen h 0
  let cIdx := gridVertex h (gridCenterRow p) (gridCenterRow p)
  -- Vertex-set index helpers inside the inner body (nV = 1 + N + 3).
  let iPkt : Fin (1 + N + 3) := ⟨0, by omega⟩
  let iB   : Fin (1 + N + 3) := ⟨1, by omega⟩
  let iVL  : Fin (1 + N + 3) := ⟨2, by omega⟩
  let iBr  (g : Fin N) : Fin (1 + N + 3) := ⟨3 + g.1, by omega⟩
  let iX   : Fin (1 + N + 3) := ⟨3 + N, by omega⟩
  let iEL  : Fin 1 := ⟨0, by omega⟩
  let gRing (k : Fin L) : Fin N := ⟨ringVert h 0 k.1, ringVert_lt (by unfold h; have := hParam_ge_five p; omega) k.2⟩
  let gCtr : Fin N := ⟨cIdx, gridVertex_lt (by have := hParam_eq p; omega) (by have := hParam_eq p; omega)⟩
  let inner : Mso.Formula 2 1 0 0 (1 + N + 3) 1 :=
    Mso.Formula.conj
      [ -- 1. Each grid branch `B_g` is induced-connected.
        Mso.Formula.conj ((List.finRange N).map fun g => Mso.Formula.vConnected (iBr g)),
        -- 2. Grid branches are pairwise disjoint.
        Mso.Formula.conj ((List.finRange N).flatMap fun g₁ =>
          (List.finRange N).filterMap fun g₂ =>
            if g₁.1 < g₂.1 then some (Mso.Formula.vDisjoint (iBr g₁) (iBr g₂)) else none),
        -- 3. Grid adjacencies between branches.
        Mso.Formula.conj ((grid h h).edges.filterMap fun e =>
          if he : e.1 < N ∧ e.2 < N then
            some (.exV (.exV (.and (.vMem 1 (iBr ⟨e.1, he.1⟩))
              (.and (.vMem 0 (iBr ⟨e.2, he.2⟩)) (Mso.Formula.adj 1 0)))))
          else none),
        -- 4. `V_L` is contained in the union of the outer cycle branches.
        .allV (.imp (.vMem 0 iVL)
          (Mso.Formula.disj ((List.finRange L).map fun k => .vMem 0 (iBr (gRing k))))),
        -- 5. Every edge in `E_L` has both endpoints in `V_L` and is not a loop.
        .allE (.imp (.eMem 0 iEL)
          (.exV (.exV (.and (.neg (.vEq 1 0))
            (.and (.vMem 1 iVL) (.and (.vMem 0 iVL) (.and (.inc 1 0) (.inc 0 0)))))))),
        -- 6. Every vertex in `V_L` has `E_L`-degree exactly 2.
        .allV (.imp (.vMem 0 iVL) (Mso.Formula.degTwoInE 0 iEL)),
        -- 7. For each outer cycle branch `k`, `V_L ∩ B(g_k)` is connected in `E_L`.
        Mso.Formula.conj ((List.finRange L).map fun k =>
          Mso.Formula.segConnectedInE iVL (iBr (gRing k)) iEL),
        -- 8. Unique `E_L`-edge between consecutive outer cycle branches, and none between
        -- non-consecutive ones.
        Mso.Formula.conj ((List.finRange L).map fun k =>
          Mso.Formula.uniqueEdgeBetweenInE (iBr (gRing k))
            (iBr (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩)) iEL),
        Mso.Formula.conj ((List.finRange L).flatMap fun k₁ =>
          (List.finRange L).filterMap fun k₂ =>
            if k₁.1 < k₂.1 ∧ k₂.1 ≠ (k₁.1 + 1) % L ∧ k₁.1 ≠ (k₂.1 + 1) % L then
              some (Mso.Formula.noEdgeBetweenInE (iBr (gRing k₁)) (iBr (gRing k₂)) iEL)
            else none),
        -- 9. `B` is the component of `Q - V_L` containing the centre branch.
        Mso.Formula.isCompOff iB iVL,
        Mso.Formula.vSubset (iBr gCtr) iB,
        -- 10. `Pkt = B ∪ V_L`, avoids vertex label `1` (the suffix marker `y`), and excludes `K_5, K_{3,3}`.
        .allV (.iff (.vMem 0 iPkt) (.or (.vMem 0 iB) (.vMem 0 iVL))),
        .allV (.imp (.vMem 0 iPkt) (.neg (.vLab ⟨1, by omega⟩ 0))),
        Mso.Formula.noK5NoK33In iPkt,
        -- 11. `X` is a singleton subset of the centre branch.
        Mso.Formula.vSingleton iX,
        Mso.Formula.vSubset iX (iBr gCtr) ]
  Mso.Formula.exVSN N (.exVS (.exVS (.exVS (.exES inner))))

end

/-! ### Semantics of auxiliary MSO₂ predicates and Claim 9.C -/

private theorem sat_degTwoInE {lv le nv ne nV nE : ℕ} {L : Mso.LabelledGraph}
    {ρ : Mso.Env nv ne nV nE} {x : Fin nv} {Y : Fin nE}
    (hY : ρ.E Y ⊆ Finset.range L.graph.m) :
    (Mso.Formula.degTwoInE x Y : Mso.Formula lv le nv ne nV nE).Sat L ρ ↔
      ((ρ.E Y).filter fun j => ∃ hj : j < L.graph.m,
        (L.graph.edge ⟨j, hj⟩).1 = ρ.v x ∨ (L.graph.edge ⟨j, hj⟩).2 = ρ.v x).card = 2 := by
  classical
  let S := (ρ.E Y).filter fun j => ∃ hj : j < L.graph.m,
    (L.graph.edge ⟨j, hj⟩).1 = ρ.v x ∨ (L.graph.edge ⟨j, hj⟩).2 = ρ.v x
  change _ ↔ S.card = 2
  simp only [Mso.Formula.degTwoInE, Mso.Formula.Sat, Mso.Formula.sat_allE, Mso.Formula.sat_imp,
    Mso.Formula.sat_or, Mso.Env.consE, Fin.cons_zero]
  constructor
  · rintro ⟨e₁, he₁, e₂, he₂, he1Y, he2Y, hne, hinc1, hinc2, huniq⟩
    have hc1 : (Fin.cons e₂ (Fin.cons e₁ ρ.e) : Fin (ne + 2) → ℕ) 1 = e₁ := rfl
    have hc2 : ∀ j, (Fin.cons j (Fin.cons e₂ (Fin.cons e₁ ρ.e)) : Fin (ne + 3) → ℕ) 2 = e₁ := fun _ => rfl
    have hc3 : ∀ j, (Fin.cons j (Fin.cons e₂ (Fin.cons e₁ ρ.e)) : Fin (ne + 3) → ℕ) 1 = e₂ := fun _ => rfl
    simp only [hc1] at he1Y hne hinc1
    have hS_eq : S = {e₁, e₂} := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hjY, hj, hinc⟩
        have h := huniq j hj ⟨hjY, hj, hinc⟩
        rwa [hc2 j, hc3 j] at h
      · rintro (rfl | rfl)
        · exact ⟨he1Y, hinc1⟩
        · exact ⟨he2Y, hinc2⟩
    rw [hS_eq, Finset.card_pair hne]
  · intro hcard
    obtain ⟨e₁, e₂, hne, hEq⟩ := Finset.card_eq_two.mp hcard
    have he1S : e₁ ∈ S := hEq ▸ Finset.mem_insert_self e₁ {e₂}
    have he2S : e₂ ∈ S := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    obtain ⟨he1Y, hinc1⟩ := Finset.mem_filter.mp he1S
    obtain ⟨he2Y, hinc2⟩ := Finset.mem_filter.mp he2S
    refine ⟨e₁, Finset.mem_range.mp (hY he1Y), e₂, Finset.mem_range.mp (hY he2Y),
      he1Y, he2Y, hne, hinc1, hinc2, fun j _ ⟨hjY, hinc⟩ => ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjY, hinc⟩
    rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hjS
    exact hjS

private theorem sat_uniqueEdgeBetweenInE {lv le nv ne nV nE : ℕ} {L : Mso.LabelledGraph}
    {ρ : Mso.Env nv ne nV nE} {A B : Fin nV} {Y : Fin nE}
    (hA : ρ.V A ⊆ Finset.range L.graph.n) (hB : ρ.V B ⊆ Finset.range L.graph.n)
    (_hY : ρ.E Y ⊆ Finset.range L.graph.m) :
    (Mso.Formula.uniqueEdgeBetweenInE A B Y : Mso.Formula lv le nv ne nV nE).Sat L ρ ↔
      ∃! j : Fin L.graph.m, j.1 ∈ ρ.E Y ∧
        (∃ u ∈ ρ.V A, (L.graph.edge j).1 = u ∨ (L.graph.edge j).2 = u) ∧
        (∃ v ∈ ρ.V B, (L.graph.edge j).1 = v ∨ (L.graph.edge j).2 = v) := by
  simp only [Mso.Formula.uniqueEdgeBetweenInE, Mso.Formula.Sat, Mso.Formula.sat_allE,
    Mso.Formula.sat_imp, Mso.Env.consE, Mso.Env.consV, Fin.cons_zero]
  constructor
  · rintro ⟨e, he, heY, ⟨u, _, huA, _, huinc⟩, ⟨v, _, hvB, _, hvinc⟩, huniq⟩
    refine ⟨⟨e, he⟩, ⟨heY, ⟨u, huA, huinc⟩, ⟨v, hvB, hvinc⟩⟩, fun j ⟨hjY, ⟨u', hu', hu'i⟩, ⟨v', hv', hv'i⟩⟩ => ?_⟩
    exact Fin.ext (huniq j.1 j.2 ⟨hjY, ⟨u', Finset.mem_range.mp (hA hu'), hu', j.2, hu'i⟩,
      ⟨v', Finset.mem_range.mp (hB hv'), hv', j.2, hv'i⟩⟩)
  · rintro ⟨j, ⟨hjY, ⟨u, huA, huinc⟩, ⟨v, hvB, hvinc⟩⟩, huniq⟩
    refine ⟨j.1, j.2, hjY, ⟨u, Finset.mem_range.mp (hA huA), huA, j.2, huinc⟩,
      ⟨v, Finset.mem_range.mp (hB hvB), hvB, j.2, hvinc⟩,
      fun e he ⟨heY, ⟨u', _, hu', _, hu'i⟩, ⟨v', _, hv', _, hv'i⟩⟩ => ?_⟩
    exact congrArg Fin.val (huniq ⟨e, he⟩ ⟨heY, ⟨u', hu', hu'i⟩, ⟨v', hv', hv'i⟩⟩)

private theorem sat_noEdgeBetweenInE {lv le nv ne nV nE : ℕ} {L : Mso.LabelledGraph}
    {ρ : Mso.Env nv ne nV nE} {A B : Fin nV} {Y : Fin nE}
    (hA : ρ.V A ⊆ Finset.range L.graph.n) (hB : ρ.V B ⊆ Finset.range L.graph.n) :
    (Mso.Formula.noEdgeBetweenInE A B Y : Mso.Formula lv le nv ne nV nE).Sat L ρ ↔
      ∀ j : Fin L.graph.m, j.1 ∈ ρ.E Y →
        ¬ ((∃ u ∈ ρ.V A, (L.graph.edge j).1 = u ∨ (L.graph.edge j).2 = u) ∧
           (∃ v ∈ ρ.V B, (L.graph.edge j).1 = v ∨ (L.graph.edge j).2 = v)) := by
  simp only [Mso.Formula.noEdgeBetweenInE, Mso.Formula.Sat, Mso.Formula.sat_allE,
    Mso.Env.consE, Mso.Env.consV, Fin.cons_zero]
  constructor
  · intro h j hjY ⟨⟨u, huA, hui⟩, ⟨v, hvB, hvi⟩⟩
    exact h j.1 j.2 ⟨hjY, ⟨u, Finset.mem_range.mp (hA huA), huA, j.2, hui⟩,
      ⟨v, Finset.mem_range.mp (hB hvB), hvB, j.2, hvi⟩⟩
  · intro h e he ⟨heY, ⟨u, _, huA, _, hui⟩, ⟨v, _, hvB, _, hvi⟩⟩
    exact h ⟨e, he⟩ heY ⟨⟨u, huA, hui⟩, ⟨v, hvB, hvi⟩⟩

private theorem sat_segConnectedInE {lv le nv ne nV nE : ℕ} {L : Mso.LabelledGraph}
    {ρ : Mso.Env nv ne nV nE} {VL Bk : Fin nV} {EL : Fin nE}
    (hVL : ρ.V VL ⊆ Finset.range L.graph.n) :
    (Mso.Formula.segConnectedInE VL Bk EL : Mso.Formula lv le nv ne nV nE).Sat L ρ ↔
      (edgeSubsetGraph L.graph (ρ.E EL)).IsConnectedSet ((ρ.V VL ∩ ρ.V Bk : Finset ℕ) : Set ℕ) := by
  simp only [Mso.Formula.segConnectedInE, Mso.Formula.Sat, Mso.Formula.sat_allV,
    Mso.Formula.sat_iff, Mso.Env.consVS, Mso.Env.consV, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨S, hS_sub, hS_iff, hconn⟩
    have hS_eq : S = ρ.V VL ∩ ρ.V Bk := by
      ext v; rw [Finset.mem_inter]
      constructor
      · intro hv; exact (hS_iff v (Finset.mem_range.mp (hS_sub hv))).mp hv
      · rintro ⟨h1, h2⟩; exact (hS_iff v (Finset.mem_range.mp (hVL h1))).mpr ⟨h1, h2⟩
    have hsub0 : (ρ.consVS S).V 0 ⊆ Finset.range L.graph.n := by simpa [Mso.Env.consVS] using hS_sub
    have := (Mso.Formula.sat_vConnectedInE hsub0).mp hconn
    simpa [Mso.Env.consVS, hS_eq] using this
  · intro hconn
    refine ⟨ρ.V VL ∩ ρ.V Bk, Finset.Subset.trans Finset.inter_subset_left hVL,
      fun u _ => by simp [Finset.mem_inter], ?_⟩
    have hsub0 : (ρ.consVS (ρ.V VL ∩ ρ.V Bk)).V 0 ⊆ Finset.range L.graph.n := by
      simpa [Mso.Env.consVS] using Finset.Subset.trans Finset.inter_subset_left hVL
    change (Mso.Formula.vConnectedInE 0 EL).Sat L (ρ.consVS (ρ.V VL ∩ ρ.V Bk))
    rw [Mso.Formula.sat_vConnectedInE hsub0]
    simpa [Mso.Env.consVS] using hconn

/-- `residualGraph Q U` is simple whenever `Q` is simple. -/
theorem residualGraph_isSimple {Q : Graph} (hQ : Q.IsSimple) (U : Finset ℕ) :
    (residualGraph Q U).IsSimple := by
  refine ⟨residualGraph_isValid hQ.1 U, fun e he => hQ.2.1 e (TreeDecomp.mem_edgesIn.mp he).1, ?_⟩
  exact hQ.2.2.sublist ((List.filter_sublist).map _)

/-- Helper: `completeGraph 5` has no isolated vertices. -/
private theorem completeGraph5_noIso : ∀ x < (completeGraph 5).n, ∃ y < (completeGraph 5).n,
    (completeGraph 5).adj.Adj x y := by
  intro x hx
  have hx5 : x < 5 := hx
  match x, hx5 with
  | 0, _ => exact ⟨1, by decide, by decide, (0, 1), by decide, Or.inl ⟨rfl, rfl⟩⟩
  | 1, _ => exact ⟨0, by decide, by decide, (0, 1), by decide, Or.inr ⟨rfl, rfl⟩⟩
  | 2, _ => exact ⟨0, by decide, by decide, (0, 2), by decide, Or.inr ⟨rfl, rfl⟩⟩
  | 3, _ => exact ⟨0, by decide, by decide, (0, 3), by decide, Or.inr ⟨rfl, rfl⟩⟩
  | 4, _ => exact ⟨0, by decide, by decide, (0, 4), by decide, Or.inr ⟨rfl, rfl⟩⟩

/-- Helper: `completeBipartite 3 3` has no isolated vertices. -/
private theorem completeBipartite33_noIso : ∀ x < (completeBipartite 3 3).n,
    ∃ y < (completeBipartite 3 3).n, (completeBipartite 3 3).adj.Adj x y := by
  intro x hx
  have hx6 : x < 6 := hx
  match x, hx6 with
  | 0, _ => exact ⟨3, by decide, by decide, (0, 3), by decide, Or.inl ⟨rfl, rfl⟩⟩
  | 1, _ => exact ⟨3, by decide, by decide, (1, 3), by decide, Or.inl ⟨rfl, rfl⟩⟩
  | 2, _ => exact ⟨3, by decide, by decide, (2, 3), by decide, Or.inl ⟨rfl, rfl⟩⟩
  | 3, _ => exact ⟨0, by decide, by decide, (0, 3), by decide, Or.inr ⟨rfl, rfl⟩⟩
  | 4, _ => exact ⟨0, by decide, by decide, (0, 4), by decide, Or.inr ⟨rfl, rfl⟩⟩
  | 5, _ => exact ⟨0, by decide, by decide, (0, 5), by decide, Or.inr ⟨rfl, rfl⟩⟩

private theorem squareGridQuery_sat_mp (p : ℕ)
    {L_Q : Mso.LabelledGraph} (hSimp : L_Q.graph.IsSimple) (hVal : L_Q.IsValid 2 1)
    {y : ℕ} (hy : ∀ v (hv : v < L_Q.vLabel.length), L_Q.vLabel[v]'hv = 1 ↔ v = y)
    (A : Mso.Assignment 1 0) :
    (squareGridQuery p).Satisfies L_Q A →
      ∃ x < L_Q.graph.n, A.vSets 0 = {x} ∧ Nonempty (SquareGridHit p L_Q.graph y x) := by
    classical
    let Q := L_Q.graph
    let h := hParam p
    let N := h * h
    let L := ringLen h 0
    let cIdx := gridVertex h (gridCenterRow p) (gridCenterRow p)
    have hh5 : 5 ≤ h := hParam_ge_five p
    have hL8 : 8 ≤ L := ringLen_pos (by omega)
    have hc_lt : gridCenterRow p < h := by have := hParam_eq p; omega
    have hcIdx_lt : cIdx < N := gridVertex_lt hc_lt hc_lt
    have hQ_val : Q.IsValid := hSimp.1
    rintro ⟨hA_val, hsat⟩
    simp only [squareGridQuery, Mso.Formula.sat_exVSN, Mso.Formula.Sat] at hsat
    obtain ⟨br, hbr_sub, VL, hVL_sub, B, hB_sub, Pkt, hPkt_sub, EL, hEL_sub, hbody⟩ := hsat
    let ρ₀ := ((((A.toEnv.prependVS br).consVS VL).consVS B).consVS Pkt).consES EL
    change Mso.Formula.Sat L_Q ρ₀ _ at hbody
    rw [Mso.Formula.sat_conj] at hbody
    -- Directly unpack the list conjunction via `List.forall_mem_cons`.
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hbody
    rcases hbody with ⟨h1_conn, h2_disj, h3_adj, h4_VL_in, h5_EL_in, h6_deg2,
      h7_seg_conn, h8a_uniq, h8b_no_nonadj, h9a_comp, h9b_ctr, h10a_Pkt, h10b_noy, h10c_plan,
      h11a_sing, h11b_Xsub⟩
    have hV_Pkt : ρ₀.V ⟨0, by omega⟩ = Pkt := rfl
    have hV_B   : ρ₀.V ⟨1, by omega⟩ = B := rfl
    have hV_VL  : ρ₀.V ⟨2, by omega⟩ = VL := rfl
    have hV_Br  : ∀ (k : ℕ) (hk : k < hParam p * hParam p),
        ρ₀.V ⟨3 + k, by have : k < N := hk; omega⟩ = br ⟨k, hk⟩ := fun k hk => by
      have hkN : k < N := hk
      have hidx : (⟨3 + k, by omega⟩ : Fin (1 + N + 3)) =
          Fin.succ (Fin.succ (Fin.succ (Mso.Formula.boundVS (nV := 1) ⟨k, hkN⟩))) := by
        ext; simp [Mso.Formula.boundVS]; omega
      rw [hidx]; simp only [ρ₀, Mso.Env.consES, Mso.Env.consVS, Fin.cons_succ]
      exact Mso.Env.prependVS_V_bound _ br ⟨k, hkN⟩
    have hV_X   : ρ₀.V ⟨3 + N, by dsimp [N, h]; omega⟩ = A.vSets 0 := by
      have hidx : (⟨3 + N, by dsimp [N, h]; omega⟩ : Fin (1 + (hParam p * hParam p) + 3)) =
          Fin.succ (Fin.succ (Fin.succ (Mso.Formula.shiftVS (hParam p * hParam p) ⟨0, by omega⟩))) := by
        ext; simp [Mso.Formula.shiftVS, N, h]; omega
      rw [hidx]; simp only [ρ₀, Mso.Env.consES, Mso.Env.consVS, Fin.cons_succ]
      exact Mso.Env.prependVS_V_shift _ br ⟨0, by omega⟩
    have hE_EL  : ρ₀.E ⟨0, by omega⟩ = EL := rfl
    -- 1. Build the `grid h h` minor model `M` from `br`.
    rw [Mso.Formula.sat_conj] at h1_conn h2_disj h3_adj h7_seg_conn h8a_uniq h8b_no_nonadj
    have hbr_conn : ∀ g : Fin N, Q.IsConnectedSet (br g : Set ℕ) := fun g => by
      have hsat_g := h1_conn _ (List.mem_map.mpr ⟨g, List.mem_finRange g, rfl⟩)
      have := (Mso.Formula.sat_vConnected (by rw [hV_Br g.1 g.2]; exact hbr_sub g)).mp hsat_g
      rwa [hV_Br g.1 g.2] at this
    have hbr_disj : ∀ g₁ g₂ : Fin N, g₁ ≠ g₂ → Disjoint (br g₁) (br g₂) := fun g₁ g₂ hne => by
      have hlt_case : ∀ a b : Fin N, a.1 < b.1 → Disjoint (br a) (br b) := fun a b hab => by
        have hmem := h2_disj _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp only [hab, ↓reduceIte]; rfl⟩⟩)
        have := (Mso.Formula.sat_vDisjoint (by rw [hV_Br a.1 a.2]; exact hbr_sub a)).mp hmem
        rwa [hV_Br a.1 a.2, hV_Br b.1 b.2] at this
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hlt_case g₁ g₂ hlt
      · exact (hlt_case g₂ g₁ hgt).symm
    obtain ⟨M, hM, hM_eq⟩ := exists_minorModel_of_branches (G := Q) (grid_isValid h h)
      (fun g => (br g).toList)
      (fun g v hv => Finset.mem_range.mp (hbr_sub g (Finset.mem_toList.mp hv)))
      (fun g => by have hset : {v | v ∈ (br g).toList} = (br g : Set ℕ) := by ext v; simp
                   rw [hset]; exact hbr_conn g)
      (fun g₁ g₂ hne => by
        rw [Set.disjoint_left]; intro v h1 h2
        exact Finset.disjoint_left.mp (hbr_disj g₁ g₂ hne) (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2))
      (fun j => by
        obtain ⟨h1e, h2e⟩ := grid_isValid h h ((grid h h).edge j) (List.getElem_mem j.2)
        refine ⟨h1e, h2e, ?_⟩
        have h1N : ((grid h h).edge j).1 < hParam p * hParam p := h1e
        have h2N : ((grid h h).edge j).2 < hParam p * hParam p := h2e
        have hmem := h3_adj
          (.exV (.exV (.and (.vMem 1 ⟨3 + ((grid h h).edge j).1, by omega⟩)
            (.and (.vMem 0 ⟨3 + ((grid h h).edge j).2, by omega⟩) (Mso.Formula.adj 1 0)))))
          (List.mem_filterMap.mpr ⟨(grid h h).edge j, List.getElem_mem j.2,
            by split_ifs with hif; rfl; exact (hif ⟨h1N, h2N⟩).elim⟩)
        obtain ⟨u, _, v, _, hu, hv, huv⟩ := hmem
        rw [Mso.Formula.sat_adj] at huv
        simp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero] at hu hv huv
        rw [hV_Br _ h1N] at hu
        rw [hV_Br _ h2N] at hv
        exact ⟨u, Finset.mem_toList.mpr hu, v, Finset.mem_toList.mpr hv, huv⟩)
    have hM_br_iff : ∀ (g : Fin N) (v : ℕ), v ∈ M.branchSet g.1 ↔ v ∈ br g := fun g v => by
      rw [hM_eq g]; simp
    -- 2. Extract the perimeter cycle in the original graph `L_per : PhysicalPerimeter Q h 0 M` with
    -- `L_per.verts.toFinset = VL`.
    let gRing (k : Fin L) : Fin N := ⟨ringVert h 0 k.1, ringVert_lt (by omega) k.2⟩
    have hgRing_inj : ∀ k₁ k₂ : Fin L, gRing k₁ = gRing k₂ → k₁ = k₂ := fun k₁ k₂ hEq =>
      Fin.ext (ringVert_inj (by omega) k₁.2 k₂.2 (congrArg Fin.val hEq))
    -- Every edge of `EL` has both ends in `VL`.
    have hEL_ends : ∀ j ∈ EL, ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 ∈ VL ∧ (Q.edge ⟨j, hj⟩).2 ∈ VL := by
      intro j hj
      have hj_lt : j < Q.m := Finset.mem_range.mp (hEL_sub hj)
      rw [Mso.Formula.sat_allE] at h5_EL_in
      have := (Mso.Formula.sat_imp _ _).mp (h5_EL_in j hj_lt) hj
      obtain ⟨u, _, v, _, hne, huVL, hvVL, ⟨_, huinc⟩, ⟨_, hvinc⟩⟩ := this
      dsimp only [Mso.Formula.Sat, Mso.Env.consV, Mso.Env.consE, Fin.cons_zero, Fin.cons_succ] at hne huVL hvVL huinc hvinc
      rw [hV_VL] at huVL hvVL
      refine ⟨hj_lt, ?_, ?_⟩ <;> rcases huinc with h1 | h1 <;> rcases hvinc with h2 | h2
      · exact absurd (h1.symm.trans h2) hne
      · exact h1.symm ▸ huVL
      · exact h2.symm ▸ hvVL
      · exact absurd (h1.symm.trans h2) hne
      · exact absurd (h1.symm.trans h2) hne
      · exact h2.symm ▸ hvVL
      · exact h1.symm ▸ huVL
      · exact absurd (h1.symm.trans h2) hne
    -- Every vertex of `VL` lies in a unique outer cycle branch `br (gRing k)`.
    have hVL_cover : ∀ v ∈ VL, ∃ k : Fin L, v ∈ br (gRing k) := by
      intro v hv
      rw [Mso.Formula.sat_allV] at h4_VL_in
      have hsat := (Mso.Formula.sat_imp _ _).mp (h4_VL_in v (Finset.mem_range.mp (hVL_sub hv))) hv
      rw [Mso.Formula.sat_disj] at hsat
      obtain ⟨φ, hφ, hsatφ⟩ := hsat
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
      refine ⟨k, ?_⟩
      dsimp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero] at hsatφ
      have hEq := hV_Br (gRing k).1 (gRing k).2
      rwa [hEq] at hsatφ
    -- Unique `EL`-edge `eJoin k` between `br (gRing k)` and `br (gRing (k + 1))`.
    have hjoin_uniq : ∀ k : Fin L,
        ∃! j : Fin Q.m, j.1 ∈ EL ∧
          (∃ u ∈ br (gRing k), (Q.edge j).1 = u ∨ (Q.edge j).2 = u) ∧
          (∃ v ∈ br (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩),
            (Q.edge j).1 = v ∨ (Q.edge j).2 = v) := fun k => by
      have hsat := h8a_uniq _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      have h1 := hV_Br (gRing k).1 (gRing k).2
      have h2 := hV_Br (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩).1
        (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩).2
      have := (sat_uniqueEdgeBetweenInE (by rw [h1]; exact hbr_sub _)
        (by rw [h2]; exact hbr_sub _) (by rw [hE_EL]; exact hEL_sub)).mp hsat
      rw [hE_EL, h1, h2] at this
      exact this
    choose eJoin heJoin_spec heJoin_uniq using hjoin_uniq
    -- No `EL`-edge between non-consecutive outer cycle branches.
    have hno_nonadj : ∀ k₁ k₂ : Fin L,
        k₁ ≠ k₂ → k₂.1 ≠ (k₁.1 + 1) % L → k₁.1 ≠ (k₂.1 + 1) % L →
        ∀ j : Fin Q.m, j.1 ∈ EL →
          ¬ ((∃ u ∈ br (gRing k₁), (Q.edge j).1 = u ∨ (Q.edge j).2 = u) ∧
             (∃ v ∈ br (gRing k₂), (Q.edge j).1 = v ∨ (Q.edge j).2 = v)) := by
      intro k₁ k₂ hne h12 h21 j hj
      have hlt_case : ∀ a b : Fin L, a.1 < b.1 → b.1 ≠ (a.1 + 1) % L → a.1 ≠ (b.1 + 1) % L →
          ¬ ((∃ u ∈ br (gRing a), (Q.edge j).1 = u ∨ (Q.edge j).2 = u) ∧
             (∃ v ∈ br (gRing b), (Q.edge j).1 = v ∨ (Q.edge j).2 = v)) := by
        intro a b hab h1 h2
        have hmem := h8b_no_nonadj _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_filterMap.mpr ⟨b, List.mem_finRange b,
            by split_ifs with hif; rfl; exact (hif ⟨hab, h1, h2⟩).elim⟩⟩)
        have ha := hV_Br (gRing a).1 (gRing a).2
        have hb := hV_Br (gRing b).1 (gRing b).2
        have := (sat_noEdgeBetweenInE (by rw [ha]; exact hbr_sub _)
          (by rw [hb]; exact hbr_sub _)).mp hmem j (by rw [hE_EL]; exact hj)
        rw [ha, hb] at this
        exact this
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hlt_case k₁ k₂ hlt h12 h21
      · intro hpair; exact hlt_case k₂ k₁ hgt h21 h12 ⟨hpair.2, hpair.1⟩
    -- Extract the endpoints `bEnd k ∈ VL ∩ br (gRing k)` and `aNext k ∈ VL ∩ br (gRing (k+1))` of `eJoin k`.
    have heJoin_ends : ∀ k : Fin L,
        ∃ b ∈ VL ∩ br (gRing k),
          ∃ a ∈ VL ∩ br (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩),
            Joins (Q.edge (eJoin k)) b a := by
      intro k
      obtain ⟨heEL, ⟨u, hu, hui⟩, ⟨v, hv, hvi⟩⟩ := heJoin_spec k
      obtain ⟨_, h1VL, h2VL⟩ := hEL_ends (eJoin k).1 heEL
      have hk_ne : k ≠ ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ := fun h => by
        have hval := congrArg Fin.val h; dsimp only at hval
        by_cases hl : k.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hl] at hval; omega
        · have hEq : k.1 + 1 = L := by have := k.2; omega
          rw [hEq, Nat.mod_self] at hval; omega
      have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp
        (hbr_disj _ _ (fun heq => hk_ne (hgRing_inj _ _ heq))) hu (h ▸ hv)
      refine ⟨u, Finset.mem_inter.mpr ⟨?_, hu⟩, v, Finset.mem_inter.mpr ⟨?_, hv⟩, ?_⟩
      · rcases hui with h1 | h2; exact h1 ▸ h1VL; exact h2 ▸ h2VL
      · rcases hvi with h1 | h2; exact h1 ▸ h1VL; exact h2 ▸ h2VL
      · rcases hui with h1 | h1 <;> rcases hvi with h2 | h2
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) huv_ne
    choose bEnd hbEnd aNext haNext hJoin_ab using heJoin_ends
    let prev (k : Fin L) : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ (Fin.pos k)⟩
    have hprev_succ : ∀ k : Fin L, ((prev k).1 + 1) % L = k.1 := fun k => by
      have hk := k.2; dsimp only [prev]
      rw [Nat.mod_add_mod, show k.1 + L - 1 + 1 = k.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hsucc_prev : ∀ k : Fin L, prev ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ = k := fun k => by
      ext; have hk := k.2; dsimp only [prev]
      by_cases hl : k.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hl, show k.1 + 1 + L - 1 = k.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hEq : k.1 + 1 = L := by omega
        rw [hEq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    -- For each `k : Fin L`, apply `simplePath_of_deg_1_2` to `P_k = VL ∩ br (gRing k)`.
    have hseg_ex : ∀ k : Fin L,
        ∃ l : List ℕ, ∃ hne : l ≠ [], l.Nodup ∧ l.toFinset = VL ∩ br (gRing k) ∧
          l.head hne = aNext (prev k) ∧ l.getLast hne = bEnd k ∧
          ∀ i (hi : i + 1 < l.length), Q.adj.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
      intro k
      let Pk := VL ∩ br (gRing k)
      let Ek := EL.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 ∈ Pk ∧ (Q.edge ⟨j, hj⟩).2 ∈ Pk
      have ha_k : aNext (prev k) ∈ Pk := by
        have := haNext (prev k); simp only [hprev_succ k] at this; exact this
      have hb_k : bEnd k ∈ Pk := hbEnd k
      have hconn_k : (edgeSubsetGraph Q Ek).IsConnectedSet (Pk : Set ℕ) := by
        have hsat := h7_seg_conn _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
        have hc := (sat_segConnectedInE (by rw [hV_VL]; exact hVL_sub)).mp hsat
        rw [hV_VL, hV_Br (gRing k).1 (gRing k).2, hE_EL] at hc
        refine { nonempty := hc.nonempty, preconnected := fun x y => ?_ }
        obtain ⟨q⟩ := hc.preconnected x y
        refine ⟨q.map ⟨id, fun {u v} huv => ?_⟩⟩
        obtain ⟨hne, j, hjEL, hJ⟩ := edgeSubsetGraph_adj_iff.mp huv
        have h12 : (Q.edge j).1 ∈ Pk ∧ (Q.edge j).2 ∈ Pk := by
          rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ u.2, h2 ▸ v.2⟩
          · exact ⟨h1 ▸ v.2, h2 ▸ u.2⟩
        exact edgeSubsetGraph_adj_iff.mpr ⟨hne, j, Finset.mem_filter.mpr ⟨hjEL, j.2, h12⟩, hJ⟩
      -- Any `j ∈ EL` incident to `v ∈ Pk` is either in `Ek`, or equals `eJoin (prev k)` (iff `v = a_k`), or `eJoin k` (iff `v = b_k`).
      have heJoin_ne : eJoin (prev k) ≠ eJoin k := by
        intro hEq
        have h1 := (heJoin_spec (prev k)).2.1
        have h2 := (heJoin_spec k).2.2
        rw [hEq] at h1
        have hprev_ne_succ : prev k ≠ ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ := fun h => by
          have hval := congrArg Fin.val h; dsimp only [prev] at hval
          have hk := k.2
          by_cases h0 : k.1 = 0
          · rw [h0] at hval; simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
              Nat.mod_eq_of_lt (by omega : 1 < L)] at hval; omega
          · by_cases hl : k.1 + 1 < L
            · have hpm : (k.1 + L - 1) % L = k.1 - 1 := by
                calc (k.1 + L - 1) % L = ((k.1 - 1) + L) % L := by congr 1; omega
                  _ = (k.1 - 1) % L := Nat.add_mod_right _ _
                  _ = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hpm, Nat.mod_eq_of_lt hl] at hval; omega
            · have hEq' : k.1 + 1 = L := by omega
              rw [hEq', Nat.mod_self] at hval
              have hpm : (k.1 + L - 1) % L = k.1 - 1 := by
                calc (k.1 + L - 1) % L = ((k.1 - 1) + L) % L := by congr 1; omega
                  _ = (k.1 - 1) % L := Nat.add_mod_right _ _
                  _ = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hpm] at hval; omega
        have hprev_not_next : ((k.1 + 1) % L) ≠ ((prev k).1 + 1) % L := by
          rw [hprev_succ k]; intro h'; have hk := k.2
          by_cases hl : k.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hl] at h'; omega
          · have hEq' : k.1 + 1 = L := by omega
            rw [hEq', Nat.mod_self] at h'
            omega
        have hsucc_not_prev : (prev k).1 ≠ (((k.1 + 1) % L) + 1) % L := by
          intro h; have hk := k.2; dsimp only [prev] at h
          have h1' : ((k.1 + 1) % L + 1) % L = (k.1 + 2) % L := by rw [Nat.mod_add_mod]
          rw [h1'] at h
          have : (k.1 + L - 1 + 1) % L = ((k.1 + 2) % L + 1) % L := by rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]
          rw [show k.1 + L - 1 + 1 = k.1 + L by omega, Nat.add_mod_right, Nat.mod_add_mod] at this
          -- `k % L = (k + 3) % L`, impossible for `L ≥ 8`!
          have h3 : (k.1 + 3) % L ≠ k.1 % L := by
            by_cases hlt3 : k.1 + 3 < L
            · rw [Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hk]; omega
            · have hm : (k.1 + 3) % L = k.1 + 3 - L := by
                calc (k.1 + 3) % L = ((k.1 + 3 - L) + L) % L := by congr 1; omega
                  _ = (k.1 + 3 - L) % L := Nat.add_mod_right _ _
                  _ = k.1 + 3 - L := Nat.mod_eq_of_lt (by omega)
              rw [hm, Nat.mod_eq_of_lt hk]; omega
          exact h3 this.symm
        exact hno_nonadj (prev k) ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩
          hprev_ne_succ hprev_not_next hsucc_not_prev (eJoin k) (heJoin_spec k).1 ⟨h1, h2⟩
      have hdeg_k : ∀ v ∈ Pk,
          let deg := (Ek.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v).card
          if aNext (prev k) = bEnd k then (v = aNext (prev k) → deg = 0) ∧ (v ≠ aNext (prev k) → deg = 2)
          else ((v = aNext (prev k) ∨ v = bEnd k) → deg = 1) ∧ (v ≠ aNext (prev k) → v ≠ bEnd k → deg = 2) := by
        intro v hv
        have hvVL : v ∈ VL := (Finset.mem_inter.mp hv).1
        have hvBr : v ∈ br (gRing k) := (Finset.mem_inter.mp hv).2
        rw [Mso.Formula.sat_allV] at h6_deg2
        have hsat2 := (Mso.Formula.sat_imp _ _).mp (h6_deg2 v (Finset.mem_range.mp (hVL_sub hvVL))) hvVL
        have hdeg2 : (EL.filter fun j => ∃ hj : j < Q.m,
            (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v).card = 2 := by
          have := (sat_degTwoInE (by change EL ⊆ _; exact hEL_sub)).mp hsat2
          exact this
        let S_all := EL.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v
        let S_int := Ek.filter fun j => ∃ hj : j < Q.m, (Q.edge ⟨j, hj⟩).1 = v ∨ (Q.edge ⟨j, hj⟩).2 = v
        -- Classify `S_all \ S_int`: every edge in `S_all \ S_int` is either `eJoin (prev k)` (iff `v = aNext (prev k)`) or `eJoin k` (iff `v = bEnd k`).
        have hsub_int : S_int ⊆ S_all := fun j hj => by
          obtain ⟨hjEk, hinc⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjEk).1, hinc⟩
        have hdiff : S_all \ S_int =
            (if v = aNext (prev k) then {(eJoin (prev k)).1} else ∅) ∪
            (if v = bEnd k then {(eJoin k).1} else ∅) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hjAll, hjNotInt⟩
            obtain ⟨hjEL, hj_lt, hj_inc⟩ := Finset.mem_filter.mp hjAll
            obtain ⟨_, h1VL, h2VL⟩ := hEL_ends j hjEL
            have hnot_both : ¬ ((Q.edge ⟨j, hj_lt⟩).1 ∈ br (gRing k) ∧ (Q.edge ⟨j, hj_lt⟩).2 ∈ br (gRing k)) := by
              intro hboth
              apply hjNotInt
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjEL, hj_lt,
                Finset.mem_inter.mpr ⟨h1VL, hboth.1⟩, Finset.mem_inter.mpr ⟨h2VL, hboth.2⟩⟩, hj_lt, hj_inc⟩
            -- The other endpoint `w` of `j` lies in some `br (gRing k')` with `k' ≠ k`.
            have hother : ∃ w ∈ VL, w ∉ br (gRing k) ∧ Joins (Q.edge ⟨j, hj_lt⟩) v w := by
              rcases hj_inc with h1 | h2
              · refine ⟨(Q.edge ⟨j, hj_lt⟩).2, h2VL, fun hw => hnot_both ⟨h1.symm ▸ hvBr, hw⟩, Or.inl ⟨h1, rfl⟩⟩
              · refine ⟨(Q.edge ⟨j, hj_lt⟩).1, h1VL, fun hw => hnot_both ⟨hw, h2.symm ▸ hvBr⟩, Or.inr ⟨rfl, h2⟩⟩
            obtain ⟨w, hwVL, hw_not_k, hJvw⟩ := hother
            obtain ⟨k', hk'⟩ := hVL_cover w hwVL
            have hk'_ne : k' ≠ k := fun h => hw_not_k (h ▸ hk')
            have hw_inc : (Q.edge ⟨j, hj_lt⟩).1 = w ∨ (Q.edge ⟨j, hj_lt⟩).2 = w := by
              rcases hJvw with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
            -- By `hno_nonadj`, either `k'.1 = (k.1 + 1) % L` or `k.1 = (k'.1 + 1) % L`.
            have hconsec : k'.1 = (k.1 + 1) % L ∨ k.1 = (k'.1 + 1) % L := by
              by_contra hnc; push Not at hnc
              exact hno_nonadj k k' hk'_ne.symm hnc.1 hnc.2 ⟨j, hj_lt⟩ hjEL
                ⟨⟨v, hvBr, hj_inc⟩, ⟨w, hk', hw_inc⟩⟩
            rcases hconsec with hk'_next | hk'_prev
            · right
              have hk'_eq : k' = ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ := Fin.ext hk'_next
              have hj_eq : (⟨j, hj_lt⟩ : Fin Q.m) = eJoin k :=
                heJoin_uniq k ⟨j, hj_lt⟩ ⟨hjEL, ⟨v, hvBr, hj_inc⟩, ⟨w, hk'_eq ▸ hk', hw_inc⟩⟩
              have hv_eq : v = bEnd k := by
                have hJ1 := hJoin_ab k
                rw [← hj_eq] at hJ1
                rcases hJ1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJvw with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact h3.symm.trans h1
                · exfalso; exact hw_not_k (h3.symm.trans h1 ▸ (Finset.mem_inter.mp (hbEnd k)).2)
                · exfalso; exact hw_not_k (h4.symm.trans h2 ▸ (Finset.mem_inter.mp (hbEnd k)).2)
                · exact h4.symm.trans h2
              have hj_val : j = (eJoin k).1 := congrArg Fin.val hj_eq
              simp [hv_eq, hj_val]
            · left
              have hk'_eq : k' = prev k := by
                have h1 : k = ⟨(k'.1 + 1) % L, Nat.mod_lt _ (Fin.pos k')⟩ := Fin.ext hk'_prev
                rw [h1, hsucc_prev k']
              have hj_eq : (⟨j, hj_lt⟩ : Fin Q.m) = eJoin (prev k) :=
                heJoin_uniq (prev k) ⟨j, hj_lt⟩ ⟨hjEL, ⟨w, hk'_eq ▸ hk', hw_inc⟩,
                  ⟨v, by simp only [hprev_succ k]; exact hvBr, hj_inc⟩⟩
              have hv_eq : v = aNext (prev k) := by
                have hJ1 := hJoin_ab (prev k)
                rw [← hj_eq] at hJ1
                rcases hJ1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJvw with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exfalso
                  have : v ∈ br (gRing (prev k)) := h3.symm.trans h1 ▸ (Finset.mem_inter.mp (hbEnd (prev k))).2
                  exact Finset.disjoint_left.mp (hbr_disj _ _ (fun h => hk'_ne (hk'_eq.trans (hgRing_inj _ _ h))))
                    this hvBr
                · exact h4.symm.trans h2
                · exact h3.symm.trans h1
                · exfalso
                  have : v ∈ br (gRing (prev k)) := h4.symm.trans h2 ▸ (Finset.mem_inter.mp (hbEnd (prev k))).2
                  exact Finset.disjoint_left.mp (hbr_disj _ _ (fun h => hk'_ne (hk'_eq.trans (hgRing_inj _ _ h))))
                    this hvBr
              have hj_val : j = (eJoin (prev k)).1 := congrArg Fin.val hj_eq
              simp [hv_eq, hj_val]
          · rintro (h | h)
            · split_ifs at h with hva; swap; simp at h
              rw [Finset.mem_singleton] at h; subst h hva
              refine ⟨Finset.mem_filter.mpr ⟨(heJoin_spec (prev k)).1, (eJoin (prev k)).2, ?_⟩, ?_⟩
              · rcases hJoin_ab (prev k) with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
              · intro hmem
                have hEk := (Finset.mem_filter.mp hmem).1
                obtain ⟨_, _, h1Pk, h2Pk⟩ := Finset.mem_filter.mp hEk
                have hbp : bEnd (prev k) ∈ br (gRing (prev k)) := (Finset.mem_inter.mp (hbEnd (prev k))).2
                have hbk : bEnd (prev k) ∈ br (gRing k) := by
                  rcases hJoin_ab (prev k) with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact h1 ▸ (Finset.mem_inter.mp h1Pk).2
                  · exact h2 ▸ (Finset.mem_inter.mp h2Pk).2
                have hne_pk : prev k ≠ k := fun h => by
                  have hval := congrArg Fin.val h; dsimp only [prev] at hval; have hk := k.2
                  by_cases h0 : k.1 = 0
                  · rw [h0] at hval; simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hval; omega
                  · have hpm : (k.1 + L - 1) % L = k.1 - 1 := by
                      calc (k.1 + L - 1) % L = ((k.1 - 1) + L) % L := by congr 1; omega
                        _ = (k.1 - 1) % L := Nat.add_mod_right _ _
                        _ = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
                    rw [hpm] at hval; omega
                exact Finset.disjoint_left.mp (hbr_disj _ _ (fun h => hne_pk (hgRing_inj _ _ h))) hbp hbk
            · split_ifs at h with hvb; swap; simp at h
              rw [Finset.mem_singleton] at h; subst h hvb
              refine ⟨Finset.mem_filter.mpr ⟨(heJoin_spec k).1, (eJoin k).2, ?_⟩, ?_⟩
              · rcases hJoin_ab k with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
              · intro hmem
                have hEk := (Finset.mem_filter.mp hmem).1
                obtain ⟨_, _, h1Pk, h2Pk⟩ := Finset.mem_filter.mp hEk
                have han : aNext k ∈ br (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩) :=
                  (Finset.mem_inter.mp (haNext k)).2
                have hak : aNext k ∈ br (gRing k) := by
                  rcases hJoin_ab k with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact h2 ▸ (Finset.mem_inter.mp h2Pk).2
                  · exact h1 ▸ (Finset.mem_inter.mp h1Pk).2
                have hne_kn : k ≠ ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ := fun h => by
                  have hval := congrArg Fin.val h; dsimp only at hval; have hk := k.2
                  by_cases hl : k.1 + 1 < L
                  · rw [Nat.mod_eq_of_lt hl] at hval; omega
                  · have hEq : k.1 + 1 = L := by omega
                    rw [hEq, Nat.mod_self] at hval; omega
                exact Finset.disjoint_left.mp (hbr_disj _ _ (fun h => hne_kn (hgRing_inj _ _ h))) hak han
        have hsum_card : S_int.card + (S_all \ S_int).card = 2 := by
          rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hsub_int, hdeg2]
        have hval_ne : (eJoin (prev k)).1 ≠ (eJoin k).1 := fun h => heJoin_ne (Fin.ext h)
        dsimp only
        change if aNext (prev k) = bEnd k then (v = aNext (prev k) → S_int.card = 0) ∧ (v ≠ aNext (prev k) → S_int.card = 2)
          else ((v = aNext (prev k) ∨ v = bEnd k) → S_int.card = 1) ∧ (v ≠ aNext (prev k) → v ≠ bEnd k → S_int.card = 2)
        rw [hdiff] at hsum_card
        split_ifs with hab
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [h, hab, ↓reduceIte] at hsum_card
            rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hval_ne),
              Finset.card_singleton, Finset.card_singleton] at hsum_card; omega
          · simp only [h, hab ▸ h, ↓reduceIte, Finset.union_empty, Finset.card_empty] at hsum_card; omega
        · refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
          · rcases h with rfl | rfl
            · simp only [↓reduceIte, hab, Finset.union_empty, Finset.card_singleton] at hsum_card; omega
            · simp only [↓reduceIte, Ne.symm hab, Finset.empty_union, Finset.card_singleton] at hsum_card; omega
          · simp only [h1, h2, ↓reduceIte, Finset.union_empty, Finset.card_empty] at hsum_card; omega
      obtain ⟨l, hne, hnd, hto, hh, hl, hadj⟩ := simplePath_of_deg_1_2 hSimp
        (Finset.Subset.trans Finset.inter_subset_left hVL_sub)
        (Finset.Subset.trans (Finset.filter_subset _ _) hEL_sub)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        hconn_k ha_k hb_k hdeg_k
      exact ⟨l, hne, hnd, hto, hh, hl, fun i hi => edgeSubsetGraph_adj_le (hadj i hi)⟩
    choose seg hseg_ne hseg_nd hseg_to hseg_head hseg_last hseg_adj using hseg_ex
    let L_per : PhysicalPerimeter Q h 0 M :=
      { seg := seg
        seg_ne := hseg_ne
        seg_nodup := hseg_nd
        seg_in_branch := fun k v hv =>
          (hM_br_iff (gRing k) v).mpr (Finset.mem_inter.mp (hseg_to k ▸ List.mem_toFinset.mpr hv)).2
        seg_adj := hseg_adj
        join_adj := fun k => by
          rw [hseg_last k, hseg_head ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩, hsucc_prev k]
          have hne : bEnd k ≠ aNext k := fun h => by
            have h1 := (Finset.mem_inter.mp (hbEnd k)).2
            have h2 := (Finset.mem_inter.mp (haNext k)).2
            have hk_ne : k ≠ ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ := fun heq => by
              have hval := congrArg Fin.val heq; dsimp only at hval; have hk := k.2
              by_cases hl : k.1 + 1 < L
              · rw [Nat.mod_eq_of_lt hl] at hval; omega
              · have hEq : k.1 + 1 = L := by omega
                rw [hEq, Nat.mod_self] at hval; omega
            exact Finset.disjoint_left.mp (hbr_disj _ _ (fun heq => hk_ne (hgRing_inj _ _ heq))) h1 (h ▸ h2)
          exact ⟨hne, Q.edge (eJoin k), List.getElem_mem (eJoin k).2, hJoin_ab k⟩ }
    have hL_verts_eq : L_per.verts.toFinset = VL := by
      ext v
      simp only [List.mem_toFinset, PhysicalPerimeter.verts_mem_iff]
      constructor
      · rintro ⟨k, hk⟩
        exact (Finset.mem_inter.mp (hseg_to k ▸ List.mem_toFinset.mpr hk)).1
      · intro hvVL
        obtain ⟨k, hk⟩ := hVL_cover v hvVL
        exact ⟨k, List.mem_toFinset.mp (by rw [hseg_to k]; exact Finset.mem_inter.mpr ⟨hvVL, hk⟩)⟩
    -- 3. Unpack pocket, planarity (via `wagnerStatement`), avoidance of `y`, and `X = {x}`.
    have hB_comp : IsComponentOff Q B L_per.verts.toFinset := by
      rw [hL_verts_eq]
      have := (Mso.Formula.sat_isCompOff (by rw [hV_B]; exact hB_sub)).mp h9a_comp
      rw [hV_B, hV_VL] at this
      exact this
    have hB_ctr : ∀ v ∈ M.branchSet cIdx, v ∈ B := by
      have hctr := hV_Br cIdx hcIdx_lt
      have hsub := (Mso.Formula.sat_vSubset (by rw [hctr]; exact hbr_sub _)).mp h9b_ctr
      rw [hctr, hV_B] at hsub
      intro v hv; exact hsub ((hM_br_iff ⟨cIdx, hcIdx_lt⟩ v).mp hv)
    have hPkt_eq : Pkt = B ∪ L_per.verts.toFinset := by
      rw [hL_verts_eq]
      rw [Mso.Formula.sat_allV] at h10a_Pkt
      ext v; rw [Finset.mem_union]
      constructor
      · intro hv
        have := (Mso.Formula.sat_iff _ _).mp (h10a_Pkt v (Finset.mem_range.mp (hPkt_sub hv)))
        have h1 := this.mp hv
        exact (Mso.Formula.sat_or _ _).mp h1
      · rintro (hv | hv)
        · have := (Mso.Formula.sat_iff _ _).mp (h10a_Pkt v (Finset.mem_range.mp (hB_sub hv)))
          exact this.mpr ((Mso.Formula.sat_or _ _).mpr (Or.inl hv))
        · have := (Mso.Formula.sat_iff _ _).mp (h10a_Pkt v (Finset.mem_range.mp (hVL_sub hv)))
          exact this.mpr ((Mso.Formula.sat_or _ _).mpr (Or.inr hv))
    have hno_y : y ∉ B ∧ y ∉ L_per.verts := by
      rw [Mso.Formula.sat_allV] at h10b_noy
      have hy_not_Pkt : y ∉ Pkt := by
        intro hyPkt
        have hylt : y < Q.n := Finset.mem_range.mp (hPkt_sub hyPkt)
        have := (Mso.Formula.sat_imp _ _).mp (h10b_noy y hylt) hyPkt
        apply this
        exact ⟨hVal.2.1.symm ▸ hylt, (hy y (hVal.2.1.symm ▸ hylt)).mpr rfl⟩
      rw [hPkt_eq, Finset.mem_union, not_or] at hy_not_Pkt
      exact ⟨hy_not_Pkt.1, by simpa using hy_not_Pkt.2⟩
    have hplanar : (residualGraph Q (B ∪ L_per.verts.toFinset)).EmbedsIn 2 True := by
      rw [← hPkt_eq]
      obtain ⟨hnoK5, hnoK33⟩ := h10c_plan
      have hK5 : ¬ (completeGraph 5).HasMinor (residualGraph Q Pkt) := fun hmin =>
        hnoK5 ((Mso.Formula.sat_hasMinorIn (completeGraph_isSimple 5).1 (completeGraph_isSimple 5).2.1
          completeGraph5_noIso (by rw [hV_Pkt]; exact hPkt_sub)).mpr (by rwa [hV_Pkt]))
      have hK33 : ¬ (completeBipartite 3 3).HasMinor (residualGraph Q Pkt) := fun hmin =>
        hnoK33 ((Mso.Formula.sat_hasMinorIn (completeBipartite_isSimple 3 3).1 (completeBipartite_isSimple 3 3).2.1
          completeBipartite33_noIso (by rw [hV_Pkt]; exact hPkt_sub)).mpr (by rwa [hV_Pkt]))
      exact wagnerStatement (residualGraph Q Pkt) (residualGraph_isSimple hSimp Pkt) hK5 hK33
    obtain ⟨x, hx_lt, hx_eq⟩ := (Mso.Formula.sat_vSingleton (by rw [hV_X]; exact hA_val.1 0)).mp h11a_sing
    rw [hV_X] at hx_eq
    have hx_sub := (Mso.Formula.sat_vSubset (by rw [hV_X]; exact hA_val.1 0)).mp h11b_Xsub
    have hctr := hV_Br cIdx hcIdx_lt
    rw [hV_X, hctr, hx_eq] at hx_sub
    have hx_ctr : x ∈ M.branchSet cIdx :=
      (hM_br_iff ⟨cIdx, hcIdx_lt⟩ x).mpr (hx_sub (Finset.mem_singleton_self x))
    exact ⟨x, hx_lt, hx_eq, ⟨⟨M, hM, L_per, B, hB_sub, hB_comp, hB_ctr, hx_ctr, hno_y, hplanar⟩⟩⟩

set_option maxHeartbeats 1200000 in
private theorem squareGridQuery_sat_mpr (p : ℕ)
    {L_Q : Mso.LabelledGraph} (hSimp : L_Q.graph.IsSimple)
    {y : ℕ} (hy : ∀ v (hv : v < L_Q.vLabel.length), L_Q.vLabel[v]'hv = 1 ↔ v = y)
    (A : Mso.Assignment 1 0) :
    (∃ x < L_Q.graph.n, A.vSets 0 = {x} ∧ Nonempty (SquareGridHit p L_Q.graph y x)) →
      (squareGridQuery p).Satisfies L_Q A := by
    classical
    let Q := L_Q.graph
    let h := hParam p
    let N := h * h
    let L := ringLen h 0
    let cIdx := gridVertex h (gridCenterRow p) (gridCenterRow p)
    have hh5 : 5 ≤ h := hParam_ge_five p
    have hL8 : 8 ≤ L := ringLen_pos (by omega)
    have hc_lt : gridCenterRow p < h := by have := hParam_eq p; omega
    have hcIdx_lt : cIdx < N := gridVertex_lt hc_lt hc_lt
    have hQ_val : Q.IsValid := hSimp.1
    rintro ⟨x, hx_lt, hA_eq, ⟨hit⟩⟩
    have hA_val : A.Valid Q := ⟨fun i => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rw [hA_eq]; intro v hv; rw [Finset.mem_singleton] at hv; subst hv; exact Finset.mem_range.mpr hx_lt,
      fun j => Fin.elim0 j⟩
    refine ⟨hA_val, ?_⟩
    simp only [squareGridQuery, Mso.Formula.sat_exVSN, Mso.Formula.Sat]
    let br (g : Fin N) : Finset ℕ := (hit.M.branch.getD g.1 []).toFinset
    have hbr_iff : ∀ (g : Fin N) (v : ℕ), v ∈ br g ↔ v ∈ hit.M.branchSet g.1 := fun g v => by
      simp [br, MinorModel.branchSet]
    have hbr_sub : ∀ g : Fin N, br g ⊆ Finset.range Q.n := fun g v hv =>
      Finset.mem_range.mpr (hit.hM.2.2.1 g.1 g.2 v ((hbr_iff g v).mp hv))
    let VL : Finset ℕ := hit.L.verts.toFinset
    have hVL_sub : VL ⊆ Finset.range Q.n := fun v hv =>
      Finset.mem_range.mpr (hit.L.verts_sub_n (by omega) hit.hM v (List.mem_toFinset.mp hv))
    let Pkt : Finset ℕ := hit.B ∪ VL
    have hPkt_sub : Pkt ⊆ Finset.range Q.n := Finset.union_subset hit.hB_sub hVL_sub
    -- Construct `EL : Finset ℕ`: the unique simple edge in `Q` for each cycle step `(L.verts[i], L.verts[(i+1)%len])`.
    have hstep_edge : ∀ i : Fin hit.L.verts.length,
        ∃ j : Fin Q.m, Joins (Q.edge j) hit.L.verts[i]
          (hit.L.verts[(i.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := fun i => by
      obtain ⟨_, e, he, hJ⟩ := hit.L.verts_cycle_adj (by omega) i
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨j, hj⟩, hJ⟩
    choose eCyc heCyc using hstep_edge
    let EL : Finset ℕ := (Finset.univ : Finset (Fin hit.L.verts.length)).image fun i => (eCyc i).1
    have hEL_sub : EL ⊆ Finset.range Q.m := fun j hj => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_range.mpr (eCyc i).2
    have hL_nd : hit.L.verts.Nodup := hit.L.verts_nodup (by omega) hit.hM
    have hL_len_ge : 8 ≤ hit.L.verts.length := le_trans hL8 hit.L.verts_len_ge
    -- `eCyc` is injective because `L.verts` is a simple cycle of length ≥ 8.
    have heCyc_inj : Function.Injective (fun i : Fin hit.L.verts.length => (eCyc i).1) := by
      intro i₁ i₂ hEq
      have hfin : eCyc i₁ = eCyc i₂ := Fin.ext hEq
      have h1 := heCyc i₁; have h2 := heCyc i₂
      rw [hfin] at h1
      have hinj : ∀ {a b : ℕ} (ha : a < hit.L.verts.length) (hb : b < hit.L.verts.length),
          hit.L.verts[a]'ha = hit.L.verts[b]'hb → a = b := fun _ _ h => (List.Nodup.getElem_inj_iff hL_nd).mp h
      have hpair : (i₁.1 = i₂.1 ∧ (i₁.1 + 1) % hit.L.verts.length = (i₂.1 + 1) % hit.L.verts.length) ∨
          (i₁.1 = (i₂.1 + 1) % hit.L.verts.length ∧ (i₁.1 + 1) % hit.L.verts.length = i₂.1) := by
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · exact Or.inl ⟨hinj i₁.2 i₂.2 (ha.symm.trans hc), hinj _ _ (hb.symm.trans hd)⟩
        · exact Or.inr ⟨hinj i₁.2 _ (ha.symm.trans hc), hinj _ i₂.2 (hb.symm.trans hd)⟩
        · exact Or.inr ⟨hinj i₁.2 _ (hb.symm.trans hd), hinj _ i₂.2 (ha.symm.trans hc)⟩
        · exact Or.inl ⟨hinj i₁.2 i₂.2 (hb.symm.trans hd), hinj _ _ (ha.symm.trans hc)⟩
      rcases hpair with ⟨heq, _⟩ | ⟨hA, hB⟩
      · exact Fin.ext heq
      · exfalso
        have hi1 := i₁.2; have hi2 := i₂.2
        have hstep : (i₁.1 + 1) % hit.L.verts.length = (i₂.1 + 2) % hit.L.verts.length := by
          rw [hA, Nat.mod_add_mod]
        rw [hB] at hstep
        by_cases hlt2 : i₂.1 + 2 < hit.L.verts.length
        · rw [Nat.mod_eq_of_lt hlt2] at hstep; omega
        · have hm : (i₂.1 + 2) % hit.L.verts.length = i₂.1 + 2 - hit.L.verts.length := by
            calc (i₂.1 + 2) % hit.L.verts.length
                = ((i₂.1 + 2 - hit.L.verts.length) + hit.L.verts.length) % hit.L.verts.length := by congr 1; omega
              _ = (i₂.1 + 2 - hit.L.verts.length) % hit.L.verts.length := Nat.add_mod_right _ _
              _ = i₂.1 + 2 - hit.L.verts.length := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hstep; omega
    refine ⟨br, hbr_sub, VL, hVL_sub, hit.B, hit.hB_sub, Pkt, hPkt_sub, EL, hEL_sub, ?_⟩
    let ρ₀ := ((((A.toEnv.prependVS br).consVS VL).consVS hit.B).consVS Pkt).consES EL
    change Mso.Formula.Sat L_Q ρ₀ _
    have hV_Pkt : ρ₀.V ⟨0, by omega⟩ = Pkt := rfl
    have hV_B   : ρ₀.V ⟨1, by omega⟩ = hit.B := rfl
    have hV_VL  : ρ₀.V ⟨2, by omega⟩ = VL := rfl
    have hV_Br  : ∀ (k : ℕ) (hk : k < hParam p * hParam p),
        ρ₀.V ⟨3 + k, by have : k < N := hk; omega⟩ = br ⟨k, hk⟩ := fun k hk => by
      have hkN : k < N := hk
      have hidx : (⟨3 + k, by omega⟩ : Fin (1 + N + 3)) =
          Fin.succ (Fin.succ (Fin.succ (Mso.Formula.boundVS (nV := 1) ⟨k, hkN⟩))) := by
        ext; simp [Mso.Formula.boundVS]; omega
      rw [hidx]; simp only [ρ₀, Mso.Env.consES, Mso.Env.consVS, Fin.cons_succ]
      exact Mso.Env.prependVS_V_bound _ br ⟨k, hkN⟩
    have hV_X   : ρ₀.V ⟨3 + N, by dsimp [N, h]; omega⟩ = A.vSets 0 := by
      have hidx : (⟨3 + N, by dsimp [N, h]; omega⟩ : Fin (1 + (hParam p * hParam p) + 3)) =
          Fin.succ (Fin.succ (Fin.succ (Mso.Formula.shiftVS (hParam p * hParam p) ⟨0, by omega⟩))) := by
        ext; simp [Mso.Formula.shiftVS, N, h]; omega
      rw [hidx]; simp only [ρ₀, Mso.Env.consES, Mso.Env.consVS, Fin.cons_succ]
      exact Mso.Env.prependVS_V_shift _ br ⟨0, by omega⟩
    have hE_EL  : ρ₀.E ⟨0, by omega⟩ = EL := rfl
    have hE_EL0 : ρ₀.E 0 = EL := rfl
    have hmem_EL : ∀ j, j ∈ EL ↔ ∃ k : Fin hit.L.verts.length, (eCyc k).1 = j := fun j => by
      simp [EL]
    let gRing (k : Fin L) : Fin N := ⟨ringVert h 0 k.1, ringVert_lt (by omega) k.2⟩
    -- Any step `idx` of `hit.L.verts` either stays in one segment `k` or crosses `k → (k+1)%L` uniquely.
    have hstep_seg : ∀ (idx : Fin hit.L.verts.length) (k₁ k₂ : Fin L),
        hit.L.verts[idx] ∈ br (gRing k₁) →
        hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) ∈ br (gRing k₂) →
        k₁ = k₂ ∨ (k₂.1 = (k₁.1 + 1) % L ∧
          hit.L.verts[idx] = (hit.L.seg k₁).getLast (hit.L.seg_ne k₁)) := by
      intro idx k₁ k₂ h1 h2
      by_cases hEqk : k₁ = k₂
      · exact Or.inl hEqk
      · right
        have hv1_seg : hit.L.verts[idx] ∈ hit.L.seg k₁ := by
          obtain ⟨k', hk'⟩ := hit.L.verts_mem_iff.mp (List.getElem_mem idx.2)
          have : k' = k₁ := by
            by_contra hne
            exact Set.disjoint_left.mp
              (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k'.2) _ (ringVert_lt (by omega) k₁.2)
                (fun h => hne (Fin.ext (ringVert_inj (by omega) k'.2 k₁.2 h))))
              (hit.L.seg_in_branch k' _ hk') ((hbr_iff (gRing k₁) _).mp h1)
          exact this ▸ hk'
        let pre := ((List.finRange L).take k₁.1).flatMap hit.L.seg
        let suf := ((List.finRange L).drop (k₁.1 + 1)).flatMap hit.L.seg
        have hEq : hit.L.verts = pre ++ hit.L.seg k₁ ++ suf := by
          have hfr : List.finRange L =
              (List.finRange L).take k₁.1 ++ [k₁] ++ (List.finRange L).drop (k₁.1 + 1) := by
            apply List.ext_getElem; · simp; omega
            · intro n hn1 hn2
              simp only [List.append_assoc]
              have htk : ((List.finRange L).take k₁.1).length = k₁.1 := by simp
              by_cases hlt : n < k₁.1
              · rw [List.getElem_append_left (by omega)]; simp
              · by_cases heq : n = k₁.1
                · subst heq; rw [List.getElem_append_right (by omega),
                    List.getElem_append_left (by simp)]
                  have h0 : k₁.1 - ((List.finRange L).take k₁.1).length = 0 := by omega
                  simp only [h0, List.getElem_cons_zero]; ext; simp
                · rw [List.getElem_append_right (by omega),
                    List.getElem_append_right (by simp; omega)]; ext; simp [htk]; omega
          unfold PhysicalPerimeter.verts
          change (List.finRange L).flatMap hit.L.seg = _
          conv_lhs => rw [hfr]
          simp [pre, suf, List.flatMap_append, List.append_assoc]
        have hlen_v : hit.L.verts.length = pre.length + (hit.L.seg k₁).length + suf.length := by
          have := congrArg List.length hEq
          simp only [List.length_append] at this
          exact this
        have hpre_disj : ∀ w ∈ pre, w ∉ hit.L.seg k₁ := by
          intro w hw hwk
          rw [List.mem_flatMap] at hw
          obtain ⟨k', hk', hwk'⟩ := hw
          have hk'_lt : k'.1 < k₁.1 := by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk'
            simp only [List.length_take, List.length_finRange] at hi
            simp [List.getElem_take]; omega
          exact Set.disjoint_left.mp
            (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k'.2) _ (ringVert_lt (by omega) k₁.2)
              (fun h => by have := ringVert_inj (by omega) k'.2 k₁.2 h; omega))
            (hit.L.seg_in_branch k' w hwk') (hit.L.seg_in_branch k₁ w hwk)
        have hpos_in : pre.length ≤ idx.1 ∧ idx.1 < pre.length + (hit.L.seg k₁).length := by
          by_contra hnot
          by_cases hlt : idx.1 < pre.length
          · have : hit.L.verts[idx] ∈ pre := by
              have hget : hit.L.verts[idx.1]'idx.2 = (pre ++ (hit.L.seg k₁ ++ suf))[idx.1]'(by simp [List.length_append]; omega) := by
                congr 1; rw [hEq, List.append_assoc]
              rw [Fin.getElem_fin, hget, List.getElem_append_left hlt]
              exact List.getElem_mem hlt
            exact hpre_disj _ this hv1_seg
          · have hge : (pre ++ hit.L.seg k₁).length ≤ idx.1 := by simp; omega
            have hmem_suf : hit.L.verts[idx] ∈ suf := by
              have hget : hit.L.verts[idx.1]'idx.2 = ((pre ++ hit.L.seg k₁) ++ suf)[idx.1]'(by simp [List.length_append]; omega) := by
                congr 1
              rw [Fin.getElem_fin, hget, List.getElem_append_right hge]
              exact List.getElem_mem _
            have hnd' : (pre ++ hit.L.seg k₁ ++ suf).Nodup := hEq ▸ hL_nd
            exact (List.nodup_append.mp hnd').2.2 _ (List.mem_append_right pre hv1_seg) _ hmem_suf rfl
        have hlast_pos : idx.1 = pre.length + (hit.L.seg k₁).length - 1 := by
          by_contra hnotlast
          have hnext_lt : idx.1 + 1 < pre.length + (hit.L.seg k₁).length := by omega
          have hnext_lt_v : idx.1 + 1 < hit.L.verts.length := by omega
          have hnext_in : hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) ∈ hit.L.seg k₁ := by
            simp only [Nat.mod_eq_of_lt hnext_lt_v]
            have hget : hit.L.verts[idx.1 + 1]'hnext_lt_v =
                (pre ++ (hit.L.seg k₁ ++ suf))[idx.1 + 1]'(by simp [List.length_append]; omega) := by
              congr 1; rw [hEq, List.append_assoc]
            rw [hget, List.getElem_append_right (by omega : pre.length ≤ idx.1 + 1),
              List.getElem_append_left (by omega : idx.1 + 1 - pre.length < (hit.L.seg k₁).length)]
            exact List.getElem_mem _
          exact Set.disjoint_left.mp
            (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k₁.2) _ (ringVert_lt (by omega) k₂.2)
              (fun h => hEqk (Fin.ext (ringVert_inj (by omega) k₁.2 k₂.2 h))))
            (hit.L.seg_in_branch k₁ _ hnext_in) ((hbr_iff (gRing k₂) _).mp h2)
        have hv1_last : hit.L.verts[idx] = (hit.L.seg k₁).getLast (hit.L.seg_ne k₁) := by
          rw [Fin.getElem_fin, List.getLast_eq_getElem]
          simp only [hEq, List.append_assoc, List.getElem_append_right hpos_in.1,
            List.getElem_append_left (by omega : idx.1 - pre.length < (hit.L.seg k₁).length)]
          congr 1; omega
        have hv2_next : hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) ∈
            hit.L.seg ⟨(k₁.1 + 1) % L, Nat.mod_lt _ (Fin.pos k₁)⟩ := by
          by_cases hk1_last : k₁.1 + 1 < L
          · have hdrop : (List.finRange L).drop (k₁.1 + 1) =
                ⟨k₁.1 + 1, hk1_last⟩ :: (List.finRange L).drop (k₁.1 + 2) := by
              apply List.ext_getElem; · simp; omega
              · intro n hn1 hn2
                cases n with
                | zero => ext; simp
                | succ n => ext; simp; omega
            have hsuf_eq : suf = hit.L.seg ⟨k₁.1 + 1, hk1_last⟩ ++ ((List.finRange L).drop (k₁.1 + 2)).flatMap hit.L.seg := by
              simp only [suf, hdrop, List.flatMap_cons]
            have hpos_n := List.length_pos_of_ne_nil (hit.L.seg_ne ⟨k₁.1 + 1, hk1_last⟩)
            have hsuf_len : suf.length = (hit.L.seg ⟨k₁.1 + 1, hk1_last⟩).length +
                (((List.finRange L).drop (k₁.1 + 2)).flatMap hit.L.seg).length := by
              have := congrArg List.length hsuf_eq; simpa [List.length_append] using this
            have hnext_lt_v : idx.1 + 1 < hit.L.verts.length := by omega
            simp only [Nat.mod_eq_of_lt hnext_lt_v]
            have hg : hit.L.verts[idx.1 + 1]'hnext_lt_v = (hit.L.seg ⟨k₁.1 + 1, hk1_last⟩)[0]'hpos_n := by
              have hget : hit.L.verts[idx.1 + 1]'hnext_lt_v =
                  ((pre ++ hit.L.seg k₁) ++ (hit.L.seg ⟨k₁.1 + 1, hk1_last⟩ ++ ((List.finRange L).drop (k₁.1 + 2)).flatMap hit.L.seg))[idx.1 + 1]'(by
                    simp only [List.length_append]; omega) := by
                congr 1; rw [hEq, hsuf_eq]
              rw [hget, List.getElem_append_right (by simp; omega : (pre ++ hit.L.seg k₁).length ≤ idx.1 + 1),
                List.getElem_append_left (by simp; omega)]
              congr 1; simp; omega
            rw [hg]
            have hfin : (⟨(k₁.1 + 1) % L, Nat.mod_lt _ (Fin.pos k₁)⟩ : Fin L) = ⟨k₁.1 + 1, hk1_last⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hk1_last)
            rw [hfin]; exact List.getElem_mem hpos_n
          · have hk1_eq : k₁.1 + 1 = L := by have := k₁.2; omega
            have hsuf_nil : suf = [] := by
              simp only [suf, List.drop_eq_nil_of_le (by simp; omega : (List.finRange L).length ≤ k₁.1 + 1), List.flatMap_nil]
            have hlen_eq : hit.L.verts.length = pre.length + (hit.L.seg k₁).length := by
              have : suf.length = 0 := by rw [hsuf_nil]; rfl
              omega
            have hmod : (idx.1 + 1) % hit.L.verts.length = 0 := by
              rw [show idx.1 + 1 = hit.L.verts.length by omega, Nat.mod_self]
            have hLpos : 0 < ringLen (hParam p) 0 := lt_of_lt_of_le (by omega) hL8
            have hfr : List.finRange L = ⟨0, hLpos⟩ :: (List.finRange L).drop 1 := by
              apply List.ext_getElem; · simp; omega
              · intro n hn1 hn2; cases n <;> (ext; simp)
            have hEq0 : hit.L.verts = hit.L.seg ⟨0, hLpos⟩ ++ ((List.finRange L).drop 1).flatMap hit.L.seg := by
              unfold PhysicalPerimeter.verts
              change (List.finRange L).flatMap hit.L.seg = _
              conv_lhs => rw [hfr]
              rfl
            have hpos0 := List.length_pos_of_ne_nil (hit.L.seg_ne ⟨0, hLpos⟩)
            have hg : hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) =
                (hit.L.seg ⟨0, hLpos⟩)[0]'hpos0 := by
              simp only [hmod]
              have hget : hit.L.verts[0]'(by omega) =
                  (hit.L.seg ⟨0, hLpos⟩ ++ ((List.finRange L).drop 1).flatMap hit.L.seg)[0]'(by rw [← hEq0]; omega) := by
                congr 1
              rw [hget]
              exact List.getElem_append_left hpos0
            rw [hg]
            have hfin : (⟨(k₁.1 + 1) % L, Nat.mod_lt _ (Fin.pos k₁)⟩ : Fin L) = ⟨0, hLpos⟩ :=
              Fin.ext (show (k₁.1 + 1) % L = 0 by rw [hk1_eq, Nat.mod_self])
            rw [hfin]; exact List.getElem_mem hpos0
        have hk2_eq : k₂.1 = (k₁.1 + 1) % L := by
          by_contra hne
          exact Set.disjoint_left.mp
            (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k₂.2) _
              (ringVert_lt (by omega) (Nat.mod_lt (k₁.1 + 1) (Fin.pos k₁)))
              (fun h => hne (ringVert_inj (by omega) k₂.2 (Nat.mod_lt _ (Fin.pos k₁)) h)))
            ((hbr_iff (gRing k₂) _).mp h2)
            (hit.L.seg_in_branch ⟨(k₁.1 + 1) % L, Nat.mod_lt _ (Fin.pos k₁)⟩ _ hv2_next)
        exact ⟨hk2_eq, hv1_last⟩
    rw [Mso.Formula.sat_conj]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Connectedness of each branch.
      rw [Mso.Formula.sat_conj]
      intro φ hφ; obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφ
      rw [Mso.Formula.sat_vConnected (by rw [hV_Br g.1 g.2]; exact hbr_sub g), hV_Br g.1 g.2]
      have hset : (br g : Set ℕ) = hit.M.branchSet g.1 := by ext v; exact hbr_iff g v
      rw [hset]; exact hit.hM.2.2.2.1 g.1 g.2
    · -- 2. Pairwise disjointness of branches.
      rw [Mso.Formula.sat_conj]
      intro φ hφ
      rw [List.mem_flatMap] at hφ; obtain ⟨g₁, _, hφ⟩ := hφ
      rw [List.mem_filterMap] at hφ; obtain ⟨g₂, _, hφ⟩ := hφ
      split_ifs at hφ with hlt; simp only [Option.some.injEq] at hφ; subst hφ
      rw [Mso.Formula.sat_vDisjoint (by rw [hV_Br g₁.1 g₁.2]; exact hbr_sub g₁), hV_Br g₁.1 g₁.2,
        hV_Br g₂.1 g₂.2, Finset.disjoint_left]
      intro v h1 h2
      exact Set.disjoint_left.mp (hit.hM.2.2.2.2.1 g₁.1 g₁.2 g₂.1 g₂.2 (by omega))
        ((hbr_iff g₁ v).mp h1) ((hbr_iff g₂ v).mp h2)
    · -- 3. Grid adjacencies.
      rw [Mso.Formula.sat_conj]
      intro φ hφ
      rw [List.mem_filterMap] at hφ; obtain ⟨e, he, hφ⟩ := hφ
      split_ifs at hφ with he_lt; simp only [Option.some.injEq] at hφ; subst hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hit.hM.2.2.2.2.2 ⟨j, hj⟩
      have hne_g : ((grid h h).edges[j]'hj).1 ≠ ((grid h h).edges[j]'hj).2 :=
        (grid_isSimple h h).2.1 _ (List.getElem_mem hj)
      have hab_ne : a ≠ b := fun hEq =>
        Set.disjoint_left.mp (hit.hM.2.2.2.2.1 _ he_lt.1 _ he_lt.2 hne_g) ha (hEq ▸ hb)
      refine ⟨a, hit.hM.2.2.1 _ he_lt.1 a ha, b, hit.hM.2.2.1 _ he_lt.2 b hb, ?_, ?_, ?_⟩
      · simp only [Mso.Formula.Sat, Mso.Env.consV]
        rw [hV_Br _ he_lt.1]; exact (hbr_iff ⟨_, he_lt.1⟩ a).mpr ha
      · simp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero]
        rw [hV_Br _ he_lt.2]; exact (hbr_iff ⟨_, he_lt.2⟩ b).mpr hb
      · rw [Mso.Formula.sat_adj]
        simp only [Mso.Env.consV, Fin.cons_zero]
        exact ⟨hab_ne, Q.edge ⟨hit.M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, hjoin⟩
    · -- 4. `VL ⊆ ⋃_k br (gRing k)`.
      rw [Mso.Formula.sat_allV]
      intro u _
      rw [Mso.Formula.sat_imp]
      intro hu
      simp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero, hV_VL, VL, List.mem_toFinset] at hu
      obtain ⟨k, hk⟩ := hit.L.verts_mem_iff.mp hu
      rw [Mso.Formula.sat_disj]
      refine ⟨_, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
      simp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero]
      rw [hV_Br (gRing k).1 (gRing k).2]
      exact (hbr_iff (gRing k) u).mpr (hit.L.seg_in_branch k u hk)
    · -- 5. Every edge in `EL` is non-loop with both ends in `VL`.
      rw [Mso.Formula.sat_allE]
      intro j _
      rw [Mso.Formula.sat_imp]
      intro hj
      simp only [Mso.Formula.Sat, Mso.Env.consE, Fin.cons_zero, hE_EL, EL, Finset.mem_image,
        Finset.mem_univ, true_and] at hj
      obtain ⟨i, rfl⟩ := hj
      have hJ := heCyc i
      have hu := hit.L.verts_sub_n (by omega) hit.hM _ (List.getElem_mem i.2)
      have hv := hit.L.verts_sub_n (by omega) hit.hM _ (List.getElem_mem (Nat.mod_lt (i.1 + 1) (Fin.pos i)))
      have hne : hit.L.verts[i] ≠ hit.L.verts[(i.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos i)) :=
        (hit.L.verts_cycle_adj (by omega) i).ne
      refine ⟨hit.L.verts[i], hu, hit.L.verts[(i.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos i)), hv,
        by simpa [Mso.Formula.Sat, Mso.Env.consV] using hne,
        by simp [Mso.Formula.Sat, Mso.Env.consV, Mso.Env.consE, hV_VL, VL],
        by simp [Mso.Formula.Sat, Mso.Env.consV, Mso.Env.consE, hV_VL, VL],
        ⟨(eCyc i).2, by rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩,
        ⟨(eCyc i).2, by rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1⟩⟩
    · -- 6. Every vertex in `VL` has `EL`-degree 2.
      rw [Mso.Formula.sat_allV]
      intro u _
      rw [Mso.Formula.sat_imp]
      intro hu
      simp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero, hV_VL, VL, List.mem_toFinset] at hu
      rw [sat_degTwoInE (by simpa [Mso.Env.consV, hE_EL0] using hEL_sub)]
      simp only [Mso.Env.consV, Fin.cons_zero]
      rw [hE_EL]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      let i_prev : Fin hit.L.verts.length :=
        ⟨(i + hit.L.verts.length - 1) % hit.L.verts.length, Nat.mod_lt _ (by omega)⟩
      have hip_succ : (i_prev.1 + 1) % hit.L.verts.length = i := by
        dsimp only [i_prev]
        rw [Nat.mod_add_mod, show i + hit.L.verts.length - 1 + 1 = i + hit.L.verts.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hip_ne : i_prev ≠ ⟨i, hi⟩ := fun h => by
        have hval := congrArg Fin.val h; dsimp only [i_prev] at hval
        by_cases h0 : i = 0
        · rw [h0] at hval; simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : hit.L.verts.length - 1 < hit.L.verts.length)] at hval; omega
        · have hm : (i + hit.L.verts.length - 1) % hit.L.verts.length = i - 1 := by
            calc (i + hit.L.verts.length - 1) % hit.L.verts.length
                = ((i - 1) + hit.L.verts.length) % hit.L.verts.length := by congr 1; omega
              _ = (i - 1) % hit.L.verts.length := Nat.add_mod_right _ _
              _ = i - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hval; omega
      have hfilt : (EL.filter fun j => ∃ hj : j < Q.m,
          (Q.edge ⟨j, hj⟩).1 = hit.L.verts[i] ∨ (Q.edge ⟨j, hj⟩).2 = hit.L.verts[i]) =
          {(eCyc i_prev).1, (eCyc ⟨i, hi⟩).1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem_EL]
        constructor
        · rintro ⟨⟨k, rfl⟩, hj_lt, hinc⟩
          have hfin : (⟨(eCyc k).1, hj_lt⟩ : Fin Q.m) = eCyc k := Fin.ext rfl
          rw [hfin] at hinc
          have hJk := heCyc k
          have hk_or : hit.L.verts[k] = hit.L.verts[i] ∨
              hit.L.verts[(k.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos k)) = hit.L.verts[i] := by
            rcases hinc with h1 | h2 <;> rcases hJk with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl (ha.symm.trans h1)
            · exact Or.inr (ha.symm.trans h1)
            · exact Or.inr (hb.symm.trans h2)
            · exact Or.inl (hb.symm.trans h2)
          rcases hk_or with h1 | h2
          · right
            have hki : k = ⟨i, hi⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1)
            rw [hki]
          · left
            have hki : k = i_prev := by
              have hmod := (List.Nodup.getElem_inj_iff hL_nd).mp h2
              ext; dsimp only [i_prev]; have hk := k.2
              by_cases hl : k.1 + 1 < hit.L.verts.length
              · rw [Nat.mod_eq_of_lt hl] at hmod
                rw [← hmod, show k.1 + 1 + hit.L.verts.length - 1 = k.1 + hit.L.verts.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hk]
              · have hEq : k.1 + 1 = hit.L.verts.length := by omega
                rw [hEq, Nat.mod_self] at hmod
                rw [← hmod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hki]
        · rintro (rfl | rfl)
          · refine ⟨⟨i_prev, rfl⟩, (eCyc i_prev).2, ?_⟩
            have hJ := heCyc i_prev; simp only [hip_succ] at hJ
            rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
          · refine ⟨⟨⟨i, hi⟩, rfl⟩, (eCyc ⟨i, hi⟩).2, ?_⟩
            rcases heCyc ⟨i, hi⟩ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
      rw [hfilt, Finset.card_pair (fun h => hip_ne (heCyc_inj h))]
    · -- 7. Each `VL ∩ br (gRing k)` is connected in `EL`.
      rw [Mso.Formula.sat_conj]
      intro φ hφ; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
      rw [sat_segConnectedInE (by rw [hV_VL]; exact hVL_sub), hV_VL, hV_Br (gRing k).1 (gRing k).2, hE_EL]
      have hseg_eq : VL ∩ br (gRing k) = (hit.L.seg k).toFinset := by
        ext v; simp only [Finset.mem_inter, VL, List.mem_toFinset, hbr_iff, hit.L.verts_mem_iff]
        constructor
        · rintro ⟨⟨k', hk'⟩, hvBr⟩
          have hk_eq : k' = k := by
            by_contra hne
            exact Set.disjoint_left.mp
              (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k'.2) _ (ringVert_lt (by omega) k.2)
                (fun h => hne (Fin.ext (ringVert_inj (by omega) k'.2 k.2 h))))
              (hit.L.seg_in_branch k' v hk') hvBr
          exact hk_eq ▸ hk'
        · intro hv; exact ⟨⟨k, hv⟩, hit.L.seg_in_branch k v hv⟩
      rw [hseg_eq]
      -- Consecutive vertices of `hit.L.seg k` are consecutive in `hit.L.verts`, hence joined by an edge in `EL`!
      have hpos_k : 0 < (hit.L.seg k).length := List.length_pos_of_ne_nil (hit.L.seg_ne k)
      refine { nonempty := ⟨⟨(hit.L.seg k)[0]'hpos_k, by simp⟩⟩, preconnected := fun a b => ?_ }
      have hreach_idx : ∀ m (hm : m < (hit.L.seg k).length),
          ((edgeSubsetGraph Q EL).adj.induce ((hit.L.seg k).toFinset : Set ℕ)).Reachable
            ⟨(hit.L.seg k)[0]'hpos_k, by simp⟩ ⟨(hit.L.seg k)[m]'hm, by simp⟩ := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          -- Find the index `idx` of `(hit.L.seg k)[m]` in `hit.L.verts` such that the next vertex is `(hit.L.seg k)[m + 1]`.
          have hsub_idx : ∃ idx : Fin hit.L.verts.length,
              hit.L.verts[idx] = (hit.L.seg k)[m]'(by omega) ∧
              hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) = (hit.L.seg k)[m + 1]'hm := by
            -- `hit.L.verts = prefix ++ hit.L.seg k ++ suffix`.
            have hdecomp : ∃ pre suf : List ℕ, hit.L.verts = pre ++ hit.L.seg k ++ suf := by
              have hk_mem : k ∈ List.finRange L := List.mem_finRange k
              obtain ⟨l₁, l₂, hlEq⟩ := List.append_of_mem hk_mem
              refine ⟨l₁.flatMap hit.L.seg, l₂.flatMap hit.L.seg, ?_⟩
              unfold PhysicalPerimeter.verts
              change (List.finRange L).flatMap hit.L.seg = _
              rw [hlEq, List.flatMap_append, List.flatMap_cons, List.append_assoc]
            obtain ⟨pre, suf, hEq⟩ := hdecomp
            have hlt1 : pre.length + m < hit.L.verts.length := by rw [hEq]; simp; omega
            have hlt2 : pre.length + m + 1 < hit.L.verts.length := by rw [hEq]; simp; omega
            refine ⟨⟨pre.length + m, hlt1⟩, ?_, ?_⟩
            · simp only [Fin.getElem_fin, hEq, List.append_assoc]
              rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              simp
            · dsimp only
              simp only [Nat.mod_eq_of_lt hlt2]
              have hget : hit.L.verts[pre.length + m + 1]'hlt2 = (pre ++ (hit.L.seg k ++ suf))[pre.length + m + 1]'(by rw [← List.append_assoc, ← hEq]; exact hlt2) := by
                congr 1; rw [hEq, List.append_assoc]
              rw [hget, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              congr 1; omega
          obtain ⟨idx, h1, h2⟩ := hsub_idx
          have hne_m : (hit.L.seg k)[m]'(by omega) ≠ (hit.L.seg k)[m + 1]'hm := (hit.L.seg_adj k m hm).ne
          have hJidx : Joins (Q.edge (eCyc idx)) ((hit.L.seg k)[m]'(by omega)) ((hit.L.seg k)[m + 1]'hm) := by
            have := heCyc idx; rwa [h1, h2] at this
          have hadj_m : ((edgeSubsetGraph Q EL).adj.induce ((hit.L.seg k).toFinset : Set ℕ)).Adj
              ⟨(hit.L.seg k)[m]'(by omega), by simp⟩ ⟨(hit.L.seg k)[m + 1]'hm, by simp⟩ :=
            edgeSubsetGraph_adj_iff.mpr ⟨hne_m, eCyc idx,
              Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, hJidx⟩
          exact (ih (by omega)).trans hadj_m.reachable
      obtain ⟨ia, hia, haEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp a.2)
      obtain ⟨ib, hib, hbEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp b.2)
      have ha_sub : (⟨(hit.L.seg k)[ia]'hia, by simp⟩ : ((hit.L.seg k).toFinset : Set ℕ)) = a := Subtype.ext haEq
      have hb_sub : (⟨(hit.L.seg k)[ib]'hib, by simp⟩ : ((hit.L.seg k).toFinset : Set ℕ)) = b := Subtype.ext hbEq
      exact (ha_sub ▸ hreach_idx ia hia).symm.trans (hb_sub ▸ hreach_idx ib hib)
    · -- 8a. Unique `EL`-edge between consecutive outer cycle branches.
      rw [Mso.Formula.sat_conj]
      intro φ hφ; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
      have hk1 := (gRing k).2
      have hk2 := (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩).2
      rw [sat_uniqueEdgeBetweenInE (by rw [hV_Br _ hk1]; exact hbr_sub _) (by rw [hV_Br _ hk2]; exact hbr_sub _)
        (by rw [hE_EL]; exact hEL_sub), hV_Br _ hk1, hV_Br _ hk2, hE_EL]
      -- Find the unique boundary index `idx` between `hit.L.seg k` and `hit.L.seg ((k+1)%L)` in `hit.L.verts`.
      have hidx_cross : ∃ idx : Fin hit.L.verts.length,
          hit.L.verts[idx] ∈ br (gRing k) ∧
          hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) ∈
            br (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩) := by
        let v_last := (hit.L.seg k).getLast (hit.L.seg_ne k)
        let v_next := (hit.L.seg ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩).head (hit.L.seg_ne _)
        by_cases hklast : k.1 + 1 < L
        · have hdecomp : ∃ pre suf : List ℕ,
              hit.L.verts = pre ++ hit.L.seg k ++ hit.L.seg ⟨k.1 + 1, hklast⟩ ++ suf := by
            -- Split `List.finRange L` at `k.1` and `k.1 + 1`.
            have hfr : List.finRange L =
                (List.finRange L).take k.1 ++ [k, ⟨k.1 + 1, hklast⟩] ++ (List.finRange L).drop (k.1 + 2) := by
              apply List.ext_getElem
              · simp; omega
              · intro n hn1 hn2
                simp only [List.append_assoc]
                have htk : ((List.finRange L).take k.1).length = k.1 := by simp; omega
                by_cases hn_lt : n < k.1
                · rw [List.getElem_append_left (by omega)]; simp
                · by_cases hn_eq : n = k.1
                  · subst hn_eq; rw [List.getElem_append_right (by omega),
                      List.getElem_append_left (by simp; omega)]
                    have h0 : k.1 - ((List.finRange L).take k.1).length = 0 := by omega
                    simp only [h0, List.getElem_cons_zero]; ext; simp
                  · by_cases hn_eq1 : n = k.1 + 1
                    · subst hn_eq1; rw [List.getElem_append_right (by omega),
                        List.getElem_append_left (by simp; omega)]
                      have h1 : k.1 + 1 - ((List.finRange L).take k.1).length = 1 := by omega
                      simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; ext; simp
                    · rw [List.getElem_append_right (by omega),
                        List.getElem_append_right (by simp; omega)]
                      ext; simp [htk]; omega
            refine ⟨((List.finRange L).take k.1).flatMap hit.L.seg,
              ((List.finRange L).drop (k.1 + 2)).flatMap hit.L.seg, ?_⟩
            unfold PhysicalPerimeter.verts
            change (List.finRange L).flatMap hit.L.seg = _
            conv_lhs => rw [hfr]
            simp [List.flatMap_append, List.append_assoc]
          obtain ⟨pre, suf, hEq⟩ := hdecomp
          have hpos_k := List.length_pos_of_ne_nil (hit.L.seg_ne k)
          have hpos_n := List.length_pos_of_ne_nil (hit.L.seg_ne ⟨k.1 + 1, hklast⟩)
          have hlt1 : pre.length + (hit.L.seg k).length - 1 < hit.L.verts.length := by rw [hEq]; simp; omega
          have hlt2 : pre.length + (hit.L.seg k).length < hit.L.verts.length := by rw [hEq]; simp; omega
          refine ⟨⟨pre.length + (hit.L.seg k).length - 1, hlt1⟩, ?_, ?_⟩
          · have hg : hit.L.verts[pre.length + (hit.L.seg k).length - 1]'hlt1 =
                (hit.L.seg k)[(hit.L.seg k).length - 1]'(by omega) := by
              have hget : hit.L.verts[pre.length + (hit.L.seg k).length - 1]'hlt1 =
                  (pre ++ (hit.L.seg k ++ (hit.L.seg ⟨k.1 + 1, hklast⟩ ++ suf)))[pre.length + (hit.L.seg k).length - 1]'(by
                    have := congrArg List.length hEq; simp [List.length_append] at this ⊢; omega) := by
                congr 1; rw [hEq, List.append_assoc, List.append_assoc]
              rw [hget, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              congr 1; omega
            rw [Fin.getElem_fin, hg]
            exact (hbr_iff (gRing k) _).mpr (hit.L.seg_in_branch k _ (List.getElem_mem _))
          · have hmod : (pre.length + (hit.L.seg k).length - 1 + 1) % hit.L.verts.length =
                pre.length + (hit.L.seg k).length := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt2]
            have hg : hit.L.verts[(pre.length + (hit.L.seg k).length - 1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (by omega)) =
                (hit.L.seg ⟨k.1 + 1, hklast⟩)[0]'hpos_n := by
              simp only [hmod]
              have hget : hit.L.verts[pre.length + (hit.L.seg k).length]'hlt2 =
                  (pre ++ (hit.L.seg k ++ (hit.L.seg ⟨k.1 + 1, hklast⟩ ++ suf)))[pre.length + (hit.L.seg k).length]'(by
                    have := congrArg List.length hEq; simp [List.length_append] at this ⊢; omega) := by
                congr 1; rw [hEq, List.append_assoc, List.append_assoc]
              rw [hget, List.getElem_append_right (by omega),
                List.getElem_append_right (by omega : (hit.L.seg k).length ≤ pre.length + (hit.L.seg k).length - pre.length),
                List.getElem_append_left (by omega)]
              congr 1; omega
            dsimp only
            rw [hg]
            have hmodk : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt hklast
            have : (⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ : Fin L) = ⟨k.1 + 1, hklast⟩ := Fin.ext hmodk
            rw [this]
            exact (hbr_iff (gRing ⟨k.1 + 1, hklast⟩) _).mpr (hit.L.seg_in_branch _ _ (List.getElem_mem _))
        · -- `k.1 = L - 1`: boundary index is `hit.L.verts.length - 1` wrapping to `0`.
          have hk_lt : k.1 < L := k.2
          have hkEq : k.1 = L - 1 := by omega
          have hkFin : k = ⟨L - 1, by omega⟩ := Fin.ext hkEq
          have hpos_v : 0 < hit.L.verts.length := by omega
          refine ⟨⟨hit.L.verts.length - 1, by omega⟩, ?_, ?_⟩
          · -- Last vertex of `hit.L.verts` is last vertex of `hit.L.seg (L - 1)`.
            have hfr : List.finRange L = (List.finRange L).take (L - 1) ++ [⟨L - 1, by omega⟩] := by
              apply List.ext_getElem; · simp; omega
              · intro n hn1 hn2
                by_cases hlt : n < L - 1
                · rw [List.getElem_append_left (by simp; omega)]; simp
                · rw [List.getElem_append_right (by simp; omega)]
                  have hnL : n < L := by simpa using hn1
                  ext; simp; omega
            have hEq : hit.L.verts = ((List.finRange L).take (L - 1)).flatMap hit.L.seg ++ hit.L.seg k := by
              unfold PhysicalPerimeter.verts
              change (List.finRange L).flatMap hit.L.seg = _
              conv_lhs => rw [hfr]
              rw [List.flatMap_append, List.flatMap_singleton]
              congr 1; exact congrArg hit.L.seg hkFin.symm
            have hpos_k := List.length_pos_of_ne_nil (hit.L.seg_ne k)
            have hg : hit.L.verts[hit.L.verts.length - 1]'(by omega) =
                (hit.L.seg k)[(hit.L.seg k).length - 1]'(by omega) := by
              have hlen_eq : hit.L.verts.length =
                  (((List.finRange L).take (L - 1)).flatMap hit.L.seg).length + (hit.L.seg k).length := by
                have := congrArg List.length hEq; simpa [List.length_append] using this
              have hget : hit.L.verts[hit.L.verts.length - 1]'(by omega) =
                  (((List.finRange L).take (L - 1)).flatMap hit.L.seg ++ hit.L.seg k)[hit.L.verts.length - 1]'(by
                    rw [List.length_append]; omega) := by
                congr 1
              rw [hget, List.getElem_append_right (by omega)]
              congr 1; omega
            rw [Fin.getElem_fin, hg]
            exact (hbr_iff (gRing k) _).mpr (hit.L.seg_in_branch k _ (List.getElem_mem _))
          · have hmod : (hit.L.verts.length - 1 + 1) % hit.L.verts.length = 0 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            have hfr : List.finRange L = ⟨0, by omega⟩ :: (List.finRange L).drop 1 := by
              apply List.ext_getElem; · simp; omega
              · intro n hn1 hn2; cases n <;> (ext; simp)
            have hEq : hit.L.verts = hit.L.seg ⟨0, by omega⟩ ++ ((List.finRange L).drop 1).flatMap hit.L.seg := by
              unfold PhysicalPerimeter.verts
              change (List.finRange L).flatMap hit.L.seg = _
              conv_lhs => rw [hfr]
              rfl
            have hpos0 := List.length_pos_of_ne_nil (hit.L.seg_ne ⟨0, by omega⟩)
            have hg : hit.L.verts[(hit.L.verts.length - 1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (by omega)) =
                (hit.L.seg ⟨0, by omega⟩)[0]'hpos0 := by
              simp only [hmod]
              have hget : hit.L.verts[0]'hpos_v =
                  (hit.L.seg ⟨0, by omega⟩ ++ ((List.finRange L).drop 1).flatMap hit.L.seg)[0]'(by rw [← hEq]; exact hpos_v) := by
                congr 1
              rw [hget]
              exact List.getElem_append_left hpos0
            dsimp only
            rw [hg]
            have hmodk : (k.1 + 1) % L = 0 := by rw [show k.1 + 1 = L by omega, Nat.mod_self]
            have : (⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hmodk
            rw [this]
            exact (hbr_iff (gRing ⟨0, by omega⟩) _).mpr (hit.L.seg_in_branch _ _ (List.getElem_mem _))
      -- Now finish 8a using `hstep_seg`.
      obtain ⟨idx₀, hidx0_1, hidx0_2⟩ := hidx_cross
      refine ⟨eCyc idx₀, ⟨Finset.mem_image.mpr ⟨idx₀, Finset.mem_univ _, rfl⟩,
        ⟨hit.L.verts[idx₀], hidx0_1, by rcases heCyc idx₀ with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩,
        ⟨hit.L.verts[(idx₀.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx₀)), hidx0_2,
          by rcases heCyc idx₀ with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1⟩⟩, ?_⟩
      rintro j ⟨hjEL, ⟨u, hu, hui⟩, ⟨v, hv, hvi⟩⟩
      obtain ⟨idx, hjEq⟩ := (hmem_EL j.1).mp hjEL
      have hjfin : j = eCyc idx := Fin.ext hjEq.symm
      rw [hjfin] at hui hvi ⊢
      have hJ := heCyc idx
      have hk_ne : k ≠ ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ := fun heq => by
        have hval : k.1 = (k.1 + 1) % L := congrArg Fin.val heq
        have hk : k.1 < L := k.2
        by_cases hl : k.1 + 1 < L
        · rw [Nat.mod_eq_of_lt hl] at hval; omega
        · have hEq' : k.1 + 1 = L := by omega
          rw [hEq', Nat.mod_self] at hval; omega
      have huv_ne : u ≠ v := fun hEq => Set.disjoint_left.mp
        (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k.2) _ (ringVert_lt (by omega) (Nat.mod_lt _ (Fin.pos k)))
          (fun h => hk_ne (Fin.ext (ringVert_inj (by omega) k.2 (Nat.mod_lt _ (Fin.pos k)) h))))
        ((hbr_iff (gRing k) u).mp hu) (hEq ▸ (hbr_iff _ v).mp hv)
      have hcases : (hit.L.verts[idx] = u ∧ hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) = v) ∨
          (hit.L.verts[idx] = v ∧ hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) = u) := by
        rcases hui with h1 | h1 <;> rcases hvi with h2 | h2 <;> rcases hJ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
        · exact Or.inr ⟨h4.symm.trans h2, h3.symm.trans h1⟩
        · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
        · exact Or.inl ⟨h4.symm.trans h1, h3.symm.trans h2⟩
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact absurd (h1.symm.trans h2) huv_ne
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 := hstep_seg idx k ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ (ha ▸ hu) (hb ▸ hv)
        have h2 := hstep_seg idx₀ k ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ hidx0_1 hidx0_2
        have hl1 := (h1.resolve_left hk_ne).2
        have hl2 := (h2.resolve_left hk_ne).2
        have hidx_eq : idx = idx₀ := Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp (hl1.trans hl2.symm))
        rw [hidx_eq]
      · exfalso
        have h1 := hstep_seg idx ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩ k (ha ▸ hv) (hb ▸ hu)
        have hmod := (h1.resolve_left hk_ne.symm).1
        rw [Nat.mod_add_mod] at hmod
        have hk : k.1 < L := k.2
        by_cases hlt2 : k.1 + 2 < L
        · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
        · have hm : (k.1 + 2) % L = k.1 + 2 - L := by
            calc (k.1 + 2) % L = ((k.1 + 2 - L) + L) % L := by congr 1; omega
              _ = (k.1 + 2 - L) % L := Nat.add_mod_right _ _
              _ = k.1 + 2 - L := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hmod; omega
    · -- 8b. No `EL`-edge between non-consecutive outer cycle branches.
      rw [Mso.Formula.sat_conj]
      intro φ hφ
      rw [List.mem_flatMap] at hφ; obtain ⟨k₁, _, hφ⟩ := hφ
      rw [List.mem_filterMap] at hφ; obtain ⟨k₂, _, hφ⟩ := hφ
      split_ifs at hφ with hcond; simp only [Option.some.injEq] at hφ; subst hφ
      have hk1 := (gRing k₁).2
      have hk2 := (gRing k₂).2
      rw [sat_noEdgeBetweenInE (by rw [hV_Br _ hk1]; exact hbr_sub _) (by rw [hV_Br _ hk2]; exact hbr_sub _),
        hV_Br _ hk1, hV_Br _ hk2, hE_EL]
      intro j hjEL ⟨⟨u, hu, hui⟩, ⟨v, hv, hvi⟩⟩
      obtain ⟨idx, hjEq⟩ := (hmem_EL j.1).mp hjEL
      have hjfin : j = eCyc idx := Fin.ext hjEq.symm
      rw [hjfin] at hui hvi
      have hJ := heCyc idx
      have hk_ne : k₁ ≠ k₂ := fun h => by subst h; omega
      have huv_ne : u ≠ v := fun hEq => Set.disjoint_left.mp
        (hit.hM.2.2.2.2.1 _ (ringVert_lt (by omega) k₁.2) _ (ringVert_lt (by omega) k₂.2)
          (fun h => hk_ne (Fin.ext (ringVert_inj (by omega) k₁.2 k₂.2 h))))
        ((hbr_iff (gRing k₁) u).mp hu) (hEq ▸ (hbr_iff (gRing k₂) v).mp hv)
      have hcases : (hit.L.verts[idx] = u ∧ hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) = v) ∨
          (hit.L.verts[idx] = v ∧ hit.L.verts[(idx.1 + 1) % hit.L.verts.length]'(Nat.mod_lt _ (Fin.pos idx)) = u) := by
        rcases hui with h1 | h1 <;> rcases hvi with h2 | h2 <;> rcases hJ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
        · exact Or.inr ⟨h4.symm.trans h2, h3.symm.trans h1⟩
        · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
        · exact Or.inl ⟨h4.symm.trans h1, h3.symm.trans h2⟩
        · exact absurd (h1.symm.trans h2) huv_ne
        · exact absurd (h1.symm.trans h2) huv_ne
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 := hstep_seg idx k₁ k₂ (ha ▸ hu) (hb ▸ hv)
        exact hcond.2.1 (h1.resolve_left hk_ne).1
      · have h1 := hstep_seg idx k₂ k₁ (ha ▸ hv) (hb ▸ hu)
        exact hcond.2.2 (h1.resolve_left hk_ne.symm).1
    · -- 9a. `B` is component off `VL`.
      rw [Mso.Formula.sat_isCompOff (by rw [hV_B]; exact hit.hB_sub), hV_B, hV_VL]
      exact hit.hB_comp
    · -- 9b. Centre branch subset of `B`.
      rw [Mso.Formula.sat_vSubset (by rw [hV_Br cIdx hcIdx_lt]; exact hbr_sub _), hV_Br cIdx hcIdx_lt, hV_B]
      intro v hv; exact hit.hB_center v ((hbr_iff _ v).mp hv)
    · -- 10a. `Pkt = B ∪ VL`.
      rw [Mso.Formula.sat_allV]
      intro u _
      simp only [Mso.Formula.sat_iff, Mso.Formula.sat_or, Mso.Formula.Sat, Mso.Env.consV,
        Fin.cons_zero, hV_Pkt, hV_B, hV_VL, Pkt, Finset.mem_union]
    · -- 10b. `Pkt` avoids vertex label `1` (`y`).
      rw [Mso.Formula.sat_allV]
      intro u _
      rw [Mso.Formula.sat_imp]
      intro hu ⟨hu_len, hlab1⟩
      have huy : u = y := (hy u hu_len).mp hlab1
      subst huy
      simp only [Mso.Formula.Sat, Mso.Env.consV, Fin.cons_zero, hV_Pkt, Pkt, Finset.mem_union,
        VL, List.mem_toFinset] at hu
      rcases hu with h | h
      · exact hit.hno_y.1 h
      · exact hit.hno_y.2 h
    · -- 10c. `noK5NoK33In Pkt`.
      refine ⟨?_, ?_⟩
      · intro hK5
        have hmin := (Mso.Formula.sat_hasMinorIn (completeGraph_isSimple 5).1 (completeGraph_isSimple 5).2.1
          completeGraph5_noIso (by rw [hV_Pkt]; exact hPkt_sub)).mp hK5
        rw [hV_Pkt] at hmin
        exact not_k5_minor_of_planar (residualGraph_isValid hQ_val Pkt) hit.hplanar hmin
      · intro hK33
        have hmin := (Mso.Formula.sat_hasMinorIn (completeBipartite_isSimple 3 3).1 (completeBipartite_isSimple 3 3).2.1
          completeBipartite33_noIso (by rw [hV_Pkt]; exact hPkt_sub)).mp hK33
        rw [hV_Pkt] at hmin
        exact not_k33_minor_of_planar (residualGraph_isValid hQ_val Pkt) hit.hplanar hmin
    · -- 11a. `X = {x}` is a singleton.
      rw [Mso.Formula.sat_vSingleton (by rw [hV_X]; exact hA_val.1 0), hV_X]
      exact ⟨x, hx_lt, hA_eq⟩
    · -- 11b. `X ⊆ B_center`.
      rw [Mso.Formula.sat_vSubset (by rw [hV_X]; exact hA_val.1 0), hV_X, hV_Br cIdx hcIdx_lt, hA_eq]
      intro v hv
      rw [Finset.mem_singleton] at hv; subst hv
      exact (hbr_iff _ v).mpr hit.hx_center

/-- **Claim 9.C (Square-grid MSO₂ query)** (Section 9):
on any simple `(2, 1)`-labelled graph `L_Q` whose unique label-`1` vertex
is `y < L_Q.graph.n`, an assignment `A` satisfies `squareGridQuery p` if and only if `A.vSets 0 = {x}`
for some `x < L_Q.graph.n` admitting a `SquareGridHit p L_Q.graph y x`. -/
theorem squareGridQuery_sat_iff (p : ℕ)
    {L_Q : Mso.LabelledGraph} (hSimp : L_Q.graph.IsSimple) (hVal : L_Q.IsValid 2 1)
    {y : ℕ} (hy : ∀ v (hv : v < L_Q.vLabel.length), L_Q.vLabel[v]'hv = 1 ↔ v = y)
    (A : Mso.Assignment 1 0) :
    (squareGridQuery p).Satisfies L_Q A ↔
      ∃ x < L_Q.graph.n, A.vSets 0 = {x} ∧ Nonempty (SquareGridHit p L_Q.graph y x) :=
  ⟨squareGridQuery_sat_mp p hSimp hVal hy A, squareGridQuery_sat_mpr p hSimp hy A⟩

/-! ## Strictly inner branches lie in `B` and pocket lifting to `F` -/

/-- The union of branches over a connected subset of vertices in a minor model is connected. -/
private lemma union_branches_connected {H G : Graph} {M : MinorModel} (hM : M.IsModel H G)
    {I : Finset ℕ} (hI_sub : ∀ g ∈ I, g < H.n) (hI_conn : H.IsConnectedSet (I : Set ℕ)) :
    G.IsConnectedSet {v | ∃ g ∈ I, v ∈ M.branchSet g} := by
  obtain ⟨⟨g₀, hg₀⟩⟩ := hI_conn.nonempty
  obtain ⟨⟨v₀, hv₀⟩⟩ := (hM.2.2.2.1 g₀ (hI_sub g₀ hg₀)).nonempty
  refine { nonempty := ⟨⟨v₀, g₀, hg₀, hv₀⟩⟩, preconnected := fun a b => ?_ }
  obtain ⟨ga, hga, hva⟩ := a.2
  obtain ⟨gb, hgb, hvb⟩ := b.2
  obtain ⟨w⟩ := hI_conn.preconnected ⟨ga, hga⟩ ⟨gb, hgb⟩
  have hlift : ∀ {x y : (I : Set ℕ)} (q : (H.adj.induce (I : Set ℕ)).Walk x y)
      {u v : ℕ} (hu : u ∈ M.branchSet x.1) (hv : v ∈ M.branchSet y.1),
      (G.adj.induce {w | ∃ g ∈ I, w ∈ M.branchSet g}).Reachable
        ⟨u, x.1, x.2, hu⟩ ⟨v, y.1, y.2, hv⟩ := by
    intro x y q
    induction q with
    | @nil x =>
      intro u v hu hv
      obtain ⟨p⟩ := (hM.2.2.2.1 x.1 (hI_sub x.1 x.2)).preconnected ⟨u, hu⟩ ⟨v, hv⟩
      let f : (G.adj.induce (M.branchSet x.1)) →g (G.adj.induce {w | ∃ g ∈ I, w ∈ M.branchSet g}) :=
        ⟨fun z => ⟨z.1, x.1, x.2, z.2⟩, fun huv => huv⟩
      exact ⟨p.map f⟩
    | @cons x y z hxy rest ih =>
      intro u v hu hv
      obtain ⟨hne, e, he, hJ⟩ := hxy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, p, hp, q', hq', hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
      change p ∈ M.branchSet (H.edges[j]'hj).1 at hp
      change q' ∈ M.branchSet (H.edges[j]'hj).2 at hq'
      have hpx : ∃ a' ∈ M.branchSet x.1, ∃ b' ∈ M.branchSet y.1, G.adj.Adj a' b' := by
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hp; rw [h2] at hq'
          have hne' : p ≠ q' := fun hEq => Set.disjoint_left.mp
            (hM.2.2.2.2.1 _ (hI_sub x.1 x.2) _ (hI_sub y.1 y.2) hne) hp (hEq ▸ hq')
          exact ⟨p, hp, q', hq', ⟨hne', G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
        · rw [h1] at hp; rw [h2] at hq'
          have hne' : q' ≠ p := fun hEq => Set.disjoint_left.mp
            (hM.2.2.2.2.1 _ (hI_sub x.1 x.2) _ (hI_sub y.1 y.2) hne) hq' (hEq ▸ hp)
          exact ⟨q', hq', p, hp, ⟨hne', G.edge ⟨M.edge.getD j 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
      obtain ⟨a', ha', b', hb', hab'⟩ := hpx
      obtain ⟨pu⟩ := (hM.2.2.2.1 x.1 (hI_sub x.1 x.2)).preconnected ⟨u, hu⟩ ⟨a', ha'⟩
      let f : (G.adj.induce (M.branchSet x.1)) →g (G.adj.induce {w | ∃ g ∈ I, w ∈ M.branchSet g}) :=
        ⟨fun t => ⟨t.1, x.1, x.2, t.2⟩, fun h => h⟩
      have h1 : (G.adj.induce {w | ∃ g ∈ I, w ∈ M.branchSet g}).Reachable
          ⟨u, x.1, x.2, hu⟩ ⟨a', x.1, x.2, ha'⟩ := ⟨pu.map f⟩
      have h2 : (G.adj.induce {w | ∃ g ∈ I, w ∈ M.branchSet g}).Adj
          ⟨a', x.1, x.2, ha'⟩ ⟨b', y.1, y.2, hb'⟩ := hab'
      exact (h1.trans h2.reachable).trans (ih hb' hv)
  exact hlift w hva hvb

/-- Every strictly inner branch (`1 ≤ row ≤ h - 2`, `1 ≤ col ≤ h - 2`) of a `grid h h` model
whose centre branch lies in a component `B` off `L` lies inside `B`. -/
theorem inner_subset_B_of_comp {p : ℕ} {Q : Graph} {M : MinorModel}
    (hM : M.IsModel (grid (hParam p) (hParam p)) Q)
    (L : PhysicalPerimeter Q (hParam p) 0 M)
    {B : Finset ℕ} (hB_comp : IsComponentOff Q B L.verts.toFinset)
    (hB_center : ∀ v ∈ M.branchSet (gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)), v ∈ B)
    {row col : ℕ}
    (hr1 : 1 ≤ row) (hr2 : row ≤ hParam p - 2) (hc1 : 1 ≤ col) (hc2 : col ≤ hParam p - 2) :
    ∀ v ∈ M.branchSet (gridVertex (hParam p) row col), v ∈ B := by
  let h := hParam p
  have hh5 : 5 ≤ h := hParam_ge_five p
  -- First note every strictly inner branch is disjoint from `L.verts` (since `L.verts` lies in
  -- cycle `0`).
  have hinner_disj_L : ∀ r' c', 1 ≤ r' → r' ≤ h - 2 → 1 ≤ c' → c' ≤ h - 2 →
      ∀ v ∈ M.branchSet (gridVertex h r' c'), v ∉ L.verts := by
    intro r' c' h1 h2 h3 h4 v hv hvL
    obtain ⟨k, hk⟩ := L.verts_mem_iff.mp hvL
    have hv_ring := L.seg_in_branch k v hk
    have hgb := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    have hne : gridVertex h r' c' ≠ ringVert h 0 k.1 := fun hEq => by
      have hc := gridVertex_inj (by omega) (by omega) hEq
      rcases hgb.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
    exact Set.disjoint_left.mp
      (hM.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (ringVert_lt (by omega) k.2) hne)
      hv hv_ring
  -- All strictly inner grid vertices form a connected set in `grid h h` containing `(c, c)`.
  let I : Finset ℕ := ((Finset.Icc 1 (h - 2)).product (Finset.Icc 1 (h - 2))).image
    fun rc => gridVertex h rc.1 rc.2
  have hI_mem : ∀ r' c', 1 ≤ r' → r' ≤ h - 2 → 1 ≤ c' → c' ≤ h - 2 → gridVertex h r' c' ∈ I := by
    intro r' c' h1 h2 h3 h4
    exact Finset.mem_image.mpr ⟨(r', c'), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩, rfl⟩
  have hI_sub : ∀ g ∈ I, g < (grid h h).n := by
    intro g hg
    obtain ⟨⟨r', c'⟩, hrc, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hr', hc'⟩ := Finset.mem_product.mp hrc
    exact gridVertex_lt (by have := (Finset.mem_Icc.mp hr').2; omega)
      (by have := (Finset.mem_Icc.mp hc').2; omega)
  have hI_conn : (grid h h).IsConnectedSet (I : Set ℕ) := by
    have h11 : gridVertex h 1 1 ∈ I := hI_mem 1 1 le_rfl (by omega) le_rfl (by omega)
    refine { nonempty := ⟨⟨_, h11⟩⟩, preconnected := fun a b => ?_ }
    have hto11 : ∀ r' c' (h1 : 1 ≤ r') (h2 : r' ≤ h - 2) (h3 : 1 ≤ c') (h4 : c' ≤ h - 2),
        ((grid h h).adj.induce (I : Set ℕ)).Reachable
          ⟨gridVertex h r' c', hI_mem r' c' h1 h2 h3 h4⟩ ⟨gridVertex h 1 1, h11⟩ := by
      intro r' c' h1 h2 h3 h4
      have hcol : ∀ d (hd : 1 + d ≤ c'),
          ((grid h h).adj.induce (I : Set ℕ)).Reachable
            ⟨gridVertex h r' (1 + d), hI_mem r' (1 + d) h1 h2 (by omega) (by omega)⟩
            ⟨gridVertex h r' 1, hI_mem r' 1 h1 h2 le_rfl (by omega)⟩ := by
        intro d
        induction d with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ d ih =>
          intro hd
          have hstep : (grid h h).adj.Adj (gridVertex h r' (1 + d)) (gridVertex h r' (1 + (d + 1))) := by
            rw [show 1 + (d + 1) = (1 + d) + 1 by omega]
            exact grid_adj_horiz (by omega) (by omega)
          have hadj : ((grid h h).adj.induce (I : Set ℕ)).Adj
              ⟨gridVertex h r' (1 + (d + 1)), hI_mem r' (1 + (d + 1)) h1 h2 (by omega) (by omega)⟩
              ⟨gridVertex h r' (1 + d), hI_mem r' (1 + d) h1 h2 (by omega) (by omega)⟩ := hstep.symm
          exact hadj.reachable.trans (ih (by omega))
      have hrow : ∀ d (hd : 1 + d ≤ r'),
          ((grid h h).adj.induce (I : Set ℕ)).Reachable
            ⟨gridVertex h (1 + d) 1, hI_mem (1 + d) 1 (by omega) (by omega) le_rfl (by omega)⟩
            ⟨gridVertex h 1 1, h11⟩ := by
        intro d
        induction d with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ d ih =>
          intro hd
          have hstep : (grid h h).adj.Adj (gridVertex h (1 + d) 1) (gridVertex h (1 + (d + 1)) 1) := by
            rw [show 1 + (d + 1) = (1 + d) + 1 by omega]
            exact grid_adj_vert (by omega) (by omega)
          have hadj : ((grid h h).adj.induce (I : Set ℕ)).Adj
              ⟨gridVertex h (1 + (d + 1)) 1, hI_mem (1 + (d + 1)) 1 (by omega) (by omega) le_rfl (by omega)⟩
              ⟨gridVertex h (1 + d) 1, hI_mem (1 + d) 1 (by omega) (by omega) le_rfl (by omega)⟩ := hstep.symm
          exact hadj.reachable.trans (ih (by omega))
      have h1' := hcol (c' - 1) (by omega)
      have h2' := hrow (r' - 1) (by omega)
      have hcEq : 1 + (c' - 1) = c' := by omega
      have hrEq : 1 + (r' - 1) = r' := by omega
      have h1'' : ((grid h h).adj.induce (I : Set ℕ)).Reachable
          ⟨gridVertex h r' c', hI_mem r' c' h1 h2 h3 h4⟩
          ⟨gridVertex h r' 1, hI_mem r' 1 h1 h2 le_rfl (by omega)⟩ := by simpa [hcEq] using h1'
      have h2'' : ((grid h h).adj.induce (I : Set ℕ)).Reachable
          ⟨gridVertex h r' 1, hI_mem r' 1 h1 h2 le_rfl (by omega)⟩
          ⟨gridVertex h 1 1, h11⟩ := by simpa [hrEq] using h2'
      exact h1''.trans h2''
    obtain ⟨⟨r1, c1⟩, hrc1, ha⟩ := Finset.mem_image.mp a.2
    obtain ⟨hr1', hc1'⟩ := Finset.mem_product.mp hrc1
    obtain ⟨r1a, r1b⟩ := Finset.mem_Icc.mp hr1'
    obtain ⟨c1a, c1b⟩ := Finset.mem_Icc.mp hc1'
    obtain ⟨⟨r2, c2⟩, hrc2, hb⟩ := Finset.mem_image.mp b.2
    obtain ⟨hr2', hc2'⟩ := Finset.mem_product.mp hrc2
    obtain ⟨r2a, r2b⟩ := Finset.mem_Icc.mp hr2'
    obtain ⟨c2a, c2b⟩ := Finset.mem_Icc.mp hc2'
    have hA : a = ⟨gridVertex h r1 c1, hI_mem r1 c1 r1a r1b c1a c1b⟩ := Subtype.ext ha.symm
    have hB : b = ⟨gridVertex h r2 c2, hI_mem r2 c2 r2a r2b c2a c2b⟩ := Subtype.ext hb.symm
    rw [hA, hB]
    exact (hto11 r1 c1 r1a r1b c1a c1b).trans (hto11 r2 c2 r2a r2b c2a c2b).symm
  -- Lift `I` to `Q` via `union_branches_connected`, avoiding `L.verts`, starting from the centre branch in `B`.
  have hU_conn := union_branches_connected hM hI_sub hI_conn
  have hc_in_I : gridVertex h (gridCenterRow p) (gridCenterRow p) ∈ I :=
    hI_mem _ _ (by unfold gridCenterRow; omega) (by have := hParam_eq p; omega)
      (by unfold gridCenterRow; omega) (by have := hParam_eq p; omega)
  have hrc_in_I : gridVertex h row col ∈ I := hI_mem row col hr1 hr2 hc1 hc2
  obtain ⟨⟨v₀, hv₀⟩⟩ := (hM.2.2.2.1 _ (hI_sub _ hc_in_I)).nonempty
  intro v hv
  obtain ⟨q⟩ := hU_conn.preconnected ⟨v₀, _, hc_in_I, hv₀⟩ ⟨v, _, hrc_in_I, hv⟩
  have hwalk_B : ∀ {a b : {w | ∃ g ∈ I, w ∈ M.branchSet g}}
      (walk : (Q.adj.induce _).Walk a b), a.1 ∈ B → b.1 ∈ B := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro haB
      obtain ⟨g, hgI, hbg⟩ := b.2
      obtain ⟨⟨r', c'⟩, hrc', rfl⟩ := Finset.mem_image.mp hgI
      obtain ⟨hr', hc'⟩ := Finset.mem_product.mp hrc'
      have hb_notL : b.1 ∉ L.verts.toFinset := by
        rw [List.mem_toFinset]
        exact hinner_disj_L r' c' (Finset.mem_Icc.mp hr').1 (Finset.mem_Icc.mp hr').2
          (Finset.mem_Icc.mp hc').1 (Finset.mem_Icc.mp hc').2 b.1 hbg
      have hb_lt : b.1 < Q.n := hM.2.2.1 _ (hI_sub _ (hI_mem r' c' (Finset.mem_Icc.mp hr').1
        (Finset.mem_Icc.mp hr').2 (Finset.mem_Icc.mp hc').1 (Finset.mem_Icc.mp hc').2)) b.1 hbg
      exact ih (hB_comp.2.2 a.1 haB b.1 hb_lt hb_notL hab)
  exact hwalk_B q (hB_center v₀ hv₀)

/-- Every strictly inner branch (`1 ≤ row ≤ h - 2`, `1 ≤ col ≤ h - 2`) of a `SquareGridHit`
lies inside the centre component `B` (Section 9). -/
theorem squareGridHit_inner_subset_B {p : ℕ} {Q : Graph} {y x : ℕ}
    (hit : SquareGridHit p Q y x) {row col : ℕ}
    (hr1 : 1 ≤ row) (hr2 : row ≤ hParam p - 2) (hc1 : 1 ≤ col) (hc2 : col ≤ hParam p - 2) :
    ∀ v ∈ hit.M.branchSet (gridVertex (hParam p) row col), v ∈ hit.B :=
  inner_subset_B_of_comp hit.hM hit.L hit.hB_comp hit.hB_center hr1 hr2 hc1 hc2

/-- **Pocket lifting from `Q = F / U` back to `F`** (Claim 9.C):
given a square-grid hit in `Q = suffixQuotient F U` avoiding `y = F.n`, `B` has no `F`-neighbour in
`U`, `B` is a connected component of `F - V(L)`, the pocket `F[B ∪ V(L)]` is planar with identical
adjacencies to `Q[B ∪ V(L)]`, and the `(h - 2) × (h - 2)` strictly inner subgrid lifts to a minor
model in `F` whose branches all lie in `B` (agreeing with `hit.M` on every strictly inner cell). -/
theorem lift_pocket_to_residual {p : ℕ} {F : Graph} {U : Finset ℕ} {x : ℕ}
    (hF : F.IsValid) (hU : U ⊆ Finset.range F.n)
    (hit : SquareGridHit p (suffixQuotient F U) F.n x) :
    (hit.B ∪ hit.L.verts.toFinset ⊆ Finset.range F.n \ U) ∧
    (∀ u ∈ hit.B, ∀ w ∈ U, ¬ F.adj.Adj u w) ∧
    IsComponentOff F hit.B hit.L.verts.toFinset ∧
    (residualGraph F (hit.B ∪ hit.L.verts.toFinset)).EmbedsIn 2 True ∧
    (∀ u ∈ hit.B ∪ hit.L.verts.toFinset, ∀ v ∈ hit.B ∪ hit.L.verts.toFinset,
      (suffixQuotient F U).adj.Adj u v ↔ F.adj.Adj u v) ∧
    ∃ M_in : MinorModel,
      M_in.IsModel (grid (hParam p - 2) (hParam p - 2)) F ∧
      ∀ r < hParam p - 2, ∀ c < hParam p - 2,
        M_in.branchSet (gridVertex (hParam p - 2) r c) =
          hit.M.branchSet (gridVertex (hParam p) (r + 1) (c + 1)) := by
  let Q := suffixQuotient F U
  let h := hParam p
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hnotU_of_adj : ∀ {u v : ℕ}, Q.adj.Adj u v → u ∉ U := fun huv huU =>
    suffixQuotient_not_adj_of_mem_U hU huU huv
  have hL_sub : hit.L.verts.toFinset ⊆ Finset.range F.n \ U := by
    intro v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hadj := hit.L.verts_cycle_adj (by omega) ⟨i, hi⟩
    have hv_notU : hit.L.verts[i] ∉ U := hnotU_of_adj hadj
    have hv_ne_y : hit.L.verts[i] ≠ F.n := by
      intro hEq; have hm := List.getElem_mem hi; rw [hEq] at hm; exact hit.hno_y.2 hm
    have hv_lt : hit.L.verts[i] < F.n + 1 := hit.L.verts_sub_n (by omega) hit.hM _ (List.getElem_mem hi)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hv_notU⟩
  have hB_sub_F : hit.B ⊆ Finset.range F.n \ U := by
    intro v hv
    have hv_lt : v < F.n + 1 := Finset.mem_range.mp (hit.hB_sub hv)
    have hv_ne_y : v ≠ F.n := fun hEq => hit.hno_y.1 (hEq ▸ hv)
    have hv_notU : v ∉ U := by
      have h11 := squareGridHit_inner_subset_B hit (row := 1) (col := 1) le_rfl (by omega) le_rfl (by omega)
      have h12 := squareGridHit_inner_subset_B hit (row := 1) (col := 2) le_rfl (by omega) (by omega) (by omega)
      obtain ⟨⟨a, ha⟩⟩ := (hit.hM.2.2.2.1 (gridVertex h 1 1) (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).nonempty
      obtain ⟨⟨b, hb⟩⟩ := (hit.hM.2.2.2.1 (gridVertex h 1 2) (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).nonempty
      have hab_ne : a ≠ b := fun hEq => Set.disjoint_left.mp
        (hit.hM.2.2.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega))
          (by unfold gridVertex; omega)) ha (hEq ▸ hb)
      have hother : ∃ w ∈ hit.B, w ≠ v := by
        by_cases h1 : a = v
        · exact ⟨b, h12 b hb, fun h => hab_ne (h1.trans h.symm)⟩
        · exact ⟨a, h11 a ha, h1⟩
      obtain ⟨w, hwB, hw_ne⟩ := hother
      obtain ⟨q⟩ := hit.hB_comp.2.1.preconnected ⟨v, hv⟩ ⟨w, hwB⟩
      have hhas_adj : ∀ {s t : (hit.B : Set ℕ)} (walk : (Q.adj.induce (hit.B : Set ℕ)).Walk s t),
          s.1 ≠ t.1 → ∃ z, Q.adj.Adj s.1 z := by
        intro s t walk
        cases walk with
        | nil => intro h; exact (h rfl).elim
        | cons hst _ => intro _; exact ⟨_, hst⟩
      obtain ⟨z, hvz⟩ := hhas_adj q hw_ne.symm
      exact hnotU_of_adj hvz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hv_notU⟩
  have hPkt_sub : hit.B ∪ hit.L.verts.toFinset ⊆ Finset.range F.n \ U :=
    Finset.union_subset hB_sub_F hL_sub
  have hno_U_nbr : ∀ u ∈ hit.B, ∀ w ∈ U, ¬ F.adj.Adj u w := by
    intro u huB w hwU huw
    have hu := Finset.mem_sdiff.mp (hB_sub_F huB)
    have hu_y : Q.adj.Adj u F.n := suffixQuotient_adj_iff.mpr (Or.inr (Or.inl ⟨Finset.mem_range.mp hu.1, hu.2, rfl, w, hwU, huw⟩))
    have hyB : F.n ∈ hit.B := hit.hB_comp.2.2 u huB F.n (by change F.n < F.n + 1; omega)
      (by rw [List.mem_toFinset]; exact hit.hno_y.2) hu_y
    exact hit.hno_y.1 hyB
  have hadj_iff : ∀ u ∈ Finset.range F.n \ U, ∀ v ∈ Finset.range F.n \ U,
      Q.adj.Adj u v ↔ F.adj.Adj u v := by
    intro u hu v hv
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
    have hu_lt := Finset.mem_range.mp hu1
    have hv_lt := Finset.mem_range.mp hv1
    rw [suffixQuotient_adj_iff]
    constructor
    · rintro (⟨_, _, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩)
      · exact h
      · omega
      · omega
    · intro h; exact Or.inl ⟨hu_lt, hv_lt, hu2, hv2, h⟩
  have hB_comp_F : IsComponentOff F hit.B hit.L.verts.toFinset := by
    refine ⟨hit.hB_comp.1, ?_, ?_⟩
    · refine { nonempty := hit.hB_comp.2.1.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨q⟩ := hit.hB_comp.2.1.preconnected a b
      exact ⟨q.map ⟨id, fun {u v} huv => (hadj_iff u.1 (hB_sub_F u.2) v.1 (hB_sub_F v.2)).mp huv⟩⟩
    · intro u huB v hv_lt hv_notL huv
      have hv_notU : v ∉ U := fun hvU => hno_U_nbr u huB v hvU huv
      have hv_in : v ∈ Finset.range F.n \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hv_notU⟩
      exact hit.hB_comp.2.2 u huB v (by change v < F.n + 1; omega) hv_notL
        ((hadj_iff u (hB_sub_F huB) v hv_in).mpr huv)
  have hplan_F : (residualGraph F (hit.B ∪ hit.L.verts.toFinset)).EmbedsIn 2 True := by
    refine embedsIn_sphere_of_adj_le (residualGraph_isValid hF _)
      (residualGraph_isValid (suffixQuotient_isSimple F U).1 _) (fun u v huv => ?_) hit.hplanar
    obtain ⟨hu, hv, hFuv⟩ := residualGraph_adj_iff.mp huv
    exact residualGraph_adj_iff.mpr ⟨hu, hv, (hadj_iff u (hPkt_sub hu) v (hPkt_sub hv)).mpr hFuv⟩
  -- Lift the strictly inner `(h - 2) × (h - 2)` subgrid directly into `F`.
  let h' := h - 2
  have hh'_pos : 0 < h' := by omega
  let brIn (x : Fin (grid h' h').n) : List ℕ :=
    hit.M.branch.getD (gridVertex h (x.1 / h' + 1) (x.1 % h' + 1)) []
  have hbrIn_mem : ∀ (x : Fin (grid h' h').n) (v : ℕ),
      v ∈ brIn x ↔ v ∈ hit.M.branchSet (gridVertex h (x.1 / h' + 1) (x.1 % h' + 1)) := fun _ _ => Iff.rfl
  have hbrIn_B : ∀ (x : Fin (grid h' h').n) (v : ℕ), v ∈ brIn x → v ∈ hit.B := by
    intro x v hv
    have hx_lt : x.1 < h' * h' := x.2
    have hr : x.1 / h' < hParam p - 2 := Nat.div_lt_of_lt_mul hx_lt
    have hc : x.1 % h' < hParam p - 2 := Nat.mod_lt x.1 hh'_pos
    have h1r : 1 ≤ x.1 / h' + 1 := Nat.le_add_left 1 _
    have h2r : x.1 / h' + 1 ≤ hParam p - 2 := hr
    have h1c : 1 ≤ x.1 % h' + 1 := Nat.le_add_left 1 _
    have h2c : x.1 % h' + 1 ≤ hParam p - 2 := hc
    exact squareGridHit_inner_subset_B hit h1r h2r h1c h2c v ((hbrIn_mem x v).mp hv)
  obtain ⟨M_in, hM_in, hM_in_eq⟩ := exists_minorModel_of_branches (G := F) (grid_isValid h' h') brIn
    (fun x v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (hB_sub_F (hbrIn_B x v hv))).1)
    (fun x => by
      have hx_lt : x.1 < h' * h' := x.2
      have hr : x.1 / h' < h - 2 := Nat.div_lt_of_lt_mul hx_lt
      have hc : x.1 % h' < h - 2 := Nat.mod_lt x.1 hh'_pos
      have hset : {v | v ∈ brIn x} = hit.M.branchSet (gridVertex h (x.1 / h' + 1) (x.1 % h' + 1)) := rfl
      rw [hset]
      have hconnQ := hit.hM.2.2.2.1 (gridVertex h (x.1 / h' + 1) (x.1 % h' + 1))
        (gridVertex_lt (r := h) (c := h) (by omega) (by omega))
      refine { nonempty := hconnQ.nonempty, preconnected := fun a b => ?_ }
      obtain ⟨q⟩ := hconnQ.preconnected a b
      exact ⟨q.map ⟨id, fun {u v} huv =>
        (hadj_iff u.1 (hB_sub_F (hbrIn_B x u.1 u.2)) v.1 (hB_sub_F (hbrIn_B x v.1 v.2))).mp huv⟩⟩)
    (fun x y hxy => by
      have hx_lt : x.1 < h' * h' := x.2
      have hy_lt : y.1 < h' * h' := y.2
      have hrx : x.1 / h' < h - 2 := Nat.div_lt_of_lt_mul hx_lt
      have hcx : x.1 % h' < h - 2 := Nat.mod_lt x.1 hh'_pos
      have hry : y.1 / h' < h - 2 := Nat.div_lt_of_lt_mul hy_lt
      have hcy : y.1 % h' < h - 2 := Nat.mod_lt y.1 hh'_pos
      have hne_g : gridVertex h (x.1 / h' + 1) (x.1 % h' + 1) ≠ gridVertex h (y.1 / h' + 1) (y.1 % h' + 1) := by
        intro hEq
        have hc := gridVertex_inj (by omega) (by omega) hEq
        have h1 : x.1 / h' = y.1 / h' := by omega
        have h2 : x.1 % h' = y.1 % h' := by omega
        apply hxy; ext
        rw [← Nat.div_add_mod x.1 h', ← Nat.div_add_mod y.1 h', h1, h2]
      exact hit.hM.2.2.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) _
        (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) hne_g)
    (fun j => by
      obtain ⟨h1, h2⟩ := grid_isValid h' h' ((grid h' h').edge j) (List.getElem_mem j.2)
      refine ⟨h1, h2, ?_⟩
      let x : Fin (grid h' h').n := ⟨((grid h' h').edge j).1, h1⟩
      let y : Fin (grid h' h').n := ⟨((grid h' h').edge j).2, h2⟩
      have hx_lt : x.1 < h' * h' := x.2
      have hy_lt : y.1 < h' * h' := y.2
      have hrx : x.1 / h' < h - 2 := Nat.div_lt_of_lt_mul hx_lt
      have hcx : x.1 % h' < h - 2 := Nat.mod_lt x.1 hh'_pos
      have hry : y.1 / h' < h - 2 := Nat.div_lt_of_lt_mul hy_lt
      have hcy : y.1 % h' < h - 2 := Nat.mod_lt y.1 hh'_pos
      have he_mem := List.getElem_mem j.2
      rw [mem_grid_edges_iff] at he_mem
      have hadj_h : (grid h h).adj.Adj
          (gridVertex h (x.1 / h' + 1) (x.1 % h' + 1))
          (gridVertex h (y.1 / h' + 1) (y.1 % h' + 1)) := by
        rcases he_mem with ⟨r, hr, c, hc, hEq⟩ | ⟨r, hr, c, hc, hEq⟩
        · have hxEq : x.1 = gridVertex h' r c := congrArg Prod.fst hEq
          have hyEq : y.1 = gridVertex h' r (c + 1) := congrArg Prod.snd hEq
          have hdiv1 : x.1 / h' = r := by rw [hxEq]; unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_div hh'_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod1 : x.1 % h' = c := by rw [hxEq]; unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdiv2 : y.1 / h' = r := by rw [hyEq]; unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_div hh'_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
          have hmod2 : y.1 % h' = c + 1 := by rw [hyEq]; unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          rw [hdiv1, hmod1, hdiv2, hmod2]
          exact grid_adj_horiz (by omega) (by omega)
        · have hxEq : x.1 = gridVertex h' r c := congrArg Prod.fst hEq
          have hyEq : y.1 = gridVertex h' (r + 1) c := congrArg Prod.snd hEq
          have hdiv1 : x.1 / h' = r := by rw [hxEq]; unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_div hh'_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
          have hmod1 : x.1 % h' = c := by rw [hxEq]; unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          have hdiv2 : y.1 / h' = r + 1 := by rw [hyEq]; unfold gridVertex; rw [Nat.mul_comm (r + 1) h', Nat.mul_add_div hh'_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
          have hmod2 : y.1 % h' = c := by rw [hyEq]; unfold gridVertex; rw [Nat.mul_comm (r + 1) h', Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          rw [hdiv1, hmod1, hdiv2, hmod2]
          exact grid_adj_vert (by omega) (by omega)
      obtain ⟨hne, e, he, hJ⟩ := hadj_h
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hit.hM.2.2.2.2.2 ⟨k, hk⟩
      change a ∈ hit.M.branchSet ((grid h h).edges[k]'hk).1 at ha
      change b ∈ hit.M.branchSet ((grid h h).edges[k]'hk).2 at hb
      have hrx' : x.1 / h' + 1 < h := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hrx 1) (by dsimp only [h]; omega)
      have hcx' : x.1 % h' + 1 < h := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcx 1) (by dsimp only [h]; omega)
      have hry' : y.1 / h' + 1 < h := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hry 1) (by dsimp only [h]; omega)
      have hcy' : y.1 % h' + 1 < h := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcy 1) (by dsimp only [h]; omega)
      have hgx_lt : gridVertex h (x.1 / h' + 1) (x.1 % h' + 1) < (grid h h).n :=
        gridVertex_lt hrx' hcx'
      have hgy_lt : gridVertex h (y.1 / h' + 1) (y.1 % h' + 1) < (grid h h).n :=
        gridVertex_lt hry' hcy'
      rcases hJ with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA] at ha; rw [hB] at hb
        have hab_ne : a ≠ b := fun hEq => Set.disjoint_left.mp
          (hit.hM.2.2.2.2.1 _ hgx_lt _ hgy_lt hne) ha (hEq ▸ hb)
        have hQab : Q.adj.Adj a b := ⟨hab_ne, Q.edge ⟨hit.M.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩
        exact ⟨a, (hbrIn_mem x a).mpr ha, b, (hbrIn_mem y b).mpr hb,
          (hadj_iff a (hB_sub_F (hbrIn_B x a ha)) b (hB_sub_F (hbrIn_B y b hb))).mp hQab⟩
      · rw [hA] at ha; rw [hB] at hb
        have hba_ne : b ≠ a := fun hEq => Set.disjoint_left.mp
          (hit.hM.2.2.2.2.1 _ hgx_lt _ hgy_lt hne) hb (hEq ▸ ha)
        have hQba : Q.adj.Adj b a := ⟨hba_ne, Q.edge ⟨hit.M.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩
        exact ⟨b, (hbrIn_mem x b).mpr hb, a, (hbrIn_mem y a).mpr ha,
          (hadj_iff b (hB_sub_F (hbrIn_B x b hb)) a (hB_sub_F (hbrIn_B y a ha))).mp hQba⟩)
  refine ⟨hPkt_sub, hno_U_nbr, hB_comp_F, hplan_F, fun u hu v hv => hadj_iff u (hPkt_sub hu) v (hPkt_sub hv),
    M_in, hM_in, fun r hr c hc => ?_⟩
  have hx : gridVertex h' r c < (grid h' h').n := gridVertex_lt hr hc
  rw [hM_in_eq ⟨gridVertex h' r c, hx⟩]
  have hdiv : gridVertex h' r c / h' = r := by
    unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_div hh'_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : gridVertex h' r c % h' = c := by
    unfold gridVertex; rw [Nat.mul_comm r h', Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  ext v; simp [brIn, hdiv, hmod, MinorModel.branchSet, h]

/-! ## Part 4: Claim 9.D — Concentric perimeters separate `L` from the centre -/

/-- Cycle-order helper: if `u` and `v` are nodup lists of equal length `L ≥ 4` representing the
same set of vertices such that consecutive entries of `u` (mod `L`) are adjacent along the cycle
`v`, then `u` is a cyclic shift of `v` or of `v.reverse`, and therefore preserves `Crosses`. -/
private theorem crosses_of_cycle_reindexing {u v : List ℕ}
    (hL : 4 ≤ v.length) (hlen : u.length = v.length)
    (hu_nd : u.Nodup) (hv_nd : v.Nodup)
    (hmem : ∀ x, x ∈ u → x ∈ v)
    (hstep : ∀ i : Fin u.length,
      let a := v.idxOf u[i]
      let b := v.idxOf (u[(i.1 + 1) % u.length]'(Nat.mod_lt _ (Fin.pos i)))
      b = (a + 1) % v.length ∨ a = (b + 1) % v.length)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ v) (ha₂ : a₂ ∈ v) (hb₁ : b₁ ∈ v) (hb₂ : b₂ ∈ v)
    (hcross : Crosses v a₁ a₂ b₁ b₂) :
    Crosses u a₁ a₂ b₁ b₂ := by
  -- Show there exists `s < v.length` and `dir : Bool` such that `v.idxOf u[k] = (s + k) % L` or `(s + L - k) % L`.
  let L := v.length
  let pos (k : ℕ) (hk : k < L) : ℕ := v.idxOf (u[k]'(by omega))
  have hpos_lt : ∀ k hk, pos k hk < L := fun k hk =>
    List.idxOf_lt_length_iff.mpr (hmem _ (List.getElem_mem _))
  have hpos_inj : ∀ k₁ hk₁ k₂ hk₂, pos k₁ hk₁ = pos k₂ hk₂ → k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ hEq => by
    have h1 : v[pos k₁ hk₁]'(hpos_lt k₁ hk₁) = u[k₁]'(by omega) := List.getElem_idxOf _
    have h2 : v[pos k₂ hk₂]'(hpos_lt k₂ hk₂) = u[k₂]'(by omega) := List.getElem_idxOf _
    have huEq : u[k₁]'(by omega) = u[k₂]'(by omega) := by rw [← h1, ← h2]; congr 1
    exact (List.Nodup.getElem_inj_iff hu_nd).mp huEq
  have hstep0 := hstep ⟨0, by omega⟩
  simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < u.length by omega)] at hstep0
  let s := pos 0 (by omega)
  have hs_lt : s < L := hpos_lt 0 (by omega)
  have hdir : (∀ k (hk : k < L), pos k hk = (s + k) % L) ∨
      (∀ k (hk : k < L), pos k hk = (s + L - k) % L) := by
    have hmod_cancel : ∀ a b : ℕ, a < L → b < L → (a + 1) % L = (b + 1) % L → a = b := by
      intro a b ha hb hEq
      by_cases h1 : a + 1 < L <;> by_cases h2 : b + 1 < L
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; omega
      · have h2e : b + 1 = L := by omega
        rw [Nat.mod_eq_of_lt h1, h2e, Nat.mod_self] at hEq; omega
      · have h1e : a + 1 = L := by omega
        rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hEq; omega
      · omega
    rcases hstep0 with hf | hb
    · left
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => simp [s, Nat.mod_eq_of_lt hs_lt]
        | 1 => simpa [pos, s] using hf
        | m + 2 =>
          have hm1 : pos (m + 1) (by omega) = (s + (m + 1)) % L := ih (m + 1) (by omega) (by omega)
          have hm0 : pos m (by omega) = (s + m) % L := ih m (by omega) (by omega)
          have hst := hstep ⟨m + 1, by omega⟩
          simp only [Nat.mod_eq_of_lt (show m + 1 + 1 < u.length by omega)] at hst
          have hst' : pos (m + 2) hk = (pos (m + 1) (by omega) + 1) % L ∨
              pos (m + 1) (by omega) = (pos (m + 2) hk + 1) % L := hst
          rcases hst' with hfwd | hbwd
          · rw [hfwd, hm1, Nat.mod_add_mod, Nat.add_assoc]
          · exfalso
            have hmod_eq : (pos (m + 2) hk + 1) % L = (pos m (by omega) + 1) % L := by
              rw [← hbwd, hm1, hm0, Nat.mod_add_mod, Nat.add_assoc]
            have hEq_pos := hmod_cancel _ _ (hpos_lt (m + 2) hk) (hpos_lt m (by omega)) hmod_eq
            have := hpos_inj (m + 2) hk m (by omega) hEq_pos; omega
    · right
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => simp [s, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
        | 1 =>
          have h1 : (pos 1 hk + 1) % L = ((s + L - 1) % L + 1) % L := by
            rw [Nat.mod_add_mod, show s + L - 1 + 1 = s + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hs_lt]; exact hb.symm
          exact hmod_cancel _ _ (hpos_lt 1 hk) (Nat.mod_lt _ (by omega)) h1
        | m + 2 =>
          have hm1 : pos (m + 1) (by omega) = (s + L - (m + 1)) % L := ih (m + 1) (by omega) (by omega)
          have hm0 : pos m (by omega) = (s + L - m) % L := ih m (by omega) (by omega)
          have hst := hstep ⟨m + 1, by omega⟩
          simp only [Nat.mod_eq_of_lt (show m + 1 + 1 < u.length by omega)] at hst
          have hst' : pos (m + 2) hk = (pos (m + 1) (by omega) + 1) % L ∨
              pos (m + 1) (by omega) = (pos (m + 2) hk + 1) % L := hst
          rcases hst' with hfwd | hbwd
          · exfalso
            have hEq_pos : pos (m + 2) hk = pos m (by omega) := by
              rw [hfwd, hm1, hm0, Nat.mod_add_mod]
              congr 1; omega
            have := hpos_inj (m + 2) hk m (by omega) hEq_pos; omega
          · have h1 : (pos (m + 2) hk + 1) % L = ((s + L - (m + 2)) % L + 1) % L := by
              rw [Nat.mod_add_mod, show s + L - (m + 2) + 1 = s + L - (m + 1) by omega]
              exact hbwd.symm.trans hm1
            exact hmod_cancel _ _ (hpos_lt (m + 2) hk) (Nat.mod_lt _ (by omega)) h1
  -- Every vertex of `v` also lies in `u` (by cardinality / injection).
  have hv_mem_u : ∀ x ∈ v, x ∈ u := by
    have hsub : u.toFinset ⊆ v.toFinset := fun x hx => List.mem_toFinset.mpr (hmem x (List.mem_toFinset.mp hx))
    have hcard : u.toFinset.card = v.toFinset.card := by
      rw [List.toFinset_card_of_nodup hu_nd, List.toFinset_card_of_nodup hv_nd, hlen]
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x hx; exact List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hx)
  -- Express `v.idxOf x` in terms of `u.idxOf x` for all `x ∈ v`.
  have hrel : ∀ x ∈ v,
      (∀ k hk, pos k hk = (s + k) % L) → v.idxOf x = (s + u.idxOf x) % L := fun x hx hf => by
    have hx_u := hv_mem_u x hx
    have hlt := List.idxOf_lt_length_iff.mpr hx_u
    have := hf (u.idxOf x) (by omega)
    dsimp only [pos] at this; rw [List.getElem_idxOf] at this; exact this
  have hrel_rev : ∀ x ∈ v,
      (∀ k hk, pos k hk = (s + L - k) % L) → v.idxOf x = (s + L - u.idxOf x) % L := fun x hx hb => by
    have hx_u := hv_mem_u x hx
    have hlt := List.idxOf_lt_length_iff.mpr hx_u
    have := hb (u.idxOf x) (by omega)
    dsimp only [pos] at this; rw [List.getElem_idxOf] at this; exact this
  -- Pure arithmetic: cyclic shift preserves `CyclicBetween`, reversal flips `CyclicBetween a b c` to `CyclicBetween b a c`.
  have hA1 := List.idxOf_lt_length_iff.mpr (hv_mem_u a₁ ha₁)
  have hA2 := List.idxOf_lt_length_iff.mpr (hv_mem_u a₂ ha₂)
  have hB1 := List.idxOf_lt_length_iff.mpr (hv_mem_u b₁ hb₁)
  have hB2 := List.idxOf_lt_length_iff.mpr (hv_mem_u b₂ hb₂)
  have hcb_shift : ∀ {x y z : ℕ}, x < L → y < L → z < L →
      CyclicBetween ((s + x) % L) ((s + y) % L) ((s + z) % L) → CyclicBetween x y z := by
    intro x y z hx hy hz hcb
    have hsh : ∀ t < L, (s + t) % L = if s + t < L then s + t else s + t - L := fun t ht => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · calc (s + t) % L = ((s + t - L) + L) % L := by congr 1; omega
          _ = (s + t - L) % L := Nat.add_mod_right _ _
          _ = s + t - L := Nat.mod_eq_of_lt (by omega)
    rw [hsh x hx, hsh y hy, hsh z hz] at hcb
    unfold CyclicBetween at hcb ⊢
    split_ifs at hcb ⊢ <;> omega
  have hcb_rev : ∀ {x y z : ℕ}, x < L → y < L → z < L →
      CyclicBetween ((s + L - x) % L) ((s + L - y) % L) ((s + L - z) % L) → CyclicBetween y x z := by
    intro x y z hx hy hz hcb
    have hrv : ∀ t < L, (s + L - t) % L = if t ≤ s then s - t else s + L - t := fun t ht => by
      split_ifs with hle
      · calc (s + L - t) % L = ((s - t) + L) % L := by congr 1; omega
          _ = (s - t) % L := Nat.add_mod_right _ _
          _ = s - t := Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hrv x hx, hrv y hy, hrv z hz] at hcb
    unfold CyclicBetween at hcb ⊢
    split_ifs at hcb ⊢ <;> omega
  unfold Crosses at hcross ⊢
  rcases hdir with hf | hb
  · rw [hrel a₁ ha₁ hf, hrel a₂ ha₂ hf, hrel b₁ hb₁ hf, hrel b₂ hb₂ hf] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hcb_shift (by omega) (by omega) (by omega) h1, hcb_shift (by omega) (by omega) (by omega) h2⟩
    · exact Or.inr ⟨hcb_shift (by omega) (by omega) (by omega) h1, hcb_shift (by omega) (by omega) (by omega) h2⟩
  · rw [hrel_rev a₁ ha₁ hb, hrel_rev a₂ ha₂ hb, hrel_rev b₁ hb₁ hb, hrel_rev b₂ hb₂ hb] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨hcb_rev (by omega) (by omega) (by omega) h2, hcb_rev (by omega) (by omega) (by omega) h1⟩
    · exact Or.inl ⟨hcb_rev (by omega) (by omega) (by omega) h2, hcb_rev (by omega) (by omega) (by omega) h1⟩

/-- A walk in `H[S]` whose non-terminal vertices all avoid `T`. -/
private def WalkAvoidsTargetOnPrefix {H : Graph} {S : Set ℕ} (T : Set ℕ) :
    ∀ {u v : {w // w ∈ S}}, (H.adj.induce S).Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons _ rest => u.1 ∉ T ∧ WalkAvoidsTargetOnPrefix T rest

private lemma first_hit_in_set_aux {H : Graph} {S T : Set ℕ} {u v : {w // w ∈ S}}
    (hvT : v.1 ∈ T) (p : (H.adj.induce S).Walk u v) :
    ∃ (t : {w // w ∈ S}) (_htT : t.1 ∈ T) (q : (H.adj.induce S).Walk u t),
      WalkAvoidsTargetOnPrefix T q := by
  classical
  induction p with
  | @nil u => exact ⟨u, hvT, .nil, trivial⟩
  | @cons u v w huv rest ih =>
    by_cases huT : u.1 ∈ T
    · exact ⟨u, huT, .nil, trivial⟩
    · obtain ⟨t, htT, q, hq⟩ := ih hvT
      exact ⟨t, htT, .cons huv q, ⟨huT, hq⟩⟩

/-- Truncating any walk in `H[S]` ending in `T` at its first hit in `T`. -/
private lemma first_hit_in_set {H : Graph} {S T : Set ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hbT : b ∈ T)
    (p : (H.adj.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ (t : ℕ) (htS : t ∈ S) (_htT : t ∈ T) (q : (H.adj.induce S).Walk ⟨a, ha⟩ ⟨t, htS⟩),
      WalkAvoidsTargetOnPrefix T q := by
  obtain ⟨⟨t, htS⟩, htT, q, hq⟩ := first_hit_in_set_aux hbT p
  exact ⟨t, htS, htT, q, hq⟩

set_option maxHeartbeats 800000 in
/-- **Claim 9.D (Concentric perimeters separate `L` from the centre)** (Section 9):
given a `grid (hParam p) (hParam p)` minor model `M` in `G`, outer perimeter `L`, pocket component
`B` of `G - V(L)` containing the centre branch, an intermediate concentric perimeter `K` at depth
`r` (`1 ≤ r ≤ gridCenterRow p - 1`), and ANY valid sphere `NodeMap` `NM` realizing all adjacencies
of the pocket `P_pkt = residualGraph G (B ∪ L.verts.toFinset)` with a flag-cycle `C_K` tracing
`K.verts`, the outer perimeter `L` and the centre branch lie on **opposite sides** of `C_K` in `NM`. -/
theorem concentric_perimeters_separate {p : ℕ} {G : Graph} {M : MinorModel}
    (_hG : G.IsValid) (hM : M.IsModel (grid (hParam p) (hParam p)) G)
    (L : PhysicalPerimeter G (hParam p) 0 M)
    {B : Finset ℕ} (_hB_sub : B ⊆ Finset.range G.n)
    (hB_comp : IsComponentOff G B L.verts.toFinset)
    (hB_ctr : ∀ v ∈ M.branchSet (gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)), v ∈ B)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ gridCenterRow p - 1)
    (K : PhysicalPerimeter G (hParam p) r M)
    {NM : NodeMap} (hNM : NM.IsValid) (hχ : NM.eulerChar = 2)
    (hadj_NM : ∀ u v, (residualGraph G (B ∪ L.verts.toFinset)).adj.Adj u v →
      ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v)
    {C_K : List (Fin NM.F)} (hCK_cyc : NM.IsCycle C_K)
    (hCK_len : C_K.length = K.verts.length)
    (hCK_lab : ∀ i : Fin K.verts.length, NM.lab (C_K[i.1]'(by omega)) = some K.verts[i])
    {f_L f_ctr : Fin NM.F} {u_L u_ctr : ℕ}
    (hu_L : u_L ∈ L.verts) (hf_L : NM.lab f_L = some u_L)
    (hu_ctr : u_ctr ∈ M.branchSet (gridVertex (hParam p) (gridCenterRow p) (gridCenterRow p)))
    (hf_ctr : NM.lab f_ctr = some u_ctr) :
    ¬ NM.SameFaceSide C_K f_L f_ctr := by
  classical
  intro hSame
  let h := hParam p
  let c := gridCenterRow p
  let P_pkt := residualGraph G (B ∪ L.verts.toFinset)
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hr_bd : 2 * r + 3 ≤ h := by omega
  have hK_nd : K.verts.Nodup := K.verts_nodup hr_bd hM
  have hK_len8 : 8 ≤ K.verts.length := le_trans (ringLen_pos hr_bd) K.verts_len_ge
  have hL_nd : L.verts.Nodup := L.verts_nodup (by omega) hM
  have hL_len8 : 8 ≤ L.verts.length := le_trans (ringLen_pos (by omega)) L.verts_len_ge
  have hinner_B : ∀ row col, 1 ≤ row → row ≤ h - 2 → 1 ≤ col → col ≤ h - 2 →
      ∀ v ∈ M.branchSet (gridVertex h row col), v ∈ B :=
    fun _ _ h1 h2 h3 h4 => inner_subset_B_of_comp hM L hB_comp hB_ctr h1 h2 h3 h4
  have hL_sub_pkt : ∀ v ∈ L.verts, v ∈ B ∪ L.verts.toFinset := fun v hv =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hv)
  have hB_sub_pkt : ∀ v ∈ B, v ∈ B ∪ L.verts.toFinset := fun v hv => Finset.mem_union_left _ hv
  have hM_adj : ∀ {g₁ g₂ : ℕ}, (grid h h).adj.Adj g₁ g₂ →
      ∃ a ∈ M.branchSet g₁, ∃ b ∈ M.branchSet g₂, G.adj.Adj a b := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid h h _ (List.getElem_mem hk)
    change a ∈ M.branchSet ((grid h h).edges[k]'hk).1 at ha
    change b ∈ M.branchSet ((grid h h).edges[k]'hk).2 at hb
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      have hab : a ≠ b := fun hEq => Set.disjoint_left.mp (hM.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) ha (hEq ▸ hb)
      exact ⟨a, ha, b, hb, ⟨hab, G.edge ⟨M.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at ha; rw [h2] at hb
      have hba : b ≠ a := fun hEq => Set.disjoint_left.mp (hM.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hb (hEq ▸ ha)
      exact ⟨b, hb, a, ha, ⟨hba, G.edge ⟨M.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  have hdisj_br : ∀ {r1 c1 r2 c2 : ℕ}, r1 < h → c1 < h → r2 < h → c2 < h →
      (r1 ≠ r2 ∨ c1 ≠ c2) →
      Disjoint (M.branchSet (gridVertex h r1 c1)) (M.branchSet (gridVertex h r2 c2)) := by
    intro r1 c1 r2 c2 hr1' hc1' hr2' hc2' hne
    refine hM.2.2.2.2.1 _ (gridVertex_lt hr1' hc1') _ (gridVertex_lt hr2' hc2') fun hEq => ?_
    have := gridVertex_inj hc1' hc2' hEq
    rcases hne with h1 | h2 <;> omega
  have hmem_K_ring : ∀ {v : ℕ}, v ∈ K.verts →
      ∃ k : Fin (ringLen h r), v ∈ K.seg k ∧ v ∈ M.branchSet (ringVert h r k.1) := by
    intro v hv
    obtain ⟨k, hk⟩ := K.verts_mem_iff.mp hv
    exact ⟨k, hk, K.seg_in_branch k v hk⟩
  -- 1. Four midpoint segments of `K`: North `(r, c)`, East `(c, h - 1 - r)`, South `(h - 1 - r, c)`, West `(c, r)`.
  let d := c - r
  have hd_pos : 1 ≤ d := by omega
  have hs_eq : h - 1 - 2 * r = 2 * d := by omega
  have hrl_eq : ringLen h r = 8 * d := by unfold ringLen; omega
  let k_N : Fin (ringLen h r) := ⟨d, by omega⟩
  let k_E : Fin (ringLen h r) := ⟨3 * d, by omega⟩
  let k_S : Fin (ringLen h r) := ⟨5 * d, by omega⟩
  let k_W : Fin (ringLen h r) := ⟨7 * d, by omega⟩
  have hrc_N : ringVert h r k_N.1 = gridVertex h r c := by
    unfold ringVert ringCoord; simp only [k_N]
    split_ifs <;> (try omega)
    congr 1; omega
  have hrc_E : ringVert h r k_E.1 = gridVertex h c (h - 1 - r) := by
    unfold ringVert ringCoord; simp only [k_E]
    split_ifs <;> (try omega)
    congr 1 <;> omega
  have hrc_S : ringVert h r k_S.1 = gridVertex h (h - 1 - r) c := by
    unfold ringVert ringCoord; simp only [k_S]
    split_ifs <;> (try omega)
    congr 1 <;> omega
  have hrc_W : ringVert h r k_W.1 = gridVertex h c r := by
    unfold ringVert ringCoord; simp only [k_W]
    split_ifs <;> (try omega)
    congr 1; omega
  -- 2. Construct `InnerCore` = branches `(row, col)` with `r + 1 ≤ row, col ≤ h - 2 - r`.
  let I_in : Finset ℕ := ((Finset.Icc (r + 1) (h - 2 - r)).product (Finset.Icc (r + 1) (h - 2 - r))).image
    fun rc => gridVertex h rc.1 rc.2
  have hIin_mem : ∀ row col, r + 1 ≤ row → row ≤ h - 2 - r → r + 1 ≤ col → col ≤ h - 2 - r →
      gridVertex h row col ∈ I_in := fun row col h1 h2 h3 h4 =>
    Finset.mem_image.mpr ⟨(row, col), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩, rfl⟩
  have hIin_sub : ∀ g ∈ I_in, g < (grid h h).n := by
    intro g hg; obtain ⟨⟨r', c'⟩, hrc, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hr', hc'⟩ := Finset.mem_product.mp hrc
    exact gridVertex_lt (by have := (Finset.mem_Icc.mp hr').2; omega) (by have := (Finset.mem_Icc.mp hc').2; omega)
  have hIin_conn : (grid h h).IsConnectedSet (I_in : Set ℕ) := by
    have hcc : gridVertex h c c ∈ I_in := hIin_mem c c (by omega) (by omega) (by omega) (by omega)
    refine { nonempty := ⟨⟨_, hcc⟩⟩, preconnected := fun a b => ?_ }
    have hto : ∀ r' c' (h1 : r + 1 ≤ r') (h2 : r' ≤ h - 2 - r) (h3 : r + 1 ≤ c') (h4 : c' ≤ h - 2 - r),
        ((grid h h).adj.induce (I_in : Set ℕ)).Reachable
          ⟨gridVertex h r' c', hIin_mem r' c' h1 h2 h3 h4⟩
          ⟨gridVertex h (r + 1) (r + 1), hIin_mem (r + 1) (r + 1) le_rfl (by omega) le_rfl (by omega)⟩ := by
      intro r' c' h1 h2 h3 h4
      have hcol : ∀ t (ht : r + 1 + t ≤ c'),
          ((grid h h).adj.induce (I_in : Set ℕ)).Reachable
            ⟨gridVertex h r' (r + 1 + t), hIin_mem r' (r + 1 + t) h1 h2 (by omega) (by omega)⟩
            ⟨gridVertex h r' (r + 1), hIin_mem r' (r + 1) h1 h2 le_rfl (by omega)⟩ := by
        intro t; induction t with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ t ih =>
          intro ht
          have hstep : (grid h h).adj.Adj (gridVertex h r' (r + 1 + t)) (gridVertex h r' (r + 1 + (t + 1))) := by
            rw [show r + 1 + (t + 1) = (r + 1 + t) + 1 by omega]
            exact grid_adj_horiz (by omega) (by omega)
          have hadj : ((grid h h).adj.induce (I_in : Set ℕ)).Adj
              ⟨gridVertex h r' (r + 1 + (t + 1)), hIin_mem r' (r + 1 + (t + 1)) h1 h2 (by omega) (by omega)⟩
              ⟨gridVertex h r' (r + 1 + t), hIin_mem r' (r + 1 + t) h1 h2 (by omega) (by omega)⟩ := hstep.symm
          exact hadj.reachable.trans (ih (by omega))
      have hrow : ∀ t (ht : r + 1 + t ≤ r'),
          ((grid h h).adj.induce (I_in : Set ℕ)).Reachable
            ⟨gridVertex h (r + 1 + t) (r + 1), hIin_mem (r + 1 + t) (r + 1) (by omega) (by omega) le_rfl (by omega)⟩
            ⟨gridVertex h (r + 1) (r + 1), hIin_mem (r + 1) (r + 1) le_rfl (by omega) le_rfl (by omega)⟩ := by
        intro t; induction t with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ t ih =>
          intro ht
          have hstep : (grid h h).adj.Adj (gridVertex h (r + 1 + t) (r + 1)) (gridVertex h (r + 1 + (t + 1)) (r + 1)) := by
            rw [show r + 1 + (t + 1) = (r + 1 + t) + 1 by omega]
            exact grid_adj_vert (by omega) (by omega)
          have hadj : ((grid h h).adj.induce (I_in : Set ℕ)).Adj
              ⟨gridVertex h (r + 1 + (t + 1)) (r + 1), hIin_mem (r + 1 + (t + 1)) (r + 1) (by omega) (by omega) le_rfl (by omega)⟩
              ⟨gridVertex h (r + 1 + t) (r + 1), hIin_mem (r + 1 + t) (r + 1) (by omega) (by omega) le_rfl (by omega)⟩ := hstep.symm
          exact hadj.reachable.trans (ih (by omega))
      have h1' := hcol (c' - (r + 1)) (by omega)
      have h2' := hrow (r' - (r + 1)) (by omega)
      have hcEq : r + 1 + (c' - (r + 1)) = c' := by omega
      have hrEq : r + 1 + (r' - (r + 1)) = r' := by omega
      have h1'' : ((grid h h).adj.induce (I_in : Set ℕ)).Reachable
          ⟨gridVertex h r' c', hIin_mem r' c' h1 h2 h3 h4⟩
          ⟨gridVertex h r' (r + 1), hIin_mem r' (r + 1) h1 h2 le_rfl (by omega)⟩ := by simpa [hcEq] using h1'
      have h2'' : ((grid h h).adj.induce (I_in : Set ℕ)).Reachable
          ⟨gridVertex h r' (r + 1), hIin_mem r' (r + 1) h1 h2 le_rfl (by omega)⟩
          ⟨gridVertex h (r + 1) (r + 1), hIin_mem (r + 1) (r + 1) le_rfl (by omega) le_rfl (by omega)⟩ := by simpa [hrEq] using h2'
      exact h1''.trans h2''
    obtain ⟨⟨r1, c1⟩, hrc1, ha⟩ := Finset.mem_image.mp a.2
    obtain ⟨hr1', hc1'⟩ := Finset.mem_product.mp hrc1
    obtain ⟨r1a, r1b⟩ := Finset.mem_Icc.mp hr1'; obtain ⟨c1a, c1b⟩ := Finset.mem_Icc.mp hc1'
    obtain ⟨⟨r2, c2⟩, hrc2, hb⟩ := Finset.mem_image.mp b.2
    obtain ⟨hr2', hc2'⟩ := Finset.mem_product.mp hrc2
    obtain ⟨r2a, r2b⟩ := Finset.mem_Icc.mp hr2'; obtain ⟨c2a, c2b⟩ := Finset.mem_Icc.mp hc2'
    rw [show a = ⟨gridVertex h r1 c1, hIin_mem r1 c1 r1a r1b c1a c1b⟩ from Subtype.ext ha.symm,
        show b = ⟨gridVertex h r2 c2, hIin_mem r2 c2 r2a r2b c2a c2b⟩ from Subtype.ext hb.symm]
    exact (hto r1 c1 r1a r1b c1a c1b).trans (hto r2 c2 r2a r2b c2a c2b).symm
  let InnerCore : Set ℕ := {v | ∃ g ∈ I_in, v ∈ M.branchSet g}
  have hInnerCore_B : ∀ v ∈ InnerCore, v ∈ B := by
    rintro v ⟨g, hg, hv⟩
    obtain ⟨⟨r', c'⟩, hrc, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hr', hc'⟩ := Finset.mem_product.mp hrc
    exact hinner_B r' c' (by have := (Finset.mem_Icc.mp hr').1; omega)
      (by have := (Finset.mem_Icc.mp hr').2; omega)
      (by have := (Finset.mem_Icc.mp hc').1; omega)
      (by have := (Finset.mem_Icc.mp hc').2; omega) v hv
  have hInnerCore_notK : ∀ v ∈ InnerCore, v ∉ K.verts := by
    rintro v ⟨g, hg, hv⟩ hvK
    obtain ⟨⟨r', c'⟩, hrc, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hr', hc'⟩ := Finset.mem_product.mp hrc
    obtain ⟨k, _, hvk⟩ := hmem_K_ring hvK
    have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k.2
    have hne : gridVertex h r' c' ≠ ringVert h r k.1 := fun hEq => by
      have hc := gridVertex_inj (by have := (Finset.mem_Icc.mp hc').2; omega) (by omega) hEq
      have hr1' := (Finset.mem_Icc.mp hr').1; have hr2' := (Finset.mem_Icc.mp hr').2
      have hc1' := (Finset.mem_Icc.mp hc').1; have hc2' := (Finset.mem_Icc.mp hc').2
      rcases hgb.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (gridVertex_lt (by have := (Finset.mem_Icc.mp hr').2; omega)
      (by have := (Finset.mem_Icc.mp hc').2; omega)) _ (ringVert_lt hr_bd k.2) hne) hv hvk
  have hInnerCore_conn_P : P_pkt.IsConnectedSet InnerCore := by
    have hconnG := union_branches_connected hM hIin_sub hIin_conn
    refine { nonempty := hconnG.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨q⟩ := hconnG.preconnected a b
    let f : (G.adj.induce InnerCore) →g (P_pkt.adj.induce InnerCore) :=
      ⟨id, fun {u v} huv => residualGraph_adj_iff.mpr ⟨hB_sub_pkt u.1 (hInnerCore_B u.1 u.2),
        hB_sub_pkt v.1 (hInnerCore_B v.1 v.2), huv⟩⟩
    exact ⟨q.map f⟩
  have huctr_in_InnerCore : u_ctr ∈ InnerCore :=
    ⟨gridVertex h c c, hIin_mem c c (by omega) (by omega) (by omega) (by omega), hu_ctr⟩
  -- 3. East spoke from `InnerCore` to `K.seg k_E` inside `M.branchSet (c, h - 1 - r)`.
  have hadj_E_grid : (grid h h).adj.Adj (gridVertex h c (h - 2 - r)) (gridVertex h c (h - 2 - r + 1)) :=
    grid_adj_horiz (by omega) (by omega)
  obtain ⟨a_E, ha_E, b_E, hb_E, hab_E⟩ := hM_adj hadj_E_grid
  have ha_E_IC : a_E ∈ InnerCore :=
    ⟨gridVertex h c (h - 2 - r), hIin_mem c (h - 2 - r) (by omega) (by omega) (by omega) (by omega), ha_E⟩
  have hb_E' : b_E ∈ M.branchSet (gridVertex h c (h - 1 - r)) := by
    rwa [show h - 2 - r + 1 = h - 1 - r by omega] at hb_E
  obtain ⟨e0, he0_seg⟩ := List.exists_mem_of_ne_nil _ (K.seg_ne k_E)
  have he0_br : e0 ∈ M.branchSet (gridVertex h c (h - 1 - r)) := by
    rw [← hrc_E]; exact K.seg_in_branch k_E e0 he0_seg
  obtain ⟨p_E⟩ := (hM.2.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).preconnected ⟨b_E, hb_E'⟩ ⟨e0, he0_br⟩
  let fE : (G.adj.induce (M.branchSet (gridVertex h c (h - 1 - r)))) →g
      (P_pkt.adj.induce (M.branchSet (gridVertex h c (h - 1 - r)))) :=
    ⟨id, fun {u v} huv => residualGraph_adj_iff.mpr
      ⟨hB_sub_pkt u.1 (hinner_B c (h - 1 - r) (by omega) (by omega) (by omega) (by omega) u.1 u.2),
       hB_sub_pkt v.1 (hinner_B c (h - 1 - r) (by omega) (by omega) (by omega) (by omega) v.1 v.2), huv⟩⟩
  have hp_E_P : (P_pkt.adj.induce (M.branchSet (gridVertex h c (h - 1 - r)))).Walk ⟨b_E, hb_E'⟩ ⟨e0, he0_br⟩ :=
    p_E.map fE
  obtain ⟨v_E, hv_E_br, hv_E_seg, q_E, hq_E_av⟩ :=
    first_hit_in_set hb_E' he0_br (show e0 ∈ {x | x ∈ K.seg k_E} from he0_seg) hp_E_P
  -- 4. West spoke from `InnerCore` to `K.seg k_W` inside `M.branchSet (c, r)`.
  have hadj_W_grid : (grid h h).adj.Adj (gridVertex h c r) (gridVertex h c (r + 1)) :=
    grid_adj_horiz (by omega) (by omega)
  obtain ⟨b_W, hb_W, a_W, ha_W, hba_W⟩ := hM_adj hadj_W_grid
  have ha_W_IC : a_W ∈ InnerCore :=
    ⟨gridVertex h c (r + 1), hIin_mem c (r + 1) (by omega) (by omega) le_rfl (by omega), ha_W⟩
  obtain ⟨w0, hw0_seg⟩ := List.exists_mem_of_ne_nil _ (K.seg_ne k_W)
  have hw0_br : w0 ∈ M.branchSet (gridVertex h c r) := by rw [← hrc_W]; exact K.seg_in_branch k_W w0 hw0_seg
  obtain ⟨p_W⟩ := (hM.2.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).preconnected ⟨b_W, hb_W⟩ ⟨w0, hw0_br⟩
  let fW : (G.adj.induce (M.branchSet (gridVertex h c r))) →g (P_pkt.adj.induce (M.branchSet (gridVertex h c r))) :=
    ⟨id, fun {u v} huv => residualGraph_adj_iff.mpr
      ⟨hB_sub_pkt u.1 (hinner_B c r (by omega) (by omega) (by omega) (by omega) u.1 u.2),
       hB_sub_pkt v.1 (hinner_B c r (by omega) (by omega) (by omega) (by omega) v.1 v.2), huv⟩⟩
  have hp_W_P : (P_pkt.adj.induce (M.branchSet (gridVertex h c r))).Walk ⟨b_W, hb_W⟩ ⟨w0, hw0_br⟩ := p_W.map fW
  obtain ⟨v_W, hv_W_br, hv_W_seg, q_W, hq_W_av⟩ :=
    first_hit_in_set hb_W hw0_br (show w0 ∈ {x | x ∈ K.seg k_W} from hw0_seg) hp_W_P
  -- Note: `WalkAvoidsTargetOnPrefix {x | x ∈ K.seg k}` on a branch of `ringVert h r k` implies `WalkAvoidsTargetOnPrefix {x | x ∈ K.verts}`!
  have hseg_to_K : ∀ (k : Fin (ringLen h r)) {S : Set ℕ}
      (hS : S = M.branchSet (ringVert h r k.1)) {u v : {w // w ∈ S}} {q : (P_pkt.adj.induce S).Walk u v},
      WalkAvoidsTargetOnPrefix {x | x ∈ K.seg k} q → WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q := by
    intro k S hS u v q hq
    induction q with
    | nil => trivial
    | @cons x y z hxy rest ih =>
      refine ⟨fun hxK => hq.1 ?_, ih hq.2⟩
      obtain ⟨k', hk'seg, hk'br⟩ := hmem_K_ring hxK
      have hkeq : k' = k := by
        by_contra hne
        have hgn : ringVert h r k'.1 ≠ ringVert h r k.1 := fun hEq => hne (Fin.ext (ringVert_inj hr_bd k'.2 k.2 hEq))
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (ringVert_lt hr_bd k'.2) _ (ringVert_lt hr_bd k.2) hgn)
          hk'br (hS ▸ x.2)
      exact hkeq ▸ hk'seg
  have hq_E_avK : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q_E := hseg_to_K k_E (by rw [hrc_E]) hq_E_av
  have hq_W_avK : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q_W := hseg_to_K k_W (by rw [hrc_W]) hq_W_av
  -- 5. North spoke from `L.verts` to `K.seg k_N` along column `c` rows `0 .. r`.
  -- 5a. Edge `(b_N0, a_N0)` from `(0, c)` to `(1, c)`.
  have hadj_N0_grid : (grid h h).adj.Adj (gridVertex h 0 c) (gridVertex h (0 + 1) c) :=
    grid_adj_vert (by omega) (by omega)
  obtain ⟨b_N0, hb_N0, a_N0, ha_N0, hba_N0⟩ := hM_adj hadj_N0_grid
  have ha_N0_B : a_N0 ∈ B := hinner_B 1 c le_rfl (by omega) (by omega) (by omega) a_N0 ha_N0
  have hb_N0_pkt : b_N0 ∈ B ∪ L.verts.toFinset := by
    by_cases hLmem : b_N0 ∈ L.verts.toFinset
    · exact Finset.mem_union_right _ hLmem
    · exact Finset.mem_union_left _ (hB_comp.2.2 a_N0 ha_N0_B b_N0
        (hM.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) b_N0 hb_N0) hLmem hba_N0.symm)
  -- Walk in `G[branch(0, c)]` from `b_N0` to first hit `w_N ∈ L.verts`.
  have hk_L_N : c < ringLen h 0 := by unfold ringLen; omega
  have hrc_L_N : ringVert h 0 c = gridVertex h 0 c := by
    unfold ringVert ringCoord; simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
    split_ifs <;> (try omega); rfl
  obtain ⟨n0L, hn0L_seg⟩ := List.exists_mem_of_ne_nil _ (L.seg_ne ⟨c, hk_L_N⟩)
  have hn0L_br : n0L ∈ M.branchSet (gridVertex h 0 c) := by rw [← hrc_L_N]; exact L.seg_in_branch ⟨c, hk_L_N⟩ n0L hn0L_seg
  have hn0L_L : n0L ∈ L.verts := L.verts_mem_iff.mpr ⟨⟨c, hk_L_N⟩, hn0L_seg⟩
  obtain ⟨p_N0⟩ := (hM.2.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).preconnected ⟨b_N0, hb_N0⟩ ⟨n0L, hn0L_br⟩
  obtain ⟨w_N, hw_N_br, hw_N_L, q_N0G, hq_N0G_av⟩ :=
    first_hit_in_set hb_N0 hn0L_br (show n0L ∈ {x | x ∈ L.verts} from hn0L_L) p_N0
  -- Every vertex of `q_N0G` lies in `B ∪ L.verts.toFinset`, so `q_N0G` lifts to `P_pkt`!
  have hq_N0_pkt_aux : ∀ {S : Set ℕ} (hS_lt : ∀ x ∈ S, x < G.n) {u v : {x // x ∈ S}}
      (q : (G.adj.induce S).Walk u v), WalkAvoidsTargetOnPrefix {x | x ∈ L.verts} q →
      u.1 ∈ B ∪ L.verts.toFinset →
      (∀ z ∈ q.support, z.1 ∈ B ∪ L.verts.toFinset) ∧
      ∃ qP : (P_pkt.adj.induce S).Walk u v, qP.support = q.support := by
    intro S hS_lt u v q hq hu
    induction q with
    | nil => exact ⟨fun z hz => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu, .nil, rfl⟩
    | @cons u x y hux rest ih =>
      have hu_notL : u.1 ∉ L.verts := hq.1
      have huB : u.1 ∈ B := by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact h1
        · exact (hu_notL (List.mem_toFinset.mp h2)).elim
      have hx_pkt : x.1 ∈ B ∪ L.verts.toFinset := by
        by_cases hxL : x.1 ∈ L.verts.toFinset
        · exact Finset.mem_union_right _ hxL
        · exact Finset.mem_union_left _ (hB_comp.2.2 u.1 huB x.1 (hS_lt x.1 x.2) hxL hux)
      obtain ⟨hrest_sub, qP, hqP_supp⟩ := ih hq.2 hx_pkt
      have huxP : (P_pkt.adj.induce S).Adj u x := residualGraph_adj_iff.mpr ⟨hu, hx_pkt, hux⟩
      refine ⟨fun z hz => ?_, .cons huxP qP, by change u :: qP.support = u :: rest.support; rw [hqP_supp]⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact hrest_sub z hz'
  obtain ⟨hq_N0_sub, q_N0P, hq_N0P_supp⟩ := hq_N0_pkt_aux
    (fun x hx => hM.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) x hx) q_N0G hq_N0G_av hb_N0_pkt
  -- 5b. Walk inside `N_col := ⋃_{i=1}^{r} branch(i, c) ⊆ B` from `a_N0` to first hit `v_N ∈ K.seg k_N`.
  let I_N : Finset ℕ := (Finset.Icc 1 r).image fun i => gridVertex h i c
  have hIN_mem : ∀ i, 1 ≤ i → i ≤ r → gridVertex h i c ∈ I_N := fun i h1 h2 =>
    Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
  have hIN_sub : ∀ g ∈ I_N, g < (grid h h).n := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    exact gridVertex_lt (by have := (Finset.mem_Icc.mp hi).2; omega) (by omega)
  have hIN_conn : (grid h h).IsConnectedSet (I_N : Set ℕ) := by
    refine { nonempty := ⟨⟨_, hIN_mem 1 le_rfl hr1⟩⟩, preconnected := fun a b => ?_ }
    have hto1 : ∀ t (ht : 1 + t ≤ r),
        ((grid h h).adj.induce (I_N : Set ℕ)).Reachable
          ⟨gridVertex h (1 + t) c, hIN_mem (1 + t) (by omega) ht⟩
          ⟨gridVertex h 1 c, hIN_mem 1 le_rfl hr1⟩ := by
      intro t; induction t with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ t ih =>
        intro ht
        have hstep : (grid h h).adj.Adj (gridVertex h (1 + t) c) (gridVertex h (1 + (t + 1)) c) := by
          rw [show 1 + (t + 1) = (1 + t) + 1 by omega]
          exact grid_adj_vert (by omega) (by omega)
        have hadj : ((grid h h).adj.induce (I_N : Set ℕ)).Adj
            ⟨gridVertex h (1 + (t + 1)) c, hIN_mem (1 + (t + 1)) (by omega) ht⟩
            ⟨gridVertex h (1 + t) c, hIN_mem (1 + t) (by omega) (by omega)⟩ := hstep.symm
        exact hadj.reachable.trans (ih (by omega))
    obtain ⟨i1, hi1, ha⟩ := Finset.mem_image.mp a.2
    obtain ⟨i2, hi2, hb⟩ := Finset.mem_image.mp b.2
    rw [show a = ⟨gridVertex h i1 c, hIN_mem i1 (Finset.mem_Icc.mp hi1).1 (Finset.mem_Icc.mp hi1).2⟩ from Subtype.ext ha.symm,
        show b = ⟨gridVertex h i2 c, hIN_mem i2 (Finset.mem_Icc.mp hi2).1 (Finset.mem_Icc.mp hi2).2⟩ from Subtype.ext hb.symm]
    have h1 := hto1 (i1 - 1) (by have := (Finset.mem_Icc.mp hi1).2; omega)
    have h2 := hto1 (i2 - 1) (by have := (Finset.mem_Icc.mp hi2).2; omega)
    have he1 : 1 + (i1 - 1) = i1 := by have := (Finset.mem_Icc.mp hi1).1; omega
    have he2 : 1 + (i2 - 1) = i2 := by have := (Finset.mem_Icc.mp hi2).1; omega
    have h1' : ((grid h h).adj.induce (I_N : Set ℕ)).Reachable
        ⟨gridVertex h i1 c, hIN_mem i1 (Finset.mem_Icc.mp hi1).1 (Finset.mem_Icc.mp hi1).2⟩
        ⟨gridVertex h 1 c, hIN_mem 1 le_rfl hr1⟩ := by simpa [he1] using h1
    have h2' : ((grid h h).adj.induce (I_N : Set ℕ)).Reachable
        ⟨gridVertex h i2 c, hIN_mem i2 (Finset.mem_Icc.mp hi2).1 (Finset.mem_Icc.mp hi2).2⟩
        ⟨gridVertex h 1 c, hIN_mem 1 le_rfl hr1⟩ := by simpa [he2] using h2
    exact h1'.trans h2'.symm
  let N_col : Set ℕ := {v | ∃ g ∈ I_N, v ∈ M.branchSet g}
  have hNcol_B : ∀ v ∈ N_col, v ∈ B := by
    rintro v ⟨g, hg, hv⟩; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    exact hinner_B i c (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega) (by omega) (by omega) v hv
  have hNcol_conn_P : P_pkt.IsConnectedSet N_col := by
    have hconnG := union_branches_connected hM hIN_sub hIN_conn
    refine { nonempty := hconnG.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨q⟩ := hconnG.preconnected a b
    let f : (G.adj.induce N_col) →g (P_pkt.adj.induce N_col) :=
      ⟨id, fun {u v} huv => residualGraph_adj_iff.mpr ⟨hB_sub_pkt u.1 (hNcol_B u.1 u.2),
        hB_sub_pkt v.1 (hNcol_B v.1 v.2), huv⟩⟩
    exact ⟨q.map f⟩
  have ha_N0_Ncol : a_N0 ∈ N_col := ⟨gridVertex h 1 c, hIN_mem 1 le_rfl hr1, ha_N0⟩
  obtain ⟨n0K, hn0K_seg⟩ := List.exists_mem_of_ne_nil _ (K.seg_ne k_N)
  have hn0K_Ncol : n0K ∈ N_col := ⟨gridVertex h r c, hIN_mem r hr1 le_rfl, by rw [← hrc_N]; exact K.seg_in_branch k_N n0K hn0K_seg⟩
  obtain ⟨p_N1⟩ := hNcol_conn_P.preconnected ⟨a_N0, ha_N0_Ncol⟩ ⟨n0K, hn0K_Ncol⟩
  obtain ⟨v_N, hv_N_Ncol, hv_N_seg, q_N1, hq_N1_av⟩ :=
    first_hit_in_set ha_N0_Ncol hn0K_Ncol (show n0K ∈ {x | x ∈ K.seg k_N} from hn0K_seg) p_N1
  have hq_N1_avK : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q_N1 := by
    suffices ∀ {u v : {x // x ∈ N_col}} (q : (P_pkt.adj.induce N_col).Walk u v),
        WalkAvoidsTargetOnPrefix {x | x ∈ K.seg k_N} q → WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q from this q_N1 hq_N1_av
    intro u v q hq
    induction q with
    | nil => trivial
    | @cons x y z hxy rest ih =>
      refine ⟨fun hxK => hq.1 ?_, ih hq.2⟩
      obtain ⟨k', hk'seg, hk'br⟩ := hmem_K_ring hxK
      obtain ⟨g, hg, hgx⟩ := x.2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k'.2
      have hkeq : k' = k_N := by
        by_contra hne
        have hgn : ringVert h r k'.1 ≠ gridVertex h i c := fun hEq => by
          have hc := gridVertex_inj (by omega) (by omega) hEq
          have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
          have hri : (ringCoord h r k'.1).1 = r := by
            rcases hgb.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
          have hci : (ringCoord h r k'.1).2 = c := hc.2
          have hveq : ringVert h r k'.1 = ringVert h r k_N.1 := by
            rw [hrc_N]; unfold ringVert; rw [hri, hci]
          exact hne (Fin.ext (ringVert_inj hr_bd k'.2 k_N.2 hveq))
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (ringVert_lt hr_bd k'.2) _
          (gridVertex_lt (r := h) (c := h) (by have := (Finset.mem_Icc.mp hi).2; omega) (by omega)) hgn) hk'br hgx
      exact hkeq ▸ hk'seg
  -- 6. South spoke from `L.verts` to `K.seg k_S` along column `c` rows `h - 1 - r .. h - 1`.
  have hadj_S0_grid : (grid h h).adj.Adj (gridVertex h (h - 2) c) (gridVertex h (h - 2 + 1) c) :=
    grid_adj_vert (by omega) (by omega)
  obtain ⟨a_S0, ha_S0, b_S0, hb_S0, hab_S0⟩ := hM_adj hadj_S0_grid
  have hb_S0' : b_S0 ∈ M.branchSet (gridVertex h (h - 1) c) := by rwa [show h - 2 + 1 = h - 1 by omega] at hb_S0
  have ha_S0_B : a_S0 ∈ B := hinner_B (h - 2) c (by omega) le_rfl (by omega) (by omega) a_S0 ha_S0
  have hb_S0_pkt : b_S0 ∈ B ∪ L.verts.toFinset := by
    by_cases hLmem : b_S0 ∈ L.verts.toFinset
    · exact Finset.mem_union_right _ hLmem
    · exact Finset.mem_union_left _ (hB_comp.2.2 a_S0 ha_S0_B b_S0
        (hM.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) b_S0 hb_S0') hLmem hab_S0)
  have hk_L_S : 5 * c < ringLen h 0 := by unfold ringLen; omega
  have hrc_L_S : ringVert h 0 (5 * c) = gridVertex h (h - 1) c := by
    unfold ringVert ringCoord; simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
    split_ifs <;> (try omega)
    congr 1; omega
  obtain ⟨s0L, hs0L_seg⟩ := List.exists_mem_of_ne_nil _ (L.seg_ne ⟨5 * c, hk_L_S⟩)
  have hs0L_br : s0L ∈ M.branchSet (gridVertex h (h - 1) c) := by rw [← hrc_L_S]; exact L.seg_in_branch ⟨5 * c, hk_L_S⟩ s0L hs0L_seg
  have hs0L_L : s0L ∈ L.verts := L.verts_mem_iff.mpr ⟨⟨5 * c, hk_L_S⟩, hs0L_seg⟩
  obtain ⟨p_S0⟩ := (hM.2.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega))).preconnected ⟨b_S0, hb_S0'⟩ ⟨s0L, hs0L_br⟩
  obtain ⟨w_S, hw_S_br, hw_S_L, q_S0G, hq_S0G_av⟩ :=
    first_hit_in_set hb_S0' hs0L_br (show s0L ∈ {x | x ∈ L.verts} from hs0L_L) p_S0
  obtain ⟨hq_S0_sub, q_S0P, hq_S0P_supp⟩ := hq_N0_pkt_aux
    (fun x hx => hM.2.2.1 _ (gridVertex_lt (r := h) (c := h) (by omega) (by omega)) x hx) q_S0G hq_S0G_av hb_S0_pkt
  let I_S : Finset ℕ := (Finset.Icc (h - 1 - r) (h - 2)).image fun i => gridVertex h i c
  have hIS_mem : ∀ i, h - 1 - r ≤ i → i ≤ h - 2 → gridVertex h i c ∈ I_S := fun i h1 h2 =>
    Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
  have hIS_sub : ∀ g ∈ I_S, g < (grid h h).n := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    exact gridVertex_lt (by have := (Finset.mem_Icc.mp hi).2; omega) (by omega)
  have hIS_conn : (grid h h).IsConnectedSet (I_S : Set ℕ) := by
    refine { nonempty := ⟨⟨_, hIS_mem (h - 2) (by omega) le_rfl⟩⟩, preconnected := fun a b => ?_ }
    have hto : ∀ t (ht : h - 1 - r + t ≤ h - 2),
        ((grid h h).adj.induce (I_S : Set ℕ)).Reachable
          ⟨gridVertex h (h - 1 - r + t) c, hIS_mem (h - 1 - r + t) (by omega) ht⟩
          ⟨gridVertex h (h - 1 - r) c, hIS_mem (h - 1 - r) le_rfl (by omega)⟩ := by
      intro t; induction t with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ t ih =>
        intro ht
        have hstep : (grid h h).adj.Adj (gridVertex h (h - 1 - r + t) c) (gridVertex h (h - 1 - r + (t + 1)) c) := by
          rw [show h - 1 - r + (t + 1) = (h - 1 - r + t) + 1 by omega]
          exact grid_adj_vert (by omega) (by omega)
        have hadj : ((grid h h).adj.induce (I_S : Set ℕ)).Adj
            ⟨gridVertex h (h - 1 - r + (t + 1)) c, hIS_mem (h - 1 - r + (t + 1)) (by omega) ht⟩
            ⟨gridVertex h (h - 1 - r + t) c, hIS_mem (h - 1 - r + t) (by omega) (by omega)⟩ := hstep.symm
        exact hadj.reachable.trans (ih (by omega))
    obtain ⟨i1, hi1, ha⟩ := Finset.mem_image.mp a.2
    obtain ⟨i2, hi2, hb⟩ := Finset.mem_image.mp b.2
    rw [show a = ⟨gridVertex h i1 c, hIS_mem i1 (Finset.mem_Icc.mp hi1).1 (Finset.mem_Icc.mp hi1).2⟩ from Subtype.ext ha.symm,
        show b = ⟨gridVertex h i2 c, hIS_mem i2 (Finset.mem_Icc.mp hi2).1 (Finset.mem_Icc.mp hi2).2⟩ from Subtype.ext hb.symm]
    have h1 := hto (i1 - (h - 1 - r)) (by have := (Finset.mem_Icc.mp hi1).2; omega)
    have h2 := hto (i2 - (h - 1 - r)) (by have := (Finset.mem_Icc.mp hi2).2; omega)
    have he1 : h - 1 - r + (i1 - (h - 1 - r)) = i1 := by have := (Finset.mem_Icc.mp hi1).1; omega
    have he2 : h - 1 - r + (i2 - (h - 1 - r)) = i2 := by have := (Finset.mem_Icc.mp hi2).1; omega
    have h1' : ((grid h h).adj.induce (I_S : Set ℕ)).Reachable
        ⟨gridVertex h i1 c, hIS_mem i1 (Finset.mem_Icc.mp hi1).1 (Finset.mem_Icc.mp hi1).2⟩
        ⟨gridVertex h (h - 1 - r) c, hIS_mem (h - 1 - r) le_rfl (by omega)⟩ := by simpa [he1] using h1
    have h2' : ((grid h h).adj.induce (I_S : Set ℕ)).Reachable
        ⟨gridVertex h i2 c, hIS_mem i2 (Finset.mem_Icc.mp hi2).1 (Finset.mem_Icc.mp hi2).2⟩
        ⟨gridVertex h (h - 1 - r) c, hIS_mem (h - 1 - r) le_rfl (by omega)⟩ := by simpa [he2] using h2
    exact h1'.trans h2'.symm
  let S_col : Set ℕ := {v | ∃ g ∈ I_S, v ∈ M.branchSet g}
  have hScol_B : ∀ v ∈ S_col, v ∈ B := by
    rintro v ⟨g, hg, hv⟩; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    exact hinner_B i c (by have := (Finset.mem_Icc.mp hi).1; omega) (Finset.mem_Icc.mp hi).2 (by omega) (by omega) v hv
  have hScol_conn_P : P_pkt.IsConnectedSet S_col := by
    have hconnG := union_branches_connected hM hIS_sub hIS_conn
    refine { nonempty := hconnG.nonempty, preconnected := fun a b => ?_ }
    obtain ⟨q⟩ := hconnG.preconnected a b
    let f : (G.adj.induce S_col) →g (P_pkt.adj.induce S_col) :=
      ⟨id, fun {u v} huv => residualGraph_adj_iff.mpr ⟨hB_sub_pkt u.1 (hScol_B u.1 u.2),
        hB_sub_pkt v.1 (hScol_B v.1 v.2), huv⟩⟩
    exact ⟨q.map f⟩
  have ha_S0_Scol : a_S0 ∈ S_col := ⟨gridVertex h (h - 2) c, hIS_mem (h - 2) (by omega) le_rfl, ha_S0⟩
  obtain ⟨s0K, hs0K_seg⟩ := List.exists_mem_of_ne_nil _ (K.seg_ne k_S)
  have hs0K_Scol : s0K ∈ S_col := ⟨gridVertex h (h - 1 - r) c, hIS_mem (h - 1 - r) le_rfl (by omega),
    by rw [← hrc_S]; exact K.seg_in_branch k_S s0K hs0K_seg⟩
  obtain ⟨p_S1⟩ := hScol_conn_P.preconnected ⟨a_S0, ha_S0_Scol⟩ ⟨s0K, hs0K_Scol⟩
  obtain ⟨v_S, hv_S_Scol, hv_S_seg, q_S1, hq_S1_av⟩ :=
    first_hit_in_set ha_S0_Scol hs0K_Scol (show s0K ∈ {x | x ∈ K.seg k_S} from hs0K_seg) p_S1
  have hq_S1_avK : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q_S1 := by
    suffices ∀ {u v : {x // x ∈ S_col}} (q : (P_pkt.adj.induce S_col).Walk u v),
        WalkAvoidsTargetOnPrefix {x | x ∈ K.seg k_S} q → WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q from this q_S1 hq_S1_av
    intro u v q hq
    induction q with
    | nil => trivial
    | @cons x y z hxy rest ih =>
      refine ⟨fun hxK => hq.1 ?_, ih hq.2⟩
      obtain ⟨k', hk'seg, hk'br⟩ := hmem_K_ring hxK
      obtain ⟨g, hg, hgx⟩ := x.2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k'.2
      have hkeq : k' = k_S := by
        by_contra hne
        have hgn : ringVert h r k'.1 ≠ gridVertex h i c := fun hEq => by
          have hc := gridVertex_inj (by omega) (by omega) hEq
          have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
          have hri : (ringCoord h r k'.1).1 = h - 1 - r := by
            rcases hgb.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
          have hci : (ringCoord h r k'.1).2 = c := hc.2
          have hveq : ringVert h r k'.1 = ringVert h r k_S.1 := by
            rw [hrc_S]; unfold ringVert; rw [hri, hci]
          exact hne (Fin.ext (ringVert_inj hr_bd k'.2 k_S.2 hveq))
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (ringVert_lt hr_bd k'.2) _
          (gridVertex_lt (by have := (Finset.mem_Icc.mp hi).2; omega) (by omega)) hgn) hk'br hgx
      exact hkeq ▸ hk'seg
  -- 7. Define disjoint sets `U₁` (outer + N/S spokes) and `U₂` (inner + E/W spokes).
  let U₁ : Set ℕ :=
    {v | v ∈ L.verts} ∪ {v | ∃ z ∈ q_N0P.support, z.1 = v} ∪ {v | ∃ z ∈ q_N1.support, z.1 = v} ∪
    {v | ∃ z ∈ q_S0P.support, z.1 = v} ∪ {v | ∃ z ∈ q_S1.support, z.1 = v}
  let U₂ : Set ℕ :=
    InnerCore ∪ {v | ∃ z ∈ q_E.support, z.1 = v} ∪ {v | ∃ z ∈ q_W.support, z.1 = v}
  have hU₁_U₂_disj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    -- Every `v ∈ U₂` lies in a branch `(r2, c2)` with `r ≤ r2 ≤ h - 1 - r`, `r ≤ c2 ≤ h - 1 - r`,
    -- and if `r2 = r` or `r2 = h - 1 - r` then `v ∈ InnerCore` (impossible!). In fact `r + 1 ≤ r2 ≤ h - 2 - r` ALWAYS!
    have h2 : ∃ r2 c2, r + 1 ≤ r2 ∧ r2 ≤ h - 2 - r ∧ r ≤ c2 ∧ c2 ≤ h - 1 - r ∧ v ∈ M.branchSet (gridVertex h r2 c2) := by
      rcases hv2 with (⟨g, hg, hvg⟩ | ⟨z, _, rfl⟩) | ⟨z, _, rfl⟩
      · obtain ⟨⟨r2, c2⟩, hrc, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hr2', hc2'⟩ := Finset.mem_product.mp hrc
        exact ⟨r2, c2, (Finset.mem_Icc.mp hr2').1, (Finset.mem_Icc.mp hr2').2,
          by have := (Finset.mem_Icc.mp hc2').1; omega, by have := (Finset.mem_Icc.mp hc2').2; omega, hvg⟩
      · exact ⟨c, h - 1 - r, by omega, by omega, by omega, le_rfl, z.2⟩
      · exact ⟨c, r, by omega, by omega, le_rfl, by omega, z.2⟩
    obtain ⟨r2, c2, hr2a, hr2b, hc2a, hc2b, hv2_br⟩ := h2
    -- Every `v ∈ U₁` lies in a branch `(r1, c1)` with `r1 ≤ r` OR `r1 ≥ h - 1 - r` OR `c1 = 0` OR `c1 = h - 1`!
    have h1 : ∃ r1 c1, r1 < h ∧ c1 < h ∧ (r1 ≤ r ∨ h - 1 - r ≤ r1 ∨ c1 = 0 ∨ c1 = h - 1) ∧
        v ∈ M.branchSet (gridVertex h r1 c1) := by
      rcases hv1 with (((hvL | ⟨z, _, rfl⟩) | ⟨z, _, rfl⟩) | ⟨z, _, rfl⟩) | ⟨z, _, rfl⟩
      · obtain ⟨k, hk⟩ := L.verts_mem_iff.mp hvL
        have hgb := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
        refine ⟨(ringCoord h 0 k.1).1, (ringCoord h 0 k.1).2, by omega, by omega, ?_, L.seg_in_branch k v hk⟩
        rcases hgb.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
      · exact ⟨0, c, by omega, by omega, Or.inl (by omega), z.2⟩
      · obtain ⟨g, hg, hzg⟩ := z.2; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
        exact ⟨i, c, by have := (Finset.mem_Icc.mp hi).2; omega, by omega, Or.inl (Finset.mem_Icc.mp hi).2, hzg⟩
      · exact ⟨h - 1, c, by omega, by omega, Or.inr (Or.inl (by omega)), z.2⟩
      · obtain ⟨g, hg, hzg⟩ := z.2; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
        exact ⟨i, c, by have := (Finset.mem_Icc.mp hi).2; omega, by omega, Or.inr (Or.inl (Finset.mem_Icc.mp hi).1), hzg⟩
    obtain ⟨r1, c1, hr1', hc1', hdisj_rc, hv1_br⟩ := h1
    have hne : r1 ≠ r2 ∨ c1 ≠ c2 := by rcases hdisj_rc with h0 | h0 | h0 | h0 <;> omega
    exact Set.disjoint_left.mp (hdisj_br hr1' hc1' (by omega) (by omega) hne) hv1_br hv2_br
  -- 8. Peel `NM` to the `f_L`-side of `C_K`.
  have hNM_lab_sv : ∀ {a b : Fin NM.F}, NM.SameVertex a b → NM.lab a = NM.lab b := by
    intro a b hab
    have heqv := Map.sameVertex_iff_eqvGen.mp hab
    clear hab
    induction heqv with
    | rel x _ hr => rcases hr with rfl | rfl; exact (hNM.2.1 x).1.symm; exact (hNM.2.1 x).2.symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hmem_append : ∀ {V : Type} {G : SimpleGraph V} {a b c : V}
      (w1 : G.Walk a b) (w2 : G.Walk b c) {z : V},
      z ∈ (w1.append w2).support → z ∈ w1.support ∨ z ∈ w2.support := by
    intro V G a b c w1 w2 z hz
    induction w1 with
    | nil => exact Or.inr hz
    | cons _ rest ih =>
      rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl (by simp)
      · rcases ih w2 hz' with h1 | h2; exact Or.inl (by simp [h1]); exact Or.inr h2
  have honC_lab : ∀ z : Fin NM.F, NM.OnCycle C_K z → ∃ w ∈ K.verts, NM.lab z = some w := by
    intro z ⟨c_f, hc_f, hse⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_f
    have hiK : i < K.verts.length := by omega
    have hlab_i : NM.lab (C_K[i]'hi) = some K.verts[i] := hCK_lab ⟨i, hiK⟩
    have hnext_lt : (i + 1) % C_K.length < K.verts.length := by rw [← hCK_len]; exact Nat.mod_lt _ (by omega)
    have hlab_next : NM.lab (NM.t0 (C_K[i]'hi)) = some K.verts[(i + 1) % C_K.length] := by
      have hsv_c := hCK_cyc.2.2.2 ⟨i, hi⟩
      simp only [Fin.getElem_fin] at hsv_c
      rw [hNM_lab_sv hsv_c]
      exact hCK_lab ⟨(i + 1) % C_K.length, hnext_lt⟩
    rcases (NM.sameEdge_iff hNM.1).mp hse with rfl | rfl | rfl | rfl
    · exact ⟨K.verts[i], List.getElem_mem hiK, hlab_i⟩
    · exact ⟨K.verts[(i + 1) % C_K.length], List.getElem_mem hnext_lt, hlab_next⟩
    · exact ⟨K.verts[i], List.getElem_mem hiK, (hNM_lab_sv (NM.sameVertex_t2 _)).symm.trans hlab_i⟩
    · rw [hNM.1.t0_t2]
      exact ⟨K.verts[(i + 1) % C_K.length], List.getElem_mem hnext_lt,
        (hNM_lab_sv (NM.sameVertex_t2 _)).symm.trans hlab_next⟩
  have hsfs_sameV : ∀ {x y : Fin NM.F} {u : ℕ}, NM.lab x = some u → u ∉ K.verts →
      NM.SameVertex x y → NM.SameFaceSide C_K x y := by
    intro x y u hxu huK hxy
    have heqv := Map.sameVertex_iff_eqvGen.mp hxy
    have hlab_eq : ∀ z, NM.SameVertex x z → NM.lab z = some u := fun z hxz =>
      (hNM_lab_sv hxz).symm.trans hxu
    have hwalk : ∀ {a b : Fin NM.F}, Relation.EqvGen NM.vStep a b → NM.SameVertex x a →
        NM.SameFaceSide C_K a b := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm a b h ih => intro hxa; exact (ih (hxa.trans (Quot.eqvGen_sound h.symm))).symm
      | trans a b c h1 h2 ih1 ih2 =>
        intro hxa
        exact Relation.EqvGen.trans _ _ _ (ih1 hxa) (ih2 (hxa.trans (Quot.eqvGen_sound h1)))
      | rel a b hrel =>
        intro hxa
        rcases hrel with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => ?_⟩)
          obtain ⟨w, hwK, hlabw⟩ := honC_lab a hon
          have := (hlab_eq a hxa).symm.trans hlabw
          exact huK (Option.some.inj this ▸ hwK)
    exact hwalk heqv (NM.sameVertex_refl x)
  obtain ⟨NM', e, f_new, hNM', hχ', he_lab, he_t0, he_t2, he_sv, he_se, _,
    hflen, hfnew_onC, hfnew_distV, _, _⟩ :=
    NodeMap.peel_to_cycle_side hNM hχ hCK_cyc (by omega) f_L
  have hNM'_lab_sv : ∀ {a b : Fin NM'.F}, NM'.SameVertex a b → NM'.lab a = NM'.lab b := by
    intro a b hab
    have heqv := Map.sameVertex_iff_eqvGen.mp hab
    clear hab
    induction heqv with
    | rel x _ hr => rcases hr with rfl | rfl; exact (hNM'.2.1 x).1.symm; exact (hNM'.2.1 x).2.symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  -- Lifting any `P_pkt`-walk whose prefix avoids `K.verts` to a walk in `NM'.toMap.graph`!
  have hlift_edge : ∀ {u v : ℕ} {x : Fin NM.F}, NM.lab x = some u → (hxS : NM.SameFaceSide C_K f_L x) →
      u ∉ K.verts → P_pkt.adj.Adj u v →
      ∃ (y : Fin NM.F) (hyS : NM.SameFaceSide C_K f_L y), NM.lab y = some v ∧
        NM'.toMap.graph.Adj (Quot.mk NM'.vStep (e ⟨x, Or.inl hxS⟩))
          (Quot.mk NM'.vStep (e ⟨y, Or.inl hyS⟩)) := by
    intro u v x hxu hxS huK huv
    obtain ⟨z, hzu, hzt0v⟩ := hadj_NM u v huv
    have hxz : NM.SameVertex x z := hNM.2.2 x z u hxu hzu
    have hzS : NM.SameFaceSide C_K f_L z := Relation.EqvGen.trans _ _ _ hxS (hsfs_sameV hxu huK hxz)
    have hzt0S : NM.SameFaceSide C_K f_L (NM.t0 z) :=
      Relation.EqvGen.trans _ _ _ hzS (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
    refine ⟨NM.t0 z, hzt0S, hzt0v, ?_⟩
    have hsv_xz : Quot.mk NM'.vStep (e ⟨x, Or.inl hxS⟩) = Quot.mk NM'.vStep (e ⟨z, Or.inl hzS⟩) :=
      (he_sv ⟨x, Or.inl hxS⟩ ⟨z, Or.inl hzS⟩).mpr hxz
    rw [hsv_xz]
    have ht0_eq : NM'.t0 (e ⟨z, Or.inl hzS⟩) = e ⟨NM.t0 z, Or.inl hzt0S⟩ := by
      apply e.symm.injective; apply Subtype.ext; simpa using he_t0 ⟨z, Or.inl hzS⟩
    have hne : Quot.mk NM'.vStep (e ⟨z, Or.inl hzS⟩) ≠ Quot.mk NM'.vStep (e ⟨NM.t0 z, Or.inl hzt0S⟩) := by
      intro hEq
      have hsv : NM'.SameVertex (e ⟨z, Or.inl hzS⟩) (e ⟨NM.t0 z, Or.inl hzt0S⟩) := hEq
      have hlab1 : NM'.lab (e ⟨z, Or.inl hzS⟩) = some u := by rw [he_lab]; exact hzu
      have hlab2 : NM'.lab (e ⟨NM.t0 z, Or.inl hzt0S⟩) = some v := by rw [he_lab]; exact hzt0v
      have hle := (hNM'_lab_sv hsv).symm.trans hlab1
      exact huv.ne (Option.some.inj (hle.symm.trans hlab2))
    exact ⟨hne, e ⟨z, Or.inl hzS⟩, Or.inl ⟨rfl, congrArg (Quot.mk NM'.vStep) ht0_eq⟩⟩
  have hlift_walk : ∀ {S : Set ℕ} {a b : {w // w ∈ S}} (q : (P_pkt.adj.induce S).Walk a b),
      WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q →
      ∀ {x : Fin NM.F}, NM.lab x = some a.1 → (hxS : NM.SameFaceSide C_K f_L x) →
      ∃ (y : Fin NM.F) (hyS : NM.SameFaceSide C_K f_L y)
        (w : NM'.toMap.graph.Walk (Quot.mk NM'.vStep (e ⟨x, Or.inl hxS⟩)) (Quot.mk NM'.vStep (e ⟨y, Or.inl hyS⟩))),
        NM.lab y = some b.1 ∧ ∀ qv ∈ w.support, ∃ z ∈ q.support, qv ∈ NM'.labVert {z.1} := by
    intro S a b q hq
    induction q with
    | @nil a =>
      intro x hx hxS
      refine ⟨x, hxS, .nil, hx, fun qv hqv => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hqv
      refine ⟨a, by simp, ?_⟩
      rw [hqv]; exact ⟨e ⟨x, Or.inl hxS⟩, rfl, a.1, rfl, by rw [he_lab]; exact hx⟩
    | @cons u v w huv rest ih =>
      intro x hx hxS
      obtain ⟨y, hyS, hy, hadj'⟩ := hlift_edge hx hxS hq.1 huv
      obtain ⟨z_end, hzS, w_rest, hz_lab, hsupp⟩ := ih hq.2 hy hyS
      refine ⟨z_end, hzS, .cons hadj' w_rest, hz_lab, fun qv hqv => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hqv
      rcases hqv with rfl | hqv'
      · exact ⟨u, by simp, e ⟨x, Or.inl hxS⟩, rfl, u.1, rfl, by rw [he_lab]; exact hx⟩
      · obtain ⟨s, hs, hqv_s⟩ := hsupp qv hqv'
        exact ⟨s, by simp [hs], hqv_s⟩
  -- Helper: connect any two vertices in `NM'.labVert U` via a single basepoint vertex `base`.
  have hconn_via_base : ∀ {U : Set ℕ} (base : Quot NM'.vStep),
      (∀ qv ∈ NM'.labVert U, ∃ w : NM'.toMap.graph.Walk base qv, ∀ z ∈ w.support, z ∈ NM'.labVert U) →
      ∀ u ∈ NM'.labVert U, ∀ v ∈ NM'.labVert U,
        ∃ w : NM'.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ NM'.labVert U := by
    intro U base hto u hu v hv
    obtain ⟨w1, hw1⟩ := hto u hu
    obtain ⟨w2, hw2⟩ := hto v hv
    refine ⟨w1.reverse.append w2, fun z hz => ?_⟩
    rcases hmem_append w1.reverse w2 hz with h1 | h2
    · exact hw1 z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1)
    · exact hw2 z h2
  have hlabVert_mono : ∀ {A B : Set ℕ}, A ⊆ B → NM'.labVert A ⊆ NM'.labVert B :=
    fun hAB q ⟨z, hz, v, hvA, hlab⟩ => ⟨z, hz, v, hAB hvA, hlab⟩
  have hlabVert_eq_vert : ∀ {z1 z2 : Fin NM'.F} {u : ℕ}, NM'.lab z1 = some u → NM'.lab z2 = some u →
      Quot.mk NM'.vStep z1 = Quot.mk NM'.vStep z2 := fun h1 h2 => hNM'.2.2 _ _ _ h1 h2
  -- Show `K₁ := NM'.labVert U₁` is connected via `base₁ := Quot.mk NM'.vStep (e ⟨f_L, Or.inl (Relation.EqvGen.refl _)⟩)`.
  let K₁ : Set (Quot NM'.vStep) := NM'.labVert U₁
  let K₂ : Set (Quot NM'.vStep) := NM'.labVert U₂
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro q ⟨z1, hq1, v1, hv1, hlab1⟩ ⟨z2, hq2, v2, hv2, hlab2⟩
    have hsv : NM'.SameVertex z1 z2 := hq1.trans hq2.symm
    have hEq : v1 = v2 := Option.some.inj (hlab1.symm.trans ((hNM'_lab_sv hsv).trans hlab2))
    exact Set.disjoint_left.mp hU₁_U₂_disj hv1 (hEq ▸ hv2)
  -- Helper: `L.verts` is connected in `P_pkt` and avoids `K.verts`.
  have hL_notK : ∀ v ∈ L.verts, v ∉ K.verts := by
    intro v hvL hvK
    obtain ⟨k1, hk1⟩ := L.verts_mem_iff.mp hvL
    obtain ⟨k2, _, hk2⟩ := hmem_K_ring hvK
    have hgb1 := ringCoord_bounds (h := h) (r := 0) (by omega) k1.2
    have hgb2 := ringCoord_bounds (h := h) (r := r) hr_bd k2.2
    have hne : ringVert h 0 k1.1 ≠ ringVert h r k2.1 := fun hEq => by
      have hc := gridVertex_inj (by omega) (by omega) hEq
      rcases hgb1.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (ringVert_lt (by omega) k1.2) _ (ringVert_lt hr_bd k2.2) hne)
      (L.seg_in_branch k1 v hk1) hk2
  have hL_conn_P : ∀ {a b : ℕ} (ha : a ∈ L.verts) (hb : b ∈ L.verts),
      ∃ q : (P_pkt.adj.induce {x | x ∈ L.verts}).Walk ⟨a, ha⟩ ⟨b, hb⟩,
        WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q := by
    intro a b ha hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hstep : ∀ d (hd : d < L.verts.length),
        ∃ q : (P_pkt.adj.induce {x | x ∈ L.verts}).Walk ⟨L.verts[0]'(by omega), List.getElem_mem _⟩
          ⟨L.verts[d]'hd, List.getElem_mem hd⟩, True := by
      intro d; induction d with
      | zero => intro _; exact ⟨.nil, trivial⟩
      | succ d ih =>
        intro hd
        obtain ⟨q, _⟩ := ih (by omega)
        have hadjG := L.verts_cycle_adj (by omega) ⟨d, by omega⟩
        simp only [Nat.mod_eq_of_lt hd] at hadjG
        have hadjP : (P_pkt.adj.induce {x | x ∈ L.verts}).Adj ⟨L.verts[d]'(by omega), List.getElem_mem _⟩
            ⟨L.verts[d + 1]'hd, List.getElem_mem hd⟩ :=
          residualGraph_adj_iff.mpr ⟨hL_sub_pkt _ (List.getElem_mem _), hL_sub_pkt _ (List.getElem_mem hd), hadjG⟩
        exact ⟨q.concat hadjP, trivial⟩
    obtain ⟨qi, _⟩ := hstep i hi
    obtain ⟨qj, _⟩ := hstep j hj
    refine ⟨qi.reverse.append qj, ?_⟩
    suffices ∀ {u v : {x // x ∈ L.verts}} (q : (P_pkt.adj.induce {x | x ∈ L.verts}).Walk u v),
        WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q from this _
    intro u v q; induction q with
    | nil => trivial
    | @cons x y z _ rest ih => exact ⟨hL_notK x.1 x.2, ih⟩
  -- Helper: any walk `q : (P_pkt.adj.induce S).Walk a b` avoiding `K.verts` on prefix gives walks to EVERY `z ∈ q.support`!
  have hwalk_prefix_to : ∀ {S : Set ℕ} {a b : {x // x ∈ S}} (q : (P_pkt.adj.induce S).Walk a b),
      WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q →
      ∀ z ∈ q.support, ∃ q' : (P_pkt.adj.induce S).Walk a z,
        WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q' ∧ ∀ w ∈ q'.support, w ∈ q.support := by
    intro S a b q hq
    induction q with
    | nil =>
      intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
      exact ⟨.nil, trivial, fun _ hw => by simpa using hw⟩
    | @cons u v w huv rest ih =>
      intro z hz
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨.nil, trivial, fun _ hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; simp⟩
      · obtain ⟨q', hq', hsub⟩ := ih hq.2 z hz'
        exact ⟨.cons huv q', ⟨hq.1, hq'⟩, fun t ht => by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht ⊢
          rcases ht with rfl | ht'; exact Or.inl rfl; exact Or.inr (hsub t ht')⟩
  -- Prove `K₁` is connected in `NM'.toMap.graph` via `base₁`.
  let base₁ : Quot NM'.vStep := Quot.mk NM'.vStep (e ⟨f_L, Or.inl (Relation.EqvGen.refl _)⟩)
  have hK₁_conn : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : NM'.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₁ := by
    refine hconn_via_base base₁ ?_
    intro qv ⟨z_q, hzq, v, hvU1, hlab_q⟩
    have hL_reach : ∀ {wL : ℕ} (hwL : wL ∈ L.verts),
        ∃ (fw : Fin NM.F) (hfwS : NM.SameFaceSide C_K f_L fw)
          (w_to : NM'.toMap.graph.Walk base₁ (Quot.mk NM'.vStep (e ⟨fw, Or.inl hfwS⟩))),
          NM.lab fw = some wL ∧ ∀ z ∈ w_to.support, z ∈ K₁ := by
      intro wL hwL
      obtain ⟨qL, hqL⟩ := hL_conn_P hu_L hwL
      obtain ⟨fw, hfwS, w_to, hfw_lab, hsupp⟩ := hlift_walk qL hqL hf_L (Relation.EqvGen.refl _)
      refine ⟨fw, hfwS, w_to, hfw_lab, fun z hz => ?_⟩
      obtain ⟨s, _, hzs⟩ := hsupp z hz
      exact hlabVert_mono (fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (hx ▸ s.2))))) hzs
    have hqN0_avK : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q_N0P.reverse := by
      suffices ∀ {u v : {x // x ∈ M.branchSet (gridVertex h 0 c)}}
          (q : (P_pkt.adj.induce (M.branchSet (gridVertex h 0 c))).Walk u v),
          WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q from this q_N0P.reverse
      intro u v q; induction q with
      | nil => trivial
      | @cons x y _ _ rest ih =>
        refine ⟨fun hxK => ?_, ih⟩
        obtain ⟨k', _, hk'br⟩ := hmem_K_ring hxK
        have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k'.2
        have hne : gridVertex h 0 c ≠ ringVert h r k'.1 := fun hEq => by
          have := gridVertex_inj (by omega) (by omega) hEq; omega
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (ringVert_lt hr_bd k'.2) hne) x.2 hk'br
    have hqS0_avK : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q_S0P.reverse := by
      suffices ∀ {u v : {x // x ∈ M.branchSet (gridVertex h (h - 1) c)}}
          (q : (P_pkt.adj.induce (M.branchSet (gridVertex h (h - 1) c))).Walk u v),
          WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q from this q_S0P.reverse
      intro u v q; induction q with
      | nil => trivial
      | @cons x y _ _ rest ih =>
        refine ⟨fun hxK => ?_, ih⟩
        obtain ⟨k', _, hk'br⟩ := hmem_K_ring hxK
        have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k'.2
        have hne : gridVertex h (h - 1) c ≠ ringVert h r k'.1 := fun hEq => by
          have := gridVertex_inj (by omega) (by omega) hEq; omega
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (ringVert_lt hr_bd k'.2) hne) x.2 hk'br
    rcases hvU1 with (((hvL | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · obtain ⟨fw, hfwS, w_to, hfw_lab, hsupp⟩ := hL_reach hvL
      have hq_eq : Quot.mk NM'.vStep (e ⟨fw, Or.inl hfwS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfw_lab) hlab_q).trans hzq
      exact ⟨hq_eq ▸ w_to, fun s hs => hsupp s (by cases hq_eq; exact hs)⟩
    · obtain ⟨fw, hfwS, w1, hfw_lab, hs1⟩ := hL_reach hw_N_L
      have hz_rev : z ∈ q_N0P.reverse.support := by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      obtain ⟨q', hq', hsub'⟩ := hwalk_prefix_to q_N0P.reverse hqN0_avK z hz_rev
      obtain ⟨fz, hfzS, w2, hfz_lab, hs2⟩ := hlift_walk q' hq' hfw_lab hfwS
      have hq_eq : Quot.mk NM'.vStep (e ⟨fz, Or.inl hfzS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfz_lab) hlab_q).trans hzq
      refine ⟨hq_eq ▸ (w1.append w2), fun t ht => ?_⟩
      cases hq_eq
      rcases hmem_append w1 w2 ht with h1 | h2
      · exact hs1 t h1
      · obtain ⟨s, hs, hts⟩ := hs2 t h2
        have hs0 : s ∈ q_N0P.support := by have := hsub' s hs; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hlabVert_mono (fun x hx => Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs0, hx.symm⟩)))) hts
    · obtain ⟨fw, hfwS, w1, hfw_lab, hs1⟩ := hL_reach hw_N_L
      obtain ⟨fb, hfbS, w2, hfb_lab, hs2⟩ := hlift_walk q_N0P.reverse hqN0_avK hfw_lab hfwS
      have hb_notK : b_N0 ∉ K.verts := fun hK => by
        obtain ⟨k', _, hk'br⟩ := hmem_K_ring hK
        have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k'.2
        have hne : gridVertex h 0 c ≠ ringVert h r k'.1 := fun hEq => by have := gridVertex_inj (by omega) (by omega) hEq; omega
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (ringVert_lt hr_bd k'.2) hne) hb_N0 hk'br
      have hbaP : P_pkt.adj.Adj b_N0 a_N0 := residualGraph_adj_iff.mpr ⟨hb_N0_pkt, hB_sub_pkt a_N0 ha_N0_B, hba_N0⟩
      obtain ⟨fa, hfaS, hfa_lab, hadj_ba⟩ := hlift_edge hfb_lab hfbS hb_notK hbaP
      obtain ⟨q', hq', hsub'⟩ := hwalk_prefix_to q_N1 hq_N1_avK z hz
      obtain ⟨fz, hfzS, w3, hfz_lab, hs3⟩ := hlift_walk q' hq' hfa_lab hfaS
      have hq_eq : Quot.mk NM'.vStep (e ⟨fz, Or.inl hfzS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfz_lab) hlab_q).trans hzq
      refine ⟨hq_eq ▸ ((w1.append w2).append (.cons hadj_ba w3)), fun t ht => ?_⟩
      cases hq_eq
      rcases hmem_append (w1.append w2) (.cons hadj_ba w3) ht with h12 | h3
      · rcases hmem_append w1 w2 h12 with h1 | h2
        · exact hs1 t h1
        · obtain ⟨s, hs, hts⟩ := hs2 t h2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hs
          exact hlabVert_mono (fun x hx => Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, hx.symm⟩)))) hts
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h3
        rcases h3 with rfl | h3'
        · exact ⟨e ⟨fb, Or.inl hfbS⟩, rfl, b_N0,
            Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨b_N0, hb_N0⟩, SimpleGraph.Walk.start_mem_support q_N0P, rfl⟩))),
            by rw [he_lab]; exact hfb_lab⟩
        · obtain ⟨s, hs, hts⟩ := hs3 t h3'
          exact hlabVert_mono (fun x hx => Or.inl (Or.inl (Or.inr ⟨s, hsub' s hs, hx.symm⟩))) hts
    · obtain ⟨fw, hfwS, w1, hfw_lab, hs1⟩ := hL_reach hw_S_L
      have hz_rev : z ∈ q_S0P.reverse.support := by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      obtain ⟨q', hq', hsub'⟩ := hwalk_prefix_to q_S0P.reverse hqS0_avK z hz_rev
      obtain ⟨fz, hfzS, w2, hfz_lab, hs2⟩ := hlift_walk q' hq' hfw_lab hfwS
      have hq_eq : Quot.mk NM'.vStep (e ⟨fz, Or.inl hfzS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfz_lab) hlab_q).trans hzq
      refine ⟨hq_eq ▸ (w1.append w2), fun t ht => ?_⟩
      cases hq_eq
      rcases hmem_append w1 w2 ht with h1 | h2
      · exact hs1 t h1
      · obtain ⟨s, hs, hts⟩ := hs2 t h2
        have hs0 : s ∈ q_S0P.support := by have := hsub' s hs; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact hlabVert_mono (fun x hx => Or.inl (Or.inr ⟨s, hs0, hx.symm⟩)) hts
    · obtain ⟨fw, hfwS, w1, hfw_lab, hs1⟩ := hL_reach hw_S_L
      obtain ⟨fb, hfbS, w2, hfb_lab, hs2⟩ := hlift_walk q_S0P.reverse hqS0_avK hfw_lab hfwS
      have hb_notK : b_S0 ∉ K.verts := fun hK => by
        obtain ⟨k', _, hk'br⟩ := hmem_K_ring hK
        have hgb := ringCoord_bounds (h := h) (r := r) hr_bd k'.2
        have hne : gridVertex h (h - 1) c ≠ ringVert h r k'.1 := fun hEq => by have := gridVertex_inj (by omega) (by omega) hEq; omega
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (ringVert_lt hr_bd k'.2) hne) hb_S0' hk'br
      have hbaP : P_pkt.adj.Adj b_S0 a_S0 := residualGraph_adj_iff.mpr ⟨hb_S0_pkt, hB_sub_pkt a_S0 ha_S0_B, hab_S0.symm⟩
      obtain ⟨fa, hfaS, hfa_lab, hadj_ba⟩ := hlift_edge hfb_lab hfbS hb_notK hbaP
      obtain ⟨q', hq', hsub'⟩ := hwalk_prefix_to q_S1 hq_S1_avK z hz
      obtain ⟨fz, hfzS, w3, hfz_lab, hs3⟩ := hlift_walk q' hq' hfa_lab hfaS
      have hq_eq : Quot.mk NM'.vStep (e ⟨fz, Or.inl hfzS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfz_lab) hlab_q).trans hzq
      refine ⟨hq_eq ▸ ((w1.append w2).append (.cons hadj_ba w3)), fun t ht => ?_⟩
      cases hq_eq
      rcases hmem_append (w1.append w2) (.cons hadj_ba w3) ht with h12 | h3
      · rcases hmem_append w1 w2 h12 with h1 | h2
        · exact hs1 t h1
        · obtain ⟨s, hs, hts⟩ := hs2 t h2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hs
          exact hlabVert_mono (fun x hx => Or.inl (Or.inr ⟨s, hs, hx.symm⟩)) hts
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h3
        rcases h3 with rfl | h3'
        · exact ⟨e ⟨fb, Or.inl hfbS⟩, rfl, b_S0,
            Or.inl (Or.inr ⟨⟨b_S0, hb_S0'⟩, SimpleGraph.Walk.start_mem_support q_S0P, rfl⟩),
            by rw [he_lab]; exact hfb_lab⟩
        · obtain ⟨s, hs, hts⟩ := hs3 t h3'
          exact hlabVert_mono (fun x hx => Or.inr ⟨s, hsub' s hs, hx.symm⟩) hts
  -- Prove `K₂` is connected in `NM'.toMap.graph` via `base₂ := Quot.mk NM'.vStep (e ⟨f_ctr, Or.inl hSame⟩)`.
  let base₂ : Quot NM'.vStep := Quot.mk NM'.vStep (e ⟨f_ctr, Or.inl hSame⟩)
  have hK₂_conn : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : NM'.toMap.graph.Walk u v, ∀ z ∈ w.support, z ∈ K₂ := by
    refine hconn_via_base base₂ ?_
    intro qv ⟨z_q, hzq, v, hvU2, hlab_q⟩
    have hIC_reach : ∀ {u_ic : ℕ} (hu_ic : u_ic ∈ InnerCore),
        ∃ (fu : Fin NM.F) (hfuS : NM.SameFaceSide C_K f_L fu)
          (w_to : NM'.toMap.graph.Walk base₂ (Quot.mk NM'.vStep (e ⟨fu, Or.inl hfuS⟩))),
          NM.lab fu = some u_ic ∧ ∀ z ∈ w_to.support, z ∈ K₂ := by
      intro u_ic hu_ic
      obtain ⟨qIC⟩ := hInnerCore_conn_P.preconnected ⟨u_ctr, huctr_in_InnerCore⟩ ⟨u_ic, hu_ic⟩
      have hqIC_av : WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} qIC := by
        suffices ∀ {a b : {x // x ∈ InnerCore}} (q : (P_pkt.adj.induce InnerCore).Walk a b),
            WalkAvoidsTargetOnPrefix {x | x ∈ K.verts} q from this qIC
        intro a b q; induction q with
        | nil => trivial
        | @cons x y _ _ rest ih => exact ⟨hInnerCore_notK x.1 x.2, ih⟩
      obtain ⟨fu, hfuS, w_to, hfu_lab, hsupp⟩ := hlift_walk qIC hqIC_av hf_ctr hSame
      refine ⟨fu, hfuS, w_to, hfu_lab, fun z hz => ?_⟩
      obtain ⟨s, _, hzs⟩ := hsupp z hz
      exact hlabVert_mono (fun x hx => Or.inl (Or.inl (hx ▸ s.2))) hzs
    rcases hvU2 with (hvIC | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · obtain ⟨fu, hfuS, w_to, hfu_lab, hsupp⟩ := hIC_reach hvIC
      have hq_eq : Quot.mk NM'.vStep (e ⟨fu, Or.inl hfuS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfu_lab) hlab_q).trans hzq
      exact ⟨hq_eq ▸ w_to, fun s hs => hsupp s (by cases hq_eq; exact hs)⟩
    · obtain ⟨fa, hfaS, w1, hfa_lab, hs1⟩ := hIC_reach ha_E_IC
      have habP : P_pkt.adj.Adj a_E b_E := residualGraph_adj_iff.mpr
        ⟨hB_sub_pkt a_E (hInnerCore_B a_E ha_E_IC),
         hB_sub_pkt b_E (hinner_B c (h - 1 - r) (by omega) (by omega) (by omega) (by omega) b_E hb_E'), hab_E⟩
      obtain ⟨fb, hfbS, hfb_lab, hadj_ab⟩ := hlift_edge hfa_lab hfaS (hInnerCore_notK a_E ha_E_IC) habP
      obtain ⟨q', hq', hsub'⟩ := hwalk_prefix_to q_E hq_E_avK z hz
      obtain ⟨fz, hfzS, w2, hfz_lab, hs2⟩ := hlift_walk q' hq' hfb_lab hfbS
      have hq_eq : Quot.mk NM'.vStep (e ⟨fz, Or.inl hfzS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfz_lab) hlab_q).trans hzq
      refine ⟨hq_eq ▸ (w1.append (.cons hadj_ab w2)), fun t ht => ?_⟩
      cases hq_eq
      rcases hmem_append w1 (.cons hadj_ab w2) ht with h1 | h2
      · exact hs1 t h1
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
        rcases h2 with rfl | h2'
        · exact ⟨e ⟨fa, Or.inl hfaS⟩, rfl, a_E, Or.inl (Or.inl ha_E_IC), by rw [he_lab]; exact hfa_lab⟩
        · obtain ⟨s, hs, hts⟩ := hs2 t h2'
          exact hlabVert_mono (fun x hx => Or.inl (Or.inr ⟨s, hsub' s hs, hx.symm⟩)) hts
    · obtain ⟨fa, hfaS, w1, hfa_lab, hs1⟩ := hIC_reach ha_W_IC
      have habP : P_pkt.adj.Adj a_W b_W := residualGraph_adj_iff.mpr
        ⟨hB_sub_pkt a_W (hInnerCore_B a_W ha_W_IC),
         hB_sub_pkt b_W (hinner_B c r (by omega) (by omega) (by omega) (by omega) b_W hb_W), hba_W.symm⟩
      obtain ⟨fb, hfbS, hfb_lab, hadj_ab⟩ := hlift_edge hfa_lab hfaS (hInnerCore_notK a_W ha_W_IC) habP
      obtain ⟨q', hq', hsub'⟩ := hwalk_prefix_to q_W hq_W_avK z hz
      obtain ⟨fz, hfzS, w2, hfz_lab, hs2⟩ := hlift_walk q' hq' hfb_lab hfbS
      have hq_eq : Quot.mk NM'.vStep (e ⟨fz, Or.inl hfzS⟩) = qv :=
        (hlabVert_eq_vert (by rw [he_lab]; exact hfz_lab) hlab_q).trans hzq
      refine ⟨hq_eq ▸ (w1.append (.cons hadj_ab w2)), fun t ht => ?_⟩
      cases hq_eq
      rcases hmem_append w1 (.cons hadj_ab w2) ht with h1 | h2
      · exact hs1 t h1
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
        rcases h2 with rfl | h2'
        · exact ⟨e ⟨fa, Or.inl hfaS⟩, rfl, a_W, Or.inl (Or.inl ha_W_IC), by rw [he_lab]; exact hfa_lab⟩
        · obtain ⟨s, hs, hts⟩ := hs2 t h2'
          exact hlabVert_mono (fun x hx => Or.inr ⟨s, hsub' s hs, hx.symm⟩) hts
  -- 9. Read the boundary list `ω` around `f_new` and contradict `NodeMap.no_alternating_contacts_crosses`!
  let ω : List ℕ := List.ofFn fun k : Fin K.verts.length => (NM'.lab (NM'.faceStep^[k.1] f_new)).getD 0
  have hω_len : ω.length = K.verts.length := List.length_ofFn
  have hω_lab : ∀ k : Fin K.verts.length, NM'.lab (NM'.faceStep^[k.1] f_new) = some (ω[k.1]'(by omega)) ∧
      ω[k.1]'(by omega) ∈ K.verts := by
    intro k
    have hon := hfnew_onC ⟨k.1, by omega⟩
    obtain ⟨w, hwK, hlabw⟩ := honC_lab _ hon
    have hlab' : NM'.lab (NM'.faceStep^[k.1] f_new) = some w := by
      have := he_lab (e.symm (NM'.faceStep^[k.1] f_new))
      simpa using this.trans hlabw
    have hget : ω[k.1]'(by omega) = w := by simp [ω, hlab']
    exact ⟨hget ▸ hlab', hget ▸ hwK⟩
  have hω_nd : ω.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    have hi := (hω_lab ⟨i.1, by omega⟩).1
    have hj := (hω_lab ⟨j.1, by omega⟩).1
    have hEq' : NM'.lab (NM'.faceStep^[i.1] f_new) = NM'.lab (NM'.faceStep^[j.1] f_new) := by
      rw [hi, hj]; congr 1
    have hsv := hNM'.2.2 _ _ _ hi (hEq'.symm.trans hi)
    by_contra hne
    let i' : Fin C_K.length := ⟨i.1, by omega⟩
    let j' : Fin C_K.length := ⟨j.1, by omega⟩
    have hne_fin : i' ≠ j' := fun h => hne (Fin.ext (congrArg (Fin.val : Fin C_K.length → ℕ) h))
    exact hfnew_distV i' j' hne_fin hsv
  have hω_mem : ∀ x ∈ ω, x ∈ K.verts := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hω_lab ⟨k, by omega⟩).2
  have hω_step : ∀ i : Fin ω.length,
      let a := K.verts.idxOf ω[i]
      let b := K.verts.idxOf (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)))
      b = (a + 1) % K.verts.length ∨ a = (b + 1) % K.verts.length := by
    intro i
    let zi := NM'.faceStep^[i.1] f_new
    let znext := NM'.faceStep^[(i.1 + 1) % ω.length] f_new
    have hstep_eq : NM'.faceStep zi = znext := by
      dsimp only [zi, znext]
      by_cases hlt : i.1 + 1 < ω.length
      · rw [Nat.mod_eq_of_lt hlt]; exact (Function.iterate_succ_apply' NM'.faceStep i.1 f_new).symm
      · have hEq : i.1 + 1 = ω.length := by omega
        have hEq_fl : i.1.succ = NM'.faceLength f_new := by omega
        rw [hEq, Nat.mod_self]
        change NM'.faceStep (NM'.faceStep^[i.1] f_new) = f_new
        rw [← Function.iterate_succ_apply' NM'.faceStep i.1 f_new, hEq_fl]
        exact NM'.toMap.faceStep_iterate_faceLength f_new
    have hlab_zi : NM'.lab zi = some ω[i] := (hω_lab ⟨i.1, by omega⟩).1
    have hlab_t0zi : NM'.lab (NM'.t0 zi) = some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      have hsv : NM'.SameVertex (NM'.t0 zi) znext := by
        rw [← hstep_eq]; exact NM'.sameVertex_t1 (NM'.t0 zi)
      exact (hNM'_lab_sv hsv).trans (hω_lab ⟨(i.1 + 1) % ω.length, by have := Nat.mod_lt (i.1 + 1) (Fin.pos i); omega⟩).1
    -- `w := (e.symm zi).1` is on `C_K`, so `NM.lab w` and `NM.lab (NM.t0 w)` are consecutive on `K.verts`.
    let w := (e.symm zi).1
    have hlab_w : NM.lab w = some ω[i] := by
      have h1 : NM'.lab zi = NM.lab w := by simpa [w] using he_lab (e.symm zi)
      exact h1.symm.trans hlab_zi
    have hlab_t0w : NM.lab (NM.t0 w) = some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      have ht0_e : NM.t0 w = (e.symm (NM'.t0 zi)).1 := by simpa [w] using (he_t0 (e.symm zi)).symm
      rw [ht0_e]
      have h1 : NM'.lab (NM'.t0 zi) = NM.lab (e.symm (NM'.t0 zi)).1 := by simpa using he_lab (e.symm (NM'.t0 zi))
      exact h1.symm.trans hlab_t0zi
    obtain ⟨c_f, hc_f, hse⟩ := hfnew_onC ⟨i.1, by omega⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_f
    have hjK : j < K.verts.length := by omega
    have hjn : (j + 1) % K.verts.length < K.verts.length := Nat.mod_lt _ (by omega)
    have hlj : NM.lab (C_K[j]'hj) = some K.verts[j] := hCK_lab ⟨j, hjK⟩
    have hljn : NM.lab (NM.t0 (C_K[j]'hj)) = some K.verts[(j + 1) % K.verts.length] := by
      have hsv_c := hCK_cyc.2.2.2 ⟨j, hj⟩
      simp only [Fin.getElem_fin] at hsv_c
      rw [hNM_lab_sv hsv_c]
      simp only [hCK_len]
      exact hCK_lab ⟨(j + 1) % K.verts.length, hjn⟩
    have hidx_j : K.verts.idxOf K.verts[j] = j := List.Nodup.idxOf_getElem hK_nd j hjK
    have hidx_jn : K.verts.idxOf K.verts[(j + 1) % K.verts.length] = (j + 1) % K.verts.length :=
      List.Nodup.idxOf_getElem hK_nd _ hjn
    rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
    · have hEq' : w = C_K[j]'hj := hEq
      have h1 : NM.lab w = some K.verts[j] := hEq' ▸ hlj
      have h2 : NM.lab (NM.t0 w) = some K.verts[(j + 1) % K.verts.length] := hEq' ▸ hljn
      have ha : ω[i] = K.verts[j] := Option.some.inj (hlab_w.symm.trans h1)
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = K.verts[(j + 1) % K.verts.length] :=
        Option.some.inj (hlab_t0w.symm.trans h2)
      left; rw [ha, hb, hidx_j, hidx_jn]
    · have hEq' : w = NM.t0 (C_K[j]'hj) := hEq
      have h1 : NM.lab w = some K.verts[(j + 1) % K.verts.length] := hEq' ▸ hljn
      have h2 : NM.lab (NM.t0 w) = some K.verts[j] := by rw [hEq', hNM.1.t0_t0]; exact hlj
      have ha : ω[i] = K.verts[(j + 1) % K.verts.length] := Option.some.inj (hlab_w.symm.trans h1)
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = K.verts[j] :=
        Option.some.inj (hlab_t0w.symm.trans h2)
      right; rw [ha, hb, hidx_j, hidx_jn]
    · have hEq' : w = NM.t2 (C_K[j]'hj) := hEq
      have h1 : NM.lab w = some K.verts[j] := by
        rw [hEq']; exact (hNM_lab_sv (NM.sameVertex_t2 _)).symm.trans hlj
      have h2 : NM.lab (NM.t0 w) = some K.verts[(j + 1) % K.verts.length] := by
        rw [hEq', hNM.1.t0_t2]; exact (hNM_lab_sv (NM.sameVertex_t2 _)).symm.trans hljn
      have ha : ω[i] = K.verts[j] := Option.some.inj (hlab_w.symm.trans h1)
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = K.verts[(j + 1) % K.verts.length] :=
        Option.some.inj (hlab_t0w.symm.trans h2)
      left; rw [ha, hb, hidx_j, hidx_jn]
    · have hEq' : w = NM.t0 (NM.t2 (C_K[j]'hj)) := hEq
      have h1 : NM.lab w = some K.verts[(j + 1) % K.verts.length] := by
        rw [hEq', hNM.1.t0_t2]; exact (hNM_lab_sv (NM.sameVertex_t2 _)).symm.trans hljn
      have h2 : NM.lab (NM.t0 w) = some K.verts[j] := by
        rw [hEq', hNM.1.t0_t0]; exact (hNM_lab_sv (NM.sameVertex_t2 _)).symm.trans hlj
      have ha : ω[i] = K.verts[(j + 1) % K.verts.length] := Option.some.inj (hlab_w.symm.trans h1)
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = K.verts[j] :=
        Option.some.inj (hlab_t0w.symm.trans h2)
      right; rw [ha, hb, hidx_j, hidx_jn]
  have hv_N_K : v_N ∈ K.verts := K.verts_mem_iff.mpr ⟨k_N, hv_N_seg⟩
  have hv_E_K : v_E ∈ K.verts := K.verts_mem_iff.mpr ⟨k_E, hv_E_seg⟩
  have hv_S_K : v_S ∈ K.verts := K.verts_mem_iff.mpr ⟨k_S, hv_S_seg⟩
  have hv_W_K : v_W ∈ K.verts := K.verts_mem_iff.mpr ⟨k_W, hv_W_seg⟩
  have hcross_K : Crosses K.verts v_N v_S v_E v_W :=
    K.crosses_of_four_segs hr_bd hM (show k_N.1 < k_E.1 by dsimp [k_N, k_E]; omega)
      (show k_E.1 < k_S.1 by dsimp [k_E, k_S]; omega) (show k_S.1 < k_W.1 by dsimp [k_S, k_W]; omega)
      hv_N_seg hv_E_seg hv_S_seg hv_W_seg
  have hcross_ω : Crosses ω v_N v_S v_E v_W :=
    crosses_of_cycle_reindexing (by omega) hω_len hω_nd hK_nd hω_mem hω_step hv_N_K hv_S_K hv_E_K hv_W_K hcross_K
  have hv_mem_ω : ∀ x ∈ K.verts, x ∈ ω := by
    have hsub : ω.toFinset ⊆ K.verts.toFinset := fun x hx => List.mem_toFinset.mpr (hω_mem x (List.mem_toFinset.mp hx))
    have hcard : ω.toFinset.card = K.verts.toFinset.card := by
      rw [List.toFinset_card_of_nodup hω_nd, List.toFinset_card_of_nodup hK_nd, hω_len]
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x hx; exact List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hx)
  have hApp : NM'.AppearsAround f_new ω :=
    ⟨f_new, NM'.sameFace_refl f_new, fun k => k.1, fun _ _ h => h,
      fun k => by rw [hflen, hCK_len]; exact k.2.trans_le (le_of_eq hω_len),
      fun k => (hω_lab ⟨k.1, by omega⟩).1⟩
  have hv_NS_ne : v_N ≠ v_S := fun hEq => by
    have hne : ringVert h r k_N.1 ≠ ringVert h r k_S.1 := fun h => by
      have := ringVert_inj hr_bd k_N.2 k_S.2 h; dsimp [k_N, k_S] at this; omega
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ (ringVert_lt hr_bd k_N.2) _ (ringVert_lt hr_bd k_S.2) hne)
      (K.seg_in_branch k_N v_N hv_N_seg) (hEq ▸ K.seg_in_branch k_S v_S hv_S_seg)
  have hv_N_U1 : v_N ∈ U₁ := Or.inl (Or.inl (Or.inr ⟨⟨v_N, hv_N_Ncol⟩, SimpleGraph.Walk.end_mem_support q_N1, rfl⟩))
  have hv_S_U1 : v_S ∈ U₁ := Or.inr ⟨⟨v_S, hv_S_Scol⟩, SimpleGraph.Walk.end_mem_support q_S1, rfl⟩
  have hv_E_U2 : v_E ∈ U₂ := Or.inl (Or.inr ⟨⟨v_E, hv_E_br⟩, SimpleGraph.Walk.end_mem_support q_E, rfl⟩)
  have hv_W_U2 : v_W ∈ U₂ := Or.inr ⟨⟨v_W, hv_W_br⟩, SimpleGraph.Walk.end_mem_support q_W, rfl⟩
  exact NodeMap.no_alternating_contacts_crosses hNM' hχ' hApp hK_disj hK₁_conn hK₂_conn
    (hv_mem_ω v_N hv_N_K) (hv_mem_ω v_S hv_S_K) (hv_mem_ω v_E hv_E_K) (hv_mem_ω v_W hv_W_K)
    hv_NS_ne
    (fun z hz => ⟨z, rfl, v_N, hv_N_U1, hz⟩)
    (fun z hz => ⟨z, rfl, v_S, hv_S_U1, hz⟩)
    (fun z hz => ⟨z, rfl, v_E, hv_E_U2, hz⟩)
    (fun z hz => ⟨z, rfl, v_W, hv_W_U2, hz⟩)
    hcross_ω

end

end MinorDecomp

