module

public import MinorDecomp.Nest.Lemma103
public import MinorDecomp.Grid.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.3 (Part 4 and combined statement): Cylindrical grid minor with matching

This file formalizes Part 4 and the combined statement of **Lemma 10.3** ("Read cycles and path
pairs", `\label{lem:ring-contacts}\label{lem:matching-grid}`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

* `cylGrid h k`: the `h × k` cylindrical grid graph on vertices `gridVertex k r c = r * k + c`
  (`r < h, c < k`) with cyclic horizontal cycle edges `(r, c) — (r, (c + 1) % k)` and vertical
  column edges `(r, c) — (r + 1, c)`.
* `cylGridWithMatching h k pairs`: `cylGrid h k` augmented with matching edges
  `(gridVertex k 0 a, gridVertex k 0 b)` on the first working cycle `r = 0`.
* `CylGridWitness`: explicit branch contact intervals `contact r c`, open cycle arcs `ringArc r c`,
  open column segments `colSeg r c`, and open matching middle paths `matchMid m` on the original
  graph `S.graph`, all pairwise vertex-disjoint with explicit adjacency endpoints.
* `TracedMap.lemma_10_3_part4`: if `p` pairwise vertex-disjoint paths pair `2 * p` selected
  orthogonal radial paths and agree with them outside `C_t`, the next `h` working cycles
  `C_{t+1}, …, C_{t+h}` yield a `CylGridWitness` and a `MinorModel` of
  `cylGridWithMatching h (2 * p) matching` in `S.graph`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Cylindrical grid graph and matching augmentation -/

/-- The `h × k` cylindrical grid: vertices `gridVertex k r c = r * k + c` (`r < h`, `c < k`),
with cyclic cycle edges `(r, c) — (r, (c + 1) % k)` and column edges `(r, c) — (r + 1, c)`. -/
def cylGrid (h k : ℕ) : Graph where
  n := h * k
  edges :=
    (List.range h).flatMap (fun r =>
      (List.range k).map (fun c => (gridVertex k r c, gridVertex k r ((c + 1) % k)))) ++
    (List.range (h - 1)).flatMap (fun r =>
      (List.range k).map (fun c => (gridVertex k r c, gridVertex k (r + 1) c)))

/-- The `h × k` cylindrical grid with additional matching edges on the first working cycle
(`r = 0`). -/
def cylGridWithMatching (h k : ℕ) (pairs : List (ℕ × ℕ)) : Graph where
  n := h * k
  edges := (cylGrid h k).edges ++
    pairs.map (fun pr => (gridVertex k 0 pr.1, gridVertex k 0 pr.2))

/-- Explicit branch intervals and open edge-paths witnessing a cylindrical grid minor with
matching on the original graph `G` (Section 10). -/
structure CylGridWitness (G : Graph) (h p : ℕ) (pairA pairB : Fin p → Fin (2 * p)) where
  /-- Contact interval `K(r, c)` on working cycle `r` and column `c`. -/
  contact : Fin h → Fin (2 * p) → List ℕ
  /-- Open cycle arc along working cycle `r` from column `c` to column `(c + 1) % (2 * p)`. -/
  ringArc : Fin h → Fin (2 * p) → List ℕ
  /-- Open column segment along column `c` between working cycle `r` and `r + 1`. -/
  colSeg : Fin (h - 1) → Fin (2 * p) → List ℕ
  /-- Open middle path of linkage path `m` between `contact 0 (pairA m)` and `contact 0 (pairB m)`. -/
  matchMid : Fin p → List ℕ
  /-- All vertices lie in `G`. -/
  contact_bound : ∀ r c, ∀ v ∈ contact r c, v < G.n
  ringArc_bound : ∀ r c, ∀ v ∈ ringArc r c, v < G.n
  colSeg_bound : ∀ r c, ∀ v ∈ colSeg r c, v < G.n
  matchMid_bound : ∀ m, ∀ v ∈ matchMid m, v < G.n
  /-- Each contact interval is nonempty and connected in `G`. -/
  contact_conn : ∀ r c, G.IsConnectedSet {v | v ∈ contact r c}
  /-- Each open cycle arc (if nonempty) is connected and bridges `contact r c` to
  `contact r ((c + 1) % (2 * p))`; if empty, the two contacts are directly adjacent. -/
  ringArc_bridge : ∀ (r : Fin h) (c : Fin (2 * p)) (hk : 0 < 2 * p),
    let c' : Fin (2 * p) := ⟨(c.1 + 1) % (2 * p), Nat.mod_lt _ hk⟩
    (ringArc r c = [] → ∃ a ∈ contact r c, ∃ b ∈ contact r c', G.adj.Adj a b) ∧
    (ringArc r c ≠ [] → G.IsConnectedSet {v | v ∈ ringArc r c} ∧
      (∃ a ∈ contact r c, ∃ b ∈ ringArc r c, G.adj.Adj a b) ∧
      (∃ a ∈ ringArc r c, ∃ b ∈ contact r c', G.adj.Adj a b))
  /-- Each open column segment (if nonempty) is connected and bridges `contact r c` to
  `contact (r + 1) c`; if empty, the two contacts are directly adjacent. -/
  colSeg_bridge : ∀ (r : Fin (h - 1)) (c : Fin (2 * p)),
    let r₀ : Fin h := ⟨r.1, by omega⟩
    let r₁ : Fin h := ⟨r.1 + 1, by omega⟩
    (colSeg r c = [] → ∃ a ∈ contact r₀ c, ∃ b ∈ contact r₁ c, G.adj.Adj a b) ∧
    (colSeg r c ≠ [] → G.IsConnectedSet {v | v ∈ colSeg r c} ∧
      (∃ a ∈ contact r₀ c, ∃ b ∈ colSeg r c, G.adj.Adj a b) ∧
      (∃ a ∈ colSeg r c, ∃ b ∈ contact r₁ c, G.adj.Adj a b))
  /-- Each open matching middle (if nonempty) is connected and bridges `contact 0 (pairA m)` to
  `contact 0 (pairB m)`; if empty, the two contacts are directly adjacent. -/
  matchMid_bridge : ∀ (hh : 0 < h) (m : Fin p),
    let r0 : Fin h := ⟨0, hh⟩
    (matchMid m = [] → ∃ a ∈ contact r0 (pairA m), ∃ b ∈ contact r0 (pairB m), G.adj.Adj a b) ∧
    (matchMid m ≠ [] → G.IsConnectedSet {v | v ∈ matchMid m} ∧
      (∃ a ∈ contact r0 (pairA m), ∃ b ∈ matchMid m, G.adj.Adj a b) ∧
      (∃ a ∈ matchMid m, ∃ b ∈ contact r0 (pairB m), G.adj.Adj a b))
  /-- Pairwise vertex-disjointness of all pieces. -/
  disj_cc : ∀ r₁ c₁ r₂ c₂, (r₁ ≠ r₂ ∨ c₁ ≠ c₂) →
    Disjoint {v | v ∈ contact r₁ c₁} {v | v ∈ contact r₂ c₂}
  disj_rr : ∀ r₁ c₁ r₂ c₂, (r₁ ≠ r₂ ∨ c₁ ≠ c₂) →
    Disjoint {v | v ∈ ringArc r₁ c₁} {v | v ∈ ringArc r₂ c₂}
  disj_ss : ∀ r₁ c₁ r₂ c₂, (r₁ ≠ r₂ ∨ c₁ ≠ c₂) →
    Disjoint {v | v ∈ colSeg r₁ c₁} {v | v ∈ colSeg r₂ c₂}
  disj_mm : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint {v | v ∈ matchMid m₁} {v | v ∈ matchMid m₂}
  disj_cr : ∀ r₁ c₁ r₂ c₂, Disjoint {v | v ∈ contact r₁ c₁} {v | v ∈ ringArc r₂ c₂}
  disj_cs : ∀ r₁ c₁ r₂ c₂, Disjoint {v | v ∈ contact r₁ c₁} {v | v ∈ colSeg r₂ c₂}
  disj_cm : ∀ r c m, Disjoint {v | v ∈ contact r c} {v | v ∈ matchMid m}
  disj_rs : ∀ r₁ c₁ r₂ c₂, Disjoint {v | v ∈ ringArc r₁ c₁} {v | v ∈ colSeg r₂ c₂}
  disj_rm : ∀ r c m, Disjoint {v | v ∈ ringArc r c} {v | v ∈ matchMid m}
  disj_sm : ∀ r c m, Disjoint {v | v ∈ colSeg r c} {v | v ∈ matchMid m}

end

public section

theorem mem_cylGrid_edges_iff {h k : ℕ} {e : ℕ × ℕ} :
    e ∈ (cylGrid h k).edges ↔
      (∃ r < h, ∃ c < k, e = (gridVertex k r c, gridVertex k r ((c + 1) % k))) ∨
      (∃ r, r + 1 < h ∧ ∃ c < k, e = (gridVertex k r c, gridVertex k (r + 1) c)) := by
  simp only [cylGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩)
    · exact Or.inl ⟨r, hr, c, hc, rfl⟩
    · exact Or.inr ⟨r, by omega, c, hc, rfl⟩
  · rintro (⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩)
    · exact Or.inl ⟨r, hr, c, hc, rfl⟩
    · exact Or.inr ⟨r, by omega, c, hc, rfl⟩

theorem mem_cylGridWithMatching_edges_iff {h k : ℕ} {pairs : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ (cylGridWithMatching h k pairs).edges ↔
      (∃ r < h, ∃ c < k, e = (gridVertex k r c, gridVertex k r ((c + 1) % k))) ∨
      (∃ r, r + 1 < h ∧ ∃ c < k, e = (gridVertex k r c, gridVertex k (r + 1) c)) ∨
      (∃ pr ∈ pairs, e = (gridVertex k 0 pr.1, gridVertex k 0 pr.2)) := by
  simp only [cylGridWithMatching, List.mem_append, List.mem_map, mem_cylGrid_edges_iff]
  constructor
  · rintro ((h1 | h2) | ⟨pr, hpr, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨pr, hpr, rfl⟩)
  · rintro (h1 | h2 | ⟨pr, hpr, rfl⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨pr, hpr, rfl⟩

theorem cylGridWithMatching_isValid {h k : ℕ} (hh : 0 < h) {pairs : List (ℕ × ℕ)}
    (hpairs : ∀ pr ∈ pairs, pr.1 < k ∧ pr.2 < k) :
    (cylGridWithMatching h k pairs).IsValid := by
  intro e he
  rw [mem_cylGridWithMatching_edges_iff] at he
  rcases he with ⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩ | ⟨pr, hpr, rfl⟩
  · exact ⟨gridVertex_lt hr hc, gridVertex_lt hr (Nat.mod_lt _ (by omega))⟩
  · exact ⟨gridVertex_lt (by omega) hc, gridVertex_lt hr hc⟩
  · exact ⟨gridVertex_lt hh (hpairs pr hpr).1, gridVertex_lt hh (hpairs pr hpr).2⟩

/-- Every `CylGridWitness` yields a `MinorModel` of `cylGridWithMatching h (2 * p) pairs` in `G`
via `exists_minorModel_of_branches` (absorbing open arcs, column segments, and matching middles
into one endpoint's branch set). -/
theorem CylGridWitness.exists_minorModel {G : Graph} {h p : ℕ} (hh : 0 < h) (hp : 0 < p)
    {pairA pairB : Fin p → Fin (2 * p)}
    (hpairA_inj : Function.Injective pairA)
    (W : CylGridWitness G h p pairA pairB) :
    let pairs := List.ofFn fun m : Fin p => ((pairA m).1, (pairB m).1)
    let H := cylGridWithMatching h (2 * p) pairs
    ∃ M : MinorModel, M.IsModel H G ∧
      ∀ (r : Fin h) (c : Fin (2 * p)),
        {v | v ∈ W.contact r c} ⊆ M.branchSet (gridVertex (2 * p) r.1 c.1) := by
  classical
  intro pairs H
  have hk : 0 < 2 * p := by omega
  have hH_valid : H.IsValid := cylGridWithMatching_isValid hh (fun pr hpr => by
    rcases List.mem_ofFn.mp hpr with ⟨m, rfl⟩
    exact ⟨(pairA m).2, (pairB m).2⟩)
  -- Decode vertex `x : Fin H.n` (`H.n = h * (2 * p)`) into `(row x, col x)`.
  let rowOf : Fin H.n → Fin h := fun x =>
    ⟨x.1 / (2 * p), Nat.div_lt_of_lt_mul (by have hx : x.1 < h * (2 * p) := x.2; rw [Nat.mul_comm]; exact hx)⟩
  let colOf : Fin H.n → Fin (2 * p) := fun x => ⟨x.1 % (2 * p), Nat.mod_lt _ hk⟩
  have hgv_row : ∀ (r : Fin h) (c : Fin (2 * p)),
      rowOf ⟨gridVertex (2 * p) r.1 c.1, gridVertex_lt r.2 c.2⟩ = r := by
    intro r c
    apply Fin.ext; dsimp only [rowOf, gridVertex]
    rw [Nat.mul_comm r.1 (2 * p), Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, Nat.add_zero]
  have hgv_col : ∀ (r : Fin h) (c : Fin (2 * p)),
      colOf ⟨gridVertex (2 * p) r.1 c.1, gridVertex_lt r.2 c.2⟩ = c := by
    intro r c
    apply Fin.ext; dsimp only [colOf, gridVertex]
    rw [Nat.mul_comm r.1 (2 * p), Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
  -- Define optional attached lists for each `(r, c)`.
  let optCol : Fin h → Fin (2 * p) → List ℕ := fun r c =>
    if hr : r.1 < h - 1 then W.colSeg ⟨r.1, hr⟩ c else []
  let optMatch : Fin h → Fin (2 * p) → List ℕ := fun r c =>
    if _ : r.1 = 0 then
      if hex : ∃ m : Fin p, pairA m = c then W.matchMid hex.choose else []
    else []
  let B_rc : Fin h → Fin (2 * p) → List ℕ := fun r c =>
    W.contact r c ++ W.ringArc r c ++ optCol r c ++ optMatch r c
  let B : Fin H.n → List ℕ := fun x => B_rc (rowOf x) (colOf x)
  have hB_bound : ∀ x : Fin H.n, ∀ v ∈ B x, v < G.n := by
    intro x v hv
    dsimp only [B, B_rc] at hv
    simp only [List.mem_append] at hv
    rcases hv with ((hv1 | hv2) | hv3) | hv4
    · exact W.contact_bound _ _ v hv1
    · exact W.ringArc_bound _ _ v hv2
    · dsimp only [optCol] at hv3; split_ifs at hv3
      · exact W.colSeg_bound _ _ v hv3
      · simp at hv3
    · dsimp only [optMatch] at hv4; split_ifs at hv4
      · exact W.matchMid_bound _ v hv4
      · simp at hv4
      · simp at hv4
  have hB_conn : ∀ x : Fin H.n, G.IsConnectedSet {v | v ∈ B x} := by
    intro x
    let r := rowOf x
    let c := colOf x
    have hattach : ∀ (S T : Set ℕ), G.IsConnectedSet S →
        (T = ∅ ∨ (G.IsConnectedSet T ∧ ∃ a ∈ S, ∃ b ∈ T, G.adj.Adj a b)) →
        G.IsConnectedSet (S ∪ T) := by
      intro S T hS hT
      rcases hT with rfl | ⟨hTc, a, ha, b, hb, hadj⟩
      · simpa using hS
      · exact isConnectedSet_union_of_adj hS hTc ha hb hadj
    have h1 : G.IsConnectedSet ({v | v ∈ W.contact r c} ∪ {v | v ∈ W.ringArc r c}) := by
      apply hattach _ _ (W.contact_conn r c)
      by_cases hem : W.ringArc r c = []
      · left; ext v; simp [hem]
      · right
        have hbr := (W.ringArc_bridge r c hk).2 hem
        exact ⟨hbr.1, hbr.2.1⟩
    have h2 : G.IsConnectedSet (({v | v ∈ W.contact r c} ∪ {v | v ∈ W.ringArc r c}) ∪
        {v | v ∈ optCol r c}) := by
      apply hattach _ _ h1
      dsimp only [optCol]
      split_ifs with hr
      · by_cases hem : W.colSeg ⟨r.1, hr⟩ c = []
        · left; ext v; simp [hem]
        · right
          have hbr := (W.colSeg_bridge ⟨r.1, hr⟩ c).2 hem
          obtain ⟨a, ha, b, hb, hadj⟩ := hbr.2.1
          exact ⟨hbr.1, a, Or.inl ha, b, hb, hadj⟩
      · left; ext v; simp
    have h3 : G.IsConnectedSet ((({v | v ∈ W.contact r c} ∪ {v | v ∈ W.ringArc r c}) ∪
        {v | v ∈ optCol r c}) ∪ {v | v ∈ optMatch r c}) := by
      apply hattach _ _ h2
      dsimp only [optMatch]
      split_ifs with hr0 hex
      · let m := hex.choose
        have hm_eq : pairA m = c := hex.choose_spec
        by_cases hem : W.matchMid m = []
        · left; ext v; simp [m, hem]
        · right
          have hbr := (W.matchMid_bridge hh m).2 hem
          obtain ⟨a, ha, b, hb, hadj⟩ := hbr.2.1
          have hr_eq : (⟨0, hh⟩ : Fin h) = r := Fin.ext hr0.symm
          rw [hr_eq, hm_eq] at ha
          exact ⟨hbr.1, a, Or.inl (Or.inl ha), b, hb, hadj⟩
      · left; ext v; simp
      · left; ext v; simp
    have hset : {v | v ∈ B x} = ((({v | v ∈ W.contact r c} ∪ {v | v ∈ W.ringArc r c}) ∪
        {v | v ∈ optCol r c}) ∪ {v | v ∈ optMatch r c}) := by
      ext v; simp only [B, B_rc, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]; rfl
    rw [hset]; exact h3
  have hB_disj : ∀ x y : Fin H.n, x ≠ y → Disjoint {v | v ∈ B x} {v | v ∈ B y} := by
    intro x y hxy
    have hrc_ne : rowOf x ≠ rowOf y ∨ colOf x ≠ colOf y := by
      by_contra hnot; push Not at hnot
      apply hxy; apply Fin.ext
      have h1 : x.1 = (rowOf x).1 * (2 * p) + (colOf x).1 := by
        dsimp only [rowOf, colOf]; rw [Nat.mul_comm]; exact (Nat.div_add_mod x.1 (2 * p)).symm
      have h2 : y.1 = (rowOf y).1 * (2 * p) + (colOf y).1 := by
        dsimp only [rowOf, colOf]; rw [Nat.mul_comm]; exact (Nat.div_add_mod y.1 (2 * p)).symm
      rw [h1, h2, hnot.1, hnot.2]
    rw [Set.disjoint_left]
    intro v hvx hvy
    dsimp only [B, B_rc] at hvx hvy
    simp only [List.mem_append] at hvx hvy
    rcases hvx with ((hx1 | hx2) | hx3) | hx4
    · rcases hvy with ((hy1 | hy2) | hy3) | hy4
      · exact Set.disjoint_left.mp (W.disj_cc _ _ _ _ hrc_ne) hx1 hy1
      · exact Set.disjoint_left.mp (W.disj_cr _ _ _ _) hx1 hy2
      · dsimp only [optCol] at hy3; split_ifs at hy3
        · exact Set.disjoint_left.mp (W.disj_cs _ _ _ _) hx1 hy3
        · simp at hy3
      · dsimp only [optMatch] at hy4; split_ifs at hy4
        · exact Set.disjoint_left.mp (W.disj_cm _ _ _) hx1 hy4
        · simp at hy4
        · simp at hy4
    · rcases hvy with ((hy1 | hy2) | hy3) | hy4
      · exact Set.disjoint_right.mp (W.disj_cr _ _ _ _) hx2 hy1
      · exact Set.disjoint_left.mp (W.disj_rr _ _ _ _ hrc_ne) hx2 hy2
      · dsimp only [optCol] at hy3; split_ifs at hy3
        · exact Set.disjoint_left.mp (W.disj_rs _ _ _ _) hx2 hy3
        · simp at hy3
      · dsimp only [optMatch] at hy4; split_ifs at hy4
        · exact Set.disjoint_left.mp (W.disj_rm _ _ _) hx2 hy4
        · simp at hy4
        · simp at hy4
    · dsimp only [optCol] at hx3; split_ifs at hx3 with hrx
      · rcases hvy with ((hy1 | hy2) | hy3) | hy4
        · exact Set.disjoint_right.mp (W.disj_cs _ _ _ _) hx3 hy1
        · exact Set.disjoint_right.mp (W.disj_rs _ _ _ _) hx3 hy2
        · dsimp only [optCol] at hy3; split_ifs at hy3 with hry
          · have hne' : (⟨(rowOf x).1, hrx⟩ : Fin (h - 1)) ≠ ⟨(rowOf y).1, hry⟩ ∨ colOf x ≠ colOf y := by
              rcases hrc_ne with hr | hc
              · left; intro heq
                exact hr (Fin.ext (show (rowOf x).1 = (rowOf y).1 from congrArg (fun z : Fin (h - 1) => z.1) heq))
              · exact Or.inr hc
            exact Set.disjoint_left.mp (W.disj_ss _ _ _ _ hne') hx3 hy3
          · simp at hy3
        · dsimp only [optMatch] at hy4; split_ifs at hy4
          · exact Set.disjoint_left.mp (W.disj_sm _ _ _) hx3 hy4
          · simp at hy4
          · simp at hy4
      · simp at hx3
    · dsimp only [optMatch] at hx4; split_ifs at hx4 with hrx0 hexx
      · rcases hvy with ((hy1 | hy2) | hy3) | hy4
        · exact Set.disjoint_right.mp (W.disj_cm _ _ _) hx4 hy1
        · exact Set.disjoint_right.mp (W.disj_rm _ _ _) hx4 hy2
        · dsimp only [optCol] at hy3; split_ifs at hy3
          · exact Set.disjoint_right.mp (W.disj_sm _ _ _) hx4 hy3
          · simp at hy3
        · dsimp only [optMatch] at hy4; split_ifs at hy4 with hry0 hexy
          · have hne_m : hexx.choose ≠ hexy.choose := by
              intro hm_eq
              have hc_eq : colOf x = colOf y := hexx.choose_spec.symm.trans ((congrArg pairA hm_eq).trans hexy.choose_spec)
              have hr_eq : rowOf x = rowOf y := Fin.ext (hrx0.trans hry0.symm)
              rcases hrc_ne with h | h <;> exact h (by first | exact hr_eq | exact hc_eq)
            exact Set.disjoint_left.mp (W.disj_mm _ _ hne_m) hx4 hy4
          · simp at hy4
          · simp at hy4
      · simp at hx4
      · simp at hx4
  -- Check edges of `H`!
  have hB_edge : ∀ j : Fin H.m,
      let e := H.edge j
      ∃ h1 : e.1 < H.n, ∃ h2 : e.2 < H.n,
        ∃ a ∈ B ⟨e.1, h1⟩, ∃ b ∈ B ⟨e.2, h2⟩, G.adj.Adj a b := by
    intro j
    have he_mem : H.edge j ∈ H.edges := List.getElem_mem j.2
    rw [mem_cylGridWithMatching_edges_iff] at he_mem
    rcases he_mem with ⟨r, hr, c, hc, heq⟩ | ⟨r, hr, c, hc, heq⟩ | ⟨pr, hpr, heq⟩
    · -- Horizontal cycle edge `(r, c) — (r, (c + 1) % (2 * p))`
      dsimp only
      rw [heq]
      let rF : Fin h := ⟨r, hr⟩
      let cF : Fin (2 * p) := ⟨c, hc⟩
      let c'F : Fin (2 * p) := ⟨(c + 1) % (2 * p), Nat.mod_lt _ hk⟩
      refine ⟨gridVertex_lt hr hc, gridVertex_lt hr (Nat.mod_lt _ hk), ?_⟩
      have hB1 : B ⟨gridVertex (2 * p) r c, gridVertex_lt hr hc⟩ = B_rc rF cF := by
        dsimp only [B]; rw [hgv_row rF cF, hgv_col rF cF]
      have hB2 : B ⟨gridVertex (2 * p) r ((c + 1) % (2 * p)), gridVertex_lt hr (Nat.mod_lt _ hk)⟩ =
          B_rc rF c'F := by
        dsimp only [B]; rw [hgv_row rF c'F, hgv_col rF c'F]
      rw [hB1, hB2]
      by_cases hem : W.ringArc rF cF = []
      · obtain ⟨a, ha, b, hb, hadj⟩ := (W.ringArc_bridge rF cF hk).1 hem
        exact ⟨a, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl ha)),
          b, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hb)), hadj⟩
      · obtain ⟨_, _, a, ha, b, hb, hadj⟩ := (W.ringArc_bridge rF cF hk).2 hem
        exact ⟨a, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inr ha)),
          b, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hb)), hadj⟩
    · -- Vertical column edge `(r, c) — (r + 1, c)`
      dsimp only
      rw [heq]
      let rF : Fin h := ⟨r, by omega⟩
      let r1F : Fin h := ⟨r + 1, hr⟩
      let cF : Fin (2 * p) := ⟨c, hc⟩
      refine ⟨gridVertex_lt (by omega) hc, gridVertex_lt hr hc, ?_⟩
      have hB1 : B ⟨gridVertex (2 * p) r c, gridVertex_lt (by omega) hc⟩ = B_rc rF cF := by
        dsimp only [B]; rw [hgv_row rF cF, hgv_col rF cF]
      have hB2 : B ⟨gridVertex (2 * p) (r + 1) c, gridVertex_lt hr hc⟩ = B_rc r1F cF := by
        dsimp only [B]; rw [hgv_row r1F cF, hgv_col r1F cF]
      rw [hB1, hB2]
      have hrm : r < h - 1 := by omega
      by_cases hem : W.colSeg ⟨r, hrm⟩ cF = []
      · obtain ⟨a, ha, b, hb, hadj⟩ := (W.colSeg_bridge ⟨r, hrm⟩ cF).1 hem
        exact ⟨a, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl ha)),
          b, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hb)), hadj⟩
      · obtain ⟨_, _, a, ha, b, hb, hadj⟩ := (W.colSeg_bridge ⟨r, hrm⟩ cF).2 hem
        have ha_opt : a ∈ optCol rF cF := by
          dsimp only [optCol, rF]; simp only [hrm, ↓reduceDIte]; exact ha
        exact ⟨a, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inr ha_opt),
          b, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hb)), hadj⟩
    · -- Matching edge `(0, pairA m) — (0, pairB m)`
      rcases List.mem_ofFn.mp hpr with ⟨m, rfl⟩
      dsimp only
      rw [heq]
      let r0 : Fin h := ⟨0, hh⟩
      refine ⟨gridVertex_lt hh (pairA m).2, gridVertex_lt hh (pairB m).2, ?_⟩
      have hB1 : B ⟨gridVertex (2 * p) 0 (pairA m).1, gridVertex_lt hh (pairA m).2⟩ =
          B_rc r0 (pairA m) := by
        dsimp only [B]; rw [hgv_row r0 (pairA m), hgv_col r0 (pairA m)]
      have hB2 : B ⟨gridVertex (2 * p) 0 (pairB m).1, gridVertex_lt hh (pairB m).2⟩ =
          B_rc r0 (pairB m) := by
        dsimp only [B]; rw [hgv_row r0 (pairB m), hgv_col r0 (pairB m)]
      rw [hB1, hB2]
      by_cases hem : W.matchMid m = []
      · obtain ⟨a, ha, b, hb, hadj⟩ := (W.matchMid_bridge hh m).1 hem
        exact ⟨a, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl ha)),
          b, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hb)), hadj⟩
      · obtain ⟨_, _, a, ha, b, hb, hadj⟩ := (W.matchMid_bridge hh m).2 hem
        have ha_opt : a ∈ optMatch r0 (pairA m) := by
          dsimp only [optMatch]
          have hr0_val : r0.1 = 0 := rfl
          have hex : ∃ m' : Fin p, pairA m' = pairA m := ⟨m, rfl⟩
          simp only [hr0_val, hex, ↓reduceDIte]
          have hch : hex.choose = m := hpairA_inj hex.choose_spec
          rw [hch]; exact ha
        exact ⟨a, by simp only [B_rc, List.mem_append]; exact Or.inr ha_opt,
          b, by simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hb)), hadj⟩
  obtain ⟨M, hM_mod, hM_br⟩ := exists_minorModel_of_branches hH_valid B hB_bound hB_conn hB_disj hB_edge
  refine ⟨M, hM_mod, fun r c v hv => ?_⟩
  have hbr := hM_br ⟨gridVertex (2 * p) r.1 c.1, gridVertex_lt r.2 c.2⟩
  rw [hbr]
  dsimp only [B]; rw [hgv_row r c, hgv_col r c]
  simp only [B_rc, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))

/-! ## 2. Slice helpers for building chains in `S.graph` -/

/-- The contiguous sub-list `[L[lo], L[lo + 1], …, L[hi]]` when `lo ≤ hi < L.length`, or `[]` when
`hi < lo`. -/
private def listSlice (L : List ℕ) (lo len : ℕ) : List ℕ :=
  (List.range len).map (fun d => L.getD (lo + d) 0)

private theorem listSlice_length (L : List ℕ) (lo len : ℕ) :
    (listSlice L lo len).length = len := by
  simp [listSlice]

private theorem listSlice_getElem (L : List ℕ) (lo len d : ℕ) (hd : d < len)
    (hlt : lo + d < L.length) :
    (listSlice L lo len)[d]'(by simp [listSlice, hd]) = L[lo + d]'hlt := by
  simp only [listSlice, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ hlt

private theorem mem_listSlice_iff {L : List ℕ} {lo len : ℕ} (hhi : lo + len ≤ L.length) (v : ℕ) :
    v ∈ listSlice L lo len ↔ ∃ q, lo ≤ q ∧ q < lo + len ∧ ∃ hq : q < L.length, L[q]'hq = v := by
  simp only [listSlice, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨lo + d, by omega, by omega, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · rintro ⟨q, hlo, hlt, hq, rfl⟩
    refine ⟨q - lo, by omega, ?_⟩
    have : lo + (q - lo) = q := by omega
    simp only [this, List.getD_eq_getElem _ _ hq]

private theorem isConnectedSet_of_listSlice {G : Graph} {L : List ℕ} {lo len : ℕ}
    (hlen : 0 < len) (hhi : lo + len ≤ L.length)
    (hadj : ∀ q (_hq : lo ≤ q) (_hq1 : q + 1 < lo + len),
      G.adj.Adj (L[q]'(by omega)) (L[q + 1]'(by omega))) :
    G.IsConnectedSet {v | v ∈ listSlice L lo len} := by
  apply isConnectedSet_of_chain
  · intro hnil; have := congrArg List.length hnil; simp [listSlice] at this; omega
  · intro i hi
    have hi' : i + 1 < len := by simpa [listSlice_length] using hi
    rw [listSlice_getElem L lo len i (by omega) (by omega),
      listSlice_getElem L lo len (i + 1) hi' (by omega)]
    have hge : L[lo + (i + 1)]'(by omega) = L[lo + i + 1]'(by omega) := by congr 1
    rw [hge]
    exact hadj (lo + i) (by omega) (by omega)

/-- Consecutive vertices of a simple path `P` in `G` are adjacent in `G.adj`. -/
private theorem path_consecutive_adj {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (m : ℕ) (hm : m + 1 < P.verts.length) :
    G.adj.Adj (P.verts[m]'(by omega)) (P.verts[m + 1]'hm) := by
  have hEL := hP.2.2.1
  have hme : m < P.edges.length := by omega
  obtain ⟨hlt, _, hJ⟩ := hP.2.2.2.2 ⟨m, hme⟩
  rw [List.getD_eq_getElem _ _ (by omega : m < P.verts.length),
      List.getD_eq_getElem _ _ hm] at hJ
  have hne : P.verts[m]'(by omega) ≠ P.verts[m + 1]'hm := fun h => by
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
  exact ⟨hne, G.edge ⟨P.edges[m]'hme, hlt⟩, List.getElem_mem hlt, hJ⟩

/-- Consecutive vertices of a rotated simple cycle `C.verts.rotate rot` (of length `≥ 2`) are
adjacent in `G.adj`. -/
private theorem cycle_rotate_consecutive_adj {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot q : ℕ) (hq : q < C.verts.length) :
    G.adj.Adj ((C.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq))
      ((C.verts.rotate rot)[(q + 1) % C.verts.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1)) := by
  have hL : 0 < C.verts.length := hC.1
  let idx := (q + rot) % C.verts.length
  have hidx_lt : idx < C.verts.length := Nat.mod_lt _ hL
  have hidx_e : idx < C.edges.length := hC.2.1.symm ▸ hidx_lt
  have h1 : (C.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = C.verts[idx]'hidx_lt := by
    rw [List.getElem_rotate]
  have h2 : (C.verts.rotate rot)[(q + 1) % C.verts.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hL) =
      C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ hL) := by
    rw [List.getElem_rotate]
    congr 1
    dsimp only [idx]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  rw [h1, h2]
  have hne_idx : idx ≠ (idx + 1) % C.verts.length := by
    by_cases hlast : idx + 1 = C.verts.length
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hne : C.verts[idx]'hidx_lt ≠ C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ hL) :=
    fun h => hne_idx ((List.Nodup.getElem_inj_iff hC.2.2.1).mp h)
  have hJ := hC.edge_joins ⟨idx, hidx_e⟩
  exact ⟨hne, G.edge ⟨C.edges[idx]'hidx_e, hC.edge_lt ⟨idx, hidx_e⟩⟩, List.getElem_mem _, hJ⟩

/-! ## 3. Lemma 10.3, Part 4: Cylindrical grid minor from a coterminal linkage -/

namespace TracedMap

/-- **Lemma 10.3, Part 4** (Section 10):
if `p ≥ 1` pairwise vertex-disjoint paths `L : Fin p → Path` pair `2 * p` selected pairwise
vertex-disjoint orthogonal radial paths `P : Fin (2 * p) → Path` (whose society ends appear in
cyclic order along `S.sites`) and agree with `P` outside `C_t` (i.e., `IsCoterminal` on `O_t`), then
the next `h ≥ 1` working cycles `C_{t+1}, …, C_{t+h}` (`t + h < s`) yield:
1. an explicit `CylGridWitness S.graph h p pairA pairB` whose branch intervals `contact r c` are
   the exact cycle-radial contacts `(P c) ∩ C_{t+1+r}`, whose `ringArc r c` are the open cycle arcs
   of `C_{t+1+r}`, whose `colSeg r c` are the open column segments of `P c`, and whose
   `matchMid m` are the open middles of `L m`; and
2. a `MinorModel` of `cylGridWithMatching h (2 * p) (List.ofFn fun m => ((pairA m).1, (pairB m).1))`
   in `S.graph` whose branch sets contain the corresponding contact intervals. -/
theorem lemma_10_3_part4 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hS_nd : S.sites.Nodup)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {t : Fin s} {h : ℕ} (hh : 0 < h) (hth : t.1 + h < s)
    {p : ℕ} (hp : 0 < p) (P : Fin (2 * p) → Path)
    (hP_orth : ∀ c : Fin (2 * p), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin (2 * p), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (hs_cyc : CyclicSublist (List.ofFn (fun c => (P c).first)) S.sites)
    (L : Fin p → Path) (pairA pairB : Fin p → Fin (2 * p))
    (hpair_ne : ∀ m : Fin p, pairA m ≠ pairB m)
    (hpairA_inj : Function.Injective pairA)
    (hL_path : ∀ m : Fin p, (L m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_ends : ∀ m : Fin p, (L m).first = (P (pairA m)).first ∧ (L m).last = (P (pairB m)).first)
    (hL_disj : ∀ m₁ m₂ : Fin p, m₁ ≠ m₂ →
      Disjoint {v | v ∈ (L m₁).verts} {v | v ∈ (L m₂).verts})
    (hL_cot : IsCoterminal (List.ofFn L) (List.ofFn P)
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded t) (hN.avoids_center t)))) :
    ∃ W : CylGridWitness S.graph h p pairA pairB,
      (∀ (r : Fin h) (c : Fin (2 * p)) (v : ℕ),
        v ∈ W.contact r c ↔ v ∈ (P c).verts ∧ v ∈ (C ⟨t.1 + 1 + r.1, by omega⟩).verts) ∧
      (∀ (r : Fin h) (c : Fin (2 * p)) (v : ℕ),
        v ∈ W.ringArc r c → v ∈ (C ⟨t.1 + 1 + r.1, by omega⟩).verts) ∧
      (∀ (r : Fin (h - 1)) (c : Fin (2 * p)) (v : ℕ),
        v ∈ W.colSeg r c → v ∈ (P c).verts) ∧
      (∀ (m : Fin p) (v : ℕ), v ∈ W.matchMid m → v ∈ (L m).verts) ∧
      ∃ M : MinorModel,
        M.IsModel (cylGridWithMatching h (2 * p) (List.ofFn fun m => ((pairA m).1, (pairB m).1)))
          S.graph ∧
        ∀ (r : Fin h) (c : Fin (2 * p)),
          {v | v ∈ W.contact r c} ⊆ M.branchSet (gridVertex (2 * p) r.1 c.1) := by
  classical
  have hk : 0 < 2 * p := by omega
  let rowIdx : Fin h → Fin s := fun r => ⟨t.1 + 1 + r.1, by omega⟩
  let Γ_t := T.fullTrace hR (hN.grounded t) (hN.avoids_center t)
  have hΓ_t := T.fullTrace_isCycle hR (hN.grounded t) (hN.avoids_center t)
  -- Step 1: Extract ordered contact intervals on every working cycle `r : Fin h` from Part 2!
  let C' : Fin h → Cycle := fun r =>
    T.orientedCycle hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r))
  have hring_data : ∀ r : Fin h,
      ∃ (rot : ℕ) (lo hi : Fin (2 * p) → ℕ),
        lo ⟨0, hk⟩ = 0 ∧
        (∀ c : Fin (2 * p), lo c ≤ hi c ∧ hi c < (C' r).verts.length) ∧
        (∀ c₁ c₂ : Fin (2 * p), c₁ < c₂ → hi c₁ < lo c₂) ∧
        (∀ c : Fin (2 * p), ∀ v : ℕ, (v ∈ (P c).verts ∧ v ∈ (C (rowIdx r)).verts) ↔
          ∃ q, lo c ≤ q ∧ q ≤ hi c ∧ ∃ hq : q < ((C' r).verts.rotate rot).length,
            ((C' r).verts.rotate rot)[q]'hq = v) := fun r =>
    (T.lemma_10_3_part2_order hR hCyl hS_nd arcChoice hs hN hk P hP_orth hP_disj hs_cyc (rowIdx r)).1
  choose rot lo hi hlo0 hlo_hi hhi_lt_lo hcontact_iff using hring_data
  let Rring : Fin h → List ℕ := fun r => (C' r).verts.rotate (rot r)
  have hC'_cyc : ∀ r : Fin h, (C' r).IsCycleIn S.graph := fun r =>
    T.orientedCycle_isCycleIn hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r))
  have hR_len : ∀ r : Fin h, (Rring r).length = (C' r).verts.length := fun r =>
    List.length_rotate (C' r).verts (rot r)
  have hR_nd : ∀ r : Fin h, (Rring r).Nodup := fun r =>
    List.nodup_rotate.mpr (hC'_cyc r).2.2.1
  have hR_len_ge2 : ∀ r : Fin h, 2 ≤ (C' r).verts.length := by
    intro r
    have h0 := (hlo_hi r ⟨0, hk⟩).1
    have h01 := hhi_lt_lo r ⟨0, hk⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have h1 := hlo_hi r ⟨1, by omega⟩
    omega
  have hR_mem_C : ∀ (r : Fin h) (v : ℕ), v ∈ Rring r → v ∈ (C (rowIdx r)).verts := by
    intro r v hv
    have hv' : v ∈ (C' r).verts := List.mem_rotate.mp hv
    rw [T.orientedCycle_verts] at hv'
    exact (T.mem_orientedVerts_iff hR (hN.grounded (rowIdx r)) (hN.avoids_center (rowIdx r)) v).mp hv'
  -- Step 2: Extract radial contact intervals `[a₀ r c, a₁ r c]` on each working cycle AND `a₀_t c`
  -- on `C t`!
  have hrad_ring : ∀ (r : Fin h) (c : Fin (2 * p)),
      ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < (P c).verts.length ∧
        (∀ q : Fin (P c).verts.length, (P c).verts[q] ∈ (C (rowIdx r)).verts ↔ a₀ ≤ q.1 ∧ q.1 ≤ a₁) := by
    intro r c
    obtain ⟨a₀, a₁, h1, h2, hV, _⟩ := (hP_orth c).2 (rowIdx r)
    exact ⟨a₀, a₁, h1, h2, hV⟩
  choose a₀ a₁ ha01 ha1lt haV using hrad_ring
  -- Ordering of radial intervals across working cycles: for `r₁ < r₂`, `a₁ r₂ c < a₀ r₁ c`!
  have hrad_ord : ∀ (r₁ r₂ : Fin h), r₁ < r₂ → ∀ c : Fin (2 * p), a₁ r₂ c < a₀ r₁ c := by
    intro r₁ r₂ hr12 c
    have hlt_s : rowIdx r₁ < rowIdx r₂ := Fin.mk_lt_mk.mpr (by omega)
    rcases T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN (hP_orth c) hlt_s with
      ⟨b0i, b1i, b0j, b1j, hb01j, hb_lt, hb01i, hb1lti, hVi, hVj, _, _⟩
    have ha0_eq : a₀ r₁ c = b0i := by
      have h1 : a₀ r₁ c ≤ b0i := ((haV r₁ c ⟨b0i, by omega⟩).mp ((hVi ⟨b0i, by omega⟩).mpr ⟨le_refl _, hb01i⟩)).1
      have h2 : b0i ≤ a₀ r₁ c := ((hVi ⟨a₀ r₁ c, by have := ha01 r₁ c; have := ha1lt r₁ c; omega⟩).mp
        ((haV r₁ c ⟨a₀ r₁ c, by have := ha01 r₁ c; have := ha1lt r₁ c; omega⟩).mpr ⟨le_refl _, ha01 r₁ c⟩)).1
      omega
    have ha1_eq : a₁ r₂ c = b1j := by
      have h1 : b1j ≤ a₁ r₂ c := ((haV r₂ c ⟨b1j, by omega⟩).mp ((hVj ⟨b1j, by omega⟩).mpr ⟨hb01j, le_refl _⟩)).2
      have h2 : a₁ r₂ c ≤ b1j := ((hVj ⟨a₁ r₂ c, ha1lt r₂ c⟩).mp
        ((haV r₂ c ⟨a₁ r₂ c, ha1lt r₂ c⟩).mpr ⟨ha01 r₂ c, le_refl _⟩)).2
      omega
    omega
  -- Extract `a₀_t c, a₁_t c` on `C t`, with `a₁ ⟨0, hh⟩ c < a₀_t c`!
  have hrad_t : ∀ c : Fin (2 * p),
      ∃ a₀_t a₁_t : ℕ, a₁ ⟨0, hh⟩ c < a₀_t ∧ a₀_t ≤ a₁_t ∧ a₁_t < (P c).verts.length ∧
        (∀ q : Fin (P c).verts.length, (P c).verts[q] ∈ (C t).verts ↔ a₀_t ≤ q.1 ∧ q.1 ≤ a₁_t) ∧
        (∀ q (hq : q < (P c).verts.length), a₀_t ≤ q →
          (P c).verts[q]'hq ∈ (T.closedInnerSubgraph arcChoice Γ_t (C t)).verts) ∧
        (∀ q (hq : q ≤ a₁ ⟨0, hh⟩ c),
          (P c).verts[q]'(by have := ha1lt ⟨0, hh⟩ c; omega) ∈ (T.outerSubgraph arcChoice Γ_t).verts) := by
    intro c
    have hlt_s : t < rowIdx ⟨0, hh⟩ := Fin.mk_lt_mk.mpr (by omega)
    rcases T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN (hP_orth c) hlt_s with
      ⟨b0t, b1t, b00, b10, hb010, hb_lt, hb01t, hb1ltt, hVt, hV0, hpref0, _⟩
    have ha1_eq : a₁ ⟨0, hh⟩ c = b10 := by
      have h1 : b10 ≤ a₁ ⟨0, hh⟩ c := ((haV ⟨0, hh⟩ c ⟨b10, by omega⟩).mp ((hV0 ⟨b10, by omega⟩).mpr ⟨hb010, le_refl _⟩)).2
      have h2 : a₁ ⟨0, hh⟩ c ≤ b10 := ((hV0 ⟨a₁ ⟨0, hh⟩ c, ha1lt ⟨0, hh⟩ c⟩).mp
        ((haV ⟨0, hh⟩ c ⟨a₁ ⟨0, hh⟩ c, ha1lt ⟨0, hh⟩ c⟩).mpr ⟨ha01 ⟨0, hh⟩ c, le_refl _⟩)).2
      omega
    have hlast_t : (P c).last ∈ (T.innerSubgraph arcChoice Γ_t).verts :=
      (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ t from Nat.zero_le t.1)).1 (hP_orth c).1.2.2.1
    rcases T.orthogonal_ray_decomp hR hCyl arcChoice hΓ_t (hN.separates t)
        (T.trackNodes_fullTrace_subset hR (hN.grounded t) (hN.avoids_center t))
        (hP_orth c).1.1 (hP_orth c).1.2.1 hlast_t ((hP_orth c).2 t) with
      ⟨d0, d1, hd01, hd1lt, hVd, _, _, _, _, hsuffV, _, _, _, _⟩
    have hd0_eq : d0 = b0t := by
      have h1 : d0 ≤ b0t := ((hVd ⟨b0t, by omega⟩).mp ((hVt ⟨b0t, by omega⟩).mpr ⟨le_refl _, hb01t⟩)).1
      have h2 : b0t ≤ d0 := ((hVt ⟨d0, by omega⟩).mp ((hVd ⟨d0, by omega⟩).mpr ⟨le_refl _, hd01⟩)).1
      omega
    have hd1_eq : d1 = b1t := by
      have h1 : d1 ≤ b1t := ((hVt ⟨d1, hd1lt⟩).mp ((hVd ⟨d1, hd1lt⟩).mpr ⟨hd01, le_refl _⟩)).2
      have h2 : b1t ≤ d1 := ((hVd ⟨b1t, hb1ltt⟩).mp ((hVt ⟨b1t, hb1ltt⟩).mpr ⟨hb01t, le_refl _⟩)).2
      omega
    refine ⟨b0t, b1t, by omega, hb01t, hb1ltt, hVt, fun q hq hge => ?_, fun q hq => (hpref0 q (by omega)).1⟩
    by_cases hle : q ≤ b1t
    · exact Or.inr ((hVt ⟨q, hq⟩).mpr ⟨hge, hle⟩)
    · exact Or.inl (hsuffV q hq (by omega))
  choose a₀_t a₁_t ha10_lt_a0t ha01_t ha1lt_t hVt hclosed_t hpref0_O using hrad_t
  -- Step 3: Apply `pendant_prefix_forced` to `H_L := unionPaths (List.ofFn L)` on `O_t`!
  let H_L : Subgraph := unionPaths (List.ofFn L)
  have hHL_sub : H_L.IsSubgraphOf S.graph := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · rcases hv with ⟨Q, hQ, hvQ⟩
      rcases List.mem_ofFn.mp hQ with ⟨m, rfl⟩
      exact (hL_path m).2.2.2.1 v hvQ
    · rcases he with ⟨Q, hQ, heQ⟩
      rcases List.mem_ofFn.mp hQ with ⟨m, rfl⟩
      rcases List.mem_iff_getElem.mp heQ with ⟨idx, hidx, rfl⟩
      obtain ⟨hlt, _, hJ⟩ := (hL_path m).2.2.2.2 ⟨idx, hidx⟩
      have hEL := (hL_path m).2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : idx < (L m).verts.length),
          List.getD_eq_getElem _ _ (by omega : idx + 1 < (L m).verts.length)] at hJ
      refine ⟨hlt, ?_, ?_⟩
      · rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, h1 ▸ List.getElem_mem _⟩
        · exact ⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, h1 ▸ List.getElem_mem _⟩
      · rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, h2 ▸ List.getElem_mem _⟩
        · exact ⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, h2 ▸ List.getElem_mem _⟩
  have hL_in_HL : ∀ m : Fin p, (L m).IsPathIn S.graph H_L.verts H_L.edges := by
    intro m
    rcases hL_path m with ⟨hne, hnd, hlen, _, hE⟩
    refine ⟨hne, hnd, hlen, fun v hv => ⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, hv⟩, fun idx => ?_⟩
    obtain ⟨hlt, _, hJ⟩ := hE idx
    exact ⟨hlt, ⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, List.getElem_mem idx.2⟩, hJ⟩
  have hforce : ∀ m : Fin p,
      (∀ q (hq : q ≤ a₀_t (pairA m)), ∃ hqm : q < (L m).verts.length,
        (L m).verts[q]'hqm = (P (pairA m)).verts[q]'(by have := ha01_t (pairA m); have := ha1lt_t (pairA m); omega)) ∧
      (∀ q (hq : q ≤ a₀_t (pairB m)), ∃ hqm : q < (L m).verts.length,
        (L m).verts[(L m).verts.length - 1 - q]'(by omega) =
          (P (pairB m)).verts[q]'(by have := ha01_t (pairB m); have := ha1lt_t (pairB m); omega)) ∧
      (∀ c : Fin (2 * p), c ≠ pairA m → c ≠ pairB m → ∀ q (hq : q < a₀_t c),
        (P c).verts[q]'(by have := ha01_t c; have := ha1lt_t c; omega) ∉ (L m).verts) := by
    intro m
    have hf := T.pendant_prefix_forced hR hCyl arcChoice hs hN t P hP_orth hP_disj
      hHL_sub hL_cot a₀_t (fun c => by have := ha01_t c; have := ha1lt_t c; omega)
      (fun c q hq hmem => by
        have := ha01_t c; have := ha1lt_t c
        have := (hVt c ⟨q, by omega⟩).mp hmem; dsimp only at this; omega)
      (hpair_ne m) (hL_in_HL m) (hL_ends m).1 (hL_ends m).2
    exact ⟨hf.1, hf.2.2.1, hf.2.2.2.2⟩
  -- For every `m : Fin p`, `a₁ 0 (pairA m) < (L m).verts.length - 1 - a₁ 0 (pairB m)`!
  have hmid_order : ∀ m : Fin p,
      a₁ ⟨0, hh⟩ (pairA m) < (L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) ∧
      a₁ ⟨0, hh⟩ (pairA m) < (L m).verts.length ∧
      a₁ ⟨0, hh⟩ (pairB m) < (L m).verts.length := by
    intro m
    obtain ⟨hfa, hfb, _⟩ := hforce m
    have hlt_a : a₁ ⟨0, hh⟩ (pairA m) < (L m).verts.length :=
      (hfa (a₁ ⟨0, hh⟩ (pairA m)) (le_of_lt (ha10_lt_a0t (pairA m)))).1
    have hlt_b : a₁ ⟨0, hh⟩ (pairB m) < (L m).verts.length :=
      (hfb (a₁ ⟨0, hh⟩ (pairB m)) (le_of_lt (ha10_lt_a0t (pairB m)))).1
    refine ⟨?_, hlt_a, hlt_b⟩
    by_contra hge
    let q := (L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairA m)
    have hq_le : q ≤ a₁ ⟨0, hh⟩ (pairB m) := by omega
    obtain ⟨_, hqa⟩ := hfa (a₁ ⟨0, hh⟩ (pairA m)) (le_of_lt (ha10_lt_a0t (pairA m)))
    obtain ⟨_, hqb⟩ := hfb q (by have := ha10_lt_a0t (pairB m); omega)
    have hsub_eq : (L m).verts.length - 1 - q = a₁ ⟨0, hh⟩ (pairA m) := by omega
    have hge_v : (L m).verts[(L m).verts.length - 1 - q]'(by omega) = (L m).verts[a₁ ⟨0, hh⟩ (pairA m)]'hlt_a := by
      congr 1
    rw [hge_v, hqa] at hqb
    exact Set.disjoint_left.mp (hP_disj (pairA m) (pairB m) (hpair_ne m))
      (List.getElem_mem _) (by rw [hqb]; exact List.getElem_mem _)
  -- Step 4: Define the four families of lists!
  let contact : Fin h → Fin (2 * p) → List ℕ := fun r c =>
    listSlice (Rring r) (lo r c) (hi r c - lo r c + 1)
  let ringArc : Fin h → Fin (2 * p) → List ℕ := fun r c =>
    if hc : c.1 + 1 < 2 * p then
      listSlice (Rring r) (hi r c + 1) (lo r ⟨c.1 + 1, hc⟩ - 1 - hi r c)
    else
      listSlice (Rring r) (hi r c + 1) ((Rring r).length - 1 - hi r c)
  let colSeg : Fin (h - 1) → Fin (2 * p) → List ℕ := fun r c =>
    listSlice (P c).verts (a₁ ⟨r.1 + 1, by omega⟩ c + 1)
      (a₀ ⟨r.1, by omega⟩ c - 1 - a₁ ⟨r.1 + 1, by omega⟩ c)
  let matchMid : Fin p → List ℕ := fun m =>
    listSlice (L m).verts (a₁ ⟨0, hh⟩ (pairA m) + 1)
      ((L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1 - a₁ ⟨0, hh⟩ (pairA m))
  -- Exact membership characterizations for all four families!
  have hmem_contact : ∀ (r : Fin h) (c : Fin (2 * p)) (v : ℕ),
      v ∈ contact r c ↔ v ∈ (P c).verts ∧ v ∈ (C (rowIdx r)).verts := by
    intro r c v
    have hhi := hlo_hi r c
    have hlen_r := hR_len r
    rw [mem_listSlice_iff (by omega), hcontact_iff r c v]
    constructor
    · rintro ⟨q, hq1, hq2, hql, rfl⟩
      exact ⟨q, hq1, by omega, hql, rfl⟩
    · rintro ⟨q, hq1, hq2, hql, rfl⟩
      exact ⟨q, hq1, by omega, hql, rfl⟩
  have hmem_ringArc_idx : ∀ (r : Fin h) (c : Fin (2 * p)) (v : ℕ),
      v ∈ ringArc r c ↔
        ∃ q, hi r c < q ∧
          (if hc : c.1 + 1 < 2 * p then q < lo r ⟨c.1 + 1, hc⟩ else q < (Rring r).length) ∧
          ∃ hq : q < (Rring r).length, (Rring r)[q]'hq = v := by
    intro r c v
    have hhi := hlo_hi r c
    have hlen_r := hR_len r
    dsimp only [ringArc]
    split_ifs with hc
    · have hlt := hhi_lt_lo r c ⟨c.1 + 1, hc⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hhi2 := hlo_hi r ⟨c.1 + 1, hc⟩
      rw [mem_listSlice_iff (by omega)]
      constructor
      · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
      · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
    · rw [mem_listSlice_iff (by omega)]
      constructor
      · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
      · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
  have hringArc_in_C : ∀ (r : Fin h) (c : Fin (2 * p)) (v : ℕ),
      v ∈ ringArc r c → v ∈ (C (rowIdx r)).verts := by
    intro r c v hv
    rcases (hmem_ringArc_idx r c v).mp hv with ⟨q, _, _, hql, rfl⟩
    exact hR_mem_C r _ (List.getElem_mem hql)
  have hringArc_not_P : ∀ (r : Fin h) (c c' : Fin (2 * p)) (v : ℕ),
      v ∈ ringArc r c → v ∉ (P c').verts := by
    intro r c c' v hv hvP
    have hvC := hringArc_in_C r c v hv
    rcases (hcontact_iff r c' v).mp ⟨hvP, hvC⟩ with ⟨q', hq'1, hq'2, hq'l, hq'eq⟩
    rcases (hmem_ringArc_idx r c v).mp hv with ⟨q, hq1, hq2, hql, hqeq⟩
    have hqq' : q = q' := (List.Nodup.getElem_inj_iff (hR_nd r)).mp (hqeq.trans hq'eq.symm)
    subst hqq'
    by_cases hlt : c' ≤ c
    · rcases eq_or_lt_of_le hlt with rfl | hlt'
      · omega
      · have := hhi_lt_lo r c' c hlt'; have := hlo_hi r c; omega
    · have hgt : c < c' := by omega
      have hc1 : c.1 + 1 < 2 * p := by have := c'.2; omega
      simp only [hc1, ↓reduceDIte] at hq2
      by_cases heq : c'.1 = c.1 + 1
      · have hfin : c' = ⟨c.1 + 1, hc1⟩ := Fin.ext heq
        rw [hfin] at hq'1; omega
      · have := hhi_lt_lo r ⟨c.1 + 1, hc1⟩ c' (Fin.mk_lt_mk.mpr (by omega))
        have := hlo_hi r ⟨c.1 + 1, hc1⟩
        omega
  have hmem_colSeg_idx : ∀ (r : Fin (h - 1)) (c : Fin (2 * p)) (v : ℕ),
      v ∈ colSeg r c ↔
        ∃ q, a₁ ⟨r.1 + 1, by omega⟩ c < q ∧ q < a₀ ⟨r.1, by omega⟩ c ∧
          ∃ hq : q < (P c).verts.length, (P c).verts[q]'hq = v := by
    intro r c v
    have hord := hrad_ord ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
    have h01 := ha01 ⟨r.1, by omega⟩ c
    have h1lt := ha1lt ⟨r.1, by omega⟩ c
    dsimp only [colSeg]
    rw [mem_listSlice_iff (by omega)]
    constructor
    · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
    · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
  have hcolSeg_in_P : ∀ (r : Fin (h - 1)) (c : Fin (2 * p)) (v : ℕ),
      v ∈ colSeg r c → v ∈ (P c).verts := by
    intro r c v hv
    rcases (hmem_colSeg_idx r c v).mp hv with ⟨q, _, _, hql, rfl⟩
    exact List.getElem_mem hql
  have hcolSeg_not_C : ∀ (r : Fin (h - 1)) (c : Fin (2 * p)) (r' : Fin h) (v : ℕ),
      v ∈ colSeg r c → v ∉ (C (rowIdx r')).verts := by
    intro r c r' v hv hvC
    rcases (hmem_colSeg_idx r c v).mp hv with ⟨q, hq1, hq2, hql, rfl⟩
    have ⟨hlo', hhi'⟩ := (haV r' c ⟨q, hql⟩).mp hvC
    dsimp only at hlo' hhi'
    by_cases hle : r'.1 ≤ r.1
    · rcases eq_or_lt_of_le hle with heq | hlt
      · have hfin : r' = ⟨r.1, by omega⟩ := Fin.ext heq; rw [hfin] at hlo'; omega
      · have := hrad_ord r' ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt) c
        have := ha01 ⟨r.1, by omega⟩ c; omega
    · by_cases heq : r'.1 = r.1 + 1
      · have hfin : r' = ⟨r.1 + 1, by omega⟩ := Fin.ext heq; rw [hfin] at hhi'; omega
      · have := hrad_ord ⟨r.1 + 1, by omega⟩ r' (Fin.mk_lt_mk.mpr (by omega)) c
        have := ha01 ⟨r.1 + 1, by omega⟩ c; omega
  have hmem_matchMid_idx : ∀ (m : Fin p) (v : ℕ),
      v ∈ matchMid m ↔
        ∃ q, a₁ ⟨0, hh⟩ (pairA m) < q ∧ q < (L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) ∧
          ∃ hq : q < (L m).verts.length, (L m).verts[q]'hq = v := by
    intro m v
    have hm_ord := hmid_order m
    dsimp only [matchMid]
    rw [mem_listSlice_iff (by omega)]
    constructor
    · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
    · rintro ⟨q, hq1, hq2, hql, rfl⟩; exact ⟨q, by omega, by omega, hql, rfl⟩
  have hmatchMid_in_L : ∀ (m : Fin p) (v : ℕ), v ∈ matchMid m → v ∈ (L m).verts := by
    intro m v hv
    rcases (hmem_matchMid_idx m v).mp hv with ⟨q, _, _, hql, rfl⟩
    exact List.getElem_mem hql
  -- Key disjointness of `matchMid m`: avoids every working cycle `C (rowIdx r)` AND every strict
  -- radial prefix `(P c)[0..a₁ 0 c]`!
  have hmatchMid_not_prefix : ∀ (m : Fin p) (c : Fin (2 * p)) (q : ℕ)
      (hq : q ≤ a₁ ⟨0, hh⟩ c),
      (P c).verts[q]'(by have := ha1lt ⟨0, hh⟩ c; omega) ∉ matchMid m := by
    intro m c q hq hmem
    rcases (hmem_matchMid_idx m _).mp hmem with ⟨idx, hidx1, hidx2, hidx_lt, hidx_eq⟩
    obtain ⟨hfa, hfb, hfc⟩ := hforce m
    by_cases hca : c = pairA m
    · subst hca
      obtain ⟨hqm, hvm⟩ := hfa q (by have := ha10_lt_a0t (pairA m); omega)
      have heq_idx : idx = q := (List.Nodup.getElem_inj_iff (hL_path m).2.1).mp (hidx_eq.trans hvm.symm)
      omega
    · by_cases hcb : c = pairB m
      · subst hcb
        obtain ⟨hqm, hvm⟩ := hfb q (by have := ha10_lt_a0t (pairB m); omega)
        have heq_idx : idx = (L m).verts.length - 1 - q :=
          (List.Nodup.getElem_inj_iff (hL_path m).2.1).mp (hidx_eq.trans hvm.symm)
        omega
      · exact hfc c hca hcb q (by have := ha10_lt_a0t c; omega) (hidx_eq ▸ List.getElem_mem hidx_lt)
  have hmatchMid_not_ring : ∀ (m : Fin p) (r : Fin h) (v : ℕ),
      v ∈ matchMid m → v ∉ (C (rowIdx r)).verts := by
    intro m r v hv hvC
    have hvL : v ∈ (L m).verts := hmatchMid_in_L m v hv
    have hv_lt : v < S.graph.n := (hL_path m).2.2.2.1 v hvL
    -- Since `t < rowIdx r`, `v ∉ I_t ∪ C_t` by Part 1, hence `v ∈ O_t`!
    have hlt_s : t < rowIdx r := Fin.mk_lt_mk.mpr (by omega)
    have hpart1 := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt_s).1
    have hv_not_closed : v ∉ (T.closedInnerSubgraph arcChoice Γ_t (C t)).verts := fun hcl =>
      Set.disjoint_left.mp hpart1 hcl (Or.inr hvC)
    have hIO_u := (T.inner_outer_partition hR hCyl arcChoice hΓ_t (hN.separates t)).2.2.2.1
    have hv_Ot : v ∈ (T.outerSubgraph arcChoice Γ_t).verts := by
      have hu : v ∈ (T.innerSubgraph arcChoice Γ_t).verts ∪ (T.outerSubgraph arcChoice Γ_t).verts := by
        rw [hIO_u]; exact hv_lt
      exact hu.resolve_left (fun hI => hv_not_closed (Or.inl hI))
    have hv_rs : v ∈ (unionPaths (List.ofFn P)).verts := by
      have hm : v ∈ (unionPaths (List.ofFn L)).verts ∩ (T.outerSubgraph arcChoice Γ_t).verts :=
        ⟨⟨L m, List.mem_ofFn.mpr ⟨m, rfl⟩, hvL⟩, hv_Ot⟩
      rw [hL_cot.1] at hm; exact hm.1
    rcases hv_rs with ⟨Q', hQ'_m, hvQ'⟩
    rcases List.mem_ofFn.mp hQ'_m with ⟨c, rfl⟩
    rcases List.mem_iff_getElem.mp hvQ' with ⟨q, hq, rfl⟩
    have hq_le_a10 : q ≤ a₁ ⟨0, hh⟩ c := by
      have hq_le_r := ((haV r c ⟨q, hq⟩).mp hvC).2
      dsimp only at hq_le_r
      by_cases hr0 : r.1 = 0
      · have hfin : r = ⟨0, hh⟩ := Fin.ext hr0; rw [hfin] at hq_le_r; exact hq_le_r
      · have := hrad_ord ⟨0, hh⟩ r (Fin.mk_lt_mk.mpr (by omega)) c
        have := ha01 ⟨0, hh⟩ c; omega
    exact hmatchMid_not_prefix m c q hq_le_a10 hv
  -- Step 5: Assemble the `CylGridWitness`!
  let W : CylGridWitness S.graph h p pairA pairB := {
    contact := contact
    ringArc := ringArc
    colSeg := colSeg
    matchMid := matchMid
    contact_bound := fun r c v hv => (hP_orth c).1.1.2.2.2.1 v ((hmem_contact r c v).mp hv).1
    ringArc_bound := fun r c v hv => (hN.grounded (rowIdx r)).1.2.2.2.2.1 v (hringArc_in_C r c v hv)
    colSeg_bound := fun r c v hv => (hP_orth c).1.1.2.2.2.1 v (hcolSeg_in_P r c v hv)
    matchMid_bound := fun m v hv => (hL_path m).2.2.2.1 v (hmatchMid_in_L m v hv)
    contact_conn := fun r c => by
      have hhi := hlo_hi r c
      have hlen_r := hR_len r
      apply isConnectedSet_of_listSlice (by omega) (by omega)
      intro q hq1 hq2
      have hmod : (q + 1) % (C' r).verts.length = q + 1 := Nat.mod_eq_of_lt (by omega)
      have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) q (by omega)
      simpa only [hmod] using hadj
    ringArc_bridge := fun r c hk' => by
      have hhi := hlo_hi r c
      have hlen_r := hR_len r
      let c' : Fin (2 * p) := ⟨(c.1 + 1) % (2 * p), Nat.mod_lt _ hk'⟩
      have hlast_c : (Rring r)[hi r c]'(by omega) ∈ contact r c :=
        (mem_listSlice_iff (by omega) _).mpr ⟨hi r c, hhi.1, by omega, by omega, rfl⟩
      have hfirst_c' : (Rring r)[lo r c']'(by have := hlo_hi r c'; omega) ∈ contact r c' :=
        (mem_listSlice_iff (by have := hlo_hi r c'; omega) _).mpr
          ⟨lo r c', le_refl _, by have := hlo_hi r c'; omega, by have := hlo_hi r c'; omega, rfl⟩
      dsimp only [ringArc]
      split_ifs with hc1
      · have hc'_eq : c' = ⟨c.1 + 1, hc1⟩ := Fin.ext (Nat.mod_eq_of_lt hc1)
        have hlt := hhi_lt_lo r c ⟨c.1 + 1, hc1⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hhi2 := hlo_hi r ⟨c.1 + 1, hc1⟩
        constructor
        · intro hem
          have hlen0 : lo r ⟨c.1 + 1, hc1⟩ - 1 - hi r c = 0 := by
            have := congrArg List.length hem; simpa [listSlice_length] using this
          have hstep : hi r c + 1 = lo r c' := by rw [hc'_eq]; omega
          refine ⟨(Rring r)[hi r c]'(by omega), hlast_c,
            (Rring r)[lo r c']'(by have := hlo_hi r c'; omega), hfirst_c', ?_⟩
          have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) (hi r c) (by omega)
          have hmod : (hi r c + 1) % (C' r).verts.length = lo r c' := by
            rw [hstep, Nat.mod_eq_of_lt (by have := hlo_hi r c'; omega)]
          simpa only [hmod] using hadj
        · intro hne
          have hlen_pos : 0 < lo r ⟨c.1 + 1, hc1⟩ - 1 - hi r c := by
            by_contra h0
            have h0' : lo r ⟨c.1 + 1, hc1⟩ - 1 - hi r c = 0 := by omega
            exact hne (List.eq_nil_of_length_eq_zero (by simp [listSlice_length, h0']))
          refine ⟨?_, ?_, ?_⟩
          · apply isConnectedSet_of_listSlice hlen_pos (by omega)
            intro q hq1 hq2
            have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) q (by omega)
            have hmod : (q + 1) % (C' r).verts.length = q + 1 := Nat.mod_eq_of_lt (by omega)
            simpa only [hmod] using hadj
          · refine ⟨(Rring r)[hi r c]'(by omega), hlast_c, (Rring r)[hi r c + 1]'(by omega),
              (mem_listSlice_iff (by omega) _).mpr ⟨hi r c + 1, le_refl _, by omega, by omega, rfl⟩, ?_⟩
            have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) (hi r c) (by omega)
            have hmod : (hi r c + 1) % (C' r).verts.length = hi r c + 1 := Nat.mod_eq_of_lt (by omega)
            simpa only [hmod] using hadj
          · refine ⟨(Rring r)[lo r ⟨c.1 + 1, hc1⟩ - 1]'(by omega),
              (mem_listSlice_iff (by omega) _).mpr ⟨lo r ⟨c.1 + 1, hc1⟩ - 1, by omega, by omega, by omega, rfl⟩,
              (Rring r)[lo r c']'(by have := hlo_hi r c'; omega), hfirst_c', ?_⟩
            have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r)
              (lo r ⟨c.1 + 1, hc1⟩ - 1) (by omega)
            have hmod : (lo r ⟨c.1 + 1, hc1⟩ - 1 + 1) % (C' r).verts.length = lo r c' := by
              rw [Nat.sub_add_cancel (by omega), ← hc'_eq, Nat.mod_eq_of_lt (by have := hlo_hi r c'; omega)]
            simpa only [hmod] using hadj
      · -- Wrap-around arc `c.1 = 2 * p - 1`, `c' = 0`, `lo r 0 = 0`!
        have hc'_eq : c' = ⟨0, hk⟩ := Fin.ext (by
          have : c.1 + 1 = 2 * p := by have := c.2; omega
          dsimp only [c']; rw [this, Nat.mod_self])
        have hlo_c' : lo r c' = 0 := hc'_eq ▸ hlo0 r
        constructor
        · intro hem
          have hlen0 : (Rring r).length - 1 - hi r c = 0 := by
            have := congrArg List.length hem; simpa [listSlice_length] using this
          refine ⟨(Rring r)[hi r c]'(by omega), hlast_c,
            (Rring r)[lo r c']'(by have := hlo_hi r c'; omega), hfirst_c', ?_⟩
          have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) (hi r c) (by omega)
          have hmod : (hi r c + 1) % (C' r).verts.length = lo r c' := by
            have : hi r c + 1 = (C' r).verts.length := by omega
            rw [this, Nat.mod_self, hlo_c']
          simpa only [hmod] using hadj
        · intro hne
          have hlen_pos : 0 < (Rring r).length - 1 - hi r c := by
            by_contra h0
            have h0' : (Rring r).length - 1 - hi r c = 0 := by omega
            exact hne (List.eq_nil_of_length_eq_zero (by simp [listSlice_length, h0']))
          refine ⟨?_, ?_, ?_⟩
          · apply isConnectedSet_of_listSlice hlen_pos (by omega)
            intro q hq1 hq2
            have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) q (by omega)
            have hmod : (q + 1) % (C' r).verts.length = q + 1 := Nat.mod_eq_of_lt (by omega)
            simpa only [hmod] using hadj
          · refine ⟨(Rring r)[hi r c]'(by omega), hlast_c, (Rring r)[hi r c + 1]'(by omega),
              (mem_listSlice_iff (by omega) _).mpr ⟨hi r c + 1, le_refl _, by omega, by omega, rfl⟩, ?_⟩
            have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r) (hi r c) (by omega)
            have hmod : (hi r c + 1) % (C' r).verts.length = hi r c + 1 := Nat.mod_eq_of_lt (by omega)
            simpa only [hmod] using hadj
          · refine ⟨(Rring r)[(Rring r).length - 1]'(by omega),
              (mem_listSlice_iff (by omega) _).mpr ⟨(Rring r).length - 1, by omega, by omega, by omega, rfl⟩,
              (Rring r)[lo r c']'(by have := hlo_hi r c'; omega), hfirst_c', ?_⟩
            have hadj := cycle_rotate_consecutive_adj (hC'_cyc r) (hR_len_ge2 r) (rot r)
              ((C' r).verts.length - 1) (by omega)
            have hmod : ((C' r).verts.length - 1 + 1) % (C' r).verts.length = lo r c' := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self, hlo_c']
            have hge1 : (Rring r)[(Rring r).length - 1]'(by omega) =
                (Rring r)[(C' r).verts.length - 1]'(by omega) := by congr 1; rw [hlen_r]
            rw [hge1]; simpa only [hmod] using hadj
    colSeg_bridge := fun r c => by
      have hord := hrad_ord ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
      have h01 := ha01 ⟨r.1, by omega⟩ c; have h1lt := ha1lt ⟨r.1, by omega⟩ c
      have h01_1 := ha01 ⟨r.1 + 1, by omega⟩ c; have h1lt_1 := ha1lt ⟨r.1 + 1, by omega⟩ c
      have ha0_in : (P c).verts[a₀ ⟨r.1, by omega⟩ c]'(by omega) ∈ contact ⟨r.1, by omega⟩ c :=
        (hmem_contact ⟨r.1, by omega⟩ c _).mpr
          ⟨List.getElem_mem _, (haV ⟨r.1, by omega⟩ c ⟨a₀ ⟨r.1, by omega⟩ c, by omega⟩).mpr ⟨le_refl _, h01⟩⟩
      have ha1_in : (P c).verts[a₁ ⟨r.1 + 1, by omega⟩ c]'h1lt_1 ∈ contact ⟨r.1 + 1, by omega⟩ c :=
        (hmem_contact ⟨r.1 + 1, by omega⟩ c _).mpr
          ⟨List.getElem_mem _, (haV ⟨r.1 + 1, by omega⟩ c ⟨a₁ ⟨r.1 + 1, by omega⟩ c, h1lt_1⟩).mpr ⟨h01_1, le_refl _⟩⟩
      constructor
      · intro hem
        have hlen0 : a₀ ⟨r.1, by omega⟩ c - 1 - a₁ ⟨r.1 + 1, by omega⟩ c = 0 := by
          have := congrArg List.length hem; simpa [colSeg, listSlice_length] using this
        refine ⟨(P c).verts[a₀ ⟨r.1, by omega⟩ c]'(by omega), ha0_in,
          (P c).verts[a₁ ⟨r.1 + 1, by omega⟩ c]'h1lt_1, ha1_in, ?_⟩
        have hadj := path_consecutive_adj (hP_orth c).1.1 (a₁ ⟨r.1 + 1, by omega⟩ c) (by omega)
        have hge : (P c).verts[a₁ ⟨r.1 + 1, by omega⟩ c + 1]'(by omega) =
            (P c).verts[a₀ ⟨r.1, by omega⟩ c]'(by omega) := by congr 1; omega
        rw [hge] at hadj; exact hadj.symm
      · intro hne
        have hlen_pos : 0 < a₀ ⟨r.1, by omega⟩ c - 1 - a₁ ⟨r.1 + 1, by omega⟩ c := by
          by_contra h0
          have h0' : a₀ ⟨r.1, by omega⟩ c - 1 - a₁ ⟨r.1 + 1, by omega⟩ c = 0 := by omega
          exact hne (List.eq_nil_of_length_eq_zero (by dsimp only [colSeg]; rw [listSlice_length]; exact h0'))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [colSeg]
          apply isConnectedSet_of_listSlice hlen_pos (by omega)
          intro q hq1 hq2
          exact path_consecutive_adj (hP_orth c).1.1 q (by omega)
        · refine ⟨(P c).verts[a₀ ⟨r.1, by omega⟩ c]'(by omega), ha0_in,
            (P c).verts[a₀ ⟨r.1, by omega⟩ c - 1]'(by omega),
            (hmem_colSeg_idx r c _).mpr ⟨a₀ ⟨r.1, by omega⟩ c - 1, by omega, by omega, by omega, rfl⟩, ?_⟩
          have hadj := path_consecutive_adj (hP_orth c).1.1 (a₀ ⟨r.1, by omega⟩ c - 1) (by omega)
          have hge : (P c).verts[a₀ ⟨r.1, by omega⟩ c - 1 + 1]'(by omega) =
              (P c).verts[a₀ ⟨r.1, by omega⟩ c]'(by omega) := by congr 1; omega
          rw [hge] at hadj; exact hadj.symm
        · refine ⟨(P c).verts[a₁ ⟨r.1 + 1, by omega⟩ c + 1]'(by omega),
            (hmem_colSeg_idx r c _).mpr ⟨a₁ ⟨r.1 + 1, by omega⟩ c + 1, by omega, by omega, by omega, rfl⟩,
            (P c).verts[a₁ ⟨r.1 + 1, by omega⟩ c]'h1lt_1, ha1_in, ?_⟩
          exact (path_consecutive_adj (hP_orth c).1.1 (a₁ ⟨r.1 + 1, by omega⟩ c) (by omega)).symm
    matchMid_bridge := fun hh' m => by
      have hm_ord := hmid_order m
      obtain ⟨hfa, hfb, _⟩ := hforce m
      obtain ⟨hqa_lt, hqa_eq⟩ := hfa (a₁ ⟨0, hh⟩ (pairA m)) (le_of_lt (ha10_lt_a0t (pairA m)))
      obtain ⟨hqb_lt, hqb_eq⟩ := hfb (a₁ ⟨0, hh⟩ (pairB m)) (le_of_lt (ha10_lt_a0t (pairB m)))
      have ha_in : (P (pairA m)).verts[a₁ ⟨0, hh⟩ (pairA m)]'(ha1lt ⟨0, hh⟩ (pairA m)) ∈
          contact ⟨0, hh'⟩ (pairA m) :=
        (hmem_contact ⟨0, hh⟩ (pairA m) _).mpr
          ⟨List.getElem_mem _, (haV ⟨0, hh⟩ (pairA m) ⟨a₁ ⟨0, hh⟩ (pairA m), ha1lt ⟨0, hh⟩ (pairA m)⟩).mpr
            ⟨ha01 ⟨0, hh⟩ (pairA m), le_refl _⟩⟩
      have hb_in : (P (pairB m)).verts[a₁ ⟨0, hh⟩ (pairB m)]'(ha1lt ⟨0, hh⟩ (pairB m)) ∈
          contact ⟨0, hh'⟩ (pairB m) :=
        (hmem_contact ⟨0, hh⟩ (pairB m) _).mpr
          ⟨List.getElem_mem _, (haV ⟨0, hh⟩ (pairB m) ⟨a₁ ⟨0, hh⟩ (pairB m), ha1lt ⟨0, hh⟩ (pairB m)⟩).mpr
            ⟨ha01 ⟨0, hh⟩ (pairB m), le_refl _⟩⟩
      constructor
      · intro hem
        have hlen0 : (L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1 - a₁ ⟨0, hh⟩ (pairA m) = 0 := by
          have := congrArg List.length hem; simpa [matchMid, listSlice_length] using this
        refine ⟨(P (pairA m)).verts[a₁ ⟨0, hh⟩ (pairA m)]'(ha1lt ⟨0, hh⟩ (pairA m)), ha_in,
          (P (pairB m)).verts[a₁ ⟨0, hh⟩ (pairB m)]'(ha1lt ⟨0, hh⟩ (pairB m)), hb_in, ?_⟩
        rw [← hqa_eq, ← hqb_eq]
        have hadj := path_consecutive_adj (hL_path m) (a₁ ⟨0, hh⟩ (pairA m)) (by omega)
        have hge : (L m).verts[a₁ ⟨0, hh⟩ (pairA m) + 1]'(by omega) =
            (L m).verts[(L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m)]'(by omega) := by congr 1; omega
        rwa [hge] at hadj
      · intro hne
        have hlen_pos : 0 < (L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1 - a₁ ⟨0, hh⟩ (pairA m) := by
          by_contra h0
          have h0' : (L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1 - a₁ ⟨0, hh⟩ (pairA m) = 0 := by omega
          exact hne (List.eq_nil_of_length_eq_zero (by dsimp only [matchMid]; rw [listSlice_length]; exact h0'))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [matchMid]
          apply isConnectedSet_of_listSlice hlen_pos (by omega)
          intro q hq1 hq2
          exact path_consecutive_adj (hL_path m) q (by omega)
        · refine ⟨(P (pairA m)).verts[a₁ ⟨0, hh⟩ (pairA m)]'(ha1lt ⟨0, hh⟩ (pairA m)), ha_in,
            (L m).verts[a₁ ⟨0, hh⟩ (pairA m) + 1]'(by omega),
            (hmem_matchMid_idx m _).mpr ⟨a₁ ⟨0, hh⟩ (pairA m) + 1, by omega, by omega, by omega, rfl⟩, ?_⟩
          rw [← hqa_eq]
          exact path_consecutive_adj (hL_path m) (a₁ ⟨0, hh⟩ (pairA m)) (by omega)
        · refine ⟨(L m).verts[(L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1]'(by omega),
            (hmem_matchMid_idx m _).mpr ⟨(L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1, by omega, by omega, by omega, rfl⟩,
            (P (pairB m)).verts[a₁ ⟨0, hh⟩ (pairB m)]'(ha1lt ⟨0, hh⟩ (pairB m)), hb_in, ?_⟩
          rw [← hqb_eq]
          have hadj := path_consecutive_adj (hL_path m) ((L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1) (by omega)
          have hge : (L m).verts[(L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m) - 1 + 1]'(by omega) =
              (L m).verts[(L m).verts.length - 1 - a₁ ⟨0, hh⟩ (pairB m)]'(by omega) := by congr 1; omega
          rwa [hge] at hadj
    disj_cc := fun r₁ c₁ r₂ c₂ hne => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      have h1 := (hmem_contact r₁ c₁ v).mp hv1
      have h2 := (hmem_contact r₂ c₂ v).mp hv2
      rcases hne with hr | hc
      · exact Set.disjoint_left.mp (hN.disjoint (rowIdx r₁) (rowIdx r₂)
          (fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [rowIdx] at this; omega)))) h1.2 h2.2
      · exact Set.disjoint_left.mp (hP_disj c₁ c₂ hc) h1.1 h2.1
    disj_rr := fun r₁ c₁ r₂ c₂ hne => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      rcases hne with hr | hc
      · exact Set.disjoint_left.mp (hN.disjoint (rowIdx r₁) (rowIdx r₂)
          (fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [rowIdx] at this; omega))))
          (hringArc_in_C r₁ c₁ v hv1) (hringArc_in_C r₂ c₂ v hv2)
      · by_cases hr : r₁ = r₂
        · subst hr
          rcases (hmem_ringArc_idx r₁ c₁ v).mp hv1 with ⟨q₁, hq1a, hq1b, hq1l, hq1eq⟩
          rcases (hmem_ringArc_idx r₁ c₂ v).mp hv2 with ⟨q₂, hq2a, hq2b, hq2l, hq2eq⟩
          have hqq : q₁ = q₂ := (List.Nodup.getElem_inj_iff (hR_nd r₁)).mp (hq1eq.trans hq2eq.symm)
          subst hqq
          rcases lt_or_gt_of_ne hc with hlt | hgt
          · have hc1 : c₁.1 + 1 < 2 * p := by have := c₂.2; omega
            simp only [hc1, ↓reduceDIte] at hq1b
            by_cases heq : c₂.1 = c₁.1 + 1
            · have hfin : c₂ = ⟨c₁.1 + 1, hc1⟩ := Fin.ext heq
              have := hlo_hi r₁ c₂; rw [hfin] at this hq2a; omega
            · have := hhi_lt_lo r₁ ⟨c₁.1 + 1, hc1⟩ c₂ (Fin.mk_lt_mk.mpr (by omega))
              have := hlo_hi r₁ ⟨c₁.1 + 1, hc1⟩; have := hlo_hi r₁ c₂; omega
          · have hc2 : c₂.1 + 1 < 2 * p := by have := c₁.2; omega
            simp only [hc2, ↓reduceDIte] at hq2b
            by_cases heq : c₁.1 = c₂.1 + 1
            · have hfin : c₁ = ⟨c₂.1 + 1, hc2⟩ := Fin.ext heq
              have := hlo_hi r₁ c₁; rw [hfin] at this hq1a; omega
            · have := hhi_lt_lo r₁ ⟨c₂.1 + 1, hc2⟩ c₁ (Fin.mk_lt_mk.mpr (by omega))
              have := hlo_hi r₁ ⟨c₂.1 + 1, hc2⟩; have := hlo_hi r₁ c₁; omega
        · exact Set.disjoint_left.mp (hN.disjoint (rowIdx r₁) (rowIdx r₂)
            (fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [rowIdx] at this; omega))))
            (hringArc_in_C r₁ c₁ v hv1) (hringArc_in_C r₂ c₂ v hv2)
    disj_ss := fun r₁ c₁ r₂ c₂ hne => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      by_cases hc : c₁ = c₂
      · subst hc
        have hr : r₁ ≠ r₂ := hne.resolve_right (fun h => h rfl)
        rcases (hmem_colSeg_idx r₁ c₁ v).mp hv1 with ⟨q₁, hq1a, hq1b, hq1l, hq1eq⟩
        rcases (hmem_colSeg_idx r₂ c₁ v).mp hv2 with ⟨q₂, hq2a, hq2b, hq2l, hq2eq⟩
        have hqq : q₁ = q₂ := (List.Nodup.getElem_inj_iff (hP_orth c₁).1.1.2.1).mp (hq1eq.trans hq2eq.symm)
        subst hqq
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · by_cases heq : r₂.1 = r₁.1 + 1
          · have hfin : (⟨r₂.1, by omega⟩ : Fin h) = ⟨r₁.1 + 1, by omega⟩ := Fin.ext heq
            have := ha01 ⟨r₁.1 + 1, by omega⟩ c₁
            rw [hfin] at hq2b; omega
          · have := hrad_ord ⟨r₁.1 + 1, by omega⟩ ⟨r₂.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c₁
            have := ha01 ⟨r₁.1 + 1, by omega⟩ c₁; have := ha01 ⟨r₂.1, by omega⟩ c₁; omega
        · by_cases heq : r₁.1 = r₂.1 + 1
          · have hfin : (⟨r₁.1, by omega⟩ : Fin h) = ⟨r₂.1 + 1, by omega⟩ := Fin.ext heq
            have := ha01 ⟨r₂.1 + 1, by omega⟩ c₁
            rw [hfin] at hq1b; omega
          · have := hrad_ord ⟨r₂.1 + 1, by omega⟩ ⟨r₁.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c₁
            have := ha01 ⟨r₂.1 + 1, by omega⟩ c₁; have := ha01 ⟨r₁.1, by omega⟩ c₁; omega
      · exact Set.disjoint_left.mp (hP_disj c₁ c₂ hc) (hcolSeg_in_P r₁ c₁ v hv1) (hcolSeg_in_P r₂ c₂ v hv2)
    disj_mm := fun m₁ m₂ hne => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact Set.disjoint_left.mp (hL_disj m₁ m₂ hne) (hmatchMid_in_L m₁ v hv1) (hmatchMid_in_L m₂ v hv2)
    disj_cr := fun r₁ c₁ r₂ c₂ => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact hringArc_not_P r₂ c₂ c₁ v hv2 ((hmem_contact r₁ c₁ v).mp hv1).1
    disj_cs := fun r₁ c₁ r₂ c₂ => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact hcolSeg_not_C r₂ c₂ r₁ v hv2 ((hmem_contact r₁ c₁ v).mp hv1).2
    disj_cm := fun r c m => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact hmatchMid_not_ring m r v hv2 ((hmem_contact r c v).mp hv1).2
    disj_rs := fun r₁ c₁ r₂ c₂ => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact hcolSeg_not_C r₂ c₂ r₁ v hv2 (hringArc_in_C r₁ c₁ v hv1)
    disj_rm := fun r c m => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      exact hmatchMid_not_ring m r v hv2 (hringArc_in_C r c v hv1)
    disj_sm := fun r c m => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      rcases (hmem_colSeg_idx r c v).mp hv1 with ⟨q, _, hq2, hql, rfl⟩
      have hq_le : q ≤ a₁ ⟨0, hh⟩ c := by
        by_cases hr0 : r.1 = 0
        · have hfin : (⟨r.1, by omega⟩ : Fin h) = ⟨0, hh⟩ := Fin.ext hr0
          rw [hfin] at hq2
          have := ha01 ⟨0, hh⟩ c; omega
        · have := hrad_ord ⟨0, hh⟩ ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) c
          have := ha01 ⟨0, hh⟩ c; have := ha01 ⟨r.1, by omega⟩ c; omega
      exact hmatchMid_not_prefix m c q hq_le hv2
  }
  obtain ⟨M, hM_mod, hM_sub⟩ := W.exists_minorModel hh hp hpairA_inj
  exact ⟨W, hmem_contact, hringArc_in_C, hcolSeg_in_P, hmatchMid_in_L, M, hM_mod, hM_sub⟩

end TracedMap

end

end MinorDecomp
