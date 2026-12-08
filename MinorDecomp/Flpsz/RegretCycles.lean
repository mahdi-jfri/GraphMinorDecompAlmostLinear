/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.RegretDefs
import MinorDecomp.Wram.FastArithHook

/-!
# `[FLPSZ]` Regret Cycles, Claim 11.1 (Laminarity), and Claim 11.2 (Non-Hitting Crossings)

This file develops the geometric machinery for `[FLPSZ, Lemma 11.4]`,
unified across all 8 `(side, y)` combinations:
- Column/frame coordinate helpers (`regretFrameCol`, `regretBndCol`, `regretOppCol`,
  `regretStepFrame`, `regretStepCol`, `regretGoesRight`).
- Pure plane-graph tree-cycle laminarity (`PlaneGraph.tree_regret_cycles_laminar`),
  yielding **Claim 11.1** (`FlpszInstance.claim_11_1_laminar`).
- Cycle construction `FlpszInstance.exists_regret_cycle` from a spanning tree `T` of the boundary
  column `regretBndCol` and any regret segment `seg ∈ I.regretSegs W ℓ d₁ d₂ side y M'`,
  including `not_inClosedInner` on `W.ambient.cell 0 0` and on the entire opposite column `c_opp`.
- **Claim 11.2** (`FlpszInstance.claim_11_2_nonhit`): any vertex of `M'.realization.verts` lying
  in `InStrictInner C` and on an intermediate column `regretStepCol i` belongs to the interior of
  some strictly nested regret `seg' ≠ seg` in `I.regretSegs W ℓ d₁ d₂ side y M'`.
-/

namespace MinorDecomp

/-! ## Part 1: Unified 8-Case Column/Frame Geometry -/

@[expose] public section

/-- Column index of `Frame[t]` in quadrant `y` of a `2q`-workspace (0-indexed). -/
def regretFrameCol (q : ℕ) (y : Workspace.Quadrant) (t : ℕ) : ℕ :=
  match y with
  | .upLeft | .downLeft => q - 1 - t
  | .upRight | .downRight => q + t

/-- Boundary column `c_bnd` of `(ℓ, d₁)`-`side` regrets in quadrant `y`. -/
def regretBndCol (q ℓ d₁ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant) : ℕ :=
  regretFrameCol q y (match side with | .exterior => ℓ + d₁ | .interior => ℓ - d₁)

/-- Opposite boundary column `c_opp` of `(ℓ, d₁)`-`side` segments in quadrant `y`. -/
def regretOppCol (q ℓ d₁ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant) : ℕ :=
  regretFrameCol q y (match side with | .exterior => ℓ - d₁ | .interior => ℓ + d₁)

/-- Frame index of the `i`-th intermediate column moving from `Frame[ℓ ± d₂]` inward toward
`Frame[ℓ ± d₃]`. -/
def regretStepFrame (ℓ d₂ : ℕ) (side : Workspace.SegmentSide) (i : ℕ) : ℕ :=
  match side with
  | .exterior => ℓ + d₂ - i
  | .interior => ℓ - d₂ + i

/-- Column index of the `i`-th intermediate column `P_{c(i)}`. -/
def regretStepCol (q ℓ d₂ : ℕ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant) (i : ℕ) : ℕ :=
  regretFrameCol q y (regretStepFrame ℓ d₂ side i)

/-- `true` when `c_bnd < c(1) < c(2) < … < c_opp`, `false` when `c_opp < … < c(2) < c(1) < c_bnd`. -/
def regretGoesRight (side : Workspace.SegmentSide) (y : Workspace.Quadrant) : Bool :=
  match side, y with
  | .exterior, .upLeft | .exterior, .downLeft
  | .interior, .upRight | .interior, .downRight => true
  | .interior, .upLeft | .interior, .downLeft
  | .exterior, .upRight | .exterior, .downRight => false

/-- All vertices in interior rows (`1 ≤ r < q - 1`) of column `c` of a `q`-workspace. -/
def colVerts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (c : Fin q) : Finset ℕ :=
  ((Finset.univ : Finset (Fin q)).filter fun r => 1 ≤ r.1 ∧ r.1 + 1 < q).biUnion fun r => W.cell r c

end

public theorem mem_colVerts_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (c : Fin q) (v : ℕ) :
    v ∈ colVerts W c ↔ ∃ r : Fin q, 1 ≤ r.1 ∧ r.1 + 1 < q ∧ v ∈ W.cell r c := by
  simp [colVerts, and_assoc]

public theorem regretBndCol_lt {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant) :
    regretBndCol q ℓ d₁ side y < 2 * q := by
  cases side <;> cases y <;> dsimp only [regretBndCol, regretFrameCol] <;> omega

public theorem regretOppCol_lt {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant) :
    regretOppCol q ℓ d₁ side y < 2 * q := by
  cases side <;> cases y <;> dsimp only [regretOppCol, regretFrameCol] <;> omega

public theorem regretStepFrame_in_band {ℓ d₂ i : ℕ} (hd₂ℓ : d₂ < ℓ) (hi1 : 1 ≤ i) (hi2 : i < 2 * d₂)
    (side : Workspace.SegmentSide) :
    ℓ - d₂ < regretStepFrame ℓ d₂ side i ∧ regretStepFrame ℓ d₂ side i < ℓ + d₂ := by
  cases side <;> dsimp only [regretStepFrame] <;> omega

public theorem regretCol_order_right {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q)
    (_hd₁ℓ : d₁ < ℓ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    (hgr : regretGoesRight side y = true) :
    (∀ t₁ t₂ : ℕ, ℓ - d₁ ≤ t₁ → t₁ ≤ ℓ + d₁ → ℓ - d₁ ≤ t₂ → t₂ ≤ ℓ + d₁ →
      (match side with | .exterior => t₂ < t₁ | .interior => t₁ < t₂) →
      regretFrameCol q y t₁ < regretFrameCol q y t₂) ∧
    (∀ t : ℕ, ℓ - d₁ < t → t < ℓ + d₁ →
      regretBndCol q ℓ d₁ side y < regretFrameCol q y t ∧
      regretFrameCol q y t < regretOppCol q ℓ d₁ side y) := by
  cases side <;> cases y <;>
    simp only [regretGoesRight, regretBndCol, regretOppCol, regretFrameCol] at hgr ⊢ <;>
    try exact absurd hgr (by decide)
  all_goals exact ⟨fun t₁ t₂ _ _ _ _ ht => by omega, fun t _ _ => by omega⟩

public theorem regretCol_order_left {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q)
    (_hd₁ℓ : d₁ < ℓ) (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    (hgr : regretGoesRight side y = false) :
    (∀ t₁ t₂ : ℕ, ℓ - d₁ ≤ t₁ → t₁ ≤ ℓ + d₁ → ℓ - d₁ ≤ t₂ → t₂ ≤ ℓ + d₁ →
      (match side with | .exterior => t₂ < t₁ | .interior => t₁ < t₂) →
      regretFrameCol q y t₂ < regretFrameCol q y t₁) ∧
    (∀ t : ℕ, ℓ - d₁ < t → t < ℓ + d₁ →
      regretOppCol q ℓ d₁ side y < regretFrameCol q y t ∧
      regretFrameCol q y t < regretBndCol q ℓ d₁ side y) := by
  cases side <;> cases y <;>
    simp only [regretGoesRight, regretBndCol, regretOppCol, regretFrameCol] at hgr ⊢ <;>
    try exact absurd hgr (by decide)
  all_goals exact ⟨fun t₁ t₂ _ _ _ _ ht => by omega, fun t _ _ => by omega⟩

/-- In vacant rows of quadrant `y`, a cell `(r, c)` lies in `Frame[t]` (`ℓ - d₁ ≤ t ≤ ℓ + d₁`)
iff `c.1 = regretFrameCol q y t`. -/
public theorem mem_frameVerts_iff_col_of_vacant {Γ : PlaneGraph} {q : ℕ}
    (W : Workspace Γ (2 * q)) {ℓ d₁ α t : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₁α : d₁ + α < ℓ) (ht1 : ℓ - d₁ ≤ t) (ht2 : t ≤ ℓ + d₁)
    (y : Workspace.Quadrant) {r c : Fin (2 * q)}
    (hqy : Workspace.inQuadrant q y r c) (hvr : Workspace.vacantRow q ℓ d₁ α r)
    {v : ℕ} (hv : v ∈ W.cell r c) :
    v ∈ W.frameVerts t ↔ c.1 = regretFrameCol q y t := by
  constructor
  · intro hvt
    rcases (W.mem_frameVerts_iff t v).mp hvt with ⟨r', c', hfr', hvc'⟩
    have heq : (r', c') = (r, c) := by
      by_contra hne
      exact Finset.disjoint_left.mp (W.cell_disj r' c' r c hne) hvc' hv
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hcol := frame_col_of_vacantRow ht1 ht2 hℓd₁ hd₁α hfr' hvr
    cases y <;> dsimp only [Workspace.inQuadrant, regretFrameCol] at hqy ⊢ <;> omega
  · intro hceq
    refine (W.mem_frameVerts_iff t v).mpr ⟨r, c, ⟨by omega, ?_⟩, hv⟩
    cases y <;> dsimp only [Workspace.inQuadrant, regretFrameCol] at hqy hceq <;>
      dsimp only [Workspace.vacantRow] at hvr
    · right; right; left; exact ⟨hceq, by omega, by omega⟩
    · right; right; right; exact ⟨hceq, by omega, by omega⟩
    · right; right; left; exact ⟨hceq, by omega, by omega⟩
    · right; right; right; exact ⟨hceq, by omega, by omega⟩

/-! ## Part 2: Cycle from Two Internally Disjoint Paths -/

private theorem walk_support_zero {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases w <;> rfl

private theorem walk_len_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : 1 ≤ w.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

private theorem walk_step_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (i : ℕ) (hi : i < w.length) :
    G.Adj (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons x y z hxy rest ih =>
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero rest]; exact hxy
    | succ i' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih i' (by simp at hi; omega)

private theorem walk_edge_to_idx {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ (m : ℕ) (hm : m < w.length),
      e = s(w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
            w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w with
  | nil => simp at he
  | @cons x y z hxy rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | htail
    · refine ⟨0, by simp, ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero rest]
    · obtain ⟨m, hm, rfl⟩ := ih htail
      refine ⟨m + 1, by simp; omega, ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]

/-- Helper: cyclic vertex list formed by two simple paths `p₁ : Walk a b` and `p₂ : Walk b a`
meeting only at `a ≠ b` with total length `≥ 3`. -/
public theorem PlaneGraph.isVertexCycle_of_two_paths {Γ : PlaneGraph} {a b : ℕ}
    (p₁ : Γ.adj.Walk a b) (p₂ : Γ.adj.Walk b a)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hne : a ≠ b)
    (hdisj : ∀ x ∈ p₁.support.tail.dropLast, x ∉ p₂.support)
    (hlen3 : 3 ≤ p₁.length + p₂.length) :
    let L := p₁.support.dropLast ++ p₂.support.dropLast
    Γ.IsVertexCycle L ∧
    (∀ v, v ∈ L ↔ v ∈ p₁.support ∨ v ∈ p₂.support) ∧
    (∀ e, vCycleHasEdge L e ↔ e ∈ p₁.edges ∨ e ∈ p₂.edges) := by
  have hdl_len : ∀ {u v : ℕ} (w : Γ.adj.Walk u v), w.support.dropLast.length = w.length := by
    intro u v w; rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hdl_get : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (i : ℕ) (hi : i < w.length),
      w.support.dropLast[i]'(by rw [hdl_len]; exact hi) =
        w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) := fun w i hi =>
    List.getElem_dropLast (by rw [hdl_len]; exact hi)
  have h0_get : ∀ {u v : ℕ} (w : Γ.adj.Walk u v),
      w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := fun w => walk_support_zero w
  have hlast_get : ∀ {u v : ℕ} (w : Γ.adj.Walk u v),
      w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
    intro u v w
    have h := SimpleGraph.Walk.getLast_support w
    rw [List.getLast_eq_getElem] at h
    simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using h
  have hstep_adj : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (i : ℕ) (hi : i < w.length),
      Γ.adj.Adj (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))
                (w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := fun w i hi =>
    walk_step_adj w i hi
  have hedge_iff : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (e : Sym2 ℕ),
      e ∈ w.edges ↔ ∃ (i : ℕ) (hi : i < w.length),
        e = s(w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega),
              w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro u v w e
    induction w with
    | nil => simp
    | @cons x y z hxy rest ih =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · refine ⟨0, by simp, ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [h0_get rest]
        · refine ⟨i + 1, by simp; omega, ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      · rintro ⟨i, hi, heq⟩
        cases i with
        | zero =>
          left
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ] at heq
          rw [h0_get rest] at heq; exact heq
        | succ i' =>
          right
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ] at heq
          exact ⟨i', by simp at hi; omega, heq⟩
  have hp₁_pos : 1 ≤ p₁.length := by cases p₁ with | nil => exact absurd rfl hne | cons _ _ => simp
  have hp₂_pos : 1 ≤ p₂.length := by cases p₂ with | nil => exact absurd rfl hne.symm | cons _ _ => simp
  set L := p₁.support.dropLast ++ p₂.support.dropLast
  have hLlen : L.length = p₁.length + p₂.length := by simp [L, hdl_len]
  have hmem_L : ∀ v, v ∈ L ↔ v ∈ p₁.support ∨ v ∈ p₂.support := by
    intro v
    simp only [L, List.mem_append]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (List.dropLast_subset _ h1)
      · exact Or.inr (List.dropLast_subset _ h2)
    · rintro (h1 | h2)
      · have hcat := List.dropLast_append_getLast p₁.support_ne_nil
        rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1' | hvb
        · exact Or.inl h1'
        · right
          have h0 : p₂.support.dropLast[0]'(by rw [hdl_len]; omega) = b := by
            rw [hdl_get p₂ 0 (by omega), h0_get p₂]
          exact (hvb.trans h0.symm) ▸
            List.getElem_mem (l := p₂.support.dropLast) (n := 0) (by rw [hdl_len]; omega)
      · have hcat := List.dropLast_append_getLast p₂.support_ne_nil
        rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at h2
        rcases h2 with h2' | hva
        · exact Or.inr h2'
        · left
          have h0 : p₁.support.dropLast[0]'(by rw [hdl_len]; omega) = a := by
            rw [hdl_get p₁ 0 (by omega), h0_get p₁]
          exact (hva.trans h0.symm) ▸
            List.getElem_mem (l := p₁.support.dropLast) (n := 0) (by rw [hdl_len]; omega)
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp₁.support_nodup.sublist (List.dropLast_sublist _),
      hp₂.support_nodup.sublist (List.dropLast_sublist _), ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    have hxa : x ≠ a := by
      intro hxa'
      have hnd2 := hp₂.support_nodup
      rw [← List.dropLast_append_getLast p₂.support_ne_nil, SimpleGraph.Walk.getLast_support,
        List.nodup_append] at hnd2
      exact hnd2.2.2 x hy2 a (List.mem_singleton_self _) hxa'
    have hx_int : x ∈ p₁.support.tail.dropLast := by
      cases p₁ with
      | nil => simp at hx1
      | cons _ rest =>
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil,
          List.mem_cons] at hx1
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact hx1.resolve_left hxa
    exact hdisj x hx_int (List.dropLast_subset _ hy2)
  have hget_L : ∀ (i : ℕ) (hi : i < L.length),
      L[i]'hi = if h1 : i < p₁.length then
        p₁.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega)
      else
        p₂.support[i - p₁.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro i hi
    by_cases h1 : i < p₁.length
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact (List.getElem_append_left (by rw [hdl_len]; exact h1)).trans (hdl_get p₁ i h1)
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      refine (List.getElem_append_right (by rw [hdl_len]; omega)).trans ?_
      have hidx : i - p₁.support.dropLast.length = i - p₁.length := by rw [hdl_len]
      simpa only [hidx] using hdl_get p₂ (i - p₁.length) (by omega)
  have hnext_L : ∀ (i : ℕ) (hi : i < L.length),
      (∃ (_ : i < p₁.length),
        L[i]'hi = p₁.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          p₁.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∨
      (∃ (_ : p₁.length ≤ i),
        L[i]'hi = p₂.support[i - p₁.length]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          p₂.support[i - p₁.length + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro i hi
    by_cases h1 : i < p₁.length
    · left
      refine ⟨h1, by rw [hget_L i hi, dite_eq_left_of_eq_true (eq_true h1)], ?_⟩
      have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hget1 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'(by omega) := by
        congr 1
      rw [hget1, hget_L (i + 1) (by omega)]
      by_cases h1' : i + 1 < p₁.length
      · rw [dite_eq_left_of_eq_true (eq_true h1')]
      · rw [dite_eq_right_of_eq_false (eq_false h1')]
        have hi1 : i + 1 = p₁.length := by omega
        have hsub0 : i + 1 - p₁.length = 0 := by omega
        have hL_p1 : p₁.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
          simpa only [hi1] using hlast_get p₁
        have h0_p2 : p₂.support[i + 1 - p₁.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
          simpa only [hsub0] using h0_get p₂
        rw [h0_p2, hL_p1]
    · right
      refine ⟨by omega, by rw [hget_L i hi, dite_eq_right_of_eq_false (eq_false h1)], ?_⟩
      by_cases hlast : i + 1 < L.length
      · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlast
        have hget1 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlast := by congr 1
        rw [hget1, hget_L (i + 1) hlast, dite_eq_right_of_eq_false (eq_false (by omega))]
        congr 1; omega
      · have hmod : (i + 1) % L.length = 0 := by
          have : i + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        have hget1 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
        rw [hget1, hget_L 0 (by omega), dite_eq_left_of_eq_true (eq_true (by omega)), h0_get p₁]
        have hi2 : i - p₁.length + 1 = p₂.length := by omega
        simpa only [hi2] using (hlast_get p₂).symm
  refine ⟨⟨by omega, hL_nodup, fun i hi => ?_⟩, hmem_L, fun e => ?_⟩
  · rcases hnext_L i hi with ⟨hi1, hcur, hnxt⟩ | ⟨hi2, hcur, hnxt⟩
    · rw [hcur, hnxt]; exact hstep_adj p₁ i hi1
    · rw [hcur, hnxt]; exact hstep_adj p₂ (i - p₁.length) (by omega)
  · rw [hedge_iff p₁ e, hedge_iff p₂ e]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hnext_L i hi with ⟨hi1, hcur, hnxt⟩ | ⟨hi2, hcur, hnxt⟩
      · left; exact ⟨i, hi1, by rw [hcur, hnxt]⟩
      · right; exact ⟨i - p₁.length, by omega, by rw [hcur, hnxt]⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨j, by omega, ?_⟩
        rcases hnext_L j (by omega) with ⟨_, hcur, hnxt⟩ | ⟨hge, _, _⟩
        · rw [hcur, hnxt]
        · omega
      · refine ⟨p₁.length + j, by omega, ?_⟩
        rcases hnext_L (p₁.length + j) (by omega) with ⟨hlt, _, _⟩ | ⟨_, hcur, hnxt⟩
        · omega
        · rw [hcur, hnxt]
          have hsub : p₁.length + j - p₁.length = j := by omega
          simp only [hsub]

/-! ## Part 3: Pure Plane-Graph Tree-Regret Cycle Laminarity (Claim 11.1 Core) -/

private theorem walk_verts_sub_T {T : FinSimpleGraph} {u v : ℕ}
    (p : T.adj.Walk u v) (hu : u ∈ T.verts) : ∀ z ∈ p.support, z ∈ T.verts := by
  induction p with
  | nil =>
    intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]
  | @cons a b c hab rest ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (T.adj_verts a b hab).2 z hz

/-- Helper: if `s(a, b)` is an edge of an acyclic graph `T` and both `a, b` lie on a simple path
`p₀` in `T`, then `s(a, b) ∈ p₀.edges`. -/
private theorem tree_edge_mem_path_of_ends {T : FinSimpleGraph}
    (hacyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q)
    {s₀ t₀ a b : ℕ} (p₀ : T.adj.Walk s₀ t₀) (hp₀ : p₀.IsPath)
    (hab : T.adj.Adj a b) (ha : a ∈ p₀.support) (hb : b ∈ p₀.support) :
    s(a, b) ∈ p₀.edges := by
  obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.mp hb
  have hlen : p₀.support.length = p₀.length + 1 := SimpleGraph.Walk.length_support p₀
  have hne_ab : a ≠ b := hab.ne
  have hne_i : ia ≠ ib := fun h => hne_ab (by rw [← ha_eq, ← hb_eq]; congr 1)
  rcases lt_or_gt_of_ne hne_i with hlt | hgt
  · let sl := walkSlice p₀ ia ib (by omega) (by omega)
    have hsl_p : sl.2.2.IsPath := walkSlice_isPath p₀ ia ib (by omega) (by omega) hp₀
    have hsl_1 : sl.1 = a := by dsimp only [sl]; rw [walkSlice_fst]; exact ha_eq
    have hsl_2 : sl.2.1 = b := by dsimp only [sl]; rw [walkSlice_snd]; exact hb_eq
    let w_ab : T.adj.Walk sl.1 sl.2.1 := SimpleGraph.Walk.cons (by rw [hsl_2, hsl_1]; exact hab) .nil
    have hw_p : w_ab.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [w_ab, hsl_1, hsl_2, hne_ab]
    have heq : sl.2.2 = w_ab := hacyc sl.1 sl.2.1 sl.2.2 w_ab hsl_p hw_p
    have hmem : s(a, b) ∈ sl.2.2.edges := by rw [heq]; simp [w_ab, hsl_1, hsl_2]
    exact walkSlice_edges_subset p₀ ia ib (by omega) (by omega) _ hmem
  · let sl := walkSlice p₀ ib ia (by omega) (by omega)
    have hsl_p : sl.2.2.IsPath := walkSlice_isPath p₀ ib ia (by omega) (by omega) hp₀
    have hsl_1 : sl.1 = b := by dsimp only [sl]; rw [walkSlice_fst]; exact hb_eq
    have hsl_2 : sl.2.1 = a := by dsimp only [sl]; rw [walkSlice_snd]; exact ha_eq
    let w_ba : T.adj.Walk sl.1 sl.2.1 := SimpleGraph.Walk.cons (by rw [hsl_2, hsl_1]; exact hab.symm) .nil
    have hw_p : w_ba.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [w_ba, hsl_1, hsl_2, hne_ab.symm]
    have heq : sl.2.2 = w_ba := hacyc sl.1 sl.2.1 sl.2.2 w_ba hsl_p hw_p
    have hmem : s(b, a) ∈ sl.2.2.edges := by rw [heq]; simp [w_ba, hsl_1, hsl_2]
    rw [Sym2.eq_swap]
    exact walkSlice_edges_subset p₀ ib ia (by omega) (by omega) _ hmem

/-- Helper: given a simple path `p` in an acyclic graph `T` (`T.adj ≤ Γ.adj`) and a real cycle `C`
whose intersection with `T.verts` is a simple path `p₀` in `T`, if both endpoints of `p` lie in
`InClosedInner C` then EVERY vertex of `p` lies in `InClosedInner C`. -/
private theorem tree_path_stay_inClosedInner (Γ : PlaneGraph)
    {T : FinSimpleGraph} (hTadj : T.adj ≤ Γ.adj)
    (hacyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C)
    {s₀ t₀ : ℕ} (p₀ : T.adj.Walk s₀ t₀) (hp₀ : p₀.IsPath)
    (hC_inter_T : ∀ w ∈ T.verts, Γ.OnCycleVert C w ↔ w ∈ p₀.support)
    {u v : ℕ} (huT : u ∈ T.verts) (p : T.adj.Walk u v) (hp : p.IsPath)
    (hu : Γ.InClosedInner C u) (hv : Γ.InClosedInner C v) :
    ∀ w ∈ p.support, Γ.InClosedInner C w := by
  intro w hw
  by_contra hout
  obtain ⟨iw, hiw, hw_eq⟩ := List.mem_iff_getElem.mp hw
  have hlen := SimpleGraph.Walk.length_support p
  have hp_verts : ∀ z ∈ p.support, z ∈ T.verts := walk_verts_sub_T p huT
  have h0_in : Γ.InClosedInner C (p.support[0]'(by omega)) := by
    have : p.support[0]'(by omega) = u := by cases p <;> rfl
    rwa [this]
  have hL_in : Γ.InClosedInner C (p.support[p.length]'(by omega)) := by
    have hlast := SimpleGraph.Walk.getLast_support p
    rw [List.getLast_eq_getElem] at hlast
    have : p.support[p.length]'(by omega) = v := by simpa only [hlen, Nat.add_sub_cancel] using hlast
    rwa [this]
  have hiw0 : 0 < iw := by
    by_contra h; have h0 : iw = 0 := by omega
    subst h0; exact hout (hw_eq ▸ h0_in)
  have hiwL : iw < p.length := by
    by_contra h; have hL : iw = p.length := by omega
    subst hL; exact hout (hw_eq ▸ hL_in)
  have hex1 : ∃ (k : ℕ) (_ : k < iw), Γ.InClosedInner C (p.support[k]'(by omega)) ∧
      ∀ (m : ℕ) (_ : k < m) (_ : m ≤ iw), ¬ Γ.InClosedInner C (p.support[m]'(by omega)) := by
    classical
    let S := (Finset.range iw).filter fun k =>
      ∃ hk : k < p.support.length, Γ.InClosedInner C (p.support[k]'hk)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiw0, by omega, h0_in⟩⟩
    let k := S.max' hS_ne
    rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hk_r, _, hk_in⟩
    refine ⟨k, Finset.mem_range.mp hk_r, hk_in, fun m hkm hmiw hm_in => ?_⟩
    by_cases hmeq : m = iw
    · subst hmeq; exact hout (hw_eq ▸ hm_in)
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hm_in⟩
      have := Finset.le_max' S m hmS; omega
  have hex2 : ∃ (k : ℕ) (_ : iw < k) (_ : k ≤ p.length), Γ.InClosedInner C (p.support[k]'(by omega)) ∧
      ∀ (m : ℕ) (_ : iw ≤ m) (_ : m < k), ¬ Γ.InClosedInner C (p.support[m]'(by omega)) := by
    classical
    let S := (Finset.Icc (iw + 1) p.length).filter fun k =>
      ∃ hk : k < p.support.length, Γ.InClosedInner C (p.support[k]'hk)
    have hS_ne : S.Nonempty := ⟨p.length, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, hL_in⟩⟩
    let k := S.min' hS_ne
    rcases Finset.mem_filter.mp (Finset.min'_mem S hS_ne) with ⟨hk_i, _, hk_in⟩
    rcases Finset.mem_Icc.mp hk_i with ⟨hk1, hk2⟩
    refine ⟨k, by omega, hk2, hk_in, fun m hmiw hmk hm_in => ?_⟩
    by_cases hmeq : m = iw
    · subst hmeq; exact hout (hw_eq ▸ hm_in)
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hm_in⟩
      have := Finset.min'_le S m hmS; omega
  obtain ⟨i₁, hi1, hi1_in, hi1_max⟩ := hex1
  obtain ⟨i₂, hi2, hi2L, hi2_in, hi2_min⟩ := hex2
  have hi1_on : Γ.OnCycleVert C (p.support[i₁]'(by omega)) := by
    rcases hi1_in with hon | hstr
    · exact hon
    · exfalso
      have hadj : Γ.adj.Adj (p.support[i₁ + 1]'(by omega)) (p.support[i₁]'(by omega)) :=
        (hTadj (walk_step_adj p i₁ (by omega))).symm
      exact Γ.not_inStrictInner_of_adj_not_inClosedInner hC.1 (hi1_max (i₁ + 1) (by omega) (by omega)) hadj hstr
  have hi2_on : Γ.OnCycleVert C (p.support[i₂]'(by omega)) := by
    rcases hi2_in with hon | hstr
    · exact hon
    · exfalso
      have hadj : Γ.adj.Adj (p.support[i₂ - 1]'(by omega)) (p.support[i₂]'(by omega)) := by
        have hstep := hTadj (walk_step_adj p (i₂ - 1) (by omega))
        have hget : p.support[i₂ - 1 + 1]'(by omega) = p.support[i₂]'(by omega) := by congr 1; omega
        exact hget ▸ hstep
      exact Γ.not_inStrictInner_of_adj_not_inClosedInner hC.1 (hi2_min (i₂ - 1) (by omega) (by omega)) hadj hstr
  set a := p.support[i₁]'(by omega)
  set b := p.support[i₂]'(by omega)
  have ha_p₀ : a ∈ p₀.support := (hC_inter_T a (hp_verts a (List.getElem_mem _))).mp hi1_on
  have hb_p₀ : b ∈ p₀.support := (hC_inter_T b (hp_verts b (List.getElem_mem _))).mp hi2_on
  let sl_p := walkSlice p i₁ i₂ (by omega) hi2L
  have hsl_p : sl_p.2.2.IsPath := walkSlice_isPath p i₁ i₂ (by omega) hi2L hp
  have hsl_1 : sl_p.1 = a := walkSlice_fst p i₁ i₂ (by omega) hi2L
  have hsl_2 : sl_p.2.1 = b := walkSlice_snd p i₁ i₂ (by omega) hi2L
  have hw_in_sl : w ∈ sl_p.2.2.support :=
    (mem_walkSlice_support_iff p i₁ i₂ (by omega) hi2L w).mpr ⟨iw, by omega, by omega, by omega, hw_eq⟩
  obtain ⟨ja, hja, hja_eq⟩ := List.mem_iff_getElem.mp ha_p₀
  obtain ⟨jb, hjb, hjb_eq⟩ := List.mem_iff_getElem.mp hb_p₀
  have hlen₀ := SimpleGraph.Walk.length_support p₀
  have hw_not_p₀ : w ∉ p₀.support := fun h =>
    hout (Or.inl ((hC_inter_T w (hp_verts w hw)).mpr h))
  have hex_q : ∃ q : T.adj.Walk sl_p.1 sl_p.2.1, q.IsPath ∧ ∀ z ∈ q.support, z ∈ p₀.support := by
    by_cases hle : ja ≤ jb
    · let sl₀ := walkSlice p₀ ja jb hle (by omega)
      have h1 : sl₀.1 = sl_p.1 := by rw [hsl_1, walkSlice_fst]; exact hja_eq
      have h2 : sl₀.2.1 = sl_p.2.1 := by rw [hsl_2, walkSlice_snd]; exact hjb_eq
      refine ⟨sl₀.2.2.copy h1 h2, ?_, fun z hz => ?_⟩
      · simpa only [SimpleGraph.Walk.isPath_copy] using walkSlice_isPath p₀ ja jb hle (by omega) hp₀
      · rw [SimpleGraph.Walk.support_copy] at hz
        obtain ⟨k, hk, _, _, rfl⟩ := (mem_walkSlice_support_iff p₀ ja jb hle (by omega) z).mp hz
        exact List.getElem_mem _
    · let sl₀ := walkSlice p₀ jb ja (by omega) (by omega)
      have h1 : sl₀.2.1 = sl_p.1 := by rw [hsl_1, walkSlice_snd]; exact hja_eq
      have h2 : sl₀.1 = sl_p.2.1 := by rw [hsl_2, walkSlice_fst]; exact hjb_eq
      refine ⟨sl₀.2.2.reverse.copy h1 h2, ?_, fun z hz => ?_⟩
      · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_reverse_iff]
        exact walkSlice_isPath p₀ jb ja (by omega) (by omega) hp₀
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨k, hk, _, _, rfl⟩ := (mem_walkSlice_support_iff p₀ jb ja (by omega) (by omega) z).mp hz
        exact List.getElem_mem _
  obtain ⟨q, hq_p, hq_sub⟩ := hex_q
  exact hw_not_p₀ (hq_sub w ((hacyc sl_p.1 sl_p.2.1 sl_p.2.2 q hsl_p hq_p) ▸ hw_in_sl))

/-- Helper: symmetric version — if both endpoints of `p` lie outside `InStrictInner C`, then NO
vertex of `p` lies in `InStrictInner C`. -/
private theorem tree_path_avoid_inStrictInner (Γ : PlaneGraph)
    {T : FinSimpleGraph} (hTadj : T.adj ≤ Γ.adj)
    (hacyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C)
    {s₀ t₀ : ℕ} (p₀ : T.adj.Walk s₀ t₀) (hp₀ : p₀.IsPath)
    (hC_inter_T : ∀ w ∈ T.verts, Γ.OnCycleVert C w ↔ w ∈ p₀.support)
    {u v : ℕ} (huT : u ∈ T.verts) (p : T.adj.Walk u v) (hp : p.IsPath)
    (hu : ¬ Γ.InStrictInner C u) (hv : ¬ Γ.InStrictInner C v) :
    ∀ w ∈ p.support, ¬ Γ.InStrictInner C w := by
  intro w hw hstr
  obtain ⟨iw, hiw, hw_eq⟩ := List.mem_iff_getElem.mp hw
  have hlen := SimpleGraph.Walk.length_support p
  have hp_verts : ∀ z ∈ p.support, z ∈ T.verts := walk_verts_sub_T p huT
  have h0_not : ¬ Γ.InStrictInner C (p.support[0]'(by omega)) := by
    have : p.support[0]'(by omega) = u := by cases p <;> rfl
    rwa [this]
  have hL_not : ¬ Γ.InStrictInner C (p.support[p.length]'(by omega)) := by
    have hlast := SimpleGraph.Walk.getLast_support p
    rw [List.getLast_eq_getElem] at hlast
    have : p.support[p.length]'(by omega) = v := by simpa only [hlen, Nat.add_sub_cancel] using hlast
    rwa [this]
  have hiw0 : 0 < iw := by
    by_contra h; have h0 : iw = 0 := by omega
    subst h0; exact h0_not (hw_eq ▸ hstr)
  have hiwL : iw < p.length := by
    by_contra h; have hL : iw = p.length := by omega
    subst hL; exact hL_not (hw_eq ▸ hstr)
  have hex1 : ∃ (k : ℕ) (_ : k < iw), ¬ Γ.InStrictInner C (p.support[k]'(by omega)) ∧
      ∀ (m : ℕ) (_ : k < m) (_ : m ≤ iw), Γ.InStrictInner C (p.support[m]'(by omega)) := by
    classical
    let S := (Finset.range iw).filter fun k =>
      ∃ hk : k < p.support.length, ¬ Γ.InStrictInner C (p.support[k]'hk)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiw0, by omega, h0_not⟩⟩
    let k := S.max' hS_ne
    rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨hk_r, _, hk_not⟩
    refine ⟨k, Finset.mem_range.mp hk_r, hk_not, fun m hkm hmiw => ?_⟩
    by_contra hm_not
    by_cases hmeq : m = iw
    · subst hmeq; exact hm_not (hw_eq ▸ hstr)
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hm_not⟩
      have := Finset.le_max' S m hmS; omega
  have hex2 : ∃ (k : ℕ) (_ : iw < k) (_ : k ≤ p.length), ¬ Γ.InStrictInner C (p.support[k]'(by omega)) ∧
      ∀ (m : ℕ) (_ : iw ≤ m) (_ : m < k), Γ.InStrictInner C (p.support[m]'(by omega)) := by
    classical
    let S := (Finset.Icc (iw + 1) p.length).filter fun k =>
      ∃ hk : k < p.support.length, ¬ Γ.InStrictInner C (p.support[k]'hk)
    have hS_ne : S.Nonempty := ⟨p.length, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, hL_not⟩⟩
    let k := S.min' hS_ne
    rcases Finset.mem_filter.mp (Finset.min'_mem S hS_ne) with ⟨hk_i, _, hk_not⟩
    rcases Finset.mem_Icc.mp hk_i with ⟨hk1, hk2⟩
    refine ⟨k, by omega, hk2, hk_not, fun m hmiw hmk => ?_⟩
    by_contra hm_not
    by_cases hmeq : m = iw
    · subst hmeq; exact hm_not (hw_eq ▸ hstr)
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hm_not⟩
      have := Finset.min'_le S m hmS; omega
  obtain ⟨i₁, hi1, hi1_not, hi1_max⟩ := hex1
  obtain ⟨i₂, hi2, hi2L, hi2_not, hi2_min⟩ := hex2
  have hi1_on : Γ.OnCycleVert C (p.support[i₁]'(by omega)) := by
    by_contra hnot
    have hnot_cl : ¬ Γ.InClosedInner C (p.support[i₁]'(by omega)) := by
      rintro (h | h); exact hnot h; exact hi1_not h
    have hadj : Γ.adj.Adj (p.support[i₁]'(by omega)) (p.support[i₁ + 1]'(by omega)) :=
      hTadj (walk_step_adj p i₁ (by omega))
    exact Γ.not_inStrictInner_of_adj_not_inClosedInner hC.1 hnot_cl hadj (hi1_max (i₁ + 1) (by omega) (by omega))
  have hi2_on : Γ.OnCycleVert C (p.support[i₂]'(by omega)) := by
    by_contra hnot
    have hnot_cl : ¬ Γ.InClosedInner C (p.support[i₂]'(by omega)) := by
      rintro (h | h); exact hnot h; exact hi2_not h
    have hadj : Γ.adj.Adj (p.support[i₂]'(by omega)) (p.support[i₂ - 1]'(by omega)) := by
      have hstep := hTadj (walk_step_adj p (i₂ - 1) (by omega))
      have hget : p.support[i₂ - 1 + 1]'(by omega) = p.support[i₂]'(by omega) := by congr 1; omega
      exact (hget ▸ hstep).symm
    exact Γ.not_inStrictInner_of_adj_not_inClosedInner hC.1 hnot_cl hadj (hi2_min (i₂ - 1) (by omega) (by omega))
  set a := p.support[i₁]'(by omega)
  set b := p.support[i₂]'(by omega)
  have ha_p₀ : a ∈ p₀.support := (hC_inter_T a (hp_verts a (List.getElem_mem _))).mp hi1_on
  have hb_p₀ : b ∈ p₀.support := (hC_inter_T b (hp_verts b (List.getElem_mem _))).mp hi2_on
  let sl_p := walkSlice p i₁ i₂ (by omega) hi2L
  have hsl_p : sl_p.2.2.IsPath := walkSlice_isPath p i₁ i₂ (by omega) hi2L hp
  have hsl_1 : sl_p.1 = a := walkSlice_fst p i₁ i₂ (by omega) hi2L
  have hsl_2 : sl_p.2.1 = b := walkSlice_snd p i₁ i₂ (by omega) hi2L
  have hw_in_sl : w ∈ sl_p.2.2.support :=
    (mem_walkSlice_support_iff p i₁ i₂ (by omega) hi2L w).mpr ⟨iw, by omega, by omega, by omega, hw_eq⟩
  obtain ⟨ja, hja, hja_eq⟩ := List.mem_iff_getElem.mp ha_p₀
  obtain ⟨jb, hjb, hjb_eq⟩ := List.mem_iff_getElem.mp hb_p₀
  have hlen₀ := SimpleGraph.Walk.length_support p₀
  have hw_not_p₀ : w ∉ p₀.support := fun h =>
    hstr.2.1 ((hC_inter_T w (hp_verts w hw)).mpr h)
  have hex_q : ∃ q : T.adj.Walk sl_p.1 sl_p.2.1, q.IsPath ∧ ∀ z ∈ q.support, z ∈ p₀.support := by
    by_cases hle : ja ≤ jb
    · let sl₀ := walkSlice p₀ ja jb hle (by omega)
      have h1 : sl₀.1 = sl_p.1 := by rw [hsl_1, walkSlice_fst]; exact hja_eq
      have h2 : sl₀.2.1 = sl_p.2.1 := by rw [hsl_2, walkSlice_snd]; exact hjb_eq
      refine ⟨sl₀.2.2.copy h1 h2, ?_, fun z hz => ?_⟩
      · simpa only [SimpleGraph.Walk.isPath_copy] using walkSlice_isPath p₀ ja jb hle (by omega) hp₀
      · rw [SimpleGraph.Walk.support_copy] at hz
        obtain ⟨k, hk, _, _, rfl⟩ := (mem_walkSlice_support_iff p₀ ja jb hle (by omega) z).mp hz
        exact List.getElem_mem _
    · let sl₀ := walkSlice p₀ jb ja (by omega) (by omega)
      have h1 : sl₀.2.1 = sl_p.1 := by rw [hsl_1, walkSlice_snd]; exact hja_eq
      have h2 : sl₀.1 = sl_p.2.1 := by rw [hsl_2, walkSlice_fst]; exact hjb_eq
      refine ⟨sl₀.2.2.reverse.copy h1 h2, ?_, fun z hz => ?_⟩
      · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_reverse_iff]
        exact walkSlice_isPath p₀ jb ja (by omega) (by omega) hp₀
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨k, hk, _, _, rfl⟩ := (mem_walkSlice_support_iff p₀ jb ja (by omega) (by omega) z).mp hz
        exact List.getElem_mem _
  obtain ⟨q, hq_p, hq_sub⟩ := hex_q
  exact hw_not_p₀ (hq_sub w ((hacyc sl_p.1 sl_p.2.1 sl_p.2.2 q hsl_p hq_p) ▸ hw_in_sl))

/-- **Pure plane-graph tree-cycle laminarity** (core of `[FLPSZ, Claim 11.1]`):
Let `T` be a spanning tree on `J ⊆ Γ.verts`, and let `(L₁, C₁)` and `(L₂, C₂)` be the two cycles
formed by internally disjoint paths `Q₁, Q₂` (length `≥ 2`, endpoints in `T.verts`, internal
vertices outside `T.verts`) together with their unique `T`-paths `P₁, P₂`. Then:
1. Either `InsideFlag C₁ ⊊ InsideFlag C₂`, or `InsideFlag C₂ ⊊ InsideFlag C₁`, or `InsideFlag C₁`
   and `InsideFlag C₂` are disjoint.
2. If any internal vertex of `Q₁` lies in `InStrictInner C₂`, then `InsideFlag C₁ ⊊ InsideFlag C₂`. -/
public theorem PlaneGraph.tree_regret_cycles_laminar (Γ : PlaneGraph)
    {T : FinSimpleGraph} (hTadj : T.adj ≤ Γ.adj)
    (hacyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q)
    {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ ∈ T.verts) (hv₁ : v₁ ∈ T.verts) (hu₂ : u₂ ∈ T.verts) (hv₂ : v₂ ∈ T.verts)
    (Q₁ : Γ.adj.Walk u₁ v₁) (Q₂ : Γ.adj.Walk u₂ v₂)
    (hQ₁_len : 2 ≤ Q₁.length) (hQ₂_len : 2 ≤ Q₂.length)
    (hQ₁_int_notT : ∀ k (hk : k ≤ Q₁.length), 0 < k → k < Q₁.length →
      Q₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ T.verts)
    (hQ₂_int_notT : ∀ k (hk : k ≤ Q₂.length), 0 < k → k < Q₂.length →
      Q₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ T.verts)
    (hQ_disj : ∀ k₁ (hk₁ : k₁ ≤ Q₁.length), 0 < k₁ → k₁ < Q₁.length →
      ∀ k₂ (hk₂ : k₂ ≤ Q₂.length), 0 < k₂ → k₂ < Q₂.length →
      Q₁.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
      Q₂.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (P₁ : T.adj.Walk v₁ u₁) (P₂ : T.adj.Walk v₂ u₂)
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (L₁ L₂ : List ℕ) (C₁ C₂ : List (Fin Γ.map.F))
    (hL₁ : Γ.IsVertexCycle L₁) (hL₂ : Γ.IsVertexCycle L₂)
    (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (hC₁_len : C₁.length = L₁.length)
    (hC₁_lab : ∀ (i : ℕ) (hi : i < L₁.length), Γ.map.lab (C₁[i]'(hC₁_len.symm ▸ hi)) = some (L₁[i]'hi))
    (hC₂_len : C₂.length = L₂.length)
    (hC₂_lab : ∀ (i : ℕ) (hi : i < L₂.length), Γ.map.lab (C₂[i]'(hC₂_len.symm ▸ hi)) = some (L₂[i]'hi))
    (hC₁_on : ∀ w, Γ.OnCycleVert C₁ w ↔ w ∈ L₁)
    (hC₂_on : ∀ w, Γ.OnCycleVert C₂ w ↔ w ∈ L₂)
    (hL₁_verts : ∀ w, w ∈ L₁ ↔ w ∈ Q₁.support ∨ w ∈ P₁.support)
    (hL₂_verts : ∀ w, w ∈ L₂ ↔ w ∈ Q₂.support ∨ w ∈ P₂.support)
    (hL₁_edges : ∀ e, vCycleHasEdge L₁ e ↔ e ∈ Q₁.edges ∨ e ∈ P₁.edges)
    (hL₂_edges : ∀ e, vCycleHasEdge L₂ e ↔ e ∈ Q₂.edges ∨ e ∈ P₂.edges) :
    let StrictSub := fun (A B : List (Fin Γ.map.F)) =>
      (∀ f, Γ.InsideFlag A f → Γ.InsideFlag B f) ∧ ∃ f, Γ.InsideFlag B f ∧ ¬ Γ.InsideFlag A f
    (StrictSub C₁ C₂ ∨ StrictSub C₂ C₁ ∨ ∀ f, Γ.InsideFlag C₁ f → ¬ Γ.InsideFlag C₂ f) ∧
    (∀ k (hk : k ≤ Q₁.length), 0 < k → k < Q₁.length →
      Γ.InStrictInner C₂ (Q₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      StrictSub C₁ C₂) := by
  intro StrictSub
  -- Helper: `C ∩ T.verts = P.support`.
  have hC_inter : ∀ {u v : ℕ} (Q : Γ.adj.Walk u v) (P : T.adj.Walk v u)
      (L : List ℕ) (C : List (Fin Γ.map.F)),
      (∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ T.verts) →
      (∀ w, Γ.OnCycleVert C w ↔ w ∈ L) →
      (∀ w, w ∈ L ↔ w ∈ Q.support ∨ w ∈ P.support) →
      ∀ w ∈ T.verts, Γ.OnCycleVert C w ↔ w ∈ P.support := by
    intro u v Q P L C hint hCon hLv w hwT
    rw [hCon, hLv]
    constructor
    · rintro (hwQ | hwP)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwQ
        have hlen := SimpleGraph.Walk.length_support Q
        by_cases hk0 : k = 0
        · subst hk0
          have : Q.support[0]'(by omega) = u := by cases Q <;> rfl
          rw [this]; exact P.end_mem_support
        · by_cases hkL : k = Q.length
          · subst hkL
            have hlast := SimpleGraph.Walk.getLast_support Q
            rw [List.getLast_eq_getElem] at hlast
            have : Q.support[Q.length]'(by omega) = v := by simpa only [hlen, Nat.add_sub_cancel] using hlast
            rw [this]; exact P.start_mem_support
          · exact absurd hwT (hint k (by omega) (by omega) (by omega))
      · exact hwP
    · exact Or.inr
  have hC₁_inter := hC_inter Q₁ P₁ L₁ C₁ hQ₁_int_notT hC₁_on hL₁_verts
  have hC₂_inter := hC_inter Q₂ P₂ L₂ C₂ hQ₂_int_notT hC₂_on hL₂_verts
  -- Helper: internal vertices of `Q_a` avoid `C_b`.
  have hQ_av : ∀ {ua va ub vb : ℕ} (hub : ub ∈ T.verts) (hvb : vb ∈ T.verts)
      (Qa : Γ.adj.Walk ua va) (Qb : Γ.adj.Walk ub vb) (Pb : T.adj.Walk vb ub)
      (Lb : List ℕ) (Cb : List (Fin Γ.map.F)),
      (∀ k (hk : k ≤ Qa.length), 0 < k → k < Qa.length →
        Qa.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ T.verts) →
      (∀ k₁ (hk₁ : k₁ ≤ Qa.length), 0 < k₁ → k₁ < Qa.length →
        ∀ k₂ (hk₂ : k₂ ≤ Qb.length), 0 < k₂ → k₂ < Qb.length →
        Qa.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
        Qb.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      (∀ w, Γ.OnCycleVert Cb w ↔ w ∈ Lb) →
      (∀ w, w ∈ Lb ↔ w ∈ Qb.support ∨ w ∈ Pb.support) →
      ∀ k (hk : k ≤ Qa.length), 0 < k → k < Qa.length →
        ¬ Γ.OnCycleVert Cb (Qa.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro ua va ub vb hub hvb Qa Qb Pb Lb Cb hintA hdisj hCon hLv k hk hk0 hkL hon
    rcases (hLv _).mp ((hCon _).mp hon) with hQm | hPm
    · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hQm
      have hlenb := SimpleGraph.Walk.length_support Qb
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : Qb.support[0]'(by omega) = ub := walk_support_zero Qb
        exact hintA k hk hk0 hkL (by rw [← heq, h0]; exact hub)
      · by_cases hjL : j = Qb.length
        · subst hjL
          have hlast := SimpleGraph.Walk.getLast_support Qb
          rw [List.getLast_eq_getElem] at hlast
          have hL : Qb.support[Qb.length]'(by omega) = vb := by simpa only [hlenb, Nat.add_sub_cancel] using hlast
          exact hintA k hk hk0 hkL (by rw [← heq, hL]; exact hvb)
        · exact hdisj k hk hk0 hkL j (by omega) (by omega) (by omega) heq.symm
    · exact hintA k hk hk0 hkL (walk_verts_sub_T Pb hvb _ hPm)
  have hQ₁_av_C₂ := hQ_av hu₂ hv₂ Q₁ Q₂ P₂ L₂ C₂ hQ₁_int_notT hQ_disj hC₂_on hL₂_verts
  have hQ₂_av_C₁ := hQ_av hu₁ hv₁ Q₂ Q₁ P₁ L₁ C₁ hQ₂_int_notT
    (fun k₁ hk₁ h1 h2 k₂ hk₂ h3 h4 heq => hQ_disj k₂ hk₂ h3 h4 k₁ hk₁ h1 h2 heq.symm) hC₁_on hL₁_verts
  -- Helper: all internal vertices of `Q_a` have the same `InStrictInner Cb` status.
  have hQ_all_in : ∀ {ua va : ℕ} (Qa : Γ.adj.Walk ua va) (hQa_len : 2 ≤ Qa.length)
      {Cb : List (Fin Γ.map.F)} (hCb : Γ.IsRealCycle Cb)
      (hav : ∀ k (hk : k ≤ Qa.length), 0 < k → k < Qa.length →
        ¬ Γ.OnCycleVert Cb (Qa.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)))
      {k₀ : ℕ} (hk₀ : k₀ ≤ Qa.length) (h0 : 0 < k₀) (hL : k₀ < Qa.length),
      Γ.InStrictInner Cb (Qa.support[k₀]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      ∀ k (hk : k ≤ Qa.length), 0 < k → k < Qa.length →
        Γ.InStrictInner Cb (Qa.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro ua va Qa hQa_len Cb hCb hav k₀ hk₀ h0 hL hstr k hk hk0 hkL
    by_cases hle : k₀ ≤ k
    · set sl := walkSlice Qa k₀ k hle hk
      have hsl_av : ∀ z ∈ sl.2.2.support, ¬ Γ.OnCycleVert Cb z := fun z hz => by
        obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff Qa k₀ k hle hk z).mp hz
        exact hav m hm (by omega) (by omega)
      have hiff := Γ.inStrictInner_iff_of_walk_avoiding hCb.1 sl.2.2 hsl_av
      dsimp only [sl] at hiff
      rw [walkSlice_snd, walkSlice_fst] at hiff
      exact hiff.mp hstr
    · set sl := walkSlice Qa k k₀ (by omega) hk₀
      have hsl_av : ∀ z ∈ sl.2.2.support, ¬ Γ.OnCycleVert Cb z := fun z hz => by
        obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff Qa k k₀ (by omega) hk₀ z).mp hz
        exact hav m hm (by omega) (by omega)
      have hiff := Γ.inStrictInner_iff_of_walk_avoiding hCb.1 sl.2.2 hsl_av
      dsimp only [sl] at hiff
      rw [walkSlice_snd, walkSlice_fst] at hiff
      exact hiff.mpr hstr
  -- Helper: if ALL internal vertices of `Q_a` lie in `InStrictInner Cb`, then `StrictSub Ca Cb`.
  have hstrict_of_in : ∀ {ua va ub vb : ℕ} (hva : va ∈ T.verts)
      (Qa : Γ.adj.Walk ua va) (hQa_len : 2 ≤ Qa.length)
      (Pa : T.adj.Walk va ua) (hPa : Pa.IsPath)
      (Pb : T.adj.Walk vb ub) (hPb : Pb.IsPath)
      (La Lb : List ℕ) (Ca Cb : List (Fin Γ.map.F))
      (hLa : Γ.IsVertexCycle La) (hLb : Γ.IsVertexCycle Lb)
      (hCa : Γ.IsRealCycle Ca) (hCb : Γ.IsRealCycle Cb)
      (hCa_len : Ca.length = La.length)
      (hCa_lab : ∀ (i : ℕ) (hi : i < La.length), Γ.map.lab (Ca[i]'(hCa_len.symm ▸ hi)) = some (La[i]'hi))
      (hCb_len : Cb.length = Lb.length)
      (hCb_lab : ∀ (i : ℕ) (hi : i < Lb.length), Γ.map.lab (Cb[i]'(hCb_len.symm ▸ hi)) = some (Lb[i]'hi))
      (hCb_inter : ∀ w ∈ T.verts, Γ.OnCycleVert Cb w ↔ w ∈ Pb.support)
      (Qb_edges : List (Sym2 ℕ))
      (hLa_edges : ∀ e, vCycleHasEdge La e ↔ e ∈ Qa.edges ∨ e ∈ Pa.edges)
      (hLb_edges : ∀ e, vCycleHasEdge Lb e ↔ e ∈ Qb_edges ∨ e ∈ Pb.edges)
      (hall : ∀ k (hk : k ≤ Qa.length), 0 < k → k < Qa.length →
        Γ.InStrictInner Cb (Qa.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))),
      StrictSub Ca Cb := by
    intro ua va ub vb hva Qa hQa_len Pa hPa Pb hPb La Lb Ca Cb hLa hLb hCa hCb
      hCa_len hCa_lab hCb_len hCb_lab hCb_inter Qb_edges hLa_edges hLb_edges hall
    -- Endpoints `ua, va ∈ InClosedInner Cb` (adjacent to `Qa[1]` and `Qa[Qa.length - 1]`).
    have hua_cl : Γ.InClosedInner Cb ua := by
      by_contra hnot
      have h1 := hall 1 (by omega) (by omega) (by omega)
      have hadj : Γ.adj.Adj ua (Qa.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        have hstep := walk_step_adj Qa 0 (by omega)
        have h0 : Qa.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = ua := walk_support_zero Qa
        rwa [h0] at hstep
      exact Γ.not_inStrictInner_of_adj_not_inClosedInner hCb.1 hnot hadj h1
    have hva_cl : Γ.InClosedInner Cb va := by
      by_contra hnot
      have hL1 := hall (Qa.length - 1) (by omega) (by omega) (by omega)
      have hadj : Γ.adj.Adj va (Qa.support[Qa.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        have hstep := walk_step_adj Qa (Qa.length - 1) (by omega)
        have hlast := SimpleGraph.Walk.getLast_support Qa
        rw [List.getLast_eq_getElem] at hlast
        have hL : Qa.support[Qa.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = va := by
          simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hlast
        have hget : Qa.support[Qa.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = va := by
          have : Qa.support[Qa.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              Qa.support[Qa.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
          exact this.trans hL
        exact (hget ▸ hstep).symm
      exact Γ.not_inStrictInner_of_adj_not_inClosedInner hCb.1 hnot hadj hL1
    have hPa_cl : ∀ w ∈ Pa.support, Γ.InClosedInner Cb w :=
      tree_path_stay_inClosedInner Γ hTadj hacyc hCb Pb hPb hCb_inter hva Pa hPa hva_cl hua_cl
    have hsub_flags : ∀ f, Γ.InsideFlag Ca f → Γ.InsideFlag Cb f := by
      intro f hf
      refine Γ.insideFlag_subset_of_edges_on_or_inside (fun z hzCa => ?_) hf
      obtain ⟨e, heL, hfz⟩ := (Γ.onCycle_iff_vCycleHasEdge hCa hCa_len hCa_lab z).mp hzCa
      rcases hfz with ⟨hreal_z', x, y, hlx, hly, hxy_eq⟩
      rcases (hLa_edges e).mp heL with heQ | heP
      · -- Edge of `Qa`: at least one endpoint is internal to `Qa`, hence in `InStrictInner Cb`.
        obtain ⟨m, hm, he_eq⟩ := walk_edge_to_idx Qa heQ
        have hxy_m : (x = Qa.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
                      y = Qa.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∨
                     (x = Qa.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
                      y = Qa.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
          have : s(x, y) = s(Qa.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                             Qa.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
            hxy_eq.symm.trans he_eq
          exact Sym2.eq_iff.mp this
        by_cases hm0 : m = 0
        · -- `m + 1 = 1` is strictly internal!
          have hstr := hall (m + 1) (by omega) (by omega) (by omega)
          right
          refine (Γ.insideFlag_of_endpoint_inStrictInner
            (v := Qa.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))
            hCb.1 hstr hreal_z' ?_).2
          rcases hxy_m with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inr ⟨hlx.trans (congrArg some hx), hly.trans (congrArg some hy)⟩
          · exact Or.inl ⟨hlx.trans (congrArg some hx), hly.trans (congrArg some hy)⟩
        · -- `m` is strictly internal (`0 < m < Qa.length`)!
          have hstr := hall m (by omega) (by omega) (by omega)
          right
          refine (Γ.insideFlag_of_endpoint_inStrictInner
            (v := Qa.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
            hCb.1 hstr hreal_z' ?_).2
          rcases hxy_m with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨hlx.trans (congrArg some hx), hly.trans (congrArg some hy)⟩
          · exact Or.inr ⟨hlx.trans (congrArg some hx), hly.trans (congrArg some hy)⟩
      · -- Edge of `Pa`: both endpoints lie in `Pa.support ⊆ InClosedInner Cb`.
        have hxy_in : s(x, y) ∈ Pa.edges := hxy_eq ▸ heP
        have hx_P : x ∈ Pa.support := Pa.fst_mem_support_of_mem_edges hxy_in
        have hy_P : y ∈ Pa.support := Pa.snd_mem_support_of_mem_edges hxy_in
        have hx_cl := hPa_cl x hx_P
        have hy_cl := hPa_cl y hy_P
        rcases hx_cl with hx_on | hx_str
        · rcases hy_cl with hy_on | hy_str
          · left
            have hx_Pb : x ∈ Pb.support := (hCb_inter x (walk_verts_sub_T Pa hva x hx_P)).mp hx_on
            have hy_Pb : y ∈ Pb.support := (hCb_inter y (walk_verts_sub_T Pa hva y hy_P)).mp hy_on
            have hxy_Pb : s(x, y) ∈ Pb.edges :=
              tree_edge_mem_path_of_ends hacyc Pb hPb (Pa.adj_of_mem_edges hxy_in) hx_Pb hy_Pb
            exact (Γ.onCycle_iff_vCycleHasEdge hCb hCb_len hCb_lab z).mpr
              ⟨s(x, y), (hLb_edges _).mpr (Or.inr hxy_Pb), hreal_z', x, y, hlx, hly, rfl⟩
          · right
            exact (Γ.insideFlag_of_endpoint_inStrictInner hCb.1 hy_str hreal_z' (Or.inr ⟨hlx, hly⟩)).2
        · right
          exact (Γ.insideFlag_of_endpoint_inStrictInner hCb.1 hx_str hreal_z' (Or.inl ⟨hlx, hly⟩)).2
    -- Strictness: take the first edge of `Qa` (has endpoint `Qa[1] ∈ InStrictInner Cb`, lies on `Ca`).
    have hstrict : ∃ f, Γ.InsideFlag Cb f ∧ ¬ Γ.InsideFlag Ca f := by
      have he0 : s(Qa.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega),
                   Qa.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ Qa.edges := by
        cases Qa with
        | nil => simp at hQa_len
        | cons hxy rest =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [walk_support_zero rest]
      have he0_L : vCycleHasEdge La _ := (hLa_edges _).mpr (Or.inl he0)
      rcases he0_L with ⟨i, hi, he_eq⟩
      have hiC : i < Ca.length := hCa_len.symm ▸ hi
      let c := Ca[i]'hiC
      have hc_mem : c ∈ Ca := List.getElem_mem hiC
      have hreal_c : Γ.map.real c = true := hCa.2 c hc_mem
      have hc_lab : Γ.map.lab c = some (La[i]'hi) := hCa_lab i hi
      have hc_t0 : Γ.map.lab (Γ.map.t0 c) = some (La[(i + 1) % La.length]'(Nat.mod_lt _ (by omega))) := by
        have hstep := hCa.1.2.2.2 ⟨i, hiC⟩
        have hnext_eq : Ca[(i + 1) % Ca.length]'(Nat.mod_lt _ (by omega)) =
            Ca[(i + 1) % La.length]'(hCa_len.symm ▸ Nat.mod_lt _ (by omega)) := by
          congr 1; simp [hCa_len]
        rw [hnext_eq] at hstep
        exact (NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hstep).trans
          (hCa_lab ((i + 1) % La.length) (Nat.mod_lt _ (by omega)))
      have hstr1 := hall 1 (by omega) (by omega) (by omega)
      have hpair : (Γ.map.lab c = some (Qa.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
                    Γ.map.lab (Γ.map.t0 c) = some (Qa.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega))) ∨
                   (Γ.map.lab c = some (Qa.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
                    Γ.map.lab (Γ.map.t0 c) = some (Qa.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
        rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨hc_lab.trans (congrArg some h1.symm), hc_t0.trans (congrArg some h2.symm)⟩
        · left; exact ⟨hc_lab.trans (congrArg some h2.symm), hc_t0.trans (congrArg some h1.symm)⟩
      have hc_inB : Γ.InsideFlag Cb c :=
        (Γ.insideFlag_of_endpoint_inStrictInner hCb.1 hstr1 hreal_c hpair).2
      have ht2c_inB : Γ.InsideFlag Cb (Γ.map.t2 c) := by
        have hreal2 : Γ.map.real (Γ.map.t2 c) = true := (Γ.map_valid.2.1 c).2.trans hreal_c
        have hl1 : Γ.map.lab (Γ.map.t2 c) = Γ.map.lab c := (Γ.map_valid.1.2.1 c).2
        have hl2 : Γ.map.lab (Γ.map.t0 (Γ.map.t2 c)) = Γ.map.lab (Γ.map.t0 c) := by
          rw [Γ.map_valid.1.1.t0_t2]; exact (Γ.map_valid.1.2.1 (Γ.map.t0 c)).2
        exact (Γ.insideFlag_of_endpoint_inStrictInner hCb.1 hstr1 hreal2 (by rwa [hl1, hl2])).2
      have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hCa.1
      rcases htwo.2.2 c hc_mem Γ.outerFace with hout | hout
      · exact ⟨c, hc_inB, fun h => h hout⟩
      · exact ⟨Γ.map.t2 c, ht2c_inB, fun h => h hout⟩
    exact ⟨hsub_flags, hstrict⟩
  -- Now prove both parts of the conclusion!
  have hpart2 : ∀ k (hk : k ≤ Q₁.length), 0 < k → k < Q₁.length →
      Γ.InStrictInner C₂ (Q₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      StrictSub C₁ C₂ := fun k hk hk0 hkL hstr =>
    hstrict_of_in hv₁ Q₁ hQ₁_len P₁ hP₁ P₂ hP₂ L₁ L₂ C₁ C₂ hL₁ hL₂ hC₁ hC₂
      hC₁_len hC₁_lab hC₂_len hC₂_lab hC₂_inter Q₂.edges hL₁_edges hL₂_edges
      (hQ_all_in Q₁ hQ₁_len hC₂ hQ₁_av_C₂ hk hk0 hkL hstr)
  refine ⟨?_, hpart2⟩
  by_cases h1in2 : Γ.InStrictInner C₂ (Q₁.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
  · exact Or.inl (hpart2 1 (by omega) (by omega) (by omega) h1in2)
  · by_cases h2in1 : Γ.InStrictInner C₁ (Q₂.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    · right; left
      exact hstrict_of_in hv₂ Q₂ hQ₂_len P₂ hP₂ P₁ hP₁ L₂ L₁ C₂ C₁ hL₂ hL₁ hC₂ hC₁
        hC₂_len hC₂_lab hC₁_len hC₁_lab hC₁_inter Q₁.edges hL₂_edges hL₁_edges
        (hQ_all_in Q₂ hQ₂_len hC₁ hQ₂_av_C₁ (by omega) (by omega) (by omega) h2in1)
    · -- Case 3: disjoint interiors!
      right; right
      have hQ₁_out : ∀ k (hk : k ≤ Q₁.length), 0 < k → k < Q₁.length →
          ¬ Γ.InClosedInner C₂ (Q₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        intro k hk hk0 hkL hcl
        rcases hcl with hon | hstr
        · exact hQ₁_av_C₂ k hk hk0 hkL hon
        · exact h1in2 (hQ_all_in Q₁ hQ₁_len hC₂ hQ₁_av_C₂ hk hk0 hkL hstr 1 (by omega) (by omega) (by omega))
      have hQ₂_out : ∀ k (hk : k ≤ Q₂.length), 0 < k → k < Q₂.length →
          ¬ Γ.InClosedInner C₁ (Q₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        intro k hk hk0 hkL hcl
        rcases hcl with hon | hstr
        · exact hQ₂_av_C₁ k hk hk0 hkL hon
        · exact h2in1 (hQ_all_in Q₂ hQ₂_len hC₁ hQ₂_av_C₁ hk hk0 hkL hstr 1 (by omega) (by omega) (by omega))
      have hu₂_not : ¬ Γ.InStrictInner C₁ u₂ := by
        have hstep := walk_step_adj Q₂ 0 (by omega)
        have h0 : Q₂.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u₂ := walk_support_zero Q₂
        rw [h0] at hstep
        exact Γ.not_inStrictInner_of_adj_not_inClosedInner hC₁.1 (hQ₂_out 1 (by omega) (by omega) (by omega)) hstep.symm
      have hv₂_not : ¬ Γ.InStrictInner C₁ v₂ := by
        have hstep := walk_step_adj Q₂ (Q₂.length - 1) (by omega)
        have hlast := SimpleGraph.Walk.getLast_support Q₂
        rw [List.getLast_eq_getElem] at hlast
        have hL : Q₂.support[Q₂.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v₂ := by
          simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hlast
        have hget : Q₂.support[Q₂.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v₂ := by
          have : Q₂.support[Q₂.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              Q₂.support[Q₂.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
          exact this.trans hL
        have hadj : Γ.adj.Adj (Q₂.support[Q₂.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) v₂ := by
          convert hstep using 1
          exact hget.symm
        exact Γ.not_inStrictInner_of_adj_not_inClosedInner hC₁.1
          (hQ₂_out (Q₂.length - 1) (by omega) (by omega) (by omega)) hadj
      have hP₂_not : ∀ w ∈ P₂.support, ¬ Γ.InStrictInner C₁ w :=
        tree_path_avoid_inStrictInner Γ hTadj hacyc hC₁ P₁ hP₁ hC₁_inter hv₂ P₂ hP₂ hv₂_not hu₂_not
      -- Pick `z₀` in `InsideFlag C₁` at `Q₁[1]` (which is outside `InClosedInner C₂`).
      have hq1_onC₁ : Γ.OnCycleVert C₁ (Q₁.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
        (hC₁_on _).mpr ((hL₁_verts _).mpr (Or.inl (List.getElem_mem _)))
      obtain ⟨z₀, hz₀_lab, hz₀_in1⟩ := Γ.exists_insideFlag_of_onCycleVert hC₁ hq1_onC₁
      have hz₀_out2 : ¬ Γ.InsideFlag C₂ z₀ :=
        Γ.not_insideFlag_of_not_inClosedInner (hQ₁_out 1 (by omega) (by omega) (by omega)) hz₀_lab
      -- Verify no edge of `C₂ \ C₁` lies in `InsideFlag C₁`.
      refine Γ.insideFlag_disjoint_of_edges_not_inside hC₁ z₀ hz₀_in1 hz₀_out2 fun z hzC₂ hznotC₁ => ?_
      obtain ⟨e, heL₂, ⟨hreal_z, x, y, hlx, hly, hxy_eq⟩⟩ :=
        (Γ.onCycle_iff_vCycleHasEdge hC₂ hC₂_len hC₂_lab z).mp hzC₂
      have hnot_in_of_end : (¬ Γ.InClosedInner C₁ x ∨ ¬ Γ.InClosedInner C₁ y) → ¬ Γ.InsideFlag C₁ z := by
        rintro (hx | hy)
        · exact Γ.not_insideFlag_of_not_inClosedInner hx hlx
        · intro hin
          have ht0_in : Γ.InsideFlag C₁ (Γ.map.t0 z) := fun hsf =>
            hin (Relation.EqvGen.trans _ _ _ hsf (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (Γ.map_valid.1.1.t0_t0 z).symm))))
          exact Γ.not_insideFlag_of_not_inClosedInner hy hly ht0_in
      rcases (hL₂_edges e).mp heL₂ with heQ₂ | heP₂
      · obtain ⟨m, hm, he_eq⟩ := walk_edge_to_idx Q₂ heQ₂
        have hxy_m : (x = Q₂.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
                      y = Q₂.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∨
                     (x = Q₂.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
                      y = Q₂.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
          Sym2.eq_iff.mp (hxy_eq.symm.trans he_eq)
        apply hnot_in_of_end
        by_cases hm0 : m = 0
        · have hout := hQ₂_out (m + 1) (by omega) (by omega) (by omega)
          rcases hxy_m with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact Or.inr hout
          · exact Or.inl hout
        · have hout := hQ₂_out m (by omega) (by omega) (by omega)
          rcases hxy_m with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact Or.inl hout
          · exact Or.inr hout
      · have hxy_P₂ : s(x, y) ∈ P₂.edges := hxy_eq ▸ heP₂
        have hx_P₂ : x ∈ P₂.support := P₂.fst_mem_support_of_mem_edges hxy_P₂
        have hy_P₂ : y ∈ P₂.support := P₂.snd_mem_support_of_mem_edges hxy_P₂
        apply hnot_in_of_end
        by_contra hboth
        push Not at hboth
        have hx_on : Γ.OnCycleVert C₁ x := hboth.1.resolve_right (hP₂_not x hx_P₂)
        have hy_on : Γ.OnCycleVert C₁ y := hboth.2.resolve_right (hP₂_not y hy_P₂)
        have hx_P₁ : x ∈ P₁.support := (hC₁_inter x (walk_verts_sub_T P₂ hv₂ x hx_P₂)).mp hx_on
        have hy_P₁ : y ∈ P₁.support := (hC₁_inter y (walk_verts_sub_T P₂ hv₂ y hy_P₂)).mp hy_on
        have hxy_P₁ : s(x, y) ∈ P₁.edges :=
          tree_edge_mem_path_of_ends hacyc P₁ hP₁ (P₂.adj_of_mem_edges hxy_P₂) hx_P₁ hy_P₁
        exact hznotC₁ ((Γ.onCycle_iff_vCycleHasEdge hC₁ hC₁_len hC₁_lab z).mpr
          ⟨s(x, y), (hL₁_edges _).mpr (Or.inr hxy_P₁), hreal_z, x, y, hlx, hly, rfl⟩)

/-! ## Part 4: Regret Cycles in a Workspace and Claims 11.1–11.2 -/

namespace FlpszInstance

/-- Bundled regret cycle data for a single regret segment `seg = (e, (a, b))` with respect to a
spanning tree `T` of the boundary column `c_bnd`. -/
public structure RegretCycleData (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ : ℕ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (T : FinSimpleGraph) (seg : (ℕ × ℕ) × ℕ × ℕ) where
  u : ℕ
  v : ℕ
  Q : I.D.plane.adj.Walk u v
  P_T : T.adj.Walk v u
  L : List ℕ
  C : List (Fin I.D.plane.map.F)
  huT : u ∈ T.verts
  hvT : v ∈ T.verts
  huv : u ≠ v
  hQ_path : Q.IsPath
  hQ_len : 2 ≤ Q.length
  hQ_len_eq : Q.length = seg.2.2 - seg.2.1
  hQ_get : ∀ (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
    (_hab : seg.2.1 ≤ seg.2.2) (_hb : seg.2.2 ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length)
    (k : ℕ) (hk : k ≤ Q.length),
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + k]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hQ_supp : ∀ w, w ∈ Q.support ↔ w ∈ I.segVerts M' seg
  hQ_int_band : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
    Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁
  hQ_int_notT : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
    Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ T.verts
  hQ_quad : ∀ w ∈ Q.support, ∃ r c : Fin (2 * q),
    Workspace.inQuadrant q y r c ∧ w ∈ W.cell r c
  hP_T_path : P_T.IsPath
  hL : I.D.plane.IsVertexCycle L
  hC : I.D.plane.IsRealCycle C
  hC_len : C.length = L.length
  hC_lab : ∀ (i : ℕ) (hi : i < L.length),
    I.D.plane.map.lab (C[i]'(hC_len.symm ▸ hi)) = some (L[i]'hi)
  hC_on : ∀ w, I.D.plane.OnCycleVert C w ↔ w ∈ L
  hL_verts : ∀ w, w ∈ L ↔ w ∈ Q.support ∨ w ∈ P_T.support
  hL_edges : ∀ e', PlaneGraph.vCycleHasEdge L e' ↔ e' ∈ Q.edges ∨ e' ∈ P_T.edges
  hv00_out : ∀ w ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ I.D.plane.InClosedInner C w
  hopp_out : ∀ (hc : regretOppCol q ℓ d₁ side y < 2 * q) (r : Fin (2 * q)),
    ∀ w ∈ W.cell r ⟨regretOppCol q ℓ d₁ side y, hc⟩, ¬ I.D.plane.InClosedInner C w

/-- Helper: every vertex on `W.ambient.cell 0 0` touching `outerFace` is outside `InClosedInner C`
for any cycle `C` staying inside `W.verts`. -/
private theorem exists_v00_out_of_sub_workspace {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C)
    (hC_W : ∀ v, Γ.OnCycleVert C v → v ∈ W.verts) :
    ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner C v₀ := by
  obtain ⟨v₀, hv₀_c, hv₀_of⟩ := W.ambient.outer_cell
  refine ⟨v₀, hv₀_c, ?_⟩
  rintro (hon | hstr)
  · rcases (W.mem_verts_iff v₀).mp (hC_W v₀ hon) with ⟨r, c, hvc⟩
    exact Finset.disjoint_left.mp (W.ambient.cell_disj ⟨0, by omega⟩ ⟨0, by omega⟩
      ⟨r.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩
      (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv₀_c hvc
  · exact Γ.not_inStrictInner_of_onOuterFace hC.1 hv₀_of hstr

/-- Construct the regret cycle `RegretCycleData` for any regret `seg ∈ I.regretSegs W ℓ d₁ d₂ side y M'`
given a spanning tree `T` of column `regretBndCol q ℓ d₁ side y`. -/
public theorem exists_regret_cycle (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M) (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    {T : FinSimpleGraph}
    (hTv : T.verts = colVerts W ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩)
    (hTadj : T.adj ≤ I.D.plane.adj)
    (hTconn : ∀ u ∈ T.verts, ∀ v ∈ T.verts, T.adj.Reachable u v)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)) :
    Nonempty (I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg) := by
  classical
  let M' := I.repWitness M
  rcases seg with ⟨e, ⟨a, b⟩⟩
  have hreg : I.IsRegretSeg W ℓ d₁ d₂ side y M' e a b :=
    (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' e a b).mp hseg
  obtain ⟨⟨hann, hquad, ⟨hp, khit, hkhitL, hak_hit, hkb_hit, hvhit⟩⟩, ⟨_, _, hbL, ha_bd, hb_bd⟩⟩ := hreg
  obtain ⟨_, hab, _, _, _, _, _, hint⟩ := hann
  obtain ⟨_, _, hq_all⟩ := hquad
  set w := M'.varphi e.1 e.2 hp.1 hp.2
  have hw_path : w.IsPath := M'.varphi_isPath e.1 e.2 hp.1 hp.2
  -- Extract simple path `Q` in `I.D.plane` corresponding to `walkSlice w a b`.
  set sl := walkSlice w a b (by omega) hbL
  have hsl_plane : ∀ x y', s(x, y') ∈ sl.2.2.edges → I.D.plane.adj.Adj x y' := by
    intro x y' he'
    have hmem_w := walkSlice_edges_subset w a b (by omega) hbL _ he'
    have hx_sl : x ∈ sl.2.2.support := sl.2.2.fst_mem_support_of_mem_edges he'
    obtain ⟨k, hk, hak, hkb, rfl⟩ := (mem_walkSlice_support_iff w a b (by omega) hbL x).mp hx_sl
    have hvk_band : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₁ := by
      by_cases hka : k = a
      · subst hka
        cases side <;> dsimp only at ha_bd
        · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, ha_bd⟩
        · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, ha_bd⟩
      · by_cases hkb' : k = b
        · subst hkb'
          cases side <;> dsimp only at hb_bd
          · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, hb_bd⟩
          · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, hb_bd⟩
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hint k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
          exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩
    have hreal_adj : M'.realization.adj.Adj _ y' := ⟨e, hp, hmem_w⟩
    exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _ hreal_adj (Or.inl hvk_band)
  -- Lift `sl.2.2` to `Q : I.D.plane.adj.Walk sl.1 sl.2.1` with identical support!
  have hlift_walk : ∀ {s' t' : ℕ} (p : I.repGraph.graph.adj.Walk s' t'),
      (∀ x y', s(x, y') ∈ p.edges → I.D.plane.adj.Adj x y') →
      ∃ Q : I.D.plane.adj.Walk s' t', Q.support = p.support := by
    intro s' t' p
    induction p with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons x y' z hxy rest ih =>
      intro hpl
      have h1 : I.D.plane.adj.Adj x y' := hpl x y' (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self)
      obtain ⟨Q', hQ'⟩ := ih (fun a' b' he => hpl a' b' (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
      exact ⟨.cons h1 Q', by simp [hQ']⟩
  obtain ⟨Q, hQ_eq⟩ := hlift_walk sl.2.2 hsl_plane
  have hQ_path : Q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hQ_eq]
    exact (walkSlice_isPath w a b (by omega) hbL hw_path).support_nodup
  have hQ_len_eq : Q.length = b - a := by
    have h1 := SimpleGraph.Walk.length_support Q
    have h2 : sl.2.2.support.length = b - a + 1 := by
      rw [walkSlice_support, List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
    rw [hQ_eq] at h1; omega
  have hQ_get : ∀ (k : ℕ) (hk : k ≤ Q.length),
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      w.support[a + k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro k hk
    have hsup : Q.support = (w.support.drop a).take (b - a + 1) := hQ_eq.trans (walkSlice_support w a b (by omega) hbL)
    have hlt : k < ((w.support.drop a).take (b - a + 1)).length := by
      rw [← hsup, SimpleGraph.Walk.length_support]; omega
    trans ((w.support.drop a).take (b - a + 1))[k]'hlt
    · congr 1
    · simp only [List.getElem_take, List.getElem_drop]
  -- `khit` cannot be `a` or `b` because `Frame[ℓ ± d₂]` is disjoint from `Frame[ℓ ± d₁]`, so `2 ≤ Q.length`.
  have hQ_len : 2 ≤ Q.length := by
    have hne_a : khit ≠ a := by
      intro heq; subst heq
      cases side <;> dsimp only at ha_bd hvhit
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ ℓ + d₂)) ha_bd hvhit
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ ℓ - d₂)) ha_bd hvhit
    have hne_b : khit ≠ b := by
      intro heq; subst heq
      cases side <;> dsimp only at hb_bd hvhit
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ ℓ + d₂)) hb_bd hvhit
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ ℓ - d₂)) hb_bd hvhit
    omega
  -- Helper: every vertex `w[k]` (`a ≤ k ≤ b`) lies in `M'.realization.verts`, hence in `vacantRow`.
  have hmem_M' : ∀ k (hk : k ≤ w.length), a ≤ k → k ≤ b →
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ M'.realization.verts := by
    intro k hk _ _
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
    · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp.1, hp.2⟩
    · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]
      exact List.getElem_mem _
  -- Endpoints `sl.1 = w[a]` and `sl.2.1 = w[b]` lie in `colVerts W c_bnd = T.verts` and are distinct!
  have hend_in_T : ∀ (k : ℕ) (hk : k ≤ w.length), a ≤ k → k ≤ b →
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        (match side with | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁)) →
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ T.verts := by
    intro k hk hak hkb hbd
    obtain ⟨r, c, hqy, hvc⟩ := hq_all k hk hak hkb
    have hvr : Workspace.vacantRow q ℓ d₁ α r := by
      cases side <;> dsimp only at hbd
      · rcases (W.mem_frameVerts_iff (ℓ + d₁) _).mp hbd with ⟨r', c', hfr', hvc'⟩
        have : (r', c') = (r, c) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj r' c' r c hne) hvc' hvc
        rcases Prod.mk.inj this with ⟨hr', hc'⟩; rw [hr', hc'] at hfr'
        exact hvac _ (hmem_M' k hk hak hkb) r c ⟨ℓ + d₁, by omega, le_rfl, hfr'⟩ hvc
      · rcases (W.mem_frameVerts_iff (ℓ - d₁) _).mp hbd with ⟨r', c', hfr', hvc'⟩
        have : (r', c') = (r, c) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj r' c' r c hne) hvc' hvc
        rcases Prod.mk.inj this with ⟨hr', hc'⟩; rw [hr', hc'] at hfr'
        exact hvac _ (hmem_M' k hk hak hkb) r c ⟨ℓ - d₁, le_rfl, by omega, hfr'⟩ hvc
    have hceq : c.1 = regretBndCol q ℓ d₁ side y := by
      cases side <;> dsimp only [regretBndCol] at hbd ⊢
      · exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) le_rfl y hqy hvr hvc).mp hbd
      · exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α le_rfl (by omega) y hqy hvr hvc).mp hbd
    have hr_int : 1 ≤ r.1 ∧ r.1 + 1 < 2 * q := by dsimp only [Workspace.vacantRow] at hvr; omega
    rw [hTv, mem_colVerts_iff]
    exact ⟨r, hr_int.1, hr_int.2, by convert hvc using 2; exact Fin.ext hceq.symm⟩
  have huT : sl.1 ∈ T.verts := by
    have h1 : sl.1 = w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) := walkSlice_fst w a b (by omega) hbL
    rw [h1]; exact hend_in_T a (by omega) le_rfl (by omega) ha_bd
  have hvT : sl.2.1 ∈ T.verts := by
    have h2 : sl.2.1 = w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := walkSlice_snd w a b (by omega) hbL
    rw [h2]; exact hend_in_T b hbL (by omega) le_rfl hb_bd
  have huv : sl.1 ≠ sl.2.1 := by
    have h1 : sl.1 = w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) := walkSlice_fst w a b (by omega) hbL
    have h2 : sl.2.1 = w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := walkSlice_snd w a b (by omega) hbL
    intro heq
    have heq' : w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) := h1.symm.trans (heq.trans h2)
    have hinj := List.nodup_iff_injective_getElem.mp hw_path.support_nodup
    have := Fin.mk.inj (hinj (a₁ := ⟨a, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨b, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq')
    omega
  -- Internal vertices of `Q` lie in `W.strictBandVerts ℓ d₁` and strictly between `c_bnd` and `c_opp`.
  have hQ_int_band : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
    intro k hk hk0 hkL
    rw [hQ_get k hk]
    exact hint (a + k) (by omega) (by omega) (by omega)
  have hQ_int_col : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ (r c : Fin (2 * q)) (t : ℕ), ℓ - d₁ < t ∧ t < ℓ + d₁ ∧
        c.1 = regretFrameCol q y t ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c := by
    intro k hk hk0 hkL
    have hstr := hQ_int_band k hk hk0 hkL
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr with ⟨t, ht1, ht2, hvt⟩
    obtain ⟨r, c, hqy, hvc⟩ := hq_all (a + k) (by omega) (by omega) (by omega)
    rw [← hQ_get k hk] at hvc
    have hvr : Workspace.vacantRow q ℓ d₁ α r := by
      rcases (W.mem_frameVerts_iff t _).mp hvt with ⟨r', c', hfr', hvc'⟩
      have : (r', c') = (r, c) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj r' c' r c hne) hvc' hvc
      rcases Prod.mk.inj this with ⟨hr', hc'⟩; rw [hr', hc'] at hfr'
      have hmem := hmem_M' (a + k) (by omega) (by omega) (by omega)
      rw [← hQ_get k hk] at hmem
      exact hvac _ hmem r c ⟨t, by omega, by omega, hfr'⟩ hvc
    have hceq := (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy hvr hvc).mp hvt
    exact ⟨r, c, t, ht1, ht2, hceq, hvc⟩
  have hQ_int_notT : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ T.verts := by
    intro k hk hk0 hkL hmemT
    rw [hTv, mem_colVerts_iff] at hmemT
    rcases hmemT with ⟨r', _, _, hvr'⟩
    obtain ⟨r, c, t, ht1, ht2, hceq, hvc⟩ := hQ_int_col k hk hk0 hkL
    have heq : (r, c) = (r', ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc hvr'
    have hc_bnd : c.1 = regretBndCol q ℓ d₁ side y := congrArg (fun p => p.2.1) heq
    cases hgr : regretGoesRight side y
    · have := (regretCol_order_left hℓd₁ (by omega) side y hgr).2 t ht1 ht2; omega
    · have := (regretCol_order_right hℓd₁ (by omega) side y hgr).2 t ht1 ht2; omega
  -- Take a simple path `P_T` in `T` from `sl.2.1` to `sl.1`.
  obtain ⟨w_T⟩ := hTconn sl.2.1 hvT sl.1 huT
  let P_T : T.adj.Walk sl.2.1 sl.1 := w_T.toPath.1
  have hP_T_path : P_T.IsPath := w_T.toPath.2
  have hP_T_pos : 1 ≤ P_T.length := walk_len_pos_of_ne P_T huv.symm
  -- Lift `P_T` to `I.D.plane` with identical support and edges.
  have hlift_T : ∀ {x z : ℕ} (p : T.adj.Walk x z),
      ∃ p' : I.D.plane.adj.Walk x z, p'.support = p.support ∧ p'.edges = p.edges ∧ p'.length = p.length := by
    intro x z p
    induction p with
    | nil => exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x₁ x₂ x₃ h12 rest ih =>
      obtain ⟨p', hs, he, hl⟩ := ih
      exact ⟨.cons (hTadj h12) p', by simp [hs], by simp [he], by simp [hl]⟩
  obtain ⟨P_plane, hPp_supp, hPp_edges, hPp_len⟩ := hlift_T P_T
  have hPp_path : P_plane.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hPp_supp]; exact hP_T_path.support_nodup
  have hdisj_Q_P : ∀ x ∈ Q.support.tail.dropLast, x ∉ P_plane.support := by
    intro x hx hxp
    rw [hPp_supp] at hxp
    have hxT : x ∈ T.verts := walk_verts_sub_T P_T hvT x hxp
    have hx_sup : x ∈ Q.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    have hne := walk_mem_intern_ne_ends (G := I.D.plane.toFinSimpleGraph) Q hQ_path hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_sup
    have hlenQ := SimpleGraph.Walk.length_support Q
    have hk0 : 0 < k := by
      by_contra h; have hk0' : k = 0 := by omega
      have hget : Q.support[k]'hk = sl.1 := by
        have : Q.support[k]'hk = Q.support[0]'(by omega) := by congr 1
        exact this.trans (walk_support_zero Q)
      exact hne.1 hget
    have hkL : k < Q.length := by
      by_contra h; have hkL' : k = Q.length := by omega
      have hlast := SimpleGraph.Walk.getLast_support Q
      rw [List.getLast_eq_getElem] at hlast
      have hL : Q.support[Q.length]'(by omega) = sl.2.1 := by simpa only [hlenQ, Nat.add_sub_cancel] using hlast
      have hget : Q.support[k]'hk = sl.2.1 := by
        have : Q.support[k]'hk = Q.support[Q.length]'(by omega) := by congr 1
        exact this.trans hL
      exact hne.2 hget
    exact hQ_int_notT k (by omega) hk0 hkL hxT
  obtain ⟨hL, hL_verts', hL_edges'⟩ :=
    PlaneGraph.isVertexCycle_of_two_paths Q P_plane hQ_path hPp_path huv hdisj_Q_P (by omega)
  set L := Q.support.dropLast ++ P_plane.support.dropLast
  obtain ⟨C, hC, hC_len, hC_lab, hC_on⟩ :=
    I.D.plane.realCycle_of_cycleVerts L hL.1 hL.2.1 (fun i => hL.2.2 i.1 i.2)
  have hL_verts : ∀ x, x ∈ L ↔ x ∈ Q.support ∨ x ∈ P_T.support := fun x => by
    rw [hL_verts' x, hPp_supp]
  have hL_edges : ∀ e', PlaneGraph.vCycleHasEdge L e' ↔ e' ∈ Q.edges ∨ e' ∈ P_T.edges := fun e' => by
    rw [hL_edges' e', hPp_edges]
  -- Every vertex of `L` lies in `W.verts` and in the bounding box avoiding `c_opp`!
  have hL_W : ∀ x, I.D.plane.OnCycleVert C x → x ∈ W.verts := by
    intro x hx
    rcases (hL_verts x).mp ((hC_on x).mp hx) with hxQ | hxP
    · rw [hQ_eq] at hxQ
      obtain ⟨k, hk, hak, hkb, rfl⟩ := (mem_walkSlice_support_iff w a b (by omega) hbL x).mp hxQ
      obtain ⟨r, c, _, hvc⟩ := hq_all k hk hak hkb
      exact W.cell_sub_verts r c hvc
    · have hxT : x ∈ T.verts := walk_verts_sub_T P_T hvT x hxP
      rw [hTv, mem_colVerts_iff] at hxT
      rcases hxT with ⟨r, _, _, hvr⟩
      exact W.cell_sub_verts r _ hvr
  have hv0_ex := exists_v00_out_of_sub_workspace W hC hL_W
  -- Bounding box for `not_inClosedInner_outside_ambient_rect`:
  have hbox_out : (∀ x ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ I.D.plane.InClosedInner C x) ∧
      (∀ (hc : regretOppCol q ℓ d₁ side y < 2 * q) (r : Fin (2 * q)),
        ∀ x ∈ W.cell r ⟨regretOppCol q ℓ d₁ side y, hc⟩, ¬ I.D.plane.InClosedInner C x) := by
    cases hgr : regretGoesRight side y
    · -- `c_opp < c_bnd`: all vertices of `L` have workspace column in `[c_opp + 1, c_bnd]`.
      have hcol_ord := regretCol_order_left hℓd₁ (by omega) side y hgr
      have hlt_bnd := regretBndCol_lt hℓd₁ (by omega) side y
      have hlt_opp := regretOppCol_lt hℓd₁ (by omega) side y
      have hlt_ob : regretOppCol q ℓ d₁ side y < regretBndCol q ℓ d₁ side y := by
        have := hcol_ord.2 ℓ (by omega) (by omega); omega
      have hH_box : ∀ x, I.D.plane.OnCycleVert C x →
          ∃ p : Fin (2 * q + 4) × Fin (2 * q + 4),
            2 ≤ p.1.1 ∧ p.1.1 ≤ 2 * q + 1 ∧
            regretOppCol q ℓ d₁ side y + 3 ≤ p.2.1 ∧ p.2.1 ≤ regretBndCol q ℓ d₁ side y + 2 ∧
            x ∈ W.ambient.cell p.1 p.2 := by
        intro x hx
        rcases (hL_verts x).mp ((hC_on x).mp hx) with hxQ | hxP
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxQ
          have hlenQ := SimpleGraph.Walk.length_support Q
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : Q.support[0]'(by omega) = sl.1 := walk_support_zero Q
            rw [h0]
            have hT' := huT; rw [hTv, mem_colVerts_iff] at hT'
            rcases hT' with ⟨r, _, _, hvr⟩
            exact ⟨(⟨r.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by omega⟩),
              by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvr⟩
          · by_cases hkL : k = Q.length
            · subst hkL
              have hlast := SimpleGraph.Walk.getLast_support Q
              rw [List.getLast_eq_getElem] at hlast
              have hL' : Q.support[Q.length]'(by omega) = sl.2.1 := by
                simpa only [hlenQ, Nat.add_sub_cancel] using hlast
              rw [hL']
              have hT' := hvT; rw [hTv, mem_colVerts_iff] at hT'
              rcases hT' with ⟨r, _, _, hvr⟩
              exact ⟨(⟨r.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by omega⟩),
                by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvr⟩
            · obtain ⟨r, c, t, ht1, ht2, hceq, hvc⟩ := hQ_int_col k (by omega) (by omega) (by omega)
              have hord := hcol_ord.2 t ht1 ht2
              exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩),
                by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvc⟩
        · have hxT : x ∈ T.verts := walk_verts_sub_T P_T hvT x hxP
          rw [hTv, mem_colVerts_iff] at hxT
          rcases hxT with ⟨r, _, _, hvr⟩
          exact ⟨(⟨r.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by omega⟩),
            by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvr⟩
      have hOut := W.not_inClosedInner_outside_ambient_rect hC
        (ar_lo := 2) (ar_hi := 2 * q + 1)
        (ac_lo := regretOppCol q ℓ d₁ side y + 3) (ac_hi := regretBndCol q ℓ d₁ side y + 2)
        (by omega) (by omega) (by omega) (by omega) hH_box hv0_ex
      exact ⟨fun x hx => hOut (⟨0, by omega⟩, ⟨0, by omega⟩) (Or.inl (by dsimp; omega)) x hx,
        fun hc r x hx => hOut (⟨r.1 + 2, by omega⟩, ⟨regretOppCol q ℓ d₁ side y + 2, by omega⟩)
          (Or.inr (Or.inr (Or.inl (by dsimp; omega)))) x hx⟩
    · -- `c_bnd < c_opp`: all vertices of `L` have workspace column in `[c_bnd, c_opp - 1]`.
      have hcol_ord := regretCol_order_right hℓd₁ (by omega) side y hgr
      have hlt_bnd := regretBndCol_lt hℓd₁ (by omega) side y
      have hlt_opp := regretOppCol_lt hℓd₁ (by omega) side y
      have hlt_bo : regretBndCol q ℓ d₁ side y < regretOppCol q ℓ d₁ side y := by
        have := hcol_ord.2 ℓ (by omega) (by omega); omega
      have hH_box : ∀ x, I.D.plane.OnCycleVert C x →
          ∃ p : Fin (2 * q + 4) × Fin (2 * q + 4),
            2 ≤ p.1.1 ∧ p.1.1 ≤ 2 * q + 1 ∧
            regretBndCol q ℓ d₁ side y + 2 ≤ p.2.1 ∧ p.2.1 ≤ regretOppCol q ℓ d₁ side y + 1 ∧
            x ∈ W.ambient.cell p.1 p.2 := by
        intro x hx
        rcases (hL_verts x).mp ((hC_on x).mp hx) with hxQ | hxP
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxQ
          have hlenQ := SimpleGraph.Walk.length_support Q
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : Q.support[0]'(by omega) = sl.1 := walk_support_zero Q
            rw [h0]
            have hT' := huT; rw [hTv, mem_colVerts_iff] at hT'
            rcases hT' with ⟨r, _, _, hvr⟩
            exact ⟨(⟨r.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by omega⟩),
              by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvr⟩
          · by_cases hkL : k = Q.length
            · subst hkL
              have hlast := SimpleGraph.Walk.getLast_support Q
              rw [List.getLast_eq_getElem] at hlast
              have hL' : Q.support[Q.length]'(by omega) = sl.2.1 := by
                simpa only [hlenQ, Nat.add_sub_cancel] using hlast
              rw [hL']
              have hT' := hvT; rw [hTv, mem_colVerts_iff] at hT'
              rcases hT' with ⟨r, _, _, hvr⟩
              exact ⟨(⟨r.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by omega⟩),
                by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvr⟩
            · obtain ⟨r, c, t, ht1, ht2, hceq, hvc⟩ := hQ_int_col k (by omega) (by omega) (by omega)
              have hord := hcol_ord.2 t ht1 ht2
              exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩),
                by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvc⟩
        · have hxT : x ∈ T.verts := walk_verts_sub_T P_T hvT x hxP
          rw [hTv, mem_colVerts_iff] at hxT
          rcases hxT with ⟨r, _, _, hvr⟩
          exact ⟨(⟨r.1 + 2, by omega⟩, ⟨regretBndCol q ℓ d₁ side y + 2, by omega⟩),
            by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hvr⟩
      have hOut := W.not_inClosedInner_outside_ambient_rect hC
        (ar_lo := 2) (ar_hi := 2 * q + 1)
        (ac_lo := regretBndCol q ℓ d₁ side y + 2) (ac_hi := regretOppCol q ℓ d₁ side y + 1)
        (by omega) (by omega) (by omega) (by omega) hH_box hv0_ex
      exact ⟨fun x hx => hOut (⟨0, by omega⟩, ⟨0, by omega⟩) (Or.inl (by dsimp; omega)) x hx,
        fun hc r x hx => hOut (⟨r.1 + 2, by omega⟩, ⟨regretOppCol q ℓ d₁ side y + 2, by omega⟩)
          (Or.inr (Or.inr (Or.inr (by dsimp; omega)))) x hx⟩
  refine ⟨⟨sl.1, sl.2.1, Q, P_T, L, C, huT, hvT, huv, hQ_path, hQ_len, hQ_len_eq,
    fun _ _ _ => hQ_get, ?_, hQ_int_band, hQ_int_notT,
    ?_, hP_T_path, hL, hC, hC_len, hC_lab, hC_on, hL_verts, hL_edges, hbox_out.1, hbox_out.2⟩⟩
  · intro x
    rw [hQ_eq, I.mem_segVerts_iff M' hp (by omega) hbL, mem_walkSlice_support_iff]
  · intro x hx
    rw [hQ_eq] at hx
    obtain ⟨k, hk, hak, hkb, rfl⟩ := (mem_walkSlice_support_iff w a b (by omega) hbL x).mp hx
    exact hq_all k hk hak hkb

/-- **Claim 11.1** (`[FLPSZ, Claim 11.1]`, `claim:laminar`, p. 60):
For any two distinct regrets `seg₁ ≠ seg₂` in `I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)`,
their regret cycles `D₁, D₂` (built from the same spanning tree `T`) form a laminar family:
either `InsideFlag D₁.C ⊊ InsideFlag D₂.C`, or `InsideFlag D₂.C ⊊ InsideFlag D₁.C`, or their
inner flag sets are disjoint. Moreover, if any internal vertex of `D₁.Q` lies in
`InStrictInner D₂.C`, then `InsideFlag D₁.C ⊊ InsideFlag D₂.C`. -/
public theorem claim_11_1_laminar (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ}
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    {T : FinSimpleGraph} (hTadj : T.adj ≤ I.D.plane.adj)
    (hacyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q)
    {seg₁ seg₂ : (ℕ × ℕ) × ℕ × ℕ}
    (h1 : seg₁ ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    (h2 : seg₂ ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    (hne : seg₁ ≠ seg₂)
    (D₁ : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg₁)
    (D₂ : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg₂) :
    let StrictSub := fun (A B : List (Fin I.D.plane.map.F)) =>
      (∀ f, I.D.plane.InsideFlag A f → I.D.plane.InsideFlag B f) ∧
      ∃ f, I.D.plane.InsideFlag B f ∧ ¬ I.D.plane.InsideFlag A f
    (StrictSub D₁.C D₂.C ∨ StrictSub D₂.C D₁.C ∨
      ∀ f, I.D.plane.InsideFlag D₁.C f → ¬ I.D.plane.InsideFlag D₂.C f) ∧
    (∀ k (hk : k ≤ D₁.Q.length), 0 < k → k < D₁.Q.length →
      I.D.plane.InStrictInner D₂.C (D₁.Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      StrictSub D₁.C D₂.C) := by
  let M' := I.repWitness M
  have hc1 : seg₁ ∈ I.crossingSegs W ℓ d₁ d₂ side y M' := I.regretSegs_subset_crossingSegs _ _ _ _ _ _ _ h1
  have hc2 : seg₂ ∈ I.crossingSegs W ℓ d₁ d₂ side y M' := I.regretSegs_subset_crossingSegs _ _ _ _ _ _ _ h2
  have hQ_disj : ∀ k₁ (hk₁ : k₁ ≤ D₁.Q.length), 0 < k₁ → k₁ < D₁.Q.length →
      ∀ k₂ (hk₂ : k₂ ≤ D₂.Q.length), 0 < k₂ → k₂ < D₂.Q.length →
      D₁.Q.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
      D₂.Q.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro k₁ hk₁ h1a h1b k₂ hk₂ h2a h2b heq
    have hv1 : D₁.Q.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.segVerts M' seg₁ :=
      (D₁.hQ_supp _).mp (List.getElem_mem _)
    have hv2 : D₂.Q.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.segVerts M' seg₂ :=
      (D₂.hQ_supp _).mp (List.getElem_mem _)
    obtain ⟨hp1, hab1, hb1, _, ha1_end, hb1_end, _, _⟩ :=
      ((I.mem_crossingSegs_iff W ℓ d₁ d₂ side y M' seg₁.1 seg₁.2.1 seg₁.2.2).mp hc1).1
    obtain ⟨hp2, hab2, hb2, _, ha2_end, hb2_end, _, _⟩ :=
      ((I.mem_crossingSegs_iff W ℓ d₁ d₂ side y M' seg₂.1 seg₂.2.1 seg₂.2.2).mp hc2).1
    obtain ⟨m₁, hm₁, ham₁, hmb₁, hm1_eq⟩ := (I.mem_segVerts_iff M' hp1 (le_of_lt hab1) hb1 _).mp hv1
    obtain ⟨m₂, hm₂, ham₂, hmb₂, hm2_eq⟩ := (I.mem_segVerts_iff M' hp2 (le_of_lt hab2) hb2 _).mp hv2
    have hdisj_band : Disjoint (W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁)) (W.strictBandVerts ℓ d₁) := by
      rw [Finset.disjoint_left]
      intro v hvE hvS
      rcases (W.mem_strictBandVerts_iff ℓ d₁ v).mp hvS with ⟨t, ht1, ht2, hvt⟩
      rcases Finset.mem_union.mp hvE with hlo | hhi
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ t)) hlo hvt
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ t)) hhi hvt
    have hstr1 := D₁.hQ_int_band k₁ hk₁ h1a h1b
    have hstr2 := D₂.hQ_int_band k₂ hk₂ h2a h2b
    have ham1_lt : seg₁.2.1 < m₁ := by
      by_contra h
      have hmem' : (M'.varphi seg₁.1.1 seg₁.1.2 hp1.1 hp1.2).support[seg₁.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
        have hget : (M'.varphi seg₁.1.1 seg₁.1.2 hp1.1 hp1.2).support[seg₁.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg₁.1.1 seg₁.1.2 hp1.1 hp1.2).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        rw [hget, hm1_eq]; exact hstr1
      exact Finset.disjoint_left.mp hdisj_band ha1_end hmem'
    have hmb1_lt : m₁ < seg₁.2.2 := by
      by_contra h
      have hmem' : (M'.varphi seg₁.1.1 seg₁.1.2 hp1.1 hp1.2).support[seg₁.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
        have hget : (M'.varphi seg₁.1.1 seg₁.1.2 hp1.1 hp1.2).support[seg₁.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg₁.1.1 seg₁.1.2 hp1.1 hp1.2).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        rw [hget, hm1_eq]; exact hstr1
      exact Finset.disjoint_left.mp hdisj_band hb1_end hmem'
    have ham2_lt : seg₂.2.1 < m₂ := by
      by_contra h
      have hmem' : (M'.varphi seg₂.1.1 seg₂.1.2 hp2.1 hp2.2).support[seg₂.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
        have hget : (M'.varphi seg₂.1.1 seg₂.1.2 hp2.1 hp2.2).support[seg₂.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg₂.1.1 seg₂.1.2 hp2.1 hp2.2).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        rw [hget, hm2_eq]; exact hstr2
      exact Finset.disjoint_left.mp hdisj_band ha2_end hmem'
    have hmb2_lt : m₂ < seg₂.2.2 := by
      by_contra h
      have hmem' : (M'.varphi seg₂.1.1 seg₂.1.2 hp2.1 hp2.2).support[seg₂.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
        have hget : (M'.varphi seg₂.1.1 seg₂.1.2 hp2.1 hp2.2).support[seg₂.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg₂.1.1 seg₂.1.2 hp2.1 hp2.2).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        rw [hget, hm2_eq]; exact hstr2
      exact Finset.disjoint_left.mp hdisj_band hb2_end hmem'
    exact I.crossingSegs_intern_disjoint W ℓ d₁ d₂ side y M' hc1 hc2 hne hp1 hp2 m₁ m₂ hm₁ hm₂
      ham1_lt hmb1_lt ham2_lt hmb2_lt (hm1_eq.trans (heq.trans hm2_eq.symm))
  exact I.D.plane.tree_regret_cycles_laminar hTadj hacyc D₁.huT D₁.hvT D₂.huT D₂.hvT
    D₁.Q D₂.Q D₁.hQ_len D₂.hQ_len D₁.hQ_int_notT D₂.hQ_int_notT hQ_disj
    D₁.P_T D₂.P_T D₁.hP_T_path D₂.hP_T_path D₁.L D₂.L D₁.C D₂.C
    D₁.hL D₂.hL D₁.hC D₂.hC D₁.hC_len D₁.hC_lab D₂.hC_len D₂.hC_lab
    D₁.hC_on D₂.hC_on D₁.hL_verts D₂.hL_verts D₁.hL_edges D₂.hL_edges

private theorem walk_step_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k < w.length) :
    s(w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
      w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ w.edges := by
  induction w generalizing k with
  | nil => simp at hk
  | @cons x y z hxy rest ih =>
    cases k with
    | zero =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have h0 : rest.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = y := by cases rest <;> rfl
      rw [h0]
    | succ k' =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; right
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih k' (by simp at hk; omega)

private theorem distCenter_diff_le_one {q x y : ℕ} (h : ((x : ℤ) - y).natAbs ≤ 1) :
    let d := fun k : ℕ => if k < q then q - 1 - k else k - q
    (d x : ℤ) - d y ≤ 1 ∧ (d y : ℤ) - d x ≤ 1 := by
  dsimp only
  rcases Int.natAbs_eq ((x : ℤ) - y) with he | he <;> split_ifs <;> omega

private theorem inFrame_eq_max_distCenter {q t : ℕ} {i j : Fin (2 * q)}
    (hfr : Workspace.inFrame q t i j) :
    t = max (if i.1 < q then q - 1 - i.1 else i.1 - q)
            (if j.1 < q then q - 1 - j.1 else j.1 - q) := by
  have htq := hfr.1
  have hi := i.2
  have hj := j.2
  rcases hfr.2 with ⟨hr, hc1, hc2⟩ | ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩ | ⟨hc, hr1, hr2⟩ <;>
    (split_ifs <;> omega)

private def sideFrame (ℓ d : ℕ) : Workspace.SegmentSide → ℕ
  | .exterior => ℓ + d
  | .interior => ℓ - d

/-- Discrete IVT helper: if a walk `w` in `I.repGraph` stays in quadrant `y` and vacant rows
from index `a` to `kv`, starts on `Frame[ℓ ± d₁]` (according to `side`), reaches `Frame[t_step]`
with `ℓ - d₂ < t_step < ℓ + d₂` at `kv`, and steps along `I.D.plane` edges, then it must hit
`Frame[ℓ ± d₂]` at some index `k ∈ [a, kv]`. -/
private theorem exists_hit_d2_on_walk (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α t_step : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (ht_band : ℓ - d₂ < t_step ∧ t_step < ℓ + d₂)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {s t : ℕ} (w : I.repGraph.graph.adj.Walk s t)
    {a kv : ℕ} (hakv : a ≤ kv) (hkv_le : kv ≤ w.length)
    (hcol_at : ∀ k (hk : k ≤ w.length), a ≤ k → k ≤ kv →
      ∃ (rk ck : Fin (2 * q)), Workspace.inQuadrant q y rk ck ∧
        Workspace.vacantRow q ℓ d₁ α rk ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rk ck)
    (hstep_plane : ∀ k (hk : k < w.length), a ≤ k → k < kv →
      I.D.plane.adj.Adj (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (ha_side : w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
      W.frameVerts (sideFrame ℓ d₁ side))
    (hkv_fr : w.support[kv]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts t_step) :
    ∃ (k : ℕ) (hk : k ≤ w.length), a ≤ k ∧ k ≤ kv ∧
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        W.frameVerts (sideFrame ℓ d₂ side) := by
  classical
  set c_target := regretFrameCol q y (sideFrame ℓ d₂ side)
  obtain ⟨colOf, hcolOf_cell⟩ : ∃ colOf : ℕ → ℕ, ∀ (k : ℕ) (hak : a ≤ k) (hkkv : k ≤ kv),
      ∃ rk : Fin (2 * q), ∃ hc : colOf k < 2 * q,
        Workspace.inQuadrant q y rk ⟨colOf k, hc⟩ ∧
        Workspace.vacantRow q ℓ d₁ α rk ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rk ⟨colOf k, hc⟩ := by
    refine ⟨fun k => if h : k ≤ kv ∧ a ≤ k then
        (Classical.choose (Classical.choose_spec (hcol_at k (by omega) h.2 h.1))).1 else 0,
      fun k hak hkkv => ?_⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (hcol_at k (by omega) hak hkkv))
    set rk := Classical.choose (hcol_at k (by omega) hak hkkv)
    set ck := Classical.choose (Classical.choose_spec (hcol_at k (by omega) hak hkkv))
    have hck : (if h : k ≤ kv ∧ a ≤ k then
        (Classical.choose (Classical.choose_spec (hcol_at k (by omega) h.2 h.1))).1 else 0) = ck.1 :=
      dite_eq_left_of_eq_true (eq_true ⟨hkkv, hak⟩)
    refine ⟨rk, by dsimp only; rw [hck]; exact ck.2, ?_, hspec.2.1, ?_⟩
    · convert hspec.1 using 1; exact Fin.ext hck
    · convert hspec.2.2 using 2; exact Fin.ext hck
  have hcol_a : colOf a = regretBndCol q ℓ d₁ side y := by
    obtain ⟨ra, hca, hqa, hvra, hva⟩ := hcolOf_cell a le_rfl hakv
    change colOf a = regretFrameCol q y (sideFrame ℓ d₁ side)
    cases side with
    | exterior =>
      dsimp only [sideFrame] at ha_side ⊢
      exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) le_rfl y hqa hvra hva).mp ha_side
    | interior =>
      dsimp only [sideFrame] at ha_side ⊢
      exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α le_rfl (by omega) y hqa hvra hva).mp ha_side
  have hcol_kv : colOf kv = regretFrameCol q y t_step := by
    obtain ⟨rkv, hckv, hqkv, hvrkv, hvkv⟩ := hcolOf_cell kv hakv le_rfl
    exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqkv hvrkv hvkv).mp hkv_fr
  have hcol_step : ∀ k, a ≤ k → k < kv → ((colOf k : ℤ) - colOf (k + 1)).natAbs ≤ 1 := by
    intro k hak hkkv
    obtain ⟨r1, hc1, _, _, hv1⟩ := hcolOf_cell k hak (by omega)
    obtain ⟨r2, hc2, _, _, hv2⟩ := hcolOf_cell (k + 1) (by omega) (by omega)
    have hadj := hstep_plane k (by omega) hak hkkv
    rcases W.observation_10_1 r1 ⟨colOf k, hc1⟩ hv1 hadj with ⟨r', c', hv', _, hdj⟩ | ⟨_, hnotW⟩
    · have heq : (r', c') = (r2, ⟨colOf (k + 1), hc2⟩) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' hv2
      rcases Prod.mk.inj heq with ⟨_, hc'⟩
      have hc'v : c'.1 = colOf (k + 1) := congrArg Fin.val hc'
      rwa [← hc'v]
    · exact absurd (W.cell_sub_verts r2 _ hv2) hnotW
  have hhit_col : ∃ k, a ≤ k ∧ k ≤ kv ∧ colOf k = c_target := by
    have hivt_up : ∀ (lo hi : ℕ), lo ≤ hi → colOf lo ≤ c_target → c_target ≤ colOf hi →
        (∀ m, lo ≤ m → m < hi → ((colOf m : ℤ) - colOf (m + 1)).natAbs ≤ 1) →
        ∃ k, lo ≤ k ∧ k ≤ hi ∧ colOf k = c_target := by
      intro lo hi hle hlo hhi hst
      let S := (Finset.Icc lo hi).filter fun m => c_target ≤ colOf m
      have hS_ne : S.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, le_rfl⟩, hhi⟩⟩
      obtain ⟨k, hk_eq⟩ : ∃ k, k = S.min' hS_ne := ⟨S.min' hS_ne, rfl⟩
      rcases Finset.mem_filter.mp (hk_eq ▸ Finset.min'_mem S hS_ne) with ⟨hki, hk_ge⟩
      rcases Finset.mem_Icc.mp hki with ⟨hk1, hk2⟩
      refine ⟨k, hk1, hk2, ?_⟩
      by_cases hkeq : k = lo
      · subst hkeq; omega
      · have hprev_not : ¬ c_target ≤ colOf (k - 1) := fun h => by
          have hmS : k - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
          have := Finset.min'_le S (k - 1) hmS; rw [← hk_eq] at this; omega
        have hst' := hst (k - 1) (by omega) (by omega)
        have hadd : k - 1 + 1 = k := by omega
        rw [hadd] at hst'
        rcases Int.natAbs_eq ((colOf (k - 1) : ℤ) - colOf k) with h | h <;> omega
    have hivt_dn : ∀ (lo hi : ℕ), lo ≤ hi → colOf hi ≤ c_target → c_target ≤ colOf lo →
        (∀ m, lo ≤ m → m < hi → ((colOf m : ℤ) - colOf (m + 1)).natAbs ≤ 1) →
        ∃ k, lo ≤ k ∧ k ≤ hi ∧ colOf k = c_target := by
      intro lo hi hle hhi hlo hst
      let S := (Finset.Icc lo hi).filter fun m => colOf m ≤ c_target
      have hS_ne : S.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, le_rfl⟩, hhi⟩⟩
      obtain ⟨k, hk_eq⟩ : ∃ k, k = S.min' hS_ne := ⟨S.min' hS_ne, rfl⟩
      rcases Finset.mem_filter.mp (hk_eq ▸ Finset.min'_mem S hS_ne) with ⟨hki, hk_le⟩
      rcases Finset.mem_Icc.mp hki with ⟨hk1, hk2⟩
      refine ⟨k, hk1, hk2, ?_⟩
      by_cases hkeq : k = lo
      · subst hkeq; omega
      · have hprev_not : ¬ colOf (k - 1) ≤ c_target := fun h => by
          have hmS : k - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
          have := Finset.min'_le S (k - 1) hmS; rw [← hk_eq] at this; omega
        have hst' := hst (k - 1) (by omega) (by omega)
        have hadd : k - 1 + 1 = k := by omega
        rw [hadd] at hst'
        rcases Int.natAbs_eq ((colOf (k - 1) : ℤ) - colOf k) with h | h <;> omega
    cases hgr : regretGoesRight side y
    · have hord := (regretCol_order_left hℓd₁ (by omega) side y hgr).1
      apply hivt_dn a kv hakv
      · rw [hcol_kv]; cases side <;> dsimp only [c_target, sideFrame]
        · exact le_of_lt (hord (ℓ + d₂) t_step (by omega) (by omega) (by omega) (by omega) ht_band.2)
        · exact le_of_lt (hord (ℓ - d₂) t_step (by omega) (by omega) (by omega) (by omega) ht_band.1)
      · rw [hcol_a]; cases side <;> dsimp only [c_target, regretBndCol, sideFrame]
        · exact le_of_lt (hord (ℓ + d₁) (ℓ + d₂) (by omega) le_rfl (by omega) (by omega) (by omega))
        · exact le_of_lt (hord (ℓ - d₁) (ℓ - d₂) le_rfl (by omega) (by omega) (by omega) (by omega))
      · exact hcol_step
    · have hord := (regretCol_order_right hℓd₁ (by omega) side y hgr).1
      apply hivt_up a kv hakv
      · rw [hcol_a]; cases side <;> dsimp only [c_target, regretBndCol, sideFrame]
        · exact le_of_lt (hord (ℓ + d₁) (ℓ + d₂) (by omega) le_rfl (by omega) (by omega) (by omega))
        · exact le_of_lt (hord (ℓ - d₁) (ℓ - d₂) le_rfl (by omega) (by omega) (by omega) (by omega))
      · rw [hcol_kv]; cases side <;> dsimp only [c_target, sideFrame]
        · exact le_of_lt (hord (ℓ + d₂) t_step (by omega) (by omega) (by omega) (by omega) ht_band.2)
        · exact le_of_lt (hord (ℓ - d₂) t_step (by omega) (by omega) (by omega) (by omega) ht_band.1)
      · exact hcol_step
  obtain ⟨k, hak, hkkv, hk_col⟩ := hhit_col
  obtain ⟨rk, hck, hqk, hvrk, hvk⟩ := hcolOf_cell k hak hkkv
  refine ⟨k, by omega, hak, hkkv, ?_⟩
  cases side <;> dsimp only [c_target, sideFrame] at hk_col ⊢
  · exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqk hvrk hvk).mpr hk_col
  · exact (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqk hvrk hvk).mpr hk_col

/-- **Claim 11.2** (`[FLPSZ, Claim 11.2]`, `claim:nonhitcrossing`, p. 60, strengthened for Claim 11.3):
Any vertex `v ∈ (I.repWitness M).realization.verts` lying strictly inside `D.C` (for a regret
cycle `D` of `seg`) and on an intermediate column `regretStepCol q ℓ d₂ side y i` (`1 ≤ i < 2 * d₂`)
in vacant rows of quadrant `y` MUST belong to the interior of ANOTHER regret
`seg' ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M)` with `seg' ≠ seg`! -/
public theorem claim_11_2_nonhit (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α i : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (hi1 : 1 ≤ i) (hi2 : i < 2 * d₂)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M) (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    {T : FinSimpleGraph}
    (hTv : T.verts = colVerts W ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩)
    {seg : (ℕ × ℕ) × ℕ × ℕ}
    (hseg : seg ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M))
    (D : I.RegretCycleData W ℓ d₁ d₂ side y (I.repWitness M) T seg)
    {v : ℕ} (hvM : v ∈ (I.repWitness M).realization.verts)
    (hv_in : I.D.plane.InStrictInner D.C v)
    {r c : Fin (2 * q)} (hqy : Workspace.inQuadrant q y r c)
    (hvr : Workspace.vacantRow q ℓ d₁ α r)
    (hc_eq : c.1 = regretStepCol q ℓ d₂ side y i)
    (hvc : v ∈ W.cell r c) :
    ∃ seg' ∈ I.regretSegs W ℓ d₁ d₂ side y (I.repWitness M),
      seg' ≠ seg ∧
      ∃ (hp' : seg'.1.1 < seg'.1.2 ∧ H.graph.adj.Adj seg'.1.1 seg'.1.2)
        (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi seg'.1.1 seg'.1.2 hp'.1 hp'.2).length),
        seg'.2.1 < k ∧ k < seg'.2.2 ∧
        ((I.repWitness M).varphi seg'.1.1 seg'.1.2 hp'.1 hp'.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  classical
  let M' := I.repWitness M
  -- `v` lies on `Frame[t_step]` with `ℓ - d₂ < t_step < ℓ + d₂`, hence in `W.strictBandVerts ℓ d₁`.
  set t_step := regretStepFrame ℓ d₂ side i
  have ht_band := regretStepFrame_in_band (by omega : d₂ < ℓ) hi1 hi2 side
  have hv_fr : v ∈ W.frameVerts t_step :=
    (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy hvr hvc).mpr hc_eq
  have hv_str : v ∈ W.strictBandVerts ℓ d₁ :=
    (W.mem_strictBandVerts_iff ℓ d₁ v).mpr ⟨t_step, by omega, by omega, hv_fr⟩
  have hv_band : v ∈ W.frameBandVerts ℓ d₁ :=
    (W.mem_frameBandVerts_iff ℓ d₁ v).mpr ⟨t_step, by omega, by omega, hv_fr⟩
  -- `v` is NOT a terminal of `M'`, so `v` is strictly internal to some edge walk `M'.varphi e`.
  have hv_notT : v ∉ M'.terminals := fun ht =>
    htf.1 v (by rwa [I.repWitness_terminals] at ht)
      ((I.mem_extRegion_iff _ v).mpr (Or.inl hv_band))
  have hex_edge : ∃ (e : ℕ × ℕ) (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2),
      v ∈ (M'.varphi e.1 e.2 hp.1 hp.2).support := by
    rcases Finset.mem_union.mp hvM with ht | hbi
    · exact absurd ht hv_notT
    · rcases Finset.mem_biUnion.mp hbi with ⟨e, _, hve⟩
      split_ifs at hve with hp
      · exact ⟨e, hp, List.mem_toFinset.mp hve⟩
      · simp at hve
  obtain ⟨e, hp, hv_sup⟩ := hex_edge
  set w := M'.varphi e.1 e.2 hp.1 hp.2
  have hw_path : w.IsPath := M'.varphi_isPath e.1 e.2 hp.1 hp.2
  obtain ⟨kv, hkv_sup, hkv_eq⟩ := List.mem_iff_getElem.mp hv_sup
  have hlenw := SimpleGraph.Walk.length_support w
  have h0_not : w.support[0]'(by omega) ∉ W.strictBandVerts ℓ d₁ := by
    have h0 : w.support[0]'(by omega) = M'.phi e.1 := walk_support_zero w
    rw [h0, I.repWitness_phi]
    intro hstr
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr with ⟨t, ht1, ht2, hvt⟩
    have hband : M.phi e.1 ∈ W.frameBandVerts ℓ d₁ :=
      (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩
    exact htf.1 (M.phi e.1) (Finset.mem_image.mpr ⟨e.1, (H.graph.adj_verts e.1 e.2 hp.2).1, rfl⟩)
      ((I.mem_extRegion_iff _ _).mpr (Or.inl hband))
  have hL_not : w.support[w.length]'(by omega) ∉ W.strictBandVerts ℓ d₁ := by
    have hlast := SimpleGraph.Walk.getLast_support w
    rw [List.getLast_eq_getElem] at hlast
    have hL : w.support[w.length]'(by omega) = M'.phi e.2 := by simpa only [hlenw, Nat.add_sub_cancel] using hlast
    rw [hL, I.repWitness_phi]
    intro hstr
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr with ⟨t, ht1, ht2, hvt⟩
    have hband : M.phi e.2 ∈ W.frameBandVerts ℓ d₁ :=
      (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩
    exact htf.1 (M.phi e.2) (Finset.mem_image.mpr ⟨e.2, (H.graph.adj_verts e.1 e.2 hp.2).2, rfl⟩)
      ((I.mem_extRegion_iff _ _).mpr (Or.inl hband))
  have hkv0 : 0 < kv := by
    by_contra h; have h0' : kv = 0 := by omega
    have hget : w.support[0]'(by omega) = v := by
      have : w.support[0]'(by omega) = w.support[kv]'hkv_sup := by congr 1; omega
      exact this.trans hkv_eq
    exact h0_not (hget.symm ▸ hv_str)
  have hkvL : kv < w.length := by
    by_contra h; have hL' : kv = w.length := by omega
    have hget : w.support[w.length]'(by omega) = v := by
      have : w.support[w.length]'(by omega) = w.support[kv]'hkv_sup := by congr 1; omega
      exact this.trans hkv_eq
    exact hL_not (hget.symm ▸ hv_str)
  -- Find maximal `(a, b)` around `kv` with all `a < k < b` in `W.strictBandVerts ℓ d₁`.
  have hex_a : ∃ (a : ℕ) (_ : a < kv), w.support[a]'(by omega) ∉ W.strictBandVerts ℓ d₁ ∧
      ∀ k (hk : k ≤ w.length), a < k → k ≤ kv → w.support[k]'(by omega) ∈ W.strictBandVerts ℓ d₁ := by
    let S := (Finset.range kv).filter fun k =>
      ∃ hk : k < w.support.length, w.support[k]'hk ∉ W.strictBandVerts ℓ d₁
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkv0, by omega, h0_not⟩⟩
    let a := S.max' hS_ne
    rcases Finset.mem_filter.mp (Finset.max'_mem S hS_ne) with ⟨har, _, hanot⟩
    refine ⟨a, Finset.mem_range.mp har, hanot, fun k hk hak hkkv => ?_⟩
    by_contra hnot
    by_cases hkeq : k = kv
    · subst hkeq; exact hnot (hkv_eq ▸ hv_str)
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩
      have := Finset.le_max' S k hkS; omega
  have hex_b : ∃ (b : ℕ) (_ : kv < b) (_ : b ≤ w.length), w.support[b]'(by omega) ∉ W.strictBandVerts ℓ d₁ ∧
      ∀ k (hk : k ≤ w.length), kv ≤ k → k < b → w.support[k]'(by omega) ∈ W.strictBandVerts ℓ d₁ := by
    let S := (Finset.Icc (kv + 1) w.length).filter fun k =>
      ∃ hk : k < w.support.length, w.support[k]'hk ∉ W.strictBandVerts ℓ d₁
    have hS_ne : S.Nonempty := ⟨w.length, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, hL_not⟩⟩
    let b := S.min' hS_ne
    rcases Finset.mem_filter.mp (Finset.min'_mem S hS_ne) with ⟨hbi, _, hbnot⟩
    rcases Finset.mem_Icc.mp hbi with ⟨hb1, hb2⟩
    refine ⟨b, by omega, hb2, hbnot, fun k hk hkvk hkb => ?_⟩
    by_contra hnot
    by_cases hkeq : k = kv
    · subst hkeq; exact hnot (hkv_eq ▸ hv_str)
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hnot⟩
      have := Finset.min'_le S k hkS; omega
  obtain ⟨a, ha_lt, ha_not, ha_in⟩ := hex_a
  obtain ⟨b, hb_gt, hb_le, hb_not, hb_in⟩ := hex_b
  have hint_ab : ∀ k (hk : k ≤ w.length), a < k → k < b →
      w.support[k]'(by omega) ∈ W.strictBandVerts ℓ d₁ := fun k hk hak hkb => by
    by_cases hle : k ≤ kv
    · exact ha_in k hk hak hle
    · exact hb_in k hk (by omega) hkb
  -- Every step `(k, k+1)` with `a ≤ k < b` has at least one endpoint in `strictBandVerts ℓ d₁ ⊆ frameBandVerts ℓ d₁`,
  -- so lies in `I.D.plane.adj` (by `observation_11_1`)!
  have hstep_plane : ∀ k (hk : k < w.length), a ≤ k → k < b →
      I.D.plane.adj.Adj (w.support[k]'(by omega)) (w.support[k + 1]'(by omega)) := by
    intro k hk hak hkb
    have hreal : M'.realization.adj.Adj (w.support[k]'(by omega)) (w.support[k + 1]'(by omega)) :=
      ⟨e, hp, walk_step_mem_edges w k hk⟩
    by_cases hka : k = a
    · have hstr1 := hint_ab (k + 1) (by omega) (by omega) (by omega)
      rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr1 with ⟨t, ht1, ht2, hvt⟩
      exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _ hreal
        (Or.inr ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩))
    · have hstr0 := hint_ab k (by omega) (by omega) (by omega)
      rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr0 with ⟨t, ht1, ht2, hvt⟩
      exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _ hreal
        (Or.inl ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩))
  -- Therefore endpoints `w[a]` and `w[b]` lie in `Frame[ℓ - d₁] ∪ Frame[ℓ + d₁]` (via `observation_10_1`!).
  have hend_frame : ∀ (x y' : ℕ), x ∈ W.strictBandVerts ℓ d₁ → y' ∉ W.strictBandVerts ℓ d₁ →
      I.D.plane.adj.Adj x y' → y' ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) := by
    intro x y' hx hy' hxy
    rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp hx with ⟨t, ht1, ht2, hxt⟩
    rcases (W.mem_frameVerts_iff t x).mp hxt with ⟨rx, cx, hfrx, hxcell⟩
    rcases W.observation_10_1 rx cx hxcell hxy with ⟨ry, cy, hycell, hdi, hdj⟩ | ⟨_, hnotW⟩
    · -- `y'` is in `W.cell ry cy`, at `L_∞`-distance `≤ 1` from `(rx, cx)` on `Frame[t]`, so on `Frame[t']` with `|t' - t| ≤ 1`!
      have hmax : ∀ (i j : Fin (2 * q)), ∃ t' : ℕ, t' < q ∧ Workspace.inFrame q t' i j := by
        intro i j
        let di := if i.1 < q then q - 1 - i.1 else i.1 - q
        let dj := if j.1 < q then q - 1 - j.1 else j.1 - q
        refine ⟨max di dj, by dsimp [di, dj]; split_ifs <;> omega, by dsimp [di, dj]; split_ifs <;> omega, ?_⟩
        dsimp only [di, dj]
        split_ifs
        · by_cases h : q - 1 - i.1 ≤ q - 1 - j.1
          · right; right; left; omega
          · left; omega
        · by_cases h : q - 1 - i.1 ≤ j.1 - q
          · right; right; right; omega
          · left; omega
        · by_cases h : i.1 - q ≤ q - 1 - j.1
          · right; right; left; omega
          · right; left; omega
        · by_cases h : i.1 - q ≤ j.1 - q
          · right; right; right; omega
          · right; left; omega
      obtain ⟨t', ht'q, hfr'⟩ := hmax ry cy
      have hdiff_t : (t : ℤ) - t' ≤ 1 ∧ (t' : ℤ) - t ≤ 1 := by
        have ht_eq := inFrame_eq_max_distCenter hfrx
        have ht'_eq := inFrame_eq_max_distCenter hfr'
        have hdi' := distCenter_diff_le_one (q := q) hdi
        have hdj' := distCenter_diff_le_one (q := q) hdj
        dsimp only at hdi' hdj'
        omega
      have hyt' : y' ∈ W.frameVerts t' := (W.mem_frameVerts_iff t' y').mpr ⟨ry, cy, hfr', hycell⟩
      have hcases : t' = ℓ - d₁ ∨ t' = ℓ + d₁ := by
        by_contra hnot
        exact hy' ((W.mem_strictBandVerts_iff ℓ d₁ y').mpr ⟨t', by omega, by omega, hyt'⟩)
      rcases hcases with rfl | rfl
      · exact Finset.mem_union_left _ hyt'
      · exact Finset.mem_union_right _ hyt'
    · exfalso
      rename_i hbd
      rcases hfrx.2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have ha_end : w.support[a]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) :=
    hend_frame _ _ (hint_ab (a + 1) (by omega) (by omega) (by omega)) ha_not (hstep_plane a (by omega) le_rfl (by omega)).symm
  have hb_end : w.support[b]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) :=
    hend_frame _ _ (hint_ab (b - 1) (by omega) (by omega) (by omega)) hb_not
      (by have h := hstep_plane (b - 1) (by omega) (by omega) (by omega)
          have hget : w.support[b - 1 + 1]'(by omega) = w.support[b]'(by omega) := by congr 1; omega
          exact hget ▸ h)
  -- The segment `(e, (a, b))` is distinct from `seg` (since `v = w[kv]` is NOT on `D.C`, while all vertices of `seg` are on `D.C`!).
  have hne_seg : (e, (a, b)) ≠ seg := by
    intro heq
    have hkv_le_w : kv ≤ w.length := by omega
    have ha_le_kv : a ≤ kv := by omega
    have hkv_le_b : kv ≤ b := by omega
    have hv_in_seg : v ∈ I.segVerts M' seg := by
      rw [← heq, I.mem_segVerts_iff M' hp (by omega) hb_le]
      exact ⟨kv, hkv_le_w, ha_le_kv, hkv_le_b, hkv_eq⟩
    have hv_onC : I.D.plane.OnCycleVert D.C v := (D.hC_on v).mpr ((D.hL_verts v).mpr (Or.inl ((D.hQ_supp v).mpr hv_in_seg)))
    exact hv_in.2.1 hv_onC
  -- Every internal vertex `w[k]` (`a < k < b`) avoids `D.C`!
  have hint_av_C : ∀ k (hk : k ≤ w.length), a < k → k < b →
      ¬ I.D.plane.OnCycleVert D.C (w.support[k]'(by omega)) := by
    intro k hk hak hkb hon
    rcases (D.hL_verts _).mp ((D.hC_on _).mp hon) with hQ | hPT
    · -- On `D.Q`: cannot be endpoints `D.u, D.v ∈ T.verts`, and cannot be internal (by distinctness of segments)!
      have hstrk := hint_ab k hk hak hkb
      have hseg_reg := (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' seg.1 seg.2.1 seg.2.2).mp hseg
      obtain ⟨hp_s, hab_s, hb_s, _, ha_s_end, hb_s_end, _, hint_s⟩ := hseg_reg.1.1
      obtain ⟨m, hm, ham, hmb, hm_eq⟩ := (I.mem_segVerts_iff M' hp_s (le_of_lt hab_s) hb_s _).mp ((D.hQ_supp _).mp hQ)
      have hdisj_band : Disjoint (W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁)) (W.strictBandVerts ℓ d₁) := by
        rw [Finset.disjoint_left]
        intro z hzE hzS
        rcases (W.mem_strictBandVerts_iff ℓ d₁ z).mp hzS with ⟨t, ht1, ht2, hzt⟩
        rcases Finset.mem_union.mp hzE with hlo | hhi
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ - d₁ ≠ t)) hlo hzt
        · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega : ℓ + d₁ ≠ t)) hhi hzt
      have ham_lt : seg.2.1 < m := by
        by_contra h
        have hget : (M'.varphi seg.1.1 seg.1.2 hp_s.1 hp_s.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg.1.1 seg.1.2 hp_s.1 hp_s.2).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        exact Finset.disjoint_left.mp hdisj_band ha_s_end (by rw [hget, hm_eq]; exact hstrk)
      have hmb_lt : m < seg.2.2 := by
        by_contra h
        have hget : (M'.varphi seg.1.1 seg.1.2 hp_s.1 hp_s.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            (M'.varphi seg.1.1 seg.1.2 hp_s.1 hp_s.2).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        exact Finset.disjoint_left.mp hdisj_band hb_s_end (by rw [hget, hm_eq]; exact hstrk)
      by_cases he_eq : e = seg.1
      · subst he_eq
        have hinj := List.nodup_iff_injective_getElem.mp hw_path.support_nodup
        have hm_lt : m < w.support.length := by rw [hlenw]; exact Nat.lt_succ_of_le hm
        have hkm : k = m := Fin.mk.inj (hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨m, hm_lt⟩) hm_eq.symm)
        subst hkm
        have ha_eq : a = seg.2.1 := by
          rcases lt_trichotomy a seg.2.1 with hlt | h | hgt
          · exact absurd (hint_ab seg.2.1 (by omega) hlt (by omega)) (Finset.disjoint_left.mp hdisj_band ha_s_end)
          · exact h
          · exact absurd (hint_s a (by omega) hgt (by omega)) (Finset.disjoint_left.mp hdisj_band ha_end)
        have hb_eq : b = seg.2.2 := by
          rcases lt_trichotomy b seg.2.2 with hlt | h | hgt
          · exact absurd (hint_s b (by omega) (by omega) hlt) (Finset.disjoint_left.mp hdisj_band hb_end)
          · exact h
          · exact absurd (hint_ab seg.2.2 (by omega) (by omega) hgt) (Finset.disjoint_left.mp hdisj_band hb_s_end)
        exact hne_seg (by subst ha_eq; subst hb_eq; rfl)
      · -- Distinct edges `e ≠ seg.1`: both `k` and `m` are strictly internal to their walks!
        have hmem_int : ∀ {u' v' : ℕ} (hp' : u' < v' ∧ H.graph.adj.Adj u' v') (idx : ℕ)
            (h0 : 0 < idx) (hL : idx < (M'.varphi u' v' hp'.1 hp'.2).length),
            (M'.varphi u' v' hp'.1 hp'.2).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
              (M'.varphi u' v' hp'.1 hp'.2).support.tail.dropLast := by
          intro u' v' hp' idx h0 hL
          set w' := M'.varphi u' v' hp'.1 hp'.2
          have hnd' := (M'.varphi_isPath u' v' hp'.1 hp'.2).support_nodup
          have hinj' := List.nodup_iff_injective_getElem.mp hnd'
          have hne_s : w'.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ M'.phi u' := by
            intro h; have h0' : w'.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = M'.phi u' := walk_support_zero w'
            have := Fin.mk.inj (hinj' (a₁ := ⟨idx, by rw [SimpleGraph.Walk.length_support]; omega⟩)
              (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans h0'.symm)); omega
          have hne_t : w'.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ M'.phi v' := by
            intro h; have hlast := SimpleGraph.Walk.getLast_support w'; rw [List.getLast_eq_getElem] at hlast
            have hL' : w'.support[w'.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = M'.phi v' := by
              simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hlast
            have hidx_lt : idx < w'.support.length := by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_lt hL
            have hw'_lt : w'.length < w'.support.length := by rw [SimpleGraph.Walk.length_support]; omega
            have := Fin.mk.inj (hinj' (a₁ := ⟨idx, hidx_lt⟩) (a₂ := ⟨w'.length, hw'_lt⟩) (h.trans hL'.symm))
            exact Nat.ne_of_lt hL this
          exact mem_intern_of_mem_support w' (M'.varphi_isPath u' v' hp'.1 hp'.2) (List.getElem_mem _) hne_s hne_t
        have hk_lt_w : k < (M'.varphi e.1 e.2 hp.1 hp.2).length := Nat.lt_of_lt_of_le hkb hb_le
        have hm_lt_s : m < (M'.varphi seg.1.1 seg.1.2 hp_s.1 hp_s.2).length := Nat.lt_of_lt_of_le hmb_lt hb_s
        exact M'.intern_disjoint e.1 e.2 hp.1 hp.2 seg.1.1 seg.1.2 hp_s.1 hp_s.2 he_eq _
          (hmem_int hp k (by omega) hk_lt_w) (hm_eq ▸ hmem_int hp_s m (by omega) hm_lt_s)
    · -- On `D.P_T`: lies in `T.verts = colVerts W c_bnd`, impossible since `w[k] ∈ strictBandVerts ℓ d₁` and vacant!
      have hwT : w.support[k]'(by omega) ∈ T.verts := walk_verts_sub_T D.P_T D.hvT _ hPT
      rw [hTv, mem_colVerts_iff] at hwT
      rcases hwT with ⟨r', _, _, hvr'⟩
      rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hint_ab k hk hak hkb) with ⟨t, ht1, ht2, hvt⟩
      rcases (W.mem_frameVerts_iff t _).mp hvt with ⟨r'', c'', hfr'', hvc''⟩
      have heq : (r'', c'') = (r', ⟨regretBndCol q ℓ d₁ side y, regretBndCol_lt hℓd₁ (by omega) side y⟩) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc'' hvr'
      rcases Prod.mk.inj heq with ⟨rfl, hc_e⟩
      have hmemM' : w.support[k]'(by omega) ∈ M'.realization.verts := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
        · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp.1, hp.2⟩
        · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
      have hvr' := hvac _ hmemM' r'' c'' ⟨t, by omega, by omega, hfr''⟩ hvc''
      have hcol := frame_col_of_vacantRow (by omega) (by omega) hℓd₁ hd₁α hfr'' hvr'
      have hc1 : c''.1 = regretBndCol q ℓ d₁ side y := congrArg Fin.val hc_e
      cases side <;> cases y <;> dsimp only [regretBndCol, regretFrameCol] at hc1 <;> omega
  -- Lift the internal subpath `w[(a+1)..(b-1)]` to `I.D.plane` so all internal vertices lie in `InStrictInner D.C`!
  have hint_in_C : ∀ k (hk : k ≤ w.length), a < k → k < b →
      I.D.plane.InStrictInner D.C (w.support[k]'(by omega)) := by
    intro k hk hak hkb
    have hstep_walk : ∀ (p₁ p₂ : ℕ) (h12 : p₁ ≤ p₂) (ha1 : a < p₁) (hb2 : p₂ < b),
        ∃ γ : I.D.plane.adj.Walk (w.support[p₁]'(by omega)) (w.support[p₂]'(by omega)),
          ∀ z ∈ γ.support, ¬ I.D.plane.OnCycleVert D.C z := by
      intro p₁ p₂ h12 ha1 hb2
      suffices ∀ (d : ℕ) (hd : p₁ + d ≤ p₂),
          ∃ γ : I.D.plane.adj.Walk (w.support[p₁]'(by omega)) (w.support[p₁ + d]'(by omega)),
            ∀ z ∈ γ.support, ¬ I.D.plane.OnCycleVert D.C z by
        obtain ⟨γ, hγ⟩ := this (p₂ - p₁) (by omega)
        have heq : p₁ + (p₂ - p₁) = p₂ := by omega
        exact ⟨γ.copy rfl (by congr 1), fun z hz => hγ z (by simpa [SimpleGraph.Walk.support_copy] using hz)⟩
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact hint_av_C p₁ (by omega) ha1 (by omega)⟩
      | succ d ih =>
        intro hd
        obtain ⟨γ, hγ⟩ := ih (by omega)
        have hadj := hstep_plane (p₁ + d) (by omega) (by omega) (by omega)
        refine ⟨γ.append (.cons hadj .nil), fun z hz => ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · exact hγ z h1
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h2
          rcases h2 with h2' | h2'
          · rw [h2']; exact hint_av_C (p₁ + d) (by omega) (by omega) (by omega)
          · rw [h2']; exact hint_av_C (p₁ + d + 1) (by omega) (by omega) (by omega)
    by_cases hle : kv ≤ k
    · obtain ⟨γ, hγ⟩ := hstep_walk kv k hle (by omega) hkb
      exact (I.D.plane.inStrictInner_iff_of_walk_avoiding D.hC.1 γ hγ).mp (hkv_eq ▸ hv_in)
    · obtain ⟨γ, hγ⟩ := hstep_walk k kv (by omega) hak (by omega)
      exact (I.D.plane.inStrictInner_iff_of_walk_avoiding D.hC.1 γ hγ).mpr (hkv_eq ▸ hv_in)
  -- Both endpoints `w[a]` and `w[b]` lie in `InClosedInner D.C` (adjacent to `w[a+1], w[b-1] ∈ InStrictInner D.C`)!
  have ha_cl : I.D.plane.InClosedInner D.C (w.support[a]'(by omega)) := by
    by_contra hnot
    exact I.D.plane.not_inStrictInner_of_adj_not_inClosedInner D.hC.1 hnot
      (hstep_plane a (by omega) le_rfl (by omega)) (hint_in_C (a + 1) (by omega) (by omega) (by omega))
  have hb_cl : I.D.plane.InClosedInner D.C (w.support[b]'(by omega)) := by
    by_contra hnot
    have hadj : I.D.plane.adj.Adj (w.support[b]'(by omega)) (w.support[b - 1]'(by omega)) := by
      have h := hstep_plane (b - 1) (by omega) (by omega) (by omega)
      have hget : w.support[b - 1 + 1]'(by omega) = w.support[b]'(by omega) := by congr 1; omega
      exact (hget ▸ h).symm
    exact I.D.plane.not_inStrictInner_of_adj_not_inClosedInner D.hC.1 hnot hadj
      (hint_in_C (b - 1) (by omega) (by omega) (by omega))
  -- Determine quadrant of `(e, a, b)` via `observation_11_3`: must be `y` since `v = w[kv]` is in quadrant `y`!
  have hann_any : ∃ side₀ : Workspace.SegmentSide, I.IsAnnulusSeg W ℓ d₁ side₀ M' e a b := by
    rcases Finset.mem_union.mp ha_end with hlo | hhi
    · refine ⟨.interior, hp, by omega, hb_le, fun k hk hak hkb => ?_, ha_end, hb_end, Or.inl hlo, hint_ab⟩
      by_cases hka : k = a
      · subst hka; exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, hlo⟩))
      · by_cases hkb' : k = b
        · subst hkb'
          rcases Finset.mem_union.mp hb_end with h1 | h2
          · exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩))
          · exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩))
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hint_ab k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
          exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩))
    · refine ⟨.exterior, hp, by omega, hb_le, fun k hk hak hkb => ?_, ha_end, hb_end, Or.inl hhi, hint_ab⟩
      by_cases hka : k = a
      · subst hka; exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, hhi⟩))
      · by_cases hkb' : k = b
        · subst hkb'
          rcases Finset.mem_union.mp hb_end with h1 | h2
          · exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h1⟩))
          · exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h2⟩))
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hint_ab k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
          exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ ((W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩))
  obtain ⟨side₀, hann₀⟩ := hann_any
  obtain ⟨y', hy'⟩ := I.observation_11_3 W ℓ d₁ α hℓd₁ hd₁α htf hvac side₀ e a b hann₀
  have hy'_eq : y' = y := by
    obtain ⟨_, _, hq'⟩ := hy'
    obtain ⟨r', c', hqy', hvc'⟩ := hq' kv (by omega) (by omega) (by omega)
    rw [hkv_eq] at hvc'
    have heq : (r', c') = (r, c) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvc
    rcases Prod.mk.inj heq with ⟨hr', hc'⟩
    rw [hr', hc'] at hqy'
    cases y <;> cases y' <;> dsimp only [Workspace.inQuadrant] at hqy hqy' <;> first | rfl | omega
  rw [hy'_eq] at hy'
  -- Neither `w[a]` nor `w[b]` can lie on the opposite frame (column `regretOppCol`, which is outside `InClosedInner D.C`!).
  have hnot_opp : ∀ (k : ℕ) (hk : k ≤ w.length), a ≤ k → k ≤ b →
      I.D.plane.InClosedInner D.C (w.support[k]'(by omega)) →
      w.support[k]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) →
      w.support[k]'(by omega) ∈ match side with
        | .exterior => W.frameVerts (ℓ + d₁)
        | .interior => W.frameVerts (ℓ - d₁) := by
    intro k hk hak hkb hcl hend
    obtain ⟨_, _, hq'⟩ := hy'
    obtain ⟨rk, ck, hqyk, hvck⟩ := hq' k hk hak hkb
    have hmemM' : w.support[k]'(by omega) ∈ M'.realization.verts := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
      · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp.1, hp.2⟩
      · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
    have hvrk : Workspace.vacantRow q ℓ d₁ α rk := by
      rcases Finset.mem_union.mp hend with hlo | hhi
      · rcases (W.mem_frameVerts_iff (ℓ - d₁) _).mp hlo with ⟨r', c', hfr', hvc'⟩
        have : (r', c') = (rk, ck) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvck
        rcases Prod.mk.inj this with ⟨hr', hc'⟩
        rw [hr', hc'] at hfr'
        exact hvac _ hmemM' rk ck ⟨ℓ - d₁, le_rfl, by omega, hfr'⟩ hvck
      · rcases (W.mem_frameVerts_iff (ℓ + d₁) _).mp hhi with ⟨r', c', hfr', hvc'⟩
        have : (r', c') = (rk, ck) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvck
        rcases Prod.mk.inj this with ⟨hr', hc'⟩
        rw [hr', hc'] at hfr'
        exact hvac _ hmemM' rk ck ⟨ℓ + d₁, by omega, le_rfl, hfr'⟩ hvck
    cases side <;> dsimp only
    · rcases Finset.mem_union.mp hend with hlo | hhi
      · exfalso
        have hceq := (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α le_rfl (by omega) y hqyk hvrk hvck).mp hlo
        have hc_lt := regretOppCol_lt hℓd₁ (by omega) .exterior y
        have hv_opp : w.support[k]'(by omega) ∈ W.cell rk ⟨regretOppCol q ℓ d₁ .exterior y, hc_lt⟩ := by
          convert hvck using 2; exact Fin.ext hceq.symm
        exact D.hopp_out hc_lt rk _ hv_opp hcl
      · exact hhi
    · rcases Finset.mem_union.mp hend with hlo | hhi
      · exact hlo
      · exfalso
        have hceq := (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) le_rfl y hqyk hvrk hvck).mp hhi
        have hc_lt := regretOppCol_lt hℓd₁ (by omega) .interior y
        have hv_opp : w.support[k]'(by omega) ∈ W.cell rk ⟨regretOppCol q ℓ d₁ .interior y, hc_lt⟩ := by
          convert hvck using 2; exact Fin.ext hceq.symm
        exact D.hopp_out hc_lt rk _ hv_opp hcl
  have ha_side : w.support[a]'(by omega) ∈ match side with
      | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁) :=
    hnot_opp a (by omega) le_rfl (by omega) ha_cl ha_end
  have hb_side : w.support[b]'(by omega) ∈ match side with
      | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁) :=
    hnot_opp b hb_le (by omega) le_rfl hb_cl hb_end
  -- Finally, `(e, a, b)` starts on `Frame[ℓ ± d₁]` and reaches `v = w[kv]` on `Frame[t_step]`
  -- (with `ℓ - d₂ < t_step < ℓ + d₂`), so by discrete IVT (`observation_10_1`) it MUST hit `Frame[ℓ ± d₂]`!
  have hhit_d2 : ∃ (k : ℕ) (hk : k ≤ w.length), a ≤ k ∧ k ≤ b ∧
      w.support[k]'(by omega) ∈ match side with
        | .exterior => W.frameVerts (ℓ + d₂) | .interior => W.frameVerts (ℓ - d₂) := by
    -- Extract column of each `w[k]` (`a ≤ k ≤ kv`) and apply discrete IVT on column index!
    have hcol_at : ∀ k (hk : k ≤ w.length), a ≤ k → k ≤ kv →
        ∃ (rk ck : Fin (2 * q)), Workspace.inQuadrant q y rk ck ∧
          Workspace.vacantRow q ℓ d₁ α rk ∧ w.support[k]'(by omega) ∈ W.cell rk ck := by
      intro k hk hak hkkv
      obtain ⟨_, _, hq'⟩ := hy'
      obtain ⟨rk, ck, hqyk, hvck⟩ := hq' k hk hak (by omega)
      have hmemM' : w.support[k]'(by omega) ∈ M'.realization.verts := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
        · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp.1, hp.2⟩
        · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
      have hband_k : ∃ t, ℓ - d₁ ≤ t ∧ t ≤ ℓ + d₁ ∧ Workspace.inFrame q t rk ck := by
        by_cases hka : k = a
        · subst hka
          cases side <;> dsimp only at ha_side
          · rcases (W.mem_frameVerts_iff (ℓ + d₁) _).mp ha_side with ⟨r', c', hfr', hvc'⟩
            have : (r', c') = (rk, ck) := by
              by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvck
            rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact ⟨ℓ + d₁, by omega, le_rfl, hfr'⟩
          · rcases (W.mem_frameVerts_iff (ℓ - d₁) _).mp ha_side with ⟨r', c', hfr', hvc'⟩
            have : (r', c') = (rk, ck) := by
              by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvck
            rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact ⟨ℓ - d₁, le_rfl, by omega, hfr'⟩
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hint_ab k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
          rcases (W.mem_frameVerts_iff t _).mp hvt with ⟨r', c', hfr', hvc'⟩
          have : (r', c') = (rk, ck) := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hvck
          rcases Prod.mk.inj this with ⟨rfl, rfl⟩; exact ⟨t, by omega, by omega, hfr'⟩
      exact ⟨rk, ck, hqyk, hvac _ hmemM' rk ck hband_k hvck, hvck⟩
    have ha_side' : w.support[a]'(by omega) ∈ W.frameVerts (sideFrame ℓ d₁ side) := by
      have hconv : ∀ (s : Workspace.SegmentSide) (x : ℕ),
          x ∈ (match s with | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁)) →
          x ∈ W.frameVerts (sideFrame ℓ d₁ s) := fun s _ hx => by cases s <;> exact hx
      exact hconv side _ ha_side
    obtain ⟨k, hk, hak, hkkv, hfr_k⟩ := exists_hit_d2_on_walk I W hℓd₁ hd₂d₁ hd₁α ht_band side y w
      (by omega) (by omega) hcol_at (fun k hk1 hk2 hk3 => hstep_plane k hk1 hk2 (by omega))
      ha_side' (by rw [hkv_eq]; exact hv_fr)
    have hfr_k' : w.support[k]'(by omega) ∈ match side with
        | .exterior => W.frameVerts (ℓ + d₂) | .interior => W.frameVerts (ℓ - d₂) := by
      have hconv : ∀ (s : Workspace.SegmentSide) (x : ℕ),
          x ∈ W.frameVerts (sideFrame ℓ d₂ s) →
          x ∈ (match s with | .exterior => W.frameVerts (ℓ + d₂) | .interior => W.frameVerts (ℓ - d₂)) :=
        fun s _ hx => by cases s <;> exact hx
      exact hconv side _ hfr_k
    exact ⟨k, hk, hak, by omega, hfr_k'⟩
  -- Assemble the regret `(e, (a, b))`!
  have hreg' : I.IsRegretSeg W ℓ d₁ d₂ side y M' e a b := by
    refine ⟨⟨?_, hy', ⟨hp, hhit_d2⟩⟩, ⟨hp, by omega, hb_le, ha_side, hb_side⟩⟩
    obtain ⟨_, _, _, hpl, _, _, _, _⟩ := hann₀
    refine ⟨hp, by omega, hb_le, hpl, ha_end, hb_end, ?_, hint_ab⟩
    have hside_or : ∀ (s : Workspace.SegmentSide) (x y : ℕ),
        x ∈ (match s with | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁)) →
        match s with
        | .exterior => x ∈ W.frameVerts (ℓ + d₁) ∨ y ∈ W.frameVerts (ℓ + d₁)
        | .interior => x ∈ W.frameVerts (ℓ - d₁) ∨ y ∈ W.frameVerts (ℓ - d₁) :=
      fun s _ _ hx => by cases s <;> exact Or.inl hx
    exact hside_or side _ _ ha_side
  exact ⟨(e, (a, b)), (I.mem_regretSegs_iff W ℓ d₁ d₂ side y M' e a b).mpr hreg',
    hne_seg, hp, kv, show kv ≤ w.length by omega, ha_lt, hb_gt, hkv_eq⟩

end FlpszInstance

end MinorDecomp
