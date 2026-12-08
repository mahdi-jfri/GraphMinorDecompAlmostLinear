/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.RegretFree
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# `[FLPSZ]` Quadrant Crossing Rerouting (Observation 11.4, Claims 11.4–11.6)

This file develops the pure planar quadrant rerouting engine for `[FLPSZ, Lemma 11.6]`, unified
across all four quadrants via vertical row-reflection `Workspace.cellV`:

* **Part 1 (`Workspace.cellV`)**: vertical reflection wrapper `flipRow` / `flipAmb` / `cellV`
  handling top quadrants (`rev = false`) and bottom quadrants (`rev = true`) simultaneously, with
  `IsOrientedColumnV`, `IsOrientedRowV`, monotonicity, separation, and rectangle exclusion.
* **Part 2 (Observation 11.4 & Claim 11.4)**:
  - `exists_uArch_tree`: spanning tree `T = T_L ∪ Q_A ∪ T_R` of the U-arch on columns `c_L, c_R`
    and top bar `Q_A ⊆ J_A` at row `r_A = q - 1 - ℓ`.
  - `uArchCycle_topStrip_inStrictInner`: every cell `(r_A + 1, c)` (`c_L < c < c_R`) lies in
    `InStrictInner C_i` (via `not_both_inStrictOuter_of_alternating`).
  - `obs_11_4_laminar`: **Observation 11.4** (`PlaneGraph.tree_regret_cycles_laminar`), linearly
    ordering the crossing cycles `C_{σ 0} ⊊ C_{σ 1} ⊊ … ⊊ C_{σ (β' - 1)}`.
  - `claim_11_4_top_order`: **Claim 11.4**, strict vertical order of topmost intersections on every
    column `P_c` (`c_L < c < c_R`).
* **Part 3 (Claims 11.5 & 11.6)**:
  - `modify_col_on_QA`: replacing `P_c[idx_0 .. idx_a]` by `Q_A[x_0 .. a]` inside the single cell
    `cellV r_A c` yields an honest `W.IsOrientedColumn` agreeing with `P_c` below row `r_A`.
  - `claim_11_5_6_side_path`: unified theorem (parameterized by `fromRight : Bool`) constructing
    the side paths `W_i` (Claim 11.5, staying in cols `≤ w_i`) and `Z_i` (Claim 11.6, staying in
    cols `≥ e_i`) via `SameFaceSide` + `exists_column_chord_split` on the modified column `P̃`.
* **Part 4 (`Workspace.reroute_quadrant_crossings`)**: assembling the nested arches `I_i` and
  pairwise vertex-disjoint simple rerouted paths `Y_i = W_i ++ I_i ++ Z_i.reverse` inside
  `W.strictBandVerts ℓ d₁` and quadrant `y`, each crossing `Frame[ℓ]` in a single contiguous
  subpath inside a distinct left/right cell of `Frame[ℓ]`.
-/

namespace MinorDecomp

/-! ## Part 0: General walk helpers -/

public theorem walk_support_zero {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases w <;> rfl

public theorem walk_support_last {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  have h := SimpleGraph.Walk.getLast_support w
  rw [List.getLast_eq_getElem] at h
  simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using h

public theorem walk_step_adj {V : Type*} {G : SimpleGraph V} {u v : V}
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

public theorem walk_mem_edges_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (e : Sym2 V) :
    e ∈ w.edges ↔ ∃ (m : ℕ) (hm : m < w.length),
      e = s(w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
            w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w with
  | nil => simp
  | @cons x y z hxy rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · refine ⟨0, by simp, ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [walk_support_zero rest]
      · refine ⟨m + 1, by simp; omega, ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
    · rintro ⟨m, hm, heq⟩
      cases m with
      | zero =>
        left
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rwa [walk_support_zero rest] at heq
      | succ m' =>
        right
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ] at heq
        exact ⟨m', by simp at hm; omega, heq⟩

public theorem isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p₁ : G.Walk a b) (p₂ : G.Walk b c) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ x, x ∈ p₁.support → x ∈ p₂.support → x = b) :
    (p₁.append p₂).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.sublist (List.tail_sublist _), ?_⟩
  intro x hx1 y hy2 hxy
  subst hxy
  have hxb : x = b := hinter x hx1 (List.mem_of_mem_tail hy2)
  subst hxb
  cases p₂ with
  | nil => simp at hy2
  | cons _ rest =>
    have hnd2 := hp₂.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hy2
    exact hnd2.1 hy2

public theorem walkSlice_len {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    (walkSlice w a b hab hb).2.2.length = b - a := by
  have h1 := SimpleGraph.Walk.length_support (walkSlice w a b hab hb).2.2
  have h2 := walkSlice_support w a b hab hb
  have h3 := congrArg List.length h2
  simp only [List.length_take, List.length_drop, SimpleGraph.Walk.length_support] at h3
  omega

public theorem walkSlice_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (k : ℕ) (hk : k ≤ b - a) :
    (walkSlice w a b hab hb).2.2.support[k]'(by rw [SimpleGraph.Walk.length_support, walkSlice_len]; omega) =
      w.support[a + k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  have hsup := walkSlice_support w a b hab hb
  have hlt : k < ((w.support.drop a).take (b - a + 1)).length := by
    rw [List.length_take, List.length_drop, SimpleGraph.Walk.length_support]; omega
  trans ((w.support.drop a).take (b - a + 1))[k]'hlt
  · congr 1
  · simp [List.getElem_take, List.getElem_drop]

public theorem walkSlice_edges_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (e : Sym2 V) :
    e ∈ (walkSlice w a b hab hb).2.2.edges ↔
      ∃ (m : ℕ) (hm : m < w.length), a ≤ m ∧ m < b ∧
        e = s(w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
              w.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  rw [walk_mem_edges_iff]
  have hlen := walkSlice_len w a b hab hb
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < b - a := by omega
    refine ⟨a + k, by omega, by omega, by omega, ?_⟩
    rw [walkSlice_getElem w a b hab hb k (by omega),
        walkSlice_getElem w a b hab hb (k + 1) (by omega)]
    have h1 : a + (k + 1) = a + k + 1 := by omega
    simp only [h1]
  · rintro ⟨m, hm, ham, hmb, rfl⟩
    refine ⟨m - a, by omega, ?_⟩
    rw [walkSlice_getElem w a b hab hb (m - a) (by omega),
        walkSlice_getElem w a b hab hb (m - a + 1) (by omega)]
    have h1 : a + (m - a) = m := by omega
    have h2 : a + (m - a + 1) = m + 1 := by omega
    simp only [h1, h2]

private theorem walk_reverse_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k ≤ w.length) :
    w.reverse.support[k]'(by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) =
      w.support[w.length - k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  have hsup := SimpleGraph.Walk.support_reverse w
  have hlt : k < w.support.reverse.length := by
    rw [List.length_reverse, SimpleGraph.Walk.length_support]; omega
  trans w.support.reverse[k]'hlt
  · congr 1
  · rw [List.getElem_reverse]
    congr 1
    rw [SimpleGraph.Walk.length_support]; omega

private theorem lift_walk_le' {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {u v : V} (p : G₁.Walk u v) :
    ∃ p' : G₂.Walk u v, p'.support = p.support ∧ p'.edges = p.edges ∧ p'.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl, rfl⟩
  | @cons a b c hab rest ih =>
    obtain ⟨p', hs, he, hl⟩ := ih
    exact ⟨.cons (hle hab) p', by simp [hs], by simp [he], by simp [hl]⟩

private theorem walk_support_connected {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∀ x ∈ w.support, ∀ y ∈ w.support, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ w.support := by
  have hto : ∀ x ∈ w.support, ∃ p : G.Walk x u, ∀ z ∈ p.support, z ∈ w.support := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := walk_split_at_mem w hx
    exact ⟨p.reverse, fun z hz => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hz)⟩
  intro x hx y hy
  obtain ⟨px, hpx⟩ := hto x hx
  obtain ⟨py, hpy⟩ := hto y hy
  refine ⟨px.append py.reverse, fun z hz => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h1 | h2
  · exact hpx z h1
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
    exact hpy z h2

private theorem set_union_connected {V : Type*} {G : SimpleGraph V} (A B : Set V) (a : V)
    (haA : a ∈ A) (haB : a ∈ B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ A)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ B) :
    ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ A ∪ B := by
  have hto : ∀ u ∈ A ∪ B, ∃ w : G.Walk u a, ∀ z ∈ w.support, z ∈ A ∪ B := by
    rintro u (hu | hu)
    · obtain ⟨w, hw⟩ := hA u hu a haA; exact ⟨w, fun z hz => Or.inl (hw z hz)⟩
    · obtain ⟨w, hw⟩ := hB u hu a haB; exact ⟨w, fun z hz => Or.inr (hw z hz)⟩
  intro u hu v hv
  obtain ⟨wu, hwu⟩ := hto u hu
  obtain ⟨wv, hwv⟩ := hto v hv
  refine ⟨wu.append wv.reverse, fun z hz => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with h1 | h2
  · exact hwu z h1
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
    exact hwv z h2

/-- Unique simple path between two vertices of a simple path `P` (tree property of a path):
if every edge of a simple path `q` lies in `P.edges`, then `q` is either a forward or backward
slice of `P`, and in particular every edge of `P` between the endpoints of `q` lies in `q.edges`! -/
public theorem simple_path_edges_of_sub_path {V : Type*} {G : SimpleGraph V} {s t u v : V}
    (P : G.Walk s t) (hP : P.IsPath)
    {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length) (_hab : a < b)
    (hu : P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) = u)
    (hv : P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) = v)
    (q : G.Walk u v) (_hq : q.IsPath) (hq_edges : ∀ e ∈ q.edges, e ∈ P.edges) :
    ∀ (m : ℕ) (hm : m < P.length), a ≤ m → m < b →
      s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
        P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ q.edges := by
  -- Every vertex of `q` lies in `P.support`, hence has a unique index `idx ∈ [0, P.length]`.
  -- Adjacent vertices in `q` have edges in `P.edges`, so their `P`-indices differ by `1`!
  -- By discrete IVT along `q` from `a` to `b`, for any `m` with `a ≤ m < b`, some step of `q`
  -- must cross from `≤ m` to `> m`, i.e., `m` to `m + 1`!
  have hinj := List.nodup_iff_injective_getElem.mp hP.support_nodup
  have hedge_adj_idx : ∀ (i j : ℕ) (hi : i ≤ P.length) (hj : j ≤ P.length),
      s(P.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega),
        P.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ P.edges →
      (i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj he
    obtain ⟨k, hk, hkeq⟩ := (walk_mem_edges_iff P _).mp he
    rcases Sym2.eq_iff.mp hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi' : i = k := Fin.mk.inj (hinj (a₁ := ⟨i, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) h1)
      have hj' : j = k + 1 := Fin.mk.inj (hinj (a₁ := ⟨j, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩) h2)
      left; omega
    · have hi' : i = k + 1 := Fin.mk.inj (hinj (a₁ := ⟨i, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩) h1)
      have hj' : j = k := Fin.mk.inj (hinj (a₁ := ⟨j, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) h2)
      right; omega
  have hq_mem_P : ∀ k (hk : k ≤ q.length),
      ∃ idx : ℕ, ∃ hidx : idx ≤ P.length,
        P.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro k hk
    by_cases hlen0 : q.length = 0
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨a, ha, hu.trans (walk_support_zero q).symm⟩
    · have hmem : q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ P.support := by
        by_cases hklt : k < q.length
        · have he : s(q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
                      q.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ q.edges :=
            (walk_mem_edges_iff q _).mpr ⟨k, hklt, rfl⟩
          exact P.fst_mem_support_of_mem_edges (hq_edges _ he)
        · have he : s(q.support[k - 1]'(by rw [SimpleGraph.Walk.length_support]; omega),
                      q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ q.edges := by
            refine (walk_mem_edges_iff q _).mpr ⟨k - 1, by omega, ?_⟩
            congr 1; congr 1; omega
          exact P.snd_mem_support_of_mem_edges (hq_edges _ he)
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨idx, by rw [SimpleGraph.Walk.length_support] at hidx; omega, hEq⟩
  classical
  let idxOf : ℕ → ℕ := fun k =>
    if hk : k ≤ q.length then (hq_mem_P k hk).choose else 0
  have hidx_le : ∀ k (hk : k ≤ q.length), idxOf k ≤ P.length := fun k hk => by
    simp only [idxOf, hk, ↓reduceDIte]; exact (hq_mem_P k hk).choose_spec.choose
  have hidx_eq : ∀ k (hk : k ≤ q.length),
      P.support[idxOf k]'(by rw [SimpleGraph.Walk.length_support]; have := hidx_le k hk; omega) =
        q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := fun k hk => by
    simp only [idxOf, hk, ↓reduceDIte]; exact (hq_mem_P k hk).choose_spec.choose_spec
  have hidx0 : idxOf 0 = a := by
    have h1 := hidx_eq 0 (Nat.zero_le _)
    rw [walk_support_zero q] at h1
    exact Fin.mk.inj (hinj (a₁ := ⟨idxOf 0, by rw [SimpleGraph.Walk.length_support]; have := hidx_le 0 (Nat.zero_le _); omega⟩)
      (a₂ := ⟨a, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h1.trans hu.symm))
  have hidxL : idxOf q.length = b := by
    have h1 := hidx_eq q.length le_rfl
    rw [walk_support_last q] at h1
    exact Fin.mk.inj (hinj (a₁ := ⟨idxOf q.length, by rw [SimpleGraph.Walk.length_support]; have := hidx_le q.length le_rfl; omega⟩)
      (a₂ := ⟨b, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h1.trans hv.symm))
  intro m hm ham hmb
  have hex_gt : ∃ k, k ≤ q.length ∧ m < idxOf k := ⟨q.length, le_rfl, by rw [hidxL]; omega⟩
  set k₁ := Nat.find hex_gt
  have hk₁_spec : k₁ ≤ q.length ∧ m < idxOf k₁ := Nat.find_spec hex_gt
  have hk₁_pos : 0 < k₁ := by
    by_contra h0; have hk0 : k₁ = 0 := by omega
    have hlt := hk₁_spec.2; rw [hk0, hidx0] at hlt; omega
  have hk₀_le : idxOf (k₁ - 1) ≤ m := by
    by_contra hgt
    have := Nat.find_min hex_gt (m := k₁ - 1) (by omega)
    exact this ⟨by omega, by omega⟩
  have he_q : s(q.support[k₁ - 1]'(by rw [SimpleGraph.Walk.length_support]; omega),
                q.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ q.edges := by
    refine (walk_mem_edges_iff q _).mpr ⟨k₁ - 1, by omega, ?_⟩
    congr 1; congr 1; omega
  have he_P : s(P.support[idxOf (k₁ - 1)]'(by rw [SimpleGraph.Walk.length_support]; have := hidx_le (k₁ - 1) (by omega); omega),
                P.support[idxOf k₁]'(by rw [SimpleGraph.Walk.length_support]; have := hidx_le k₁ hk₁_spec.1; omega)) ∈ P.edges := by
    rw [hidx_eq (k₁ - 1) (by omega), hidx_eq k₁ hk₁_spec.1]
    exact hq_edges _ he_q
  have hdiff := hedge_adj_idx (idxOf (k₁ - 1)) (idxOf k₁) (hidx_le (k₁ - 1) (by omega)) (hidx_le k₁ hk₁_spec.1) he_P
  have hlt_k1 : m < idxOf k₁ := hk₁_spec.2
  have h1 : idxOf (k₁ - 1) = m := by omega
  have h2 : idxOf k₁ = m + 1 := by omega
  have hconv : s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                 P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) =
      s(q.support[k₁ - 1]'(by rw [SimpleGraph.Walk.length_support]; omega),
        q.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    rw [← hidx_eq (k₁ - 1) (by omega), ← hidx_eq k₁ hk₁_spec.1]
    simp only [h1, h2]
  exact hconv ▸ he_q

/-- Every finite strict total order on `Fin n` is realized by a sorting permutation `σ : Equiv.Perm (Fin n)`. -/
private theorem exists_sorted_perm_of_strictTotal {n : ℕ} (lt : Fin n → Fin n → Prop)
    (hirr : ∀ i, ¬ lt i i)
    (htrans : ∀ i j k, lt i j → lt j k → lt i k)
    (htot : ∀ i j, i ≠ j → lt i j ∨ lt j i) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i.1 < j.1 → lt (σ i) (σ j) := by
  classical
  -- Map each `i : Fin n` to its rank `#{j | lt j i} : Fin n`!
  let rank : Fin n → Fin n := fun i =>
    ⟨(Finset.univ.filter fun j => lt j i).card, by
      have hsub : Finset.univ.filter (fun j => lt j i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hi : i ∈ Finset.univ.filter (fun j => lt j i) := by rw [heq]; exact Finset.mem_univ i
        exact hirr i (Finset.mem_filter.mp hi).2
      have hlt := Finset.card_lt_card hsub
      simpa using hlt⟩
  have hrank_mono : ∀ i j : Fin n, lt i j → (rank i).1 < (rank j).1 := by
    intro i j hij
    have hssub : (Finset.univ.filter fun k => lt k i) ⊂ (Finset.univ.filter fun k => lt k j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, htrans k i j (Finset.mem_filter.mp hk).2 hij⟩,
        fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun k => lt k j) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
      rw [← heq] at hi
      exact hirr i (Finset.mem_filter.mp hi).2
    exact Finset.card_lt_card hssub
  have hrank_inj : Function.Injective rank := by
    intro i j heq
    by_contra hne
    rcases htot i j hne with h1 | h2
    · have := hrank_mono i j h1; rw [heq] at this; omega
    · have := hrank_mono j i h2; rw [heq] at this; omega
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
  refine ⟨e.symm, fun i j hij => ?_⟩
  by_contra hnot
  have hne : e.symm i ≠ e.symm j := fun h => by
    have := congrArg e h; simp only [Equiv.apply_symm_apply] at this; omega
  have hji : lt (e.symm j) (e.symm i) := (htot _ _ hne).resolve_left hnot
  have hlt := hrank_mono (e.symm j) (e.symm i) hji
  have hei : rank (e.symm i) = i := e.apply_symm_apply i
  have hej : rank (e.symm j) = j := e.apply_symm_apply j
  rw [hei, hej] at hlt; omega

/-! ## Part 1: Vertical Reflection Wrapper `Workspace.cellV` -/

namespace Workspace

@[expose] public section

/-- Row reflection on `Fin q`: identity when `rev = false`, `r ↦ q - 1 - r` when `rev = true`. -/
def flipRow (q : ℕ) (rev : Bool) (r : Fin q) : Fin q :=
  if rev then ⟨q - 1 - r.1, by omega⟩ else r

/-- Ambient row reflection on `Fin (q + 4)` compatible with `flipRow`: `ar ↦ q + 3 - ar`. -/
def flipAmb (q : ℕ) (rev : Bool) (ar : Fin (q + 4)) : Fin (q + 4) :=
  if rev then ⟨q + 3 - ar.1, by omega⟩ else ar

/-- Vertically reflected cell of a `q`-workspace (`rev = false` for top, `rev = true` for bottom). -/
def cellV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool) (r c : Fin q) : Finset ℕ :=
  W.cell (flipRow q rev r) c

/-- Vertically reflected ambient cell of a `q`-workspace. -/
def ambCellV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (ar ac : Fin (q + 4)) : Finset ℕ :=
  W.ambient.cell (flipAmb q rev ar) ac

/-- `P` is a vertically oriented `j`-column for `cellV rev` (runs from `cellV rev 0 j` to
`cellV rev (q - 1) j`). -/
def IsOrientedColumnV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (j : Fin q) {u v : ℕ} (P : Γ.adj.Walk u v) : Prop :=
  if rev then W.IsOrientedColumn hq j P.reverse else W.IsOrientedColumn hq j P

/-- `J` is a vertically reflected `i`-oriented row for `cellV rev`. -/
def IsOrientedRowV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (i : Fin q) {u v : ℕ} (J : Γ.adj.Walk u v) : Prop :=
  W.IsOrientedRow hq (flipRow q rev i) J

end

public theorem flipRow_invol (q : ℕ) (rev : Bool) (r : Fin q) :
    flipRow q rev (flipRow q rev r) = r := by
  cases rev
  · rfl
  · exact Fin.ext (by simp only [flipRow, ↓reduceIte]; omega)

public theorem flipRow_inj (q : ℕ) (rev : Bool) {r₁ r₂ : Fin q}
    (h : flipRow q rev r₁ = flipRow q rev r₂) : r₁ = r₂ := by
  have := congrArg (flipRow q rev) h
  simpa only [flipRow_invol] using this

public theorem flipAmb_invol (q : ℕ) (rev : Bool) (ar : Fin (q + 4)) :
    flipAmb q rev (flipAmb q rev ar) = ar := by
  cases rev
  · rfl
  · exact Fin.ext (by simp only [flipAmb, ↓reduceIte]; omega)

public theorem flipAmb_inj (q : ℕ) (rev : Bool) {r₁ r₂ : Fin (q + 4)}
    (h : flipAmb q rev r₁ = flipAmb q rev r₂) : r₁ = r₂ := by
  have := congrArg (flipAmb q rev) h
  simpa only [flipAmb_invol] using this

public theorem flipAmb_add2 (q : ℕ) (rev : Bool) (r : Fin q) :
    flipAmb q rev ⟨r.1 + 2, by omega⟩ = ⟨(flipRow q rev r).1 + 2, by omega⟩ := by
  cases rev
  · rfl
  · exact Fin.ext (by simp only [flipAmb, flipRow, ↓reduceIte]; omega)

public theorem cellV_eq_ambCellV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r c : Fin q) :
    W.cellV rev r c = W.ambCellV rev ⟨r.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ := by
  simp only [cellV, ambCellV, Workspace.cell, flipAmb_add2]

public theorem cellV_disj {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r₁ c₁ r₂ c₂ : Fin q) (hne : (r₁, c₁) ≠ (r₂, c₂)) :
    Disjoint (W.cellV rev r₁ c₁) (W.cellV rev r₂ c₂) :=
  W.cell_disj _ _ _ _ fun h => hne (Prod.ext (flipRow_inj q rev (Prod.mk.inj h).1) (Prod.mk.inj h).2)

public theorem ambCellV_disj {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r₁ c₁ r₂ c₂ : Fin (q + 4)) (hne : (r₁, c₁) ≠ (r₂, c₂)) :
    Disjoint (W.ambCellV rev r₁ c₁) (W.ambCellV rev r₂ c₂) :=
  W.ambient.cell_disj _ _ _ _ fun h => hne (Prod.ext (flipAmb_inj q rev (Prod.mk.inj h).1) (Prod.mk.inj h).2)

public theorem ambCellV_adj_iff (q : ℕ) (rev : Bool) (p₁ p₂ : Fin (q + 4) × Fin (q + 4)) :
    CellGridAdj (flipAmb q rev p₁.1, p₁.2) (flipAmb q rev p₂.1, p₂.2) ↔ CellGridAdj p₁ p₂ := by
  have h1 := p₁.1.2; have h2 := p₂.1.2
  cases rev
  · rfl
  · simp only [flipAmb, CellGridAdj, ↓reduceIte]; omega

public theorem exists_isOrientedColumnV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (j : Fin q) :
    ∃ (u v : ℕ) (P : Γ.adj.Walk u v), W.IsOrientedColumnV rev hq j P := by
  obtain ⟨u, v, P, hP⟩ := W.exists_isOrientedColumn hq j
  cases rev
  · exact ⟨u, v, P, hP⟩
  · exact ⟨v, u, P.reverse, by simpa only [IsOrientedColumnV, ↓reduceIte, SimpleGraph.Walk.reverse_reverse] using hP⟩

public theorem exists_isOrientedRowV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (i : Fin q) :
    ∃ (u v : ℕ) (J : Γ.adj.Walk u v), W.IsOrientedRowV rev hq i J :=
  W.exists_isOrientedRow hq (flipRow q rev i)

public theorem IsOrientedColumnV.isPath {Γ : PlaneGraph} {q : ℕ} {W : Workspace Γ q} {rev : Bool}
    {hq : 0 < q} {j : Fin q} {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumnV rev hq j P) : P.IsPath := by
  cases rev
  · exact hP.1.1
  · simpa using hP.1.1.reverse

public theorem IsOrientedColumnV.in_col {Γ : PlaneGraph} {q : ℕ} {W : Workspace Γ q} {rev : Bool}
    {hq : 0 < q} {j : Fin q} {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumnV rev hq j P) {x : ℕ} (hx : x ∈ P.support) :
    ∃ r : Fin q, x ∈ W.cellV rev r j := by
  cases rev
  · exact hP.1.2.1 x hx
  · obtain ⟨r, hr⟩ := hP.1.2.1 x (by simpa [SimpleGraph.Walk.support_reverse] using hx)
    exact ⟨flipRow q true r, by simpa [cellV, flipRow_invol] using hr⟩

public theorem IsOrientedColumnV.start_mem {Γ : PlaneGraph} {q : ℕ} {W : Workspace Γ q} {rev : Bool}
    {hq : 0 < q} {j : Fin q} {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumnV rev hq j P) : u ∈ W.cellV rev ⟨0, hq⟩ j := by
  cases rev
  · exact hP.2.1
  · exact hP.2.2

public theorem IsOrientedColumnV.end_mem {Γ : PlaneGraph} {q : ℕ} {W : Workspace Γ q} {rev : Bool}
    {hq : 0 < q} {j : Fin q} {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumnV rev hq j P) : v ∈ W.cellV rev ⟨q - 1, by omega⟩ j := by
  cases rev
  · exact hP.2.2
  · have h := hP.2.1
    simp only [cellV, flipRow, ↓reduceIte]
    convert h using 2
    exact Fin.ext (by dsimp only; omega)

public theorem IsOrientedColumnV.row_mono {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (j : Fin q) {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumnV rev hq j P)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length) {r₁ r₂ : Fin q}
    (ha : P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r₁ j)
    (hb_c : P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r₂ j) :
    r₁.1 ≤ r₂.1 := by
  cases rev
  · simp only [IsOrientedColumnV, Bool.false_eq_true, ↓reduceIte] at hP
    simp only [cellV, flipRow, Bool.false_eq_true, ↓reduceIte] at ha hb_c
    exact hP.row_mono W hq j hab hb ha hb_c
  · have hrev : W.IsOrientedColumn hq j P.reverse := by simpa only [IsOrientedColumnV, ↓reduceIte] using hP
    have hlenR : P.reverse.length = P.length := SimpleGraph.Walk.length_reverse P
    have ha' : P.reverse.support[P.length - a]'(by rw [SimpleGraph.Walk.length_support, hlenR]; omega) ∈
        W.cell (flipRow q true r₁) j := by
      rw [walk_reverse_getElem P (P.length - a) (by omega)]
      have heq : P.length - (P.length - a) = a := by omega
      simpa only [heq, cellV] using ha
    have hb' : P.reverse.support[P.length - b]'(by rw [SimpleGraph.Walk.length_support, hlenR]; omega) ∈
        W.cell (flipRow q true r₂) j := by
      rw [walk_reverse_getElem P (P.length - b) (by omega)]
      have heq : P.length - (P.length - b) = b := by omega
      simpa only [heq, cellV] using hb_c
    have hmono := hrev.row_mono W hq j (a := P.length - b) (b := P.length - a)
      (by omega) (by rw [hlenR]; omega) hb' ha'
    simp only [flipRow, ↓reduceIte] at hmono; omega

public theorem IsOrientedColumnV.hits_row {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (j : Fin q) {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumnV rev hq j P) (r : Fin q) :
    ∃ x ∈ P.support, x ∈ W.cellV rev r j := by
  by_cases hr0 : r.1 = 0
  · refine ⟨u, P.start_mem_support, ?_⟩
    have : r = ⟨0, hq⟩ := Fin.ext hr0; subst this; exact hP.start_mem
  · cases rev
    · obtain ⟨e, ⟨he, a, b, rfl, _, hb⟩, _⟩ := hP.1.2.2 (r.1 - 1) (by omega)
      refine ⟨b, P.snd_mem_support_of_mem_edges he, ?_⟩
      simp only [cellV, flipRow, Bool.false_eq_true, ↓reduceIte]; convert hb using 2; exact Fin.ext (by dsimp only; omega)
    · have hrev : W.IsOrientedColumn hq j P.reverse := by simpa only [IsOrientedColumnV, ↓reduceIte] using hP
      obtain ⟨e, ⟨he, a, b, rfl, ha, _⟩, _⟩ := hrev.1.2.2 (q - 1 - r.1) (by omega)
      have haP : a ∈ P.support := by
        have := P.reverse.fst_mem_support_of_mem_edges he
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      exact ⟨a, haP, ha⟩

private def localTranspose {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) : Workspace Γ q where
  ambient :=
    { a_pos := W.ambient.b_pos
      b_pos := W.ambient.a_pos
      cell := fun r c => W.ambient.cell c r
      cell_sub := fun r c => W.ambient.cell_sub c r
      cell_nonempty := fun r c => W.ambient.cell_nonempty c r
      cell_disj := fun r₁ c₁ r₂ c₂ hne =>
        W.ambient.cell_disj c₁ r₁ c₂ r₂ fun h => hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      cell_conn := fun r c => W.ambient.cell_conn c r
      cell_adj := fun p₁ p₂ hadj =>
        W.ambient.cell_adj (p₁.2, p₁.1) (p₂.2, p₂.1) (by dsimp only [CellGridAdj] at hadj ⊢; omega)
      outer_cell := W.ambient.outer_cell
      outer_outside := fun v hvV hnot => by
        obtain ⟨w_v, hwV, hwO, w, hw⟩ := W.ambient.outer_outside v hvV (fun r c => hnot c r)
        exact ⟨w_v, hwV, hwO, w, fun x hx r c h1 h2 h3 h4 => hw x hx c r h3 h4 h1 h2⟩ }

public theorem IsOrientedRowV.col_mono {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (i : Fin q) {u v : ℕ} {J : Γ.adj.Walk u v}
    (hJ : W.IsOrientedRowV rev hq i J)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ J.length) {c₁ c₂ : Fin q}
    (ha : J.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev i c₁)
    (hb_c : J.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev i c₂) :
    c₁.1 ≤ c₂.1 := by
  let WT := localTranspose W
  have hcol : WT.IsOrientedColumn hq (flipRow q rev i) J :=
    ⟨⟨hJ.1.1, hJ.1.2.1, hJ.1.2.2⟩, hJ.2.1, hJ.2.2⟩
  exact hcol.row_mono WT hq (flipRow q rev i) hab hb ha hb_c

public theorem IsOrientedRowV.hits_col {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (i : Fin q) {u v : ℕ} {J : Γ.adj.Walk u v}
    (hJ : W.IsOrientedRowV rev hq i J) (c : Fin q) :
    ∃ x ∈ J.support, x ∈ W.cellV rev i c := by
  by_cases hc0 : c.1 = 0
  · refine ⟨u, J.start_mem_support, ?_⟩
    have : c = ⟨0, hq⟩ := Fin.ext hc0; subst this; exact hJ.2.1
  · obtain ⟨e, ⟨he, a, b, rfl, _, hb⟩, _⟩ := hJ.1.2.2 (c.1 - 1) (by omega)
    refine ⟨b, J.snd_mem_support_of_mem_edges he, ?_⟩
    dsimp only [cellV]; convert hb using 2; exact Fin.ext (by dsimp only; omega)

public theorem columnV_separates {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (c : Fin q) {uP vP : ℕ} (P : Γ.adj.Walk uP vP)
    (hP : W.IsOrientedColumnV rev hq c P)
    {uQ vQ : ℕ} (Q : Γ.adj.Walk uQ vQ)
    {r₁ r₂ c₁ c₂ : Fin q}
    (huQ : uQ ∈ W.cellV rev r₁ c₁) (hvQ : vQ ∈ W.cellV rev r₂ c₂)
    (hc₁ : c₁.1 < c.1) (hc₂ : c.1 < c₂.1)
    (hQ_rows : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < i.1 ∧ i.1 + 1 < q ∧ x ∈ W.cellV rev i j) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  have hQ_rows' : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < i.1 ∧ i.1 + 1 < q ∧ x ∈ W.cell i j := by
    intro x hx
    obtain ⟨i, j, hi1, hi2, hxij⟩ := hQ_rows x hx
    exact ⟨flipRow q rev i, j, by cases rev <;> simp only [flipRow, Bool.false_eq_true, ↓reduceIte] <;> omega,
      by cases rev <;> simp only [flipRow, Bool.false_eq_true, ↓reduceIte] <;> omega, hxij⟩
  cases rev
  · exact W.column_separates hq c P hP.2.1 hP.2.2 hP.1.2.1 Q huQ hvQ hc₁ hc₂ hQ_rows'
  · obtain ⟨x, hxPR, hxQ⟩ :=
      W.column_separates hq c P.reverse hP.2.1 hP.2.2 hP.1.2.1 Q huQ hvQ hc₁ hc₂ hQ_rows'
    exact ⟨x, by simpa [SimpleGraph.Walk.support_reverse] using hxPR, hxQ⟩

public theorem rowV_separates {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (r : Fin q) {uJ vJ : ℕ} (J : Γ.adj.Walk uJ vJ)
    (hJ : W.IsOrientedRowV rev hq r J)
    {uQ vQ : ℕ} (Q : Γ.adj.Walk uQ vQ)
    {r₁ r₂ c₁ c₂ : Fin q}
    (huQ : uQ ∈ W.cellV rev r₁ c₁) (hvQ : vQ ∈ W.cellV rev r₂ c₂)
    (hr₁ : r₁.1 < r.1) (hr₂ : r.1 < r₂.1)
    (hQ_cols : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < j.1 ∧ j.1 + 1 < q ∧ x ∈ W.cellV rev i j) :
    ∃ x, x ∈ J.support ∧ x ∈ Q.support := by
  have hQ_cols' : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < j.1 ∧ j.1 + 1 < q ∧ x ∈ W.cell i j := by
    intro x hx
    obtain ⟨i, j, hj1, hj2, hxij⟩ := hQ_cols x hx
    exact ⟨flipRow q rev i, j, hj1, hj2, hxij⟩
  cases rev
  · exact W.row_separates hq r J hJ.2.1 hJ.2.2 hJ.1.2.1 Q huQ hvQ hr₁ hr₂ hQ_cols'
  · obtain ⟨x, hxJ, hxQR⟩ := W.row_separates hq (flipRow q true r) J hJ.2.1 hJ.2.2 hJ.1.2.1
      Q.reverse hvQ huQ (by simp only [flipRow, ↓reduceIte]; omega) (by simp only [flipRow, ↓reduceIte]; omega)
      (fun x hx => hQ_cols' x (by simpa [SimpleGraph.Walk.support_reverse] using hx))
    exact ⟨x, hxJ, by simpa [SimpleGraph.Walk.support_reverse] using hxQR⟩

/-- Vertically reflected `not_inClosedInner_outside_ambient_rect`: any cycle `H` whose vertices
stay in `ambCellV rev [ar_lo, ar_hi] × [ac_lo, ac_hi]` (`1 ≤ ar_lo`, `ar_hi + 1 < q + 4`,
`1 ≤ ac_lo`, `ac_hi + 1 < q + 4`) excludes every vertex strictly outside that box! -/
public theorem not_inClosedInner_outside_ambBoxV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (rev : Bool) {H : List (Fin Γ.map.F)} (hH : Γ.IsRealCycle H)
    {ar_lo ar_hi ac_lo ac_hi : ℕ}
    (hlo_r : 1 ≤ ar_lo) (hhi_r : ar_hi + 1 < q + 4)
    (hlo_c : 1 ≤ ac_lo) (hhi_c : ac_hi + 1 < q + 4)
    (hH_box : ∀ v, Γ.OnCycleVert H v →
      ∃ p : Fin (q + 4) × Fin (q + 4),
        ar_lo ≤ p.1.1 ∧ p.1.1 ≤ ar_hi ∧ ac_lo ≤ p.2.1 ∧ p.2.1 ≤ ac_hi ∧
        v ∈ W.ambCellV rev p.1 p.2) :
    ∀ (p : Fin (q + 4) × Fin (q + 4)),
      (p.1.1 < ar_lo ∨ ar_hi < p.1.1 ∨ p.2.1 < ac_lo ∨ ac_hi < p.2.1) →
      ∀ v ∈ W.ambCellV rev p.1 p.2, ¬ Γ.InClosedInner H v := by
  have hv0_out : ∃ v₀ ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner H v₀ := by
    obtain ⟨v₀, hv₀, hv₀_out⟩ := W.ambient.outer_cell
    refine ⟨v₀, hv₀, fun hcl => ?_⟩
    rcases hcl with hon | hstr
    · obtain ⟨p, hp1, hp2, hp3, hp4, hv₀p⟩ := hH_box v₀ hon
      have hne : ((⟨0, by omega⟩ : Fin (q + 4)), (⟨0, by omega⟩ : Fin (q + 4))) ≠
          (flipAmb q rev p.1, p.2) := by
        intro h; have := congrArg (fun x => x.2.1) h; dsimp only at this; omega
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hv₀ hv₀p
    · exact Γ.not_inStrictInner_of_onOuterFace hH.1 hv₀_out hstr
  cases rev
  · exact W.not_inClosedInner_outside_ambient_rect hH hlo_r hhi_r hlo_c hhi_c hH_box hv0_out
  · have hH_box' : ∀ v, Γ.OnCycleVert H v →
        ∃ p : Fin (q + 4) × Fin (q + 4),
          q + 3 - ar_hi ≤ p.1.1 ∧ p.1.1 ≤ q + 3 - ar_lo ∧ ac_lo ≤ p.2.1 ∧ p.2.1 ≤ ac_hi ∧
          v ∈ W.ambient.cell p.1 p.2 := by
      intro v hv
      obtain ⟨p, h1, h2, h3, h4, hvp⟩ := hH_box v hv
      exact ⟨(flipAmb q true p.1, p.2), by simp only [flipAmb, ↓reduceIte]; omega,
        by simp only [flipAmb, ↓reduceIte]; omega, h3, h4, hvp⟩
    intro p hout v hv
    exact W.not_inClosedInner_outside_ambient_rect hH (ar_lo := q + 3 - ar_hi) (ar_hi := q + 3 - ar_lo)
      (ac_lo := ac_lo) (ac_hi := ac_hi) (by omega) (by omega) hlo_c hhi_c hH_box' hv0_out
      (flipAmb q true p.1, p.2) (by simp only [flipAmb, ↓reduceIte]; omega) v hv

/-- `exists_column_chord_split` expressed in `cellV rev` coordinates (note `LeftC`/`RightC` only
depend on column order, which `flipRow` preserves!). -/
public theorem exists_columnV_chord_split {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 3 ≤ q) (c : Fin q) (hc0 : 0 < c.1) (hc1 : c.1 + 1 < q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P) :
    ∃ (L_L L_R : List ℕ) (LeftC RightC : List (Fin Γ.map.F)),
      Γ.IsVertexCycle L_L ∧ Γ.IsVertexCycle L_R ∧
      Γ.IsRealCycle LeftC ∧ Γ.IsRealCycle RightC ∧
      (∃ h1 : LeftC.length = L_L.length, ∀ (i : ℕ) (hi : i < L_L.length),
        Γ.map.lab (LeftC[i]'(h1.symm ▸ hi)) = some (L_L[i]'hi)) ∧
      (∃ h2 : RightC.length = L_R.length, ∀ (i : ℕ) (hi : i < L_R.length),
        Γ.map.lab (RightC[i]'(h2.symm ▸ hi)) = some (L_R[i]'hi)) ∧
      (∀ v, Γ.OnCycleVert LeftC v ↔ v ∈ L_L) ∧
      (∀ v, Γ.OnCycleVert RightC v ↔ v ∈ L_R) ∧
      (∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c'.1 < c.1 →
        ∀ v ∈ W.cellV rev r c', Γ.InStrictInner LeftC v ∧ ¬ Γ.InClosedInner RightC v) ∧
      (∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c.1 < c'.1 →
        ∀ v ∈ W.cellV rev r c', Γ.InStrictInner RightC v ∧ ¬ Γ.InClosedInner LeftC v) ∧
      (∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle LeftC z →
        (∃ e ∈ P.edges, Γ.flagOfEdge e z) ∨
        (∃ v, Γ.map.lab z = some v ∧
          ∃ p : Fin (q + 4) × Fin (q + 4),
            (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧
            v ∈ W.ambCellV rev p.1 p.2)) ∧
      (∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle RightC z →
        (∃ e ∈ P.edges, Γ.flagOfEdge e z) ∨
        (∃ v, Γ.map.lab z = some v ∧
          ∃ p : Fin (q + 4) × Fin (q + 4),
            (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧
            v ∈ W.ambCellV rev p.1 p.2)) := by
  have hex_P' : ∃ (u' v' : ℕ) (P' : Γ.adj.Walk u' v'),
      W.IsOrientedColumn (by omega) c P' ∧ ∀ e, e ∈ P'.edges ↔ e ∈ P.edges := by
    cases rev
    · exact ⟨uP, vP, P, hP, fun _ => Iff.rfl⟩
    · exact ⟨vP, uP, P.reverse, hP, fun e => by simp [SimpleGraph.Walk.edges_reverse]⟩
  obtain ⟨u', v', P', hP', hedges⟩ := hex_P'
  obtain ⟨L_L, L_R, LeftC, RightC, h1, h2, h3, h4, h5, h6, h7, h8, hL, hR, hLe, hRe⟩ :=
    W.exists_column_chord_split hq c hc0 hc1 P' hP'
  refine ⟨L_L, L_R, LeftC, RightC, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_⟩
  · intro r c' hr1 hr2 hlt v hv
    exact hL (flipRow q rev r) c' (by cases rev <;> simp only [flipRow, Bool.false_eq_true, ↓reduceIte] <;> omega)
      (by cases rev <;> simp only [flipRow, Bool.false_eq_true, ↓reduceIte] <;> omega) hlt v hv
  · intro r c' hr1 hr2 hgt v hv
    exact hR (flipRow q rev r) c' (by cases rev <;> simp only [flipRow, Bool.false_eq_true, ↓reduceIte] <;> omega)
      (by cases rev <;> simp only [flipRow, Bool.false_eq_true, ↓reduceIte] <;> omega) hgt v hv
  · intro z hz
    rcases hLe z hz with ⟨e, he, hfz⟩ | ⟨v, hlv, p, hp, hvp⟩
    · exact Or.inl ⟨e, (hedges e).mp he, hfz⟩
    · exact Or.inr ⟨v, hlv, (flipAmb q rev p.1, p.2),
        by have := p.1.2; cases rev <;> simp only [flipAmb, Bool.false_eq_true, ↓reduceIte] <;> omega,
        by simpa only [ambCellV, flipAmb_invol] using hvp⟩
  · intro z hz
    rcases hRe z hz with ⟨e, he, hfz⟩ | ⟨v, hlv, p, hp, hvp⟩
    · exact Or.inl ⟨e, (hedges e).mp he, hfz⟩
    · exact Or.inr ⟨v, hlv, (flipAmb q rev p.1, p.2),
        by have := p.1.2; cases rev <;> simp only [flipAmb, Bool.false_eq_true, ↓reduceIte] <;> omega,
        by simpa only [ambCellV, flipAmb_invol] using hvp⟩

/-! ## Part 2: U-Arch Spanning Tree `T`, Observation 11.4, and Claim 11.4 -/

/-- Helper: cells in a vertical column segment `[r_lo, r_hi]` at column `c` of `cellV rev`. -/
@[expose] public def colSegVertsV {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_lo r_hi : ℕ) (c : Fin q) : Finset ℕ :=
  ((Finset.univ : Finset (Fin q)).filter fun r => r_lo ≤ r.1 ∧ r.1 ≤ r_hi).biUnion
    fun r => W.cellV rev r c

public theorem mem_colSegVertsV_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_lo r_hi : ℕ) (c : Fin q) (v : ℕ) :
    v ∈ colSegVertsV W rev r_lo r_hi c ↔
      ∃ r : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧ v ∈ W.cellV rev r c := by
  simp [colSegVertsV, and_assoc]

private theorem colSegVertsV_connected {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_lo r_hi : ℕ) (c : Fin q) :
    ∀ u ∈ colSegVertsV W rev r_lo r_hi c, ∀ v ∈ colSegVertsV W rev r_lo r_hi c,
      ∃ p : Γ.adj.Walk u v, ∀ x ∈ p.support, x ∈ colSegVertsV W rev r_lo r_hi c := by
  intro u hu v hv
  rcases (mem_colSegVertsV_iff W rev r_lo r_hi c u).mp hu with ⟨ru, hru1, hru2, hru⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_hi c v).mp hv with ⟨rv, hrv1, hrv2, hrv⟩
  have hru_a : u ∈ W.ambCellV rev ⟨ru.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ := by
    rwa [← cellV_eq_ambCellV]
  have hrv_a : v ∈ W.ambCellV rev ⟨rv.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ := by
    rwa [← cellV_eq_ambCellV]
  let r_top := min r_hi (q - 1)
  let Pbox : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => r_lo + 2 ≤ (flipAmb q rev p.1).1 ∧ (flipAmb q rev p.1).1 ≤ r_top + 2 ∧
      c.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ c.1 + 2
  have hPbox_rect : ∀ p : Fin (q + 4) × Fin (q + 4),
      Pbox p ↔ (if rev then q + 3 - (r_top + 2) else r_lo + 2) ≤ p.1.1 ∧
               p.1.1 ≤ (if rev then q + 3 - (r_lo + 2) else r_top + 2) ∧
               c.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ c.1 + 2 := by
    intro p; have := p.1.2
    cases rev
    · simp only [Pbox, flipAmb, Bool.false_eq_true, ↓reduceIte]
    · simp only [Pbox, flipAmb, ↓reduceIte]; omega
  have hconn := W.ambient.cellUnion_connected Pbox
    (gridRect_connected _ _ _ _ Pbox hPbox_rect)
  obtain ⟨w, hw⟩ := hconn u
    ⟨(flipAmb q rev ⟨ru.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩),
      by dsimp only [Pbox, r_top]; rw [flipAmb_invol]; dsimp only; omega, hru_a⟩
    v ⟨(flipAmb q rev ⟨rv.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩),
      by dsimp only [Pbox, r_top]; rw [flipAmb_invol]; dsimp only; omega, hrv_a⟩
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := hw x hx
  have hr_eq : (flipAmb q rev p.1).1 - 2 < q := by dsimp only [Pbox, r_top] at hp; omega
  refine (mem_colSegVertsV_iff W rev r_lo r_hi c x).mpr
    ⟨⟨(flipAmb q rev p.1).1 - 2, hr_eq⟩, by dsimp only [Pbox, r_top] at hp ⊢; omega,
      by dsimp only [Pbox, r_top] at hp ⊢; omega, ?_⟩
  rw [cellV_eq_ambCellV]
  dsimp only [ambCellV]
  have h1 : flipAmb q rev ⟨(flipAmb q rev p.1).1 - 2 + 2, by omega⟩ = p.1 := by
    have : (⟨(flipAmb q rev p.1).1 - 2 + 2, by omega⟩ : Fin (q + 4)) = flipAmb q rev p.1 :=
      Fin.ext (by dsimp only [Pbox, r_top] at hp ⊢; omega)
    rw [this, flipAmb_invol]
  have h2 : (⟨c.1 + 2, by omega⟩ : Fin (q + 4)) = p.2 := Fin.ext (by dsimp only [Pbox] at hp ⊢; omega)
  rwa [h1, h2]

/-- **U-arch spanning tree `T = T_L ∪ Q_A ∪ T_R`**:
For `c_L + 1 < c_R` and `r_A < r_B < q`, builds:
- spanning trees `T_L` on `colSegVertsV W rev r_A r_B c_L` and `T_R` on `colSegVertsV W rev r_A r_B c_R`,
- a simple bridge path `Q_A` (a subpath of an `r_A`-oriented row `J_A`) from `x_L ∈ W.cellV rev r_A c_L`
  to `x_R ∈ W.cellV rev r_A c_R` whose internal vertices all lie in `row r_A` and cols `(c_L, c_R)`,
- and their disjoint union `T : FinSimpleGraph`, which is a spanning tree (`T.adj ≤ Γ.adj`,
  connected, unique simple paths), such that for EVERY `u ∈ T_L` and `v ∈ T_R`, the unique simple
  path in `T` from `v` to `u` is `p_R ++ Q_A.reverse ++ p_L` (containing ALL of `Q_A`!). -/
public structure UArchData {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_B : ℕ) (c_L c_R : Fin q) where
  hrA_lt : r_A < q
  T : FinSimpleGraph
  T_L : FinSimpleGraph
  T_R : FinSimpleGraph
  x_L : ℕ
  x_R : ℕ
  Q_A : Γ.adj.Walk x_L x_R
  J_A_u : ℕ
  J_A_v : ℕ
  J_A : Γ.adj.Walk J_A_u J_A_v
  hJ_A : W.IsOrientedRowV rev (by omega) ⟨r_A, hrA_lt⟩ J_A
  hQ_A_path : Q_A.IsPath
  hQ_A_subJ : ∀ x ∈ Q_A.support, x ∈ J_A.support
  hQ_A_mono : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ Q_A.length) (c₁ c₂ : Fin q),
    Q_A.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, hrA_lt⟩ c₁ →
    Q_A.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, hrA_lt⟩ c₂ →
    c₁.1 ≤ c₂.1
  hxL_cell : x_L ∈ W.cellV rev ⟨r_A, hrA_lt⟩ c_L
  hxR_cell : x_R ∈ W.cellV rev ⟨r_A, hrA_lt⟩ c_R
  hQ_A_int : ∀ x ∈ Q_A.support.tail.dropLast,
    ∃ c : Fin q, c_L.1 < c.1 ∧ c.1 < c_R.1 ∧ x ∈ W.cellV rev ⟨r_A, hrA_lt⟩ c
  hQ_A_hits : ∀ c : Fin q, c_L.1 < c.1 → c.1 < c_R.1 →
    ∃ x ∈ Q_A.support, x ∈ W.cellV rev ⟨r_A, hrA_lt⟩ c
  hTL_verts : T_L.verts = colSegVertsV W rev r_A r_B c_L
  hTR_verts : T_R.verts = colSegVertsV W rev r_A r_B c_R
  hTL_adj : T_L.adj ≤ Γ.adj
  hTR_adj : T_R.adj ≤ Γ.adj
  hTL_conn : ∀ u ∈ T_L.verts, ∀ v ∈ T_L.verts, T_L.adj.Reachable u v
  hTR_conn : ∀ u ∈ T_R.verts, ∀ v ∈ T_R.verts, T_R.adj.Reachable u v
  hTL_acyc : ∀ u v, ∀ p q : T_L.adj.Walk u v, p.IsPath → q.IsPath → p = q
  hTR_acyc : ∀ u v, ∀ p q : T_R.adj.Walk u v, p.IsPath → q.IsPath → p = q
  hT_verts : T.verts = T_L.verts ∪ Q_A.support.toFinset ∪ T_R.verts
  hT_adj : T.adj ≤ Γ.adj
  hT_adj_iff : ∀ u v, T.adj.Adj u v ↔ T_L.adj.Adj u v ∨ s(u, v) ∈ Q_A.edges ∨ T_R.adj.Adj u v
  hT_acyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q

public theorem exists_uArch {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_B : ℕ) (hrA : r_A < r_B) (hrB : r_B < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1) :
    Nonempty (UArchData W rev r_A r_B c_L c_R) := by
  classical
  have hq : 0 < q := by omega
  let VL := colSegVertsV W rev r_A r_B c_L
  let VR := colSegVertsV W rev r_A r_B c_R
  have hVL_sub : VL ⊆ Γ.verts := fun v hv => by
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_L v).mp hv with ⟨r, _, _, hvr⟩
    exact W.cell_sub _ _ hvr
  have hVR_sub : VR ⊆ Γ.verts := fun v hv => by
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_R v).mp hv with ⟨r, _, _, hvr⟩
    exact W.cell_sub _ _ hvr
  obtain ⟨T_L, hTL_v, hTL_a, hTL_c, hTL_ac⟩ :=
    Γ.exists_spanning_tree VL hVL_sub (colSegVertsV_connected W rev r_A r_B c_L)
  obtain ⟨T_R, hTR_v, hTR_a, hTR_c, hTR_ac⟩ :=
    Γ.exists_spanning_tree VR hVR_sub (colSegVertsV_connected W rev r_A r_B c_R)
  obtain ⟨uJ, vJ, J_A, hJ_A⟩ := W.exists_isOrientedRowV rev hq ⟨r_A, by omega⟩
  obtain ⟨wL, hwL_J, hwL_c⟩ := hJ_A.hits_col W rev hq ⟨r_A, by omega⟩ c_L
  obtain ⟨wR, hwR_J, hwR_c⟩ := hJ_A.hits_col W rev hq ⟨r_A, by omega⟩ c_R
  have hdisj_LR : Disjoint (VL : Set ℕ) (VR : Set ℕ) := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_L x).mp hxL with ⟨r₁, _, _, h1⟩
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_R x).mp hxR with ⟨r₂, _, _, h2⟩
    exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ c_L r₂ c_R
      (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) h1 h2
  have hwL_VL : wL ∈ (VL : Set ℕ) := (mem_colSegVertsV_iff W rev r_A r_B c_L wL).mpr
    ⟨⟨r_A, by omega⟩, le_rfl, le_of_lt hrA, hwL_c⟩
  have hwR_VR : wR ∈ (VR : Set ℕ) := (mem_colSegVertsV_iff W rev r_A r_B c_R wR).mpr
    ⟨⟨r_A, by omega⟩, le_rfl, le_of_lt hrA, hwR_c⟩
  -- Take minimal connecting subpath of `J_A` between `VL` and `VR`!
  obtain ⟨kL_raw, hkL_raw, hkL_eq⟩ := List.mem_iff_getElem.mp hwL_J
  obtain ⟨kR_raw, hkR_raw, hkR_eq⟩ := List.mem_iff_getElem.mp hwR_J
  have hkLR : kL_raw < kR_raw := by
    by_contra hge
    have hle : kR_raw ≤ kL_raw := by omega
    have hmono := hJ_A.col_mono W rev hq ⟨r_A, by omega⟩ hle
      (by rw [SimpleGraph.Walk.length_support] at hkL_raw; omega) (hkR_eq.symm ▸ hwR_c) (hkL_eq.symm ▸ hwL_c)
    omega
  -- Pick `iL` = largest index `< kR_raw` with `J_A[iL] ∈ VL`, then `iR` = smallest index `> iL` with `J_A[iR] ∈ VR`.
  let S_L := (Finset.range kR_raw).filter fun k =>
    ∃ hk : k ≤ J_A.length, J_A.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ VL
  have hSL_ne : S_L.Nonempty := ⟨kL_raw, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hkLR, by rw [SimpleGraph.Walk.length_support] at hkL_raw; omega, hkL_eq.symm ▸ hwL_VL⟩⟩
  let iL := S_L.max' hSL_ne
  have hiL_mem := Finset.mem_filter.mp (Finset.max'_mem S_L hSL_ne)
  have hiL_lt : iL < kR_raw := Finset.mem_range.mp hiL_mem.1
  obtain ⟨hiL_le, hiL_VL⟩ := hiL_mem.2
  let S_R := (Finset.Icc (iL + 1) kR_raw).filter fun k =>
    ∃ hk : k ≤ J_A.length, J_A.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ VR
  have hSR_ne : S_R.Nonempty := ⟨kR_raw, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [SimpleGraph.Walk.length_support] at hkR_raw; omega,
      hkR_eq.symm ▸ hwR_VR⟩⟩
  let iR := S_R.min' hSR_ne
  have hiR_mem := Finset.mem_filter.mp (Finset.min'_mem S_R hSR_ne)
  have hiR_icc := Finset.mem_Icc.mp hiR_mem.1
  obtain ⟨hiR_le, hiR_VR⟩ := hiR_mem.2
  set sl := walkSlice J_A iL iR (by omega) hiR_le
  set x_L := sl.1
  set x_R := sl.2.1
  set Q_A : Γ.adj.Walk x_L x_R := sl.2.2
  have hQA_path : Q_A.IsPath := walkSlice_isPath J_A iL iR (by omega) hiR_le hJ_A.1.1
  have hQA_len : Q_A.length = iR - iL := walkSlice_len J_A iL iR (by omega) hiR_le
  have hxL_eq : x_L = J_A.support[iL]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    walkSlice_fst J_A iL iR (by omega) hiR_le
  have hxR_eq : x_R = J_A.support[iR]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    walkSlice_snd J_A iL iR (by omega) hiR_le
  have hJ_row_mem : ∀ x ∈ J_A.support, ∃ c : Fin q, x ∈ W.cellV rev ⟨r_A, by omega⟩ c :=
    fun x hx => hJ_A.1.2.1 x hx
  have hxL_cell : x_L ∈ W.cellV rev ⟨r_A, by omega⟩ c_L := by
    obtain ⟨c, hxc⟩ := hJ_row_mem x_L (hxL_eq ▸ List.getElem_mem _)
    obtain ⟨r, _, _, hxr⟩ := (mem_colSegVertsV_iff W rev r_A r_B c_L x_L).mp (hxL_eq ▸ hiL_VL)
    have heq : (⟨r_A, by omega⟩, c) = (r, c_L) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hxc hxr
    have hc : c = c_L := (Prod.mk.inj heq).2
    rwa [hc] at hxc
  have hxR_cell : x_R ∈ W.cellV rev ⟨r_A, by omega⟩ c_R := by
    obtain ⟨c, hxc⟩ := hJ_row_mem x_R (hxR_eq ▸ List.getElem_mem _)
    obtain ⟨r, _, _, hxr⟩ := (mem_colSegVertsV_iff W rev r_A r_B c_R x_R).mp (hxR_eq ▸ hiR_VR)
    have heq : (⟨r_A, by omega⟩, c) = (r, c_R) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hxc hxr
    have hc : c = c_R := (Prod.mk.inj heq).2
    rwa [hc] at hxc
  have hQA_subJ : ∀ x ∈ Q_A.support, x ∈ J_A.support := fun x hx => by
    obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff J_A iL iR (by omega) hiR_le x).mp hx
    exact List.getElem_mem _
  have hQA_mono : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ Q_A.length) (c₁ c₂ : Fin q),
      Q_A.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c₁ →
      Q_A.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c₂ →
      c₁.1 ≤ c₂.1 := by
    intro i j hij hj c₁ c₂ h1 h2
    rw [walkSlice_getElem J_A iL iR (by omega) hiR_le i (by omega)] at h1
    rw [walkSlice_getElem J_A iL iR (by omega) hiR_le j (by omega)] at h2
    exact hJ_A.col_mono W rev hq ⟨r_A, by omega⟩ (by omega) (by omega) h1 h2
  have hQA_int_avoid : ∀ k (hk : k ≤ Q_A.length), 0 < k → k < Q_A.length →
      Q_A.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ VL ∧
      Q_A.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ VR := by
    intro k hk hk0 hkL
    rw [walkSlice_getElem J_A iL iR (by omega) hiR_le k (by omega)]
    constructor
    · intro hmem
      have hle : iL + k ≤ iL := Finset.le_max' S_L (iL + k) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hmem⟩)
      omega
    · intro hmem
      have hge : iR ≤ iL + k := Finset.min'_le S_R (iL + k) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hmem⟩)
      omega
  have hQA_int : ∀ x ∈ Q_A.support.tail.dropLast,
      ∃ c : Fin q, c_L.1 < c.1 ∧ c.1 < c_R.1 ∧ x ∈ W.cellV rev ⟨r_A, by omega⟩ c := by
    intro x hx
    have hx_sup : x ∈ Q_A.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_sup
    have hk_le : k ≤ Q_A.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) Q_A hQA_path hx
    have hk0 : 0 < k := by
      by_contra h0; have hk0' : k = 0 := by omega
      exact hne.1 (by simpa only [hk0'] using walk_support_zero Q_A)
    have hkL : k < Q_A.length := by
      by_contra hL; have hkL' : k = Q_A.length := by omega
      exact hne.2 (by simpa only [hkL'] using walk_support_last Q_A)
    obtain ⟨c, hxc⟩ := hJ_row_mem _ (hQA_subJ _ (List.getElem_mem _))
    have hc1 : c_L.1 ≤ c.1 := hQA_mono 0 k (Nat.zero_le _) hk_le c_L c (by rw [walk_support_zero]; exact hxL_cell) hxc
    have hc2 : c.1 ≤ c_R.1 := hQA_mono k Q_A.length hk_le le_rfl c c_R hxc (by rw [walk_support_last]; exact hxR_cell)
    have hav := hQA_int_avoid k hk_le hk0 hkL
    have hneL : c ≠ c_L := fun h => hav.1 ((mem_colSegVertsV_iff W rev r_A r_B c_L _).mpr
      ⟨⟨r_A, by omega⟩, le_rfl, le_of_lt hrA, h ▸ hxc⟩)
    have hneR : c ≠ c_R := fun h => hav.2 ((mem_colSegVertsV_iff W rev r_A r_B c_R _).mpr
      ⟨⟨r_A, by omega⟩, le_rfl, le_of_lt hrA, h ▸ hxc⟩)
    exact ⟨c, by omega, by omega, hxc⟩
  have hQA_hits : ∀ c : Fin q, c_L.1 < c.1 → c.1 < c_R.1 →
      ∃ x ∈ Q_A.support, x ∈ W.cellV rev ⟨r_A, by omega⟩ c := by
    intro c hc1 hc2
    obtain ⟨x, hxJ, hxc⟩ := hJ_A.hits_col W rev hq ⟨r_A, by omega⟩ c
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxJ
    have hk_le : k ≤ J_A.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    have hk1 : iL ≤ k := by
      by_contra hlt
      have hmono := hJ_A.col_mono W rev hq ⟨r_A, by omega⟩ (by omega) hiL_le hxc (hxL_eq ▸ hxL_cell)
      omega
    have hk2 : k ≤ iR := by
      by_contra hlt
      have hmono := hJ_A.col_mono W rev hq ⟨r_A, by omega⟩ (by omega) hk_le (hxR_eq ▸ hxR_cell) hxc
      omega
    exact ⟨_, (mem_walkSlice_support_iff J_A iL iR (by omega) hiR_le _).mpr ⟨k, hk_le, hk1, hk2, rfl⟩, hxc⟩
  -- Build `T = T_L ∪ Q_A ∪ T_R` and prove it is acyclic!
  let T : FinSimpleGraph := {
    verts := T_L.verts ∪ Q_A.support.toFinset ∪ T_R.verts
    adj := {
      Adj := fun u v => T_L.adj.Adj u v ∨ s(u, v) ∈ Q_A.edges ∨ T_R.adj.Adj u v
      symm := ⟨fun u v h => by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by rwa [Sym2.eq_swap]))
        · exact Or.inr (Or.inr h.symm)⟩
      loopless := ⟨fun u h => by
        rcases h with h | h | h
        · exact h.ne rfl
        · exact (Q_A.adj_of_mem_edges h).ne rfl
        · exact h.ne rfl⟩
    }
    adj_verts := fun u v h => by
      rcases h with h | h | h
      · have hv := T_L.adj_verts u v h
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hv.1),
               Finset.mem_union_left _ (Finset.mem_union_left _ hv.2)⟩
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (Q_A.fst_mem_support_of_mem_edges h))),
               Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (Q_A.snd_mem_support_of_mem_edges h)))⟩
      · have hv := T_R.adj_verts u v h
        exact ⟨Finset.mem_union_right _ hv.1, Finset.mem_union_right _ hv.2⟩
  }
  have hT_adj : T.adj ≤ Γ.adj := fun u v h => by
    rcases h with h | h | h
    · exact hTL_a h
    · exact Q_A.adj_of_mem_edges h
    · exact hTR_a h
  -- Disjointness facts for acyclicity of `T`:
  -- `T_L.verts ∩ Q_A.support = {x_L}`, `T_R.verts ∩ Q_A.support = {x_R}`, `T_L.verts ∩ T_R.verts = ∅`!
  have hTL_QA : ∀ x, x ∈ T_L.verts → x ∈ Q_A.support → x = x_L := by
    intro x hxL hxQ
    by_contra hne
    have hneR : x ≠ x_R := fun h => Set.disjoint_left.mp hdisj_LR (hTL_v ▸ hxL) (h ▸ hxR_eq ▸ hiR_VR)
    have hint := mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) Q_A hQA_path hxQ hne hneR
    obtain ⟨c, hc1, hc2, hxc⟩ := hQA_int x hint
    have hxL' : x ∈ colSegVertsV W rev r_A r_B c_L := show x ∈ VL from hTL_v ▸ hxL
    obtain ⟨r, _, _, hxr⟩ := (mem_colSegVertsV_iff W rev r_A r_B c_L x).mp hxL'
    exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c r c_L
      (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hxc hxr
  have hTR_QA : ∀ x, x ∈ T_R.verts → x ∈ Q_A.support → x = x_R := by
    intro x hxR hxQ
    by_contra hne
    have hneL : x ≠ x_L := fun h => Set.disjoint_left.mp hdisj_LR (h ▸ hxL_eq ▸ hiL_VL) (hTR_v ▸ hxR)
    have hint := mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) Q_A hQA_path hxQ hneL hne
    obtain ⟨c, hc1, hc2, hxc⟩ := hQA_int x hint
    have hxR' : x ∈ colSegVertsV W rev r_A r_B c_R := show x ∈ VR from hTR_v ▸ hxR
    obtain ⟨r, _, _, hxr⟩ := (mem_colSegVertsV_iff W rev r_A r_B c_R x).mp hxR'
    exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c r c_R
      (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hxc hxr
  -- Prove `T` is acyclic: any simple path in `T` cannot contain a cycle, i.e., if `p ≠ q` are
  -- simple paths in `T` with the same endpoints, we get a contradiction!
  -- Clean direct proof: build a graph homomorphism / edge-count argument? Even cleaner:
  -- Count `T.edgePairs.card` vs `T.verts.card`? No, even shorter:
  -- Every edge of `Q_A` is a BRIDGE of `T` (separates `T_L ∪ Q_A[0..m]` from `Q_A[m+1..len] ∪ T_R`),
  -- and every edge of `T_L` (resp. `T_R`) is a bridge of `T_L` (resp. `T_R`)!
  -- So ANY edge `s(a, b)` of `T` disconnects `a` from `b` in `T \ {s(a, b)}`!
  have hbridge : ∀ a b : ℕ, T.adj.Adj a b →
      ∀ p : T.adj.Walk a b, s(a, b) ∉ p.edges → False := by
    intro a b hab p hnot
    -- Partition `T.verts` into two disjoint sets `SideA, SideB` separated ONLY by `s(a, b)`!
    have hside : ∃ S : Set ℕ, a ∈ S ∧ b ∉ S ∧
        ∀ x y, T.adj.Adj x y → s(x, y) ≠ s(a, b) → (x ∈ S ↔ y ∈ S) := by
      rcases hab with hL | hQ | hR
      · -- Edge of `T_L`: `S = {z ∈ T_L.verts | Reachable in (T_L \ {a,b}) a z} ∪ (if x_L in that then Q_A ∪ T_R else ∅)`!
        let TL' : SimpleGraph ℕ := {
          Adj := fun x y => T_L.adj.Adj x y ∧ s(x, y) ≠ s(a, b)
          symm := ⟨fun _ _ ⟨h, hn⟩ => ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩
        }
        have hnab : ¬ TL'.Reachable a b := by
          rintro ⟨w⟩
          have hw' : ∃ wL : T_L.adj.Walk a b, wL.IsPath ∧ s(a, b) ∉ wL.edges := by
            have hlift : ∀ {x y : ℕ} (r : TL'.Walk x y),
                ∃ rL : T_L.adj.Walk x y, s(a, b) ∉ rL.edges := by
              intro x y r; induction r with
              | nil => exact ⟨.nil, by simp⟩
              | @cons x₁ x₂ x₃ h12 rest ih =>
                obtain ⟨rL, hrL⟩ := ih
                refine ⟨.cons h12.1 rL, ?_⟩
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
                rintro (h | h)
                · exact h12.2 h.symm
                · exact hrL h
            obtain ⟨rL, hrL⟩ := hlift w
            exact ⟨rL.toPath.1, rL.toPath.2, fun h => hrL (SimpleGraph.Walk.edges_toPath_subset_edges rL h)⟩
          obtain ⟨wL, hwL_p, hwL_not⟩ := hw'
          have h1 : (SimpleGraph.Walk.cons hL .nil : T_L.adj.Walk a b).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [hL.ne]
          have heq := hTL_ac a b wL (.cons hL .nil) hwL_p h1
          exact hwL_not (heq ▸ by simp)
        let S : Set ℕ := {z | TL'.Reachable a z ∨ (TL'.Reachable a x_L ∧ (z ∈ Q_A.support ∨ z ∈ T_R.verts))}
        refine ⟨S, Or.inl (SimpleGraph.Reachable.refl a), ?_, ?_⟩
        · rintro (hr | ⟨hxL, hQR⟩)
          · exact hnab hr
          · rcases hQR with hQ' | hR'
            · have hbxL : b = x_L := hTL_QA b (T_L.adj_verts a b hL).2 hQ'
              exact hnab (hbxL ▸ hxL)
            · exact Set.disjoint_left.mp hdisj_LR (hTL_v ▸ (T_L.adj_verts a b hL).2) (hTR_v ▸ hR')
        · intro x y hxy hne
          have hstep : ∀ u v, T.adj.Adj u v → s(u, v) ≠ s(a, b) → u ∈ S → v ∈ S := by
            intro u v huv hne' hu
            rcases huv with huL | huQ | huR
            · have huv' : TL'.Adj u v := ⟨huL, hne'⟩
              rcases hu with hr | ⟨hxL, huQR⟩
              · exact Or.inl (hr.trans huv'.reachable)
              · rcases huQR with huQ' | huR'
                · have huxL : u = x_L := hTL_QA u (T_L.adj_verts u v huL).1 huQ'
                  exact Or.inl ((huxL ▸ hxL).trans huv'.reachable)
                · exact absurd (hTL_v ▸ (T_L.adj_verts u v huL).1)
                    (fun h => Set.disjoint_left.mp hdisj_LR h (hTR_v ▸ huR'))
            · have hu_Q : u ∈ Q_A.support := Q_A.fst_mem_support_of_mem_edges huQ
              have hv_Q : v ∈ Q_A.support := Q_A.snd_mem_support_of_mem_edges huQ
              rcases hu with hr | ⟨hxL, _⟩
              · have huL : u ∈ T_L.verts := by
                  rcases hr with ⟨w⟩
                  cases w with
                  | nil => exact (T_L.adj_verts a b hL).1
                  | cons h1 rest =>
                    have hlast : ∀ {p q' : ℕ} (wk : TL'.Walk p q'), p ∈ T_L.verts → q' ∈ T_L.verts := by
                      intro p q' wk; induction wk with
                      | nil => exact id
                      | cons h1' _ ih => intro _; exact ih (T_L.adj_verts _ _ h1'.1).2
                    exact hlast (.cons h1 rest) (T_L.adj_verts a b hL).1
                have huxL : u = x_L := hTL_QA u huL hu_Q
                exact Or.inr ⟨huxL ▸ hr, Or.inl hv_Q⟩
              · exact Or.inr ⟨hxL, Or.inl hv_Q⟩
            · rcases hu with hr | ⟨hxL, _⟩
              · exfalso
                have huL : u ∈ T_L.verts := by
                  rcases hr with ⟨w⟩
                  have hlast : ∀ {p q' : ℕ} (wk : TL'.Walk p q'), p ∈ T_L.verts → q' ∈ T_L.verts := by
                    intro p q' wk; induction wk with
                    | nil => exact id
                    | cons h1' _ ih => intro _; exact ih (T_L.adj_verts _ _ h1'.1).2
                  exact hlast w (T_L.adj_verts a b hL).1
                exact Set.disjoint_left.mp hdisj_LR (hTL_v ▸ huL) (hTR_v ▸ (T_R.adj_verts u v huR).1)
              · exact Or.inr ⟨hxL, Or.inr (T_R.adj_verts u v huR).2⟩
          exact ⟨hstep x y hxy hne, hstep y x hxy.symm (by rwa [Sym2.eq_swap])⟩
      · -- Edge of `Q_A`: `s(a, b) = s(Q_A[m], Q_A[m+1])`, `S = T_L.verts ∪ Q_A[0..m]`!
        obtain ⟨m, hm, hmeq⟩ := (walk_mem_edges_iff Q_A _).mp hQ
        have hnd := List.nodup_iff_injective_getElem.mp hQA_path.support_nodup
        let PrefixSet : Set ℕ := {z | ∃ k, ∃ hk : k ≤ m,
          Q_A.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = z}
        let S : Set ℕ := {z | z ∈ T_L.verts ∨ z ∈ PrefixSet}
        have hstep_S : ∀ x y, T.adj.Adj x y → s(x, y) ≠ s(a, b) → x ∈ S → y ∈ S := by
          intro x y hxy hne hx
          rcases hxy with hL | hQ' | hR
          · exact Or.inl (T_L.adj_verts x y hL).2
          · obtain ⟨k, hk, hkeq⟩ := (walk_mem_edges_iff Q_A _).mp hQ'
            have hne_km : k ≠ m := fun hkm => by
              subst hkm; exact hne (hkeq.trans hmeq.symm)
            have hx_idx : ∃ i, ∃ hi : i ≤ m,
                Q_A.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
              rcases hx with hxL | hxP
              · have hx_Q : x ∈ Q_A.support := Q_A.fst_mem_support_of_mem_edges hQ'
                exact ⟨0, Nat.zero_le _, (walk_support_zero Q_A).trans (hTL_QA x hxL hx_Q).symm⟩
              · exact hxP
            obtain ⟨i, hi, hieq⟩ := hx_idx
            rcases Sym2.eq_iff.mp hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hik : i = k := Fin.mk.inj (hnd (a₁ := ⟨i, by rw [SimpleGraph.Walk.length_support]; omega⟩)
                (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) (hieq.trans h1))
              exact Or.inr ⟨k + 1, by omega, h2.symm⟩
            · have hik : i = k + 1 := Fin.mk.inj (hnd (a₁ := ⟨i, by rw [SimpleGraph.Walk.length_support]; omega⟩)
                (a₂ := ⟨k + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩) (hieq.trans h1))
              exact Or.inr ⟨k, by omega, h2.symm⟩
          · exfalso
            rcases hx with hxL | ⟨k, hk, rfl⟩
            · exact Set.disjoint_left.mp hdisj_LR (hTL_v ▸ hxL) (hTR_v ▸ (T_R.adj_verts x y hR).1)
            · have hxR' : Q_A.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x_R :=
                hTR_QA _ (T_R.adj_verts _ y hR).1 (List.getElem_mem _)
              have hkL : k = Q_A.length := Fin.mk.inj (hnd (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
                (a₂ := ⟨Q_A.length, by rw [SimpleGraph.Walk.length_support]; omega⟩)
                (hxR'.trans (walk_support_last Q_A).symm))
              omega
        have hm_in : Q_A.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ S :=
          Or.inr ⟨m, le_rfl, rfl⟩
        have hm1_out : Q_A.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ S := by
          rintro (hL | ⟨k, hk, heq⟩)
          · have hxL' : Q_A.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = x_L :=
              hTL_QA _ hL (List.getElem_mem _)
            have := Fin.mk.inj (hnd (a₁ := ⟨m + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩)
              (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩)
              (hxL'.trans (walk_support_zero Q_A).symm)); omega
          · have := Fin.mk.inj (hnd (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
              (a₂ := ⟨m + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq); omega
        rcases Sym2.eq_iff.mp hmeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨S, hm_in, hm1_out, fun x y hxy hne =>
            ⟨hstep_S x y hxy hne, hstep_S y x hxy.symm (by rwa [Sym2.eq_swap])⟩⟩
        · refine ⟨Sᶜ, hm1_out, by simp [hm_in], fun x y hxy hne => ?_⟩
          have hiff : x ∈ S ↔ y ∈ S :=
            ⟨hstep_S x y hxy hne, hstep_S y x hxy.symm (by rwa [Sym2.eq_swap])⟩
          exact not_congr hiff
      · -- Edge of `T_R`: symmetric to `T_L`!
        let TR' : SimpleGraph ℕ := {
          Adj := fun x y => T_R.adj.Adj x y ∧ s(x, y) ≠ s(a, b)
          symm := ⟨fun _ _ ⟨h, hn⟩ => ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩
        }
        have hnab : ¬ TR'.Reachable a b := by
          rintro ⟨w⟩
          have hlift : ∀ {x y : ℕ} (r : TR'.Walk x y),
              ∃ rR : T_R.adj.Walk x y, s(a, b) ∉ rR.edges := by
            intro x y r; induction r with
            | nil => exact ⟨.nil, by simp⟩
            | @cons x₁ x₂ x₃ h12 rest ih =>
              obtain ⟨rR, hrR⟩ := ih
              refine ⟨.cons h12.1 rR, ?_⟩
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
              rintro (h | h)
              · exact h12.2 h.symm
              · exact hrR h
          obtain ⟨rR, hrR⟩ := hlift w
          have h1 : (SimpleGraph.Walk.cons hR .nil : T_R.adj.Walk a b).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; simp [hR.ne]
          have heq := hTR_ac a b rR.toPath.1 (.cons hR .nil) rR.toPath.2 h1
          exact hrR (SimpleGraph.Walk.edges_toPath_subset_edges rR (heq ▸ by simp))
        let S : Set ℕ := {z | TR'.Reachable a z ∨ (TR'.Reachable a x_R ∧ (z ∈ Q_A.support ∨ z ∈ T_L.verts))}
        refine ⟨S, Or.inl (SimpleGraph.Reachable.refl a), ?_, ?_⟩
        · rintro (hr | ⟨hxR, hQL⟩)
          · exact hnab hr
          · rcases hQL with hQ' | hL'
            · have hbxR : b = x_R := hTR_QA b (T_R.adj_verts a b hR).2 hQ'
              exact hnab (hbxR ▸ hxR)
            · exact Set.disjoint_left.mp hdisj_LR (hTL_v ▸ hL') (hTR_v ▸ (T_R.adj_verts a b hR).2)
        · intro x y hxy hne
          have hstep : ∀ u v, T.adj.Adj u v → s(u, v) ≠ s(a, b) → u ∈ S → v ∈ S := by
            intro u v huv hne' hu
            rcases huv with huL | huQ | huR
            · rcases hu with hr | ⟨hxR, _⟩
              · exfalso
                have huR : u ∈ T_R.verts := by
                  rcases hr with ⟨w⟩
                  have hlast : ∀ {p q' : ℕ} (wk : TR'.Walk p q'), p ∈ T_R.verts → q' ∈ T_R.verts := by
                    intro p q' wk; induction wk with
                    | nil => exact id
                    | cons h1' _ ih => intro _; exact ih (T_R.adj_verts _ _ h1'.1).2
                  exact hlast w (T_R.adj_verts a b hR).1
                exact Set.disjoint_left.mp hdisj_LR (hTL_v ▸ (T_L.adj_verts u v huL).1) (hTR_v ▸ huR)
              · exact Or.inr ⟨hxR, Or.inr (T_L.adj_verts u v huL).2⟩
            · have hu_Q : u ∈ Q_A.support := Q_A.fst_mem_support_of_mem_edges huQ
              have hv_Q : v ∈ Q_A.support := Q_A.snd_mem_support_of_mem_edges huQ
              rcases hu with hr | ⟨hxR, _⟩
              · have huR : u ∈ T_R.verts := by
                  rcases hr with ⟨w⟩
                  have hlast : ∀ {p q' : ℕ} (wk : TR'.Walk p q'), p ∈ T_R.verts → q' ∈ T_R.verts := by
                    intro p q' wk; induction wk with
                    | nil => exact id
                    | cons h1' _ ih => intro _; exact ih (T_R.adj_verts _ _ h1'.1).2
                  exact hlast w (T_R.adj_verts a b hR).1
                have huxR : u = x_R := hTR_QA u huR hu_Q
                exact Or.inr ⟨huxR ▸ hr, Or.inl hv_Q⟩
              · exact Or.inr ⟨hxR, Or.inl hv_Q⟩
            · have huv' : TR'.Adj u v := ⟨huR, hne'⟩
              rcases hu with hr | ⟨hxR, huQL⟩
              · exact Or.inl (hr.trans huv'.reachable)
              · rcases huQL with huQ' | huL'
                · have huxR : u = x_R := hTR_QA u (T_R.adj_verts u v huR).1 huQ'
                  exact Or.inl ((huxR ▸ hxR).trans huv'.reachable)
                · exact absurd (hTR_v ▸ (T_R.adj_verts u v huR).1)
                    (fun h => Set.disjoint_left.mp hdisj_LR (hTL_v ▸ huL') h)
          exact ⟨hstep x y hxy hne, hstep y x hxy.symm (by rwa [Sym2.eq_swap])⟩
    obtain ⟨S, haS, hbS, hpres⟩ := hside
    have hwalk : ∀ {x y : ℕ} (w : T.adj.Walk x y), s(a, b) ∉ w.edges → x ∈ S → y ∈ S := by
      intro x y w; induction w with
      | nil => intro _ hx; exact hx
      | @cons x₁ x₂ x₃ h12 rest ih =>
        intro hn hx
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hn
        push Not at hn
        exact ih hn.2 ((hpres x₁ x₂ h12 hn.1.symm).mp hx)
    exact hbS (hwalk p hnot haS)
  -- Acyclicity follows immediately from `hbridge`!
  have hT_acyc : ∀ u v, ∀ p q : T.adj.Walk u v, p.IsPath → q.IsPath → p = q := by
    intro u v p q hp hq
    by_contra hne
    -- Find a first differing edge along `p` vs `q`!
    have hdiff : ∀ {x y : ℕ} (p₁ q₁ : T.adj.Walk x y), p₁.IsPath → q₁.IsPath → p₁ ≠ q₁ → False := by
      intro x y p₁
      induction p₁ with
      | nil =>
        intro q₁ _ hq₁ hne'
        cases q₁ with
        | nil => exact hne' rfl
        | @cons _ d _ hxd rest =>
          have hnd := hq₁.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 rest.end_mem_support
      | @cons a c b hac p' ih =>
        intro q₁ hp₁ hq₁ hne'
        cases q₁ with
        | nil =>
          have hnd := hp₁.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 p'.end_mem_support
        | @cons _ d _ had q' =>
          have hndp := hp₁.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndp
          have hndq := hq₁.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
          by_cases hcd : c = d
          · subst hcd
            exact ih q' (SimpleGraph.Walk.IsPath.mk' hndp.2) (SimpleGraph.Walk.IsPath.mk' hndq.2)
              (fun h => hne' (by subst h; rfl))
          · -- `s(a, c) ∉ p'.edges` and `s(a, c) ∉ (cons had q').edges`!
            have hnot_p' : s(a, c) ∉ p'.edges := fun h => hndp.1 (p'.fst_mem_support_of_mem_edges h)
            have hnot_q₁ : s(a, c) ∉ (SimpleGraph.Walk.cons had q').edges := by
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
              rintro (h | h)
              · rcases Sym2.eq_iff.mp h with ⟨_, hcd'⟩ | ⟨hac', _⟩
                · exact hcd hcd'
                · exact had.ne hac'
              · exact hndq.1 (q'.fst_mem_support_of_mem_edges h)
            have hnot_comb : s(a, c) ∉ ((SimpleGraph.Walk.cons had q').append p'.reverse).edges := by
              rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
              rintro (h | h)
              · exact hnot_q₁ h
              · exact hnot_p' h
            exact hbridge a c hac ((SimpleGraph.Walk.cons had q').append p'.reverse) hnot_comb
    exact hdiff p q hp hq hne
  exact ⟨{
    hrA_lt := by omega,
    T := T, T_L := T_L, T_R := T_R, x_L := x_L, x_R := x_R, Q_A := Q_A,
    J_A_u := uJ, J_A_v := vJ, J_A := J_A, hJ_A := hJ_A,
    hQ_A_path := hQA_path, hQ_A_subJ := hQA_subJ, hQ_A_mono := hQA_mono,
    hxL_cell := hxL_cell, hxR_cell := hxR_cell, hQ_A_int := hQA_int, hQ_A_hits := hQA_hits,
    hTL_verts := hTL_v, hTR_verts := hTR_v, hTL_adj := hTL_a, hTR_adj := hTR_a,
    hTL_conn := hTL_v.symm ▸ hTL_c, hTR_conn := hTR_v.symm ▸ hTR_c, hTL_acyc := hTL_ac, hTR_acyc := hTR_ac,
    hT_verts := rfl, hT_adj := hT_adj, hT_adj_iff := fun _ _ => Iff.rfl, hT_acyc := hT_acyc
  }⟩

/-- Lift a walk in `Q_A` (in `Γ.adj`) into `U.T.adj`. -/
private theorem UArchData.lift_QA_to_T {Γ : PlaneGraph} {q : ℕ} {W : Workspace Γ q} {rev : Bool}
    {r_A r_B : ℕ} {c_L c_R : Fin q} (U : UArchData W rev r_A r_B c_L c_R) :
    ∃ qT : U.T.adj.Walk U.x_L U.x_R,
      qT.support = U.Q_A.support ∧ qT.edges = U.Q_A.edges ∧ qT.length = U.Q_A.length := by
  have hlift : ∀ {u v : ℕ} (w : Γ.adj.Walk u v), (∀ e ∈ w.edges, e ∈ U.Q_A.edges) →
      ∃ wT : U.T.adj.Walk u v, wT.support = w.support ∧ wT.edges = w.edges ∧ wT.length = w.length := by
    intro u v w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons a b c hab rest ih =>
      intro hw
      have h1 : U.T.adj.Adj a b := (U.hT_adj_iff a b).mpr (Or.inr (Or.inl (hw _ (by simp))))
      obtain ⟨wT, hs, he, hl⟩ := ih (fun e he => hw e (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
      exact ⟨.cons h1 wT, by simp [hs], by simp [he], by simp [hl]⟩
  exact hlift U.Q_A (fun _ h => h)

/-- For any `u ∈ T_L` and `v ∈ T_R`, construct the unique simple `T`-path `P_T : U.T.adj.Walk v u`
explicitly as `p_R ++ qT.reverse ++ p_L`, decomposing its vertices in order `T_R → Q_A → T_L`! -/
private theorem UArchData.exists_LR_path {Γ : PlaneGraph} {q : ℕ} {W : Workspace Γ q} {rev : Bool}
    {r_A r_B : ℕ} (hrA : r_A < r_B) {c_L c_R : Fin q} (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (hu : u ∈ U.T_L.verts) (hv : v ∈ U.T_R.verts) :
    ∃ (p_R : U.T_R.adj.Walk v U.x_R) (qT : U.T.adj.Walk U.x_L U.x_R) (p_L : U.T_L.adj.Walk U.x_L u)
      (P_T : U.T.adj.Walk v u),
      p_R.IsPath ∧ p_L.IsPath ∧ P_T.IsPath ∧
      qT.support = U.Q_A.support ∧ qT.edges = U.Q_A.edges ∧
      ∃ (pRT : U.T.adj.Walk v U.x_R) (pLT : U.T.adj.Walk U.x_L u),
        pRT.support = p_R.support ∧ pRT.edges = p_R.edges ∧
        pLT.support = p_L.support ∧ pLT.edges = p_L.edges ∧
        P_T = (pRT.append qT.reverse).append pLT := by
  have hxL_TL : U.x_L ∈ U.T_L.verts := U.hTL_verts ▸
    (mem_colSegVertsV_iff W rev r_A r_B c_L U.x_L).mpr ⟨⟨r_A, U.hrA_lt⟩, le_rfl, le_of_lt hrA, U.hxL_cell⟩
  have hxR_TR : U.x_R ∈ U.T_R.verts := U.hTR_verts ▸
    (mem_colSegVertsV_iff W rev r_A r_B c_R U.x_R).mpr ⟨⟨r_A, U.hrA_lt⟩, le_rfl, le_of_lt hrA, U.hxR_cell⟩
  obtain ⟨wR⟩ := U.hTR_conn v hv U.x_R hxR_TR
  obtain ⟨wL⟩ := U.hTL_conn U.x_L hxL_TL u hu
  let p_R := wR.toPath.1; have hp_R : p_R.IsPath := wR.toPath.2
  let p_L := wL.toPath.1; have hp_L : p_L.IsPath := wL.toPath.2
  obtain ⟨qT, hqTs, hqTe, _⟩ := U.lift_QA_to_T
  obtain ⟨pRT, hpRTs, hpRTe, _⟩ := lift_walk_le' (fun a b h => (U.hT_adj_iff a b).mpr (Or.inr (Or.inr h))) p_R
  obtain ⟨pLT, hpLTs, hpLTe, _⟩ := lift_walk_le' (fun a b h => (U.hT_adj_iff a b).mpr (Or.inl h)) p_L
  have hwalk_verts : ∀ {G : FinSimpleGraph} {a b : ℕ} (w : G.adj.Walk a b), a ∈ G.verts →
      ∀ z ∈ w.support, z ∈ G.verts := by
    intro G a b w; induction w with
    | nil => intro ha z hz; simp at hz; rwa [hz]
    | cons h1 _ ih =>
      intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih (G.adj_verts _ _ h1).2 z hz
  have hdisj_LR : ∀ z, z ∈ U.T_L.verts → z ∈ U.T_R.verts → False := by
    intro z h1 h2
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_L z).mp (U.hTL_verts ▸ h1) with ⟨r₁, _, _, hr1⟩
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_R z).mp (U.hTR_verts ▸ h2) with ⟨r₂, _, _, hr2⟩
    exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ c_L r₂ c_R
      (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hr1 hr2
  have hTR_QA : ∀ z, z ∈ U.T_R.verts → z ∈ U.Q_A.support → z = U.x_R := by
    intro z hzR hzQ
    by_contra hne
    have hneL : z ≠ U.x_L := fun h => hdisj_LR z (h ▸ hxL_TL) hzR
    obtain ⟨c, hc1, hc2, hzc⟩ := U.hQ_A_int z (mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) U.Q_A U.hQ_A_path hzQ hneL hne)
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_R z).mp (U.hTR_verts ▸ hzR) with ⟨r, _, _, hzr⟩
    exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, U.hrA_lt⟩ c r c_R
      (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hzc hzr
  have hTL_QA : ∀ z, z ∈ U.T_L.verts → z ∈ U.Q_A.support → z = U.x_L := by
    intro z hzL hzQ
    by_contra hne
    have hneR : z ≠ U.x_R := fun h => hdisj_LR z hzL (h ▸ hxR_TR)
    obtain ⟨c, hc1, hc2, hzc⟩ := U.hQ_A_int z (mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) U.Q_A U.hQ_A_path hzQ hne hneR)
    rcases (mem_colSegVertsV_iff W rev r_A r_B c_L z).mp (U.hTL_verts ▸ hzL) with ⟨r, _, _, hzr⟩
    exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, U.hrA_lt⟩ c r c_L
      (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hzc hzr
  have hpRT_p : pRT.IsPath := SimpleGraph.Walk.IsPath.mk' (hpRTs ▸ hp_R.support_nodup)
  have hqTr_p : qT.reverse.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    rw [SimpleGraph.Walk.support_reverse, hqTs]; exact List.nodup_reverse.mpr U.hQ_A_path.support_nodup)
  have hpLT_p : pLT.IsPath := SimpleGraph.Walk.IsPath.mk' (hpLTs ▸ hp_L.support_nodup)
  have h12_p : (pRT.append qT.reverse).IsPath :=
    isPath_append_of_inter_eq pRT qT.reverse hpRT_p hqTr_p fun z hz1 hz2 => by
      rw [hpRTs] at hz1; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hqTs] at hz2
      exact hTR_QA z (hwalk_verts p_R hv z hz1) hz2
  have hP_p : ((pRT.append qT.reverse).append pLT).IsPath :=
    isPath_append_of_inter_eq (pRT.append qT.reverse) pLT h12_p hpLT_p fun z hz1 hz2 => by
      rw [hpLTs] at hz2
      have hzL := hwalk_verts p_L hxL_TL z hz2
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz1 with hR | hQ
      · rw [hpRTs] at hR; exact absurd (hwalk_verts p_R hv z hR) (hdisj_LR z hzL)
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hqTs] at hQ
        exact hTL_QA z hzL hQ
  exact ⟨p_R, qT, p_L, (pRT.append qT.reverse).append pLT, hp_R, hp_L, hP_p, hqTs, hqTe,
    pRT, pLT, hpRTs, hpRTe, hpLTs, hpLTe, rfl⟩

/-- Data for a U-arch cycle `C` formed by a crossing path `Q : u ↝ v` (`u ∈ T_L`, `v ∈ T_R`,
internal vertices in rows `[r_lo, r_B]` and cols `(c_L, c_R)`) together with `P_T : v ↝ u`. -/
public structure UArchCycle {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) where
  P_T : U.T.adj.Walk v u
  P_T_plane : Γ.adj.Walk v u
  p_R : U.T_R.adj.Walk v U.x_R
  qT : U.T.adj.Walk U.x_L U.x_R
  p_L : U.T_L.adj.Walk U.x_L u
  pRT : U.T.adj.Walk v U.x_R
  pLT : U.T.adj.Walk U.x_L u
  L : List ℕ
  C : List (Fin Γ.map.F)
  hPT_path : P_T.IsPath
  hPT_eq : P_T = (pRT.append qT.reverse).append pLT
  hpRT_supp : pRT.support = p_R.support
  hpLT_supp : pLT.support = p_L.support
  hqT_supp : qT.support = U.Q_A.support
  hqT_edges : qT.edges = U.Q_A.edges
  hPTp_supp : P_T_plane.support = P_T.support
  hPTp_edges : P_T_plane.edges = P_T.edges
  hL_eq : L = Q.support.dropLast ++ P_T_plane.support.dropLast
  hL_cyc : Γ.IsVertexCycle L
  hC_real : Γ.IsRealCycle C
  hC_len : C.length = L.length
  hC_lab : ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (C[i]'(hC_len.symm ▸ hi)) = some (L[i]'hi)
  hC_on : ∀ w, Γ.OnCycleVert C w ↔ w ∈ L
  hL_verts : ∀ w, w ∈ L ↔ w ∈ Q.support ∨ w ∈ P_T.support
  hL_edges : ∀ e, PlaneGraph.vCycleHasEdge L e ↔ e ∈ Q.edges ∨ e ∈ P_T.edges

public theorem build_uArchCycle {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrB : r_B < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_path : Q.IsPath) (hQ_len : 2 ≤ Q.length)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c) :
    Nonempty (UArchCycle W rev r_A r_lo r_B c_L c_R U Q) := by
  have hrloB : r_lo ≤ r_B := by
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨_, h1, h2, _⟩; omega
  have hu_TL : u ∈ U.T_L.verts := by
    rw [U.hTL_verts]; rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨r, h1, h2, h3⟩
    exact (mem_colSegVertsV_iff W rev r_A r_B c_L u).mpr ⟨r, by omega, h2, h3⟩
  have hv_TR : v ∈ U.T_R.verts := by
    rw [U.hTR_verts]; rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, h1, h2, h3⟩
    exact (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨r, by omega, h2, h3⟩
  obtain ⟨p_R, qT, p_L, P_T, _, _, hPT_p, hqTs, hqTe, pRT, pLT, hpRTs, _, hpLTs, _, hPT_eq⟩ :=
    U.exists_LR_path (by omega) hcLR hu_TL hv_TR
  obtain ⟨P_T_plane, hPTps, hPTpe, hPTpl⟩ := lift_walk_le' U.hT_adj P_T
  have hPTp_path : P_T_plane.IsPath := SimpleGraph.Walk.IsPath.mk' (hPTps ▸ hPT_p.support_nodup)
  have hne : u ≠ v := by
    intro h; subst h
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨r₁, _, _, h1⟩
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R u).mp hv with ⟨r₂, _, _, h2⟩
    exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ c_L r₂ c_R
      (fun h' => by have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega)) h1 h2
  have hPT_pos : 1 ≤ P_T_plane.length := by
    cases P_T_plane with | nil => exact absurd rfl hne.symm | cons _ _ => simp
  have hwalk_T_sub : ∀ x ∈ P_T.support, x ∈ U.T.verts := by
    have h1 : ∀ {a b : ℕ} (w : U.T.adj.Walk a b), a ∈ U.T.verts → ∀ z ∈ w.support, z ∈ U.T.verts := by
      intro a b w; induction w with
      | nil => intro ha z hz; simp at hz; rwa [hz]
      | cons h _ ih =>
        intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact ih (U.T.adj_verts _ _ h).2 z hz
    exact h1 P_T (U.hT_verts ▸ Finset.mem_union_right _ hv_TR)
  have hQ_int_notT : ∀ x ∈ Q.support.tail.dropLast, x ∉ U.T.verts := by
    intro x hx hxT
    have hx_sup := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_sup
    have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    have hne_e := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) Q hQ_path hx
    have hk0 : 0 < k := by
      by_contra h; have hk0' : k = 0 := by omega
      exact hne_e.1 (by simpa only [hk0'] using walk_support_zero Q)
    have hkL : k < Q.length := by
      by_contra h; have hkL' : k = Q.length := by omega
      exact hne_e.2 (by simpa only [hkL'] using walk_support_last Q)
    obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hQ_int k hk_le hk0 hkL
    rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hxT
    rcases hxT with (hxL | hxQ) | hxR
    · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hxL) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc h'
    · obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ (List.mem_toFinset.mp hxQ))
      exact Finset.disjoint_left.mp (W.cellV_disj rev r c ⟨r_A, by omega⟩ c' (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hrc h'
    · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hxR) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc h'
  have hdisj_QP : ∀ x ∈ Q.support.tail.dropLast, x ∉ P_T_plane.support := fun x hx hmem =>
    hQ_int_notT x hx (hwalk_T_sub x (hPTps ▸ hmem))
  obtain ⟨hL_cyc, hL_v, hL_e⟩ :=
    PlaneGraph.isVertexCycle_of_two_paths Q P_T_plane hQ_path hPTp_path hne hdisj_QP (by omega)
  obtain ⟨C, hC_real, hC_len, hC_lab, hC_on⟩ :=
    Γ.realCycle_of_cycleVerts (Q.support.dropLast ++ P_T_plane.support.dropLast) hL_cyc.1 hL_cyc.2.1
      (fun i => hL_cyc.2.2 i.1 i.2)
  exact ⟨{
    P_T := P_T, P_T_plane := P_T_plane, p_R := p_R, qT := qT, p_L := p_L,
    pRT := pRT, pLT := pLT, L := Q.support.dropLast ++ P_T_plane.support.dropLast, C := C,
    hPT_path := hPT_p, hPT_eq := hPT_eq, hpRT_supp := hpRTs, hpLT_supp := hpLTs,
    hqT_supp := hqTs, hqT_edges := hqTe, hPTp_supp := hPTps, hPTp_edges := hPTpe,
    hL_eq := rfl, hL_cyc := hL_cyc, hC_real := hC_real, hC_len := hC_len, hC_lab := hC_lab,
    hC_on := hC_on,
    hL_verts := fun w => by rw [hL_v, hPTps],
    hL_edges := fun e => by rw [hL_e, hPTpe]
  }⟩

/-- Every vertex of a `UArchCycle` lies in the ambient box `[r_A + 2, r_B + 2] × [c_L + 2, c_R + 2]`
(in `ambCellV rev` coordinates), hence every cell strictly outside lies outside `InClosedInner C`. -/
public theorem uArchCycle_box_out {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrB : r_B < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} {Q : Γ.adj.Walk u v}
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q) :
    (∀ w, Γ.OnCycleVert Cy.C w →
      ∃ p : Fin (q + 4) × Fin (q + 4),
        r_A + 2 ≤ p.1.1 ∧ p.1.1 ≤ r_B + 2 ∧ c_L.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ c_R.1 + 2 ∧
        w ∈ W.ambCellV rev p.1 p.2) ∧
    (∀ p : Fin (q + 4) × Fin (q + 4),
      (p.1.1 < r_A + 2 ∨ r_B + 2 < p.1.1 ∨ p.2.1 < c_L.1 + 2 ∨ c_R.1 + 2 < p.2.1) →
      ∀ w ∈ W.ambCellV rev p.1 p.2, ¬ Γ.InClosedInner Cy.C w) := by
  have hrloB : r_lo ≤ r_B := by
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨_, h1, h2, _⟩; omega
  have hbox : ∀ w, Γ.OnCycleVert Cy.C w →
      ∃ p : Fin (q + 4) × Fin (q + 4),
        r_A + 2 ≤ p.1.1 ∧ p.1.1 ≤ r_B + 2 ∧ c_L.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ c_R.1 + 2 ∧
        w ∈ W.ambCellV rev p.1 p.2 := by
    intro w hw
    rcases (Cy.hL_verts w).mp ((Cy.hC_on w).mp hw) with hwQ | hwP
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwQ
      have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0
        rw [walk_support_zero Q]
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨r, hr1, hr2, hrc⟩
        exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
          le_rfl, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
      · by_cases hkL : k = Q.length
        · subst hkL
          rw [walk_support_last Q]
          rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, hr1, hr2, hrc⟩
          exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c_R.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, le_rfl, by rwa [← cellV_eq_ambCellV]⟩
        · obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hQ_int k hk_le (by omega) (by omega)
          exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
    · have hwT : w ∈ U.T.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T.adj.Walk a b), a ∈ U.T.verts → ∀ z ∈ wk.support, z ∈ U.T.verts := by
          intro a b wk; induction wk with
          | nil => intro ha z hz; simp at hz; rwa [hz]
          | cons h _ ih =>
            intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (U.T.adj_verts _ _ h).2 z hz
        have hvT : v ∈ U.T.verts := by
          rw [U.hT_verts]; refine Finset.mem_union_right _ ?_
          rw [U.hTR_verts]; rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, h1', h2', h3'⟩
          exact (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨r, by omega, h2', h3'⟩
        exact h1 Cy.P_T hvT w hwP
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hwT
      rcases hwT with (hL | hQ) | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L w).mp (U.hTL_verts ▸ hL) with ⟨r, hr1, hr2, hrc⟩
        exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
          le_rfl, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
      · have hw_QA := List.mem_toFinset.mp hQ
        by_cases h1 : w = U.x_L
        · subst h1
          exact ⟨(⟨r_A + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩), le_rfl, by dsimp only; omega,
            le_rfl, by dsimp only; omega, by dsimp only; rw [← W.cellV_eq_ambCellV rev ⟨r_A, U.hrA_lt⟩ c_L]; exact U.hxL_cell⟩
        · by_cases h2 : w = U.x_R
          · subst h2
            exact ⟨(⟨r_A + 2, by omega⟩, ⟨c_R.1 + 2, by omega⟩), le_rfl, by dsimp only; omega,
              by dsimp only; omega, le_rfl, by dsimp only; rw [← W.cellV_eq_ambCellV rev ⟨r_A, U.hrA_lt⟩ c_R]; exact U.hxR_cell⟩
          · obtain ⟨c, hc1, hc2, hwc⟩ :=
              U.hQ_A_int w (mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) U.Q_A U.hQ_A_path hw_QA h1 h2)
            exact ⟨(⟨r_A + 2, by omega⟩, ⟨c.1 + 2, by omega⟩), le_rfl, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [← W.cellV_eq_ambCellV rev ⟨r_A, U.hrA_lt⟩ c]; exact hwc⟩
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R w).mp (U.hTR_verts ▸ hR) with ⟨r, hr1, hr2, hrc⟩
        exact ⟨(⟨r.1 + 2, by omega⟩, ⟨c_R.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, le_rfl, by rwa [← cellV_eq_ambCellV]⟩
  exact ⟨hbox, W.not_inClosedInner_outside_ambBoxV rev Cy.hC_real
    (by omega) (by omega) (by omega) (by omega) hbox⟩

/-- Helper: every vertex of a connected walk from row `a` to row `b` (`a < m < b`) in `colSegVertsV`
hits row `m` (by `observation_10_1` step continuity). -/
private theorem col_walk_hits_mid_row {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (c : Fin q) {u v : ℕ} (w : Γ.adj.Walk u v)
    (hw_col : ∀ x ∈ w.support, ∃ r : Fin q, x ∈ W.cellV rev r c)
    {r₁ r₂ : Fin q} (hu : u ∈ W.cellV rev r₁ c) (hv : v ∈ W.cellV rev r₂ c)
    (rm : Fin q) (h1 : r₁.1 < rm.1) (h2 : rm.1 < r₂.1) :
    ∃ x ∈ w.support, x ∈ W.cellV rev rm c := by
  classical
  let rOf : ℕ → ℕ := fun k =>
    if hk : k ≤ w.length then (hw_col _ (List.getElem_mem (l := w.support) (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))).choose.1 else 0
  have hrOf_mem : ∀ k (hk : k ≤ w.length),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        W.cellV rev ⟨rOf k, by
          simp only [rOf, hk, ↓reduceDIte]
          exact (hw_col _ (List.getElem_mem (l := w.support) (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))).choose.2⟩ c := fun k hk => by
    simp only [rOf, hk, ↓reduceDIte]
    exact (hw_col _ (List.getElem_mem (l := w.support) (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))).choose_spec
  have hr_eq : ∀ k (hk : k ≤ w.length) (r : Fin q),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c → rOf k = r.1 := by
    intro k hk r hr
    by_contra hne
    exact Finset.disjoint_left.mp (W.cellV_disj rev _ c r c
      (fun h => hne (congrArg (fun p => p.1.1) h))) (hrOf_mem k hk) hr
  have hr0 : rOf 0 = r₁.1 := hr_eq 0 (Nat.zero_le _) r₁ (by rw [walk_support_zero]; exact hu)
  have hrL : rOf w.length = r₂.1 := hr_eq w.length le_rfl r₂ (by rw [walk_support_last]; exact hv)
  have hex : ∃ k, k ≤ w.length ∧ rm.1 ≤ rOf k := ⟨w.length, le_rfl, by rw [hrL]; omega⟩
  set k₁ := Nat.find hex
  have hk₁ : k₁ ≤ w.length ∧ rm.1 ≤ rOf k₁ := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    have h2' : rm.1 ≤ rOf 0 := hk0 ▸ hk₁.2
    omega
  have hk₀_lt : rOf (k₁ - 1) < rm.1 := by
    by_contra hge; exact Nat.find_min hex (m := k₁ - 1) (by omega) ⟨by omega, by omega⟩
  have hadj := walk_step_adj w (k₁ - 1) (by omega)
  have hget1 : w.support[k₁ - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      w.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
  rw [hget1] at hadj
  have hobs := W.observation_10_1 (flipRow q rev ⟨rOf (k₁ - 1), by
    simp only [rOf, show k₁ - 1 ≤ w.length by omega, ↓reduceDIte]
    exact (hw_col _ (List.getElem_mem _)).choose.2⟩) c (hrOf_mem (k₁ - 1) (by omega)) hadj
  have hk₁_in : w.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.verts :=
    W.cell_sub_verts _ _ (hrOf_mem k₁ hk₁.1)
  rcases hobs with ⟨i', j', hv', hdi, _⟩ | ⟨_, hnotW⟩
  · have heq : (i', j') = (flipRow q rev ⟨rOf k₁, by
        simp only [rOf, hk₁.1, ↓reduceDIte]; exact (hw_col _ (List.getElem_mem _)).choose.2⟩, c) := by
      by_contra hne
      exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' (hrOf_mem k₁ hk₁.1)
    have hi' : i' = flipRow q rev ⟨rOf k₁, by
        simp only [rOf, hk₁.1, ↓reduceDIte]; exact (hw_col _ (List.getElem_mem _)).choose.2⟩ := (Prod.mk.inj heq).1
    rw [hi'] at hdi
    have hstep1 : rOf k₁ ≤ rOf (k₁ - 1) + 1 := by
      cases rev
      · simp only [flipRow, Bool.false_eq_true, ↓reduceIte] at hdi; omega
      · simp only [flipRow, ↓reduceIte] at hdi; omega
    have hrm_eq : rOf k₁ = rm.1 := by omega
    refine ⟨w.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega), List.getElem_mem _, ?_⟩
    have hm := hrOf_mem k₁ hk₁.1
    convert hm using 2; exact Fin.ext hrm_eq.symm
  · exact absurd hk₁_in hnotW

/-- **Top-strip interior theorem**: for any U-arch cycle `Cy` (with `r_A + 1 < r_lo ≤ r_B < q` and
`c_L + 1 < c_R`), EVERY vertex in row `r_A + 1` and columns `(c_L, c_R)` lies in
`Γ.InStrictInner Cy.C`! Proved in one shot via `not_both_inStrictOuter_of_alternating`. -/
public theorem uArchCycle_topStrip_inStrictInner {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (rev : Bool) (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} {Q : Γ.adj.Walk u v} (hQ_path : Q.IsPath)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q) :
    ∀ c : Fin q, c_L.1 < c.1 → c.1 < c_R.1 →
      ∀ x ∈ W.cellV rev ⟨r_A + 1, by
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨_, h1, _, _⟩; omega⟩ c,
        Γ.InStrictInner Cy.C x := by
  classical
  have hrloB : r_lo ≤ r_B := by
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨_, h1, h2, _⟩; omega
  have hq : 0 < q := by omega
  let c_m : Fin q := ⟨c_L.1 + 1, by omega⟩
  -- Step 1: Every vertex of `K1_core = ⋃_{c_L < c < c_R} cellV (r_A + 1) c` avoids `Cy.C` and is connected!
  let K1_pred : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => (flipAmb q rev p.1).1 = r_A + 3 ∧ c_L.1 + 3 ≤ p.2.1 ∧ p.2.1 ≤ c_R.1 + 1
  have hK1_rect : ∀ p : Fin (q + 4) × Fin (q + 4),
      K1_pred p ↔ (if rev then q + 3 - (r_A + 3) else r_A + 3) ≤ p.1.1 ∧
                  p.1.1 ≤ (if rev then q + 3 - (r_A + 3) else r_A + 3) ∧
                  c_L.1 + 3 ≤ p.2.1 ∧ p.2.1 ≤ c_R.1 + 1 := by
    intro p; have := p.1.2
    cases rev
    · simp only [K1_pred, flipAmb, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [K1_pred, flipAmb, ↓reduceIte]; omega
  let K1_core : Set ℕ := {x | ∃ p, K1_pred p ∧ x ∈ W.ambient.cell p.1 p.2}
  have hK1_core_conn : ∀ a ∈ K1_core, ∀ b ∈ K1_core,
      ∃ w : Γ.adj.Walk a b, ∀ z ∈ w.support, z ∈ K1_core :=
    W.ambient.cellUnion_connected K1_pred (gridRect_connected _ _ _ _ K1_pred hK1_rect)
  have hK1_core_av : ∀ x ∈ K1_core, ¬ Γ.OnCycleVert Cy.C x := by
    rintro x ⟨p, hp, hxp⟩ hon
    have hcell : x ∈ W.cellV rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ := by
      rw [cellV_eq_ambCellV]; dsimp only [ambCellV]
      have h1 : flipAmb q rev ⟨r_A + 1 + 2, by omega⟩ = p.1 := by
        have : (⟨r_A + 1 + 2, by omega⟩ : Fin (q + 4)) = flipAmb q rev p.1 :=
          Fin.ext (by dsimp only [K1_pred] at hp ⊢; omega)
        rw [this, flipAmb_invol]
      have h2 : (⟨p.2.1 - 2 + 2, by omega⟩ : Fin (q + 4)) = p.2 := Fin.ext (by dsimp only [K1_pred] at hp ⊢; omega)
      rwa [h1, h2]
    rcases (Cy.hL_verts x).mp ((Cy.hC_on x).mp hon) with hxQ | hxP
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxQ
      have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [walk_support_zero Q] at hcell
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨r, hr1, _, hru⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ r c_L
          (fun h => by have := congrArg (fun p' => p'.1.1) h; dsimp only at this; omega)) hcell hru
      · by_cases hkL : k = Q.length
        · subst hkL; rw [walk_support_last Q] at hcell
          rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, hr1, _, hrv⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ r c_R
            (fun h => by have := congrArg (fun p' => p'.1.1) h; dsimp only at this; omega)) hcell hrv
        · obtain ⟨r, c, hr1, _, _, _, hrc⟩ := hQ_int k hk_le (by omega) (by omega)
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ r c
            (fun h => by have := congrArg (fun p' => p'.1.1) h; dsimp only at this; omega)) hcell hrc
    · have hxT : x ∈ U.T.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T.adj.Walk a b), a ∈ U.T.verts → ∀ z ∈ wk.support, z ∈ U.T.verts := by
          intro a b wk; induction wk with
          | nil => intro ha z hz; simp at hz; rwa [hz]
          | cons h _ ih =>
            intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (U.T.adj_verts _ _ h).2 z hz
        have hvT : v ∈ U.T.verts := by
          rw [U.hT_verts]; refine Finset.mem_union_right _ ?_
          rw [U.hTR_verts]; rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, h1', h2', h3'⟩
          exact (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨r, by omega, h2', h3'⟩
        exact h1 Cy.P_T hvT x hxP
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hxT
      rcases hxT with (hL | hQ) | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L x).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ r' c_L
          (fun h => by have := congrArg (fun p' => p'.2.1) h; dsimp only [K1_pred] at hp; dsimp only at this; omega)) hcell h'
      · obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 x (U.hQ_A_subJ x (List.mem_toFinset.mp hQ))
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ ⟨r_A, by omega⟩ c'
          (fun h => by have := congrArg (fun p' => p'.1.1) h; dsimp only at this; omega)) hcell h'
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R x).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ ⟨p.2.1 - 2, by omega⟩ r' c_R
          (fun h => by have := congrArg (fun p' => p'.2.1) h; dsimp only [K1_pred] at hp; dsimp only at this; omega)) hcell h'
  -- Because `K1_core` is connected and avoids `Cy.C`, it suffices to prove ONE vertex `v₀ ∈ cellV (r_A + 1) c_m`
  -- lies in `InStrictInner Cy.C`!
  obtain ⟨v₀, hv₀_cell⟩ := W.cell_nonempty (flipRow q rev ⟨r_A + 1, by omega⟩) c_m
  have hv₀_K1 : v₀ ∈ K1_core :=
    ⟨(flipAmb q rev ⟨r_A + 3, by omega⟩, ⟨c_m.1 + 2, by omega⟩),
      ⟨by rw [flipAmb_invol], by dsimp only [c_m]; omega, by dsimp only [c_m]; omega⟩,
      by have h := hv₀_cell; change v₀ ∈ W.cellV rev ⟨r_A + 1, by omega⟩ c_m at h; rwa [W.cellV_eq_ambCellV] at h⟩
  suffices hv₀_in : Γ.InStrictInner Cy.C v₀ by
    intro c hc1 hc2 x hx
    have hx_K1 : x ∈ K1_core :=
      ⟨(flipAmb q rev ⟨r_A + 3, by omega⟩, ⟨c.1 + 2, by omega⟩),
        ⟨by rw [flipAmb_invol], by dsimp only; omega, by dsimp only; omega⟩,
        by have h := hx; rwa [W.cellV_eq_ambCellV] at h⟩
    obtain ⟨w, hw⟩ := hK1_core_conn v₀ hv₀_K1 x hx_K1
    exact (Γ.inStrictInner_iff_of_walk_avoiding Cy.hC_real.1 w (fun z hz => hK1_core_av z (hw z hz))).mp hv₀_in
  -- Suppose for contradiction `¬ Γ.InStrictInner Cy.C v₀` (so `¬ Γ.InClosedInner Cy.C v₀`).
  by_contra hv₀_not
  have hv₀_out : ¬ Γ.InClosedInner Cy.C v₀ := fun hcl =>
    hv₀_not (hcl.resolve_left (hK1_core_av v₀ hv₀_K1))
  -- Build bridges from `K1_core` to `Cy.C` on `col c_L` (row `r_A + 1`) and `col c_R` (row `r_A + 1`)!
  have hpL_hits : ∃ x ∈ Cy.p_L.support, x ∈ W.cellV rev ⟨r_A + 1, by omega⟩ c_L := by
    obtain ⟨pL_g, hpL_gs, _, _⟩ := lift_walk_le' U.hTL_adj Cy.p_L
    have hpL_col : ∀ x ∈ pL_g.support, ∃ r : Fin q, x ∈ W.cellV rev r c_L := by
      intro x hx
      have h1 : ∀ {a b : ℕ} (wk : U.T_L.adj.Walk a b), a ∈ U.T_L.verts → ∀ z ∈ wk.support, z ∈ U.T_L.verts := by
        intro a b wk; induction wk with
        | nil => intro ha z hz; simp at hz; rwa [hz]
        | cons h _ ih =>
          intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha
          · exact ih (U.T_L.adj_verts _ _ h).2 z hz
      have hxL_TL : U.x_L ∈ U.T_L.verts := U.hTL_verts ▸
        (mem_colSegVertsV_iff W rev r_A r_B c_L U.x_L).mpr ⟨⟨r_A, by omega⟩, le_rfl, by dsimp only; omega, U.hxL_cell⟩
      rcases (mem_colSegVertsV_iff W rev r_A r_B c_L x).mp (U.hTL_verts ▸ h1 Cy.p_L hxL_TL x (hpL_gs ▸ hx)) with ⟨r, _, _, hrc⟩
      exact ⟨r, hrc⟩
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨ru, hru1, _, hru⟩
    obtain ⟨x, hx1, hx2⟩ := col_walk_hits_mid_row W rev c_L pL_g hpL_col U.hxL_cell hru ⟨r_A + 1, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega)
    exact ⟨x, hpL_gs ▸ hx1, hx2⟩
  have hpR_hits : ∃ x ∈ Cy.p_R.support, x ∈ W.cellV rev ⟨r_A + 1, by omega⟩ c_R := by
    obtain ⟨pR_g, hpR_gs, _, _⟩ := lift_walk_le' U.hTR_adj Cy.p_R
    have hpR_col : ∀ x ∈ pR_g.reverse.support, ∃ r : Fin q, x ∈ W.cellV rev r c_R := by
      intro x hx
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hpR_gs] at hx
      have h1 : ∀ {a b : ℕ} (wk : U.T_R.adj.Walk a b), a ∈ U.T_R.verts → ∀ z ∈ wk.support, z ∈ U.T_R.verts := by
        intro a b wk; induction wk with
        | nil => intro ha z hz; simp at hz; rwa [hz]
        | cons h _ ih =>
          intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha
          · exact ih (U.T_R.adj_verts _ _ h).2 z hz
      have hv_TR : v ∈ U.T_R.verts := U.hTR_verts ▸ by
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, h1', h2', h3'⟩
        exact (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨r, by omega, h2', h3'⟩
      rcases (mem_colSegVertsV_iff W rev r_A r_B c_R x).mp (U.hTR_verts ▸ h1 Cy.p_R hv_TR x hx) with ⟨r, _, _, hrc⟩
      exact ⟨r, hrc⟩
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, hrv1, _, hrv⟩
    obtain ⟨x, hx1, hx2⟩ := col_walk_hits_mid_row W rev c_R pR_g.reverse hpR_col U.hxR_cell hrv ⟨r_A + 1, by omega⟩
      (by dsimp only; omega) (by dsimp only; omega)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hpR_gs] at hx1
    exact ⟨x, hx1, hx2⟩
  -- Left and right bridges for `K1`:
  let p_L1 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨r_A + 3, by omega⟩, ⟨c_L.1 + 2, by omega⟩)
  let p_L2 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨r_A + 3, by omega⟩, ⟨c_L.1 + 3, by omega⟩)
  let p_R1 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨r_A + 3, by omega⟩, ⟨c_R.1 + 2, by omega⟩)
  let p_R2 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨r_A + 3, by omega⟩, ⟨c_R.1 + 1, by omega⟩)
  have hC_pL1 : ∃ x ∈ W.ambient.cell p_L1.1 p_L1.2, Γ.OnCycleVert Cy.C x := by
    obtain ⟨x, hx_pL, hxc⟩ := hpL_hits
    refine ⟨x, by simpa only [cellV_eq_ambCellV, ambCellV, p_L1] using hxc, (Cy.hC_on x).mpr ((Cy.hL_verts x).mpr (Or.inr ?_))⟩
    rw [Cy.hPT_eq]; exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr (Cy.hpLT_supp.symm ▸ hx_pL))
  have hC_pR1 : ∃ x ∈ W.ambient.cell p_R1.1 p_R1.2, Γ.OnCycleVert Cy.C x := by
    obtain ⟨x, hx_pR, hxc⟩ := hpR_hits
    refine ⟨x, by simpa only [cellV_eq_ambCellV, ambCellV, p_R1] using hxc, (Cy.hC_on x).mpr ((Cy.hL_verts x).mpr (Or.inr ?_))⟩
    rw [Cy.hPT_eq]; exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (Cy.hpRT_supp.symm ▸ hx_pR))))
  obtain ⟨uR2, huR2⟩ := W.ambient.cell_nonempty p_R2.1 p_R2.2
  obtain ⟨B_L, v_L, hv0_BL, hBL_sub, hBL_av, hBL_conn, hvL_cell, hvL_C, hBL_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_L1) (p₁ := p_L2)
      (by dsimp only [CellGridAdj, p_L1, p_L2]; omega) hC_pL1
      (fun z hz => hK1_core_av z ⟨p_L2, ⟨by dsimp only [p_L2]; rw [flipAmb_invol], by dsimp only [p_L2]; omega, by dsimp only [p_L2]; omega⟩, hz⟩)
      (by have h : v₀ ∈ W.cellV rev ⟨r_A + 1, by omega⟩ c_m := hv₀_cell; rwa [W.cellV_eq_ambCellV] at h)
  obtain ⟨B_R, v_R, huR2_BR, hBR_sub, hBR_av, hBR_conn, hvR_cell, hvR_C, hBR_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_R1) (p₁ := p_R2)
      (by dsimp only [CellGridAdj, p_R1, p_R2]; omega) hC_pR1
      (fun z hz => hK1_core_av z ⟨p_R2, ⟨by dsimp only [p_R2]; rw [flipAmb_invol], by dsimp only [p_R2]; omega, by dsimp only [p_R2]; omega⟩, hz⟩)
      huR2
  let K₁ : Set ℕ := K1_core ∪ B_L ∪ B_R
  have hK1_conn : ∀ a ∈ K₁, ∀ b ∈ K₁, ∃ w : Γ.adj.Walk a b, ∀ z ∈ w.support, z ∈ K₁ :=
    set_union_connected (K1_core ∪ B_L) B_R uR2
      (Or.inl ⟨p_R2, ⟨by dsimp only [p_R2]; rw [flipAmb_invol], by dsimp only [p_R2]; omega, by dsimp only [p_R2]; omega⟩, huR2⟩)
      huR2_BR
      (set_union_connected K1_core B_L v₀ hv₀_K1 hv0_BL hK1_core_conn hBL_conn)
      hBR_conn
  have hK1_av : ∀ x ∈ K₁, ¬ Γ.OnCycleVert Cy.C x := by
    rintro x ((h | h) | h)
    · exact hK1_core_av x h
    · exact hBL_av x h
    · exact hBR_av x h
  -- Step 2: Build `K₂` in ambient exterior + top bridge to `Q_A ∩ cellV r_A c_m` + bottom bridge to `Q ∩ col c_m`!
  -- Outer frame cells (in `ambCellV rev` coordinates):
  -- Top leg: `(ar, c_m + 2)` for `0 ≤ ar ≤ r_A + 1`
  -- Border: `ar = 0` (all cols), `ac = 0` (all rows), `ar = q + 3` (all cols)
  -- Bottom stem: `(ar, c_m + 2)` for `r_B + 3 ≤ ar ≤ q + 3`!
  let K2_outPred : Fin (q + 4) × Fin (q + 4) → Prop := fun p =>
    let r' := (flipAmb q rev p.1).1
    r' = 0 ∨ p.2.1 = 0 ∨ r' = q + 3 ∨
    (p.2.1 = c_m.1 + 2 ∧ (r' ≤ r_A + 1 ∨ r_B + 3 ≤ r'))
  let K2_out : Set ℕ := {x | ∃ p, K2_outPred p ∧ x ∈ W.ambient.cell p.1 p.2}
  have hK2_out_conn : ∀ a ∈ K2_out, ∀ b ∈ K2_out, ∃ w : Γ.adj.Walk a b, ∀ z ∈ w.support, z ∈ K2_out := by
    refine W.ambient.cellUnion_connected K2_outPred ?_
    -- Connect any cell `p` in `K2_outPred` to `p0 := (flipAmb q rev 0, 0)`!
    let p0 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨0, by omega⟩, ⟨0, by omega⟩)
    have hto0 : ∀ p, K2_outPred p →
        Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y) p p0 := by
      have hwalk_r : ∀ (k : ℕ) (r_s : Fin (q + 4)) (ac : Fin (q + 4)) (h0 : k ≤ r_s.1),
          (∀ t ≤ k, K2_outPred (flipAmb q rev ⟨r_s.1 - t, by omega⟩, ac)) →
          Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev r_s, ac) (flipAmb q rev ⟨r_s.1 - k, by omega⟩, ac) := by
        intro k; induction k with
        | zero => intro r_s ac _ _; exact .refl
        | succ k ih =>
          intro r_s ac h0 hall
          have h1 := ih r_s ac (by omega) (fun t ht => hall t (by omega))
          have ha : CellGridAdj (flipAmb q rev ⟨r_s.1 - k, by omega⟩, ac)
              (flipAmb q rev ⟨r_s.1 - (k + 1), by omega⟩, ac) :=
            (ambCellV_adj_iff q rev (⟨r_s.1 - k, by omega⟩, ac) (⟨r_s.1 - (k + 1), by omega⟩, ac)).mpr
              (by dsimp only [CellGridAdj]; omega)
          exact h1.tail ⟨hall k (by omega), hall (k + 1) le_rfl, ha⟩
      have hwalk_ru : ∀ (k : ℕ) (r_s : Fin (q + 4)) (ac : Fin (q + 4)) (h0 : r_s.1 + k < q + 4),
          (∀ t (ht : t ≤ k), K2_outPred (flipAmb q rev ⟨r_s.1 + t, by omega⟩, ac)) →
          Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev r_s, ac) (flipAmb q rev ⟨r_s.1 + k, by omega⟩, ac) := by
        intro k; induction k with
        | zero => intro r_s ac _ _; exact .refl
        | succ k ih =>
          intro r_s ac h0 hall
          have h1 := ih r_s ac (by omega) (fun t ht => hall t (by omega))
          have ha : CellGridAdj (flipAmb q rev ⟨r_s.1 + k, by omega⟩, ac)
              (flipAmb q rev ⟨r_s.1 + (k + 1), by omega⟩, ac) :=
            (ambCellV_adj_iff q rev (⟨r_s.1 + k, by omega⟩, ac) (⟨r_s.1 + (k + 1), by omega⟩, ac)).mpr
              (by dsimp only [CellGridAdj]; omega)
          exact h1.tail ⟨hall k (by omega), hall (k + 1) le_rfl, ha⟩
      have hwalk_c : ∀ (k : ℕ) (ar : Fin (q + 4)) (c_s : Fin (q + 4)) (h0 : k ≤ c_s.1),
          (∀ t ≤ k, K2_outPred (ar, ⟨c_s.1 - t, by omega⟩)) →
          Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (ar, c_s) (ar, ⟨c_s.1 - k, by omega⟩) := by
        intro k; induction k with
        | zero => intro ar c_s _ _; exact .refl
        | succ k ih =>
          intro ar c_s h0 hall
          have h1 := ih ar c_s (by omega) (fun t ht => hall t (by omega))
          exact h1.tail ⟨hall k (by omega), hall (k + 1) le_rfl, by dsimp only [CellGridAdj]; omega⟩
      have hrow0 : ∀ ac : Fin (q + 4),
          Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev ⟨0, by omega⟩, ac) p0 := fun ac => by
        have h := hwalk_c ac.1 (flipAmb q rev ⟨0, by omega⟩) ac le_rfl
          (fun t _ => Or.inl (by rw [flipAmb_invol]))
        simpa only [Nat.sub_self] using h
      have hcol0 : ∀ r : Fin (q + 4),
          Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev r, ⟨0, by omega⟩) p0 := fun r => by
        have h := hwalk_r r.1 r ⟨0, by omega⟩ le_rfl (fun _ _ => Or.inr (Or.inl rfl))
        simpa only [Nat.sub_self] using h
      have hrowMax : ∀ ac : Fin (q + 4),
          Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev ⟨q + 3, by omega⟩, ac) p0 := fun ac => by
        have h1 := hwalk_c ac.1 (flipAmb q rev ⟨q + 3, by omega⟩) ac le_rfl
          (fun _ _ => Or.inr (Or.inr (Or.inl (by rw [flipAmb_invol]))))
        have h1' : Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev ⟨q + 3, by omega⟩, ac) (flipAmb q rev ⟨q + 3, by omega⟩, ⟨0, by omega⟩) := by
          simpa only [Nat.sub_self] using h1
        exact h1'.trans (hcol0 ⟨q + 3, by omega⟩)
      intro p hp
      have hp_eq : p = (flipAmb q rev (flipAmb q rev p.1), p.2) := by rw [flipAmb_invol]
      rw [hp_eq]
      rcases hp with h1 | h2 | h3 | ⟨hc, h4 | h5⟩
      · have h : flipAmb q rev p.1 = ⟨0, by omega⟩ := Fin.ext h1
        rw [h]; exact hrow0 p.2
      · have h : p.2 = ⟨0, by omega⟩ := Fin.ext h2
        rw [h]; exact hcol0 (flipAmb q rev p.1)
      · have h : flipAmb q rev p.1 = ⟨q + 3, by omega⟩ := Fin.ext h3
        rw [h]; exact hrowMax p.2
      · have h1 := hwalk_r (flipAmb q rev p.1).1 (flipAmb q rev p.1) p.2 le_rfl
          (fun t ht => Or.inr (Or.inr (Or.inr ⟨hc, Or.inl (by rw [flipAmb_invol]; dsimp only; omega)⟩)))
        have h1' : Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev (flipAmb q rev p.1), p.2) (flipAmb q rev ⟨0, by omega⟩, p.2) := by
          simpa only [Nat.sub_self] using h1
        exact h1'.trans (hrow0 p.2)
      · have h1 := hwalk_ru (q + 3 - (flipAmb q rev p.1).1) (flipAmb q rev p.1) p.2 (by omega)
          (fun t ht => Or.inr (Or.inr (Or.inr ⟨hc, Or.inr (by rw [flipAmb_invol]; dsimp only; omega)⟩)))
        have h1' : Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y)
            (flipAmb q rev (flipAmb q rev p.1), p.2) (flipAmb q rev ⟨q + 3, by omega⟩, p.2) := by
          have heq : (⟨(flipAmb q rev p.1).1 + (q + 3 - (flipAmb q rev p.1).1), by omega⟩ : Fin (q + 4)) =
              ⟨q + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
          simpa only [heq] using h1
        exact h1'.trans (hrowMax p.2)
    intro p₁ p₂ hp₁ hp₂
    have hsymm : ∀ {a b}, Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y) a b →
        Relation.ReflTransGen (fun x y => K2_outPred x ∧ K2_outPred y ∧ CellGridAdj x y) b a := by
      intro a b h; induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, by dsimp only [CellGridAdj] at hstep ⊢; omega⟩ ih
    exact (hto0 p₁ hp₁).trans (hsymm (hto0 p₂ hp₂))
  -- Every vertex of `K2_out` lies strictly outside the ambient box of `Cy.C`, hence avoids `Cy.C` AND `¬ InClosedInner Cy.C`!
  have hbox_info := uArchCycle_box_out W rev r_A r_lo r_B hrA (by omega) c_L c_R hcLR U hu hv hQ_int Cy
  have hK2_out_notIn : ∀ x ∈ K2_out, ¬ Γ.InClosedInner Cy.C x := by
    rintro x ⟨p, hp, hxp⟩
    have hx_amb : x ∈ W.ambCellV rev (flipAmb q rev p.1) p.2 := by simpa only [ambCellV, flipAmb_invol] using hxp
    refine hbox_info.2 (flipAmb q rev p.1, p.2) ?_ x hx_amb
    dsimp only [K2_outPred] at hp ⊢
    rcases hp with h | h | h | ⟨_, h | h⟩ <;> omega
  -- Top bridge `B_top` from `(r_A + 1, c_m + 2)` to `Q_A ∩ cellV r_A c_m`!
  let p_top1 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨r_A + 1, by omega⟩, ⟨c_m.1 + 2, by omega⟩)
  let p_top0 : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨r_A + 2, by omega⟩, ⟨c_m.1 + 2, by omega⟩)
  obtain ⟨uTop, huTop⟩ := W.ambient.cell_nonempty p_top1.1 p_top1.2
  have hC_top : ∃ x ∈ W.ambient.cell p_top0.1 p_top0.2, Γ.OnCycleVert Cy.C x := by
    obtain ⟨x, hxQ, hxc⟩ := U.hQ_A_hits c_m (by dsimp only [c_m]; omega) (by dsimp only [c_m]; omega)
    refine ⟨x, by simpa only [cellV_eq_ambCellV, ambCellV, p_top0] using hxc,
      (Cy.hC_on x).mpr ((Cy.hL_verts x).mpr (Or.inr ?_))⟩
    rw [Cy.hPT_eq]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr
        (Or.inr (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, Cy.hqT_supp]; exact hxQ))))
  obtain ⟨B_top, w_top, huTop_B, hBtop_sub, hBtop_av, hBtop_conn, hwtop_cell, hwtop_C, hBtop_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_top0) (p₁ := p_top1)
      ((ambCellV_adj_iff q rev (⟨r_A + 1, by omega⟩, ⟨c_m.1 + 2, by omega⟩)
        (⟨r_A + 2, by omega⟩, ⟨c_m.1 + 2, by omega⟩)).mpr (by dsimp only [CellGridAdj]; omega)) hC_top
      (fun z hz => fun hon => hK2_out_notIn z ⟨p_top1, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by dsimp only [p_top1]; rw [flipAmb_invol])⟩)), hz⟩ (Or.inl hon))
      huTop
  -- Bottom leg `B_bot`: take an oriented column `P_m` at `c_m`; `P_m` hits `Q` by `columnV_separates`!
  obtain ⟨uPm, vPm, P_m, hP_m⟩ := W.exists_isOrientedColumnV rev hq c_m
  have hQ_rows : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < i.1 ∧ i.1 + 1 < q ∧ x ∈ W.cellV rev i j := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    by_cases hk0 : k = 0
    · subst hk0; rw [walk_support_zero Q]
      rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨r, h1, h2, h3⟩
      exact ⟨r, c_L, by omega, by omega, h3⟩
    · by_cases hkL : k = Q.length
      · subst hkL; rw [walk_support_last Q]
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨r, h1, h2, h3⟩
        exact ⟨r, c_R, by omega, by omega, h3⟩
      · obtain ⟨r, c, h1, h2, _, _, h3⟩ := hQ_int k hk_le (by omega) (by omega)
        exact ⟨r, c, by omega, by omega, h3⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨ru, hru1, hru2, hru_c⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, hrv1, hrv2, hrv_c⟩
  obtain ⟨w_hit, hw_Pm, hw_Q⟩ := W.columnV_separates rev hq c_m P_m hP_m Q hru_c hrv_c
    (by dsimp only [c_m]; omega) (by dsimp only [c_m]; omega) hQ_rows
  -- Take the LAST index `k_bot` along `P_m` that lies in `Q.support`!
  let SQ := (Finset.range (P_m.length + 1)).filter fun k =>
    ∃ hk : k ≤ P_m.length, P_m.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support
  have hSQ_ne : SQ.Nonempty := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw_Pm
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [SimpleGraph.Walk.length_support] at hk; omega),
      by rw [SimpleGraph.Walk.length_support] at hk; omega, hw_Q⟩⟩
  let k_bot := SQ.max' hSQ_ne
  have hkbot_mem := Finset.mem_filter.mp (Finset.max'_mem SQ hSQ_ne)
  obtain ⟨hkbot_le, hkbot_Q⟩ := hkbot_mem.2
  let w_bot := P_m.support[k_bot]'(by rw [SimpleGraph.Walk.length_support]; omega)
  have hwbot_cell : ∃ r : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ w_bot ∈ W.cellV rev r c_m := by
    obtain ⟨kq, hkq, hkq_eq⟩ := List.mem_iff_getElem.mp hkbot_Q
    have hkq_le : kq ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hkq; omega
    have hne0 : kq ≠ 0 := by
      intro h0; subst h0; rw [walk_support_zero Q] at hkq_eq
      obtain ⟨r', h'⟩ := hP_m.in_col (hkq_eq.symm ▸ List.getElem_mem _)
      exact Finset.disjoint_left.mp (W.cellV_disj rev ru c_L r' c_m
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [c_m] at this; omega)) hru_c h'
    have hneL : kq ≠ Q.length := by
      intro hL; subst hL; rw [walk_support_last Q] at hkq_eq
      obtain ⟨r', h'⟩ := hP_m.in_col (hkq_eq.symm ▸ List.getElem_mem _)
      exact Finset.disjoint_left.mp (W.cellV_disj rev rv c_R r' c_m
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [c_m] at this; omega)) hrv_c h'
    obtain ⟨r, c, hr1, hr2, _, _, hrc⟩ := hQ_int kq hkq_le (by omega) (by omega)
    obtain ⟨r', h'⟩ := hP_m.in_col (List.getElem_mem _)
    have heq : (r, c) = (r', c_m) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_m hne) (hkq_eq ▸ hrc) h'
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨r, hr1, hr2, by dsimp only [w_bot, k_bot]; exact hkq_eq ▸ hrc⟩
  obtain ⟨r_bot, hrbot1, hrbot2, hwbot_c⟩ := hwbot_cell
  -- Connect `vPm ∈ cellV (q - 1) c_m` to `K2_out` via `(q + 2, c_m + 2)` (adjacent to `(q + 1, c_m + 2)`)!
  let p_bot_out : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨q + 2, by omega⟩, ⟨c_m.1 + 2, by omega⟩)
  let p_bot_in : Fin (q + 4) × Fin (q + 4) := (flipAmb q rev ⟨q + 1, by omega⟩, ⟨c_m.1 + 2, by omega⟩)
  obtain ⟨uBotOut, huBotOut⟩ := W.ambient.cell_nonempty p_bot_out.1 p_bot_out.2
  have hvPm_amb : vPm ∈ W.ambient.cell p_bot_in.1 p_bot_in.2 := by
    have h := hP_m.end_mem
    rw [cellV_eq_ambCellV] at h; dsimp only [ambCellV] at h
    dsimp only [p_bot_in]; convert h using 2; congr 1; exact Fin.ext (by dsimp only; omega)
  have hbot_conn_cells : ∃ w_tail : Γ.adj.Walk vPm uBotOut,
      ∀ x ∈ w_tail.support, x ∈ W.ambient.cell p_bot_in.1 p_bot_in.2 ∨ x ∈ W.ambient.cell p_bot_out.1 p_bot_out.2 := by
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := W.ambient.cell_adj p_bot_in p_bot_out
      ((ambCellV_adj_iff q rev (⟨q + 1, by omega⟩, ⟨c_m.1 + 2, by omega⟩)
        (⟨q + 2, by omega⟩, ⟨c_m.1 + 2, by omega⟩)).mpr (by dsimp only [CellGridAdj]; omega))
    obtain ⟨w1, hw1⟩ := W.ambient.cell_conn p_bot_in.1 p_bot_in.2 vPm hvPm_amb a₁ ha₁
    obtain ⟨w2, hw2⟩ := W.ambient.cell_conn p_bot_out.1 p_bot_out.2 a₂ ha₂ uBotOut huBotOut
    refine ⟨w1.append (.cons ha12 w2), fun x hx => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1 | h2
    · exact Or.inl (hw1 x h1)
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2
      · exact Or.inl ha₁
      · exact Or.inr (hw2 x h2)
  obtain ⟨w_tail, hwtail_cells⟩ := hbot_conn_cells
  set P_m_tail := (walkSlice P_m k_bot P_m.length hkbot_le le_rfl).2.2
  have hPmt_fst : (walkSlice P_m k_bot P_m.length hkbot_le le_rfl).1 = w_bot :=
    walkSlice_fst P_m k_bot P_m.length hkbot_le le_rfl
  have hPmt_snd : (walkSlice P_m k_bot P_m.length hkbot_le le_rfl).2.1 = vPm :=
    (walkSlice_snd P_m k_bot P_m.length hkbot_le le_rfl).trans (walk_support_last P_m)
  let w_bot_full : Γ.adj.Walk w_bot uBotOut := (P_m_tail.copy hPmt_fst hPmt_snd).append w_tail
  -- Every vertex of `w_bot_full` lies in col `c_m` and ambient row `≥ r_lo + 2`!
  have hwbf_cells : ∀ x ∈ w_bot_full.support, ∃ ar : Fin (q + 4), r_lo + 2 ≤ ar.1 ∧
      x ∈ W.ambCellV rev ar ⟨c_m.1 + 2, by omega⟩ := by
    intro x hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1 | h2
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff P_m k_bot P_m.length hkbot_le le_rfl x).mp h1
      obtain ⟨r, hrc⟩ := hP_m.in_col (List.getElem_mem _)
      have hmono := hP_m.row_mono W rev hq c_m hk1 hk2 hwbot_c hrc
      exact ⟨⟨r.1 + 2, by omega⟩, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
    · rcases hwtail_cells x h2 with h1 | h2
      · exact ⟨⟨q + 1, by omega⟩, by dsimp only; omega, h1⟩
      · exact ⟨⟨q + 2, by omega⟩, by dsimp only; omega, h2⟩
  -- Take the LAST vertex of `w_bot_full` on `Cy.C` (starting from `uBotOut` backwards to `w_bot`!):
  -- Since `w_bot_full` only hits `Cy.C` in `Q.support` (because col `c_m` and row `≥ r_lo > r_A` avoids `U.T.verts`!),
  -- its last vertex on `Cy.C` is `w_bot2 ∈ Q.support`, and the suffix `B_bot` after `w_bot2` avoids `Cy.C`!
  let SC := Γ.verts.filter fun x => decide (Γ.OnCycleVert Cy.C x)
  have hwbot_SC : w_bot ∈ SC := Finset.mem_filter.mpr
    ⟨W.cell_sub _ _ hwbot_c, decide_eq_true ((Cy.hC_on w_bot).mpr ((Cy.hL_verts w_bot).mpr (Or.inl hkbot_Q)))⟩
  obtain ⟨w_bot2, hwbot2_SC, p_bot_rev, _, hwbf_eq, hpbot_av⟩ :=
    walk_first_mem (G := Γ.toFinSimpleGraph) SC w_bot_full.reverse
      ⟨w_bot, by
        show w_bot ∈ w_bot_full.reverse.support
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact w_bot_full.start_mem_support, hwbot_SC⟩
  have hwbot2_C : Γ.OnCycleVert Cy.C w_bot2 := of_decide_eq_true (Finset.mem_filter.mp hwbot2_SC).2
  have hwbot2_not_out : uBotOut ≠ w_bot2 := fun h => by
    subst h
    exact hK2_out_notIn uBotOut
      ⟨p_bot_out, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by dsimp only [p_bot_out]; rw [flipAmb_invol]; dsimp only; omega)⟩)), huBotOut⟩
      (Or.inl hwbot2_C)
  -- `p_bot_rev : Walk uBotOut w_bot2` has length ≥ 1; drop its last vertex `w_bot2` to get connected `B_bot`!
  have hpbot_drop : ∃ (B_bot : Set ℕ) (b_bot : ℕ),
      uBotOut ∈ B_bot ∧
      (∀ x ∈ B_bot, x ∈ p_bot_rev.support ∧ ¬ Γ.OnCycleVert Cy.C x) ∧
      (∀ a ∈ B_bot, ∀ b ∈ B_bot, ∃ w : Γ.adj.Walk a b, ∀ z ∈ w.support, z ∈ B_bot) ∧
      b_bot ∈ B_bot ∧ Γ.adj.Adj b_bot w_bot2 := by
    cases hrev : p_bot_rev.reverse with
    | nil => exact absurd rfl hwbot2_not_out
    | @cons _ b_bot _ hbw rest =>
      refine ⟨{x | x ∈ rest.support}, b_bot, ?_, ?_, walk_support_connected rest, rest.start_mem_support, hbw.symm⟩
      · exact rest.end_mem_support
      · intro x hx
        have hx_in : x ∈ p_bot_rev.support := by
          have h1 : x ∈ p_bot_rev.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hx
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        have hx_notC : ¬ Γ.OnCycleVert Cy.C x := by
          -- Every vertex of `p_bot_rev.support.dropLast` avoids `SC` (hence avoids `Cy.C`)!
          have hx_dl : x ∈ p_bot_rev.support.dropLast := by
            have h1 : p_bot_rev.support.reverse = w_bot2 :: rest.support := by
              rw [← SimpleGraph.Walk.support_reverse, hrev]; rfl
            have h2 := congrArg List.reverse h1
            simp only [List.reverse_reverse, List.reverse_cons] at h2
            rw [h2, List.dropLast_concat]
            exact List.mem_reverse.mpr hx
          intro hon
          have hx_V : x ∈ Γ.verts := by
            have hx_bf : x ∈ w_bot_full.support := by
              have h1 : x ∈ w_bot_full.reverse.support := by
                rw [hwbf_eq]; exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hx_in)
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
            obtain ⟨ar, _, hxa⟩ := hwbf_cells x hx_bf
            exact W.ambient.cell_sub _ _ hxa
          exact hpbot_av x hx_dl (Finset.mem_filter.mpr ⟨hx_V, decide_eq_true hon⟩)
        exact ⟨hx_in, hx_notC⟩
  obtain ⟨B_bot, b_bot, huBotOut_B, hBbot_sub, hBbot_conn, hbbot_B, hbbot_adj⟩ := hpbot_drop
  let K₂ : Set ℕ := K2_out ∪ B_top ∪ B_bot
  have huTop_K2 : uTop ∈ K2_out :=
    ⟨p_top1, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by dsimp only [p_top1]; rw [flipAmb_invol])⟩)), huTop⟩
  have huBotOut_K2 : uBotOut ∈ K2_out :=
    ⟨p_bot_out, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by dsimp only [p_bot_out]; rw [flipAmb_invol]; dsimp only; omega)⟩)), huBotOut⟩
  have hK2_conn : ∀ a ∈ K₂, ∀ b ∈ K₂, ∃ w : Γ.adj.Walk a b, ∀ z ∈ w.support, z ∈ K₂ :=
    set_union_connected (K2_out ∪ B_top) B_bot uBotOut (Or.inl huBotOut_K2) huBotOut_B
      (set_union_connected K2_out B_top uTop huTop_K2 huTop_B hK2_out_conn hBtop_conn)
      hBbot_conn
  have hK2_av : ∀ x ∈ K₂, ¬ Γ.OnCycleVert Cy.C x := by
    rintro x ((h | h) | h)
    · exact fun hon => hK2_out_notIn x h (Or.inl hon)
    · exact hBtop_av x h
    · exact (hBbot_sub x h).2
  -- Step 3: `Disjoint K₁ K₂` by cell coordinates!
  -- Every vertex of `K₁` lies in `ambCellV rev ⟨r_A + 3, _⟩ ac` with `c_L + 2 ≤ ac ≤ c_R + 2`.
  -- Every vertex of `K₂` lies in `ambCellV rev ar ac` with `ar ≠ r_A + 3` OR `ac = 0`!
  have hK1_row : ∀ x ∈ K₁, ∃ ac : Fin (q + 4), c_L.1 + 2 ≤ ac.1 ∧ ac.1 ≤ c_R.1 + 2 ∧
      x ∈ W.ambCellV rev ⟨r_A + 3, by omega⟩ ac := by
    rintro x ((⟨p, hp, hxp⟩ | hxL) | hxR)
    · refine ⟨p.2, by dsimp only [K1_pred] at hp; omega, by dsimp only [K1_pred] at hp; omega, ?_⟩
      dsimp only [ambCellV]
      have h1 : flipAmb q rev ⟨r_A + 3, by omega⟩ = p.1 := by
        have : (⟨r_A + 3, by omega⟩ : Fin (q + 4)) = flipAmb q rev p.1 :=
          Fin.ext (by dsimp only [K1_pred] at hp ⊢; omega)
        rw [this, flipAmb_invol]
      rwa [h1]
    · rcases hBL_sub x hxL with h1 | h2
      · exact ⟨⟨c_L.1 + 3, by omega⟩, by dsimp only; omega, by dsimp only; omega, h1⟩
      · exact ⟨⟨c_L.1 + 2, by omega⟩, le_rfl, by dsimp only; omega, h2⟩
    · rcases hBR_sub x hxR with h1 | h2
      · exact ⟨⟨c_R.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, h1⟩
      · exact ⟨⟨c_R.1 + 2, by omega⟩, by dsimp only; omega, le_rfl, h2⟩
  have hKdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨ac, hac1, hac2, hx_amb⟩ := hK1_row x hx1
    rcases hx2 with (⟨p, hp, hxp⟩ | hxT) | hxB
    · have hx_amb2 : x ∈ W.ambCellV rev (flipAmb q rev p.1) p.2 := by simpa only [ambCellV, flipAmb_invol] using hxp
      have hne : ((⟨r_A + 3, by omega⟩ : Fin (q + 4)), ac) ≠ (flipAmb q rev p.1, p.2) := by
        intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hr : (flipAmb q rev p.1).1 = r_A + 3 := (congrArg Fin.val h1).symm
        have hc : p.2.1 = ac.1 := (congrArg Fin.val h2).symm
        dsimp only [K2_outPred] at hp; omega
      exact Finset.disjoint_left.mp (W.ambCellV_disj rev _ _ _ _ hne) hx_amb hx_amb2
    · rcases hBtop_sub x hxT with h1 | h2
      · exact Finset.disjoint_left.mp (W.ambCellV_disj rev ⟨r_A + 3, by omega⟩ ac ⟨r_A + 1, by omega⟩ ⟨c_m.1 + 2, by omega⟩
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hx_amb h1
      · exact Finset.disjoint_left.mp (W.ambCellV_disj rev ⟨r_A + 3, by omega⟩ ac ⟨r_A + 2, by omega⟩ ⟨c_m.1 + 2, by omega⟩
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hx_amb h2
    · have hx_bf : x ∈ w_bot_full.support := by
        have h1 : x ∈ w_bot_full.reverse.support := by
          rw [hwbf_eq]; exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (hBbot_sub x hxB).1)
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      obtain ⟨ar, har, hx_amb2⟩ := hwbf_cells x hx_bf
      exact Finset.disjoint_left.mp (W.ambCellV_disj rev ⟨r_A + 3, by omega⟩ ac ar ⟨c_m.1 + 2, by omega⟩
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hx_amb hx_amb2
  -- Step 4: Locate the 4 attachment indices `j₁ < i₁ < j₂ < i₂` on `Cy.L = Q.dropLast ++ P_T_plane.dropLast`!
  -- `w_bot2` lies in `Q` (col `c_m`, row `≥ r_lo`), `v_R` in `p_R` (col `c_R`, row `r_A + 1`),
  -- `w_top` in `Q_A` (row `r_A`, col `c_m`), `v_L` in `p_L` (col `c_L`, row `r_A + 1`)!
  have hwbot2_bf : w_bot2 ∈ w_bot_full.support := by
    have h1 : w_bot2 ∈ w_bot_full.reverse.support := by
      rw [hwbf_eq]; exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p_bot_rev.end_mem_support)
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
  obtain ⟨ar_b2, har_b2, hwbot2_amb⟩ := hwbf_cells w_bot2 hwbot2_bf
  -- Pin down the exact block of `Cy.L` for each of `w_bot2`, `v_R`, `w_top`, `v_L`:
  have hLlen : Cy.L.length = Q.length + Cy.P_T_plane.length := by
    rw [Cy.hL_eq, List.length_append, List.length_dropLast, List.length_dropLast,
      SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support]; omega
  have hdl_Q : Q.support.dropLast.length = Q.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hPT_supp_eq : Cy.P_T_plane.support =
      Cy.pRT.support.dropLast ++ Cy.qT.reverse.support.dropLast ++ Cy.pLT.support := by
    rw [Cy.hPTp_supp, Cy.hPT_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil Cy.qT.reverse.support_ne_nil]
  have hPT_dl : Cy.P_T_plane.support.dropLast =
      Cy.pRT.support.dropLast ++ Cy.qT.reverse.support.dropLast ++ Cy.pLT.support.dropLast := by
    rw [hPT_supp_eq, List.dropLast_append_of_ne_nil Cy.pLT.support_ne_nil]
  have hL_4blocks : Cy.L =
      Q.support.dropLast ++ Cy.pRT.support.dropLast ++ Cy.qT.reverse.support.dropLast ++ Cy.pLT.support.dropLast := by
    rw [Cy.hL_eq, hPT_dl]; simp only [List.append_assoc]
  -- Helper: get index of a vertex in block 1, 2, 3, or 4 of `Cy.L`!
  have hmem_Q : w_bot2 ∈ Q.support.dropLast := by
    rcases (Cy.hL_verts w_bot2).mp ((Cy.hC_on w_bot2).mp hwbot2_C) with hQ | hP
    · have hne_v : w_bot2 ≠ v := fun h => by
        subst h
        exact Finset.disjoint_left.mp (W.ambCellV_disj rev ar_b2 ⟨c_m.1 + 2, by omega⟩ ⟨rv.1 + 2, by omega⟩ ⟨c_R.1 + 2, by omega⟩
          (fun h' => by have := congrArg (fun p => p.2.1) h'; dsimp only [c_m] at this; omega))
          hwbot2_amb (by rwa [← cellV_eq_ambCellV])
      have hcat := List.dropLast_append_getLast Q.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at hQ
      exact hQ.resolve_right hne_v
    · exfalso
      -- `w_bot2` has col `c_m ∈ (c_L, c_R)` and row `≥ r_lo > r_A`, so cannot lie in `U.T.verts`!
      have h1 : ∀ {a b : ℕ} (wk : U.T.adj.Walk a b), a ∈ U.T.verts → ∀ z ∈ wk.support, z ∈ U.T.verts := by
        intro a b wk; induction wk with
        | nil => intro ha z hz; simp at hz; rwa [hz]
        | cons h _ ih =>
          intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha
          · exact ih (U.T.adj_verts _ _ h).2 z hz
      have hvT : v ∈ U.T.verts := U.hT_verts ▸ Finset.mem_union_right _ (U.hTR_verts ▸
        (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨rv, by omega, hrv2, hrv_c⟩)
      have hwT := h1 Cy.P_T hvT w_bot2 hP
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hwT
      rcases hwT with (hL | hQ) | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L w_bot2).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.ambCellV_disj rev ar_b2 ⟨c_m.1 + 2, by omega⟩ ⟨r'.1 + 2, by omega⟩ ⟨c_L.1 + 2, by omega⟩
          (fun h' => by have := congrArg (fun p => p.2.1) h'; dsimp only [c_m] at this; omega))
          hwbot2_amb (by rwa [← cellV_eq_ambCellV])
      · obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 w_bot2 (U.hQ_A_subJ w_bot2 (List.mem_toFinset.mp hQ))
        exact Finset.disjoint_left.mp (W.ambCellV_disj rev ar_b2 ⟨c_m.1 + 2, by omega⟩ ⟨r_A + 2, by omega⟩ ⟨c'.1 + 2, by omega⟩
          (fun h' => by have := congrArg (fun p => p.1.1) h'; dsimp only at this; omega))
          hwbot2_amb (by rw [← W.cellV_eq_ambCellV rev ⟨r_A, U.hrA_lt⟩ c']; exact h')
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R w_bot2).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.ambCellV_disj rev ar_b2 ⟨c_m.1 + 2, by omega⟩ ⟨r'.1 + 2, by omega⟩ ⟨c_R.1 + 2, by omega⟩
          (fun h' => by have := congrArg (fun p => p.2.1) h'; dsimp only [c_m] at this; omega))
          hwbot2_amb (by rwa [← cellV_eq_ambCellV])
  have hmem_pR : v_R ∈ Cy.pRT.support.dropLast := by
    have hvR_inL := (Cy.hC_on v_R).mp hvR_C
    rw [hL_4blocks] at hvR_inL
    simp only [List.mem_append] at hvR_inL
    have hvR_c : v_R ∈ W.cellV rev ⟨r_A + 1, by omega⟩ c_R := by
      rw [cellV_eq_ambCellV]; exact hvR_cell
    rcases hvR_inL with ((h1 | h2) | h3) | h4
    · exfalso
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.dropLast_subset _ h1)
      have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [walk_support_zero Q] at hkeq
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_R ru c_L
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) (hkeq ▸ hru_c |> fun _ => hvR_c) (hkeq ▸ hru_c)
      · by_cases hkL : k = Q.length
        · subst hkL; rw [walk_support_last Q] at hkeq
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_R rv c_R
            (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hvR_c (hkeq ▸ hrv_c)
        · obtain ⟨r, c, hr1, _, _, _, hrc⟩ := hQ_int k hk_le (by omega) (by omega)
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_R r c
            (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hvR_c (hkeq ▸ hrc)
    · exact h2
    · exfalso
      have hq : v_R ∈ U.Q_A.support := by
        have := List.dropLast_subset _ h3
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse, Cy.hqT_supp] at this
      obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 v_R (U.hQ_A_subJ v_R hq)
      exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_R ⟨r_A, by omega⟩ c'
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hvR_c h'
    · exfalso
      have hL_v : v_R ∈ U.T_L.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T_L.adj.Walk a b), a ∈ U.T_L.verts → ∀ z ∈ wk.support, z ∈ U.T_L.verts := by
          intro a b wk; induction wk with
          | nil => intro ha z hz; simp at hz; rwa [hz]
          | cons h _ ih =>
            intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (U.T_L.adj_verts _ _ h).2 z hz
        have hxL_TL : U.x_L ∈ U.T_L.verts := U.hTL_verts ▸
          (mem_colSegVertsV_iff W rev r_A r_B c_L U.x_L).mpr ⟨⟨r_A, by omega⟩, le_rfl, by dsimp only; omega, U.hxL_cell⟩
        exact h1 Cy.p_L hxL_TL v_R (Cy.hpLT_supp ▸ List.dropLast_subset _ h4)
      rcases (mem_colSegVertsV_iff W rev r_A r_B c_L v_R).mp (U.hTL_verts ▸ hL_v) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_R r' c_L
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvR_c h'
  have hmem_QA : w_top ∈ Cy.qT.reverse.support.dropLast := by
    have hwtop_inL := (Cy.hC_on w_top).mp hwtop_C
    rw [hL_4blocks] at hwtop_inL; simp only [List.mem_append] at hwtop_inL
    have hwtop_c : w_top ∈ W.cellV rev ⟨r_A, by omega⟩ c_m := by
      rw [cellV_eq_ambCellV]; exact hwtop_cell
    rcases hwtop_inL with ((h1 | h2) | h3) | h4
    · exfalso
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.dropLast_subset _ h1)
      have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [walk_support_zero Q] at hkeq
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c_m ru c_L
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [c_m] at this; omega)) hwtop_c (hkeq ▸ hru_c)
      · by_cases hkL : k = Q.length
        · subst hkL; rw [walk_support_last Q] at hkeq
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c_m rv c_R
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [c_m] at this; omega)) hwtop_c (hkeq ▸ hrv_c)
        · obtain ⟨r, c, hr1, _, _, _, hrc⟩ := hQ_int k hk_le (by omega) (by omega)
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c_m r c
            (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hwtop_c (hkeq ▸ hrc)
    · exfalso
      have hR_v : w_top ∈ U.T_R.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T_R.adj.Walk a b), a ∈ U.T_R.verts → ∀ z ∈ wk.support, z ∈ U.T_R.verts := by
          intro a b wk; induction wk with
          | nil => intro ha z hz; simp at hz; rwa [hz]
          | cons h _ ih =>
            intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (U.T_R.adj_verts _ _ h).2 z hz
        have hv_TR : v ∈ U.T_R.verts := U.hTR_verts ▸
          (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨rv, by omega, hrv2, hrv_c⟩
        exact h1 Cy.p_R hv_TR w_top (Cy.hpRT_supp ▸ List.dropLast_subset _ h2)
      rcases (mem_colSegVertsV_iff W rev r_A r_B c_R w_top).mp (U.hTR_verts ▸ hR_v) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c_m r' c_R
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [c_m] at this; omega)) hwtop_c h'
    · exact h3
    · exfalso
      have hL_v : w_top ∈ U.T_L.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T_L.adj.Walk a b), a ∈ U.T_L.verts → ∀ z ∈ wk.support, z ∈ U.T_L.verts := by
          intro a b wk; induction wk with
          | nil => intro ha z hz; simp at hz; rwa [hz]
          | cons h _ ih =>
            intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (U.T_L.adj_verts _ _ h).2 z hz
        have hxL_TL : U.x_L ∈ U.T_L.verts := U.hTL_verts ▸
          (mem_colSegVertsV_iff W rev r_A r_B c_L U.x_L).mpr ⟨⟨r_A, by omega⟩, le_rfl, by dsimp only; omega, U.hxL_cell⟩
        exact h1 Cy.p_L hxL_TL w_top (Cy.hpLT_supp ▸ List.dropLast_subset _ h4)
      rcases (mem_colSegVertsV_iff W rev r_A r_B c_L w_top).mp (U.hTL_verts ▸ hL_v) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A, by omega⟩ c_m r' c_L
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [c_m] at this; omega)) hwtop_c h'
  have hmem_pL : v_L ∈ Cy.pLT.support.dropLast := by
    have hvL_inL := (Cy.hC_on v_L).mp hvL_C
    rw [hL_4blocks] at hvL_inL; simp only [List.mem_append] at hvL_inL
    have hvL_c : v_L ∈ W.cellV rev ⟨r_A + 1, by omega⟩ c_L := by
      rw [cellV_eq_ambCellV]; exact hvL_cell
    rcases hvL_inL with ((h1 | h2) | h3) | h4
    · exfalso
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.dropLast_subset _ h1)
      have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [walk_support_zero Q] at hkeq
        exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_L ru c_L
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hvL_c (hkeq ▸ hru_c)
      · by_cases hkL : k = Q.length
        · subst hkL; rw [walk_support_last Q] at hkeq
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_L rv c_R
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvL_c (hkeq ▸ hrv_c)
        · obtain ⟨r, c, hr1, _, _, _, hrc⟩ := hQ_int k hk_le (by omega) (by omega)
          exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_L r c
            (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hvL_c (hkeq ▸ hrc)
    · exfalso
      have hR_v : v_L ∈ U.T_R.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T_R.adj.Walk a b), a ∈ U.T_R.verts → ∀ z ∈ wk.support, z ∈ U.T_R.verts := by
          intro a b wk; induction wk with
          | nil => intro ha z hz; simp at hz; rwa [hz]
          | cons h _ ih =>
            intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (U.T_R.adj_verts _ _ h).2 z hz
        have hv_TR : v ∈ U.T_R.verts := U.hTR_verts ▸
          (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨rv, by omega, hrv2, hrv_c⟩
        exact h1 Cy.p_R hv_TR v_L (Cy.hpRT_supp ▸ List.dropLast_subset _ h2)
      rcases (mem_colSegVertsV_iff W rev r_A r_B c_R v_L).mp (U.hTR_verts ▸ hR_v) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_L r' c_R
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hvL_c h'
    · exfalso
      have hq : v_L ∈ U.Q_A.support := by
        have := List.dropLast_subset _ h3
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse, Cy.hqT_supp] at this
      obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 v_L (U.hQ_A_subJ v_L hq)
      exact Finset.disjoint_left.mp (W.cellV_disj rev ⟨r_A + 1, by omega⟩ c_L ⟨r_A, by omega⟩ c'
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hvL_c h'
    · exact h4
  -- Extract the 4 strictly increasing indices `j₁ < i₁ < j₂ < i₂ < Cy.L.length`!
  set A1 := Q.support.dropLast
  set A2 := Cy.pRT.support.dropLast
  set A3 := Cy.qT.reverse.support.dropLast
  set A4 := Cy.pLT.support.dropLast
  obtain ⟨a1, ha1, ha1_eq⟩ := List.mem_iff_getElem.mp hmem_Q
  obtain ⟨a2, ha2, ha2_eq⟩ := List.mem_iff_getElem.mp hmem_pR
  obtain ⟨a3, ha3, ha3_eq⟩ := List.mem_iff_getElem.mp hmem_QA
  obtain ⟨a4, ha4, ha4_eq⟩ := List.mem_iff_getElem.mp hmem_pL
  have hLlen4 : Cy.L.length = A1.length + A2.length + A3.length + A4.length := by
    rw [hL_4blocks]; simp only [List.length_append]
  let j₁ := a1
  let i₁ := A1.length + a2
  let j₂ := A1.length + A2.length + a3
  let i₂ := A1.length + A2.length + A3.length + a4
  have hget1 : Cy.L[j₁]'(by omega) = w_bot2 := by
    have h1 : Cy.L[j₁]'(by omega) = (A1 ++ A2 ++ A3 ++ A4)[j₁]'(by rw [← hL_4blocks]; omega) := by congr 1
    rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left ha1]; exact ha1_eq
  have hget2 : Cy.L[i₁]'(by omega) = v_R := by
    have h1 : Cy.L[i₁]'(by omega) = (A1 ++ A2 ++ A3 ++ A4)[i₁]'(by rw [← hL_4blocks]; omega) := by congr 1
    rw [h1, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by dsimp only [i₁]; omega)]
    simpa only [i₁, Nat.add_sub_cancel_left] using ha2_eq
  have hget3 : Cy.L[j₂]'(by omega) = w_top := by
    have h1 : Cy.L[j₂]'(by omega) = (A1 ++ A2 ++ A3 ++ A4)[j₂]'(by rw [← hL_4blocks]; omega) := by congr 1
    rw [h1, List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp only [List.length_append, j₂]; omega)]
    have hsub : j₂ - (A1 ++ A2).length = a3 := by simp [j₂]
    simpa only [hsub] using ha3_eq
  have hget4 : Cy.L[i₂]'(by omega) = v_L := by
    have h1 : Cy.L[i₂]'(by omega) = (A1 ++ A2 ++ A3 ++ A4)[i₂]'(by rw [← hL_4blocks]; omega) := by congr 1
    rw [h1, List.getElem_append_right (by simp only [List.length_append, i₂]; omega)]
    have hsub : i₂ - (A1 ++ A2 ++ A3).length = a4 := by simp [i₂]; omega
    simpa only [hsub] using ha4_eq
  exact Γ.not_both_inStrictOuter_of_alternating Cy.hC_real (by rw [Cy.hC_len]; exact Cy.hL_cyc.1)
    hKdisj.symm hK2_av hK1_av hK2_conn hK1_conn
    (by dsimp only [j₁, i₁]; omega) (by dsimp only [i₁, j₂]; omega)
    (by dsimp only [j₂, i₂]; omega) (by rw [Cy.hC_len]; dsimp only [i₂]; omega)
    ((Cy.hC_lab j₁ (by omega)).trans (congrArg some hget1))
    ((Cy.hC_lab i₁ (by omega)).trans (congrArg some hget2))
    ((Cy.hC_lab j₂ (by omega)).trans (congrArg some hget3))
    ((Cy.hC_lab i₂ (by omega)).trans (congrArg some hget4))
    ⟨b_bot, Or.inr hbbot_B, hbbot_adj⟩
    (let ⟨b, hb, ha⟩ := hBtop_adj; ⟨b, Or.inl (Or.inr hb), ha⟩)
    (let ⟨b, hb, ha⟩ := hBR_adj; ⟨b, Or.inr hb, ha⟩)
    (let ⟨b, hb, ha⟩ := hBL_adj; ⟨b, Or.inl (Or.inr hb), ha⟩)
    ⟨uTop, Or.inl (Or.inl huTop_K2), W.ambient.cell_sub _ _ huTop, hK2_out_notIn uTop huTop_K2⟩
    ⟨v₀, Or.inl (Or.inl hv₀_K1), W.cell_sub _ _ hv₀_cell, hv₀_out⟩

/-- **Observation 11.4** (`[FLPSZ, Observation 11.4]`, p. 62):
The U-arch cycles `C_0, …, C_{β'-1}` of internally vertex-disjoint crossing paths `Q_0, …, Q_{β'-1}`
are linearly ordered by strict `InsideFlag` inclusion (`StrictSub`), because `v_top ∈ cellV (r_A + 1) c_m`
lies in `InStrictInner C_i` for every `i` (ruling out disjoint interiors in
`PlaneGraph.tree_regret_cycles_laminar`)! -/
public theorem obs_11_4_laminar {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {β' : ℕ}
    (uV vV : Fin β' → ℕ) (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i))
    (hQ_path : ∀ i, (Q i).IsPath) (hQ_len : ∀ i, 2 ≤ (Q i).length)
    (hu : ∀ i, uV i ∈ colSegVertsV W rev r_lo r_B c_L)
    (hv : ∀ i, vV i ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (hQ_disj : ∀ i j : Fin β', i ≠ j →
      ∀ k₁ (hk₁ : k₁ ≤ (Q i).length), 0 < k₁ → k₁ < (Q i).length →
      ∀ k₂ (hk₂ : k₂ ≤ (Q j).length), 0 < k₂ → k₂ < (Q j).length →
        (Q i).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
        (Q j).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (Cy : ∀ i : Fin β', UArchCycle W rev r_A r_lo r_B c_L c_R U (Q i)) :
    let StrictSub := fun (i j : Fin β') =>
      (∀ f, Γ.InsideFlag (Cy i).C f → Γ.InsideFlag (Cy j).C f) ∧
      ∃ f, Γ.InsideFlag (Cy j).C f ∧ ¬ Γ.InsideFlag (Cy i).C f
    (∃ σ : Equiv.Perm (Fin β'), ∀ i j : Fin β', i.1 < j.1 → StrictSub (σ i) (σ j)) ∧
    (∀ i j : Fin β', i ≠ j →
      ∀ k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
        Γ.InStrictInner (Cy j).C ((Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
        StrictSub i j) := by
  intro StrictSub
  by_cases hβ0 : β' = 0
  · subst hβ0; exact ⟨⟨Equiv.refl _, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  have hrloB : r_lo ≤ r_B := by
    rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L (uV ⟨0, by omega⟩)).mp (hu ⟨0, by omega⟩) with ⟨_, h1, h2, _⟩; omega
  have hu_T : ∀ i, uV i ∈ U.T.verts := fun i => by
    rw [U.hT_verts]; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rw [U.hTL_verts]; rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L (uV i)).mp (hu i) with ⟨r, h1, h2, h3⟩
    exact (mem_colSegVertsV_iff W rev r_A r_B c_L (uV i)).mpr ⟨r, by omega, h2, h3⟩
  have hv_T : ∀ i, vV i ∈ U.T.verts := fun i => by
    rw [U.hT_verts]; refine Finset.mem_union_right _ ?_
    rw [U.hTR_verts]; rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R (vV i)).mp (hv i) with ⟨r, h1, h2, h3⟩
    exact (mem_colSegVertsV_iff W rev r_A r_B c_R (vV i)).mpr ⟨r, by omega, h2, h3⟩
  have hQ_int_notT : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.T.verts := by
    intro i k hk hk0 hkL hxT
    obtain ⟨r, c, hr1, _, hc1, hc2, hrc⟩ := hQ_int i k hk hk0 hkL
    rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hxT
    rcases hxT with (hL | hQ) | hR
    · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc h'
    · obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ (List.mem_toFinset.mp hQ))
      exact Finset.disjoint_left.mp (W.cellV_disj rev r c ⟨r_A, by omega⟩ c' (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hrc h'
    · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc h'
  have hlam : ∀ i j : Fin β', i ≠ j →
      (StrictSub i j ∨ StrictSub j i ∨ ∀ f, Γ.InsideFlag (Cy i).C f → ¬ Γ.InsideFlag (Cy j).C f) ∧
      (∀ k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
        Γ.InStrictInner (Cy j).C ((Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
        StrictSub i j) := fun i j hij =>
    Γ.tree_regret_cycles_laminar U.hT_adj U.hT_acyc
      (hu_T i) (hv_T i) (hu_T j) (hv_T j) (Q i) (Q j) (hQ_len i) (hQ_len j)
      (hQ_int_notT i) (hQ_int_notT j) (hQ_disj i j hij)
      (Cy i).P_T (Cy j).P_T (Cy i).hPT_path (Cy j).hPT_path
      (Cy i).L (Cy j).L (Cy i).C (Cy j).C
      (Cy i).hL_cyc (Cy j).hL_cyc (Cy i).hC_real (Cy j).hC_real
      (Cy i).hC_len (Cy i).hC_lab (Cy j).hC_len (Cy j).hC_lab
      (Cy i).hC_on (Cy j).hC_on (Cy i).hL_verts (Cy j).hL_verts (Cy i).hL_edges (Cy j).hL_edges
  -- Pick common witness `v_top ∈ cellV (r_A + 1) (c_L + 1)` in `InStrictInner (Cy i).C` for ALL `i`!
  obtain ⟨v_top, hv_top⟩ := W.cell_nonempty (flipRow q rev ⟨r_A + 1, by omega⟩) ⟨c_L.1 + 1, by omega⟩
  have hv_top_in : ∀ i : Fin β', Γ.InStrictInner (Cy i).C v_top := fun i =>
    uArchCycle_topStrip_inStrictInner W rev r_A r_lo r_B hrA hrB c_L c_R hcLR U
      (hQ_path i) (hu i) (hv i) (hQ_int i) (Cy i) ⟨c_L.1 + 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) v_top hv_top
  obtain ⟨f_top, hf_top⟩ := (Γ.mem_verts_iff v_top).mp (W.cell_sub _ _ hv_top)
  have hf_in : ∀ i : Fin β', Γ.InsideFlag (Cy i).C f_top := fun i =>
    Γ.inStrictInner_forall (Cy i).hC_real.1 (hv_top_in i) hf_top
  refine ⟨exists_sorted_perm_of_strictTotal StrictSub
    (fun i ⟨_, f, h1, h2⟩ => h2 h1)
    (fun i j k ⟨h1, _⟩ ⟨h2, f, hfk, hfj⟩ => ⟨fun g hg => h2 g (h1 g hg), f, hfk, fun hfi => hfj (h1 f hfi)⟩)
    (fun i j hij => by
      rcases (hlam i j hij).1 with h1 | h2 | hdisj
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd (hf_in j) (hdisj f_top (hf_in i))),
    fun i j hij => (hlam i j hij).2⟩

/-- **Claim 11.4** (`[FLPSZ, Claim 11.4]`, p. 62):
For any two crossing paths `Q_i, Q_j` with `StrictSub (Cy i).C (Cy j).C` and any oriented column
`P_c` at `c ∈ (c_L, c_R)`, the topmost (minimum-index on `P_c`) intersection of `Q_i` with `P_c`
occurs strictly BEFORE the topmost intersection of `Q_j` with `P_c`! -/
public theorem claim_11_4_top_order {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u₁ v₁ u₂ v₂ : ℕ} (Q₁ : Γ.adj.Walk u₁ v₁) (Q₂ : Γ.adj.Walk u₂ v₂)
    (hQ₁_path : Q₁.IsPath) (_hQ₂_len : 2 ≤ Q₂.length)
    (hu₁ : u₁ ∈ colSegVertsV W rev r_lo r_B c_L) (hv₁ : v₁ ∈ colSegVertsV W rev r_lo r_B c_R)
    (hu₂ : u₂ ∈ colSegVertsV W rev r_lo r_B c_L) (hv₂ : v₂ ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ₁_int : ∀ k (hk : k ≤ Q₁.length), 0 < k → k < Q₁.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (hQ₂_int : ∀ k (hk : k ≤ Q₂.length), 0 < k → k < Q₂.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (hQ_disj : ∀ k₁ (hk₁ : k₁ ≤ Q₁.length), 0 < k₁ → k₁ < Q₁.length →
      ∀ k₂ (hk₂ : k₂ ≤ Q₂.length), 0 < k₂ → k₂ < Q₂.length →
        Q₁.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
        Q₂.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (Cy₁ : UArchCycle W rev r_A r_lo r_B c_L c_R U Q₁)
    (hQ₂_not_in_C₁ : ∀ k (hk : k ≤ Q₂.length), 0 < k → k < Q₂.length →
      ¬ Γ.InStrictInner Cy₁.C (Q₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ P.length) (hk₂ : k₂ ≤ P.length)
    (h1_min : ∀ m (hm : m ≤ P.length), m < k₁ →
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q₁.support)
    (h1_hit : P.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q₁.support)
    (h2_hit : P.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q₂.support) :
    k₁ < k₂ := by
  have hq : 0 < q := by omega
  have hnot_ends : ∀ {u' v' : ℕ} (Q' : Γ.adj.Walk u' v'),
      u' ∈ colSegVertsV W rev r_lo r_B c_L → v' ∈ colSegVertsV W rev r_lo r_B c_R →
      ∀ (k : ℕ) (hk : k ≤ P.length),
        P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q'.support →
        ∃ (m : ℕ) (hm : m ≤ Q'.length), 0 < m ∧ m < Q'.length ∧
          Q'.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro u' v' Q' hu' hv' k hk hmem
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hmem
    have hm_le : m ≤ Q'.length := by rw [SimpleGraph.Walk.length_support] at hm; omega
    obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem _)
    have hm0 : m ≠ 0 := by
      intro h0; subst h0; rw [walk_support_zero Q'] at hmeq
      rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u').mp hu' with ⟨ru, _, _, hru⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev ru c_L rP c
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) (hmeq ▸ hru) hrP
    have hmL : m ≠ Q'.length := by
      intro hL; subst hL; rw [walk_support_last Q'] at hmeq
      rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v').mp hv' with ⟨rv, _, _, hrv⟩
      exact Finset.disjoint_left.mp (W.cellV_disj rev rv c_R rP c
        (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) (hmeq ▸ hrv) hrP
    exact ⟨m, hm_le, by omega, by omega, hmeq⟩
  obtain ⟨m₁, hm₁, hm₁0, hm₁L, hm₁_eq⟩ := hnot_ends Q₁ hu₁ hv₁ k₁ hk₁ h1_hit
  obtain ⟨m₂, hm₂, hm₂0, hm₂L, hm₂_eq⟩ := hnot_ends Q₂ hu₂ hv₂ k₂ hk₂ h2_hit
  have hne : k₁ ≠ k₂ := by
    intro heq; subst heq
    exact hQ_disj m₁ hm₁ hm₁0 hm₁L m₂ hm₂ hm₂0 hm₂L (hm₁_eq.trans hm₂_eq.symm)
  by_contra hge
  have hk2_lt : k₂ < k₁ := by omega
  obtain ⟨r₂, c₂, hr₂1, _, _, _, hr₂c⟩ := hQ₂_int m₂ hm₂ hm₂0 hm₂L
  obtain ⟨r₂P, hr₂P⟩ := hP.in_col (List.getElem_mem (n := k₂) (by rw [SimpleGraph.Walk.length_support]; omega))
  have hc2_eq : (r₂, c₂) = (r₂P, c) := by
    by_contra hne'; exact Finset.disjoint_left.mp (W.cellV_disj rev r₂ c₂ r₂P c hne') (hm₂_eq ▸ hr₂c) hr₂P
  have hr2_eq : r₂P = r₂ := (Prod.mk.inj hc2_eq).1.symm
  rw [hr2_eq] at hr₂P
  -- Pick `P[k_t]` in `cellV (r_A + 1) c`; by `row_mono`, `k_t < k₂`, and `P[k_t] ∈ InStrictInner Cy₁.C`!
  obtain ⟨vt, hvt_P, hvt_cell⟩ := hP.hits_row W rev hq c ⟨r_A + 1, by omega⟩
  obtain ⟨kt, hkt, hkt_eq⟩ := List.mem_iff_getElem.mp hvt_P
  have hkt_le : kt ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hkt; omega
  have hkt_lt : kt < k₂ := by
    by_contra hle
    have hmono := hP.row_mono W rev hq c (by omega) hkt_le hr₂P (hkt_eq.symm ▸ hvt_cell)
    dsimp only at hmono; omega
  have hvt_in : Γ.InStrictInner Cy₁.C vt :=
    uArchCycle_topStrip_inStrictInner W rev r_A r_lo r_B hrA hrB c_L c_R hcLR U
      hQ₁_path hu₁ hv₁ hQ₁_int Cy₁ c hc1 hc2 vt hvt_cell
  -- Walk along `P[kt .. k₂]`: avoids `Cy₁.C`!
  set sl := walkSlice P kt k₂ (le_of_lt hkt_lt) hk₂
  have hsl_av : ∀ z ∈ sl.2.2.support, ¬ Γ.OnCycleVert Cy₁.C z := by
    intro z hz hon
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff P kt k₂ (le_of_lt hkt_lt) hk₂ z).mp hz
    rcases (Cy₁.hL_verts _).mp ((Cy₁.hC_on _).mp hon) with hQ | hP'
    · exact h1_min m hm (by omega) hQ
    · have hmT : P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.T.verts := by
        have h1 : ∀ {a b : ℕ} (wk : U.T.adj.Walk a b), a ∈ U.T.verts → ∀ x ∈ wk.support, x ∈ U.T.verts := by
          intro a b wk; induction wk with
          | nil => intro ha x hx; simp at hx; rwa [hx]
          | cons h _ ih =>
            intro ha x hx; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ha
            · exact ih (U.T.adj_verts _ _ h).2 x hx
        have hvT : v₁ ∈ U.T.verts := U.hT_verts ▸ Finset.mem_union_right _ (U.hTR_verts ▸ by
          rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v₁).mp hv₁ with ⟨r, h1', h2', h3'⟩
          exact (mem_colSegVertsV_iff W rev r_A r_B c_R v₁).mpr ⟨r, by omega, h2', h3'⟩)
        exact h1 Cy₁.P_T hvT _ hP'
      obtain ⟨rm, hrm⟩ := hP.in_col (List.getElem_mem (n := m) (by rw [SimpleGraph.Walk.length_support]; omega))
      have hmono := hP.row_mono W rev hq c hm1 hm (hkt_eq.symm ▸ hvt_cell) hrm
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hmT
      rcases hmT with (hL | hQ') | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev rm c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrm h'
      · obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ (List.mem_toFinset.mp hQ'))
        exact Finset.disjoint_left.mp (W.cellV_disj rev rm c ⟨r_A, by omega⟩ c'
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at hmono this; omega)) hrm h'
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev rm c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrm h'
  have hiff := Γ.inStrictInner_iff_of_walk_avoiding Cy₁.hC_real.1 sl.2.2 hsl_av
  have hfst : sl.1 = vt := (walkSlice_fst P kt k₂ (le_of_lt hkt_lt) hk₂).trans hkt_eq
  have hsnd : sl.2.1 = Q₂.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    (walkSlice_snd P kt k₂ (le_of_lt hkt_lt) hk₂).trans hm₂_eq.symm
  have hiff' : Γ.InStrictInner Cy₁.C vt ↔
      Γ.InStrictInner Cy₁.C (Q₂.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    simpa only [hfst, hsnd] using hiff
  exact hQ₂_not_in_C₁ m₂ hm₂ hm₂0 hm₂L (hiff'.mp hvt_in)

/-! ## Part 3: Modified Oriented Column & Unified Claims 11.5 / 11.6 -/

/-- Replacing `P[idx_0 .. idx_a]` (between the first and last hits of `P` on `U.Q_A`) by the subpath
of `U.Q_A` between `P[idx_0]` and `P[idx_a]` stays inside the single cell `cellV rev r_A c` and
yields an honest `W.IsOrientedColumnV rev hq c P̃` agreeing with `P` outside `[idx_0, idx_a]`! -/
public theorem modify_col_on_QA {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_B : ℕ) (hrA0 : 0 < r_A) (hrAB : r_A < r_B) (hrB : r_B < q)
    (c_L c_R : Fin q) (_hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P) :
    ∃ (idx_0 idx_a : ℕ) (_ : idx_0 ≤ idx_a) (_ : idx_a ≤ P.length)
      (P_mod : Γ.adj.Walk uP vP),
      W.IsOrientedColumnV rev (by omega) c P_mod ∧
      P.support[idx_0]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.Q_A.support ∧
      P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.Q_A.support ∧
      P.support[idx_0]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c ∧
      P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c ∧
      (∀ k (hk : k ≤ P.length), k < idx_0 →
        P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support) ∧
      (∀ k (hk : k ≤ P.length), idx_a < k →
        P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support) ∧
      (∀ e ∈ P_mod.edges,
        e ∈ (walkSlice P 0 idx_0 (Nat.zero_le _) (by omega)).2.2.edges ∨
        e ∈ U.Q_A.edges ∨
        e ∈ (walkSlice P idx_a P.length (by omega) le_rfl).2.2.edges) := by
  classical
  have hq : 0 < q := by omega
  -- Clean 3-line proof of `hP_hits_QA'` via `W.columnV_separates`!
  have hP_hits_QA' : ∃ x, x ∈ P.support ∧ x ∈ U.Q_A.support :=
    W.columnV_separates rev hq c P hP U.Q_A U.hxL_cell U.hxR_cell hc1 hc2 fun x hx => by
      obtain ⟨c', hc'⟩ := U.hJ_A.1.2.1 x (U.hQ_A_subJ x hx)
      exact ⟨⟨r_A, by omega⟩, c', hrA0, by dsimp only; omega, hc'⟩
  -- Pick `idx_0` = min index on `P` in `U.Q_A.support`, `idx_a` = max index on `P` in `U.Q_A.support`!
  let SQ := (Finset.range (P.length + 1)).filter fun k =>
    ∃ hk : k ≤ P.length, P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.Q_A.support
  have hSQ_ne : SQ.Nonempty := by
    obtain ⟨x, hxP, hxQ⟩ := hP_hits_QA'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxP
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [SimpleGraph.Walk.length_support] at hk; omega),
      by rw [SimpleGraph.Walk.length_support] at hk; omega, hxQ⟩⟩
  let idx_0 := SQ.min' hSQ_ne
  let idx_a := SQ.max' hSQ_ne
  have h0_mem := Finset.mem_filter.mp (Finset.min'_mem SQ hSQ_ne)
  have ha_mem := Finset.mem_filter.mp (Finset.max'_mem SQ hSQ_ne)
  obtain ⟨h0_le, h0_QA⟩ := h0_mem.2
  obtain ⟨ha_le, ha_QA⟩ := ha_mem.2
  have h0a : idx_0 ≤ idx_a := Finset.min'_le SQ idx_a (Finset.max'_mem SQ hSQ_ne)
  have hcell_of_PQA : ∀ k (hk : k ≤ P.length),
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.Q_A.support →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c := by
    intro k hk hQ
    obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem _)
    obtain ⟨cJ, hcJ⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ hQ)
    have heq : (rP, c) = (⟨r_A, by omega⟩, cJ) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrP hcJ
    have hr : rP = ⟨r_A, by omega⟩ := (Prod.mk.inj heq).1
    rwa [hr] at hrP
  have h0_cell := hcell_of_PQA idx_0 h0_le h0_QA
  have ha_cell := hcell_of_PQA idx_a ha_le ha_QA
  have hnot_before : ∀ k (hk : k ≤ P.length), k < idx_0 →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support := by
    intro k hk hlt hmem
    have := Finset.min'_le SQ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hmem⟩); omega
  have hnot_after : ∀ k (hk : k ≤ P.length), idx_a < k →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support := by
    intro k hk hgt hmem
    have := Finset.le_max' SQ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hmem⟩); omega
  -- Build `Q_mid` along `U.Q_A` (or `U.Q_A.reverse`) between `P[idx_0]` and `P[idx_a]`:
  set x_0 := P.support[idx_0]'(by rw [SimpleGraph.Walk.length_support]; omega)
  set x_a := P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)
  obtain ⟨j0, hj0, hj0_eq⟩ := List.mem_iff_getElem.mp h0_QA
  obtain ⟨ja, hja, hja_eq⟩ := List.mem_iff_getElem.mp ha_QA
  have hj0_le : j0 ≤ U.Q_A.length := by rw [SimpleGraph.Walk.length_support] at hj0; omega
  have hja_le : ja ≤ U.Q_A.length := by rw [SimpleGraph.Walk.length_support] at hja; omega
  have hex_Qmid : ∃ Q_mid : Γ.adj.Walk x_0 x_a,
      Q_mid.IsPath ∧
      (∀ x ∈ Q_mid.support, x ∈ U.Q_A.support ∧ x ∈ W.cellV rev ⟨r_A, by omega⟩ c) ∧
      (∀ e ∈ Q_mid.edges, e ∈ U.Q_A.edges) := by
    by_cases hle : j0 ≤ ja
    · set sl := walkSlice U.Q_A j0 ja hle hja_le
      refine ⟨sl.2.2.copy ((walkSlice_fst U.Q_A j0 ja hle hja_le).trans hj0_eq)
          ((walkSlice_snd U.Q_A j0 ja hle hja_le).trans hja_eq),
        SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy] using (walkSlice_isPath U.Q_A j0 ja hle hja_le U.hQ_A_path).support_nodup),
        fun x hx => ?_, fun e he => ?_⟩
      · rw [SimpleGraph.Walk.support_copy] at hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff U.Q_A j0 ja hle hja_le x).mp hx
        obtain ⟨ck, hck⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ (List.getElem_mem _))
        have h1 := U.hQ_A_mono j0 k hk1 hk c ck (hj0_eq.symm ▸ h0_cell) hck
        have h2 := U.hQ_A_mono k ja hk2 hja_le ck c hck (hja_eq.symm ▸ ha_cell)
        have hck_eq : ck = c := Fin.ext (by omega)
        exact ⟨List.getElem_mem _, hck_eq ▸ hck⟩
      · rw [SimpleGraph.Walk.edges_copy] at he
        exact walkSlice_edges_subset U.Q_A j0 ja hle hja_le e he
    · set sl := walkSlice U.Q_A ja j0 (by omega) hj0_le
      refine ⟨sl.2.2.reverse.copy ((walkSlice_snd U.Q_A ja j0 (by omega) hj0_le).trans hj0_eq)
          ((walkSlice_fst U.Q_A ja j0 (by omega) hj0_le).trans hja_eq),
        SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using
          (walkSlice_isPath U.Q_A ja j0 (by omega) hj0_le U.hQ_A_path).support_nodup),
        fun x hx => ?_, fun e he => ?_⟩
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff U.Q_A ja j0 (by omega) hj0_le x).mp hx
        obtain ⟨ck, hck⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ (List.getElem_mem _))
        have h1 := U.hQ_A_mono ja k hk1 hk c ck (hja_eq.symm ▸ ha_cell) hck
        have h2 := U.hQ_A_mono k j0 hk2 hj0_le ck c hck (hj0_eq.symm ▸ h0_cell)
        have hck_eq : ck = c := Fin.ext (by omega)
        exact ⟨List.getElem_mem _, hck_eq ▸ hck⟩
      · rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact walkSlice_edges_subset U.Q_A ja j0 (by omega) hj0_le e he
  obtain ⟨Q_mid, hQm_path, hQm_supp, hQm_edges⟩ := hex_Qmid
  let P1 : Γ.adj.Walk uP x_0 := (walkSlice P 0 idx_0 (Nat.zero_le _) h0_le).2.2.copy
    ((walkSlice_fst P 0 idx_0 (Nat.zero_le _) h0_le).trans (walk_support_zero P))
    (walkSlice_snd P 0 idx_0 (Nat.zero_le _) h0_le)
  let P2 : Γ.adj.Walk x_a vP := (walkSlice P idx_a P.length ha_le le_rfl).2.2.copy
    (walkSlice_fst P idx_a P.length ha_le le_rfl)
    ((walkSlice_snd P idx_a P.length ha_le le_rfl).trans (walk_support_last P))
  let P_mod : Γ.adj.Walk uP vP := (P1.append Q_mid).append P2
  have hP1_path : P1.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [P1, SimpleGraph.Walk.support_copy] using (walkSlice_isPath P 0 idx_0 (Nat.zero_le _) h0_le hP.isPath).support_nodup)
  have hP2_path : P2.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [P2, SimpleGraph.Walk.support_copy] using (walkSlice_isPath P idx_a P.length ha_le le_rfl hP.isPath).support_nodup)
  have hP1_Qmid : ∀ x, x ∈ P1.support → x ∈ Q_mid.support → x = x_0 := by
    intro x hx1 hx2
    rw [SimpleGraph.Walk.support_copy] at hx1
    obtain ⟨k, hk, _, hk0, rfl⟩ := (mem_walkSlice_support_iff P 0 idx_0 (Nat.zero_le _) h0_le x).mp hx1
    by_cases hlt : k < idx_0
    · exact absurd (hQm_supp _ hx2).1 (hnot_before k hk hlt)
    · have hk_eq : k = idx_0 := by omega
      simp only [hk_eq, x_0]
  have h12_path : (P1.append Q_mid).IsPath := isPath_append_of_inter_eq P1 Q_mid hP1_path hQm_path hP1_Qmid
  have hPmod_path : P_mod.IsPath := isPath_append_of_inter_eq (P1.append Q_mid) P2 h12_path hP2_path fun x hx1 hx2 => by
    rw [SimpleGraph.Walk.support_copy] at hx2
    obtain ⟨k, hk, hka, _, rfl⟩ := (mem_walkSlice_support_iff P idx_a P.length ha_le le_rfl x).mp hx2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with h1 | hQ
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k', hk', _, hk'0, heq⟩ := (mem_walkSlice_support_iff P 0 idx_0 (Nat.zero_le _) h0_le _).mp h1
      have hinj := List.nodup_iff_injective_getElem.mp hP.isPath.support_nodup
      have hkk' : k' = k := Fin.mk.inj (hinj (a₁ := ⟨k', by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq)
      have hk_eq : k = idx_a := by omega
      simp only [hk_eq, x_a]
    · by_cases hgt : idx_a < k
      · exact absurd (hQm_supp _ hQ).1 (hnot_after k hk hgt)
      · have hk_eq : k = idx_a := by omega
        simp only [hk_eq, x_a]
  -- Every vertex of `P_mod` lies in col `c`!
  have hPmod_col : ∀ x ∈ P_mod.support, ∃ r : Fin q, x ∈ W.cellV rev r c := by
    intro x hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h12 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with h1 | hQ
      · rw [SimpleGraph.Walk.support_copy] at h1
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff P 0 idx_0 (Nat.zero_le _) h0_le x).mp h1
        exact hP.in_col (List.getElem_mem _)
      · exact ⟨⟨r_A, by omega⟩, (hQm_supp x hQ).2⟩
    · rw [SimpleGraph.Walk.support_copy] at h2
      obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff P idx_a P.length ha_le le_rfl x).mp h2
      exact hP.in_col (List.getElem_mem _)
  -- Inter-row edges of `P_mod` are IDENTICAL to inter-row edges of `P`!
  have hPmod_edges_sub : ∀ e ∈ P_mod.edges,
      e ∈ (walkSlice P 0 idx_0 (Nat.zero_le _) h0_le).2.2.edges ∨
      e ∈ U.Q_A.edges ∨
      e ∈ (walkSlice P idx_a P.length ha_le le_rfl).2.2.edges := by
    intro e he
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append, List.mem_append] at he
    rcases he with (h1 | hQ) | h2
    · exact Or.inl (by simpa [P1, SimpleGraph.Walk.edges_copy] using h1)
    · exact Or.inr (Or.inl (hQm_edges e hQ))
    · exact Or.inr (Or.inr (by simpa [P2, SimpleGraph.Walk.edges_copy] using h2))
  have hinter_eq : ∀ (r₁ r₂ : Fin q), r₁ ≠ r₂ → ∀ (e : Sym2 ℕ),
      (∃ a b, e = s(a, b) ∧ a ∈ W.cell r₁ c ∧ b ∈ W.cell r₂ c) →
      (e ∈ P_mod.edges ↔ e ∈ P.edges) := by
    rintro r₁ r₂ hne _ ⟨a, b, rfl, ha_c, hb_c⟩
    have ha_cV : a ∈ W.cellV rev (flipRow q rev r₁) c := by simpa [cellV, flipRow_invol] using ha_c
    have hb_cV : b ∈ W.cellV rev (flipRow q rev r₂) c := by simpa [cellV, flipRow_invol] using hb_c
    have hneV : (flipRow q rev r₁).1 ≠ (flipRow q rev r₂).1 := fun h =>
      hne (flipRow_inj q rev (Fin.ext h))
    constructor
    · intro he
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with (h1 | hQm) | h2
      · exact walkSlice_edges_subset P 0 idx_0 (Nat.zero_le _) h0_le _ (by simpa [P1, SimpleGraph.Walk.edges_copy] using h1)
      · exfalso
        have ha_Qm := (hQm_supp a (Q_mid.fst_mem_support_of_mem_edges hQm)).2
        have hb_Qm := (hQm_supp b (Q_mid.snd_mem_support_of_mem_edges hQm)).2
        have h1 : flipRow q rev r₁ = ⟨r_A, by omega⟩ := by
          by_contra h; exact Finset.disjoint_left.mp (W.cellV_disj rev _ c _ c (fun h' => h (Prod.mk.inj h').1)) ha_cV ha_Qm
        have h2 : flipRow q rev r₂ = ⟨r_A, by omega⟩ := by
          by_contra h; exact Finset.disjoint_left.mp (W.cellV_disj rev _ c _ c (fun h' => h (Prod.mk.inj h').1)) hb_cV hb_Qm
        exact hneV (by rw [h1, h2])
      · exact walkSlice_edges_subset P idx_a P.length ha_le le_rfl _ (by simpa [P2, SimpleGraph.Walk.edges_copy] using h2)
    · intro he
      obtain ⟨m, hm, hmeq⟩ := (walk_mem_edges_iff P _).mp he
      have hm_not_mid : ¬ (idx_0 ≤ m ∧ m + 1 ≤ idx_a) := by
        rintro ⟨hm1, hm2⟩
        obtain ⟨rm, hrm⟩ := hP.in_col (List.getElem_mem (n := m) (by rw [SimpleGraph.Walk.length_support]; omega))
        obtain ⟨rm1, hrm1⟩ := hP.in_col (List.getElem_mem (n := m + 1) (by rw [SimpleGraph.Walk.length_support]; omega))
        have h1 := hP.row_mono W rev hq c hm1 (by omega) h0_cell hrm
        have h2 := hP.row_mono W rev hq c (by omega) ha_le hrm ha_cell
        have h3 := hP.row_mono W rev hq c (by omega) (by omega) h0_cell hrm1
        have h4 := hP.row_mono W rev hq c hm2 ha_le hrm1 ha_cell
        have hreq : rm = rm1 := Fin.ext (by dsimp only at h1 h2 h3 h4; omega)
        rw [hreq] at hrm
        rcases Sym2.eq_iff.mp hmeq with ⟨ha_m, hb_m⟩ | ⟨ha_m, hb_m⟩
        · have e1 : flipRow q rev r₁ = rm1 := by
            by_contra h; exact Finset.disjoint_left.mp (W.cellV_disj rev _ c _ c (fun h' => h (Prod.mk.inj h').1)) ha_cV (ha_m ▸ hrm)
          have e2 : flipRow q rev r₂ = rm1 := by
            by_contra h; exact Finset.disjoint_left.mp (W.cellV_disj rev _ c _ c (fun h' => h (Prod.mk.inj h').1)) hb_cV (hb_m ▸ hrm1)
          exact hneV (by rw [e1, e2])
        · have e1 : flipRow q rev r₁ = rm1 := by
            by_contra h; exact Finset.disjoint_left.mp (W.cellV_disj rev _ c _ c (fun h' => h (Prod.mk.inj h').1)) ha_cV (ha_m ▸ hrm1)
          have e2 : flipRow q rev r₂ = rm1 := by
            by_contra h; exact Finset.disjoint_left.mp (W.cellV_disj rev _ c _ c (fun h' => h (Prod.mk.inj h').1)) hb_cV (hb_m ▸ hrm)
          exact hneV (by rw [e1, e2])
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append, List.mem_append]
      by_cases hlt : m < idx_0
      · left; left
        rw [show P1.edges = (walkSlice P 0 idx_0 (Nat.zero_le _) h0_le).2.2.edges by simp [P1, SimpleGraph.Walk.edges_copy]]
        exact (walkSlice_edges_iff P 0 idx_0 (Nat.zero_le _) h0_le _).mpr ⟨m, hm, Nat.zero_le _, hlt, hmeq⟩
      · right
        rw [show P2.edges = (walkSlice P idx_a P.length ha_le le_rfl).2.2.edges by simp [P2, SimpleGraph.Walk.edges_copy]]
        exact (walkSlice_edges_iff P idx_a P.length ha_le le_rfl _).mpr ⟨m, hm, by omega, hm, hmeq⟩
  -- Cleanly prove `W.IsOrientedColumnV rev hq c P_mod`:
  have hPmod_orient : W.IsOrientedColumnV rev hq c P_mod := by
    cases rev
    · refine ⟨⟨hPmod_path, fun x hx => hPmod_col x hx, fun i hi => ?_⟩, hP.2.1, hP.2.2⟩
      obtain ⟨e, ⟨heP, a, b, heq, ha_c, hb_c⟩, huniq⟩ := hP.1.2.2 i hi
      have hne_r : (⟨i, by omega⟩ : Fin q) ≠ ⟨i + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      refine ⟨e, ⟨(hinter_eq ⟨i, by omega⟩ ⟨i + 1, hi⟩ hne_r e ⟨a, b, heq, ha_c, hb_c⟩).mpr heP, a, b, heq, ha_c, hb_c⟩, ?_⟩
      rintro e' ⟨he', a', b', heq', ha', hb'⟩
      exact huniq e' ⟨(hinter_eq ⟨i, by omega⟩ ⟨i + 1, hi⟩ hne_r e' ⟨a', b', heq', ha', hb'⟩).mp he', a', b', heq', ha', hb'⟩
    · refine ⟨⟨hPmod_path.reverse, fun x hx => ?_, fun i hi => ?_⟩, hP.2.1, hP.2.2⟩
      · obtain ⟨r, hr⟩ := hPmod_col x (by simpa [SimpleGraph.Walk.support_reverse] using hx)
        exact ⟨flipRow q true r, hr⟩
      · obtain ⟨e, ⟨heP, a, b, heq, ha_c, hb_c⟩, huniq⟩ := hP.1.2.2 i hi
        have hne_r : (⟨i, by omega⟩ : Fin q) ≠ ⟨i + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have heP' : e ∈ P.edges := by simpa [SimpleGraph.Walk.edges_reverse] using heP
        refine ⟨e, ⟨by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact (hinter_eq ⟨i, by omega⟩ ⟨i + 1, hi⟩ hne_r e ⟨a, b, heq, ha_c, hb_c⟩).mpr heP', a, b, heq, ha_c, hb_c⟩, ?_⟩
        rintro e' ⟨he', a', b', heq', ha', hb'⟩
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'
        have heP'' : e' ∈ P.reverse.edges := by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
          exact (hinter_eq ⟨i, by omega⟩ ⟨i + 1, hi⟩ hne_r e' ⟨a', b', heq', ha', hb'⟩).mp he'
        exact huniq e' ⟨heP'', a', b', heq', ha', hb'⟩
  exact ⟨idx_0, idx_a, h0a, ha_le, P_mod, hPmod_orient, h0_QA, ha_QA, h0_cell, ha_cell,
    hnot_before, hnot_after, hPmod_edges_sub⟩


end Workspace

end MinorDecomp
