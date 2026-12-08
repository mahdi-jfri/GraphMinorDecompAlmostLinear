module

public import MinorDecomp.Flpsz.CrossingGrid
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Direct 4-Wall Concentric-Cycle Engine (`FourWall.lean`)

This file implements the direct 4-wall concentric-cycle bypass used in `[FLPSZ, Lemma 11.3]`
(preserving all paper constants, including `β = 12 * (r + 2)` and `d₁ - d₂ - 1 > 2 * β`, while
avoiding the external planar grid theorem `[RST94, (6.2)]` which is not in `GraphMinor`):

* **`PlaneGraph.split_realCycle_by_chord`**: splitting any simple vertex cycle `L` (lifted to a
  real flag cycle `M`) by a simple real interior chord `γ` between `L[idx₁]` and `L[idx₂]` into
  two simple real cycles `C₁, C₂` whose `InsideFlag` sets partition `InsideFlag M` into two
  strictly smaller disjoint pieces.
* **`exists_minimal_connecting_subpath`**: extracting a minimal simple subpath connecting two
  disjoint vertex sets with internal vertices avoiding both.
* **`Workspace.exists_column_chord_split`**: lifting any `c`-oriented column `P` to an interior
  chord `γ_P` of the ambient collar cycle `C_amb` and splitting `C_amb` into `LeftC` (enclosing
  all interior rows in columns `< c`) and `RightC` (enclosing all interior rows in columns `> c`).
* **`Workspace.exists_column_strip_cycle`**: cutting `C_amb` by two oriented columns `P_L` and
  `P_R` (`c_L + 1 < c_R`) to obtain the strip cycle `D` enclosing all interior rows in columns
  `(c_L, c_R)`.
* **`exists_concentric_cycles_of_crossing_paths`**: given `2 * r + 4` alternate oriented columns
  `P_0, …, P_{2r+3}` and `2 * r + 3` pairwise vertex-disjoint crossing paths `Q_0, …, Q_{2r+2}` in
  vacant rows `[r_lo, r_hi]`, produces a vertex `v* ∈ ⋃_a V(Q_a)` in column `j_{r+1} + 1` (hence
  avoiding all alternate columns) and `r + 1` concentric real cycles `C₀, …, C_r` in the crossing
  grid with `v* ∈ InStrictInner C₀`.
-/

namespace MinorDecomp

/-! ## Part 1: Vertex-list chord splitting (`PlaneGraph.split_realCycle_by_chord`) -/

/-- Predicate expressing that a list of vertices `L : List ℕ` forms a simple cycle in `Γ.adj` of
length at least `3`. -/
@[expose] public def PlaneGraph.IsVertexCycle (Γ : PlaneGraph) (L : List ℕ) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
  ∀ (i : ℕ) (hi : i < L.length),
    Γ.adj.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))

/-- Unordered edge set of a vertex cycle `L`. -/
@[expose] public def PlaneGraph.vCycleHasEdge (L : List ℕ) (e : Sym2 ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length),
    e = s(L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))

/-- Flag `z` belongs to a real edge whose unordered endpoints are `s(u, v)`. -/
@[expose] public def PlaneGraph.flagOfEdge (Γ : PlaneGraph) (e : Sym2 ℕ) (z : Fin Γ.map.F) : Prop :=
  Γ.map.real z = true ∧ ∃ u v, Γ.map.lab z = some u ∧ Γ.map.lab (Γ.map.t0 z) = some v ∧ e = s(u, v)

namespace PlaneGraph

/-- In a simple `PlaneGraph`, if `C` is lifted from a vertex cycle `L` via `realCycle_of_cycleVerts`,
then `OnCycle C z` holds iff `z` is a real flag whose endpoint pair is a cyclic edge of `L`. -/
public theorem onCycle_iff_vCycleHasEdge (Γ : PlaneGraph) {L : List ℕ} {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) (hClen : C.length = L.length)
    (hClab : ∀ (i : ℕ) (hi : i < L.length),
      Γ.map.lab (C[i]'(hClen.symm ▸ hi)) = some (L[i]'hi))
    (z : Fin Γ.map.F) :
    Γ.map.toMap.OnCycle C z ↔ ∃ e, vCycleHasEdge L e ∧ Γ.flagOfEdge e z := by
  have hM := Γ.map_valid.1.1
  -- Label of `t0 (C[i])` equals `some L[(i + 1) % L.length]`.
  have hCt0 : ∀ (i : ℕ) (hi : i < L.length),
      Γ.map.lab (Γ.map.t0 (C[i]'(hClen.symm ▸ hi))) =
        some (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hnext := hC.1.2.2.2 ⟨i, hClen.symm ▸ hi⟩
    have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hnext
    have hidx : C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1) =
        C[(i + 1) % L.length]'(hClen.symm ▸ Nat.mod_lt _ (by omega)) := by
      congr 1; simp [hClen]
    exact hlab_eq.trans (by rw [hidx]; exact hClab ((i + 1) % L.length) (Nat.mod_lt _ (by omega)))
  constructor
  · rintro ⟨c, hc, hse⟩
    rcases List.mem_iff_getElem.mp hc with ⟨i, hiC, rfl⟩
    have hiL : i < L.length := hClen ▸ hiC
    have hreal_c : Γ.map.real (C[i]'hiC) = true := hC.2 _ (List.getElem_mem hiC)
    have hc_lab : Γ.map.lab (C[i]'hiC) = some (L[i]'hiL) := hClab i hiL
    have hc_t0 : Γ.map.lab (Γ.map.t0 (C[i]'hiC)) = some (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) :=
      hCt0 i hiL
    refine ⟨s(L[i]'hiL, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))), ⟨i, hiL, rfl⟩, ?_⟩
    rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
    · exact ⟨hreal_c, _, _, hc_lab, hc_t0, rfl⟩
    · refine ⟨(Γ.map_valid.2.1 _).1.trans hreal_c, _, _, hc_t0, ?_, Sym2.eq_swap⟩
      rw [hM.t0_t0]; exact hc_lab
    · refine ⟨(Γ.map_valid.2.1 _).2.trans hreal_c, _, _, ?_, ?_, rfl⟩
      · exact (Γ.map_valid.1.2.1 _).2.trans hc_lab
      · rw [hM.t0_t2]; exact (Γ.map_valid.1.2.1 _).2.trans hc_t0
    · refine ⟨((Γ.map_valid.2.1 _).1.trans ((Γ.map_valid.2.1 _).2.trans hreal_c)), _, _, ?_, ?_, Sym2.eq_swap⟩
      · rw [hM.t0_t2]; exact (Γ.map_valid.1.2.1 _).2.trans hc_t0
      · rw [hM.t0_t0]; exact (Γ.map_valid.1.2.1 _).2.trans hc_lab
  · rintro ⟨e, ⟨i, hiL, rfl⟩, hreal_z, u, v, hu, hv, huv_eq⟩
    have hiC : i < C.length := hClen.symm ▸ hiL
    have hreal_c : Γ.map.real (C[i]'hiC) = true := hC.2 _ (List.getElem_mem hiC)
    have hpair : s(Γ.map.lab (C[i]'hiC), Γ.map.lab (Γ.map.t0 (C[i]'hiC))) =
        s(Γ.map.lab z, Γ.map.lab (Γ.map.t0 z)) := by
      rw [hClab i hiL, hCt0 i hiL, hu, hv, Sym2.eq_iff]
      rw [Sym2.eq_iff] at huv_eq
      rcases huv_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨congrArg some h1, congrArg some h2⟩
      · right; exact ⟨congrArg some h1, congrArg some h2⟩
    exact ⟨C[i]'hiC, List.getElem_mem hiC, Γ.map_valid.2.2.2 _ _ hreal_c hreal_z hpair⟩

/-- Any vertex `v ∈ Γ.verts` that is NOT in `InClosedInner C` has every incident flag on the
`outerFace` side of `C` (`¬ InsideFlag C z`). -/
public theorem not_insideFlag_of_not_inClosedInner (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    {v : ℕ} (hnot : ¬ Γ.InClosedInner C v) {z : Fin Γ.map.F} (hz : Γ.map.lab z = some v) :
    ¬ Γ.InsideFlag C z := by
  intro hin
  exact hnot (Or.inr ⟨⟨z, hz⟩, fun hon => hnot (Or.inl hon), z, hz, hin⟩)

/-- Every real edge with at least one endpoint in `InStrictInner C` has all its flags in
`InsideFlag C` and not `OnCycle C`. -/
public theorem insideFlag_of_endpoint_inStrictInner (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {u v : ℕ} (hu : Γ.InStrictInner C u)
    {z : Fin Γ.map.F} (_hreal : Γ.map.real z = true)
    (hz : (Γ.map.lab z = some u ∧ Γ.map.lab (Γ.map.t0 z) = some v) ∨
          (Γ.map.lab z = some v ∧ Γ.map.lab (Γ.map.t0 z) = some u)) :
    ¬ Γ.map.toMap.OnCycle C z ∧ Γ.InsideFlag C z := by
  have hM := Γ.map_valid.1.1
  have hnotC : ¬ Γ.map.toMap.OnCycle C z := by
    intro hon
    rcases hz with ⟨hzu, _⟩ | ⟨_, htz⟩
    · exact hu.2.1 (Γ.onCycleVert_of_onCycle hC hon hzu)
    · have hon' : Γ.map.toMap.OnCycle C (Γ.map.t0 z) := by
        rcases hon with ⟨c, hc, hse⟩
        exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t0 z)⟩
      exact hu.2.1 (Γ.onCycleVert_of_onCycle hC hon' htz)
  have hin : Γ.InsideFlag C z := by
    rcases hz with ⟨hzu, _⟩ | ⟨_, htz⟩
    · exact fun hsf => Γ.inStrictInner_forall hC hu hzu hsf
    · intro hsf
      have hsf0 : Γ.map.toMap.SameFaceSide C Γ.outerFace (Γ.map.t0 z) :=
        Relation.EqvGen.trans _ _ _ hsf (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      exact Γ.inStrictInner_forall hC hu htz hsf0
  exact ⟨hnotC, hin⟩

/-- Helper: cyclic edges of a list formed by concatenating two simple paths `p₁ : Walk a b` and
`p₂ : Walk b a` that meet only at `a` and `b` (with total length `≥ 3`). -/
private theorem isVertexCycle_of_two_paths {Γ : PlaneGraph} {a b : ℕ}
    (p₁ : Γ.adj.Walk a b) (p₂ : Γ.adj.Walk b a)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hne : a ≠ b)
    (hdisj : ∀ x ∈ p₁.support.tail.dropLast, x ∉ p₂.support)
    (hlen3 : 3 ≤ p₁.length + p₂.length) :
    let L := p₁.support.dropLast ++ p₂.support.dropLast
    Γ.IsVertexCycle L ∧
    (∀ v, v ∈ L ↔ v ∈ p₁.support ∨ v ∈ p₂.support) ∧
    (∀ e, vCycleHasEdge L e ↔ e ∈ p₁.edges ∨ e ∈ p₂.edges) := by
  -- Helper: `w.support.dropLast` has length `w.length`, `getElem i` = `w.support[i]`.
  have hdl_len : ∀ {u v : ℕ} (w : Γ.adj.Walk u v), w.support.dropLast.length = w.length := by
    intro u v w; rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hdl_get : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (i : ℕ) (hi : i < w.length),
      w.support.dropLast[i]'(by rw [hdl_len]; exact hi) =
        w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro u v w i hi
    exact List.getElem_dropLast (by rw [hdl_len]; exact hi)
  have h0_get : ∀ {u v : ℕ} (w : Γ.adj.Walk u v),
      w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
    intro u v w; cases w <;> rfl
  have hlast_get : ∀ {u v : ℕ} (w : Γ.adj.Walk u v),
      w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
    intro u v w
    have h := SimpleGraph.Walk.getLast_support w
    rw [List.getLast_eq_getElem] at h
    simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using h
  have hstep_adj : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (i : ℕ) (hi : i < w.length),
      Γ.adj.Adj (w.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))
                (w.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro u v w
    induction w with
    | nil => intro i hi; simp at hi
    | @cons x y z hxy rest ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h0_get rest]; exact hxy
      | succ i' =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
        exact ih i' (by simp at hi; omega)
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
  have hLlen : L.length = p₁.length + p₂.length := by
    simp [L, hdl_len]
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
          exact (hvb.trans h0.symm) ▸ List.getElem_mem (l := p₂.support.dropLast) (n := 0) (by rw [hdl_len]; omega)
      · have hcat := List.dropLast_append_getLast p₂.support_ne_nil
        rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at h2
        rcases h2 with h2' | hva
        · exact Or.inr h2'
        · left
          have h0 : p₁.support.dropLast[0]'(by rw [hdl_len]; omega) = a := by
            rw [hdl_get p₁ 0 (by omega), h0_get p₁]
          exact (hva.trans h0.symm) ▸ List.getElem_mem (l := p₁.support.dropLast) (n := 0) (by rw [hdl_len]; omega)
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
        have heq1 : i + 1 = p₁.length := by omega
        have heq0 : i + 1 - p₁.length = 0 := by omega
        have hlhs : p₂.support[i + 1 - p₁.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
          simpa only [heq0] using h0_get p₂
        have hrhs : p₁.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
          simpa only [heq1] using hlast_get p₁
        exact hlhs.trans hrhs.symm
    · right
      refine ⟨by omega, by rw [hget_L i hi, dite_eq_right_of_eq_false (eq_false h1)], ?_⟩
      by_cases hlast : i + 1 < L.length
      · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlast
        have hget1 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlast := by
          congr 1
        rw [hget1, hget_L (i + 1) hlast, dite_eq_right_of_eq_false (eq_false (by omega))]
        congr 1; omega
      · have hmod : (i + 1) % L.length = 0 := by
          have : i + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        have hget1 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
          congr 1
        rw [hget1, hget_L 0 (by omega), dite_eq_left_of_eq_true (eq_true (by omega)), h0_get p₁]
        have heq2 : i - p₁.length + 1 = p₂.length := by omega
        have hrhs : p₂.support[i - p₁.length + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = a := by
          simpa only [heq2] using hlast_get p₂
        exact hrhs.symm
  refine ⟨⟨by omega, hL_nodup, fun i hi => ?_⟩, hmem_L, fun e => ?_⟩
  · rcases hnext_L i hi with ⟨h1, hL0, hL1⟩ | ⟨h2, hL0, hL1⟩
    · rw [hL0, hL1]; exact hstep_adj p₁ i h1
    · rw [hL0, hL1]; exact hstep_adj p₂ (i - p₁.length) (by omega)
  · rw [vCycleHasEdge, hedge_iff p₁, hedge_iff p₂]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hnext_L i hi with ⟨h1, hL0, hL1⟩ | ⟨h2, hL0, hL1⟩
      · left; exact ⟨i, h1, by rw [hL0, hL1]⟩
      · right; exact ⟨i - p₁.length, by omega, by rw [hL0, hL1]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨i, by omega, ?_⟩
        rcases hnext_L i (by omega) with ⟨_, hL0, hL1⟩ | ⟨h2, _, _⟩
        · rw [hL0, hL1]
        · omega
      · refine ⟨p₁.length + j, by omega, ?_⟩
        rcases hnext_L (p₁.length + j) (by omega) with ⟨h1, _, _⟩ | ⟨_, hL0, hL1⟩
        · omega
        · rw [hL0, hL1]
          have hs : p₁.length + j - p₁.length = j := by omega
          simp only [hs]

/-- Extract a walk along a vertex cycle `L` from index `a` forward `d` steps (`d < L.length`). -/
private theorem vCycle_arc_walk {Γ : PlaneGraph} {L : List ℕ} (hL : Γ.IsVertexCycle L)
    (a d : ℕ) (ha : a < L.length) (hd : d < L.length) :
    ∃ p : Γ.adj.Walk (L[a]'ha) (L[(a + d) % L.length]'(Nat.mod_lt _ (by omega))),
      ∃ hp : p.length = d, p.IsPath ∧
      (∀ (k : ℕ) (hk : k ≤ d),
        p.support[k]'(by rw [SimpleGraph.Walk.length_support, hp]; omega) =
          L[(a + k) % L.length]'(Nat.mod_lt _ (by omega))) ∧
      (∀ e, e ∈ p.edges ↔ ∃ k, k < d ∧
        e = s(L[(a + k) % L.length]'(Nat.mod_lt _ (by omega)),
              L[(a + k + 1) % L.length]'(Nat.mod_lt _ (by omega)))) := by
  have hlen_pos : 0 < L.length := by have := hL.1; omega
  have hbuild : ∀ (m : ℕ) (hm : m < L.length),
      ∃ p : Γ.adj.Walk (L[a]'ha) (L[(a + m) % L.length]'(Nat.mod_lt _ hlen_pos)),
        ∃ hp : p.length = m,
          (∀ (k : ℕ) (hk : k ≤ m),
            p.support[k]'(by rw [SimpleGraph.Walk.length_support, hp]; omega) =
              L[(a + k) % L.length]'(Nat.mod_lt _ hlen_pos)) ∧
          (∀ e, e ∈ p.edges ↔ ∃ k, k < m ∧
            e = s(L[(a + k) % L.length]'(Nat.mod_lt _ hlen_pos),
                  L[(a + k + 1) % L.length]'(Nat.mod_lt _ hlen_pos))) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (a + 0) % L.length = a := by simp [Nat.mod_eq_of_lt ha]
      have hget : L[(a + 0) % L.length]'(Nat.mod_lt _ hlen_pos) = L[a]'ha := by congr 1
      refine ⟨SimpleGraph.Walk.nil.copy rfl hget.symm, by simp, fun k hk => ?_, fun e => ?_⟩
      · have hk0 : k = 0 := by omega
        subst hk0; simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.getElem_cons_zero]; exact hget.symm
      · simp
    | succ m ih =>
      intro hm
      obtain ⟨p, hplen, hpsupp, hpedges⟩ := ih (by omega)
      have hadj := hL.2.2 ((a + m) % L.length) (Nat.mod_lt _ hlen_pos)
      have hidx : L[((a + m) % L.length + 1) % L.length]'(Nat.mod_lt _ hlen_pos) =
          L[(a + (m + 1)) % L.length]'(Nat.mod_lt _ hlen_pos) := by
        congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hidx] at hadj
      let q : Γ.adj.Walk (L[a]'ha) (L[(a + (m + 1)) % L.length]'(Nat.mod_lt _ hlen_pos)) :=
        p.append (SimpleGraph.Walk.cons hadj .nil)
      have hqlen : q.length = m + 1 := by simp [q, hplen]
      refine ⟨q, hqlen, fun k hk => ?_, fun e => ?_⟩
      · have hqsupp : q.support = p.support ++ [L[(a + (m + 1)) % L.length]'(Nat.mod_lt _ hlen_pos)] := by
          simp [q, SimpleGraph.Walk.support_append]
        have hlen_p : p.support.length = m + 1 := by rw [SimpleGraph.Walk.length_support, hplen]
        by_cases hkm : k ≤ m
        · have hget_q : q.support[k]'(by rw [SimpleGraph.Walk.length_support, hqlen]; omega) =
              (p.support ++ [L[(a + (m + 1)) % L.length]'(Nat.mod_lt _ hlen_pos)])[k]'(by simp [hlen_p]; omega) := by
            congr 1
          rw [hget_q, List.getElem_append_left (by omega)]
          exact hpsupp k hkm
        · have hkm' : k = m + 1 := by omega
          subst hkm'
          have hget_q : q.support[m + 1]'(by rw [SimpleGraph.Walk.length_support, hqlen]; omega) =
              (p.support ++ [L[(a + (m + 1)) % L.length]'(Nat.mod_lt _ hlen_pos)])[m + 1]'(by simp [hlen_p]) := by
            congr 1
          rw [hget_q, List.getElem_append_right (by omega)]
          simp [hlen_p]
      · simp only [q, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton, hpedges]
        constructor
        · rintro (⟨k, hk, rfl⟩ | rfl)
          · exact ⟨k, by omega, rfl⟩
          · exact ⟨m, by omega, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          by_cases hkm : k < m
          · exact Or.inl ⟨k, hkm, rfl⟩
          · have : k = m := by omega
            subst this; exact Or.inr rfl
  obtain ⟨p, hplen, hpsupp, hpedges⟩ := hbuild d hd
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro i j hij
    have hslen : p.support.length = d + 1 := by rw [SimpleGraph.Walk.length_support, hplen]
    have hi : i.1 ≤ d := by have := i.2; omega
    have hj : j.1 ≤ d := by have := j.2; omega
    dsimp only at hij
    have hsi := hpsupp i.1 hi
    have hsj := hpsupp j.1 hj
    have hij' : L[(a + i.1) % L.length]'(Nat.mod_lt _ hlen_pos) =
        L[(a + j.1) % L.length]'(Nat.mod_lt _ hlen_pos) := hsi.symm.trans (hij.trans hsj)
    have hnd := List.nodup_iff_injective_getElem.mp hL.2.1
    have hmod_eq : (a + i.1) % L.length = (a + j.1) % L.length :=
      Fin.mk.inj (hnd (a₁ := ⟨(a + i.1) % L.length, Nat.mod_lt _ hlen_pos⟩)
        (a₂ := ⟨(a + j.1) % L.length, Nat.mod_lt _ hlen_pos⟩) hij')
    -- Since `i.1, j.1 ≤ d < L.length`, `(a + i.1) % L.length = (a + j.1) % L.length` forces `i.1 = j.1`!
    have hij_val : i.1 = j.1 := by
      have h1 : a + i.1 < L.length ∨ L.length ≤ a + i.1 := lt_or_ge _ _
      have h2 : a + j.1 < L.length ∨ L.length ≤ a + j.1 := lt_or_ge _ _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · have h2' : a + j.1 - L.length < L.length := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h2'] at hmod_eq; omega
      · have h1' : a + i.1 - L.length < L.length := by omega
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · have h1' : a + i.1 - L.length < L.length := by omega
        have h2' : a + j.1 - L.length < L.length := by omega
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h1',
            Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h2'] at hmod_eq; omega
    exact Fin.ext hij_val
  exact ⟨p, hplen, hp_path, hpsupp, hpedges⟩

private theorem walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : 1 ≤ w.length := by
  cases w with | nil => exact absurd rfl hne | cons _ _ => simp

private theorem walk_edge_of_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (h1 : w.length = 1) : s(u, v) ∈ w.edges := by
  cases w with
  | nil => simp at h1
  | cons _ rest =>
    cases rest with
    | nil => simp
    | cons _ _ => simp at h1

private theorem walk_first_edge_exists {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hpos : 1 ≤ w.length) : ∃ b, G.Adj u b ∧ s(u, b) ∈ w.edges := by
  cases w with
  | nil => simp at hpos
  | cons hab _ => exact ⟨_, hab, by simp⟩

private theorem walk_mem_tail_dropLast_iff_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) (hp : w.IsPath) :
    x ∈ w.support.tail.dropLast ↔ x ∈ w.support ∧ x ≠ u ∧ x ≠ v := by
  have hnd := hp.support_nodup
  constructor
  · intro hx
    refine ⟨List.mem_of_mem_tail (List.dropLast_subset _ hx), ?_, ?_⟩
    · intro heq
      cases w with
      | nil => simp at hx
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        exact hnd.1 (heq ▸ List.dropLast_subset _ hx)
    · intro heq
      have hcat := List.dropLast_append_getLast w.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.nodup_append] at hnd
      have hdl : x ∈ w.support.dropLast := by
        cases w with
        | nil => simp at hx
        | cons _ rest =>
          rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
          exact List.mem_cons_of_mem _ hx
      exact hnd.2.2 x hdl v (List.mem_singleton_self _) heq
  · rintro ⟨hx, hne1, hne2⟩
    cases w with
    | nil => simp at hx; exact absurd hx hne1
    | cons _ rest =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      have hxrest : x ∈ rest.support := hx.resolve_left hne1
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hcat := List.dropLast_append_getLast rest.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at hxrest
      exact hxrest.resolve_right hne2

/-- **Vertex-list chord splitting**: given a simple vertex cycle `L` lifted to a real flag cycle
`M`, two indices `idx₁ < idx₂ < L.length`, and a simple real path `γ` from `L[idx₁]` to `L[idx₂]`
whose internal vertices avoid `L`, whose edges are not edges of `L`, and whose edge flags all lie
in `InsideFlag M`:
There exist two simple vertex cycles `L₁, L₂` lifted to real flag cycles `C₁, C₂` such that:
1. `L₁` uses the arc `idx₁ → idx₂` of `L` plus `γ.reverse` (vertices `⊆ L ∪ γ.support`),
2. `L₂` uses the arc `idx₂ → idx₁` of `L` plus `γ` (vertices `⊆ L ∪ γ.support`),
3. `InsideFlag M` is the exact disjoint union of `InsideFlag C₁` and `InsideFlag C₂`,
4. Both `InsideFlag C₁` and `InsideFlag C₂` are nonempty (hence strictly smaller than `InsideFlag M`). -/
public theorem split_realCycle_by_chord (Γ : PlaneGraph)
    {L : List ℕ} (hL : Γ.IsVertexCycle L)
    {M : List (Fin Γ.map.F)} (hM : Γ.IsRealCycle M)
    (hMlen : M.length = L.length)
    (hMlab : ∀ (i : ℕ) (hi : i < L.length), Γ.map.lab (M[i]'(hMlen.symm ▸ hi)) = some (L[i]'hi))
    {idx₁ idx₂ : ℕ} (h12 : idx₁ < idx₂) (h2 : idx₂ < L.length)
    (γ : Γ.adj.Walk (L[idx₁]'(by omega)) (L[idx₂]'h2)) (hγ_path : γ.IsPath)
    (hγ_int : ∀ x ∈ γ.support.tail.dropLast, x ∉ L)
    (hγ_not_edge : ∀ e ∈ γ.edges, ¬ vCycleHasEdge L e)
    (hγ_in : ∀ e ∈ γ.edges, ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag M z) :
    ∃ (L₁ L₂ : List ℕ) (C₁ C₂ : List (Fin Γ.map.F)),
      Γ.IsVertexCycle L₁ ∧ Γ.IsVertexCycle L₂ ∧
      Γ.IsRealCycle C₁ ∧ Γ.IsRealCycle C₂ ∧
      (∃ h1 : C₁.length = L₁.length, ∀ (i : ℕ) (hi : i < L₁.length),
        Γ.map.lab (C₁[i]'(h1.symm ▸ hi)) = some (L₁[i]'hi)) ∧
      (∃ h2' : C₂.length = L₂.length, ∀ (i : ℕ) (hi : i < L₂.length),
        Γ.map.lab (C₂[i]'(h2'.symm ▸ hi)) = some (L₂[i]'hi)) ∧
      (∀ v, v ∈ L₁ ↔ (∃ (k : ℕ) (hk : k ≤ idx₂), idx₁ ≤ k ∧ v = L[k]'(by omega)) ∨ v ∈ γ.support) ∧
      (∀ v, v ∈ L₂ ↔ (∃ (k : ℕ) (hk : k < L.length), (k ≤ idx₁ ∨ idx₂ ≤ k) ∧ v = L[k]'hk) ∨ v ∈ γ.support) ∧
      (∀ v, Γ.OnCycleVert C₁ v ↔ v ∈ L₁) ∧
      (∀ v, Γ.OnCycleVert C₂ v ↔ v ∈ L₂) ∧
      (∀ x, Γ.InsideFlag C₁ x → Γ.InsideFlag M x) ∧
      (∀ x, Γ.InsideFlag C₂ x → Γ.InsideFlag M x) ∧
      (∀ x, Γ.InsideFlag M x → Γ.InsideFlag C₁ x ∨ Γ.InsideFlag C₂ x) ∧
      (∀ x, ¬ (Γ.InsideFlag C₁ x ∧ Γ.InsideFlag C₂ x)) ∧
      (∃ x, Γ.InsideFlag C₁ x) ∧ (∃ x, Γ.InsideFlag C₂ x) ∧
      (∀ z, Γ.map.toMap.OnCycle C₁ z → Γ.map.toMap.OnCycle M z ∨ ∃ e ∈ γ.edges, Γ.flagOfEdge e z) ∧
      (∀ z, Γ.map.toMap.OnCycle C₂ z → Γ.map.toMap.OnCycle M z ∨ ∃ e ∈ γ.edges, Γ.flagOfEdge e z) ∧
      (∃ hL1 : L₁.length = (idx₂ - idx₁) + γ.length,
        (∀ (i : ℕ) (hi : i < idx₂ - idx₁),
          L₁[i]'(by omega) = L[idx₁ + i]'(by omega)) ∧
        (∀ (i : ℕ) (hi : i < γ.length),
          L₁[(idx₂ - idx₁) + i]'(by omega) =
            γ.support[γ.length - i]'(by rw [SimpleGraph.Walk.length_support]; omega))) ∧
      (∃ hL2 : L₂.length = (L.length - (idx₂ - idx₁)) + γ.length,
        (∀ (i : ℕ) (hi : i < L.length - (idx₂ - idx₁)),
          L₂[i]'(by omega) = L[(idx₂ + i) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega))) ∧
        (∀ (i : ℕ) (hi : i < γ.length),
          L₂[(L.length - (idx₂ - idx₁)) + i]'(by omega) =
            γ.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
  classical
  have hlen_pos : 0 < L.length := by have := hL.1; omega
  have hne_end : L[idx₁]'(by omega) ≠ L[idx₂]'h2 := by
    intro heq
    have hnd := List.nodup_iff_injective_getElem.mp hL.2.1
    have := Fin.mk.inj (hnd (a₁ := ⟨idx₁, by omega⟩) (a₂ := ⟨idx₂, h2⟩) heq)
    omega
  have hγ_pos : 1 ≤ γ.length := walk_length_pos_of_ne γ hne_end
  -- Arc 1: `idx₁ → idx₂` of length `d₁ = idx₂ - idx₁`.
  let d₁ := idx₂ - idx₁
  have hd₁_lt : d₁ < L.length := by omega
  obtain ⟨arc₁_raw, harc₁_len, harc₁_path, harc₁_supp, harc₁_edges⟩ :=
    vCycle_arc_walk hL idx₁ d₁ (by omega) hd₁_lt
  have hidx1_eq : L[(idx₁ + d₁) % L.length]'(Nat.mod_lt _ hlen_pos) = L[idx₂]'h2 := by
    congr 1; rw [show idx₁ + d₁ = idx₂ by omega, Nat.mod_eq_of_lt h2]
  let arc₁ : Γ.adj.Walk (L[idx₁]'(by omega)) (L[idx₂]'h2) := arc₁_raw.copy rfl hidx1_eq
  -- Arc 2: `idx₂ → idx₁` of length `d₂ = L.length - d₁`.
  let d₂ := L.length - d₁
  have hd₂_lt : d₂ < L.length := by omega
  obtain ⟨arc₂_raw, harc₂_len, harc₂_path, harc₂_supp, harc₂_edges⟩ :=
    vCycle_arc_walk hL idx₂ d₂ h2 hd₂_lt
  have hidx2_eq : L[(idx₂ + d₂) % L.length]'(Nat.mod_lt _ hlen_pos) = L[idx₁]'(by omega) := by
    congr 1; rw [show idx₂ + d₂ = idx₁ + L.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let arc₂ : Γ.adj.Walk (L[idx₂]'h2) (L[idx₁]'(by omega)) := arc₂_raw.copy rfl hidx2_eq
  -- Check `3 ≤ arc₁.length + γ.reverse.length` and `3 ≤ arc₂.length + γ.length`.
  have hlen1 : 3 ≤ arc₁.length + γ.reverse.length := by
    simp only [arc₁, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, harc₁_len]
    by_cases h1 : d₁ = 1
    · by_contra hlt
      have hγ1 : γ.length = 1 := by omega
      have he := walk_edge_of_length_eq_one γ hγ1
      apply hγ_not_edge _ he
      refine ⟨idx₁, by omega, ?_⟩
      congr 2; rw [show idx₁ + 1 = idx₂ by omega, Nat.mod_eq_of_lt h2]
    · omega
  have hlen2 : 3 ≤ arc₂.length + γ.length := by
    simp only [arc₂, SimpleGraph.Walk.length_copy, harc₂_len]
    by_cases h1 : d₂ = 1
    · by_contra hlt
      have hγ1 : γ.length = 1 := by omega
      have he := walk_edge_of_length_eq_one γ hγ1
      apply hγ_not_edge _ he
      refine ⟨idx₂, h2, ?_⟩
      rw [Sym2.eq_swap]; congr 2
      rw [show idx₂ + 1 = L.length by omega, Nat.mod_self]; omega
    · omega
  -- Support membership of `arc₁` and `arc₂`.
  have harc₁_mem : ∀ v, v ∈ arc₁.support ↔ ∃ (k : ℕ) (hk : k ≤ idx₂), idx₁ ≤ k ∧ v = L[k]'(by omega) := by
    intro v
    simp only [arc₁, SimpleGraph.Walk.support_copy]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      have hk' : k ≤ d₁ := by rw [SimpleGraph.Walk.length_support, harc₁_len] at hk; omega
      refine ⟨idx₁ + k, by omega, by omega, ?_⟩
      rw [harc₁_supp k hk']
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    · rintro ⟨k, hk2, hk1, rfl⟩
      have hk' : k - idx₁ ≤ d₁ := by omega
      have hget := harc₁_supp (k - idx₁) hk'
      have hmod : (idx₁ + (k - idx₁)) % L.length = k := by
        rw [show idx₁ + (k - idx₁) = k by omega, Nat.mod_eq_of_lt (by omega)]
      have heq : arc₁_raw.support[k - idx₁]'(by rw [SimpleGraph.Walk.length_support, harc₁_len]; omega) =
          L[k]'(by omega) := by rw [hget]; congr 1
      exact heq ▸ List.getElem_mem _
  have harc₂_mem : ∀ v, v ∈ arc₂.support ↔
      ∃ (k : ℕ) (hk : k < L.length), (k ≤ idx₁ ∨ idx₂ ≤ k) ∧ v = L[k]'hk := by
    intro v
    simp only [arc₂, SimpleGraph.Walk.support_copy]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      have hk' : k ≤ d₂ := by rw [SimpleGraph.Walk.length_support, harc₂_len] at hk; omega
      refine ⟨(idx₂ + k) % L.length, Nat.mod_lt _ hlen_pos, ?_, harc₂_supp k hk'⟩
      by_cases hlt : idx₂ + k < L.length
      · right; rw [Nat.mod_eq_of_lt hlt]; omega
      · left
        have hlt' : idx₂ + k - L.length < L.length := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt']; omega
    · rintro ⟨k, hk, hle | hge, rfl⟩
      · let j := L.length - idx₂ + k
        have hj : j ≤ d₂ := by omega
        have hget := harc₂_supp j hj
        have hmod : (idx₂ + j) % L.length = k := by
          rw [show idx₂ + j = k + L.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have heq : arc₂_raw.support[j]'(by rw [SimpleGraph.Walk.length_support, harc₂_len]; omega) =
            L[k]'hk := by rw [hget]; congr 1
        exact heq ▸ List.getElem_mem _
      · let j := k - idx₂
        have hj : j ≤ d₂ := by omega
        have hget := harc₂_supp j hj
        have hmod : (idx₂ + j) % L.length = k := by
          rw [show idx₂ + j = k by omega, Nat.mod_eq_of_lt hk]
        have heq : arc₂_raw.support[j]'(by rw [SimpleGraph.Walk.length_support, harc₂_len]; omega) =
            L[k]'hk := by rw [hget]; congr 1
        exact heq ▸ List.getElem_mem _
  -- Disjointness of `arc₁.tail.dropLast` from `γ.reverse.support`, and `arc₂.tail.dropLast` from `γ.support`.
  have harc₁_p : arc₁.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simpa [arc₁, SimpleGraph.Walk.support_copy] using harc₁_path.support_nodup)
  have harc₂_p : arc₂.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simpa [arc₂, SimpleGraph.Walk.support_copy] using harc₂_path.support_nodup)
  have hdisj₁ : ∀ x ∈ arc₁.support.tail.dropLast, x ∉ γ.reverse.support := by
    intro x hx hxγ
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxγ
    have ⟨hx1, hne1, hne2⟩ := (walk_mem_tail_dropLast_iff_ne arc₁ harc₁_p).mp hx
    obtain ⟨k, _, _, rfl⟩ := (harc₁_mem x).mp hx1
    exact hγ_int _ ((walk_mem_tail_dropLast_iff_ne γ hγ_path).mpr ⟨hxγ, hne1, hne2⟩) (List.getElem_mem _)
  have hdisj₂ : ∀ x ∈ arc₂.support.tail.dropLast, x ∉ γ.support := by
    intro x hx hxγ
    have ⟨hx2, hne2, hne1⟩ := (walk_mem_tail_dropLast_iff_ne arc₂ harc₂_p).mp hx
    obtain ⟨k, hk, _, rfl⟩ := (harc₂_mem x).mp hx2
    exact hγ_int _ ((walk_mem_tail_dropLast_iff_ne γ hγ_path).mpr ⟨hxγ, hne1, hne2⟩) (List.getElem_mem hk)
  obtain ⟨hL₁_cyc, hL₁_mem, hL₁_edges⟩ := isVertexCycle_of_two_paths arc₁ γ.reverse
    harc₁_p hγ_path.reverse hne_end hdisj₁ hlen1
  obtain ⟨hL₂_cyc, hL₂_mem, hL₂_edges⟩ := isVertexCycle_of_two_paths arc₂ γ
    harc₂_p hγ_path hne_end.symm hdisj₂ hlen2
  let L₁ := arc₁.support.dropLast ++ γ.reverse.support.dropLast
  let L₂ := arc₂.support.dropLast ++ γ.support.dropLast
  obtain ⟨C₁, hC₁_real, hC₁_len, hC₁_lab, hC₁_on⟩ :=
    Γ.realCycle_of_cycleVerts L₁ hL₁_cyc.1 hL₁_cyc.2.1 (fun i => hL₁_cyc.2.2 i.1 i.2)
  obtain ⟨C₂, hC₂_real, hC₂_len, hC₂_lab, hC₂_on⟩ :=
    Γ.realCycle_of_cycleVerts L₂ hL₂_cyc.1 hL₂_cyc.2.1 (fun i => hL₂_cyc.2.2 i.1 i.2)
  -- Partition `vCycleHasEdge L` into `arc₁.edges` and `arc₂.edges`.
  have harc₁_e_iff : ∀ e, e ∈ arc₁.edges ↔ ∃ (k : ℕ) (_ : idx₁ ≤ k) (_ : k < idx₂),
      e = s(L[k]'(by omega), L[(k + 1) % L.length]'(Nat.mod_lt _ hlen_pos)) := by
    intro e
    simp only [arc₁, SimpleGraph.Walk.edges_copy, harc₁_edges]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < idx₂ - idx₁ := hk
      refine ⟨idx₁ + k, by omega, by omega, ?_⟩
      have h1 : (idx₁ + k) % L.length = idx₁ + k := Nat.mod_eq_of_lt (by omega)
      simp only [h1]
    · rintro ⟨k, hk1, hk2, rfl⟩
      refine ⟨k - idx₁, by omega, ?_⟩
      have h1 : (idx₁ + (k - idx₁)) % L.length = k := by
        rw [show idx₁ + (k - idx₁) = k by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : idx₁ + (k - idx₁) + 1 = k + 1 := by omega
      simp only [h1, h2]
  have harc₂_e_iff : ∀ e, e ∈ arc₂.edges ↔ ∃ (k : ℕ) (hk : k < L.length), (k < idx₁ ∨ idx₂ ≤ k) ∧
      e = s(L[k]'hk, L[(k + 1) % L.length]'(Nat.mod_lt _ hlen_pos)) := by
    intro e
    simp only [arc₂, SimpleGraph.Walk.edges_copy, harc₂_edges]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(idx₂ + k) % L.length, Nat.mod_lt _ hlen_pos, ?_, ?_⟩
      · by_cases hlt : idx₂ + k < L.length
        · right; rw [Nat.mod_eq_of_lt hlt]; omega
        · left; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · congr 2; rw [Nat.mod_add_mod]
    · rintro ⟨k, hk, hlt | hge, rfl⟩
      · refine ⟨L.length - idx₂ + k, by omega, ?_⟩
        have h1 : (idx₂ + (L.length - idx₂ + k)) % L.length = k := by
          rw [show idx₂ + (L.length - idx₂ + k) = k + L.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have h2 : (idx₂ + (L.length - idx₂ + k) + 1) % L.length = (k + 1) % L.length := by
          rw [show idx₂ + (L.length - idx₂ + k) + 1 = (k + 1) + L.length by omega, Nat.add_mod_right]
        simp only [h1, h2]
      · refine ⟨k - idx₂, by omega, ?_⟩
        have h1 : (idx₂ + (k - idx₂)) % L.length = k := by
          rw [show idx₂ + (k - idx₂) = k by omega, Nat.mod_eq_of_lt hk]
        have h2 : idx₂ + (k - idx₂) + 1 = k + 1 := by omega
        simp only [h1, h2]
  have hL_edges_part : ∀ e, vCycleHasEdge L e ↔ e ∈ arc₁.edges ∨ e ∈ arc₂.edges := by
    intro e
    rw [vCycleHasEdge, harc₁_e_iff, harc₂_e_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases h : idx₁ ≤ k ∧ k < idx₂
      · exact Or.inl ⟨k, h.1, h.2, rfl⟩
      · exact Or.inr ⟨k, hk, by omega, rfl⟩
    · rintro (⟨k, _, hk2, rfl⟩ | ⟨k, hk, _, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨k, hk, rfl⟩
  have hL_edges_disj : ∀ e, ¬ (e ∈ arc₁.edges ∧ e ∈ arc₂.edges) := by
    intro e ⟨h1, h2⟩
    rcases (harc₁_e_iff e).mp h1 with ⟨k₁, hk₁1, hk₁2, rfl⟩
    rcases (harc₂_e_iff _).mp h2 with ⟨k₂, hk₂, hk₂_rng, heq⟩
    have hnd := List.nodup_iff_injective_getElem.mp hL.2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have := Fin.mk.inj (hnd (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨k₂, hk₂⟩) ha); omega
    · have h1' := Fin.mk.inj (hnd (a₁ := ⟨k₁, by omega⟩)
        (a₂ := ⟨(k₂ + 1) % L.length, Nat.mod_lt _ hlen_pos⟩) ha)
      have h2' := Fin.mk.inj (hnd (a₁ := ⟨(k₁ + 1) % L.length, Nat.mod_lt _ hlen_pos⟩)
        (a₂ := ⟨k₂, hk₂⟩) hb)
      -- Since `L.length ≥ 3`, consecutive edges cannot be reverses of each other!
      have := hL.1
      have hk1_mod : (k₁ + 1) % L.length = k₁ + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hk1_mod] at h2'
      by_cases hk2_lt : k₂ + 1 < L.length
      · rw [Nat.mod_eq_of_lt hk2_lt] at h1'; omega
      · rw [show k₂ + 1 = L.length by omega, Nat.mod_self] at h1'; omega
  -- Define flag predicates `OnM₁, OnM₂, Onγ`.
  let OnM₁ : Fin Γ.map.F → Prop := fun z => ∃ e ∈ arc₁.edges, Γ.flagOfEdge e z
  let OnM₂ : Fin Γ.map.F → Prop := fun z => ∃ e ∈ arc₂.edges, Γ.flagOfEdge e z
  let Onγ : Fin Γ.map.F → Prop := fun z => ∃ e ∈ γ.edges, Γ.flagOfEdge e z
  have hflag_uniq : ∀ z e₁ e₂, Γ.flagOfEdge e₁ z → Γ.flagOfEdge e₂ z → e₁ = e₂ := by
    rintro z e₁ e₂ ⟨_, u₁, v₁, hu1, hv1, rfl⟩ ⟨_, u₂, v₂, hu2, hv2, rfl⟩
    rw [Option.some.inj (hu1.symm.trans hu2), Option.some.inj (hv1.symm.trans hv2)]
  have hM_eq : ∀ z, Γ.map.toMap.OnCycle M z ↔ OnM₁ z ∨ OnM₂ z := by
    intro z
    rw [Γ.onCycle_iff_vCycleHasEdge hM hMlen hMlab z]
    constructor
    · rintro ⟨e, heL, hfz⟩
      rcases (hL_edges_part e).mp heL with h1 | h2
      · exact Or.inl ⟨e, h1, hfz⟩
      · exact Or.inr ⟨e, h2, hfz⟩
    · rintro (⟨e, h1, hfz⟩ | ⟨e, h2, hfz⟩)
      · exact ⟨e, (hL_edges_part e).mpr (Or.inl h1), hfz⟩
      · exact ⟨e, (hL_edges_part e).mpr (Or.inr h2), hfz⟩
  have hC₁_eq : ∀ z, Γ.map.toMap.OnCycle C₁ z ↔ OnM₁ z ∨ Onγ z := by
    intro z
    rw [Γ.onCycle_iff_vCycleHasEdge hC₁_real hC₁_len hC₁_lab z]
    constructor
    · rintro ⟨e, he1, hfz⟩
      rcases (hL₁_edges e).mp he1 with h1 | hγ
      · exact Or.inl ⟨e, h1, hfz⟩
      · exact Or.inr ⟨e, by simpa [SimpleGraph.Walk.edges_reverse] using hγ, hfz⟩
    · rintro (⟨e, h1, hfz⟩ | ⟨e, hγ, hfz⟩)
      · exact ⟨e, (hL₁_edges e).mpr (Or.inl h1), hfz⟩
      · exact ⟨e, (hL₁_edges e).mpr (Or.inr (by simpa [SimpleGraph.Walk.edges_reverse] using hγ)), hfz⟩
  have hC₂_eq : ∀ z, Γ.map.toMap.OnCycle C₂ z ↔ OnM₂ z ∨ Onγ z := by
    intro z
    rw [Γ.onCycle_iff_vCycleHasEdge hC₂_real hC₂_len hC₂_lab z]
    constructor
    · rintro ⟨e, he2, hfz⟩
      rcases (hL₂_edges e).mp he2 with h2 | hγ
      · exact Or.inl ⟨e, h2, hfz⟩
      · exact Or.inr ⟨e, hγ, hfz⟩
    · rintro (⟨e, h2, hfz⟩ | ⟨e, hγ, hfz⟩)
      · exact ⟨e, (hL₂_edges e).mpr (Or.inl h2), hfz⟩
      · exact ⟨e, (hL₂_edges e).mpr (Or.inr hγ), hfz⟩
  have hdisj_12 : ∀ z, ¬ (OnM₁ z ∧ OnM₂ z) := by
    rintro z ⟨⟨e₁, h1, hf1⟩, ⟨e₂, h2, hf2⟩⟩
    exact hL_edges_disj e₁ ⟨h1, (hflag_uniq z e₁ e₂ hf1 hf2) ▸ h2⟩
  have hdisj_1γ : ∀ z, ¬ (OnM₁ z ∧ Onγ z) := by
    rintro z ⟨⟨e₁, h1, hf1⟩, ⟨e₂, h2, hf2⟩⟩
    exact hγ_not_edge e₂ h2 ((hL_edges_part e₂).mpr (Or.inl ((hflag_uniq z e₁ e₂ hf1 hf2) ▸ h1)))
  have hdisj_2γ : ∀ z, ¬ (OnM₂ z ∧ Onγ z) := by
    rintro z ⟨⟨e₁, h1, hf1⟩, ⟨e₂, h2, hf2⟩⟩
    exact hγ_not_edge e₂ h2 ((hL_edges_part e₂).mpr (Or.inr ((hflag_uniq z e₁ e₂ hf1 hf2) ▸ h1)))
  have hγ_ne : ∃ f ∈ C₁, Onγ f := by
    obtain ⟨b₀, hab, he_mem⟩ := walk_first_edge_exists γ hγ_pos
    rcases hab with ⟨z₀, hreal₀, hu₀, hv₀⟩
    have honC₁ : Γ.map.toMap.OnCycle C₁ z₀ :=
      (hC₁_eq z₀).mpr (Or.inr ⟨_, he_mem, hreal₀, _, _, hu₀, hv₀, rfl⟩)
    rcases honC₁ with ⟨c, hc, hse⟩
    have honC₁_c : Γ.map.toMap.OnCycle C₁ c := ⟨c, hc, Γ.map.toMap.sameEdge_refl c⟩
    rcases (hC₁_eq c).mp honC₁_c with h1 | hγc
    · exfalso
      have honM_z₀ : Γ.map.toMap.OnCycle M z₀ := by
        rcases (hM_eq c).mpr (Or.inl h1) with ⟨m, hm, hsem⟩
        exact ⟨m, hm, hsem.trans hse⟩
      rcases (hM_eq z₀).mp honM_z₀ with h1z | h2z
      · exact hdisj_1γ z₀ ⟨h1z, _, he_mem, hreal₀, _, _, hu₀, hv₀, rfl⟩
      · exact hdisj_2γ z₀ ⟨h2z, _, he_mem, hreal₀, _, _, hu₀, hv₀, rfl⟩
    · exact ⟨c, hc, hγc⟩
  obtain ⟨hsub₁, hsub₂, hcov, hdisj⟩ :=
    Γ.chord_splits_inside hM hC₁_real hC₂_real OnM₁ OnM₂ Onγ
      hM_eq hC₁_eq hC₂_eq hdisj_12 hdisj_1γ hdisj_2γ
      (fun z ⟨e, he, hfz⟩ => hγ_in e he z hfz) hγ_ne
  obtain ⟨f, hfC₁, hfγ⟩ := hγ_ne
  have htwo₁ := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC₁_real.1
  have hf_inM : Γ.InsideFlag M f := let ⟨e, he, hfz⟩ := hfγ; hγ_in e he f hfz
  have ht2f_inM : Γ.InsideFlag M (Γ.map.t2 f) := by
    rcases hfγ with ⟨e, he, hreal_f, u, v, hu, hv, heq⟩
    refine hγ_in e he (Γ.map.t2 f) ⟨(Γ.map_valid.2.1 f).2.trans hreal_f, u, v, ?_, ?_, heq⟩
    · exact (Γ.map_valid.1.2.1 f).2.trans hu
    · rw [Γ.map_valid.1.1.t0_t2]; exact (Γ.map_valid.1.2.1 (Γ.map.t0 f)).2.trans hv
  have hne12 : (∃ x, Γ.InsideFlag C₁ x) ∧ (∃ x, Γ.InsideFlag C₂ x) := by
    rcases htwo₁.2.2 f hfC₁ Γ.outerFace with hf_out | ht2f_out
    · exact ⟨⟨Γ.map.t2 f, fun h => htwo₁.2.1 f hfC₁ (Relation.EqvGen.trans _ _ _ hf_out.symm h)⟩,
        ⟨f, (hcov f hf_inM).resolve_left (fun h => h hf_out)⟩⟩
    · exact ⟨⟨f, fun h => htwo₁.2.1 f hfC₁ (Relation.EqvGen.trans _ _ _ h.symm ht2f_out)⟩,
        ⟨Γ.map.t2 f, (hcov _ ht2f_inM).resolve_left (fun h => h ht2f_out)⟩⟩
  have hL₁_idx : ∃ hL1 : L₁.length = (idx₂ - idx₁) + γ.length,
      (∀ (i : ℕ) (hi : i < idx₂ - idx₁),
        L₁[i]'(by omega) = L[idx₁ + i]'(by omega)) ∧
      (∀ (i : ℕ) (hi : i < γ.length),
        L₁[(idx₂ - idx₁) + i]'(by omega) =
          γ.support[γ.length - i]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    have hlen_a1 : arc₁.support.dropLast.length = idx₂ - idx₁ := by
      simp [arc₁, SimpleGraph.Walk.support_copy, harc₁_len, d₁]
    have hlen_L1 : L₁.length = (idx₂ - idx₁) + γ.length := by
      simp [L₁, hlen_a1]
    refine ⟨hlen_L1, fun i hi => ?_, fun i hi => ?_⟩
    · have hi1 : i < arc₁.support.dropLast.length := by omega
      dsimp only [L₁]
      rw [List.getElem_append_left hi1, List.getElem_dropLast]
      have hsup_eq : arc₁.support = arc₁_raw.support := SimpleGraph.Walk.support_copy _ _ _
      have hi_raw : i < arc₁_raw.support.length := by
        rw [← hsup_eq, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, harc₁_len]
        dsimp only [d₁]; omega
      trans arc₁_raw.support[i]'hi_raw
      · congr 1
      · rw [harc₁_supp i (by dsimp only [d₁]; omega)]
        congr 1; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [L₁]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_a1, Nat.add_sub_cancel_left]
      rw [List.getElem_dropLast]
      have hsup : γ.reverse.support = γ.support.reverse := SimpleGraph.Walk.support_reverse _
      have hi_rev : i < γ.support.reverse.length := by
        rw [List.length_reverse, SimpleGraph.Walk.length_support]; omega
      trans γ.support.reverse[i]'hi_rev
      · congr 1
      · rw [List.getElem_reverse]
        congr 1; rw [SimpleGraph.Walk.length_support]; omega
  have hL₂_idx : ∃ hL2 : L₂.length = (L.length - (idx₂ - idx₁)) + γ.length,
      (∀ (i : ℕ) (hi : i < L.length - (idx₂ - idx₁)),
        L₂[i]'(by omega) = L[(idx₂ + i) % L.length]'(Nat.mod_lt _ hlen_pos)) ∧
      (∀ (i : ℕ) (hi : i < γ.length),
        L₂[(L.length - (idx₂ - idx₁)) + i]'(by omega) =
          γ.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    have hlen_a2 : arc₂.support.dropLast.length = L.length - (idx₂ - idx₁) := by
      simp [arc₂, SimpleGraph.Walk.support_copy, harc₂_len, d₂, d₁]
    have hlen_L2 : L₂.length = (L.length - (idx₂ - idx₁)) + γ.length := by
      simp [L₂, hlen_a2]
    refine ⟨hlen_L2, fun i hi => ?_, fun i hi => ?_⟩
    · have hi2 : i < arc₂.support.dropLast.length := by omega
      dsimp only [L₂]
      rw [List.getElem_append_left hi2, List.getElem_dropLast]
      have hsup_eq : arc₂.support = arc₂_raw.support := SimpleGraph.Walk.support_copy _ _ _
      have hi_raw : i < arc₂_raw.support.length := by
        rw [← hsup_eq, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, harc₂_len]
        dsimp only [d₂, d₁]; omega
      trans arc₂_raw.support[i]'hi_raw
      · congr 1
      · exact harc₂_supp i (by dsimp only [d₂, d₁]; omega)
    · dsimp only [L₂]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_a2, Nat.add_sub_cancel_left]
      rw [List.getElem_dropLast]
  refine ⟨L₁, L₂, C₁, C₂, hL₁_cyc, hL₂_cyc, hC₁_real, hC₂_real,
    ⟨hC₁_len, hC₁_lab⟩, ⟨hC₂_len, hC₂_lab⟩, ?_, ?_, hC₁_on, hC₂_on,
    hsub₁, hsub₂, hcov, hdisj, hne12.1, hne12.2,
    fun z hz => ((hC₁_eq z).mp hz).imp (fun h => (hM_eq z).mpr (Or.inl h)) id,
    fun z hz => ((hC₂_eq z).mp hz).imp (fun h => (hM_eq z).mpr (Or.inr h)) id,
    hL₁_idx, hL₂_idx⟩
  · intro v; rw [hL₁_mem, harc₁_mem, SimpleGraph.Walk.support_reverse, List.mem_reverse]
  · intro v; rw [hL₂_mem, harc₂_mem]

end PlaneGraph

/-! ## Part 2: Minimal connecting subpaths, column-chord splits, and strip cycles -/

/-- Given a simple path `Q : Γ.adj.Walk sQ tQ` and two disjoint finite vertex sets `A, B` that
`Q` both visits, extract a minimal simple subpath `R : Γ.adj.Walk u w` with `u ∈ A`, `w ∈ B`,
support contained in `Q.support`, and all internal vertices avoiding `A ∪ B`. -/
public theorem exists_minimal_connecting_subpath {V : Type*} {G : SimpleGraph V}
    {sQ tQ : V} (Q : G.Walk sQ tQ) (hQ : Q.IsPath)
    (A B : Set V) (hAB : Disjoint A B)
    (hA : ∃ u ∈ Q.support, u ∈ A) (hB : ∃ w ∈ Q.support, w ∈ B) :
    ∃ (u w : V) (R : G.Walk u w),
      u ∈ A ∧ w ∈ B ∧ R.IsPath ∧
      (∀ x ∈ R.support, x ∈ Q.support) ∧
      (∀ k (hk : k ≤ R.length), 0 < k → k < R.length →
        R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ A ∧
        R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ B) := by
  classical
  -- Find a pair `(a, b)` with `a < b ≤ Q.length` connecting `A` and `B` of minimal gap `b - a`.
  have hex_gap : ∃ g : ℕ, ∃ (a b : ℕ) (ha : a < b) (hb : b ≤ Q.length), b - a = g ∧
      ((Q.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ A ∧
        Q.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ B) ∨
       (Q.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ B ∧
        Q.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ A)) := by
    obtain ⟨u, huQ, huA⟩ := hA
    obtain ⟨w, hwQ, hwB⟩ := hB
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp huQ
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hwQ
    have hia' : ia ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hia; omega
    have hib' : ib ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hib; omega
    rcases lt_trichotomy ia ib with hlt | rfl | hgt
    · exact ⟨ib - ia, ia, ib, hlt, hib', rfl, Or.inl ⟨huA, hwB⟩⟩
    · exact absurd hwB (Set.disjoint_left.mp hAB huA)
    · exact ⟨ia - ib, ib, ia, hgt, hia', rfl, Or.inr ⟨hwB, huA⟩⟩
  let g := Nat.find hex_gap
  obtain ⟨a, b, hab, hb, hgap, hAB_end⟩ := Nat.find_spec hex_gap
  have hmin : ∀ k (hk : k ≤ Q.length), a < k → k < b →
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ A ∧
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ B := by
    intro k hk h1 h2
    constructor
    · intro hkA
      rcases hAB_end with ⟨_, hbB⟩ | ⟨haB, _⟩
      · exact Nat.find_min hex_gap (show b - k < g by omega) ⟨k, b, h2, hb, rfl, Or.inl ⟨hkA, hbB⟩⟩
      · exact Nat.find_min hex_gap (show k - a < g by omega) ⟨a, k, h1, hk, rfl, Or.inr ⟨haB, hkA⟩⟩
    · intro hkB
      rcases hAB_end with ⟨haA, _⟩ | ⟨_, hbA⟩
      · exact Nat.find_min hex_gap (show k - a < g by omega) ⟨a, k, h1, hk, rfl, Or.inl ⟨haA, hkB⟩⟩
      · exact Nat.find_min hex_gap (show b - k < g by omega) ⟨k, b, h2, hb, rfl, Or.inr ⟨hkB, hbA⟩⟩
  set sl := walkSlice Q a b (le_of_lt hab) hb with hsl_def
  have hsl_path : sl.2.2.IsPath := walkSlice_isPath Q a b (le_of_lt hab) hb hQ
  have hsup_sl : sl.2.2.support = (Q.support.drop a).take (b - a + 1) :=
    walkSlice_support Q a b (le_of_lt hab) hb
  have hsl_len : sl.2.2.length = b - a := by
    have h1 := congrArg List.length hsup_sl
    rw [SimpleGraph.Walk.length_support, List.length_take, List.length_drop,
      SimpleGraph.Walk.length_support, Nat.min_eq_left (by omega)] at h1
    omega
  have hsl_get : ∀ k (hk : k ≤ sl.2.2.length),
      sl.2.2.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        Q.support[a + k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro k hk
    have hlt : k < ((Q.support.drop a).take (b - a + 1)).length := by
      rw [← hsup_sl, SimpleGraph.Walk.length_support]; omega
    trans ((Q.support.drop a).take (b - a + 1))[k]'hlt
    · congr 1
    · simp [List.getElem_take, List.getElem_drop]
  have hsl_sub : ∀ x ∈ sl.2.2.support, x ∈ Q.support := fun x hx => by
    obtain ⟨k, hk, _, _, rfl⟩ := (mem_walkSlice_support_iff Q a b (le_of_lt hab) hb x).mp hx
    exact List.getElem_mem _
  rcases hAB_end with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
  · refine ⟨sl.1, sl.2.1, sl.2.2, (walkSlice_fst Q a b (le_of_lt hab) hb).symm ▸ haA,
      (walkSlice_snd Q a b (le_of_lt hab) hb).symm ▸ hbB, hsl_path, hsl_sub, fun k hk hk0 hkL => ?_⟩
    rw [hsl_get k hk]
    exact hmin (a + k) (by omega) (by omega) (by omega)
  · refine ⟨sl.2.1, sl.1, sl.2.2.reverse, (walkSlice_snd Q a b (le_of_lt hab) hb).symm ▸ hbA,
      (walkSlice_fst Q a b (le_of_lt hab) hb).symm ▸ haB, hsl_path.reverse,
      fun x hx => hsl_sub x (by simpa [SimpleGraph.Walk.support_reverse] using hx),
      fun k hk hk0 hkL => ?_⟩
    have hrev_len : sl.2.2.reverse.length = sl.2.2.length := SimpleGraph.Walk.length_reverse _
    have hrev_get : sl.2.2.reverse.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        sl.2.2.support[sl.2.2.length - k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      have hsup : sl.2.2.reverse.support = sl.2.2.support.reverse := SimpleGraph.Walk.support_reverse _
      have hlt : k < sl.2.2.support.reverse.length := by rw [← hsup, SimpleGraph.Walk.length_support]; omega
      trans sl.2.2.support.reverse[k]'hlt
      · congr 1
      · rw [List.getElem_reverse]
        congr 1; rw [SimpleGraph.Walk.length_support]; omega
    rw [hrev_get, hsl_get (sl.2.2.length - k) (by omega)]
    exact hmin (a + (sl.2.2.length - k)) (by omega) (by omega) (by omega)

end MinorDecomp
