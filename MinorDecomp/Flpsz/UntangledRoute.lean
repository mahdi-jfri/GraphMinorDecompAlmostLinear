/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.UntangledArch
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort

/-!
# `[FLPSZ]` Quadrant Crossing Rerouting: Claims 11.5–11.6 & `reroute_quadrant_crossings`

This file continues `UntangledArch.lean` with:
* **Part 3 (Claims 11.5 & 11.6)**: `claim_11_5_6_side_path`, constructing the side paths `W_i`
  (Claim 11.5) and `Z_i` (Claim 11.6) via `SameFaceSide` + `exists_columnV_chord_split`.
* **Part 4 (`Workspace.reroute_quadrant_crossings`)**: assembling the nested arches `I_i` and
  pairwise vertex-disjoint simple rerouted paths `Y_i = W_i ++ I_i ++ Z_i.reverse` inside
  `W.strictBandVerts ℓ d₁` and quadrant `y`.
-/

namespace MinorDecomp

namespace Workspace

/-- Helper: if `z_good` and `z_bad` lie on the same side of `C_star`, both inside `C_star`, with
`¬ InsideFlag BadC z_good` and `InsideFlag BadC z_bad`, then some flag `f_cross` lies inside
`C_star`, off `C_star`, and on `BadC`. -/
private theorem bool_eq_false_or_true (b : Bool) : b = false ∨ b = true := by cases b <;> simp

private theorem exists_transition_flag_of_sameFaceSide {Γ : PlaneGraph}
    (C_star BadC : List (Fin Γ.map.F)) {z_good z_bad : Fin Γ.map.F}
    (hsf : Γ.map.toMap.SameFaceSide C_star z_good z_bad)
    (hzg_in : Γ.InsideFlag C_star z_good)
    (hzg_notBad : ¬ Γ.InsideFlag BadC z_good)
    (hzb_Bad : Γ.InsideFlag BadC z_bad) :
    ∃ f_cross : Fin Γ.map.F,
      Γ.InsideFlag C_star f_cross ∧ ¬ Γ.map.toMap.OnCycle C_star f_cross ∧ Γ.map.toMap.OnCycle BadC f_cross := by
  have hstep_both : ∀ a b : Fin Γ.map.F, Γ.map.toMap.SameFaceSide C_star a b →
      Γ.InsideFlag C_star a →
      ((¬ Γ.InsideFlag BadC a ∧ Γ.InsideFlag BadC b) ∨ (Γ.InsideFlag BadC a ∧ ¬ Γ.InsideFlag BadC b)) →
      ∃ f : Fin Γ.map.F, Γ.InsideFlag C_star f ∧ ¬ Γ.map.toMap.OnCycle C_star f ∧ Γ.map.toMap.OnCycle BadC f := by
    intro a b hab
    induction hab with
    | refl _ =>
      rintro _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h2 h1
      · exact absurd h1 h2
    | symm x y hxy ih =>
      intro hy hcond
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih (fun h => hy (Relation.EqvGen.trans _ _ _ h hxy)) (Or.inr ⟨h2, h1⟩)
      · exact ih (fun h => hy (Relation.EqvGen.trans _ _ _ h hxy)) (Or.inl ⟨h2, h1⟩)
    | trans x y z h1 h2 ih1 ih2 =>
      intro hx hcond
      have hy : Γ.InsideFlag C_star y := fun h => hx (Relation.EqvGen.trans _ _ _ h h1.symm)
      rcases hcond with ⟨hnx, hbz⟩ | ⟨hbx, hnz⟩
      · by_cases hby : Γ.InsideFlag BadC y
        · exact ih1 hx (Or.inl ⟨hnx, hby⟩)
        · exact ih2 hy (Or.inl ⟨hby, hbz⟩)
      · by_cases hby : Γ.InsideFlag BadC y
        · exact ih2 hy (Or.inr ⟨hby, hnz⟩)
        · exact ih1 hx (Or.inr ⟨hbx, hby⟩)
    | rel x y hr =>
      intro hx hcond
      have hbad_same : ∀ (hs : Γ.map.toMap.SameFaceSide BadC x y), False := fun hs => by
        rcases hcond with ⟨hnx, hby⟩ | ⟨hbx, hny⟩
        · have hox : Γ.map.toMap.SameFaceSide BadC Γ.outerFace x := by by_contra h; exact hnx h
          exact hby (Relation.EqvGen.trans _ _ _ hox hs)
        · have hoy : Γ.map.toMap.SameFaceSide BadC Γ.outerFace y := by by_contra h; exact hny h
          exact hbx (Relation.EqvGen.trans _ _ _ hoy hs.symm)
      rcases hr with hfstep | ⟨rfl, hnotC⟩
      · exact False.elim (hbad_same (Relation.EqvGen.rel _ _ (Or.inl hfstep)))
      · refine ⟨x, hx, hnotC, ?_⟩
        by_contra hnotBad
        exact hbad_same (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotBad⟩))
  exact hstep_both z_good z_bad hsf hzg_in (Or.inl ⟨hzg_notBad, hzb_Bad⟩)

private theorem walk_append_isPath_right {V : Type*} {G : SimpleGraph V} {a b c : V}
    (w1 : G.Walk a b) (w2 : G.Walk b c) (hp : (w1.append w2).IsPath) : w2.IsPath := by
  induction w1 with
  | nil => simpa using hp
  | cons _ rest ih =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact ih w2 (SimpleGraph.Walk.IsPath.mk' hnd.2)

/-- Bundled output of `claim_11_5_6_side_path` (avoiding giant nested-existential `isDefEq` costs). -/
private structure SidePathData {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (fromRight : Bool) where
  k_t : ℕ
  hk_t : k_t ≤ P.length
  W_side : Γ.adj.Walk
    (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
     else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega))
  hkt_min : ∀ m (hm : m ≤ P.length), m < k_t →
    P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support
  hkt_hit : P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support
  hW_path : W_side.IsPath
  hW_sub : ∀ x ∈ W_side.support, x ∈ Q.support.tail.dropLast ∨ x ∈ P.support
  hW_inC : ∀ x ∈ W_side.support, Γ.InClosedInner Cy.C x
  hW_edges : ∀ e ∈ W_side.edges, ∀ z, Γ.flagOfEdge e z → Γ.map.toMap.OnCycle Cy.C z ∨ Γ.InsideFlag Cy.C z
  hW_ge : ∀ k (hk : k ≤ P.length), P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_side.support →
    k_t ≤ k
  hW_box : ∀ x ∈ W_side.support, ∃ r c' : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧
    (if fromRight then c.1 ≤ c'.1 ∧ c'.1 < c_R.1 else c_L.1 < c'.1 ∧ c'.1 ≤ c.1) ∧
    x ∈ W.cellV rev r c'

set_option maxHeartbeats 800000 in
/-- **Unified Claims 11.5 & 11.6** (`[FLPSZ, Claims 11.5–11.6]`, pp. 62–64):
For a crossing path `Q : u ↝ v` (`u ∈ col c_L`, `v ∈ col c_R`, internal vertices in
`[r_lo, r_B] × (c_L, c_R)`), a column `c` with `c_L + 1 < c` and `c + 1 < c_R`, and an oriented
column `P` at `c`, let `u_int = Q[1]` (when `fromRight = false`, Claim 11.5) or `Q[Q.length - 1]`
(when `fromRight = true`, Claim 11.6), and let `t = P[k_t]` be the topmost (minimum-index on `P`)
intersection of `Q` with `P`.
Then there exists a simple path `W_side : Γ.adj.Walk u_int t` such that:
1. `W_side.IsPath`,
2. Every vertex of `W_side` lies in `Q.support.tail.dropLast ∪ P.support`,
3. Every vertex of `W_side` lies in `InClosedInner Cy.C` (in fact every edge of `W_side` is either
   on `Cy.C` or has all its flags in `InsideFlag Cy.C`),
4. Every vertex `x ∈ W_side.support ∩ P.support` has index `≥ k_t` on `P`,
5. Every vertex of `W_side` lies in `W.cellV rev r c'` with `r_lo ≤ r ≤ r_B` and:
   - `c_L < c' ≤ c` when `fromRight = false` (Claim 11.5),
   - `c ≤ c' < c_R` when `fromRight = true` (Claim 11.6). -/
private theorem claim_11_5_6_side_path {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA0 : 1 ≤ r_A) (hrA : r_A + 1 < r_lo) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_path : Q.IsPath) (hQ_len : 2 ≤ Q.length)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) (hc1 : c_L.1 + 1 < c.1) (hc2 : c.1 + 1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P)
    (fromRight : Bool) :
    Nonempty (SidePathData W rev r_A r_lo r_B c_L c_R U Q hQ_len Cy c P fromRight) := by
  classical
  have hq : 0 < q := by omega
  -- Step 1: `P` hits `Q` (by `columnV_separates`); pick minimum index `k_t`!
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨ru, hru1, hru2, hru_c⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, hrv1, hrv2, hrv_c⟩
  have hQ_rows : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < i.1 ∧ i.1 + 1 < q ∧ x ∈ W.cellV rev i j := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_le : k ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hk; omega
    by_cases hk0 : k = 0
    · subst hk0; rw [walk_support_zero Q]; exact ⟨ru, c_L, by omega, by omega, hru_c⟩
    · by_cases hkL : k = Q.length
      · subst hkL; rw [walk_support_last Q]; exact ⟨rv, c_R, by omega, by omega, hrv_c⟩
      · obtain ⟨r, c', hr1, hr2, _, _, hrc⟩ := hQ_int k hk_le (by omega) (by omega)
        exact ⟨r, c', by omega, by omega, hrc⟩
  obtain ⟨x_hit, hx_P, hx_Q⟩ := W.columnV_separates rev hq c P hP Q hru_c hrv_c (by omega) (by omega) hQ_rows
  let SP := (Finset.range (P.length + 1)).filter fun k =>
    ∃ hk : k ≤ P.length, P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support
  have hSP_ne : SP.Nonempty := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_P
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [SimpleGraph.Walk.length_support] at hk; omega),
      by rw [SimpleGraph.Walk.length_support] at hk; omega, hx_Q⟩⟩
  let k_t := SP.min' hSP_ne
  have hkt_mem := Finset.mem_filter.mp (Finset.min'_mem SP hSP_ne)
  obtain ⟨hk_t, hkt_Q⟩ := hkt_mem.2
  have hkt_min : ∀ m (hm : m ≤ P.length), m < k_t →
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support := by
    intro m hm hlt hmem
    have := Finset.min'_le SP m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hmem⟩); omega
  set t := P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)
  set u_int := if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
               else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)
  -- Check `t` is strictly internal to `Q`: index `m_t` with `0 < m_t < Q.length`!
  obtain ⟨m_t, hmt_sup, hmt_eq⟩ := List.mem_iff_getElem.mp hkt_Q
  have hmt_le : m_t ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hmt_sup; omega
  obtain ⟨rt, hrt_c⟩ := hP.in_col (List.getElem_mem (n := k_t) (by rw [SimpleGraph.Walk.length_support]; omega))
  have hmt0 : 0 < m_t := by
    by_contra h0; have hm0 : m_t = 0 := by omega
    have hmt_eq' : u = P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) := (walk_support_zero Q).symm.trans ((by congr 1; omega : Q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = Q.support[m_t]'hmt_sup).trans hmt_eq)
    exact Finset.disjoint_left.mp (W.cellV_disj rev ru c_L rt c (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega))
      (by rw [← hmt_eq']; exact hru_c) hrt_c
  have hmtL : m_t < Q.length := by
    by_contra hL; have hmL : m_t = Q.length := by omega
    have hmt_eq' : v = P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) := (walk_support_last Q).symm.trans ((by congr 1; omega : Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = Q.support[m_t]'hmt_sup).trans hmt_eq)
    exact Finset.disjoint_left.mp (W.cellV_disj rev rv c_R rt c (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega))
      (by rw [← hmt_eq']; exact hrv_c) hrt_c
  -- Step 2: Check `u_int` lies in column `c_R - 1` (if `fromRight`) or `c_L + 1` (if `¬ fromRight`)!
  have hu_int_col : ∃ r : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧
      u_int ∈ W.cellV rev r (if fromRight then ⟨c_R.1 - 1, by omega⟩ else ⟨c_L.1 + 1, by omega⟩) := by
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [u_int, hfr, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r1, c1, hr1, hr2, hc1', hc2', h1c⟩ := hQ_int 1 (by omega) (by omega) (by omega)
      have hadj : Γ.adj.Adj u (Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        have := walk_step_adj Q 0 (by omega); rwa [walk_support_zero Q] at this
      have hobs := W.observation_10_1 (flipRow q rev ru) c_L hru_c hadj
      rcases hobs with ⟨i', j', hv', _, hdj⟩ | ⟨_, hnotW⟩
      · have heq : (i', j') = (flipRow q rev r1, c1) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' h1c
        have hj' : j' = c1 := (Prod.mk.inj heq).2; rw [hj'] at hdj
        have hc1_eq : c1 = ⟨c_L.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨r1, hr1, hr2, hc1_eq ▸ h1c⟩
      · exact absurd (W.cell_sub_verts _ _ h1c) hnotW
    · simp only [u_int, hfr, ↓reduceIte]
      obtain ⟨r1, c1, hr1, hr2, hc1', hc2', h1c⟩ := hQ_int (Q.length - 1) (by omega) (by omega) (by omega)
      have hadj : Γ.adj.Adj v (Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        have hstep := walk_step_adj Q (Q.length - 1) (by omega)
        have hget : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
          have : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
          exact this.trans (walk_support_last Q)
        exact (hget ▸ hstep).symm
      have hobs := W.observation_10_1 (flipRow q rev rv) c_R hrv_c hadj
      rcases hobs with ⟨i', j', hv', _, hdj⟩ | ⟨_, hnotW⟩
      · have heq : (i', j') = (flipRow q rev r1, c1) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' h1c
        have hj' : j' = c1 := (Prod.mk.inj heq).2; rw [hj'] at hdj
        have hc1_eq : c1 = ⟨c_R.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨r1, hr1, hr2, hc1_eq ▸ h1c⟩
      · exact absurd (W.cell_sub_verts _ _ h1c) hnotW
  -- Step 3: Define the candidate predicate `ValidW` and pick a minimum-cost candidate `W_star`!
  let ValidW : Γ.adj.Walk u_int t → Prop := fun Wc =>
    Wc.IsPath ∧
    (∀ x ∈ Wc.support, x ∈ Q.support.tail.dropLast ∨ x ∈ P.support) ∧
    (∀ x ∈ Wc.support, ∃ r c' : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c'.1 ∧ c'.1 < c_R.1 ∧
      x ∈ W.cellV rev r c') ∧
    (∀ x ∈ Wc.support, Γ.InClosedInner Cy.C x) ∧
    (∀ e ∈ Wc.edges, ∀ z, Γ.flagOfEdge e z → Γ.map.toMap.OnCycle Cy.C z ∨ Γ.InsideFlag Cy.C z) ∧
    (∀ k (hk : k ≤ P.length), P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Wc.support →
      k_t ≤ k)
  let edgeCost : Γ.adj.Walk u_int t → ℕ := fun Wc =>
    (Wc.edges.filter fun e => decide (e ∉ P.edges)).length
  -- Build initial candidate `W₀` from `Q`:
  have hQ_int_mem : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support.tail.dropLast := by
    intro k hk hk0 hkL
    have hinj := List.nodup_iff_injective_getElem.mp hQ_path.support_nodup
    refine mem_intern_of_mem_support (G := Γ.toFinSimpleGraph) Q hQ_path (List.getElem_mem _) ?_ ?_
    · intro h
      have := Fin.mk.inj (hinj (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans (walk_support_zero Q).symm)); omega
    · intro h
      have := Fin.mk.inj (hinj (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨Q.length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans (walk_support_last Q).symm)); omega
  have hex_W0 : ∃ W0 : Γ.adj.Walk u_int t, ValidW W0 := by
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · set sl := walkSlice Q 1 m_t (by omega) hmt_le
      refine ⟨sl.2.2.copy ((walkSlice_fst Q 1 m_t (by omega) hmt_le).trans (by simp only [u_int, hfr, Bool.false_eq_true, ↓reduceIte]))
          ((walkSlice_snd Q 1 m_t (by omega) hmt_le).trans hmt_eq), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact SimpleGraph.Walk.IsPath.mk' (by
          simpa [SimpleGraph.Walk.support_copy] using (walkSlice_isPath Q 1 m_t (by omega) hmt_le hQ_path).support_nodup)
      · intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff Q 1 m_t (by omega) hmt_le x).mp hx
        exact Or.inl (hQ_int_mem k hk (by omega) (by omega))
      · intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff Q 1 m_t (by omega) hmt_le x).mp hx
        exact hQ_int k hk (by omega) (by omega)
      · intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff Q 1 m_t (by omega) hmt_le x).mp hx
        exact Or.inl ((Cy.hC_on _).mpr ((Cy.hL_verts _).mpr (Or.inl (List.getElem_mem _))))
      · intro e he z hfz; rw [SimpleGraph.Walk.edges_copy] at he
        left
        exact (Γ.onCycle_iff_vCycleHasEdge Cy.hC_real Cy.hC_len Cy.hC_lab z).mpr
          ⟨e, (Cy.hL_edges e).mpr (Or.inl (walkSlice_edges_subset Q 1 m_t (by omega) hmt_le e he)), hfz⟩
      · intro k hk hmem; rw [SimpleGraph.Walk.support_copy] at hmem
        obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff Q 1 m_t (by omega) hmt_le _).mp hmem
        by_contra hlt; exact hkt_min k hk (by omega) (heq ▸ List.getElem_mem _)
    · set sl := walkSlice Q m_t (Q.length - 1) (by omega) (by omega)
      refine ⟨sl.2.2.reverse.copy ((walkSlice_snd Q m_t (Q.length - 1) (by omega) (by omega)).trans (by simp only [u_int, hfr, ↓reduceIte]))
          ((walkSlice_fst Q m_t (Q.length - 1) (by omega) (by omega)).trans hmt_eq), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact SimpleGraph.Walk.IsPath.mk' (by
          simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using
            (walkSlice_isPath Q m_t (Q.length - 1) (by omega) (by omega) hQ_path).support_nodup)
      · intro x hx; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff Q m_t (Q.length - 1) (by omega) (by omega) x).mp hx
        exact Or.inl (hQ_int_mem k hk (by omega) (by omega))
      · intro x hx; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff Q m_t (Q.length - 1) (by omega) (by omega) x).mp hx
        exact hQ_int k hk (by omega) (by omega)
      · intro x hx; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff Q m_t (Q.length - 1) (by omega) (by omega) x).mp hx
        exact Or.inl ((Cy.hC_on _).mpr ((Cy.hL_verts _).mpr (Or.inl (List.getElem_mem _))))
      · intro e he z hfz; rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        left
        exact (Γ.onCycle_iff_vCycleHasEdge Cy.hC_real Cy.hC_len Cy.hC_lab z).mpr
          ⟨e, (Cy.hL_edges e).mpr (Or.inl (walkSlice_edges_subset Q m_t (Q.length - 1) (by omega) (by omega) e he)), hfz⟩
      · intro k hk hmem; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff Q m_t (Q.length - 1) (by omega) (by omega) _).mp hmem
        by_contra hlt; exact hkt_min k hk (by omega) (heq ▸ List.getElem_mem _)
  have hex_min : ∃ n : ℕ, ∃ Wc : Γ.adj.Walk u_int t, ValidW Wc ∧ edgeCost Wc = n :=
    let ⟨W0, hW0⟩ := hex_W0; ⟨edgeCost W0, W0, hW0, rfl⟩
  let n_min := Nat.find hex_min
  obtain ⟨W_star, hW_star_valid, hW_star_cost⟩ := Nat.find_spec hex_min
  have hW_star_min : ∀ Wc : Γ.adj.Walk u_int t, ValidW Wc → ¬ edgeCost Wc < edgeCost W_star := by
    intro Wc hWc hlt
    rw [hW_star_cost] at hlt
    exact Nat.find_min hex_min hlt ⟨Wc, hWc, rfl⟩
  refine ⟨⟨k_t, hk_t, W_star, hkt_min, hkt_Q, hW_star_valid.1, hW_star_valid.2.1, hW_star_valid.2.2.2.1,
    hW_star_valid.2.2.2.2.1, hW_star_valid.2.2.2.2.2, ?_⟩⟩
  -- Step 4: Prove `W_star` never crosses column `c` to the wrong side!
  intro v_bad hvbad_W
  obtain ⟨rb, cb, hrb1, hrb2, hcb1, hcb2, hvbad_c⟩ := hW_star_valid.2.2.1 v_bad hvbad_W
  refine ⟨rb, cb, hrb1, hrb2, ?_, hvbad_c⟩
  by_contra hwrong
  have hcb_bad : if fromRight then cb.1 < c.1 else c.1 < cb.1 := by
    rcases bool_eq_false_or_true fromRight with hfr | hfr <;> simp only [hfr, Bool.false_eq_true, ↓reduceIte] at hwrong ⊢ <;> omega
  -- Modify `P` inside `cellV r_A c` along `U.Q_A` to get `P_mod` (`IsOrientedColumnV`)!
  obtain ⟨idx_0, idx_a, h0a, ha_le, P_mod, hPmod_orient, h0_QA, ha_QA, h0_cell, ha_cell,
      hnot_before, hnot_after, hPmod_edges⟩ :=
    modify_col_on_QA W rev r_A r_B (by omega) (by omega) (by omega) c_L c_R hcLR U c (by omega) (by omega) P hP
  -- Note `idx_a < k_t` (since `P[idx_a]` is in row `r_A < r_lo`, while `P[k_t]` is in row `≥ r_lo`)!
  have hrt_ge : r_lo ≤ rt.1 := by
    obtain ⟨r', c', hr1, _, _, _, hrc'⟩ := hQ_int m_t hmt_le hmt0 hmtL
    have hmt_c : t ∈ W.cellV rev r' c' := hmt_eq ▸ hrc'
    have heq : (r', c') = (rt, c) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' rt c hne) hmt_c hrt_c
    have hr : r' = rt := (Prod.mk.inj heq).1; omega
  have ha_lt_kt : idx_a < k_t := by
    by_contra hge
    have hmono := hP.row_mono W rev hq c (by omega) ha_le hrt_c ha_cell
    dsimp only at hmono; omega
  -- Build the vertical segment `P_seg := P[idx_a .. k_t]` from `a := P[idx_a]` to `t := P[k_t]`!
  set a_v := P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let P_seg : Γ.adj.Walk a_v t := (walkSlice P idx_a k_t (le_of_lt ha_lt_kt) hk_t).2.2.copy
    (walkSlice_fst P idx_a k_t (le_of_lt ha_lt_kt) hk_t)
    (walkSlice_snd P idx_a k_t (le_of_lt ha_lt_kt) hk_t)
  have hPseg_path : P_seg.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [P_seg, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath P idx_a k_t (le_of_lt ha_lt_kt) hk_t hP.isPath).support_nodup)
  have hPseg_int_inC : ∀ k (hk : k ≤ P.length), idx_a < k → k < k_t →
      Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    -- Pick `k_top` on `P` in `cellV (r_A + 1) c`; `idx_a < k_top < k_t`, `P[k_top] ∈ InStrictInner Cy.C`,
    -- and `P[idx_a + 1 .. k_t - 1]` avoids `Cy.C`!
    obtain ⟨vtop, hvtop_P, hvtop_c⟩ := hP.hits_row W rev hq c ⟨r_A + 1, by omega⟩
    obtain ⟨ktop, hktop, hktop_eq⟩ := List.mem_iff_getElem.mp hvtop_P
    have hktop_le : ktop ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hktop; omega
    have hktop_gt : idx_a < ktop := by
      by_contra hle; have hmono := hP.row_mono W rev hq c (by omega) ha_le (hktop_eq.symm ▸ hvtop_c) ha_cell
      dsimp only at hmono; omega
    have hktop_lt : ktop < k_t := by
      by_contra hge; have hmono := hP.row_mono W rev hq c (by omega) hktop_le hrt_c (hktop_eq.symm ▸ hvtop_c)
      dsimp only at hmono; omega
    have hvtop_in : Γ.InStrictInner Cy.C vtop :=
      uArchCycle_topStrip_inStrictInner W rev r_A r_lo r_B hrA (by omega) c_L c_R hcLR U
        hQ_path hu hv hQ_int Cy c (by omega) (by omega) vtop hvtop_c
    have hav_mid : ∀ m (hm : m ≤ P.length), idx_a < m → m < k_t →
        ¬ Γ.OnCycleVert Cy.C (P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro m hm hm1 hm2 hon
      rcases (Cy.hL_verts _).mp ((Cy.hC_on _).mp hon) with hQ | hPT
      · exact hkt_min m hm hm2 hQ
      · have hmT : P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.T.verts := by
          have h1 : ∀ {x y : ℕ} (wk : U.T.adj.Walk x y), x ∈ U.T.verts → ∀ z ∈ wk.support, z ∈ U.T.verts := by
            intro x y wk; induction wk with
            | nil => intro ha z hz; simp at hz; rwa [hz]
            | cons h _ ih =>
              intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact ha
              · exact ih (U.T.adj_verts _ _ h).2 z hz
          have hvT : v ∈ U.T.verts := U.hT_verts ▸ Finset.mem_union_right _ (U.hTR_verts ▸
            (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨rv, by omega, hrv2, hrv_c⟩)
          exact h1 Cy.P_T hvT _ hPT
        obtain ⟨rm, hrm⟩ := hP.in_col (List.getElem_mem (n := m) (by rw [SimpleGraph.Walk.length_support]; omega))
        rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hmT
        rcases hmT with (hL | hQA) | hR
        · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev rm c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrm h'
        · exact hnot_after m hm hm1 (List.mem_toFinset.mp hQA)
        · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev rm c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrm h'
    intro k hk hk1 hk2
    let lo := min k ktop; let hi := max k ktop
    set sl := walkSlice P lo hi min_le_max (max_le hk hktop_le)
    have hiff := Γ.inStrictInner_iff_of_walk_avoiding Cy.hC_real.1 sl.2.2 fun z hz => by
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff P lo hi min_le_max (max_le hk hktop_le) z).mp hz
      exact hav_mid m hm (by omega) (by omega)
    have hfst : sl.1 = P.support[lo]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      walkSlice_fst P lo hi min_le_max (max_le hk hktop_le)
    have hsnd : sl.2.1 = P.support[hi]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      walkSlice_snd P lo hi min_le_max (max_le hk hktop_le)
    rw [hsnd, hfst] at hiff
    by_cases hle : k ≤ ktop
    · have hlo : lo = k := Nat.min_eq_left hle; have hhi : hi = ktop := Nat.max_eq_right hle
      have hiff' : Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
          Γ.InStrictInner Cy.C vtop := by simpa only [hlo, hhi, hktop_eq] using hiff
      exact hiff'.mpr hvtop_in
    · have hlo : lo = ktop := Nat.min_eq_right (by omega); have hhi : hi = k := Nat.max_eq_left (by omega)
      have hiff' : Γ.InStrictInner Cy.C vtop ↔
          Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        simpa only [hlo, hhi, hktop_eq] using hiff
      exact hiff'.mp hvtop_in
  -- Build the simple cycle `L_star`!
  -- `q_end := if fromRight then v else u`, `edge0 : q_end — u_int`, `arc1 := edge0 ++ W_star ++ P_seg.reverse : q_end ↝ a_v`,
  -- and `arc2 : a_v ↝ q_end` along `Cy.P_T_plane` (since `a_v ∈ U.Q_A ⊆ Cy.P_T` and `q_end` is an endpoint of `Cy.P_T`)!
  set q_end := if fromRight then v else u
  have hadj_end : Γ.adj.Adj q_end u_int := by
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [q_end, u_int, hfr, Bool.false_eq_true, ↓reduceIte]
      have h := walk_step_adj Q 0 (by omega); rwa [walk_support_zero Q] at h
    · simp only [q_end, u_int, hfr, ↓reduceIte]
      have h := walk_step_adj Q (Q.length - 1) (by omega)
      have hget : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
        have : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        exact this.trans (walk_support_last Q)
      exact (hget ▸ h).symm
  have hedge0_inQ : s(q_end, u_int) ∈ Q.edges := by
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [q_end, u_int, hfr, Bool.false_eq_true, ↓reduceIte]
      refine (walk_mem_edges_iff Q _).mpr ⟨0, by omega, ?_⟩
      simp only [walk_support_zero Q, Nat.zero_add]
    · simp only [q_end, u_int, hfr, ↓reduceIte]
      refine (walk_mem_edges_iff Q _).mpr ⟨Q.length - 1, by omega, ?_⟩
      have hget : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
        have : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
        exact this.trans (walk_support_last Q)
      rw [hget, Sym2.eq_swap]
  -- Extract `arc2 : Γ.adj.Walk a_v q_end` as a subpath of `Cy.P_T_plane` (or its reverse)!
  have ha_in_PT : a_v ∈ Cy.P_T_plane.support := by
    rw [Cy.hPTp_supp, Cy.hPT_eq]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr
        (Or.inr (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, Cy.hqT_supp]; exact ha_QA))))
  obtain ⟨pt1, pt2, hPT_split⟩ := walk_split_at_mem Cy.P_T_plane ha_in_PT
  have hPTp_path : Cy.P_T_plane.IsPath := SimpleGraph.Walk.IsPath.mk' (Cy.hPTp_supp ▸ Cy.hPT_path.support_nodup)
  let arc2 : Γ.adj.Walk a_v q_end :=
    if hfr : fromRight then pt1.reverse.copy rfl (by simp [q_end, hfr])
    else pt2.copy rfl (by simp [q_end, hfr])
  have harc2_path : arc2.IsPath := by
    have hnd := hPTp_path.support_nodup
    rw [hPT_split, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    have hnd1 : pt1.support.Nodup := hnd.1
    have hnd2 : pt2.support.Nodup := (walk_append_isPath_right pt1 pt2 (hPT_split ▸ hPTp_path)).support_nodup
    dsimp only [arc2]; split_ifs
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using hnd1)
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy] using hnd2)
  have harc2_sub_PT : ∀ x ∈ arc2.support, x ∈ Cy.P_T.support := by
    intro x hx; rw [← Cy.hPTp_supp, hPT_split]
    dsimp only [arc2] at hx; split_ifs at hx
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hx)
    · rw [SimpleGraph.Walk.support_copy] at hx
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
  have harc2_edges_PT : ∀ e ∈ arc2.edges, e ∈ Cy.P_T.edges := by
    intro e he; rw [← Cy.hPTp_edges, hPT_split, SimpleGraph.Walk.edges_append, List.mem_append]
    dsimp only [arc2] at he; split_ifs at he
    · rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he; exact Or.inl he
    · rw [SimpleGraph.Walk.edges_copy] at he; exact Or.inr he
  -- Check `arc1 := (cons hadj_end W_star).append P_seg.reverse` is a simple path meeting `arc2` ONLY at `q_end` and `a_v`!
  have hqend_not_W_star : q_end ∉ W_star.support := by
    intro hmem
    obtain ⟨r', c', _, _, hc1', hc2', hrc'⟩ := hW_star_valid.2.2.1 q_end hmem
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [q_end, hfr, Bool.false_eq_true, ↓reduceIte] at hrc'
      exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' ru c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc' hru_c
    · simp only [q_end, hfr, ↓reduceIte] at hrc'
      exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' rv c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc' hrv_c
  have hstepW_path : (SimpleGraph.Walk.cons hadj_end W_star).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hqend_not_W_star, hW_star_valid.1.support_nodup⟩
  have hW_star_Pseg : ∀ x, x ∈ (SimpleGraph.Walk.cons hadj_end W_star).support → x ∈ P_seg.reverse.support → x = t := by
    intro x hx1 hx2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hx2
    obtain ⟨k, hk, hka, hkt', rfl⟩ := (mem_walkSlice_support_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t x).mp hx2
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
    rcases hx1 with hqe | hxW
    · exfalso
      obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
      rcases bool_eq_false_or_true fromRight with hfr | hfr
      · simp only [q_end, hfr, Bool.false_eq_true, ↓reduceIte] at hqe
        have hrP' : u ∈ W.cellV rev rP c := hqe ▸ hrP
        exact Finset.disjoint_left.mp (W.cellV_disj rev rP c ru c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrP' hru_c
      · simp only [q_end, hfr, ↓reduceIte] at hqe
        have hrP' : v ∈ W.cellV rev rP c := hqe ▸ hrP
        exact Finset.disjoint_left.mp (W.cellV_disj rev rP c rv c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrP' hrv_c
    · have hge := hW_star_valid.2.2.2.2.2 k hk hxW
      have : k = k_t := by omega
      subst this; rfl
  let arc1 : Γ.adj.Walk q_end a_v := (SimpleGraph.Walk.cons hadj_end W_star).append P_seg.reverse
  have harc1_path : arc1.IsPath := isPath_append_of_inter_eq _ _ hstepW_path hPseg_path.reverse hW_star_Pseg
  have hne_qa : q_end ≠ a_v := by
    intro h
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [q_end, hfr, Bool.false_eq_true, ↓reduceIte] at h
      exact Finset.disjoint_left.mp (W.cellV_disj rev ru c_L ⟨r_A, by omega⟩ c (fun h' => by have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega))
        (by rw [← h]; exact hru_c) ha_cell
    · simp only [q_end, hfr, ↓reduceIte] at h
      exact Finset.disjoint_left.mp (W.cellV_disj rev rv c_R ⟨r_A, by omega⟩ c (fun h' => by have := congrArg (fun p => p.2.1) h'; dsimp only at this; omega))
        (by rw [← h]; exact hrv_c) ha_cell
  -- Every internal vertex of `arc1` avoids `U.T.verts` (hence avoids `arc2`)!
  have hPT_sub_T : ∀ z ∈ Cy.P_T.support, z ∈ U.T.verts := by
    have h1 : ∀ {x y : ℕ} (wk : U.T.adj.Walk x y), x ∈ U.T.verts → ∀ z ∈ wk.support, z ∈ U.T.verts := by
      intro x y wk; induction wk with
      | nil => intro ha z hz; simp at hz; rwa [hz]
      | cons h _ ih =>
        intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact ih (U.T.adj_verts _ _ h).2 z hz
    have hvT : v ∈ U.T.verts := U.hT_verts ▸ Finset.mem_union_right _ (U.hTR_verts ▸
      (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨rv, by omega, hrv2, hrv_c⟩)
    exact h1 Cy.P_T hvT
  have hdisj_arcs : ∀ x ∈ arc1.support.tail.dropLast, x ∉ arc2.support := by
    intro x hx hx2
    have hxT : x ∈ U.T.verts := hPT_sub_T x (harc2_sub_PT x hx2)
    have hx_sup := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    have hne_ends := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) arc1 harc1_path hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx_sup with h1 | h2
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
      have hxW : x ∈ W_star.support := h1.resolve_left hne_ends.1
      obtain ⟨r', c', hr1', _, hc1', hc2', hrc'⟩ := hW_star_valid.2.2.1 x hxW
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hxT
      rcases hxT with (hL | hQ) | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L x).mp (U.hTL_verts ▸ hL) with ⟨r'', _, _, h''⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' r'' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc' h''
      · obtain ⟨c'', h''⟩ := U.hJ_A.1.2.1 x (U.hQ_A_subJ x (List.mem_toFinset.mp hQ))
        exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' ⟨r_A, by omega⟩ c'' (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hrc' h''
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R x).mp (U.hTR_verts ▸ hR) with ⟨r'', _, _, h''⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' r'' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc' h''
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h2
      obtain ⟨k, hk, hka, hkt', rfl⟩ := (mem_walkSlice_support_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t x).mp h2
      have hk_gt : idx_a < k := by
        by_contra hle; have hk_eq : k = idx_a := by omega
        exact hne_ends.2 (by simp only [hk_eq, a_v])
      obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hxT
      rcases hxT with (hL | hQ) | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r'', _, _, h''⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev rP c r'' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrP h''
      · exact hnot_after k hk hk_gt (List.mem_toFinset.mp hQ)
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r'', _, _, h''⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev rP c r'' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrP h''
  have harc1_len : 2 ≤ arc1.length := by
    have hPseg_len : P_seg.length = k_t - idx_a := by
      simp only [P_seg, SimpleGraph.Walk.length_copy]; exact walkSlice_len P idx_a k_t (le_of_lt ha_lt_kt) hk_t
    simp only [arc1, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
    omega
  have harc2_len : 1 ≤ arc2.length := by
    have hlen_ne : ∀ {x y : ℕ} (w : Γ.adj.Walk x y), x ≠ y → 1 ≤ w.length := fun w h => by
      cases w with | nil => exact absurd rfl h | cons _ _ => simp
    exact hlen_ne arc2 hne_qa.symm
  obtain ⟨hL_star_cyc, hL_star_v, hL_star_e⟩ :=
    PlaneGraph.isVertexCycle_of_two_paths arc1 arc2 harc1_path harc2_path hne_qa hdisj_arcs (by omega)
  set L_star := arc1.support.dropLast ++ arc2.support.dropLast
  obtain ⟨C_star, hC_star_real, hC_star_len, hC_star_lab, hC_star_on⟩ :=
    Γ.realCycle_of_cycleVerts L_star hL_star_cyc.1 hL_star_cyc.2.1 (fun i => hL_star_cyc.2.2 i.1 i.2)
  -- Step 5: Prove `InsideFlag C_star ⊆ InsideFlag Cy.C` and ambient box exclusion for `C_star`!
  have hPseg_edges_inC : ∀ e ∈ P_seg.edges, ∀ z, Γ.flagOfEdge e z → Γ.InsideFlag Cy.C z := by
    intro e he z hfz
    rw [SimpleGraph.Walk.edges_copy] at he
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (walkSlice_edges_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t e).mp he
    have hlen_ge2 : idx_a + 2 ≤ k_t := by
      obtain ⟨vtop, hvtop_P, hvtop_c⟩ := hP.hits_row W rev hq c ⟨r_A + 1, by omega⟩
      obtain ⟨ktop, hktop, hktop_eq⟩ := List.mem_iff_getElem.mp hvtop_P
      have hktop_le : ktop ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hktop; omega
      have h1 : idx_a < ktop := by
        by_contra h; have := hP.row_mono W rev hq c (by omega) ha_le (hktop_eq.symm ▸ hvtop_c) ha_cell
        dsimp only at this; omega
      have h2 : ktop < k_t := by
        by_contra h; have := hP.row_mono W rev hq c (by omega) hktop_le hrt_c (hktop_eq.symm ▸ hvtop_c)
        dsimp only at this; omega
      omega
    rcases hfz with ⟨hreal_z, x, y, hlx, hly, hxy_eq⟩
    by_cases hm_eq : m = idx_a
    · have hstr := hPseg_int_inC (m + 1) (by omega) (by omega) (by omega)
      rcases Sym2.eq_iff.mp hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Γ.insideFlag_of_endpoint_inStrictInner Cy.hC_real.1 hstr hreal_z (Or.inr ⟨hlx, hly⟩)).2
      · exact (Γ.insideFlag_of_endpoint_inStrictInner Cy.hC_real.1 hstr hreal_z (Or.inl ⟨hlx, hly⟩)).2
    · have hstr := hPseg_int_inC m (by omega) (by omega) (by omega)
      rcases Sym2.eq_iff.mp hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Γ.insideFlag_of_endpoint_inStrictInner Cy.hC_real.1 hstr hreal_z (Or.inl ⟨hlx, hly⟩)).2
      · exact (Γ.insideFlag_of_endpoint_inStrictInner Cy.hC_real.1 hstr hreal_z (Or.inr ⟨hlx, hly⟩)).2
  have hC_star_sub_Cy : ∀ f, Γ.InsideFlag C_star f → Γ.InsideFlag Cy.C f := by
    intro f hf
    refine Γ.insideFlag_subset_of_edges_on_or_inside (fun z hz => ?_) hf
    obtain ⟨e, heL, hfz⟩ := (Γ.onCycle_iff_vCycleHasEdge hC_star_real hC_star_len hC_star_lab z).mp hz
    rcases (hL_star_e e).mp heL with he1 | he2
    · rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons, List.mem_cons,
        SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he1
      rcases he1 with (rfl | heW) | heP
      · left; exact (Γ.onCycle_iff_vCycleHasEdge Cy.hC_real Cy.hC_len Cy.hC_lab z).mpr
          ⟨_, (Cy.hL_edges _).mpr (Or.inl hedge0_inQ), hfz⟩
      · exact hW_star_valid.2.2.2.2.1 e heW z hfz
      · exact Or.inr (hPseg_edges_inC e heP z hfz)
    · left
      exact (Γ.onCycle_iff_vCycleHasEdge Cy.hC_real Cy.hC_len Cy.hC_lab z).mpr
        ⟨e, (Cy.hL_edges e).mpr (Or.inr (harc2_edges_PT e he2)), hfz⟩
  have hC_star_box : ∀ x, Γ.OnCycleVert C_star x →
      ∃ p : Fin (q + 4) × Fin (q + 4),
        r_A + 2 ≤ p.1.1 ∧ p.1.1 ≤ r_B + 2 ∧ c_L.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ c_R.1 + 2 ∧
        x ∈ W.ambCellV rev p.1 p.2 := by
    intro x hx
    rcases (hL_star_v x).mp ((hC_star_on x).mp hx) with h1 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1 with h1a | h1b
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1a
        rcases h1a with rfl | hxW
        · rcases bool_eq_false_or_true fromRight with hfr | hfr
          · exact ⟨(⟨ru.1 + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
              le_rfl, by dsimp only; omega, by simp only [q_end, hfr, Bool.false_eq_true, ↓reduceIte]; rw [← cellV_eq_ambCellV]; exact hru_c⟩
          · exact ⟨(⟨rv.1 + 2, by omega⟩, ⟨c_R.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, le_rfl, by simp only [q_end, hfr, ↓reduceIte]; rw [← cellV_eq_ambCellV]; exact hrv_c⟩
        · obtain ⟨r', c', hr1', hr2', hc1', hc2', hrc'⟩ := hW_star_valid.2.2.1 x hxW
          exact ⟨(⟨r'.1 + 2, by omega⟩, ⟨c'.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1b
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t x).mp h1b
        obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
        have hlo := hP.row_mono W rev hq c hk1 hk ha_cell hrP
        have hhi := hP.row_mono W rev hq c hk2 hk_t hrP hrt_c
        have hrt_le : rt.1 ≤ r_B := by
          obtain ⟨r', c', _, hr2', _, _, hrc'⟩ := hQ_int m_t hmt_le hmt0 hmtL
          have hmt_c : t ∈ W.cellV rev r' c' := hmt_eq ▸ hrc'
          have heq : (r', c') = (rt, c) := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev r' c' rt c hne) hmt_c hrt_c
          have hr : r' = rt := (Prod.mk.inj heq).1; omega
        exact ⟨(⟨rP.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩), by dsimp only at hlo ⊢; omega,
          by dsimp only at hhi ⊢; omega, by dsimp only; omega, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
    · exact (uArchCycle_box_out W rev r_A r_lo r_B hrA (by omega) c_L c_R hcLR U hu hv hQ_int Cy).1 x
        ((Cy.hC_on x).mpr ((Cy.hL_verts x).mpr (Or.inr (harc2_sub_PT x h2))))
  have hC_star_out := W.not_inClosedInner_outside_ambBoxV rev hC_star_real (by omega) (by omega) (by omega) (by omega) hC_star_box
  -- Step 6: Apply `exists_columnV_chord_split` to `P_mod` and walk `SameFaceSide C_star` from `u_int` to `v_bad`!
  obtain ⟨L_L, L_R, LeftC, RightC, _, _, hLC_real, hRC_real, _, _, _, _, hLeft_in, hRight_in, hLC_edge, hRC_edge⟩ :=
    W.exists_columnV_chord_split rev (by omega) c (by omega) (by omega) P_mod hPmod_orient
  let BadC := if fromRight then LeftC else RightC
  have hBad_real : Γ.IsRealCycle BadC := by rcases bool_eq_false_or_true fromRight with hfr | hfr <;> simp only [BadC, hfr, Bool.false_eq_true, ↓reduceIte] <;> assumption
  have hu_not_Bad : ¬ Γ.InClosedInner BadC u_int := by
    obtain ⟨r1, hr1, hr2, hu_c⟩ := hu_int_col
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [BadC, hfr, Bool.false_eq_true, ↓reduceIte] at hu_c ⊢
      exact (hLeft_in r1 ⟨c_L.1 + 1, by omega⟩ (by omega) (by omega) (by dsimp only; omega) u_int hu_c).2
    · simp only [BadC, hfr, ↓reduceIte] at hu_c ⊢
      exact (hRight_in r1 ⟨c_R.1 - 1, by omega⟩ (by omega) (by omega) (by dsimp only; omega) u_int hu_c).2
  have hv_in_Bad : Γ.InStrictInner BadC v_bad := by
    rcases bool_eq_false_or_true fromRight with hfr | hfr
    · simp only [BadC, hfr, Bool.false_eq_true, ↓reduceIte] at hcb_bad ⊢
      exact (hRight_in rb cb (by omega) (by omega) hcb_bad v_bad hvbad_c).1
    · simp only [BadC, hfr, ↓reduceIte] at hcb_bad ⊢
      exact (hLeft_in rb cb (by omega) (by omega) hcb_bad v_bad hvbad_c).1
  have hu_on_C_star : Γ.OnCycleVert C_star u_int := (hC_star_on u_int).mpr ((hL_star_v u_int).mpr (Or.inl
    ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (List.mem_cons_of_mem _ W_star.start_mem_support)))))
  have hv_on_C_star : Γ.OnCycleVert C_star v_bad := (hC_star_on v_bad).mpr ((hL_star_v v_bad).mpr (Or.inl
    ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (List.mem_cons_of_mem _ hvbad_W)))))
  obtain ⟨z_good, hzg_lab, hzg_in⟩ := Γ.exists_insideFlag_of_onCycleVert hC_star_real hu_on_C_star
  obtain ⟨z_bad, hzb_lab, hzb_in⟩ := Γ.exists_insideFlag_of_onCycleVert hC_star_real hv_on_C_star
  have hzg_notBad : ¬ Γ.InsideFlag BadC z_good := Γ.not_insideFlag_of_not_inClosedInner hu_not_Bad hzg_lab
  have hzb_Bad : Γ.InsideFlag BadC z_bad := Γ.inStrictInner_forall hBad_real.1 hv_in_Bad hzb_lab
  have hsf_gb : Γ.map.toMap.SameFaceSide C_star z_good z_bad :=
    Γ.sameFaceSide_of_insideFlags hC_star_real hzg_in hzb_in
  -- Extract a transition flag `f_cross` along `SameFaceSide C_star z_good z_bad`!
  obtain ⟨f_cross, hf_in, hf_notC_star, hf_onBad⟩ :=
    exists_transition_flag_of_sameFaceSide C_star BadC hsf_gb hzg_in hzg_notBad hzb_Bad
  -- Classify `f_cross` via `hLC_edge` / `hRC_edge`: cannot be on ambient collar, hence lies on `P_mod.edges`!
  have hf_on_Pmod : ∃ e ∈ P_mod.edges, Γ.flagOfEdge e f_cross := by
    have hcls : (∃ e ∈ P_mod.edges, Γ.flagOfEdge e f_cross) ∨
        (∃ w, Γ.map.lab f_cross = some w ∧
          ∃ p : Fin (q + 4) × Fin (q + 4),
            (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧
            w ∈ W.ambCellV rev p.1 p.2) := by
      rcases bool_eq_false_or_true fromRight with hfr | hfr
      · simp only [BadC, hfr, Bool.false_eq_true, ↓reduceIte] at hf_onBad; exact hRC_edge f_cross hf_onBad
      · simp only [BadC, hfr, ↓reduceIte] at hf_onBad; exact hLC_edge f_cross hf_onBad
    rcases hcls with h | ⟨w, hlw, p, hp, hwp⟩
    · exact h
    · exfalso
      have hout : ¬ Γ.InClosedInner C_star w := hC_star_out p (by omega) w hwp
      exact Γ.not_insideFlag_of_not_inClosedInner hout hlw hf_in
  obtain ⟨e_cross, he_Pmod, hfe_cross⟩ := hf_on_Pmod
  -- Step 7: Rule out `P[0..idx_0]`, `U.Q_A`, and `P[idx_a..k_t]`, forcing `e_cross ∈ P[k_t .. end].edges`!
  have he_in_tail : ∃ (m : ℕ) (hm : m < P.length), k_t ≤ m ∧
      e_cross = s(P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega),
                  P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    rcases hPmod_edges e_cross he_Pmod with h1 | hQA | h2
    · exfalso
      -- Every edge of `P[0 .. idx_0]` has its first endpoint `P[m]` (`m < idx_0`) strictly outside `InClosedInner Cy.C`!
      obtain ⟨m, hm, _, hm_lt, heq⟩ := (walkSlice_edges_iff P 0 idx_0 (Nat.zero_le _) (by omega) e_cross).mp h1
      have hPm_out : ¬ Γ.InClosedInner Cy.C (P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        -- `P[0 .. m]` avoids `Cy.C` and `P[0]` is in row `0 < r_A` (outside `InClosedInner Cy.C`)!
        set sl0 := walkSlice P 0 m (Nat.zero_le _) (by omega)
        have hP0_out : ¬ Γ.InClosedInner Cy.C uP :=
          (uArchCycle_box_out W rev r_A r_lo r_B hrA (by omega) c_L c_R hcLR U hu hv hQ_int Cy).2
            (⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩) (by dsimp only; omega) uP
            (by rw [← W.cellV_eq_ambCellV rev ⟨0, hq⟩ c]; exact hP.start_mem)
        have hsl0_av : ∀ z ∈ sl0.2.2.support, ¬ Γ.OnCycleVert Cy.C z := by
          intro z hz hon
          obtain ⟨k, hk, _, hk_le, rfl⟩ := (mem_walkSlice_support_iff P 0 m (Nat.zero_le _) (by omega) z).mp hz
          rcases (Cy.hL_verts _).mp ((Cy.hC_on _).mp hon) with hQ | hPT
          · exact hkt_min k hk (by omega) hQ
          · have hkT := hPT_sub_T _ hPT
            obtain ⟨rk, hrk⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
            rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hkT
            rcases hkT with (hL | hQA') | hR
            · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
              exact Finset.disjoint_left.mp (W.cellV_disj rev rk c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrk h'
            · exact hnot_before k hk (by omega) (List.mem_toFinset.mp hQA')
            · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
              exact Finset.disjoint_left.mp (W.cellV_disj rev rk c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrk h'
        have hiff := Γ.not_inClosedInner_iff_of_walk_avoiding Cy.hC_real.1 sl0.2.2 hsl0_av
        have hfst : sl0.1 = uP := (walkSlice_fst P 0 m (Nat.zero_le _) (by omega)).trans (walk_support_zero P)
        have hsnd : sl0.2.1 = P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
          walkSlice_snd P 0 m (Nat.zero_le _) (by omega)
        rw [hsnd, hfst] at hiff
        exact hiff.mp hP0_out
      -- Any flag of an edge incident to `P[m]` (`¬ InClosedInner Cy.C`) cannot lie in `InsideFlag Cy.C`!
      have hf_in_Cy : Γ.InsideFlag Cy.C f_cross := hC_star_sub_Cy f_cross hf_in
      rcases hfe_cross with ⟨_, x, y, hlx, hly, hxy⟩
      have hsym := heq.symm.trans hxy
      rcases Sym2.eq_iff.mp hsym with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact Γ.not_insideFlag_of_not_inClosedInner hPm_out (hlx.trans (congrArg some h1'.symm)) hf_in_Cy
      · have ht0_in : Γ.InsideFlag Cy.C (Γ.map.t0 f_cross) := fun h =>
          hf_in_Cy (Relation.EqvGen.trans _ _ _ h
            (Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle Cy.C)) _ _ (Or.inl (Or.inl rfl))).symm)
        exact Γ.not_insideFlag_of_not_inClosedInner hPm_out (hly.trans (congrArg some h1'.symm)) ht0_in
    · exfalso
      have honCy : Γ.map.toMap.OnCycle Cy.C f_cross :=
        (Γ.onCycle_iff_vCycleHasEdge Cy.hC_real Cy.hC_len Cy.hC_lab f_cross).mpr
          ⟨e_cross, (Cy.hL_edges e_cross).mpr (Or.inr (by
            rw [Cy.hPT_eq, SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append, List.mem_append,
              SimpleGraph.Walk.edges_reverse, List.mem_reverse, Cy.hqT_edges]
            exact Or.inl (Or.inr hQA))), hfe_cross⟩
      rcases honCy with ⟨c0, hc0, hse⟩
      have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere Cy.hC_real.1
      have hf_in_Cy : Γ.InsideFlag Cy.C f_cross := hC_star_sub_Cy f_cross hf_in
      have ht2_in_Cy : Γ.InsideFlag Cy.C (Γ.map.t2 f_cross) := hC_star_sub_Cy (Γ.map.t2 f_cross) fun hout =>
        hf_in (Relation.EqvGen.trans _ _ _ hout
          (Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C_star)) _ _ (Or.inr ⟨rfl, hf_notC_star⟩)).symm)
      have hsf_t0 : ∀ z, Γ.map.toMap.SameFaceSide Cy.C z (Γ.map.t0 z) := fun z =>
        Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle Cy.C)) _ _ (Or.inl (Or.inl rfl))
      have hM := Γ.map_valid.1.1
      rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with hf_eq | hf_eq | hf_eq | hf_eq
      · rw [hf_eq] at hf_in_Cy ht2_in_Cy
        rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
        · exact hf_in_Cy h
        · exact ht2_in_Cy h
      · rw [hf_eq] at hf_in_Cy ht2_in_Cy
        rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
        · exact hf_in_Cy (Relation.EqvGen.trans _ _ _ h (hsf_t0 c0))
        · have ht2' : Γ.InsideFlag Cy.C (Γ.map.t0 (Γ.map.t2 c0)) := by simpa only [hM.t0_t2] using ht2_in_Cy
          exact ht2' (Relation.EqvGen.trans _ _ _ h (hsf_t0 (Γ.map.t2 c0)))
      · rw [hf_eq] at hf_in_Cy ht2_in_Cy
        rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
        · have ht2' : Γ.InsideFlag Cy.C c0 := by simpa only [hM.t2_t2] using ht2_in_Cy
          exact ht2' h
        · exact hf_in_Cy h
      · rw [hf_eq] at hf_in_Cy ht2_in_Cy
        rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
        · have ht2' : Γ.InsideFlag Cy.C (Γ.map.t0 c0) := by
            have h1 : Γ.map.t2 (Γ.map.t2 (Γ.map.t0 c0)) = Γ.map.t0 c0 := hM.t2_t2 _
            have h2 : Γ.map.t0 (Γ.map.t2 c0) = Γ.map.t2 (Γ.map.t0 c0) := hM.t0_t2 c0
            rw [h2, h1] at ht2_in_Cy; exact ht2_in_Cy
          exact ht2' (Relation.EqvGen.trans _ _ _ h (hsf_t0 c0))
        · exact hf_in_Cy (Relation.EqvGen.trans _ _ _ h (hsf_t0 (Γ.map.t2 c0)))
    · obtain ⟨m, hm, hm1, _, heq⟩ := (walkSlice_edges_iff P idx_a P.length ha_le le_rfl e_cross).mp h2
      by_cases hlt : m < k_t
      · exfalso
        -- `e_cross` is an edge of `P_seg ⊆ arc1 ⊆ C_star`, contradicting `¬ OnCycle C_star f_cross`!
        have he_Pseg : e_cross ∈ P_seg.edges := by
          rw [show P_seg.edges = (walkSlice P idx_a k_t (le_of_lt ha_lt_kt) hk_t).2.2.edges by simp [P_seg, SimpleGraph.Walk.edges_copy]]
          exact (walkSlice_edges_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t e_cross).mpr ⟨m, hm, hm1, hlt, heq⟩
        have he_arc1 : e_cross ∈ arc1.edges := by
          rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
          exact Or.inr he_Pseg
        exact hf_notC_star ((Γ.onCycle_iff_vCycleHasEdge hC_star_real hC_star_len hC_star_lab f_cross).mpr
          ⟨e_cross, (hL_star_e e_cross).mpr (Or.inl he_arc1), hfe_cross⟩)
      · exact ⟨m, hm, by omega, heq⟩
  obtain ⟨m_e, hm_e, hme_ge, he_eq⟩ := he_in_tail
  -- Step 8: Extend `e_cross = s(P[m_e], P[m_e + 1])` maximally along `P` avoiding `C_star` to get chord `P_star`!
  have hnot_on_e : ¬ PlaneGraph.vCycleHasEdge L_star e_cross ∧
      ∀ z', Γ.flagOfEdge e_cross z' → Γ.InsideFlag C_star z' :=
    insideFlag_edge_of_not_onCycle hC_star_real hC_star_len hC_star_lab hfe_cross hf_notC_star hf_in
  have he_not_W_star : e_cross ∉ W_star.edges := fun h =>
    hnot_on_e.1 ((hL_star_e e_cross).mpr (Or.inl (by
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inl (Or.inr h))))
  -- Both `P[m_e]` and `P[m_e + 1]` lie in `InClosedInner C_star`:
  have hm_in_cl : Γ.InClosedInner C_star (P.support[m_e]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      Γ.InClosedInner C_star (P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    have hadj := walk_step_adj P m_e hm_e
    rcases hadj with ⟨z, hreal_z, hl1, hl2⟩
    have hfz : Γ.flagOfEdge e_cross z := ⟨hreal_z, _, _, hl1, hl2, he_eq⟩
    have hz_in : Γ.InsideFlag C_star z := hnot_on_e.2 z hfz
    have ht0_in : Γ.InsideFlag C_star (Γ.map.t0 z) := fun h =>
      hz_in (Relation.EqvGen.trans _ _ _ h
        (Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C_star)) _ _ (Or.inl (Or.inl rfl))).symm)
    constructor
    · by_contra hnot; exact Γ.not_insideFlag_of_not_inClosedInner hnot hl1 hz_in
    · by_contra hnot; exact Γ.not_insideFlag_of_not_inClosedInner hnot hl2 ht0_in
  -- `P[P.length] = vP` lies in row `q - 1 > r_B`, hence `¬ InClosedInner C_star vP`!
  have hvP_out : ¬ Γ.InClosedInner C_star vP :=
    hC_star_out (⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩) (by dsimp only; omega) vP
      (by have h := hP.end_mem; rw [cellV_eq_ambCellV] at h; dsimp only [ambCellV] at h ⊢
          convert h using 2; congr 1; exact Fin.ext (by dsimp only; omega))
  -- Therefore `P[m_e + 1 .. P.length]` MUST hit `C_star`! Pick `p_1 = max {k ≤ m_e | OnCycleVert C_star P[k]}`
  -- and `p_2 = min {k ≥ m_e + 1 | OnCycleVert C_star P[k]}`!
  have ht_on_C_star : Γ.OnCycleVert C_star t := (hC_star_on t).mpr ((hL_star_v t).mpr (Or.inl
    ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl (List.mem_cons_of_mem _ W_star.end_mem_support)))))
  let S_p1 := (Finset.Icc k_t m_e).filter fun k =>
    ∃ hk : k ≤ P.length, Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
  have hSp1_ne : S_p1.Nonempty := ⟨k_t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hme_ge⟩, hk_t, ht_on_C_star⟩⟩
  let p_1 := S_p1.max' hSp1_ne
  have hp1_mem := Finset.mem_filter.mp (Finset.max'_mem S_p1 hSp1_ne)
  have hp1_icc := Finset.mem_Icc.mp hp1_mem.1
  obtain ⟨hp1_le, hp1_on⟩ := hp1_mem.2
  let S_p2 := (Finset.Icc (m_e + 1) P.length).filter fun k =>
    ∃ hk : k ≤ P.length, Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
  have hSp2_ne : S_p2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    set slR := walkSlice P (m_e + 1) P.length (by omega) le_rfl
    have hslR_av : ∀ z ∈ slR.2.2.support, ¬ Γ.OnCycleVert C_star z := by
      intro z hz hon
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff P (m_e + 1) P.length (by omega) le_rfl z).mp hz
      have hmem : k ∈ S_p2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hk, hon⟩
      rw [hemp] at hmem; exact Finset.notMem_empty k hmem
    have hiff := Γ.not_inClosedInner_iff_of_walk_avoiding hC_star_real.1 slR.2.2 hslR_av
    have hfst : slR.1 = P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      walkSlice_fst P (m_e + 1) P.length (by omega) le_rfl
    have hsnd : slR.2.1 = vP := (walkSlice_snd P (m_e + 1) P.length (by omega) le_rfl).trans (walk_support_last P)
    rw [hsnd, hfst] at hiff
    exact hiff.mpr hvP_out hm_in_cl.2
  let p_2 := S_p2.min' hSp2_ne
  have hp2_mem := Finset.mem_filter.mp (Finset.min'_mem S_p2 hSp2_ne)
  have hp2_icc := Finset.mem_Icc.mp hp2_mem.1
  obtain ⟨hp2_le, hp2_on⟩ := hp2_mem.2
  -- Every vertex `P[k]` (`p_1 < k < p_2`) avoids `C_star`, hence lies in `InStrictInner C_star ⊆ InStrictInner Cy.C`!
  have hPstar_av : ∀ k (hk : k ≤ P.length), p_1 < k → k < p_2 →
      ¬ Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro k hk hk1 hk2 hon
    by_cases hkm : k ≤ m_e
    · have := Finset.le_max' S_p1 k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkm⟩, hk, hon⟩); omega
    · have := Finset.min'_le S_p2 k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk⟩, hk, hon⟩); omega
  have hPstar_in : ∀ k (hk : k ≤ P.length), p_1 < k → k < p_2 →
      Γ.InStrictInner C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro k hk hk1 hk2
    by_cases hkm : k ≤ m_e
    · set sl := walkSlice P k m_e hkm (by omega)
      have hiff := Γ.inStrictInner_iff_of_walk_avoiding hC_star_real.1 sl.2.2 fun z hz => by
        obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P k m_e hkm (by omega) z).mp hz
        exact hPstar_av j hj (by omega) (by omega)
      have hfst : sl.1 = P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        walkSlice_fst P k m_e hkm (by omega)
      have hsnd : sl.2.1 = P.support[m_e]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        walkSlice_snd P k m_e hkm (by omega)
      rw [hsnd, hfst] at hiff
      exact hiff.mpr (hm_in_cl.1.resolve_left (hPstar_av m_e (by omega) (by omega) (by omega)))
    · set sl := walkSlice P (m_e + 1) k (by omega) hk
      have hiff := Γ.inStrictInner_iff_of_walk_avoiding hC_star_real.1 sl.2.2 fun z hz => by
        obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P (m_e + 1) k (by omega) hk z).mp hz
        exact hPstar_av j hj (by omega) (by omega)
      have hfst : sl.1 = P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        walkSlice_fst P (m_e + 1) k (by omega) hk
      have hsnd : sl.2.1 = P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
        walkSlice_snd P (m_e + 1) k (by omega) hk
      rw [hsnd, hfst] at hiff
      exact hiff.mp (hm_in_cl.2.resolve_left (hPstar_av (m_e + 1) (by omega) (by omega) (by omega)))
  -- Both `P[p_1]` and `P[p_2]` lie on `W_star.support` (since `k_t ≤ p_1 < p_2`, no other part of `C_star` hits `P[k_t .. end]`)!
  have hon_to_W_star : ∀ k (hk : k ≤ P.length), k_t ≤ k →
      Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support := by
    intro k hk hge hon
    obtain ⟨rk, hrk⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
    rcases (hL_star_v _).mp ((hC_star_on _).mp hon) with h1 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1 with h1a | h1b
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1a
        rcases h1a with hqe | hxW
        · exfalso
          rcases bool_eq_false_or_true fromRight with hfr | hfr
          · simp only [q_end, hfr, Bool.false_eq_true, ↓reduceIte] at hqe
            exact Finset.disjoint_left.mp (W.cellV_disj rev rk c ru c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega))
              (hqe ▸ hrk) hru_c
          · simp only [q_end, hfr, ↓reduceIte] at hqe
            exact Finset.disjoint_left.mp (W.cellV_disj rev rk c rv c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega))
              (hqe ▸ hrk) hrv_c
        · exact hxW
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1b
        obtain ⟨k', hk', _, hk't, heq⟩ := (mem_walkSlice_support_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t _).mp h1b
        have hinj := List.nodup_iff_injective_getElem.mp hP.isPath.support_nodup
        have hkk' : k' = k := Fin.mk.inj (hinj (a₁ := ⟨k', by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq)
        have : k = k_t := by omega
        subst this; exact W_star.end_mem_support
    · exfalso
      have hkT := hPT_sub_T _ (harc2_sub_PT _ h2)
      rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hkT
      rcases hkT with (hL | hQA) | hR
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev rk c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrk h'
      · exact hnot_after k hk (by omega) (List.mem_toFinset.mp hQA)
      · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
        exact Finset.disjoint_left.mp (W.cellV_disj rev rk c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrk h'
  have hp1_W_star : P.support[p_1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support :=
    hon_to_W_star p_1 hp1_le hp1_icc.1 hp1_on
  have hp2_W_star : P.support[p_2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support :=
    hon_to_W_star p_2 hp2_le (by omega) hp2_on
  -- Step 9: Splice `P[p_1 .. p_2]` into `W_star` between `P[p_1]` and `P[p_2]` and contradict `hW_star_min`!
  obtain ⟨ia, hia, hia_eq⟩ := List.mem_iff_getElem.mp hp1_W_star
  obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hp2_W_star
  have hia_le : ia ≤ W_star.length := by rw [SimpleGraph.Walk.length_support] at hia; omega
  have hib_le : ib ≤ W_star.length := by rw [SimpleGraph.Walk.length_support] at hib; omega
  have hne_ab : ia ≠ ib := by
    intro h; subst h
    have hinj := List.nodup_iff_injective_getElem.mp hP.isPath.support_nodup
    have := Fin.mk.inj (hinj (a₁ := ⟨p_1, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨p_2, by rw [SimpleGraph.Walk.length_support]; omega⟩) (hia_eq.symm.trans hib_eq)); omega
  let a_idx := min ia ib
  let b_idx := max ia ib
  have hab_lt : a_idx < b_idx := by dsimp only [a_idx, b_idx]; omega
  set P_ch_raw := (walkSlice P p_1 p_2 (by omega) hp2_le).2.2
  have hPch_path : P_ch_raw.IsPath := walkSlice_isPath P p_1 p_2 (by omega) hp2_le hP.isPath
  let P_ch : Γ.adj.Walk (W_star.support[a_idx]'(by rw [SimpleGraph.Walk.length_support]; omega))
                        (W_star.support[b_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
    if hlt : ia < ib then
      P_ch_raw.copy ((walkSlice_fst P p_1 p_2 (by omega) hp2_le).trans (by
        have ha_eq : a_idx = ia := Nat.min_eq_left (le_of_lt hlt); simpa only [ha_eq] using hia_eq.symm))
        ((walkSlice_snd P p_1 p_2 (by omega) hp2_le).trans (by
          have hb_eq : b_idx = ib := Nat.max_eq_right (le_of_lt hlt); simpa only [hb_eq] using hib_eq.symm))
    else
      P_ch_raw.reverse.copy ((walkSlice_snd P p_1 p_2 (by omega) hp2_le).trans (by
        have ha_eq : a_idx = ib := Nat.min_eq_right (by omega); simpa only [ha_eq] using hib_eq.symm))
        ((walkSlice_fst P p_1 p_2 (by omega) hp2_le).trans (by
          have hb_eq : b_idx = ia := Nat.max_eq_left (by omega); simpa only [hb_eq] using hia_eq.symm))
  have hPch_supp : ∀ x, x ∈ P_ch.support ↔ ∃ (k : ℕ) (hk : k ≤ P.length), p_1 ≤ k ∧ k ≤ p_2 ∧
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
    intro x; dsimp only [P_ch]; split_ifs
    · rw [SimpleGraph.Walk.support_copy, mem_walkSlice_support_iff]
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse, mem_walkSlice_support_iff]
  have hPch_edges : ∀ e, e ∈ P_ch.edges → e ∈ P.edges ∧ ∀ z, Γ.flagOfEdge e z → Γ.InsideFlag Cy.C z := by
    intro e he
    have he_raw : e ∈ P_ch_raw.edges := by
      dsimp only [P_ch] at he; split_ifs at he
      · rwa [SimpleGraph.Walk.edges_copy] at he
      · rwa [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    refine ⟨walkSlice_edges_subset P p_1 p_2 (by omega) hp2_le e he_raw, fun z hfz => hC_star_sub_Cy z ?_⟩
    obtain ⟨k, hk, hk1, hk2, he_k⟩ := (walkSlice_edges_iff P p_1 p_2 (by omega) hp2_le e).mp he_raw
    by_cases hkp1 : k = p_1
    · by_cases hkp2 : k + 1 = p_2
      · -- Single edge `s(P[p_1], P[p_2]) = e_cross`!
        have hkm : k = m_e := by omega
        have he_eq' : e = e_cross := he_k.trans (by subst hkm; exact he_eq.symm)
        exact hnot_on_e.2 z (he_eq' ▸ hfz)
      · have hstr := hPstar_in (k + 1) (by omega) (by omega) (by omega)
        rcases hfz with ⟨hreal_z, x, y, hlx, hly, hxy⟩
        rcases Sym2.eq_iff.mp (he_k.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Γ.insideFlag_of_endpoint_inStrictInner hC_star_real.1 hstr hreal_z (Or.inr ⟨hlx, hly⟩)).2
        · exact (Γ.insideFlag_of_endpoint_inStrictInner hC_star_real.1 hstr hreal_z (Or.inl ⟨hlx, hly⟩)).2
    · have hstr := hPstar_in k (by omega) (by omega) (by omega)
      rcases hfz with ⟨hreal_z, x, y, hlx, hly, hxy⟩
      rcases Sym2.eq_iff.mp (he_k.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Γ.insideFlag_of_endpoint_inStrictInner hC_star_real.1 hstr hreal_z (Or.inl ⟨hlx, hly⟩)).2
      · exact (Γ.insideFlag_of_endpoint_inStrictInner hC_star_real.1 hstr hreal_z (Or.inr ⟨hlx, hly⟩)).2
  let W_pre : Γ.adj.Walk u_int (W_star.support[a_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
    (walkSlice W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega)).2.2.copy
      ((walkSlice_fst W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega)).trans (walk_support_zero W_star))
      (walkSlice_snd W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega))
  let W_suf : Γ.adj.Walk (W_star.support[b_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)) t :=
    (walkSlice W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl).2.2.copy
      (walkSlice_fst W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl)
      ((walkSlice_snd W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl).trans (walk_support_last W_star))
  let W_new : Γ.adj.Walk u_int t := (W_pre.append P_ch).append W_suf
  -- Prove `W_new` is a simple path (`P_ch` meets `W_star` ONLY at `W_star[a_idx]` and `W_star[b_idx]`)!
  have hPch_inter_W_star : ∀ x, x ∈ P_ch.support → x ∈ W_star.support →
      x = W_star.support[a_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∨
      x = W_star.support[b_idx]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro x hxP hxW
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hPch_supp x).mp hxP
    by_cases h1 : k = p_1
    · subst h1
      by_cases hlt : ia < ib
      · left; have : a_idx = ia := Nat.min_eq_left (le_of_lt hlt); simpa only [this] using hia_eq.symm
      · right; have : b_idx = ia := Nat.max_eq_left (by omega); simpa only [this] using hia_eq.symm
    · by_cases h2 : k = p_2
      · subst h2
        by_cases hlt : ia < ib
        · right; have : b_idx = ib := Nat.max_eq_right (le_of_lt hlt); simpa only [this] using hib_eq.symm
        · left; have : a_idx = ib := Nat.min_eq_right (by omega); simpa only [this] using hib_eq.symm
      · exfalso
        have hon : Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
          (hC_star_on _).mpr ((hL_star_v _).mpr (Or.inl ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr
            (Or.inl (List.mem_cons_of_mem _ hxW)))))
        exact hPstar_av k hk (by omega) (by omega) hon
  have hWpre_path : W_pre.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [W_pre, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) hW_star_valid.1).support_nodup)
  have hWsuf_path : W_suf.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [W_suf, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl hW_star_valid.1).support_nodup)
  have hPch_isPath : P_ch.IsPath := by
    dsimp only [P_ch]; split_ifs
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy] using hPch_path.support_nodup)
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using hPch_path.support_nodup)
  have hinjW := List.nodup_iff_injective_getElem.mp hW_star_valid.1.support_nodup
  have hpre_ch_p : (W_pre.append P_ch).IsPath := isPath_append_of_inter_eq W_pre P_ch hWpre_path hPch_isPath fun x hx1 hx2 => by
    rw [SimpleGraph.Walk.support_copy] at hx1
    obtain ⟨k, hk, _, hka, rfl⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) x).mp hx1
    rcases hPch_inter_W_star _ hx2 (List.getElem_mem _) with h | h
    · exact h
    · exfalso
      have := Fin.mk.inj (hinjW (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨b_idx, by rw [SimpleGraph.Walk.length_support]; omega⟩) h); omega
  have hWnew_path : W_new.IsPath := isPath_append_of_inter_eq (W_pre.append P_ch) W_suf hpre_ch_p hWsuf_path fun x hx1 hx2 => by
    rw [SimpleGraph.Walk.support_copy] at hx2
    obtain ⟨k, hk, hkb, _, rfl⟩ := (mem_walkSlice_support_iff W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl x).mp hx2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with h1 | h2
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k', hk', _, hk'a, heq⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) _).mp h1
      have := Fin.mk.inj (hinjW (a₁ := ⟨k', by rw [SimpleGraph.Walk.length_support]; omega⟩)
        (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq); omega
    · rcases hPch_inter_W_star _ h2 (List.getElem_mem _) with h | h
      · exfalso
        have := Fin.mk.inj (hinjW (a₁ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨a_idx, by rw [SimpleGraph.Walk.length_support]; omega⟩) h); omega
      · exact h
  -- Verify `ValidW W_new`!
  have hWnew_valid : ValidW W_new := by
    refine ⟨hWnew_path, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h12 | h2
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with h1 | hPch
        · rw [SimpleGraph.Walk.support_copy] at h1
          obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) x).mp h1
          exact hW_star_valid.2.1 _ (List.getElem_mem _)
        · obtain ⟨k, _, _, _, rfl⟩ := (hPch_supp x).mp hPch
          exact Or.inr (List.getElem_mem _)
      · rw [SimpleGraph.Walk.support_copy] at h2
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl x).mp h2
        exact hW_star_valid.2.1 _ (List.getElem_mem _)
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h12 | h2
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with h1 | hPch
        · rw [SimpleGraph.Walk.support_copy] at h1
          obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) x).mp h1
          exact hW_star_valid.2.2.1 _ (List.getElem_mem _)
        · obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hPch_supp x).mp hPch
          obtain ⟨r1, c1, hr11, hr12, _, _, h1c⟩ := hW_star_valid.2.2.1 _ hp1_W_star
          obtain ⟨r2, c2, hr21, hr22, _, _, h2c⟩ := hW_star_valid.2.2.1 _ hp2_W_star
          obtain ⟨rp1, hrp1⟩ := hP.in_col (List.getElem_mem (n := p_1) (by rw [SimpleGraph.Walk.length_support]; omega))
          obtain ⟨rp2, hrp2⟩ := hP.in_col (List.getElem_mem (n := p_2) (by rw [SimpleGraph.Walk.length_support]; omega))
          obtain ⟨rk, hrk⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
          have e1 : (r1, c1) = (rp1, c) := by by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) h1c hrp1
          have e2 : (r2, c2) = (rp2, c) := by by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) h2c hrp2
          have hlo := hP.row_mono W rev hq c hk1 hk hrp1 hrk
          have hhi := hP.row_mono W rev hq c hk2 hp2_le hrk hrp2
          have hr1_eq : r1 = rp1 := (Prod.mk.inj e1).1
          have hr2_eq : r2 = rp2 := (Prod.mk.inj e2).1
          exact ⟨rk, c, by omega, by omega, by omega, by omega, hrk⟩
      · rw [SimpleGraph.Walk.support_copy] at h2
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl x).mp h2
        exact hW_star_valid.2.2.1 _ (List.getElem_mem _)
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h12 | h2
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with h1 | hPch
        · rw [SimpleGraph.Walk.support_copy] at h1
          obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) x).mp h1
          exact hW_star_valid.2.2.2.1 _ (List.getElem_mem _)
        · obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hPch_supp x).mp hPch
          by_cases h1 : k = p_1
          · subst h1; exact hW_star_valid.2.2.2.1 _ hp1_W_star
          · by_cases h2 : k = p_2
            · subst h2; exact hW_star_valid.2.2.2.1 _ hp2_W_star
            · have hstr := hPstar_in k hk (by omega) (by omega)
              rcases hstr with ⟨hxv, _, f0, hlf0, hf0_in⟩
              by_cases hon : Γ.OnCycleVert Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
              · exact Or.inl hon
              · exact Or.inr ⟨hxv, hon, f0, hlf0, hC_star_sub_Cy f0 hf0_in⟩
      · rw [SimpleGraph.Walk.support_copy] at h2
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl x).mp h2
        exact hW_star_valid.2.2.2.1 _ (List.getElem_mem _)
    · intro e he z hfz
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with (h1 | hPch) | h2
      · exact hW_star_valid.2.2.2.2.1 e (walkSlice_edges_subset W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) e
          (by simpa [W_pre, SimpleGraph.Walk.edges_copy] using h1)) z hfz
      · exact Or.inr ((hPch_edges e hPch).2 z hfz)
      · exact hW_star_valid.2.2.2.2.1 e (walkSlice_edges_subset W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl e
          (by simpa [W_suf, SimpleGraph.Walk.edges_copy] using h2)) z hfz
    · intro k hk hmem
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hmem with h12 | h2
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with h1 | hPch
        · rw [SimpleGraph.Walk.support_copy] at h1
          obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) _).mp h1
          exact hW_star_valid.2.2.2.2.2 k hk (heq ▸ List.getElem_mem _)
        · obtain ⟨k', hk', hk1', _, heq⟩ := (hPch_supp _).mp hPch
          have hinjP := List.nodup_iff_injective_getElem.mp hP.isPath.support_nodup
          have hkk' : k' = k := Fin.mk.inj (hinjP (a₁ := ⟨k', by rw [SimpleGraph.Walk.length_support]; omega⟩)
            (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq)
          omega
      · rw [SimpleGraph.Walk.support_copy] at h2
        obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl _).mp h2
        exact hW_star_valid.2.2.2.2.2 k hk (heq ▸ List.getElem_mem _)
  -- Step 10: Prove `edgeCost W_new < edgeCost W_star`!
  -- Because `W_star.edges = W_pre.edges ++ W_mid.edges ++ W_suf.edges`,
  -- `W_new.edges = W_pre.edges ++ P_ch.edges ++ W_suf.edges`,
  -- `P_ch.edges` has 0 edges outside `P.edges`, and `W_mid` has `≥ 1` edge outside `P.edges`!
  set W_mid := (walkSlice W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)).2.2
  have hWmid_has_nonP : ∃ e ∈ W_mid.edges, e ∉ P.edges := by
    by_contra hall
    push Not at hall
    -- Every edge of `W_mid` lies in `P.edges`; by `simple_path_edges_of_sub_path`, `e_cross ∈ W_mid.edges`!
    have hWmid_p : W_mid.IsPath := walkSlice_isPath W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega) hW_star_valid.1
    have hq_path : ∃ q : Γ.adj.Walk (P.support[p_1]'(by rw [SimpleGraph.Walk.length_support]; omega))
                                    (P.support[p_2]'(by rw [SimpleGraph.Walk.length_support]; omega)),
        q.IsPath ∧ (∀ e ∈ q.edges, e ∈ P.edges) ∧ (∀ e ∈ q.edges, e ∈ W_mid.edges) := by
      by_cases hlt : ia < ib
      · have ha' : a_idx = ia := Nat.min_eq_left (le_of_lt hlt)
        have hb' : b_idx = ib := Nat.max_eq_right (le_of_lt hlt)
        refine ⟨W_mid.copy ((walkSlice_fst W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)).trans
              (by simpa only [ha'] using hia_eq))
            ((walkSlice_snd W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)).trans
              (by simpa only [hb'] using hib_eq)),
          SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy] using hWmid_p.support_nodup),
          fun e he => hall e (by rwa [SimpleGraph.Walk.edges_copy] at he),
          fun e he => by rwa [SimpleGraph.Walk.edges_copy] at he⟩
      · have ha' : a_idx = ib := Nat.min_eq_right (by omega)
        have hb' : b_idx = ia := Nat.max_eq_left (by omega)
        refine ⟨W_mid.reverse.copy ((walkSlice_snd W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)).trans
              (by simpa only [hb'] using hia_eq))
            ((walkSlice_fst W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)).trans
              (by simpa only [ha'] using hib_eq)),
          SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using hWmid_p.support_nodup),
          fun e he => hall e (by rwa [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he),
          fun e he => by rwa [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he⟩
    obtain ⟨q, hq_p, hq_P, hq_mid⟩ := hq_path
    have he_in_q := simple_path_edges_of_sub_path P hP.isPath hp1_le hp2_le (by omega) rfl rfl q hq_p hq_P
      m_e hm_e hp1_icc.2 (by omega)
    exact he_not_W_star (walkSlice_edges_subset W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega) _
      (he_eq ▸ hq_mid _ he_in_q))
  -- Exact edge decomposition of `W_star.edges` vs `W_new.edges` (via `walkSlice_edges_iff` + `Nodup` edge counts):
  have hcost_lt : edgeCost W_new < edgeCost W_star := by
    dsimp only [edgeCost, W_new]
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have hPch_zero : (P_ch.edges.filter fun e => decide (e ∉ P.edges)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; simp [(hPch_edges e he).1]
    rw [hPch_zero, Nat.add_zero]
    -- Show `W_star.edges = W_pre.edges ++ W_mid.edges ++ W_suf.edges`!
    have hdecomp : W_star.edges = W_pre.edges ++ W_mid.edges ++ W_suf.edges := by
      have hws_e : ∀ {s' t' : ℕ} (w : Γ.adj.Walk s' t') (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length),
          (walkSlice w a b hab hb).2.2.edges = (w.edges.drop a).take (b - a) := by
        intro s' t' w a b hab hb
        have h1 : (walkSlice w a b hab hb).2.2.edges.length = b - a := by
          rw [SimpleGraph.Walk.length_edges, walkSlice_len]
        have h2 : ((w.edges.drop a).take (b - a)).length = b - a := by
          rw [List.length_take, List.length_drop, SimpleGraph.Walk.length_edges]; omega
        have hedge_get : ∀ {u' v' : ℕ} (p : Γ.adj.Walk u' v') (i : ℕ) (hi : i < p.length),
            p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; exact hi) =
              s(p.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega),
                p.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
          intro u' v' p; induction p with
          | nil => intro i hi; simp at hi
          | @cons x y z hxy rest ih =>
            intro i hi; cases i with
            | zero =>
              simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_zero,
                SimpleGraph.Walk.support_cons, List.getElem_cons_succ, walk_support_zero]
            | succ i' =>
              simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ, SimpleGraph.Walk.support_cons]
              exact ih i' (by simp at hi; omega)
        refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
        have hi_lt : i < b - a := by omega
        rw [List.getElem_take, List.getElem_drop]
        have hl := walkSlice_len w a b hab hb
        rw [hedge_get (walkSlice w a b hab hb).2.2 i (by omega),
            hedge_get w (a + i) (by omega),
            walkSlice_getElem w a b hab hb i (by omega),
            walkSlice_getElem w a b hab hb (i + 1) (by omega)]
        simp only [Nat.add_assoc]
      have h1 : W_pre.edges = W_star.edges.take a_idx := by
        simpa [W_pre, SimpleGraph.Walk.edges_copy] using hws_e W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega)
      have h2 : W_mid.edges = (W_star.edges.drop a_idx).take (b_idx - a_idx) :=
        hws_e W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)
      have h3 : W_suf.edges = W_star.edges.drop b_idx := by
        have h := hws_e W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl
        have htk : (W_star.edges.drop b_idx).take (W_star.length - b_idx) = W_star.edges.drop b_idx :=
          List.take_of_length_le (by rw [List.length_drop, SimpleGraph.Walk.length_edges])
        simpa [W_suf, SimpleGraph.Walk.edges_copy, htk] using h
      rw [h1, h2, h3, List.append_assoc]
      have hmid_suf : (W_star.edges.drop a_idx).take (b_idx - a_idx) ++ W_star.edges.drop b_idx = W_star.edges.drop a_idx := by
        have hd : W_star.edges.drop b_idx = (W_star.edges.drop a_idx).drop (b_idx - a_idx) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hd, List.take_append_drop]
      rw [hmid_suf, List.take_append_drop]
    rw [hdecomp, List.filter_append, List.filter_append, List.length_append, List.length_append]
    obtain ⟨e0, he0_mid, he0_notP⟩ := hWmid_has_nonP
    have hpos : 0 < (W_mid.edges.filter fun e => decide (e ∉ P.edges)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he0_mid, decide_eq_true he0_notP⟩)
    omega
  exact hW_star_min W_new hWnew_valid hcost_lt

/-! ## Part 4: Nested Arches and Quadrant Crossing Rerouting (`reroute_quadrant_crossings`) -/

/-- Whether quadrant `y` lies in the bottom half of a `2q`-workspace (`rev = true`). -/
@[expose] public def quadrantRev (y : Quadrant) : Bool :=
  match y with
  | .upLeft | .upRight => false
  | .downLeft | .downRight => true

/-- Column index of `Frame[ℓ]` in quadrant `y` of a `2q`-workspace. -/
@[expose] public def quadrantFrameCol (q ℓ : ℕ) (y : Quadrant) : ℕ :=
  match y with
  | .upLeft | .downLeft => q - 1 - ℓ
  | .upRight | .downRight => q + ℓ


private theorem quadrantFrameCol_bounds {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ) (y : Quadrant) :
    d₁ ≤ quadrantFrameCol q ℓ y ∧ quadrantFrameCol q ℓ y + d₁ < 2 * q := by
  cases y <;> dsimp only [quadrantFrameCol] <;> omega

private theorem quadrant_vacant_to_V {q ℓ d₁ α : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁α : d₁ + α < ℓ)
    (y : Quadrant) (r c : Fin (2 * q)) (hqy : inQuadrant q y r c) (hvr : vacantRow q ℓ d₁ α r) :
    q - ℓ + d₁ ≤ (flipRow (2 * q) (quadrantRev y) r).1 ∧
    (flipRow (2 * q) (quadrantRev y) r).1 ≤ q - 1 := by
  cases y <;> simp only [quadrantRev, inQuadrant, vacantRow, flipRow, Bool.false_eq_true, ↓reduceIte] at hqy hvr ⊢ <;> omega

private theorem quadrant_V_to_quad {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (y : Quadrant) (r c : Fin (2 * q)) (hr : r.1 < q)
    (hc1 : quadrantFrameCol q ℓ y - d₁ ≤ c.1) (hc2 : c.1 ≤ quadrantFrameCol q ℓ y + d₁) :
    inQuadrant q y (flipRow (2 * q) (quadrantRev y) r) c := by
  cases y <;> simp only [quadrantRev, inQuadrant, flipRow, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢ <;> omega

private theorem quadrant_V_to_strictBand_aux {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (y : Quadrant) (r c : Fin (2 * q))
    (hr1 : q - 1 - ℓ < r.1) (hr2 : r.1 < q)
    (hc1 : quadrantFrameCol q ℓ y - d₁ < c.1) (hc2 : c.1 < quadrantFrameCol q ℓ y + d₁) :
    ∃ t, ℓ - d₁ < t ∧ t < ℓ + d₁ ∧ inFrame q t (flipRow (2 * q) (quadrantRev y) r) c := by
  let tr := q - 1 - r.1
  let tc := match y with | .upLeft | .downLeft => q - 1 - c.1 | .upRight | .downRight => c.1 - q
  refine ⟨max tr tc, ?_, ?_, ?_, ?_⟩
  · cases y <;> dsimp only [tr, tc, quadrantFrameCol] at hr1 hr2 hc1 hc2 ⊢ <;> omega
  · cases y <;> dsimp only [tr, tc, quadrantFrameCol] at hr1 hr2 hc1 hc2 ⊢ <;> omega
  · cases y <;> dsimp only [tr, tc, quadrantFrameCol] at hr1 hr2 hc1 hc2 ⊢ <;> omega
  · by_cases hle : tr ≤ tc
    · have ht : max tr tc = tc := Nat.max_eq_right hle
      rw [ht]
      cases y <;> simp only [quadrantRev, flipRow, tr, tc, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hle hr1 hr2 hc1 hc2 ⊢
      · right; right; left; omega
      · right; right; right; omega
      · right; right; left; omega
      · right; right; right; omega
    · have ht : max tr tc = tr := Nat.max_eq_left (by omega)
      rw [ht]
      cases y <;> simp only [quadrantRev, flipRow, tr, tc, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hle hr1 hr2 hc1 hc2 ⊢
      · left; omega
      · left; omega
      · right; left; omega
      · right; left; omega

private theorem quadrant_V_inFrame_iff {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (y : Quadrant) (r c : Fin (2 * q))
    (hr1 : q - 1 - ℓ < r.1) (hr2 : r.1 < q)
    (hc1 : quadrantFrameCol q ℓ y - d₁ < c.1) (hc2 : c.1 < quadrantFrameCol q ℓ y + d₁) :
    inFrame q ℓ (flipRow (2 * q) (quadrantRev y) r) c ↔ c.1 = quadrantFrameCol q ℓ y := by
  constructor
  · rintro ⟨_, hf | hf | hf | hf⟩ <;>
      (cases y <;> simp only [quadrantRev, flipRow, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hf hr1 hr2 hc1 hc2 ⊢ <;> omega)
  · intro hce
    refine ⟨by omega, ?_⟩
    cases y <;> simp only [quadrantRev, flipRow, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hce hr1 hr2 ⊢
    · right; right; left; omega
    · right; right; right; omega
    · right; right; left; omega
    · right; right; right; omega

private theorem quadrant_wCol_in_band3 {q ℓ d₃ k : ℕ} (hℓd₃ : ℓ + d₃ < q) (hd₃ℓ : d₃ < ℓ) (hk : k < d₃)
    (y : Quadrant) :
    ∃ t, ℓ - d₃ ≤ t ∧ t ≤ ℓ + d₃ ∧ quadrantFrameCol q ℓ y - d₃ + (k + 1) = regretFrameCol q y t := by
  cases y <;> dsimp only [quadrantFrameCol, regretFrameCol]
  · exact ⟨ℓ + d₃ - (k + 1), by omega, by omega, by omega⟩
  · exact ⟨ℓ - d₃ + (k + 1), by omega, by omega, by omega⟩
  · exact ⟨ℓ + d₃ - (k + 1), by omega, by omega, by omega⟩
  · exact ⟨ℓ - d₃ + (k + 1), by omega, by omega, by omega⟩

private theorem quadrant_eCol_in_band3 {q ℓ d₃ k : ℕ} (hℓd₃ : ℓ + d₃ < q) (hd₃ℓ : d₃ < ℓ) (hk : k < d₃)
    (y : Quadrant) :
    ∃ t, ℓ - d₃ ≤ t ∧ t ≤ ℓ + d₃ ∧ quadrantFrameCol q ℓ y + d₃ - (k + 1) = regretFrameCol q y t := by
  cases y <;> dsimp only [quadrantFrameCol, regretFrameCol]
  · exact ⟨ℓ - d₃ + (k + 1), by omega, by omega, by omega⟩
  · exact ⟨ℓ + d₃ - (k + 1), by omega, by omega, by omega⟩
  · exact ⟨ℓ - d₃ + (k + 1), by omega, by omega, by omega⟩
  · exact ⟨ℓ + d₃ - (k + 1), by omega, by omega, by omega⟩

private theorem quadrant_not_vacant_of_small {q ℓ d₁ α : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁α : d₁ + α < ℓ)
    (y : Quadrant) (r : Fin (2 * q)) (hr : r.1 < q - ℓ + d₁) :
    ¬ vacantRow q ℓ d₁ α (flipRow (2 * q) (quadrantRev y) r) := by
  intro hvr
  cases y <;> simp only [quadrantRev, flipRow, vacantRow, Bool.false_eq_true, ↓reduceIte] at hvr hr <;> omega

private theorem quadrant_archRow_frameSide {q ℓ d₃ k : ℕ} (hℓd₃ : ℓ + d₃ < q) (hd₃ℓ : d₃ < ℓ) (hk : k < d₃)
    (y : Quadrant) :
    inFrame q ℓ (flipRow (2 * q) (quadrantRev y) ⟨q - ℓ + (k + 1), by omega⟩)
      ⟨quadrantFrameCol q ℓ y, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ ∧
    frameSide q ℓ (flipRow (2 * q) (quadrantRev y) ⟨q - ℓ + (k + 1), by omega⟩)
      ⟨quadrantFrameCol q ℓ y, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ =
      (match y with | .upLeft | .downLeft => .left | .upRight | .downRight => .right) := by
  cases y
  · constructor
    · refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by simp [quadrantFrameCol], ?_, ?_⟩))⟩ <;>
        (simp only [quadrantRev, flipRow, Bool.false_eq_true, ↓reduceIte]; omega)
    · have h1 : q - ℓ + (k + 1) ≠ q - 1 - ℓ := by omega
      have h2 : q - ℓ + (k + 1) ≠ q + ℓ := by omega
      have h3 : q - 1 - ℓ ≠ q + ℓ := by omega
      simp only [quadrantRev, flipRow, quadrantFrameCol, frameSide, Bool.false_eq_true, ↓reduceIte, h1, h2, h3]
  · constructor
    · refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by simp [quadrantFrameCol], ?_, ?_⟩))⟩ <;>
        (simp only [quadrantRev, flipRow, Bool.false_eq_true, ↓reduceIte]; omega)
    · have h1 : q - ℓ + (k + 1) ≠ q - 1 - ℓ := by omega
      have h2 : q - ℓ + (k + 1) ≠ q + ℓ := by omega
      simp only [quadrantRev, flipRow, quadrantFrameCol, frameSide, Bool.false_eq_true, ↓reduceIte, h1, h2]
  · constructor
    · refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by simp [quadrantFrameCol], ?_, ?_⟩))⟩ <;>
        (simp only [quadrantRev, flipRow, ↓reduceIte]; omega)
    · have h1 : 2 * q - 1 - (q - ℓ + (k + 1)) ≠ q - 1 - ℓ := by omega
      have h2 : 2 * q - 1 - (q - ℓ + (k + 1)) ≠ q + ℓ := by omega
      have h3 : q - 1 - ℓ ≠ q + ℓ := by omega
      simp only [quadrantRev, flipRow, quadrantFrameCol, frameSide, ↓reduceIte, h1, h2, h3]
  · constructor
    · refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by simp [quadrantFrameCol], ?_, ?_⟩))⟩ <;>
        (simp only [quadrantRev, flipRow, ↓reduceIte]; omega)
    · have h1 : 2 * q - 1 - (q - ℓ + (k + 1)) ≠ q - 1 - ℓ := by omega
      have h2 : 2 * q - 1 - (q - ℓ + (k + 1)) ≠ q + ℓ := by omega
      simp only [quadrantRev, flipRow, quadrantFrameCol, frameSide, ↓reduceIte, h1, h2]

private theorem walk_append_getElem {V : Type*} {G : SimpleGraph V} {u1 u2 u3 : V}
    (p₁ : G.Walk u1 u2) (p₂ : G.Walk u2 u3) (i : ℕ) (hi : i ≤ (p₁.append p₂).length) :
    ((h : i ≤ p₁.length) → (p₁.append p₂).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      p₁.support[i]'(by rw [SimpleGraph.Walk.length_support p₁]; omega)) ∧
    (p₁.length ≤ i → (p₁.append p₂).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      p₂.support[i - p₁.length]'(by rw [SimpleGraph.Walk.length_support p₂]; have := SimpleGraph.Walk.length_append p₁ p₂; omega)) := by
  have hcat : (p₁.append p₂).support = p₁.support.dropLast ++ p₂.support :=
    SimpleGraph.Walk.support_append_eq_support_dropLast_append p₁ p₂
  have hdl : p₁.support.dropLast.length = p₁.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
  have hlp := SimpleGraph.Walk.length_append p₁ p₂
  constructor
  · intro hle
    by_cases hlt : i < p₁.length
    · trans (p₁.support.dropLast ++ p₂.support)[i]'(by rw [← hcat, SimpleGraph.Walk.length_support]; omega)
      · congr 1
      · rw [List.getElem_append_left (by omega)]; exact List.getElem_dropLast (by omega)
    · have hi_eq : i = p₁.length := by omega
      subst hi_eq
      trans (p₁.support.dropLast ++ p₂.support)[p₁.length]'(by rw [← hcat, SimpleGraph.Walk.length_support]; omega)
      · congr 1
      · rw [List.getElem_append_right (by omega)]
        simp only [hdl, Nat.sub_self, walk_support_zero, walk_support_last]
  · intro hge
    trans (p₁.support.dropLast ++ p₂.support)[i]'(by rw [← hcat, SimpleGraph.Walk.length_support]; omega)
    · congr 1
    · rw [List.getElem_append_right (by omega)]; congr 1; omega

set_option maxHeartbeats 800000 in
/-- **Main Quadrant Rerouting Theorem** (`[FLPSZ, Lemma 11.6]` planar core):
Given `β'` internally vertex-disjoint crossing paths `Q i` (`i : Fin β'`) in quadrant `y` of a
`2q`-workspace `W` (with `ℓ + d₁ < q`, `d₃ < d₁`, `d₁ + α < ℓ`, `β' < d₃`), each going from column
`c_L = c_ℓ - d₁` to column `c_R = c_ℓ + d₁` in vacant rows `vacantRow q ℓ d₁ α` with internal
vertices in `W.strictBandVerts ℓ d₁`, constructs `β'` **strictly pairwise vertex-disjoint** simple
paths `Y i` connecting `(Q i)[1]` to `(Q i)[len - 1]` such that:
1. Every `Y i` is a simple path in `Γ.adj`,
2. Distinct `Y i, Y j` are vertex-disjoint,
3. Every vertex of `Y i` lies in `W.strictBandVerts ℓ d₁` and quadrant `y`,
4. Every vertex of `Y i` in `W.frameVerts ℓ` lies in a SINGLE cell `(r_i, c_ℓ)` of `Frame[ℓ]`
   (a left-noose if `y ∈ {upLeft, downLeft}`, a right-noose if `y ∈ {upRight, downRight}`),
5. The indices of `Y i` in `W.frameVerts ℓ` form a SINGLE nonempty contiguous interval `[a_i, b_i]`,
6. Distinct `i ≠ j` have distinct cells `r_i ≠ r_j` on `Frame[ℓ]`,
7. Every vertex `x ∈ (Y i).support` is either an internal vertex of `Q i`, or lies in
   `W.frameBandVerts ℓ d₃`, or lies in a non-vacant row (`¬ vacantRow q ℓ d₁ α`). -/
public theorem reroute_quadrant_crossings {Γ : PlaneGraph} {q : ℕ}
    (W : Workspace Γ (2 * q)) {ℓ d₁ d₃ α β' : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₁ : d₃ < d₁) (hd₁α : d₁ + α < ℓ) (hβ' : β' < d₃)
    (y : Quadrant)
    (uV vV : Fin β' → ℕ) (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i))
    (hQ_path : ∀ i, (Q i).IsPath)
    (hQ_len : ∀ i, 2 ≤ (Q i).length)
    (hu : ∀ i, ∃ r : Fin (2 * q), inQuadrant q y r ⟨quadrantFrameCol q ℓ y - d₁, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ ∧
      vacantRow q ℓ d₁ α r ∧ uV i ∈ W.cell r ⟨quadrantFrameCol q ℓ y - d₁, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩)
    (hv : ∀ i, ∃ r : Fin (2 * q), inQuadrant q y r ⟨quadrantFrameCol q ℓ y + d₁, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ ∧
      vacantRow q ℓ d₁ α r ∧ vV i ∈ W.cell r ⟨quadrantFrameCol q ℓ y + d₁, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩)
    (hQ_int : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      ∃ r c : Fin (2 * q), inQuadrant q y r c ∧ vacantRow q ℓ d₁ α r ∧
        quadrantFrameCol q ℓ y - d₁ < c.1 ∧ c.1 < quadrantFrameCol q ℓ y + d₁ ∧
        (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c)
    (hQ_disj : ∀ i j : Fin β', i ≠ j →
      ∀ k₁ (hk₁ : k₁ ≤ (Q i).length), 0 < k₁ → k₁ < (Q i).length →
      ∀ k₂ (hk₂ : k₂ ≤ (Q j).length), 0 < k₂ → k₂ < (Q j).length →
        (Q i).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
        (Q j).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) :
    ∃ (Y : ∀ i : Fin β', Γ.adj.Walk
        ((Q i).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega))
        ((Q i).support[(Q i).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega)))
      (rowOf : Fin β' → Fin (2 * q)),
      (∀ i, (Y i).IsPath) ∧
      (∀ i j : Fin β', i ≠ j → ∀ x ∈ (Y i).support, x ∉ (Y j).support) ∧
      (∀ i, ∀ x ∈ (Y i).support, x ∈ W.strictBandVerts ℓ d₁ ∧
        ∃ r c : Fin (2 * q), inQuadrant q y r c ∧ x ∈ W.cell r c) ∧
      (∀ i, inFrame q ℓ (rowOf i) ⟨quadrantFrameCol q ℓ y, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ ∧
        inQuadrant q y (rowOf i) ⟨quadrantFrameCol q ℓ y, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ ∧
        frameSide q ℓ (rowOf i) ⟨quadrantFrameCol q ℓ y, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩ =
          (match y with | .upLeft | .downLeft => .left | .upRight | .downRight => .right)) ∧
      (∀ i j : Fin β', i ≠ j → rowOf i ≠ rowOf j) ∧
      (∀ i, ∃ (a b : ℕ) (_ : a ≤ b) (_ : b ≤ (Y i).length),
        (∀ k (hk : k ≤ (Y i).length),
          (Y i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ a ≤ k ∧ k ≤ b) ∧
        (∀ k (hk : k ≤ (Y i).length), a ≤ k → k ≤ b →
          (Y i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
            W.cell (rowOf i) ⟨quadrantFrameCol q ℓ y, by cases y <;> dsimp only [quadrantFrameCol] <;> omega⟩)) ∧
      (∀ i, ∀ x ∈ (Y i).support,
        (∃ (k : ℕ) (hk : k ≤ (Q i).length), 0 < k ∧ k < (Q i).length ∧
          (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
        x ∈ W.frameBandVerts ℓ d₃ ∨
        ∃ r c : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r ∧ x ∈ W.cell r c) := by
  classical
  -- Handle `β' = 0` vacuously!
  by_cases hβ0 : β' = 0
  · subst hβ0
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  -- Now `1 ≤ β'`, hence `2 ≤ d₃` and `3 ≤ d₁`!
  let rev := quadrantRev y
  have hc_ℓ_b := quadrantFrameCol_bounds hℓd₁ (by omega) y
  let c_ℓ : Fin (2 * q) := ⟨quadrantFrameCol q ℓ y, by omega⟩
  have hc_ℓ_lo : d₁ ≤ c_ℓ.1 := hc_ℓ_b.1
  have hc_ℓ_hi : c_ℓ.1 + d₁ < 2 * q := hc_ℓ_b.2
  let c_L : Fin (2 * q) := ⟨c_ℓ.1 - d₁, by omega⟩
  let c_R : Fin (2 * q) := ⟨c_ℓ.1 + d₁, by omega⟩
  let r_A : ℕ := q - 1 - ℓ
  let r_lo : ℕ := q - ℓ + d₁
  let r_B : ℕ := q - 1
  -- Coordinate translation between `(inQuadrant q y ∧ vacantRow q ℓ d₁ α)` and `cellV rev [r_lo, r_B]`!
  have hvac_to_V : ∀ (r c : Fin (2 * q)), inQuadrant q y r c → vacantRow q ℓ d₁ α r →
      r_lo ≤ (flipRow (2 * q) rev r).1 ∧ (flipRow (2 * q) rev r).1 ≤ r_B :=
    fun r c hqy hvr => quadrant_vacant_to_V hℓd₁ hd₁α y r c hqy hvr
  have hV_to_quad : ∀ (r c : Fin (2 * q)), r.1 < q → c_L.1 ≤ c.1 → c.1 ≤ c_R.1 →
      inQuadrant q y (flipRow (2 * q) rev r) c :=
    fun r c hr hc1 hc2 => quadrant_V_to_quad hℓd₁ (by omega) y r c hr hc1 hc2
  have hV_to_strictBand : ∀ (r c : Fin (2 * q)), r_A < r.1 → r.1 < q → c_L.1 < c.1 → c.1 < c_R.1 →
      ∀ x ∈ W.cellV rev r c, x ∈ W.strictBandVerts ℓ d₁ := by
    intro r c hr1 hr2 hc1 hc2 x hx
    obtain ⟨t, ht1, ht2, hfr⟩ := quadrant_V_to_strictBand_aux hℓd₁ (by omega) y r c hr1 hr2 hc1 hc2
    exact (W.mem_strictBandVerts_iff ℓ d₁ x).mpr ⟨t, ht1, ht2, (W.mem_frameVerts_iff t x).mpr ⟨flipRow (2 * q) rev r, c, hfr, hx⟩⟩
  have hV_frame_eq : ∀ (r c : Fin (2 * q)), r_A < r.1 → r.1 < q → c_L.1 < c.1 → c.1 < c_R.1 →
      ∀ x ∈ W.cellV rev r c, (x ∈ W.frameVerts ℓ ↔ c = c_ℓ) := by
    intro r c hr1 hr2 hc1 hc2 x hx
    have hiff := quadrant_V_inFrame_iff hℓd₁ (by omega) y r c hr1 hr2 hc1 hc2
    constructor
    · intro hfr
      rcases (W.mem_frameVerts_iff ℓ x).mp hfr with ⟨r', c', hfr', hxc'⟩
      have heq : (r', c') = (flipRow (2 * q) rev r, c) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxc' hx
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact Fin.ext (hiff.mp hfr')
    · intro hce; subst hce
      exact (W.mem_frameVerts_iff ℓ x).mpr ⟨flipRow (2 * q) rev r, c_ℓ, hiff.mpr rfl, hx⟩
  -- Step 1: Translate `hu, hv, hQ_int` into `cellV rev` coordinates and build `U : UArchData` and `Cy i`!
  have huV : ∀ i, uV i ∈ colSegVertsV W rev r_lo r_B c_L := fun i => by
    obtain ⟨r, hqy, hvr, hrc⟩ := hu i
    have h := hvac_to_V r c_L hqy hvr
    exact (mem_colSegVertsV_iff W rev r_lo r_B c_L (uV i)).mpr
      ⟨flipRow (2 * q) rev r, h.1, h.2, by simpa [cellV, flipRow_invol] using hrc⟩
  have hvV : ∀ i, vV i ∈ colSegVertsV W rev r_lo r_B c_R := fun i => by
    obtain ⟨r, hqy, hvr, hrc⟩ := hv i
    have h := hvac_to_V r c_R hqy hvr
    exact (mem_colSegVertsV_iff W rev r_lo r_B c_R (vV i)).mpr
      ⟨flipRow (2 * q) rev r, h.1, h.2, by simpa [cellV, flipRow_invol] using hrc⟩
  have hQ_intV : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      ∃ r c : Fin (2 * q), r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c := by
    intro i k hk hk0 hkL
    obtain ⟨r, c, hqy, hvr, hc1, hc2, hrc⟩ := hQ_int i k hk hk0 hkL
    have h := hvac_to_V r c hqy hvr
    exact ⟨flipRow (2 * q) rev r, c, h.1, h.2, hc1, hc2, by simpa [cellV, flipRow_invol] using hrc⟩
  obtain ⟨U⟩ := exists_uArch W rev r_A r_B (by dsimp only [r_A, r_B]; omega) (by dsimp only [r_B]; omega)
    c_L c_R (by dsimp only [c_L, c_R, c_ℓ]; omega)
  have hCy_ne : Nonempty (∀ i : Fin β', UArchCycle W rev r_A r_lo r_B c_L c_R U (Q i)) :=
    ⟨fun i => Classical.choice (build_uArchCycle W rev r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega)
      (by dsimp only [r_B]; omega) c_L c_R (by dsimp only [c_L, c_R, c_ℓ]; omega) U (Q i)
      (hQ_path i) (hQ_len i) (huV i) (hvV i) (hQ_intV i))⟩
  obtain ⟨Cy⟩ := hCy_ne
  -- Step 2: Apply Observation 11.4 to get the linear nesting permutation `σ : Equiv.Perm (Fin β')`!
  obtain ⟨⟨σ, hσ_nest⟩, hlam_in⟩ :=
    obs_11_4_laminar W rev r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
      c_L c_R (by dsimp only [c_L, c_R, c_ℓ]; omega) U uV vV Q hQ_path hQ_len huV hvV hQ_intV hQ_disj Cy
  -- For each rank `k : Fin β'`, define columns `wCol k = c_ℓ - d₃ + (k + 1)`, `eCol k = c_ℓ + d₃ - (k + 1)`,
  -- and arch row `archRow k = q - ℓ + (k + 1)` (in `cellV rev` coordinates)!
  let wCol : Fin β' → Fin (2 * q) := fun k => ⟨c_ℓ.1 - d₃ + (k.1 + 1), by omega⟩
  let eCol : Fin β' → Fin (2 * q) := fun k => ⟨c_ℓ.1 + d₃ - (k.1 + 1), by omega⟩
  let archRow : Fin β' → Fin (2 * q) := fun k => ⟨q - ℓ + (k.1 + 1), by omega⟩
  -- Pick oriented columns `Pw k` at `wCol k`, `Pe k` at `eCol k`, and oriented rows `Jr k` at `archRow k`!
  choose uPw vPw Pw hPw using fun k : Fin β' => W.exists_isOrientedColumnV rev (by omega) (wCol k)
  choose uPe vPe Pe hPe using fun k : Fin β' => W.exists_isOrientedColumnV rev (by omega) (eCol k)
  choose uJr vJr Jr hJr using fun k : Fin β' => W.exists_isOrientedRowV rev (by omega) (archRow k)
  -- Step 3: For each rank `k : Fin β'`, apply `claim_11_5_6_side_path` with `fromRight = false` (for `W_k`)
  -- and `fromRight = true` (for `Z_k`) on `Q (σ k)`!
  have hWd_ne : Nonempty (∀ k : Fin β', SidePathData W rev r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (wCol k) (Pw k) false) :=
    ⟨fun k => Classical.choice (claim_11_5_6_side_path W rev r_A r_lo r_B (by dsimp only [r_A]; omega)
      (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
      c_L c_R (by dsimp only [c_L, c_R]; omega) U (Q (σ k)) (hQ_path (σ k)) (hQ_len (σ k))
      (huV (σ k)) (hvV (σ k)) (hQ_intV (σ k)) (Cy (σ k)) (wCol k)
      (by dsimp only [wCol, c_L]; omega)
      (by dsimp only [wCol, c_R]; omega) (Pw k) (hPw k) false)⟩
  obtain ⟨Wd⟩ := hWd_ne
  have hZd_ne : Nonempty (∀ k : Fin β', SidePathData W rev r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (eCol k) (Pe k) true) :=
    ⟨fun k => Classical.choice (claim_11_5_6_side_path W rev r_A r_lo r_B (by dsimp only [r_A]; omega)
      (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
      c_L c_R (by dsimp only [c_L, c_R]; omega) U (Q (σ k)) (hQ_path (σ k)) (hQ_len (σ k))
      (huV (σ k)) (hvV (σ k)) (hQ_intV (σ k)) (Cy (σ k)) (eCol k)
      (by dsimp only [eCol, c_L]; omega)
      (by dsimp only [eCol, c_R]; omega) (Pe k) (hPe k) true)⟩
  obtain ⟨Zd⟩ := hZd_ne
  -- Step 4: Build each arch `I_k` from `t_k = (Pw k)[k_t]` to `t'_k = (Pe k)[k'_t]` via `Jr k`,
  -- and assemble `Y_rank k = W_k ++ I_k ++ Z_k.reverse`!
  have hbuild_rank : ∀ k : Fin β',
      ∃ (Y_k : Γ.adj.Walk
          ((Q (σ k)).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))
          ((Q (σ k)).support[(Q (σ k)).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))),
        Y_k.IsPath ∧
        (∀ x ∈ Y_k.support,
          (x ∈ (Wd k).W_side.support) ∨
          (x ∈ (Zd k).W_side.support) ∨
          (∃ r : Fin (2 * q), (archRow k).1 ≤ r.1 ∧ r.1 ≤ r_B ∧
            (x ∈ W.cellV rev r (wCol k) ∨ x ∈ W.cellV rev r (eCol k)) ∧
            (∀ k' : Fin β', k' < k →
              x ∉ (Wd k').W_side.support ∧
              x ∉ (Zd k').W_side.support) ∧
            (x ∈ (Pw k).support ∧ (∃ (m : ℕ) (hm : m ≤ (Pw k).length), m ≤ (Wd k).k_t ∧
              (Pw k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
             x ∈ (Pe k).support ∧ (∃ (m : ℕ) (hm : m ≤ (Pe k).length), m ≤ (Zd k).k_t ∧
              (Pe k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x))) ∨
          (∃ c' : Fin (2 * q), (wCol k).1 ≤ c'.1 ∧ c'.1 ≤ (eCol k).1 ∧ x ∈ W.cellV rev (archRow k) c')) ∧
        (∀ x ∈ Y_k.support, x ∈ W.strictBandVerts ℓ d₁ ∧
          ∃ r c : Fin (2 * q), inQuadrant q y r c ∧ x ∈ W.cell r c) ∧
        (∃ (a b : ℕ) (_ : a ≤ b) (_ : b ≤ Y_k.length),
          (∀ m (hm : m ≤ Y_k.length),
            Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ a ≤ m ∧ m ≤ b) ∧
          (∀ m (hm : m ≤ Y_k.length), a ≤ m → m ≤ b →
            Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev (archRow k) c_ℓ)) ∧
        (∀ x ∈ Y_k.support,
          (∃ (m : ℕ) (hm : m ≤ (Q (σ k)).length), 0 < m ∧ m < (Q (σ k)).length ∧
            (Q (σ k)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
          x ∈ W.frameBandVerts ℓ d₃ ∨
          ∃ r c : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r ∧ x ∈ W.cell r c) := by
    intro k
    let kt := (Wd k).k_t
    have hkt : kt ≤ (Pw k).length := (Wd k).hk_t
    let Wk : Γ.adj.Walk
        ((Q (σ k)).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))
        ((Pw k).support[kt]'(by rw [SimpleGraph.Walk.length_support]; omega)) := (Wd k).W_side
    let kt' := (Zd k).k_t
    have hkt' : kt' ≤ (Pe k).length := (Zd k).hk_t
    let Zk : Γ.adj.Walk
        ((Q (σ k)).support[(Q (σ k)).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))
        ((Pe k).support[kt']'(by rw [SimpleGraph.Walk.length_support]; omega)) := (Zd k).W_side
    -- Find the LAST hit `m_L ≤ kt` of `Pw k` on `Jr k` and the LAST hit `m_R ≤ kt'` of `Pe k` on `Jr k`!
    have hPw_hit_J : ∃ (m : ℕ) (hm : m ≤ kt),
        (Pw k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Jr k).support := by
      set slW := walkSlice (Pw k) 0 kt (Nat.zero_le _) hkt
      obtain ⟨rtW, cw, hrtW1, _, _, hrtW_c⟩ := (Wd k).hW_box _ Wk.end_mem_support
      obtain ⟨rtW', hrtW'_c⟩ := (hPw k).in_col (List.getElem_mem (n := kt) (by rw [SimpleGraph.Walk.length_support]; omega))
      have heq : (rtW, cw) = (rtW', wCol k) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrtW_c hrtW'_c
      have hrt_eq : rtW = rtW' := (Prod.mk.inj heq).1
      obtain ⟨x, hxJ, hxP⟩ := W.rowV_separates rev (by omega) (archRow k) (Jr k) (hJr k) slW.2.2
        (by rw [walkSlice_fst, walk_support_zero]; exact (hPw k).start_mem)
        (by rw [walkSlice_snd]; exact hrtW'_c)
        (by dsimp only [archRow]; omega) (by dsimp only [archRow, r_lo] at hrtW1 ⊢; omega)
        (fun z hz => by
          obtain ⟨m, _, _, _, rfl⟩ := (mem_walkSlice_support_iff (Pw k) 0 kt (Nat.zero_le _) hkt z).mp hz
          obtain ⟨r, hr⟩ := (hPw k).in_col (List.getElem_mem _)
          exact ⟨r, wCol k, by dsimp only [wCol]; omega, by dsimp only [wCol]; omega, hr⟩)
      obtain ⟨m, hm, _, hmk, rfl⟩ := (mem_walkSlice_support_iff (Pw k) 0 kt (Nat.zero_le _) hkt x).mp hxP
      exact ⟨m, hmk, hxJ⟩
    have hPe_hit_J : ∃ (m : ℕ) (hm : m ≤ kt'),
        (Pe k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Jr k).support := by
      set slE := walkSlice (Pe k) 0 kt' (Nat.zero_le _) hkt'
      obtain ⟨rtE, ce, hrtE1, _, _, hrtE_c⟩ := (Zd k).hW_box _ Zk.end_mem_support
      obtain ⟨rtE', hrtE'_c⟩ := (hPe k).in_col (List.getElem_mem (n := kt') (by rw [SimpleGraph.Walk.length_support]; omega))
      have heq : (rtE, ce) = (rtE', eCol k) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrtE_c hrtE'_c
      have hrt_eq : rtE = rtE' := (Prod.mk.inj heq).1
      obtain ⟨x, hxJ, hxP⟩ := W.rowV_separates rev (by omega) (archRow k) (Jr k) (hJr k) slE.2.2
        (by rw [walkSlice_fst, walk_support_zero]; exact (hPe k).start_mem)
        (by rw [walkSlice_snd]; exact hrtE'_c)
        (by dsimp only [archRow]; omega) (by dsimp only [archRow, r_lo] at hrtE1 ⊢; omega)
        (fun z hz => by
          obtain ⟨m, _, _, _, rfl⟩ := (mem_walkSlice_support_iff (Pe k) 0 kt' (Nat.zero_le _) hkt' z).mp hz
          obtain ⟨r, hr⟩ := (hPe k).in_col (List.getElem_mem _)
          exact ⟨r, eCol k, by dsimp only [eCol]; omega, by dsimp only [eCol]; omega, hr⟩)
      obtain ⟨m, hm, _, hmk, rfl⟩ := (mem_walkSlice_support_iff (Pe k) 0 kt' (Nat.zero_le _) hkt' x).mp hxP
      exact ⟨m, hmk, hxJ⟩
    let SL := (Finset.range (kt + 1)).filter fun m =>
      ∃ hm : m ≤ kt, (Pw k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Jr k).support
    have hSL_ne : SL.Nonempty := let ⟨m, hm, h⟩ := hPw_hit_J; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, h⟩⟩
    let m_L := SL.max' hSL_ne
    have hmL_mem := Finset.mem_filter.mp (Finset.max'_mem SL hSL_ne)
    obtain ⟨hmL_le, hmL_J⟩ := hmL_mem.2
    let SR := (Finset.range (kt' + 1)).filter fun m =>
      ∃ hm : m ≤ kt', (Pe k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Jr k).support
    have hSR_ne : SR.Nonempty := let ⟨m, hm, h⟩ := hPe_hit_J; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, h⟩⟩
    let m_R := SR.max' hSR_ne
    have hmR_mem := Finset.mem_filter.mp (Finset.max'_mem SR hSR_ne)
    obtain ⟨hmR_le, hmR_J⟩ := hmR_mem.2
    set x_L := (Pw k).support[m_L]'(by rw [SimpleGraph.Walk.length_support]; omega)
    set x_R := (Pe k).support[m_R]'(by rw [SimpleGraph.Walk.length_support]; omega)
    have hxL_cell : x_L ∈ W.cellV rev (archRow k) (wCol k) := by
      obtain ⟨r, hr⟩ := (hPw k).in_col (List.getElem_mem _)
      obtain ⟨c', hc'⟩ := (hJr k).1.2.1 x_L hmL_J
      have heq : (r, wCol k) = (archRow k, c') := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hr hc'
      have hr_eq : r = archRow k := (Prod.mk.inj heq).1; rwa [hr_eq] at hr
    have hxR_cell : x_R ∈ W.cellV rev (archRow k) (eCol k) := by
      obtain ⟨r, hr⟩ := (hPe k).in_col (List.getElem_mem _)
      obtain ⟨c', hc'⟩ := (hJr k).1.2.1 x_R hmR_J
      have heq : (r, eCol k) = (archRow k, c') := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hr hc'
      have hr_eq : r = archRow k := (Prod.mk.inj heq).1; rwa [hr_eq] at hr
    -- Locate `j_L < j_R` on `Jr k`!
    obtain ⟨j_L, hjL, hjL_eq⟩ := List.mem_iff_getElem.mp hmL_J
    obtain ⟨j_R, hjR, hjR_eq⟩ := List.mem_iff_getElem.mp hmR_J
    have hjL_le : j_L ≤ (Jr k).length := by rw [SimpleGraph.Walk.length_support] at hjL; omega
    have hjR_le : j_R ≤ (Jr k).length := by rw [SimpleGraph.Walk.length_support] at hjR; omega
    have hj_lt : j_L < j_R := by
      by_contra hge
      have hmono := (hJr k).col_mono W rev (by omega) (archRow k) (by omega) hjL_le (hjR_eq.symm ▸ hxR_cell) (hjL_eq.symm ▸ hxL_cell)
      dsimp only [wCol, eCol] at hmono; omega
    -- Build the 3 pieces of the arch `I_k`: `upL : t_k ↝ x_L`, `midJ : x_L ↝ x_R`, `dnR : x_R ↝ t'_k`!
    let upL : Γ.adj.Walk ((Pw k).support[kt]'(by rw [SimpleGraph.Walk.length_support]; omega)) x_L :=
      (walkSlice (Pw k) m_L kt hmL_le hkt).2.2.reverse.copy
        (walkSlice_snd (Pw k) m_L kt hmL_le hkt) (walkSlice_fst (Pw k) m_L kt hmL_le hkt)
    let midJ : Γ.adj.Walk x_L x_R :=
      (walkSlice (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le).2.2.copy
        ((walkSlice_fst (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le).trans hjL_eq)
        ((walkSlice_snd (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le).trans hjR_eq)
    let dnR : Γ.adj.Walk x_R ((Pe k).support[kt']'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
      (walkSlice (Pe k) m_R kt' hmR_le hkt').2.2.copy
        (walkSlice_fst (Pe k) m_R kt' hmR_le hkt') (walkSlice_snd (Pe k) m_R kt' hmR_le hkt')
    let Y_k := (((Wk.append upL).append midJ).append dnR).append Zk.reverse
    -- Check `IsPath` for each concatenation step!
    have hupL_p : upL.IsPath := SimpleGraph.Walk.IsPath.mk' (by
      simpa [upL, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using
        (walkSlice_isPath (Pw k) m_L kt hmL_le hkt (hPw k).isPath).support_nodup)
    have hmidJ_p : midJ.IsPath := SimpleGraph.Walk.IsPath.mk' (by
      simpa [midJ, SimpleGraph.Walk.support_copy] using
        (walkSlice_isPath (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le (hJr k).1.1).support_nodup)
    have hdnR_p : dnR.IsPath := SimpleGraph.Walk.IsPath.mk' (by
      simpa [dnR, SimpleGraph.Walk.support_copy] using
        (walkSlice_isPath (Pe k) m_R kt' hmR_le hkt' (hPe k).isPath).support_nodup)
    have hupL_cells : ∀ x ∈ upL.support, ∃ r : Fin (2 * q), (archRow k).1 ≤ r.1 ∧ r.1 ≤ r_B ∧
        x ∈ W.cellV rev r (wCol k) := by
      intro x hx; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Pw k) m_L kt hmL_le hkt x).mp hx
      obtain ⟨r, hr⟩ := (hPw k).in_col (List.getElem_mem _)
      obtain ⟨rt, ct, _, hrt2, _, hrt_c⟩ := (Wd k).hW_box _ Wk.end_mem_support
      obtain ⟨rt', hrt'_c⟩ := (hPw k).in_col (List.getElem_mem (n := kt) (by rw [SimpleGraph.Walk.length_support]; omega))
      have heq : (rt, ct) = (rt', wCol k) := by by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrt_c hrt'_c
      have h1 := (hPw k).row_mono W rev (by omega) (wCol k) hm1 hm hxL_cell hr
      have h2 := (hPw k).row_mono W rev (by omega) (wCol k) hm2 hkt hr hrt'_c
      have hrt_eq : rt = rt' := (Prod.mk.inj heq).1
      exact ⟨r, h1, by omega, hr⟩
    have hdnR_cells : ∀ x ∈ dnR.support, ∃ r : Fin (2 * q), (archRow k).1 ≤ r.1 ∧ r.1 ≤ r_B ∧
        x ∈ W.cellV rev r (eCol k) := by
      intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hx
      obtain ⟨r, hr⟩ := (hPe k).in_col (List.getElem_mem _)
      obtain ⟨rt, ct, _, hrt2, _, hrt_c⟩ := (Zd k).hW_box _ Zk.end_mem_support
      obtain ⟨rt', hrt'_c⟩ := (hPe k).in_col (List.getElem_mem (n := kt') (by rw [SimpleGraph.Walk.length_support]; omega))
      have heq : (rt, ct) = (rt', eCol k) := by by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrt_c hrt'_c
      have h1 := (hPe k).row_mono W rev (by omega) (eCol k) hm1 hm hxR_cell hr
      have h2 := (hPe k).row_mono W rev (by omega) (eCol k) hm2 hkt' hr hrt'_c
      have hrt_eq : rt = rt' := (Prod.mk.inj heq).1
      exact ⟨r, h1, by omega, hr⟩
    have hmidJ_cells : ∀ x ∈ midJ.support, ∃ c' : Fin (2 * q), (wCol k).1 ≤ c'.1 ∧ c'.1 ≤ (eCol k).1 ∧
        x ∈ W.cellV rev (archRow k) c' := by
      intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le x).mp hx
      obtain ⟨c', hc'⟩ := (hJr k).1.2.1 _ (List.getElem_mem _)
      have h1 := (hJr k).col_mono W rev (by omega) (archRow k) hm1 hm (hjL_eq.symm ▸ hxL_cell) hc'
      have h2 := (hJr k).col_mono W rev (by omega) (archRow k) hm2 hjR_le hc' (hjR_eq.symm ▸ hxR_cell)
      exact ⟨c', h1, h2, hc'⟩
    have h1_p : (Wk.append upL).IsPath := isPath_append_of_inter_eq Wk upL (Wd k).hW_path hupL_p fun x hx1 hx2 => by
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
      obtain ⟨m, hm, _, hmt, rfl⟩ := (mem_walkSlice_support_iff (Pw k) m_L kt hmL_le hkt x).mp hx2
      have hge := (Wd k).hW_ge m hm hx1
      have hmeq : m = kt := by omega
      simp only [hmeq]
    have h2_p : ((Wk.append upL).append midJ).IsPath := isPath_append_of_inter_eq _ midJ h1_p hmidJ_p fun x hx1 hx2 => by
      obtain ⟨c', _, _, hxc'⟩ := hmidJ_cells x hx2
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with hW | hU
      · obtain ⟨r', _, hr1', _, _, hr'⟩ := (Wd k).hW_box x hW
        exact absurd hxc' (Finset.disjoint_left.mp (W.cellV_disj rev r' _ (archRow k) c'
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow, r_lo] at hr1' this; omega)) hr')
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hU
        obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Pw k) m_L kt hmL_le hkt x).mp hU
        rw [SimpleGraph.Walk.support_copy] at hx2
        obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le _).mp hx2
        have hle : m ≤ m_L := Finset.le_max' SL m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm2, heq ▸ List.getElem_mem _⟩)
        have hmeq : m = m_L := by omega
        simp only [hmeq, x_L]
    have h3_p : (((Wk.append upL).append midJ).append dnR).IsPath := isPath_append_of_inter_eq _ dnR h2_p hdnR_p fun x hx1 hx2 => by
      obtain ⟨rD, _, _, hxD⟩ := hdnR_cells x hx2
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with h12 | hJ
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
        · obtain ⟨_, cW, _, _, hcW, hW_c⟩ := (Wd k).hW_box x hW
          simp only [Bool.false_eq_true, ↓reduceIte] at hcW
          exact absurd hxD (Finset.disjoint_left.mp (W.cellV_disj rev _ cW rD (eCol k)
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hcW this; omega)) hW_c)
        · obtain ⟨rU, _, _, hxU⟩ := hupL_cells x hU
          exact absurd hxD (Finset.disjoint_left.mp (W.cellV_disj rev rU (wCol k) rD (eCol k)
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at this; omega)) hxU)
      · rw [SimpleGraph.Walk.support_copy] at hx2
        obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hx2
        rw [SimpleGraph.Walk.support_copy] at hJ
        obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le _).mp hJ
        have hle : m ≤ m_R := Finset.le_max' SR m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm2, heq ▸ List.getElem_mem _⟩)
        have hmeq : m = m_R := by omega
        simp only [hmeq, x_R]
    have hY_p : Y_k.IsPath := isPath_append_of_inter_eq _ Zk.reverse h3_p (Zd k).hW_path.reverse fun x hx1 hx2 => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
      obtain ⟨rZ, cZ, hrZ1, _, hcZ, hxZ⟩ := (Zd k).hW_box x hx2
      simp only [↓reduceIte] at hcZ
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with h123 | hD
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
          · obtain ⟨_, cW, _, _, hcW, hxW⟩ := (Wd k).hW_box x hW
            simp only [Bool.false_eq_true, ↓reduceIte] at hcW
            exact absurd hxZ (Finset.disjoint_left.mp (W.cellV_disj rev _ cW rZ cZ
              (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hcW hcZ this; omega)) hxW)
          · obtain ⟨rU, _, _, hxU⟩ := hupL_cells x hU
            exact absurd hxZ (Finset.disjoint_left.mp (W.cellV_disj rev rU (wCol k) rZ cZ
              (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hcZ this; omega)) hxU)
        · obtain ⟨c', _, _, hxJ⟩ := hmidJ_cells x hJ
          exact absurd hxZ (Finset.disjoint_left.mp (W.cellV_disj rev (archRow k) c' rZ cZ
            (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow, r_lo] at hrZ1 this; omega)) hxJ)
      · rw [SimpleGraph.Walk.support_copy] at hD
        obtain ⟨m, hm, _, hmt', rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hD
        have hge := (Zd k).hW_ge m hm hx2
        have hmeq : m = kt' := by omega
        simp only [hmeq]
    -- Check the 4 conclusions for `Y_k`!
    refine ⟨Y_k, hY_p, ?_, ?_, ?_, ?_⟩
    · -- Part A: vertex classification for disjointness across ranks!
      intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1234 | hZ
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1234 with h123 | hD
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
          · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
            · exact Or.inl hW
            · right; right; left
              obtain ⟨r, hr1, hr2, hrc⟩ := hupL_cells x hU
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hU
              obtain ⟨m, hm, _, hmt, rfl⟩ := (mem_walkSlice_support_iff (Pw k) m_L kt hmL_le hkt x).mp hU
              refine ⟨r, hr1, hr2, Or.inl hrc, fun k' hk' => ⟨?_, ?_⟩, Or.inl ⟨List.getElem_mem _, m, hm, hmt, rfl⟩⟩
              · intro hxW'
                obtain ⟨_, c', _, _, hc', h'⟩ := (Wd k').hW_box _ hxW'
                simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                exact Finset.disjoint_left.mp (W.cellV_disj rev r (wCol k) _ c'
                  (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol] at hc' this; omega)) hrc h'
              · intro hxZ'
                obtain ⟨_, c', _, _, hc', h'⟩ := (Zd k').hW_box _ hxZ'
                simp only [↓reduceIte] at hc'
                exact Finset.disjoint_left.mp (W.cellV_disj rev r (wCol k) _ c'
                  (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hc' this; omega)) hrc h'
          · exact Or.inr (Or.inr (Or.inr (hmidJ_cells x hJ)))
        · right; right; left
          obtain ⟨r, hr1, hr2, hrc⟩ := hdnR_cells x hD
          rw [SimpleGraph.Walk.support_copy] at hD
          obtain ⟨m, hm, _, hmt', rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hD
          refine ⟨r, hr1, hr2, Or.inr hrc, fun k' hk' => ⟨?_, ?_⟩, Or.inr ⟨List.getElem_mem _, m, hm, hmt', rfl⟩⟩
          · intro hxW'
            obtain ⟨_, c', _, _, hc', h'⟩ := (Wd k').hW_box _ hxW'
            simp only [Bool.false_eq_true, ↓reduceIte] at hc'
            exact Finset.disjoint_left.mp (W.cellV_disj rev r (eCol k) _ c'
              (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hc' this; omega)) hrc h'
          · intro hxZ'
            obtain ⟨_, c', _, _, hc', h'⟩ := (Zd k').hW_box _ hxZ'
            simp only [↓reduceIte] at hc'
            exact Finset.disjoint_left.mp (W.cellV_disj rev r (eCol k) _ c'
              (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [eCol] at hc' this; omega)) hrc h'
      · exact Or.inr (Or.inl (by simpa [SimpleGraph.Walk.support_reverse] using hZ))
    · -- Part B: strict band & quadrant `y`!
      intro x hx
      have hcell_in : ∃ r c : Fin (2 * q), r_A < r.1 ∧ r.1 < q ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧ x ∈ W.cellV rev r c := by
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1234 | hZ
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1234 with h123 | hD
          · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
            · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
              · obtain ⟨r, c, hr1, hr2, hc, hrc⟩ := (Wd k).hW_box x hW
                simp only [Bool.false_eq_true, ↓reduceIte] at hc
                exact ⟨r, c, by dsimp only [r_A, r_lo] at hr1 ⊢; omega, by dsimp only [r_B] at hr2; omega,
                  hc.1, by dsimp only [wCol, c_R] at hc ⊢; omega, hrc⟩
              · obtain ⟨r, hr1, hr2, hrc⟩ := hupL_cells x hU
                exact ⟨r, wCol k, by dsimp only [r_A, archRow] at hr1 ⊢; omega, by dsimp only [r_B] at hr2; omega,
                  by dsimp only [wCol, c_L]; omega, by dsimp only [wCol, c_R]; omega, hrc⟩
            · obtain ⟨c', hc1', hc2', hrc⟩ := hmidJ_cells x hJ
              exact ⟨archRow k, c', by dsimp only [r_A, archRow]; omega, by dsimp only [archRow]; omega,
                by dsimp only [wCol, c_L] at hc1' ⊢; omega, by dsimp only [eCol, c_R] at hc2' ⊢; omega, hrc⟩
          · obtain ⟨r, hr1, hr2, hrc⟩ := hdnR_cells x hD
            exact ⟨r, eCol k, by dsimp only [r_A, archRow] at hr1 ⊢; omega, by dsimp only [r_B] at hr2; omega,
              by dsimp only [eCol, c_L]; omega, by dsimp only [eCol, c_R]; omega, hrc⟩
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hZ
          obtain ⟨r, c, hr1, hr2, hc, hrc⟩ := (Zd k).hW_box x hZ
          simp only [↓reduceIte] at hc
          exact ⟨r, c, by dsimp only [r_A, r_lo] at hr1 ⊢; omega, by dsimp only [r_B] at hr2; omega,
            by dsimp only [eCol, c_L] at hc ⊢; omega, hc.2, hrc⟩
      obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hcell_in
      exact ⟨hV_to_strictBand r c hr1 hr2 hc1 hc2 x hrc, flipRow (2 * q) rev r, c,
        hV_to_quad r c hr2 (le_of_lt hc1) (le_of_lt hc2), hrc⟩
    · -- Part C: `Y_k ∩ Frame[ℓ]` is a SINGLE nonempty contiguous interval inside `cellV rev (archRow k) c_ℓ`!
      -- Notice ONLY `midJ` can ever hit column `c_ℓ` (since `Wk, upL` have col `≤ wCol k < c_ℓ` and
      -- `dnR, Zk` have col `≥ eCol k > c_ℓ`)!
      have honly_midJ : ∀ m (hm : m ≤ Y_k.length),
          Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔
          (Wk.length + upL.length ≤ m ∧ m ≤ Wk.length + upL.length + midJ.length ∧
            Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev (archRow k) c_ℓ) := by
        intro m hm
        have hlen_pre : (Wk.append upL).length = Wk.length + upL.length := SimpleGraph.Walk.length_append _ _
        have hlen_mid : ((Wk.append upL).append midJ).length = Wk.length + upL.length + midJ.length := by
          rw [SimpleGraph.Walk.length_append, hlen_pre]
        let hget_prefix := @walk_append_getElem ℕ Γ.adj
        constructor
        · intro hfr
          by_cases h1 : m ≤ Wk.length + upL.length
          · exfalso
            have hm_in : Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Wk.append upL).support := by
              have hlen1 : ((Wk.append upL).append midJ).length ≤ (((Wk.append upL).append midJ).append dnR).length := by
                rw [SimpleGraph.Walk.length_append ((Wk.append upL).append midJ) dnR]; omega
              have hA := (hget_prefix (((Wk.append upL).append midJ).append dnR) Zk.reverse m hm).1 (by omega)
              have hB := (hget_prefix ((Wk.append upL).append midJ) dnR m (by omega)).1 (by omega)
              have hC := (hget_prefix (Wk.append upL) midJ m (by omega)).1 (by omega)
              rw [hA, hB, hC]; exact List.getElem_mem _
            rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hm_in with hW | hU
            · obtain ⟨r, c, hr1, hr2, hc, hrc⟩ := (Wd k).hW_box _ hW
              simp only [Bool.false_eq_true, ↓reduceIte] at hc
              have hceq := (hV_frame_eq r c (by dsimp only [r_A, r_lo] at hr1 ⊢; omega) (by dsimp only [r_B] at hr2; omega)
                hc.1 (by dsimp only [wCol, c_R] at hc ⊢; omega) _ hrc).mp hfr
              have := congrArg Fin.val hceq; dsimp only [wCol] at hc this; omega
            · obtain ⟨r, hr1, hr2, hrc⟩ := hupL_cells _ hU
              have hceq := (hV_frame_eq r (wCol k) (by dsimp only [r_A, archRow] at hr1 ⊢; omega) (by dsimp only [r_B] at hr2; omega)
                (by dsimp only [wCol, c_L]; omega) (by dsimp only [wCol, c_R]; omega) _ hrc).mp hfr
              have := congrArg Fin.val hceq; dsimp only [wCol] at this; omega
          · by_cases h2 : m ≤ Wk.length + upL.length + midJ.length
            · refine ⟨by omega, h2, ?_⟩
              have hm_in : Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ midJ.support := by
                have hA := (hget_prefix (((Wk.append upL).append midJ).append dnR) Zk.reverse m hm).1
                  (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)
                have hB := (hget_prefix ((Wk.append upL).append midJ) dnR m (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)).1
                  (by rw [hlen_mid]; exact h2)
                have hC := (hget_prefix (Wk.append upL) midJ m (by rw [hlen_mid]; exact h2)).2 (by rw [hlen_pre]; omega)
                rw [hA, hB, hC]; exact List.getElem_mem _
              obtain ⟨c', hc1', hc2', hrc⟩ := hmidJ_cells _ hm_in
              have hceq := (hV_frame_eq (archRow k) c' (by dsimp only [r_A, archRow]; omega) (by dsimp only [archRow]; omega)
                (by dsimp only [wCol, c_L] at hc1' ⊢; omega) (by dsimp only [eCol, c_R] at hc2' ⊢; omega) _ hrc).mp hfr
              exact hceq ▸ hrc
            · exfalso
              have hm_in : Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ dnR.support ∨
                  Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Zk.reverse.support := by
                by_cases h3 : m ≤ (((Wk.append upL).append midJ).append dnR).length
                · left
                  have hA := (hget_prefix (((Wk.append upL).append midJ).append dnR) Zk.reverse m hm).1 h3
                  have hB := (hget_prefix ((Wk.append upL).append midJ) dnR m h3).2 (by rw [hlen_mid]; omega)
                  rw [hA, hB]; exact List.getElem_mem _
                · right
                  have hA := (hget_prefix (((Wk.append upL).append midJ).append dnR) Zk.reverse m hm).2 (by omega)
                  rw [hA]; exact List.getElem_mem _
              rcases hm_in with hD | hZ
              · obtain ⟨r, hr1, hr2, hrc⟩ := hdnR_cells _ hD
                have hceq := (hV_frame_eq r (eCol k) (by dsimp only [r_A, archRow] at hr1 ⊢; omega) (by dsimp only [r_B] at hr2; omega)
                  (by dsimp only [eCol, c_L]; omega) (by dsimp only [eCol, c_R]; omega) _ hrc).mp hfr
                have := congrArg Fin.val hceq; dsimp only [eCol] at this; omega
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hZ
                obtain ⟨r, c, hr1, hr2, hc, hrc⟩ := (Zd k).hW_box _ hZ
                simp only [↓reduceIte] at hc
                have hceq := (hV_frame_eq r c (by dsimp only [r_A, r_lo] at hr1 ⊢; omega) (by dsimp only [r_B] at hr2; omega)
                  (by dsimp only [eCol, c_L] at hc ⊢; omega) hc.2 _ hrc).mp hfr
                have := congrArg Fin.val hceq; dsimp only [eCol] at hc this; omega
        · rintro ⟨_, _, hcell⟩
          exact (hV_frame_eq (archRow k) c_ℓ (by dsimp only [r_A, archRow]; omega) (by dsimp only [archRow]; omega)
            (by dsimp only [c_L]; omega) (by dsimp only [c_R]; omega) _ hcell).mpr rfl
      -- `Jr k` hits `c_ℓ` inside `[j_L, j_R]` (by `col_mono`), so `S_fr := {m ≤ Y_k.length | Y_k[m] ∈ Frame[ℓ]}` is nonempty
      -- AND convex (by `col_mono` on `midJ`)!
      have hmidJ_len : midJ.length = j_R - j_L := by
        simp only [midJ, SimpleGraph.Walk.length_copy]; exact walkSlice_len _ _ _ _ _
      have hmidJ_get : ∀ m (hm : m ≤ Y_k.length) (h1 : Wk.length + upL.length ≤ m) (h2 : m ≤ Wk.length + upL.length + midJ.length),
          Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support Y_k]; omega) =
            (Jr k).support[j_L + (m - (Wk.length + upL.length))]'(by
              rw [SimpleGraph.Walk.length_support (Jr k)]; omega) := by
        intro m hm h1 h2
        let hget_prefix := @walk_append_getElem ℕ Γ.adj
        have hlen_pre : (Wk.append upL).length = Wk.length + upL.length := SimpleGraph.Walk.length_append _ _
        have hlen_mid : ((Wk.append upL).append midJ).length = Wk.length + upL.length + midJ.length := by
          rw [SimpleGraph.Walk.length_append, hlen_pre]
        have hA := (hget_prefix (((Wk.append upL).append midJ).append dnR) Zk.reverse m hm).1
          (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)
        have hB := (hget_prefix ((Wk.append upL).append midJ) dnR m (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)).1
          (by rw [hlen_mid]; exact h2)
        have hC := (hget_prefix (Wk.append upL) midJ m (by rw [hlen_mid]; exact h2)).2 (by rw [hlen_pre]; exact h1)
        rw [hA, hB, hC]
        have hcopy : midJ.support[m - (Wk.append upL).length]'(by rw [SimpleGraph.Walk.length_support midJ]; omega) =
            (walkSlice (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le).2.2.support[m - (Wk.length + upL.length)]'(by
              rw [SimpleGraph.Walk.length_support (walkSlice (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le).2.2, walkSlice_len]; omega) := by
          simp only [midJ, hlen_pre, SimpleGraph.Walk.support_copy]
        rw [hcopy, walkSlice_getElem (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le (m - (Wk.length + upL.length)) (by omega)]
      have hSfr_ne : ((Finset.range (Y_k.length + 1)).filter fun m =>
          ∃ hm : m ≤ Y_k.length, Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ).Nonempty := by
        obtain ⟨x_c, hxc_J, hxc_cell⟩ := (hJr k).hits_col W rev (by omega) (archRow k) c_ℓ
        obtain ⟨jc, hjc, hjc_eq⟩ := List.mem_iff_getElem.mp hxc_J
        have hjc_le : jc ≤ (Jr k).length := by rw [SimpleGraph.Walk.length_support] at hjc; omega
        have hj1 : j_L ≤ jc := by
          by_contra hlt; have := (hJr k).col_mono W rev (by omega) (archRow k) (by omega) hjL_le (hjc_eq.symm ▸ hxc_cell) (hjL_eq.symm ▸ hxL_cell)
          dsimp only [wCol] at this; omega
        have hj2 : jc ≤ j_R := by
          by_contra hlt; have := (hJr k).col_mono W rev (by omega) (archRow k) (by omega) hjc_le (hjR_eq.symm ▸ hxR_cell) (hjc_eq.symm ▸ hxc_cell)
          dsimp only [eCol] at this; omega
        have hl : midJ.length = j_R - j_L := by simp only [midJ, SimpleGraph.Walk.length_copy]; exact walkSlice_len _ _ _ _ _
        let m0 := Wk.length + upL.length + (jc - j_L)
        have hm0_le : m0 ≤ Y_k.length := by
          dsimp only [Y_k, m0]; simp only [SimpleGraph.Walk.length_append]; omega
        refine ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0_le, (honly_midJ m0 hm0_le).mpr ⟨by omega, by omega, ?_⟩⟩⟩
        rw [hmidJ_get m0 hm0_le (by omega) (by omega)]
        have heq : j_L + (m0 - (Wk.length + upL.length)) = jc := by omega
        simpa only [heq, hjc_eq] using hxc_cell
      set Sfr := (Finset.range (Y_k.length + 1)).filter fun m =>
        ∃ hm : m ≤ Y_k.length, Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ
      let a_fr := Sfr.min' hSfr_ne
      let b_fr := Sfr.max' hSfr_ne
      have ha_m := Finset.mem_filter.mp (Finset.min'_mem Sfr hSfr_ne)
      have hb_m := Finset.mem_filter.mp (Finset.max'_mem Sfr hSfr_ne)
      have hab_fr : a_fr ≤ b_fr := Finset.min'_le Sfr b_fr (Finset.max'_mem Sfr hSfr_ne)
      obtain ⟨ha_le, ha_fr⟩ := ha_m.2
      obtain ⟨hb_le, hb_fr⟩ := hb_m.2
      have ha_mid := (honly_midJ a_fr ha_le).mp ha_fr
      have hb_mid := (honly_midJ b_fr hb_le).mp hb_fr
      refine ⟨a_fr, b_fr, hab_fr, hb_le, fun m hm => ⟨fun hfr => ?_, fun ⟨h1, h2⟩ => ?_⟩, fun m hm h1 h2 => ?_⟩
      · exact ⟨Finset.min'_le Sfr m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hfr⟩),
               Finset.le_max' Sfr m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hfr⟩)⟩
      · refine (honly_midJ m hm).mpr ⟨by omega, by omega, ?_⟩
        rw [hmidJ_get m hm (by omega) (by omega)]
        obtain ⟨cm, hcm⟩ := (hJr k).1.2.1 _ (List.getElem_mem _)
        have hca := ha_mid.2.2; rw [hmidJ_get a_fr ha_le ha_mid.1 ha_mid.2.1] at hca
        have hcb := hb_mid.2.2; rw [hmidJ_get b_fr hb_le hb_mid.1 hb_mid.2.1] at hcb
        have h1a := ha_mid.1; have h2a := ha_mid.2.1; have h1b := hb_mid.1; have h2b := hb_mid.2.1
        have hlo : c_ℓ.1 ≤ cm.1 := (hJr k).col_mono W rev (by omega) (archRow k)
          (a := j_L + (a_fr - (Wk.length + upL.length))) (b := j_L + (m - (Wk.length + upL.length)))
          (by omega) (by omega) hca hcm
        have hhi : cm.1 ≤ c_ℓ.1 := (hJr k).col_mono W rev (by omega) (archRow k)
          (a := j_L + (m - (Wk.length + upL.length))) (b := j_L + (b_fr - (Wk.length + upL.length)))
          (by omega) (by omega) hcm hcb
        have hcm_eq : cm = c_ℓ := Fin.ext (by omega)
        exact hcm_eq ▸ hcm
      · rw [hmidJ_get m hm (by omega) (by omega)]
        obtain ⟨cm, hcm⟩ := (hJr k).1.2.1 _ (List.getElem_mem _)
        have hca := ha_mid.2.2; rw [hmidJ_get a_fr ha_le ha_mid.1 ha_mid.2.1] at hca
        have hcb := hb_mid.2.2; rw [hmidJ_get b_fr hb_le hb_mid.1 hb_mid.2.1] at hcb
        have h1a := ha_mid.1; have h2a := ha_mid.2.1; have h1b := hb_mid.1; have h2b := hb_mid.2.1
        have hlo : c_ℓ.1 ≤ cm.1 := (hJr k).col_mono W rev (by omega) (archRow k)
          (a := j_L + (a_fr - (Wk.length + upL.length))) (b := j_L + (m - (Wk.length + upL.length)))
          (by omega) (by omega) hca hcm
        have hhi : cm.1 ≤ c_ℓ.1 := (hJr k).col_mono W rev (by omega) (archRow k)
          (a := j_L + (m - (Wk.length + upL.length))) (b := j_L + (b_fr - (Wk.length + upL.length)))
          (by omega) (by omega) hcm hcb
        have hcm_eq : cm = c_ℓ := Fin.ext (by omega)
        exact hcm_eq ▸ hcm
    · -- Part D: every vertex of `Y_k` is internal to `Q (σ k)`, or in `frameBandVerts ℓ d₃`, or in a non-vacant row!
      intro x hx
      have hcol_band3 : ∀ (r c : Fin (2 * q)), r_lo ≤ r.1 → r.1 ≤ r_B →
          (c = wCol k ∨ c = eCol k) → x ∈ W.cellV rev r c →
          x ∈ W.frameBandVerts ℓ d₃ ∨ ∃ r' c' : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r' ∧ x ∈ W.cell r' c' := by
        intro r c hr1 hr2 hc hrc
        by_cases hvr : vacantRow q ℓ d₁ α (flipRow (2 * q) rev r)
        · left
          have hqy := hV_to_quad r c (by dsimp only [r_B] at hr2; omega)
            (by rcases hc with rfl | rfl <;> dsimp only [wCol, eCol, c_L]; omega; omega)
            (by rcases hc with rfl | rfl <;> dsimp only [wCol, eCol, c_R]; omega; omega)
          rcases hc with rfl | rfl
          · obtain ⟨t, ht1, ht2, hteq⟩ := quadrant_wCol_in_band3 (q := q) (ℓ := ℓ) (d₃ := d₃) (k := k.1) (by omega) (by omega) (by have := k.2; omega) y
            exact (W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨t, ht1, ht2,
              (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy hvr hrc).mpr hteq⟩
          · obtain ⟨t, ht1, ht2, hteq⟩ := quadrant_eCol_in_band3 (q := q) (ℓ := ℓ) (d₃ := d₃) (k := k.1) (by omega) (by omega) (by have := k.2; omega) y
            exact (W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨t, ht1, ht2,
              (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy hvr hrc).mpr hteq⟩
        · exact Or.inr ⟨flipRow (2 * q) rev r, c, hvr, hrc⟩
      have hnot_vac_small : ∀ (r c : Fin (2 * q)), r.1 < r_lo → x ∈ W.cellV rev r c →
          ∃ r' c' : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r' ∧ x ∈ W.cell r' c' :=
        fun r c hr hrc => ⟨flipRow (2 * q) rev r, c, quadrant_not_vacant_of_small hℓd₁ hd₁α y r hr, hrc⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1234 | hZ
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1234 with h123 | hD
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
          · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
            · rcases (Wd k).hW_sub x hW with hQint | hPw_m
              · left
                have hx_sup := List.mem_of_mem_tail (List.dropLast_subset _ hQint)
                obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx_sup
                have hm_le : m ≤ (Q (σ k)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
                have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) (Q (σ k)) (hQ_path (σ k)) hQint
                exact ⟨m, hm_le,
                  by by_contra h0; exact hne.1 ((by congr 1; omega : _ = (Q (σ k)).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_zero _)),
                  by by_contra hL; exact hne.2 ((by congr 1; omega : _ = (Q (σ k)).support[(Q (σ k)).length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last _)), rfl⟩
              · right
                obtain ⟨r, c, hr1, hr2, _, hrc⟩ := (Wd k).hW_box x hW
                obtain ⟨rP, hrP⟩ := (hPw k).in_col hPw_m
                have heq : (r, c) = (rP, wCol k) := by by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrc hrP
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                exact hcol_band3 r (wCol k) hr1 hr2 (Or.inl rfl) hrc
            · right
              obtain ⟨r, _, hr2, hrc⟩ := hupL_cells x hU
              by_cases hlt : r.1 < r_lo
              · exact Or.inr (hnot_vac_small r (wCol k) hlt hrc)
              · exact hcol_band3 r (wCol k) (by omega) hr2 (Or.inl rfl) hrc
          · right; right
            obtain ⟨c', _, _, hrc⟩ := hmidJ_cells x hJ
            exact hnot_vac_small (archRow k) c' (by dsimp only [archRow, r_lo]; omega) hrc
        · right
          obtain ⟨r, _, hr2, hrc⟩ := hdnR_cells x hD
          by_cases hlt : r.1 < r_lo
          · exact Or.inr (hnot_vac_small r (eCol k) hlt hrc)
          · exact hcol_band3 r (eCol k) (by omega) hr2 (Or.inr rfl) hrc
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hZ
        rcases (Zd k).hW_sub x hZ with hQint | hPe_m
        · left
          have hx_sup := List.mem_of_mem_tail (List.dropLast_subset _ hQint)
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx_sup
          have hm_le : m ≤ (Q (σ k)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
          have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) (Q (σ k)) (hQ_path (σ k)) hQint
          exact ⟨m, hm_le,
            by by_contra h0; exact hne.1 ((by congr 1; omega : _ = (Q (σ k)).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_zero _)),
            by by_contra hL; exact hne.2 ((by congr 1; omega : _ = (Q (σ k)).support[(Q (σ k)).length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last _)), rfl⟩
        · right
          obtain ⟨r, c, hr1, hr2, _, hrc⟩ := (Zd k).hW_box x hZ
          obtain ⟨rP, hrP⟩ := (hPe k).in_col hPe_m
          have heq : (r, c) = (rP, eCol k) := by by_contra hne; exact Finset.disjoint_left.mp (W.cellV_disj rev _ _ _ _ hne) hrc hrP
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hcol_band3 r (eCol k) hr1 hr2 (Or.inr rfl) hrc
  -- Step 5: Prove pairwise disjointness of `Y_rank k₁` and `Y_rank k₂` for `k₁ < k₂`!
  choose Y_rank hY_rank_s using hbuild_rank
  -- Helper: `Q (σ k₂)`'s internal vertices lie strictly OUTSIDE `InClosedInner (Cy (σ k₁)).C` when `k₁ < k₂`!
  have hQ_out_inner : ∀ k₁ k₂ : Fin β', k₁.1 < k₂.1 →
      ∀ x ∈ (Q (σ k₂)).support.tail.dropLast, ¬ Γ.InClosedInner (Cy (σ k₁)).C x := by
    intro k₁ k₂ hlt x hx hcl
    have hx_sup := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx_sup
    have hm_le : m ≤ (Q (σ k₂)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
    have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) (Q (σ k₂)) (hQ_path (σ k₂)) hx
    have hm0 : 0 < m := by by_contra h0; exact hne.1 ((by congr 1; omega : _ = (Q (σ k₂)).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_zero _))
    have hmL : m < (Q (σ k₂)).length := by by_contra hL; exact hne.2 ((by congr 1; omega : _ = (Q (σ k₂)).support[(Q (σ k₂)).length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last _))
    have hne_σ : σ k₂ ≠ σ k₁ := fun h => by have := σ.injective h; omega
    rcases hcl with hon | hstr
    · rcases ((Cy (σ k₁)).hL_verts _).mp (((Cy (σ k₁)).hC_on _).mp hon) with hQ1 | hPT1
      · obtain ⟨m₁, hm₁, hmeq⟩ := List.mem_iff_getElem.mp hQ1
        have hm₁_le : m₁ ≤ (Q (σ k₁)).length := by rw [SimpleGraph.Walk.length_support] at hm₁; omega
        obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hQ_intV (σ k₂) m hm_le hm0 hmL
        have hm₁0 : m₁ ≠ 0 := by
          intro h0; subst h0; rw [walk_support_zero] at hmeq
          rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L _).mp (huV (σ k₁)) with ⟨r', _, _, h'⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) (hmeq ▸ hrc) h'
        have hm₁L : m₁ ≠ (Q (σ k₁)).length := by
          intro hL; subst hL; rw [walk_support_last] at hmeq
          rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R _).mp (hvV (σ k₁)) with ⟨r', _, _, h'⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) (hmeq ▸ hrc) h'
        exact hQ_disj (σ k₂) (σ k₁) hne_σ m hm_le hm0 hmL m₁ hm₁_le (by omega) (by omega) hmeq.symm
      · -- `Q (σ k₂)`'s internal vertex cannot lie in `U.T.verts`!
        have hmT : (Q (σ k₂)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.T.verts := by
          have h1 : ∀ {a b : ℕ} (wk : U.T.adj.Walk a b), a ∈ U.T.verts → ∀ z ∈ wk.support, z ∈ U.T.verts := by
            intro a b wk; induction wk with
            | nil => intro ha z hz; simp at hz; rwa [hz]
            | cons h _ ih =>
              intro ha z hz; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact ha
              · exact ih (U.T.adj_verts _ _ h).2 z hz
          have hvT : vV (σ k₁) ∈ U.T.verts := U.hT_verts ▸ Finset.mem_union_right _ (U.hTR_verts ▸ by
            rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R (vV (σ k₁))).mp (hvV (σ k₁)) with ⟨r', h1', h2', h3'⟩
            exact (mem_colSegVertsV_iff W rev r_A r_B c_R (vV (σ k₁))).mpr ⟨r', by dsimp only [r_A, r_lo] at h1' ⊢; omega, h2', h3'⟩)
          exact h1 (Cy (σ k₁)).P_T hvT _ hPT1
        obtain ⟨r, c, hr1, _, hc1, hc2, hrc⟩ := hQ_intV (σ k₂) m hm_le hm0 hmL
        rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hmT
        rcases hmT with (hL | hQA) | hR
        · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L _).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_L (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc h'
        · obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 _ (U.hQ_A_subJ _ (List.mem_toFinset.mp hQA))
          exact Finset.disjoint_left.mp (W.cellV_disj rev r c ⟨r_A, by dsimp only [r_A]; omega⟩ c'
            (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [r_A, r_lo] at hr1 this; omega)) hrc h'
        · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R _).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
          exact Finset.disjoint_left.mp (W.cellV_disj rev r c r' c_R (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrc h'
    · -- `hstr` gives `StrictSub (σ k₂) (σ k₁)`, contradicting `StrictSub (σ k₁) (σ k₂)`!
      have h1 := hlam_in (σ k₂) (σ k₁) hne_σ m hm_le hm0 hmL hstr
      have h2 := hσ_nest k₁ k₂ hlt
      rcases h2.2 with ⟨f, hf2, hnf1⟩
      exact hnf1 (h1.1 f hf2)
  have hY_disj_lt : ∀ k₁ k₂ : Fin β', k₁.1 < k₂.1 → ∀ x ∈ (Y_rank k₁).support, x ∉ (Y_rank k₂).support := by
    intro k₁ k₂ hlt x hx1 hx2
    -- Helper: `x ∈ W_{k₁} ∪ Z_{k₁}` CANNOT lie in `W_{k₂} ∪ Z_{k₂}`!
    have hWZ_disj : ∀ (y₁ y₂ : Bool),
        (if y₁ then x ∈ (Zd k₁).W_side.support else x ∈ (Wd k₁).W_side.support) →
        (if y₂ then x ∈ (Zd k₂).W_side.support else x ∈ (Wd k₂).W_side.support) → False := by
      intro y₁ y₂ h1 h2
      have hx_inC1 : Γ.InClosedInner (Cy (σ k₁)).C x := by
        cases y₁
        · exact (Wd k₁).hW_inC x h1
        · exact (Zd k₁).hW_inC x h1
      have hcol1 : ∃ r₁ c₁ : Fin (2 * q), (c₁.1 ≤ (wCol k₁).1 ∨ (eCol k₁).1 ≤ c₁.1) ∧ x ∈ W.cellV rev r₁ c₁ := by
        cases y₁
        · obtain ⟨r₁, c₁, _, _, hc₁, hrc₁⟩ := (Wd k₁).hW_box x h1
          simp only [Bool.false_eq_true, ↓reduceIte] at hc₁; exact ⟨r₁, c₁, Or.inl hc₁.2, hrc₁⟩
        · obtain ⟨r₁, c₁, _, _, hc₁, hrc₁⟩ := (Zd k₁).hW_box x h1
          simp only [↓reduceIte] at hc₁; exact ⟨r₁, c₁, Or.inr hc₁.1, hrc₁⟩
      obtain ⟨r₁, c₁, hc1_side, hrc1⟩ := hcol1
      cases y₂
      · rcases (Wd k₂).hW_sub x h2 with hQ2 | hP2
        · exact hQ_out_inner k₁ k₂ hlt x hQ2 hx_inC1
        · obtain ⟨r₂, hrc2⟩ := (hPw k₂).in_col hP2
          exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ c₁ r₂ (wCol k₂)
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hc1_side this; omega)) hrc1 hrc2
      · rcases (Zd k₂).hW_sub x h2 with hQ2 | hP2
        · exact hQ_out_inner k₁ k₂ hlt x hQ2 hx_inC1
        · obtain ⟨r₂, hrc2⟩ := (hPe k₂).in_col hP2
          exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ c₁ r₂ (eCol k₂)
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hc1_side this; omega)) hrc1 hrc2
    -- Helper: vertical leg of `k₁` avoids `W_{k₂} ∪ Z_{k₂}` by Claim 11.4 + column disjointness!
    have hleg1_not_WZ2 : ∀ (r₁ : Fin (2 * q)),
        (x ∈ W.cellV rev r₁ (wCol k₁) ∨ x ∈ W.cellV rev r₁ (eCol k₁)) →
        ((x ∈ (Pw k₁).support ∧ ∃ (m : ℕ) (hm : m ≤ (Pw k₁).length), m ≤ (Wd k₁).k_t ∧
          (Pw k₁).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
         (x ∈ (Pe k₁).support ∧ ∃ (m : ℕ) (hm : m ≤ (Pe k₁).length), m ≤ (Zd k₁).k_t ∧
          (Pe k₁).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x)) →
        x ∉ (Wd k₂).W_side.support ∧
        x ∉ (Zd k₂).W_side.support := by
      intro r₁ hcol hleg
      have hQ2_not_in_C1 : ∀ k (hk : k ≤ (Q (σ k₂)).length), 0 < k → k < (Q (σ k₂)).length →
          ¬ Γ.InStrictInner (Cy (σ k₁)).C ((Q (σ k₂)).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        intro k hk hk0 hkL hstr
        have hne_σ : σ k₂ ≠ σ k₁ := fun h => by have := σ.injective h; omega
        have h1 := hlam_in (σ k₂) (σ k₁) hne_σ k hk hk0 hkL hstr
        rcases (hσ_nest k₁ k₂ hlt).2 with ⟨f, hf2, hnf1⟩
        exact hnf1 (h1.1 f hf2)
      have hne_σ : σ k₁ ≠ σ k₂ := fun h => by have := σ.injective h; omega
      rcases hleg with ⟨_, m, hm, hm_le, rfl⟩ | ⟨_, m, hm, hm_le, rfl⟩
      · constructor
        · intro hxW2
          rcases (Wd k₂).hW_sub _ hxW2 with hQ2 | hPw2
          · have hlt_m := claim_11_4_top_order W rev r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega)
              (by dsimp only [r_B]; omega) c_L c_R (by dsimp only [c_L, c_R]; omega) U
              (Q (σ k₁)) (Q (σ k₂)) (hQ_path (σ k₁)) (hQ_len (σ k₂))
              (huV (σ k₁)) (hvV (σ k₁)) (huV (σ k₂)) (hvV (σ k₂))
              (hQ_intV (σ k₁)) (hQ_intV (σ k₂)) (hQ_disj (σ k₁) (σ k₂) hne_σ)
              (Cy (σ k₁)) hQ2_not_in_C1 (wCol k₁) (by dsimp only [wCol, c_L]; omega) (by dsimp only [wCol, c_R]; omega)
              (Pw k₁) (hPw k₁) (Wd k₁).hk_t hm (Wd k₁).hkt_min (Wd k₁).hkt_hit
              (List.mem_of_mem_tail (List.dropLast_subset _ hQ2))
            omega
          · obtain ⟨r2, hr2⟩ := (hPw k₂).in_col hPw2
            obtain ⟨rP, hrP⟩ := (hPw k₁).in_col (List.getElem_mem _)
            exact Finset.disjoint_left.mp (W.cellV_disj rev rP (wCol k₁) r2 (wCol k₂)
              (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol] at this; omega)) hrP hr2
        · intro hxZ2
          obtain ⟨r2, c2, _, _, hc2, hr2⟩ := (Zd k₂).hW_box _ hxZ2
          simp only [↓reduceIte] at hc2
          obtain ⟨rP, hrP⟩ := (hPw k₁).in_col (List.getElem_mem _)
          exact Finset.disjoint_left.mp (W.cellV_disj rev rP (wCol k₁) r2 c2
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hc2 this; omega)) hrP hr2
      · constructor
        · intro hxW2
          obtain ⟨r2, c2, _, _, hc2, hr2⟩ := (Wd k₂).hW_box _ hxW2
          simp only [Bool.false_eq_true, ↓reduceIte] at hc2
          obtain ⟨rP, hrP⟩ := (hPe k₁).in_col (List.getElem_mem _)
          exact Finset.disjoint_left.mp (W.cellV_disj rev rP (eCol k₁) r2 c2
            (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at hc2 this; omega)) hrP hr2
        · intro hxZ2
          rcases (Zd k₂).hW_sub _ hxZ2 with hQ2 | hPe2
          · have hlt_m := claim_11_4_top_order W rev r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega)
              (by dsimp only [r_B]; omega) c_L c_R (by dsimp only [c_L, c_R]; omega) U
              (Q (σ k₁)) (Q (σ k₂)) (hQ_path (σ k₁)) (hQ_len (σ k₂))
              (huV (σ k₁)) (hvV (σ k₁)) (huV (σ k₂)) (hvV (σ k₂))
              (hQ_intV (σ k₁)) (hQ_intV (σ k₂)) (hQ_disj (σ k₁) (σ k₂) hne_σ)
              (Cy (σ k₁)) hQ2_not_in_C1 (eCol k₁) (by dsimp only [eCol, c_L]; omega) (by dsimp only [eCol, c_R]; omega)
              (Pe k₁) (hPe k₁) (Zd k₁).hk_t hm (Zd k₁).hkt_min (Zd k₁).hkt_hit
              (List.mem_of_mem_tail (List.dropLast_subset _ hQ2))
            omega
          · obtain ⟨r2, hr2⟩ := (hPe k₂).in_col hPe2
            obtain ⟨rP, hrP⟩ := (hPe k₁).in_col (List.getElem_mem _)
            exact Finset.disjoint_left.mp (W.cellV_disj rev rP (eCol k₁) r2 (eCol k₂)
              (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [eCol] at this; omega)) hrP hr2
    -- Now check all 4 × 4 cases of `(hY_rank_s k₁).2.1 x hx1` vs `(hY_rank_s k₂).2.1 x hx2`!
    rcases (hY_rank_s k₁).2.1 x hx1 with hW1 | hZ1 | ⟨r₁, hr11, hr12, hc1_lr, _, hleg1⟩ | ⟨c₁, hc11, hc12, hJ1⟩ <;>
    rcases (hY_rank_s k₂).2.1 x hx2 with hW2 | hZ2 | ⟨r₂, hr21, hr22, hc2_lr, hleg2_av, _⟩ | ⟨c₂, hc21, hc22, hJ2⟩
    · exact hWZ_disj false false hW1 hW2
    · exact hWZ_disj false true hW1 hZ2
    · exact (hleg2_av k₁ hlt).1 hW1
    · obtain ⟨r₁, _, hr1, _, _, h1⟩ := (Wd k₁).hW_box x hW1
      exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ _ (archRow k₂) c₂
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow, r_lo] at hr1 this; omega)) h1 hJ2
    · exact hWZ_disj true false hZ1 hW2
    · exact hWZ_disj true true hZ1 hZ2
    · exact (hleg2_av k₁ hlt).2 hZ1
    · obtain ⟨r₁, _, hr1, _, _, h1⟩ := (Zd k₁).hW_box x hZ1
      exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ _ (archRow k₂) c₂
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow, r_lo] at hr1 this; omega)) h1 hJ2
    · exact (hleg1_not_WZ2 r₁ hc1_lr hleg1).1 hW2
    · exact (hleg1_not_WZ2 r₁ hc1_lr hleg1).2 hZ2
    · rcases hc1_lr with h1 | h1 <;> rcases hc2_lr with h2 | h2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ (wCol k₁) r₂ (wCol k₂)
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol] at this; omega)) h1 h2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ (wCol k₁) r₂ (eCol k₂)
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at this; omega)) h1 h2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ (eCol k₁) r₂ (wCol k₂)
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol, eCol] at this; omega)) h1 h2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ (eCol k₁) r₂ (eCol k₂)
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [eCol] at this; omega)) h1 h2
    · rcases hc1_lr with h1 | h1
      · exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ (wCol k₁) (archRow k₂) c₂
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [wCol] at hc21 this; omega)) h1 hJ2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ (eCol k₁) (archRow k₂) c₂
          (fun h => by have := congrArg (fun p => p.2.1) h; dsimp only [eCol] at hc22 this; omega)) h1 hJ2
    · obtain ⟨r₂, _, hr2, _, _, h2⟩ := (Wd k₂).hW_box x hW2
      exact Finset.disjoint_left.mp (W.cellV_disj rev (archRow k₁) c₁ r₂ _
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow, r_lo] at hr2 this; omega)) hJ1 h2
    · obtain ⟨r₂, _, hr2, _, _, h2⟩ := (Zd k₂).hW_box x hZ2
      exact Finset.disjoint_left.mp (W.cellV_disj rev (archRow k₁) c₁ r₂ _
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow, r_lo] at hr2 this; omega)) hJ1 h2
    · rcases hc2_lr with h2 | h2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev (archRow k₁) c₁ r₂ (wCol k₂)
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow] at hr21 this; omega)) hJ1 h2
      · exact Finset.disjoint_left.mp (W.cellV_disj rev (archRow k₁) c₁ r₂ (eCol k₂)
          (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow] at hr21 this; omega)) hJ1 h2
    · exact Finset.disjoint_left.mp (W.cellV_disj rev (archRow k₁) c₁ (archRow k₂) c₂
        (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only [archRow] at this; omega)) hJ1 hJ2
  -- Step 6: Unpermute `Y_rank` by `σ.symm` to index by original `i : Fin β'`!
  have hQ_s1_aux : ∀ a b : Fin β', a = b →
      (Q a).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len a; omega) =
      (Q b).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len b; omega) := by
    rintro a _ rfl; rfl
  have hQ_sL_aux : ∀ a b : Fin β', a = b →
      (Q a).support[(Q a).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len a; omega) =
      (Q b).support[(Q b).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len b; omega) := by
    rintro a _ rfl; rfl
  have hQ_s1 : ∀ i : Fin β',
      (Q (σ (σ.symm i))).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ (σ.symm i)); omega) =
      (Q i).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega) :=
    fun i => hQ_s1_aux _ _ (Equiv.apply_symm_apply σ i)
  have hQ_sL : ∀ i : Fin β',
      (Q (σ (σ.symm i))).support[(Q (σ (σ.symm i))).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ (σ.symm i)); omega) =
      (Q i).support[(Q i).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega) :=
    fun i => hQ_sL_aux _ _ (Equiv.apply_symm_apply σ i)
  let Y : ∀ i : Fin β', Γ.adj.Walk
      ((Q i).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega))
      ((Q i).support[(Q i).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega)) :=
    fun i => (Y_rank (σ.symm i)).copy (hQ_s1 i) (hQ_sL i)
  let rowOf : Fin β' → Fin (2 * q) := fun i => flipRow (2 * q) rev (archRow (σ.symm i))
  refine ⟨Y, rowOf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact SimpleGraph.Walk.IsPath.mk' (by simpa [Y, SimpleGraph.Walk.support_copy] using (hY_rank_s (σ.symm i)).1.support_nodup)
  · intro i j hij x hxi hxj
    rw [SimpleGraph.Walk.support_copy] at hxi hxj
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hY_disj_lt (σ.symm i) (σ.symm j) hlt x hxi hxj
    · exact hY_disj_lt (σ.symm j) (σ.symm i) hgt x hxj hxi
  · intro i x hx
    rw [SimpleGraph.Walk.support_copy] at hx
    exact (hY_rank_s (σ.symm i)).2.2.1 x hx
  · intro i
    have haf := quadrant_archRow_frameSide (by omega : ℓ + d₃ < q) (by omega : d₃ < ℓ) (by omega : (σ.symm i).1 < d₃) y
    exact ⟨haf.1, hV_to_quad (archRow (σ.symm i)) c_ℓ (by dsimp only [archRow]; omega)
        (by dsimp only [c_L]; omega) (by dsimp only [c_R]; omega), haf.2⟩
  · intro i j hij heq
    have h1 := flipRow_inj (2 * q) rev heq
    have h2 : (σ.symm i).1 = (σ.symm j).1 := by
      have := congrArg Fin.val h1; dsimp only [archRow] at this; omega
    exact hij (σ.symm.injective (Fin.ext h2))
  · intro i
    obtain ⟨a, b, hab, hble, hiff, hcell⟩ := (hY_rank_s (σ.symm i)).2.2.2.1
    have hlen_eq : (Y i).length = (Y_rank (σ.symm i)).length := SimpleGraph.Walk.length_copy _ _ _
    refine ⟨a, b, hab, hlen_eq.symm ▸ hble, fun m hm => ?_, fun m hm h1 h2 => ?_⟩
    · have hget : (Y i).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (Y_rank (σ.symm i)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        simp [Y, SimpleGraph.Walk.support_copy]
      rw [hget]; exact hiff m (by omega)
    · have hget : (Y i).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (Y_rank (σ.symm i)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
        simp [Y, SimpleGraph.Walk.support_copy]
      rw [hget]; exact hcell m (by omega) h1 h2
  · intro i x hx
    rw [SimpleGraph.Walk.support_copy] at hx
    rcases (hY_rank_s (σ.symm i)).2.2.2.2 x hx with ⟨m, hm, hm0, hmL, hmeq⟩ | h2 | h3
    · left
      generalize hk : σ.symm i = k at hm hmL hmeq
      have hσk : σ k = i := hk ▸ Equiv.apply_symm_apply σ i
      subst hσk
      exact ⟨m, hm, hm0, hmL, hmeq⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

end Workspace

end MinorDecomp

