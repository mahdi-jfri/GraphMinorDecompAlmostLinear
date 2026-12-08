/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.UntangledArch
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import MinorDecomp.Wram.FastArithHook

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

private theorem bool_eq_false_or_true (b : Bool) : b = false ∨ b = true := by cases b <;> simp

private theorem cellV_eq_of_mem {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    {r₁ c₁ r₂ c₂ : Fin q} {x : ℕ} (h1 : x ∈ W.cellV rev r₁ c₁) (h2 : x ∈ W.cellV rev r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  have heq : (r₁, c₁) = (r₂, c₂) := by
    by_contra hne
    exact Finset.disjoint_left.mp (W.cellV_disj rev r₁ c₁ r₂ c₂ hne) h1 h2
  exact Prod.mk.inj heq

private theorem cellV_col_ne_disj {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    {r₁ c₁ r₂ c₂ : Fin q} {x : ℕ} (hne : c₁.1 ≠ c₂.1)
    (h1 : x ∈ W.cellV rev r₁ c₁) (h2 : x ∈ W.cellV rev r₂ c₂) : False :=
  hne (congrArg Fin.val (cellV_eq_of_mem W rev h1 h2).2)

private theorem cellV_row_ne_disj {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    {r₁ c₁ r₂ c₂ : Fin q} {x : ℕ} (hne : r₁.1 ≠ r₂.1)
    (h1 : x ∈ W.cellV rev r₁ c₁) (h2 : x ∈ W.cellV rev r₂ c₂) : False :=
  hne (congrArg Fin.val (cellV_eq_of_mem W rev h1 h2).1)

private theorem walk_support_sub_verts {G : FinSimpleGraph} {x y : ℕ}
    (wk : G.adj.Walk x y) (hx : x ∈ G.verts) : ∀ z ∈ wk.support, z ∈ G.verts := by
  induction wk with
  | nil => intro z hz; simp at hz; rwa [hz]
  | cons h _ ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih (G.adj_verts _ _ h).2 z hz

private theorem uArch_PT_sub_T {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    {r_A r_lo r_B : ℕ} (hrA : r_A ≤ r_lo) {c_L c_R : Fin q}
    (U : UArchData W rev r_A r_B c_L c_R) {u v : ℕ} {Q : Γ.adj.Walk u v}
    (hv : v ∈ colSegVertsV W rev r_lo r_B c_R) (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q) :
    ∀ z ∈ Cy.P_T.support, z ∈ U.T.verts := by
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, hrv1, hrv2, hrv_c⟩
  have hvT : v ∈ U.T.verts := U.hT_verts ▸ Finset.mem_union_right _ (U.hTR_verts ▸
    (mem_colSegVertsV_iff W rev r_A r_B c_R v).mpr ⟨rv, by omega, hrv2, hrv_c⟩)
  exact walk_support_sub_verts Cy.P_T hvT

private theorem mem_QA_of_mem_uArch_T {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    {r_A r_B : ℕ} {c_L c_R : Fin q} (U : UArchData W rev r_A r_B c_L c_R)
    {r c : Fin q} {x : ℕ} (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    (hx : x ∈ W.cellV rev r c) (hxT : x ∈ U.T.verts) : x ∈ U.Q_A.support := by
  rw [U.hT_verts, Finset.mem_union, Finset.mem_union] at hxT
  rcases hxT with (hL | hQA) | hR
  · rcases (mem_colSegVertsV_iff W rev r_A r_B c_L x).mp (U.hTL_verts ▸ hL) with ⟨r', _, _, h'⟩
    exact False.elim (cellV_col_ne_disj W rev (by omega) hx h')
  · exact List.mem_toFinset.mp hQA
  · rcases (mem_colSegVertsV_iff W rev r_A r_B c_R x).mp (U.hTR_verts ▸ hR) with ⟨r', _, _, h'⟩
    exact False.elim (cellV_col_ne_disj W rev (by omega) hx h')

private theorem not_mem_uArch_T_of_strict_box {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    {r_A r_B : ℕ} {c_L c_R : Fin q} (U : UArchData W rev r_A r_B c_L c_R)
    {r c : Fin q} {x : ℕ} (hr : r_A < r.1) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    (hx : x ∈ W.cellV rev r c) (hxT : x ∈ U.T.verts) : False := by
  have hQA := mem_QA_of_mem_uArch_T W rev U hc1 hc2 hx hxT
  obtain ⟨c', h'⟩ := U.hJ_A.1.2.1 x (U.hQ_A_subJ x hQA)
  exact cellV_row_ne_disj W rev (by dsimp only; omega) hx h'

private theorem not_both_sides_insideFlag_of_onCycle {Γ : PlaneGraph} {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) {f : Fin Γ.map.F}
    (hon : Γ.map.toMap.OnCycle C f) (hf : Γ.InsideFlag C f) (ht2 : Γ.InsideFlag C (Γ.map.t2 f)) :
    False := by
  rcases hon with ⟨c0, hc0, hse⟩
  have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC.1
  have hsf_t0 : ∀ z, Γ.map.toMap.SameFaceSide C z (Γ.map.t0 z) := fun z =>
    Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C)) _ _ (Or.inl (Or.inl rfl))
  have hM := Γ.map_valid.1.1
  rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with hf_eq | hf_eq | hf_eq | hf_eq
  · rw [hf_eq] at hf ht2
    rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
    · exact hf h
    · exact ht2 h
  · rw [hf_eq] at hf ht2
    rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
    · exact hf (Relation.EqvGen.trans _ _ _ h (hsf_t0 c0))
    · have ht2' : Γ.InsideFlag C (Γ.map.t0 (Γ.map.t2 c0)) := by simpa only [hM.t0_t2] using ht2
      exact ht2' (Relation.EqvGen.trans _ _ _ h (hsf_t0 (Γ.map.t2 c0)))
  · rw [hf_eq] at hf ht2
    rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
    · exact (by simpa only [hM.t2_t2] using ht2 : Γ.InsideFlag C c0) h
    · exact hf h
  · rw [hf_eq] at hf ht2
    rcases htwo.2.2 c0 hc0 Γ.outerFace with h | h
    · have ht2' : Γ.InsideFlag C (Γ.map.t0 c0) := by
        rw [hM.t0_t2 c0, hM.t2_t2] at ht2; exact ht2
      exact ht2' (Relation.EqvGen.trans _ _ _ h (hsf_t0 c0))
    · exact hf (Relation.EqvGen.trans _ _ _ h (hsf_t0 (Γ.map.t2 c0)))

private theorem walk_edges_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; exact hi) =
      s(p.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega),
        p.support[i + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons _ rest ih =>
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_zero,
        SimpleGraph.Walk.support_cons, List.getElem_cons_succ, walk_support_zero]
    | succ i' =>
      simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ, SimpleGraph.Walk.support_cons]
      exact ih i' (by simp at hi; omega)

private theorem walkSlice_edges_eq_drop_take {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    (walkSlice w a b hab hb).2.2.edges = (w.edges.drop a).take (b - a) := by
  have h1 : (walkSlice w a b hab hb).2.2.edges.length = b - a := by
    rw [SimpleGraph.Walk.length_edges, walkSlice_len]
  have h2 : ((w.edges.drop a).take (b - a)).length = b - a := by
    rw [List.length_take, List.length_drop, SimpleGraph.Walk.length_edges]; omega
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  have hi_lt : i < b - a := by omega
  rw [List.getElem_take, List.getElem_drop]
  have hl := walkSlice_len w a b hab hb
  rw [walk_edges_getElem (walkSlice w a b hab hb).2.2 i (by omega),
      walk_edges_getElem w (a + i) (by omega),
      walkSlice_getElem w a b hab hb i (by omega),
      walkSlice_getElem w a b hab hb (i + 1) (by omega)]
  simp only [Nat.add_assoc]

private theorem walk_edges_split3 {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) :
    w.edges = (walkSlice w 0 a (Nat.zero_le _) (by omega)).2.2.edges ++
              (walkSlice w a b hab hb).2.2.edges ++
              (walkSlice w b w.length hb le_rfl).2.2.edges := by
  have h1 : (walkSlice w 0 a (Nat.zero_le _) (by omega)).2.2.edges = w.edges.take a := by
    simpa using walkSlice_edges_eq_drop_take w 0 a (Nat.zero_le _) (by omega)
  have h2 : (walkSlice w a b hab hb).2.2.edges = (w.edges.drop a).take (b - a) :=
    walkSlice_edges_eq_drop_take w a b hab hb
  have h3 : (walkSlice w b w.length hb le_rfl).2.2.edges = w.edges.drop b := by
    have h := walkSlice_edges_eq_drop_take w b w.length hb le_rfl
    have htk : (w.edges.drop b).take (w.length - b) = w.edges.drop b :=
      List.take_of_length_le (by rw [List.length_drop, SimpleGraph.Walk.length_edges])
    rwa [htk] at h
  rw [h1, h2, h3, List.append_assoc]
  have hd : w.edges.drop b = (w.edges.drop a).drop (b - a) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hd, List.take_append_drop, List.take_append_drop]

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

private def SidePathValidW {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (k_t : ℕ) {a b : ℕ} (Wc : Γ.adj.Walk a b) : Prop :=
  Wc.IsPath ∧
  (∀ x ∈ Wc.support, x ∈ Q.support.tail.dropLast ∨ x ∈ P.support) ∧
  (∀ x ∈ Wc.support, ∃ r c' : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c'.1 ∧ c'.1 < c_R.1 ∧
    x ∈ W.cellV rev r c') ∧
  (∀ x ∈ Wc.support, Γ.InClosedInner Cy.C x) ∧
  (∀ e ∈ Wc.edges, ∀ z, Γ.flagOfEdge e z → Γ.map.toMap.OnCycle Cy.C z ∨ Γ.InsideFlag Cy.C z) ∧
  (∀ k (hk : k ≤ P.length), P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Wc.support →
    k_t ≤ k)

private def sidePathCost {Γ : PlaneGraph} {uP vP a b : ℕ}
    (P : Γ.adj.Walk uP vP) (Wc : Γ.adj.Walk a b) : ℕ :=
  (Wc.edges.filter fun e => decide (e ∉ P.edges)).length

private theorem sidePath_find_kt {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_lo r_B : ℕ) (hrlo0 : 0 < r_lo) (hrB : r_B + 1 < q) (c_L c_R : Fin q)
    {u v : ℕ} (Q : Γ.adj.Walk u v)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P) :
    ∃ (k_t : ℕ) (hk_t : k_t ≤ P.length) (m_t : ℕ) (hmt_le : m_t ≤ Q.length) (rt : Fin q),
      (∀ m (hm : m ≤ P.length), m < k_t →
        P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support) ∧
      P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support ∧
      0 < m_t ∧ m_t < Q.length ∧
      Q.support[m_t]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
      r_lo ≤ rt.1 ∧ rt.1 ≤ r_B ∧
      P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev rt c := by
  classical
  have hq : 0 < q := by omega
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
  obtain ⟨x_hit, hx_P, hx_Q⟩ := W.columnV_separates rev hq c P hP Q hru_c hrv_c hc1 hc2 hQ_rows
  let SP := (Finset.range (P.length + 1)).filter fun k =>
    ∃ hk : k ≤ P.length, P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Q.support
  have hSP_ne : SP.Nonempty := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_P
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [SimpleGraph.Walk.length_support] at hk; omega),
      by rw [SimpleGraph.Walk.length_support] at hk; omega, hx_Q⟩⟩
  let k_t := SP.min' hSP_ne
  obtain ⟨hk_t, hkt_Q⟩ := (Finset.mem_filter.mp (Finset.min'_mem SP hSP_ne)).2
  have hkt_min : ∀ m (hm : m ≤ P.length), m < k_t →
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support := by
    intro m hm hlt hmem
    have := Finset.min'_le SP m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hmem⟩); omega
  obtain ⟨m_t, hmt_sup, hmt_eq⟩ := List.mem_iff_getElem.mp hkt_Q
  have hmt_le : m_t ≤ Q.length := by rw [SimpleGraph.Walk.length_support] at hmt_sup; omega
  obtain ⟨rt, hrt_c⟩ := hP.in_col (List.getElem_mem (n := k_t) (by rw [SimpleGraph.Walk.length_support]; omega))
  have hmt0 : 0 < m_t := by
    by_contra h0
    have hmt_eq' : u = P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      (walk_support_zero Q).symm.trans ((by congr 1; omega : Q.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = Q.support[m_t]'hmt_sup).trans hmt_eq)
    exact cellV_col_ne_disj W rev (by omega) (hmt_eq' ▸ hru_c) hrt_c
  have hmtL : m_t < Q.length := by
    by_contra hL
    have hmt_eq' : v = P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      (walk_support_last Q).symm.trans ((by congr 1; omega : Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = Q.support[m_t]'hmt_sup).trans hmt_eq)
    exact cellV_col_ne_disj W rev (by omega) (hmt_eq' ▸ hrv_c) hrt_c
  obtain ⟨r', c', hr1, hr2, _, _, hrc'⟩ := hQ_int m_t hmt_le hmt0 hmtL
  have hr_eq : r' = rt := (cellV_eq_of_mem W rev (hmt_eq ▸ hrc') hrt_c).1
  exact ⟨k_t, hk_t, m_t, hmt_le, rt, hkt_min, hkt_Q, hmt0, hmtL, hmt_eq, hr_eq ▸ hr1, hr_eq ▸ hr2, hrt_c⟩

private theorem sidePath_u_int_col {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_lo r_B : ℕ) (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (fromRight : Bool) :
    ∃ r : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈
        W.cellV rev r (if fromRight then ⟨c_R.1 - 1, by omega⟩ else ⟨c_L.1 + 1, by omega⟩) := by
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨ru, _, _, hru_c⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, _, _, hrv_c⟩
  cases fromRight
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r1, c1, hr1, hr2, hc1', _, h1c⟩ := hQ_int 1 (by omega) (by omega) (by omega)
    have hadj : Γ.adj.Adj u (Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      have := walk_step_adj Q 0 (by omega); rwa [walk_support_zero Q] at this
    rcases W.observation_10_1 (flipRow q rev ru) c_L hru_c hadj with ⟨i', j', hv', _, hdj⟩ | ⟨_, hnotW⟩
    · have hj' : j' = c1 := by
        have heq : (i', j') = (flipRow q rev r1, c1) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' h1c
        exact (Prod.mk.inj heq).2
      rw [hj'] at hdj
      exact ⟨r1, hr1, hr2, (Fin.ext (by dsimp only; omega) : c1 = ⟨c_L.1 + 1, by omega⟩) ▸ h1c⟩
    · exact absurd (W.cell_sub_verts _ _ h1c) hnotW
  · simp only [↓reduceIte]
    obtain ⟨r1, c1, hr1, hr2, _, hc2', h1c⟩ := hQ_int (Q.length - 1) (by omega) (by omega) (by omega)
    have hadj : Γ.adj.Adj v (Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      have hstep := walk_step_adj Q (Q.length - 1) (by omega)
      have hget : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v :=
        (by congr 1; omega : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last Q)
      exact (hget ▸ hstep).symm
    rcases W.observation_10_1 (flipRow q rev rv) c_R hrv_c hadj with ⟨i', j', hv', _, hdj⟩ | ⟨_, hnotW⟩
    · have hj' : j' = c1 := by
        have heq : (i', j') = (flipRow q rev r1, c1) := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' h1c
        exact (Prod.mk.inj heq).2
      rw [hj'] at hdj
      exact ⟨r1, hr1, hr2, (Fin.ext (by dsimp only; omega) : c1 = ⟨c_R.1 - 1, by omega⟩) ▸ h1c⟩
    · exact absurd (W.cell_sub_verts _ _ h1c) hnotW

private theorem sidePath_init_valid {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_path : Q.IsPath) (hQ_len : 2 ≤ Q.length)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP)
    (k_t : ℕ) (hk_t : k_t ≤ P.length) (m_t : ℕ) (hmt_le : m_t ≤ Q.length)
    (hmt0 : 0 < m_t) (hmtL : m_t < Q.length)
    (hmt_eq : Q.support[m_t]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hkt_min : ∀ m (hm : m ≤ P.length), m < k_t →
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support)
    (fromRight : Bool) :
    ∃ W0 : Γ.adj.Walk
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)),
      SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t W0 := by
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
  have hfromSlice : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ Q.length) (ha0 : 0 < a) (hbL : b < Q.length)
      {s' t' : ℕ} (W0 : Γ.adj.Walk s' t')
      (hW0_p : W0.IsPath)
      (hW0_sub : ∀ x ∈ W0.support, x ∈ (walkSlice Q a b hab hb).2.2.support)
      (hW0_ed : ∀ e ∈ W0.edges, e ∈ (walkSlice Q a b hab hb).2.2.edges),
      SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t W0 := by
    intro a b hab hb ha0 hbL s' t' W0 hW0_p hW0_sub hW0_ed
    refine ⟨hW0_p, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff Q a b hab hb x).mp (hW0_sub x hx)
      exact Or.inl (hQ_int_mem k hk (by omega) (by omega))
    · intro x hx
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff Q a b hab hb x).mp (hW0_sub x hx)
      exact hQ_int k hk (by omega) (by omega)
    · intro x hx
      obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff Q a b hab hb x).mp (hW0_sub x hx)
      exact Or.inl ((Cy.hC_on _).mpr ((Cy.hL_verts _).mpr (Or.inl (List.getElem_mem _))))
    · intro e he z hfz
      left
      exact (Γ.onCycle_iff_vCycleHasEdge Cy.hC_real Cy.hC_len Cy.hC_lab z).mpr
        ⟨e, (Cy.hL_edges e).mpr (Or.inl (walkSlice_edges_subset Q a b hab hb e (hW0_ed e he))), hfz⟩
    · intro k hk hmem
      obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff Q a b hab hb _).mp (hW0_sub _ hmem)
      by_contra hlt; exact hkt_min k hk (by omega) (heq ▸ List.getElem_mem _)
  cases fromRight
  · let sl := walkSlice Q 1 m_t (by omega) hmt_le
    let W0 := sl.2.2.copy (walkSlice_fst Q 1 m_t (by omega) hmt_le) ((walkSlice_snd Q 1 m_t (by omega) hmt_le).trans hmt_eq)
    refine ⟨W0, hfromSlice 1 m_t (by omega) hmt_le (by omega) hmtL W0
      (SimpleGraph.Walk.IsPath.mk' (by simpa [W0, SimpleGraph.Walk.support_copy] using
        (walkSlice_isPath Q 1 m_t (by omega) hmt_le hQ_path).support_nodup))
      (fun x hx => by simpa [W0, SimpleGraph.Walk.support_copy] using hx)
      (fun e he => by simpa [W0, SimpleGraph.Walk.edges_copy] using he)⟩
  · let sl := walkSlice Q m_t (Q.length - 1) (by omega) (by omega)
    let W0 := sl.2.2.reverse.copy (walkSlice_snd Q m_t (Q.length - 1) (by omega) (by omega))
      ((walkSlice_fst Q m_t (Q.length - 1) (by omega) (by omega)).trans hmt_eq)
    refine ⟨W0, hfromSlice m_t (Q.length - 1) (by omega) (by omega) hmt0 (by omega) W0
      (SimpleGraph.Walk.IsPath.mk' (by simpa [W0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using
        (walkSlice_isPath Q m_t (Q.length - 1) (by omega) (by omega) hQ_path).support_nodup))
      (fun x hx => by simpa [W0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hx)
      (fun e he => by simpa [W0, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] using he)⟩

private theorem sidePath_Pseg_inC {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrloB : r_lo ≤ r_B) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_path : Q.IsPath)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P)
    (idx_a k_t : ℕ) (ha_le : idx_a ≤ P.length) (hk_t : k_t ≤ P.length)
    (ha_cell : P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c)
    (hnot_after : ∀ k (hk : k ≤ P.length), idx_a < k →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support)
    (rt : Fin q) (hrt1 : r_lo ≤ rt.1)
    (hrt_c : P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev rt c)
    (hkt_min : ∀ m (hm : m ≤ P.length), m < k_t →
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support) :
    idx_a + 2 ≤ k_t ∧
    (∀ k (hk : k ≤ P.length), idx_a < k → k < k_t →
      Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
  have hq : 0 < q := by omega
  obtain ⟨vtop, hvtop_P, hvtop_c⟩ := hP.hits_row W rev hq c ⟨r_A + 1, by omega⟩
  obtain ⟨ktop, hktop, hktop_eq⟩ := List.mem_iff_getElem.mp hvtop_P
  have hktop_le : ktop ≤ P.length := by rw [SimpleGraph.Walk.length_support] at hktop; omega
  have hktop_gt : idx_a < ktop := by
    by_contra hle; have hmono := hP.row_mono W rev hq c (by omega) ha_le (hktop_eq.symm ▸ hvtop_c) ha_cell
    dsimp only at hmono; omega
  have hktop_lt : ktop < k_t := by
    by_contra hge; have hmono := hP.row_mono W rev hq c (by omega) hktop_le hrt_c (hktop_eq.symm ▸ hvtop_c)
    dsimp only at hmono; omega
  refine ⟨by omega, ?_⟩
  have hvtop_in : Γ.InStrictInner Cy.C vtop :=
    uArchCycle_topStrip_inStrictInner W rev r_A r_lo r_B hrA hrB c_L c_R hcLR U
      hQ_path hu hv hQ_int Cy c hc1 hc2 vtop hvtop_c
  have hPT_sub := uArch_PT_sub_T W rev (by omega) U hv Cy
  have hav_mid : ∀ m (hm : m ≤ P.length), idx_a < m → m < k_t →
      ¬ Γ.OnCycleVert Cy.C (P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro m hm hm1 hm2 hon
    rcases (Cy.hL_verts _).mp ((Cy.hC_on _).mp hon) with hQ | hPT
    · exact hkt_min m hm hm2 hQ
    · obtain ⟨rm, hrm⟩ := hP.in_col (List.getElem_mem (n := m) (by rw [SimpleGraph.Walk.length_support]; omega))
      exact hnot_after m hm hm1 (mem_QA_of_mem_uArch_T W rev U hc1 hc2 hrm (hPT_sub _ hPT))
  intro k hk hk1 hk2
  let lo := min k ktop; let hi := max k ktop
  let sl := walkSlice P lo hi min_le_max (max_le hk hktop_le)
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
    exact (by simpa only [hlo, hhi, hktop_eq] using hiff :
      Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
        Γ.InStrictInner Cy.C vtop).mpr hvtop_in
  · have hlo : lo = ktop := Nat.min_eq_right (by omega); have hhi : hi = k := Nat.max_eq_left (by omega)
    exact (by simpa only [hlo, hhi, hktop_eq] using hiff :
      Γ.InStrictInner Cy.C vtop ↔
        Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))).mp hvtop_in

private structure SidePathCStarProps {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (idx_a k_t : ℕ) (ha_le : idx_a ≤ P.length)
    (hk_t : k_t ≤ P.length) (ha_lt_kt : idx_a < k_t) (fromRight : Bool)
    (W_star : Γ.adj.Walk
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (arc1 : Γ.adj.Walk (if fromRight then v else u) (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (arc2 : Γ.adj.Walk (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)) (if fromRight then v else u))
    (L_star : List ℕ) (C_star : List (Fin Γ.map.F)) : Prop where
  hC_star_real : Γ.IsRealCycle C_star
  hC_star_len : C_star.length = L_star.length
  hC_star_lab : ∀ (i : ℕ) (hi : i < L_star.length),
    Γ.map.lab (C_star[i]'(by omega)) = some (L_star[i]'hi)
  hC_star_on : ∀ x, Γ.OnCycleVert C_star x ↔ x ∈ L_star
  hL_star_v : ∀ x, x ∈ L_star ↔ x ∈ arc1.support ∨ x ∈ arc2.support
  hL_star_e : ∀ e, PlaneGraph.vCycleHasEdge L_star e ↔ e ∈ arc1.edges ∨ e ∈ arc2.edges
  harc1_supp : ∀ x, x ∈ arc1.support ↔ x = (if fromRight then v else u) ∨ x ∈ W_star.support ∨
    x ∈ (walkSlice P idx_a k_t (le_of_lt ha_lt_kt) hk_t).2.2.support
  harc1_edges : ∀ e, e ∈ arc1.edges ↔
    e = s(if fromRight then v else u,
          if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
          else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∨
    e ∈ W_star.edges ∨ e ∈ (walkSlice P idx_a k_t (le_of_lt ha_lt_kt) hk_t).2.2.edges
  harc2_sub_PT : ∀ x ∈ arc2.support, x ∈ Cy.P_T.support
  hC_star_sub_Cy : ∀ f, Γ.InsideFlag C_star f → Γ.InsideFlag Cy.C f
  hC_star_out : ∀ p : Fin (q + 4) × Fin (q + 4),
    (p.1.1 < r_A + 2 ∨ r_B + 2 < p.1.1 ∨ p.2.1 < c_L.1 + 2 ∨ c_R.1 + 2 < p.2.1) →
    ∀ x ∈ W.ambCellV rev p.1 p.2, ¬ Γ.InClosedInner C_star x

private theorem sidePath_build_Cstar {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA0 : 1 ≤ r_A) (hrA : r_A + 1 < r_lo) (hrloB : r_lo ≤ r_B) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P)
    (idx_a k_t : ℕ) (ha_le : idx_a ≤ P.length) (hk_t : k_t ≤ P.length) (ha_lt_kt : idx_a + 2 ≤ k_t)
    (ha_QA : P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ U.Q_A.support)
    (ha_cell : P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev ⟨r_A, by omega⟩ c)
    (hnot_after : ∀ k (hk : k ≤ P.length), idx_a < k →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support)
    (rt : Fin q) (hrt2 : rt.1 ≤ r_B)
    (hrt_c : P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev rt c)
    (hPseg_int_inC : ∀ k (hk : k ≤ P.length), idx_a < k → k < k_t →
      Γ.InStrictInner Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (fromRight : Bool)
    (W_star : Γ.adj.Walk
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hW_star_valid : SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t W_star) :
    ∃ (arc1 : Γ.adj.Walk (if fromRight then v else u) (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)))
      (arc2 : Γ.adj.Walk (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)) (if fromRight then v else u))
      (L_star : List ℕ) (C_star : List (Fin Γ.map.F)),
      SidePathCStarProps W rev r_A r_lo r_B c_L c_R U Q hQ_len Cy P idx_a k_t ha_le hk_t (by omega) fromRight W_star
        arc1 arc2 L_star C_star := by
  have hq : 0 < q := by omega
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨ru, hru1, hru2, hru_c⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, hrv1, hrv2, hrv_c⟩
  let u_int := if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
               else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let q_end := if fromRight then v else u
  let a_v := P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let t := P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let P_seg : Γ.adj.Walk a_v t := (walkSlice P idx_a k_t (by omega) hk_t).2.2.copy
    (walkSlice_fst P idx_a k_t (by omega) hk_t) (walkSlice_snd P idx_a k_t (by omega) hk_t)
  have hPseg_path : P_seg.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [P_seg, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath P idx_a k_t (by omega) hk_t hP.isPath).support_nodup)
  have hadj_end : Γ.adj.Adj q_end u_int := by
    cases fromRight
    · simp only [q_end, u_int, Bool.false_eq_true, ↓reduceIte]
      have h := walk_step_adj Q 0 (by omega); rwa [walk_support_zero Q] at h
    · simp only [q_end, u_int, ↓reduceIte]
      have h := walk_step_adj Q (Q.length - 1) (by omega)
      have hget : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v :=
        (by congr 1; omega : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last Q)
      exact (hget ▸ h).symm
  have hedge0_inQ : s(q_end, u_int) ∈ Q.edges := by
    cases fromRight
    · simp only [q_end, u_int, Bool.false_eq_true, ↓reduceIte]
      refine (walk_mem_edges_iff Q _).mpr ⟨0, by omega, ?_⟩
      simp only [walk_support_zero Q, Nat.zero_add]
    · simp only [q_end, u_int, ↓reduceIte]
      refine (walk_mem_edges_iff Q _).mpr ⟨Q.length - 1, by omega, ?_⟩
      have hget : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) = v :=
        (by congr 1; omega : Q.support[Q.length - 1 + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          Q.support[Q.length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last Q)
      rw [hget, Sym2.eq_swap]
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
    have hnd2 : pt2.support.Nodup := (walk_append_isPath_right pt1 pt2 (hPT_split ▸ hPTp_path)).support_nodup
    dsimp only [arc2]; split_ifs
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using hnd.1)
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
  have hqend_not_col : ∀ {r' c' : Fin q}, c_L.1 < c'.1 → c'.1 < c_R.1 → q_end ∈ W.cellV rev r' c' → False := by
    intro r' c' hc1' hc2' hrc'
    cases fromRight
    · exact cellV_col_ne_disj W rev (by omega) hrc' hru_c
    · exact cellV_col_ne_disj W rev (by omega) hrc' hrv_c
  have hstepW_path : (SimpleGraph.Walk.cons hadj_end W_star).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hW_star_valid.1.support_nodup⟩
    obtain ⟨r', c', _, _, hc1', hc2', hrc'⟩ := hW_star_valid.2.2.1 q_end hmem
    exact hqend_not_col hc1' hc2' hrc'
  let arc1 : Γ.adj.Walk q_end a_v := (SimpleGraph.Walk.cons hadj_end W_star).append P_seg.reverse
  have harc1_path : arc1.IsPath := isPath_append_of_inter_eq _ _ hstepW_path hPseg_path.reverse fun x hx1 hx2 => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hx2
    obtain ⟨k, hk, _, hkt', rfl⟩ := (mem_walkSlice_support_iff P idx_a k_t (by omega) hk_t x).mp hx2
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
    rcases hx1 with hqe | hxW
    · obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
      exact False.elim (hqend_not_col hc1 hc2 (hqe ▸ hrP))
    · have hge := hW_star_valid.2.2.2.2.2 k hk hxW
      have : k = k_t := by omega
      subst this; rfl
  have hne_qa : q_end ≠ a_v := fun h => hqend_not_col hc1 hc2 (by rw [h]; exact ha_cell)
  have hPT_sub := uArch_PT_sub_T W rev (by omega) U hv Cy
  have hdisj_arcs : ∀ x ∈ arc1.support.tail.dropLast, x ∉ arc2.support := by
    intro x hx hx2
    have hxT : x ∈ U.T.verts := hPT_sub x (harc2_sub_PT x hx2)
    have hx_sup := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    have hne_ends := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) arc1 harc1_path hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx_sup with h1 | h2
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
      obtain ⟨r', c', hr1', _, hc1', hc2', hrc'⟩ := hW_star_valid.2.2.1 x (h1.resolve_left hne_ends.1)
      exact not_mem_uArch_T_of_strict_box W rev U (by omega) hc1' hc2' hrc' hxT
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h2
      obtain ⟨k, hk, hka, _, rfl⟩ := (mem_walkSlice_support_iff P idx_a k_t (by omega) hk_t x).mp h2
      have hk_gt : idx_a < k := by
        by_contra hle; exact hne_ends.2 (by congr 1; omega)
      obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
      exact hnot_after k hk hk_gt (mem_QA_of_mem_uArch_T W rev U hc1 hc2 hrP hxT)
  have harc1_len : 2 ≤ arc1.length := by
    have hPseg_len : P_seg.length = k_t - idx_a := by
      simp only [P_seg, SimpleGraph.Walk.length_copy]; exact walkSlice_len P idx_a k_t (by omega) hk_t
    simp only [arc1, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
    omega
  have harc2_len : 1 ≤ arc2.length := by
    have hlen_ne : ∀ {x y : ℕ} (w : Γ.adj.Walk x y), x ≠ y → 1 ≤ w.length := fun w h => by
      cases w with | nil => exact absurd rfl h | cons _ _ => simp
    exact hlen_ne arc2 hne_qa.symm
  obtain ⟨hL_star_cyc, hL_star_v, hL_star_e⟩ :=
    PlaneGraph.isVertexCycle_of_two_paths arc1 arc2 harc1_path harc2_path hne_qa hdisj_arcs (by omega)
  let L_star := arc1.support.dropLast ++ arc2.support.dropLast
  obtain ⟨C_star, hC_star_real, hC_star_len, hC_star_lab, hC_star_on⟩ :=
    Γ.realCycle_of_cycleVerts L_star hL_star_cyc.1 hL_star_cyc.2.1 (fun i => hL_star_cyc.2.2 i.1 i.2)
  have hPseg_edges_inC : ∀ e ∈ P_seg.edges, ∀ z, Γ.flagOfEdge e z → Γ.InsideFlag Cy.C z := by
    intro e he z hfz
    rw [SimpleGraph.Walk.edges_copy] at he
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (walkSlice_edges_iff P idx_a k_t (by omega) hk_t e).mp he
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
        · cases fromRight
          · exact ⟨(⟨ru.1 + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
              le_rfl, by dsimp only; omega, by simp only [q_end, Bool.false_eq_true, ↓reduceIte]; rw [← cellV_eq_ambCellV]; exact hru_c⟩
          · exact ⟨(⟨rv.1 + 2, by omega⟩, ⟨c_R.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, le_rfl, by simp only [q_end, ↓reduceIte]; rw [← cellV_eq_ambCellV]; exact hrv_c⟩
        · obtain ⟨r', c', hr1', hr2', hc1', hc2', hrc'⟩ := hW_star_valid.2.2.1 x hxW
          exact ⟨(⟨r'.1 + 2, by omega⟩, ⟨c'.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at h1b
        obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff P idx_a k_t (by omega) hk_t x).mp h1b
        obtain ⟨rP, hrP⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
        have hlo := hP.row_mono W rev hq c hk1 hk ha_cell hrP
        have hhi := hP.row_mono W rev hq c hk2 hk_t hrP hrt_c
        exact ⟨(⟨rP.1 + 2, by omega⟩, ⟨c.1 + 2, by omega⟩), by dsimp only at hlo ⊢; omega,
          by dsimp only at hhi ⊢; omega, by dsimp only; omega, by dsimp only; omega, by rwa [← cellV_eq_ambCellV]⟩
    · exact (uArchCycle_box_out W rev r_A r_lo r_B hrA (by omega) c_L c_R hcLR U hu hv hQ_int Cy).1 x
        ((Cy.hC_on x).mpr ((Cy.hL_verts x).mpr (Or.inr (harc2_sub_PT x h2))))
  have hC_star_out := W.not_inClosedInner_outside_ambBoxV rev hC_star_real (by omega) (by omega) (by omega) (by omega) hC_star_box
  refine ⟨arc1, arc2, L_star, C_star, ⟨hC_star_real, hC_star_len, hC_star_lab, hC_star_on,
    hL_star_v, hL_star_e, ?_, ?_, harc2_sub_PT, hC_star_sub_Cy, hC_star_out⟩⟩
  · intro x
    simp only [arc1, P_seg, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons, SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy,
      or_assoc]
  · intro e
    simp only [arc1, P_seg, q_end, u_int, SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
      List.mem_cons, SimpleGraph.Walk.edges_reverse, List.mem_reverse, SimpleGraph.Walk.edges_copy,
      or_assoc]

private theorem sidePath_cross_edge {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA0 : 1 ≤ r_A) (hrA : r_A + 1 < r_lo) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
      ∃ r c : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) (hc1 : c_L.1 + 1 < c.1) (hc2 : c.1 + 1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P)
    (idx_0 idx_a k_t : ℕ) (h0a : idx_0 ≤ idx_a) (ha_le : idx_a ≤ P.length)
    (hk_t : k_t ≤ P.length) (ha_lt_kt : idx_a < k_t)
    (hnot_before : ∀ k (hk : k ≤ P.length), k < idx_0 →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support)
    (hkt_min : ∀ m (hm : m ≤ P.length), m < k_t →
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ Q.support)
    {uPm vPm : ℕ} (P_mod : Γ.adj.Walk uPm vPm)
    (hPmod_orient : W.IsOrientedColumnV rev (by omega) c P_mod)
    (hPmod_edges : ∀ e ∈ P_mod.edges,
      e ∈ (walkSlice P 0 idx_0 (Nat.zero_le _) (by omega)).2.2.edges ∨
      e ∈ U.Q_A.edges ∨
      e ∈ (walkSlice P idx_a P.length ha_le le_rfl).2.2.edges)
    (fromRight : Bool)
    (hu_int_col : ∃ r : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈
        W.cellV rev r (if fromRight then ⟨c_R.1 - 1, by omega⟩ else ⟨c_L.1 + 1, by omega⟩))
    (W_star : Γ.adj.Walk
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    {arc1 : Γ.adj.Walk (if fromRight then v else u) (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega))}
    {arc2 : Γ.adj.Walk (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)) (if fromRight then v else u)}
    {L_star : List ℕ} {C_star : List (Fin Γ.map.F)}
    (CS : SidePathCStarProps W rev r_A r_lo r_B c_L c_R U Q hQ_len Cy P idx_a k_t ha_le hk_t ha_lt_kt fromRight W_star arc1 arc2 L_star C_star)
    {v_bad : ℕ} (hvbad_W : v_bad ∈ W_star.support)
    {rb cb : Fin q} (hrb1 : r_lo ≤ rb.1) (hrb2 : rb.1 ≤ r_B)
    (hcb_bad : if fromRight then cb.1 < c.1 else c.1 < cb.1)
    (hvbad_c : v_bad ∈ W.cellV rev rb cb) :
    ∃ (m_e : ℕ) (hm_e : m_e < P.length) (e_cross : Sym2 ℕ),
      k_t ≤ m_e ∧
      e_cross = s(P.support[m_e]'(by rw [SimpleGraph.Walk.length_support]; omega),
                  P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      ¬ PlaneGraph.vCycleHasEdge L_star e_cross ∧
      (∀ z', Γ.flagOfEdge e_cross z' → Γ.InsideFlag C_star z') := by
  have hq : 0 < q := by omega
  let u_int := if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
               else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)
  obtain ⟨_, _, LeftC, RightC, _, _, hLC_real, hRC_real, _, _, _, _, hLeft_in, hRight_in, hLC_edge, hRC_edge⟩ :=
    W.exists_columnV_chord_split rev (by omega) c (by omega) (by omega) P_mod hPmod_orient
  let BadC := if fromRight then LeftC else RightC
  have hBad_real : Γ.IsRealCycle BadC := by cases fromRight <;> assumption
  have hu_not_Bad : ¬ Γ.InClosedInner BadC u_int := by
    obtain ⟨r1, hr1, hr2, hu_c⟩ := hu_int_col
    cases fromRight
    · exact (hLeft_in r1 ⟨c_L.1 + 1, by omega⟩ (by omega) (by omega) (by dsimp only; omega) u_int hu_c).2
    · exact (hRight_in r1 ⟨c_R.1 - 1, by omega⟩ (by omega) (by omega) (by dsimp only; omega) u_int hu_c).2
  have hv_in_Bad : Γ.InStrictInner BadC v_bad := by
    cases fromRight
    · exact (hRight_in rb cb (by omega) (by omega) hcb_bad v_bad hvbad_c).1
    · exact (hLeft_in rb cb (by omega) (by omega) hcb_bad v_bad hvbad_c).1
  have hu_on_C_star : Γ.OnCycleVert C_star u_int :=
    (CS.hC_star_on u_int).mpr ((CS.hL_star_v u_int).mpr (Or.inl ((CS.harc1_supp u_int).mpr (Or.inr (Or.inl W_star.start_mem_support)))))
  have hv_on_C_star : Γ.OnCycleVert C_star v_bad :=
    (CS.hC_star_on v_bad).mpr ((CS.hL_star_v v_bad).mpr (Or.inl ((CS.harc1_supp v_bad).mpr (Or.inr (Or.inl hvbad_W)))))
  obtain ⟨z_good, hzg_lab, hzg_in⟩ := Γ.exists_insideFlag_of_onCycleVert CS.hC_star_real hu_on_C_star
  obtain ⟨z_bad, hzb_lab, hzb_in⟩ := Γ.exists_insideFlag_of_onCycleVert CS.hC_star_real hv_on_C_star
  obtain ⟨f_cross, hf_in, hf_notC_star, hf_onBad⟩ :=
    exists_transition_flag_of_sameFaceSide C_star BadC
      (Γ.sameFaceSide_of_insideFlags CS.hC_star_real hzg_in hzb_in)
      hzg_in (Γ.not_insideFlag_of_not_inClosedInner hu_not_Bad hzg_lab)
      (Γ.inStrictInner_forall hBad_real.1 hv_in_Bad hzb_lab)
  have hf_on_Pmod : ∃ e ∈ P_mod.edges, Γ.flagOfEdge e f_cross := by
    have hcls := (by cases fromRight; exact hRC_edge f_cross hf_onBad; exact hLC_edge f_cross hf_onBad :
      (∃ e ∈ P_mod.edges, Γ.flagOfEdge e f_cross) ∨
      (∃ w, Γ.map.lab f_cross = some w ∧ ∃ p : Fin (q + 4) × Fin (q + 4),
        (p.1.1 ≤ 2 ∨ q + 1 ≤ p.1.1 ∨ p.2.1 ≤ 1 ∨ q + 2 ≤ p.2.1) ∧ w ∈ W.ambCellV rev p.1 p.2))
    rcases hcls with h | ⟨w, hlw, p, hp, hwp⟩
    · exact h
    · exact False.elim (Γ.not_insideFlag_of_not_inClosedInner (CS.hC_star_out p (by omega) w hwp) hlw hf_in)
  obtain ⟨e_cross, he_Pmod, hfe_cross⟩ := hf_on_Pmod
  have hnot_on_e := insideFlag_edge_of_not_onCycle CS.hC_star_real CS.hC_star_len CS.hC_star_lab hfe_cross hf_notC_star hf_in
  have hPT_sub := uArch_PT_sub_T W rev (by omega) U hv Cy
  rcases hPmod_edges e_cross he_Pmod with h1 | hQA | h2
  · exfalso
    obtain ⟨m, hm, _, hm_lt, heq⟩ := (walkSlice_edges_iff P 0 idx_0 (Nat.zero_le _) (by omega) e_cross).mp h1
    have hPm_out : ¬ Γ.InClosedInner Cy.C (P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      let sl0 := walkSlice P 0 m (Nat.zero_le _) (by omega)
      have hP0_out : ¬ Γ.InClosedInner Cy.C uP :=
        (uArchCycle_box_out W rev r_A r_lo r_B hrA (by omega) c_L c_R hcLR U hu hv hQ_int Cy).2
          (⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩) (by dsimp only; omega) uP
          (by rw [← W.cellV_eq_ambCellV rev ⟨0, hq⟩ c]; exact hP.start_mem)
      have hsl0_av : ∀ z ∈ sl0.2.2.support, ¬ Γ.OnCycleVert Cy.C z := by
        intro z hz hon
        obtain ⟨k, hk, _, hk_le, rfl⟩ := (mem_walkSlice_support_iff P 0 m (Nat.zero_le _) (by omega) z).mp hz
        rcases (Cy.hL_verts _).mp ((Cy.hC_on _).mp hon) with hQ | hPT
        · exact hkt_min k hk (by omega) hQ
        · obtain ⟨rk, hrk⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
          exact hnot_before k hk (by omega) (mem_QA_of_mem_uArch_T W rev U (by omega) (by omega) hrk (hPT_sub _ hPT))
      have hiff := Γ.not_inClosedInner_iff_of_walk_avoiding Cy.hC_real.1 sl0.2.2 hsl0_av
      rw [walkSlice_snd P 0 m (Nat.zero_le _) (by omega),
          (walkSlice_fst P 0 m (Nat.zero_le _) (by omega)).trans (walk_support_zero P)] at hiff
      exact hiff.mp hP0_out
    have hf_in_Cy : Γ.InsideFlag Cy.C f_cross := CS.hC_star_sub_Cy f_cross hf_in
    rcases hfe_cross with ⟨_, x, y, hlx, hly, hxy⟩
    rcases Sym2.eq_iff.mp (heq.symm.trans hxy) with ⟨h1', _⟩ | ⟨h1', _⟩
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
    have ht2_in_Cy : Γ.InsideFlag Cy.C (Γ.map.t2 f_cross) := CS.hC_star_sub_Cy (Γ.map.t2 f_cross) fun hout =>
      hf_in (Relation.EqvGen.trans _ _ _ hout
        (Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C_star)) _ _ (Or.inr ⟨rfl, hf_notC_star⟩)).symm)
    exact not_both_sides_insideFlag_of_onCycle Cy.hC_real honCy (CS.hC_star_sub_Cy f_cross hf_in) ht2_in_Cy
  · obtain ⟨m, hm, hm1, _, heq⟩ := (walkSlice_edges_iff P idx_a P.length ha_le le_rfl e_cross).mp h2
    by_cases hlt : m < k_t
    · exfalso
      have he_Pseg := (walkSlice_edges_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t e_cross).mpr ⟨m, hm, hm1, hlt, heq⟩
      exact hnot_on_e.1 ((CS.hL_star_e e_cross).mpr (Or.inl ((CS.harc1_edges e_cross).mpr (Or.inr (Or.inr he_Pseg)))))
    · exact ⟨m, hm, e_cross, by omega, heq, hnot_on_e.1, hnot_on_e.2⟩

private theorem sidePath_find_chord_ends {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (hrA : r_A + 1 < r_lo) (hrB : r_B + 1 < q)
    (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (hu : u ∈ colSegVertsV W rev r_lo r_B c_L) (hv : v ∈ colSegVertsV W rev r_lo r_B c_R)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev (by omega) c P)
    (idx_a k_t : ℕ) (ha_le : idx_a ≤ P.length) (hk_t : k_t ≤ P.length) (ha_lt_kt : idx_a < k_t)
    (hnot_after : ∀ k (hk : k ≤ P.length), idx_a < k →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ U.Q_A.support)
    (fromRight : Bool)
    (W_star : Γ.adj.Walk
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    {arc1 : Γ.adj.Walk (if fromRight then v else u) (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega))}
    {arc2 : Γ.adj.Walk (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)) (if fromRight then v else u)}
    {L_star : List ℕ} {C_star : List (Fin Γ.map.F)}
    (CS : SidePathCStarProps W rev r_A r_lo r_B c_L c_R U Q hQ_len Cy P idx_a k_t ha_le hk_t ha_lt_kt fromRight W_star arc1 arc2 L_star C_star)
    (m_e : ℕ) (hm_e : m_e < P.length) (hme_ge : k_t ≤ m_e) (e_cross : Sym2 ℕ)
    (he_eq : e_cross = s(P.support[m_e]'(by rw [SimpleGraph.Walk.length_support]; omega),
                         P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hfe_in : ∀ z', Γ.flagOfEdge e_cross z' → Γ.InsideFlag C_star z') :
    ∃ (p_1 p_2 : ℕ) (hp1_le : p_1 ≤ P.length) (hp2_le : p_2 ≤ P.length),
      k_t ≤ p_1 ∧ p_1 ≤ m_e ∧ m_e + 1 ≤ p_2 ∧
      P.support[p_1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support ∧
      P.support[p_2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support ∧
      (∀ k (hk : k ≤ P.length), p_1 < k → k < p_2 →
        ¬ Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
        Γ.InStrictInner C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) := by
  classical
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L u).mp hu with ⟨ru, _, _, hru_c⟩
  rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R v).mp hv with ⟨rv, _, _, hrv_c⟩
  have hm_in_cl : Γ.InClosedInner C_star (P.support[m_e]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      Γ.InClosedInner C_star (P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    rcases walk_step_adj P m_e hm_e with ⟨z, hreal_z, hl1, hl2⟩
    have hz_in : Γ.InsideFlag C_star z := hfe_in z ⟨hreal_z, _, _, hl1, hl2, he_eq⟩
    have ht0_in : Γ.InsideFlag C_star (Γ.map.t0 z) := fun h =>
      hz_in (Relation.EqvGen.trans _ _ _ h
        (Relation.EqvGen.rel (r := Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C_star)) _ _ (Or.inl (Or.inl rfl))).symm)
    exact ⟨by by_contra h; exact Γ.not_insideFlag_of_not_inClosedInner h hl1 hz_in,
           by by_contra h; exact Γ.not_insideFlag_of_not_inClosedInner h hl2 ht0_in⟩
  have hvP_out : ¬ Γ.InClosedInner C_star vP :=
    CS.hC_star_out (⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩) (by dsimp only; omega) vP
      (by have h := hP.end_mem; rw [cellV_eq_ambCellV] at h; dsimp only [ambCellV] at h ⊢
          convert h using 2; congr 1; exact Fin.ext (by dsimp only; omega))
  have ht_on : Γ.OnCycleVert C_star (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
    (CS.hC_star_on _).mpr ((CS.hL_star_v _).mpr (Or.inl ((CS.harc1_supp _).mpr (Or.inr (Or.inl W_star.end_mem_support)))))
  let S_p1 := (Finset.Icc k_t m_e).filter fun k =>
    ∃ hk : k ≤ P.length, Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
  have hSp1_ne : S_p1.Nonempty := ⟨k_t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hme_ge⟩, hk_t, ht_on⟩⟩
  let p_1 := S_p1.max' hSp1_ne
  have hp1_mem := Finset.mem_filter.mp (Finset.max'_mem S_p1 hSp1_ne)
  have hp1_icc := Finset.mem_Icc.mp hp1_mem.1
  obtain ⟨hp1_le, hp1_on⟩ := hp1_mem.2
  let S_p2 := (Finset.Icc (m_e + 1) P.length).filter fun k =>
    ∃ hk : k ≤ P.length, Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
  have hSp2_ne : S_p2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let slR := walkSlice P (m_e + 1) P.length (by omega) le_rfl
    have hiff := Γ.not_inClosedInner_iff_of_walk_avoiding CS.hC_star_real.1 slR.2.2 fun z hz hon => by
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := (mem_walkSlice_support_iff P (m_e + 1) P.length (by omega) le_rfl z).mp hz
      have hmem : k ∈ S_p2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hk, hon⟩
      rw [hemp] at hmem; exact Finset.notMem_empty k hmem
    rw [(walkSlice_snd P (m_e + 1) P.length (by omega) le_rfl).trans (walk_support_last P),
        walkSlice_fst P (m_e + 1) P.length (by omega) le_rfl] at hiff
    exact hiff.mpr hvP_out hm_in_cl.2
  let p_2 := S_p2.min' hSp2_ne
  have hp2_mem := Finset.mem_filter.mp (Finset.min'_mem S_p2 hSp2_ne)
  have hp2_icc := Finset.mem_Icc.mp hp2_mem.1
  obtain ⟨hp2_le, hp2_on⟩ := hp2_mem.2
  have hPstar_av : ∀ k (hk : k ≤ P.length), p_1 < k → k < p_2 →
      ¬ Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro k hk hk1 hk2 hon
    by_cases hkm : k ≤ m_e
    · have := Finset.le_max' S_p1 k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkm⟩, hk, hon⟩); omega
    · have := Finset.min'_le S_p2 k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk⟩, hk, hon⟩); omega
  have hPT_sub := uArch_PT_sub_T W rev (by omega) U hv Cy
  have hon_to_W_star : ∀ k (hk : k ≤ P.length), k_t ≤ k →
      Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support := by
    intro k hk hge hon
    obtain ⟨rk, hrk⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
    rcases (CS.hL_star_v _).mp ((CS.hC_star_on _).mp hon) with h1 | h2
    · rcases (CS.harc1_supp _).mp h1 with hqe | hxW | hPseg
      · exfalso
        cases fromRight
        · exact cellV_col_ne_disj W rev (by omega) (hqe ▸ hrk) hru_c
        · exact cellV_col_ne_disj W rev (by omega) (hqe ▸ hrk) hrv_c
      · exact hxW
      · obtain ⟨k', hk', _, hk't, heq⟩ := (mem_walkSlice_support_iff P idx_a k_t (le_of_lt ha_lt_kt) hk_t _).mp hPseg
        have hinj := List.nodup_iff_injective_getElem.mp hP.isPath.support_nodup
        have hkk' : k' = k := Fin.mk.inj (hinj (a₁ := ⟨k', by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq)
        have : k = k_t := by omega
        subst this; exact W_star.end_mem_support
    · exact False.elim (hnot_after k hk (by omega) (mem_QA_of_mem_uArch_T W rev U hc1 hc2 hrk (hPT_sub _ (CS.harc2_sub_PT _ h2))))
  refine ⟨p_1, p_2, hp1_le, hp2_le, hp1_icc.1, hp1_icc.2, hp2_icc.1,
    hon_to_W_star p_1 hp1_le hp1_icc.1 hp1_on, hon_to_W_star p_2 hp2_le (by omega) hp2_on,
    fun k hk hk1 hk2 => ⟨hPstar_av k hk hk1 hk2, ?_⟩⟩
  by_cases hkm : k ≤ m_e
  · let sl := walkSlice P k m_e hkm (by omega)
    have hiff := Γ.inStrictInner_iff_of_walk_avoiding CS.hC_star_real.1 sl.2.2 fun z hz => by
      obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P k m_e hkm (by omega) z).mp hz
      exact hPstar_av j hj (by omega) (by omega)
    rw [walkSlice_snd P k m_e hkm (by omega), walkSlice_fst P k m_e hkm (by omega)] at hiff
    exact hiff.mpr (hm_in_cl.1.resolve_left (hPstar_av m_e (by omega) (by omega) (by omega)))
  · let sl := walkSlice P (m_e + 1) k (by omega) hk
    have hiff := Γ.inStrictInner_iff_of_walk_avoiding CS.hC_star_real.1 sl.2.2 fun z hz => by
      obtain ⟨j, hj, hj1, hj2, rfl⟩ := (mem_walkSlice_support_iff P (m_e + 1) k (by omega) hk z).mp hz
      exact hPstar_av j hj (by omega) (by omega)
    rw [walkSlice_snd P (m_e + 1) k (by omega) hk, walkSlice_fst P (m_e + 1) k (by omega) hk] at hiff
    exact hiff.mp (hm_in_cl.2.resolve_left (hPstar_av (m_e + 1) (by omega) (by omega) (by omega)))

private theorem sidePath_splice_contradiction {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin q) (U : UArchData W rev r_A r_B c_L c_R)
    {u v : ℕ} (Q : Γ.adj.Walk u v) (hQ_len : 2 ≤ Q.length)
    (Cy : UArchCycle W rev r_A r_lo r_B c_L c_R U Q)
    (c : Fin q) (hc1 : c_L.1 < c.1) (hc2 : c.1 < c_R.1)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hq : 0 < q) (hP : W.IsOrientedColumnV rev hq c P)
    (idx_a k_t : ℕ) (ha_le : idx_a ≤ P.length) (hk_t : k_t ≤ P.length) (ha_lt_kt : idx_a < k_t)
    (fromRight : Bool)
    (W_star : Γ.adj.Walk
      (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hW_star_valid : SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t W_star)
    (hW_star_min : ∀ Wc : Γ.adj.Walk
        (if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
         else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)),
      SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t Wc →
      ¬ sidePathCost P Wc < sidePathCost P W_star)
    {arc1 : Γ.adj.Walk (if fromRight then v else u) (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega))}
    {arc2 : Γ.adj.Walk (P.support[idx_a]'(by rw [SimpleGraph.Walk.length_support]; omega)) (if fromRight then v else u)}
    {L_star : List ℕ} {C_star : List (Fin Γ.map.F)}
    (CS : SidePathCStarProps W rev r_A r_lo r_B c_L c_R U Q hQ_len Cy P idx_a k_t ha_le hk_t ha_lt_kt fromRight W_star arc1 arc2 L_star C_star)
    (m_e : ℕ) (hm_e : m_e < P.length) (e_cross : Sym2 ℕ)
    (he_eq : e_cross = s(P.support[m_e]'(by rw [SimpleGraph.Walk.length_support]; omega),
                         P.support[m_e + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hnot_on_e : ¬ PlaneGraph.vCycleHasEdge L_star e_cross)
    (hfe_in : ∀ z', Γ.flagOfEdge e_cross z' → Γ.InsideFlag C_star z')
    (p_1 p_2 : ℕ) (hp1_le : p_1 ≤ P.length) (hp2_le : p_2 ≤ P.length)
    (hp1_kt : k_t ≤ p_1) (hp1_me : p_1 ≤ m_e) (hp2_me : m_e + 1 ≤ p_2)
    (hp1_W_star : P.support[p_1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support)
    (hp2_W_star : P.support[p_2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W_star.support)
    (hPstar_int : ∀ k (hk : k ≤ P.length), p_1 < k → k < p_2 →
      ¬ Γ.OnCycleVert C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      Γ.InStrictInner C_star (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))) :
    False := by
  have he_not_W_star : e_cross ∉ W_star.edges := fun h =>
    hnot_on_e ((CS.hL_star_e e_cross).mpr (Or.inl ((CS.harc1_edges e_cross).mpr (Or.inr (Or.inl h)))))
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
  let P_ch_raw := (walkSlice P p_1 p_2 (by omega) hp2_le).2.2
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
    intro x; by_cases hlt : ia < ib <;> simp only [P_ch, P_ch_raw, hlt, ↓reduceDIte]
    · rw [SimpleGraph.Walk.support_copy, mem_walkSlice_support_iff]
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse, mem_walkSlice_support_iff]
  have hPch_edges : ∀ e, e ∈ P_ch.edges → e ∈ P.edges ∧ ∀ z, Γ.flagOfEdge e z → Γ.InsideFlag Cy.C z := by
    intro e he
    have he_raw : e ∈ P_ch_raw.edges := by
      by_cases hlt : ia < ib <;> simp only [P_ch, hlt, ↓reduceDIte] at he
      · rwa [SimpleGraph.Walk.edges_copy] at he
      · rwa [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    refine ⟨walkSlice_edges_subset P p_1 p_2 (by omega) hp2_le e he_raw, fun z hfz => CS.hC_star_sub_Cy z ?_⟩
    obtain ⟨k, hk, hk1, hk2, he_k⟩ := (walkSlice_edges_iff P p_1 p_2 (by omega) hp2_le e).mp he_raw
    by_cases hkp1 : k = p_1
    · by_cases hkp2 : k + 1 = p_2
      · have hkm : k = m_e := by omega
        exact hfe_in z ((he_k.trans (by subst hkm; exact he_eq.symm)) ▸ hfz)
      · have hstr := (hPstar_int (k + 1) (by omega) (by omega) (by omega)).2
        rcases hfz with ⟨hreal_z, x, y, hlx, hly, hxy⟩
        rcases Sym2.eq_iff.mp (he_k.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Γ.insideFlag_of_endpoint_inStrictInner CS.hC_star_real.1 hstr hreal_z (Or.inr ⟨hlx, hly⟩)).2
        · exact (Γ.insideFlag_of_endpoint_inStrictInner CS.hC_star_real.1 hstr hreal_z (Or.inl ⟨hlx, hly⟩)).2
    · have hstr := (hPstar_int k (by omega) (by omega) (by omega)).2
      rcases hfz with ⟨hreal_z, x, y, hlx, hly, hxy⟩
      rcases Sym2.eq_iff.mp (he_k.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Γ.insideFlag_of_endpoint_inStrictInner CS.hC_star_real.1 hstr hreal_z (Or.inl ⟨hlx, hly⟩)).2
      · exact (Γ.insideFlag_of_endpoint_inStrictInner CS.hC_star_real.1 hstr hreal_z (Or.inr ⟨hlx, hly⟩)).2
  let W_pre : Γ.adj.Walk _ (W_star.support[a_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)) :=
    (walkSlice W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega)).2.2.copy
      ((walkSlice_fst W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega)).trans (walk_support_zero W_star))
      (walkSlice_snd W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega))
  let W_suf : Γ.adj.Walk (W_star.support[b_idx]'(by rw [SimpleGraph.Walk.length_support]; omega)) _ :=
    (walkSlice W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl).2.2.copy
      (walkSlice_fst W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl)
      ((walkSlice_snd W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl).trans (walk_support_last W_star))
  let W_new := (W_pre.append P_ch).append W_suf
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
        exact (hPstar_int k hk (by omega) (by omega)).1
          ((CS.hC_star_on _).mpr ((CS.hL_star_v _).mpr (Or.inl ((CS.harc1_supp _).mpr (Or.inr (Or.inl hxW))))))
  have hWpre_path : W_pre.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [W_pre, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) hW_star_valid.1).support_nodup)
  have hWsuf_path : W_suf.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [W_suf, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl hW_star_valid.1).support_nodup)
  have hPch_isPath : P_ch.IsPath := by
    by_cases hlt : ia < ib <;> simp only [P_ch, hlt, ↓reduceDIte]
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
  have hWnew_mem : ∀ x ∈ W_new.support, x ∈ W_star.support ∨ x ∈ P_ch.support := by
    intro x hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h12 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with h1 | hPch
      · rw [SimpleGraph.Walk.support_copy] at h1
        obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) x).mp h1
        exact Or.inl (List.getElem_mem _)
      · exact Or.inr hPch
    · rw [SimpleGraph.Walk.support_copy] at h2
      obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl x).mp h2
      exact Or.inl (List.getElem_mem _)
  have hWnew_valid : SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t W_new := by
    refine ⟨hWnew_path, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases hWnew_mem x hx with hW | hPch
      · exact hW_star_valid.2.1 x hW
      · obtain ⟨k, _, _, _, rfl⟩ := (hPch_supp x).mp hPch; exact Or.inr (List.getElem_mem _)
    · intro x hx
      rcases hWnew_mem x hx with hW | hPch
      · exact hW_star_valid.2.2.1 x hW
      · obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hPch_supp x).mp hPch
        obtain ⟨r1, c1, hr11, _, _, _, h1c⟩ := hW_star_valid.2.2.1 _ hp1_W_star
        obtain ⟨r2, c2, _, hr22, _, _, h2c⟩ := hW_star_valid.2.2.1 _ hp2_W_star
        obtain ⟨rp1, hrp1⟩ := hP.in_col (List.getElem_mem (n := p_1) (by rw [SimpleGraph.Walk.length_support]; omega))
        obtain ⟨rp2, hrp2⟩ := hP.in_col (List.getElem_mem (n := p_2) (by rw [SimpleGraph.Walk.length_support]; omega))
        obtain ⟨rk, hrk⟩ := hP.in_col (List.getElem_mem (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
        have hr1_eq : r1 = rp1 := (cellV_eq_of_mem W rev h1c hrp1).1
        have hr2_eq : r2 = rp2 := (cellV_eq_of_mem W rev h2c hrp2).1
        have hlo := hP.row_mono W rev hq c hk1 hk hrp1 hrk
        have hhi := hP.row_mono W rev hq c hk2 hp2_le hrk hrp2
        exact ⟨rk, c, by omega, by omega, hc1, hc2, hrk⟩
    · intro x hx
      rcases hWnew_mem x hx with hW | hPch
      · exact hW_star_valid.2.2.2.1 x hW
      · obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hPch_supp x).mp hPch
        by_cases h1 : k = p_1
        · subst h1; exact hW_star_valid.2.2.2.1 _ hp1_W_star
        · by_cases h2 : k = p_2
          · subst h2; exact hW_star_valid.2.2.2.1 _ hp2_W_star
          · rcases (hPstar_int k hk (by omega) (by omega)).2 with ⟨hxv, _, f0, hlf0, hf0_in⟩
            by_cases hon : Γ.OnCycleVert Cy.C (P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
            · exact Or.inl hon
            · exact Or.inr ⟨hxv, hon, f0, hlf0, CS.hC_star_sub_Cy f0 hf0_in⟩
    · intro e he z hfz
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with (h1 | hPch) | h2
      · exact hW_star_valid.2.2.2.2.1 e (walkSlice_edges_subset W_star 0 a_idx (Nat.zero_le _) (by dsimp only [a_idx]; omega) e
          (by simpa [W_pre, SimpleGraph.Walk.edges_copy] using h1)) z hfz
      · exact Or.inr ((hPch_edges e hPch).2 z hfz)
      · exact hW_star_valid.2.2.2.2.1 e (walkSlice_edges_subset W_star b_idx W_star.length (by dsimp only [b_idx]; omega) le_rfl e
          (by simpa [W_suf, SimpleGraph.Walk.edges_copy] using h2)) z hfz
    · intro k hk hmem
      rcases hWnew_mem _ hmem with hW | hPch
      · exact hW_star_valid.2.2.2.2.2 k hk hW
      · obtain ⟨k', hk', hk1', _, heq⟩ := (hPch_supp _).mp hPch
        have hinjP := List.nodup_iff_injective_getElem.mp hP.isPath.support_nodup
        have hkk' : k' = k := Fin.mk.inj (hinjP (a₁ := ⟨k', by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨k, by rw [SimpleGraph.Walk.length_support]; omega⟩) heq)
        omega
  let W_mid := (walkSlice W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)).2.2
  have hWmid_has_nonP : ∃ e ∈ W_mid.edges, e ∉ P.edges := by
    by_contra hall
    push Not at hall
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
      m_e hm_e hp1_me (by omega)
    exact he_not_W_star (walkSlice_edges_subset W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega) _
      (he_eq ▸ hq_mid _ he_in_q))
  have hcost_lt : sidePathCost P W_new < sidePathCost P W_star := by
    dsimp only [sidePathCost, W_new]
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have hPch_zero : (P_ch.edges.filter fun e => decide (e ∉ P.edges)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; simp [(hPch_edges e he).1]
    rw [hPch_zero, Nat.add_zero]
    have hdecomp : W_star.edges = W_pre.edges ++ W_mid.edges ++ W_suf.edges := by
      have h := walk_edges_split3 W_star a_idx b_idx (le_of_lt hab_lt) (by dsimp only [b_idx]; omega)
      simpa [W_pre, W_mid, W_suf, SimpleGraph.Walk.edges_copy] using h
    rw [hdecomp, List.filter_append, List.filter_append, List.length_append, List.length_append]
    obtain ⟨e0, he0_mid, he0_notP⟩ := hWmid_has_nonP
    have hpos : 0 < (W_mid.edges.filter fun e => decide (e ∉ P.edges)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he0_mid, decide_eq_true he0_notP⟩)
    omega
  exact hW_star_min W_new hWnew_valid hcost_lt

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
  obtain ⟨k_t, hk_t, m_t, hmt_le, rt, hkt_min, hkt_Q, hmt0, hmtL, hmt_eq, hrt1, hrt2, hrt_c⟩ :=
    sidePath_find_kt W rev r_lo r_B (by omega) hrB c_L c_R Q hu hv hQ_int c (by omega) (by omega) P hP
  have hu_int_col := sidePath_u_int_col W rev r_lo r_B c_L c_R hcLR Q hQ_len hu hv hQ_int fromRight
  have hex_W0 := sidePath_init_valid W rev r_A r_lo r_B c_L c_R U Q hQ_path hQ_len hQ_int Cy P
    k_t hk_t m_t hmt_le hmt0 hmtL hmt_eq hkt_min fromRight
  let u_int := if fromRight then Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)
               else Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let t := P.support[k_t]'(by rw [SimpleGraph.Walk.length_support]; omega)
  have hex_min : ∃ n : ℕ, ∃ Wc : Γ.adj.Walk u_int t,
      SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t Wc ∧ sidePathCost P Wc = n :=
    let ⟨W0, hW0⟩ := hex_W0; ⟨sidePathCost P W0, W0, hW0, rfl⟩
  obtain ⟨W_star, hW_star_valid, hW_star_cost⟩ := Nat.find_spec hex_min
  have hW_star_min : ∀ Wc : Γ.adj.Walk u_int t,
      SidePathValidW W rev r_A r_lo r_B c_L c_R U Q Cy P k_t Wc →
      ¬ sidePathCost P Wc < sidePathCost P W_star := by
    intro Wc hWc hlt; rw [hW_star_cost] at hlt; exact Nat.find_min hex_min hlt ⟨Wc, hWc, rfl⟩
  refine ⟨⟨k_t, hk_t, W_star, hkt_min, hkt_Q, hW_star_valid.1, hW_star_valid.2.1, hW_star_valid.2.2.2.1,
    hW_star_valid.2.2.2.2.1, hW_star_valid.2.2.2.2.2, ?_⟩⟩
  intro v_bad hvbad_W
  obtain ⟨rb, cb, hrb1, hrb2, hcb1, hcb2, hvbad_c⟩ := hW_star_valid.2.2.1 v_bad hvbad_W
  refine ⟨rb, cb, hrb1, hrb2, ?_, hvbad_c⟩
  by_contra hwrong
  have hcb_bad : if fromRight then cb.1 < c.1 else c.1 < cb.1 := by
    cases fromRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwrong ⊢ <;> omega
  obtain ⟨idx_0, idx_a, h0a, ha_le, P_mod, hPmod_orient, _, ha_QA, _, ha_cell,
      hnot_before, hnot_after, hPmod_edges⟩ :=
    modify_col_on_QA W rev r_A r_B hrA0 (by omega) (by omega) c_L c_R hcLR U c (by omega) (by omega) P hP
  obtain ⟨ha_lt_kt, hPseg_int_inC⟩ :=
    sidePath_Pseg_inC W rev r_A r_lo r_B hrA (by omega) hrB c_L c_R hcLR U Q hQ_path hu hv hQ_int Cy c
      (by omega) (by omega) P hP idx_a k_t ha_le hk_t ha_cell hnot_after rt hrt1 hrt_c hkt_min
  obtain ⟨arc1, arc2, L_star, C_star, CS⟩ :=
    sidePath_build_Cstar W rev r_A r_lo r_B hrA0 hrA (by omega) hrB c_L c_R hcLR U Q hQ_len hu hv hQ_int Cy c
      (by omega) (by omega) P hP idx_a k_t ha_le hk_t ha_lt_kt ha_QA ha_cell hnot_after rt hrt2 hrt_c
      hPseg_int_inC fromRight W_star hW_star_valid
  obtain ⟨m_e, hm_e, e_cross, hme_ge, he_eq, hnot_on_e, hfe_in⟩ :=
    sidePath_cross_edge W rev r_A r_lo r_B hrA0 hrA hrB c_L c_R hcLR U Q hQ_len hu hv hQ_int Cy c
      hc1 hc2 P hP idx_0 idx_a k_t h0a ha_le hk_t (by omega) hnot_before hkt_min P_mod hPmod_orient
      hPmod_edges fromRight hu_int_col W_star CS hvbad_W hrb1 hrb2 hcb_bad hvbad_c
  obtain ⟨p_1, p_2, hp1_le, hp2_le, hp1_kt, hp1_me, hp2_me, hp1_W, hp2_W, hPstar_int⟩ :=
    sidePath_find_chord_ends W rev r_A r_lo r_B hrA hrB c_L c_R U Q hQ_len hu hv Cy c
      (by omega) (by omega) P hP idx_a k_t ha_le hk_t (by omega) hnot_after fromRight W_star CS
      m_e hm_e hme_ge e_cross he_eq hfe_in
  exact sidePath_splice_contradiction W rev r_A r_lo r_B c_L c_R U Q hQ_len Cy c
    (by omega) (by omega) P (by omega) hP idx_a k_t ha_le hk_t (by omega) fromRight W_star
    hW_star_valid hW_star_min CS m_e hm_e e_cross he_eq hnot_on_e hfe_in p_1 p_2 hp1_le hp2_le
    hp1_kt hp1_me hp2_me hp1_W hp2_W hPstar_int

/-! ## Part 4: Nested Arches and Quadrant Crossing Rerouting -/

@[expose] public def quadrantRev (y : Quadrant) : Bool :=
  match y with
  | .upLeft | .upRight => false
  | .downLeft | .downRight => true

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
  have haux : ∀ (r' : Fin (2 * q)) (tr tc : ℕ),
      ℓ - d₁ < tc → tc < ℓ + d₁ → tr < ℓ →
      ((tc ≤ tr → inFrame q tr r' c) ∧ (tr ≤ tc → inFrame q tc r' c)) →
      ∃ t, ℓ - d₁ < t ∧ t < ℓ + d₁ ∧ inFrame q t r' c := by
    intro r' tr tc htc1 htc2 htr ⟨h1, h2⟩
    by_cases hle : tr ≤ tc
    · exact ⟨tc, htc1, htc2, h2 hle⟩
    · exact ⟨tr, by omega, by omega, h1 (by omega)⟩
  cases y
  · simp only [quadrantRev, flipRow, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
    refine haux r (q - 1 - r.1) (q - 1 - c.1) (by omega) (by omega) (by omega) ⟨?_, ?_⟩
    · intro hle; exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · intro hle; exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
  · simp only [quadrantRev, flipRow, quadrantFrameCol, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
    refine haux r (q - 1 - r.1) (c.1 - q) (by omega) (by omega) (by omega) ⟨?_, ?_⟩
    · intro hle; exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · intro hle; exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
  · simp only [quadrantRev, flipRow, quadrantFrameCol, ↓reduceIte] at hc1 hc2 ⊢
    refine haux ⟨2 * q - 1 - r.1, by omega⟩ (q - 1 - r.1) (q - 1 - c.1) (by omega) (by omega) (by omega) ⟨?_, ?_⟩
    · intro hle; dsimp only [inFrame]; exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · intro hle; dsimp only [inFrame]; exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
  · simp only [quadrantRev, flipRow, quadrantFrameCol, ↓reduceIte] at hc1 hc2 ⊢
    refine haux ⟨2 * q - 1 - r.1, by omega⟩ (q - 1 - r.1) (c.1 - q) (by omega) (by omega) (by omega) ⟨?_, ?_⟩
    · intro hle; dsimp only [inFrame]; exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · intro hle; dsimp only [inFrame]; exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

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

private theorem col_last_hit_row {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (archR : Fin q) (harch0 : 0 < archR.1)
    {uJ vJ : ℕ} (Jr : Γ.adj.Walk uJ vJ) (hJr : W.IsOrientedRowV rev hq archR Jr)
    (col : Fin q) (hcol0 : 0 < col.1) (hcol1 : col.1 + 1 < q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev hq col P)
    (kt : ℕ) (hkt : kt ≤ P.length)
    (rt : Fin q) (hrt : archR.1 < rt.1)
    (hrt_c : P.support[kt]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev rt col) :
    ∃ (m_hit : ℕ) (hm_le : m_hit ≤ kt) (j_hit : ℕ) (hj_le : j_hit ≤ Jr.length),
      Jr.support[j_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        P.support[m_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
      P.support[m_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev archR col ∧
      (∀ m (hm : m ≤ kt),
        P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Jr.support → m ≤ m_hit) := by
  classical
  have hhit : ∃ (m : ℕ) (hm : m ≤ kt),
      P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Jr.support := by
    let sl := walkSlice P 0 kt (Nat.zero_le _) hkt
    obtain ⟨x, hxJ, hxP⟩ := W.rowV_separates rev hq archR Jr hJr sl.2.2
      (by rw [walkSlice_fst, walk_support_zero]; exact hP.start_mem)
      (by rw [walkSlice_snd]; exact hrt_c)
      harch0 hrt
      (fun z hz => by
        obtain ⟨m, _, _, _, rfl⟩ := (mem_walkSlice_support_iff P 0 kt (Nat.zero_le _) hkt z).mp hz
        obtain ⟨r, hr⟩ := hP.in_col (List.getElem_mem _)
        exact ⟨r, col, hcol0, hcol1, hr⟩)
    obtain ⟨m, _, _, hmk, rfl⟩ := (mem_walkSlice_support_iff P 0 kt (Nat.zero_le _) hkt x).mp hxP
    exact ⟨m, hmk, hxJ⟩
  let S := (Finset.range (kt + 1)).filter fun m =>
    ∃ hm : m ≤ kt, P.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Jr.support
  have hS_ne : S.Nonempty := let ⟨m, hm, h⟩ := hhit; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, h⟩⟩
  let m_hit := S.max' hS_ne
  obtain ⟨hm_le, hm_J⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  obtain ⟨r, hr⟩ := hP.in_col (List.getElem_mem (n := m_hit) (by rw [SimpleGraph.Walk.length_support]; omega))
  obtain ⟨c', hc'⟩ := hJr.1.2.1 _ hm_J
  have hr_eq : r = archR := (cellV_eq_of_mem W rev hr hc').1
  obtain ⟨j_hit, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm_J
  have hj_le : j_hit ≤ Jr.length := by rw [SimpleGraph.Walk.length_support] at hj; omega
  refine ⟨m_hit, hm_le, j_hit, hj_le, hj_eq, hr_eq ▸ hr, fun m hm hmJ =>
    Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hmJ⟩)⟩

private theorem colSeg_cells_bounds {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (rev : Bool)
    (hq : 0 < q) (archR col : Fin q) (r_B : ℕ)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP) (hP : W.IsOrientedColumnV rev hq col P)
    (m_hit kt : ℕ) (hm_le : m_hit ≤ kt) (hkt : kt ≤ P.length)
    (hm_cell : P.support[m_hit]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev archR col)
    (rt : Fin q) (hrt2 : rt.1 ≤ r_B)
    (hrt_c : P.support[kt]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev rt col) :
    ∀ x ∈ (walkSlice P m_hit kt hm_le hkt).2.2.support,
      ∃ r : Fin q, archR.1 ≤ r.1 ∧ r.1 ≤ r_B ∧ x ∈ W.cellV rev r col := by
  intro x hx
  obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff P m_hit kt hm_le hkt x).mp hx
  obtain ⟨r, hr⟩ := hP.in_col (List.getElem_mem _)
  have h1 := hP.row_mono W rev hq col hm1 hm hm_cell hr
  have h2 := hP.row_mono W rev hq col hm2 hkt hr hrt_c
  exact ⟨r, h1, by omega, hr⟩

private def RankArchVert {Γ : PlaneGraph} {q β' : ℕ} (W : Workspace Γ (2 * q)) (rev : Bool)
    (r_A r_lo r_B : ℕ) (c_L c_R : Fin (2 * q)) (U : UArchData W rev r_A r_B c_L c_R)
    {uV vV : Fin β' → ℕ} (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i)) (hQ_len : ∀ i, 2 ≤ (Q i).length)
    (Cy : ∀ i : Fin β', UArchCycle W rev r_A r_lo r_B c_L c_R U (Q i))
    (σ : Equiv.Perm (Fin β'))
    (wCol eCol archRow : Fin β' → Fin (2 * q))
    {uPw vPw uPe vPe : Fin β' → ℕ}
    (Pw : ∀ k : Fin β', Γ.adj.Walk (uPw k) (vPw k))
    (Pe : ∀ k : Fin β', Γ.adj.Walk (uPe k) (vPe k))
    (Wd : ∀ k : Fin β', SidePathData W rev r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (wCol k) (Pw k) false)
    (Zd : ∀ k : Fin β', SidePathData W rev r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (eCol k) (Pe k) true)
    (k : Fin β') (x : ℕ) : Prop :=
  (x ∈ (Wd k).W_side.support) ∨
  (x ∈ (Zd k).W_side.support) ∨
  (∃ r : Fin (2 * q), (archRow k).1 ≤ r.1 ∧ r.1 ≤ r_B ∧
    (x ∈ W.cellV rev r (wCol k) ∨ x ∈ W.cellV rev r (eCol k)) ∧
    (∀ k' : Fin β', k' < k → x ∉ (Wd k').W_side.support ∧ x ∉ (Zd k').W_side.support) ∧
    (x ∈ (Pw k).support ∧ (∃ (m : ℕ) (hm : m ≤ (Pw k).length), m ≤ (Wd k).k_t ∧
      (Pw k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
     x ∈ (Pe k).support ∧ (∃ (m : ℕ) (hm : m ≤ (Pe k).length), m ≤ (Zd k).k_t ∧
      (Pe k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x))) ∨
  (∃ c' : Fin (2 * q), (wCol k).1 ≤ c'.1 ∧ c'.1 ≤ (eCol k).1 ∧ x ∈ W.cellV rev (archRow k) c')

private structure RankArchProps {Γ : PlaneGraph} {q β' : ℕ} (ℓ d₁ d₃ α : ℕ)
    (W : Workspace Γ (2 * q)) (y : Quadrant) (r_A r_lo r_B : ℕ)
    (c_ℓ c_L c_R : Fin (2 * q)) (U : UArchData W (quadrantRev y) r_A r_B c_L c_R)
    {uV vV : Fin β' → ℕ} (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i)) (hQ_len : ∀ i, 2 ≤ (Q i).length)
    (Cy : ∀ i : Fin β', UArchCycle W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q i))
    (σ : Equiv.Perm (Fin β')) (wCol eCol archRow : Fin β' → Fin (2 * q))
    {uPw vPw uPe vPe : Fin β' → ℕ}
    (Pw : ∀ k : Fin β', Γ.adj.Walk (uPw k) (vPw k))
    (Pe : ∀ k : Fin β', Γ.adj.Walk (uPe k) (vPe k))
    (Wd : ∀ k : Fin β', SidePathData W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (wCol k) (Pw k) false)
    (Zd : ∀ k : Fin β', SidePathData W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (eCol k) (Pe k) true)
    (k : Fin β')
    (Y_k : Γ.adj.Walk
      ((Q (σ k)).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))
      ((Q (σ k)).support[(Q (σ k)).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))) : Prop where
  hY_path : Y_k.IsPath
  hY_vert : ∀ x ∈ Y_k.support, RankArchVert W (quadrantRev y) r_A r_lo r_B c_L c_R U Q hQ_len Cy σ wCol eCol archRow Pw Pe Wd Zd k x
  hY_band : ∀ x ∈ Y_k.support, x ∈ W.strictBandVerts ℓ d₁ ∧
    ∃ r c : Fin (2 * q), inQuadrant q y r c ∧ x ∈ W.cell r c
  hY_frame : ∃ (a b : ℕ) (_ : a ≤ b) (_ : b ≤ Y_k.length),
    (∀ m (hm : m ≤ Y_k.length),
      Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ a ≤ m ∧ m ≤ b) ∧
    (∀ m (hm : m ≤ Y_k.length), a ≤ m → m ≤ b →
      Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV (quadrantRev y) (archRow k) c_ℓ)
  hY_allow : ∀ x ∈ Y_k.support,
    (∃ (m : ℕ) (hm : m ≤ (Q (σ k)).length), 0 < m ∧ m < (Q (σ k)).length ∧
      (Q (σ k)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
    x ∈ W.frameBandVerts ℓ d₃ ∨
    ∃ r c : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r ∧ x ∈ W.cell r c

private theorem build_rank_arch_frame {Γ : PlaneGraph} {q ℓ : ℕ}
    (W : Workspace Γ (2 * q)) (rev : Bool) (hq : 0 < 2 * q)
    (r_A r_lo r_B : ℕ) (c_ℓ c_L c_R wC eC archR : Fin (2 * q))
    (hrA_arch : r_A < archR.1) (harch_q : archR.1 < q) (hrA_lo : r_A < r_lo) (hrB_q : r_B < q)
    (hwC1 : c_L.1 < wC.1) (hwC2 : wC.1 < c_ℓ.1) (heC1 : c_ℓ.1 < eC.1) (heC2 : eC.1 < c_R.1)
    (hV_frame_eq : ∀ (r c : Fin (2 * q)), r_A < r.1 → r.1 < q → c_L.1 < c.1 → c.1 < c_R.1 →
      ∀ x ∈ W.cellV rev r c, (x ∈ W.frameVerts ℓ ↔ c = c_ℓ))
    {uJ vJ : ℕ} (Jr : Γ.adj.Walk uJ vJ) (hJr : W.IsOrientedRowV rev hq archR Jr)
    (j_L j_R : ℕ) (hj_lt : j_L < j_R) (hjR_le : j_R ≤ Jr.length)
    {s1 t1 xL xR t2 s2 : ℕ}
    (Wk : Γ.adj.Walk s1 t1) (upL : Γ.adj.Walk t1 xL) (midJ : Γ.adj.Walk xL xR)
    (dnR : Γ.adj.Walk xR t2) (Zk_rev : Γ.adj.Walk t2 s2)
    (hjL_eq : Jr.support[j_L]'(by rw [SimpleGraph.Walk.length_support]; omega) = xL)
    (hjR_eq : Jr.support[j_R]'(by rw [SimpleGraph.Walk.length_support]; omega) = xR)
    (hxL_cell : xL ∈ W.cellV rev archR wC) (hxR_cell : xR ∈ W.cellV rev archR eC)
    (hmidJ_eq : midJ = (walkSlice Jr j_L j_R (le_of_lt hj_lt) hjR_le).2.2.copy
      ((walkSlice_fst Jr j_L j_R (le_of_lt hj_lt) hjR_le).trans hjL_eq)
      ((walkSlice_snd Jr j_L j_R (le_of_lt hj_lt) hjR_le).trans hjR_eq))
    (hWk_box : ∀ x ∈ Wk.support, ∃ r c : Fin (2 * q), r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 ≤ wC.1 ∧ x ∈ W.cellV rev r c)
    (hupL_cells : ∀ x ∈ upL.support, ∃ r : Fin (2 * q), archR.1 ≤ r.1 ∧ r.1 ≤ r_B ∧ x ∈ W.cellV rev r wC)
    (hmidJ_cells : ∀ x ∈ midJ.support, ∃ c' : Fin (2 * q), wC.1 ≤ c'.1 ∧ c'.1 ≤ eC.1 ∧ x ∈ W.cellV rev archR c')
    (hdnR_cells : ∀ x ∈ dnR.support, ∃ r : Fin (2 * q), archR.1 ≤ r.1 ∧ r.1 ≤ r_B ∧ x ∈ W.cellV rev r eC)
    (hZk_box : ∀ x ∈ Zk_rev.support, ∃ r c : Fin (2 * q), r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ eC.1 ≤ c.1 ∧ c.1 < c_R.1 ∧ x ∈ W.cellV rev r c) :
    let Y_k := (((Wk.append upL).append midJ).append dnR).append Zk_rev
    ∃ (a b : ℕ) (_ : a ≤ b) (_ : b ≤ Y_k.length),
      (∀ m (hm : m ≤ Y_k.length),
        Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ a ≤ m ∧ m ≤ b) ∧
      (∀ m (hm : m ≤ Y_k.length), a ≤ m → m ≤ b →
        Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev archR c_ℓ) := by
  classical
  intro Y_k
  have hlen_pre : (Wk.append upL).length = Wk.length + upL.length := SimpleGraph.Walk.length_append _ _
  have hlen_mid : ((Wk.append upL).append midJ).length = Wk.length + upL.length + midJ.length := by
    rw [SimpleGraph.Walk.length_append, hlen_pre]
  have hmidJ_len : midJ.length = j_R - j_L := by
    rw [hmidJ_eq, SimpleGraph.Walk.length_copy]; exact walkSlice_len _ _ _ _ _
  have hmidJ_get : ∀ m (hm : m ≤ Y_k.length) (h1 : Wk.length + upL.length ≤ m) (h2 : m ≤ Wk.length + upL.length + midJ.length),
      Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support Y_k]; omega) =
        Jr.support[j_L + (m - (Wk.length + upL.length))]'(by rw [SimpleGraph.Walk.length_support Jr]; omega) := by
    intro m hm h1 h2
    have hA := (walk_append_getElem (((Wk.append upL).append midJ).append dnR) Zk_rev m hm).1
      (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)
    have hB := (walk_append_getElem ((Wk.append upL).append midJ) dnR m (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)).1
      (by rw [hlen_mid]; exact h2)
    have hC := (walk_append_getElem (Wk.append upL) midJ m (by rw [hlen_mid]; exact h2)).2 (by rw [hlen_pre]; exact h1)
    rw [hA, hB, hC]
    have hcopy : midJ.support[m - (Wk.append upL).length]'(by rw [SimpleGraph.Walk.length_support midJ]; omega) =
        (walkSlice Jr j_L j_R (le_of_lt hj_lt) hjR_le).2.2.support[m - (Wk.length + upL.length)]'(by
          rw [SimpleGraph.Walk.length_support (walkSlice Jr j_L j_R (le_of_lt hj_lt) hjR_le).2.2, walkSlice_len]; omega) := by
      simp only [hmidJ_eq, hlen_pre, SimpleGraph.Walk.support_copy]
    rw [hcopy, walkSlice_getElem Jr j_L j_R (le_of_lt hj_lt) hjR_le (m - (Wk.length + upL.length)) (by omega)]
  have honly_midJ : ∀ m (hm : m ≤ Y_k.length),
      Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔
      (Wk.length + upL.length ≤ m ∧ m ≤ Wk.length + upL.length + midJ.length ∧
        Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev archR c_ℓ) := by
    intro m hm
    constructor
    · intro hfr
      by_cases h1 : m ≤ Wk.length + upL.length
      · exfalso
        have hlen1 : ((Wk.append upL).append midJ).length ≤ (((Wk.append upL).append midJ).append dnR).length := by
          rw [SimpleGraph.Walk.length_append ((Wk.append upL).append midJ) dnR]; omega
        have hm_in : Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Wk.append upL).support := by
          rw [(walk_append_getElem (((Wk.append upL).append midJ).append dnR) Zk_rev m hm).1 (by omega),
              (walk_append_getElem ((Wk.append upL).append midJ) dnR m (by omega)).1 (by omega),
              (walk_append_getElem (Wk.append upL) midJ m (by omega)).1 (by omega)]
          exact List.getElem_mem _
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hm_in with hW | hU
        · obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hWk_box _ hW
          have := congrArg Fin.val ((hV_frame_eq r c (by omega) (by omega) hc1 (by omega) _ hrc).mp hfr); omega
        · obtain ⟨r, hr1, hr2, hrc⟩ := hupL_cells _ hU
          have := congrArg Fin.val ((hV_frame_eq r wC (by omega) (by omega) hwC1 (by omega) _ hrc).mp hfr); omega
      · by_cases h2 : m ≤ Wk.length + upL.length + midJ.length
        · refine ⟨by omega, h2, ?_⟩
          have hm_in : Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ midJ.support := by
            rw [(walk_append_getElem (((Wk.append upL).append midJ).append dnR) Zk_rev m hm).1 (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega),
                (walk_append_getElem ((Wk.append upL).append midJ) dnR m (by rw [SimpleGraph.Walk.length_append, hlen_mid]; omega)).1 (by rw [hlen_mid]; exact h2),
                (walk_append_getElem (Wk.append upL) midJ m (by rw [hlen_mid]; exact h2)).2 (by rw [hlen_pre]; omega)]
            exact List.getElem_mem _
          obtain ⟨c', hc1', hc2', hrc⟩ := hmidJ_cells _ hm_in
          exact ((hV_frame_eq archR c' hrA_arch harch_q (by omega) (by omega) _ hrc).mp hfr) ▸ hrc
        · exfalso
          have hm_in : Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ dnR.support ∨
              Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ Zk_rev.support := by
            by_cases h3 : m ≤ (((Wk.append upL).append midJ).append dnR).length
            · left
              rw [(walk_append_getElem (((Wk.append upL).append midJ).append dnR) Zk_rev m hm).1 h3,
                  (walk_append_getElem ((Wk.append upL).append midJ) dnR m h3).2 (by rw [hlen_mid]; omega)]
              exact List.getElem_mem _
            · right
              rw [(walk_append_getElem (((Wk.append upL).append midJ).append dnR) Zk_rev m hm).2 (by omega)]
              exact List.getElem_mem _
          rcases hm_in with hD | hZ
          · obtain ⟨r, hr1, hr2, hrc⟩ := hdnR_cells _ hD
            have := congrArg Fin.val ((hV_frame_eq r eC (by omega) (by omega) (by omega) heC2 _ hrc).mp hfr); omega
          · obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hZk_box _ hZ
            have := congrArg Fin.val ((hV_frame_eq r c (by omega) (by omega) (by omega) hc2 _ hrc).mp hfr); omega
    · rintro ⟨_, _, hcell⟩
      exact (hV_frame_eq archR c_ℓ hrA_arch harch_q (by omega) (by omega) _ hcell).mpr rfl
  let Sfr := (Finset.range (Y_k.length + 1)).filter fun m =>
    ∃ hm : m ≤ Y_k.length, Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ
  have hSfr_ne : Sfr.Nonempty := by
    obtain ⟨x_c, hxc_J, hxc_cell⟩ := hJr.hits_col W rev hq archR c_ℓ
    obtain ⟨jc, hjc, hjc_eq⟩ := List.mem_iff_getElem.mp hxc_J
    have hjc_le : jc ≤ Jr.length := by rw [SimpleGraph.Walk.length_support] at hjc; omega
    have hj1 : j_L ≤ jc := by
      by_contra hlt; have := hJr.col_mono W rev hq archR (by omega) (by omega) (hjc_eq.symm ▸ hxc_cell) (hjL_eq.symm ▸ hxL_cell); omega
    have hj2 : jc ≤ j_R := by
      by_contra hlt; have := hJr.col_mono W rev hq archR (by omega) hjc_le (hjR_eq.symm ▸ hxR_cell) (hjc_eq.symm ▸ hxc_cell); omega
    let m0 := Wk.length + upL.length + (jc - j_L)
    have hm0_le : m0 ≤ Y_k.length := by dsimp only [Y_k, m0]; simp only [SimpleGraph.Walk.length_append]; omega
    refine ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0_le, (honly_midJ m0 hm0_le).mpr ⟨by omega, by omega, ?_⟩⟩⟩
    rw [hmidJ_get m0 hm0_le (by omega) (by omega)]
    have heq : j_L + (m0 - (Wk.length + upL.length)) = jc := by omega
    simpa only [heq, hjc_eq] using hxc_cell
  let a_fr := Sfr.min' hSfr_ne
  let b_fr := Sfr.max' hSfr_ne
  obtain ⟨ha_le, ha_fr⟩ := (Finset.mem_filter.mp (Finset.min'_mem Sfr hSfr_ne)).2
  obtain ⟨hb_le, hb_fr⟩ := (Finset.mem_filter.mp (Finset.max'_mem Sfr hSfr_ne)).2
  have hab_fr : a_fr ≤ b_fr := Finset.min'_le Sfr b_fr (Finset.max'_mem Sfr hSfr_ne)
  have ha_mid := (honly_midJ a_fr ha_le).mp ha_fr
  have hb_mid := (honly_midJ b_fr hb_le).mp hb_fr
  have hbetween : ∀ m (hm : m ≤ Y_k.length), a_fr ≤ m → m ≤ b_fr →
      Y_k.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev archR c_ℓ := by
    intro m hm h1 h2
    have h1a := ha_mid.1; have h2a := ha_mid.2.1; have h1b := hb_mid.1; have h2b := hb_mid.2.1
    rw [hmidJ_get m hm (by omega) (by omega)]
    obtain ⟨cm, hcm⟩ := hJr.1.2.1 _ (List.getElem_mem _)
    have hca := ha_mid.2.2; rw [hmidJ_get a_fr ha_le h1a h2a] at hca
    have hcb := hb_mid.2.2; rw [hmidJ_get b_fr hb_le h1b h2b] at hcb
    have hlo : c_ℓ.1 ≤ cm.1 := hJr.col_mono W rev hq archR
      (a := j_L + (a_fr - (Wk.length + upL.length))) (b := j_L + (m - (Wk.length + upL.length)))
      (by omega) (by omega) hca hcm
    have hhi : cm.1 ≤ c_ℓ.1 := hJr.col_mono W rev hq archR
      (a := j_L + (m - (Wk.length + upL.length))) (b := j_L + (b_fr - (Wk.length + upL.length)))
      (by omega) (by omega) hcm hcb
    exact (Fin.ext (by omega) : cm = c_ℓ) ▸ hcm
  refine ⟨a_fr, b_fr, hab_fr, hb_le, fun m hm => ⟨fun hfr => ?_, fun ⟨h1, h2⟩ => ?_⟩, hbetween⟩
  · exact ⟨Finset.min'_le Sfr m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hfr⟩),
           Finset.le_max' Sfr m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hfr⟩)⟩
  · exact (honly_midJ m hm).mpr ⟨by have := ha_mid.1; omega, by have := hb_mid.2.1; omega, hbetween m hm h1 h2⟩

private theorem build_rank_arch {Γ : PlaneGraph} {q ℓ d₁ d₃ α β' : ℕ}
    (W : Workspace Γ (2 * q)) (hℓd₁ : ℓ + d₁ < q) (hd₃d₁ : d₃ < d₁) (hd₁α : d₁ + α < ℓ) (hβ' : β' < d₃)
    (y : Quadrant)
    (r_A r_lo r_B : ℕ) (hrA_eq : r_A = q - 1 - ℓ) (hrlo_eq : r_lo = q - ℓ + d₁) (hrB_eq : r_B = q - 1)
    (c_ℓ c_L c_R : Fin (2 * q))
    (hcℓ_eq : c_ℓ.1 = quadrantFrameCol q ℓ y) (hcL_eq : c_L.1 = c_ℓ.1 - d₁) (hcR_eq : c_R.1 = c_ℓ.1 + d₁)
    (hcℓ_lo : d₁ ≤ c_ℓ.1)
    (U : UArchData W (quadrantRev y) r_A r_B c_L c_R)
    {uV vV : Fin β' → ℕ} (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i))
    (hQ_path : ∀ i, (Q i).IsPath) (hQ_len : ∀ i, 2 ≤ (Q i).length)
    (Cy : ∀ i : Fin β', UArchCycle W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q i))
    (σ : Equiv.Perm (Fin β'))
    (wCol eCol archRow : Fin β' → Fin (2 * q))
    (hwCol_eq : ∀ k : Fin β', (wCol k).1 = c_ℓ.1 - d₃ + (k.1 + 1))
    (heCol_eq : ∀ k : Fin β', (eCol k).1 = c_ℓ.1 + d₃ - (k.1 + 1))
    (harch_eq : ∀ k : Fin β', (archRow k).1 = q - ℓ + (k.1 + 1))
    {uPw vPw uPe vPe uJr vJr : Fin β' → ℕ}
    (Pw : ∀ k : Fin β', Γ.adj.Walk (uPw k) (vPw k))
    (hPw : ∀ k : Fin β', W.IsOrientedColumnV (quadrantRev y) (by omega) (wCol k) (Pw k))
    (Pe : ∀ k : Fin β', Γ.adj.Walk (uPe k) (vPe k))
    (hPe : ∀ k : Fin β', W.IsOrientedColumnV (quadrantRev y) (by omega) (eCol k) (Pe k))
    (Jr : ∀ k : Fin β', Γ.adj.Walk (uJr k) (vJr k))
    (hJr : ∀ k : Fin β', W.IsOrientedRowV (quadrantRev y) (by omega) (archRow k) (Jr k))
    (Wd : ∀ k : Fin β', SidePathData W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (wCol k) (Pw k) false)
    (Zd : ∀ k : Fin β', SidePathData W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (eCol k) (Pe k) true)
    (k : Fin β') :
    ∃ Y_k : Γ.adj.Walk
      ((Q (σ k)).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))
      ((Q (σ k)).support[(Q (σ k)).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega)),
      RankArchProps ℓ d₁ d₃ α W y r_A r_lo r_B c_ℓ c_L c_R U Q hQ_len Cy σ wCol eCol archRow Pw Pe Wd Zd k Y_k := by
  let rev := quadrantRev y
  have hq2 : 0 < 2 * q := by omega
  have hwk_v := hwCol_eq k; have hek_v := heCol_eq k; have hak_v := harch_eq k
  have hk_lt : k.1 < β' := k.2
  let kt := (Wd k).k_t; have hkt : kt ≤ (Pw k).length := (Wd k).hk_t
  let Wk := (Wd k).W_side
  let kt' := (Zd k).k_t; have hkt' : kt' ≤ (Pe k).length := (Zd k).hk_t
  let Zk := (Zd k).W_side
  obtain ⟨rtW, cw, hrtW1, hrtW2, _, hrtW_c⟩ := (Wd k).hW_box _ Wk.end_mem_support
  obtain ⟨rtW', hrtW'_c⟩ := (hPw k).in_col (List.getElem_mem (n := kt) (by rw [SimpleGraph.Walk.length_support]; omega))
  have hrtW_eq : rtW = rtW' := (cellV_eq_of_mem W rev hrtW_c hrtW'_c).1
  obtain ⟨rtE, ce, hrtE1, hrtE2, _, hrtE_c⟩ := (Zd k).hW_box _ Zk.end_mem_support
  obtain ⟨rtE', hrtE'_c⟩ := (hPe k).in_col (List.getElem_mem (n := kt') (by rw [SimpleGraph.Walk.length_support]; omega))
  have hrtE_eq : rtE = rtE' := (cellV_eq_of_mem W rev hrtE_c hrtE'_c).1
  obtain ⟨m_L, hmL_le, j_L, hjL_le, hjL_eq, hxL_cell, hmL_max⟩ :=
    col_last_hit_row W rev hq2 (archRow k) (by omega) (Jr k) (hJr k) (wCol k) (by omega) (by omega)
      (Pw k) (hPw k) kt hkt rtW' (by omega) hrtW'_c
  obtain ⟨m_R, hmR_le, j_R, hjR_le, hjR_eq, hxR_cell, hmR_max⟩ :=
    col_last_hit_row W rev hq2 (archRow k) (by omega) (Jr k) (hJr k) (eCol k) (by omega) (by omega)
      (Pe k) (hPe k) kt' hkt' rtE' (by omega) hrtE'_c
  have hj_lt : j_L < j_R := by
    by_contra hge
    have := (hJr k).col_mono W rev hq2 (archRow k) (by omega) hjL_le (hjR_eq.symm ▸ hxR_cell) (hjL_eq.symm ▸ hxL_cell); omega
  let x_L := (Pw k).support[m_L]'(by rw [SimpleGraph.Walk.length_support]; omega)
  let x_R := (Pe k).support[m_R]'(by rw [SimpleGraph.Walk.length_support]; omega)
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
  have hupL_p : upL.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [upL, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using
      (walkSlice_isPath (Pw k) m_L kt hmL_le hkt (hPw k).isPath).support_nodup)
  have hmidJ_p : midJ.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [midJ, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le (hJr k).1.1).support_nodup)
  have hdnR_p : dnR.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [dnR, SimpleGraph.Walk.support_copy] using
      (walkSlice_isPath (Pe k) m_R kt' hmR_le hkt' (hPe k).isPath).support_nodup)
  have hupL_cells : ∀ x ∈ upL.support, ∃ r : Fin (2 * q), (archRow k).1 ≤ r.1 ∧ r.1 ≤ r_B ∧ x ∈ W.cellV rev r (wCol k) := by
    intro x hx; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact colSeg_cells_bounds W rev hq2 (archRow k) (wCol k) r_B (Pw k) (hPw k) m_L kt hmL_le hkt hxL_cell rtW' (by omega) hrtW'_c x hx
  have hdnR_cells : ∀ x ∈ dnR.support, ∃ r : Fin (2 * q), (archRow k).1 ≤ r.1 ∧ r.1 ≤ r_B ∧ x ∈ W.cellV rev r (eCol k) := by
    intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
    exact colSeg_cells_bounds W rev hq2 (archRow k) (eCol k) r_B (Pe k) (hPe k) m_R kt' hmR_le hkt' hxR_cell rtE' (by omega) hrtE'_c x hx
  have hmidJ_cells : ∀ x ∈ midJ.support, ∃ c' : Fin (2 * q), (wCol k).1 ≤ c'.1 ∧ c'.1 ≤ (eCol k).1 ∧ x ∈ W.cellV rev (archRow k) c' := by
    intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le x).mp hx
    obtain ⟨c', hc'⟩ := (hJr k).1.2.1 _ (List.getElem_mem _)
    exact ⟨c', (hJr k).col_mono W rev hq2 (archRow k) hm1 hm (hjL_eq.symm ▸ hxL_cell) hc',
      (hJr k).col_mono W rev hq2 (archRow k) hm2 hjR_le hc' (hjR_eq.symm ▸ hxR_cell), hc'⟩
  have h1_p : (Wk.append upL).IsPath := isPath_append_of_inter_eq Wk upL (Wd k).hW_path hupL_p fun x hx1 hx2 => by
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
    obtain ⟨m, hm, _, hmt, rfl⟩ := (mem_walkSlice_support_iff (Pw k) m_L kt hmL_le hkt x).mp hx2
    have hge := (Wd k).hW_ge m hm hx1; congr 1; omega
  have h2_p : ((Wk.append upL).append midJ).IsPath := isPath_append_of_inter_eq _ midJ h1_p hmidJ_p fun x hx1 hx2 => by
    obtain ⟨c', _, _, hxc'⟩ := hmidJ_cells x hx2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with hW | hU
    · obtain ⟨r', _, hr1', _, _, hr'⟩ := (Wd k).hW_box x hW
      exact False.elim (cellV_row_ne_disj W rev (by omega) hr' hxc')
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hU
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Pw k) m_L kt hmL_le hkt x).mp hU
      rw [SimpleGraph.Walk.support_copy] at hx2
      obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le _).mp hx2
      have hle := hmL_max m hm2 (heq ▸ List.getElem_mem _)
      show (Pw k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x_L
      congr 1; omega
  have h3_p : (((Wk.append upL).append midJ).append dnR).IsPath := isPath_append_of_inter_eq _ dnR h2_p hdnR_p fun x hx1 hx2 => by
    obtain ⟨rD, _, _, hxD⟩ := hdnR_cells x hx2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with h12 | hJ
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
      · obtain ⟨_, cW, _, _, hcW, hW_c⟩ := (Wd k).hW_box x hW
        simp only [Bool.false_eq_true, ↓reduceIte] at hcW
        exact False.elim (cellV_col_ne_disj W rev (by omega) hW_c hxD)
      · obtain ⟨rU, _, _, hxU⟩ := hupL_cells x hU
        exact False.elim (cellV_col_ne_disj W rev (by omega) hxU hxD)
    · rw [SimpleGraph.Walk.support_copy] at hx2
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hx2
      rw [SimpleGraph.Walk.support_copy] at hJ
      obtain ⟨j, _, _, _, heq⟩ := (mem_walkSlice_support_iff (Jr k) j_L j_R (le_of_lt hj_lt) hjR_le _).mp hJ
      have hle := hmR_max m hm2 (heq ▸ List.getElem_mem _)
      show (Pe k).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x_R
      congr 1; omega
  have hY_p : Y_k.IsPath := isPath_append_of_inter_eq _ Zk.reverse h3_p (Zd k).hW_path.reverse fun x hx1 hx2 => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
    obtain ⟨rZ, cZ, hrZ1, _, hcZ, hxZ⟩ := (Zd k).hW_box x hx2
    simp only [↓reduceIte] at hcZ
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1 with h123 | hD
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
        · obtain ⟨_, cW, _, _, hcW, hxW⟩ := (Wd k).hW_box x hW
          simp only [Bool.false_eq_true, ↓reduceIte] at hcW
          exact False.elim (cellV_col_ne_disj W rev (by omega) hxW hxZ)
        · obtain ⟨rU, _, _, hxU⟩ := hupL_cells x hU
          exact False.elim (cellV_col_ne_disj W rev (by omega) hxU hxZ)
      · obtain ⟨c', _, _, hxJ⟩ := hmidJ_cells x hJ
        exact False.elim (cellV_row_ne_disj W rev (by omega) hxJ hxZ)
    · rw [SimpleGraph.Walk.support_copy] at hD
      obtain ⟨m, hm, _, hmt', rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hD
      have hge := (Zd k).hW_ge m hm hx2; congr 1; omega
  have hV_frame_eq : ∀ (r c : Fin (2 * q)), r_A < r.1 → r.1 < q → c_L.1 < c.1 → c.1 < c_R.1 →
      ∀ x ∈ W.cellV rev r c, (x ∈ W.frameVerts ℓ ↔ c = c_ℓ) := by
    intro r c hr1 hr2 hc1 hc2 x hx
    have hiff := quadrant_V_inFrame_iff hℓd₁ (by omega) y r c (by omega) hr2 (by omega) (by omega)
    constructor
    · intro hfr
      rcases (W.mem_frameVerts_iff ℓ x).mp hfr with ⟨r', c', hfr', hxc'⟩
      have heq : (r', c') = (flipRow (2 * q) rev r, c) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxc' hx
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact Fin.ext (by have := hiff.mp hfr'; omega)
    · intro hce; rw [hce] at hiff hx
      exact (W.mem_frameVerts_iff ℓ x).mpr ⟨flipRow (2 * q) rev r, c_ℓ, hiff.mpr hcℓ_eq, hx⟩
  refine ⟨Y_k, ⟨hY_p, ?_, ?_, ?_, ?_⟩⟩
  · -- Part A: vertex classification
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
            · intro hxW'; obtain ⟨_, c', _, _, hc', h'⟩ := (Wd k').hW_box _ hxW'
              simp only [Bool.false_eq_true, ↓reduceIte] at hc'
              have := hwCol_eq k'; exact cellV_col_ne_disj W rev (by omega) hrc h'
            · intro hxZ'; obtain ⟨_, c', _, _, hc', h'⟩ := (Zd k').hW_box _ hxZ'
              simp only [↓reduceIte] at hc'
              have := heCol_eq k'; exact cellV_col_ne_disj W rev (by omega) hrc h'
        · exact Or.inr (Or.inr (Or.inr (hmidJ_cells x hJ)))
      · right; right; left
        obtain ⟨r, hr1, hr2, hrc⟩ := hdnR_cells x hD
        rw [SimpleGraph.Walk.support_copy] at hD
        obtain ⟨m, hm, _, hmt', rfl⟩ := (mem_walkSlice_support_iff (Pe k) m_R kt' hmR_le hkt' x).mp hD
        refine ⟨r, hr1, hr2, Or.inr hrc, fun k' hk' => ⟨?_, ?_⟩, Or.inr ⟨List.getElem_mem _, m, hm, hmt', rfl⟩⟩
        · intro hxW'; obtain ⟨_, c', _, _, hc', h'⟩ := (Wd k').hW_box _ hxW'
          simp only [Bool.false_eq_true, ↓reduceIte] at hc'
          have := hwCol_eq k'; exact cellV_col_ne_disj W rev (by omega) hrc h'
        · intro hxZ'; obtain ⟨_, c', _, _, hc', h'⟩ := (Zd k').hW_box _ hxZ'
          simp only [↓reduceIte] at hc'
          have := heCol_eq k'; exact cellV_col_ne_disj W rev (by omega) hrc h'
    · exact Or.inr (Or.inl (by simpa [SimpleGraph.Walk.support_reverse] using hZ))
  · -- Part B: strict band & quadrant
    intro x hx
    have hcell_in : ∃ r c : Fin (2 * q), r_A < r.1 ∧ r.1 < q ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧ x ∈ W.cellV rev r c := by
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1234 | hZ
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1234 with h123 | hD
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
          · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
            · obtain ⟨r, c, hr1, hr2, hc, hrc⟩ := (Wd k).hW_box x hW
              simp only [Bool.false_eq_true, ↓reduceIte] at hc
              exact ⟨r, c, by omega, by omega, hc.1, by omega, hrc⟩
            · obtain ⟨r, hr1, hr2, hrc⟩ := hupL_cells x hU
              exact ⟨r, wCol k, by omega, by omega, by omega, by omega, hrc⟩
          · obtain ⟨c', hc1', hc2', hrc⟩ := hmidJ_cells x hJ
            exact ⟨archRow k, c', by omega, by omega, by omega, by omega, hrc⟩
        · obtain ⟨r, hr1, hr2, hrc⟩ := hdnR_cells x hD
          exact ⟨r, eCol k, by omega, by omega, by omega, by omega, hrc⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hZ
        obtain ⟨r, c, hr1, hr2, hc, hrc⟩ := (Zd k).hW_box x hZ
        simp only [↓reduceIte] at hc
        exact ⟨r, c, by omega, by omega, by omega, hc.2, hrc⟩
    obtain ⟨r, c, hr1, hr2, hc1, hc2, hrc⟩ := hcell_in
    obtain ⟨t, ht1, ht2, hfr⟩ := quadrant_V_to_strictBand_aux hℓd₁ (by omega) y r c (by omega) hr2 (by omega) (by omega)
    exact ⟨(W.mem_strictBandVerts_iff ℓ d₁ x).mpr ⟨t, ht1, ht2, (W.mem_frameVerts_iff t x).mpr ⟨flipRow (2 * q) rev r, c, hfr, hrc⟩⟩,
      flipRow (2 * q) rev r, c, quadrant_V_to_quad hℓd₁ (by omega) y r c hr2 (by omega) (by omega), hrc⟩
  · -- Part C: frame interval
    exact build_rank_arch_frame W rev hq2 r_A r_lo r_B c_ℓ c_L c_R (wCol k) (eCol k) (archRow k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hV_frame_eq (Jr k) (hJr k) j_L j_R hj_lt hjR_le Wk upL midJ dnR Zk.reverse
      hjL_eq hjR_eq hxL_cell hxR_cell rfl
      (fun x hx => by obtain ⟨r, c, h1, h2, hc, hrc⟩ := (Wd k).hW_box x hx; simp only [Bool.false_eq_true, ↓reduceIte] at hc; exact ⟨r, c, h1, h2, hc.1, hc.2, hrc⟩)
      hupL_cells hmidJ_cells hdnR_cells
      (fun x hx => by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx; obtain ⟨r, c, h1, h2, hc, hrc⟩ := (Zd k).hW_box x hx; simp only [↓reduceIte] at hc; exact ⟨r, c, h1, h2, hc.1, hc.2, hrc⟩)
  · -- Part D: allowed vertices
    intro x hx
    have hcol_band3 : ∀ (r c : Fin (2 * q)), r_lo ≤ r.1 → r.1 ≤ r_B → (c = wCol k ∨ c = eCol k) →
        x ∈ W.cellV rev r c →
        x ∈ W.frameBandVerts ℓ d₃ ∨ ∃ r' c' : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r' ∧ x ∈ W.cell r' c' := by
      intro r c hr1 hr2 hc hrc
      by_cases hvr : vacantRow q ℓ d₁ α (flipRow (2 * q) rev r)
      · left
        have hqy := quadrant_V_to_quad hℓd₁ (by omega) y r c (by omega)
          (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega)
        rcases hc with rfl | rfl
        · obtain ⟨t, ht1, ht2, hteq⟩ := quadrant_wCol_in_band3 (q := q) (ℓ := ℓ) (d₃ := d₃) (k := k.1) (by omega) (by omega) (by omega) y
          exact (W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨t, ht1, ht2,
            (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy hvr hrc).mpr (by omega)⟩
        · obtain ⟨t, ht1, ht2, hteq⟩ := quadrant_eCol_in_band3 (q := q) (ℓ := ℓ) (d₃ := d₃) (k := k.1) (by omega) (by omega) (by omega) y
          exact (W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨t, ht1, ht2,
            (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α (by omega) (by omega) y hqy hvr hrc).mpr (by omega)⟩
      · exact Or.inr ⟨flipRow (2 * q) rev r, c, hvr, hrc⟩
    have hnot_vac_small : ∀ (r c : Fin (2 * q)), r.1 < r_lo → x ∈ W.cellV rev r c →
        ∃ r' c' : Fin (2 * q), ¬ vacantRow q ℓ d₁ α r' ∧ x ∈ W.cell r' c' :=
      fun r c hr hrc => ⟨flipRow (2 * q) rev r, c, quadrant_not_vacant_of_small hℓd₁ hd₁α y r (by omega), hrc⟩
    have hQint_idx : x ∈ (Q (σ k)).support.tail.dropLast →
        ∃ (m : ℕ) (hm : m ≤ (Q (σ k)).length), 0 < m ∧ m < (Q (σ k)).length ∧
          (Q (σ k)).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
      intro hQint
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_tail (List.dropLast_subset _ hQint))
      have hm_le : m ≤ (Q (σ k)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
      have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) (Q (σ k)) (hQ_path (σ k)) hQint
      exact ⟨m, hm_le,
        by by_contra h0; exact hne.1 ((by congr 1; omega : _ = (Q (σ k)).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_zero _)),
        by by_contra hL; exact hne.2 ((by congr 1; omega : _ = (Q (σ k)).support[(Q (σ k)).length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last _)), rfl⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with h1234 | hZ
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1234 with h123 | hD
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h123 with h12 | hJ
        · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h12 with hW | hU
          · rcases (Wd k).hW_sub x hW with hQint | hPw_m
            · exact Or.inl (hQint_idx hQint)
            · right
              obtain ⟨r, c, hr1, hr2, _, hrc⟩ := (Wd k).hW_box x hW
              obtain ⟨rP, hrP⟩ := (hPw k).in_col hPw_m
              rcases cellV_eq_of_mem W rev hrc hrP with ⟨rfl, rfl⟩
              exact hcol_band3 r (wCol k) hr1 hr2 (Or.inl rfl) hrc
          · right
            obtain ⟨r, _, hr2, hrc⟩ := hupL_cells x hU
            by_cases hlt : r.1 < r_lo
            · exact Or.inr (hnot_vac_small r (wCol k) hlt hrc)
            · exact hcol_band3 r (wCol k) (by omega) hr2 (Or.inl rfl) hrc
        · right; right
          obtain ⟨c', _, _, hrc⟩ := hmidJ_cells x hJ
          exact hnot_vac_small (archRow k) c' (by omega) hrc
      · right
        obtain ⟨r, _, hr2, hrc⟩ := hdnR_cells x hD
        by_cases hlt : r.1 < r_lo
        · exact Or.inr (hnot_vac_small r (eCol k) hlt hrc)
        · exact hcol_band3 r (eCol k) (by omega) hr2 (Or.inr rfl) hrc
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hZ
      rcases (Zd k).hW_sub x hZ with hQint | hPe_m
      · exact Or.inl (hQint_idx hQint)
      · right
        obtain ⟨r, c, hr1, hr2, _, hrc⟩ := (Zd k).hW_box x hZ
        obtain ⟨rP, hrP⟩ := (hPe k).in_col hPe_m
        rcases cellV_eq_of_mem W rev hrc hrP with ⟨rfl, rfl⟩
        exact hcol_band3 r (eCol k) hr1 hr2 (Or.inr rfl) hrc

private theorem rankArch_Q_out_inner {Γ : PlaneGraph} {q β' : ℕ}
    (W : Workspace Γ (2 * q)) (rev : Bool) (r_A r_lo r_B : ℕ) (hrA_lo : r_A < r_lo)
    (c_L c_R : Fin (2 * q)) (U : UArchData W rev r_A r_B c_L c_R)
    {uV vV : Fin β' → ℕ} (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i))
    (hQ_path : ∀ i, (Q i).IsPath)
    (huV : ∀ i, uV i ∈ colSegVertsV W rev r_lo r_B c_L)
    (hvV : ∀ i, vV i ∈ colSegVertsV W rev r_lo r_B c_R)
    (hQ_intV : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      ∃ r c : Fin (2 * q), r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c)
    (hQ_disj : ∀ i j : Fin β', i ≠ j →
      ∀ k₁ (hk₁ : k₁ ≤ (Q i).length), 0 < k₁ → k₁ < (Q i).length →
      ∀ k₂ (hk₂ : k₂ ≤ (Q j).length), 0 < k₂ → k₂ < (Q j).length →
        (Q i).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
        (Q j).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (Cy : ∀ i : Fin β', UArchCycle W rev r_A r_lo r_B c_L c_R U (Q i))
    (σ : Equiv.Perm (Fin β'))
    (hσ_nest : ∀ k₁ k₂ : Fin β', k₁.1 < k₂.1 →
      (∀ f, Γ.InsideFlag (Cy (σ k₁)).C f → Γ.InsideFlag (Cy (σ k₂)).C f) ∧
      (∃ f, Γ.InsideFlag (Cy (σ k₂)).C f ∧ ¬ Γ.InsideFlag (Cy (σ k₁)).C f))
    (hlam_in : ∀ i j : Fin β', i ≠ j →
      ∀ k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      Γ.InStrictInner (Cy j).C ((Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      (∀ f, Γ.InsideFlag (Cy i).C f → Γ.InsideFlag (Cy j).C f) ∧
      (∃ f, Γ.InsideFlag (Cy j).C f ∧ ¬ Γ.InsideFlag (Cy i).C f))
    {k₁ k₂ : Fin β'} (hlt : k₁.1 < k₂.1)
    {x : ℕ} (hx : x ∈ (Q (σ k₂)).support.tail.dropLast) :
    ¬ Γ.InClosedInner (Cy (σ k₁)).C x := by
  intro hcl
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_tail (List.dropLast_subset _ hx))
  have hm_le : m ≤ (Q (σ k₂)).length := by rw [SimpleGraph.Walk.length_support] at hm; omega
  have hne := walk_mem_intern_ne_ends (G := Γ.toFinSimpleGraph) (Q (σ k₂)) (hQ_path (σ k₂)) hx
  have hm0 : 0 < m := by by_contra h0; exact hne.1 ((by congr 1; omega : _ = (Q (σ k₂)).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_zero _))
  have hmL : m < (Q (σ k₂)).length := by by_contra hL; exact hne.2 ((by congr 1; omega : _ = (Q (σ k₂)).support[(Q (σ k₂)).length]'(by rw [SimpleGraph.Walk.length_support]; omega)).trans (walk_support_last _))
  have hne_σ : σ k₂ ≠ σ k₁ := fun h => by have := σ.injective h; omega
  rcases hcl with hon | hstr
  · obtain ⟨r, c, hr1, _, hc1, hc2, hrc⟩ := hQ_intV (σ k₂) m hm_le hm0 hmL
    rcases ((Cy (σ k₁)).hL_verts _).mp (((Cy (σ k₁)).hC_on _).mp hon) with hQ1 | hPT1
    · obtain ⟨m₁, hm₁, hmeq⟩ := List.mem_iff_getElem.mp hQ1
      have hm₁_le : m₁ ≤ (Q (σ k₁)).length := by rw [SimpleGraph.Walk.length_support] at hm₁; omega
      have hm₁0 : m₁ ≠ 0 := by
        intro h0; subst h0; rw [walk_support_zero] at hmeq
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_L _).mp (huV (σ k₁)) with ⟨r', _, _, h'⟩
        exact cellV_col_ne_disj W rev (by omega) (hmeq ▸ hrc) h'
      have hm₁L : m₁ ≠ (Q (σ k₁)).length := by
        intro hL; subst hL; rw [walk_support_last] at hmeq
        rcases (mem_colSegVertsV_iff W rev r_lo r_B c_R _).mp (hvV (σ k₁)) with ⟨r', _, _, h'⟩
        exact cellV_col_ne_disj W rev (by omega) (hmeq ▸ hrc) h'
      exact hQ_disj (σ k₂) (σ k₁) hne_σ m hm_le hm0 hmL m₁ hm₁_le (by omega) (by omega) hmeq.symm
    · exact not_mem_uArch_T_of_strict_box W rev U (by omega) hc1 hc2 hrc
        (uArch_PT_sub_T W rev (by omega) U (hvV (σ k₁)) (Cy (σ k₁)) _ hPT1)
  · have h1 := hlam_in (σ k₂) (σ k₁) hne_σ m hm_le hm0 hmL hstr
    rcases (hσ_nest k₁ k₂ hlt).2 with ⟨f, hf2, hnf1⟩
    exact hnf1 (h1.1 f hf2)

private theorem rankArch_disj_lt {Γ : PlaneGraph} {q ℓ d₁ d₃ α β' : ℕ}
    (W : Workspace Γ (2 * q)) (y : Quadrant) (r_A r_lo r_B : ℕ)
    (hrA_lo : r_A + 1 < r_lo) (hrB_q : r_B + 1 < 2 * q)
    (c_ℓ c_L c_R : Fin (2 * q)) (hcLR : c_L.1 + 1 < c_R.1)
    (U : UArchData W (quadrantRev y) r_A r_B c_L c_R)
    {uV vV : Fin β' → ℕ} (Q : ∀ i : Fin β', Γ.adj.Walk (uV i) (vV i))
    (hQ_path : ∀ i, (Q i).IsPath) (hQ_len : ∀ i, 2 ≤ (Q i).length)
    (huV : ∀ i, uV i ∈ colSegVertsV W (quadrantRev y) r_lo r_B c_L)
    (hvV : ∀ i, vV i ∈ colSegVertsV W (quadrantRev y) r_lo r_B c_R)
    (hQ_intV : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      ∃ r c : Fin (2 * q), r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV (quadrantRev y) r c)
    (hQ_disj : ∀ i j : Fin β', i ≠ j →
      ∀ k₁ (hk₁ : k₁ ≤ (Q i).length), 0 < k₁ → k₁ < (Q i).length →
      ∀ k₂ (hk₂ : k₂ ≤ (Q j).length), 0 < k₂ → k₂ < (Q j).length →
        (Q i).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
        (Q j).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (Cy : ∀ i : Fin β', UArchCycle W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q i))
    (σ : Equiv.Perm (Fin β'))
    (hσ_nest : ∀ k₁ k₂ : Fin β', k₁.1 < k₂.1 →
      (∀ f, Γ.InsideFlag (Cy (σ k₁)).C f → Γ.InsideFlag (Cy (σ k₂)).C f) ∧
      (∃ f, Γ.InsideFlag (Cy (σ k₂)).C f ∧ ¬ Γ.InsideFlag (Cy (σ k₁)).C f))
    (hlam_in : ∀ i j : Fin β', i ≠ j →
      ∀ k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      Γ.InStrictInner (Cy j).C ((Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) →
      (∀ f, Γ.InsideFlag (Cy i).C f → Γ.InsideFlag (Cy j).C f) ∧
      (∃ f, Γ.InsideFlag (Cy j).C f ∧ ¬ Γ.InsideFlag (Cy i).C f))
    (wCol eCol archRow : Fin β' → Fin (2 * q))
    (hcols : ∀ k₁ k₂ : Fin β', k₁.1 < k₂.1 →
      c_L.1 < (wCol k₁).1 ∧ (wCol k₁).1 < (wCol k₂).1 ∧ (wCol k₂).1 < (eCol k₂).1 ∧
      (eCol k₂).1 < (eCol k₁).1 ∧ (eCol k₁).1 < c_R.1 ∧
      (archRow k₁).1 < (archRow k₂).1 ∧ (archRow k₂).1 < r_lo)
    {uPw vPw uPe vPe : Fin β' → ℕ}
    (Pw : ∀ k : Fin β', Γ.adj.Walk (uPw k) (vPw k))
    (hPw : ∀ k : Fin β', W.IsOrientedColumnV (quadrantRev y) (by omega) (wCol k) (Pw k))
    (Pe : ∀ k : Fin β', Γ.adj.Walk (uPe k) (vPe k))
    (hPe : ∀ k : Fin β', W.IsOrientedColumnV (quadrantRev y) (by omega) (eCol k) (Pe k))
    (Wd : ∀ k : Fin β', SidePathData W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (wCol k) (Pw k) false)
    (Zd : ∀ k : Fin β', SidePathData W (quadrantRev y) r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (eCol k) (Pe k) true)
    (Y_rank : ∀ k : Fin β', Γ.adj.Walk
      ((Q (σ k)).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega))
      ((Q (σ k)).support[(Q (σ k)).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len (σ k); omega)))
    (hRA : ∀ k : Fin β', RankArchProps ℓ d₁ d₃ α W y r_A r_lo r_B c_ℓ c_L c_R U Q hQ_len Cy σ wCol eCol archRow Pw Pe Wd Zd k (Y_rank k))
    {k₁ k₂ : Fin β'} (hlt : k₁.1 < k₂.1) {x : ℕ}
    (hx1 : x ∈ (Y_rank k₁).support) (hx2 : x ∈ (Y_rank k₂).support) : False := by
  let rev := quadrantRev y
  obtain ⟨hcLw1, hw12, hwe2, he21, he1R, ha12, ha2lo⟩ := hcols k₁ k₂ hlt
  have hQ_out : ∀ z ∈ (Q (σ k₂)).support.tail.dropLast, ¬ Γ.InClosedInner (Cy (σ k₁)).C z :=
    fun z hz => rankArch_Q_out_inner W rev r_A r_lo r_B (by omega) c_L c_R U Q hQ_path huV hvV hQ_intV hQ_disj Cy σ hσ_nest hlam_in hlt hz
  have hWZ_disj : ∀ (y₁ y₂ : Bool),
      (if y₁ then x ∈ (Zd k₁).W_side.support else x ∈ (Wd k₁).W_side.support) →
      (if y₂ then x ∈ (Zd k₂).W_side.support else x ∈ (Wd k₂).W_side.support) → False := by
    intro y₁ y₂ h1 h2
    have hx_inC1 : Γ.InClosedInner (Cy (σ k₁)).C x := by cases y₁; exact (Wd k₁).hW_inC x h1; exact (Zd k₁).hW_inC x h1
    have hcol1 : ∃ r₁ c₁ : Fin (2 * q), (c₁.1 ≤ (wCol k₁).1 ∨ (eCol k₁).1 ≤ c₁.1) ∧ x ∈ W.cellV rev r₁ c₁ := by
      cases y₁
      · obtain ⟨r₁, c₁, _, _, hc₁, hrc₁⟩ := (Wd k₁).hW_box x h1
        simp only [Bool.false_eq_true, ↓reduceIte] at hc₁; exact ⟨r₁, c₁, Or.inl hc₁.2, hrc₁⟩
      · obtain ⟨r₁, c₁, _, _, hc₁, hrc₁⟩ := (Zd k₁).hW_box x h1
        simp only [↓reduceIte] at hc₁; exact ⟨r₁, c₁, Or.inr hc₁.1, hrc₁⟩
    obtain ⟨r₁, c₁, hc1_side, hrc1⟩ := hcol1
    cases y₂
    · rcases (Wd k₂).hW_sub x h2 with hQ2 | hP2
      · exact hQ_out x hQ2 hx_inC1
      · obtain ⟨r₂, hrc2⟩ := (hPw k₂).in_col hP2; exact cellV_col_ne_disj W rev (by omega) hrc1 hrc2
    · rcases (Zd k₂).hW_sub x h2 with hQ2 | hP2
      · exact hQ_out x hQ2 hx_inC1
      · obtain ⟨r₂, hrc2⟩ := (hPe k₂).in_col hP2; exact cellV_col_ne_disj W rev (by omega) hrc1 hrc2
  have hleg1_not_WZ2 :
      ((x ∈ (Pw k₁).support ∧ ∃ (m : ℕ) (hm : m ≤ (Pw k₁).length), m ≤ (Wd k₁).k_t ∧
        (Pw k₁).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
       (x ∈ (Pe k₁).support ∧ ∃ (m : ℕ) (hm : m ≤ (Pe k₁).length), m ≤ (Zd k₁).k_t ∧
        (Pe k₁).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x)) →
      x ∉ (Wd k₂).W_side.support ∧ x ∉ (Zd k₂).W_side.support := by
    intro hleg
    have hne_σ : σ k₁ ≠ σ k₂ := fun h => by have := σ.injective h; omega
    have hQ2_not_in_C1 : ∀ k (hk : k ≤ (Q (σ k₂)).length), 0 < k → k < (Q (σ k₂)).length →
        ¬ Γ.InStrictInner (Cy (σ k₁)).C ((Q (σ k₂)).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      intro k hk hk0 hkL hstr
      have h1 := hlam_in (σ k₂) (σ k₁) hne_σ.symm k hk hk0 hkL hstr
      rcases (hσ_nest k₁ k₂ hlt).2 with ⟨f, hf2, hnf1⟩; exact hnf1 (h1.1 f hf2)
    rcases hleg with ⟨_, m, hm, hm_le, rfl⟩ | ⟨_, m, hm, hm_le, rfl⟩
    · constructor
      · intro hxW2
        rcases (Wd k₂).hW_sub _ hxW2 with hQ2 | hPw2
        · have hlt_m := claim_11_4_top_order W rev r_A r_lo r_B hrA_lo hrB_q c_L c_R hcLR U
            (Q (σ k₁)) (Q (σ k₂)) (hQ_path (σ k₁)) (hQ_len (σ k₂))
            (huV (σ k₁)) (hvV (σ k₁)) (huV (σ k₂)) (hvV (σ k₂))
            (hQ_intV (σ k₁)) (hQ_intV (σ k₂)) (hQ_disj (σ k₁) (σ k₂) hne_σ)
            (Cy (σ k₁)) hQ2_not_in_C1 (wCol k₁) (by omega) (by omega)
            (Pw k₁) (hPw k₁) (Wd k₁).hk_t hm (Wd k₁).hkt_min (Wd k₁).hkt_hit
            (List.mem_of_mem_tail (List.dropLast_subset _ hQ2))
          omega
        · obtain ⟨r2, hr2⟩ := (hPw k₂).in_col hPw2
          obtain ⟨rP, hrP⟩ := (hPw k₁).in_col (List.getElem_mem _)
          exact cellV_col_ne_disj W rev (by omega) hrP hr2
      · intro hxZ2
        obtain ⟨r2, c2, _, _, hc2, hr2⟩ := (Zd k₂).hW_box _ hxZ2
        simp only [↓reduceIte] at hc2
        obtain ⟨rP, hrP⟩ := (hPw k₁).in_col (List.getElem_mem _)
        exact cellV_col_ne_disj W rev (by omega) hrP hr2
    · constructor
      · intro hxW2
        obtain ⟨r2, c2, _, _, hc2, hr2⟩ := (Wd k₂).hW_box _ hxW2
        simp only [Bool.false_eq_true, ↓reduceIte] at hc2
        obtain ⟨rP, hrP⟩ := (hPe k₁).in_col (List.getElem_mem _)
        exact cellV_col_ne_disj W rev (by omega) hrP hr2
      · intro hxZ2
        rcases (Zd k₂).hW_sub _ hxZ2 with hQ2 | hPe2
        · have hlt_m := claim_11_4_top_order W rev r_A r_lo r_B hrA_lo hrB_q c_L c_R hcLR U
            (Q (σ k₁)) (Q (σ k₂)) (hQ_path (σ k₁)) (hQ_len (σ k₂))
            (huV (σ k₁)) (hvV (σ k₁)) (huV (σ k₂)) (hvV (σ k₂))
            (hQ_intV (σ k₁)) (hQ_intV (σ k₂)) (hQ_disj (σ k₁) (σ k₂) hne_σ)
            (Cy (σ k₁)) hQ2_not_in_C1 (eCol k₁) (by omega) (by omega)
            (Pe k₁) (hPe k₁) (Zd k₁).hk_t hm (Zd k₁).hkt_min (Zd k₁).hkt_hit
            (List.mem_of_mem_tail (List.dropLast_subset _ hQ2))
          omega
        · obtain ⟨r2, hr2⟩ := (hPe k₂).in_col hPe2
          obtain ⟨rP, hrP⟩ := (hPe k₁).in_col (List.getElem_mem _)
          exact cellV_col_ne_disj W rev (by omega) hrP hr2
  rcases (hRA k₁).hY_vert x hx1 with hW1 | hZ1 | ⟨r₁, hr11, hr12, hc1_lr, _, hleg1⟩ | ⟨c₁, hc11, hc12, hJ1⟩ <;>
  rcases (hRA k₂).hY_vert x hx2 with hW2 | hZ2 | ⟨r₂, hr21, hr22, hc2_lr, hleg2_av, _⟩ | ⟨c₂, hc21, hc22, hJ2⟩
  · exact hWZ_disj false false hW1 hW2
  · exact hWZ_disj false true hW1 hZ2
  · exact (hleg2_av k₁ hlt).1 hW1
  · obtain ⟨r₁, _, hr1, _, _, h1⟩ := (Wd k₁).hW_box x hW1; exact cellV_row_ne_disj W rev (by omega) h1 hJ2
  · exact hWZ_disj true false hZ1 hW2
  · exact hWZ_disj true true hZ1 hZ2
  · exact (hleg2_av k₁ hlt).2 hZ1
  · obtain ⟨r₁, _, hr1, _, _, h1⟩ := (Zd k₁).hW_box x hZ1; exact cellV_row_ne_disj W rev (by omega) h1 hJ2
  · exact (hleg1_not_WZ2 hleg1).1 hW2
  · exact (hleg1_not_WZ2 hleg1).2 hZ2
  · rcases hc1_lr with h1 | h1 <;> rcases hc2_lr with h2 | h2 <;> exact cellV_col_ne_disj W rev (by omega) h1 h2
  · rcases hc1_lr with h1 | h1 <;> exact cellV_col_ne_disj W rev (by omega) h1 hJ2
  · obtain ⟨r₂, _, hr2, _, _, h2⟩ := (Wd k₂).hW_box x hW2; exact cellV_row_ne_disj W rev (by omega) hJ1 h2
  · obtain ⟨r₂, _, hr2, _, _, h2⟩ := (Zd k₂).hW_box x hZ2; exact cellV_row_ne_disj W rev (by omega) hJ1 h2
  · rcases hc2_lr with h2 | h2 <;> exact cellV_row_ne_disj W rev (by omega) hJ1 h2
  · exact cellV_row_ne_disj W rev (by omega) hJ1 hJ2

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
  by_cases hβ0 : β' = 0
  · subst hβ0
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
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
  have huV : ∀ i, uV i ∈ colSegVertsV W rev r_lo r_B c_L := fun i => by
    obtain ⟨r, hqy, hvr, hrc⟩ := hu i
    have h := quadrant_vacant_to_V hℓd₁ hd₁α y r c_L hqy hvr
    exact (mem_colSegVertsV_iff W rev r_lo r_B c_L (uV i)).mpr
      ⟨flipRow (2 * q) rev r, h.1, h.2, by simpa [cellV, flipRow_invol] using hrc⟩
  have hvV : ∀ i, vV i ∈ colSegVertsV W rev r_lo r_B c_R := fun i => by
    obtain ⟨r, hqy, hvr, hrc⟩ := hv i
    have h := quadrant_vacant_to_V hℓd₁ hd₁α y r c_R hqy hvr
    exact (mem_colSegVertsV_iff W rev r_lo r_B c_R (vV i)).mpr
      ⟨flipRow (2 * q) rev r, h.1, h.2, by simpa [cellV, flipRow_invol] using hrc⟩
  have hQ_intV : ∀ i k (hk : k ≤ (Q i).length), 0 < k → k < (Q i).length →
      ∃ r c : Fin (2 * q), r_lo ≤ r.1 ∧ r.1 ≤ r_B ∧ c_L.1 < c.1 ∧ c.1 < c_R.1 ∧
        (Q i).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cellV rev r c := by
    intro i k hk hk0 hkL
    obtain ⟨r, c, hqy, hvr, hc1, hc2, hrc⟩ := hQ_int i k hk hk0 hkL
    have h := quadrant_vacant_to_V hℓd₁ hd₁α y r c hqy hvr
    exact ⟨flipRow (2 * q) rev r, c, h.1, h.2, hc1, hc2, by simpa [cellV, flipRow_invol] using hrc⟩
  obtain ⟨U⟩ := exists_uArch W rev r_A r_B (by dsimp only [r_A, r_B]; omega) (by dsimp only [r_B]; omega)
    c_L c_R (by dsimp only [c_L, c_R, c_ℓ]; omega)
  let Cy : ∀ i : Fin β', UArchCycle W rev r_A r_lo r_B c_L c_R U (Q i) := fun i =>
    Classical.choice (build_uArchCycle W rev r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega)
      (by dsimp only [r_B]; omega) c_L c_R (by dsimp only [c_L, c_R, c_ℓ]; omega) U (Q i)
      (hQ_path i) (hQ_len i) (huV i) (hvV i) (hQ_intV i))
  obtain ⟨⟨σ, hσ_nest⟩, hlam_in⟩ :=
    obs_11_4_laminar W rev r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
      c_L c_R (by dsimp only [c_L, c_R, c_ℓ]; omega) U uV vV Q hQ_path hQ_len huV hvV hQ_intV hQ_disj Cy
  let wCol : Fin β' → Fin (2 * q) := fun k => ⟨c_ℓ.1 - d₃ + (k.1 + 1), by omega⟩
  let eCol : Fin β' → Fin (2 * q) := fun k => ⟨c_ℓ.1 + d₃ - (k.1 + 1), by omega⟩
  let archRow : Fin β' → Fin (2 * q) := fun k => ⟨q - ℓ + (k.1 + 1), by omega⟩
  choose uPw vPw Pw hPw using fun k : Fin β' => W.exists_isOrientedColumnV rev (by omega) (wCol k)
  choose uPe vPe Pe hPe using fun k : Fin β' => W.exists_isOrientedColumnV rev (by omega) (eCol k)
  choose uJr vJr Jr hJr using fun k : Fin β' => W.exists_isOrientedRowV rev (by omega) (archRow k)
  let Wd : ∀ k : Fin β', SidePathData W rev r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (wCol k) (Pw k) false :=
    fun k => Classical.choice (claim_11_5_6_side_path W rev r_A r_lo r_B (by dsimp only [r_A]; omega)
      (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
      c_L c_R (by dsimp only [c_L, c_R]; omega) U (Q (σ k)) (hQ_path (σ k)) (hQ_len (σ k))
      (huV (σ k)) (hvV (σ k)) (hQ_intV (σ k)) (Cy (σ k)) (wCol k)
      (by dsimp only [wCol, c_L]; omega) (by dsimp only [wCol, c_R]; omega) (Pw k) (hPw k) false)
  let Zd : ∀ k : Fin β', SidePathData W rev r_A r_lo r_B c_L c_R U (Q (σ k)) (hQ_len (σ k)) (Cy (σ k)) (eCol k) (Pe k) true :=
    fun k => Classical.choice (claim_11_5_6_side_path W rev r_A r_lo r_B (by dsimp only [r_A]; omega)
      (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
      c_L c_R (by dsimp only [c_L, c_R]; omega) U (Q (σ k)) (hQ_path (σ k)) (hQ_len (σ k))
      (huV (σ k)) (hvV (σ k)) (hQ_intV (σ k)) (Cy (σ k)) (eCol k)
      (by dsimp only [eCol, c_L]; omega) (by dsimp only [eCol, c_R]; omega) (Pe k) (hPe k) true)
  choose Y_rank hRA using fun k =>
    build_rank_arch W hℓd₁ hd₃d₁ hd₁α hβ' y r_A r_lo r_B rfl rfl rfl c_ℓ c_L c_R
      rfl rfl rfl hc_ℓ_b.1 U Q hQ_path hQ_len Cy σ wCol eCol archRow
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Pw hPw Pe hPe Jr hJr Wd Zd k
  have hY_disj_lt : ∀ k₁ k₂ : Fin β', k₁.1 < k₂.1 → ∀ x ∈ (Y_rank k₁).support, x ∉ (Y_rank k₂).support :=
    fun k₁ k₂ hlt x hx1 hx2 =>
      rankArch_disj_lt W y r_A r_lo r_B (by dsimp only [r_A, r_lo]; omega) (by dsimp only [r_B]; omega)
        c_ℓ c_L c_R (by dsimp only [c_L, c_R]; omega) U Q hQ_path hQ_len huV hvV hQ_intV hQ_disj Cy
        σ hσ_nest hlam_in wCol eCol archRow
        (fun a b hab => by dsimp only [wCol, eCol, archRow, c_L, c_R, r_lo]; omega)
        Pw hPw Pe hPe Wd Zd Y_rank hRA hlt hx1 hx2
  have hQ_s1_aux : ∀ a b : Fin β', a = b →
      (Q a).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len a; omega) =
      (Q b).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len b; omega) := by
    rintro a _ rfl; rfl
  have hQ_sL_aux : ∀ a b : Fin β', a = b →
      (Q a).support[(Q a).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len a; omega) =
      (Q b).support[(Q b).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len b; omega) := by
    rintro a _ rfl; rfl
  let Y : ∀ i : Fin β', Γ.adj.Walk
      ((Q i).support[1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega))
      ((Q i).support[(Q i).length - 1]'(by rw [SimpleGraph.Walk.length_support]; have := hQ_len i; omega)) :=
    fun i => (Y_rank (σ.symm i)).copy (hQ_s1_aux _ _ (Equiv.apply_symm_apply σ i)) (hQ_sL_aux _ _ (Equiv.apply_symm_apply σ i))
  let rowOf : Fin β' → Fin (2 * q) := fun i => flipRow (2 * q) rev (archRow (σ.symm i))
  refine ⟨Y, rowOf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact SimpleGraph.Walk.IsPath.mk' (by simpa [Y, SimpleGraph.Walk.support_copy] using (hRA (σ.symm i)).hY_path.support_nodup)
  · intro i j hij x hxi hxj
    rw [SimpleGraph.Walk.support_copy] at hxi hxj
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hY_disj_lt (σ.symm i) (σ.symm j) hlt x hxi hxj
    · exact hY_disj_lt (σ.symm j) (σ.symm i) hgt x hxj hxi
  · intro i x hx
    rw [SimpleGraph.Walk.support_copy] at hx; exact (hRA (σ.symm i)).hY_band x hx
  · intro i
    have haf := quadrant_archRow_frameSide (by omega : ℓ + d₃ < q) (by omega : d₃ < ℓ) (by omega : (σ.symm i).1 < d₃) y
    exact ⟨haf.1, quadrant_V_to_quad hℓd₁ (by omega) y (archRow (σ.symm i)) c_ℓ (by dsimp only [archRow]; omega)
      (by dsimp only [c_ℓ]; omega) (by dsimp only [c_ℓ]; omega), haf.2⟩
  · intro i j hij heq
    have h1 := flipRow_inj (2 * q) rev heq
    have h2 : (σ.symm i).1 = (σ.symm j).1 := by have := congrArg Fin.val h1; dsimp only [archRow] at this; omega
    exact hij (σ.symm.injective (Fin.ext h2))
  · intro i
    obtain ⟨a, b, hab, hble, hiff, hcell⟩ := (hRA (σ.symm i)).hY_frame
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
    rcases (hRA (σ.symm i)).hY_allow x hx with ⟨m, hm, hm0, hmL, hmeq⟩ | h2 | h3
    · left
      generalize hk : σ.symm i = k at hm hmL hmeq
      have hσk : σ k = i := hk ▸ Equiv.apply_symm_apply σ i
      subst hσk; exact ⟨m, hm, hm0, hmL, hmeq⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

end Workspace

end MinorDecomp
